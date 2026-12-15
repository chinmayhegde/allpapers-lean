import Papers.Graph.Growth.Queue
/- Executable solver for nonnegative integral prices. All clock values
are in half units. The relational proof is in Complexity.lean. -/
namespace Papers.Graph.Fast
open Queue
structure Edge where
  u : Nat
  v : Nat
  cost : Nat
  deriving Inhabited, Repr

structure Root where
  parent : Nat
  count : Nat
  live : Bool
  deadline : Int
  offset : Int
  tree : Nat
  queue : Heap
instance : Inhabited Root := ⟨⟨0,0,false,0,0,0,.nil⟩⟩

structure Merge where
  left : Nat
  right : Nat
  liveRight : Bool
  edge : Nat
  deriving Inhabited

structure Output where
  vertices : Array Nat
  edges : Array Nat
  resets : Nat
  extracts : Nat
  deriving Repr

def localTime (a : Root) (now : Int) := if a.live then now else a.deadline

def walk (a : Array Root) (now : Int) : Nat → Nat → Int → Nat × Int
  | 0,_,_ => (a.size,0)
  | n+1,x,t =>
    let r := a[x]!
    if r.parent = x then (x,t+r.offset+localTime r now)
    else walk a now n r.parent (t+r.offset)

/-- Offset from a vertex's accumulated growth to the clock of its
representative. Union by size gives logarithmic search depth. -/
def locate (a : Array Root) (v : Nat) (now : Int) : Nat × Int :=
  walk a now (a.size.log2+1) v 0

/-- Alarm precedes expiration on ties. Stamps are compared in the
active global clock. Suspended heaps are shifted when they rejoin. -/
def next (a : Root) : Int :=
  match a.queue with
  | .nil => 2*a.deadline+1
  | .node k .. => min (2*k) (2*a.deadline+1)

def announce (h : Heap) (a : Array Root) (x : Nat) :=
  let r := a[x]!
  if r.live && r.parent == x then push h (next r) x else h

def put (a : Array Root) (i : Nat) (key : Int) (ticket : Nat) :=
  a.modify i (fun r => {r with queue := push r.queue key ticket})

def joinRoots (u v : Root) (i parent : Nat) (now : Int) : Root × Root :=
  let di := now-localTime u now
  let dj := now-localTime v now
  let z := u.offset-di
  let w := v.offset-dj-z
  let heap := combine (shift di u.queue) (shift dj v.queue)
  let budget := (if u.live then u.deadline-now else 0) + (if v.live then v.deadline-now else 0)
  (⟨i,u.count+v.count,true,now+budget,z,parent,heap⟩,
    {v with parent := i, offset := w, queue := .nil, live := false})

def unite (a : Array Root) (x y parent : Nat) (now : Int) : Array Root :=
  let (i,j) := if a[x]!.count ≥ a[y]!.count then (x,y) else (y,x)
  let b := joinRoots a[i]! a[j]! i parent now
  (a.set! j b.2).set! i b.1

/-- Each upward path stops at the first marked ancestor. All paths
together visit at most one new node per successful mark. -/
def markPath (up : Array Nat) (marked : Array Bool) (x : Nat) : Array Bool := Id.run do
  let mut v := x
  let mut b := marked
  for _ in [:up.size] do
    if b[v]! then break
    b := b.set! v true
    v := up[v]!
  return b

def prune (a : Array Root) (es : Array Edge) (hist : Array Merge) (up : Array Nat)
    (resets extracts : Nat) : Output := Id.run do
  let mut need := Array.replicate up.size false
  let mut keep := #[]
  for i in [:a.size] do
    if a[i]!.parent == i && a[i]!.live then need := need.set! a[i]!.tree true
  for k in [:hist.size] do
    let j := hist.size - 1 - k
    if need[a.size+j]! then
      let b := hist[j]!
      need := need.set! b.left true
      if b.liveRight || need[b.right]! then
        need := need.set! b.right true
        keep := keep.push b.edge
        let e := es[b.edge]!
        need := markPath up need e.u
        need := markPath up need e.v
  let mut vertices := #[]
  for i in [:a.size] do
    if need[i]! then vertices := vertices.push i
  return ⟨vertices,keep,resets,extracts⟩

def fuel (d m bits : Nat) := 1+8*(d+m*(bits+1))

/-- Solve with lazy invalidation. Every reset gives both parts a new
generation. An old heap entry is discarded on extraction. The outer
heap may contain obsolete summaries, which are validated against the
current representative, activity and exact next deadline. -/
def solve (p : Array Nat) (es : Array Edge) (g : Nat) : Option Output := Id.run do
  let d := p.size
  let m := es.size
  let mut roots : Array Root := #[]
  let mut up : Array Nat := #[]
  let mut hist : Array Merge := #[]
  let mut top := Heap.nil
  let mut active := d
  let mut gens := Array.replicate m 0
  let mut resets := 0
  let mut bits := 0
  for i in [:d] do
    roots := roots.push ⟨i,1,true,2*(p[i]! : Int),0,i,.nil⟩
    up := up.push i
  for i in [:m] do
    let e := es[i]!
    if e.u ≥ d || e.v ≥ d then return none
    bits := max bits ((2*e.cost).log2+1)
    if e.u != e.v then
      roots := put roots e.u e.cost (2*i)
      roots := put roots e.v e.cost (2*i+1)
  for i in [:d] do top := announce top roots i
  for count in [:fuel d m bits] do
    if active ≤ g then return some (prune roots es hist up resets count)
    let .node key x _ _ _ := top | return none
    top := removeMin top
    let root := roots[x]!
    if root.parent != x || !root.live || next root != key then continue
    let now := key / 2
    if key % 2 == 1 then
      roots := roots.set! x {root with live := false}
      active := active-1
      continue
    let .node _ id _ _ _ := root.queue | return none
    roots := roots.set! x {root with queue := removeMin root.queue}
    let i := (id/2)%m
    if gens[i]! != (id/2)/m then
      top := announce top roots x
      continue
    let e := es[i]!
    let (u,s) := locate roots e.u now
    let (v,t) := locate roots e.v now
    if u ≥ d || v ≥ d then return none
    if u == v then
      top := announce top roots x
      continue
    if x != u && x != v then return none
    let y := if x == u then v else u
    let slack : Int := 2*(e.cost:Int)-s-t
    if slack < 0 then return none
    if slack == 0 then
      let r := roots[y]!
      let h := up.size
      hist := hist.push ⟨root.tree,r.tree,r.live,i⟩
      up := ((up.set! root.tree h).set! r.tree h).push h
      if r.live then active := active-1
      let parent := if root.count ≥ r.count then x else y
      roots := unite roots x y h now
      top := announce top roots parent
    else
      let gen := gens[i]!+1
      let tag := 2*(gen*m+i)
      let wait := (alarm slack.toNat : Int)
      gens := gens.set! i gen
      resets := resets+1
      roots := put roots u (localTime roots[u]! now + wait) tag
      roots := put roots v (localTime roots[v]! now + wait) (tag+1)
      top := announce (announce top roots u) roots v
  return none

end Papers.Graph.Fast
