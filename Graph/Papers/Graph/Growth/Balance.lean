import Papers.Graph.Growth.Operations
import Papers.Core

namespace Papers.Graph.Fast
open Finset

def rootMass (a : Array Root) (x : Nat) : Nat :=
  if a[x]!.parent = x then a[x]!.count else 0

structure Valid (a : Array Root) : Prop extends Balanced a where
  mass : ∑ i ∈ range a.size, rootMass a i = a.size

variable {a : Array Root} {x y : Nat}

theorem initial (roots : ∀ i < a.size, a[i]!.parent = i)
    (size : ∀ i < a.size, a[i]!.count = 1) : Valid a where
  parent i hi := by rw [roots i hi]; exact hi
  pos i hi := by rw [size i hi]
  cap i hi := by rw [size i hi]; omega
  grow i hi e := False.elim (e (roots i hi))
  mass := by
    have eq : ∑ i ∈ range a.size, rootMass a i = ∑ _ ∈ range a.size, 1 :=
      sum_congr rfl fun i hi => by simp [rootMass,roots i (mem_range.mp hi),size i (mem_range.mp hi)]
    simpa using eq

theorem transport {b : Array Root} (h : Valid a) (size : b.size = a.size)
    (parents : ∀ i < a.size, b[i]!.parent = a[i]!.parent)
    (weights : ∀ i < a.size, b[i]!.count = a[i]!.count) : Valid b := by
  constructor
  · constructor <;> rw [size] <;> intro i hi
    · rw [parents i hi]; exact h.parent _ hi
    · rw [weights i hi]; exact h.pos _ hi
    · rw [weights i hi]; exact h.cap _ hi
    · rw [parents i hi,weights i hi,weights _ (h.parent i hi)]
      exact h.grow i hi
  rw [size,← h.mass] -- replace the total on the right
  conv_lhs => arg 1; rw [h.mass]
  apply sum_congr rfl
  intro i hi
  simp [rootMass,parents i (mem_range.mp hi),weights i (mem_range.mp hi)]

theorem replace (a : Array Root) (k : Nat) (r : Root) (i : Nat) (hi : i < a.size) :
    (a.set! k r)[i]! = if k = i then r else a[i]! := by
  rw [Array.set!_eq_setIfInBounds,getElem!_pos _ _ (by simpa),Array.getElem_setIfInBounds,
      getElem!_pos a i hi]

theorem Path.unique {now t u : Int} {i j k : Nat}
    (e : Path a now i j t) (f : Path a now i k u) : j = k ∧ t = u := by
  induction e generalizing k u with
  | stop hi eq =>
    cases f with
    | stop => exact ⟨rfl,rfl⟩
    | step _ ne => contradiction
  | step hi ne _ ih =>
    cases f with
    | stop => contradiction
    | step _ _ b =>
      obtain ⟨rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl⟩

def link (a : Array Root) (x y parent : Nat) (now : Int) :=
  let b := joinRoots a[x]! a[y]! x parent now
  (a.set! y b.2).set! x b.1

theorem link_size (parent : Nat) (now : Int) :
    (link a x y parent now).size = a.size := by simp [link,Array.set!_eq_setIfInBounds]

theorem read_link (parent : Nat) (now : Int) (i : Nat) (hi : i < a.size) :
    let b := joinRoots a[x]! a[y]! x parent now
    (link a x y parent now)[i]! = if x = i then b.1 else if y = i then b.2 else a[i]! := by
  unfold link
  dsimp only
  rw [replace _ _ _ _ (by simpa [Array.set!_eq_setIfInBounds]),replace _ _ _ i hi]

theorem link_invariant (h : Valid a) (hx : x < a.size) (hy : y < a.size)
    (ne : x ≠ y) (rx : a[x]!.parent = x) (ry : a[y]!.parent = y)
    (small : a[y]!.count ≤ a[x]!.count) (parent : Nat) (now : Int) :
    let b := link a x y parent now
    Valid b ∧ ∀ i < a.size, (locate b i now).2 = (locate a i now).2 ∧
      (locate b i now).1 = if y = (locate a i now).1 then x else (locate a i now).1 := by
  let b := link a x y parent now
  have sz : b.size = a.size := link_size parent now
  have X : b[x]! = (joinRoots a[x]! a[y]! x parent now).1 := by
    simp only [b,read_link parent now x hx,if_true]
  have Y : b[y]! = (joinRoots a[x]! a[y]! x parent now).2 := by
    simp only [b,read_link parent now y hy,if_true,if_neg ne]
  have keep (i) (hi : i < a.size) (u : x ≠ i) (v : y ≠ i) : b[i]! = a[i]! := by
    simp only [b,read_link parent now i hi,if_neg u,if_neg v]
  have mass : ∑ i ∈ range a.size, rootMass b i = a.size := by
    have delta (i : Nat) (hi : i ∈ range a.size) :
        rootMass b i + (if y = i then a[y]!.count else 0) =
        rootMass a i + (if x = i then a[y]!.count else 0) := by
      by_cases u : x = i
      · subst i; simp [rootMass,X,rx,joinRoots,ne.symm]
      by_cases v : y = i
      · subst i; simp [rootMass,Y,ry,joinRoots,ne]
      simp [keep i (mem_range.mp hi) u v,rootMass,u,v]
    have q := sum_congr rfl delta
    simp only [sum_add_distrib,sum_ite_eq,mem_range,hx,hy,if_true,h.mass] at q
    exact Nat.add_right_cancel q
  have inc (i) (hi : i < a.size) : a[i]!.count ≤ b[i]!.count := by
    by_cases u : x = i
    · subst i; simp [X,joinRoots]
    by_cases v : y = i
    · subst i; simp [Y,joinRoots]
    rw [keep i hi u v]
  have good : Valid b := by
    constructor
    · constructor <;> rw [sz] <;> intro i hi
      · by_cases u : x = i
        · subst i; rw [X]; exact hx
        by_cases v : y = i
        · subst i; rw [Y]; exact hx
        rw [keep i hi u v]; exact h.parent i hi
      · exact (h.pos i hi).trans (inc i hi)
      · by_cases u : x = i
        · subst i
          have q := single_le_sum (f := rootMass b) (fun j _ => Nat.zero_le _) (mem_range.mpr hx)
          rwa [mass,rootMass,if_pos (show b[x]!.parent = x by rw [X]; rfl)] at q
        by_cases v : y = i
        · subst i; rw [Y]; exact h.cap y hy
        rw [keep i hi u v]; exact h.cap i hi
      · by_cases u : x = i
        · subst i; simp [X,joinRoots]
        by_cases v : y = i
        · subst i; simp [Y,X,joinRoots]; omega
        rw [keep i hi u v]
        exact fun e => (h.grow i hi e).trans (inc _ (h.parent i hi))
    rwa [sz]
  refine ⟨good,fun i hi => ?_⟩
  have lift {j k : Nat} {t : Int} (p : Path a now j k t) :
      Path b now j (if y = k then x else k) t := by
    induction p with
    | @stop j hj eq =>
      have s : Path b now x x (b[x]!.offset+localTime b[x]! now) :=
        .stop (by omega) (by rw [X]; rfl)
      obtain ⟨_,_,_,_,l,r,_⟩ := merge_offsets a[x]! a[y]! x parent now small
      by_cases u : x = j
      · subst j; rw [if_neg ne.symm,← l,← X]; exact s
      by_cases v : y = j
      · subst j
        rw [if_pos rfl,← r,← X,← Y,add_assoc]
        exact .step (by omega) (by rw [Y]; exact ne) (by rw [show b[y]!.parent = x by rw [Y]; rfl]; exact s)
      rw [if_neg v,← keep j hj u v]
      exact .stop (by omega) (by rwa [keep j hj u v])
    | @step j k t hj nj _ ih =>
      have e := keep j hj (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      rw [← e]
      exact .step (by omega) (by rwa [e]) (by rwa [e])
  have z := (locate_spec good.toBalanced now (x := i) (by omega)).unique
    (lift (locate_spec h.toBalanced now hi))
  exact ⟨z.2,z.1⟩

theorem unite_invariant (h : Valid a) (hx : x < a.size) (hy : y < a.size)
    (ne : x ≠ y) (rx : a[x]!.parent = x) (ry : a[y]!.parent = y)
    (parent : Nat) (now : Int) :
    let b := unite a x y parent now
    b.size = a.size ∧ Valid b ∧ ∀ i < a.size, (locate b i now).2 = (locate a i now).2 := by
  unfold unite
  by_cases ge : a[x]!.count ≥ a[y]!.count
  · simp only [unite,if_pos ge]
    obtain ⟨ok,eq⟩ := link_invariant h hx hy ne rx ry ge parent now
    exact ⟨link_size (a := a) (x := x) (y := y) parent now,ok,fun i hi => (eq i hi).1⟩
  · simp only [unite,if_neg ge]
    obtain ⟨ok,eq⟩ := link_invariant h hy hx ne.symm ry rx (by omega) parent now
    exact ⟨link_size (a := a) (x := y) (y := x) parent now,ok,fun i hi => (eq i hi).1⟩

theorem edit (h : Valid a) (x : Nat) (r : Root)
    (hp : r.parent = a[x]!.parent) (hc : r.count = a[x]!.count) :
    Valid (a.set! x r) := by
  refine transport h (by simp [Array.set!_eq_setIfInBounds]) ?_ ?_ <;> intro i hi <;>
    rw [replace a x r i hi] <;> split <;> subst_vars <;> simp [hp,hc]

theorem put_invariant (h : Valid a) (x : Nat) (key : Int) (id : Nat) :
    Valid (put a x key id) := by
  refine transport h (by simp [put]) ?_ ?_ <;> intro i hi <;>
    rw [getElem!_pos _ i (by simpa [put]),getElem!_pos a i hi] <;>
    simp [put,Array.getElem_modify] <;> split <;> rfl

/-- Arbitrary interleavings of local edits, alarm insertions and valid
merges. The active and queue invariants are separate from the shape. -/
inductive History : Array Root → Prop
  | start {a} : (∀ i < a.size, a[i]!.parent = i) →
      (∀ i < a.size, a[i]!.count = 1) → History a
  | change {a} (i : Nat) (r : Root) : History a → r.parent = a[i]!.parent →
      r.count = a[i]!.count → History (a.set! i r)
  | insert {a} (x : Nat) (key : Int) (id : Nat) : History a → History (put a x key id)
  | merge {a} (x y p : Nat) (t : Int) : History a → x < a.size → y < a.size →
      x ≠ y → a[x]!.parent = x → a[y]!.parent = y → History (unite a x y p t)

theorem History.valid (s : History a) : Valid a := by
  induction s with
  | start p q => exact initial p q
  | change i r _ p q ih => exact edit ih i r p q
  | insert x k n _ ih => exact put_invariant ih x k n
  | merge x y p t _ hx hy ne rx ry ih => exact (unite_invariant ih hx hy ne rx ry p t).2.1

theorem History.lookup (s : History a) (now : Int) (hx : x < a.size) :
    Path a now x (locate a x now).1 (locate a x now).2 :=
  locate_spec s.valid.toBalanced now hx
end Papers.Graph.Fast
