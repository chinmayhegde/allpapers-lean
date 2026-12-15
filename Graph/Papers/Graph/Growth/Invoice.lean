import Papers.Graph.Growth.Calls
namespace Papers.Graph.Growth
noncomputable section
open Schedule
open Runtime (levels)
variable {V : Type} [Fintype V] [DecidableEq V] {m g k C b q : ℕ}
  {c : Fin m → ℝ} {B : ℝ} {p : Vec V}

def precise (p : Vec V) (c : Fin m → ℝ) (B : ℝ) (k b : ℕ) (x : ℝ × ℝ) :=
  ∃ τ cost, Grid τ (fun v => x.2 * p v ^ 2) (fee c x.1 B k) cost ∧
    ∀ e, cost e < 2^(b*levels (Fintype.card V))

def realizes (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (p : Vec V)
    (hp : 0 < B) (g k : ℕ) (x : ℝ × ℝ) (a : Invocation (Fintype.card V) m C b) :=
  let f := answer z hc p hp g k x.1 x.2
  ∃ τ l, Grid τ (fun v => x.2 * p v ^ 2) (fee c x.1 B k) a.cost ∧
    Timed τ (rootsNeeded V g) z (fun v => x.2 * p v ^ 2) (fee c x.1 B k)
      Finset.univ f.vertices l (start a.cost) a.n ∧ f.edges = l.length ∧ f.weight = sumL l c ∧
    a.setup = (Fintype.card V+m)*C*levels (Fintype.card V) ∧
    a.cleanup = a.setup ∧ ∀ i, a.op i = C*levels (Fintype.card V)

theorem invoice (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e)
    (hp : 0 < B) (g C : ℕ) (x : ℝ × ℝ) (leg : 0 ≤ x.1 ∧ 0 ≤ x.2)
    (prec : precise p c B k b x) :
    ∃ a : Invocation (Fintype.card V) m C b, realizes z hc p hp g k x a := by
  obtain ⟨l,n,h,_,len,cost⟩ := answer_spec z hc p hp g k leg.1 leg.2
  obtain ⟨τ,ticks,grid,cap⟩ := prec
  obtain ⟨j,r,_⟩ := repaired27 h grid cap
  exact ⟨⟨ticks,cap,j,accounting r,_,_,_,le_rfl,le_rfl,fun _ => le_rfl⟩,
    τ,l,grid,r,len,cost,rfl,rfl,fun _ => rfl⟩

def searchLog (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ)
    (hp : 0 < B) (nz : p ≠ 0) (head : Bool) :=
  let T := task z hc g k hp nz
  if head then recordHead T.I T.gw (makeHead hp (symmetric z c) T).trim T.rounds
  else recordTail T.I T.gw T.rounds

theorem queries (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ)
    (hp : 0 < B) (nz : p ≠ 0) (head : Bool) :
    let T := task z hc g k hp nz
    let log := searchLog z hc g k hp nz head
    log.1.vertices = (if head then selectHead (makeHead hp (symmetric z c) T) else selectTail T) ∧
    log.2.length ≤ T.rounds+3 ∧ legal log.2 := by
  let T := task z hc g k hp nz
  cases head
  · obtain ⟨a,h⟩ := record_tail T.I T.gw T.rounds
    exact ⟨congrArg Forest.vertices a,h⟩
  obtain ⟨a,h⟩ := record_head T.I T.gw (makeHead hp (symmetric z c) T).trim T.rounds
  exact ⟨congrArg Forest.vertices a,h⟩

/-- A billed projection uses exactly the recorded calls, each with a
timed run producing the actual support, weight and edge count. -/
theorem search_time (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k C : ℕ)
    (hp : 0 < B) (nz : p ≠ 0) (head : Bool) (hd : Fintype.card V ≤ 2*m)
    (ratio : ‖p‖^2 ≤ (Fintype.card V:ℝ)^q * (problem (network z c) g k hp nz).gap)
    (grid : ∀ x ∈ (searchLog z hc g k hp nz head).2, precise p c B k b x) :
    let L := (searchLog z hc g k hp nz head).2
    let d := Fintype.card V
    ∃ a : Fin L.length → Invocation d m C b,
      (∀ i, realizes z hc p hp g k (L.get i) (a i)) ∧
      (∑ i, work (a i)) + 2*(d+m)*C ≤
        (10+q*levels d+3)*((12+b)*m*C*(levels d)^2)+2*(d+m)*C := by
  let L := (searchLog z hc g k hp nz head).2
  let d := Fintype.card V
  obtain ⟨_,size,leg⟩ := queries z hc g k hp nz head
  have rounds : (task z hc g k hp nz).rounds ≤ 10+q*levels d := by
    apply Nat.find_min'
    exact Runtime.rounds (problem (network z c) g k hp nz).positive ratio
  have bound := size.trans (Nat.add_le_add_right rounds 3)
  choose a ha using fun i : Fin L.length =>
    invoice z hc hp g C (L.get i) (leg _ (L.get_mem i)) (grid _ (L.get_mem i))
  exact ⟨a,ha,projection_bound (C := C) (b := b) (q := q)
    ⟨L.length,bound,a,2*(d+m)*C,le_rfl⟩ hd⟩
end
end Papers.Graph.Growth
