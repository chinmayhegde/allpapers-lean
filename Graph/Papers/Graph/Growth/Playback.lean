import Papers.Graph.Schedule
namespace Papers.Graph.Growth
open Schedule

variable {m : ℕ}
abbrev Speed (m : ℕ) := Fin m → ℕ

def slide (s : State m) (x y : Speed m) (d : ℕ) : State m :=
  fun i => advance (s i) (d*x i) (d*y i)
def fits (s : State m) (x y : Speed m) (d : ℕ) :=
  ∀ i, (s i).x + d*x i ≤ alarm (s i).start ∧ (s i).y + d*y i ≤ alarm (s i).start
def fires (a : Cache) (x y : ℕ) :=
  (a.x = alarm a.start ∧ x = 1) ∨ (a.y = alarm a.start ∧ y = 1)
def resetAt (s : State m) (i : Fin m) :=
  Function.update s i (fresh (Schedule.residual (s i)))

/-- A structural growth interval split at actual alarm times.
Every intermediate jump ends at an active endpoint's deadline. -/
inductive Segment (x y : Speed m) : State m → ℕ → State m → ℕ → Prop
  | last {s d} : fits s x y d → Segment x y s d (slide s x y d) 0
  | more {s d k i t j} : k < d → fits s x y k →
      fires (slide s x y k i) (x i) (y i) → 0 < Schedule.residual (slide s x y k i) →
      Segment x y (resetAt (slide s x y k) i) (d-k) t j → Segment x y s d t (j+1)

variable {s t : State m} {x y : Speed m} {d n : ℕ}

theorem valid_bounds {a : Cache} (h : valid a) :
    a.x ≤ alarm a.start ∧ a.y ≤ alarm a.start := ⟨h.1,h.2.1⟩

theorem first (good : ∀ i, valid (s i)) (binary : ∀ i, x i ≤ 1 ∧ y i ≤ 1) (d : ℕ) :
    fits s x y d ∨ ∃ k < d, fits s x y k ∧ ∃ i, fires (slide s x y k i) (x i) (y i) := by
  classical
  by_cases q : fits s x y d
  · exact .inl q
  let D := (Finset.range (d+1)).filter (fits s x y)
  have ha : D.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,by
    intro i; simpa using valid_bounds (good i)⟩⟩
  let k := D.max' ha
  have mem : k ∈ D := Finset.max'_mem _ _
  obtain ⟨le,h⟩ := Finset.mem_filter.mp mem
  have lt : k < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp le))
    (by intro e; exact q (e ▸ h))
  refine .inr ⟨k,lt,h,?_⟩
  by_contra miss
  have inc : fits s x y (k+1) := by
    intro i
    have a := h i
    have b := binary i
    have c := not_exists.mp miss i
    simp only [fires,slide,advance] at c
    rw [Nat.succ_mul,Nat.succ_mul]
    omega
  have bad : k+1 ≤ k := Finset.le_max' D _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),inc⟩)
  omega

def safe (s : State m) (x y : Speed m) (d : ℕ) :=
  ∀ i, d*x i + d*y i ≤ Schedule.residual (s i)

theorem slide_spec (good : ∀ i, valid (s i)) (ok : safe s x y d)
    {k : ℕ} (le : k ≤ d) (h : fits s x y k) (i : Fin m) :
    valid (slide s x y k i) ∧
      Schedule.residual (slide s x y k i) + k*x i + k*y i = Schedule.residual (s i) := by
  have a := (good i).2.2
  have b := h i
  have c := (add_le_add (Nat.mul_le_mul_right (x i) le)
    (Nat.mul_le_mul_right (y i) le)).trans (ok i)
  unfold Schedule.residual at c
  simp only [valid,Schedule.residual,slide,advance]
  omega

theorem reset_spec (good : ∀ i, valid (s i)) (i j : Fin m) :
    valid (resetAt s i j) ∧ Schedule.residual (resetAt s i j) = Schedule.residual (s j) := by
  by_cases eq : j = i
  · subst j; simp [resetAt,reset_valid,Schedule.residual,fresh,valid]
  simp [resetAt,eq,good j]

theorem split_safe (good : ∀ i, valid (s i)) (ok : safe s x y d)
    {k : ℕ} (lt : k < d) (h : fits s x y k) (i : Fin m) :
    (d-k)*x i + (d-k)*y i ≤ Schedule.residual (slide s x y k i) := by
  have eq := (slide_spec good ok lt.le h i).2
  have a := ok i
  rw [Nat.sub_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right (x i) lt.le
  have := Nat.mul_le_mul_right (y i) lt.le
  omega

theorem drop_power {i : Fin m} (h : fires (slide s x y d i) (x i) (y i))
    (pos : 0 < Schedule.residual (slide s x y d i)) :
    power (resetAt (slide s x y d) i) + 1 ≤ power s := by
  have q : due (slide s x y d i) := h.imp And.left And.left
  have a : 0 < (slide s x y d i).start := by unfold Schedule.residual at pos; omega
  exact change (slide s x y d) i a q

theorem simulate (good : ∀ i, valid (s i)) (binary : ∀ i, x i ≤ 1 ∧ y i ≤ 1)
    (ok : safe s x y d) :
    ∃ t j, Segment x y s d t j := by
  induction budget : power s using Nat.strong_induction_on generalizing s d with
  | h n ih =>
    rcases first good binary d with h|⟨k,lt,h,i,fire⟩
    · exact ⟨_,_,.last h⟩
    have a := split_safe good ok lt h i
    have pos : 0 < Schedule.residual (slide s x y k i) := by
      rcases fire with p|p <;> rw [p.2,mul_one] at a <;> omega
    have dec := drop_power fire pos
    have r := reset_spec (fun j => (slide_spec good ok lt.le h j).1) i
    have remain : safe (resetAt (slide s x y k) i) x y (d-k) := by
      intro j; rw [(r j).2]; exact split_safe good ok lt h j
    obtain ⟨t,j,seg⟩ := ih _ (show power (resetAt (slide s x y k) i) < n by omega)
      (fun j => (r j).1) remain rfl
    exact ⟨t,_,.more lt h fire pos seg⟩

theorem playback (seg : Segment x y s d t n) (good : ∀ i, valid (s i)) (ok : safe s x y d) :
    (∀ i, valid (t i)) ∧ (∀ i, Schedule.residual (t i) + d*x i + d*y i = Schedule.residual (s i)) ∧
      power t + n ≤ power s := by
  induction seg with
  | last h =>
    have q := slide_spec good ok le_rfl h
    exact ⟨fun i => (q i).1,fun i => (q i).2,le_rfl⟩
  | @more s d k i t j lt h fire pos _ ih =>
    have r := reset_spec (fun j => (slide_spec good ok lt.le h j).1) i
    have remain : safe (resetAt (slide s x y k) i) x y (d-k) := by
      intro j; rw [(r j).2]; exact split_safe good ok lt h j
    obtain ⟨v,eq,b⟩ := ih (fun j => (r j).1) remain
    have dec := drop_power fire pos
    refine ⟨v,fun e => ?_,by omega⟩
    have a := eq e
    rw [(r e).2,Nat.sub_mul,Nat.sub_mul] at a
    have c := (slide_spec good ok lt.le h e).2
    have := Nat.mul_le_mul_right (x e) lt.le
    have := Nat.mul_le_mul_right (y e) lt.le
    omega

end Papers.Graph.Growth
