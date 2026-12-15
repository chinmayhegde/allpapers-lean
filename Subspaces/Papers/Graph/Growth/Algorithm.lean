import Papers.Graph.Growth.Prune
namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [DecidableEq V] {z : Ends E V} {s A : Finset V}
  {l : List E} {g n : ℕ} {u v : V} {f : E} {p : V → ℝ} {w : E → ℝ}

structure Valid (p : V → ℝ) (w : E → ℝ) (A : Finset V) : Prop where
  pos : ∀ x, 0 ≤ p x
  cost : ∀ e, 0 ≤ w e
  sleep : ∀ x, x ∉ A → p x = 0

theorem expire (h : Valid p w A) (eq : p v = 0) : Valid p w (A.erase v) := by
  refine ⟨h.pos,h.cost,fun x hx => ?_⟩
  by_cases a : x = v
  · rwa [a]
  exact h.sleep x (by simpa [a] using hx)

theorem contract (h : Valid p w A) (hu : u ∈ A) (ne : u ≠ v) :
    Valid (pool p u v) w (A.erase v) := by
  refine ⟨fun x => ?_,h.cost,fun x hx => ?_⟩
  · by_cases a : x = v
    · simp [a,pool,ne.symm]
    simp only [pool,a,ite_false,sub_zero]
    split <;> first | exact add_nonneg (h.pos _) (h.pos _) | simpa using h.pos x
  by_cases a : x = v
  · simp [a,pool,ne.symm]
  have no : x ∉ A := by simpa [a] using hx
  have b : x ≠ u := by rintro rfl; contradiction
  simp [pool,a,b,h.sleep x no]

/-- A legal jump cannot pass a constraint. The next operation must
exhibit a tight constraint, forcing the jump to be maximal. -/
def Jump (z : Ends E V) (p : V → ℝ) (w : E → ℝ) (A : Finset V) (d : ℝ) :=
  0 ≤ d ∧ Valid (sub p (lit A) d) (sub w (rate z A) d) A

/-- A trace includes the reverse pruning pass in the merge constructor.
Edge IDs survive contraction. Internal edges have rate zero. -/
inductive Run (g : ℕ) : Ends E V → (V → ℝ) → (E → ℝ) → Finset V →
    Finset V → List E → ℕ → Prop
  | stop {z p w} {A : Finset V} : A.card = g → Run g z p w A A [] 0
  | drop {z p w} {A : Finset V} {d x s l n} : g < A.card → Jump z p w A d →
      x ∈ A → sub p (lit A) d x = 0 →
      Run g z (sub p (lit A) d) (sub w (rate z A) d) (A.erase x) s l n →
      Run g z p w A s l (n+1)
  | join {z p w} {A : Finset V} {d x y e s l n} : g < A.card → Jump z p w A d →
      x ∈ A → x ≠ y → Arc z e x y → sub w (rate z A) d e = 0 →
      Run g (fuse z x y) (pool (sub p (lit A) d) x y) (sub w (rate z A) d)
        (A.erase y) s l n →
      Run g z p w A (unwind z A x y e s l).1 (unwind z A x y e s l).2 (n+1)

theorem roots (A : Finset V) (z : Ends E V) : Build z A [] A.card := by
  induction A using Finset.induction_on with
  | empty => exact .empty
  | insert x S hx ih => rw [Finset.card_insert_of_not_mem hx]; exact ih.root hx

variable [Fintype V]

theorem correctness (run : Run g z p w A s l n) (init : Valid p w A) :
    Result z g p w A s l := by
  induction run with
  | @stop z p w A eq =>
    refine ⟨eq ▸ roots A z,fun _ hx hn => False.elim (hn hx),?_⟩
    intro t m r _ _
    have zero : loss p A = 0 := Finset.sum_eq_zero fun i hi => init.sleep _ (Finset.mem_sdiff.mp hi).2
    have pos : 0 ≤ sumL m w := by
      clear ‹Cover z t m r›
      induction m with
      | nil => simp
      | cons a b ih => rw [sum_cons]; exact add_nonneg (init.cost a) ih
    have q : 0 ≤ loss p t := Finset.sum_nonneg fun x _ => init.pos x
    rw [zero,sum_nil]; linarith
  | @drop z p w A d x s l n _ jump _ eq _ ih =>
    have r := ih (expire jump.2 eq)
    have t : tidy z A s l := fun y hy off => r.pruned y hy (by simp [off])
    exact ⟨r.built,t,lift_time jump.1 r.built t r.optimal⟩
  | join _ jump hx ne edge eq _ ih =>
    have r := undo ne hx edge eq jump.2.pos jump.2.sleep (ih (contract jump.2 hx ne))
    exact ⟨r.built,r.pruned,lift_time jump.1 r.built r.pruned r.optimal⟩

end
end Papers.Graph.Growth
