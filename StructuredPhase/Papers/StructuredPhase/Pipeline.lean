import Papers.StructuredPhase.Entries
import Papers.StructuredPhase.Families

open Papers.Graph Papers.Graph.Normal Papers.Phase Papers.Embedding MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Papers.StructuredPhase

/-- At the threshold used before (32), take one active block with 16
equal coefficients 1/4. Its population marginal is 9/2, below 5. -/
theorem threshold_failure :
    let b : ℝ := 16
    let t : ℝ := 1 / Real.sqrt b
    let d : ℝ := 1+2*(1/4)^2
    Real.sqrt b * t = 1 ∧ Real.sqrt (b*d^2) < Real.sqrt b*(1-t)+2 ∧
      Real.sqrt (b*d^2) < Real.sqrt b+1 := by
  have h : Real.sqrt 16 = 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 16),Real.sqrt_nonneg 16]
  dsimp only
  rw [h]
  refine ⟨by norm_num,?_,?_⟩ <;>
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

variable {V : Type} [Fintype V] [DecidableEq V] {m s p : ℕ}
  {D : Finset (Finset V)} {S : Finset V} {x : Vec V} {a : ℝ}

omit [DecidableEq V] in
theorem run_exists {M : Finset (Submodule ℝ (Vec V))} (A : Vec V →ₗ[ℝ] Vec (Fin m))
    (y : Vec (Fin m)) {z : Vec V} (hz : z ∈ InModel M) (length : ℕ → ℕ) :
    ∃ v : ℕ → Vec V, v 0 = z ∧ ∀ i, RoundAt (length i + 1) A M y (v i) (v (i+1)) := by
  let next (i : ℕ) (v : InModel M) : InModel M :=
    ⟨(feasible_round A y v.property (length i)).choose,
      (feasible_round A y v.property (length i)).choose_spec.2⟩
  let run : ℕ → InModel M := Nat.rec ⟨z,hz⟩ next
  exact ⟨fun i => (run i).val,rfl,fun i => (feasible_round A y (run i).property (length i)).choose_spec.1⟩

def Success (D : Finset (Finset V)) (p : ℕ) (r : Fin m → V → ℝ) (x : Vec V) :=
  ∀ z, Init D p r (amplitudes r x) z →
    phaseDist z x ≤ radius*‖x‖ ∧
    ∀ v : ℕ → Vec V, v 0 = z →
      (∀ j, Round (matrix r) (spaces D) (amplitudes r x) (v j) (v (j+1))) →
      ∀ j, phaseDist (v j) x ≤ (0.85:ℝ)^j * phaseDist z x ∧
        phaseDist (v (j+1)) x ≤ 0.85*phaseDist (v j) x

theorem pipeline (hs : S ∈ D) (size : ∀ T ∈ D, T.card = s)
    (pos : 0 < s) (hx : x ∈ coord S) (hn : 0 < ‖x‖)
    (hm : 0 < m) (ha : 0 < a) (hb : a ≤ 1) (small : 18*a ≤ radius^2)
    (choice : p = 1 ∨ p = 2) {u : ℝ≥0∞}
    (tailBound : ∀ i j, iid V m {r |
      a*‖x‖^2/(4*s) < |entry r (amplitudes r x) i j - center x i j|} ≤ u) :
    iid V m {r | ¬Success D p r x} ≤
      ((Fintype.card V:ℝ≥0∞)^2*u + 2*rate m a) + penalty m s (spaces D).card := by
  have moment : iid V m {r | ¬Moments D p s x a r} ≤ (Fintype.card V:ℝ≥0∞)^2*u := by
    let test := fun ij : V × V => fun r : Fin m → V → ℝ =>
      |entry r (amplitudes r x) ij.1 ij.2 - center x ij.1 ij.2| ≤ a*‖x‖^2/(4*s)
    apply le_trans (combine (univ : Finset (V × V)) test (fun _ => u)
      (fun ij _ => by simpa only [test,not_le] using tailBound ij.1 ij.2)
      (fun r h => entries_suffice size pos ha hb (fun i j => h (i,j) (mem_univ _)) choice))
    simp [sq]
  have i := (init_probability hs size pos hx hn hm ha hb p).trans (add_le_add moment le_rfl)
  have d := gaussian_descent hm (dims size) (included hs hx)
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add i d))
  apply measure_mono
  intro r bad
  by_contra outside
  apply bad
  intro z init
  have err : phaseDist z x ^ 2 ≤ 18*a*‖x‖^2 :=
    le_of_not_gt fun h => outside (Or.inl ⟨z,init,h⟩)
  have h : phaseDist z x ≤ radius*‖x‖ := by
    apply le_of_sq_le_sq _ (by unfold radius; positivity)
    rw [mul_pow]
    exact err.trans (mul_le_mul_of_nonneg_right small (sq_nonneg _))
  have descent : Descent (matrix r) (spaces D) x := not_not.mp fun e => outside (Or.inr e)
  obtain ⟨T,w,top,lead,rfl⟩ := init
  refine ⟨h,?_⟩
  rintro v rfl' steps j
  have start : v 0 ∈ InModel (spaces D) := by
    rw [rfl']
    exact included top.1 ((coord T).smul_mem _ lead.mem)
  have b := (descent v start (by rwa [rfl']) steps j).2
  rwa [rfl'] at b

end Papers.StructuredPhase
