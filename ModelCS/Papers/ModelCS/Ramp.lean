import Papers.Embedding

open MeasureTheory Module Real Metric Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.ModelCS
noncomputable section
variable {V I : Type} [Fintype V] {n k : ℕ}

/-- The large expansion tail needs a different tilt. This keeps quadratic
decay in the norm threshold even when the allowed expansion is unbounded. -/
theorem upper_tilt {a : ℝ} (ha : 2 ≤ a) :
    moment (1/8) ((1+a/2)^2) ≤ exp (-((a/2)^2/32)) := by
  apply moment_le_rate (by norm_num)
  · nlinarith [sq_nonneg a]
  have h : 6/5 ≤ 1 + (1/8*(1+a/2)^2 - (a/2)^2/32) := by nlinarith
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

theorem large (hn : 0 < n) {a : ℝ} (ha : 2 ≤ a)
    (S : Submodule ℝ (Vec V)) (dim : finrank ℝ S ≤ k) :
    iid V n {r | ¬∀ x ∈ S, ‖matrix r x‖ ≤ (1+a)*‖x‖} ≤ risk n k a := by
  obtain ⟨T,num,unit,cover⟩ := net S
  let test := fun (y : S) (r : Fin n → V → ℝ) => ‖matrix r y‖ ≤ 1+a/2
  have h : ∀ y ∈ T, iid V n {r | ¬test y r} ≤ 2*rate n (a/2) := by
    intro y hy
    rw [two_mul]
    apply le_trans _ ((direction hn y.val (unit y hy) (by norm_num) (upper_tilt ha)).trans
      le_add_self)
    apply measure_mono
    intro r bad
    have h : 1+a/2 < ‖matrix r y‖ := not_le.mp bad
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) h.le 2))
  apply le_trans (combine T test (fun _ => 2*rate n (a/2)) h ?_)
  · rw [Finset.sum_const,nsmul_eq_mul]
    have sz := num.trans (Nat.pow_le_pow_right (by decide : 0 < 40000) dim)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by simp)
  intro r ok x hx
  by_cases eq : x = 0
  · simp [eq]
  let A := (matrix r).comp S.subtype
  letI : ProperSpace S := FiniteDimensional.proper ℝ S
  have ne : (sphere (0:S) 1).Nonempty :=
    ⟨‖(⟨x,hx⟩ : S)‖⁻¹ • (⟨x,hx⟩ : S),by
      simp [norm_smul,Real.norm_eq_abs,(norm_pos_iff.mpr eq).ne',eq]⟩
  obtain ⟨z,hz,mx⟩ := (isCompact_sphere (0:S) 1).exists_isMaxOn ne
    A.continuous_of_finiteDimensional.norm.continuousOn
  have op (v : S) : ‖A v‖ ≤ ‖v‖*‖A z‖ := by
    by_cases e : v = 0
    · simp [e]
    have hv := norm_pos_iff.mpr e
    have q := mx (show ‖v‖⁻¹ • v ∈ sphere (0:S) 1 by simp [norm_smul,Real.norm_eq_abs,hv.ne']; exact inv_mul_cancel₀ hv.ne')
    change ‖A (‖v‖⁻¹ • v)‖ ≤ ‖A z‖ at q
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at q
    exact (inv_mul_le_iff₀ hv).mp q
  obtain ⟨y,hy,d⟩ := cover z (by simpa using hz)
  rw [dist_eq_norm] at d
  have b := (op (z-y)).trans (mul_le_mul_of_nonneg_right d.le (norm_nonneg _))
  rw [map_sub] at b
  have c : ‖A y‖ ≤ 1+a/2 := ok y hy
  have l : ‖A z‖ ≤ 1+a := by linarith [norm_sub_norm_le (A z) (A y)]
  rw [mul_comm]
  exact (op ⟨x,hx⟩).trans (mul_le_mul_of_nonneg_left l (norm_nonneg _))

theorem expansion (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (S : Submodule ℝ (Vec V)) (dim : finrank ℝ S ≤ k) :
    iid V n {r | ¬∀ x ∈ S, ‖matrix r x‖ ≤ (1+a)*‖x‖} ≤ risk n k a := by
  rcases le_total a 2 with h|h
  · apply le_trans _ (ose hn ha h S dim)
    apply measure_mono
    intro r bad good
    apply bad
    intro x hx
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (good x hx).2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  exact large hn h S dim

/-- Gaussian level-dependent RAmP (Theorem 2). Set a j = j^r √(1+ε) - 1.
The j-th threshold uses the number of residual spaces on that level only. -/
theorem ramp {J : Type} (hn : 0 < n) (levels : Finset J)
    (P : J → Finset I) (S : J → I → Submodule ℝ (Vec V))
    (dim : ∀ j ∈ levels, ∀ i ∈ P j, finrank ℝ (S j i) ≤ k)
    (a : J → ℝ) (ha : ∀ j ∈ levels, 0 < a j) {ε : ℝ} (he : 0 < ε)
    (size : ∀ j ∈ levels, 128 * log (((P j).card:ℝ)*40000^k*2 / ε) / (a j)^2 ≤ n) :
    iid V n {r | ¬∀ j ∈ levels, ∀ i ∈ P j, ∀ x ∈ S j i, ‖matrix r x‖ ≤ (1+a j)*‖x‖} ≤
      levels.card * ENNReal.ofReal ε := by
  let test := fun j i (r : Fin n → V → ℝ) => ∀ x ∈ S j i, ‖matrix r x‖ ≤ (1+a j)*‖x‖
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply combine levels (fun j r => ∀ i ∈ P j, test j i r) _ _ (fun _ h => h)
  intro j hj
  apply le_trans _ (threshold he (ha j hj) (size j hj))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact combine (P j) (test j) _ (fun i hi => expansion hn (ha j hj) _ (dim j hj i hi))
    (fun _ h => h)
end
end Papers.ModelCS
