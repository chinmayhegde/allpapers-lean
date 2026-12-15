import Papers.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A smooth one-parameter generator in three dimensions with a trapping projection. -/
open scoped InnerProductSpace
namespace Papers.GAN.Curve
noncomputable section

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
def e : Ambient := EuclideanSpace.basisFun (Fin 3) ℝ 0
def f : Ambient := EuclideanSpace.basisFun (Fin 3) ℝ 1

theorem unit_e : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 _
theorem unit_f : ‖f‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 _
theorem perp : ⟪e,f⟫_ℝ = 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (show (0 : Fin 3) ≠ 1 by decide)

def arc (r s : ℝ) : Ambient :=
  (r*s*(2*s-1)) • e + (r*s*(1-(2*s-1)^2)) • f

def generator (r t : ℝ) : Ambient := arc r ((Real.sin t + 1)/2)
def target (r : ℝ) := r • e

theorem smooth (r : ℝ) : Differentiable ℝ (generator r) := by
  unfold generator arc
  fun_prop

theorem range_eq (r : ℝ) :
    Set.range (generator r) = arc r '' Set.Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩,
      show arc r ((Real.sin t+1)/2) = _ from rfl⟩
  · rintro ⟨s, ⟨hs, ht⟩, rfl⟩
    obtain ⟨t, he⟩ := show 2*s-1 ∈ Set.range Real.sin by
      rw [Real.range_sin]; constructor <;> linarith
    exact ⟨t, by unfold generator; rw [he, show (2*s-1+1)/2=s by ring]⟩

theorem closed (r : ℝ) : IsClosed (Set.range (generator r)) := by
  rw [range_eq]
  exact (isCompact_Icc.image (by unfold arc; fun_prop : Continuous (arc r))).isClosed

theorem init (r : ℝ) : 0 ∈ Set.range (generator r) := by
  rw [range_eq]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [arc]⟩

theorem hit (r : ℝ) : target r ∈ Set.range (generator r) := by
  rw [range_eq]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [arc,target]⟩

theorem norm_arc (r s : ℝ) :
    ‖arc r s‖^2 = (r*s)^2 * ((2*s-1)^2 + (1-(2*s-1)^2)^2) := by
  rw [arc, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, perp,
    norm_smul, norm_smul, unit_e, unit_f, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs]
  ring

theorem bounded {r : ℝ} (hr : 0 < r) {v : Ambient}
    (hv : v ∈ Set.range (generator r)) : ‖v‖ ≤ r := by
  rw [range_eq] at hv
  obtain ⟨s, ⟨hs,ht⟩, rfl⟩ := hv
  have h : (2*s-1)^2 ≤ 1 := by nlinarith
  have h1 : (2*s-1)^2 + (1-(2*s-1)^2)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (2*s-1)) (sub_nonneg.mpr h)]
  have h2 : ‖arc r s‖^2 ≤ r^2 := by
    rw [norm_arc]
    exact (mul_le_of_le_one_right (sq_nonneg _) h1).trans
      (pow_le_pow_left₀ (mul_nonneg hr.le hs) (mul_le_of_le_one_right hr.le ht) 2)
  nlinarith

/-- Every point close enough to zero in the forward half space has zero as
its unique projection onto the entire range. -/
theorem trapped {r : ℝ} (hr : 0 < r) {w v : Ambient}
    (hw : ‖w‖ ≤ r/32) (he : 0 ≤ ⟪e,w⟫_ℝ)
    (hv : v ∈ Set.range (generator r)) (best : ‖v-w‖ ≤ ‖0-w‖) : v = 0 := by
  rw [range_eq] at hv
  obtain ⟨s, ⟨hs,ht⟩, rfl⟩ := hv
  by_cases hz : s = 0
  · simp [hz,arc]
  have hpos : 0 < (r*s)^2 := pow_pos (mul_pos hr (lt_of_le_of_ne hs (Ne.symm hz))) 2
  have lo : (r*s)^2 * (3/4) ≤ ‖arc r s‖^2 := by
    rw [norm_arc]
    apply mul_le_mul_of_nonneg_left _ hpos.le
    nlinarith [sq_nonneg ((2*s-1)^2-1/2)]
  have he' : ⟪e,w⟫_ℝ ≤ r/32 := (real_inner_le_norm e w).trans (by rw [unit_e, one_mul]; exact hw)
  have hf' : ⟪f,w⟫_ℝ ≤ r/32 := (real_inner_le_norm f w).trans (by rw [unit_f, one_mul]; exact hw)
  have cross : ⟪arc r s,w⟫_ℝ ≤ 6*(r*s)^2/32 := by
    rw [arc, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have m : 0 ≤ r*s*(1-(2*s-1)^2) :=
      mul_nonneg (mul_nonneg hr.le hs) (by nlinarith)
    nlinarith only [mul_nonneg (mul_nonneg hr.le hs) he,
      mul_le_mul_of_nonneg_left he' (show 0 ≤ r*s^2 by positivity),
      mul_le_mul_of_nonneg_left hf' m, show 0 ≤ r^2*s^3 by positivity]
  have d := pow_le_pow_left₀ (norm_nonneg _) best 2
  rw [zero_sub, norm_neg, norm_sub_sq_real] at d
  linarith only [cross,lo,d,hpos]
end
end Papers.GAN.Curve
