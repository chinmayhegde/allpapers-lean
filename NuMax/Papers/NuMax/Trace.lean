import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trace objective and the closed positive cone, in coordinate-free form. -/
noncomputable section
open scoped InnerProductSpace
open Module
namespace Papers.NuMax
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SymmOp (P : E →L[ℝ] E) : Prop := ∀ x y, ⟪x, P y⟫_ℝ = ⟪P x, y⟫_ℝ

def PSD (P : E →L[ℝ] E) : Prop := SymmOp P ∧ ∀ x, 0 ≤ ⟪x, P x⟫_ℝ

def cost (P : E →L[ℝ] E) : ℝ := LinearMap.trace ℝ E P.toLinearMap

theorem PSD.null {P : E →L[ℝ] E} (hp : PSD P) {x : E}
    (hz : ⟪x, P x⟫_ℝ = 0) : P x = 0 := by
  by_contra hx
  have hn : ⟪P x, P x⟫_ℝ ≠ 0 := mt inner_self_eq_zero.mp hx
  let t := -(⟪P x, P (P x)⟫_ℝ + 1) / (2 * ⟪P x, P x⟫_ℝ)
  have ht : t * (2 * ⟪P x, P x⟫_ℝ) = -(⟪P x, P (P x)⟫_ℝ + 1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have h := hp.2 (P x + t • x)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hp.1 x (P x), hz, mul_zero, add_zero] at h
  linarith

theorem psd_closed : IsClosed {P : E →L[ℝ] E | PSD P} := by
  simp only [PSD, SymmOp, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    (isClosed_iInter fun x => ?_)
  · exact isClosed_eq (continuous_const.inner (continuous_id.clm_apply continuous_const))
      ((continuous_id.clm_apply continuous_const).inner continuous_const)
  · exact isClosed_le continuous_const (continuous_const.inner
      (continuous_id.clm_apply continuous_const))

theorem PSD.scale {P : E →L[ℝ] E} (hp : PSD P) {t : ℝ} (ht : 0 ≤ t) : PSD (t • P) := by
  constructor
  · intro x y
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hp.1 x y]
  · intro x
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_right]
    exact mul_nonneg ht (hp.2 x)

theorem cost_scale (P : E →L[ℝ] E) (t : ℝ) : cost (t • P) = t * cost P := by
  change LinearMap.trace ℝ E (t • P.toLinearMap) = _
  rw [map_smul, smul_eq_mul]; rfl

variable [FiniteDimensional ℝ E]

theorem cost_sum (P : E →L[ℝ] E) :
    cost P = ∑ i, ⟪stdOrthonormalBasis ℝ E i, P (stdOrthonormalBasis ℝ E i)⟫_ℝ := by
  rw [cost, LinearMap.trace_eq_matrix_trace ℝ (stdOrthonormalBasis ℝ E).toBasis,
    Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  rfl

theorem cost_continuous : Continuous (cost (E := E)) := by
  simp_rw [funext (cost_sum (E := E))]
  exact continuous_finset_sum _ fun _ _ =>
    continuous_const.inner (continuous_id.clm_apply continuous_const)

theorem PSD.nonneg {P : E →L[ℝ] E} (h : PSD P) : 0 ≤ cost P := by
  rw [cost_sum]
  exact Finset.sum_nonneg fun _ _ => h.2 _

theorem PSD.zero_of_cost {P : E →L[ℝ] E} (h : PSD P) (hc : cost P = 0) : P = 0 := by
  rw [cost_sum] at hc
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => h.2 _)).mp hc
  have hm : P.toLinearMap = 0 := by
    apply (stdOrthonormalBasis ℝ E).toBasis.ext
    intro i
    exact h.null (hz i (Finset.mem_univ i))
  ext x
  exact DFunLike.congr_fun hm x

/-- A uniform trace lower bound follows by minimizing on the unit sphere.
The empty sphere case also covers zero-dimensional data. -/
theorem cost_coercive (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ a : ℝ, 0 < a ∧ ∀ P : E →L[ℝ] E, PSD P → a * ‖P‖ ≤ cost P := by
  let S := Metric.sphere (0 : E →L[ℝ] E) 1 ∩ {P | PSD P}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right psd_closed
  obtain ⟨a, ha, hm⟩ : ∃ a : ℝ, 0 < a ∧ ∀ P ∈ S, a ≤ cost P := by
    by_cases hn : S.Nonempty
    · obtain ⟨Q, hq, hmin⟩ := hS.exists_isMinOn hn cost_continuous.continuousOn
      refine ⟨cost Q, lt_of_le_of_ne (PSD.nonneg hq.2) ?_, fun _ h => hmin h⟩
      intro heq
      have hz := PSD.zero_of_cost hq.2 heq.symm
      have hs := hq.1
      simp [hz] at hs
    · exact ⟨1, one_pos, fun P hp => (hn ⟨P, hp⟩).elim⟩
  refine ⟨a, ha, fun P hp => ?_⟩
  by_cases hz : P = 0
  · simpa [hz] using hp.nonneg
  have hn := norm_pos_iff.mpr hz
  have hu : ‖P‖⁻¹ • P ∈ S := by
    refine ⟨?_, hp.scale (inv_pos.mpr hn).le⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hz
  have hlo := hm _ hu
  rw [cost_scale, inv_mul_eq_div] at hlo
  exact (le_div_iff₀ hn).mp hlo
end Papers.NuMax
