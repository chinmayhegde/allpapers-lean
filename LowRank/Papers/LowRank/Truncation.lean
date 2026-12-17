import Papers.LowRank.Main
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace
open Finset Module
namespace Papers.LowRank
noncomputable section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Columns in a right singular basis, with the Frobenius inner product. -/
abbrev Columns (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] :=
  PiLp 2 (fun _ : ι => E)

def weight (K : Submodule ℝ E) (x : E) : ℝ := ‖K.orthogonalProjection x‖ ^ 2

theorem project_le (K : Submodule ℝ E) (x : E) : ‖K.orthogonalProjection x‖ ≤ ‖x‖ := by
  simpa using K.orthogonalProjection.le_of_opNorm_le K.orthogonalProjection_norm_le x

theorem weight_sum (K : Submodule ℝ E) (u : OrthonormalBasis ι ℝ E) :
    ∑ i, weight K (u i) = (finrank ℝ K : ℝ) := by
  let v := stdOrthonormalBasis ℝ K
  unfold weight
  simp_rw [← v.sum_sq_norm_inner, Submodule.inner_orthogonalProjection_eq_of_mem_left]
  rw [sum_comm]
  have h (j) : ∑ i, ‖⟪(v j : E), u i⟫_ℝ‖ ^ 2 = 1 := by
    simp_rw [real_inner_comm _ (v j : E)]
    rw [u.sum_sq_norm_inner]
    exact (congrArg (fun a : ℝ => a^2) (v.orthonormal.1 j)).trans (one_pow _)
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem head_loss (K : Submodule ℝ E) {u y : E} (hu : ‖u‖ = 1) (hy : y ∈ K)
    {s a : ℝ} (hs : a ≤ s^2) : a * (1 - weight K u) ≤ ‖s • u - y‖^2 := by
  have h := sq_nonneg ‖s • K.orthogonalProjection u - (⟨y,hy⟩ : K)‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, Submodule.inner_orthogonalProjection_eq_of_mem_right] at h
  change 0 ≤ s^2 * ‖K.orthogonalProjection u‖^2 - 2*(s*⟪u,y⟫_ℝ) + ‖y‖^2 at h
  have hw : weight K u ≤ 1 := by
    simpa [weight,hu] using pow_le_pow_left₀ (norm_nonneg _) (project_le K u) 2
  refine (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hw)).trans ?_
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, real_inner_smul_left]
  unfold weight
  linarith only [h]

/-- The tail may first be projected onto any joint space containing the target. -/
theorem tail_loss (K : Submodule ℝ E) {x y u : E} (hy : y ∈ K)
    {s t c : ℝ} (hc : 0 ≤ c) (hs : s^2 ≤ t)
    (hx : K.orthogonalProjection x = s • K.orthogonalProjection u) :
    c * (‖y‖^2 - ‖x-y‖^2) ≤ c^2 * ‖x-y‖^2 + (c+1) * t * weight K u := by
  let p := K.orthogonalProjection x
  let z : K := ⟨y,hy⟩
  have hp : ‖p‖^2 ≤ t * weight K u := by
    unfold p weight
    rw [hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have hd : ‖p-z‖^2 ≤ ‖x-y‖^2 := by
    have h := project_le K (x-y)
    rw [map_sub, Submodule.orthogonalProjection_mem_subspace_eq_self (⟨y,hy⟩ : K)] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h := sq_nonneg ‖(c+1) • p - c • z‖
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at h
  rw [norm_sub_sq_real] at hd
  change c * (‖z‖^2 - _) ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left hd (show 0 ≤ c^2+c by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ c+1 by positivity)]

end
end Papers.LowRank
