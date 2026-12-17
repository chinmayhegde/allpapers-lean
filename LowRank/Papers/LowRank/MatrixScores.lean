import Papers.LowRank.Scores
import Papers.LowRank.Segment

open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

def columns : Mat →ₗ[ℝ] Columns V E where
  toFun A := fun i j => A j i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def dim (A : Mat) := finrank ℝ (col (columns A))

theorem column_action (A : Mat) (x : E) :
    ∑ i, ‖⟪x,columns A i⟫_ℝ‖^2 = ‖Aᴴ.toEuclideanLin x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  have eq : ⟪x,columns A i⟫_ℝ = Aᴴ.toEuclideanLin x i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,columns,toEuclideanLin_apply,
      dotProduct,mulVec]
  rw [eq]

theorem column_bound (A : Mat) (x : E) :
    ∑ i, ‖⟪x,columns A i⟫_ℝ‖^2 ≤ ‖A‖^2*‖x‖^2 := by
  rw [column_action, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((l2_opNorm_mulVec Aᴴ x).trans_eq
    (by rw [l2_opNorm_conjTranspose])) _

theorem rank_frobenius (A : Mat) :
    ‖columns A‖ ≤ Real.sqrt (dim A)*‖A‖ := by
  let J := col (columns A)
  have eq : compress J (columns A) = columns A := by
    apply PiLp.ext
    intro i
    exact Submodule.orthogonalProjection_eq_self_iff.mpr (col_mem _ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h := projected_score (columns A) J (column_bound A)
  rwa [eq] at h

theorem spectral_frobenius (A : Mat) : ‖A‖ ≤ ‖columns A‖ := by
  rw [← l2_opNorm_conjTranspose A,cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro x hx
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖Aᴴ.toEuclideanLin x‖^2 ≤ _
  rw [← column_action,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [hx] using norm_inner_le_norm (𝕜 := ℝ) x (columns A i)) _

theorem matrix_score (G X Z U : Mat) {r : ℕ} {c p n : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hn : 0 < n)
    (hx : dim X ≤ r) (hz : dim Z ≤ r) (hu : dim U ≤ r)
    (bound : ‖G‖ ≤ c*Real.sqrt (p/n)) :
    ‖compress (joint (columns X) (columns Z) (columns U)) (columns G)‖ ≤
      Real.sqrt 3*c*Real.sqrt (r*p/n) := by
  refine covariance_score _ _ _ _ hc hp hn hx hz hu ?_
  intro v
  exact (column_bound G v).trans (by gcongr)

end
end Papers.LowRank
