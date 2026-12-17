import Papers.LowRank.LocalStep

open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

omit [DecidableEq V] in
theorem gram_trace (A : Mat) : (A*Aᴴ).trace = ‖columns A‖^2 := by
  simp only [trace,diag_apply,mul_apply]
  rw [Finset.sum_comm,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [columns,Real.norm_eq_abs,sq]

def rotate (R : Mat) : Columns V E →ₗ[ℝ] Columns V E where
  toFun x := fun i => ∑ j, R j i • x j
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    apply PiLp.ext
    intro i
    simp [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

omit [DecidableEq V] in
theorem rotate_columns (R A : Mat) : rotate R (columns A) = columns (A*R) := by
  ext i j
  let p : E →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : V => ℝ) j
  change p (∑ k, R k i • columns A k) = (A*R) j i
  rw [map_sum, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem rotate_norm {R : Mat} (hr : R * Rᴴ = 1) (x : Columns V E) :
    ‖rotate R x‖ = ‖x‖ := by
  let A : Mat := Matrix.of fun i j => x j i
  have e : x = columns A := rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [e,rotate_columns,← gram_trace,← gram_trace,conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc R,hr,one_mul]

omit [DecidableEq V] in
theorem rotate_mem (R : Mat) (x : Columns V E) (i : V) :
    rotate R x i ∈ col x :=
  Submodule.sum_mem _ fun j _ => (col x).smul_mem _ (col_mem x j)

omit [DecidableEq V] in
theorem rotate_project (R : Mat) (J : Submodule ℝ E) (x : Columns V E) :
    rotate R (compress J x) = compress J (rotate R x) := by
  apply PiLp.ext
  intro i
  change (∑ j, R j i • (J.orthogonalProjection (x j) : E)) =
    (J.orthogonalProjection (∑ j, R j i • x j) : E)
  rw [map_sum,Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

end
end Papers.LowRank
