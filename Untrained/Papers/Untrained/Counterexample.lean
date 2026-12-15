import Papers.Embedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Papers.Graph Papers.Embedding
open scoped InnerProductSpace
namespace Papers.Untrained
noncomputable section
def sumRow : Vec (Fin 2) →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1
  map_add' := by intro x y; simp; ring
  map_smul' := by intro c x; simp [mul_add]

def axis := {x : Vec (Fin 2) | x 1 = 0}

/-- Corollary 2 fails for the full ambient gradient, even on one line. -/
theorem ambient_fails :
    REC sumRow axis 0.1 ∧ ∃ h ∈ axis, 0.1*‖h‖ < ‖h-LinearMap.adjoint sumRow (sumRow h)‖ := by
  constructor
  · intro x hx y hy
    change x 1 = 0 at hx
    change y 1 = 0 at hy
    simp [sumRow,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,hx,hy,Real.norm_eq_abs]
    constructor <;> nlinarith [sq_nonneg (x 0-y 0)]
  let e := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
  let f := EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1
  refine ⟨e,by simp [axis,e,EuclideanSpace.single_apply],?_⟩
  have a := real_inner_le_norm (-f) (e - LinearMap.adjoint sumRow (sumRow e))
  rw [inner_neg_left,inner_sub_right,LinearMap.adjoint_inner_right,norm_neg] at a
  have h : (1:ℝ) ≤ ‖e - LinearMap.adjoint sumRow (sumRow e)‖ := by
    simpa [e,f,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,sumRow] using a
  exact lt_of_lt_of_le (by simp [e]; norm_num) h
end
end Papers.Untrained
