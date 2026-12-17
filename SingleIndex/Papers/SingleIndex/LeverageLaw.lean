import Papers.SingleIndex.SampledRows

open Real Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex

/-- Rows of an orthonormal-column matrix, restricted to nonzero rows.
The last identity is exactly ‖Xw‖₂² = ‖w‖₂². -/
structure Frame (I E : Type) [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  x : I → E
  nz : ∀ i, x i ≠ 0
  iso : ∀ w : E, ∑ i, ⟪x i,w⟫^2 = ‖w‖^2

namespace Frame
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Frame I E)

theorem unit (i : I) : ‖F.x i‖ ≤ 1 := by
  have h := single_le_sum (f := fun j => ⟪F.x j,F.x i⟫^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  simp only [F.iso,real_inner_self_eq_norm_sq] at h
  by_contra! ht
  have hsq : 1 < ‖F.x i‖^2 := by nlinarith
  nlinarith only [h,mul_lt_mul_of_pos_right hsq (zero_lt_one.trans hsq)]

variable [FiniteDimensional ℝ E]

/-- Equation (6). Sum Parseval over an orthonormal basis of the domain. -/
theorem trace : ∑ i, ‖F.x i‖^2 = (finrank ℝ E:ℝ) := by
  let e := stdOrthonormalBasis ℝ E
  calc
    _ = ∑ i, ∑ j, ⟪F.x i,e j⟫^2 := by
      refine sum_congr rfl fun i _ => ?_
      have h := e.sum_sq_norm_inner (F.x i)
      simpa only [Real.norm_eq_abs,sq_abs,real_inner_comm _ (F.x i)] using h.symm
    _ = _ := by
      rw [sum_comm]
      simp [F.iso,e.orthonormal.1]

def p (i : I) := ‖F.x i‖^2 / (finrank ℝ E:ℝ)
def row (i : I) := (√(F.p i))⁻¹ • F.x i

variable [Nonempty I]

include F in
theorem dimension : 0 < (finrank ℝ E:ℝ) := by
  rw [← F.trace]
  exact sum_pos (fun i _ => sq_pos_of_pos (norm_pos_iff.mpr (F.nz i))) univ_nonempty

theorem pos (i : I) : 0 < F.p i :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr (F.nz i))) F.dimension

theorem prob : ∑ i, F.p i = 1 := by
  unfold p
  rw [← sum_div,F.trace,div_self F.dimension.ne']

theorem scale (i : I) : √(F.p i) * √(finrank ℝ E:ℝ) = ‖F.x i‖ := by
  rw [← sqrt_mul (F.pos i).le,p,div_mul_cancel₀ _ F.dimension.ne',sqrt_sq (norm_nonneg _)]

theorem row_norm (i : I) : ‖F.row i‖ = √(finrank ℝ E:ℝ) := by
  have h := sqrt_pos.mpr (F.pos i)
  rw [row,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),← F.scale i,
    inv_mul_cancel_left₀ h.ne']

theorem recover (i : I) (w : E) : √(F.p i)*⟪F.row i,w⟫ = ⟪F.x i,w⟫ := by
  rw [row,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr (F.pos i)).ne',one_mul]

def rows : Rows I E where
  p := F.p
  pos := F.pos
  prob := F.prob
  v := F.row
  b := √(finrank ℝ E:ℝ)
  bp := sqrt_pos.mpr F.dimension
  cap i := (F.row_norm i).le
  iso w := by
    rw [← F.iso]
    refine sum_congr rfl fun i _ => ?_
    rw [← F.recover i w,mul_pow,sq_sqrt (F.pos i).le]

theorem window (i : I) : F.rows.q i * F.rows.b ≤ 1 := (F.scale i).trans_le (F.unit i)

end Frame
end Papers.SingleIndex
