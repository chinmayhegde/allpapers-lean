import Papers.LowRank.Likelihood
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module
import Mathlib.Data.Real.StarOrdered

open Matrix
open scoped Kronecker Matrix.L2OpNorm
namespace Papers.LowRank
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

omit [DecidableEq ι] in
theorem psd_scale {A : Mat} (h : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_smul, h.1, star_trivial]
  · rw [smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (h.2 _)

omit [DecidableEq ι] in
theorem psd_tensor {A B : Mat} (h : A.PosSemidef) (k : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  obtain ⟨X,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  obtain ⟨Y,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp k
  have he : Xᴴ ⊗ₖ Yᴴ = (X ⊗ₖ Y)ᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp
  rw [mul_kronecker_mul,he]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq ι] in
theorem tensor_mono {A B : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (B-A).PosSemidef) : (B ⊗ₖ B - A ⊗ₖ A).PosSemidef := by
  convert (psd_tensor h hb).add (psd_tensor ha h) using 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [sub_apply,add_apply,kronecker_apply]
  ring

/-- Completing squares avoids simultaneous diagonalization. -/
theorem inverse_window {A : Mat} {a b : ℝ} (hp : A.PosDef) (ha : 0 < a) (hb : 0 < b)
    (lo : (A - a • 1).PosSemidef) (hi : (b • 1 - A).PosSemidef) :
    (A⁻¹ - b⁻¹ • 1).PosSemidef ∧ (a⁻¹ • 1 - A⁻¹).PosSemidef := by
  have h := hp.inv.isHermitian
  have e := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  constructor
  · have p := (hp.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - b⁻¹ • 1)).add
      (psd_scale hi (sq_nonneg b⁻¹))
    rw [conjTranspose_sub, h, conjTranspose_smul, star_trivial, conjTranspose_one,
      sub_mul, e, Matrix.smul_mul, one_mul, sub_mul, one_mul, Matrix.smul_mul,
      mul_sub, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
      Matrix.mul_smul, mul_one, smul_sub, smul_smul, smul_sub, smul_smul, show b⁻¹^2*b = b⁻¹ by field_simp; ring] at p
    convert p using 1
    module
  · have p := (lo.conjTranspose_mul_mul_same A⁻¹).add
      (psd_scale (posSemidef_conjTranspose_mul_self (1 - a • A⁻¹)) (inv_pos.mpr ha).le)
    rw [h, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial, h,
      mul_sub, e, Matrix.mul_smul, mul_one, sub_mul, one_mul, Matrix.smul_mul,
      sub_mul, one_mul, Matrix.smul_mul, mul_sub, mul_one, Matrix.mul_smul] at p
    convert p using 1
    simp only [smul_sub,inv_smul_smul₀ ha.ne']
    module

def information (A : Mat) := A⁻¹ ⊗ₖ A⁻¹

theorem information_bounds {A : Mat} {a b : ℝ} (hp : A.PosDef) (ha : 0 < a) (hb : 0 < b)
    (lo : (A - a • 1).PosSemidef) (hi : (b • 1 - A).PosSemidef) :
    (information A - (1/b^2) • 1).PosSemidef ∧
    ((1/a^2) • 1 - information A).PosSemidef := by
  obtain ⟨l,u⟩ := inverse_window hp ha hb lo hi
  have h := hp.inv.posSemidef
  have p := tensor_mono (psd_scale .one (inv_pos.mpr hb).le) h l
  have q := tensor_mono h (psd_scale .one (inv_pos.mpr ha).le) u
  simpa only [information, smul_kronecker, kronecker_smul, one_kronecker_one,
    smul_smul, ← sq, one_div, inv_pow] using And.intro p q

/-- Entries of the derivative of the score in arbitrary precision directions. -/
theorem information_action (A D : Mat) (hp : A.PosDef) (i j : ι) :
    (A⁻¹ * D * A⁻¹) i j = (information A *ᵥ (fun k => D k.1 k.2)) (i,j) := by
  have h (l : ι) : A⁻¹ l j = A⁻¹ j l := by
    simpa using congrArg (fun B : Mat => B j l) hp.inv.isHermitian.eq
  simp only [information, mul_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    kronecker_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [h l]; ring

end
end Papers.LowRank
