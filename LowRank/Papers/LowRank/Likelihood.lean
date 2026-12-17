import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Kronecker

open Matrix Finset Equiv
open scoped Matrix.L2OpNorm Kronecker
namespace Papers.LowRank
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

/-- Only the identity permutation survives one differentiation at I. -/
theorem det_at_one (D : Mat) :
    HasDerivAt (fun t : ℝ => (1 + t • D).det) D.trace 0 := by
  classical
  let f (σ : Perm ι) (i : ι) (t : ℝ) := (1 + t • D : Mat) (σ i) i
  let g (σ : Perm ι) := ∑ i, (∏ j ∈ univ.erase i, f σ j 0) • D (σ i) i
  have h (σ : Perm ι) : HasDerivAt (fun t => ∏ i, f σ i t) (g σ) 0 := by
    apply HasDerivAt.finset_prod
    intro i _
    simpa [f] using (((hasDerivAt_id' (0 : ℝ)).mul_const (D (σ i) i)).const_add
      ((1 : Mat) (σ i) i))
  have hg (σ : Perm ι) (hne : σ ≠ 1) : g σ = 0 := by
    apply sum_eq_zero
    intro i _
    obtain ⟨j,hji,hj⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! he
      apply hne
      ext j
      by_cases hj : j = i
      · subst j
        by_contra hmov
        exact hmov (σ.injective (he _ hmov))
      · exact he _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ j⟩) (by simp [f,one_apply,hj]), zero_smul]
  simp_rw [det_apply']
  have hs := HasDerivAt.sum (u := univ) (fun (σ : Perm ι) _ =>
    (h σ).const_mul ((Perm.sign σ : ℤ) : ℝ))
  rw [sum_eq_single (1 : Perm ι) (fun σ _ hn => by rw [hg σ hn,mul_zero])
    (by simp)] at hs
  have h1 : g 1 = D.trace := by simp [g, f, trace, Matrix.one_apply, Perm.one_apply]
  simpa [h1,f] using hs

/-- Equation (8) in precision coordinates with trace pairing for symmetric data. -/
def likelihood (C A : Mat) := -Real.log A.det + (A * C).trace

def precisionScore (C A : Mat) := C - A⁻¹

theorem likelihood_deriv (C D A : Mat) (ha : IsUnit A.det) :
    HasDerivAt (fun t : ℝ => likelihood C (A + t • D))
      (D * precisionScore C A).trace 0 := by
  have he (t : ℝ) : (A + t • D).det = A.det * (1 + t • (A⁻¹ * D)).det := by
    rw [← det_mul, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ha, one_mul]
  have hd := ((det_at_one (A⁻¹ * D)).const_mul A.det).log
    (by simpa using ha.ne_zero)
  have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const (D * C).trace).const_add (A * C).trace
  unfold likelihood precisionScore
  simp_rw [he, add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [mul_sub, trace_sub]
  simpa [ trace_mul_comm A⁻¹ D, mul_div_cancel_left₀ _ ha.ne_zero,
    sub_eq_neg_add] using hd.neg.add ht

/-- Differentiate the score itself, including off-diagonal directions. -/
theorem precisionScore_deriv (C D A : Mat) (ha : IsUnit A) :
    HasDerivAt (fun t : ℝ => precisionScore C (A + t • D)) (A⁻¹ * D * A⁻¹) 0 := by
  obtain ⟨u,rfl⟩ := ha
  have ht : HasDerivAt (fun t : ℝ => (u : Mat) + t • D) D 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add (u : Mat))
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hh0 : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ Mat
      (↑u⁻¹ : Mat) ↑u⁻¹) ((fun t : ℝ => (u : Mat) + t • D) 0) := by simpa using hi
  have hh := (hh0.comp_hasDerivAt (0 : ℝ) ht).const_sub C
  simpa only [precisionScore, nonsing_inv_eq_ringInverse, Function.comp_def,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Ring.inverse_unit, neg_neg] using hh

end
end Papers.LowRank
