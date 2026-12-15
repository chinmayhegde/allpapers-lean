import Papers.SingleIndex.PolarCover
import Mathlib.Analysis.SpecialFunctions.Integrals

open Real Set Module Filter MeasureTheory
noncomputable section
namespace Papers.SingleIndex.Gaussian
variable {E I W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] [Nonempty W] [Nonempty I] [MeasurableSpace E] [BorelSpace E]

def entropyCost (B : ℝ) (m d : ℕ) :=
  14*B + 8*B*√(2*log (2*m))*log ((d:ℝ)+1)

/-- Appendix B, equation (18). No entropy hypothesis. At small scales
use the volume bound, then integrate the dual Sudakov estimate up to
the diameter. The logarithms also cover m = 1 and dimension zero. -/
theorem polar_integral (v : I → E) (u : W → E) {B : ℝ}
    (hb : 0 < B) (hv : ∀ i, ‖v i‖ ≤ B) (hu : ∀ x, ‖u x‖ ≤ 1) :
    Integrable (polarSpace v u hb hv hu).H ∧
      (polarSpace v u hb hv hu).J ≤ entropyCost B (Fintype.card I) (finrank ℝ E) := by
  let D := polarSpace v u hb hv hu
  let d : ℝ := (finrank ℝ E:ℝ)+1
  let c := 2*B/d
  let K := √(24*B*d)
  let A := 8*B*√(2*log (2*Fintype.card I))
  have hd : 1 ≤ d := by unfold d; simp
  have hd' : 0 < d := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hu' : c ≤ 2*B := div_le_self (by positivity) hd
  let f := (Ioc (0:ℝ) c).indicator (fun t => K*t^(-(1/2:ℝ)))
  let g := (Ioc c (2*B)).indicator (fun t => A*t⁻¹)
  have hf : Integrable f := by
    have ih : IntegrableOn (fun t : ℝ => t^(-(1/2:ℝ))) (Ioc 0 c) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (ih.const_mul _)
  have hn : ∀ t ∈ uIcc c (2*B), t ≠ 0 := by
    rw [uIcc_of_le hu']
    exact fun t ht => (hc.trans_le ht.1).ne'
  have hg : Integrable g := by
    have ih : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc c (2*B)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu').mp
        (intervalIntegral.intervalIntegrable_inv (f := id) hn continuousOn_id)
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (ih.const_mul _)
  have h (t : ℝ) : D.H t ≤ f t + g t := by
    unfold f g
    rcases le_or_gt t 0 with ht|ht
    · rw [Space.H,if_neg (not_lt.mpr ht),
        indicator_of_not_mem (show t ∉ Ioc (0:ℝ) c from fun h => (not_lt.mpr ht) h.1),
        indicator_of_not_mem (show t ∉ Ioc c (2*B) from fun h => (not_lt.mpr ht) (hc.trans h.1)),
        add_zero]
    rcases le_or_gt t c with h|h
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) c from ⟨ht,h⟩),
        indicator_of_not_mem (show t ∉ Ioc c (2*B) from fun ht => not_lt.mpr h ht.1),add_zero]
      exact fine v u hb hv hu ht (h.trans hu')
    rw [indicator_of_not_mem (show t ∉ Ioc (0:ℝ) c from fun ht => not_le.mpr h ht.2), zero_add]
    rcases le_or_gt t (2*B) with h'|h'
    · rw [indicator_of_mem (show t ∈ Ioc c (2*B) from ⟨h,h'⟩)]
      exact coarse v u hb hv hu ht
    rw [indicator_of_not_mem (show t ∉ Ioc c (2*B) from fun ht => not_le.mpr h' ht.2)]
    exact (above v u hb hv hu h').le
  have hi : Integrable D.H := (hf.add hg).mono' D.H_meas.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (D.H_nonneg t)]; exact h t)
  have hf' : (∫ t, f t) ≤ 14*B := by
    unfold f
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le hc.le, integral_rpow (Or.inl (by norm_num)),
      show -(1/2:ℝ)+1 = 1/2 by norm_num,Real.zero_rpow (by norm_num), sub_zero,← sqrt_eq_rpow]
    have he : (K * √c)^2 = 48*B^2 := by
      unfold K
      rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hc.le]
      unfold c
      field_simp
      ring
    have h' : K * √c ≤ 7*B := by nlinarith only [he,hb,sq_nonneg B]
    linarith
  have hg' : (∫ t, g t) = A * log d := by
    unfold g
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le hu',integral_inv (fun h => hn 0 h rfl),
      show 2*B/c = d by unfold c; field_simp]
  refine ⟨hi,(integral_mono hi (hf.add hg) h).trans ?_⟩
  simp only [Pi.add_apply,integral_add hf hg,hg']
  exact add_le_add hf' le_rfl

end Papers.SingleIndex.Gaussian
