import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.Pi
import Papers.Graph.Boost

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace Papers.Graph.Normal
noncomputable section
def factor (t c x : ℝ) := exp (t*(x^2-c))
def moment (t c : ℝ) := exp (-(t*c)) * (√(π/(1/2-t)) / √(2*π))

theorem mgf (t c : ℝ) :
    (∫ x, factor t c x ∂gaussianReal 0 1) = moment t c := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have q (x : ℝ) :
      gaussianPDFReal 0 1 x • factor t c x =
        (exp (-(t*c)) / √(2*π)) * exp (-(1/2-t)*x^2) := by
    simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,factor]
    rw [mul_assoc,← exp_add,div_eq_mul_inv,div_eq_mul_inv]
    rw [show -(x^2) * (2:ℝ)⁻¹ + t*(x^2-c) = -(t*c) + -(1/2-t)*x^2 by ring,exp_add]
    ring
  simp_rw [q]
  rw [integral_const_mul,integral_gaussian]
  unfold moment; ring

def standard (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
def test {n : ℕ} (t c : ℝ) (x : Fin n → ℝ) := exp (t*((∑ i, x i^2)-n*c))

theorem product (n : ℕ) (t c : ℝ) :
    (∫ x, test t c x ∂standard n) = moment t c ^ n := by
  have prod (x : Fin n → ℝ) : test t c x = ∏ i, factor t c (x i) := by
    unfold test factor
    rw [← Real.exp_sum,← Finset.mul_sum,Finset.sum_sub_distrib]
    simp
  simp_rw [prod]
  rw [← mgf]
  letI : MeasureSpace ℝ := ⟨gaussianReal 0 1⟩
  haveI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite (gaussianReal 0 1))
  simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin n) (factor t c)

def decay : ℝ := 1/100000000

theorem moment_le_rate {t c decay : ℝ} (ht : t < 1/2) (pos : 0 ≤ 1 + (t*c-decay))
    (check : 1 ≤ (1/2-t) * (1+(t*c-decay))^2 * 2) :
    moment t c ≤ exp (-decay) := by
  have h : √(π/(1/2-t)) / √(2*π) ≤ 1+(t*c-decay) := by
    apply (div_le_iff₀ (by positivity : 0 < √(2*π))).mpr
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply (div_le_iff₀ (by linarith : 0 < 1/2-t)).mpr
    linarith only [mul_le_mul_of_nonneg_right check Real.pi_pos.le]
  have a : 1+(t*c-decay) ≤ exp (t*c-decay) := by
    rw [add_comm]; exact add_one_le_exp _
  unfold moment
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans a) (exp_pos _).le) ?_
  rw [← exp_add]; exact le_of_eq (by ring_nf)

theorem upper_const : moment 0.0001 1.0005 ≤ exp (-decay) :=
  moment_le_rate (by norm_num) (by norm_num [decay]) (by norm_num [decay])
theorem lower_const : moment (-0.0001) 0.9995 ≤ exp (-decay) :=
  moment_le_rate (by norm_num) (by norm_num [decay]) (by norm_num [decay])

variable {n : ℕ}
def prob (n : ℕ) := ENNReal.ofReal (exp (n * (-decay)))

theorem chernoff_rate {t c decay : ℝ} (ht : t < 1/2) (h : moment t c ≤ exp (-decay)) :
    standard n {x | 1 ≤ test t c x} ≤ ENNReal.ofReal (exp (n * (-decay))) := by
  let f : (Fin n → ℝ) → ℝ := test t c
  have pos : 0 < moment t c := by
    unfold moment
    have : 0 < 1/2-t := by linarith
    positivity
  have hi : Integrable f (standard n) := by
    by_contra no
    have a := integral_undef no
    unfold f at a
    rw [product] at a
    exact (pow_pos pos n).ne' a
  have nn : ∀ x, 0 ≤ f x := fun _ => (exp_pos _).le
  have meas : Measurable f := by unfold f test; fun_prop
  have a := meas_ge_le_lintegral_div (μ := standard n) (meas.ennreal_ofReal.aemeasurable)
    (ε := 1) one_ne_zero ENNReal.one_ne_top
  rw [div_one,← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall nn)] at a
  apply le_trans (b := ENNReal.ofReal (∫ x, f x ∂standard n))
  · apply le_trans _ a
    exact measure_mono (fun x hx => (show (1:ℝ≥0∞) ≤ ENNReal.ofReal (f x) from by
      simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ f x from hx)))
  unfold f
  rw [product,Real.exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ pos.le h n)
theorem chernoff {t c : ℝ} (ht : t < 1/2) (h : moment t c ≤ exp (-decay)) :
    standard n {x | 1 ≤ test t c x} ≤ prob n :=
  chernoff_rate ht h

end
end Papers.Graph.Normal
