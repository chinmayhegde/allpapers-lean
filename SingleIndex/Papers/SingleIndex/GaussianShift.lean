import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A Gaussian packing argument for dual Sudakov. Translating by both z
and -z makes the linear terms cancel by the parallelogram identity. -/
open MeasureTheory Real Filter Set
open scoped RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex.Gaussian
variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def weight (x : E) := exp (-‖x‖^2/2)

theorem gaussian_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => exp (-c * ‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (c:ℂ)) (by simpa) 0 (0:E)).norm
  simpa only [Complex.norm_exp,zero_mul,add_zero,← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul,Complex.ofReal_re] using h

theorem integrable_weight : Integrable (weight : E → ℝ) := by
  have h := gaussian_integrable (E := E) (by norm_num : (0:ℝ) < 1/2)
  convert h using 1
  funext x
  unfold weight
  congr 1
  ring

theorem mass_pos : 0 < ∫ x : E, weight x :=
  integral_pos_of_integrable_nonneg_nonzero (by unfold weight; fun_prop)
    integrable_weight (fun _ => (exp_pos _).le) (x := (0:E)) (exp_pos _).ne'

def mean (p : E → ℝ) := (∫ x, p x * weight x) / (∫ x : E, weight x)

theorem integrable_weighted {p : E → ℝ} (hp : Continuous p)
    (hn : ∀ x, 0 ≤ p x) {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, p x ≤ M * ‖x‖) :
    Integrable (fun x => p x * weight x) := by
  have hg := gaussian_integrable (E := E) (by norm_num : (0:ℝ) < 1/4)
  apply (hg.const_mul (2*M)).mono' (by apply Continuous.aestronglyMeasurable; unfold weight; fun_prop)
  apply Eventually.of_forall
  intro x
  rw [weight,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn x) (exp_pos _).le)]
  have hx : ‖x‖ ≤ 2 * exp (‖x‖^2/4) := by
    nlinarith [Real.add_one_le_exp (‖x‖^2/4),sq_nonneg (‖x‖-1)]
  refine (mul_le_mul_of_nonneg_right ((h x).trans (mul_le_mul_of_nonneg_left hx hM))
    (exp_pos _).le).trans_eq ?_

  rw [show M * (2*exp (‖x‖^2/4)) = 2*M*exp (‖x‖^2/4) by ring,
    mul_assoc,← exp_add,show ‖x‖^2/4 + -‖x‖^2/2 = -(1/4)*‖x‖^2 by ring]

theorem bulk {p : E → ℝ} (hp : Continuous p) (hn : ∀ x, 0 ≤ p x)
    (hi : Integrable (fun x => p x * weight x)) {r : ℝ} (hr : 0 < r) (hm : mean p ≤ r) :
    3/4 * (∫ x : E, weight x) ≤ ∫ x in {y | p y < 4*r}, weight x := by
  let K := {y | p y < 4*r}
  have hk : MeasurableSet K := (isOpen_lt hp continuous_const).measurableSet
  have hg := integrable_weight (E := E)
  have h : (∫ x : E, 4*r * weight x) ≤
      ∫ x, (4*r * K.indicator weight x + p x * weight x) := by
    refine integral_mono (hg.const_mul _) (((hg.indicator hk).const_mul _).add hi) ?_
    intro x
    dsimp only
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact le_add_of_nonneg_right (mul_nonneg (hn _) (exp_pos _).le)
    rw [indicator_of_not_mem hx,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hx) (exp_pos _).le
  rw [integral_const_mul,integral_add ((hg.indicator hk).const_mul _) hi,
    integral_const_mul,integral_indicator hk] at h
  have he := (div_le_iff₀ (mass_pos (E := E))).mp hm
  apply le_of_mul_le_mul_left _ hr
  unfold K at h
  linarith only [h,he]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shift_point (x z : E) :
    2 * weight z * weight x ≤ weight (x+z) + weight (x-z) := by
  let u := -‖x+z‖^2/4
  let v := -‖x-z‖^2/4
  have h : u+v = -‖z‖^2/2 + -‖x‖^2/2 := by
    unfold u v
    linarith [parallelogram_law_with_norm ℝ x z]
  have hh : 2 * (exp u * exp v) ≤ exp u * exp u + exp v * exp v := by
    nlinarith [sq_nonneg (exp u - exp v)]
  rw [← exp_add u v,h,exp_add,← exp_add u u,← exp_add v v,
    show u+u = -‖x+z‖^2/2 by unfold u; ring,
    show v+v = -‖x-z‖^2/2 by unfold v; ring] at hh
  unfold weight
  rw [mul_assoc]
  exact hh

def shifted (K : Set E) (z : E) := ∫ x in K, weight (x+z)

theorem shift_integral (K : Set E) (z : E) :
    2 * weight z * (∫ x in K, weight x) ≤ shifted K z + shifted K (-z) := by
  have hg := integrable_weight (E := E)
  unfold shifted
  rw [← integral_const_mul, ← integral_add (hg.comp_add_right z).integrableOn
    (hg.comp_add_right (-z)).integrableOn]
  exact integral_mono (hg.integrableOn.const_mul _)
    ((hg.comp_add_right z).integrableOn.add (hg.comp_add_right (-z)).integrableOn)
    (fun x => by simpa only [sub_eq_add_neg] using shift_point x z)

theorem disjoint_sum (K : Set E) (hk : MeasurableSet K) (s : Finset T) (z : T → E)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, x - z i ∈ K → x - z j ∉ K) :
    (∑ i ∈ s, shifted K (z i)) ≤ ∫ x : E, weight x := by
  classical
  let F (i : T) := {x | x - z i ∈ K}
  have hf (i : T) : MeasurableSet (F i) :=
    (measurable_id.sub measurable_const) hk
  have he (i : T) : shifted K (z i) = ∫ x, (F i).indicator weight x := by
    rw [← integral_add_right_eq_self ((F i).indicator weight) (z i)]
    unfold shifted
    rw [← integral_indicator hk]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,indicator_of_mem (show x + z i ∈ F i by simpa [F] using h)]
    rw [indicator_of_not_mem h,indicator_of_not_mem (show x + z i ∉ F i by simpa [F] using h)]
  have hi (i : T) (_ : i ∈ s) := (integrable_weight (E := E)).indicator (hf i)
  simp_rw [he]
  rw [← integral_finset_sum s hi]
  apply integral_mono (integrable_finset_sum _ hi) integrable_weight
  intro x
  dsimp only
  by_cases hh : ∃ i ∈ s, x ∈ F i
  · obtain ⟨i,hi',hx⟩ := hh
    rw [Finset.sum_eq_single_of_mem i hi' (fun j hj ne =>
      indicator_of_not_mem (show x ∉ F j from sep i hi' j hj ne.symm x hx) _),
      indicator_of_mem hx]
  rw [Finset.sum_eq_zero (fun i hi' =>
    indicator_of_not_mem (show x ∉ F i from fun h => hh ⟨i,hi',h⟩) _)]
  exact (exp_pos _).le

end Papers.SingleIndex.Gaussian
