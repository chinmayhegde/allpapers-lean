import Papers.SingleIndex.Dudley
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.SubGaussian

open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal
noncomputable section
namespace Papers.SingleIndex
variable {Ω I T : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The two-point law, allowing changes on null sets. -/
structure Fair (μ : Measure Ω) (ξ : Ω → ℝ) : Prop where
  meas : Measurable ξ
  signs : ∀ᵐ ω ∂μ, ξ ω = 1 ∨ ξ ω = -1
  half : μ.real {ω | ξ ω = 1} = 1/2

theorem Fair.average {ξ : Ω → ℝ} (h : Fair μ ξ) (g : ℝ → ℝ) :
    Integrable (fun ω => g (ξ ω)) μ ∧ (∫ ω, g (ξ ω) ∂μ) = (g 1 + g (-1))/2 := by
  let A := {ω | ξ ω = 1}
  have ha : MeasurableSet A := h.meas (measurableSet_singleton _)
  have e : (fun ω => g (ξ ω)) =ᵐ[μ]
      fun ω => g (-1) + A.indicator (fun _ => g 1 - g (-1)) ω := by
    filter_upwards [h.signs] with ω hw
    rcases hw with he|he
    · rw [indicator_of_mem (show ω ∈ A from he), he]; ring
    · rw [indicator_of_not_mem (show ω ∉ A from by norm_num [A,he]), he, add_zero]
  have hi := (integrable_const (μ := μ) (g 1 - g (-1))).indicator ha
  refine ⟨((integrable_const _).add hi).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add (integrable_const _) hi, integral_const,
    integral_indicator_const _ ha, show μ.real A = 1/2 from h.half,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, smul_eq_mul]
  ring

theorem Fair.mgf {ξ : Ω → ℝ} (h : Fair μ ξ) (a : ℝ) :
    HasSubgaussianMGF (fun ω => a * ξ ω) ⟨a^2, sq_nonneg a⟩ μ := by
  constructor
  · intro t
    exact (h.average fun s => exp (t*(a*s))).1
  intro t
  unfold ProbabilityTheory.mgf
  rw [(h.average fun s => exp (t*(a*s))).2, NNReal.coe_mk, mul_one, mul_neg_one, mul_neg,
    ← Real.cosh_eq, show a^2*t^2/2 = (t*a)^2/2 by ring]
  exact Real.cosh_le_exp_half_sq _

variable [Fintype I] {ξ : I → Ω → ℝ}

def signs (ξ : I → Ω → ℝ) (v : I → ℝ) (ω : Ω) := ∑ i, v i * ξ i ω

theorem centered (hf : ∀ i, Fair μ (ξ i)) (v : I → ℝ) :
    Integrable (signs ξ v) μ ∧ (∫ ω, signs ξ v ω ∂μ) = 0 := by
  have hi (i : I) (_ : i ∈ Finset.univ) := ((hf i).average (fun s => v i*s)).1
  unfold signs
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  exact Finset.sum_eq_zero fun i _ => by rw [((hf i).average (fun s => v i*s)).2]; ring

theorem sign_upper (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    (v : I → ℝ) {r u : ℝ} (hr : 0 < r) (hv : ∑ i, v i ^ 2 ≤ r^2) (hu : 0 ≤ u) :
    μ.real {ω | r*u ≤ signs ξ v ω} ≤ exp (-u^2/2) := by
  let c (i : I) : ℝ≥0 := ⟨v i ^ 2,sq_nonneg _⟩
  have hh : HasSubgaussianMGF (signs ξ v) (∑ i, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun
      (ind.comp (fun i x => v i * x) (fun i => by fun_prop))
      (s := Finset.univ) (c := c) (fun i _ => (hf i).mgf _)
  have h : HasSubgaussianMGF (signs ξ v) ⟨r^2,sq_nonneg _⟩ μ := by
    refine ⟨hh.integrable_exp_mul, fun t => (hh.mgf_le t).trans (exp_le_exp.mpr ?_)⟩
    simp only [NNReal.coe_sum,c,NNReal.coe_mk]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg t)) (by norm_num)
  have ht := h.measure_ge_le (mul_nonneg hr.le hu)
  rwa [NNReal.coe_mk, show -(r*u)^2/(2*r^2) = -u^2/2 by field_simp; ring] at ht

theorem sign_tail (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    (v : I → ℝ) {r u : ℝ} (hr : 0 < r) (hv : ∑ i, v i ^ 2 ≤ r^2) (hu : 0 ≤ u) :
    μ.real {ω | r*u < |signs ξ v ω|} ≤ 2 * exp (-u^2/2) := by
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (sign_upper hf ind v hr hv hu)
      (sign_upper hf ind (fun i => -v i) hr (by simpa using hv) hu)))
  intro ω hw
  rcases lt_abs.mp (show r*u < |signs ξ v ω| from hw) with h|h
  · exact Or.inl h.le
  right
  simpa [signs,neg_mul] using h.le

/-- Lemma 11. The index type can parametrize any subset of Euclidean space.
The distance is written in coordinates to match the weighted application. -/
theorem lemma11 (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ) (v : T → I → ℝ) :
    Increments μ (fun x y => √(∑ i, (v x i - v y i)^2)) (fun x => signs ξ (v x)) := by
  intro x y r u hr hd hu
  have hv := (Real.sqrt_le_iff.mp hd).2
  simpa only [signs, sub_mul, Finset.sum_sub_distrib] using
    sign_tail hf ind (fun i => v x i - v y i) hr hv hu

theorem dominated (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)
    {d : T → T → ℝ} (v : T → I → ℝ)
    (hd : ∀ x y, √(∑ i, (v x i - v y i)^2) ≤ d x y) :
    Increments μ d (fun x => signs ξ (v x)) :=
  fun x y r u hr h hu => lemma11 hf ind v x y r u hr ((hd x y).trans h) hu

omit [MeasurableSpace Ω] in
theorem sign_continuity {d : T → T → ℝ} (v : T → I → ℝ)
    (hd : ∀ x y, √(∑ i, (v x i - v y i)^2) ≤ d x y)
    (ω : Ω) (x y : T) :
    |signs ξ (v x) ω - signs ξ (v y) ω| ≤ d x y * ∑ i, |ξ i ω| := by
  unfold signs
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hd x y)) (abs_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (v x j - v y j)^2)
    (fun _ _ => sq_nonneg _) hi)

omit [IsProbabilityMeasure μ] in
theorem sign_measurable (hf : ∀ i, Fair μ (ξ i)) (v : I → ℝ) : Measurable (signs ξ v) := by
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hf i).meas

/-- Specialization to arbitrary, possibly infinite, coefficient families. The
modulus, boundedness, measurability and increment law are all derived here. -/
theorem bernoulli_dudley [Nonempty T] (D : Space T) (hi : Integrable D.H)
    (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ) (v : T → I → ℝ) (a : T)
    (ha : ∀ i, v a i = 0) (hd : ∀ x y, √(∑ i, (v x i - v y i)^2) ≤ D.d x y) :
    Integrable (peak (fun x => signs ξ (v x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (v x)) ω ∂μ) ≤ 328*D.J := by
  have hz (ω : Ω) : signs ξ (v a) ω = 0 := by simp [signs,ha]
  have hp : Paths D.d (fun x => signs ξ (v x)) := by
    intro ω x ε he
    let L := ∑ i, |ξ i ω|
    have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨ε/(L+1), by positivity, fun y hy => (sign_continuity v hd ω x y).trans ?_⟩
    change D.d x y * L ≤ ε
    linarith [(le_div_iff₀ (by positivity : 0 < L+1)).mp hy,D.nonneg x y]
  have hb : BoundedPaths (fun x => signs ξ (v x)) := by
    intro ω
    refine ⟨16*D.J * ∑ i, |ξ i ω|, ?_⟩
    rintro _ ⟨x,rfl⟩
    have h := sign_continuity (ξ := ξ) v hd ω x a
    rw [hz, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (D.dist_le_J hi x a)
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  have h := D.expected_at hi (dominated hf ind v hd) hp hb
    (fun x => sign_measurable hf _) a (centered hf (v a)).1
  simpa only [hz,abs_zero,integral_zero,zero_add] using h

end Papers.SingleIndex
