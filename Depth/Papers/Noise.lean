import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace Papers.Noise
variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ≥0}
    {X : I → Ω → ℝ}

theorem scale {f : Ω → ℝ} (h : HasSubgaussianMGF f σ μ) (a : ℝ) :
    HasSubgaussianMGF (fun ω => a * f ω) (⟨a^2,sq_nonneg a⟩ * σ) μ := by
  constructor
  · intro t
    simpa only [mul_assoc] using h.integrable_exp_mul (t*a)
  intro t
  have b := h.mgf_le (t*a)
  rw [NNReal.coe_mul,NNReal.coe_mk,show a^2 * (σ:ℝ) * t^2 / 2 = σ*(t*a)^2/2 by ring]
  simpa only [mgf,mul_assoc] using b

variable [Fintype I] [IsProbabilityMeasure μ]
theorem linear (ind : iIndepFun X μ) (sub : ∀ i, HasSubgaussianMGF (X i) σ μ)
    (a : I → ℝ) {B : ℝ} (energy : ∑ i, a i ^ 2 = B) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t ≤ ∑ i, a i * X i ω} ≤ ENNReal.ofReal (exp (-t^2/(2*(B*σ)))) := by
  let c (i : I) : ℝ≥0 := ⟨a i ^ 2,sq_nonneg _⟩ * σ
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (ind.comp (fun i x => a i * x) (fun i => by fun_prop)) (s := Finset.univ)
    (c := c) (fun i _ => scale (sub i) (a i)) ht
  have eq : ((∑ i, c i : ℝ≥0) : ℝ) = B*σ := by
    simp only [c,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_mk,← Finset.sum_mul,energy]
  rw [eq,measureReal_def] at h
  have b := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at b
  exact b

theorem simultaneous (ind : iIndepFun X μ) (sub : ∀ i, HasSubgaussianMGF (X i) σ μ)
    (P : Finset J) (A : J → I → ℝ) {B : ℝ} (energy : ∀ j ∈ P, ∑ i, A j i ^ 2 = B)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | ∃ j ∈ P, t ≤ |∑ i, A j i * X i ω|} ≤
      P.card * (2*ENNReal.ofReal (exp (-t^2/(2*(B*σ))))) := by
  let f := fun j => {ω | t ≤ |∑ i, A j i * X i ω|}
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply le_trans _ ((measure_biUnion_finset_le (μ := μ) P f).trans ?_)
  · apply measure_mono
    rintro ω ⟨j,hj,h⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩
  apply Finset.sum_le_sum
  intro j hj
  rw [two_mul]
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add
    (linear ind sub (A j) (energy j hj) ht)
    (linear ind sub (fun i => -A j i) (by simpa using energy j hj) ht)))
  apply measure_mono
  intro ω h
  change t ≤ |∑ i, A j i * X i ω| at h
  rcases le_abs.mp h with a|a
  · exact .inl a
  right
  simp only [Set.mem_setOf_eq,neg_mul,Finset.sum_neg_distrib]
  linarith
end Papers.Noise
