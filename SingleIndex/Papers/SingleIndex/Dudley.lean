import Papers.SingleIndex.Chaining
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace Papers.SingleIndex
variable {T Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : T → Ω → ℝ}

/-- A layer-cake estimate. Integrability of the supremum is a conclusion. -/
theorem integrate_tail [IsProbabilityMeasure μ] {Y A : Ω → ℝ} {b : ℝ}
    (hy : Measurable Y) (hn : ∀ ω, 0 ≤ Y ω) (ha : Integrable A μ) (hb : 0 < b)
    (tail : ∀ t : ℝ, 0 < t → μ.real {ω | A ω + b*t < Y ω} ≤ 2 * exp (-t^2/2)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ (∫ ω, A ω ∂μ) + 6*b := by
  let Z (ω : Ω) := max ((Y ω - A ω)/b) 0
  have hm : AEMeasurable Z μ :=
    ((hy.aemeasurable.sub ha.aemeasurable).div_const b).max aemeasurable_const
  have hz : 0 ≤ᵐ[μ] Z := Eventually.of_forall fun _ => le_max_right _ _
  have h : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) ≤ ENNReal.ofReal 6 := by
    rw [lintegral_eq_lintegral_meas_lt μ hz hm]
    have hi : IntegrableOn (fun t : ℝ => 6 * exp (-t)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul 6
    have eq : (∫ t : ℝ in Ioi 0, 6 * exp (-t)) = 6 := by
      rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    have hh := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun _ => by positivity))
    rw [eq] at hh
    rw [hh]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    refine (measureReal_mono ?_).trans ((tail t ht).trans ?_)
    · intro ω hw
      change t < max ((Y ω - A ω)/b) 0 at hw
      have ht' := (lt_div_iff₀ hb).mp ((lt_max_iff.mp hw).resolve_right (not_lt.mpr (mem_Ioi.mp ht).le))
      change A ω + b*t < Y ω
      linarith
    calc
      _ ≤ 2 * exp (1 + -t) := by
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
        nlinarith [sq_nonneg (t-1)]
      _ ≤ _ := by
        rw [exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (exp_pos _).le
  have hzi : Integrable Z μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hz).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hzi hz, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  have hdom (ω : Ω) : Y ω ≤ A ω + b * Z ω := by
    have he := (div_le_iff₀ hb).mp (show (Y ω - A ω)/b ≤ Z ω from le_max_left _ _)
    linarith
  have hi := ha.add (hzi.const_mul b)
  have hY : Integrable Y μ := hi.mono' hy.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]; exact hdom ω)
  refine ⟨hY,(integral_mono hY hi hdom).trans ?_⟩
  simp only [Pi.add_apply, integral_add ha (hzi.const_mul b), integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left h hb.le]

def peak (X : T → Ω → ℝ) (ω : Ω) := ⨆ x, |X x ω|

def BoundedPaths (X : T → Ω → ℝ) := ∀ ω, BddAbove (range fun x => |X x ω|)

namespace Space
variable [Nonempty T] (D : Space T)

theorem peak_measurable (hm : ∀ x, Measurable (X x)) (hp : Paths D.d X)
    (hb : BoundedPaths X) : Measurable (peak X) := by
  choose C cov using fun n : ℕ => D.nets _ (radius_pos (by norm_num : (0:ℝ) < 1) n)
  apply measurable_of_Ioi
  intro t
  have eq : peak X ⁻¹' Ioi t = ⋃ n : ℕ, ⋃ y : ↥(C n), {ω | t < |X y ω|} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq]
    constructor
    · intro h
      have hx : ∃ x, t < |X x ω| := by
        by_contra! hh
        exact (not_lt.mpr (ciSup_le hh)) h
      obtain ⟨x,hx⟩ := hx
      obtain ⟨δ,hd,hδ⟩ := hp ω x ((|X x ω|-t)/2) (by linarith)
      obtain ⟨n,hn⟩ := small (by norm_num : (0:ℝ) < 1) hd
      obtain ⟨y,hy,he⟩ := cov n x
      refine ⟨n,⟨y,hy⟩,?_⟩
      change t < |X y ω|
      linarith [hδ y (he.trans hn), abs_sub_abs_le_abs_sub (X x ω) (X y ω)]
    · rintro ⟨n,y,h⟩
      exact h.trans_le (le_ciSup (hb ω) y.val)
  rw [eq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun y =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm y.val))

theorem expected_at [IsProbabilityMeasure μ] (hi : Integrable D.H)
    (inc : Increments μ D.d X) (hp : Paths D.d X) (hb : BoundedPaths X)
    (hm : ∀ x, Measurable (X x)) (a : T) (ha : Integrable (X a) μ) :
    Integrable (peak X) μ ∧ (∫ ω, peak X ω ∂μ) ≤ (∫ ω, |X a ω| ∂μ) + 328*D.J := by
  have hn (ω : Ω) : 0 ≤ peak X ω := (abs_nonneg _).trans (le_ciSup (hb ω) a)
  have hme := D.peak_measurable hm hp hb
  rcases D.J_nonneg.eq_or_lt with hz|hj
  · have eq : peak X = fun ω => |X a ω| := by
      funext ω
      refine le_antisymm (ciSup_le fun x => ?_) (le_ciSup (hb ω) a)
      apply le_of_forall_pos_le_add
      intro ε he
      obtain ⟨δ,hd,hδ⟩ := hp ω x ε he
      have h := hδ a (by linarith [D.dist_le_J hi x a])
      linarith [abs_sub_abs_le_abs_sub (X x ω) (X a ω)]
    rw [eq, ← hz, mul_zero, add_zero]
    exact ⟨ha.abs, le_rfl⟩
  let A (ω : Ω) := |X a ω| + 136*D.J
  have hA : Integrable A μ := ha.abs.add (integrable_const _)
  have tail (t : ℝ) (ht : 0 < t) :
      μ.real {ω | A ω + (32*D.J)*t < peak X ω} ≤ 2 * exp (-t^2/2) := by
    refine (measureReal_mono ?_).trans (D.anchor_tail hi inc hp a
      (show 0 < 16*D.J by positivity) (fun x => D.dist_le_J hi x a) ht.le)
    intro ω hw
    by_contra! he
    change A ω + 32*D.J*t < peak X ω at hw
    refine not_le.mpr hw ?_
    apply ciSup_le
    intro x
    have h : |X x ω - X a ω| ≤ 8*D.J + (2*t+8)*(16*D.J) :=
      le_of_not_gt fun hx => he ⟨x,hx⟩
    unfold A
    linarith [abs_sub_abs_le_abs_sub (X x ω) (X a ω)]
  obtain ⟨hY,h⟩ := integrate_tail hme hn hA (by positivity : 0 < 32*D.J) tail
  unfold A at h
  rw [integral_add ha.abs (integrable_const _), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  exact ⟨hY, by linarith⟩

/-- Dudley's inequality for bounded continuous sample paths. No finiteness of
the index set, independence of increments or centering of X is needed. -/
theorem lemma12 [IsProbabilityMeasure μ] (hi : Integrable D.H)
    (inc : Increments μ D.d X) (hp : Paths D.d X) (hb : BoundedPaths X)
    (hm : ∀ x, Measurable (X x)) (hx : ∀ x, Integrable (X x) μ) :
    Integrable (peak X) μ ∧
      (∫ ω, peak X ω ∂μ) ≤ (⨅ x, ∫ ω, |X x ω| ∂μ) + 328*D.J := by
  have h (a : T) := D.expected_at hi inc hp hb hm a (hx a)
  obtain ⟨a⟩ := ‹Nonempty T›
  refine ⟨(h a).1, sub_le_iff_le_add.mp (le_ciInf fun x => ?_)⟩
  exact sub_le_iff_le_add.mpr (h x).2

end Space
end Papers.SingleIndex
