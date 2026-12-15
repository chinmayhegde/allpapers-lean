import Papers.SingleIndex.Dudley

/-! A three-atom, mean-zero random offset on a singleton index set. -/
open Real MeasureTheory Set
noncomputable section
namespace Papers.SingleIndex.Offset

def point : Space Unit where
  d _ _ := 0
  self _ := rfl
  symm _ _ := rfl
  tri _ _ _ := by norm_num
  nets _ hr := ⟨{()}, fun _ => ⟨(), by simp, hr.le⟩⟩

theorem entropy_zero : point.H = 0 := by
  funext r
  by_cases hr : 0 < r
  · have h : point.number r ≤ ({()} : Finset Unit).card :=
      point.number_le (fun _ => ⟨(), by simp, hr.le⟩)
    have he : point.number r = 1 :=
      le_antisymm (by simpa using h) (point.number_pos hr)
    simp [Space.H,hr,he]
  simp [Space.H,hr]

def law (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1:ℝ) + ENNReal.ofReal p • Measure.dirac (-1:ℝ) +
  ENNReal.ofReal (1-2*p) • Measure.dirac (0:ℝ)

theorem expectation {p : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1 - 2*p) (g : ℝ → ℝ) :
    Integrable g (law p) ∧
    (∫ ω, g ω ∂law p) = p*g 1 + p*g (-1) + (1-2*p)*g 0 := by
  have hi (x q : ℝ) : Integrable g (ENNReal.ofReal q • Measure.dirac x) :=
    integrable_dirac.smul_measure ENNReal.ofReal_ne_top
  refine ⟨((hi _ _).add_measure (hi _ _)).add_measure (hi _ _), ?_⟩
  unfold law
  rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hq, smul_eq_mul]

def X (_ : Unit) (ω : ℝ) := ω

/-- For every proposed universal constant, the printed absolute-value tail
fails even for a centered process on one point. Both J and the diameter vanish. -/
theorem no_absolute_tail (C : ℝ) (hc : 0 ≤ C) :
    ∃ (μ : Measure ℝ) (t : ℝ), IsProbabilityMeasure μ ∧ 0 < t ∧
      (∀ x, Measurable (X x) ∧ Integrable (X x) μ ∧ (∫ ω, X x ω ∂μ) = 0) ∧
      Increments μ point.d X ∧ Paths point.d X ∧ BoundedPaths X ∧
      (∀ x y, point.d x y = 0) ∧ point.J = 0 ∧
      2 * exp (-t^2/2) < μ.real {ω |
        C * ((⨅ x, ∫ w, |X x w| ∂μ) + point.J + t*0) < peak X ω} := by
  let p := 1/(4*(C+1))
  have hp : 0 < p := by unfold p; positivity
  have he : 4*(C+1)*p = 1 := by unfold p; field_simp
  have hq : 0 ≤ 1-2*p := by nlinarith
  have hμ : IsProbabilityMeasure (law p) := by
    constructor
    simp only [law, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add hp.le hp.le, ← ENNReal.ofReal_add (add_nonneg hp.le hp.le) hq]
    rw [show p+p+(1-2*p) = 1 by ring, ENNReal.ofReal_one]
  have hlog : 0 < log (4/p) := log_pos ((lt_div_iff₀ hp).mpr (by linarith))
  let t := √(2*log (4/p))
  have ht : 0 < t := by unfold t; positivity
  have hj : point.J = 0 := by rw [Space.J, entropy_zero]; simp
  refine ⟨law p,t,hμ,ht,?_,?_,?_,?_,fun _ _ => rfl,hj,?_⟩
  · intro x
    obtain ⟨hi,h⟩ := expectation hp.le hq (X x)
    exact ⟨measurable_id,hi,by rw [h]; unfold X; ring⟩
  · intro x y r u hr _ hu
    have h : {ω | r*u < |X x ω - X y ω|} = ∅ := by
      ext ω
      simp [X,not_lt.mpr (mul_nonneg hr.le hu)]
    rw [h,measureReal_empty]; positivity
  · exact fun _ _ ε h => ⟨1,zero_lt_one,fun _ _ => by simpa [X] using h.le⟩
  · exact fun _ => (Set.finite_range _).bddAbove
  have hn : 2*exp (-t^2/2) < p := by
    unfold t
    rw [sq_sqrt (by positivity), show -(2*log (4/p))/2 = -log (4/p) by ring,
      exp_neg,exp_log (by positivity),inv_div]
    linarith
  refine hn.trans_le ?_
  have hv : 1 ∈ {ω | C * ((⨅ x, ∫ w, |X x w| ∂law p) + point.J + t*0) < peak X ω} := by
    have ha : (∫ w, |w| ∂law p) = p+p := by
      rw [(expectation hp.le hq abs).2]; norm_num
    simp only [mem_setOf_eq, peak, X, ciSup_const, ciInf_const, ha, hj, abs_one]
    nlinarith
  have hu : p ≤ (law p).real {1} := by
    rw [measureReal_def]
    apply le_trans (b := (ENNReal.ofReal p).toReal) (ENNReal.toReal_ofReal hp.le).symm.le
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr (by
      unfold law
      rw [Measure.add_apply,Measure.add_apply,Measure.smul_apply,
        Measure.dirac_apply_of_mem (mem_singleton _),smul_eq_mul,mul_one]
      exact le_trans le_self_add le_self_add)
  exact hu.trans (measureReal_mono (singleton_subset_iff.mpr hv))

end Papers.SingleIndex.Offset
