import Papers.SingleIndex.Bernoulli
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Papers.SingleIndex
variable {Ω T I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype T] [Nonempty T] {X : T → Ω → ℝ}

/-- Finite maximum with a random offset. No independence across T is needed. -/
theorem finite_max {A : Ω → ℝ} {R N : ℝ}
    (hm : ∀ x, Measurable (X x)) (ha : Integrable A μ)
    (hr : 0 ≤ R) (hn : 2 ≤ N) (hc : Fintype.card T ≤ N)
    (tail : ∀ x r t, R < r → 0 ≤ t →
      μ.real {ω | A ω + r*t < |X x ω|} ≤ 2 * exp (-t^2/2)) :
    Integrable (peak X) μ ∧ (∫ ω, peak X ω ∂μ) ≤ (∫ ω, A ω ∂μ) + 14*R*√(log N) := by
  have hme : Measurable (peak X) := Measurable.iSup (fun x => (hm x).abs)
  have hpos (ω : Ω) : 0 ≤ peak X ω := by
    obtain ⟨x⟩ := ‹Nonempty T›
    exact (abs_nonneg (X x ω)).trans
      (le_ciSup (Set.finite_range (fun y => |X y ω|)).bddAbove x)
  let L := √(log N)
  have hN : 0 < N := by linarith
  have hL : L^2 = log N := sq_sqrt (log_nonneg (by linarith))
  have hl : 1/2 ≤ L := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2) hn
    nlinarith [log_two_gt_d9, show 0 ≤ L from sqrt_nonneg _]
  have bound (r : ℝ) (he : R < r) :
      Integrable (peak X) μ ∧ (∫ ω, peak X ω ∂μ) ≤ (∫ ω, A ω ∂μ) + 14*r*L := by
    have hp := hr.trans_lt he
    let B (ω : Ω) := A ω + r*(2*L)
    have hi : Integrable B μ := ha.add (integrable_const _)
    have ht (t : ℝ) (ht : 0 < t) :
        μ.real {ω | B ω + r*t < peak X ω} ≤ 2*exp (-t^2/2) := by
      let F (x : T) := {ω | A ω + r*(2*L+t) < |X x ω|}
      refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le F).trans ?_)
      · intro ω hw
        by_contra hn'
        apply not_le.mpr (show B ω + r*t < peak X ω from hw)
        apply ciSup_le
        intro x
        have h : |X x ω| ≤ A ω + r*(2*L+t) :=
          le_of_not_gt fun hx => hn' (mem_iUnion.mpr ⟨x,hx⟩)
        unfold B
        linarith
      calc
        _ ≤ ∑ _ : T, 2*exp (-(2*L+t)^2/2) :=
          Finset.sum_le_sum fun x _ => tail x r _ he (by linarith)
        _ ≤ N * (2*exp (-(2*L+t)^2/2)) := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ _ := by
          rw [← log_le_log_iff (by positivity) (by positivity), log_mul hN.ne' (by positivity),
            log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity), log_exp,log_exp]
          nlinarith [mul_nonneg (show 0 ≤ L by linarith) ht.le]
    obtain ⟨hY,h⟩ := integrate_tail hme hpos hi hp ht
    unfold B at h
    rw [integral_add ha (integrable_const _), integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul] at h
    exact ⟨hY, by linarith [mul_le_mul_of_nonneg_left hl hp.le]⟩
  refine ⟨(bound (R+1) (by linarith)).1, ?_⟩
  have lim : Tendsto (fun r => (∫ ω, A ω ∂μ) + 14*r*L) (𝓝[>] R)
      (𝓝 ((∫ ω, A ω ∂μ) + 14*R*L)) := by
    exact tendsto_const_nhds.add ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const _)
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun r h => (bound r h).2)

/-- Corollary 14 in expectation, including the singleton case. -/
theorem corollary14 {d : T → T → ℝ} (inc : Increments μ d X)
    (hm : ∀ x, Measurable (X x)) (hx : ∀ x, Integrable (X x) μ)
    {R : ℝ} (hr : 0 ≤ R) (diam : ∀ x y, d x y ≤ R) :
    (∫ ω, peak X ω ∂μ) ≤ (⨅ x, ∫ ω, |X x ω| ∂μ) + 14*R*√(log (Fintype.card T)) := by
  refine sub_le_iff_le_add.mp (le_ciInf fun a => sub_le_iff_le_add.mpr ?_)
  by_cases h : Fintype.card T ≤ 1
  · letI := Fintype.card_le_one_iff_subsingleton.mp h
    have he : peak X = fun ω => |X a ω| := by
      funext ω
      exact le_antisymm (ciSup_le fun x => by rw [Subsingleton.elim x a])
        (le_ciSup (Set.finite_range (fun y => |X y ω|)).bddAbove a)
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hn : (2:ℝ) ≤ Fintype.card T := by exact_mod_cast (show 2 ≤ Fintype.card T by omega)
  refine (finite_max hm (hx a).abs hr hn le_rfl ?_).2
  intro x r t he ht
  refine (measureReal_mono ?_).trans (inc x a r t (hr.trans_lt he) ((diam x a).trans he.le) ht)
  intro ω hw
  change |X a ω| + r*t < |X x ω| at hw
  change r*t < |X x ω - X a ω|
  linarith [abs_sub_abs_le_abs_sub (X x ω) (X a ω)]

/-- The Euclidean-radius version for the Bernoulli process. -/
theorem corollary14_signs [Fintype I] {ξ : I → Ω → ℝ} (hf : ∀ i, Fair μ (ξ i))
    (ind : ProbabilityTheory.iIndepFun ξ μ) (v : T → I → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hv : ∀ x, ∑ i, v x i ^ 2 ≤ R^2) :
    (∫ ω, peak (fun x => signs ξ (v x)) ω ∂μ) ≤ 14*R*√(log (Fintype.card T + 1)) := by
  have hn : (2:ℝ) ≤ Fintype.card T + 1 := by
    have : (1:ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
    linarith
  have h := finite_max (fun x => sign_measurable hf (v x)) (integrable_const (μ := μ) (0:ℝ))
    hr hn (by linarith) (fun x r t he ht => by
      simpa only [zero_add] using sign_tail hf ind (v x) (hr.trans_lt he)
        ((hv x).trans (by nlinarith : R^2 ≤ r^2)) ht)
  simpa using h.2
end Papers.SingleIndex
