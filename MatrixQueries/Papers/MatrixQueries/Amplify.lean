import Papers.MatrixQueries.Coarse
import Papers.MatrixQueries.Median

open MeasureTheory Real Finset Papers.Graph Papers.Graph.Normal
open scoped ENNReal
namespace Papers.MatrixQueries.Coarse
noncomputable section
open scoped Classical

variable {T : ℕ}

/-- A test whose product is at least one on every failed majority. -/
theorem majority {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : 0 < T) (L U : ℝ) (f : Ω → ℝ) (hf : Measurable f)
    (p : μ {a | ¬(L ≤ f a ∧ f a ≤ U)} ≤ ENNReal.ofReal 0.499) :
    Measure.pi (fun _ : Fin T => μ)
      {r | ¬(L ≤ Sign.median ht (fun i => f (r i)) ∧ Sign.median ht (fun i => f (r i)) ≤ U)}
      ≤ ENNReal.ofReal (exp (-(T:ℝ)/1000000)) := by
  let S := {a | ¬(L ≤ f a ∧ f a ≤ U)}
  have hs : MeasurableSet S := ((measurableSet_le measurable_const hf).inter
    (measurableSet_le hf measurable_const)).compl
  let c : ℝ := 1.002
  let g := fun a => c⁻¹ + S.indicator (fun _ => c-c⁻¹) a
  have val (a) : g a = (if a ∈ S then c^2 else 1)/c := by
    by_cases h : a ∈ S <;> norm_num [g,h,c]
  have pos (a) : 0 ≤ g a := by rw [val]; unfold c; split <;> norm_num
  have m : μ.real S ≤ 0.499 := by
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top p
    rwa [ENNReal.toReal_ofReal (by norm_num)] at e
  have b : (∫ a, g a ∂μ) ≤ exp (-1/1000000) := by
    unfold g
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
      integral_const,measureReal_univ_eq_one,one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul]
    unfold c
    linarith [add_one_le_exp (-1/1000000)]
  let F := fun r : Fin T → Ω => ∏ i, g (r i)
  let ν := Measure.pi (fun _ : Fin T => μ)
  have nn (r) : 0 ≤ F r := prod_nonneg fun _ _ => pos _
  have eq : (∫ r, F r ∂ν) = (∫ a, g a ∂μ)^T := by
    letI : MeasureSpace Ω := ⟨μ⟩
    haveI : SigmaFinite (volume : Measure Ω) := inferInstanceAs (SigmaFinite μ)
    simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin T) g
  have hg : 0 < ∫ a, g a ∂μ := by
    unfold g
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
      integral_const,measureReal_univ_eq_one,one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul]
    unfold c
    linarith [measureReal_nonneg (μ := μ) (s := S)]
  have int : Integrable F ν := by
    by_contra no
    exact (pow_pos hg T).ne' (eq.symm.trans (integral_undef no))
  have a := meas_ge_le_lintegral_div (μ := ν) int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ε := 1) one_ne_zero ENNReal.one_ne_top
  rw [div_one,← ofReal_integral_eq_lintegral_ofReal int (Filter.Eventually.of_forall nn),eq] at a
  refine le_trans ?_ (a.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply measure_mono
    intro r bad
    let B := univ.filter fun i : Fin T => r i ∈ S
    have h : T ≤ 2*B.card := le_of_not_gt fun lt => bad (Sign.median_interval ht _ L U lt)
    suffices 1 ≤ F r by simpa using ENNReal.ofReal_le_ofReal this
    unfold F
    simp_rw [val]
    rw [prod_div_distrib,← prod_filter,prod_const,prod_const,card_univ,Fintype.card_fin,
      ← pow_mul,one_le_div (by unfold c; positivity)]
    exact pow_le_pow_right₀ (by norm_num [c]) h
  · rw [show -(T:ℝ)/1000000 = T*(-1/1000000:ℝ) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ hg.le b T

variable {V I J : Type} [Fintype V] [Fintype I] {P : Finset J}

theorem trial_cont (C : J → I → Vec V) (hp : P.Nonempty) : Continuous (trial C hp) := by
  apply continuous_const.mul
  apply Continuous.finset_inf'_apply hp (f := fun j r => √(score r (C j)))
  intro j _
  unfold score frob
  apply Continuous.sqrt
  apply continuous_finset_sum
  intro i _
  simp_rw [PiLp.norm_sq_eq_of_L2]
  apply continuous_finset_sum
  intro a _
  change Continuous (fun r : Fin 2 → V → ℝ => ‖dot (C j i) (r a) / √(↑(2:ℕ):ℝ)‖^2)
  unfold dot
  fun_prop

theorem claim4 (C : J → I → Vec V) (hp : P.Nonempty) (ht : 0 < T)
    {δ : ℝ} (hd : 0 < δ) (size : 1000000*log (1/δ) ≤ T) :
    let O := P.inf' hp (fun j => √(frob (C j)))
    let M := fun r : Fin T → Fin 2 → V → ℝ => Sign.median ht (fun i => trial C hp (r i))
    Measure.pi (fun _ : Fin T => iid V 2) {r | ¬(O ≤ M r ∧ M r ≤ 6*P.card*O)}
      ≤ ENNReal.ofReal δ := by
  intro O M
  refine (majority (iid V 2) ht O (6*P.card*O) (trial C hp)
    (trial_cont C hp).measurable (single C hp)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [one_div,log_inv] at size
  rw [← log_le_log_iff (by positivity) hd,log_exp]
  linarith

end
end Papers.MatrixQueries.Coarse
