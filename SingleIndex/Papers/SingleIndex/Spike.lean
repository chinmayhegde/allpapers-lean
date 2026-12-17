import Papers.SingleIndex.PolarIntegral
import Papers.SingleIndex.Dudley

/-! Why the expectation theorem needs a condition on versions. This example
uses the ordinary distance on [0,1], not a degenerate pseudometric. -/
open Set MeasureTheory Real Filter
noncomputable section
namespace Papers.SingleIndex.Spike
open Gaussian
abbrev T := ↥(Icc (0:ℝ) 1)
instance : Nonempty T := ⟨0,by simp⟩

def μ : Measure ℝ := volume.restrict (Icc 0 1)
instance : NoAtoms μ := by unfold μ; infer_instance
instance : IsProbabilityMeasure μ := by
  constructor
  rw [μ,Measure.restrict_apply_univ, Real.volume_Icc]; simp

theorem unit (t : T) : ‖t.val‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact t.property.2

def interval := polarSpace (fun _ : Unit => (1:ℝ)) (fun t : T => t.val)
  zero_lt_one (fun _ => by simp) unit

theorem ordinary (t u : T) : interval.d t u = dist t.val u.val := by
  change ‖fun _ : Unit => (inner (1:ℝ) (t.val-u.val) : ℝ)‖ = _
  rw [pi_norm_const,RCLike.inner_apply,map_one,mul_one,dist_eq_norm]

theorem finite : Integrable interval.H :=
  (polar_integral (fun _ : Unit => (1:ℝ)) (fun t : T => t.val)
    zero_lt_one (fun _ => by simp) unit).1

def X (a : ℝ) (t : T) (ω : ℝ) := if ω = t.val then a else 0

theorem null (a : ℝ) (t : T) : X a t =ᵐ[μ] fun _ => 0 := by
  have h : ∀ᵐ ω ∂μ, ω ≠ t.val := by
    rw [ae_iff]
    simp
  filter_upwards [h] with ω hw
  exact if_neg hw

theorem peak_eq (a : ℝ) : peak (X a) =ᵐ[μ] fun _ => |a| := by
  filter_upwards [show ∀ᵐ ω ∂μ, ω ∈ Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc] with ω hw
  have h (t : T) : |X a t ω| ≤ |a| := by unfold X; split <;> simp
  refine le_antisymm (ciSup_le h) ?_
  have hb : BddAbove (range fun t => |X a t ω|) := ⟨|a|, by rintro _ ⟨t,rfl⟩; exact h t⟩
  simpa only [X,if_true,peak] using le_ciSup hb (⟨ω,hw⟩ : T)

/-- For every proposed constant, all the one-point and two-point laws
are those of the zero process, but the sample supremum has larger mean
than the proposed bound. The entropy integral is finite. -/
theorem no_unrestricted_expectation (C : ℝ) (hc : 0 ≤ C) :
    ∃ a : ℝ, Integrable interval.H ∧
      (∀ t, Measurable (X a t) ∧ Integrable (X a t) μ ∧ (∫ ω, X a t ω ∂μ) = 0) ∧
      Increments μ interval.d (X a) ∧ BoundedPaths (X a) ∧ Integrable (peak (X a)) μ ∧
      C * ((⨅ t, ∫ ω, |X a t ω| ∂μ) + interval.J) < ∫ ω, peak (X a) ω ∂μ := by
  let a := C * interval.J + 1
  have hn := interval.J_nonneg
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,finite,?_,?_,?_,(integrable_const _).congr (peak_eq a).symm,?_⟩
  · intro t
    refine ⟨Measurable.ite (measurableSet_singleton _) measurable_const measurable_const,
      (integrable_const _).congr (null a t).symm,?_⟩
    rw [integral_congr_ae (null a t), integral_zero]
  · intro t u r z hr _ hz
    have he : {ω | r*z < |X a t ω - X a u ω|} =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [null a t,null a u] with ω ht hu
      change (r*z < |X a t ω - X a u ω|) = False
      simp [ht,hu,not_lt.mpr (mul_nonneg hr.le hz)]
    rw [measureReal_congr he,measureReal_empty]; positivity
  · intro ω
    refine ⟨|a|,?_⟩
    rintro _ ⟨t,rfl⟩
    change |X a t ω| ≤ |a|
    unfold X
    split <;> simp
  have he (t : T) : (∫ ω, |X a t ω| ∂μ) = 0 := by
    rw [integral_congr_ae (show (fun ω => |X a t ω|) =ᵐ[μ] fun _ => (0:ℝ) from by
      filter_upwards [null a t] with ω h; simp [h]),integral_zero]
  simp only [he,ciInf_const,zero_add,integral_congr_ae (peak_eq a),integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,abs_of_pos ha]
  unfold a
  linarith

end Papers.SingleIndex.Spike
