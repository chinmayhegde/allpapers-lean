import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Real MeasureTheory Filter
namespace Papers.SingleIndex
variable {Ω K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Markov's inequality at order n. The zero-moment case cannot be
handled by cancelling a positive denominator. -/
theorem root_tail {Y : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hi : Integrable (fun ω => |Y ω|^n) μ) :
    μ.real {ω | exp 1 * (∫ w, |Y w|^n ∂μ)^(1/(n:ℝ)) < |Y ω|} ≤ exp (-(n:ℝ)) := by
  let m := ∫ w, |Y w|^n ∂μ
  have hm : 0 ≤ m := integral_nonneg fun _ => by positivity
  have hf : 0 ≤ᵐ[μ] (fun ω => |Y ω|^n) := Eventually.of_forall fun _ => by positivity
  rcases hm.eq_or_lt with h|h
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae hf hi).mp h.symm
    apply le_trans (b := (0:ℝ)) _ (exp_pos _).le
    apply le_of_eq
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    have hh : ∀ᵐ ω ∂μ, |Y ω| ≤ exp 1 * m^(1/(n:ℝ)) := by
      filter_upwards [hzero] with ω hw
      rw [show |Y ω| = 0 from not_ne_iff.mp fun h => pow_ne_zero n h hw]
      positivity
    simpa only [not_le] using ae_iff.mp hh
  have he : (exp 1 * m^(1/(n:ℝ)))^n = exp n * m := by
    rw [mul_pow, ← rpow_mul_natCast hm, one_div, inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),
      rpow_one, ← exp_nat_mul, mul_one]
  refine (measureReal_mono (s₂ := {ω | exp n * m ≤ |Y ω|^n}) ?_).trans ?_
  · intro ω hw
    change exp n * m ≤ |Y ω|^n
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) (le_of_lt hw) n
  apply le_of_mul_le_mul_left _ (show 0 < exp n * m by positivity)
  rw [mul_right_comm (exp n) m (exp (-(n:ℝ))), ← exp_add, add_neg_cancel, exp_zero, one_mul]
  exact mul_meas_ge_le_integral_of_nonneg hf hi _

/-- The stronger failure-probability bound δ, from integer moments alone.
The coefficient 9 is uniform in the number of terms. -/
theorem lemma20 [Fintype K] (Y : Ω → ℝ) (A α : K → ℝ) {a δ : ℝ}
    (ha : 0 ≤ a) (hA : ∀ k, 0 ≤ A k) (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (hi : ∀ n : ℕ, 0 < n → Integrable (fun ω => |Y ω|^n) μ)
    (hm : ∀ n : ℕ, 0 < n → (∫ ω, |Y ω|^n ∂μ)^(1/(n:ℝ)) ≤ a + ∑ k, A k * (n:ℝ)^(α k))
    (hd : 0 < δ) (hd' : δ < 1/2) :
    μ.real {ω | 9 * (a + ∑ k, A k * log (1/δ) ^ (α k)) < |Y ω|} ≤ δ := by
  let L := log (1/δ)
  have hl : 1/2 < L := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2) ((le_div_iff₀ hd).mpr (by linarith : 2*δ ≤ 1))
    unfold L
    linarith [log_two_gt_d9]
  have hL : 0 < L := by linarith
  let n := ⌈L⌉₊
  have hn : L ≤ n := Nat.le_ceil _
  have hp : 0 < n := by exact_mod_cast (lt_of_lt_of_le hL hn)
  have hs : (∑ k, A k * (n:ℝ)^(α k)) ≤ 3 * ∑ k, A k * L^(α k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have he : (n:ℝ) ≤ 3*L := by
      unfold n
      linarith [Nat.ceil_lt_add_one hL.le]
    rw [mul_left_comm (3:ℝ)]
    refine mul_le_mul_of_nonneg_left ((rpow_le_rpow (by positivity) he (hα k).1).trans ?_) (hA k)
    rw [Real.mul_rpow (by norm_num) hL.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 3) (hα k).2).trans_eq (rpow_one _)) (by positivity)
  refine (measureReal_mono ?_).trans ((root_tail hp (hi n hp)).trans ?_)
  · intro ω hw
    apply lt_of_le_of_lt _ (show 9 * (a + ∑ k, A k * L ^ (α k)) < |Y ω| from hw)
    have hb : 0 ≤ (∫ w, |Y w|^n ∂μ) := integral_nonneg (fun _ => by positivity)
    refine (mul_le_mul (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) (hm n hp)
      (Real.rpow_nonneg hb _) (by norm_num)).trans ?_
    linarith
  · have he : exp (-L) = δ := by
      unfold L
      rw [exp_neg, exp_log (by positivity), one_div, inv_inv]
    exact (exp_le_exp.mpr (neg_le_neg hn)).trans_eq he

end Papers.SingleIndex
