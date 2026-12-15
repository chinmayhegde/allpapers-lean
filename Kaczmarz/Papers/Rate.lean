import Papers.Core
open Real
namespace Papers
theorem geometric_budget {q D ε : ℝ} {t : ℕ} (hq : 0 ≤ q) (he : 0 < ε)
    (budget : log (D/ε) ≤ (t:ℝ)*(1-q)) : q^t*D ≤ ε := by
  by_cases hd : 0 < D
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hd)).trans he.le
  have u := (log_le_iff_le_exp (div_pos hd he)).mp budget
  have b := (div_le_iff₀ he).mp u
  have h : q ≤ exp (q-1) := by linarith [add_one_le_exp (q-1)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq h t) hd.le).trans
  rw [← exp_nat_mul,show (t:ℝ)*(q-1) = -(t*(1-q)) by ring,exp_neg,inv_mul_le_iff₀ (by positivity)]
  exact b

theorem geometric_floor {q D ε b : ℝ} {t : ℕ} (hq : 0 ≤ q) (he : 0 < ε)
    (budget : log (D/ε) ≤ (t:ℝ)*(1-q)) (hb : 0 ≤ b) :
    q^t*D + (1-q^t)*b ≤ ε+b := by
  linarith only [geometric_budget hq he budget,mul_nonneg (pow_nonneg hq t) hb]
end Papers
