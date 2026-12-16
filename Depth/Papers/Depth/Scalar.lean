import Papers.Depth.Main

namespace Papers.Depth
open Real
noncomputable section
variable {N : ℕ} {x a c r R : ℝ}

/-- In (19), c = 2Nη and r = (N-2)/N. -/
def update (N : ℕ) (r c a x : ℝ) := x * (1 + c * (a-x) * x^r)^N

def rate (N : ℕ) (r c x : ℝ) := N*c*x*x^r

theorem rate_mono (N : ℕ) (hc : 0 ≤ c) (hr : 0 ≤ r) (hx : 0 ≤ x) (h : x ≤ R) :
    rate N r c x ≤ rate N r c R :=
  mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) (rpow_le_rpow hx h hr)
    (by positivity) (by have := hx.trans h; positivity)

theorem rate_scale (N : ℕ) (hc : 0 ≤ c) (hr : r ≤ 1) (ha : 0 ≤ a)
    {k : ℝ} (hk : 1 ≤ k) :
    rate N r c (k*a) ≤ k^2 * rate N r c a := by
  have hk0 : 0 ≤ k := by linarith
  unfold rate
  rw [mul_rpow hk0 ha]
  have h := rpow_le_rpow_of_exponent_le hk hr
  rw [rpow_one] at h
  linarith only [mul_le_mul_of_nonneg_right h
    (show 0 ≤ (N:ℝ)*c*k*a*a^r by positivity)]

theorem reverse_bernoulli {z : ℝ} (hz : 0 ≤ 1+z) (N : ℕ) :
    (1+z)^N * (1-N*z) ≤ 1 := by
  by_cases h : z ≤ 1
  · have b := one_add_mul_le_pow (a := -z) (by linarith) N
    rw [mul_neg,← sub_eq_add_neg] at b
    refine (mul_le_mul_of_nonneg_left b (pow_nonneg hz N)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hz (by linarith)) (by nlinarith [sq_nonneg z])
  · cases N with
    | zero => simp
    | succ n =>
      apply le_trans _ zero_le_one
      apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hz _)
      rw [Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem up (hc : 0 ≤ c) (hr : 0 ≤ r) (hx : 0 ≤ x) (h : x ≤ a)
    (budget : rate N r c a ≤ 1) :
    x ≤ update N r c a x ∧ update N r c a x ≤ a ∧
    rate N r c x * (a-x) ≤ update N r c a x - x := by
  have ha := hx.trans h
  let z := c*(a-x)*x^r
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h)) (by positivity)
  have low := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := z) (by linarith) N) hx
  have hh : x ≤ a * (1-N*z) := by
    have m := rpow_le_rpow hx h hr
    unfold rate at budget
    unfold z
    linarith only [mul_le_mul_of_nonneg_left m
      (show 0 ≤ (N:ℝ)*c*a*(a-x) from mul_nonneg (by positivity) (sub_nonneg.mpr h)),
      mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr h)]
  change x ≤ x*(1+z)^N ∧ x*(1+z)^N ≤ a ∧ _ ≤ x*(1+z)^N-x
  refine ⟨by linarith only [low,show 0 ≤ x*N*z by positivity], ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (1+z)^N by positivity),
      mul_le_mul_of_nonneg_left (reverse_bernoulli (by linarith : 0 ≤ 1+z) N) ha]
  · unfold rate
    unfold z at *
    linarith only [low]

theorem base_pos (hn : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) (ha : 0 < a) (hx : 0 < x)
    (budget : rate N r c x ≤ 1) : 0 < 1+c*(a-x)*x^r := by
  unfold rate at budget
  rcases hc.eq_or_lt with he|hp
  · simp [← he]
  linarith only [budget,mul_le_mul_of_nonneg_right hn (show 0 ≤ c*x*x^r by positivity),
    show 0 < c*a*x^r by positivity]

theorem down (hn : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (ha : 0 < a) (h : a ≤ x)
    (budget : rate N r c x ≤ 1) :
    a ≤ update N r c a x ∧ update N r c a x ≤ x ∧
    rate N r c a * (x-a) ≤ x - update N r c a x := by
  have hx := ha.trans_le h
  let z := c*(a-x)*x^r
  have hz : 0 < 1+z := base_pos hn hc ha hx budget
  have low := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := z) (by linarith) N) hx.le
  have h1 : a ≤ x*(1+z)^N := by
    unfold rate at budget
    unfold z at *
    linarith only [low,mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr h)]
  refine ⟨h1, mul_le_of_le_one_right hx.le (pow_le_one₀ hz.le ?_), ?_⟩
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr h)) (by positivity))
  · have m := mul_le_mul h1 (rpow_le_rpow ha.le h hr) (by positivity) (by positivity)
    have b := mul_le_mul_of_nonneg_left (reverse_bernoulli hz.le N) hx.le
    unfold update rate
    unfold z at *
    linarith only [b,mul_le_mul_of_nonneg_right m
      (show 0 ≤ (N:ℝ)*c*(x-a) from mul_nonneg (by positivity) (sub_nonneg.mpr h))]

end
end Papers.Depth
