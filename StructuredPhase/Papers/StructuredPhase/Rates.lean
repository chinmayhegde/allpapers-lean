import Papers.StructuredPhase.Descent

open Papers.Graph Papers.Graph.Normal Papers.Phase Papers.Embedding MeasureTheory Real Finset
open scoped ENNReal
noncomputable section
namespace Papers.StructuredPhase
variable {m s R n k : ℕ}

theorem penalty_bound (hr : 0 < R) :
    penalty m s R ≤ 8*(R:ℝ≥0∞)^4 * 40000^(4*s) * prob m := by
  have a : rate m (0.1/2) ≤ prob m := by
    unfold rate prob Normal.decay
    apply ENNReal.ofReal_le_ofReal
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have b : tail m ≤ prob m := by
    unfold tail prob Normal.decay
    apply ENNReal.ofReal_le_ofReal
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have u : (1:ℝ≥0∞) ≤ R := by exact_mod_cast hr
  have g : (R:ℝ≥0∞) ≤ (R:ℝ≥0∞)^4 := le_self_pow₀ u (by decide)
  have d : (40000:ℝ≥0∞)^(2*s) ≤ 40000^(4*s) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have t : (R:ℝ≥0∞)*price m (2*s) ≤
      (R:ℝ≥0∞)^4 * (40000^(4*s)*(2*prob m)+40000^(4*s)*prob m) := by
    unfold price risk
    push_cast
    exact mul_le_mul' g (add_le_add (mul_le_mul' d (mul_le_mul_left' a _)) (mul_le_mul' d b))
  unfold penalty bound
  push_cast
  apply (add_le_add le_rfl (add_le_add t t)).trans
  exact le_of_eq (by ring)

/-- Entropy cost of choosing k out of n blocks, including k=n. -/
theorem log_choices (hk : 0 < k) (kn : k ≤ n) (hr : 0 < R) (b : R ≤ n.choose k) :
    log R ≤ k*(1+log ((n:ℝ)/k)) := by
  have hn := hk.trans_le kn
  let t := (k:ℝ)/n
  have ht : 0 < t := by unfold t; positivity
  have h : t^k * R ≤ (t+1)^n := by
    rw [add_pow]
    apply le_trans _ (single_le_sum (f := fun i => t^i * (1:ℝ)^(n-i) * n.choose i)
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le kn)))
    simp only [one_pow,mul_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by positivity)
  have g := h.trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp t) n)
  have l := Real.log_le_log (by positivity) g
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,
    show (n:ℝ)*t = k by unfold t; field_simp,
    show t = ((n:ℝ)/k)⁻¹ by simp [t],log_inv] at l
  linarith

theorem exponential (hr : 0 < R) {H : ℝ} (hR : log R ≤ H)
    (budget : log 8 + 4*H + 4*s*log 40000 < (m:ℝ)/200000000) :
    penalty m s R < ENNReal.ofReal (exp (-(m:ℝ)/200000000)) := by
  apply lt_of_le_of_lt (penalty_bound hr)
  have b : 8*(R:ℝ)^4 * 40000^(4*s) * exp (m*(-Normal.decay)) < exp (-(m:ℝ)/200000000) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,log_exp]
    push_cast
    unfold Normal.decay
    linarith
  have e := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr b
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at e
  exact e

end Papers.StructuredPhase
