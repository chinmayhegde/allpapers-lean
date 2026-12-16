import Papers.LowRank.Descent

open scoped InnerProductSpace
open Module Finset
namespace Papers.LowRank
noncomputable section

def factor (c m M η : ℝ) :=
  Real.sqrt (1+2*c) * Real.sqrt (1+M^2*η^2-2*m*η)

/-- Both printed intervals include η=1 for m=1, M=2, independently of the
auxiliary parameter. Even r=101, k=1 and C=3 meet the printed rank tests. -/
theorem interval_failure (a : ℝ) :
    2 < (3:ℝ) ∧ 3/(1-(1:ℝ)/2)*(2/1)^4*1 < 101 ∧ (3:ℝ)*(2/1)^4*1 < 101 ∧
    (1-Real.sqrt a)/2 ≤ 1 ∧ (1:ℝ) ≤ (1+Real.sqrt a)/1 ∧
    ∀ c : ℝ, 0 ≤ c → 1 < factor c 1 2 1 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by linarith [Real.sqrt_nonneg a],
    by linarith [Real.sqrt_nonneg a],?_⟩
  intro c hc
  unfold factor
  rw [← Real.sqrt_mul (by positivity)]
  apply (Real.lt_sqrt zero_le_one).mpr
  linarith

/-- Correct descent criterion at the minimizer of the quadratic rate. -/
theorem contract_optimal {c m M : ℝ} (hc : 0 ≤ c) (hM : 0 < M)
    (margin : 2*c*(M^2-m^2) < m^2) :
    factor c m M (m/M^2) < 1 := by
  unfold factor
  rw [← Real.sqrt_mul (by positivity)]
  apply (Real.sqrt_lt' zero_lt_one).mpr
  rw [show 1+M^2*(m/M^2)^2-2*m*(m/M^2) = (M^2-m^2)/M^2 by field_simp; ring,
    ← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

/-- Explicit sufficient oversampling of order k (M/m)^4 / b for b ≤ 1. -/
theorem contract_rank {k r b m M : ℝ} (hk : 0 ≤ k) (hb : 0 < b)
    (hm : 0 < m) (hM : 0 < M) (hr : k + 4*k/b*(M/m)^4 < r) :
    factor (excess r k b) m M (m/M^2) < 1 := by
  have hd : 0 < r-k := by linarith [show 0 ≤ 4*k/b*(M/m)^4 by positivity]
  have h : 2 * Real.sqrt k * M^2 < m^2 * (Real.sqrt b * Real.sqrt (r-k)) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk, Real.sq_sqrt hb.le,
      Real.sq_sqrt hd.le]
    have hh : 4*k/b*(M/m)^4 < r-k := by linarith
    rw [div_pow, div_mul_div_comm, div_lt_iff₀ (by positivity)] at hh
    linarith
  apply contract_optimal (by unfold excess; positivity) hM
  have ha : 2*excess r k b*M^2 < m^2 := by
    unfold excess
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact h
  have hc : 0 ≤ excess r k b := by unfold excess; positivity
  linarith [mul_nonneg hc (sq_nonneg m)]

/-- Corrected Theorem 9. Use the eigenbasis of the full symmetric step
as input and output coordinates. Only the diagonal of the PSD target
is needed. Positive truncation is padded with zeros if necessary. -/
theorem positive_step {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : OrthonormalBasis ι ℝ E) (S : Finset ι) (a : ι → ℝ)
    (x y : Columns ι E) (F : Columns ι E → ℝ) (G : Columns ι E → Columns ι E)
    {t m M : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (hM : 0 < M)
    (hx : finrank ℝ (col x) ≤ S.card) (hr : finrank ℝ (col y) < S.card)
    (rankBudget : let k : ℝ := finrank ℝ (col y)
                  k + 4*k*(M/m)^4 < S.card)
    (curv : ∀ J : Submodule ℝ E, finrank ℝ J ≤ 2*S.card + finrank ℝ (col y) →
      Restricted J F G m M)
    (eig : ∀ i, (x-(m/M^2) • G x) i = a i • u i)
    (psd : ∀ i, 0 ≤ ⟪u i,y i⟫_ℝ)
    (keep : ∀ i ∈ S, t ≤ (max (a i) 0)^2) (drop : ∀ i ∈ Sᶜ, (max (a i) 0)^2 ≤ t) :
    let z := cut S (fun i => max (a i) 0 • u i)
    let c := excess S.card (finrank ℝ (col y)) 1
    let ρ := factor c m M (m/M^2)
    ρ < 1 ∧ ‖z-y‖ ≤ ρ*‖x-y‖ + Real.sqrt (1+2*c)*(m/M^2)*‖compress (joint x z y) (G y)‖ := by
  intro z c ρ
  refine ⟨contract_rank (by positivity) zero_lt_one hm hM (by simpa using rankBudget), ?_⟩
  refine spectral_step u S (fun i => max (a i) 0) x y F G ht zero_lt_one hm.le hM
    (by positivity) hx hr (.inl rfl) curv ?_ (by simpa using keep) drop
  intro i
  rw [eig]
  rcases le_total 0 (a i) with h|h
  · exact .inl (by simp [max_eq_left h])
  · exact .inr ⟨max_eq_right h, by rw [real_inner_smul_left]; exact mul_nonpos_of_nonpos_of_nonneg h (psd i)⟩

end
end Papers.LowRank
