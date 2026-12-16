import Papers.Depth.Convergence

namespace Papers.Depth
open Real
variable {N k : ℕ} {a c r ε : ℝ} {x : ℕ → ℝ}

/-- Reciprocal progress before the target midpoint, k=N-2. -/
theorem progress {v : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hk : (N:ℝ)*r = k)
    (hv : 0 < v) (le : v ≤ a/2) (step : k*c*a*a^r ≤ 1/3) :
    1/(update N r c a v)^r + k*c*a/3 ≤ 1/v^r := by
  have ha : 0 < a := by linarith
  let z := c*(a-v)*v^r
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg hc (by linarith)) (by positivity)
  have eq : (update N r c a v)^r = v^r*(1+z)^k := by
    unfold update
    rw [mul_rpow hv.le (pow_nonneg (show 0 ≤ 1+z by positivity) N),
      ← rpow_natCast_mul (show 0 ≤ 1+z by positivity),hk,rpow_natCast]
  let p := (k:ℝ)*c*a*v^r
  have hp : 0 ≤ p := by unfold p; positivity
  have small : p ≤ 1 := by
    unfold p
    linarith only [step,mul_le_mul_of_nonneg_left (rpow_le_rpow hv.le (by linarith : v ≤ a) hr)
      (show 0 ≤ (k:ℝ)*c*a by positivity)]
  have b : 1+p/2 ≤ (1+z)^k := by
    apply le_trans _ (one_add_mul_le_pow (a := z) (by linarith) k)
    unfold p z
    linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ (k:ℝ)*c*v^r by positivity)]
  have d : 1/(1+z)^k ≤ 1-p/3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1-p/3),
      mul_le_mul_of_nonneg_left small hp]
  rw [eq]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hv r)
  rw [add_mul]
  have cancel : 1/(v^r*(1+z)^k)*v^r = 1/(1+z)^k := by field_simp
  rw [cancel,one_div (v^r),inv_mul_cancel₀ (rpow_pos_of_pos hv r).ne']
  unfold p at d
  linarith

theorem initial_budget (hn : 3 ≤ (N:ℝ)) (hk : (N:ℝ)-2 = k)
    (hc : 0 ≤ c) (h0 : 0 < x 0) (le : x 0 ≤ a/2)
    (step : 2*k*c*a^(2+r) ≤ x 0) :
    k*c*a*a^r ≤ 1/3 ∧ rate N r c a ≤ 1 := by
  have ha : 0 < a := by linarith
  rw [rpow_add ha,rpow_two] at step
  have b : k*c*a*a^r ≤ 1/3 := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [step,le,ha]
  refine ⟨b,?_⟩
  unfold rate
  have h : (N:ℝ) ≤ 3*k := by linarith
  linarith only [b,mul_le_mul_of_nonneg_right h (show 0 ≤ c*a*a^r by positivity)]

/-- One spare step handles the transition between the two real time budgets. -/
theorem lemma8 (hn : 3 ≤ (N:ℝ)) (hk : (N:ℝ)-2 = k) (ratio : (N:ℝ)*r = k)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (h0 : 0 < x 0) (le : x 0 ≤ a/2)
    (step : 2*k*c*a^(2+r) ≤ x 0 ∨ (k*c*a*a^r ≤ 1/3 ∧ rate N r c a ≤ 1))
    (rec : ∀ i, x (i+1) = update N r c a (x i)) (t : ℕ)
    (time : 3 ≤ ((t:ℝ)+1)*(k*c*a*(x 0)^r)) :
    a/2 ≤ x t ∧ x t ≤ a := by
  have ha : 0 < a := by linarith
  obtain ⟨small,budget⟩ := step.elim (initial_budget hn hk hc h0 le) id
  have s := lemma6_below hc hr h0 (by linarith : x 0 ≤ a) budget rec
  refine ⟨?_,(s t).2.1.trans (s t).2.2⟩
  by_contra! h
  have mono : Monotone x := monotone_nat_of_le_succ fun i => (s i).2.1
  have aux (i : ℕ) (hi : i ≤ t) :
      1/(x i)^r + i*(k*c*a/3) ≤ 1/(x 0)^r := by
    induction i with
    | zero => simp
    | succ i ih =>
      have l := (mono (by omega : i ≤ t)).trans h.le
      have p := progress hc hr ratio (h0.trans_le (s i).1) l small
      rw [rec,Nat.cast_succ]
      linarith only [p,ih (by omega)]
  have last : (k:ℝ)*c*a/3 < 1/(x t)^r := by
    apply (lt_div_iff₀ (rpow_pos_of_pos (h0.trans_le (s t).1) _)).mpr
    linarith only [small,mul_le_mul_of_nonneg_left
      (rpow_le_rpow (h0.le.trans (s t).1) (by linarith : x t ≤ a) hr)
      (show 0 ≤ (k:ℝ)*c*a by positivity)]
  have b : 1/(x 0)^r ≤ ((t:ℝ)+1)*(k*c*a/3) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [time])
  linarith only [b,last,aux t le_rfl]

theorem accuracy {q e y : ℝ} (he : 0 < e) (hε : 0 < ε)
    (time : log (e/ε) ≤ q) (h : y ≤ exp (-q)*e) : y ≤ ε := by
  have b := exp_le_exp.mpr time
  rw [exp_log (by positivity)] at b
  rw [exp_neg,inv_mul_eq_div] at h
  exact h.trans ((div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hε).mp b]))

theorem lemma9_near (hn : 3 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (near : |x 0-a| ≤ a/2) (hε : 0 < ε) (lt : ε < |x 0-a|)
    (budget : rate N r c a ≤ 1/3) (rec : ∀ i, x (i+1) = update N r c a (x i))
    (t : ℕ) (time : 6*log (|x 0-a|/ε) ≤ t*rate N r c a) : |x t-a| ≤ ε := by
  have l := log_nonneg ((le_div_iff₀ hε).mpr (by linarith : 1*ε ≤ |x 0-a|))
  obtain ⟨p,j⟩ := abs_le.mp near
  rcases le_total (x 0) a with u|u
  · have h := below_rate hc hr hu ha (by linarith) u (by linarith : rate N r c a ≤ 1) rec t
    rw [abs_of_nonpos (sub_nonpos.mpr u),neg_sub] at lt l time
    rw [abs_of_nonpos (by linarith [h.1] : x t-a ≤ 0),neg_sub]
    exact accuracy (hε.trans lt) hε (by linarith) h.2
  · have h := above_rate (by linarith : 1 ≤ (N:ℝ)) hc hr hu ha u (by linarith) budget rec t
    rw [abs_of_nonneg (sub_nonneg.mpr u)] at lt l time
    rw [abs_of_nonneg h.1]
    exact accuracy (hε.trans lt) hε (by linarith) h.2

theorem lemma9_far (hn : 3 ≤ (N:ℝ)) (hk : (N:ℝ)-2 = k) (ratio : (N:ℝ)*r = k)
    (hc : 0 < c) (hr : 0 ≤ r) (hu : r ≤ 1) (h0 : 0 < x 0) (le : x 0 ≤ a/2)
    (step : 2*k*c*a^(2+r) ≤ x 0 ∨ (k*c*a*a^r ≤ 1/3 ∧ rate N r c a ≤ 1)) (hε : 0 < ε)
    (rec : ∀ i, x (i+1) = update N r c a (x i)) (t : ℕ)
    (time : 6*log (|x 0-a|/ε)/rate N r c a + 3/(k*c*a*(x 0)^r) ≤ t) :
    a-ε ≤ x t ∧ x t ≤ a := by
  have ha : 0 < a := by linarith
  have kn : 0 < (k:ℝ) := by linarith
  have nn : 0 < (N:ℝ) := by linarith
  have rp : 0 < rate N r c a := by unfold rate; positivity
  have bud := (step.elim (initial_budget hn hk hc.le h0 le) id).2
  have s := lemma6_below hc.le hr h0 (by linarith : x 0 ≤ a) bud rec
  refine ⟨?_,(s t).2.1.trans (s t).2.2⟩
  rw [abs_of_nonpos (by linarith : x 0-a ≤ 0),neg_sub] at time
  by_cases easy : a-x 0 ≤ ε
  · linarith [(s t).1]
  let w := 3/(k*c*a*(x 0)^r)
  let i := ⌊w⌋₊
  have iw : (i:ℝ) ≤ w := Nat.floor_le (by unfold w; positivity)
  have low : 0 ≤ log ((a-x 0)/ε) :=
    log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have tt : 6*log ((a-x 0)/ε)/rate N r c a + w ≤ t := time
  have it : i ≤ t := by
    exact_mod_cast (show (i:ℝ) ≤ t by linarith [show 0 ≤ 6*log ((a-x 0)/ε)/rate N r c a by positivity])
  have hit : 3 ≤ ((i:ℝ)+1)*(k*c*a*(x 0)^r) :=
    (div_le_iff₀ (by positivity)).mp (Nat.lt_floor_add_one w).le
  have mid := lemma8 hn hk ratio hc.le hr h0 le step rec i hit
  have b := below_rate hc.le hr hu ha (x := fun j => x (i+j)) mid.1 mid.2 bud
    (fun j => by simp only [← Nat.add_assoc,rec (i+j)]) (t-i)
  simp only [Nat.add_zero,Nat.add_sub_of_le it] at b
  have h : a-x t ≤ exp (-(↑(t-i)*(rate N r c a/4)))*(a-x 0) :=
    b.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (s i).1 _) (exp_pos _).le)
  have T : log ((a-x 0)/ε) ≤ ↑(t-i)*(rate N r c a/4) := by
    rw [Nat.cast_sub it]
    have q : 6*log ((a-x 0)/ε)/rate N r c a ≤ (t:ℝ)-i := by linarith
    linarith only [(div_le_iff₀ rp).mp q,low]
  linarith [accuracy (by linarith : 0 < a-x 0) hε T h]
end Papers.Depth
