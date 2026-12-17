import Papers.Depth.Scalar

namespace Papers.Depth
open Real
variable {N : ℕ} {a c r : ℝ} {x : ℕ → ℝ}

theorem lemma6_below (hc : 0 ≤ c) (hr : 0 ≤ r) (h0 : 0 < x 0)
    (le : x 0 ≤ a) (budget : rate N r c a ≤ 1)
    (rec : ∀ i, x (i+1) = update N r c a (x i)) (t : ℕ) :
    x 0 ≤ x t ∧ x t ≤ x (t+1) ∧ x (t+1) ≤ a := by
  have seq (i : ℕ) : x 0 ≤ x i ∧ x i ≤ a := by
    induction i with
    | zero => exact ⟨le_rfl,le⟩
    | succ i ih =>
      obtain ⟨l,u,_⟩ := up hc hr (h0.le.trans ih.1) ih.2 budget
      rw [rec]
      exact ⟨ih.1.trans l,u⟩
  have h := seq t
  rw [rec]
  exact ⟨h.1,(up hc hr (h0.le.trans h.1) h.2 budget).1,
    (up hc hr (h0.le.trans h.1) h.2 budget).2.1⟩

theorem lemma6_above (hn : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (le : a ≤ x 0) (cap : x 0 ≤ 3/2*a)
    (budget : rate N r c a ≤ 1/3)
    (rec : ∀ i, x (i+1) = update N r c a (x i)) (t : ℕ) :
    a ≤ x (t+1) ∧ x (t+1) ≤ x t ∧ x t ≤ x 0 := by
  have b : rate N r c (3/2*a) ≤ 1 := by
    linarith only [rate_scale N hc hu ha.le (by norm_num : (1:ℝ) ≤ 3/2),budget]
  have step (i : ℕ) (l : a ≤ x i) (h : x i ≤ x 0) :
      a ≤ x (i+1) ∧ x (i+1) ≤ x i := by
    rw [rec]
    have u := down hn hc hr ha l ((rate_mono N hc hr (ha.le.trans l) (h.trans cap)).trans b)
    exact ⟨u.1,u.2.1⟩
  induction t with
  | zero => exact ⟨(step 0 le le_rfl).1,(step 0 le le_rfl).2,le_rfl⟩
  | succ t ih =>
    have h := ih.2.1.trans ih.2.2
    exact ⟨(step _ ih.1 h).1,(step _ ih.1 h).2,h⟩

theorem decay (e : ℕ → ℝ) {q : ℝ} (pos : ∀ i, 0 ≤ e i)
    (step : ∀ i, q*e i ≤ e i - e (i+1)) (t : ℕ) :
    e t ≤ exp (-(t*q))*e 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,show -(((t:ℝ)+1)*q) = -q + -(t*q) by ring,exp_add,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
    linarith only [step t,mul_le_mul_of_nonneg_right (add_one_le_exp (-q)) (pos t)]

theorem below_rate (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (lo : a/2 ≤ x 0) (le : x 0 ≤ a) (budget : rate N r c a ≤ 1)
    (rec : ∀ i, x (i+1) = update N r c a (x i)) (t : ℕ) :
    0 ≤ a-x t ∧ a-x t ≤ exp (-(t*(rate N r c a/4)))*(a-x 0) := by
  have h0 : 0 < x 0 := by linarith
  have s := lemma6_below hc hr h0 le budget rec
  have pos (i) : 0 ≤ a-x i := sub_nonneg.mpr ((s i).2.1.trans (s i).2.2)
  refine ⟨pos t,decay (fun i => a-x i) pos (fun i => ?_) t⟩
  have hp := h0.trans_le (s i).1
  have b : rate N r c a / 4 ≤ rate N r c (x i) := by
    have l : a ≤ 2*x i := by linarith [(s i).1]
    linarith only [rate_mono N hc hr ha.le l,rate_scale N hc hu hp.le (by norm_num : (1:ℝ) ≤ 2)]
  dsimp
  rw [rec]
  linarith only [(up hc hr hp.le (sub_nonneg.mp (pos i)) budget).2.2,
    mul_le_mul_of_nonneg_right b (pos i)]

theorem above_rate (hn : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (le : a ≤ x 0) (cap : x 0 ≤ 3/2*a)
    (budget : rate N r c a ≤ 1/3)
    (rec : ∀ i, x (i+1) = update N r c a (x i)) (t : ℕ) :
    0 ≤ x t-a ∧ x t-a ≤ exp (-(t*rate N r c a))*(x 0-a) := by
  have s := lemma6_above hn hc hr hu ha le cap budget rec
  have pos (i) : 0 ≤ x i-a := sub_nonneg.mpr ((s i).1.trans (s i).2.1)
  refine ⟨pos t,decay (fun i => x i-a) pos (fun i => ?_) t⟩
  have b : rate N r c (x i) ≤ 1 := by
    have l := (s i).2.2.trans cap
    linarith only [rate_mono N hc hr (ha.le.trans (sub_nonneg.mp (pos i))) l,
      rate_scale N hc hu ha.le (by norm_num : (1:ℝ) ≤ 3/2),budget]
  dsimp
  rw [rec]
  linarith only [(down hn hc hr ha (sub_nonneg.mp (pos i)) b).2.2]

theorem half {e q y : ℝ} (he : 0 ≤ e) (hq : 1 ≤ q)
    (h : y ≤ exp (-q)*e) : y ≤ e/2 := by
  rw [exp_neg,inv_mul_eq_div] at h
  exact h.trans (div_le_div_of_nonneg_left he (by norm_num) (by linarith [add_one_le_exp q]))

theorem lemma7 (hn : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (near : |x 0-a| ≤ a/2)
    (rec : ∀ i, x (i+1) = update N r c a (x i)) (t : ℕ) :
    (x 0 ≤ a → rate N r c a ≤ 1 → 4 ≤ t*rate N r c a →
      0 ≤ a-x t ∧ a-x t ≤ |x 0-a|/2) ∧
    (a ≤ x 0 → rate N r c a ≤ 1/3 → 1 ≤ t*rate N r c a →
      0 ≤ x t-a ∧ x t-a ≤ |x 0-a|/2) := by
  rcases abs_le.mp near with ⟨l,u⟩
  constructor
  · intro le b ht
    have h := below_rate hc hr hu ha (by linarith) le b rec t
    rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub]
    exact ⟨h.1,half (sub_nonneg.mpr le) (by linarith) h.2⟩
  · intro le b ht
    have h := above_rate hn hc hr hu ha le (by linarith) b rec t
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact ⟨h.1,half (sub_nonneg.mpr le) ht h.2⟩
end Papers.Depth
