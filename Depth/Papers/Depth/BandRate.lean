import Papers.Depth.NoiseBand
import Papers.Depth.Hitting

namespace Papers.Depth
open Real
variable {N : ℕ} {a c r B L : ℝ} {z e : ℕ → ℝ}

noncomputable def excess (a B x : ℝ) := max (|x-a|-B) 0

theorem band_rate (hn : 3 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (small : B ≤ a/5) (step : rate N r c a ≤ 1/3)
    (hL : 1 ≤ L) (floor : a ≤ L*(a-B)) (init : a ≤ L*z 0) (cap : z 0 ≤ 6/5*a)
    (err : ∀ i, |e i| ≤ B)
    (rec : ∀ i, z (i+1) = update N r c (a-e i) (z i)) (t : ℕ) :
    excess a B (z t) ≤ exp (-(t*(rate N r c a/L^2)))*excess a B (z 0) := by
  have lp : 0 < L := by linarith
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have bd : rate N r c (6/5*a) ≤ 1 := by
    linarith only [step,rate_scale N hc hu ha.le (by norm_num : (1:ℝ) ≤ 6/5)]
  have pos (v : ℝ) (h : a ≤ L*v) : 0 < v := pos_of_mul_pos_right (ha.trans_le h) lp.le
  have lower (v : ℝ) (h : a ≤ L*v) : rate N r c a/L^2 ≤ rate N r c v := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [rate_mono N hc hr ha.le h,rate_scale N hc hu (pos v h).le hL]
  have limits (i) : a ≤ L*z i ∧ z i ≤ 6/5*a := by
    induction i with
    | zero => exact ⟨init,cap⟩
    | succ i ih =>
      obtain ⟨l,u⟩ := abs_le.mp (err i)
      have p := pos _ ih.1
      have h : a ≤ L*(a-e i) := floor.trans (mul_le_mul_of_nonneg_left (by linarith) lp.le)
      rw [rec]
      refine ⟨?_,(stays h1 hc hr (pos _ h) p ih.2 (by linarith) bd).2⟩
      rcases le_total (z i) (a-e i) with j|j
      · exact ih.1.trans (mul_le_mul_of_nonneg_left
          (up hc hr p.le j ((rate_mono N hc hr (pos _ h).le (by linarith : a-e i ≤ 6/5*a)).trans bd)).1 lp.le)
      · exact h.trans (mul_le_mul_of_nonneg_left
          (down h1 hc hr (pos _ h) j ((rate_mono N hc hr p.le ih.2).trans bd)).1 lp.le)
  apply decay (fun i => excess a B (z i)) (fun _ => le_max_right _ _)
  intro i
  have h := limits i
  have p := pos _ h.1
  have v := (rate_mono N hc hr p.le h.2).trans bd
  have q := lower _ h.1
  obtain ⟨l,u⟩ := abs_le.mp (err i)
  have hp : a ≤ L*(a-e i) := floor.trans (mul_le_mul_of_nonneg_left (by linarith) lp.le)
  have nn : 0 ≤ excess a B (z i) := le_max_right _ _
  by_cases zero : excess a B (z (i+1)) ≤ 0
  · linarith only [zero,mul_le_mul_of_nonneg_right (q.trans v) nn]
  have out : B < |z (i+1)-a| := by
    unfold excess at zero
    by_contra! no
    exact zero (max_le (by linarith) le_rfl)
  have after := max_eq_left (sub_nonneg.mpr out.le)
  rw [excess,excess,after]
  rcases le_total (z i) (a-e i) with j|j
  · obtain ⟨lo,hi,g⟩ := up hc hr p.le j
      ((rate_mono N hc hr (pos _ hp).le (by linarith : a-e i ≤ 6/5*a)).trans bd)
    rw [← rec i] at lo hi g
    have b : z (i+1)-a < -B := by rcases lt_abs.mp out with o|o <;> linarith
    have hb := (abs_nonneg _).trans (err i)
    rw [abs_of_neg (by linarith : z i-a < 0),abs_of_neg (by linarith : z (i+1)-a < 0),
      max_eq_left (by linarith)]
    have rp : 0 ≤ rate N r c (z i) := by unfold rate; positivity
    linarith only [g,mul_le_mul q (by linarith : -(z i-a)-B ≤ a-e i-z i)
      (by linarith) rp]
  · obtain ⟨lo,hi,g⟩ := down h1 hc hr (pos _ hp) j v
    rw [← rec i] at lo hi g
    have b : B < z (i+1)-a := by rcases lt_abs.mp out with o|o <;> linarith
    have hb := (abs_nonneg _).trans (err i)
    rw [abs_of_pos (by linarith : 0 < z i-a),abs_of_pos (by linarith : 0 < z (i+1)-a),
      max_eq_left (by linarith)]
    have rp : 0 ≤ rate N r c (a-e i) := by have := pos _ hp; unfold rate; positivity
    linarith only [g,mul_le_mul (lower _ hp) (by linarith : z i-a-B ≤ z i-(a-e i))
      (by linarith) rp]


theorem band_half (hn : 3 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (small : B ≤ a/5) (step : rate N r c a ≤ 1/3)
    (hL : 1 ≤ L) (floor : a ≤ L*(a-B)) (init : a ≤ L*z 0) (cap : z 0 ≤ 6/5*a)
    (err : ∀ i, |e i| ≤ B) (gap : 4*B ≤ |z 0-a|)
    (rec : ∀ i, z (i+1) = update N r c (a-e i) (z i)) (t : ℕ)
    (time : 2*L^2 ≤ t*rate N r c a) :
    |z t-a| ≤ |z 0-a|/2 := by
  have h := band_rate hn hc hr hu ha small step hL floor init cap err rec t
  have lp : 0 < L := by linarith
  have b : 2 ≤ t*(rate N r c a/L^2) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr time
  have d := add_one_le_exp (t*(rate N r c a/L^2))
  rw [exp_neg,inv_mul_eq_div] at h
  have g : excess a B (z t) ≤ excess a B (z 0)/3 :=
    h.trans (div_le_div_of_nonneg_left (le_max_right _ _) (by norm_num) (by linarith))
  have hb := (abs_nonneg _).trans (err 0)
  unfold excess at g
  rw [max_eq_left (by linarith : 0 ≤ |z 0-a|-B)] at g
  linarith [(le_max_left _ _).trans g]

theorem lemma12 (hn : 3 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (small : B ≤ a/5) (step : rate N r c a ≤ 1/3)
    (err : ∀ i, |e i| ≤ B)
    (rec : ∀ i, z (i+1) = update N r c (a-e i) (z i)) (t : ℕ) :
    ((a-B)/2 ≤ z 0 → z 0 ≤ a-5*B → 25/2 ≤ t*rate N r c a → |z t-a| ≤ |z 0-a|/2) ∧
    (a+4*B < z 0 → z 0 < 6/5*a → 8 ≤ t*rate N r c a → |z t-a| ≤ |z 0-a|/2) := by
  have hb := (abs_nonneg _).trans (err 0)
  constructor
  · intro l u time
    apply band_half hn hc hr hu ha small step (by norm_num : (1:ℝ) ≤ 5/2)
      (by linarith) (by linarith) (by linarith) err _ rec t (by linarith)
    linarith [neg_le_abs (z 0-a)]
  · intro l u time
    apply band_half hn hc hr hu ha small step (by norm_num : (1:ℝ) ≤ 2)
      (by linarith) (by linarith) u.le err _ rec t (by linarith)
    linarith [le_abs_self (z 0-a)]

theorem lemma13_near (hn : 3 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (small : B ≤ a/5) (step : rate N r c a ≤ 1/3)
    (err : ∀ i, |e i| ≤ B) {ε : ℝ} (he : 0 < ε)
    (gap : B+ε < |z 0-a|) (cap : |z 0-a| ≤ a/5)
    (rec : ∀ i, z (i+1) = update N r c (a-e i) (z i)) (t : ℕ)
    (time : 15/2*log (|z 0-a|/ε) ≤ t*rate N r c a) :
    |z t-a| ≤ B+ε := by
  have hb := (abs_nonneg _).trans (err 0)
  obtain ⟨l,u⟩ := abs_le.mp cap
  have h := band_rate hn hc hr hu ha small step (by norm_num : (1:ℝ) ≤ 5/4)
    (by linarith) (by linarith) (by linarith) err rec t
  have g : excess a B (z 0) ≤ |z 0-a| := max_le (by linarith) (abs_nonneg _)
  have logp := log_nonneg ((le_div_iff₀ he).mpr (by linarith : 1*ε ≤ |z 0-a|))
  have v := accuracy (by linarith : 0 < |z 0-a|) he (by rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < (5/4)^2)]; linarith only [logp,time] :
    log (|z 0-a|/ε) ≤ t*(rate N r c a/(5/4)^2))
    (h.trans (mul_le_mul_of_nonneg_left g (exp_pos _).le))
  unfold excess at v
  linarith [(le_max_left _ _).trans v]
end Papers.Depth
