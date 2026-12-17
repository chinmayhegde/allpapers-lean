import Papers.Depth.BandRate

namespace Papers.Depth
open Real

theorem lemma13_far {N k : ℕ} {r c a B ε : ℝ} {z e : ℕ → ℝ}
    (hn : 3 ≤ (N:ℝ)) (hk : (N:ℝ)-2 = k) (ratio : (N:ℝ)*r = k)
    (hc : 0 < c) (hr : 0 ≤ r) (hu : r ≤ 1) (ha : 0 < a)
    (small : B ≤ a/5) (step : rate N r c a ≤ 1/3)
    (err : ∀ i, |e i| ≤ B) (he : 0 < ε) (hz : 0 < z 0) (le : z 0 ≤ a-B-ε)
    (rec : ∀ i, z (i+1) = update N r c (a-e i) (z i)) (t : ℕ)
    (time : 75/8*log (|z 0-a|/ε)/rate N r c a + (15/4)/(k*c*a*(z 0)^r) ≤ t) :
    a-B-ε ≤ z t ∧ z t ≤ a+B := by
  have hb := (abs_nonneg _).trans (err 0)
  have hp : 0 < a-B := by linarith
  have kn : 0 < (k:ℝ) := by linarith
  have nn : 0 < (N:ℝ) := by linarith
  have ra : 0 < rate N r c a := by unfold rate; positivity
  have rb : 0 < rate N r c (a-B) := by unfold rate; positivity
  let run (v : ℝ) : ℕ → ℝ := Nat.rec (z 0) (fun _ u => update N r c v u)
  have seq (v : ℝ) (i : ℕ) : run v (i+1) = update N r c v (run v i) := rfl
  have bd : rate N r c (a+B) ≤ 1 := by
    linarith only [step,rate_scale N hc.le hu ha.le (by norm_num : (1:ℝ) ≤ 6/5),
      rate_mono N hc.le hr (by positivity : 0 ≤ a+B) (by linarith : a+B ≤ 6/5*a)]
  have bl : rate N r c (a-B) ≤ 1/3 :=
    (rate_mono N hc.le hr hp.le (by linarith : a-B ≤ a)).trans step
  have low := lemma6_below hc.le hr (x := run (a-B)) hz (by change z 0 ≤ a-B; linarith)
    (by linarith : rate N r c (a-B) ≤ 1) (seq _)
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have cmp (i) : run (a-B) i ≤ z i ∧ z i ≤ a+B := by
    induction i with
    | zero => exact ⟨le_rfl,by linarith⟩
    | succ i ih =>
      obtain ⟨l,u⟩ := abs_le.mp (err i)
      have p := (show 0 < run (a-B) 0 from hz).trans_le (low i).1
      have q := p.trans_le ih.1
      have target : 0 < a-e i := by linarith
      rw [rec]
      refine ⟨?_,(stays h1 hc.le hr target q ih.2 (by linarith) bd).2⟩
      rcases le_total (z i) (a-B) with h|h
      · rw [seq]
        exact ordered hn hc.le hr hu hp (by linarith) p ih.1
          ((rate_mono N hc.le hr q.le h).trans (by linarith))
      apply (low i).2.2.trans
      rcases le_total (z i) (a-e i) with j|j
      · exact h.trans (up hc.le hr q.le j
          ((rate_mono N hc.le hr target.le (by linarith : a-e i ≤ a+B)).trans bd)).1
      · exact le_trans (by linarith : a-B ≤ a-e i)
          (down h1 hc.le hr target j ((rate_mono N hc.le hr q.le ih.2).trans bd)).1
  refine ⟨le_trans ?_ (cmp t).1,(cmp t).2⟩
  have h0 : run (a-B) 0 = z 0 := rfl
  rw [abs_of_neg (by linarith : z 0-a < 0),neg_sub] at time
  have dif : 0 < a-B-z 0 := by linarith
  have l := log_nonneg ((le_div_iff₀ he).mpr (by linarith : 1*ε ≤ a-B-z 0))
  have g := log_le_log (by positivity : 0 < (a-B-z 0)/ε)
    (div_le_div_of_nonneg_right (by linarith : a-B-z 0 ≤ a-z 0) he.le)
  have b := bl
  have d : rate N r c a ≤ (5/4)^2 * rate N r c (a-B) :=
    (rate_mono N hc.le hr ha.le (by linarith : a ≤ 5/4*(a-B))).trans
      (rate_scale N hc.le hu hp.le (by norm_num))
  have cost : 6*log ((a-B-z 0)/ε)/rate N r c (a-B) ≤
      75/8*log ((a-z 0)/ε)/rate N r c a := by
    apply (div_le_div_iff₀ rb ra).mpr
    linarith only [mul_le_mul_of_nonneg_left d l,mul_le_mul_of_nonneg_right g rb.le]
  have warm : 3/(k*c*(a-B)*(z 0)^r) ≤ (15/4)/(k*c*a*(z 0)^r) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ (k:ℝ)*c*(z 0)^r by positivity)]
  have tot := (add_le_add cost warm).trans time
  rcases le_total (z 0) ((a-B)/2) with h|h
  · have bound : (k:ℝ)*c*(a-B)*(a-B)^r ≤ 1/3 := by
      unfold rate at b
      linarith only [b,mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ N)
        (show 0 ≤ c*(a-B)*(a-B)^r by positivity)]
    apply (lemma9_far hn hk ratio hc hr hu (x := run (a-B)) hz h
      (Or.inr ⟨bound,by linarith⟩) he (seq _) t ?_).1
    rw [h0,abs_of_neg (by linarith : z 0-(a-B) < 0),neg_sub]
    exact tot
  · have near := below_rate hc.le hr hu hp (x := run (a-B)) h (by rw [h0]; linarith)
      (by linarith : rate N r c (a-B) ≤ 1) (seq _) t
    rw [h0] at near
    have m : 6*log ((a-B-z 0)/ε)/rate N r c (a-B) ≤ t :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 3/(k*c*(a-B)*(z 0)^r))).trans tot
    have ht := (div_le_iff₀ rb).mp m
    linarith [accuracy (by linarith : 0 < a-B-z 0) he (by linarith only [l,ht]) near.2]
end Papers.Depth
