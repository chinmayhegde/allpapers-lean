import Papers.Depth.Scalar

namespace Papers.Depth
open Real
variable {N : ℕ} {a b c r x y B : ℝ}

theorem ordered (hn : 3 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) (h : x ≤ y)
    (budget : rate N r c y ≤ 9/25) :
    update N r c a x ≤ update N r c b y := by
  have hy := hx.trans_le h
  have m := rpow_le_rpow hx.le h hr
  have s : x*y^r ≤ y*x^r := by
    have p := rpow_le_rpow hx.le h (sub_nonneg.mpr hu)
    have l : x^r*x^(1-r) = x := by rw [← rpow_add hx,add_sub_cancel, rpow_one]
    have u : y^r*y^(1-r) = y := by rw [← rpow_add hy,add_sub_cancel, rpow_one]
    calc
      _ = x^r*x^(1-r)*y^r := by rw [l]
      _ ≤ y^r*y^(1-r)*x^r := by
        linarith only [mul_le_mul_of_nonneg_left p (show 0 ≤ x^r*y^r by positivity)]
      _ = _ := by rw [u]
  let f := 1+c*(a-x)*x^r
  let g := 1+c*(b-y)*y^r
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have fg : f-g ≤ 2*c*(y-x)*y^r := by
    have h2 := mul_le_mul hab m (by positivity) (ha.le.trans hab)
    unfold f g
    linarith only [mul_le_mul_of_nonneg_left h2 hc,
      mul_le_mul_of_nonneg_left s hc,mul_le_mul_of_nonneg_left m (mul_nonneg hc (sub_nonneg.mpr h))]
  have low : 2*rate N r c y ≤ f := by
    have hh := rate_mono N hc hr hx.le h
    unfold rate at *
    unfold f
    linarith only [hh,budget,mul_le_mul_of_nonneg_right hn (show 0 ≤ c*x*x^r by positivity),
      show 0 ≤ c*a*x^r by positivity]
  have hf : 0 < f := base_pos h1 hc ha hx ((rate_mono N hc hr hx.le h).trans (by linarith))
  have hg : 0 < g := base_pos h1 hc (ha.trans_le hab) hy (by linarith)
  have ratio : x ≤ y*(1+N*(g/f-1)) := by
    apply le_of_mul_le_mul_right _ hf
    have eq : y*(1+N*(g/f-1))*f = y*(f+N*(g-f)) := by field_simp
    rw [eq]
    unfold rate at low
    linarith only [mul_le_mul_of_nonneg_right low (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left fg (show 0 ≤ y*N by positivity)]
  have aux : x ≤ y*(g/f)^N := by
    simpa using ratio.trans (mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (a := g/f-1) (by linarith [show 0 < g/f by positivity]) N) hy.le)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)] at aux
  exact aux

theorem stays (hn : 1 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (ha : 0 < a)
    (hx : 0 < x) (h : x ≤ y) (le : a ≤ y) (budget : rate N r c y ≤ 1) :
    0 < update N r c a x ∧ update N r c a x ≤ y := by
  rcases le_total x a with u|u
  · have st := up hc hr hx.le u ((rate_mono N hc hr ha.le le).trans budget)
    exact ⟨hx.trans_le st.1,st.2.1.trans le⟩
  · have st := down hn hc hr ha u ((rate_mono N hc hr hx.le h).trans budget)
    exact ⟨ha.trans_le st.1,st.2.1.trans h⟩

/-- The labels immediately preceding Lemma 10 are reversed at the very first step.
Here N=3, a=x₀=1, B=1/5, η=1/72, and the actual perturbation is zero. -/
theorem reversed :
    update 3 (1/3) (1/12) (1-1/5) 1 < update 3 (1/3) (1/12) 1 1 ∧
    update 3 (1/3) (1/12) 1 1 < update 3 (1/3) (1/12) (1+1/5) 1 := by
  norm_num [update]

theorem lemma10 (hn : 3 ≤ (N:ℝ)) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (small : B ≤ a/5) (step : rate N r c a ≤ 1/4)
    (l z u e : ℕ → ℝ) (hl : 0 < l 0) (eq : l 0 = z 0) (eq' : z 0 = u 0)
    (init : u 0 ≤ a+B) (err : ∀ i, |e i| ≤ B)
    (lo : ∀ i, l (i+1) = update N r c (a-B) (l i))
    (mid : ∀ i, z (i+1) = update N r c (a-e i) (z i))
    (hi : ∀ i, u (i+1) = update N r c (a+B) (u i)) (t : ℕ) :
    0 < l t ∧ l t ≤ z t ∧ z t ≤ u t ∧ u t ≤ a+B := by
  have hb := (abs_nonneg _).trans (err 0)
  have bd : rate N r c (a+B) ≤ 9/25 := by
    linarith only [step,rate_scale N hc hu ha.le (by norm_num : (1:ℝ) ≤ 6/5),
      rate_mono N hc hr (by positivity : 0 ≤ a+B) (by linarith : a+B ≤ 6/5*a)]
  induction t with
  | zero => exact ⟨hl,eq.le,eq'.le,init⟩
  | succ t ih =>
    obtain ⟨p,h,j,k⟩ := ih
    have pz := p.trans_le h
    have pu := pz.trans_le j
    have h1 : 1 ≤ (N:ℝ) := by linarith
    have hm : 0 < a-B := by linarith
    obtain ⟨e1,e2⟩ := abs_le.mp (err t)
    rw [lo,mid,hi]
    exact ⟨(stays h1 hc hr hm p (h.trans (j.trans k)) (by linarith) (by linarith)).1,
      ordered hn hc hr hu hm (by linarith) p h ((rate_mono N hc hr pz.le (j.trans k)).trans bd),
      ordered hn hc hr hu (by linarith) (by linarith) pz j ((rate_mono N hc hr pu.le k).trans bd),
      (stays h1 hc hr (by positivity) pu k le_rfl (by linarith)).2⟩

/-- Order with respect to the current perturbed target gives strict motion
outside the noise band, without the tighter step size of Lemma 10. -/
theorem lemma11 (hn : 3 ≤ (N:ℝ)) (hc : 0 < c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : 0 < a) (small : B ≤ a/5) (step : rate N r c a ≤ 1/3)
    (z e : ℕ → ℝ) (hz : 0 < z 0) (init : z 0 ≤ a+B) (err : ∀ i, |e i| ≤ B)
    (rec : ∀ i, z (i+1) = update N r c (a-e i) (z i)) (t : ℕ) :
    (B < |z t-a| → |z (t+1)-a| < |z t-a|) ∧
    (|z t-a| ≤ B → |z (t+1)-a| ≤ B) := by
  have hb := (abs_nonneg _).trans (err 0)
  have bd : rate N r c (a+B) ≤ 1 := by
    linarith only [step,rate_scale N hc.le hu ha.le (by norm_num : (1:ℝ) ≤ 6/5),
      rate_mono N hc.le hr (by positivity : 0 ≤ a+B) (by linarith : a+B ≤ 6/5*a)]
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have h (i) : 0 < z i ∧ z i ≤ a+B := by
    induction i with
    | zero => exact ⟨hz,init⟩
    | succ i ih =>
      obtain ⟨l,u⟩ := abs_le.mp (err i)
      rw [rec]
      exact stays h1 hc.le hr (by linarith) ih.1 ih.2 (by linarith) bd
  obtain ⟨p,j⟩ := h t
  obtain ⟨l,u⟩ := abs_le.mp (err t)
  have p' : 0 < a-e t := by linarith
  have rp (v : ℝ) (hv : 0 < v) : 0 < rate N r c v := by
    unfold rate
    have : 0 < (N:ℝ) := by linarith
    positivity
  rw [rec]
  rcases le_total (z t) (a-e t) with le|le
  · obtain ⟨low,high,gain⟩ := up hc.le hr p.le le
      ((rate_mono N hc.le hr p'.le (by linarith : a-e t ≤ a+B)).trans bd)
    constructor
    · intro out
      have neg : z t-a < -B := by rcases lt_abs.mp out with o|o <;> linarith
      rw [abs_of_neg (by linarith : z t-a < 0),abs_lt]
      have := mul_pos (rp _ p) (by linarith : 0 < a-e t-z t)
      constructor <;> linarith
    · intro inside
      exact abs_le.mpr ⟨by linarith [(abs_le.mp inside).1],by linarith⟩
  · obtain ⟨low,high,gain⟩ := down h1 hc.le hr p' le
      ((rate_mono N hc.le hr p.le j).trans bd)
    constructor
    · intro out
      have pos : B < z t-a := by rcases lt_abs.mp out with o|o <;> linarith
      rw [abs_of_pos (by linarith : 0 < z t-a),abs_lt]
      have := mul_pos (rp _ p') (by linarith : 0 < z t-(a-e t))
      constructor <;> linarith
    · intro inside
      exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp inside).2]⟩
end Papers.Depth
