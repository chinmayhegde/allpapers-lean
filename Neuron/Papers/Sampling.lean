import Papers.Core
open Finset Real
namespace Papers.Sampling
noncomputable section
variable {I : Type*} [Fintype I] {m : ℕ}
def mass (p : I → ℝ) (s : Fin m → I) := ∏ j, p (s j)

theorem product (p f : I → ℝ) :
    ∑ s : Fin m → I, mass p s * exp (∑ j, f (s j)) = (∑ i, p i * exp (f i))^m := by
  have h := Fintype.prod_sum (κ := fun _ : Fin m => I)
    (fun _ i => p i * exp (f i))
  simpa [mass,exp_sum,prod_mul_distrib] using h.symm

theorem normalized {p : I → ℝ} (total : ∑ i, p i = 1) :
    ∑ s : Fin m → I, mass p s = 1 := by
  simpa [total] using product (m := m) p (fun _ => 0)

theorem upper {x : ℝ} (h : |x| ≤ 1/2) : exp x ≤ 1+x+2/3*x^2 := by
  have a := (abs_le.mp (Real.exp_bound (h.trans (by norm_num)) (n := 3) (by decide))).2
  norm_num [sum_range_succ,Nat.factorial] at a
  have b := mul_le_mul_of_nonneg_right h (sq_nonneg |x|)
  rw [sq_abs] at b
  rw [pow_succ, sq_abs] at a
  linarith only [a,b,sq_nonneg x]

theorem mgf (p X : I → ℝ) {μ t d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (hx : ∀ i, 0 ≤ X i ∧ X i ≤ d)
    (mean : ∑ i, p i * X i = μ) (hm : μ ≤ 1) (hd : 0 ≤ d) (ht : |t| *d ≤ 1/2) :
    ∑ i, p i * exp (t*X i) ≤ exp (t*μ+2/3*t^2*d) := by
  calc
    _ ≤ ∑ i, (p i + t*(p i*X i) + (2/3*t^2*d)*(p i*X i)) := by
      apply sum_le_sum
      intro i _
      have a := upper (x := t*X i) (by
        rw [abs_mul,abs_of_nonneg (hx i).1]
        exact (mul_le_mul_of_nonneg_left (hx i).2 (abs_nonneg t)).trans ht)
      linarith only [mul_le_mul_of_nonneg_left a (hp i),mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hx i).2 (hx i).1) (mul_nonneg (hp i) (sq_nonneg t))]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,total,mean]
      linarith only [Real.add_one_le_exp (t*μ+2/3*t^2*d),
        mul_le_mul_of_nonneg_left hm (show 0 ≤ 2/3*t^2*d by positivity)]

theorem side (p X : I → ℝ) {μ t d ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (hx : ∀ i, 0 ≤ X i ∧ X i ≤ d)
    (mean : ∑ i, p i * X i = μ) (hm : μ ≤ 1) (hd : 0 < d)
    (he : ε ≤ 1) (ht : |t| = ε/(2*d)) :
    (∑ s : Fin m → I, mass p s *
      exp (t*((∑ j, X (s j))-m*μ) - |t| *(m*ε))) ≤ exp (-(m:ℝ)*ε^2/(3*d)) := by
  have b := mgf p X hp total hx mean hm hd.le (t := t) (by
    rw [ht,show ε/(2*d)*d = ε/2 by field_simp; ring]; linarith)
  have ht2 := congrArg (fun x : ℝ => x^2) ht
  dsimp at ht2
  rw [sq_abs] at ht2
  let c := -(t*(m*μ)) - |t| *(m*ε)
  calc
    _ = (∑ s : Fin m → I, mass p s * exp (∑ j, t * X (s j))) * exp c := by
      rw [sum_mul]
      apply sum_congr rfl
      intro s _
      rw [mul_assoc,← exp_add,← mul_sum]
      congr 2
      unfold c
      ring
    _ ≤ exp (t*μ+2/3*t^2*d)^m * exp c := by
      rw [product p (fun i => t*X i)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (sum_nonneg fun i _ => mul_nonneg (hp i) (exp_pos _).le) b m) (exp_pos _).le
    _ = _ := by
      rw [← exp_nat_mul,← exp_add]
      congr 1
      unfold c
      rw [ht2,ht]
      field_simp
      ring

theorem bernstein (p X : I → ℝ) {μ d ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (hx : ∀ i, 0 ≤ X i ∧ X i ≤ d)
    (mean : ∑ i, p i * X i = μ) (hm : μ ≤ 1) (hd : 0 < d)
    (he : 0 < ε) (he' : ε ≤ 1) :
    (∑ s : Fin m → I, if (m:ℝ)*ε < |(∑ j, X (s j))-m*μ| then mass p s else 0)
      ≤ 2*exp (-(m:ℝ)*ε^2/(3*d)) := by
  let t := ε/(2*d)
  have ht : 0 ≤ t := by unfold t; positivity
  rw [two_mul]
  apply le_trans _ (add_le_add (side p X hp total hx mean hm hd he' (t := t) (abs_of_nonneg ht))
    (side p X hp total hx mean hm hd he' (t := -t) (by rw [abs_neg,abs_of_nonneg ht])))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have h : 0 ≤ mass p s := prod_nonneg (fun _ _ => hp _)
  rw [abs_neg,abs_of_nonneg ht,← mul_add]
  split_ifs with hbad
  · apply le_mul_of_one_le_right h
    rcases lt_abs.mp hbad with b|b
    · exact le_add_of_le_of_nonneg (one_le_exp_iff.mpr
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left b.le ht))) (exp_pos _).le
    · apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [neg_mul,← mul_neg]
      exact one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left b.le ht))
  · positivity

def estimate (p L : I → ℝ) (s : Fin m → I) :=
  (∑ j, L (s j)/p (s j)) / m

/-- A zero envelope forces the entire loss vector to vanish. Zero
probability rows contribute zero under the leverage bound. -/
theorem deviation (p L : I → ℝ) {d R ε : ℝ} (hm : 0 < m)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (hd : 0 < d)
    (hn : ∀ i, 0 ≤ L i) (cap : ∀ i, L i ≤ p i * d * R)
    (mean : ∑ i, L i ≤ R) (he : 0 < ε) (he' : ε ≤ 1) :
    (∑ s : Fin m → I, if ε*R < |estimate p L s - ∑ i, L i| then mass p s else 0)
      ≤ 2*exp (-(m:ℝ)*ε^2/(3*d)) := by
  have hr := (sum_nonneg (s := univ) (fun i _ => hn i)).trans mean
  rcases hr.eq_or_lt with hz|hr
  · have z : L = fun _ => 0 := funext fun i => le_antisymm
      ((cap i).trans (by simp [← hz])) (hn i)
    simp [z,← hz,estimate]
    positivity
  let X := fun i => L i / p i / R
  have eq (i : I) : p i * X i = L i / R := by
    unfold X
    rw [← mul_div_assoc]
    by_cases h : p i = 0
    · have b := cap i
      rw [h] at b
      have a : L i = 0 := by linarith [hn i]
      simp [a]
    rw [mul_div_cancel₀ _ h]
  have bd (i : I) : 0 ≤ X i ∧ X i ≤ d := by
    refine ⟨div_nonneg (div_nonneg (hn i) (hp i)) hr.le,?_⟩
    rcases (hp i).eq_or_lt with h|h
    · simpa [X,← h] using hd.le
    unfold X; rw [div_le_iff₀ hr,div_le_iff₀ h]
    linarith only [cap i]
  have avg : ∑ i, p i * X i = (∑ i, L i)/R := by simp_rw [eq]; rw [sum_div]
  have q := bernstein (m := m) p X hp total bd avg (by rwa [div_le_iff₀ hr,one_mul]) hd he he'
  apply le_trans _ q
  apply sum_le_sum
  intro s _
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have id : (∑ j, X (s j))-m*((∑ i, L i)/R) =
      (estimate p L s - ∑ i, L i)*(m:ℝ)/R := by
    simp only [X,← sum_div,estimate]
    field_simp
  simp only [id,abs_div,abs_mul,abs_of_pos hr,abs_of_pos mp,lt_div_iff₀ hr,
      show (m:ℝ)*ε*R = ε*R*m by ring,mul_lt_mul_right mp,le_refl]

theorem simultaneous {W : Type*} [Fintype W] (p : I → ℝ) (L : W → I → ℝ)
    (R : W → ℝ) {d ε : ℝ} (hm : 0 < m)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (hd : 0 < d)
    (hn : ∀ w i, 0 ≤ L w i) (cap : ∀ w i, L w i ≤ p i * d * R w)
    (mean : ∀ w, ∑ i, L w i ≤ R w) (he : 0 < ε) (he' : ε ≤ 1) :
    ∑ s : Fin m → I, (if ∃ w, ε*R w < |estimate p (L w) s - ∑ i, L w i| then mass p s else 0)
      ≤ Fintype.card W * (2*exp (-(m:ℝ)*ε^2/(3*d))) := by
  calc
    _ ≤ ∑ s : Fin m → I, ∑ w : W,
        if ε*R w < |estimate p (L w) s - ∑ i, L w i| then mass p s else 0 := by
      apply sum_le_sum
      intro s _
      have mm : 0 ≤ mass p s := prod_nonneg (fun _ _ => hp _)
      have nn (w) (_ : w ∈ univ) :
          0 ≤ if ε*R w < |estimate p (L w) s - ∑ i, L w i| then mass p s else 0 := by
        split <;> simp [mm]
      split
      · next h =>
        obtain ⟨w,hw⟩ := h
        exact (if_pos hw).symm.le.trans (single_le_sum nn (mem_univ w))
      · exact sum_nonneg nn
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := univ) fun w _ =>
          deviation p (L w) hm hp total hd (hn w) (cap w) (mean w) he he'

theorem marginal (p f : I → ℝ) (total : ∑ i, p i = 1) (j : Fin m) :
    ∑ s : Fin m → I, mass p s * f (s j) = ∑ i, p i * f i := by
  let g := fun (k : Fin m) i => if k = j then f i else 1
  have h := Fintype.prod_sum (κ := fun _ : Fin m => I) (fun k i => p i*g k i)
  rw [prod_eq_single j] at h
  · simp only [prod_mul_distrib] at h
    simpa [mass,prod_mul_distrib,g] using h.symm
  · intro k _ ne
    simp [g,ne,total]
  simp

theorem markov (p L : I → ℝ) (hm : 0 < m) (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ L i) :
    (∑ s : Fin m → I, if 1000 * (∑ i, L i) < estimate p L s then mass p s else 0) ≤ 1/1000 := by
  have nn (s : Fin m → I) : 0 ≤ mass p s := prod_nonneg (fun _ _ => hp _)
  rcases (sum_nonneg (s := univ) (fun i _ => hn i)).eq_or_lt with h|h
  · have z : L = fun _ => 0 := funext fun i =>
      le_antisymm ((single_le_sum (fun j _ => hn j) (mem_univ i)).trans h.ge) (hn i)
    simp [z,estimate]
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have avg : (∑ s : Fin m → I, mass p s * estimate p L s) ≤ ∑ i, L i := by
    simp only [estimate,← mul_div_assoc,← sum_div,mul_sum]
    rw [div_le_iff₀ mp,sum_comm]
    simp_rw [mul_div_assoc,marginal p (fun i => L i / p i) total]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ mp.le
    apply sum_le_sum
    intro i _
    by_cases e : p i = 0
    · simpa [e] using hn i
    exact (mul_div_cancel₀ _ e).le
  apply le_of_mul_le_mul_right _ (show 0 < 1000*(∑ i, L i) by positivity)
  rw [sum_mul,show 1/1000*(1000*(∑ i, L i)) = ∑ i, L i by ring]
  apply le_trans _ avg
  apply sum_le_sum
  intro s _
  split
  · next b => exact mul_le_mul_of_nonneg_left b.le (nn s)
  rw [zero_mul]
  exact mul_nonneg (nn s) (div_nonneg (sum_nonneg fun j _ => div_nonneg (hn _) (hp _)) mp.le)
end
end Papers.Sampling
