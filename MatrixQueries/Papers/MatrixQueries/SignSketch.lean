import Papers.MatrixQueries.Quadratic

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] {n : ℕ}

/-- Sum of squared products before the 1/√n scaling. -/
def estimate (C : I → V → ℝ) (r : Fin n → V → Bool) :=
  (∑ j, sample C (r j)) / n

def error (C : I → V → ℝ) := Real.sqrt (mass C)

def approx (C : I → V → ℝ) (r : Fin n → V → Bool) := Real.sqrt (estimate C r)

def risk (n : ℕ) (a : ℝ) := exp (n * (-(a^2)/32))

theorem tail (C : I → V → ℝ) (hn : 0 < n) {a : ℝ} (ha : |a| ≤ 1) :
    prob (fun r : Fin n → V → Bool => 0 < a*(estimate C r-(1+a)*mass C)) ≤ risk n a := by
  rcases (mass_nn C).eq_or_lt with hz|hp
  · have h := mass_zero C hz.symm
    simp [estimate,sample,dot,h,← hz,prob,bit,av_const,risk,(exp_pos _).le]
  let f := fun u => exp (a/16*(sample C u / mass C - (1+a)))
  have hf : 0 ≤ av f := div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
  unfold risk
  rw [exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ hf (sample_mgf C ha hp) n)
  rw [← av_power]
  apply av_mono
  intro r
  unfold bit
  split
  next h =>
    unfold f
    rw [← Real.exp_sum,one_le_exp_iff,← mul_sum,sum_sub_distrib,← sum_div,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : 0 < (n : ℝ) := by positivity
    have e := mul_pos (mul_pos hn' h) (inv_pos.mpr hp)
    unfold estimate at e
    field_simp at e ⊢
    apply div_nonneg _ (by positivity)
    linarith
  next => exact prod_nonneg fun _ _ => (exp_pos _).le

theorem two_tails (C : I → V → ℝ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    prob (fun r : Fin n → V → Bool =>
      ¬((1-a)*mass C ≤ estimate C r ∧ estimate C r ≤ (1+a)*mass C)) ≤ 2*risk n a := by
  have lo := tail C hn (a := -a) (by rwa [abs_neg,abs_of_pos ha])
  have hi := tail C hn (a := a) (by rwa [abs_of_pos ha])
  rw [show risk n (-a) = risk n a by simp [risk]] at lo
  rw [two_mul]
  refine le_trans (prob_or _ _ _ ?_) (add_le_add lo hi)
  intro r bad
  rcases not_and_or.mp bad with h|h
  · left
    rw [← sub_eq_add_neg]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos ha) (sub_neg.mpr (not_le.mp h))
  · exact .inr (mul_pos ha (sub_pos.mpr (not_le.mp h)))

theorem norm_bounds {D X a : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : (1-a)*D ≤ X ∧ X ≤ (1+a)*D) :
    (1-a)*√D ≤ √X ∧ √X ≤ (1+a)*√D := by
  constructor
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt hd,sq_sqrt ((mul_nonneg (by linarith) hd).trans h.1)]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (1-a)^2 ≤ 1-a) hd).trans h.1
  · apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hd]
    exact ⟨by positivity,h.2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hd)⟩

theorem sketch (C : I → V → ℝ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    prob (fun r : Fin n → V → Bool =>
      ¬((1-a)*error C ≤ approx C r ∧ approx C r ≤ (1+a)*error C)) ≤ 2*risk n a := by
  refine le_trans ?_ (two_tails C hn ha hb)
  apply av_mono
  intro r
  have h := norm_bounds (X := estimate C r) (mass_nn C) ha.le hb
  unfold bit error approx
  split_ifs <;> norm_num
  tauto

theorem risk_budget {a δ k : ℝ} (ha : 0 < a) (hd : 0 < δ) (hk : 0 < k)
    (size : 32 * log (4*k/δ)/a^2 ≤ n) : k*(2*risk n a) < δ := by
  have h : risk n a ≤ δ/(4*k) := by
    rw [risk,← log_le_log_iff (by positivity) (by positivity),log_exp,log_div (by positivity)
      (by positivity)]
    rw [div_le_iff₀ (by positivity),log_div (by positivity) hd.ne'] at size
    linarith
  have h' := (le_div_iff₀ (by positivity)).mp h
  nlinarith

/-- Fact 1 with a positive logarithmic floor and strict success. -/
theorem fact1 (C : I → V → ℝ) (hn : 0 < n) {a δ : ℝ} (ha : 0 < a)
    (hb : a ≤ 1) (hd : 0 < δ) (size : 32*log (4/δ)/a^2 ≤ n) :
    prob (fun r : Fin n → V → Bool =>
      ¬((1-a)*error C ≤ approx C r ∧ approx C r ≤ (1+a)*error C)) < δ := by
  simpa using lt_of_le_of_lt (sketch C hn ha hb)
    (by simpa using risk_budget ha hd zero_lt_one (n := n) (by simpa using size) :
      2*risk n a < δ)

/-- For every proposed constant in the printed log(1/δ) budget, a single
column is allowed for some δ < 1 and fails for every possible sign table. -/
theorem one_column_failure (c : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ c*log (1/δ)/(1/4)^2 ≤ 1 ∧
      prob (fun r : Fin 1 → Bool → Bool =>
        ¬((1-1/4)*error (fun (_ : Unit) (_ : Bool) => 1) ≤
          approx (fun (_ : Unit) (_ : Bool) => 1) r ∧
          approx (fun (_ : Unit) (_ : Bool) => 1) r ≤
          (1+1/4)*error (fun (_ : Unit) (_ : Bool) => 1))) = 1 := by
  let C := fun (_ : Unit) (_ : Bool) => (1 : ℝ)
  have hδ : 0 < 1/(32*c) := by positivity
  refine ⟨exp (-(1/(32*c))),exp_pos _,exp_lt_one_iff.mpr (by
    linarith),?_,?_⟩
  · rw [one_div,log_inv,log_exp,neg_neg]
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : mass C = 2 := by norm_num [mass,C,energy,Fintype.sum_bool]
  have bad (r : Fin 1 → Bool → Bool) :
      ¬((1-1/4)*error C ≤ approx C r ∧ approx C r ≤ (1+1/4)*error C) := by
    have h : estimate C r = 0 ∨ estimate C r = 4 := by
      cases h₁ : r 0 false <;> cases h₂ : r 0 true <;>
        norm_num [estimate,sample,dot,sign,C,Fintype.sum_bool,h₁,h₂]
    unfold error approx
    rw [he]
    intro g
    rcases h with h|h
    · rw [h,sqrt_zero] at g
      linarith [show 0 < √(2:ℝ) by positivity]
    · have e := pow_le_pow_left₀ (sqrt_nonneg _) g.2 2
      rw [h,mul_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)] at e
      norm_num at e
  change av (fun r : Fin 1 → Bool → Bool => bit (¬((1-1/4)*error C ≤ approx C r ∧
    approx C r ≤ (1+1/4)*error C))) = 1
  simp only [bit,if_pos (bad _),av_const]

end
end Papers.MatrixQueries.Sign
