import Papers.MatrixQueries.Averaging

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {T : ℕ} {α : Type} [Fintype α] [Nonempty α]

def eligible (f : Fin T → ℝ) :=
  univ.filter fun j => T ≤ 2*(univ.filter fun i => f i ≤ f j).card

theorem eligible_mem (ht : 0 < T) (f : Fin T → ℝ) : (eligible f).Nonempty := by
  obtain ⟨j,_,h⟩ := exists_max_image univ f ⟨⟨0,ht⟩,mem_univ _⟩
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [filter_true_of_mem h,card_univ,Fintype.card_fin]
  omega

def median (ht : 0 < T) (f : Fin T → ℝ) := f (pick (eligible_mem ht f) f)

theorem median_interval (ht : 0 < T) (f : Fin T → ℝ) (L U : ℝ)
    (h : 2*(univ.filter fun i => ¬(L ≤ f i ∧ f i ≤ U)).card < T) :
    L ≤ median ht f ∧ median ht f ≤ U := by
  let G := univ.filter fun i => L ≤ f i ∧ f i ≤ U
  have e : G.card + (univ.filter fun i => ¬(L ≤ f i ∧ f i ≤ U)).card = T := by
    unfold G
    rw [filter_card_add_filter_neg_card_eq_card,card_univ,Fintype.card_fin]
  have hg : T ≤ 2*G.card := by omega
  obtain ⟨i,hi,hm⟩ := exists_max_image G f (card_pos.mp (by omega))
  have he : i ∈ eligible f := by
    refine mem_filter.mpr ⟨mem_univ _,hg.trans (Nat.mul_le_mul_left 2 (card_le_card ?_))⟩
    exact fun j hj => mem_filter.mpr ⟨mem_univ j,hm j hj⟩
  let j := pick (eligible_mem ht f) f
  have hj : j ∈ eligible f ∧ ∀ k ∈ eligible f, f j ≤ f k :=
    ((eligible f).exists_min_image f (eligible_mem ht f)).choose_spec
  refine ⟨?_,(hj.2 i he).trans (mem_filter.mp hi).2.2⟩
  change L ≤ f j
  by_contra! bad
  have sub : (univ.filter fun k => f k ≤ f j) ⊆ univ.filter fun k => ¬(L ≤ f k ∧ f k ≤ U) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,fun good => (not_le.mpr bad) (good.1.trans (mem_filter.mp hk).2)⟩
  exact (not_le.mpr h) ((mem_filter.mp hj.1).2.trans (Nat.mul_le_mul_left 2 (card_le_card sub)))

theorem median_good (ht : 0 < T) (f : Fin T → ℝ) (ε D : ℝ)
    (h : 2*(univ.filter fun i => ¬within ε D (f i)).card < T) :
    within ε D (median ht f) := by
  apply median_interval ht f ((1-ε/4)*D) ((1+ε/4)*D)
  convert h using 4

/-- A product test for a bad majority. Each failure multiplies the test
by two and each success halves it. -/
theorem amplify (ht : 0 < T) (f : α → ℝ) {ε D : ℝ}
    (h : prob (fun a => ¬within ε D (f a)) ≤ 1/6) :
    prob (fun r : Fin T → α => ¬within ε D (median ht (fun i => f (r i)))) ≤
      exp (T * (-(1:ℝ)/4)) := by
  let bad := fun a => ¬within ε D (f a)
  let test := fun a => (1/2:ℝ) + (3/2)*bit (bad a)
  have nn (a) : 0 ≤ test a := by unfold test; have := bit_nonneg (bad a); positivity
  have hav : av test ≤ exp (-(1:ℝ)/4) := by
    unfold test
    rw [av_add,av_const,av_mul]
    change 1/2 + 3/2 * prob bad ≤ _
    change prob bad ≤ 1/6 at h
    linarith [add_one_le_exp (-(1:ℝ)/4)]
  rw [exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => nn i) (by positivity)) hav T)
  change _ ≤ av test ^ T
  rw [← av_power]
  apply av_mono
  intro r
  unfold bit
  split
  next fail =>
    let S := univ.filter fun i => bad (r i)
    have hn : T ≤ 2*S.card := le_of_not_gt fun he => fail (median_good ht _ _ _ he)
    have eq (i) : test (r i) = (if bad (r i) then (2:ℝ)^2 else 1)/2 := by
      unfold test bit
      split <;> norm_num
    simp_rw [eq]
    rw [prod_div_distrib,← prod_filter,prod_const,prod_const,card_univ,Fintype.card_fin,
      ← pow_mul,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hn
  next => exact prod_nonneg fun i _ => nn (r i)

end
end Papers.MatrixQueries.Sign
