import Papers.MatrixQueries.Selection

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] {n T : ℕ}

theorem av_pi (f : Fin T → α → ℝ) :
    av (fun r : Fin T → α => ∏ i, f i (r i)) = ∏ i, av (f i) := by
  unfold av
  rw [← Fintype.prod_sum,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

variable [Nonempty α]

theorem av_coord (f : α → ℝ) (i : Fin T) :
    av (fun r : Fin T → α => f (r i)) = av f := by
  let g := fun (j : Fin T) (a : α) => if j = i then f a else 1
  have e (r : Fin T → α) : (∏ j, g j (r j)) = f (r i) := by simp [g]
  have d (j : Fin T) : av (g j) = if j = i then av f else 1 := by
    by_cases h : j = i <;> simp [g,h,av_const]
  simpa only [e,d,prod_ite_eq',mem_univ,if_true] using av_pi g

theorem prob_any (T : ℕ) (P : α → Prop) :
    prob (fun r : Fin T → α => ∃ i, P (r i)) ≤ T * prob P := by
  refine (Sign.union univ (fun i r => P (r i)) _ ?_).trans_eq ?_
  · rintro r ⟨i,h⟩
    exact ⟨i,mem_univ _,h⟩
  · simp_rw [prob,av_coord (fun a => bit (P a))]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

variable {I V J : Type} [Fintype I] [Fintype V]

theorem lower_tail (C : I → V → ℝ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    prob (fun r : Fin n → V → Bool => approx C r < (1-a)*error C) ≤ risk n a := by
  have lo := tail C hn (a := -a) (by rwa [abs_neg,abs_of_pos ha])
  rw [show risk n (-a) = risk n a by simp [risk]] at lo
  refine le_trans ?_ lo
  apply av_mono
  intro r
  by_cases h : approx C r < (1-a)*error C
  · have e : estimate C r < (1-a)*mass C := by
      by_contra! he
      apply not_le.mpr h
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      unfold error
      rw [mul_pow,sq_sqrt (mass_nn C),
        sq_sqrt ((mul_nonneg (by linarith) (mass_nn C)).trans he)]
      exact (mul_le_mul_of_nonneg_right (by nlinarith : (1-a)^2 ≤ 1-a) (mass_nn C)).trans he
    have hh : 0 < -a*(estimate C r-(1+ -a)*mass C) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    simp only [bit,if_pos h,if_pos hh,le_refl]
  · rw [show bit (approx C r < (1-a)*error C) = 0 by simp [bit,h]]
    exact bit_nonneg _

/-- Simultaneous survival of a fixed comparator and detection for the
entire original family. The eventual surviving subset can depend on all blocks. -/
def Good (P : Finset J) (C : J → I → V → ℝ) (best : J) (a : ℝ)
    (r : Fin T → Fin n → V → Bool) :=
  (∀ i, approx (C best) (r i) ≤ (1+a)*error (C best)) ∧
  ∀ j ∈ P, ∃ i, (1-a)*error (C j) ≤ approx (C j) (r i)

theorem batch (P : Finset J) (C : J → I → V → ℝ) (best : J)
    (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    prob (fun r : Fin T → Fin n → V → Bool => ¬Good P C best a r) ≤
      T*(2*risk n a) + P.card*risk (n*T) a := by
  let U := fun r : Fin n → V → Bool =>
    ¬((1-a)*error (C best) ≤ approx (C best) r ∧ approx (C best) r ≤ (1+a)*error (C best))
  let L := fun j (r : Fin n → V → Bool) => approx (C j) r < (1-a)*error (C j)
  have hu := (prob_any T U).trans
    (mul_le_mul_of_nonneg_left (sketch (C best) hn ha hb) (by positivity))
  have hl (j) : prob (fun r : Fin T → Fin n → V → Bool => ∀ i, L j (r i)) ≤ risk (n*T) a := by
    rw [prob_all T (L j)]
    refine (pow_le_pow_left₀ (prob_nonneg _) (lower_tail (C j) hn ha hb) T).trans_eq ?_
    rw [risk,risk,← exp_nat_mul,Nat.cast_mul]
    congr 1
    ring
  let R := fun r : Fin T → Fin n → V → Bool => ∃ j ∈ P, ∀ i, L j (r i)
  have hr : prob R ≤ P.card*risk (n*T) a := by
    refine (Sign.union P (fun j (r : Fin T → Fin n → V → Bool) => ∀ i, L j (r i)) R (fun _ h => h)).trans ?_
    exact (sum_le_sum fun j _ => hl j).trans_eq (by rw [sum_const,nsmul_eq_mul])
  refine le_trans (prob_or _ _ _ ?_) (add_le_add hu hr)
  intro r h
  apply or_iff_not_imp_left.mpr
  intro noU
  by_contra noL
  apply h
  constructor
  · intro i
    exact (not_not.mp (show ¬U (r i) from fun u => noU ⟨i,u⟩)).2
  · intro j hj
    by_contra! g
    exact noL ⟨j,hj,g⟩

end
end Papers.MatrixQueries.Sign
