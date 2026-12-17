import Papers.MatrixQueries.Batches

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [Nonempty α] {m : ℕ}

theorem av_cross (f : α → ℝ) {i j : Fin m} (h : i ≠ j) :
    av (fun r : Fin m → α => f (r i)*f (r j)) = av f * av f := by
  let g := fun (k : Fin m) (a : α) => (if k = i then f a else 1)*(if k = j then f a else 1)
  have e (r : Fin m → α) : (∏ k, g k (r k)) = f (r i)*f (r j) := by
    unfold g
    rw [prod_mul_distrib]
    simp
  have d (k : Fin m) : av (g k) =
      (if k = i then av f else 1)*(if k = j then av f else 1) := by
    by_cases hi : k = i
    · subst k; simp [g,h]
    by_cases hj : k = j <;> simp [g,hi,hj,Ne.symm h,av_const]
  simpa only [e,d,prod_mul_distrib,prod_ite_eq',mem_univ,if_true] using av_pi g

theorem variance_sum (f : α → ℝ) (hf : av f = 0) (m : ℕ) :
    av (fun r : Fin m → α => (∑ i, f (r i))^2) = m*av (fun a => f a ^ 2) := by
  have e (i j : Fin m) : av (fun r : Fin m → α => f (r i)*f (r j)) =
      if j = i then av (fun a => f a ^ 2) else 0 := by
    by_cases h : j = i
    · subst j; simp only [if_true,← sq]; exact av_coord (fun a => f a^2) i
    · rw [av_cross f (Ne.symm h),if_neg h,hf,zero_mul]
  simp_rw [sq (∑ i, _),sum_mul_sum]
  rw [av_sum univ (fun i (r : Fin m → α) => ∑ j, f (r i)*f (r j))]
  have t (i : Fin m) : av (fun r : Fin m → α => ∑ j, f (r i)*f (r j)) =
      av (fun a => f a ^ 2) := by
    rw [av_sum univ (fun j (r : Fin m → α) => f (r i)*f (r j))]
    simp_rw [e]
    simp
  simp_rw [t]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def block (f : α → ℝ) (r : Fin m → α) := (∑ i, f (r i)) / m

def within (ε D z : ℝ) := (1-ε/4)*D ≤ z ∧ z ≤ (1+ε/4)*D

theorem block_bound (f : α → ℝ) {D ε : ℝ} (hd : 0 ≤ D)
    (mean : av f = D) (second : av (fun a => f a ^ 2) ≤ 9*D^2)
    (he : 0 < ε) (hm : 0 < m) (size : 768 ≤ m*ε^2) :
    prob (fun r : Fin m → α => ¬within ε D (block f r)) ≤ 1/6 := by
  let g := fun a => f a-D
  have hg : av g = 0 := by unfold g; rw [av_sub,av_const,mean,sub_self]
  have hv : av (fun a => g a^2) ≤ 8*D^2 := by
    have eq (a) : g a^2 = f a^2 - 2*D*f a + D^2 := by unfold g; ring
    simp_rw [eq]
    rw [av_add,av_const,av_sub,av_mul,mean]
    linarith
  rcases hd.eq_or_lt with h|hp
  · have hz (a) : f a = 0 := by
      have hs := (div_le_iff₀ (by positivity : 0 < (Fintype.card α : ℝ))).mp second
      have hh := single_le_sum (f := fun a => f a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
      rw [← h] at hs
      exact sq_eq_zero_iff.mp (le_antisymm (hh.trans (hs.trans (by norm_num))) (sq_nonneg _))
    norm_num [block,hz,← h,within,prob,bit,av_const]
  have hm' : 0 < (m:ℝ) := by positivity
  let q := (m:ℝ)*ε*D/4
  have hq : 0 < q := by unfold q; positivity
  have point (r : Fin m → α) : q^2*bit (¬within ε D (block f r)) ≤ (∑ i, g (r i))^2 := by
    unfold bit
    split
    next bad =>
      rw [mul_one]
      unfold g
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold within block at bad
      rcases not_and_or.mp bad with h|h
      · have hb := (div_lt_iff₀ hm').mp (not_le.mp h)
        rw [← sq_abs (∑ i, f (r i) - _)]
        have hh : q ≤ |∑ i, f (r i) - m*D| := by
          unfold q
          linarith [neg_le_abs (∑ i, f (r i) - m*D)]
        exact pow_le_pow_left₀ hq.le hh 2
      · have hb := (lt_div_iff₀ hm').mp (not_le.mp h)
        exact pow_le_pow_left₀ hq.le (by unfold q; linarith) 2
    next => rw [mul_zero]; exact sq_nonneg _
  have hh := av_mono point
  rw [av_mul,variance_sum g hg] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hq 2)
  refine hh.trans ((mul_le_mul_of_nonneg_left hv hm'.le).trans ?_)
  unfold q
  linarith only [mul_le_mul_of_nonneg_right size (show 0 ≤ (m:ℝ)*D^2 by positivity)]

end
end Papers.MatrixQueries.Sign
