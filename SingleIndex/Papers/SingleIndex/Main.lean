import Papers.Learner
import Papers.Neuron.Main
import Papers.Core

open scoped InnerProductSpace
namespace Papers.SingleIndex
variable {E F W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Applies both to a fixed link and to joint link/weight minimization.
W indexes the hypothesis class. r measures the norm of the linear predictor. -/
theorem oracle (f : W → E) (r : W → ℝ) (S : E → F) (y : E) (u v : W)
    {ε : ℝ} (he : 0 < ε)
    (loss : ‖S (f u)-S y‖^2 ≤ 1000*‖f u-y‖^2)
    (erm : ∀ w, ‖S (f v)-S y‖^2 + ε*(r v)^2 ≤ ‖S (f w)-S y‖^2 + ε*(r w)^2)
    (embed : ∀ w, ε*(r w)^2 ≤ 1000*‖f u-y‖^2 + ε*(r u)^2 →
      ‖f w-f u‖^2 ≤ ‖S (f w)-S (f u)‖^2 + (1000*‖f u-y‖^2 + ε*(r u)^2)) :
    ‖f v-y‖^2 ≤ 10002*‖f u-y‖^2 + 6*ε*(r u)^2 := by
  have loc : ε*(r v)^2 ≤ 1000*‖f u-y‖^2 + ε*(r u)^2 := by
    linarith only [erm u,loss,sq_nonneg ‖S (f v)-S y‖]
  have tr := sq_triangle (S (f v)) (S y) (S (f u))
  rw [norm_sub_rev (S y)] at tr
  linarith only [tr,sq_triangle (f v) (f u) y,embed v loc,loss,erm u,
    mul_nonneg he.le (sq_nonneg (r v))]

theorem importance {ι : Type*} [Fintype ι] (p loss : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∀ i, 0 ≤ loss i) :
    (∑ i, p i * (loss i / p i)) ≤ ∑ i, loss i := by
  apply Finset.sum_le_sum
  intro i _
  rcases (hp i).eq_or_lt with h|h
  · simpa [← h] using hn i
  exact (mul_div_cancel₀ _ h.ne').le

theorem comparison_event {ι : Type*} [Fintype ι] (p loss : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∀ i, 0 ≤ loss i) (total : 0 < ∑ i, loss i) :
    (∑ i ∈ Finset.univ.filter (fun i => 1000*(∑ j, loss j) < loss i/p i), p i) ≤
      1/1000 := by
  apply le_of_mul_le_mul_right _ (show 0 < 1000*(∑ j, loss j) by positivity)
  rw [Finset.sum_mul,show 1/1000*(1000*(∑ j, loss j)) = ∑ j, loss j by ring]
  apply le_trans _ (importance p loss hp hn)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.filter (fun i => 1000*(∑ j, loss j) < loss i/p i)))
    (fun i _ _ => mul_nonneg (hp i) (div_nonneg (hn i) (hp i))))
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2.le (hp i)
end Papers.SingleIndex

namespace Papers.SingleIndex
open Learner Sampling Real Finset
variable {I W : Type} [Fintype I] [Fintype W] {m : ℕ}

/-- The hypothesis may include both the weight and link. The dependence
on the class cardinality is explicit. Radius is squared and scaled. -/
theorem finite_class (p : I → ℝ) (f : W → I → ℝ) (y : I → ℝ) (ρ : W → ℝ) (u : W)
    (v : (Fin m → I) → W) {d ε : ℝ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : ∀ w, 0 ≤ ρ w)
    (lev : ∀ w i, f w i ^ 2 ≤ p i*d*ρ w)
    (lip : ∀ w, ∑ i, f w i ^ 2 ≤ ρ w)
    (optimal : ∀ s, sketch p s (f (v s)) y + ε*ρ (v s) ≤ sketch p s (f u) y + ε*ρ u) :
    (∑ s : Fin m → I, if 46004*cost (f u) y + 46*ε*ρ u < cost (f (v s)) y
      then mass p s else 0) ≤ 1/1000 +
      Fintype.card W * (2*exp (-(m:ℝ)*(ε/4)^2/(3*d))) := by
  refine erm p f y ρ u v id hm hp total hd he he' hr ?_ ?_ optimal ?_
  · intro w i
    simp only [id_eq]
    nlinarith only [lev w i,lev u i,sq_nonneg (f w i + f u i)]
  · intro w
    simpa [cost] using (tri (f w) (f u) (fun _ => 0)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (by simpa [cost] using lip w :
        cost (f w) (fun _ => 0) ≤ ρ w) (by norm_num))
        (mul_le_mul_of_nonneg_left (by simpa [cost] using lip u :
        cost (f u) (fun _ => 0) ≤ ρ u) (by norm_num)))
  intro s w loc
  have h : 0 ≤ 1000*cost (f u) y + ε*ρ u := (mul_nonneg he.le (hr _)).trans loc
  refine ⟨w,loc,?_,?_⟩
  · simp only [id_eq,cost,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero]
    exact h
  simpa [sketch,estimate] using h
end Papers.SingleIndex
