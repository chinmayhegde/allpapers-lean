import Papers.ApproxModels.Boost

open Finset
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ}

abbrev Column (s h : ℕ) := Fin s ↪o Fin h
abbrev Paths (s h w : ℕ) := Fin (w+1) → Column s h
abbrev Matching (s w : ℕ) := Fin w → Equiv.Perm (Fin s)

def cut (t : ℕ) (i : Fin h) : ℝ := if t < i.val then 1 else 0

theorem layers (i : Fin h) : ∑ t ∈ range h, cut t i = i.val := by
  unfold cut
  rw [← sum_filter,show (range h).filter (fun t => t < i.val) = range i.val by
    ext t; simp; omega]
  simp

theorem cut_le {i j : Fin h} (hij : i ≤ j) (t : ℕ) : cut t i ≤ cut t j := by
  unfold cut
  split_ifs <;> first | norm_num1; done | omega

theorem distance (i j : Fin h) :
    |(i.val:ℝ)-j.val| = ∑ t ∈ range h, |cut t i-cut t j| := by
  rcases le_total i j with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (show i.val ≤ j.val from a)))]
    simp_rw [fun t => abs_of_nonpos (sub_nonpos.mpr (cut_le a t))]
    rw [sum_neg_distrib,sum_sub_distrib,layers,layers]
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (show j.val ≤ i.val from a)))]
    simp_rw [fun t => abs_of_nonneg (sub_nonneg.mpr (cut_le a t))]
    rw [sum_sub_distrib,layers,layers]

theorem align (a b : Column s h) (t : ℕ) :
    ∑ i, |cut t (a i) - cut t (b i)| = |∑ i, (cut t (a i)-cut t (b i))| := by
  by_cases h : ∀ i, cut t (a i) ≤ cut t (b i)
  · simp_rw [fun i => abs_of_nonpos (sub_nonpos.mpr (h i))]
    rw [sum_neg_distrib,abs_of_nonpos (sum_nonpos (fun i _ => sub_nonpos.mpr (h i)))]
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have g (j) : cut t (b j) ≤ cut t (a j) := by
    rcases le_total i j with e|e
    · have u := cut_le (a.monotone e) t
      unfold cut at *
      split_ifs at * <;> linarith
    · have u := cut_le (b.monotone e) t
      unfold cut at *
      split_ifs at * <;> linarith
  simp_rw [fun i => abs_of_nonneg (sub_nonneg.mpr (g i))]
  rw [abs_of_nonneg (sum_nonneg (fun i _ => sub_nonneg.mpr (g i)))]

def travel (a b : Column s h) (π : Equiv.Perm (Fin s)) :=
  ∑ i, |((a i).val:ℝ)-(b (π i)).val|

theorem sorted_min (a b : Column s h) (π : Equiv.Perm (Fin s)) :
    travel a b 1 ≤ travel a b π := by
  unfold travel
  simp_rw [distance]
  rw [sum_comm,sum_comm (s := univ) (t := range h)]
  apply sum_le_sum
  intro t _
  change (∑ i, |cut t (a i)-cut t (b i)|) ≤ _
  rw [align,sum_sub_distrib,← Equiv.sum_comp π (fun i => cut t (b i)),← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

def cost (Q : Paths s h w) (π : Matching s w) :=
  ∑ j, travel (Q j.castSucc) (Q j.succ) (π j)

def emd (Q : Paths s h w) := cost Q (fun _ => 1)

theorem emd_min (Q : Paths s h w) (π : Matching s w) : emd Q ≤ cost Q π :=
  sum_le_sum (s := univ) (fun j _ => sorted_min (Q j.castSucc) (Q j.succ) (π j))

abbrev Grid (h w : ℕ) := Fin (w+1) × Fin h

def sites (Q : Paths s h w) : Finset (Grid h w) :=
  univ.image (fun v : Fin (w+1) × Fin s => (v.1,Q v.1 v.2))

def flowCost (μ : Grid h w → ℝ) (p : ℝ) (Q : Paths s h w) (π : Matching s w) :=
  (∑ v : Fin (w+1) × Fin s, -μ (v.1,Q v.1 v.2)) + p*cost Q π

def tailMass (μ : Grid h w → ℝ) (Q : Paths s h w) := ∑ i ∈ (sites Q)ᶜ, μ i

theorem lemma31 (μ : Grid h w → ℝ) (p : ℝ) (Q : Paths s h w) :
    flowCost μ p Q (fun _ => 1) = -(∑ i ∈ sites Q, μ i) + p*emd Q := by
  unfold flowCost sites emd
  rw [sum_image,sum_neg_distrib]
  rintro ⟨j,i⟩ _ ⟨k,l⟩ _ e
  obtain ⟨rfl,g⟩ := Prod.mk.inj e
  exact Prod.ext rfl ((Q j).injective g)

def Optimal (μ : Grid h w → ℝ) (p : ℝ) (Q : Paths s h w) (π : Matching s w) :=
  ∀ (R : Paths s h w) (σ : Matching s w), flowCost μ p Q π ≤ flowCost μ p R σ

theorem uncross {μ : Grid h w → ℝ} {p : ℝ} {Q : Paths s h w} {π : Matching s w}
    (hp : 0 ≤ p) (ho : Optimal μ p Q π) (R : Paths s h w) :
    tailMass μ Q + p*emd Q ≤ tailMass μ R + p*emd R := by
  have h := (show flowCost μ p Q (fun _ => 1) ≤ flowCost μ p Q π from
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (emd_min Q π) hp)).trans (ho R (fun _ => 1))
  rw [lemma31,lemma31] at h
  unfold tailMass
  linarith only [h,sum_add_sum_compl (sites Q) μ,sum_add_sum_compl (sites R) μ]

end
end Papers.ApproxModels.EMD
