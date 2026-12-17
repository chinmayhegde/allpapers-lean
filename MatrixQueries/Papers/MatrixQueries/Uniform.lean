import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]

/-- Uniform expectation. All random bits in a table are sampled jointly
from the full finite function space. -/
def av (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

def bit (P : Prop) : ℝ := if P then 1 else 0

def prob (P : α → Prop) := av fun a => bit (P a)

theorem av_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem av_add (f g : α → ℝ) : av (fun i => f i + g i) = av f + av g := by
  rw [av,sum_add_distrib,add_div]; rfl

theorem av_sub (f g : α → ℝ) : av (fun i => f i - g i) = av f - av g := by
  rw [av,sum_sub_distrib,sub_div]; rfl

theorem av_mul (a : ℝ) (f : α → ℝ) : av (fun i => a * f i) = a * av f := by
  rw [av,← mul_sum,mul_div_assoc]; rfl

theorem av_const [Nonempty α] (a : ℝ) : av (fun _ : α => a) = a := by
  simp only [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem av_sum {ι : Type} (S : Finset ι) (f : ι → α → ℝ) :
    av (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, av (f i) := by
  unfold av
  rw [sum_comm,sum_div]

theorem av_equiv (e : α ≃ β) (f : β → ℝ) : av (fun a => f (e a)) = av f := by
  rw [av,av,Fintype.card_congr e,Equiv.sum_comp e]

theorem av_pair (f : α → β → ℝ) :
    av (fun p : α × β => f p.1 p.2) = av (fun i => av (f i)) := by
  simp only [av,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  rw [div_div, mul_comm (Fintype.card β : ℝ)]

theorem av_power (n : ℕ) (f : α → ℝ) :
    av (fun r : Fin n → α => ∏ i, f (r i)) = (av f)^n := by
  unfold av
  rw [div_pow,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  congr 1
  simpa using (Fintype.prod_sum (fun (_ : Fin n) (a : α) => f a)).symm

theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

theorem prob_nonneg (P : α → Prop) : 0 ≤ prob P :=
  div_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (by positivity)

theorem union {ι : Type} (S : Finset ι) (P : ι → α → Prop) (Q : α → Prop)
    (h : ∀ a, Q a → ∃ i ∈ S, P i a) :
    prob Q ≤ ∑ i ∈ S, prob (P i) := by
  unfold prob
  rw [← av_sum S (fun i a => bit (P i a))]
  apply av_mono
  intro a
  by_cases ha : Q a
  · obtain ⟨i,hi,hp⟩ := h a ha
    have le := single_le_sum (f := fun j => bit (P j a)) (fun _ _ => bit_nonneg _) hi
    simpa [bit,ha,hp] using le
  · simp [bit,ha]

theorem prob_or (P Q R : α → Prop) (h : ∀ a, R a → P a ∨ Q a) :
    prob R ≤ prob P + prob Q := by
  unfold prob
  rw [← av_add]
  apply av_mono
  intro i
  specialize h i
  unfold bit
  split_ifs <;> norm_num
  tauto

theorem prob_all (n : ℕ) (P : α → Prop) :
    prob (fun r : Fin n → α => ∀ i, P (r i)) = prob P ^ n := by
  unfold prob
  rw [← av_power]
  congr 1
  funext r
  by_cases h : ∀ i, P (r i)
  · simp [bit,h]
  · rw [show bit (∀ i, P (r i)) = 0 by simp [bit,h]]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [bit,hi])).symm

end
end Papers.MatrixQueries.Sign
