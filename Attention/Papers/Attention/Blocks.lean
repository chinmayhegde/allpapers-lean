import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.Core

namespace Papers.Attention.Blocks
variable {α β : Type} {k n : ℕ} [NeZero k]

/-- Cyclic shifts visit every block pair exactly once, including the wrap. -/
def indexing (k : ℕ) [NeZero k] : (Fin k × Fin k) ≃ (Fin k × Fin k) where
  toFun p := (p.2,p.2+p.1)
  invFun p := (p.2-p.1,p.1)
  left_inv := by rintro ⟨t,i⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

def batch (R : α → β → Prop) (A : Fin k → Fin n → α)
    (B : Fin k → Fin n → β) (t : Fin k) :=
  ∃ i a b, R (A i a) (B (i+t) b)

theorem shifts (R : α → β → Prop) (A : Fin k → Fin n → α)
    (B : Fin k → Fin n → β) :
    (∃ t, batch R A B t) ↔ ∃ i j a b, R (A i a) (B j b) := by
  constructor
  · rintro ⟨t,i,a,b,h⟩
    exact ⟨i,i+t,a,b,h⟩
  · rintro ⟨i,j,a,b,h⟩
    exact ⟨j-i,i,a,b,by rw [add_sub_cancel]; exact h⟩

/-- k calls at k n^(2-ε) cost k² n^(2-ε). The new input size is k*n. -/
theorem saving {u v ε : ℝ} (hu : 0 < u) (huv : u ≤ v) (he : 0 ≤ ε) :
    u^2 * v^((2:ℝ)-ε) ≤ (u*v)^((2:ℝ)-ε/2) := by
  have hv := hu.trans_le huv
  have h := Real.rpow_le_rpow hu.le huv (show 0 ≤ ε/2 by positivity)
  have a : u^2 = u^((2:ℝ)-ε/2)*u^(ε/2) := by
    rw [← Real.rpow_add hu,sub_add_cancel,Real.rpow_two]
  have b : v^((2:ℝ)-ε/2) = v^(ε/2)*v^((2:ℝ)-ε) := by
    rw [← Real.rpow_add hv]
    congr 1
    ring
  rw [a,Real.mul_rpow hu.le hv.le,b,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv.le _)) (Real.rpow_nonneg hu.le _)

/-- Lemma 6, finite reduction and explicit time budget for all the calls.
The premise must include any cost of preparing each batch and decoding it. -/
theorem lemma6 (R : α → β → Prop) (A : Fin k → Fin n → α)
    (B : Fin k → Fin n → β) (answer : Fin k → Prop) (time : Fin k → ℝ)
    (ok : ∀ t, answer t ↔ batch R A B t)
    {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (hkn : k ≤ n)
    (charge : ∀ t, time t ≤ C*k*(n:ℝ)^((2:ℝ)-ε)) :
    ((∃ t, answer t) ↔ ∃ i j a b, R (A i a) (B j b)) ∧
      ∑ t, time t ≤ C*((k:ℝ)*n)^((2:ℝ)-ε/2) := by
  refine ⟨(exists_congr ok).trans (shifts R A B),?_⟩
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have le : (k:ℝ) ≤ n := by exact_mod_cast hkn
  calc
    _ ≤ ∑ _ : Fin k, C*k*(n:ℝ)^((2:ℝ)-ε) := Finset.sum_le_sum (fun t _ => charge t)
    _ = C*((k:ℝ)^2 * (n:ℝ)^((2:ℝ)-ε)) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (saving hk le he.le) hc

/-- The intermediate estimate k*n^(2-ε/2) cannot absorb the entire
k²*n^(2-ε) budget uniformly. Take ε=1 and k=n-1, n a square. -/
theorem missing_factor (C : ℝ) :
    ∃ k n : ℕ, 0 < k ∧ k < n ∧
      C*k*(n:ℝ)^((2:ℝ)-1/2) < (k:ℝ)^2 * (n:ℝ)^((2:ℝ)-1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max C 1 + 1)
  have hm' : 2 < (m:ℝ) := by linarith [le_max_right C 1]
  have hcm : C+1 < m := by linarith [le_max_left C 1]
  have ma : 2 < m := by exact_mod_cast hm'
  have hsq : 1 < m^2 := by nlinarith
  refine ⟨m^2-1,m^2,by omega,by omega,?_⟩
  rw [Nat.cast_sub hsq.le,Nat.cast_one,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity)]
  rw [show (↑(2:ℕ):ℝ)*(2-1/2) = ↑(3:ℕ) by norm_num,
    show (↑(2:ℕ):ℝ)*(2-1) = ↑(2:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
  have h : C*m < (m:ℝ)^2-1 := by nlinarith
  have h1 : 0 < (m:ℝ)^2-1 := by nlinarith
  nlinarith only [mul_lt_mul_of_pos_right h (show 0 < ((m:ℝ)^2-1)*(m:ℝ)^2 by positivity)]
end Papers.Attention.Blocks
