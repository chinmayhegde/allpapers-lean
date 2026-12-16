import Papers.Attention.Main

namespace Papers.Attention.Sliding
open Finset Real
variable {q m n k d : ℕ}

/-- At w = 4m the even center 2i+2 can see only odd positions
2j+1 with j in [i+1-m,i+m]. Even arbitrary row labels cannot cover k² pairs. -/
theorem missed (size : k*k = n*(4*m)) (hk : 0 < k)
    (A B : ℕ → Fin k) :
    ∃ a b, ¬ ∃ (i : Fin n) (j : ℕ),
      2*i.val+2 ≤ 2*j+1+2*m ∧ 2*j+1 ≤ 2*i.val+2+2*m ∧ A j = a ∧ B i.val = b := by
  by_contra! all
  let f : Fin n × Fin (2*m) → Fin k × Fin k :=
    fun p => (A (p.1.val+1+p.2.val-m), B p.1.val)
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨i,j,lo,hi,rfl,rfl⟩ := all a b
    refine ⟨(i,⟨j+m-(i.val+1),by omega⟩),?_⟩
    simp only [f,show i.val+1+(j+m-(i.val+1))-m = j by omega]
  have h := Fintype.card_le_of_surjective f onto
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  have eq : n*(4*m) = 2*(n*(2*m)) := by ring
  have := Nat.mul_pos hk hk
  omega

/-- Each of q² blocks has m pairs of alternating tokens. -/
abbrev Slot (q m : ℕ) := Fin (q*q*m)
def slot (u v : Fin q) (i : Fin m) : Slot q m :=
  finProdFinEquiv (finProdFinEquiv (u,v), i)

def left (s : Slot q m) : Fin q × Fin m :=
  ((finProdFinEquiv.symm (finProdFinEquiv.symm s).1).1,(finProdFinEquiv.symm s).2)
def right (s : Slot q m) : Fin q × Fin m :=
  ((finProdFinEquiv.symm (finProdFinEquiv.symm s).1).2,(finProdFinEquiv.symm s).2)

def visible (s t : Slot q m) : Prop :=
  2*s.val ≤ 2*t.val+1+2*m ∧ 2*t.val+1 ≤ 2*s.val+2*m

theorem covers (a b : Fin q × Fin m) :
    ∃ s t : Slot q m, visible s t ∧ left s = a ∧ right t = b := by
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  refine ⟨slot u v i,slot u v j,?_,by simp [left,slot],by simp [right,slot]⟩
  change 2*(i.val+m*(v.val+q*u.val)) ≤ 2*(j.val+m*(v.val+q*u.val))+1+2*m ∧
    2*(j.val+m*(v.val+q*u.val))+1 ≤ 2*(i.val+m*(v.val+q*u.val))+2*m
  omega

theorem length_identity (q m : ℕ) :
    2*(q*q*m)*(4*m) = 8*(q*m)^2 := by ring

open scoped Classical in
/-- A rows have value zero and B rows value one. Include all B rows in
the real window, even when their block differs from that of the query. -/
noncomputable def output (A B : Fin q × Fin m → Fin d → ℕ) (C : ℝ) (s : Slot q m) :=
  ∑ j : Slot q m, if visible s j then
    exp (∑ l, (A (left s) l : ℝ) * (C * B (right j) l)) else 0

theorem sliding (A B : Fin q × Fin m → Fin d → ℕ) {t : ℕ} (ht : 1 ≤ t)
    {μ b : ℝ} (hm : 0 ≤ μ) (hl : μ < 1) (hb : 0 ≤ b) :
    ∃ C θ : ℝ, 0 ≤ C ∧ ∀ y : Slot q m → ℝ,
      (∀ i, |y i-output A B C i| ≤ μ*output A B C i+b) →
      ((∃ a j, t ≤ score (A a) (B j)) ↔ ∃ i, θ < y i) := by
  classical
  obtain ⟨C,hc,gap⟩ := scale hm hl hb ht (q*q*m)
  let S := fun i j => score (A (left i)) (B (right j))
  let f := fun i j => if visible i j then exp (C*S i j) else 0
  have eq (i) : output A B C i = ∑ j, f i j := by
    simp [output,f,S,score,mul_sum,mul_left_comm]
  refine ⟨C,(1+μ)*(↑(q*q*m)*exp (C*(t-1:ℝ))) + b,hc,fun y hy => ?_⟩
  constructor
  · rintro ⟨a,j,h⟩
    obtain ⟨i,l,v,rfl,rfl⟩ := covers a j
    have lo : exp (C*t) ≤ output A B C i := by
      rw [eq]
      apply le_trans _ (single_le_sum (f := f i) (fun k _ => by unfold f; split <;> positivity)
        (mem_univ l))
      rw [show f i l = exp (C*S i l) by simp [f,v]]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hc)
    refine ⟨i,show (1+μ)*(↑(q*q*m)*exp (C*(t-1:ℝ))) + b < y i from ?_⟩
    linarith only [gap,(abs_le.mp (hy i)).1,mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hl.le)]
  · rintro ⟨i,h⟩
    by_contra! no
    have hi : output A B C i ≤ ↑(q*q*m)*exp (C*(t-1:ℝ)) := by
      rw [eq]
      refine le_trans (b := ∑ _j : Slot q m, exp (C*(t-1:ℝ))) (sum_le_sum ?_) (by simp [Slot])
      intro j _
      unfold f
      split
      · apply exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hc
        rw [le_sub_iff_add_le]
        exact_mod_cast (show S i j+1 ≤ t from no _ _)
      · positivity
    linarith only [h,(abs_le.mp (hy i)).2,mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+μ by positivity)]

/-- For 1 ≤ q ≤ m, even the main-text rectangular budget gives a
polynomial saving on the combined TVPP size q*m. -/
theorem rectangular {u v ε : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (he : 0 ≤ ε) :
    (2*(u*u*v))*(4*v)^((1:ℝ)-ε) ≤ 8*(u*v)^((2:ℝ)-ε/2) := by
  have hv := hu.trans_le huv
  have h : (4:ℝ)^((1:ℝ)-ε) ≤ 4 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by linarith : (1:ℝ)-ε ≤ 1)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 4) hv.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Blocks.saving hu huv he) (by norm_num : (0:ℝ) ≤ 8))
  rw [show (2:ℝ)-ε = (1-ε)+1 by ring,rpow_add hv,rpow_one]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ u*u*v*v^((1:ℝ)-ε) by positivity)]
end Papers.Attention.Sliding
