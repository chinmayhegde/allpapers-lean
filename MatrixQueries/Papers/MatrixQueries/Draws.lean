import Papers.MatrixQueries.Sampling

open Real Finset
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical

/-- Each cell is an independent uniform subset, without replacement.
Only the cell for the current pool is inspected in each fresh row. -/
abbrev Cell {J : Type} (q : ℕ) (C : Finset J) :=
  ↥(C.powersetCard (min q C.card))

instance cellNE {J : Type} (q : ℕ) (C : Finset J) : Nonempty (Cell q C) :=
  (powersetCard_nonempty.mpr (min_le_right q C.card)).to_subtype

abbrev Row (J : Type) (q : ℕ) := (C : Finset J) → Cell q C

theorem marginal {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] (i : ι) (f : β i → ℝ) :
    av (fun r : ∀ j, β j => f (r i)) = av f := by
  let g : ∀ j, β j → ℝ := fun j a => if e : j = i then f (e ▸ a) else 1
  have prod (r : ∀ j, β j) : ∏ j, g j (r j) = f (r i) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ h; simp [g,h]
    · simp
  have a : av (fun r : ∀ j, β j => ∏ j, g j (r j)) = ∏ j, av (g j) := by
    unfold av
    rw [← Fintype.prod_sum,prod_div_distrib,Fintype.card_pi,Nat.cast_prod]
  simp_rw [prod] at a
  rw [a,prod_eq_single i]
  · simp [g]
  · intro j _ h; simp [g,h,av_const]
  · simp

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] {q m t n r : ℕ}
    {ε M : ℝ}

abbrev Coins (J I : Type) (q m t : ℕ) :=
  (Fin t → Row J q) × (Fin m → I → Bool)

def reps (C : Finset J) (i : Fin t) (ω : Coins J I q m t) : Finset J :=
  (ω.1 i C).val

theorem sampled (C H : Finset J) (hC : C.Nonempty) (sub : H ⊆ C)
    (i : Fin t) {d : ℕ} (hd : 0 < d) (large : C.card ≤ d*H.card) :
    prob (fun ω : Coins J I q m t => Disjoint (reps C i ω) H) ≤ exp (-(q*(d:ℝ)⁻¹)) := by
  let f := fun R : Cell q C => bit (Disjoint R.val H)
  change av (fun ω : Coins J I q m t => f (ω.1 i C)) ≤ _
  rw [av_pair (fun (a : Fin t → Row J q) (_ : Fin m → I → Bool) => f (a i C))]
  simp_rw [av_const]
  rw [av_coord (fun a : Row J q => f (a C))]
  rw [marginal (β := Cell q) C f]
  apply miss C H hC sub (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hd))
  rw [inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast large

def leftOK (D : J → Fin n → I → ℝ) (ε : ℝ) (x : Fin m → I → Bool) (j : J) :=
  (1-ε/16)*error (D j) ≤ approx (D j) x ∧ approx (D j) x ≤ (1+ε/16)*error (D j)

theorem left_bound (C : Finset J) (i : Fin t) (D : J → Fin n → I → ℝ)
    (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 1) :
    prob (fun ω : Coins J I q m t => ∃ j ∈ reps C i ω, ¬leftOK D ε ω.2 j) ≤
      q*(2*risk m (ε/16)) := by
  let bad := fun (a : Fin t → Row J q) (x : Fin m → I → Bool) =>
    ∃ j ∈ (a i C).val, ¬leftOK D ε x j
  have bound (a : Fin t → Row J q) : prob (bad a) ≤ q*(2*risk m (ε/16)) := by
    refine (Sign.union (a i C).val (fun j x => ¬leftOK D ε x j) _ (fun _ h => h)).trans ?_
    calc
      _ ≤ ∑ _j ∈ (a i C).val, 2*risk m (ε/16) :=
        sum_le_sum fun j _ => sketch (D j) hm (by positivity) (by linarith)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp (a i C).property).2]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by unfold risk; positivity)
  change av (fun ω : Coins J I q m t => bit (bad ω.1 ω.2)) ≤ _
  rw [av_pair (fun a x => bit (bad a x))]
  exact (av_mono bound).trans_eq (av_const _)

end
end Papers.MatrixQueries.Sign.Adaptive
