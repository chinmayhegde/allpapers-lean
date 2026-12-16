import Papers.MatrixQueries.Decision
open Real Finset
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq J]
  {n m t r q d : ℕ} {ε M : ℝ}

def keep (C : J → I → V → ℝ) (u : Batch V r n) (ε M : ℝ) (S : Finset J) (a : Fin r) :=
  S.filter fun j => approx (C j) (u a) ≤ (1+ε/12)*M

def Covered (C : J → I → V → ℝ) (u : Batch V r n) (ε M : ℝ) (S : Finset J)
    (i : Fin t) (d : ℕ) (ω : Coins J I q m t) :=
  ∀ a : Fin r,
    (S.card ≤ d*(keep C u ε M S a).card → ¬Disjoint (reps S i ω) (keep C u ε M S a)) ∧
    ∀ j ∈ reps S i ω, leftOK (data C u a) ε ω.2 j

def cost (r q m d : ℕ) (ε : ℝ) :=
  r*(exp (-(q*(d:ℝ)⁻¹))+q*(2*risk m (ε/16)))

theorem local_bound (C : J → I → V → ℝ) (u : Batch V r n) (S : Finset J)
    (hs : S.Nonempty) (i : Fin t) (hd : 0 < d) (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 1) :
    prob (fun ω : Coins J I q m t => ¬Covered C u ε M S i d ω) ≤ cost r q m d ε := by
  let bad := fun (a : Fin r) (ω : Coins J I q m t) =>
    (S.card ≤ d*(keep C u ε M S a).card ∧ Disjoint (reps S i ω) (keep C u ε M S a)) ∨
      ∃ j ∈ reps S i ω, ¬leftOK (data C u a) ε ω.2 j
  refine (Sign.union univ bad _ ?_).trans ?_
  · intro ω f
    by_contra h
    apply f
    intro a
    exact ⟨fun c g => h ⟨a,mem_univ _,.inl ⟨c,g⟩⟩,
      fun j hj => Classical.byContradiction fun z => h ⟨a,mem_univ _,.inr ⟨j,hj,z⟩⟩⟩
  have single (a : Fin r) : prob (bad a) ≤ exp (-(q*(d:ℝ)⁻¹))+q*(2*risk m (ε/16)) := by
    let H := keep C u ε M S a
    by_cases large : S.card ≤ d*H.card
    · refine (prob_or _ _ _ ?_).trans (add_le_add
        (sampled S H hs (filter_subset _ _) i hd large)
        (left_bound S i (data C u a) hm he hu))
      exact fun _ h => h.imp_left And.right
    · refine le_trans ?_ ((left_bound S i (data C u a) hm he hu).trans
        (le_add_of_nonneg_left (exp_pos _).le))
      apply av_mono
      intro ω
      simp [bad,show ¬S.card ≤ d*(keep C u ε M S a).card from large]
  simpa only [cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun a _ => single a)

variable [NeZero r] [Nonempty J]

def winner (S : Finset J) (f : J → ℝ) : J :=
  if h : S.Nonempty then pick h f else Classical.arbitrary J

def decision (C : J → I → V → ℝ) (u : Batch V r n) (ε M : ℝ) (S R : Finset J)
    (x : Fin m → I → Bool) : J ⊕ Fin r :=
  let f := fun a j => approx (data C u a j) x
  let b := fun a => winner R (f a)
  if h : ∃ a, (1+ε/6)*M < f a (b a) then .inr h.choose
  else .inl (winner S (radius (data C u) b))

omit [Fintype J] [DecidableEq J] in
theorem round_ok {S P : Finset J} (sub : S ⊆ P)
    (C : J → I → V → ℝ) (best : J) (hb : best ∈ S) (u : Batch V r n)
    (he : 0 < ε) (hu : ε ≤ 1) (hm : 0 ≤ M) (right : GoodRight P C best ε M u)
    (i : Fin t) (ω : Coins J I q m t) (hq : 0 < q) (ok : Covered C u ε M S i d ω) :
    match decision C u ε M S (reps S i ω) ω.2 with
    | .inl j => j ∈ S ∧ error (C j) ≤ (3+ε)*M
    | .inr a => d*(keep C u ε M S a).card < S.card := by
  let R := reps S i ω
  have hs : S.Nonempty := ⟨_,hb⟩
  have hr : R.Nonempty := card_pos.mp (by
    rw [show R.card = min q S.card from (mem_powersetCard.mp (ω.1 i S).property).2]
    exact lt_min hq (card_pos.mpr hs))
  let f := fun a j => approx (data C u a j) ω.2
  let b := fun a => winner R (f a)
  have spec (a) : b a ∈ R ∧ ∀ j ∈ R, f a (b a) ≤ f a j := by
    unfold b winner
    rw [dif_pos hr]
    exact (R.exists_min_image (f a) hr).choose_spec
  unfold decision
  dsimp only
  by_cases h : ∃ a, (1+ε/6)*M < f a (b a)
  ·
    rw [dif_pos h]
    let a := h.choose
    have fail : (1+ε/6)*M < f a (b a) := h.choose_spec
    apply shrink S R (fun j => approx (C j) (u a)) (f a) he.le hu hm
    · intro big
      obtain ⟨j,hj,v⟩ := not_disjoint_iff.mp ((ok a).1 big)
      exact ⟨j,hj,(mem_filter.mp v).2⟩
    · intro j hj
      have g := ((ok a).2 j hj).2
      rw [error,data,scaled_energy] at g
      exact g
    · exact fun j hj => fail.trans_le ((spec a).2 j hj)
  ·
    rw [dif_neg h]
    change winner S (radius (data C u) b) ∈ S ∧ error (C (winner S (radius (data C u) b))) ≤ (3+ε)*M
    have eq (g : J → ℝ) : winner S g = pick hs g := dif_pos hs
    rw [eq]
    refine minimax hs sub C best hb u he hm right b ?_
    intro a
    have lo := ((ok a).2 _ (spec a).1).1
    have hi : f a (b a) ≤ (1+ε/6)*M := le_of_not_gt fun z => h ⟨a,z⟩
    apply le_of_mul_le_mul_left _ (show 0 < 1-ε/16 by linarith)
    refine (lo.trans hi).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hm

end
end Papers.MatrixQueries.Sign.Adaptive
