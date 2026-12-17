import Papers.MatrixQueries.Round

open Real Finset
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
  {n m t r q d : ℕ} [NeZero r] {ε M : ℝ}

/-- Consume the rows in reverse index order. One left table is used throughout.
A rejection invokes exactly one right filter. -/
def run (C : J → I → V → ℝ) (u : Fin t → Batch V r n) (ε M : ℝ)
    (ω : Coins J I q m t) : ℕ → Finset J → Option J
  | 0, _ => none
  | k+1, S =>
    if h : k < t then
      let i : Fin t := ⟨k,h⟩
      match decision C (u i) ε M S (reps S i ω) ω.2 with
      | .inl j => some j
      | .inr a => run C u ε M ω k (keep C (u i) ε M S a)
    else none

def Success (P : Finset J) (C : J → I → V → ℝ) (ε M : ℝ) (out : Option J) :=
  ∃ j ∈ P, out = some j ∧ error (C j) ≤ (3+ε)*M

theorem tree_bound (P : Finset J) (C : J → I → V → ℝ) (best : J)
    (u : Fin t → Batch V r n) (right : ∀ i, GoodRight P C best ε M (u i))
    (he : 0 < ε) (hu : ε ≤ 1) (hM : 0 ≤ M)
    (hd : 0 < d) (hm : 0 < m) (hq : 0 < q)
    (k : ℕ) (hk : k ≤ t) (S : Finset J) (sub : S ⊆ P)
    (hb : best ∈ S) (small : S.card < d^k) :
    prob (fun ω : Coins J I q m t => ¬Success P C ε M (run C u ε M ω k S)) ≤
      (r+1:ℝ)^k * cost r q m d ε := by
  have nn : 0 ≤ cost r q m d ε := by unfold cost risk; positivity
  induction k generalizing S with
  | zero =>
    rw [pow_zero] at small
    have := card_pos.mpr (show S.Nonempty from ⟨_,hb⟩)
    omega
  | succ k ih =>
    let i : Fin t := ⟨k,hk⟩
    let next := keep C (u i) ε M S
    let bad := fun (a : Fin r) (ω : Coins J I q m t) =>
      d*(next a).card < S.card ∧ ¬Success P C ε M (run C u ε M ω k (next a))
    have child (a : Fin r) : prob (bad a) ≤ (r+1:ℝ)^k * cost r q m d ε := by
      by_cases drop : d*(next a).card < S.card
      · have hb' : best ∈ next a := mem_filter.mpr ⟨hb,(right i).1 a⟩
        rw [pow_succ'] at small
        have lt := Nat.lt_of_mul_lt_mul_left (drop.trans small)
        simpa only [bad,drop,true_and] using ih (by omega) (next a)
          (Subset.trans (filter_subset _ _) sub) hb' lt
      · simp [bad,drop,prob,bit,av_const]
        positivity
    have fail : prob (fun ω => ∃ a, bad a ω) ≤ (r:ℝ)*((r+1:ℝ)^k * cost r q m d ε) := by
      refine (Sign.union univ bad _ ?_).trans ?_
      · rintro ω ⟨a,g⟩; exact ⟨a,mem_univ _,g⟩
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun a _ => child a)
    refine (prob_or _ _ _ ?_).trans ((add_le_add
      (local_bound (M := M) C (u i) S ⟨_,hb⟩ i hd hm he hu) fail).trans ?_)
    · intro ω b
      by_cases ok : Covered C (u i) ε M S i d ω
      · have good := round_ok sub C best hb (u i) he hu hM (right i) i ω hq ok
        rw [run,dif_pos (show k < t from hk)] at b
        change ¬Success P C ε M (match decision C (u i) ε M S (reps S i ω) ω.2 with
          | .inl j => some j
          | .inr a => run C u ε M ω k (next a)) at b
        cases e : decision C (u i) ε M S (reps S i ω) ω.2 with
        | inl j =>
          rw [e] at good b
          exact False.elim (b ⟨j,sub good.1,rfl,good.2⟩)
        | inr a =>
          rw [e] at good b
          exact Or.inr ⟨a,good,b⟩
      exact Or.inl ok
    · rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by simp : 1 ≤ (r:ℝ)+1) (n := k)) nn]

/-- Theorem 3 with an explicit finite failure bound. -/
theorem theorem3 (P : Finset J) (C : J → I → V → ℝ) (best : J) (hb : best ∈ P)
    (hM : error (C best) ≤ M) (he : 0 < ε) (hu : ε ≤ 1)
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (small : P.card < d^t) :
    prob (fun p : (Fin t → Batch V r n) × Coins J I q m t =>
      ¬Success P C ε M (run C p.1 ε M p.2 t P)) ≤
      t*(r*(2*risk n (ε/16)) + P.card*risk (n*r) (ε/16)) +
        (r+1:ℝ)^t * cost r q m d ε := by
  let fail := fun (u : Fin t → Batch V r n) (ω : Coins J I q m t) =>
    ¬Success P C ε M (run C u ε M ω t P)
  let bad := fun (u : Fin t → Batch V r n) => ∃ i, ¬GoodRight P C best ε M (u i)
  let x := (r+1:ℝ)^t * cost r q m d ε
  have bound (u : Fin t → Batch V r n) : prob (fail u) ≤ bit (bad u) + x := by
    by_cases b : bad u
    · have cap : prob (fail u) ≤ 1 := by
        refine le_trans ?_ (av_const (α := Coins J I q m t) 1).le
        apply av_mono
        intro ω; unfold bit; split <;> norm_num
      rw [bit,if_pos b]
      exact cap.trans (le_add_of_nonneg_right (by unfold x cost risk; positivity))
    · rw [bit,if_neg b,zero_add]
      exact tree_bound P C best u (fun i => Classical.byContradiction fun h => b ⟨i,h⟩) he hu
        ((sqrt_nonneg _).trans hM) hd hm hq t le_rfl P (Subset.refl _) hb small
  change av (fun p : (Fin t → Batch V r n) × Coins J I q m t => bit (fail p.1 p.2)) ≤ _
  rw [av_pair (fun u ω => bit (fail u ω))]
  refine (av_mono bound).trans ?_
  rw [av_add,av_const]
  exact add_le_add_right (prob_any t (fun u : Batch V r n => ¬GoodRight P C best ε M u)
    |>.trans (mul_le_mul_of_nonneg_left (detect (P := P) C best hM hn he hu) (by positivity))) x

end
end Papers.MatrixQueries.Sign.Adaptive
