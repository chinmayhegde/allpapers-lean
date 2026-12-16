import Papers.MatrixQueries.Budget
import Papers.MatrixQueries.Queries
import Papers.MatrixQueries.Search

open Real Finset
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
  {n m t r q d l : ℕ} [NeZero r] {ε M : ℝ}

abbrev Tape (J I V : Type) (r n q m t : ℕ) :=
  (Fin t → Batch V r n) × Coins J I q m t

/-- A call costs at most m + tn queries. The default is a known family
member, used only when the bounded-error algorithm fails. -/
def call (A : I → V → ℝ) (B : J → I → V → ℝ) (P : Finset J) (j₀ : J)
    (ε M : ℝ) (w : Tape J I V r n q m t) :=
  let j := (execute A (plan (rows A w.2.2) B w.1 ε M w.2 t P)).getD j₀
  if j ∈ P then j else j₀

def acceptable (P : Finset J) (C : J → I → V → ℝ) (ε M : ℝ) (j : J) :=
  j ∈ P ∧ error (C j) ≤ (3+ε)*M

theorem call_bound (A : I → V → ℝ) (B : J → I → V → ℝ) (P : Finset J)
    (j₀ best : J) (hb : best ∈ P) (hM : error (A-B best) ≤ M)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (small : P.card < d^t) :
    prob (fun w : Tape J I V r n q m t =>
      ¬acceptable P (residuals A B) ε M (call A B P j₀ ε M w)) ≤
      riskSum P.card r n q m t d ε := by
  refine le_trans ?_ (theorem3 (r := r) P (residuals A B) best hb hM he hu hd hm hn hq small)
  apply av_mono
  intro w
  unfold call
  simp only [execute_plan]
  by_cases h : Success P (residuals A B) ε M (run (residuals A B) w.1 ε M w.2 t P)
  · obtain ⟨j,hj,e,b⟩ := h
    rw [e]
    simp only [Option.getD_some,if_pos hj,show acceptable P (residuals A B) ε M j from ⟨hj,b⟩,
      not_true_eq_false]
    exact (by simp [bit] : bit False = 0).le.trans (bit_nonneg _)
  simp [bit,h]
  split_ifs <;> norm_num

/-- Return the final accepted index. A single validation sketch and a
single Algorithm 2 tape can be reused across all thresholds. -/
def relative (A : I → V → ℝ) (B : J → I → V → ℝ) (P : Finset J) (j₀ : J)
    (ε M : ℝ) (w : Tape J I V r n q m t) (s : Fin l → V → Bool) :=
  let K := 6*(P.card:ℝ)
  let R := Grid.top ε K
  let out := fun i => call A B P j₀ (ε/24) (Grid.level ε (M/K) i) w
  let D := fun i => √(residual (B (out i)) s (fun a => query A (s a)))
  out (Grid.locate (Grid.accepts ε (M/K) D) (Grid.depth R) 0 R)

theorem relative_bound (A : I → V → ℝ) (B : J → I → V → ℝ) (P : Finset J)
    (j₀ best : J) (hb : best ∈ P) (h₀ : j₀ ∈ P)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (hl : 0 < l) (small : P.card < d^t)
    (lo : error (A-B best) ≤ M) (hi : M ≤ 6*P.card*error (A-B best)) :
    let R := Grid.top ε (6*P.card)
    prob (fun p : Tape J I V r n q m t × (Fin l → V → Bool) =>
      ¬acceptable P (residuals A B) ε (error (A-B best)) (relative A B P j₀ ε M p.1 p.2)) ≤
      ((R+1:ℕ):ℝ)*(riskSum P.card r n q m t d (ε/24) + 2*risk l (ε/24)) := by
  intro R
  let K := 6*(P.card:ℝ)
  let O := error (A-B best)
  let L := Grid.level ε (M/K)
  let C := residuals A B
  let out := fun (w : Tape J I V r n q m t) i => call A B P j₀ (ε/24) (L i) w
  let bad := fun i w => O ≤ L i ∧ ¬acceptable P C (ε/24) (L i) (out w i)
  let p := riskSum P.card r n q m t d (ε/24)
  have each (i) : prob (bad i) ≤ p := by
    by_cases a : O ≤ L i
    · simpa only [bad,a,true_and] using call_bound (r := r) A B P j₀ best hb a
        (by positivity : 0 < ε/24) (by linarith) hd hm hn hq small
    · simp only [bad,a,false_and]
      rw [prob,av_const]
      simp [bit]
      unfold p riskSum cost risk
      positivity
  have many : prob (fun w => ∃ i ≤ R, bad i w) ≤ ((R+1:ℕ):ℝ)*p := by
    refine (Sign.union (range (R+1)) bad _ ?_).trans ?_
    · rintro w ⟨i,hi,h⟩; exact ⟨i,mem_range.mpr (by omega),h⟩
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s := range (R+1)) (fun i _ => each i)
  have many' : prob (fun z : Tape J I V r n q m t × (Fin l → V → Bool) =>
      ∃ i ≤ R, bad i z.1) ≤ ((R+1:ℕ):ℝ)*p := by
    unfold prob
    rw [av_pair (fun w (_ : Fin l → V → Bool) => bit (∃ i ≤ R, bad i w))]
    simp_rw [av_const]
    exact many
  rw [mul_add]
  refine (prob_or _ _ _ ?_).trans (add_le_add many'
    (Grid.validate (fun w i => C (out w i)) R hl he hu))
  rintro ⟨w,s⟩ b
  by_contra no
  have h := not_or.mp no
  apply b
  have alg (i) (hi : i ≤ R) (a : O ≤ L i) :
      error (C (out w i)) ≤ (3+ε/24)*L i := by
    have g : acceptable P C (ε/24) (L i) (out w i) := by
      by_contra no
      exact h.1 ⟨i,hi,a,no⟩
    exact g.2
  have pk : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨_,hb⟩)
  have g := Grid.reduction he hu (show 0 ≤ O from sqrt_nonneg _) (show 0 < K by unfold K; positivity)
    lo hi (fun i => error (C (out w i))) (fun i => approx (C (out w i)) s)
    (by exact not_not.mp h.2) alg
  unfold relative
  simp only [residual_eq]
  refine ⟨?_,g.2.1⟩
  unfold call
  dsimp only
  split
  · assumption
  · exact h₀

end
end Papers.MatrixQueries.Sign.Adaptive
