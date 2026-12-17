import Papers.MatrixQueries.Filter
import Papers.MatrixQueries.Main

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] {n m t b : ℕ}

/-- Row j contains the scaled right product corresponding to column j
of the random sign matrix. The output is stored transposed. -/
def scaled (C : I → V → ℝ) (r : Fin n → V → Bool) (j : Fin n) (i : I) :=
  ∑ v, (sign (r j v)/√(n:ℝ))*C i v

theorem scaled_energy (C : I → V → ℝ) (r : Fin n → V → Bool) :
    mass (scaled C r) = estimate C r := by
  have h (i j) : scaled C r j i = dot univ (C i) (r j)/√(n:ℝ) := by
    unfold scaled dot
    simp_rw [div_mul_eq_mul_div,← sum_div]
  unfold mass energy estimate sample
  simp_rw [h,div_pow,sq_sqrt (Nat.cast_nonneg n),← sum_div]

/-- Equation (4) for a reused left sketch. First draw all other coins ω.
Each padded transcript lists at most b tests, determined without the
left sketch. The actual path may depend on that sketch arbitrarily. -/
theorem left_reuse {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq J]
    (tests : Ω → (Fin t → Fin n) → Finset J)
    (small : ∀ ω v, (tests ω v).card ≤ b)
    (mat : Ω → J → I → V → ℝ)
    (path : Ω → (Fin m → V → Bool) → Fin t → Fin n)
    (hm : 0 < m) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    prob (fun p : Ω × (Fin m → V → Bool) =>
      ∃ j ∈ tests p.1 (path p.1 p.2),
        ¬((1-ε/16)*error (mat p.1 j) ≤ approx (mat p.1 j) p.2 ∧
          approx (mat p.1 j) p.2 ≤ (1+ε/16)*error (mat p.1 j))) ≤
      ((n^t*b : ℕ) : ℝ)*(2*risk m (ε/16)) := by
  let bad := fun ω j (r : Fin m → V → Bool) =>
    ¬((1-ε/16)*error (mat ω j) ≤ approx (mat ω j) r ∧
          approx (mat ω j) r ≤ (1+ε/16)*error (mat ω j))
  let fail := fun ω r => ∃ j ∈ tests ω (path ω r), bad ω j r
  let q := 2*risk m (ε/16)
  have h (ω : Ω) : prob (fail ω) ≤ ((n^t*b : ℕ) : ℝ)*q := by
    let S := univ.biUnion (tests ω)
    refine (Sign.union S (bad ω) (fail ω) ?_).trans ?_
    · rintro r ⟨j,hj,hb⟩
      exact ⟨j,mem_biUnion.mpr ⟨_,mem_univ (path ω r),hj⟩,hb⟩
    · calc
        _ ≤ ∑ _j ∈ S, q := sum_le_sum fun j _ =>
          sketch (mat ω j) hm (by positivity) (by linarith)
        _ = (S.card : ℝ)*q := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (transcript_count n t b (tests ω) (small ω)))
          (by unfold q risk; positivity)
  change av (fun p : Ω × (Fin m → V → Bool) => bit (fail p.1 p.2)) ≤ _
  rw [av_pair (fun ω r => bit (fail ω r))]
  exact (av_mono h).trans_eq (av_const _)

/-- Equations (13)–(14). If the representatives hit any filter retaining
at least a 1/q fraction, rejecting the representative forces strict shrinkage. -/
theorem shrink (C R : Finset J) (right left : J → ℝ) {q : ℕ} {ε M : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hm : 0 ≤ M)
    (hit : C.card ≤ q*(C.filter fun j => right j ≤ (1+ε/12)*M).card →
      ∃ j ∈ R, right j ≤ (1+ε/12)*M)
    (good : ∀ j ∈ R, left j ≤ (1+ε/16)*right j)
    (reject : ∀ j ∈ R, (1+ε/6)*M < left j) :
    q*(C.filter fun j => right j ≤ (1+ε/12)*M).card < C.card := by
  by_contra! h
  obtain ⟨j,hj,hpass⟩ := hit h
  apply (not_le.mpr (reject j hj))
  refine (good j hj).trans ((mul_le_mul_of_nonneg_left hpass (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hm

end
end Papers.MatrixQueries.Sign
