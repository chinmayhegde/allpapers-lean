import Papers.MatrixQueries.Batches

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] {n T : ℕ} {P : Finset J}
  {ε δ M : ℝ}

/-- Algorithm 1 after T rounds. Intersection of the T filters is independent
of their order. Only the returned right products Y depend on the unknown. -/
def candidates (P : Finset J) (B : J → I → V → ℝ) (ε M : ℝ)
    (r : Fin T → Fin n → V → Bool) (Y : Fin T → Fin n → I → ℝ) :=
  P.filter fun j => ∀ i, √(residual (B j) (r i) (Y i)) ≤ (1+ε/2)*M

theorem filter_budget (ht : 0 < T) (he : 0 < ε)
    (hd : 0 < δ) (hp : P.Nonempty)
    (per : 1152*log (8*T/δ)/ε^2 ≤ n)
    (total : 1152*log (8*P.card/δ)/ε^2 ≤ (n:ℝ)*T) :
    T*(2*risk n (ε/6)) + P.card*risk (n*T) (ε/6) < δ := by
  have hk : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have e : 0 < ε/6 := by positivity
  have d : 0 < δ/2 := by positivity
  have a := risk_budget e d (Nat.cast_pos.mpr ht) (n := n)
    (by convert per using 1; ring_nf)
  have b := risk_budget e d hk (n := n*T)
    (by rw [Nat.cast_mul]; convert total using 1; ring_nf)
  linarith

/-- Claim 2 with explicit integer budgets and failure allocation.
Also handles M = OPT = 0 without division. -/
theorem filter_success (A : I → V → ℝ) (B : J → I → V → ℝ) (best : J)
    (hbest : best ∈ P) (hM : error (A-B best) ≤ M)
    (hn : 0 < n) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (per : 1152*log (8*T/δ)/ε^2 ≤ n)
    (total : 1152*log (8*P.card/δ)/ε^2 ≤ (n:ℝ)*T) :
    prob (fun r : Fin T → Fin n → V → Bool =>
      let C := candidates P B ε M r (fun i j => query A (r i j))
      ¬(best ∈ C ∧ ∀ j ∈ C, error (A-B j) ≤ (1+ε)*M)) < δ := by
  have hm : 0 ≤ M := (sqrt_nonneg _).trans hM
  have h := batch (T := T) P (fun j => A-B j) best hn
    (by positivity : 0 < ε/6) (by linarith)
  refine lt_of_le_of_lt (le_trans ?_ h) (filter_budget ht he hd ⟨best,hbest⟩ per total)
  apply av_mono
  intro r
  let C := candidates P B ε M r (fun i j => query A (r i j))
  have mem (j) : j ∈ C ↔ j ∈ P ∧ ∀ i, approx (A-B j) (r i) ≤ (1+ε/2)*M := by
    simp only [C,candidates,mem_filter,residual_eq,approx]
  by_cases good : Good P (fun j => A-B j) best (ε/6) r
  · have ok : best ∈ C ∧ ∀ j ∈ C, error (A-B j) ≤ (1+ε)*M := by
      constructor
      · refine (mem best).mpr ⟨hbest,fun i => (good.1 i).trans ?_⟩
        exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 1+ε/6)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hm)
      · intro j hj
        obtain ⟨hjp,pass⟩ := (mem j).mp hj
        obtain ⟨i,hi⟩ := good.2 j hjp
        apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-ε/6)
        rw [← mul_assoc]
        exact (hi.trans (pass i)).trans (mul_le_mul_of_nonneg_right (by nlinarith) hm)
    change bit (¬(best ∈ C ∧ ∀ j ∈ C, error (A-B j) ≤ (1+ε)*M)) ≤ _
    rw [bit,if_neg (not_not.mpr ok)]
    exact bit_nonneg _
  · unfold bit
    rw [if_pos good]
    split <;> norm_num

/-- Theorem 3, right sketch events (7) and (12) in a single iteration.
Detection is simultaneous over the whole family, even for a data-dependent output. -/
theorem detect (C : J → I → V → ℝ) (best : J) (hM : error (C best) ≤ M)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    prob (fun r : Fin T → Fin n → V → Bool =>
      ¬((∀ i, approx (C best) (r i) ≤ (1+ε/12)*M) ∧
        ∀ j ∈ P, (3+ε)*M < error (C j) →
          ∃ i, (3+3*ε/4)*M < approx (C j) (r i))) ≤
      T*(2*risk n (ε/16)) + P.card*risk (n*T) (ε/16) := by
  have hm : 0 ≤ M := (sqrt_nonneg _).trans hM
  refine le_trans ?_ (batch P C best hn (by positivity : 0 < ε/16) (by linarith))
  apply av_mono
  intro r
  suffices hh : Good P C best (ε/16) r →
      (∀ i, approx (C best) (r i) ≤ (1+ε/12)*M) ∧
      ∀ j ∈ P, (3+ε)*M < error (C j) →
        ∃ i, (3+3*ε/4)*M < approx (C j) (r i) by
    unfold bit
    split_ifs <;> norm_num
    tauto
  intro good
  constructor
  · intro i
    exact (good.1 i).trans ((mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 1+ε/16)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hm))
  · intro j hj bad
    obtain ⟨i,hi⟩ := good.2 j hj
    refine ⟨i,lt_of_lt_of_le ?_ hi⟩
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left bad (by linarith : 0 < 1-ε/16))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hm

end
end Papers.MatrixQueries.Sign
