import Papers.MatrixQueries.Median
import Papers.MatrixQueries.Bilinear

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V I J : Type} [Fintype V] [Fintype I] {P : Finset J} {m T : ℕ}

def vmv_score (ht : 0 < T) (r : Fin T → Fin m → Bits I V) (Y : Fin T → Fin m → ℝ)
    (B : I → V → ℝ) := median ht fun i =>
  (∑ j, (Y i j - bilinear B (r i j))^2) / m

theorem vmv_bound (A B : I → V → ℝ) (hm : 0 < m) (ht : 0 < T)
    {ε : ℝ} (he : 0 < ε) (size : 768 ≤ m*ε^2) :
    prob (fun r : Fin T → Fin m → Bits I V =>
      ¬within ε (mass (A-B)) (vmv_score ht r (fun i j => bilinear A (r i j)) B)) ≤
      exp (T * (-(1:ℝ)/4)) := by
  obtain ⟨h,h'⟩ := bilinear_moments (A-B)
  have h₂ : av (fun r => (bilinear (A-B) r ^ 2)^2) ≤ 9*mass (A-B)^2 := by
    simp_rw [← pow_mul]
    exact h'
  have hb := block_bound _ (mass_nn (A-B)) h h₂ he hm size
  unfold vmv_score
  simp_rw [← bilinear_sub]
  exact amplify ht _ hb

/-- Claim 5 using mT scalar queries. Every candidate shares the same table Y.
The factor in the fourth moment is nine, including all crossed pairings. -/
theorem vmv_select (hp : P.Nonempty) (A : I → V → ℝ) (B : J → I → V → ℝ)
    (hm : 0 < m) (ht : 0 < T) {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (size : 768 ≤ m*ε^2) (reps : 4*log (2*P.card/δ) ≤ T) :
    prob (fun r : Fin T → Fin m → Bits I V =>
      ¬accurate ε (fun j => mass (A-B j))
        (pick hp (fun j => vmv_score ht r (fun i k => bilinear A (r i k)) (B j))) P) < δ := by
  have hk : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have hl : exp (T * (-(1:ℝ)/4)) ≤ δ/(2*P.card) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_exp,
      log_div (by positivity) (by positivity)]
    rw [log_div (by positivity) hd.ne'] at reps
    linarith
  refine lt_of_le_of_lt (select_bound hp _ _ (fun j => mass_nn (A-B j)) he he'
    (fun j _ => vmv_bound A (B j) hm ht he size)) ?_
  linarith only [(le_div_iff₀ (by positivity)).mp hl,hd]

end
end Papers.MatrixQueries.Sign
