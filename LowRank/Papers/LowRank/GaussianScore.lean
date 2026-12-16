import Papers.LowRank.Covariance
import Papers.LowRank.MatrixScores

open Matrix MeasureTheory Real
open scoped Matrix.L2OpNorm ENNReal
namespace Papers.LowRank.Normal
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
local notation "Mat" => Matrix V V ℝ

/-- Multiply standard normal rows by the symmetric square root of Σ. -/
def empirical {A : Mat} (hp : A.PosDef) (r : Fin n → V → ℝ) :=
  sample (Matrix.of r * hp.inv.posSemidef.sqrt)

theorem precision_tail {A : Mat} (hp : A.PosDef) (hn : 0 < n) (size : Fintype.card V ≤ n) :
    iid V n {r | ¬ ‖precisionScore (empirical hp r) A‖ ≤
      96*‖A⁻¹‖*√(Fintype.card V/(n:ℝ))} ≤
    2 * ENNReal.ofReal (exp (-(Fintype.card V:ℝ))) := by
  have h := covariance_tail hp.inv.posSemidef.sqrt hn size
  rw [hp.inv.posSemidef.posSemidef_sqrt.1, hp.inv.posSemidef.sqrt_mul_self] at h
  exact h

/-- One event controls all joint spaces, even if selected after seeing the data. -/
theorem gaussian_score {S U : Mat} (hp : (S+U).PosDef) (hn : 0 < n)
    (size : Fintype.card V ≤ n) {r : ℕ} (hu : dim U ≤ r) :
    iid V n {w | ¬ ∀ X Z : Mat, dim X ≤ r → dim Z ≤ r →
      ‖compress (joint (columns X) (columns Z) (columns U))
        (columns (precisionScore (empirical hp w) (S+U)))‖ ≤
        √3*(96*‖(S+U)⁻¹‖)*√((r:ℝ)*Fintype.card V/n)} ≤
      2 * ENNReal.ofReal (exp (-(Fintype.card V:ℝ))) := by
  refine le_trans (measure_mono ?_) (precision_tail hp hn size)
  intro w bad good
  apply bad
  intro X Z hx hz
  exact matrix_score _ _ _ _ (by positivity) (by positivity) (by positivity) hx hz hu good

end
end Papers.LowRank.Normal
