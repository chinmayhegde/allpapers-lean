import Papers.LowRank.Clipping
import Papers.LowRank.Precision

open MeasureTheory Real
open scoped ENNReal
open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

def stepLength (a b : ℝ) := (1/b^2)/(1/a^2)^2
def stepFactor (a b : ℝ) :=
  √(1+(1/a^2)^2*(stepLength a b)^2-2*(1/b^2)*stepLength a b)

/-- Corrected Theorem 11 for every trajectory of exact PSD truncations.
The sample and rank budgets refer only to inputs, never to the random path. -/
theorem exact_precision {S U : Mat} {n r : ℕ} {l u δ : ℝ}
    (hn : 0 < n) (size : Fintype.card V ≤ n) (s : Window S l u)
    (target : U.PosSemidef) (hδ : 0 ≤ δ) (hl : 0 < l) (hu : 0 < u)
    (rank : (dim U : ℝ)+4*dim U*((u+radius U δ)/l)^8 < r)
    (budget : multiplier r (dim U) * stepLength l (u+radius U δ) * scoreLevel (S+U) r n /
      (1-multiplier r (dim U)*stepFactor l (u+radius U δ)) ≤ δ) :
    let b := u+radius U δ
    let η := stepLength l b
    let ν := multiplier r (dim U)
    let q := stepFactor l b
    let hp := (s.positive hl).add_posSemidef target
    ν*q < 1 ∧
    Normal.iid V n {w | ¬ ∀ X : ℕ → Mat,
      ClipPath (Normal.empirical hp w) S X η r →
      Certified S U η ν q (scoreLevel (S+U) r n) l b 0 X} ≤
    2 * ENNReal.ofReal (exp (-(Fintype.card V:ℝ))) := by
  intro b η ν q hp
  have hb : 0 < b := by unfold b radius; positivity
  have hη : 0 ≤ η := by unfold η stepLength; positivity
  have hν : 0 ≤ ν := sqrt_nonneg _
  have hq : 0 ≤ q := sqrt_nonneg _
  have hr : dim U < r := by
    have h : (dim U:ℝ) < r := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) rank
    exact_mod_cast h
  have contract : ν*q < 1 :=
    eighth_power (Nat.cast_nonneg (dim U)) zero_lt_one hl hb (by simpa using rank)
  refine ⟨contract,?_⟩
  have h := gaussian_path hp hn size hr.le s target hδ (Or.inl rfl)
    (by simpa using hl : 0 < l-(0:ℝ)) hb hη hν hq
    (by rw [sub_zero]; exact sqrt_upper _) contract budget
  rw [sub_zero] at h
  refine le_trans (measure_mono ?_) h
  intro w bad good
  apply bad
  exact fun X path => good X (path.valid target hr l b)

end
end Papers.LowRank
