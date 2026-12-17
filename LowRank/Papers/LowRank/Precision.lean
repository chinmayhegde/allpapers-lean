import Papers.LowRank.Iterates
import Papers.LowRank.GaussianScore
import Papers.LowRank.Rates

open MeasureTheory Real
open scoped ENNReal
open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

def scoreLevel (A : Mat) (r n : ℕ) :=
  √3 * (96*‖A⁻¹‖) * √((r:ℝ)*Fintype.card V/n)

/-- A simultaneous version of (23)–(32). The tail and rank tests are
required of the algorithm, while curvature and the spectrum are conclusions. -/
theorem gaussian_path {S U : Mat} {n r : ℕ} {η ν q l u δ z : ℝ}
    (hp : (S+U).PosDef) (hn : 0 < n) (size : Fintype.card V ≤ n) (hu : dim U ≤ r)
    (s : Window S l u) (target : U.PosSemidef) (hδ : 0 ≤ δ)
    (mode : z = 0 ∨ z = radius U δ)
    (ha : 0 < l-z) (hb : 0 < u+radius U δ)
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hq : 0 ≤ q)
    (rate : 1+(1/(l-z)^2)^2*η^2-2*(1/(u+radius U δ)^2)*η ≤ q^2)
    (contract : ν*q < 1) (budget : ν*η*scoreLevel (S+U) r n/(1-ν*q) ≤ δ) :
    Normal.iid V n {w | ¬ ∀ X : ℕ → Mat,
      ValidPath (Normal.empirical hp w) S U r η ν (l-z) (u+radius U δ) z X →
      Certified S U η ν q (scoreLevel (S+U) r n) (l-z) (u+radius U δ) z X} ≤
    2 * ENNReal.ofReal (exp (-(Fintype.card V:ℝ))) := by
  refine le_trans (measure_mono ?_) (Normal.gaussian_score hp hn size hu)
  intro w bad ok
  apply bad
  intro X path
  exact certified_path s target hδ mode ha hb hη hν hq (by unfold scoreLevel; positivity)
    rate contract budget ok path

/-- In the spectral interval [a,b] the corrected oversampling test
uses the eighth power of the ratio. -/
theorem eighth_power {k r a b γ : ℝ} (hk : 0 ≤ k) (hγ : 0 < γ)
    (ha : 0 < a) (hb : 0 < b) (size : k+4*k/γ*(b/a)^8 < r) :
    factor (excess r k γ) (1/b^2) (1/a^2) ((1/b^2)/(1/a^2)^2) < 1 := by
  apply contract_rank hk hγ (by positivity) (by positivity)
  rw [show ((1/a^2)/(1/b^2))^4 = (b/a)^8 by field_simp; ring]
  exact size

end
end Papers.LowRank
