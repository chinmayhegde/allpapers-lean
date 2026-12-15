import Papers.Rate
import Papers.Core

open scoped InnerProductSpace
namespace Papers.LowRank
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- MAPLE on the joint span. g and g₀ denote the projected gradients.
The restricted gradient hypotheses are explicit, as is the tail estimate. -/
theorem maple {x u z g g₀ : E} {M m η ν q : ℝ}
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hq : 0 ≤ q)
    (rate : 1+M^2*η^2-2*m*η ≤ q^2)
    (strong : m*‖x-u‖^2 ≤ ⟪x-u,g-g₀⟫_ℝ)
    (smooth : ‖g-g₀‖ ≤ M*‖x-u‖)
    (tail : ‖z-u‖ ≤ ν * ‖x-η • g-u‖) :
    ‖z-u‖ ≤ ν*q*‖x-u‖ + ν*η*‖g₀‖ := by
  have h : ‖x-u-η • (g-g₀)‖ ≤ q*‖x-u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hη]
    linarith only [mul_le_mul_of_nonneg_left strong hη,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) smooth 2) (sq_nonneg η),
      mul_le_mul_of_nonneg_right rate (sq_nonneg ‖x-u‖)]
  have t := norm_sub_le (x-u-η • (g-g₀)) (η • g₀)
  rw [show x-u-η • (g-g₀)-η • g₀ = x-η • g-u by rw [smul_sub]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hη] at t
  linarith only [tail,mul_le_mul_of_nonneg_left t hν,mul_le_mul_of_nonneg_left h hν]

theorem maple_path (x g : ℕ → E) (u g₀ : E) {M m η ν q : ℝ}
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hq : 0 ≤ q) (contract : ν*q < 1)
    (rate : 1+M^2*η^2-2*m*η ≤ q^2)
    (strong : ∀ i, m*‖x i-u‖^2 ≤ ⟪x i-u,g i-g₀⟫_ℝ)
    (smooth : ∀ i, ‖g i-g₀‖ ≤ M*‖x i-u‖)
    (tail : ∀ i, ‖x (i+1)-u‖ ≤ ν * ‖x i-η • g i-u‖) (n : ℕ) :
    ‖x n-u‖ ≤ (ν*q)^n*‖x 0-u‖ + (1-(ν*q)^n)*(ν*η*‖g₀‖/(1-ν*q)) := by
  apply iterate_bound (fun i => ‖x i-u‖) _ _ (mul_nonneg hν hq) _ n
  intro i
  rw [mul_div_cancel₀ _ (sub_pos.mpr contract).ne']
  exact maple hη hν hq rate (strong i) (smooth i) (tail i)

omit [InnerProductSpace ℝ E] in
theorem tail_of_comparison {u v z : E} {δ : ℝ}
    (comp : ‖z-v‖ ≤ (1+δ)*‖v-u‖) : ‖z-u‖ ≤ (2+δ)*‖v-u‖ := by
  linarith only [triangle z v u,comp]

theorem accuracy (x g : ℕ → E) (u g₀ : E) {M m η ν q : ℝ}
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hq : 0 ≤ q) (contract : ν*q < 1)
    (rate : 1+M^2*η^2-2*m*η ≤ q^2)
    (strong : ∀ i, m*‖x i-u‖^2 ≤ ⟪x i-u,g i-g₀⟫_ℝ)
    (smooth : ∀ i, ‖g i-g₀‖ ≤ M*‖x i-u‖)
    (tail : ∀ i, ‖x (i+1)-u‖ ≤ ν * ‖x i-η • g i-u‖) {n : ℕ} {ε : ℝ} (he : 0 < ε)
    (budget : Real.log (‖x 0-u‖/ε) ≤ n*(1-ν*q)) :
    ‖x n-u‖ ≤ ε + ν*η*‖g₀‖/(1-ν*q) := by
  exact (maple_path x g u g₀ hη hν hq contract rate strong smooth tail n).trans
    (geometric_floor (by positivity) he budget
      (div_nonneg (by positivity) (sub_nonneg.mpr contract.le)))
end Papers.LowRank
