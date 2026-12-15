import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

open scoped InnerProductSpace
namespace Papers

theorem iterate_bound (e : ℕ → ℝ) (q floor : ℝ) (hq : 0 ≤ q)
    (step : ∀ i, e (i+1) ≤ q * e i + (1-q) * floor) (n : ℕ) :
    e n ≤ q^n * e 0 + (1-q^n) * floor := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith only [step n, mul_le_mul_of_nonneg_left ih hq]

theorem cancel_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 ≤ b*a) : a ≤ b := by
  rcases ha.eq_or_lt with he|hp
  · exact he ▸ hb
  exact le_of_mul_le_mul_right (by linarith) hp

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem triangle (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem prune {x z y : E} {c : ℝ} (h : ‖z - y‖ ≤ c * ‖x - y‖) :
    ‖x - z‖ ≤ (1+c) * ‖x - y‖ := by
  have t := triangle x y z
  rw [norm_sub_rev y z] at t
  linarith

theorem sq_triangle (x y z : E) : ‖x-z‖^2 ≤ 2*‖x-y‖^2 + 2*‖y-z‖^2 := by
  nlinarith [triangle x y z, norm_nonneg (x-z), sq_nonneg (‖x-y‖ - ‖y-z‖)]

variable [InnerProductSpace ℝ E]
def RIP (A : E →ₗ[ℝ] F) (S : Submodule ℝ E) (δ : ℝ) : Prop :=
  ∀ u ∈ S, (1-δ)*‖u‖^2 ≤ ‖A u‖^2 ∧ ‖A u‖^2 ≤ (1+δ)*‖u‖^2

variable {A : E →ₗ[ℝ] F} {S : Submodule ℝ E} {δ : ℝ}

/-- Polarize the restricted quadratic inequality on a subspace, balancing both vectors. -/
theorem RIP.cross (h : RIP A S δ) {u v : E} (hu : u ∈ S) (hv : v ∈ S) :
    ⟪u,v⟫_ℝ - ⟪A u,A v⟫_ℝ ≤ δ*‖u‖*‖v‖ := by
  by_cases h₁ : u = 0
  · simp [h₁]
  by_cases h₂ : v = 0
  · simp [h₂]
  have hp := (h _ (S.add_mem (S.smul_mem ‖v‖ hu) (S.smul_mem ‖u‖ hv))).1
  have hm := (h _ (S.sub_mem (S.smul_mem ‖v‖ hu) (S.smul_mem ‖u‖ hv))).2
  rw [map_add, norm_add_sq_real, norm_add_sq_real, map_smul, map_smul] at hp
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, map_smul, map_smul] at hm
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    real_inner_smul_left, real_inner_smul_right] at hp hm
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₂))
  linarith only [hp,hm]

theorem RIP.noise (h : RIP A S δ) {v : E} (hv : v ∈ S) (n : F)
    {r : ℝ} (hr : 0 ≤ r) (hr' : 1+δ ≤ r^2) :
    ⟪n,A v⟫_ℝ ≤ r*‖n‖*‖v‖ := by
  have hv' : ‖A v‖ ≤ r * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (h _ hv).2.trans (mul_le_mul_of_nonneg_right hr' (sq_nonneg _))
  linarith only [real_inner_le_norm n (A v), mul_le_mul_of_nonneg_left hv' (norm_nonneg n)]

end Papers
