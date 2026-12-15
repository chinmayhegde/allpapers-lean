import Papers.GAN.Algorithm
import Papers.Rate

/-! The logarithmic iteration count and the loss from using an approximate inner solve. -/
namespace Papers.GAN
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : Set E} {γ β : ℝ}

theorem unique_recovery (A : E →ₗ[ℝ] F) (hg : 0 < γ)
    (lower : ∀ x ∈ S, ∀ u ∈ S, γ*‖x-u‖^2 ≤ ‖A (x-u)‖^2)
    (u : E) (hu : u ∈ S) :
    ∃! x, x ∈ S ∧ ∀ v ∈ S, ‖A u-A x‖^2 ≤ ‖A u-A v‖^2 := by
  refine ⟨u, ⟨hu, fun v _ => by simp⟩, ?_⟩
  rintro x ⟨hx,hm⟩
  have h := lower _ hu _ hx
  rw [map_sub] at h
  have hh := hm u hu
  simp only [sub_self,norm_zero, zero_pow (by decide : 2 ≠ 0)] at hh
  apply Classical.byContradiction
  intro hne
  exact (not_lt_of_ge (h.trans hh)) (mul_pos hg (pow_pos (norm_sub_pos_iff.mpr (Ne.symm hne)) _))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- This version permits a certified squared-distance error at every approximate projection.
The certificate only needs to compare against the true signal. -/
theorem approximate_iterations (A : E →ₗ[ℝ] F) (x : ℕ → E) (u : E)
    {δ ε : ℝ} (hg : 0 < γ) (hb : γ ≤ β) (hc : β < 2*γ)
    (lo : ∀ i, γ*‖u-x i‖^2 - δ ≤ ‖A (u-x i)‖^2)
    (hi : ∀ i, ‖A (x (i+1)-x i)‖^2 ≤ β*‖x (i+1)-x i‖^2)
    (proj : ∀ i, ‖x (i+1)-gradient A (A u) β (x i)‖^2 ≤
        ‖u-gradient A (A u) β (x i)‖^2 + ε)
    (n : ℕ) :
    let q := β/γ-1
    let b := (β/γ*δ+β*ε)/(1-q)
    γ*‖u-x n‖^2 ≤ q^n * ‖A u-A (x 0)‖^2 + (1-q^n)*b + δ := by
  intro q b
  have hq : 0 ≤ q := sub_nonneg.mpr ((one_le_div hg).mpr hb)
  have h1 : q < 1 := by
    unfold q
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hg]
    linarith
  have hr : (1-q)*b = β/γ*δ+β*ε := mul_div_cancel₀ _ (sub_pos.mpr h1).ne'
  have h := iterate_bound (fun i => ‖A u-A (x i)‖^2) q b hq (fun i => by
    rw [hr, ← add_assoc]
    exact inexact_step A _ _ _ (hg.trans_le hb) hg (proj i) (lo i) (hi i)) n
  have ht := lo n
  rw [map_sub] at ht
  exact sub_le_iff_le_add.mp (ht.trans h)

/-- Explicit version of the logarithmic iteration count for signal accuracy ε. -/
theorem linear_rate (cl : IsClosed S) (init : (0:E) ∈ S) (A : E →ₗ[ℝ] F)
    (hg : 0 < γ) (hb : γ ≤ β) (hc : β < 2*γ)
    (lo : ∀ x ∈ S, ∀ u ∈ S, γ*‖x-u‖^2 ≤ ‖A (x-u)‖^2)
    (hi : ∀ x ∈ S, ∀ u ∈ S, ‖A (x-u)‖^2 ≤ β*‖x-u‖^2)
    (u : E) (hu : u ∈ S) {ε : ℝ} (he : 0 < ε) (n : ℕ)
    (budget : Real.log (‖A u‖^2/(γ*ε^2)) ≤ n*(1-(β/γ-1))) :
    ‖run cl init A (A u) β n-u‖ ≤ ε := by
  have h := finite_error cl init A hg hb hc (τ := 0) (by simpa using lo) hi u hu n
  simp only [mul_zero,zero_div,add_zero] at h
  have hq := sub_nonneg.mpr ((one_le_div hg).mpr hb)
  have hsq := le_of_mul_le_mul_left
    (h.trans (geometric_budget hq (by positivity) budget)) hg
  nlinarith

end Papers.GAN
