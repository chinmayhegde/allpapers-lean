import Papers.GAN.Obstruction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Algorithm 1, the identities in its proof and the actual learning-rate interval. -/
open MeasureTheory Filter Papers.Graph Papers.Graph.Normal
open scoped InnerProductSpace ENNReal Topology
namespace Papers.GAN
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem algorithm1 {Z : Type} (G : Z → E) (cl : IsClosed (Set.range G))
    (init : (0:E) ∈ Set.range G) (A : E →ₗ[ℝ] F) (y : F) (η : ℝ) :
    let x := run cl init A y η⁻¹
    x 0 = 0 ∧ ∀ n, let w := x n + η • LinearMap.adjoint A (y - A (x n))
                   ∃ z, x (n+1) = G z ∧ ∀ a, ‖w-G z‖ ≤ ‖w-G a‖ := by
  intro x
  refine ⟨rfl,fun n => ?_⟩
  intro w
  let v := gradient A y η⁻¹ (x n)
  have he : w = v := by
    unfold v gradient w
    rw [inv_inv, ← neg_sub (A (x n)) y, map_neg, smul_neg, ← sub_eq_add_neg]
  obtain ⟨z,hz⟩ := feasible cl init A y (β := η⁻¹) (n+1)
  refine ⟨z,hz.symm,fun a => ?_⟩
  rw [he, hz, norm_sub_rev v, norm_sub_rev v]
  exact (nearest cl init v).choose_spec.2 (G a) ⟨a,rfl⟩

theorem loss_identity (A : E →ₗ[ℝ] F) (x z : E) (y : F) :
    2*⟪x-z,LinearMap.adjoint A (y-A x)⟫_ℝ =
      ‖y-A z‖^2 - ‖y-A x‖^2 - ‖A z-A x‖^2 := by
  rw [LinearMap.adjoint_inner_right, map_sub, show y-A z = (A x-A z)+(y-A x) by abel,
    norm_add_sq_real, norm_sub_rev (A z)]
  ring

/-- Equations (2.3) and (2.4), also allowing squared projection error ε. -/
theorem projected_loss (A : E →ₗ[ℝ] F) (x z u : E) {β ε : ℝ} (hb : 0 < β)
    (hproj : ‖z-gradient A (A u) β x‖^2 ≤ ‖u-gradient A (A u) β x‖^2 + ε) :
    2*⟪x-z,LinearMap.adjoint A (A u-A x)⟫_ℝ ≤
      β*‖u-x‖^2 - β*‖z-x‖^2 - 2*‖A u-A x‖^2 + β*ε ∧
    ‖A u-A z‖^2 ≤ β*‖u-x‖^2 - ‖A u-A x‖^2 -
      (β*‖z-x‖^2-‖A z-A x‖^2) + β*ε := by
  have h := Generative.projection hb.le rfl hproj (x := x)
  rw [gradient_spec _ _ hb, gradient_spec _ _ hb, map_sub, map_sub,
    ← neg_sub (A x) (A u), ← neg_sub (A x) (A z), inner_neg_left,
    inner_neg_left, real_inner_self_eq_norm_sq] at h
  have hi := loss_identity A x z (A u)
  rw [LinearMap.adjoint_inner_right, map_sub, ← neg_sub (A x) (A u), inner_neg_right, norm_neg] at hi ⊢
  constructor <;> linarith

/-- An absolute projection tolerance and S-REC slack contribute separately. -/
theorem inexact_step (A : E →ₗ[ℝ] F) (x z u : E) {β γ ε δ : ℝ}
    (hb : 0 < β) (hg : 0 < γ)
    (hproj : ‖z-gradient A (A u) β x‖^2 ≤ ‖u-gradient A (A u) β x‖^2 + ε)
    (lo : γ*‖u-x‖^2 - δ ≤ ‖A (u-x)‖^2) (hi : ‖A (z-x)‖^2 ≤ β*‖z-x‖^2) :
    ‖A u-A z‖^2 ≤ (β/γ-1)*‖A u-A x‖^2 + β/γ*δ + β*ε := by
  rw [map_sub] at lo hi
  have h : β*‖u-x‖^2 ≤ β/γ*(‖A u-A x‖^2 + δ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    linarith only [mul_le_mul_of_nonneg_left lo hb.le]
  linarith only [(projected_loss A x z u hb hproj).2, h, hi]

theorem stepsize {γ η : ℝ} (hg : 0 < γ) (hl : 1/(2*γ) < η) (hu : η < 1/γ) :
    γ < η⁻¹ ∧ η⁻¹ < 2*γ ∧ 0 < η⁻¹/γ-1 ∧ η⁻¹/γ-1 < 1 := by
  rw [one_div] at hl hu
  have hn : 0 < η := lt_trans (by positivity) hl
  have ha : γ < η⁻¹ := (lt_inv_comm₀ hg hn).mpr hu
  have hb : η⁻¹ < 2*γ := (inv_lt_comm₀ hn (by positivity)).mpr hl
  exact ⟨ha,hb,sub_pos.mpr ((one_lt_div hg).mpr ha),
    sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hg).mpr (by linarith))⟩

/-- The corrected theorem with the paper's learning-rate parametrization. -/
theorem zero_slack {Z Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → E →ₗ[ℝ] F)
    (G : Z → E) (cl : IsClosed (Set.range G)) (init : (0:E) ∈ Set.range G)
    {γ η ρ : ℝ} (hg : 0 < γ) (hl : 1/(2*γ) < η) (hu : η < 1/γ) (hρ : ρ^2 ≤ γ)
    {p q : ℝ≥0∞}
    (lo : μ {w | ¬∀ x ∈ Set.range G, ∀ u ∈ Set.range G, γ*‖x-u‖^2 ≤ ‖A w (x-u)‖^2} ≤ p)
    (hi : μ {w | ¬∀ v, ‖A w v‖ ≤ ρ*‖v‖} ≤ q) :
    μ {w | ¬∀ u ∈ Set.range G,
      Tendsto (run cl init (A w) (A w u) η⁻¹) atTop (𝓝 u)} ≤ p+q := by
  obtain ⟨ha,hb,_⟩ := stepsize hg hl hu
  refine theorem22 μ A cl init hg ha.le hb lo ((measure_mono ?_).trans hi)
  intro w bad hop
  apply bad
  intro x _ u _
  have h := pow_le_pow_left₀ (norm_nonneg _) (hop (x-u)) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hρ.trans ha.le) (sq_nonneg _))

/-- Differentiability alone does not ensure the latent minimizer exists. -/
theorem nonattainment :
    ∃ G : ℝ → ℝ, Differentiable ℝ G ∧ 0 ∈ Set.range G ∧
      ¬∃ z, ∀ a, ‖(-1:ℝ)-G z‖ ≤ ‖(-1:ℝ)-G a‖ := by
  refine ⟨fun z => Real.exp z - 1, by fun_prop, ⟨0,by simp⟩, ?_⟩
  rintro ⟨z,h⟩
  have he (t : ℝ) : ‖(-1:ℝ)-(Real.exp t-1)‖ = Real.exp t := by
    rw [show (-1:ℝ)-(Real.exp t-1) = -Real.exp t by ring, norm_neg,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
  have hn := h (z-1)
  rw [he,he,Real.exp_le_exp] at hn
  linarith

end
end Papers.GAN
