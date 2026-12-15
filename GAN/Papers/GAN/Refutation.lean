import Papers.GAN.Algorithm

open MeasureTheory Filter Papers.Graph Papers.Graph.Normal
open scoped ENNReal Topology
namespace Papers.GAN
open Curve

/-- Quantitative negation of the claimed probability for every tolerance cap.
Here p = 0, q = 1/10 and the single target works for every allowed learning rate. -/
theorem theorem22_refuted {ε : ℝ} (he : 0 < ε) :
    ∃ (γ ρ δ : ℝ) (G : ℝ → Ambient) (u : Ambient)
      (cl : IsClosed (Set.range G)) (h0 : 0 ∈ Set.range G),
    Differentiable ℝ G ∧ u ∈ Set.range G ∧
    0 < γ ∧ 0 < ρ ∧ ρ^2 ≤ γ ∧ 0 < δ ∧ δ ≤ ε ∧
    (∀ a : Fin 2 → Fin 3 → ℝ, ∀ x ∈ Set.range G, ∀ y ∈ Set.range G,
      γ*‖x-y‖^2 - δ ≤ ‖matrix a (x-y)‖^2) ∧
    iid (Fin 3) 2 {a | ¬∀ v, ‖matrix a v‖ ≤ ρ*‖v‖} ≤ ENNReal.ofReal (1/10) ∧
    (∃ η : ℝ, 1/(2*γ) < η ∧ η < 1/γ) ∧
    ∀ η : ℝ, 1/(2*γ) < η → η < 1/γ →
      iid (Fin 3) 2 {a | Tendsto (run cl h0 (matrix a) (matrix a u) η⁻¹)
        atTop (𝓝 u)} < ENNReal.ofReal (1-1/10) := by
  obtain ⟨ρ,γ,hρ,hg,hb,hh,hw⟩ := gaussian_obstruction
  let r := Real.sqrt (ε/(4*γ))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨hd,hu,hlo,hfail⟩ := hw r hr
  have hδ : 4*γ*r^2 = ε := by
    rw [show r^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ ε/(4*γ))]
    exact mul_div_cancel₀ _ (by positivity)
  have hi : 1/(2*γ) < 1/γ := one_div_lt_one_div_of_lt hg (by linarith)
  refine ⟨γ,ρ,4*γ*r^2,generator r,target r,closed r,Curve.init r,hd,hu,hg,hρ,hb,
    by positivity,hδ.le,hlo,hh,exists_between hi,fun η hl ht => ?_⟩
  exact lt_of_le_of_lt (hfail _ (stepsize hg hl ht).1.le)
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
end Papers.GAN
