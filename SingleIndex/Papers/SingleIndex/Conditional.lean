import Papers.SingleIndex.ClassBound
import Papers.SingleIndex.PolarIntegral

open Real MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex.Process.Design
open Gaussian LogLinks

variable {E I W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] [Nonempty W] [Nonempty I] [MeasurableSpace E] [BorelSpace E]
    (D : Design I E W) {L b : ℝ} (v : I → E) (row : ∀ i x, D.A x i = ⟪v i,x⟫)
    (hb : 0 < b) (hv : ∀ i, ‖v i‖ ≤ b) (hR : 0 < D.R) (hL : 0 < L)

def weightCost (L b : ℝ) :=
  entropyCost (4*L^2*D.R^2*‖D.A‖*b) (Fintype.card I) (finrank ℝ E)

include row hb hv hR hL in
/-- The weight pseudometric from Lemma 19, including its prefactor.
The row bound b is √d for samples drawn with leverage probabilities. -/
theorem weight_entropy :
    ∃ P : Space W, Integrable P.H ∧ (∀ x y, D.weightDist L x y ≤ P.d x y) ∧
      P.J ≤ D.weightCost L b := by
  let t := 4*L^2*D.R*‖D.A‖
  let z : I → E := fun i => (t*D.R) • v i
  let u : W → E := fun x => D.R⁻¹ • D.w x
  have ht : 0 ≤ t := by unfold t; positivity
  have hu (x : W) : ‖u x‖ ≤ 1 := by
    rw [show u x = D.R⁻¹ • D.w x from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (inv_mul_le_iff₀ hR).mpr (by simpa using D.ball x)
  have hz (i : I) : ‖z i‖ ≤ t*D.R*b := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  have he (x y : W) : D.weightDist L x y = polarDist z u x y := by
    have h : (fun i => ⟪z i,u x-u y⟫) = t • (fun i => D.A (D.w x-D.w y) i) := by
      funext i
      unfold z u
      rw [← smul_sub,real_inner_smul_left,real_inner_smul_right,Pi.smul_apply,smul_eq_mul,row]
      field_simp
      ring
    rw [polarDist,rowNorm,h,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    rfl
  rw [weightCost,show 4*L^2*D.R^2*‖D.A‖*b = t*D.R*b by unfold t; ring]
  rcases ht.eq_or_lt with h|h
  · let P := polarSpace z u (B := 1) one_pos (fun i => (hz i).trans (by rw [← h]; simp)) hu
    have hp : P.H = fun _ => 0 := by
      funext r
      rw [Space.H]
      split
      next hr =>
        obtain ⟨w⟩ := ‹Nonempty W›
        have hc : Covers P.d r {w} := by
          intro x
          refine ⟨w,by simp,?_⟩
          change polarDist z u x w ≤ r
          rw [← he]
          change t * _ ≤ r
          rw [← h, zero_mul]
          exact hr.le
        have hn := P.number_le hc
        rw [Finset.card_singleton] at hn
        rw [le_antisymm hn (P.number_pos hr)]
        simp
      rfl
    exact ⟨P,by rw [hp]; exact integrable_zero _ _ _,fun x y => (he x y).le,
      by rw [Space.J,hp,← h]; simp [entropyCost]⟩
  obtain ⟨hi,hj⟩ := polar_integral z u (by positivity : 0 < t*D.R*b) hz hu
  exact ⟨_,hi,fun x y => (he x y).le,hj⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : I → Ω → ℝ} (hf : ∀ i, Fair μ (ξ i)) (ind : iIndepFun ξ μ)

include row hb hv hR hL hf ind in
/-- Equation (19), conditional on the sampled rows. No entropy hypothesis. -/
theorem fixed_rows (f : FunctionClass L) :
    Integrable (peak (fun x => signs ξ (D.pair f f x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (D.pair f f x)) ω ∂μ) ≤ 1312 * D.weightCost L b := by
  obtain ⟨P,hi,hp,hj⟩ := D.weight_entropy v row hb hv hR hL
  obtain ⟨hy,h⟩ := D.fixed_link hL.le hf ind P hi hp f
  exact ⟨hy,h.trans (by gcongr)⟩

include row hb hv hR hL hf ind in
/-- Both links vary over the entire Lipschitz class. All covering numbers,
entropy integrals and discretization errors are bounded for the given rows. -/
theorem joint_rows {C a η : ℝ} (ha : 0 < a) (hC : 0 < C) (heta : 0 < η)
    (window : ∀ i, D.q i * D.M ≤ a*(exp C - 1))
    (S : Finset I) (cut : ∀ i ∉ S, a ≤ D.q i * D.M) :
    Integrable (peak (fun x => signs ξ (D.joint (L := L) x))) μ ∧
      (∫ ω, peak (fun x => signs ξ (D.joint (L := L) x)) ω ∂μ) ≤
        2624 * (4*costLarge D L C * (16*√10) + 4*costSmall D L S * √(160*C/η) +
          D.weightCost L b) + 2 * (L*η*‖profile D a‖*(4*D.B L)) := by
  obtain ⟨P,hi,hp,hj⟩ := D.weight_entropy v row hb hv hR hL
  obtain ⟨hy,h⟩ := full_class ha hL hC D window S cut heta hf ind P hi hp
  exact ⟨hy,h.trans (by gcongr)⟩

end Papers.SingleIndex.Process.Design
