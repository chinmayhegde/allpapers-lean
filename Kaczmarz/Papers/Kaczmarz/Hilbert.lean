import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.Core

/-! Orthogonal decomposition for a contraction and the spectrum of a relaxed row sweep. -/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace Papers.Kaczmarz.Hilbert
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section
variable [CompleteSpace E]

theorem fixed_orthogonal (T : E →L[𝕜] E) (ht : ‖T‖ ≤ 1) :
    LinearMap.ker (1 - T.toLinearMap) = (LinearMap.range (1 - T.toLinearMap))ᗮ := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      Submodule.mem_orthogonal]
  change x = T x ↔ _
  constructor
  · intro hx
    have hh : adjoint T x = x := by
      apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜)
      · simpa using (adjoint T).le_of_opNorm_le (by simpa using ht : ‖adjoint T‖ ≤ 1) x
      rw [adjoint_inner_left, ← hx, ← InnerProductSpace.norm_sq_eq_re_inner]
    rintro _ ⟨y, rfl⟩
    change ⟪y - T y, x⟫_𝕜 = 0
    rw [inner_sub_left, ← adjoint_inner_right, hh, sub_self]
  intro h
  have he : ⟪x - T x,x⟫_𝕜 = 0 := h _ ⟨x,rfl⟩
  rw [inner_sub_left,sub_eq_zero] at he
  symm
  exact eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜)
    (by simpa using T.le_of_opNorm_le ht x)
    (by rw [← he, ← InnerProductSpace.norm_sq_eq_re_inner])

/-- In a general Hilbert space the second summand must be closed. -/
theorem lemma5_closure (T : E →L[𝕜] E) (ht : ‖T‖ ≤ 1) :
    IsCompl (LinearMap.ker (1 - T.toLinearMap))
      (LinearMap.range (1 - T.toLinearMap)).topologicalClosure := by
  rw [fixed_orthogonal T ht, ← Submodule.orthogonal_orthogonal_eq_closure]
  exact Submodule.isCompl_orthogonal_of_completeSpace

end

variable [FiniteDimensional 𝕜 E]

/-- Lemma 5 in the dimensions used by the paper, including complex data. -/
theorem lemma5 (T : E →L[𝕜] E) (ht : ‖T‖ ≤ 1) :
    IsCompl (LinearMap.ker (1 - T.toLinearMap)) (LinearMap.range (1 - T.toLinearMap)) := by
  letI := FiniteDimensional.complete 𝕜 E
  rw [fixed_orthogonal T ht]
  exact IsCompl.symm Submodule.isCompl_orthogonal_of_completeSpace

def step (ω : ℝ) (K : Submodule 𝕜 E) : E →ₗ[𝕜] E :=
  1 - (ω : 𝕜) • (K.subtype.comp K.orthogonalProjection.toLinearMap)

theorem dissipation (ω : ℝ) (K : Submodule 𝕜 E) (x : E) :
    ‖step ω K x‖^2 = ‖x‖^2 - ω*(2-ω)*‖K.orthogonalProjection x‖^2 := by
  let y := (K.orthogonalProjection x : E)
  have he : ⟪x-y,y⟫_𝕜 = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero x _ (K.orthogonalProjection x).property
  rw [inner_sub_left,sub_eq_zero] at he
  change ‖x-(ω:𝕜) • y‖^2 = ‖x‖^2 - ω*(2-ω)*‖y‖^2
  rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, he, RCLike.re_ofReal_mul,
    ← InnerProductSpace.norm_sq_eq_re_inner, norm_smul, RCLike.norm_ofReal,
    mul_pow, sq_abs]
  ring

def sweep (ω : ℝ) : List (Submodule 𝕜 E) → E →ₗ[𝕜] E
  | [] => 1
  | K::t => (step ω K).comp (sweep ω t)

theorem sweep_bound {ω : ℝ} (hp : 0 < ω) (hu : ω < 2)
    (t : List (Submodule 𝕜 E)) (x : E) :
    ‖sweep ω t x‖ ≤ ‖x‖ ∧ (‖x‖ ≤ ‖sweep ω t x‖ → sweep ω t x = x) := by
  induction t with
  | nil => simp [sweep]
  | cons K t ih =>
    let y := sweep ω t x
    have hw : 0 < ω*(2-ω) := mul_pos hp (sub_pos.mpr hu)
    have h : ‖step ω K y‖ ≤ ‖y‖ :=
      le_of_sq_le_sq ((dissipation ω K y).le.trans
        (sub_le_self _ (mul_nonneg hw.le (sq_nonneg _)))) (norm_nonneg _)
    refine ⟨h.trans ih.1,fun he => ?_⟩
    have hy : y = x := ih.2 (he.trans h)
    have eq : ‖step ω K y‖ = ‖y‖ := le_antisymm h (ih.1.trans he)
    have hz := dissipation ω K y
    rw [eq, eq_sub_iff_add_eq, add_eq_left, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hz
    change y - (ω:𝕜) • (K.orthogonalProjection y : E) = x
    rw [hz.resolve_left hw.ne']
    simpa using hy

theorem lemma10 {ω : ℝ} (hp : 0 < ω) (hu : ω < 2) (t : List (Submodule 𝕜 E)) :
    (∀ x y, ‖sweep ω t x - sweep ω t y‖ ≤ ‖x-y‖) ∧
    ∀ (c : 𝕜) (v : E), v ≠ 0 → sweep ω t v = c • v → c = 1 ∨ ‖c‖ < 1 := by
  refine ⟨fun x y => by rw [← map_sub]; exact (sweep_bound hp hu _ _).1,?_⟩
  intro c v hv he
  by_cases h : ‖c‖ < 1
  · exact Or.inr h
  have hn : ‖v‖ ≤ ‖sweep ω t v‖ := by
    rw [he,norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_of_not_gt h)
  have hfix := (sweep_bound hp hu t v).2 hn
  left
  exact smul_left_injective 𝕜 hv (he.symm.trans (hfix.trans (one_smul 𝕜 v).symm))

end Papers.Kaczmarz.Hilbert
