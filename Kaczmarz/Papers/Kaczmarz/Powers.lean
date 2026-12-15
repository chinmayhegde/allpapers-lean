import Papers.Kaczmarz.Pool
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic

open scoped InnerProductSpace Topology ENNReal
open Filter Metric
noncomputable section
namespace Papers.Kaczmarz.Hilbert
variable {𝕜 E I : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype I] {ω : ℝ}

/-- Compactness on the unit sphere turns strict pointwise decay into
a uniform contraction on any subspace disjoint from the fixed points. -/
theorem uniform_bound (P : E →ₗ[𝕜] E) (W : Submodule 𝕜 E)
    (rigid : ∀ x ∈ W, ‖x‖ ≤ ‖P x‖ → x = 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ W, ‖P x‖ ≤ q*‖x‖ := by
  letI : ProperSpace W := FiniteDimensional.proper 𝕜 W
  have hu (x : E) (hx : x ∈ W) (h : x ≠ 0) :
      ((↑‖x‖ : 𝕜)⁻¹ • (⟨x,hx⟩ : W)) ∈ sphere (0:W) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  by_cases hn : (sphere (0:W) 1).Nonempty
  · obtain ⟨v,hv,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn hn
      (P.continuous_of_finiteDimensional.comp continuous_subtype_val).norm.continuousOn
    have h1 : ‖v.val‖ = 1 := by simpa using hv
    refine ⟨‖P v‖, norm_nonneg _,lt_of_not_ge (fun bad => ?_),fun x hx => ?_⟩
    · have h0 := rigid v v.property (h1.le.trans bad)
      simp [h0] at h1
    by_cases h : x = 0
    · simp [h]
    have hz : ‖P ((↑‖x‖ : 𝕜)⁻¹ • x)‖ ≤ ‖P v‖ := hm (hu x hx h)
    rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_le_iff₀ (norm_pos_iff.mpr h), mul_comm] at hz
    exact hz
  refine ⟨0, le_rfl, zero_lt_one, fun x hx => ?_⟩
  by_cases h : x = 0
  · simp [h]
  exact (hn ⟨_,hu x hx h⟩).elim

namespace Family
variable (s : Family 𝕜 E I)

def fixed (ω : ℝ) := LinearMap.ker (1-s.P ω)

theorem fixed_iff (x : E) : x ∈ s.fixed ω ↔ s.P ω x = x := by
  change x - s.P ω x = 0 ↔ _
  rw [sub_eq_zero,eq_comm]

theorem preserves (hp : 0 < ω) (hu : ω < 2) {x : E} (hx : x ∈ (s.fixed ω)ᗮ) :
    s.P ω x ∈ (s.fixed ω)ᗮ := by
  letI := FiniteDimensional.complete 𝕜 E
  let T := (s.P ω).toContinuousLinearMap
  have ht : ‖T‖ ≤ 1 :=
    T.opNorm_le_bound zero_le_one (fun v => by rw [one_mul]; exact (s.bound hp hu v).1)
  have he : s.fixed ω = (LinearMap.range (1-s.P ω))ᗮ := fixed_orthogonal T ht
  have h : x - s.P ω x ∈ (s.fixed ω)ᗮ := by
    rw [he,Submodule.orthogonal_orthogonal]
    exact ⟨x,rfl⟩
  simpa using (s.fixed ω)ᗮ.sub_mem hx h

theorem uniform (hp : 0 < ω) (hu : ω < 2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ (s.fixed ω)ᗮ, ‖s.P ω x‖ ≤ q*‖x‖ := by
  apply uniform_bound
  intro x hx h
  have hf := (s.fixed_iff x).mpr ((s.lemma8 hp hu x).mpr ((s.bound hp hu x).2 h))
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal _ _ |>.mp hx x hf)

/-- Lemma 9. The sequence converges to the orthogonal projection, for any start. -/
theorem lemma9 (hp : 0 < ω) (hu : ω < 2) (x : E) :
    Tendsto (fun n => (s.P ω)^[n] x) atTop (𝓝 ((s.fixed ω).orthogonalProjection x : E)) := by
  let u := ((s.fixed ω).orthogonalProjection x : E)
  have hf : s.P ω u = u := (s.fixed_iff _).mp ((s.fixed ω).orthogonalProjection x).property
  obtain ⟨q,hq,hl,h⟩ := s.uniform hp hu
  have he (n : ℕ) : (s.P ω)^[n] x-u ∈ (s.fixed ω)ᗮ ∧
      ‖(s.P ω)^[n] x-u‖ ≤ q^n*‖x-u‖ := by
    induction n with
    | zero =>
      exact ⟨Submodule.sub_orthogonalProjection_mem_orthogonal x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',show ∀ z, s.P ω z-u = s.P ω (z-u) by
        intro z; rw [map_sub,hf], pow_succ',mul_assoc]
      exact ⟨s.preserves hp hu ih.1,(h _ ih.1).trans
        (mul_le_mul_of_nonneg_left ih.2 hq)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).mul_const ‖x-u‖ :
      Tendsto (fun n : ℕ => q^n*‖x-u‖) atTop (𝓝 0))
    (fun _ => norm_nonneg _) (fun n => (he n).2)

def restricted (hp : 0 < ω) (hu : ω < 2) : Module.End 𝕜 (s.fixed ω)ᗮ :=
  (s.P ω).restrict (fun _ h => s.preserves hp hu h)

/-- Theorem 11 on the orthogonal complement of the common nullspace. -/
theorem theorem11 (hp : 0 < ω) (hu : ω < 2) :
    spectralRadius 𝕜 (s.restricted hp hu) < 1 := by
  obtain ⟨q,hq,hl,h⟩ := s.uniform hp hu
  apply lt_of_le_of_lt _ (show ENNReal.ofReal q < 1 by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hl)
  unfold spectralRadius
  refine iSup_le fun c => iSup_le fun hc => ?_
  obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hc).exists_hasEigenvector
  have he : ‖s.restricted hp hu v‖ ≤ q*‖v‖ := h v v.property
  rw [Module.End.mem_eigenspace_iff.mp hv.1,norm_smul] at he
  have hz := le_of_mul_le_mul_right he (norm_pos_iff.mpr hv.2)
  simpa using ENNReal.ofReal_le_ofReal hz
end Family
end Papers.Kaczmarz.Hilbert
