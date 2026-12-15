import Papers.Kaczmarz.Network
import Mathlib.Topology.MetricSpace.Contracting

open Filter
open scoped InnerProductSpace Topology NNReal
noncomputable section
namespace Papers.Kaczmarz
open Hilbert
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {ω : ℝ}

namespace Hilbert.Family
variable [Fintype ι] (s : Family 𝕜 E ι)

/-- Allow inconsistent affine terms, provided the translation lies in the row space. -/
theorem corollary12 (hp : 0 < ω) (hu : ω < 2) (b : E) (hb : b ∈ (s.fixed ω)ᗮ) :
    ∃ u ∈ (s.fixed ω)ᗮ, s.P ω u + b = u ∧
      (∀ z ∈ (s.fixed ω)ᗮ, s.P ω z + b = z → z = u) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ (s.fixed ω)ᗮ,
        (∀ n : ℕ, ‖(fun y => s.P ω y + b)^[n] x-u‖ ≤ q^n*‖x-u‖) ∧
        Tendsto (fun n => (fun y => s.P ω y+b)^[n] x) atTop (𝓝 u) := by
  let W := (s.fixed ω)ᗮ
  letI := FiniteDimensional.complete 𝕜 W
  obtain ⟨q,hq,hl,h⟩ := s.uniform hp hu
  let F : W → W := fun x => ⟨s.P ω x+b,W.add_mem (s.preserves hp hu x.property) hb⟩
  have hf : ContractingWith (⟨q,hq⟩ : ℝ≥0) F := by
    refine ⟨show q < 1 from hl,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (s.P ω x+b) (s.P ω y+b) ≤ q*dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← map_sub]
    exact h _ (W.sub_mem x.property y.property)
  let u := ContractingWith.fixedPoint F hf
  refine ⟨u,u.property,congrArg Subtype.val hf.fixedPoint_isFixedPt,
    fun z hz e => congrArg Subtype.val (hf.fixedPoint_unique (x:=⟨z,hz⟩) (Subtype.ext e)),
    q,hq,hl,fun x hx => ?_⟩
  have eq (n : ℕ) : (F^[n] ⟨x,hx⟩).val = (fun y => s.P ω y+b)^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (fun y => s.P ω y+b) ih
  simp_rw [← eq]
  refine ⟨fun n => ?_,(continuous_subtype_val.tendsto _).comp
    (hf.tendsto_iterate_fixedPoint ⟨x,hx⟩)⟩
  have he : (F^[n] u) = u := hf.fixedPoint_isFixedPt.iterate n
  have hb' := (hf.2.iterate n).dist_le_mul (⟨x,hx⟩ : W) u
  rw [he,dist_eq_norm,dist_eq_norm,NNReal.coe_pow] at hb'
  exact hb'
end Hilbert.Family

namespace Tree
variable (T : Tree ι) (K : ι → Submodule 𝕜 E) (hw : ∀ l, 0 < T.weight l)
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

include hw in
theorem theorem4 (hp : 0 < ω) (hu : ω < 2) (u : E) :
    ∃ z : E, T.Sol K u z ∧ (∀ y, T.Sol K u y → ‖z‖ ≤ ‖y‖) ∧
    ∀ x ∈ ((T.family K hw).fixed ω)ᗮ,
      Tendsto (fun n => (run (move K ω u) 0 T)^[n] x) atTop (𝓝 z) := by
  let s := T.family K hw
  let W := s.fixed ω
  let w := (W.orthogonalProjection u : E)
  let z := u-w
  have hs (y : E) : T.Sol K u y ↔ y-u ∈ W := by
    rw [T.sol_iff K hw]
    exact ((s.fixed_iff (ω := ω) (y-u)).trans (s.lemma8 hp hu _)).symm
  have hz : z-u ∈ W := by
    unfold z
    rw [sub_right_comm,sub_self,zero_sub]
    exact W.neg_mem (W.orthogonalProjection u).property
  have hz' : z ∈ Wᗮ := Submodule.sub_orthogonalProjection_mem_orthogonal u
  refine ⟨z,(hs z).mpr hz,fun y hy => ?_,fun x hx => ?_⟩
  · have h : y-z ∈ W := by
      simpa using W.sub_mem ((hs y).mp hy) hz
    have horth := (Submodule.mem_orthogonal W z).mp hz' _ h
    have eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [sub_add_cancel] at eq
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖y-z‖]) (norm_nonneg _)
  have ha (n : ℕ) : (run (move K ω u) 0 T)^[n] x - u = (s.P ω)^[n] (x-u) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',T.run_eq K hw,
        ih]
  have hzero : W.orthogonalProjection x = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_orthogonalProjection]; exact hx
  have ht := (s.lemma9 hp hu (x-u)).add_const u
  have he : (W.orthogonalProjection (x-u) : E)+u = z := by
    rw [map_sub,hzero,zero_sub,Submodule.coe_neg]
    exact neg_add_eq_sub _ _
  change Tendsto (fun n => (s.P ω)^[n] (x-u)+u) atTop
    (𝓝 ((W.orthogonalProjection (x-u) : E)+u)) at ht
  rw [he] at ht
  simpa only [← ha,sub_add_cancel] using ht
end Tree
end Papers.Kaczmarz
