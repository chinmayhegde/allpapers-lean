import Papers.Core
import Mathlib.Analysis.InnerProductSpace.Adjoint
open scoped InnerProductSpace
namespace Papers.Restricted
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {δ : ℝ} {A : E →ₗ[ℝ] F} {S : Submodule ℝ E}

def onSpace (A : E →ₗ[ℝ] F) (S : Submodule ℝ E) := A.comp S.subtype
def gram (A : E →ₗ[ℝ] F) (S : Submodule ℝ E) :=
  (LinearMap.adjoint (onSpace A S)).comp (onSpace A S)

theorem adjoint (h : RIP A S δ) (hd : 0 ≤ δ) (y : F) :
    ‖LinearMap.adjoint (onSpace A S) y‖ ≤ Real.sqrt (1+δ)*‖y‖ := by
  let x := LinearMap.adjoint (onSpace A S) y
  apply cancel_sq (norm_nonneg _) (by positivity)
  have b := h.noise x.property y (Real.sqrt_nonneg (1+δ)) (Real.sq_sqrt (by positivity)).ge
  rw [← real_inner_self_eq_norm_sq,LinearMap.adjoint_inner_left]
  exact b

theorem defect (h : RIP A S δ) (hd : 0 ≤ δ) (x : S) :
    ‖x-gram A S x‖ ≤ δ*‖x‖ := by
  let v := x-gram A S x
  apply cancel_sq (norm_nonneg _) (by positivity)
  change ‖x-gram A S x‖^2 ≤ _ * ‖v‖
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,gram,LinearMap.comp_apply,LinearMap.adjoint_inner_left]
  exact h.cross x.property v.property

theorem sandwich (h : RIP A S δ) (hd : 0 ≤ δ) (x : S) :
    (1-δ)*‖x‖ ≤ ‖gram A S x‖ ∧ ‖gram A S x‖ ≤ (1+δ)*‖x‖ := by
  have a := norm_sub_norm_le (gram A S x) x
  rw [norm_sub_rev] at a
  constructor <;> linarith only [a,norm_sub_norm_le x (gram A S x),defect h hd x]

theorem inverse (h : RIP A S δ) (hd : 0 ≤ δ) (hl : δ < 1) (u : S) :
    ∃! x : S, gram A S x = u ∧ ‖u‖/(1+δ) ≤ ‖x‖ ∧ ‖x‖ ≤ ‖u‖/(1-δ) := by
  have mono : Function.Injective (gram A S) := by
    intro x y eq
    have a := (sandwich h hd (x-y)).1
    rw [map_sub,eq,sub_self,norm_zero] at a
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right a (sub_pos.mpr hl)))
  obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective.mp mono) u
  refine ⟨x,⟨rfl,?_,?_⟩,fun y hy => mono hy.1⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact (sandwich h hd x).2
  rw [le_div_iff₀ (by linarith),mul_comm]
  exact (sandwich h hd x).1

/-- Solve the restricted normal equations and bound the left inverse. -/
theorem pseudo (h : RIP A S δ) (hd : 0 ≤ δ) (hl : δ < 1) (y : F) :
    ∃ x : S, gram A S x = LinearMap.adjoint (onSpace A S) y ∧
      ‖x‖ ≤ ‖y‖/Real.sqrt (1-δ) := by
  obtain ⟨x,⟨eq,_⟩,_⟩ := inverse h hd hl (LinearMap.adjoint (onSpace A S) y)
  refine ⟨x,eq,?_⟩
  have b : ‖A x‖ ≤ ‖y‖ := by
    apply cancel_sq (norm_nonneg _) (norm_nonneg _)
    have e := congrArg (fun z : S => ⟪z,x⟫_ℝ) eq
    simp only [gram,LinearMap.comp_apply,LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq] at e
    exact e.le.trans (real_inner_le_norm _ _)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hl)),mul_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hl.le)]
  exact (h _ x.property).1.trans (pow_le_pow_left₀ (norm_nonneg _) b 2)

theorem leakage {T : Submodule ℝ E} (h : RIP A (T ⊔ S) δ) (hd : 0 ≤ δ)
    {x : E} (hx : x ∈ T) :
    let r := x - (S.orthogonalProjection x : E)
    ‖LinearMap.adjoint (onSpace A S) (A r)‖ ≤ δ*‖r‖ := by
  let r := x - (S.orthogonalProjection x : E)
  let v := LinearMap.adjoint (onSpace A S) (A r)
  have hr : r ∈ T ⊔ S := Submodule.sub_mem_sup hx (S.orthogonalProjection x).property
  have hv : -v.val ∈ T ⊔ S := Submodule.mem_sup_right (S.neg_mem v.property)
  have a := h.cross hr hv
  have b : ⟪r,v.val⟫_ℝ = 0 := S.orthogonalProjection_inner_eq_zero x v.val v.property
  rw [map_neg,inner_neg_right,inner_neg_right,norm_neg,b,neg_zero,zero_sub,neg_neg] at a
  apply cancel_sq (norm_nonneg _) (by positivity)
  rw [← real_inner_self_eq_norm_sq,LinearMap.adjoint_inner_left]
  exact a

omit [FiniteDimensional ℝ F] in
theorem merger {x old : E} (ho : old ∈ S) (T : Submodule ℝ E) :
    ‖x-((T ⊔ S : Submodule ℝ E).orthogonalProjection x : E)‖ ≤
      ‖x-old-(T.orthogonalProjection (x-old) : E)‖ := by
  let U := T ⊔ S
  let z := (T.orthogonalProjection (x-old) : E) + old
  have hz : z ∈ U := Submodule.add_mem_sup (T.orthogonalProjection (x-old)).property ho
  rw [show x-old-(T.orthogonalProjection (x-old) : E) = x-z by unfold z; abel]
  rw [Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ (⟨z,hz⟩ : U)
end
end Papers.Restricted
