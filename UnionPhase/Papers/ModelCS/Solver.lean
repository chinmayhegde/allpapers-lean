import Papers.ModelCS.Deterministic
import Mathlib.Analysis.InnerProductSpace.Adjoint
open scoped InnerProductSpace
namespace Papers.ModelCS
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Project the data to the image and choose a preimage in the search space.
No rank hypothesis or uniqueness assumption is required. -/
theorem leastSquares (A : E →ₗ[ℝ] F) (T : Submodule ℝ E) (y : F) :
    ∃ z ∈ T, ∀ v ∈ T, ⟪y-A z,A v⟫_ℝ = 0 := by
  let L := T.map A
  let b := L.orthogonalProjection y
  obtain ⟨z,hz,eq⟩ := Submodule.mem_map.mp b.property
  refine ⟨z,hz,fun v hv => ?_⟩
  rw [eq]
  exact L.orthogonalProjection_inner_eq_zero y _ (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)

theorem best {I : Type} (S : I → Submodule ℝ E) (P : Finset I) (h : P.Nonempty)
    (x : E) : ∃ i ∈ P, ∃ b ∈ S i, ∀ j ∈ P, ∀ v ∈ S j, ‖b-x‖ ≤ ‖v-x‖ := by
  let f (i : I) := (S i).orthogonalProjection x
  obtain ⟨i,hi,opt⟩ := P.exists_min_image (fun i => ‖x-(f i : E)‖) h
  refine ⟨i,hi,_,(f i).property,fun j hj v hv => ?_⟩
  rw [norm_sub_rev,norm_sub_rev v]
  apply le_trans (opt j hj)
  dsimp only [f]
  rw [Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ (⟨v,hv⟩ : S j)

variable {M : Finset (Submodule ℝ E)}

theorem next_exists (A : E →ₗ[ℝ] F) (hm : M.Nonempty) (y : F)
    {old : E} (ho : Model (M : Set _) old) :
    ∃ a, Step A (M : Set _) y old a ∧ Model (M : Set _) a := by
  obtain ⟨O,hO,hv⟩ := ho
  let p := LinearMap.adjoint A (y-A old)
  obtain ⟨⟨Y,Z⟩,mem,h,hh,opt⟩ := best (fun i => i.1 ⊔ i.2) (M ×ˢ M) (hm.product hm) p
  obtain ⟨hY,hZ⟩ := Finset.mem_product.mp mem
  obtain ⟨b,hb,norm⟩ := leastSquares A (O ⊔ (Y ⊔ Z)) y
  obtain ⟨U,hU,z,hz,pr⟩ := best id M hm b
  have zM : Model (M : Set _) z := ⟨U,hU,hz⟩
  refine ⟨z,⟨O,hO,hv,Y,hY,Z,hZ,p,h,b,fun v => LinearMap.adjoint_inner_left A v _,
    hh,?_,hb,norm,zM,?_⟩,zM⟩
  · intro U hu V hv
    exact opt (U,V) (Finset.mem_product.mpr ⟨hu,hv⟩)
  rintro v ⟨T,ht,vt⟩
  exact pr T ht v vt

def iterates (A : E →ₗ[ℝ] F) (hm : M.Nonempty) (y : F) :
    ℕ → {x : E // Model (M : Set _) x}
  | 0 => ⟨0,hm.choose,hm.choose_spec,Submodule.zero_mem _⟩
  | n+1 =>
    let old := iterates A hm y n
    let e := next_exists A hm y old.property
    ⟨e.choose,e.choose_spec.2⟩

theorem step_spec (A : E →ₗ[ℝ] F) (hm : M.Nonempty) (y : F) (i : ℕ) :
    Step A (M : Set _) y (iterates A hm y i).val (iterates A hm y (i+1)).val := by
  simp only [iterates]
  exact (next_exists A hm y (iterates A hm y i).property).choose_spec.1

theorem cosamp (A : E →ₗ[ℝ] F) (hm : M.Nonempty) (rip : FourRIP A (M : Set _))
    {x : E} (hx : Model (M : Set _) x) (e : F) (i : ℕ) :
    ‖x-(iterates A hm (A x+e) i).val‖ ≤ (1/2:ℝ)^i*‖x‖ + 15*‖e‖ :=
  theorem4 rip hx (fun n => (iterates A hm (A x+e) n).val) (by simp only [iterates])
    (step_spec A hm _) i

end
end Papers.ModelCS
