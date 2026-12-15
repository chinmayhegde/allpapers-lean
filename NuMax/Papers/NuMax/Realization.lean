import Papers.NuMax.Rank
import Papers.NuMax.Gram
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Turning the optimizer back into a map with exactly rank(P) output coordinates. -/
noncomputable section
open scoped InnerProductSpace
open Module
namespace Papers.NuMax
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem PSD.spectral {P : E →L[ℝ] E} (hp : PSD P) :
    ∃ R : E →ₗ[ℝ] E, (LinearMap.adjoint R).comp R = P.toLinearMap := by
  have hs : P.toLinearMap.IsSymmetric := fun x y => (hp.1 x y).symm
  let b := hs.eigenvectorBasis rfl
  let d := hs.eigenvalues rfl
  have he (i) : P.toLinearMap (b i) = d i • b i := hs.apply_eigenvectorBasis rfl i
  have hn (i) : 0 ≤ d i := by
    have h : 0 ≤ ⟪b i, P.toLinearMap (b i)⟫_ℝ := hp.2 _
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h
    simpa using h
  let R := b.toBasis.constr ℝ (fun i => Real.sqrt (d i) • b i)
  have hr (i) : R (b i) = Real.sqrt (d i) • b i := b.toBasis.constr_basis ℝ _ i
  refine ⟨R, b.toBasis.ext fun i => ?_⟩
  apply b.repr.injective
  ext j
  change b.repr ((LinearMap.adjoint R) (R (b i))) j = b.repr (P.toLinearMap (b i)) j
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      LinearMap.adjoint_inner_right, hr, hr, he, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right]
  by_cases h : j = i
  · rw [h, ← mul_assoc, Real.mul_self_sqrt (hn i)]
  · simp [b.orthonormal.2 h]

/-- Equation (5), using an orthonormal basis of the range to drop zero coordinates. -/
theorem PSD.realize {P : E →L[ℝ] E} (hp : PSD P) :
    ∃ A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (LinearMap.range P.toLinearMap))),
      ∀ x y, ⟪x, P y⟫_ℝ = ⟪A x, A y⟫_ℝ := by
  obtain ⟨R, hR⟩ := hp.spectral
  have hdim : finrank ℝ (LinearMap.range R) = finrank ℝ (LinearMap.range P.toLinearMap) := by
    rw [← hR, rank]
  let b := (stdOrthonormalBasis ℝ (LinearMap.range R)).reindex (finCongr hdim)
  refine ⟨b.repr.toLinearEquiv.toLinearMap.comp R.rangeRestrict, fun x y => ?_⟩
  change ⟪x, P.toLinearMap y⟫_ℝ = ⟪b.repr (R.rangeRestrict x), b.repr (R.rangeRestrict y)⟫_ℝ
  rw [b.repr.inner_map_map, ← hR, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

omit [FiniteDimensional ℝ E] in
theorem Feasible.pairs {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X S : Finset E} {δ : ℝ} {P : E →L[ℝ] E} (hf : Feasible S δ P) (hs : FullSecants X S)
    {A : E →ₗ[ℝ] F} (hg : ∀ x y, ⟪x, P y⟫_ℝ = ⟪A x, A y⟫_ℝ)
    (x : E) (hx : x ∈ X) (y : E) (hy : y ∈ X) :
    (1-δ)*‖x-y‖^2 ≤ ‖A x-A y‖^2 ∧ ‖A x-A y‖^2 ≤ (1+δ)*‖x-y‖^2 := by
  by_cases h : x = y
  · simp [h]
  rcases hs.2 _ hx _ hy h with hv | hv
  · exact (secant A P.toLinearMap (fun v => hg v v) h δ).mp (hf.2 _ hv)
  · rw [norm_sub_rev x, norm_sub_rev (A x)]
    exact (secant A P.toLinearMap (fun v => hg v v) (Ne.symm h) δ).mp (hf.2 _ hv)

/-- The optimizer, embedding, dimension bound and simultaneous distortion
guarantee are obtained from just the data and the nonnegative tolerance. -/
theorem numax (X : Finset E) {δ : ℝ} (hd : 0 ≤ δ) :
    ∃ P, Optimum (secantSet X) δ P ∧
      ∃ m : ℕ, m = finrank ℝ (LinearMap.range P.toLinearMap) ∧
      (m+1).choose 2 ≤ (secantSet X).card ∧
      ∃ A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m), ∀ x ∈ X, ∀ y ∈ X,
        (1-δ)*‖x-y‖^2 ≤ ‖A x-A y‖^2 ∧ ‖A x-A y‖^2 ≤ (1+δ)*‖x-y‖^2 := by
  have hs := full_secantSet X
  obtain ⟨P, hp⟩ := optimum_exists hs.unit hd
  obtain ⟨A, ha⟩ := hp.1.1.realize
  exact ⟨P,hp,_,rfl,optimal_rank_triangle hs hp,A,hp.1.pairs hs ha⟩
end Papers.NuMax
