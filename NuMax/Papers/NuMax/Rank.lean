import Papers.NuMax.Directions

/-! The trace program on the normalized pairwise secants of a finite data set. -/
noncomputable section
open Module
namespace Papers.NuMax
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unitDiff (x y : E) : E := ‖x-y‖⁻¹ • (x-y)

def secantSet (X : Finset E) : Finset E := by
  classical
  exact ((X ×ˢ X).filter (fun p => p.1 ≠ p.2)).image fun p => unitDiff p.1 p.2

theorem mem_secantSet {X : Finset E} {v : E} :
    v ∈ secantSet X ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ unitDiff x y = v := by
  classical
  simp only [secantSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨x,y,⟨⟨hx,hy⟩,hne⟩,rfl⟩; exact ⟨x,hx,y,hy,hne,rfl⟩
  · rintro ⟨x,hx,y,hy,hne,rfl⟩; exact ⟨x,y,⟨⟨hx,hy⟩,hne⟩,rfl⟩

/-- Allow a sign convention and elimination of duplicate directions. -/
def FullSecants (X S : Finset E) : Prop :=
  S ⊆ secantSet X ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → unitDiff x y ∈ S ∨ unitDiff y x ∈ S

theorem full_secantSet (X : Finset E) : FullSecants X (secantSet X) :=
  ⟨Finset.Subset.refl _, fun x hx y hy h =>
    Or.inl (mem_secantSet.mpr ⟨x,hx,y,hy,h,rfl⟩)⟩

theorem FullSecants.unit {X S : Finset E} (hs : FullSecants X S) (v : E) (hv : v ∈ S) :
    ‖v‖ = 1 := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := mem_secantSet.mp (hs.1 hv)
  exact norm_smul_inv_norm (sub_ne_zero.mpr hne)

theorem FullSecants.space {X S : Finset E} (hs : FullSecants X S) (v : E) (hv : v ∈ S) :
    v ∈ differences X := by
  obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_secantSet.mp (hs.1 hv)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)

theorem FullSecants.cover {X S : Finset E} (hs : FullSecants X S)
    (x : E) (hx : x ∈ X) (y : E) (hy : y ∈ X) (hne : x ≠ y) :
    ∃ v ∈ S, ∃ t : ℝ, t ≠ 0 ∧ x-y = t • v := by
  rcases hs.2 _ hx _ hy hne with h | h
  · have hn := (norm_sub_pos_iff.mpr hne).ne'
    exact ⟨_,h,_,hn,(smul_inv_smul₀ hn _).symm⟩
  · have hn := (norm_sub_pos_iff.mpr hne.symm).ne'
    refine ⟨_,h,_,neg_ne_zero.mpr hn,?_⟩
    rw [unitDiff, neg_smul, smul_inv_smul₀ hn, neg_sub]

theorem root_bound {r m : ℕ} (h : (r+1).choose 2 ≤ m) :
    (r : ℝ) ≤ (Real.sqrt (8*m+1)-1)/2 := by
  have hh : (r+1)*r ≤ m*2 := by
    simpa only [Nat.choose_one_right] using
      (Nat.succ_mul_choose_eq r 1).le.trans (Nat.mul_le_mul_right 2 h)
  have hr : ((r:ℝ)+1)*r ≤ (m:ℝ)*2 := by exact_mod_cast hh
  have ht : (2*(r:ℝ)+1)^2 ≤ 8*m+1 := by nlinarith
  linarith [Real.le_sqrt_of_sq_le ht]

variable [FiniteDimensional ℝ E]

/-- This proves the stronger triangular-number inequality for *every* minimizer.
No extremality or general-position hypothesis on the data is needed. -/
theorem optimal_rank_triangle {X S : Finset E} {δ : ℝ} {P : E →L[ℝ] E}
    (hs : FullSecants X S) (hp : Optimum S δ P) :
    (finrank ℝ (LinearMap.range P.toLinearMap) + 1).choose 2 ≤ S.card :=
  (Nat.choose_le_choose 2 (Nat.add_le_add_right (hp.rank_le _ hs.space) 1)).trans
    (direction_count X S hs.cover)

/-- Proposition 1, with attainment, for the SDP in (4). -/
theorem proposition1 {X S : Finset E} {δ : ℝ} (hs : FullSecants X S) (hd : 0 ≤ δ) :
    (∃ P, Optimum S δ P) ∧ ∀ P, Optimum S δ P →
      finrank ℝ (LinearMap.range P.toLinearMap) ≤ ⌈(Real.sqrt (8*S.card+1)-1)/2⌉₊ := by
  refine ⟨optimum_exists hs.unit hd, fun P hp => ?_⟩
  exact Nat.cast_le (α := ℝ) |>.mp
    ((root_bound (optimal_rank_triangle hs hp)).trans (Nat.le_ceil _))
end Papers.NuMax
