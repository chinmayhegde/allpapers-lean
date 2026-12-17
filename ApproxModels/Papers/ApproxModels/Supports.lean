import Papers.ApproxModels.Main

open scoped InnerProductSpace
open Real Papers.Graph
namespace Papers.ApproxModels
noncomputable section
variable {ι F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M N L : Family ι} {H T : Vec ι → Finset ι} {A : Vec ι →ₗ[ℝ] F}
  {x old : Vec ι} {c d δ : ℝ}

def down (M : Family ι) : Family ι := fun s => ∃ t, M t ∧ s ⊆ t

def joins (M N : Family ι) : Family ι := fun s => ∃ t u, M t ∧ N u ∧ s = t ∪ u

def supp (x : Vec ι) := Finset.univ.filter fun i => x i ≠ 0

def allowed (M : Family ι) (x : Vec ι) := down M (supp x)

def selector (M L : Family ι) (c : ℝ) (H : Vec ι → Finset ι) :=
  ∀ x, down L (H x) ∧ ∀ s, M s → c*‖mask s x‖ ≤ ‖mask (H x) x‖

def truncator (M N : Family ι) (d : ℝ) (T : Vec ι → Finset ι) :=
  ∀ x, down N (T x) ∧ ∀ s, M s → ‖x-mask (T x) x‖ ≤ d*‖x-mask s x‖

def isometry (A : Vec ι →ₗ[ℝ] F) (M : Family ι) (δ : ℝ) :=
  ∀ s, M s → RIP A (coord s) δ

def proxy (A : Vec ι →ₗ[ℝ] F) (y : F) (z : Vec ι) := LinearMap.adjoint A (y-A z)

def ihtRun (A : Vec ι →ₗ[ℝ] F) (y : F) (H T : Vec ι → Finset ι) : ℕ → Vec ι
  | 0 => 0
  | i+1 =>
    let z := ihtRun A y H T i
    let b := proxy A y z
    let a := z+mask (H b) b
    mask (T a) a

omit [DecidableEq ι] in
theorem support_iff {s : Finset ι} : supp x ⊆ s ↔ x ∈ coord s := by
  constructor
  · intro h i hi
    by_contra hn
    exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  · intro h i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (h i hn)

theorem project (s : Finset ι) (x : Vec ι) :
    ((coord s).orthogonalProjection x : Vec ι) = mask s x := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero (restrict_mem s x)
  intro w hw
  rw [inner_sub_left,pairing s x w hw,sub_self]

theorem tail_bound (ht : truncator M N d T) (hd : 0 ≤ d) (hx : allowed M x) (z : Vec ι) :
    ‖mask (T z) z-z‖ ≤ d*‖x-z‖ := by
  obtain ⟨s,hs,hx⟩ := hx
  rw [norm_sub_rev,norm_sub_rev x]
  refine ((ht z).2 s hs).trans (mul_le_mul_of_nonneg_left ?_ hd)
  rw [← project,Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩
    (⟨x,support_iff.mp hx⟩ : coord s)

theorem feasible (ht : truncator M N d T) (A : Vec ι →ₗ[ℝ] F) (y : F)
    (H : Vec ι → Finset ι) (i : ℕ) : allowed N (ihtRun A y H T i) := by
  cases i with
  | zero =>
    obtain ⟨s,hs,_⟩ := (ht 0).1
    exact ⟨s,hs,support_iff.mpr ((coord s).zero_mem)⟩
  | succ i =>
    let z := ihtRun A y H T i
    let b := proxy A y z
    let a := z+mask (H b) b
    obtain ⟨s,hs,sub⟩ := (ht a).1
    exact ⟨s,hs,(support_iff.mpr (restrict_mem (T a) a)).trans sub⟩

omit [FiniteDimensional ℝ F] in
theorem local_rip (rip : isometry A (joins (joins M N) L) δ)
    (hx : allowed M x) (ho : allowed N old) {g : Finset ι} (hg : down L g) :
    RIP A (coord (supp (x-old) ∪ g)) δ := by
  obtain ⟨s,hs,sx⟩ := hx
  obtain ⟨t,ht,to'⟩ := ho
  obtain ⟨u,hu,gu⟩ := hg
  have st : supp (x-old) ⊆ s ∪ t := support_iff.mpr ((coord (s ∪ t)).sub_mem
    (inc Finset.subset_union_left (support_iff.mp sx))
    (inc Finset.subset_union_right (support_iff.mp to')))
  exact fun v hv => rip _ ⟨_,u,⟨s,t,hs,ht,rfl⟩,hu,rfl⟩ v (inc (Finset.union_subset_union st gu) hv)

theorem lemma9 (rip : isometry A (joins (joins M N) L) δ) (hx : allowed M x)
    (hh : selector (joins N M) L c H) (ht : truncator M N d T) (e : F) (i : ℕ) :
    let z := ihtRun A (A x+e) H T i
    let b := proxy A (A x+e) z
    RIP A (coord (supp (x-z) ∪ supp (mask (H b) b))) δ := by
  intro z b
  obtain ⟨u,hu,sub⟩ := (hh b).1
  exact local_rip rip hx (feasible ht _ _ _ _) ⟨u,hu,(support_iff.mpr (restrict_mem _ _)).trans sub⟩

omit [FiniteDimensional ℝ F] in
theorem joint (rip : isometry A (joins (joins M N) L) δ)
    (hx : allowed M x) (ho : allowed N old) (hh : selector (joins N M) L c H)
    (b : Vec ι) :
    ∃ U : Submodule ℝ (Vec ι), x-old ∈ U ∧ coord (supp old) ≤ U ∧ RIP A (U ⊔ coord (H b)) δ ∧
      c*‖(U.orthogonalProjection b : Vec ι)‖ ≤ ‖mask (H b) b‖ := by
  obtain ⟨s,hs,sx⟩ := hx
  obtain ⟨t,ht,to'⟩ := ho
  obtain ⟨u,hu,gu⟩ := (hh b).1
  refine ⟨coord (s ∪ t),(coord _).sub_mem (inc Finset.subset_union_left (support_iff.mp sx))
    (inc Finset.subset_union_right (support_iff.mp to')),inc (to'.trans Finset.subset_union_right),?_,?_⟩
  · have sub : coord (s ∪ t) ⊔ coord (H b) ≤ coord (s ∪ t ∪ u) :=
      sup_le (inc Finset.subset_union_left) (inc (gu.trans Finset.subset_union_right))
    exact fun v hv => rip _ ⟨_,u,⟨s,t,hs,ht,rfl⟩,hu,rfl⟩ v (sub hv)
  rw [project]
  exact (hh b).2 _ ⟨t,s,ht,hs,Finset.union_comm _ _⟩

end
end Papers.ApproxModels
