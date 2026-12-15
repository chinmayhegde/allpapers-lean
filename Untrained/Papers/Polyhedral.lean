import Papers.Regions

open Finset
open scoped Classical
namespace Papers.Polyhedral
noncomputable section
variable {E F G D : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [Fintype D]

/-- Description by finitely many homogeneous weak linear inequalities. -/
def Cone (S : Set E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (L : I → E →ₗ[ℝ] ℝ), ∀ x, x ∈ S ↔ ∀ i, 0 ≤ L i x

theorem bounds {I : Type} [Fintype I] (a b : I → ℝ) :
    (∃ t : ℝ, ∀ i, 0 ≤ a i + t*b i) ↔
    (∀ i, b i = 0 → 0 ≤ a i) ∧
    (∀ i j, 0 < b i → b j < 0 → b j*a i ≤ b i*a j) := by
  constructor
  · rintro ⟨t,h⟩
    constructor
    · intro i e; simpa [e] using h i
    intro i j hi hj
    linarith only [mul_nonneg (h j) hi.le,mul_nonpos_of_nonneg_of_nonpos (h i) hj.le]
  rintro ⟨zero,pairs⟩
  let P := univ.filter fun i => 0 < b i
  let N := univ.filter fun i => b i < 0
  let v := fun i => -a i / b i
  have comp (i) (hi : i ∈ P) (j) (hj : j ∈ N) : v i ≤ v j := by
    have u := (mem_filter.mp hi).2
    have w := (mem_filter.mp hj).2
    unfold v
    rw [div_le_iff₀ u,div_mul_eq_mul_div,le_div_iff_of_neg w]
    linarith only [pairs i j u w]
  by_cases p : P.Nonempty
  · obtain ⟨i,hi,mx⟩ := exists_max_image P v p
    refine ⟨v i,fun j => ?_⟩
    rcases lt_trichotomy (b j) 0 with h|h|h
    · have e := (le_div_iff_of_neg h).mp (comp i hi j (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith only [e]
    · simpa [h] using zero j h
    have e := (div_le_iff₀ h).mp (mx j (mem_filter.mpr ⟨mem_univ _,h⟩))
    linarith only [e]
  have low (j) : b j ≤ 0 := le_of_not_gt fun e => p ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  by_cases n : N.Nonempty
  · obtain ⟨i,_,mn⟩ := exists_min_image N v n
    refine ⟨v i,fun j => ?_⟩
    rcases (low j).eq_or_lt with h|h
    · simpa [h] using zero j h
    have e := (le_div_iff_of_neg h).mp (mn j (mem_filter.mpr ⟨mem_univ _,h⟩))
    linarith only [e]
  refine ⟨0,fun j => ?_⟩
  have h := (low j).eq_or_lt.resolve_right fun e => n ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  simpa using zero j h

/-- Fourier–Motzkin elimination of one scalar. -/
theorem eliminate {S : Set E} (c : Cone S) (v : E) :
    Cone {x | ∃ t : ℝ, x + t • v ∈ S} := by
  obtain ⟨I,inst,L,h⟩ := c
  let Z := {i // L i v = 0}
  let P := {i // 0 < L i v}
  let N := {i // L i v < 0}
  let M : Z ⊕ (P × N) → E →ₗ[ℝ] ℝ := Sum.elim (fun i => L i.1)
    (fun p => (L p.1.1 v) • L p.2.1 - (L p.2.1 v) • L p.1.1)
  refine ⟨_,inferInstance,M,fun x => ?_⟩
  simp only [Set.mem_setOf_eq,h,map_add,map_smul,smul_eq_mul]
  rw [bounds (fun i => L i x) (fun i => L i v)]
  constructor
  · rintro ⟨z,b⟩ (i|⟨i,j⟩)
    · exact z i.val i.property
    · simpa [M,sub_nonneg] using b i.val j.val i.property j.property
  intro g
  refine ⟨fun i e => g (.inl ⟨i,e⟩),fun i j hi hj => ?_⟩
  simpa [M,sub_nonneg] using g (.inr (⟨i,hi⟩,⟨j,hj⟩))

theorem saturate {S : Set E} (c : Cone S) (T : Finset E) :
    Cone {x | ∃ z ∈ Submodule.span ℝ (T : Set E), x + z ∈ S} := by
  induction T using Finset.induction_on with
  | empty => simpa using c
  | @insert v t _ ih =>
    convert eliminate ih v using 1
    ext x
    simp only [Set.mem_setOf_eq,Finset.coe_insert,Submodule.mem_span_insert]
    constructor
    · rintro ⟨z,⟨a,w,hw,rfl⟩,e⟩
      exact ⟨a,w,hw,by rwa [add_assoc]⟩
    rintro ⟨a,w,hw,e⟩
    exact ⟨_,⟨a,w,hw,rfl⟩,by rwa [← add_assoc]⟩

theorem closed_image {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {S : Set E} (c : Cone S) (A : E →ₗ[ℝ] Y) : IsClosed (A '' S) := by
  obtain ⟨T,hT⟩ := (Submodule.fg_top (LinearMap.ker A)).mp Module.Finite.fg_top
  obtain ⟨I,inst,L,h⟩ := saturate c T
  rw [hT] at h
  obtain ⟨B,hB⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have sec (y : LinearMap.range A) : A (B y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hB y)
  have eq : A '' S = Subtype.val '' (⋂ i : I, {y : LinearMap.range A | 0 ≤ L i (B y)}) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let z := A.rangeRestrict x
      refine ⟨z,Set.mem_iInter.mpr ((h (B z)).mp ?_),rfl⟩
      exact ⟨x-B z,by rw [LinearMap.mem_ker,map_sub,sec]; exact sub_self _,by simpa using hx⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,mem⟩ := (h (B z)).mpr (Set.mem_iInter.mp hz)
    exact ⟨_,mem,by rw [map_add,sec,LinearMap.mem_ker.mp hx,add_zero]⟩
  rw [eq]
  exact (LinearMap.range A).closed_of_finiteDimensional.isClosedMap_subtype_val _
    (isClosed_iInter fun i => isClosed_le continuous_const
      ((L i).comp B).continuous_of_finiteDimensional)

def PL (f : E → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Set E) (A : I → E →ₗ[ℝ] F),
    (∀ i, Cone (S i)) ∧ (∀ x, ∃ i, x ∈ S i) ∧ ∀ i x, x ∈ S i → f x = A i x

theorem linear (A : E →ₗ[ℝ] F) : PL A := by
  refine ⟨Unit,inferInstance,fun _ => Set.univ,fun _ => A,?_,
    fun _ => ⟨(),Set.mem_univ _⟩,fun _ _ _ => rfl⟩
  exact fun _ => ⟨Empty,inferInstance,fun _ => 0,by simp⟩

theorem PL.comp {f : E → F} {g : F → G} (b : PL g) (a : PL f) :
    PL (fun x => g (f x)) := by
  obtain ⟨I,ii,S,A,hS,cover,eq⟩ := a
  obtain ⟨J,jj,T,B,hT,covered,eq'⟩ := b
  refine ⟨I × J,inferInstance,fun p => S p.1 ∩ (A p.1 ⁻¹' T p.2),
    fun p => (B p.2).comp (A p.1),?_,?_,?_⟩
  · rintro ⟨i,j⟩
    obtain ⟨K,kk,U,hU⟩ := hS i
    obtain ⟨L,ll,V,hV⟩ := hT j
    refine ⟨K ⊕ L,inferInstance,Sum.elim U (fun l => (V l).comp (A i)),fun x => ?_⟩
    simp [hU,hV,Sum.forall]
  · intro x
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨j,hj⟩ := covered (A i x)
    exact ⟨(i,j),hi,hj⟩
  rintro ⟨i,j⟩ x ⟨hi,hj⟩
  exact (congrArg g (eq i x hi)).trans (eq' j _ hj)

theorem activation : PL (Regions.relu (D := D)) := by
  let L (p : D → Bool) (i : D) : (D → ℝ) →ₗ[ℝ] ℝ :=
    if p i then LinearMap.proj i else -(LinearMap.proj i)
  let A (p : D → Bool) : (D → ℝ) →ₗ[ℝ] (D → ℝ) :=
    LinearMap.pi (fun i => if p i then LinearMap.proj i else 0)
  refine ⟨D → Bool,inferInstance,fun p => {x | ∀ i, 0 ≤ L p i x},A,
    fun p => ⟨D,inferInstance,L p,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro x
    refine ⟨fun i => decide (0 ≤ x i),fun i => ?_⟩
    by_cases h : 0 ≤ x i
    · simp [L,h]
    simp [L,h,le_of_not_ge h]
  intro p x h
  funext i
  have z := h i
  cases b : p i <;> simp [Regions.relu,A,L,b] at z ⊢ <;> simp [z]

theorem PL.closed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {f : E → Y} (a : PL f) : IsClosed (Set.range f) := by
  obtain ⟨I,ii,S,A,hS,cover,eq⟩ := a
  have h : Set.range f = ⋃ i, A i '' S i := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,hi⟩ := cover x
      exact Set.mem_iUnion.mpr ⟨i,x,hi,(eq i x hi).symm⟩
    intro u
    obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp u
    exact ⟨x,eq i x hx⟩
  rw [h]
  exact isClosed_iUnion_of_finite (fun i => closed_image (hS i) (A i))

theorem PL.zero {f : E → F} (a : PL f) : (0:F) ∈ Set.range f := by
  obtain ⟨_,_,_,A,_,cover,eq⟩ := a
  obtain ⟨i,hi⟩ := cover 0
  exact ⟨0,(eq i 0 hi).trans (map_zero _)⟩

theorem network (A : E →ₗ[ℝ] (D → ℝ)) (W : ℕ → (D → ℝ) →ₗ[ℝ] (D → ℝ))
    (G : ℕ → E → D → ℝ) (start : G 0 = A)
    (step : ∀ i x, G (i+1) x = Regions.relu (W i (G i x))) (d : ℕ)
    (U : (D → ℝ) →ₗ[ℝ] F) : PL (fun x => U (G d x)) := by
  apply (linear U).comp
  induction d with
  | zero => rw [start]; exact linear _
  | succ d h => rw [funext (step d)]; exact activation.comp ((linear _).comp h)
end
end Papers.Polyhedral
