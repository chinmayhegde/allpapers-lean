import Papers.NuMax.Optimization

/-! Each edge of an affinely independent simplex has its own direction.
This counts *distinct* secants, even if only one sign is kept. -/
noncomputable section
open Module
namespace Papers.NuMax
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the span of independent vectors, give a linear functional prescribed values.
Orthogonal projection extends this functional to the full ambient space. -/
theorem coordinates {ι : Type*} {b : ι → E} (hb : LinearIndependent ℝ b) (a : ι → ℝ) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ i, L (b i) = a i := by
  let K := Submodule.span ℝ (Set.range b)
  let f : (ι →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lsum ℝ (fun i => a i • LinearMap.id)
  refine ⟨f.comp (hb.repr.comp K.orthogonalProjection.toLinearMap), fun i => ?_⟩
  change f (hb.repr (K.orthogonalProjection (b i))) = _
  have h : (K.orthogonalProjection (b i) : E) = b i :=
    Submodule.orthogonalProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_range_self i))
  rw [hb.repr_eq_single i _ h]
  simp [f]

/-- Affine coordinate differences identify the two endpoints, including the base point. -/
theorem count_edges {ι : Type*} [Fintype ι] (x : Option ι → E)
    (hb : LinearIndependent ℝ (fun i => x (some i) - x none)) (S : Finset E)
    (cover : ∀ i j, x i ≠ x j → ∃ v ∈ S, ∃ t : ℝ, t ≠ 0 ∧ x i - x j = t • v) :
    (Fintype.card ι + 1).choose 2 ≤ S.card := by
  classical
  let e (i j : Option ι) : ℝ := if i = j then 1 else 0
  choose L hL using fun i : Option ι => coordinates hb (fun j => e i (some j) - e i none)
  have h0 (i j : Option ι) : L i (x j - x none) = e i j - e i none := by
    cases j with
    | none => simp
    | some j => exact hL i j
  have he (i j k : Option ι) : L i (x j - x k) = e i j - e i k := by
    rw [← sub_sub_sub_cancel_right (x j) (x k) (x none), map_sub, h0, h0]
    ring
  rw [← Fintype.card_option, ← Finset.card_univ, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_surjOn (fun v => Finset.univ.filter (fun i => L i v ≠ 0))
  intro s hs
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
  have hn : x i ≠ x j := by
    intro h
    have ha := he i i j
    simp [h, e, hij] at ha
  obtain ⟨v, hv, t, ht, h⟩ := cover i j hn
  refine ⟨v, hv, ?_⟩
  ext k
  have hx := he k i j
  rw [h, map_smul, smul_eq_mul] at hx
  have heq : L k v ≠ 0 ↔ e k i - e k j ≠ 0 := by
    rw [← hx, mul_ne_zero_iff]
    exact ⟨fun h' => ⟨ht, h'⟩, fun h' => h'.2⟩
  by_cases hki : k = i
  · subst k; simp [heq, e, hij]
  by_cases hkj : k = j
  · subst k; simp [heq, e, hij.symm]
  simp [heq, e, hki, hkj]

/-- The smallest linear space containing all the point differences. -/
def differences (X : Finset E) : Submodule ℝ E :=
  Submodule.span ℝ {z | ∃ x ∈ X, ∃ y ∈ X, x-y = z}

omit [FiniteDimensional ℝ E] in
theorem differences_anchor (X : Finset E) {a : E} (ha : a ∈ X) :
    differences X = Submodule.span ℝ (Set.range (fun x : X => (x : E) - a)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← sub_sub_sub_cancel_right x y a]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
      (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, x.property, a, ha, rfl⟩

theorem direction_count (X S : Finset E)
    (cover : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ v ∈ S, ∃ t : ℝ, t ≠ 0 ∧ x-y = t • v) :
    (finrank ℝ (differences X) + 1).choose 2 ≤ S.card := by
  classical
  rcases X.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · subst X
    have he : differences (∅ : Finset E) = ⊥ := by
      unfold differences
      simp
    rw [he, finrank_bot]
    exact Nat.zero_le _
  let b : X → E := fun x => x.val - a
  obtain ⟨ι, f, hf, hspan, hb⟩ := exists_linearIndependent' ℝ b
  letI := Fintype.ofInjective f hf
  have hd : finrank ℝ (differences X) = Fintype.card ι := by
    rw [differences_anchor X ha, ← hspan, finrank_span_eq_card hb]
  let x : Option ι → E := fun i => (i.map (fun j => (f j).val)).getD a
  have hx : ∀ i, x i ∈ X := by
    rintro (_ | i)
    · exact ha
    · exact (f i).property
  rw [hd]
  exact count_edges x hb S (fun i j => cover _ (hx i) _ (hx j))

end Papers.NuMax
