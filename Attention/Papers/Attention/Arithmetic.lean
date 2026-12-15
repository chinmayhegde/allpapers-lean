import Papers.Core

/- Straight-line arithmetic over the reals. A wire is a function of the
*entire* input. The choice of instruction and its operands is independent
of that input. Reads and scalar constants are free. Each arithmetic gate
costs one. Division needs a nonzero denominator on the whole input type. -/
namespace Papers.Attention.Arithmetic
variable {Ω : Type}
abbrev Wire (Ω : Type) := Ω → ℝ
abbrev Store (Ω : Type) := Set (Wire Ω)

inductive Run : Store Ω → ℕ → Store Ω → Prop
  | nil (S) : Run S 0 S
  | literal (S) (c : ℝ) : Run S 0 (insert (fun _ => c) S)
  | add {S : Store Ω} {a b} : a ∈ S → b ∈ S → Run S 1 (insert (fun x => a x + b x) S)
  | mul {S : Store Ω} {a b} : a ∈ S → b ∈ S → Run S 1 (insert (fun x => a x * b x) S)
  | div {S : Store Ω} {a b} : a ∈ S → b ∈ S → (∀ x, b x ≠ 0) →
      Run S 1 (insert (fun x => a x / b x) S)
  | chain {S T U : Store Ω} {k l} : Run S k T → Run T l U → Run S (k+l) U
  | bound {S T : Store Ω} {k l} : Run S k T → k ≤ l → Run S l T

def Calc (S : Store Ω) (k : ℕ) (A : Store Ω) : Prop :=
  ∀ T, S ⊆ T → ∃ U, Run T k U ∧ T ⊆ U ∧ A ⊆ U

variable {S A B : Store Ω} {k l : ℕ} {a b : Wire Ω}

theorem load (h : a ∈ S) : Calc S 0 {a} :=
  fun T t => ⟨T,.nil _,Set.Subset.rfl,Set.singleton_subset_iff.mpr (t h)⟩

theorem literal (c : ℝ) : Calc S 0 {fun _ => c} :=
  fun T _ => ⟨_,.literal T c,Set.subset_insert _ _,Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

theorem Calc.pad (h : Calc S k A) (le : k ≤ l) : Calc S l A := by
  intro T st
  obtain ⟨U,r,m,w⟩ := h T st
  exact ⟨U,r.bound le,m,w⟩

theorem Calc.restrict (h : Calc S k A) (ab : B ⊆ A) : Calc S k B := by
  intro T st
  obtain ⟨U,r,m,w⟩ := h T st
  exact ⟨U,r,m,ab.trans w⟩

theorem Calc.thenDo (h : Calc S k A) (g : Calc (S ∪ A) l B) :
    Calc S (k+l) B := by
  intro T st
  obtain ⟨U,r,m,w⟩ := h T st
  obtain ⟨V,r',m',w'⟩ := g U (Set.union_subset (st.trans m) w)
  exact ⟨V,r.chain r',m.trans m',w'⟩

theorem pair (h : Calc S k {a}) (g : Calc S l {b}) :
    Calc S (k+l) ({a} ∪ {b}) := by
  intro T st
  obtain ⟨U,r,m,w⟩ := h T st
  obtain ⟨V,r',m',w'⟩ := g U (st.trans m)
  exact ⟨V,r.chain r',m.trans m',Set.union_subset (w.trans m') w'⟩

theorem gate (h : Calc S k {a}) (g : Calc S l {b}) (v : Wire Ω)
    (op : ∀ T : Store Ω, a ∈ T → b ∈ T → Run T 1 (insert v T)) :
    Calc S (k+l+1) {v} := by
  intro T st
  obtain ⟨U,r,m,w⟩ := pair h g T st
  have ha : a ∈ U := w (by simp)
  have hb : b ∈ U := w (by simp)
  exact ⟨_,r.chain (op U ha hb),m.trans (Set.subset_insert _ _),Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

theorem mul (h : Calc S k {a}) (g : Calc S l {b}) :
    Calc S (k+l+1) {fun x => a x * b x} := gate h g _ fun _ => Run.mul

theorem div (h : Calc S k {a}) (g : Calc S l {b}) (hb : ∀ x, b x ≠ 0) :
    Calc S (k+l+1) {fun x => a x / b x} := gate h g _ fun _ x y => Run.div x y hb

variable {I : Type} [Fintype I]

/-- A program for a finite table is obtained by sequencing the programs
for its entries. Intermediate wires, including the input, remain available. -/
theorem many {F : I → Store Ω} (h : ∀ i, Calc S k (F i)) :
    Calc S (Fintype.card I*k) (⋃ i, F i) := by
  classical
  suffices aux : ∀ D : Finset I, Calc S (D.card*k) (⋃ i ∈ D, F i) by
    simpa using aux Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro T st
    exact ⟨T,by simp only [Finset.card_empty,zero_mul]; exact .nil _,Set.Subset.rfl,by simp⟩
  | @insert i d fresh ih =>
    intro T st
    obtain ⟨U,r,m,w⟩ := ih T st
    obtain ⟨V,r',m',w'⟩ := h i U (st.trans m)
    rw [Finset.card_insert_of_not_mem fresh,add_mul,one_mul]
    refine ⟨V,r.chain r',m.trans m',?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    obtain ⟨mem,hval⟩ := Set.mem_iUnion.mp hj
    rcases Finset.mem_insert.mp mem with rfl|m0
    · exact w' hval
    · exact m' (w (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨m0,hval⟩⟩))

theorem table {f : I → Wire Ω} (h : ∀ i, Calc S k {f i}) :
    Calc S (Fintype.card I*k) (Set.range f) := by
  apply (many (F:=fun i => {f i}) h).restrict
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,rfl⟩

theorem sum {f : I → Wire Ω} (h : ∀ i, Calc S k {f i}) :
    Calc S (Fintype.card I*(k+1)) {fun x => ∑ i, f i x} := by
  classical
  suffices aux : ∀ D : Finset I, Calc S (D.card*(k+1)) {fun x => ∑ i ∈ D, f i x} by
    exact aux Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty => simpa using (literal (S:=S) 0)
  | @insert i d fresh ih =>
    have z := gate (h i) ih _ (fun _ => Run.add)
    rw [show k + d.card*(k+1)+1 = (d.card+1)*(k+1) by ring] at z
    simpa only [Finset.sum_insert fresh,Finset.card_insert_of_not_mem fresh] using z

theorem product {f : I → Wire Ω} (h : ∀ i, f i ∈ S) :
    Calc S (Fintype.card I) {fun x => ∏ i, f i x} := by
  classical
  suffices aux : ∀ D : Finset I, Calc S D.card {fun x => ∏ i ∈ D, f i x} by
    exact aux Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty => simpa using (literal (S:=S) 1)
  | @insert i d fresh ih =>
    simpa only [zero_add,Finset.prod_insert fresh,Finset.card_insert_of_not_mem fresh] using
      mul (load (h i)) ih
end Papers.Attention.Arithmetic
