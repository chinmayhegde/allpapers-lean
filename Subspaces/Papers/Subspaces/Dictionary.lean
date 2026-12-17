import Papers.Subspaces.Grid
import Papers.Embedding

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

abbrev Code (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)

def rect (a : Code n) : Finset Cell :=
  univ.filter fun p => a.1.val ≤ p.1.val ∧ p.1.val < a.2.1.val ∧
    a.2.2.1.val ≤ p.2.val ∧ p.2.val < a.2.2.2.val

theorem boxed {A : Finset Cell} (h : Box A) : ∃ a : Code n, rect a = A := by
  obtain ⟨l,r,t,b,e⟩ := h
  let f := fun i => (⟨min i n,by omega⟩ : Fin (n+1))
  refine ⟨(f l,f r,f t,f b),?_⟩
  ext p
  simp [rect,f,e]
  omega

variable {k m : ℕ}

def dictionary (a : Fin k → Code n) : Space :=
  Submodule.span ℝ (Set.range fun i => tile (rect (a i)))

theorem glue (a : Fin k → Code n) (b : Fin m → Code n) :
    dictionary (Fin.append a b) = dictionary a ⊔ dictionary b := by
  unfold dictionary
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left j => exact .inl ⟨j,by simp⟩
    | right j => exact .inr ⟨j,by simp⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Fin.castAdd m i,by simp⟩
    · exact ⟨Fin.natAdd k i,by simp⟩

theorem encode {A : Finset Cell} {U : Space} (h : Hist A k U) (box : Box A) :
    ∃ a : Fin k → Code n, dictionary a = U := by
  induction h with
  | leaf h =>
    obtain ⟨a,e⟩ := boxed box
    exact ⟨fun _ => a,by simp [dictionary,block,e,Set.range_const]⟩
  | @split S i j L R c _ _ u v =>
    obtain ⟨p,q⟩ := children box c
    obtain ⟨a,rfl⟩ := u p
    obtain ⟨b,rfl⟩ := v q
    exact ⟨_,glue a b⟩

theorem padded {U : Space} (h : Hist univ m U) (hm : m ≤ k) :
    ∃ a : Fin k → Code n, U ≤ dictionary a := by
  obtain ⟨a,rfl⟩ := encode h whole
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨Fin.append a (fun _ : Fin j => (0,0,0,0)),by rw [glue]; exact le_sup_left⟩

open Module MeasureTheory Real Graph.Normal
open scoped ENNReal

theorem dictionary_dim (a : Fin k → Code n) : finrank ℝ (dictionary a) ≤ k :=
  (finrank_range_le_card _).trans_eq (Fintype.card_fin k)

/-- Dense analogue of Theorem 28. The guarantee includes overlapping
rectangles and all tilings via their tile-indicator span. -/
theorem rectangle_rip {rows : ℕ} {δ ε : ℝ} (hr : 0 < rows)
    (hd : 0 < δ) (hd' : δ ≤ 2) (he : 0 < ε)
    (size : 128 * log (((n:ℝ)+1)^(4*k)*40000^k*2/ε) / δ^2 ≤ rows) :
    iid Cell rows {r | ¬ ∀ a : Fin k → Code n, RIP (matrix r) (dictionary a) δ} ≤
      ENNReal.ofReal ε := by
  have h := Embedding.family hr hd hd' (univ : Finset (Fin k → Code n)) dictionary
    (fun a _ => dictionary_dim a)
  simp only [mem_univ,true_implies,card_univ] at h
  refine h.trans (Embedding.threshold he hd ?_)
  simpa [Code,Fintype.card_fun, pow_mul,show ((n:ℝ)+1)^4 =
    ((n:ℝ)+1)*(((n:ℝ)+1)*(((n:ℝ)+1)*((n:ℝ)+1))) by ring] using size

end
end Papers.Subspaces.Grid
