import Papers.Subspaces.Histogram

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

inductive Slice where
  | left (j : ℕ)
  | right (j : ℕ)
  | top (j : ℕ)
  | bottom (j : ℕ)

def test (c : Slice) (p : Cell) : Bool :=
  match c with
  | .left j => decide (p.1.val < j)
  | .right j => decide (j ≤ p.1.val)
  | .top j => decide (p.2.val < j)
  | .bottom j => decide (j ≤ p.2.val)

def yes (A : Finset Cell) (c : Slice) := A.filter (fun p => test c p)
def no (A : Finset Cell) (c : Slice) := A.filter (fun p => ¬ test c p)

def Box (A : Finset Cell) :=
  ∃ l r t b : ℕ, ∀ p : Cell, p ∈ A ↔
    l ≤ p.1.val ∧ p.1.val < r ∧ t ≤ p.2.val ∧ p.2.val < b

theorem whole : Box (univ : Finset Cell) := by
  exact ⟨0,n,0,n,fun p => by simp⟩

variable {A : Finset (Fin n × Fin n)} {m : ℕ} {U : Submodule ℝ (Graph.Vec (Fin n × Fin n))}

theorem children (h : Box A) (c : Slice) : Box (yes A c) ∧ Box (no A c) := by
  obtain ⟨l,r,t,b,e⟩ := h
  cases c with
  | left j =>
    exact ⟨⟨l,min r j,t,b,fun p => by simp [yes,e,test]; omega⟩,
      ⟨max l j,r,t,b,fun p => by simp [no,e,test]; omega⟩⟩
  | right j =>
    exact ⟨⟨max l j,r,t,b,fun p => by simp [yes,e,test]; omega⟩,
      ⟨l,min r j,t,b,fun p => by simp [no,e,test]; omega⟩⟩
  | top j =>
    exact ⟨⟨l,r,t,min b j,fun p => by simp [yes,e,test]; omega⟩,
      ⟨l,r,max t j,b,fun p => by simp [no,e,test]; omega⟩⟩
  | bottom j =>
    exact ⟨⟨l,r,max t j,b,fun p => by simp [yes,e,test]; omega⟩,
      ⟨l,r,t,min b j,fun p => by simp [no,e,test]; omega⟩⟩

def tile (A : Finset Cell) : Img := fun p => if p ∈ A then 1 else 0
def block (A : Finset Cell) : Space := Submodule.span ℝ {tile A}

/-- Binary guillotine partitions. The index m counts nonempty leaves. -/
inductive Hist : Finset Cell → ℕ → Space → Prop where
  | leaf {S : Finset Cell} : S.Nonempty → Hist S 1 (block S)
  | split {S i j L R} (c : Slice) : Hist (yes S c) i L → Hist (no S c) j R →
      Hist S (i+j) (L ⊔ R)

theorem Hist.bounds (h : Hist A m U) : 0 < m ∧ m ≤ A.card := by
  induction h with
  | leaf h => exact ⟨by decide,card_pos.mpr h⟩
  | @split S i j L R c _ _ a b =>
    have eq : (yes S c).card + (no S c).card = S.card :=
      filter_card_add_filter_neg_card_eq_card (fun p => test c p)
    omega

theorem Hist.ne (h : Hist A m U) : A.Nonempty :=
  card_pos.mp (h.bounds.1.trans_le h.bounds.2)

theorem Hist.support (h : Hist A m U) : U ≤ Graph.coord A := by
  induction h with
  | leaf h =>
    apply Submodule.span_le.mpr
    rintro _ ⟨rfl⟩
    intro p hp
    simp [tile,hp]
  | @split S i j L R c _ _ a b =>
    exact sup_le (fun x hx p hp => a hx p (fun h => hp (mem_filter.mp h).1))
      (fun x hx p hp => b hx p (fun h => hp (mem_filter.mp h).1))

/-- Undo one clipping cut, omitting an empty strip. -/
theorem extend {c : Slice} (h : Hist (yes A c) m U) :
    ∃ j W, Hist A j W ∧ j ≤ m+1 ∧ U ≤ W := by
  by_cases e : (no A c).Nonempty
  · exact ⟨_,_,.split c h (.leaf e),le_rfl,le_sup_left⟩
  have eq : yes A c = A := by
    apply filter_eq_self.mpr
    intro p hp
    exact Classical.byContradiction fun t => e ⟨p,mem_filter.mpr ⟨hp,t⟩⟩
  rw [eq] at h
  exact ⟨_,_,h,by omega,le_rfl⟩

theorem surround (h : Hist A m U) (box : Box A) :
    ∃ j W, Hist univ j W ∧ j ≤ m+4 ∧ U ≤ W := by
  obtain ⟨l,r,t,b,e⟩ := box
  have eq : A = yes (yes (yes (yes univ (.right l)) (.left r)) (.bottom t)) (.top b) := by
    ext p
    simp [e,yes,test,and_assoc]
  rw [eq] at h
  obtain ⟨_,_,h₁,b₁,p₁⟩ := extend h
  obtain ⟨_,_,h₂,b₂,p₂⟩ := extend h₁
  obtain ⟨_,_,h₃,b₃,p₃⟩ := extend h₂
  obtain ⟨_,_,h₄,b₄,p₄⟩ := extend h₃
  exact ⟨_,_,h₄,by omega,p₁.trans (p₂.trans (p₃.trans p₄))⟩

end
end Papers.Subspaces.Grid
