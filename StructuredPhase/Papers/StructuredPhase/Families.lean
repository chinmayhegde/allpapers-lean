import Papers.StructuredPhase.Rates

open Papers.Graph Papers.Graph.Normal Papers.Phase Papers.ModelCS MeasureTheory Module Finset Real
open scoped ENNReal
noncomputable section
namespace Papers.StructuredPhase

variable {V : Type} [Fintype V] [DecidableEq V] {x : Vec V}
  {D B : Finset (Finset V)} {S : Finset V} {m s b k : ℕ}

open Classical in
def spaces (D : Finset (Finset V)) := D.image coord

omit [DecidableEq V] in
theorem included (hs : S ∈ D) (hx : x ∈ coord S) : x ∈ InModel (spaces D) := by
  classical
  exact ⟨coord S,mem_image_of_mem _ hs,hx⟩

theorem dims (sz : ∀ T ∈ D, T.card = s) :
    ∀ U ∈ spaces D, finrank ℝ U ≤ s := by
  classical
  intro U h
  obtain ⟨T,ht,rfl⟩ := mem_image.mp h
  exact (Normal.dimension T).trans_eq (sz T ht)

/-- A common sample bound for sparse and block supports. -/
theorem family_descent (hm : 0 < m) (hs : S ∈ D) (hx : x ∈ coord S)
    (sz : ∀ T ∈ D, T.card = s) {n : ℕ} (hk : 0 < k) (kn : k ≤ n)
    (count : D.card ≤ n.choose k)
    (budget : log 8 + 4*(k*(1+log ((n:ℝ)/k))) + 4*s*log 40000 < (m:ℝ)/200000000) :
    iid V m {r | ¬Descent (matrix r) (spaces D) x} <
      ENNReal.ofReal (exp (-(m:ℝ)/200000000)) := by
  classical
  have h : 0 < (spaces D).card := card_pos.mpr ⟨_,mem_image_of_mem coord hs⟩
  have c : (spaces D).card ≤ n.choose k := card_image_le.trans count
  exact lt_of_le_of_lt (gaussian_descent hm (dims sz) (included hs hx))
    (exponential h (log_choices hk kn h c) budget)

def sparseFamily (V : Type) [Fintype V] (s : ℕ) := (univ : Finset V).powersetCard s

theorem sparse_descent (hm : 0 < m) (hs : S.card = s) (hx : x ∈ coord S) (pos : 0 < s)
    (budget : log 8 + 4*(s*(1+log ((Fintype.card V:ℝ)/s))) +
      4*s*log 40000 < (m:ℝ)/200000000) :
    iid V m {r | ¬Descent (matrix r) (spaces (sparseFamily V s)) x} <
      ENNReal.ofReal (exp (-(m:ℝ)/200000000)) := by
  have kn : s ≤ Fintype.card V := hs ▸ card_le_univ S
  exact family_descent (D := sparseFamily V s) (s := s) hm (mem_powersetCard.mpr ⟨subset_univ S,hs⟩) hx
    (fun _ h => (mem_powersetCard.mp h).2) pos kn (by simp [sparseFamily]) budget

def blocks (B : Finset (Finset V)) (k : ℕ) := (B.powersetCard k).image (fun U => U.biUnion id)

omit [Fintype V] in
theorem block_size (disj : (B : Set (Finset V)).PairwiseDisjoint id)
    (width : ∀ W ∈ B, W.card = b) : ∀ T ∈ blocks B k, T.card = k*b := by
  intro T h
  obtain ⟨U,hu,rfl⟩ := mem_image.mp h
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hu
  have hU : (U : Set (Finset V)).PairwiseDisjoint id := fun _ hi _ hj ne => disj (sub hi) (sub hj) ne
  rw [card_biUnion hU]
  exact (sum_congr rfl (fun i hi => width i (sub hi))).trans (by simp [eq])

theorem block_descent (hm : 0 < m) (hs : S ∈ blocks B k) (hx : x ∈ coord S)
    (disj : (B : Set (Finset V)).PairwiseDisjoint id)
    (width : ∀ W ∈ B, W.card = b) (hk : 0 < k)
    (budget : log 8 + 4*(k*(1+log ((B.card:ℝ)/k))) +
      4*((k*b:ℕ):ℝ)*log 40000 < (m:ℝ)/200000000) :
    iid V m {r | ¬Descent (matrix r) (spaces (blocks B k)) x} <
      ENNReal.ofReal (exp (-(m:ℝ)/200000000)) := by
  obtain ⟨U,hu,_⟩ := mem_image.mp hs
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hu
  have kn : k ≤ B.card := eq ▸ card_le_card sub
  exact family_descent hm hs hx (block_size disj width) hk kn
    (card_image_le.trans_eq (card_powersetCard _ _)) budget

omit [Fintype V] in
/-- Summing squared block norms ranks sets of whole blocks, with no
assumption about energy distribution within a block. -/
theorem score_union {U : Finset (Finset V)} (d : V → ℝ)
    (disj : (U : Set (Finset V)).PairwiseDisjoint id) :
    score 2 d (U.biUnion id) = ∑ W ∈ U, (√(score 2 d W))^2 := by
  unfold score
  rw [sum_biUnion disj]
  exact sum_congr rfl fun W _ => (Real.sq_sqrt (by positivity)).symm

end Papers.StructuredPhase
