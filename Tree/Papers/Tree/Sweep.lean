import Papers.Tree.Tail

noncomputable section
namespace Papers.Tree
open Forest Finset Classical

/-- Nodes with identical weight and child forest have identical
thresholds and summaries. A batched sweep can identify such nodes. -/
abbrev Site := ℝ × Forest

def sites : Forest → Finset Site
  | empty => ∅
  | node w c s => insert (w,c) (sites c ∪ sites s)

def price (i : Site) := threshold i.1 i.2

theorem site_price (f : Forest) : (sites f).image price = breaks f := by
  induction f with
  | empty => simp [sites,breaks]
  | node w c s i j => rw [sites,image_insert,image_union,i,j,breaks]; rfl

theorem descendants {f : Forest} {i : Site} (hi : i ∈ sites f) : sites i.2 ⊆ sites f := by
  induction f with
  | empty => simp [sites] at hi
  | node w c s a b =>
    rw [sites] at hi ⊢
    apply Subset.trans _ (subset_insert _ _)
    rcases mem_insert.mp hi with rfl|m
    · exact subset_union_left
    rcases mem_union.mp m with h|h
    · exact (a h).trans subset_union_left
    exact (b h).trans subset_union_right

/-- Fold the active children as in lines 13–17, with the same summaries
as a full bottom-up refresh. Only labels in A contribute. -/
def foldActive (A : Finset Site) : Forest → ℝ × ℕ
  | empty => (0,0)
  | node w c s => if (w,c) ∈ A then
      (w+(foldActive A c).1+(foldActive A s).1,1+(foldActive A c).2+(foldActive A s).2)
    else foldActive A s

def stored (A : Finset Site) (i : Site) :=
  (i.1 + (foldActive A i.2).1,1 + (foldActive A i.2).2)

def ratio (A : Finset Site) (i : Site) := (stored A i).1 / (stored A i).2

def Valid (f : Forest) (A : Finset Site) (l : ℝ) :=
  ∀ i ∈ sites f, i ∈ A ↔ l < price i

variable {f : Forest} {A : Finset Site} {l : ℝ} {i j : Site}

theorem fold_correct (h : Valid f A l) : foldActive A f = pick l f := by
  induction f with
  | empty => rfl
  | node w c s a b =>
    have e := h (w,c) (by simp [sites])
    have hc := a fun i hi => h i (mem_insert_of_mem (mem_union_left _ hi))
    have hs := b fun i hi => h i (mem_insert_of_mem (mem_union_right _ hi))
    simp only [foldActive,pick,active,hc,hs,e,price]

theorem stored_correct (h : Valid f A l) (hi : i ∈ sites f) :
    stored A i = (gain i.1 i.2 l,count i.2 l) ∧ ratio A i = density i.1 i.2 l := by
  have a := fold_correct (show Valid i.2 A l from fun j hj => h j (descendants hi hj))
  simp [ratio,stored,gain,count,density,a]

def pending (f : Forest) (A : Finset Site) := sites f \ A

def Winner (f : Forest) (A : Finset Site) (j : Site) :=
  j ∈ pending f A ∧ ∀ i ∈ pending f A, ratio A i ≤ ratio A j

theorem pend (h : Valid f A l) : i ∈ pending f A ↔ i ∈ sites f ∧ price i ≤ l := by
  rw [pending,mem_sdiff]
  exact and_congr_right fun hi => by rw [h i hi,not_lt]

theorem ratio_at_top (h : Valid f A l) (hi : i ∈ pending f A)
    (top : ∀ b ∈ pending f A, price b ≤ price i) : ratio A i = price i := by
  obtain ⟨mem,low⟩ := (pend h).mp hi
  have same := constant_on i.2 low (by
    intro t ht gt
    rw [← site_price] at ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact lt_of_not_ge fun le => not_le_of_gt gt (top b ((pend h).mpr ⟨descendants mem hb,le⟩)))
  rw [(stored_correct h mem).2,density,← same,div_eq_iff (by positivity)]
  have z := zero_price i.1 i.2
  unfold raw at z
  unfold price
  linarith only [z,(pick_spec (threshold i.1 i.2) i.2).2]

/-- Lemma 6 without a supplied list of descendant thresholds. -/
theorem next_price (h : Valid f A l) (win : Winner f A j) :
    ratio A j = price j ∧ ∀ i ∈ pending f A, price i ≤ price j := by
  obtain ⟨b,hb,top⟩ := (pending f A).exists_max_image price ⟨_,win.1⟩
  have lo := win.2 b hb
  rw [ratio_at_top h hb top] at lo
  have hi : ratio A j ≤ price j := by
    rw [(stored_correct h ((pend h).mp win.1).1).2]
    exact density_le _ _ _
  exact ⟨le_antisymm hi ((top j win.1).trans lo),
    fun i hi' => (top i hi').trans (lo.trans hi)⟩

/-- Use only stored densities. All winners of the same density activate
together, which avoids fictitious intervals of length zero. -/
def promote (f : Forest) (A : Finset Site) (j : Site) :=
  A ∪ (pending f A).filter (fun i => ratio A i = ratio A j)

theorem theorem5 (h : Valid f A l) (win : Winner f A j) :
    Valid f A (price j) ∧
    (∀ i ∈ sites f, i ∈ promote f A j ↔ price j ≤ price i) ∧
    ∃ r < price j, Valid f (promote f A j) r := by
  obtain ⟨eq,top⟩ := next_price h win
  have le := ((pend h).mp win.1).2
  have now : Valid f A (price j) := by
    intro i hi
    refine ⟨fun a => le.trans_lt ((h i hi).mp a),fun gt => ?_⟩
    by_contra miss
    exact not_le_of_gt gt (top i (mem_sdiff.mpr ⟨hi,miss⟩))
  have change (i : Site) (hi : i ∈ sites f) : i ∈ promote f A j ↔ price j ≤ price i := by
    rw [promote,mem_union,mem_filter]
    constructor
    · rintro (p|⟨p,e⟩)
      · exact ((now i hi).mp p).le
      · rw [← eq,← e,(stored_correct h hi).2]
        exact density_le _ _ _
    intro e
    rcases lt_or_eq_of_le e with a|a
    · exact Or.inl ((now i hi).mpr a)
    have p : i ∈ pending f A := (pend now).mpr ⟨hi,a.symm.le⟩
    exact Or.inr ⟨p,(ratio_at_top h p (fun b hb => (top b hb).trans e)).trans (a.symm.trans eq.symm)⟩
  refine ⟨now,change,?_⟩
  let D := (sites f).filter fun i => price i < price j
  by_cases ne : D.Nonempty
  · obtain ⟨b,hb,mx⟩ := D.exists_max_image price ne
    have lt := (mem_filter.mp hb).2
    refine ⟨price b,lt,fun i hi => ?_⟩
    rw [change i hi]
    exact ⟨fun g => lt.trans_le g,fun p => le_of_not_gt fun s =>
      not_le_of_gt p (mx i (mem_filter.mpr ⟨hi,s⟩))⟩
  refine ⟨price j-1,by linarith,fun i hi => ?_⟩
  have lo : price j ≤ price i := le_of_not_gt fun lt => ne ⟨i,mem_filter.mpr ⟨hi,lt⟩⟩
  exact iff_of_true ((change i hi).mpr lo) (by linarith)

end Papers.Tree
