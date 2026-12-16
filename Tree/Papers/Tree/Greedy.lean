import Papers.Tree.Padding

noncomputable section
namespace Papers.Tree.Head
open Finset
variable {d b q h : ℕ} {T S A H : Nodes d} {w : Vertex d → ℝ}

def mass (w : Vertex d → ℝ) (S : Nodes d) := ∑ v ∈ S, w v

def clear (w : Vertex d → ℝ) (A : Nodes d) (v : Vertex d) :=
  if v ∈ A then 0 else w v

theorem mono_mass (hw : ∀ v, 0 ≤ w v) (sub : S ⊆ T) : mass w S ≤ mass w T :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hw _)

theorem clear_nonneg (hw : ∀ v, 0 ≤ w v) (A : Nodes d) :
    ∀ v, 0 ≤ clear w A v := by
  intro v
  unfold clear; split <;> simp [hw]

theorem accounting (w : Vertex d → ℝ) (A S : Nodes d) :
    mass w (A ∪ S) = mass w A + mass (clear w A) S := by
  have split : A ∪ S = A ∪ (S \ A) := by ext; simp
  rw [split,mass,sum_union (by exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx))]
  congr 1
  rw [mass,← sum_subset (sdiff_subset : S \ A ⊆ S) (by
    intro i hi notin
    have ha : i ∈ A := Classical.byContradiction (fun miss => notin (mem_sdiff.mpr ⟨hi,miss⟩))
    simp [clear,ha])]
  exact sum_congr rfl fun i hi => by simp [clear,(mem_sdiff.mp hi).2]

/-- Exact subtree search in line 5. The smallest possible repair when
the requested width exceeds the whole tree is to use every vertex. -/
structure Best (T : Nodes d) (b : ℕ) (w : Vertex d → ℝ) (r : Vertex d) (A : Nodes d) : Prop where
  sub : A ⊆ T
  tree : Rooted r A
  size : A.card = min b T.card
  best : ∀ U ⊆ T, Connected U → U.card = min b T.card → mass w U ≤ mass w A

theorem best_exists (ambient : Rooted [] T) (hb : 0 < b) (w : Vertex d → ℝ) :
    ∃ r A, Best T b w r A := by
  classical
  let D := T.powerset.filter (fun U => Connected U ∧ U.card = min b T.card)
  have one : Rooted [] ({[]} : Nodes d) := by
    refine ⟨by simp,fun _ _ => List.nil_prefix,?_⟩
    intro x hx y _ yx
    rw [mem_singleton.mp hx] at yx
    exact mem_singleton.mpr (yx.eq_of_length_le (Nat.zero_le _))
  obtain ⟨U,_,ut,c,eq⟩ := pad ambient ⟨[],one⟩ (singleton_subset_iff.mpr ambient.root)
    (show ({[]} : Nodes d).card ≤ min b T.card by
      rw [card_singleton]; exact le_min hb (card_pos.mpr ⟨_,ambient.root⟩)) (min_le_right _ _)
  have non : D.Nonempty := ⟨U,mem_filter.mpr ⟨mem_powerset.mpr ut,c,eq⟩⟩
  obtain ⟨A,ha,top⟩ := D.exists_max_image (mass w) non
  obtain ⟨at',⟨r,root⟩,size⟩ := mem_filter.mp ha
  exact ⟨r,A,mem_powerset.mp at',root,size,fun V vt cv e =>
    top V (mem_filter.mpr ⟨mem_powerset.mpr vt,cv,e⟩)⟩

/-- Only the selected subtree is zeroed. Ancestors are added at output. -/
inductive Run (T : Nodes d) (b : ℕ) : (Vertex d → ℝ) → ℕ → Nodes d → Prop
  | stop (w) : Run T b w 0 ∅
  | step {r A w q U} : Best T b w r A → Run T b (clear w A) q U →
      Run T b w (q+1) ((A ∪ ancestors T r) ∪ U)

theorem run_exists (ambient : Rooted [] T) (hb : 0 < b) (w : Vertex d → ℝ) (q : ℕ) :
    ∃ H, Run T b w q H := by
  induction q generalizing w with
  | zero => exact ⟨_,.stop _⟩
  | succ q ih =>
    obtain ⟨r,A,ha⟩ := best_exists ambient hb w
    obtain ⟨U,hu⟩ := ih (clear w A)
    exact ⟨_,.step ha hu⟩

theorem shape (ambient : Rooted [] T) (height : ∀ x ∈ T, List.length x ≤ h)
    (run : Run T b w q H) :
    H ⊆ T ∧ H.card ≤ q*(b+h) ∧ (0 < q → Rooted [] H) := by
  induction run with
  | stop => simp
  | @step r A w q U ha _ ih =>
    have cnt := (ancestor_count T r).trans (height r (ha.sub ha.tree.root))
    have ht := attach ambient ha.tree ha.sub
    refine ⟨union_subset (union_subset ha.sub (filter_subset _ _)) ih.1,?_,?_⟩
    · rw [Nat.succ_mul]
      have a := ha.size.trans_le (min_le_left _ _)
      have u := ih.2.1
      have v := card_union_le A (ancestors T r)
      have z := card_union_le (A ∪ ancestors T r) U
      omega
    intro _
    by_cases p : 0 < q
    · exact join_root ht (ih.2.2 p)
    have u : U = ∅ := card_eq_zero.mp (by simpa [Nat.eq_zero_of_not_pos p] using ih.2.1)
    simpa [u] using ht

/-- Charge the current residual of one piece to each greedy choice.
The part already captured across all pieces costs at most one more copy. -/
theorem half (ambient : Rooted [] T) (hw : ∀ v, 0 ≤ w v)
    (run : Run T b w q H) (cut : Cuts b S q) (sub : S ⊆ T) :
    mass w S ≤ 2 * mass w H := by
  induction run generalizing S with
  | stop => cases cut; simp [mass]
  | @step r A w q U best _ ih =>
    cases cut with
    | done =>
      have h := mono_mass hw (empty_subset ((A ∪ ancestors T r) ∪ U))
      simp only [mass,sum_empty] at h ⊢
      linarith
    | @step P R _ cp size disj rest =>
      have pt := (union_subset_iff.mp sub).1
      obtain ⟨B,pb,bt,c,e⟩ := pad ambient cp pt (le_min size (card_le_card pt)) (min_le_right _ _)
      have p : mass (clear w A) P ≤ mass w A := by
        apply le_trans _ ((mono_mass hw pb).trans (best.best B bt c e))
        exact sum_le_sum fun i _ => by unfold clear; split <;> simp [hw]
      have j := ih (clear_nonneg hw A) rest (union_subset_iff.mp sub).2
      have l := mono_mass hw (show P ∪ R ⊆ A ∪ (P ∪ R) from subset_union_right)
      rw [accounting w A (P ∪ R),show mass (clear w A) (P ∪ R) =
        mass (clear w A) P + mass (clear w A) R from sum_union disj] at l
      have g := mono_mass hw (show A ∪ U ⊆ (A ∪ ancestors T r) ∪ U from
        union_subset_union subset_union_left (Subset.refl U))
      rw [accounting] at g
      linarith only [p,j,l,g]

end Papers.Tree.Head
