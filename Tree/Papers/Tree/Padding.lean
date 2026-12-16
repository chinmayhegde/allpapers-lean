import Papers.Tree.Partition

namespace Papers.Tree.Head
open Finset
open List (nil_prefix prefix_refl prefix_of_prefix_length_le prefix_or_prefix_of_prefix)
variable {d h b : ℕ} {r : Vertex d} {S T : Nodes d}

/-- Add one adjacent vertex. Prefer the parent of the current local root,
then a shallowest omitted address once the global root has been reached. -/
theorem grow (ambient : Rooted [] T) (ht : Rooted r S) (sub : S ⊆ T)
    (lt : S.card < T.card) :
    ∃ U : Nodes d, S ⊆ U ∧ U ⊆ T ∧ Connected U ∧ U.card = S.card + 1 := by
  by_cases e : r = []
  · subst r
    have hn : (T \ S).Nonempty := card_pos.mp (by rw [card_sdiff sub]; omega)
    obtain ⟨u,hu,least⟩ := (T \ S).exists_min_image List.length hn
    obtain ⟨ut,us⟩ := mem_sdiff.mp hu
    refine ⟨insert u S,subset_insert _ _,insert_subset ut sub,
      ⟨[],mem_insert_of_mem ht.root,fun _ _ => nil_prefix,?_⟩,card_insert_of_not_mem us⟩
    intro x hx y _ yx
    rcases mem_insert.mp hx with rfl | a
    · by_cases hy : y ∈ S
      · exact mem_insert_of_mem hy
      have l := least y (mem_sdiff.mpr ⟨ambient.closed _ ut _ nil_prefix yx,hy⟩)
      exact mem_insert.mpr (.inl (yx.eq_of_length_le l))
    exact mem_insert_of_mem (ht.closed _ a _ nil_prefix yx)
  let p := r.dropLast
  have pr : p <+: r := List.dropLast_prefix r
  have len : p.length + 1 = r.length := by
    unfold p; rw [List.length_dropLast]
    have := List.length_pos_of_ne_nil e
    omega
  have out : p ∉ S := fun hp => by have := (ht.below _ hp).length_le; omega
  have pt := ambient.closed _ (sub ht.root) _ nil_prefix pr
  refine ⟨insert p S,subset_insert _ _,insert_subset pt sub,
    ⟨p,mem_insert_self _ _,?_,?_⟩,card_insert_of_not_mem out⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|a
    · exact prefix_refl _
    exact pr.trans (ht.below _ a)
  intro x hx y py yx
  by_cases l : y.length ≤ p.length
  · exact mem_insert.mpr (.inl (py.eq_of_length_le l).symm)
  rcases mem_insert.mp hx with eq|a
  · rw [eq] at yx; exact (l yx.length_le).elim
  have ry := prefix_of_prefix_length_le (ht.below _ a) yx (by omega)
  exact mem_insert_of_mem (ht.closed _ a _ ry yx)

theorem pad (ambient : Rooted [] T) (hs : Connected S) (sub : S ⊆ T)
    (lo : S.card ≤ b) (hi : b ≤ T.card) :
    ∃ U : Nodes d, S ⊆ U ∧ U ⊆ T ∧ Connected U ∧ U.card = b := by
  induction b, lo using Nat.le_induction with
  | base => exact ⟨S,Subset.rfl,sub,hs,rfl⟩
  | succ b _ ih =>
    obtain ⟨U,su,ut,⟨u,hu⟩,eq⟩ := ih (by omega)
    obtain ⟨W,uw,wt,c,f⟩ := grow ambient hu ut (by omega)
    exact ⟨W,su.trans uw,wt,c,by omega⟩

def ancestors (T : Nodes d) (r : Vertex d) :=
  T.filter (fun y => y <+: r ∧ y ≠ r)

theorem ancestor_count (T : Nodes d) (r : Vertex d) :
    (ancestors T r).card ≤ r.length := by
  suffices (ancestors T r).card ≤ (range r.length).card by simpa using this
  apply card_le_card_of_injOn List.length
  · intro y hy
    obtain ⟨_,p,ne⟩ := mem_filter.mp hy
    exact mem_range.mpr (lt_of_not_ge (fun b => ne (p.eq_of_length_le b)))
  intro x hx y hy eq
  exact (prefix_of_prefix_length_le (mem_filter.mp hx).2.1
    (mem_filter.mp hy).2.1 (le_of_eq eq)).eq_of_length eq

theorem attach (ambient : Rooted [] T) (hs : Rooted r S) (sub : S ⊆ T) :
    Rooted [] (S ∪ ancestors T r) := by
  have path (x : Vertex d) (p : x <+: r) : x ∈ S ∪ ancestors T r := by
    by_cases e : x = r
    · exact mem_union_left _ (e.symm ▸ hs.root)
    exact mem_union_right _ (mem_filter.mpr
      ⟨ambient.closed _ (sub hs.root) _ nil_prefix p,p,e⟩)
  refine ⟨path _ nil_prefix,fun _ _ => nil_prefix,?_⟩
  intro x hx y _ yx
  rcases mem_union.mp hx with a|a
  · rcases prefix_or_prefix_of_prefix yx (hs.below _ a) with yr|ry
    · exact path y yr
    exact mem_union_left _ (hs.closed _ a _ ry yx)
  exact path _ (yx.trans (mem_filter.mp a).2.1)

theorem join_root {U : Nodes d} (hs : Rooted [] S) (hu : Rooted [] U) :
    Rooted [] (S ∪ U) := by
  refine ⟨mem_union_left _ hs.root,fun _ _ => nil_prefix,?_⟩
  intro x hx y ry yx
  exact mem_union.mpr ((mem_union.mp hx).imp (fun h => hs.closed x h y ry yx)
    (fun h => hu.closed x h y ry yx))

end Papers.Tree.Head
