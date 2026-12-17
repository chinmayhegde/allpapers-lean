import Papers.Tree.Main

namespace Papers.Tree.Head
open Finset
open List (prefix_refl prefix_append)
variable {d a q : ℕ}

abbrev Vertex (d : ℕ) := List (Fin d)
abbrev Nodes (d : ℕ) := Finset (Vertex d)

/-- Vertices are addresses from the root. All intermediate prefixes from
r to a selected address must occur, with no condition above r. -/
structure Rooted (r : Vertex d) (S : Nodes d) : Prop where
  root : r ∈ S
  below : ∀ x ∈ S, r <+: x
  closed : ∀ x ∈ S, ∀ y : Vertex d, r <+: y → y <+: x → y ∈ S

def Connected (S : Nodes d) := ∃ r, Rooted r S

def cone (S : Nodes d) (r : Vertex d) := S.filter fun x => r <+: x

variable {S T : Nodes d} {r u : Vertex d}

theorem cone_root (h : Rooted r S) : cone S r = S :=
  filter_true_of_mem h.below

theorem cone_connected (h : Rooted r S) (hu : u ∈ S) : Rooted u (cone S u) := by
  refine ⟨mem_filter.mpr ⟨hu,prefix_refl _⟩,fun _ hx => (mem_filter.mp hx).2,?_⟩
  intro x hx y uy yx
  exact mem_filter.mpr ⟨h.closed x (mem_filter.mp hx).1 y ((h.below _ hu).trans uy) yx,uy⟩

theorem prune_connected (h : Rooted r S) (hu : u ∈ S) (ne : u ≠ r) :
    Rooted r (S \ cone S u) := by
  refine ⟨mem_sdiff.mpr ⟨h.root,fun e => ne
    ((mem_filter.mp e).2.eq_of_length_le (h.below u hu).length_le)⟩,
    fun x hx => h.below x (mem_sdiff.mp hx).1,?_⟩
  intro x hx y ry yx
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨h.closed x hs y ry yx,fun e =>
    hn (mem_filter.mpr ⟨hs,(mem_filter.mp e).2.trans yx⟩)⟩

/-- A deepest vertex whose descendant set has at least a nodes.
Each of the d child branches has at most a−1 nodes. -/
theorem find_piece (h : Rooted r S) (hd : 0 < d) (ha : 0 < a)
    (big : d*a < S.card) :
    ∃ u ∈ S, u ≠ r ∧ a ≤ (cone S u).card ∧ (cone S u).card ≤ d*a := by
  have ad : a ≤ d*a := Nat.le_mul_of_pos_left a hd
  let P := S.filter (fun u => a ≤ (cone S u).card)
  have hp : P.Nonempty := ⟨r,mem_filter.mpr ⟨h.root,by rw [cone_root h]; omega⟩⟩
  obtain ⟨u,hu,maxu⟩ := P.exists_max_image List.length hp
  obtain ⟨us,lo⟩ := mem_filter.mp hu
  let C := fun i : Fin d => cone S (u ++ [i])
  have small (i : Fin d) : (C i).card ≤ a-1 := by
    by_contra fail
    have many : a ≤ (C i).card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (ha.trans_le many)
    obtain ⟨xs,p⟩ := mem_filter.mp hx
    have child := h.closed x xs (u ++ [i]) ((h.below _ us).trans (prefix_append _ _)) p
    have b := maxu (u ++ [i]) (mem_filter.mpr ⟨child,many⟩)
    simp at b
  have sub : cone S u ⊆ insert u (Finset.univ.biUnion C) := by
    intro x hx
    obtain ⟨xs,t,rfl⟩ := mem_filter.mp hx
    cases t with
    | nil => simp
    | cons i t =>
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
        ⟨xs,⟨t,by simp⟩⟩⟩)
  have ub : (cone S u).card ≤ d*a := by
    apply (card_le_card sub).trans
    apply (card_insert_le _ _).trans
    have b := (card_biUnion_le (s := Finset.univ) (t := C)).trans
      (Finset.sum_le_sum (fun i _ => small i))
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
    rw [Nat.mul_sub,mul_one] at b
    omega
  refine ⟨u,us,?_,lo,ub⟩
  intro eq
  rw [eq,cone_root h] at ub
  omega

/-- A disjoint partition with at most q nonempty connected pieces.
An exhausted support can leave unused slots. -/
inductive Cuts (b : ℕ) : Nodes d → ℕ → Prop
  | done (n : ℕ) : Cuts b ∅ n
  | step {U R : Nodes d} {n : ℕ} : Connected U → U.card ≤ b →
      Disjoint U R → Cuts b R n → Cuts b (U ∪ R) (n+1)

theorem partition (hd : 0 < d) (ha : 0 < a) (h : Rooted r S) (budget : S.card ≤ q*a) :
    Cuts (d*a) S q := by
  induction q generalizing S with
  | zero =>
    have := card_pos.mpr (show S.Nonempty from ⟨r,h.root⟩)
    simp at budget
    subst S
    simp at this
  | succ q ih =>
    by_cases small : S.card ≤ d*a
    · simpa using Cuts.step ⟨r,h⟩ small (disjoint_empty_right _) (Cuts.done q)
    obtain ⟨u,hu,ne,lo,hi⟩ := find_piece h hd ha (lt_of_not_ge small)
    have sub : cone S u ⊆ S := filter_subset _ _
    have b : (S \ cone S u).card ≤ q*a := by
      rw [card_sdiff sub]
      rw [Nat.succ_mul] at budget
      omega
    have t := Cuts.step ⟨u,cone_connected h hu⟩ hi (Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha))
      (ih (prune_connected h hu ne) b)
    rwa [union_sdiff_of_subset sub] at t

def rounds (k a : ℕ) := (k + a - 1) / a

theorem round_bounds {k : ℕ} (ha : 0 < a) :
    k ≤ rounds k a * a ∧ rounds k a * a ≤ k+a-1 := by
  unfold rounds
  have lo := Nat.mod_add_div (k+a-1) a
  have hi := Nat.mod_lt (k+a-1) ha
  rw [Nat.mul_comm a] at lo
  omega

theorem lemma1 (hd : 0 < d) (ha : 0 < a) (h : Connected S) :
    Cuts (d*a) S (rounds S.card a) := by
  obtain ⟨u,hu⟩ := h
  exact partition hd ha hu (round_bounds ha).1

end Papers.Tree.Head
