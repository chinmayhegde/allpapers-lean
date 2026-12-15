import Papers.Graph.Heap
namespace Papers.Graph.Queue
open Heap

def combine (a b : Heap) := (meld (rank a+rank b) a b).1
def push (a : Heap) (k : ℤ) (id : ℕ) := combine a (node k id 1 nil nil)
def removeMin : Heap → Heap
  | nil => nil
  | node k _ _ l r => shift k (combine l r)

theorem combine_spec {a d : Heap} {b : ℤ} (ha : valid a b) (hd : valid d b) :
    valid (combine a d) b ∧ size (combine a d) = size a + size d ∧
      ∀ t, keys t (combine a d) = keys t a + keys t d := by
  obtain ⟨q,x,_,r⟩ := meld_spec _ _ _ _ ha hd le_rfl
  exact ⟨q,x,r⟩

theorem push_spec {a : Heap} {b k : ℤ} (ha : valid a b) (h : b ≤ k) (i : ℕ) :
    valid (push a k i) b ∧ size (push a k i) = size a + 1 ∧
      ∀ t, keys t (push a k i) = keys t a + {(t+k,i)} := by
  have one : valid (node k i 1 nil nil) b := by simp [valid,rank,h]
  simpa [push,size,keys] using combine_spec ha one

theorem adjust {a : Heap} {b : ℤ} (h : valid a b) (k : ℤ) :
    valid (shift k a) (b+k) := by
  cases a with
  | nil => trivial
  | node t i n l r =>
    exact ⟨by have := h.1; omega,h.2⟩

theorem remove_spec {k b : ℤ} {i n : ℕ} {l r : Heap} (h : valid (node k i n l r) b) :
    let a := removeMin (node k i n l r)
    valid a k ∧ size a + 1 = size (node k i n l r) ∧
    (∀ t, keys t (node k i n l r) = {(t+k,i)} + keys t a) ∧
    ∀ e ∈ keys 0 a, k ≤ e.1 := by
  obtain ⟨_,hl,hr,_⟩ := h
  obtain ⟨v,q,x⟩ := combine_spec hl hr
  have a : valid (shift k (combine l r)) k := by simpa using adjust v k
  refine ⟨a,?_,?_,?_⟩
  · simp only [removeMin,size,(shift_spec k 0 (combine l r)).2.2,q]
  · intro t
    simp only [removeMin,keys,(shift_spec k t (combine l r)).1,x]
  simpa using min_key a 0

theorem pop_comparisons {k b : ℤ} {i n : ℕ} {l r : Heap}
    (h : valid (node k i n l r) b) :
    (meld (rank l+rank r) l r).2 ≤ 2*(size (node k i n l r)).log2 := by
  have q := comparisons h.2.1 h.2.2.1
  have mono {x y : ℕ} (le : x ≤ y) : x.log2 ≤ y.log2 := by
    by_cases eq : x = 0
    · simp [eq]
    exact (Nat.le_log2 (by omega)).mpr (((Nat.le_log2 eq).mp le_rfl).trans le)
  rw [two_mul]
  unfold size
  exact q.trans (Nat.add_le_add (mono (by omega)) (mono (by omega)))

end Papers.Graph.Queue
