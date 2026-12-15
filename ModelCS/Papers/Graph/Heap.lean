import Papers.Graph.Events
namespace Papers.Graph.Queue

/-- The root key is absolute. Child keys are stored relative to the
parent. An identifier distinguishes equal-priority notifications. -/
inductive Heap where
  | nil
  | node (key : ℤ) (id rank : ℕ) (left right : Heap)
open Heap

def rank : Heap → ℕ
  | nil => 0
  | node _ _ r _ _ => r

def size : Heap → ℕ
  | nil => 0
  | node _ _ _ l r => size l + size r + 1

def valid : Heap → ℤ → Prop
  | nil, _ => True
  | node k _ n l r, b =>
    b ≤ k ∧ valid l 0 ∧ valid r 0 ∧ rank r ≤ rank l ∧ n = rank r + 1

def keys (b : ℤ) : Heap → Multiset (ℤ × ℕ)
  | nil => 0
  | node k i _ l r => {(b+k,i)} + (keys (b+k) l + keys (b+k) r)

def shift (x : ℤ) : Heap → Heap
  | nil => nil
  | node k i n l r => node (k+x) i n l r

theorem shift_spec (x b : ℤ) (a : Heap) :
    keys b (shift x a) = keys (b+x) a ∧ rank (shift x a) = rank a ∧
    size (shift x a) = size a := by
  cases a with
  | nil => simp [keys,shift,rank,size]
  | node k i n l r =>
    simp [shift,keys,rank,size,show b+(k+x) = b+x+k by omega]

theorem min_key {a : Heap} {b : ℤ} (h : valid a b) (t : ℤ) :
    ∀ z ∈ keys t a, t+b ≤ z.1 := by
  induction a generalizing b t with
  | nil => simp [keys]
  | node k i n l r ih jh =>
    obtain ⟨hb,hl,hr,_⟩ := h
    intro z hz
    simp only [keys,Multiset.mem_add,Multiset.mem_singleton] at hz
    rcases hz with rfl|h'|h'
    · simp [hb]
    · have := ih hl (t+k) z h'; omega
    · have := jh hr (t+k) z h'; omega

theorem exponential {a : Heap} {b : ℤ} (h : valid a b) :
    2 ^ rank a ≤ size a + 1 := by
  induction a generalizing b with
  | nil => simp [rank,size]
  | node k i n l r ih jh =>
    obtain ⟨_,hl,hr,le,rfl⟩ := h
    change 2 ^ (rank r + 1) ≤ size l + size r + 1 + 1
    rw [pow_succ]
    have t := (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans (ih hl)
    have s := jh hr
    omega

theorem rank_log {a : Heap} {b : ℤ} (h : valid a b) :
    rank a ≤ (size a + 1).log2 :=
  (Nat.le_log2 (by omega)).mpr (exponential h)

def balance (k : ℤ) (i : ℕ) (l r : Heap) : Heap :=
  if rank r ≤ rank l then node k i (rank r+1) l r else node k i (rank l+1) r l

theorem balance_spec {k b : ℤ} {l r : Heap} (i : ℕ) (h : b ≤ k)
    (hl : valid l 0) (hr : valid r 0) :
    valid (balance k i l r) b ∧ size (balance k i l r) = size l + size r + 1 ∧
    ∀ t, keys t (balance k i l r) = {(t+k,i)} + (keys (t+k) l + keys (t+k) r) := by
  unfold balance
  split
  next le => exact ⟨⟨h,hl,hr,le,rfl⟩,rfl,fun _ => rfl⟩
  next le =>
    refine ⟨⟨h,hr,hl,le_of_not_ge le,rfl⟩,by simp [size,add_comm],?_⟩
    intro t; simp [keys,add_comm]

/-- Fuel is the sum of the two stored ranks. The fallback is unreachable
on valid inputs. Count comparisons in the second output. -/
def meld : ℕ → Heap → Heap → Heap × ℕ
  | _, nil, a => (a,0)
  | _, a, nil => (a,0)
  | 0, node .., node .. => (nil,0)
  | n+1, a@(node k i _ l r), d@(node q j _ s u) =>
    if k ≤ q then
      let z := meld n r (shift (-k) d)
      (balance k i l z.1,z.2+1)
    else
      let z := meld n (shift (-q) a) u
      (balance q j s z.1,z.2+1)

theorem meld_spec (n : ℕ) (a d : Heap) (b : ℤ) (ha : valid a b) (hd : valid d b)
    (fuel : rank a + rank d ≤ n) :
    let z := meld n a d
    valid z.1 b ∧ size z.1 = size a + size d ∧ z.2 ≤ n ∧
    ∀ t, keys t z.1 = keys t a + keys t d := by
  induction n generalizing a d b with
  | zero =>
    cases a <;> cases d <;> simp_all [meld,keys,size,rank,valid]
  | succ n ih =>
    cases a with
    | nil => simp [meld,size,keys,hd]
    | node k i m l r =>
      cases d with
      | nil => simp [meld,size,keys,ha]
      | node q j p s u =>
        obtain ⟨hk,hl,hr,lr,rfl⟩ := ha
        obtain ⟨hq,hs,hu,su,rfl⟩ := hd
        simp only [rank] at fuel
        rw [meld]
        split
        next le =>
          let D := node q j (rank u+1) s u
          have hD : valid (shift (-k) D) 0 := ⟨by omega,hs,hu,su,rfl⟩
          obtain ⟨vh,sh,ch,kh⟩ := ih r (shift (-k) D) 0 hr hD
            (by simp only [D,shift,rank]; omega)
          obtain ⟨v,w,f⟩ := balance_spec i hk hl vh
          refine ⟨v,?_,by exact Nat.succ_le_succ ch,?_⟩
          · dsimp only; rw [w,sh,(shift_spec (-k) 0 D).2.2]; unfold D; simp only [size]; omega
          intro t
          dsimp only
          rw [f,kh,(shift_spec (-k) (t+k) D).1,show t+k + -k = t by omega]
          change _ = ({(t+k,i)} + (keys (t+k) l + keys (t+k) r)) + keys t D
          ac_rfl
        next le =>
          let A := node k i (rank r+1) l r
          have hA : valid (shift (-q) A) 0 := ⟨by omega,hl,hr,lr,rfl⟩
          obtain ⟨vh,sh,ch,kh⟩ := ih (shift (-q) A) u 0 hA hu
            (by simp only [A,shift,rank]; omega)
          obtain ⟨v,w,f⟩ := balance_spec j hq hs vh
          refine ⟨v,?_,by exact Nat.succ_le_succ ch,?_⟩
          · dsimp only; rw [w,sh,(shift_spec (-q) 0 A).2.2]; unfold A; simp only [size]; omega
          intro t
          dsimp only
          rw [f,kh,(shift_spec (-q) (t+q) A).1,show t+q + -q = t by omega]
          change _ = keys t A + ({(t+q,j)} + (keys (t+q) s + keys (t+q) u))
          ac_rfl

theorem comparisons {a d : Heap} {b : ℤ} (ha : valid a b) (hd : valid d b) :
    (meld (rank a + rank d) a d).2 ≤ (size a+1).log2 + (size d+1).log2 :=
  (meld_spec _ _ _ _ ha hd le_rfl).2.2.1.trans (Nat.add_le_add (rank_log ha) (rank_log hd))
end Papers.Graph.Queue
