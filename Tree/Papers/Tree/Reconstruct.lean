import Papers.Tree.Rows
import Papers.Tree.Corners

noncomputable section
namespace Papers.Tree
open Forest Filter

/-- Algorithm 3, fusing CalculateB and FindSupport. The visit count
includes empty pointers. At a zero surplus we discard the entire branch. -/
def solve (l : ℝ) : Forest → ℝ × Mask × ℕ
  | empty => (0,.nil,1)
  | node w c s =>
    let a := solve l c
    let b := solve l s
    let z := w-l+a.1
    (max 0 z + b.1, if 0 < z then .take a.2.1 b.2.1 else .skip b.2.1,1+a.2.2+b.2.2)

theorem solve_spec (l : ℝ) (f : Forest) :
    solve l f = (value l f,trace l f,2*nodes f+1) := by
  induction f with
  | empty => rfl
  | node w c s i j =>
    simp only [solve,value,trace,raw,nodes,i,j,Prod.mk.injEq]
    exact ⟨trivial,trivial,by omega⟩

theorem interval_pick {w l t : ℝ} {c : Forest} {rows : List (ℝ × ℕ)}
    (run : Sweep w c rows) (tl : t ≤ l)
    (gap : ∀ p n, (p,n) ∈ Table w c rows → t < p → l < p) :
    pick t c = pick l c := by
  apply constant_on c tl
  intro p hp
  exact gap p _ ((table_spec run _ _).mpr ⟨by simp [grid,breaks,hp],rfl⟩)

/-- Lemma 8. The root is always returned, with this mask for its children.
Each selected row gives the actual count on its entire half-open interval. -/
theorem lemma8 {w l t : ℝ} {c : Forest} {rows : List (ℝ × ℕ)} {r : ℕ}
    (run : Sweep w c rows) (row : (t,r) ∈ Table w c rows) (tl : t ≤ l)
    (gap : ∀ p n, (p,n) ∈ Table w c rows → t < p → l < p) :
    (solve t c).2.2 = 2*nodes c+1 ∧
    Eligible t c (solve t c).2.1 (pick t c).1 (pick t c).2 ∧
    w+(pick t c).1 = gain w c l ∧ 1+(pick t c).2 = r ∧ r = count c l ∧
    ∀ a n, Feasible c a n →
      total c - (pick t c).1 + t*r ≤ total c - a + t*((1+n : ℕ):ℝ) := by
  have e := interval_pick run tl gap
  have eq := ((table_spec run t r).mp row).2
  rw [solve_spec,eq]
  refine ⟨rfl,trace_spec _ _,by rw [e]; rfl,rfl,by unfold count; rw [e],?_⟩
  intro a n h
  have b := forced_opt 0 t h
  unfold gain at b
  linarith only [b]

/-- The clipped value at a node is distinct from its forced score.
Together with piece and corners this gives the exact corner recursion. -/
theorem lemma2 (w : ℝ) (c : Forest) :
    let f := node w c empty
    let g := threshold w c
    (∀ l ≥ g, value l f = 0) ∧
    (∀ l r, l < r → r ≤ g → value r f < value l f) ∧
    (∀ t, (¬ ∃ a b : ℝ, ∀ᶠ r in nhds t, value r f = a-r*b) ↔
      t = g ∨ t ∈ visible c ∧ t < g) := by
  dsimp only
  have repr (l : ℝ) : value l (node w c empty) = max 0 (raw w c l) := by
    simp [raw,value]
  refine ⟨?_,?_,?_⟩
  · intro l h
    rw [repr,max_eq_left]
    exact ((raw_strict w c).antitone h).trans_eq (zero_price w c)
  · intro l r lr h
    have pos := (zero_price w c).symm.le.trans ((raw_strict w c).antitone h)
    rw [repr,repr,max_eq_right pos]
    exact ((raw_strict w c) lr).trans_le (le_max_right _ _)
  intro t
  rw [← corners]
  simp [visible]

end Papers.Tree
