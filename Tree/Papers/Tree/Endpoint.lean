import Papers.Tree.Reconstruct

noncomputable section
namespace Papers.Tree.Endpoint
open Forest

/-- A perfect binary tree with weights 3 at the root, 2 and 1 at the leaves. -/
def kids := node 2 empty (node 1 empty empty)

theorem leaf_price (w : ℝ) : threshold w empty = w := (leaf w).1

theorem root_price : threshold 3 kids = 3 := by
  apply (raw_strict 3 kids).injective
  rw [zero_price]
  norm_num [raw,kids,value]

theorem three_prices : breaks (node 3 kids empty) = ({3,2,1} : Finset ℝ) := by
  rw [breaks,root_price]
  simp [kids,breaks,leaf_price]

theorem count_one : count kids 1 = 2 := by norm_num [count,kids,pick,raw,value]

/-- Algorithm 3 starts at n, omitting the n+1 sentinel. The last genuine
row has price 1 and fits the budget for k=3 and c=2. At p=1 its omitted
mass 1 exceeds twice the optimal omitted mass 0. -/
theorem missed_endpoint {rows : List (ℝ × ℕ)} (run : Sweep 3 kids rows) :
    (1,2) ∈ rows ∧ (∀ t r, (t,r) ∈ rows → 1 ≤ t) ∧
    count kids 1 ≤ 2*3 ∧ Feasible kids 3 2 ∧
    2*(total kids - 3) < total kids - (pick 1 kids).1 ∧
    total kids - (pick 0 kids).1 = 0 := by
  refine ⟨(output run _ _).mpr ⟨by rw [three_prices]; simp,count_one.symm⟩,
    ?_,by rw [count_one]; decide,?_,?_,?_⟩
  · intro t r h
    have a := ((output run _ _).mp h).1
    rw [three_prices] at a
    simp at a
    rcases a with rfl|rfl|rfl <;> norm_num
  · have b : Feasible kids (2+0+(1+0+0)) (1+0+(1+0+0)) := .take .nil (.take .nil .nil)
    norm_num at b
    exact b
  · norm_num [kids,total,pick,raw,value]
  · norm_num [kids,total,pick,raw,value]

end Papers.Tree.Endpoint
