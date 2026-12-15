import Papers.Graph.Growth.Complexity
namespace Papers.Graph.Growth
noncomputable section

/-- Each midpoint evaluation is recorded, even if it repeats an earlier query. -/
def measured (test : ℝ → Bool) : ℕ → ℝ → ℝ → (ℝ × ℝ) × List ℝ
  | 0,a,b => ((a,b),[])
  | n+1,a,b =>
    let m := (a+b)/2
    let z := if test m then measured test n m b else measured test n a m
    (z.1,m::z.2)

theorem measured_spec (test : ℝ → Bool) (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let z := measured test n a b
    z.1 = halve test n a b ∧ z.2.length = n ∧
    0 ≤ z.1.1 ∧ 0 ≤ z.1.2 ∧ ∀ x ∈ z.2, 0 ≤ x := by
  induction n generalizing a b with
  | zero => simp [measured,halve,ha,hb]
  | succ n ih =>
    have hm : 0 ≤ (a+b)/2 := by positivity
    simp only [measured,halve]
    split
    · obtain ⟨e,len,l,r,pos⟩ := ih _ _ hm hb
      exact ⟨e,by simp [len],l,r,by simpa using And.intro hm pos⟩
    obtain ⟨e,len,l,r,pos⟩ := ih _ _ ha hm
    exact ⟨e,by simp [len],l,r,by simpa using And.intro hm pos⟩

abbrev Queries := List (ℝ × ℝ)
def legal (L : Queries) := ∀ x ∈ L, 0 ≤ x.1 ∧ 0 ≤ x.2

variable {α : Type}
def recordHead (I : Instance α) (gw : ℝ → ℝ → α) (trim : α → α) (n : ℕ) : α × Queries :=
  let b := 2/I.gap
  let test := fun x => decide (I.cost (gw 1 x) ≤ 2)
  if test b then (trim (gw 1 b),[(1,b)])
  else
    let z := measured test n 0 b
    (prefer I (trim (gw 1 z.1.1)) (trim (gw 1 z.1.2)),
      (b::(z.2 ++ [z.1.1,z.1.2])).map (fun x => (1,x)))

def recordTail (I : Instance α) (gw : ℝ → ℝ → α) (n : ℕ) : α × Queries :=
  let a := I.gap/2
  let b := 4*I.total
  let test := fun x => decide (5/2 < I.cost (gw x 1))
  if test a then
    let z := measured test n a b
    (gw z.1.2 1,(a::(z.2 ++ [z.1.2])).map (fun x => (x,1)))
  else (gw a 1,[(a,1)])

theorem record_head (I : Instance α) (gw : ℝ → ℝ → α) (trim : α → α) (n : ℕ) :
    let z := recordHead I gw trim n
    z.1 = headSearch I gw trim n ∧ z.2.length ≤ n+3 ∧ legal z.2 := by
  have hp := I.positive
  have hb : 0 ≤ 2/I.gap := by positivity
  let test := fun x => decide (I.cost (gw 1 x) ≤ 2)
  obtain ⟨eq,len,l,r,pos⟩ := measured_spec test n _ _ le_rfl hb
  unfold test at *
  simp only [recordHead,headSearch]
  split
  · simp [legal,hb]
  refine ⟨by rw [eq],by simp [len],?_⟩
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hu
  exact ⟨by norm_num,by rcases hu with rfl|h|rfl|rfl; exact hb; exact pos _ h; exact l; exact r⟩

theorem record_tail (I : Instance α) (gw : ℝ → ℝ → α) (n : ℕ) :
    let z := recordTail I gw n
    z.1 = tailSearch I gw n ∧ z.2.length ≤ n+3 ∧ legal z.2 := by
  have hp := I.positive
  have ht := hp.trans_le I.range
  have ha : 0 ≤ I.gap/2 := by positivity
  have hb : 0 ≤ 4*I.total := by positivity
  let test := fun x => decide (5/2 < I.cost (gw x 1))
  obtain ⟨eq,len,_,r,pos⟩ := measured_spec test n _ _ ha hb
  unfold test at *
  simp only [recordTail,tailSearch]
  split
  · refine ⟨by rw [eq],by simp [len],?_⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hu
    exact ⟨by rcases hu with rfl|h|rfl; exact ha; exact pos _ h; exact r,by norm_num⟩
  simp [legal,ha]

end
end Papers.Graph.Growth
