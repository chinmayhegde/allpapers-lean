import Papers.Tree.Main

open Filter Set
open scoped Topology
noncomputable section
namespace Papers.Tree
open Forest

/-- A decision for each visited node. A skipped node has no selected
descendants. The root of FindSolution is kept separately. -/
inductive Mask
  | nil
  | skip (siblings : Mask)
  | take (children siblings : Mask)

def trace (l : ℝ) : Forest → Mask
  | empty => .nil
  | node w c s => if 0 < raw w c l then .take (trace l c) (trace l s) else .skip (trace l s)

/-- Competitors may skip profitable nodes. Taking a non-root requires
positive clipped surplus, exactly the restriction in Lemma 4. -/
inductive Eligible (l : ℝ) : Forest → Mask → ℝ → ℕ → Prop
  | nil : Eligible l empty .nil 0 0
  | skip {w c s t a n} : Eligible l s t a n → Eligible l (node w c s) (.skip t) a n
  | take {w c s u t a b n m} : 0 < raw w c l →
      Eligible l c u a n → Eligible l s t b m →
      Eligible l (node w c s) (.take u t) (w+a+b) (1+n+m)

variable {l w a b : ℝ} {f c : Forest} {n m : ℕ} {t : Mask}

theorem Eligible.feasible (h : Eligible l f t a n) : Feasible f a n := by
  induction h with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | take _ _ _ i j => exact .take i j

theorem trace_spec (l : ℝ) (f : Forest) : Eligible l f (trace l f) (pick l f).1 (pick l f).2 := by
  induction f with
  | empty => exact .nil
  | node w c s i j =>
    rw [trace,pick]
    split
    · exact .take (by assumption) i j
    · exact .skip j

theorem Eligible.unique (h : Eligible l f t a n) (eq : a-l*n = value l f) :
    t = trace l f ∧ a = (pick l f).1 ∧ n = (pick l f).2 := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @skip w c s t a n h ih =>
    rw [value] at eq
    have u := optimal h.feasible l
    have z : ¬0 < raw w c l := by
      unfold raw
      linarith only [eq,u,le_max_right (0:ℝ) (w-l+value l c)]
    obtain ⟨rfl,rfl,rfl⟩ := ih (by linarith only [eq,u,le_max_left (0:ℝ) (w-l+value l c)])
    simp [trace,pick,z]
  | @take w c s u t a b n m pos i j hi hj =>
    rw [value,max_eq_right (show 0 ≤ w-l+value l c from pos.le)] at eq
    push_cast at eq
    obtain ⟨rfl,rfl,rfl⟩ := hi (by linarith only [eq,optimal i.feasible l,optimal j.feasible l])
    obtain ⟨rfl,rfl,rfl⟩ := hj (by linarith only [eq,optimal i.feasible l,optimal j.feasible l])
    simp [trace,pick,pos]

/-- si and ci count the mandatory root even at and above its threshold. -/
def gain (w : ℝ) (c : Forest) (l : ℝ) := w + (pick l c).1
def count (c : Forest) (l : ℝ) := 1 + (pick l c).2

theorem forced_score (w : ℝ) (c : Forest) (l : ℝ) :
    gain w c l - l * count c l = raw w c l := by
  unfold gain count raw
  push_cast
  linarith only [(pick_spec l c).2]

theorem forced_opt (w l : ℝ) (h : Feasible c a n) :
    w+a-l*((1+n : ℕ):ℝ) ≤ gain w c l-l*count c l := by
  rw [forced_score]
  unfold raw
  push_cast
  linarith only [optimal h l]

theorem lemma4 (h : Eligible l c t a n)
    (best : ∀ t' a' n', Eligible l c t' a' n' →
      w+a'-l*((1+n' : ℕ):ℝ) ≤ w+a-l*((1+n : ℕ):ℝ)) :
    t = trace l c ∧ w+a = gain w c l ∧ 1+n = count c l := by
  have b := best _ _ _ (trace_spec l c)
  push_cast at b
  obtain ⟨rfl,rfl,rfl⟩ := h.unique (by
    linarith only [optimal h.feasible l,(pick_spec l c).2,b])
  exact ⟨rfl,rfl,rfl⟩

/-- Lemma 8 at every price. E is the total p-energy including the root. -/
theorem findSolution (E w l : ℝ) (c : Forest) :
    Eligible l c (trace l c) (pick l c).1 (pick l c).2 ∧
    ∀ a n, Feasible c a n →
      E - gain w c l + l * count c l ≤ E - (w+a) + l * ((1+n : ℕ):ℝ) := by
  exact ⟨trace_spec _ _,fun _ _ h => by linarith only [forced_opt w l h]⟩

/-- A leaf disproves the asserted equality of discontinuity sets in
Lemma 3. Its clipped value has a corner but its forced contribution
and size are constant, including at the corner. -/
theorem leaf (w : ℝ) : threshold w empty = w ∧
    (∀ l, gain w empty l = w ∧ count empty l = 1) ∧
    Continuous (gain w empty) ∧ Continuous (count empty) := by
  have e := zero_price w empty
  simp [raw,value] at e
  have g : gain w empty = fun _ => w := by funext; simp [gain,pick]
  have k : count empty = fun _ => 1 := by funext; simp [count,pick]
  rw [g,k]
  exact ⟨by linarith,fun _ => ⟨rfl,rfl⟩,continuous_const,continuous_const⟩

end Papers.Tree
