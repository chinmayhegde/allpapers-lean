import Papers.Graph.Search

namespace Papers.Graph.Dual
noncomputable section

/-- One contraction of the output forest at a growth stage. The active
vertices missing from the output are counted separately. -/
structure Quotient (active g : ℕ) where
  used : ℕ
  off : ℕ
  absent : ℕ
  degree : Fin off → ℕ
  crosses : ℕ
  partition : used+absent = active
  handshake : crosses + ∑ i, degree i + 2*g = 2*(used+off)
  pruned : ∀ i, 2 ≤ degree i

theorem lemma21 {a g : ℕ} (q : Quotient a g) :
    q.crosses + 2*q.absent + 2*g ≤ 2*a := by
  have h : 2*q.off ≤ ∑ i, q.degree i := by
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => q.pruned i)
  have hp := q.partition
  have hh := q.handshake
  omega

/-- For the comparison forest, each active cluster either pays an
edge cut, is disjoint from the forest, or contains an entire component.
Distinct disjoint clusters in the last class use distinct components. -/
structure Comparison (active g : ℕ) where
  crossed : ℕ
  absent : ℕ
  inside : ℕ
  incidence : Fin crossed → ℕ
  hit : ∀ i, 1 ≤ incidence i
  split : crossed+absent+inside = active
  component : Fin inside → Fin g
  unique : Function.Injective component

theorem lemma24_stage {a g : ℕ} (q : Comparison a g) :
    a ≤ (∑ i, q.incidence i) + q.absent + g := by
  have cnt : q.inside ≤ g := by simpa using Fintype.card_le_of_injective q.component q.unique
  have h : q.crossed ≤ ∑ i, q.incidence i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => q.hit i)
  have hh := q.split
  omega

structure Round (g : ℕ) where
  active : ℕ
  duration : ℝ
  positive : 0 ≤ duration
  out : Quotient active g

variable {g : ℕ} {α : Type} {I : Instance α} {a b : ℝ} {f : α}

def credit (r : Round g) := r.duration*((r.active:ℝ)-g)
def edge (r : Round g) := r.duration*r.out.crosses
def lost (r : Round g) := r.duration*r.out.absent

theorem lemma22 (r : Round g) : edge r + 2*lost r ≤ 2*credit r := by
  have h : (r.out.crosses:ℝ)+2*r.out.absent+2*g ≤ 2*r.active := by
    exact_mod_cast lemma21 r.out
  unfold edge lost credit
  linarith only [mul_le_mul_of_nonneg_left h r.positive]

def compareEdge (r : Round g) (q : Comparison r.active g) :=
  r.duration*((∑ i, q.incidence i : ℕ):ℝ)

def compareLost (r : Round g) (q : Comparison r.active g) := r.duration*q.absent

theorem weak (r : Round g) (q : Comparison r.active g) :
    credit r ≤ compareEdge r q + compareLost r q := by
  have h : (r.active:ℝ) ≤ ((∑ i, q.incidence i : ℕ):ℝ) + q.absent + g := by
    exact_mod_cast lemma24_stage q
  unfold credit compareEdge compareLost
  linarith only [mul_le_mul_of_nonneg_left h r.positive]

/-- A certificate supplies the tight-edge accounting and the paid omitted
components. The comparison side supplies dual feasibility, separately for
edges and omitted vertices. No approximation factor occurs in the fields. -/
structure Certificate (I : Instance α) (a b : ℝ) (f : α) (g : ℕ) where
  n : ℕ
  step : Fin n → Round g
  rival : ∀ _x : α, ∀ i, Comparison (step i).active g
  tight : a*I.cost f = ∑ i, edge (step i)
  paid : b*(I.total-I.prize f) ≤ ∑ i, lost (step i)
  edgeDual : ∀ x, ∑ i, compareEdge (step i) (rival x i) ≤ a*I.cost x
  nodeDual : ∀ x, ∑ i, compareLost (step i) (rival x i) ≤ b*(I.total-I.prize x)

theorem lemma23 (c : Certificate I a b f g) (s : Finset (Fin c.n)) :
    (∑ i ∈ s, edge (c.step i)) + 2*(∑ i ∈ s, lost (c.step i)) ≤
      2*∑ i ∈ s, credit (c.step i) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => lemma22 _)

theorem lemma24 (c : Certificate I a b f g) (x : α) :
    (∑ i, credit (c.step i)) ≤ a*I.cost x + b*(I.total-I.prize x) := by
  apply le_trans _ (add_le_add (c.edgeDual x) (c.nodeDual x))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => weak _ _)

theorem theorem25 (c : Certificate I a b f g) (x : α) :
    a*I.cost f+2*b*(I.total-I.prize f) ≤ 2*a*I.cost x+2*b*(I.total-I.prize x) := by
  linarith only [c.tight,c.paid,lemma23 c Finset.univ,lemma24 c x]

theorem oracle {gw : ℝ → ℝ → α}
    (cert : ∀ a b, 0 ≤ a → 0 ≤ b → Certificate I a b (gw a b) g) : GW I gw :=
  fun a b ha hb => theorem25 (cert a b ha hb)
end
end Papers.Graph.Dual
