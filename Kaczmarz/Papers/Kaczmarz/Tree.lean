import Papers.Core

/-! Local convex pooling as a weighted sum over all root-to-leaf paths. -/
noncomputable section
namespace Papers.Kaczmarz

inductive Tree (ι : Type) where
  | leaf (v : ι)
  | fork (v : ι) {n : ℕ} (w : Fin n → ℝ) (pos : ∀ i, 0 ≤ w i)
      (total : ∑ i, w i = 1) (child : Fin n → Tree ι)

namespace Tree
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Leaves : Tree ι → Type
  | leaf _ => Unit
  | fork _ _ _ _ t => Σ i, Leaves (t i)

instance leavesFinite (T : Tree ι) : Fintype T.Leaves := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | fork _ _ _ _ _ ih =>
    rw [Leaves]
    infer_instance

def path : (T : Tree ι) → T.Leaves → List ι
  | leaf v, _ => [v]
  | fork v _ _ _ t, ⟨i,l⟩ => v :: path (t i) l

def weight : (T : Tree ι) → T.Leaves → ℝ
  | leaf _, _ => 1
  | fork _ w _ _ t, ⟨i,l⟩ => w i * weight (t i) l

theorem weight_nonneg (T : Tree ι) (l : T.Leaves) : 0 ≤ T.weight l := by
  induction T with
  | leaf => exact zero_le_one
  | fork v w hp ht t ih =>
    obtain ⟨i,l⟩ := l
    exact mul_nonneg (hp i) (ih i l)

theorem weight_sum (T : Tree ι) : ∑ l, T.weight l = 1 := by
  induction T with
  | leaf =>
    change (∑ _ : Unit, (1:ℝ)) = _
    simp
  | @fork v n w hp ht t ih =>
    change (∑ l : Σ i, (t i).Leaves, w l.1 * (t l.1).weight l.2) = _
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact ht

def pool (u : ι → E) : Tree ι → E
  | leaf v => u v
  | fork _ w _ _ t => ∑ i, w i • pool u (t i)

def endpoint : (T : Tree ι) → T.Leaves → ι
  | leaf v, _ => v
  | fork _ _ _ _ t, ⟨i,l⟩ => endpoint (t i) l

theorem lemma1 (T : Tree ι) (u : ι → E) :
    pool u T = ∑ l, T.weight l • u (T.endpoint l) := by
  induction T with
  | leaf v =>
    change u v = ∑ _ : Unit, (1:ℝ) • u v
    simp
  | @fork v n w hp ht t ih =>
    change (∑ i, w i • pool u (t i)) = ∑ l : Σ i, (t i).Leaves,
      (w l.1 * (t l.1).weight l.2) • u ((t l.1).endpoint l.2)
    rw [Fintype.sum_sigma]
    simp_rw [ih, Finset.smul_sum, mul_smul]

/-- Apply the local step on the way down, then add the pooling error on the way up. -/
def run (A : ι → E → E) (δ : ι → E) : Tree ι → E → E
  | leaf v, x => A v x + δ v
  | fork v w _ _ t, x => (∑ i, w i • run A δ (t i) (A v x)) + δ v

def along (A : ι → E → E) (δ : ι → E) : List ι → E → E
  | [], x => x
  | v::p, x => along A δ p (A v x) + δ v

theorem unroll (T : Tree ι) (A : ι → E → E) (δ : ι → E) (x : E) :
    run A δ T x = ∑ l, T.weight l • along A δ (T.path l) x := by
  induction T generalizing x with
  | leaf v =>
    change A v x + δ v = ∑ _ : Unit, (1:ℝ) • (A v x + δ v)
    simp
  | @fork v n w hp ht t ih =>
    change (∑ i, w i • run A δ (t i) (A v x)) + δ v =
      ∑ l : Σ i, (t i).Leaves, (w l.1 * (t l.1).weight l.2) •
        (along A δ ((t l.1).path l.2) (A v x) + δ v)
    rw [Fintype.sum_sigma]
    simp_rw [ih, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
      weight_sum, mul_one, ht, one_smul, Finset.smul_sum, mul_smul]
end Tree
end Papers.Kaczmarz
