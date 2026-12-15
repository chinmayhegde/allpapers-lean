import Papers.Graph.Dual
import Papers.Graph.Forest

namespace Papers.Graph.Cuts
noncomputable section
variable {ι : Type} [DecidableEq ι] {n g k : ℕ} {B a b : ℝ}
  {G : Network ι}

/-- The active moats at each growth stage are disjoint. -/
structure History (ι : Type) [DecidableEq ι] (n : ℕ) where
  live : Fin n → Finset (Finset ι)
  single : ∀ i v C D, C ∈ live i → D ∈ live i → v ∈ C → v ∈ D → C = D
  time : Fin n → ℝ
  pos : ∀ i, 0 ≤ time i

variable (h : History ι n)

def touched (i : Fin n) (S : Finset ι) :=
  (h.live i).filter fun C => ¬Disjoint C S

def cuts (i : Fin n) (u v : ι) :=
  (h.live i).filter fun C => (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)

theorem root_step (i : Fin n) (S : Finset ι) (v : ι) :
    (touched h i (insert v S)).card ≤ (touched h i S).card + 1 := by
  let A := (h.live i).filter fun C => v ∈ C
  have small : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro C hc D hd
    obtain ⟨c,p⟩ := Finset.mem_filter.mp hc
    obtain ⟨d,q⟩ := Finset.mem_filter.mp hd
    exact h.single i v C D c d p q
  apply le_trans _ (Nat.add_le_add_left small _)
  apply le_trans _ (Finset.card_union_le _ A)
  apply Finset.card_le_card
  intro C hc
  obtain ⟨c,z⟩ := Finset.mem_filter.mp hc
  obtain ⟨w,hw,p⟩ := Finset.not_disjoint_iff.mp z
  rcases Finset.mem_insert.mp p with rfl|p
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨c,hw⟩)
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨c,Finset.not_disjoint_iff.mpr ⟨w,hw,p⟩⟩)

theorem link_step (i : Fin n) {S : Finset ι} {u : ι} (hu : u ∈ S) (v : ι) :
    (touched h i (insert v S)).card ≤ (touched h i S).card + (cuts h i u v).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro C hc
  obtain ⟨c,z⟩ := Finset.mem_filter.mp hc
  by_cases p : Disjoint C S
  · obtain ⟨w,hw,q⟩ := Finset.not_disjoint_iff.mp z
    have eq : w = v := (Finset.mem_insert.mp q).resolve_right (Finset.disjoint_left.mp p hw)
    subst w
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨c,.inr ⟨hw,fun hh => Finset.disjoint_left.mp p hh hu⟩⟩)
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨c,p⟩)

def load (x : Fin n → ℝ) := ∑ i, h.time i * x i
def price (u v : ι) := load h fun i => (cuts h i u v).card
def seen (S : Finset ι) := load h fun i => (touched h i S).card
def elapsed := ∑ i, h.time i
def bill (a B : ℝ) (k : ℕ) (j : ℕ) (w : ℝ) := a*((w/B+j/(k:ℝ))/2)

def Feasible (G : Network ι) (a B : ℝ) (k : ℕ) :=
  ∀ u v c, G u v c → 0 ≤ c → price h u v ≤ bill a B k 1 c

theorem comparison (ok : Feasible h G a B k) {S : Finset ι} {r j : ℕ} {w : ℝ}
    (f : Spans G S r j w) :
    seen h S ≤ elapsed h * r + bill a B k j w := by
  induction f with
  | empty => simp [seen,load,touched,bill]
  | @root S r j w v _ _ ih =>
    have step : seen h (insert v S) ≤ seen h S + elapsed h := by
      unfold seen load elapsed
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have z : ((touched h i (insert v S)).card : ℝ) ≤ (touched h i S).card + 1 := by
        exact_mod_cast root_step h i S v
      simpa [mul_add] using mul_le_mul_of_nonneg_left z (h.pos i)
    push_cast
    linarith
  | @link S r j w u v c _ hu _ e hc ih =>
    have step : seen h (insert v S) ≤ seen h S + price h u v := by
      unfold seen price load
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have z : ((touched h i (insert v S)).card : ℝ) ≤
          (touched h i S).card + (cuts h i u v).card := by exact_mod_cast link_step h i hu v
      simpa [mul_add] using mul_le_mul_of_nonneg_left z (h.pos i)
    have bound := ok u v c e hc
    unfold bill at *
    push_cast at *
    rw [add_div w c,add_div (j:ℝ) 1]
    linarith only [step,ih,bound]

def excluded (S : Finset ι) := load h fun i => ((h.live i).card : ℝ) - (touched h i S).card
def earned (g : ℕ) := load h fun i => ((h.live i).card : ℝ) - g

theorem balance (S : Finset ι) (g : ℕ) :
    earned h g = seen h S + excluded h S - elapsed h * g := by
  unfold earned seen excluded elapsed load
  rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem lower (ok : Feasible h G a B k) (f : Forest G g) :
    earned h g ≤ a * charge k B f + excluded h f.vertices := by
  have h1 := comparison h ok f.valid
  have z : 0 ≤ elapsed h := Finset.sum_nonneg (fun i _ => h.pos i)
  have h2 := mul_le_mul_of_nonneg_left (show (f.roots:ℝ) ≤ g by exact_mod_cast f.limit) z
  unfold bill at h1
  unfold charge
  linarith only [h1,h2,balance h f.vertices g]

/-- Actual selected edges, with tightness checked per edge. The vector
counts incidences with active moats, including edges cut on both ends. -/
inductive Tight (G : Network ι) (a B : ℝ) (k : ℕ) :
    Finset ι → ℕ → ℕ → ℝ → (Fin n → ℕ) → Prop
  | empty : Tight G a B k ∅ 0 0 0 0
  | root {S r j w x v} : Tight G a B k S r j w x → v ∉ S →
      Tight G a B k (insert v S) (r+1) j w x
  | link {S r j w x u v c} : Tight G a B k S r j w x → u ∈ S → v ∉ S →
      G u v c → 0 ≤ c → price h u v = bill a B k 1 c →
      Tight G a B k (insert v S) r (j+1) (w+c) (fun i => x i + (cuts h i u v).card)

theorem tight_sum {S : Finset ι} {r j : ℕ} {w : ℝ} {x : Fin n → ℕ}
    (t : Tight h G a B k S r j w x) :
    bill a B k j w = load h (fun i => x i) := by
  induction t with
  | empty => simp [load,bill]
  | root _ _ ih => exact ih
  | @link S r j w x u v c _ _ _ _ _ eq ih =>
    rw [show bill a B k (j+1) (w+c) = bill a B k j w + bill a B k 1 c by
      unfold bill; push_cast; ring,ih,← eq]
    simp [load,price,mul_add,Finset.sum_add_distrib]

/-- Numerical representation of the pruned contraction. Only output
degrees are required. Comparison forests do not need a contraction. -/
structure Pruned (f : Forest G g) (a B : ℝ) (k : ℕ) where
  q : ∀ i, Dual.Quotient (h.live i).card g
  hits : ∀ i, (q i).used = (touched h i f.vertices).card
  tight : Tight h G a B k f.vertices f.roots f.edges f.weight (fun i => (q i).crosses)

theorem upper {f : Forest G g} (t : Pruned h f a B k) :
    a*charge k B f + 2*excluded h f.vertices ≤ 2*earned h g := by
  have eq : a*charge k B f = load h (fun i => (t.q i).crosses) := tight_sum h t.tight
  rw [eq]
  unfold earned excluded load
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have stage := Dual.lemma22 (g := g) ⟨_,h.time i,h.pos i,t.q i⟩
  simp only [Dual.edge,Dual.lost,Dual.credit] at stage
  have z : ((t.q i).used:ℝ)+(t.q i).absent = (h.live i).card := by
    exact_mod_cast (t.q i).partition
  dsimp only
  rw [← t.hits i,show ((h.live i).card:ℝ) - (t.q i).used = (t.q i).absent by linarith]
  exact stage

variable [Fintype ι]

def missed (i : Fin n) (S : Finset ι) := (h.live i).filter (fun C => Disjoint C S)

/-- A stage's time is paid by the members of each live cluster. -/
structure Payments where
  pay : Fin n → Finset ι → ι → ℝ
  inside : ∀ i C v, C ∈ h.live i → v ∉ C → pay i C v = 0
  nonneg : ∀ i C v, C ∈ h.live i → 0 ≤ pay i C v
  total : ∀ i C, C ∈ h.live i → ∑ v, pay i C v = h.time i

variable {h} (p : Payments h)

def spent (S : Finset ι) (v : ι) := ∑ i, ∑ C ∈ missed h i S, p.pay i C v

theorem spent_le (S : Finset ι) (v : ι) :
    spent p S v ≤ ∑ i, ∑ C ∈ h.live i, p.pay i C v := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun C hc _ => p.nonneg i C v hc)

theorem spent_sum (S : Finset ι) :
    (∑ v ∈ Finset.univ \ S, spent p S v) = excluded h S := by
  unfold spent excluded load
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have eq : ∀ C ∈ missed h i S, ∑ v ∈ Finset.univ \ S, p.pay i C v = h.time i := by
    intro C hc
    obtain ⟨mc,dc⟩ := Finset.mem_filter.mp hc
    rw [← p.total i C mc]
    refine Finset.sum_subset (Finset.sdiff_subset) fun v hv hm => p.inside i C v mc ?_
    intro vc
    exact hm (Finset.mem_sdiff.mpr ⟨hv,Finset.disjoint_left.mp dc vc⟩)
  have card : (missed h i S).card + (touched h i S).card = (h.live i).card :=
    Finset.filter_card_add_filter_neg_card_eq_card (fun C => Disjoint C S)
  have cr : ((missed h i S).card:ℝ) + (touched h i S).card = (h.live i).card := by
    exact_mod_cast card
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul]
  dsimp only
  rw [← cr]; ring

structure Ledger (money : ι → ℝ) (S : Finset ι) : Prop where
  budget : ∀ v, (∑ i, ∑ C ∈ h.live i, p.pay i C v) ≤ money v
  exhausted : ∀ v, v ∉ S → money v ≤ spent p S v

variable {money : ι → ℝ} {S : Finset ι}

theorem feasible_nodes (l : Ledger p money S) (T : Finset ι) :
    excluded h T ≤ ∑ v ∈ Finset.univ \ T, money v := by
  rw [← spent_sum p T]
  exact Finset.sum_le_sum fun v _ => (spent_le p T v).trans (l.budget v)

theorem paid_nodes (l : Ledger p money S) :
    (∑ v ∈ Finset.univ \ S, money v) ≤ excluded h S := by
  rw [← spent_sum p S]
  exact Finset.sum_le_sum fun v hv => l.exhausted v (Finset.mem_sdiff.mp hv).2

structure Evidence (G : Network ι) (g k : ℕ) (B a : ℝ) (money : ι → ℝ)
    (f : Forest G g) where
  stages : ℕ
  hist : History ι stages
  feasible : Feasible hist G a B k
  out : Pruned hist f a B k
  payments : Payments hist
  ledger : Ledger payments money f.vertices

theorem approximation {f : Forest G g} (e : Evidence G g k B a money f) (x : Forest G g) :
    a*charge k B f + 2*(∑ v ∈ Finset.univ \ f.vertices, money v) ≤
      2*a*charge k B x + 2*(∑ v ∈ Finset.univ \ x.vertices, money v) := by
  linarith only [upper _ e.out,lower _ e.feasible x,paid_nodes _ e.ledger,
    feasible_nodes _ e.ledger x.vertices]

end
end Papers.Graph.Cuts
