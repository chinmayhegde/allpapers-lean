import Papers.Core

open scoped InnerProductSpace
namespace Papers.Tree
/-- First-child / next-sibling representation. Dropping a root discards
its children, while its siblings are still available. -/
inductive Forest
  | empty
  | node (weight : ℝ) (children siblings : Forest)

open Forest

inductive Feasible : Forest → ℝ → ℕ → Prop
  | nil : Feasible empty 0 0
  | skip {w c s a n} : Feasible s a n → Feasible (node w c s) a n
  | take {w c s a b n m} : Feasible c a n → Feasible s b m →
      Feasible (node w c s) (w+a+b) (1+n+m)

def value (price : ℝ) : Forest → ℝ
  | empty => 0
  | node w c s => max 0 (w-price+value price c) + value price s

theorem optimal {f : Forest} {a : ℝ} {n : ℕ} (h : Feasible f a n) (l : ℝ) :
    a-l*n ≤ value l f := by
  induction h with
  | nil => simp [value]
  | @skip w c s a n _ ih =>
    rw [value]
    linarith only [ih,le_max_left (0:ℝ) (w-l+value l c)]
  | @take w c s a b n m _ _ ih jh =>
    rw [value,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith only [ih,jh,le_max_right (0:ℝ) (w-l+value l c)]

theorem attained (f : Forest) (l : ℝ) : ∃ a n, Feasible f a n ∧ a-l*n = value l f := by
  induction f with
  | empty => exact ⟨0,0,.nil,by simp [value]⟩
  | node w c s ih jh =>
    obtain ⟨a,n,hc,ec⟩ := ih
    obtain ⟨b,m,hs,es⟩ := jh
    rcases le_total (w-l+value l c) 0 with h|h
    · exact ⟨b,m,.skip hs,by rw [value,max_eq_left h,zero_add,es]⟩
    · exact ⟨w+a+b,1+n+m,.take hc hs,by
        rw [value,max_eq_right h,Nat.cast_add,Nat.cast_add,Nat.cast_one]; linarith⟩

theorem pareto {f : Forest} {a b l r : ℝ} {n m : ℕ}
    (ha : Feasible f a n) (hb : Feasible f b m)
    (left : a-l*n = value l f) (right : b-r*m = value r f)
    (hl : 0 ≤ l) (h : l < r) : m ≤ n ∧ b ≤ a := by
  have h1 := optimal hb l
  have h2 := optimal ha r
  rw [← left] at h1
  rw [← right] at h2
  have mn : (m:ℝ) ≤ n := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith
  exact ⟨by exact_mod_cast mn, by linarith only [h1,mul_le_mul_of_nonneg_left mn hl]⟩

theorem convex_price (f : Forest) (l r t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    value l f*t + value r f*(1-t) ≥ value (l*t+r*(1-t)) f := by
  obtain ⟨a,n,h,v⟩ := attained f (l*t+r*(1-t))
  linarith only [v,mul_le_mul_of_nonneg_right (optimal h l) ht,
    mul_le_mul_of_nonneg_right (optimal h r) (sub_nonneg.mpr hu)]

theorem tie (f : Forest) {l a b : ℝ} {m n : ℕ}
    (left : a-l*n = value l f) (right : b-l*m = value l f) (smaller : m < n) :
    l = (a-b)/((n:ℝ)-m) ∧
    (∀ r < l, b-r*m < a-r*n) ∧ (∀ r > l, a-r*n < b-r*m) := by
  have h : (m:ℝ) < n := by exact_mod_cast smaller
  refine ⟨(eq_div_iff (sub_pos.mpr h).ne').mpr (by linarith),?_,?_⟩
  · intro r hr
    linarith only [left,right,mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)]
  intro r hr
  linarith only [left,right,mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)]

theorem exact_budget {f : Forest} {a l : ℝ} {k : ℕ} (hl : 0 ≤ l)
    (opt : a-l*k = value l f) {b : ℝ} {j : ℕ} (other : Feasible f b j)
    (cap : j ≤ k) : b ≤ a := by
  have h : (j:ℝ) ≤ k := by exact_mod_cast cap
  linarith only [opt,optimal other l,mul_le_mul_of_nonneg_left h hl]
end Papers.Tree

open Filter Set
open scoped Topology
namespace Papers.Tree
noncomputable section
open Forest

def raw (w : ℝ) (c : Forest) (l : ℝ) := w-l+value l c

/-- Prefer the empty subtree at every zero surplus. -/
def pick (l : ℝ) : Forest → ℝ × ℕ
  | .empty => (0,0)
  | .node w c s => if 0 < raw w c l then
      (w+(pick l c).1+(pick l s).1,1+(pick l c).2+(pick l s).2)
    else pick l s

theorem pick_spec (l : ℝ) (f : Forest) :
    Feasible f (pick l f).1 (pick l f).2 ∧
    (pick l f).1-l*(pick l f).2 = value l f := by
  induction f with
  | empty => exact ⟨.nil,by simp [value,pick]⟩
  | node w c s a b =>
    rw [pick,value]
    split
    next h =>
      refine ⟨.take a.1 b.1,?_⟩
      unfold raw at h
      rw [max_eq_right (le_of_lt h)]
      simp only [Nat.cast_add,Nat.cast_one]
      linarith only [a.2,b.2]
    next h => unfold raw at h; rw [max_eq_left (le_of_not_gt h),zero_add]; exact ⟨.skip b.1,b.2⟩

theorem decreasing (f : Forest) : Antitone (fun l => value l f) := by
  intro l r h
  obtain ⟨a,n,ha,eq⟩ := attained f r
  change value r f ≤ value l f
  linarith only [eq,optimal ha l,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

theorem raw_strict (w : ℝ) (c : Forest) : StrictAnti (raw w c) := by
  intro x y h
  have a : value y c ≤ value x c := decreasing c h.le
  unfold raw; linarith

theorem continuous_value (f : Forest) : Continuous (fun x => value x f) := by
  induction f with
  | empty => exact continuous_const
  | node w c s a b =>
    exact (continuous_const.max ((continuous_const.sub continuous_id).add a)).add b

theorem continuous_raw (w : ℝ) (c : Forest) : Continuous (raw w c) :=
  (continuous_const.sub continuous_id).add (continuous_value c)

theorem crossing (w : ℝ) (c : Forest) : ∃! l, raw w c l = 0 := by
  have pos (f : Forest) : 0 ≤ value w f := by
    induction f with
    | empty => exact le_rfl
    | node a b d _ ih => exact add_nonneg (le_max_left _ _) ih
  have m : w ≤ w+value w c := le_add_of_nonneg_right (pos c)
  have p : 0 ≤ raw w c w := by unfold raw; simpa using pos c
  have q : raw w c (w+value w c) ≤ 0 := by
    unfold raw; linarith only [show value (w+value w c) c ≤ value w c from decreasing c m]
  obtain ⟨l,_,e⟩ := intermediate_value_Icc' m (continuous_raw w c).continuousOn ⟨q,p⟩
  exact ⟨l,e,fun _ h => (raw_strict w c).injective (h.trans e.symm)⟩

def threshold (w : ℝ) (c : Forest) := (crossing w c).choose
theorem zero_price (w : ℝ) (c : Forest) : raw w c (threshold w c) = 0 :=
  (crossing w c).choose_spec.1

theorem active (w : ℝ) (c : Forest) (l : ℝ) : 0 < raw w c l ↔ l < threshold w c := by
  rw [← zero_price w c]; exact (raw_strict w c).lt_iff_lt

theorem lemma5 (w : ℝ) (c : Forest) (l : ℝ) :
    let f := w + (pick l c).1-l*(1+(pick l c).2)
    (threshold w c < l → f < 0) ∧ (l ≤ threshold w c → f = value l (node w c empty)) := by
  have h : w + (pick l c).1-l*(1+(pick l c).2) = raw w c l := by
    unfold raw; linarith only [(pick_spec l c).2]
  dsimp only
  rw [h]
  constructor
  · intro a
    exact ((raw_strict w c) a).trans_eq (zero_price w c)
  intro a
  have b := (zero_price w c).symm.le.trans ((raw_strict w c).antitone a)
  unfold raw at b
  rw [value,value,max_eq_right b,add_zero]
  rfl

def breaks : Forest → Finset ℝ
  | empty => ∅
  | node w c s => insert (threshold w c) (breaks c ∪ breaks s)

theorem constant_on (f : Forest) {l r : ℝ} (lr : l ≤ r)
    (clear : ∀ t ∈ breaks f, l < t → r < t) : pick l f = pick r f := by
  induction f with
  | empty => rfl
  | node w c s a b =>
    simp only [breaks,Finset.mem_insert,Finset.mem_union] at clear
    have u := a (fun t ht => clear t (.inr (.inl ht)))
    have v := b (fun t ht => clear t (.inr (.inr ht)))
    have e : l < threshold w c ↔ r < threshold w c :=
      ⟨clear _ (.inl rfl),fun h => lr.trans_lt h⟩
    simp only [pick,active,e,u,v]

theorem right_constant (f : Forest) (l : ℝ) :
    ∀ᶠ r in 𝓝[>] l, pick r f = pick l f := by
  have ev (t : ℝ) (_ : t ∈ breaks f) : ∀ᶠ r in 𝓝[>] l, l < t → r < t := by
    by_cases h : l < t
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr
      exact fun _ => hr
    exact Eventually.of_forall fun _ a => (h a).elim
  filter_upwards [eventually_all_finset (breaks f) |>.mpr ev,self_mem_nhdsWithin] with r h hr
  exact (constant_on f (le_of_lt hr) h).symm

theorem lemma3 (f : Forest) {l r : ℝ} (hl : 0 ≤ l) (lt : l < r) :
    (pick r f).2 ≤ (pick l f).2 ∧ (pick r f).1 ≤ (pick l f).1 :=
  pareto (pick_spec l f).1 (pick_spec r f).1 (pick_spec l f).2 (pick_spec r f).2 hl lt

theorem lemma7 (w : ℝ) (c : Forest) (l u v : ℝ)
    (sum : Tendsto (fun r => w+(pick r c).1) (𝓝[<] l) (𝓝 u))
    (count : Tendsto (fun r => (1:ℝ)+(pick r c).2) (𝓝[<] l) (𝓝 v)) :
    u-l*v = raw w c l := by
  have td : Tendsto (fun r : ℝ => r) (𝓝[<] l) (𝓝 l) := nhdsWithin_le_nhds
  have t := sum.sub (td.mul count)
  have eq : (fun r => w+(pick r c).1-r*(1+(pick r c).2)) = raw w c := by
    funext r; unfold raw; linarith only [(pick_spec r c).2]
  apply tendsto_nhds_unique _ ((continuous_raw w c).continuousWithinAt (s := Iio l) (x := l))
  rw [← eq]
  exact t
end
end Papers.Tree

namespace Papers.Tree
noncomputable section
def density (w : ℝ) (c : Forest) (l : ℝ) :=
  (w + (pick l c).1) / (1+(pick l c).2 : ℝ)

theorem density_le (w : ℝ) (c : Forest) (l : ℝ) : density w c l ≤ threshold w c := by
  rw [density,div_le_iff₀ (by positivity)]
  have z := zero_price w c
  unfold raw at z
  linarith only [z,optimal (pick_spec l c).1 (threshold w c)]

/-- At the largest inactive breakpoint no child can change strictly
between the breakpoint and the current price. Tied nodes may be taken
in any order. -/
theorem lemma6 {I : Type} (w : I → ℝ) (c : I → Forest) (l : ℝ)
    (children : ∀ i, ∀ t ∈ breaks (c i), ∃ j, threshold (w j) (c j) = t)
    (a b : I) (hb : threshold (w b) (c b) ≤ l)
    (top : ∀ i, threshold (w i) (c i) ≤ l → threshold (w i) (c i) ≤ threshold (w b) (c b))
    (ha : threshold (w a) (c a) ≤ l)
    (best : ∀ i, threshold (w i) (c i) ≤ l → density (w i) (c i) l ≤ density (w a) (c a) l) :
    threshold (w a) (c a) = threshold (w b) (c b) := by
  have eq := constant_on (c b) hb (by
    intro t ht big
    obtain ⟨j,rfl⟩ := children b t ht
    exact lt_of_not_ge fun p => big.not_le (top j p))
  have high : threshold (w b) (c b) = density (w b) (c b) l := by
    rw [density,← eq,eq_div_iff (by positivity)]
    have z := zero_price (w b) (c b)
    unfold raw at z
    linarith only [z,(pick_spec (threshold (w b) (c b)) (c b)).2]
  exact le_antisymm (top a ha) (high.le.trans ((best b hb).trans (density_le _ _ _)))
end
end Papers.Tree
