import Papers.Graph.Forest
namespace Papers.Graph
noncomputable section
variable {ι : Type} [DecidableEq ι]
def Undirected (G : Network ι) : Prop := ∀ u v w, G u v w → G v u w

/-- A walk records all vertices visited. Multiple visits have no extra prize. -/
inductive Walk (G : Network ι) : ι → Finset ι → ℝ → Prop
  | one (v) : Walk G v {v} 0
  | step {u v S c w} : Walk G u S w → G u v c → 0 ≤ c → Walk G v (insert v S) (w+c)

variable {G : Network ι} {S T : Finset ι} {u v : ι} {c w b : ℝ} {g k : ℕ}

theorem walk_info (a : Walk G u S w) : u ∈ S ∧ 0 ≤ w := by
  induction a with
  | one => simp
  | step _ _ hc ih => exact ⟨Finset.mem_insert_self _ _,add_nonneg ih.2 hc⟩

theorem walk_tree (a : Walk G u S w) : ∃ k d, Spans G S 1 k d ∧ d ≤ w := by
  induction a with
  | one v => exact ⟨0,0,Spans.root Spans.empty (by simp),le_rfl⟩
  | @step u v S c w t e hc ih =>
    obtain ⟨k,d,f,hd⟩ := ih
    by_cases hv : v ∈ S
    · rw [Finset.insert_eq_of_mem hv]; exact ⟨k,d,f,by linarith⟩
    exact ⟨_,_,f.link (walk_info t).1 hv e hc,by linarith⟩

theorem detour (sym : Undirected G) (a : Walk G u S w) {x : ι} (hx : x ∈ S)
    (e : G x v c) (hc : 0 ≤ c) : Walk G u (insert v S) (w+2*c) := by
  induction a with
  | one y =>
    obtain rfl := Finset.mem_singleton.mp hx
    have z := ((Walk.one x).step e hc).step (sym _ _ _ e) hc
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)),
      show 0+c+c = 0+2*c by ring] at z
    exact z
  | @step l y A d t a f hd ih =>
    rcases Finset.mem_insert.mp hx with rfl|hx
    · have z := (((a.step f hd).step e hc).step (sym _ _ _ e) hc)
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self x A)),
        show t+d+c+c = t+d+2*c by ring] at z
      exact z
    rw [Finset.insert_comm,show t+d+2*c = t+2*c+d by ring]
    exact (ih hx).step f hd

inductive Tours (G : Network ι) : Finset ι → ℕ → ℝ → Prop
  | nil : Tours G ∅ 0 0
  | add {u S T w d g} : Walk G u S (2*w) → Tours G T g d → Disjoint S T →
      Tours G (S ∪ T) (g+1) (w+d)

theorem splice (sym : Undirected G) (a : Tours G S g w) (hu : u ∈ S)
    (fresh : v ∉ S) (e : G u v c) (hc : 0 ≤ c) : Tours G (insert v S) g (w+c) := by
  induction a with
  | nil => simp at hu
  | @add x A B y d i t _ dis ih =>
    simp only [Finset.mem_union,not_or] at fresh
    rcases Finset.mem_union.mp hu with left|right
    · have z := detour sym t left e hc
      rw [← mul_add] at z
      rw [← Finset.insert_union,show y+d+c = y+c+d by ring]
      exact Tours.add z (by assumption) (Finset.disjoint_insert_left.mpr ⟨fresh.2,dis⟩)
    rw [← Finset.union_insert,add_assoc]
    exact Tours.add t (ih right fresh.2) (Finset.disjoint_insert_right.mpr ⟨fresh.1,dis⟩)

theorem double_tour (sym : Undirected G) (a : Spans G S g k w) : Tours G S g w := by
  induction a with
  | empty => exact .nil
  | @root A i j d v _ hv ih =>
    have t : Walk G v {v} (2*0) := by simpa using (Walk.one (G := G) v)
    simpa using Tours.add t ih (Finset.disjoint_singleton_left.mpr hv)
  | link _ hu fresh e hc ih => exact splice sym ih hu fresh e hc

variable [Fintype ι]

def prize (p : Vec ι) (S : Finset ι) : ℝ := ‖mask S p‖^2

theorem add_prize (p : Vec ι) (h : Disjoint S T) :
    prize p (S ∪ T) = prize p S + prize p T := by
  simp only [prize,energy,Finset.sum_union h]

theorem insert_prize (p : Vec ι) (h : T ⊆ S) (v : ι) :
    prize p (insert v S)-prize p (insert v T) ≤ prize p S-prize p T := by
  simp only [prize,energy]
  by_cases a : v ∈ T
  · rw [Finset.insert_eq_of_mem a,Finset.insert_eq_of_mem (h a)]
  rw [Finset.sum_insert a]
  by_cases t : v ∈ S
  · rw [Finset.insert_eq_of_mem t]; linarith [sq_nonneg (p v)]
  rw [Finset.sum_insert t]; linarith

/-- Every completed piece, including the edge skipped at the cut,
consumes at least b. U is the unfinished piece at the head of the walk.
D bounds the prize of any affordable piece. -/
theorem scan (a : Walk G u S w) (p : Vec ι) (hb : 0 < b) (D : ℝ) (hd : 0 ≤ D)
    (bound : ∀ v T d, Walk G v T d → T ⊆ S → d ≤ b → prize p T ≤ D) :
    ∃ U d, Walk G u U d ∧ U ⊆ S ∧ d ≤ b ∧
      b*(prize p S-prize p U) ≤ (w-d)*D := by
  induction a with
  | one v => exact ⟨_,_,.one v,Finset.Subset.refl _,hb.le,by simp⟩
  | @step l v A c w walk e hc ih =>
    have sub : A ⊆ insert v A := Finset.subset_insert _ _
    obtain ⟨U,d,t,hu,cap,inv⟩ := ih (fun i T z ht h hz => bound i T z ht (h.trans sub) hz)
    by_cases fit : d+c ≤ b
    · refine ⟨_,_,t.step e hc,Finset.insert_subset_insert v hu,fit,?_⟩
      linarith only [inv,mul_le_mul_of_nonneg_left (insert_prize p hu v) hb.le]
    refine ⟨_,_,.one v,Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),hb.le,?_⟩
    have h := bound l U d t (hu.trans sub) cap
    have freshPart : prize p (insert v A) - prize p {v} ≤ prize p A := by
      have q := insert_prize p (Finset.empty_subset A) v
      have z : prize p ∅ = 0 := by simp [prize,energy]
      rw [z] at q; simpa using q
    linarith only [inv,mul_le_mul_of_nonneg_left freshPart hb.le,mul_le_mul_of_nonneg_left h hb.le,
      mul_le_mul_of_nonneg_right (le_of_not_ge fit) hd]

theorem lemma10 (a : Walk G u S (2*w)) (p : Vec ι) (hb : 0 < b) (cap : b ≤ w) :
    ∃ T k d, Spans G T 1 k d ∧ T ⊆ S ∧ d ≤ b ∧ b*prize p S ≤ 3*w*prize p T := by
  classical
  let P := fun T => T ⊆ S ∧ ∃ v d, Walk G v T d ∧ d ≤ b
  let pool := Finset.univ.filter P
  have ex : pool.Nonempty := ⟨{u},Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.singleton_subset_iff.mpr (walk_info a).1,u,0,.one u,hb.le⟩⟩
  obtain ⟨T,ht,hi⟩ := Finset.exists_max_image pool (prize p) ex
  obtain ⟨_,sub,v,d,t,hd⟩ := Finset.mem_filter.mp ht
  have bound (i U x) (q : Walk G i U x) (s : U ⊆ S) (h : x ≤ b) : prize p U ≤ prize p T :=
    hi U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,i,x,q,h⟩)
  have nonneg : 0 ≤ prize p T := sq_nonneg _
  obtain ⟨U,x,r,s,l,h⟩ := scan a p hb _ nonneg bound
  obtain ⟨k,y,f,hy⟩ := walk_tree t
  refine ⟨_,_,_,f,sub,hy.trans hd,?_⟩
  linarith only [h,mul_le_mul_of_nonneg_left (bound _ _ _ r s l) hb.le,
    mul_le_mul_of_nonneg_right cap nonneg,mul_nonneg (walk_info r).2 nonneg]

omit [Fintype ι] in
theorem join_spans {r m : ℕ} (a : Spans G S g k w) (f : Spans G T r m c)
    (dis : Disjoint S T) : Spans G (S ∪ T) (g+r) (k+m) (w+c) := by
  induction f with
  | empty => simpa
  | root _ hv ih =>
    obtain ⟨h,d⟩ := Finset.disjoint_insert_right.mp dis
    rw [Finset.union_insert,← Nat.add_assoc]
    exact (ih d).root (by simp [h,hv])
  | link _ hu hv e hc ih =>
    obtain ⟨h,d⟩ := Finset.disjoint_insert_right.mp dis
    rw [Finset.union_insert,← Nat.add_assoc,← add_assoc]
    exact (ih d).link (Finset.mem_union_right _ hu) (by simp [h,hv]) e hc

/-- Proportional allocation. Singletons and zero-cost trees incur no charge. -/
theorem lemma16 (a : Tours G S g w) (p : Vec ι) {L : ℝ} (hl : 1 ≤ L) :
    ∃ T k d, Spans G T g k d ∧ T ⊆ S ∧ d ≤ w/L ∧ prize p S ≤ 3*L*prize p T := by
  have lp : 0 < L := by linarith
  induction a with
  | nil => exact ⟨_,_,_,.empty,Finset.Subset.refl _,by simp,by simp [prize,energy]⟩
  | @add x A B y z i t _ dis ih =>
    obtain ⟨V,n,d,q,sub,bound,good⟩ := ih
    have component : ∃ U k u, Spans G U 1 k u ∧ U ⊆ A ∧ u ≤ y/L ∧
        prize p A ≤ 3*L*prize p U := by
      have hn : 0 ≤ y := by linarith [(walk_info t).2]
      rcases hn.eq_or_lt with eq|pos
      · obtain ⟨k,u,f,h⟩ := walk_tree t
        refine ⟨_,_,_,f,Finset.Subset.refl _,by rw [← eq,zero_div]; linarith,?_⟩
        linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ prize p A from sq_nonneg _),
          show 0 ≤ prize p A from sq_nonneg _]
      have cap : y/L ≤ y := div_le_self hn hl
      obtain ⟨U,k,u,f,s,c,h⟩ := lemma10 t p (div_pos pos lp) cap
      refine ⟨_,_,_,f,s,c,?_⟩
      rw [div_mul_eq_mul_div,div_le_iff₀ lp] at h
      apply le_of_mul_le_mul_left _ pos
      linarith only [h]
    obtain ⟨U,m,u,f,s,c,h⟩ := component
    have dis' := Disjoint.mono s sub dis
    have ft := join_spans f q dis'
    rw [Nat.add_comm 1] at ft
    refine ⟨_,_,_,ft,Finset.union_subset_union s sub,?_,?_⟩
    · rw [add_div]; exact add_le_add c bound
    rw [add_prize p dis,add_prize p dis']; linarith

def augmented (G : Network ι) (k : ℕ) (B : ℝ) : Network ι := fun x y d =>
  ∃ c, G x y c ∧ 0 ≤ c ∧ d = (c/B + 1/(k:ℝ))/2

omit [Fintype ι] in
theorem augment {m : ℕ} {B : ℝ} (hp : 0 < B) (a : Spans G S g m w) :
    Spans (augmented G k B) S g m ((w/B + m/(k:ℝ))/2) := by
  induction a with
  | empty => simpa using (Spans.empty (G := augmented G k B))
  | root _ fresh ih => exact ih.root fresh
  | @link A r n l x y d _ hx hy e hd ih =>
    have z : augmented G k B x y ((d/B+1/(k:ℝ))/2) := ⟨_,e,hd,rfl⟩
    convert ih.link hx hy z (by positivity) using 1
    push_cast; ring

omit [Fintype ι] in
theorem recover_weight {m : ℕ} {B : ℝ} (a : Spans (augmented G k B) S g m w) :
    ∃ d, Spans G S g m d ∧ (d/B + m/(k:ℝ))/2 = w := by
  induction a with
  | empty => exact ⟨0,.empty,by simp⟩
  | root _ fresh ih =>
    obtain ⟨_,f,h⟩ := ih
    exact ⟨_,f.root fresh,h⟩
  | link _ hx hy e _ ih =>
    obtain ⟨d,f,h⟩ := ih
    obtain ⟨c,q,hc,rfl⟩ := e
    refine ⟨_,f.link hx hy q hc,?_⟩
    rw [← h]; push_cast; ring

theorem canPrune {p : Vec ι} {B : ℝ} (hp : 0 < B) (sym : Undirected G)
    (t : Task G g k B p) : ∃ trim, Pruner t.I trim := by
  classical
  suffices h : ∀ f, ∃ z, t.I.cost z ≤ 1 ∧
      (t.I.cost f ≤ 1 → t.I.prize f ≤ t.I.prize z) ∧
      (1 < t.I.cost f → t.I.prize f ≤ 6*t.I.cost f*t.I.prize z) by
    choose trim htrim using h
    exact ⟨trim,htrim⟩
  intro f
  rcases le_or_gt (t.I.cost f) 1 with h|h
  · exact ⟨f,h,fun _ => le_rfl,fun q => False.elim (q.not_le h)⟩
  have sy : Undirected (augmented G k B) := by
    rintro x y _ ⟨d,e,hd,rfl⟩
    exact ⟨d,sym _ _ _ e,hd,rfl⟩
  have a := double_tour sy (augment hp f.valid)
  obtain ⟨U,n,d,u,_,cap,good⟩ := lemma16 a p h.le
  obtain ⟨w,v,eq⟩ := recover_weight u
  let z : Forest G g := ⟨U,_,_,_,v,f.limit⟩
  refine ⟨z,?_,fun hc => False.elim (h.not_le hc),fun _ => ?_⟩
  · change d ≤ charge k B f / t.I.cost f at cap
    rw [← t.cost,div_self (by linarith)] at cap
    rw [t.cost]; exact eq.le.trans cap
  rw [t.prize,t.prize]
  change prize p f.vertices ≤ 6*t.I.cost f*prize p U
  linarith only [good,mul_nonneg (t.I.nonneg f) (show 0 ≤ prize p U from sq_nonneg _)]

def makeHead {p : Vec ι} {B : ℝ} (hp : 0 < B) (sym : Undirected G)
    (t : Task G g k B p) : HeadTask G g k B p :=
  ⟨t,Classical.choose (canPrune hp sym t),Classical.choose_spec (canPrune hp sym t)⟩

theorem corrected11 {p : Vec ι} {B : ℝ} (hk : 0 < k) (hp : 0 < B) (sym : Undirected G)
    (t : Task G g k B p) :
    let U := selectHead (makeHead hp sym t)
    WGM G g (2*k) (2*B) U ∧ ∀ s, WGM G g k B s →
      ‖mask s p‖ / Real.sqrt 14 ≤ ‖mask U p‖ := by
  obtain ⟨a,h⟩ := theorem11 hk hp (makeHead hp sym t)
  refine ⟨a,fun s hs => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),mul_comm]
  exact h s hs
end
end Papers.Graph
