import Papers.Graph.Recovery
import Papers.Graph.Search

namespace Papers.Graph
noncomputable section
variable {ι : Type} [DecidableEq ι]

/-- Each extension adds a fresh vertex, either as a root or by one edge
from the existing forest. A missing edge has no admissible weight. -/
abbrev Network (ι : Type) := ι → ι → ℝ → Prop

inductive Spans (G : Network ι) : Finset ι → ℕ → ℕ → ℝ → Prop
  | empty : Spans G ∅ 0 0 0
  | root {S r k w v} : Spans G S r k w → v ∉ S → Spans G (insert v S) (r+1) k w
  | link {S r k w u v c} : Spans G S r k w → u ∈ S → v ∉ S → G u v c → 0 ≤ c →
      Spans G (insert v S) r (k+1) (w+c)

variable {G : Network ι} {S D : Finset ι} {r k g h m : ℕ} {w B C : ℝ}

theorem forest_size (a : Spans G S r k w) : S.card = r+k ∧ 0 ≤ w := by
  induction a with
  | empty => simp
  | root _ fresh ih => rw [Finset.card_insert_of_not_mem fresh,ih.1]; exact ⟨by omega,ih.2⟩
  | link _ _ fresh _ hc ih =>
    rw [Finset.card_insert_of_not_mem fresh,ih.1]; exact ⟨by omega,add_nonneg ih.2 hc⟩

def WGM (G : Network ι) (g k : ℕ) (B : ℝ) : Family ι := fun S =>
  ∃ r' k' w', Spans G S r' k' w' ∧ r' ≤ g ∧ k' ≤ k ∧ w' ≤ B

theorem size_bound (a : WGM G g k B S) : S.card ≤ g+k := by
  obtain ⟨_,_,_,f,hr,hk,_⟩ := a
  rw [(forest_size f).1]; exact Nat.add_le_add hr hk

theorem extend (a : WGM G g m B D) (f : Spans G S r k w) :
    WGM G (g+r) (m+k) (B+w) (D ∪ S) := by
  induction f with
  | empty => simpa
  | @root A i j c v _ _ ih =>
    obtain ⟨n,l,b,q,hn,hl,hb⟩ := ih
    rw [Finset.union_insert]
    by_cases hv : v ∈ D ∪ A
    · rw [Finset.insert_eq_of_mem hv]
      exact ⟨_,_,_,q,by omega,hl,hb⟩
    exact ⟨_,_,_,q.root hv,by omega,hl,hb⟩
  | @link A i j c u v d _ hu _ e hd ih =>
    obtain ⟨n,l,b,q,hn,hl,hb⟩ := ih
    rw [Finset.union_insert]
    by_cases hv : v ∈ D ∪ A
    · rw [Finset.insert_eq_of_mem hv]
      exact ⟨_,_,_,q,hn,by omega,by linarith⟩
    exact ⟨_,_,_,q.link (Finset.mem_union_right _ hu) hv e hd,hn,by omega,by linarith⟩

theorem merge (a : WGM G g k B S) (b : WGM G h m C D) :
    WGM G (g+h) (k+m) (B+C) (S ∪ D) := by
  obtain ⟨_,_,_,f,hr,hk,hw⟩ := b
  obtain ⟨_,_,_,z,i,j,l⟩ := extend a f
  exact ⟨_,_,_,z,by omega,by omega,by linarith⟩

structure Forest (G : Network ι) (g : ℕ) where
  vertices : Finset ι
  roots : ℕ
  edges : ℕ
  weight : ℝ
  valid : Spans G vertices roots edges weight
  limit : roots ≤ g

/-- Charge B/k per edge for edge budget k and divide by 2B. -/
def charge (k : ℕ) (B : ℝ) (f : Forest G g) : ℝ :=
  (f.weight/B + f.edges/(k:ℝ))/2

theorem feasible (hk : 0 < k) (hp : 0 < B) (a : WGM G g k B S) :
    ∃ f : Forest G g, f.vertices = S ∧ charge k B f ≤ 1 := by
  obtain ⟨r',k',w',f,hr,he,hw⟩ := a
  refine ⟨⟨S,r',k',w',f,hr⟩,rfl,?_⟩
  simp only [charge]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he' : (k':ℝ) ≤ k := by exact_mod_cast he
  linarith [(div_le_one hp).mpr hw,(div_le_one hk').mpr he']

theorem unpack (hk : 0 < k) (hp : 0 < B) (f : Forest G g)
    (j : ℕ) (cap : charge k B f ≤ j/(2:ℝ)) :
    WGM G g (j*k) (j*B) f.vertices := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold charge at cap
  have hw := (forest_size f.valid).2
  refine ⟨_,_,_,f.valid,f.limit,?_,?_⟩
  · have h : (f.edges:ℝ)/k ≤ j := by linarith [div_nonneg hw hp.le]
    exact_mod_cast (div_le_iff₀ hk').mp h
  apply (div_le_iff₀ hp).mp
  linarith [show 0 ≤ (f.edges:ℝ)/k by positivity]

variable [Fintype ι]

theorem complement (S : Finset ι) (p : Vec ι) :
    ‖p-mask S p‖^2 = ‖p‖^2 - ‖mask S p‖^2 := by
  have h := pairing S p _ (restrict_mem S p)
  rw [real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real,← h]; ring

/-- PCSF subproblem for a nonzero vector. Every forest is a comparator. -/
structure Task (G : Network ι) (g k : ℕ) (B : ℝ) (p : Vec ι) where
  I : Instance (Forest G g)
  cost : ∀ f, I.cost f = charge k B f
  prize : ∀ f, I.prize f = ‖mask f.vertices p‖^2
  total : I.total = ‖p‖^2
  gw : ℝ → ℝ → Forest G g
  valid : GW I gw
  rounds : ℕ
  bound : 676*I.total ≤ 2^rounds * I.gap

structure HeadTask (G : Network ι) (g k : ℕ) (B : ℝ) (p : Vec ι)
    extends Task G g k B p where
  trim : Forest G g → Forest G g
  pr : Pruner I trim

def selectHead {p : Vec ι} (t : HeadTask G g k B p) : Finset ι :=
  (headSearch t.I t.gw t.trim t.rounds).vertices

def selectTail {p : Vec ι} (t : Task G g k B p) : Finset ι :=
  (tailSearch t.I t.gw t.rounds).vertices

theorem theorem11 (hk : 0 < k) (hp : 0 < B) {p : Vec ι} (t : HeadTask G g k B p) :
    WGM G g (2*k) (2*B) (selectHead t) ∧
    ∀ s, WGM G g k B s → ‖mask s p‖^2 ≤ 14*‖mask (selectHead t) p‖^2 := by
  obtain ⟨cap,hq⟩ := head_search_correct t.valid t.pr t.rounds t.bound
  rw [t.cost] at cap
  constructor
  · simpa [selectHead] using unpack hk hp _ 2 (by simpa using cap)
  intro s hs
  obtain ⟨f,rfl,hf⟩ := feasible hk hp hs
  rw [← t.cost] at hf
  simpa only [t.prize,selectHead] using hq f hf

theorem theorem9 (hk : 0 < k) (hp : 0 < B) {p : Vec ι} (t : Task G g k B p) :
    WGM G g (5*k) (5*B) (selectTail t) ∧
    ∀ s, WGM G g k B s → ‖p-mask (selectTail t) p‖ ≤ 3*‖p-mask s p‖ := by
  obtain ⟨cap,hq⟩ := tail_search_correct t.valid t.rounds t.bound
  rw [t.cost] at cap
  constructor
  · simpa [selectTail] using unpack hk hp _ 5 (by simpa using cap)
  intro s hs
  obtain ⟨f,rfl,hf⟩ := feasible hk hp hs
  rw [← t.cost] at hf
  have h := hq f hf
  rw [t.total,t.prize,t.prize,← complement,← complement] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  unfold selectTail
  linarith only [h,sq_nonneg ‖p-mask f.vertices p‖]

abbrev Targets (G : Network ι) (g k : ℕ) (B : ℝ) := WGM G g (5*k) (5*B)
abbrev Heads (G : Network ι) (g k : ℕ) (B : ℝ) := WGM G (g+g) (2*(k+5*k)) (2*(B+5*B))

def headFn (tasks : ∀ p : Vec ι, p ≠ 0 → HeadTask G (g+g) (k+5*k) (B+5*B) p)
    (p : Vec ι) : Finset ι := by
  classical
  exact if h : p = 0 then ∅ else selectHead (tasks p h)

def tailFn (tasks : ∀ p : Vec ι, p ≠ 0 → Task G g k B p) (p : Vec ι) : Finset ι := by
  classical
  exact if h : p = 0 then ∅ else selectTail (tasks p h)

omit [Fintype ι] in
theorem empty_model (g k : ℕ) (hb : 0 ≤ B) : WGM G g k B ∅ :=
  ⟨_,_,_,Spans.empty,Nat.zero_le _,Nat.zero_le _,hb⟩

theorem graphHead (hk : 0 < k) (hp : 0 < B)
    (tasks : ∀ p : Vec ι, p ≠ 0 → HeadTask G (g+g) (k+5*k) (B+5*B) p) :
    Head (WGM G g k B) (Targets G g k B) (Heads G g k B) (headFn tasks) := by
  intro p
  by_cases h : p = 0
  · subst p
    simp only [headFn,dif_pos rfl]
    refine ⟨empty_model _ _ (by positivity),?_⟩
    intros; simp [energy]
  simp only [headFn,dif_neg h]
  obtain ⟨cap,quality⟩ := theorem11 (by positivity) (by positivity) (tasks p h)
  exact ⟨cap,fun _ a _ b => quality _ (merge a b)⟩

theorem graphTail (hk : 0 < k) (hp : 0 < B)
    (tasks : ∀ p : Vec ι, p ≠ 0 → Task G g k B p) :
    Tail (WGM G g k B) (Targets G g k B) (tailFn tasks) := by
  intro p
  by_cases h : p = 0
  · subst p
    simp only [tailFn,dif_pos rfl]
    refine ⟨empty_model _ _ (by positivity),?_⟩
    intro s _
    have z (u : Finset ι) : mask u (0 : Vec ι) = 0 := by ext; simp
    simp [z]
  simp only [tailFn,dif_neg h]
  exact theorem9 hk hp (tasks p h)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem graphRecovery (hk : 0 < k) (hp : 0 < B)
    (head : ∀ p : Vec ι, p ≠ 0 → HeadTask G (g+g) (k+5*k) (B+5*B) p)
    (tail : ∀ p : Vec ι, p ≠ 0 → Task G g k B p)
    (A : Vec ι →ₗ[ℝ] F) (x : Vec ι) (e : F) (model : WGM G g k B S) (hx : x ∈ coord S)
    (rip : UnionRIP A (WGM G g k B) (Targets G g k B) (Heads G g k B))
    (a : ℕ → Vec ι) (b : ℕ → Finset ι) (init : a 0 = 0) (start : b 0 = ∅)
    (steps : ∀ i, Step A (headFn head) (tailFn tail) (A x+e) (b i) (b (i+1)) (a i) (a (i+1)))
    (i : ℕ) (stop : (1/2:ℝ)^i * ‖x‖ ≤ ‖e‖) :
    Targets G g k B (b i) ∧ (b i).card ≤ 5*(k+g) ∧ a i ∈ coord (b i) ∧
    ‖x-a i‖ ≤ 441*‖e‖ := by
  have base : Targets G g k B (b 0) := by rw [start]; exact empty_model _ _ (by positivity)
  obtain ⟨ht,ha,err⟩ := theorem12 rip (graphHead hk hp head) (graphTail hk hp tail)
    model hx a b init base steps i
  have sz := size_bound ht
  exact ⟨ht,by omega,ha,by linarith⟩
end
end Papers.Graph
