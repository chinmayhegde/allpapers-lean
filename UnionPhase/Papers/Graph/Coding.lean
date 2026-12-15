import Papers.Graph.Tour
namespace Papers.Graph.Code
noncomputable section
variable {ι : Type} [DecidableEq ι] {G : Network ι} {ρ q : ℕ}

abbrev Symbol (q ρ : ℕ) := Option (Option (Fin q × Fin ρ))
abbrev Table (ι : Type) (ρ : ℕ) := ι → ℕ → Fin ρ → ι

/-- Integer weights and a local numbering of equal-weight neighbors. -/
def Ports (G : Network ι) (f : Table ι ρ) : Prop :=
  ∀ u v c, G u v c → ∃ w : ℕ, ∃ j : Fin ρ, c = w ∧ f v w j = u

def load (G : Network ι) (q : ℕ) : Network ι :=
  fun u v d => ∃ c, G u v c ∧ d = c+q

theorem load_cost {S g k w} (h : Spans G S g k w) :
    Spans (load G q) S g k (w+k*(q:ℝ)) := by
  induction h with
  | empty => simpa using (Spans.empty (G := load G q))
  | root _ fresh ih => exact ih.root fresh
  | @link _ _ _ _ x y c _ hx hy e hc ih =>
    have z : load G q x y (c+q) := ⟨c,e,rfl⟩
    convert ih.link hx hy z (by positivity) using 1
    push_cast; ring

/-- End-of-tree, quotient tick, or a simultaneous remainder and port. -/
def readWord (f : Table ι ρ) : List (Symbol q ρ) → List ι → ℕ → Finset ι
  | [], _, _ => ∅
  | _::_, [], _ => ∅
  | none::xs, v::vs, _ => insert v (readWord f xs vs 0)
  | some none::xs, vs@(_::_), n => readWord f xs vs (n+1)
  | some (some (r,j))::xs, v::vs, n =>
    insert v (readWord f xs (f v (n*q+r.val) j::vs) 0)

theorem zeros (f : Table ι ρ) (m n : ℕ) (v : ι) (vs : List ι) (xs : List (Symbol q ρ)) :
    readWord f (List.replicate m (some none) ++ xs) (v::vs) n =
      readWord f xs (v::vs) (n+m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,readWord,ih,show n+1+m = n+(m+1) by omega]

def Piece (f : Table ι ρ) (x : ι) (S : Finset ι) (a : List (Symbol q ρ)) : Prop :=
  ∀ vs xs, readWord f (a ++ xs) (x::vs) 0 = S ∪ readWord f xs vs 0

theorem encode_walk {f : Table ι ρ} (h : Ports G f) (hq : 0 < q) {x S w}
    (a : Walk (load G q) x S w) :
    ∃ word : List (Symbol q ρ), Piece f x S word ∧ word.length*(q:ℝ) ≤ w+q := by
  induction a with
  | one v =>
    refine ⟨[none],?_,by simp⟩
    intro vs xs; simp [readWord]; ext; simp
  | @step u v S c w _ e _ ih =>
    obtain ⟨word,hword,cap⟩ := ih
    obtain ⟨d,ed,rfl⟩ := e
    obtain ⟨m,j,rfl,port⟩ := h _ _ _ ed
    let r : Fin q := ⟨m%q,Nat.mod_lt m hq⟩
    refine ⟨List.replicate (m/q) (some none) ++ some (some (r,j))::word,?_,?_⟩
    · intro vs xs
      have key : m/q*q+r.val = m := by
        rw [Nat.mul_comm,add_comm]; exact Nat.mod_add_div _ _
      rw [List.append_assoc,zeros,zero_add,List.cons_append,readWord,key,port,hword,
        Finset.insert_union]
    · have div : ((m/q:ℕ):ℝ)*q ≤ m := by exact_mod_cast Nat.div_mul_le_self m q
      simp only [List.length_append,List.length_replicate,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

/-- A packed forest is initially unordered. Retain the roots as a set. -/
inductive Packed (f : Table ι ρ) (q : ℕ) : Finset ι → Finset ι → ℕ → Prop
  | nil : Packed f q ∅ ∅ 0
  | put {x S W T R n} : Piece (q := q) f x S W → x ∉ R → Packed f q T R n →
      Packed f q (S ∪ T) (insert x R) (W.length+n)

theorem pack {f : Table ι ρ} (h : Ports G f) (hq : 0 < q) {S g w}
    (a : Tours (load G q) S g w) :
    ∃ R n, Packed f q S R n ∧ R ⊆ S ∧ R.card = g ∧ (n:ℝ)*q ≤ 2*w+g*q := by
  induction a with
  | nil => exact ⟨_,_,.nil,Finset.Subset.refl _,rfl,by simp⟩
  | @add x A B d b i t _ dis ih =>
    obtain ⟨R,n,z,sub,card,cap⟩ := ih
    obtain ⟨W,p,bound⟩ := encode_walk h hq t
    have hx := (walk_info t).1
    have fresh : x ∉ R := fun m => Finset.disjoint_left.mp dis hx (sub m)
    refine ⟨_,_,.put p fresh z,Finset.insert_subset (Finset.mem_union_left _ hx)
      (sub.trans Finset.subset_union_right),?_,?_⟩
    · rw [Finset.card_insert_of_not_mem fresh,card]
    push_cast; linarith

theorem peel {f : Table ι ρ} {S R n} (a : Packed f q S R n) (x : ι) (hx : x ∈ R) :
    ∃ A B W m, Piece (q := q) f x A W ∧ Packed f q B (R.erase x) m ∧
      A ∪ B = S ∧ W.length + m = n := by
  induction a with
  | nil => simp at hx
  | @put y T U D K i ht fresh z ih =>
    rcases Finset.mem_insert.mp hx with rfl|h
    · rw [Finset.erase_insert fresh]
      exact ⟨_,_,_,_,ht,z,rfl,rfl⟩
    have ne : y ≠ x := fun e => fresh (e.symm ▸ h)
    obtain ⟨A,B,W,m,ha,hb,he,hm⟩ := ih h
    rw [Finset.erase_insert_of_ne ne]
    have f' : y ∉ K.erase x := fun hy => fresh (Finset.mem_of_mem_erase hy)
    refine ⟨_,_,_,_,ha,.put ht f' hb,?_,by omega⟩
    rw [← he]; ac_rfl

theorem no_roots {f : Table ι ρ} {S R n} (a : Packed f q S R n) (e : R = ∅) :
    S = ∅ ∧ n = 0 := by
  cases a with
  | nil => simp
  | put => simp at e

theorem serialize {f : Table ι ρ} {S R n} (a : Packed f q S R n) (xs : List ι)
    (diff : xs.Nodup) (roots : xs.toFinset = R) :
    ∃ W : List (Symbol q ρ), W.length = n ∧ ∀ extra, readWord f (W++extra) xs 0 = S := by
  induction xs generalizing S R n with
  | nil =>
    simp only [List.toFinset_nil] at roots
    obtain ⟨rfl,rfl⟩ := no_roots a roots.symm
    refine ⟨[],rfl,?_⟩
    intro extra; cases extra <;> simp [readWord]
  | cons x xs ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp diff
    rw [List.toFinset_cons] at roots
    subst R
    obtain ⟨A,B,W,m,ha,hb,rfl,rfl⟩ := peel a x (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert (by simpa using h)] at hb
    obtain ⟨V,hv,read⟩ := ih hb nd rfl
    refine ⟨W++V,by simp [hv],?_⟩
    intro extra
    rw [List.append_assoc,ha,read]

theorem pad {α : Type} (a : α) (W : List α) {N : ℕ} (h : W.length ≤ N) :
    ∃ w : Fin N → α, List.ofFn w = W ++ List.replicate (N-W.length) a := by
  let L := W ++ List.replicate (N-W.length) a
  have he : L.length = N := by simp [L,Nat.add_sub_of_le h]
  have aux (L : List α) (n : ℕ) (e : L.length = n) : ∃ w : Fin n → α, List.ofFn w = L := by
    subst n; exact ⟨L.get,List.ofFn_get _⟩
  exact aux L N he

theorem cover_budget {f : Table ι ρ} (sym : Undirected G) (h : Ports G f) (hq : 0 < q)
    {S g k w} {N : ℕ} (a : Spans G S g k w) (bound : 2*(w+k*(q:ℝ))+g*q ≤ N*(q:ℝ)) :
    ∃ R : Finset ι, ∃ W : Fin N → Symbol q ρ,
      R.card = g ∧ readWord f (List.ofFn W) R.toList 0 = S := by
  have sy : Undirected (load G q) := by
    rintro u v _ ⟨d,e,rfl⟩
    exact ⟨d,sym _ _ _ e,rfl⟩
  obtain ⟨R,n,z,_,hr,hn⟩ := pack h hq (double_tour sy (load_cost a))
  obtain ⟨V,hv,s⟩ := serialize z R.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have le : V.length ≤ N := by
    rw [hv]
    suffices h : (n:ℝ) ≤ N by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q by positivity)
    linarith only [hn,bound]
  obtain ⟨W,eq⟩ := pad none V le
  exact ⟨R,W,hr,by rw [eq,s]⟩

variable [Fintype ι]
/-- Exact g-root, k-edge model, with q an upper bound on average weight.
The root set costs a binomial coefficient. No ordering factor is needed. -/
theorem theorem13 {f : Table ι ρ} (sym : Undirected G) (h : Ports G f) (hq : 0 < q)
    (g k : ℕ) (M : Finset (Finset ι))
    (model : ∀ S ∈ M, ∃ w, Spans G S g k w ∧ w ≤ k*(q:ℝ)) :
    M.card ≤ (Fintype.card ι).choose g * (q*ρ+2)^(4*k+g) := by
  classical
  let codes := (Finset.univ (α := ι)).powersetCard g ×ˢ
    (Finset.univ (α := Fin (4*k+g) → Symbol q ρ))
  let decode := fun a : Finset ι × (Fin (4*k+g) → Symbol q ρ) =>
    readWord f (List.ofFn a.2) a.1.toList 0
  have sub : M ⊆ codes.image decode := by
    intro S hs
    obtain ⟨w,a,b⟩ := model S hs
    obtain ⟨R,W,hr,e⟩ := cover_budget sym h hq (N := 4*k+g) a (by push_cast; linarith only [b])
    exact Finset.mem_image.mpr ⟨(R,W),by simp [codes,hr],e⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  simp [codes,Finset.card_powersetCard,Symbol,Fintype.card_fun,add_assoc]
def rootPool (ι : Type) [Fintype ι] [DecidableEq ι] (g : ℕ) :=
  (Finset.range (g+1)).biUnion fun i => (Finset.univ (α := ι)).powersetCard i

def bound (d g k q ρ : ℕ) :=
  (∑ i ∈ Finset.range (g+1), d.choose i) * (q*ρ+2)^(4*(k+g))

theorem atMost {f : Table ι ρ} (sym : Undirected G) (h : Ports G f) (hq : 0 < q)
    (g k : ℕ) {B : ℝ} (hb : B ≤ ((k:ℝ)+g)*q) (M : Finset (Finset ι))
    (model : ∀ S ∈ M, WGM G g k B S) :
    M.card ≤ bound (Fintype.card ι) g k q ρ := by
  classical
  let codes := rootPool ι g ×ˢ (Finset.univ (α := Fin (4*(k+g)) → Symbol q ρ))
  let decode := fun a : Finset ι × (Fin (4*(k+g)) → Symbol q ρ) =>
    readWord f (List.ofFn a.2) a.1.toList 0
  have sub : M ⊆ codes.image decode := by
    intro S hs
    obtain ⟨r,m,w,a,hr,hm,hw⟩ := model S hs
    have space : 2*(w+m*(q:ℝ))+r*q ≤ ((4*(k+g):ℕ):ℝ)*q := by
      have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
      have hr' : (r:ℝ) ≤ g := by exact_mod_cast hr
      push_cast
      linarith only [hw,hb,mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg q),
        mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg q),show 0 ≤ (g:ℝ)*q by positivity]
    obtain ⟨R,W,card,e⟩ := cover_budget sym h hq a (N := 4*(k+g)) space
    have mem : R ∈ rootPool ι g := Finset.mem_biUnion.mpr
      ⟨r,Finset.mem_range.mpr (by omega),by simp [card]⟩
    exact Finset.mem_image.mpr ⟨(R,W),Finset.mem_product.mpr ⟨mem,Finset.mem_univ _⟩,e⟩
  have size : (rootPool ι g).card ≤ ∑ i ∈ Finset.range (g+1), (Fintype.card ι).choose i := by
    unfold rootPool
    apply Finset.card_biUnion_le.trans
    simp [Finset.card_powersetCard]
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  simpa [codes,bound,Symbol,Fintype.card_fun,add_assoc] using
    Nat.mul_le_mul_right ((q*ρ+2)^(4*(k+g))) size
end
end Papers.Graph.Code
