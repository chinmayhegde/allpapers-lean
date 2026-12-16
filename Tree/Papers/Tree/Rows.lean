import Papers.Tree.Sweep

noncomputable section
namespace Papers.Tree
open Forest Finset Classical

def nodes : Forest → ℕ
  | empty => 0
  | node _ c s => 1 + nodes c + nodes s

theorem site_count (f : Forest) : (sites f).card ≤ nodes f := by
  induction f with
  | empty => simp [sites,nodes]
  | node w c s i j =>
    rw [sites,nodes]
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) 1).trans (by omega))

/-- Semantic sweep with the root's size read before activation.
The last zero-price row is handled separately. -/
inductive Rows (f : Forest) (root : Site) : Finset Site → List (ℝ × ℕ) → Prop
  | stop {A} : pending f A = ∅ → Rows f root A []
  | step {A j rows} : Winner f A j → Rows f root (promote f A j) rows →
      Rows f root A ((ratio A j,(stored A root).2)::rows)

variable {f c : Forest} {w l : ℝ} {A : Finset Site} {j z : Site} {rows : List (ℝ × ℕ)}

theorem shrinks (win : Winner f A j) : (pending f (promote f A j)).card < (pending f A).card := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨m,e⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨m,fun a => e (mem_union_left _ a)⟩
  intro eq
  exact (mem_sdiff.mp (eq win.1)).2 (mem_union_right _ (mem_filter.mpr ⟨win.1,rfl⟩))

theorem rows_exist (f : Forest) (z : Site) (A : Finset Site) :
    ∃ out, Rows f z A out := by
  by_cases h : (pending f A).Nonempty
  · obtain ⟨j,m,top⟩ := (pending f A).exists_max_image (ratio A) h
    have win : Winner f A j := ⟨m,top⟩
    have := shrinks win
    obtain ⟨t,ht⟩ := rows_exist f z (promote f A j)
    exact ⟨_,.step win ht⟩
  exact ⟨[],.stop (not_nonempty_iff_eq_empty.mp h)⟩
termination_by (pending f A).card

theorem rows_length (run : Rows f z A rows) :
    rows.length ≤ (pending f A).card := by
  induction run with
  | stop => simp
  | step win _ ih => simpa using Nat.succ_le_of_lt (ih.trans_lt (shrinks win))

theorem rows_spec (hz : z ∈ sites f) (h : Valid f A l) (run : Rows f z A rows) (t : ℝ) (r : ℕ) :
    (t,r) ∈ rows ↔ (∃ i ∈ pending f A, price i = t) ∧ r = count z.2 t := by
  induction run generalizing l with
  | stop e => simp [e]
  | @step A j rest win tail ih =>
    obtain ⟨now,change,u,_,valid⟩ := theorem5 h win
    obtain ⟨eq,top⟩ := next_price h win
    rw [List.mem_cons,Prod.mk.injEq,eq,(stored_correct now hz).1,ih valid]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨⟨i,hi,rfl⟩,e⟩)
      · exact ⟨⟨j,win.1,rfl⟩,rfl⟩
      obtain ⟨m,n⟩ := mem_sdiff.mp hi
      exact ⟨⟨i,mem_sdiff.mpr ⟨m,fun a => n (mem_union_left _ a)⟩,rfl⟩,e⟩
    rintro ⟨⟨i,hi,rfl⟩,rfl⟩
    rcases lt_or_eq_of_le (top i hi) with lt|e
    · have m := (mem_sdiff.mp hi).1
      exact Or.inr ⟨⟨i,mem_sdiff.mpr ⟨m,fun a => not_le_of_gt lt ((change i m).mp a)⟩,rfl⟩,rfl⟩
    exact Or.inl ⟨e,by rw [e]⟩

def Sweep (w : ℝ) (c : Forest) := Rows (node w c empty) (w,c) ∅

theorem output (run : Sweep w c rows) (t : ℝ) (r : ℕ) :
    (t,r) ∈ rows ↔ t ∈ breaks (node w c empty) ∧ r = count c t := by
  let f := node w c empty
  have hz : (w,c) ∈ sites f := by simp [f,sites]
  obtain ⟨b,_,top⟩ := (sites f).exists_max_image price ⟨_,hz⟩
  have h : Valid f ∅ (price b) := fun i hi => iff_of_false (by simp) (not_lt.mpr (top i hi))
  rw [rows_spec hz h run,← site_price,mem_image]
  simp [pending,f]

/-- Interpreting a row on its half-open price interval. The endpoint 0
uses the actual zero-price count, even if there are zero thresholds. -/
def Table (_w : ℝ) (c : Forest) (rows : List (ℝ × ℕ)) :=
  (0,count c 0) :: rows

theorem table_spec (run : Sweep w c rows) (t : ℝ) (r : ℕ) :
    (t,r) ∈ Table w c rows ↔ t ∈ grid (node w c empty) ∧ r = count c t := by
  rw [Table,List.mem_cons,Prod.mk.injEq,output run,grid,mem_insert]
  by_cases ht : t = 0 <;> simp [ht]

theorem theorem2 (run : Sweep w c rows) {t : ℝ} {r : ℕ}
    (mem : (t,r) ∈ Table w c rows) (tl : t ≤ l)
    (gap : ∀ p n, (p,n) ∈ Table w c rows → t < p → l < p)
    {m : Mask} {a : ℝ} {n : ℕ} (e : Eligible l c m a n)
    (best : ∀ u b j, Eligible l c u b j →
      w+b-l*((1+j : ℕ):ℝ) ≤ w+a-l*((1+n : ℕ):ℝ)) :
    r = 1+n := by
  have eq := constant_on c tl (by
    intro p hp
    exact gap p _ ((table_spec run _ _).mpr ⟨by simp [grid,breaks,hp],rfl⟩))
  rw [((table_spec run t r).mp mem).2,(lemma4 e best).2.2]
  unfold count; rw [eq]

/-- Charge initialization, one heap extraction and ≤ h ancestor updates
per emitted price, with unit costs supplied by the heap model. -/
theorem sweep_cost (run : Sweep w c rows) (h d : ℕ) :
    let n := nodes (node w c empty)
    n + rows.length * (h + h*d) ≤ n*(1+h*(1+d)) := by
  have a := (rows_length run).trans ((card_le_card sdiff_subset).trans (site_count _))
  dsimp only
  nlinarith only [Nat.mul_le_mul_right (h+h*d) a]

theorem decreasing_rows (h : Valid f A l) (run : Rows f z A rows) (hz : z ∈ sites f) :
    rows.Pairwise (fun a b => b.1 < a.1) := by
  induction run generalizing l with
  | stop => simp
  | @step A j rest win tail ih =>
    obtain ⟨_,change,u,_,valid⟩ := theorem5 h win
    rw [List.pairwise_cons]
    refine ⟨?_,ih valid⟩
    rintro ⟨t,r⟩ mem
    obtain ⟨⟨i,hi,rfl⟩,_⟩ := (rows_spec hz valid tail t r).mp mem
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    rw [(next_price h win).1]
    exact lt_of_not_ge fun p => n ((change i m).mpr p)

/-- A least feasible table row exists. It minimizes price over all
nonnegative real prices, not just the finite table. -/
theorem table_scan (run : Sweep w c rows) {B : ℝ} (hb : 1 ≤ B) :
    ∃ t r, (t,r) ∈ Table w c rows ∧ 0 ≤ t ∧ (r:ℝ) ≤ B ∧
      ∀ u j, (u,j) ∈ Table w c rows → 0 ≤ u → (j:ℝ) ≤ B → t ≤ u := by
  obtain ⟨t,m,fit,least⟩ := scan c hb
  have ht : t ∈ grid (node w c empty) := by
    simp [grid,breaks] at m ⊢
    tauto
  refine ⟨t,_,(table_spec run _ _).mpr ⟨ht,rfl⟩,fit.1,fit.2,?_⟩
  intro u j hj hu b
  rw [((table_spec run _ _).mp hj).2] at b
  exact least _ ⟨hu,b⟩

theorem table_tail (run : Sweep w c rows) (hf : Nonneg c) {C p : ℝ} (hC : 1 < C)
    (hp : 1 ≤ p) {n r : ℕ} {a : ℝ} (h : Feasible c a n)
    (hl : 0 ≤ l)
    (chosen : (l,r) ∈ Table w c rows) (fit : (r:ℝ) ≤ C*(1+n:ℝ))
    (least : ∀ u j, (u,j) ∈ Table w c rows → 0 ≤ u → (j:ℝ) ≤ C*(1+n:ℝ) → l ≤ u) :
    r = count c l ∧ Fits c (C*(1+n:ℝ)) l ∧ (total c - (pick l c).1)^(1/p) ≤
      (1+1/(C-1))^(1/p) * (total c - a)^(1/p) := by
  have eq := ((table_spec run _ _).mp chosen).2
  rw [eq] at fit
  have pos := sub_pos.mpr hC
  have ll : ∀ u, Fits c (C*(1+n:ℝ)) u → l ≤ u := by
    intro u hu
    obtain ⟨v,hv,v0,vu,e⟩ := endpoint c hu.1
    have gv : v ∈ grid (node w c empty) := by
      simp [grid,breaks] at hv ⊢
      tauto
    exact (least v _ ((table_spec run _ _).mpr ⟨gv,rfl⟩) v0
      (by simpa [count,e] using hu.2)).trans vu
  refine ⟨eq,⟨hl,fit⟩,?_⟩
  rw [← Real.mul_rpow (by positivity) (sub_nonneg.mpr (captured hf h))]
  exact Real.rpow_le_rpow (sub_nonneg.mpr (captured hf (pick_spec l c).1))
    (tail_bound hf hC h hl ll) (div_nonneg zero_le_one (by linarith))

end Papers.Tree
