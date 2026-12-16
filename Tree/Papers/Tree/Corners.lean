import Papers.Tree.Support

open Filter Set
open scoped Topology
noncomputable section
namespace Papers.Tree
open Forest

/-- Breakpoints that are visible from the top of a forest. A child
breakpoint above the parent's threshold is hidden by clipping. -/
def visible : Forest → Finset ℝ
  | empty => ∅
  | node w c s => insert (threshold w c)
      ((visible c).filter (fun t => t < threshold w c) ∪ visible s)

theorem piece (f : Forest) {l r : ℝ} (lr : l ≤ r)
    (same : ∀ t ∈ visible f, l < t → r < t) : pick l f = pick r f := by
  induction f with
  | empty => rfl
  | node w c s i j =>
    simp only [visible,Finset.mem_insert,Finset.mem_union,Finset.mem_filter] at same
    have eq := j fun t h => same t (.inr (.inr h))
    by_cases p : l < threshold w c
    · have q := same _ (.inl rfl) p
      have e := i (by
        intro t h lt
        by_cases a : t < threshold w c
        · exact same t (.inr (.inl ⟨h,a⟩)) lt
        exact q.trans_le (le_of_not_gt a))
      simp only [pick,active,p,q,if_true,eq,e]
    have q : ¬r < threshold w c := fun h => p (lr.trans_lt h)
    simp only [pick,active,p,q,if_false,eq]

theorem fewer (f : Forest) {l r : ℝ} (lr : l < r) :
    (pick r f).2 ≤ (pick l f).2 := by
  have a := optimal (pick_spec l f).1 r
  have b := optimal (pick_spec r f).1 l
  rw [← (pick_spec r f).2] at a
  rw [← (pick_spec l f).2] at b
  suffices ((pick r f).2 : ℝ) ≤ (pick l f).2 by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lr)
  linarith only [a,b]

theorem jump (f : Forest) {l r : ℝ} (lr : l < r) (mem : r ∈ visible f) :
    (pick r f).2 < (pick l f).2 := by
  induction f with
  | empty => simp [visible] at mem
  | node w c s i j =>
    have a := fewer c lr
    have b := fewer s lr
    simp only [visible,Finset.mem_insert,Finset.mem_union,Finset.mem_filter] at mem
    simp only [pick,active]
    by_cases h : r < threshold w c
    · rw [if_pos h,if_pos (lr.trans h)]
      rcases mem with eq|⟨m,_⟩|m
      · exact (ne_of_lt h eq).elim
      · have := i m; dsimp; omega
      · have := j m; dsimp; omega
    rw [if_neg h]
    by_cases p : l < threshold w c
    · rw [if_pos p]; dsimp; omega
    rw [if_neg p]
    exact j (mem.resolve_left (fun e => p (lr.trans_eq e)) |>.resolve_left (fun m => h m.2))

theorem locally_fixed (f : Forest) {t : ℝ} (miss : t ∉ visible f) :
    ∀ᶠ r in 𝓝 t, pick r f = pick t f := by
  have e (u : ℝ) (hu : u ∈ visible f) : ∀ᶠ r in 𝓝 t, r < u ↔ t < u := by
    rcases lt_or_gt_of_ne (show t ≠ u by rintro rfl; exact miss hu) with a|a
    · filter_upwards [gt_mem_nhds a] with r hr using iff_of_true hr a
    filter_upwards [lt_mem_nhds a] with r hr using iff_of_false (not_lt.mpr hr.le) (not_lt.mpr a.le)
  filter_upwards [eventually_all_finset (visible f) |>.mpr e] with r hr
  rcases le_total r t with h|h
  · exact piece f h fun u hu => (hr u hu).mp
  exact (piece f h fun u hu => (hr u hu).mpr).symm

/-- Corners of the piecewise affine value are exactly the points without
an affine neighborhood. -/
theorem corners (f : Forest) (t : ℝ) :
    t ∈ visible f ↔ ¬ ∃ a b : ℝ, ∀ᶠ r in 𝓝 t, value r f = a-r*b := by
  constructor
  · rintro ht ⟨a,b,h⟩
    obtain ⟨ε,pos,ok⟩ := Metric.eventually_nhds_iff.mp h
    let l := t-ε/2
    let s := t-ε/4
    let r := t+ε/2
    have ls : l < s := by unfold l s; linarith
    have st : s < t := by unfold s; linarith
    have tr : t < r := by unfold r; linarith
    have line (x : ℝ) (x1 : l ≤ x) (x2 : x ≤ r) : value x f = a-x*b := by
      apply ok
      rw [Real.dist_eq,abs_lt]
      unfold l at x1; unfold r at x2
      constructor <;> linarith
    have slope (u y z : ℝ) (uy : u < y) (yz : y < z)
        (lo : l ≤ u) (hi : z ≤ r) : ((pick y f).2:ℝ) = b := by
      have p := (pick_spec y f).2
      have q := optimal (pick_spec y f).1 u
      have v := optimal (pick_spec y f).1 z
      rw [line y (lo.trans uy.le) (yz.le.trans hi)] at p
      rw [line u lo (uy.le.trans (yz.le.trans hi))] at q
      rw [line z (lo.trans (uy.le.trans yz.le)) hi] at v
      apply le_antisymm
      · apply le_of_mul_le_mul_left _ (sub_pos.mpr uy)
        linarith only [p,q]
      apply le_of_mul_le_mul_left _ (sub_pos.mpr yz)
      linarith only [p,v]
    have ne : ((pick t f).2:ℝ) < (pick s f).2 := by exact_mod_cast jump f st ht
    rw [slope s t r st tr ls.le le_rfl,slope l s t ls st le_rfl tr.le] at ne
    exact (lt_irrefl _ ne)
  intro no
  by_contra miss
  apply no
  refine ⟨(pick t f).1,(pick t f).2,?_⟩
  filter_upwards [locally_fixed f miss] with r hr
  rw [← (pick_spec r f).2,hr]

/-- Corrected Lemma 3. The forced size has a left jump precisely at
visible breakpoints of the children. The gain also jumps at positive prices. -/
theorem forced_jumps (w : ℝ) (c : Forest) {t : ℝ} (ht : 0 < t) :
    (t ∈ visible c ↔ ∀ l < t, count c t < count c l) ∧
    (t ∈ visible c ↔ ∀ l, 0 < l → l < t → gain w c t < gain w c l) := by
  have prev (miss : t ∉ visible c) : ∃ l, 0 < l ∧ l < t ∧ pick l c = pick t c := by
    have ev : ∀ᶠ l in 𝓝[<] t, 0 < l ∧ l < t ∧ pick l c = pick t c := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),self_mem_nhdsWithin,
        (locally_fixed c miss).filter_mono nhdsWithin_le_nhds] with l a b e using ⟨a,b,e⟩
    exact ev.exists
  constructor
  · refine ⟨fun m l h => Nat.add_lt_add_left (jump c h m) 1,?_⟩
    intro h
    by_contra miss
    obtain ⟨l,_,lt,e⟩ := prev miss
    have z := h l lt
    simp [count,e] at z
  refine ⟨?_,?_⟩
  · intro m l pos lt
    have v := optimal (pick_spec t c).1 l
    rw [← (pick_spec l c).2] at v
    have u : ((pick t c).2:ℝ) < (pick l c).2 := by exact_mod_cast jump c lt m
    unfold gain
    linarith only [v,mul_lt_mul_of_pos_left u pos]
  intro h
  by_contra miss
  obtain ⟨l,pos,lt,e⟩ := prev miss
  have z := h l pos lt
  simp [gain,e] at z

end Papers.Tree
