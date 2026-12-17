import Papers.Subspaces.GridTail

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))
open Graph

variable {k : ℕ}

def Covers (a : Fin k → Code n) (B : ℕ) (A : Finset Cell) :=
  ∃ j U, Hist A j U ∧ j ≤ B ∧ ∀ i, mask A (tile (rect (a i))) ∈ U

def FixedOn (f : ℕ → Slice) (T : Finset ℕ) (A : Finset Cell) :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ t ∈ T, test (f t) p = test (f t) q

theorem strips (a : Fin k → Code n) (f : ℕ → Slice)
    (mon : ∀ p : Cell, ∀ t u, t ≤ u → test (f t) p → test (f u) p)
    (T : Finset ℕ) (B : ℕ) (A : Finset Cell) (ha : A.Nonempty)
    (finish : ∀ S ⊆ A, S.Nonempty → FixedOn f T S → Covers a B S) :
    Covers a ((T.card+1)*B) A := by
  induction T using Finset.strongInductionOn generalizing A with
  | _ T ih =>
    by_cases h : T.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp h] at finish ⊢
      simpa using finish A (by exact Subset.rfl) ha (by simp [FixedOn])
    let t := T.max' h
    let L := yes A (f t)
    let R := no A (f t)
    have mt : t ∈ T := max'_mem _ _
    have sz : ((T.erase t).card+1)*B = T.card*B := by
      rw [card_erase_add_one mt]
    have small : T.card*B ≤ (T.card+1)*B := by gcongr; omega
    have subL : L ⊆ A := filter_subset _ _
    have subR : R ⊆ A := filter_subset _ _
    have right (hr : R.Nonempty) : Covers a B R := by
      apply finish R subR hr
      intro p hp q hq j hj
      have le : j ≤ t := le_max' _ _ hj
      have x : ¬test (f j) p := fun b => (mem_filter.mp hp).2 (mon p j t le b)
      have y : ¬test (f j) q := fun b => (mem_filter.mp hq).2 (mon q j t le b)
      simp_all only [Bool.not_eq_true]
    have left (hl : L.Nonempty) : Covers a (T.card*B) L := by
      rw [← sz]
      apply ih _ (erase_ssubset mt) L hl
      intro S ss ne un
      apply finish S (ss.trans subL) ne
      intro p hp q hq j hj
      by_cases e : j = t
      · subst j
        exact (mem_filter.mp (ss hp)).2.trans (mem_filter.mp (ss hq)).2.symm
      exact un _ hp _ hq j (mem_erase.mpr ⟨e,hj⟩)
    by_cases hl : L.Nonempty
    · obtain ⟨i,U,u,iu,eu⟩ := left hl
      by_cases hr : R.Nonempty
      · obtain ⟨j,V,v,jv,ev⟩ := right hr
        refine ⟨_,_,Hist.split (f t) u v,by rw [add_mul,one_mul]; omega,fun p => ?_⟩
        have eq (x : Img) : mask A x = mask L x + mask R x := by
          ext z
          by_cases b : test (f t) z <;> simp [L,R,yes,no,b]
        rw [eq]
        exact Submodule.add_mem_sup (eu p) (ev p)
      have e : L = A := filter_eq_self.mpr fun z hz =>
        Classical.byContradiction fun b => hr ⟨z,mem_filter.mpr ⟨hz,b⟩⟩
      rw [← e]
      exact ⟨_,_,u,iu.trans small,eu⟩
    have e : R = A := filter_eq_self.mpr fun z hz b => hl ⟨z,mem_filter.mpr ⟨hz,b⟩⟩
    have g := right (e.symm ▸ ha)
    rw [e] at g
    obtain ⟨j,V,v,jv,ev⟩ := g
    exact ⟨_,_,v,by rw [add_mul,one_mul]; omega,ev⟩

theorem tile_cover (a : Fin k → Code n) (hn : 0 < n) :
    ∃ p : Plan n, p.cost ≤ (2*k+1)^2 ∧ dictionary a ≤ p.space := by
  let X := (univ.image fun i => (a i).1.val) ∪ (univ.image fun i => (a i).2.1.val)
  let Y := (univ.image fun i => (a i).2.2.1.val) ∪ (univ.image fun i => (a i).2.2.2.val)
  have bound (f g : Fin k → ℕ) : (univ.image f ∪ univ.image g).card ≤ 2*k := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp [two_mul]
  have bx : X.card ≤ 2*k := bound _ _
  have by' : Y.card ≤ 2*k := bound _ _
  letI : NeZero n := ⟨hn.ne'⟩
  have cover : Covers a ((X.card+1)*((Y.card+1)*1)) univ := by
    apply strips a Slice.left (by simp [test]; intros; omega) X _ _ univ_nonempty
    intro S _ ne h
    apply strips a Slice.top (by simp [test]; intros; omega) Y _ _ ne
    intro A sub na g
    refine ⟨_,_,Hist.leaf na,le_rfl,fun i => ?_⟩
    obtain ⟨p,hp⟩ := na
    have eq (q : Cell) (hq : q ∈ A) : q ∈ rect (a i) ↔ p ∈ rect (a i) := by
      have l := h q (sub hq) p (sub hp) (a i).1.val (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      have r := h q (sub hq) p (sub hp) (a i).2.1.val (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
      have t := g q hq p hp (a i).2.2.1.val (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      have b := g q hq p hp (a i).2.2.2.val (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
      simp [test,rect] at l r t b ⊢
      omega
    have identity : mask A (tile (rect (a i))) = tile (rect (a i)) p • tile A := by
      ext q
      by_cases hq : q ∈ A
      · simp [tile,hq,eq q hq]
      simp [tile,hq]
    rw [identity]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨j,U,h,b,e⟩ := cover
  refine ⟨⟨j,U,h⟩,b.trans (by rw [sq,mul_one]; gcongr),Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  have eq (x : Img) : mask univ x = x := by ext; simp
  simpa only [eq] using e i

end
end Papers.Subspaces.Grid
