import Papers.Subspaces.Plans
import Mathlib.Tactic.IntervalCases

open Finset
namespace Papers.Subspaces.Grid
noncomputable section

abbrev Point := Fin 3 × Fin 3
def center : Point := (1,1)
def cross : Finset Point := {(0,1),(2,1),(1,0),(1,2)}
def lost (c : Slice) := cross.filter fun q => test c q ≠ test c center

theorem lost_bound (c : Slice) : (lost c).card ≤ 1 := by
  cases c with
  | left j | right j | top j | bottom j =>
    by_cases h : j ≤ 2
    · interval_cases j <;> decide
    · have a (i : Fin 3) : i.val < j := by omega
      have b (i : Fin 3) : ¬j ≤ i.val := by omega
      simp [lost,test,a,b]

theorem remain (A : Finset Point) (c : Slice) :
    (A ∩ cross).card ≤
      ((if test c center then yes A c else no A c) ∩ cross).card + 1 := by
  let B := if test c center then yes A c else no A c
  have sub : A ∩ cross ⊆ (B ∩ cross) ∪ lost c := by
    intro q h
    obtain ⟨a,b⟩ := mem_inter.mp h
    by_cases e : test c q = test c center
    · exact mem_union_left _ (mem_inter.mpr ⟨by
        unfold B
        split <;> simp_all [yes,no],b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (lost_bound c) _))

theorem tied {A : Finset Point} {m : ℕ} {U : Submodule ℝ (Graph.Vec Point)}
    (h : Hist A m U) (hc : center ∈ A) (size : m ≤ (A ∩ cross).card) :
    ∃ q ∈ A ∩ cross, ∀ x ∈ U, x center = x q := by
  induction h with
  | leaf _ =>
    obtain ⟨q,hq⟩ := card_pos.mp size
    refine ⟨q,hq,?_⟩
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [tile,hc,(mem_inter.mp hq).1]
  | @split S i j L R c y z ih ik =>
    have r := remain S c
    have yp := y.bounds.1
    have zp := z.bounds.1
    by_cases e : test c center
    · rw [if_pos e] at r
      obtain ⟨q,hq,b⟩ := ih (mem_filter.mpr ⟨hc,e⟩) (by omega)
      obtain ⟨h1,h2⟩ := mem_inter.mp hq
      obtain ⟨g,t⟩ := mem_filter.mp h1
      refine ⟨q,mem_inter.mpr ⟨g,h2⟩,?_⟩
      intro x hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
      simp [b u hu,z.support hv center (by simp [no,e]),z.support hv q (by simp [no,t])]
    rw [if_neg e] at r
    obtain ⟨q,hq,b⟩ := ik (mem_filter.mpr ⟨hc,e⟩) (by omega)
    obtain ⟨h1,h2⟩ := mem_inter.mp hq
    obtain ⟨g,t⟩ := mem_filter.mp h1
    refine ⟨q,mem_inter.mpr ⟨g,h2⟩,?_⟩
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    simp [b v hv,y.support hu center (by simp [yes,e]),y.support hu q (by simp [yes,t])]

/-- The proof of Theorem 26 uses peak squared entry ≤ optimum for k ≥ 4.
Already on a three by three grid a center spike requires five pieces. -/
theorem four_failure (p : Plan 3) (h : p.cost ≤ 4) :
    value (tile {center}) p < (tile {center} center)^2 := by
  obtain ⟨q,hq,e⟩ := tied p.valid (mem_univ _)
    (by rw [univ_inter,show cross.card = 4 by decide]; exact h)
  have ne : q ≠ center := by
    rintro rfl
    exact (show center ∉ cross by decide) (mem_inter.mp hq).2
  have bad : tile {center} ∉ p.space := by
    intro u
    simpa [tile,ne] using e _ u
  have pos : 0 < err (tile {center}) p.space :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (mt err_zero.mp bad))
  have unit : ‖tile {center}‖^2 = (tile {center} center)^2 := by
    simp [PiLp.norm_sq_eq_of_L2,tile]
  unfold err at pos
  unfold value mass
  linarith only [unit,pos,energy p.space (tile {center})]

end
end Papers.Subspaces.Grid
