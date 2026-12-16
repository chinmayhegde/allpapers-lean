import Papers.Graph.Tour
import Mathlib.Algebra.Group.Fin.Basic

namespace Papers.Subspaces
noncomputable section

open Papers.Graph

variable {V : Type} [DecidableEq V] {n : ℕ} [NeZero n]
  {G : Network V}

/-- The closed tour has a padded repeat of its root. -/
def window (τ : Fin n → V) (i : Fin n) (m : ℕ) :=
  (Finset.range m).image fun j : ℕ => τ (i+j)

theorem window_walk {τ : Fin n → V}
    (step : ∀ i, τ i = τ (i+1) ∨ G (τ i) (τ (i+1)) 0) (i : Fin n) (m : ℕ) :
    Walk G (τ (i+m)) (window τ i (m+1)) 0 := by
  induction m with
  | zero => simpa [window] using (Walk.one (G := G) (τ i))
  | succ m ih =>
    have e : window τ i (m+1+1) = insert (τ (i+m+1)) (window τ i (m+1)) := by
      unfold window
      rw [Finset.range_add_one,Finset.image_insert,Nat.cast_succ,add_assoc]
    rw [e,Nat.cast_succ,← add_assoc]
    rcases step (i+m) with h|h
    · rw [← h,Finset.insert_eq_of_mem (walk_info ih).1]
      exact ih
    simpa using ih.step h le_rfl

variable [Fintype V]

omit [Fintype V] in
theorem starts {τ : Fin n → V} (surj : Function.Surjective τ) (v : V) {m : ℕ} (hm : m ≤ n) :
    m ≤ (Finset.univ.filter (fun i => v ∈ window τ i m)).card := by
  obtain ⟨r,rfl⟩ := surj v
  let f := fun j : ℕ => r - (j : Fin n)
  have inj : Set.InjOn f (Finset.range m) := by
    intro j hj k hk h
    have eq := sub_right_inj.mp (show r - (j : Fin n) = r - k from h)
    have eq' := congrArg Fin.val eq
    simpa [Fin.val_natCast,Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans_le hm),
      Nat.mod_eq_of_lt ((Finset.mem_range.mp hk).trans_le hm)] using eq'
  have sub : (Finset.range m).image f ⊆ Finset.univ.filter (fun i => τ r ∈ window τ i m) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
      ⟨j,hj,by simp [f]⟩⟩
  simpa only [Finset.card_image_of_injOn inj,Finset.card_range] using Finset.card_le_card sub

/-- A maximum-prize cyclic window on a double tour. Connectedness is certified
by a spanning tree, so on a tree the selected vertices form a subtree. -/
theorem cyclic_window {τ : Fin n → V} (surj : Function.Surjective τ)
    (step : ∀ i, τ i = τ (i+1) ∨ G (τ i) (τ (i+1)) 0)
    (len : n = 2*Fintype.card V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {s : ℕ} (hs : 0 < s) (bound : s ≤ Fintype.card V) :
    ∃ i k d, Spans G (window τ i (2*s)) 1 k d ∧
      (window τ i (2*s)).card ≤ 2*s ∧
      s / (Fintype.card V : ℝ) * (∑ v, w v) ≤ ∑ v ∈ window τ i (2*s), w v := by
  let value := fun i => ∑ v ∈ window τ i (2*s), w v
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ value Finset.univ_nonempty
  have walk := window_walk step i (2*s-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)] at walk
  obtain ⟨k,d,h,_⟩ := walk_tree walk
  refine ⟨i,k,d,h,Finset.card_image_le.trans (Finset.card_range _).le,?_⟩
  have double : (2*s : ℝ) * (∑ v, w v) ≤ ∑ j, value j := by
    calc
      _ ≤ ∑ v : V, ∑ j : Fin n, if v ∈ window τ j (2*s) then w v else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro v _
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hw v)
        exact_mod_cast starts surj v (show 2*s ≤ n by omega)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have high := double.trans (Finset.sum_le_sum best)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,len,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat] at high
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hs.trans_le bound
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  unfold value at high
  linarith only [high]

/-- Tour of a star, visiting four leaves in order. Only the center and last
leaf have weight one. No six consecutive first-visit scores meet line 16. -/
theorem star_failure :
    let score := fun j : ℕ => if j = 0 ∨ j = 7 then (1:ℝ) else 0
    ∀ i : ℕ, i+6 ≤ 9 →
      (∑ j ∈ Finset.range 6, score (i+j)) < 3/5 * (∑ j ∈ Finset.range 9, score j) := by
  intro score i h
  have hi : i ≤ 3 := by omega
  interval_cases i <;> simp only [Finset.sum_range_succ,Finset.sum_range_zero] <;> norm_num [score]

end
end Papers.Subspaces
