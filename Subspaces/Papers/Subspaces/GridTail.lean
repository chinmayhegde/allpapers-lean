import Papers.Subspaces.Plans

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

def familyAt (n : ℕ) (B : ℝ) : Model (Graph.Vec (Fin n × Fin n)) :=
  {W | ∃ p : Plan n, p.space = W ∧ (p.cost:ℝ) ≤ B}

def allPlans (n : ℕ) : Model (Graph.Vec (Fin n × Fin n)) := Set.range (Plan.space (n := n))

open Classical in
def cost (W : Space) : ℝ :=
  if h : ∃ j, Hist univ j W then (Nat.find h : ℝ) else 0

theorem min_cost (p : Plan n) : cost p.space ≤ p.cost := by
  classical
  have h : ∃ j, Hist univ j p.space := ⟨_,p.valid⟩
  rw [cost,dif_pos h]
  exact_mod_cast Nat.find_min' h p.valid

theorem realizes {W : Space} (hw : W ∈ allPlans n) :
    ∃ p : Plan n, p.space = W ∧ (p.cost:ℝ) = cost W := by
  classical
  obtain ⟨w,rfl⟩ := hw
  have h : ∃ j, Hist univ j w.space := ⟨_,w.valid⟩
  exact ⟨⟨_,_,Nat.find_spec h⟩,rfl,by simp [cost,h]⟩

theorem lift_price {x : Img} {α : ℝ} (ha : 1 ≤ α) {O : ℝ → Plan n}
    (ho : PriceOracle x α O) : Oracle x (allPlans n) cost α (fun t => (O t).space) := by
  intro t ht
  refine ⟨⟨O t,rfl⟩,fun W hw => ?_⟩
  obtain ⟨p,rfl,c⟩ := realizes hw
  rw [← c]
  exact (ho t ht p).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (min_cost _) (div_nonneg ht (by linarith))) _)

/-- For a finite grid any positive residual has positive separation.
Computing this alternative gap by enumeration has no near-linear time claim. -/
theorem finite_gap (x : Img) :
    ∃ D : ℝ, 0 < D ∧ ∀ W ∈ allPlans n, x ∉ W → D ≤ err x W := by
  classical
  letI := finite_plans n
  letI := Fintype.ofFinite (Plan n)
  let T := univ.filter (fun p : Plan n => x ∉ p.space)
  by_cases h : T.Nonempty
  · obtain ⟨q,hq,e⟩ := exists_min_image T (fun p => err x p.space) h
    have ne := (mem_filter.mp hq).2
    refine ⟨err x q.space,lt_of_le_of_ne (sq_nonneg _) (Ne.symm (mt err_zero.mp ne)),?_⟩
    rintro _ ⟨p,rfl⟩ hx
    exact e p (mem_filter.mpr ⟨mem_univ p,hx⟩)
  refine ⟨1,one_pos,?_⟩
  rintro _ ⟨p,rfl⟩ hx
  exact (h ⟨p,mem_filter.mpr ⟨mem_univ p,hx⟩⟩).elim

theorem grid_tail (x : Img) (hn : 0 < n) {α k ε D : ℝ} {O : ℝ → Plan n}
    (ho : PriceOracle x α O) (ha : 1 ≤ α) (hk : 1 ≤ k) (he : 0 < ε)
    (hd : 0 < D) (sep : ∀ W ∈ allPlans n, x ∉ W → D ≤ err x W) :
    let U := histogramTail x (fun t => (O t).space) cost D (1+1/ε) α ε k
    U ∈ familyAt n ((1+1/ε)*α*k) ∧
    ∀ W ∈ familyAt n k, ‖x-P U x‖ ≤ (1+ε)*‖x-P W x‖ := by
  intro U
  have hg : ∀ W ∈ allPlans n, 0 ≤ cost W := by
    intro W hw
    obtain ⟨p,_,e⟩ := realizes hw
    rw [← e]
    positivity
  have hv : 1 < 1+1/ε := by linarith [one_div_pos.mpr he]
  have h (p : Plan n) (hp : (p.cost:ℝ) ≤ k) :=
    tail_search (lift_price ha ho) hg (by linarith : 0 < α) (by linarith : 0 < k)
      hd hv he sep (show p.space ∈ allPlans n from ⟨p,rfl⟩) ((min_cost p).trans hp)
  obtain ⟨hw,hc,_⟩ := h (plain hn) (by simpa [plain] using hk)
  obtain ⟨q,eq,ce⟩ := realizes hw
  refine ⟨⟨q,eq,ce.le.trans hc⟩,?_⟩
  rintro W ⟨p,rfl,hp⟩
  have t := (h p hp).2.2
  rw [add_sub_cancel_left,one_div_one_div] at t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact t.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (sq_nonneg _))

end
end Papers.Subspaces.Grid
