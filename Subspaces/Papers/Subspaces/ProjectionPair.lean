import Papers.Subspaces.Refinement
import Papers.Subspaces.Head

open scoped InnerProductSpace
open Finset
namespace Papers.Subspaces.Grid
noncomputable section
variable {n : ℕ}
local notation "Cell" => Fin n × Fin n
local notation "Img" => Graph.Vec (Fin n × Fin n)
local notation "Space" => Submodule ℝ (Graph.Vec (Fin n × Fin n))

/-- A common refinement budget for the two algorithms. -/
def Refines (M : Model Img) (K : ℕ) :=
  ∀ W ∈ M, ∃ p : Plan n, p.cost ≤ K ∧ W ≤ p.space

theorem projections {M : Model Img} {K : ℕ} {α ε : ℝ}
    (hn : 0 < n) (hk : 0 < K) (ha : 1 ≤ α) (he : 0 < ε) (small : ε < 1)
    (cover : Refines M K) :
    ∃ H T, Head M (familyAt n (4*(α*K)/ε+4)) (1-ε) H ∧
      Tail M (familyAt n ((1+1/ε)*α*K)) (1+ε) T := by
  choose O ho using fun x : Img => exact_oracle x hn ha
  choose D pos gap using fun x : Img => finite_gap x
  let H := fun x => (runHead x hn (O x) α ε K).space
  let T := fun x => histogramTail x (fun t => (O x t).space) cost (D x)
    (1+1/ε) α ε K
  refine ⟨H,T,fun x => ?_,fun x => ?_⟩
  · have g := head_search (ho x) hn ha hk he small
    refine ⟨⟨_,rfl,g.1⟩,fun W hw => ?_⟩
    obtain ⟨p,c,le⟩ := cover W hw
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    exact (mul_le_mul (by nlinarith : (1-ε)^2 ≤ 1-ε) (mass_mono x le)
      (sq_nonneg _) (by linarith)).trans (g.2 p c)
  · have g := grid_tail x hn (ho x) ha (by exact_mod_cast hk : (1:ℝ) ≤ K) he (pos x) (gap x)
    refine ⟨g.1,fun W hw => ?_⟩
    obtain ⟨p,c,le⟩ := cover W hw
    have h := g.2 p.space ⟨p,rfl,by exact_mod_cast c⟩
    exact h.trans (mul_le_mul_of_nonneg_left (best_approx p.space x
      (le (W.orthogonalProjection x).property)) (by positivity))

theorem hierarchical_pair {K : ℕ} {ε : ℝ}
    (hn : 0 < n) (hk : 0 < K) (he : 0 < ε) (small : ε < 1) :
    ∃ H T, Head (familyAt n K) (familyAt n (4*K/ε+4)) (1-ε) H ∧
      Tail (familyAt n K) (familyAt n ((1+1/ε)*K)) (1+ε) T := by
  have h : Refines (familyAt n K) K := by
    rintro _ ⟨p,rfl,c⟩
    exact ⟨p,by exact_mod_cast c,le_rfl⟩
  simpa using projections hn hk le_rfl he small h

/-- This model also allows overlaps. -/
def rectangleModel (n k : ℕ) : Model (Graph.Vec (Fin n × Fin n)) :=
  {W | ∃ a : Fin k → Code n, W ≤ dictionary a}

theorem rectangle_pair (k : ℕ) {ε : ℝ} (hn : 0 < n) (he : 0 < ε) (small : ε < 1) :
    let K : ℕ := (2*k+1)^2
    ∃ H T, Head (rectangleModel n k) (familyAt n (4*K/ε+4)) (1-ε) H ∧
      Tail (rectangleModel n k) (familyAt n ((1+1/ε)*K)) (1+ε) T := by
  intro K
  have h : Refines (rectangleModel n k) K := by
    rintro _ ⟨a,le⟩
    obtain ⟨p,hp,sub⟩ := tile_cover a hn
    exact ⟨p,hp,le.trans sub⟩
  simpa using projections hn (by unfold K; positivity) le_rfl he small h

open MeasureTheory Real Graph.Normal
open scoped ENNReal

theorem model_rip {rows k : ℕ} {δ ε : ℝ} (hr : 0 < rows)
    (hd : 0 < δ) (hd' : δ ≤ 2) (he : 0 < ε)
    (size : 128 * log (((n:ℝ)+1)^(4*k)*40000^k*2/ε) / δ^2 ≤ rows) :
    iid Cell rows {r | ¬ ∀ W ∈ rectangleModel n k, RIP (matrix r) W δ} ≤
      ENNReal.ofReal ε := by
  refine le_trans (measure_mono ?_) (rectangle_rip hr hd hd' he size)
  intro r bad ok
  apply bad
  rintro W ⟨a,h⟩ u hu
  exact ok a u (h hu)

end
end Papers.Subspaces.Grid
