import Papers.Embedding
import Papers.NuMax.Realization

open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.NuMax
/-- Lemma 1 with an explicit probability and dimension. A line per
point suffices even if some points coincide or are zero. -/
theorem johnson_lindenstrauss {V : Type} [Fintype V] (X : Finset (Vec V))
    {n : ℕ} (hn : 0 < n) {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε)
    (size : 128 * Real.log ((X.card:ℝ)^2*40000^2*2 / ε) / δ^2 ≤ n) :
    iid V n {r | ¬∀ x ∈ X, ∀ y ∈ X,
      (1-δ)*‖x-y‖^2 ≤ ‖matrix r x - matrix r y‖^2 ∧
      ‖matrix r x - matrix r y‖^2 ≤ (1+δ)*‖x-y‖^2} ≤ ENNReal.ofReal ε := by
  have h := secants hn hd (by linarith) X (fun x => Submodule.span ℝ {x})
    (k := 1) (fun x _ => by simpa using finrank_span_le_card (R := ℝ) ({x} : Set (Vec V)))
    (X := ↑X) (fun x hx => ⟨x,hx,Submodule.subset_span (by simp)⟩)
  have t := threshold (m := X.card^2) (k := 2) he hd (n := n) (by push_cast; exact size)
  rw [Nat.cast_pow] at t
  apply le_trans _ (h.trans t)
  apply measure_mono
  intro r bad ok
  apply bad
  intro x hx y hy
  simpa only [map_sub] using ok x hx y hy
end Papers.NuMax
