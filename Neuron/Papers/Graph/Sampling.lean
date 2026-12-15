import Papers.Graph.Coding
import Papers.Graph.Certified
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory
open scoped ENNReal

namespace Papers.Graph
noncomputable section
variable {ι : Type} [DecidableEq ι] {G : Network ι} {g k : ℕ} {B : ℝ}

/-- The component count must also grow when the residual has two pieces. -/
theorem repeated {U : Finset ι} {j : ℕ} (a : unions (WGM G g k B) j U) :
    WGM G (j*g) (j*k) (j*B) U := by
  induction j generalizing U with
  | zero =>
    have e : U = ∅ := a
    subst U; exact empty_model _ _ (by simp)
  | succ j ih =>
    obtain ⟨V,W,hv,hw,rfl⟩ := a
    simpa [Nat.succ_mul,add_mul] using merge (ih hv) hw

def enlarged (G : Network ι) (g k : ℕ) (B : ℝ) := WGM G (202*g) (1206*k) (1206*B)

theorem envelope {S T U : Finset ι} (s : WGM G g k B S)
    (t : Targets G g k B T) (u : unions (Heads G g k B) 100 U) :
    enlarged G g k B ((S ∪ T) ∪ U) := by
  have a := merge (merge s t) (repeated u)
  unfold enlarged
  convert a using 1 <;> push_cast <;> ring

variable [Fintype ι] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem union_of_enlarged {A : Vec ι →ₗ[ℝ] F}
    (h : ∀ S, enlarged G g k B S → RIP A (coord S) 0.001) :
    UnionRIP A (WGM G g k B) (Targets G g k B) (Heads G g k B) :=
  fun _ s _ t _ u => h _ (envelope s t u)

/-- A distribution-free reduction from fixed-subspace failure to
uniform recovery. The Gaussian fixed-subspace tail is an external input. -/
theorem sampling {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Vec ι →ₗ[ℝ] F) (sym : Undirected G)
    {ρ q : ℕ} {f : Code.Table ι ρ} (ports : Code.Ports G f)
    (hq : 0 < q) (scale : 1206*B ≤ (1206*(k:ℝ)+202*g)*q)
    (δ : ℝ≥0∞) (fixedSpace : ∀ S : Finset ι, S.card ≤ 202*g+1206*k →
      μ {ω | ¬ RIP (A ω) (coord S) 0.001} ≤ δ) :
    μ {ω | ¬ UnionRIP (A ω) (WGM G g k B) (Targets G g k B) (Heads G g k B)} ≤
      (Code.bound (Fintype.card ι) (202*g) (1206*k) q ρ : ℝ≥0∞)*δ := by
  classical
  let M := Finset.univ.filter (enlarged G g k B)
  let fail := fun S : Finset ι => {ω | ¬ RIP (A ω) (coord S) 0.001}
  have size : M.card ≤ Code.bound (Fintype.card ι) (202*g) (1206*k) q ρ :=
    Code.atMost sym ports hq _ _ (B := 1206*B) (by push_cast; exact scale) M
      (fun _ h => (Finset.mem_filter.mp h).2)
  refine le_trans (b := μ (⋃ S ∈ M, fail S)) ?_ ?_
  · apply measure_mono
    intro ω bad
    by_contra no
    apply bad
    apply union_of_enlarged
    intro S hs
    by_contra h
    exact no (Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,h⟩⟩)
  apply (measure_biUnion_finset_le (μ := μ) M fail).trans
  refine le_trans (b := ∑ _S ∈ M, δ) ?_ ?_
  · apply Finset.sum_le_sum
    intro S hs
    exact fixedSpace _ (size_bound (Finset.mem_filter.mp hs).2)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by simp)
end
end Papers.Graph
