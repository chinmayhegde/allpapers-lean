import Papers.Phase.Iteration
import Papers.ModelCS.Random
import Papers.Core
import Papers.ModelCS.Deterministic

open scoped InnerProductSpace
namespace Papers.StructuredPhase
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable [FiniteDimensional ℝ E]

/-- Warm-started CoSaMP with a fixed phase vector throughout the inner loop. -/
theorem warm_start {A : E →ₗ[ℝ] F} {M : Set (Submodule ℝ E)} {x : E}
    (rip : ModelCS.FourRIP A M) (hx : ModelCS.Model M x)
    (a : ℕ → E) (signed : F) {ρ : ℝ}
    (phase : ‖signed-A x‖ ≤ ρ*‖x-a 0‖)
    (steps : ∀ i, ModelCS.Step A M signed (a i) (a (i+1))) (k : ℕ) :
    ‖x-a k‖ ≤ ((1/2:ℝ)^k + 15*ρ)*‖x-a 0‖ := by
  have h := iterate_bound (fun i => ‖x-a i‖) (1/2) (15*‖signed-A x‖) (by norm_num)
    (by
      intro i
      have hs : ModelCS.Step A M (A x+(signed-A x)) (a i) (a (i+1)) := by
        simpa using steps i
      dsimp
      linarith only [ModelCS.contraction rip hx hs]) k
  linarith only [h,phase,show 0 ≤ (1/2:ℝ)^k * ‖signed-A x‖ by positivity]

theorem outer {A : E →ₗ[ℝ] F} {M : Set (Submodule ℝ E)} {x : E}
    (rip : ModelCS.FourRIP A M) (hx : ModelCS.Model M x)
    (a : ℕ → ℕ → E) (signed : ℕ → F) (k : ℕ) {ρ : ℝ} (hr : 0 ≤ ρ)
    (phase : ∀ j, ‖signed j-A x‖ ≤ ρ*‖x-a j 0‖)
    (steps : ∀ j i, ModelCS.Step A M (signed j) (a j i) (a j (i+1)))
    (next : ∀ j, a (j+1) 0 = a j k) (n : ℕ) :
    ‖x-a n 0‖ ≤ ((1/2:ℝ)^k + 15*ρ)^n * ‖x-a 0 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [next,pow_succ',mul_assoc]
    exact (warm_start rip hx (a n) _ (phase n) (steps n) k).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))
end Papers.StructuredPhase

open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding Papers.Phase Papers.ModelCS
open scoped ENNReal
namespace Papers.StructuredPhase
noncomputable section
variable {V : Type} [Fintype V] {n k : ℕ} {M : Finset (Submodule ℝ (Vec V))}
  {x : Vec V}

open Classical
/-- One warm-start CoSaMP step after updating signs.
The input to the iteration is the vector of nonnegative amplitudes. -/
def update (hm : M.Nonempty) (A : Vec V →ₗ[ℝ] Vec (Fin n)) (y : Vec (Fin n)) (v : Vec V) :=
  if h : Model (M : Set _) v then
    (next_exists A hm (data (A v) y) h).choose
  else 0

theorem gaussian_step (hn : 0 < n) (hm : M.Nonempty) (sz : ∀ U ∈ M, finrank ℝ U ≤ k)
    (hx : Model (M : Set _) x) :
    iid V n {r | ¬Contracts (update hm (matrix r) (magnitude (matrix r x))) x
      {v | Model (M : Set _) v} 0.725} ≤
      (M.card:ℝ≥0∞)^4 * bound (4*k) n + M.card * price n (2*k) := by
  classical
  have a := stable_prob hn M id sz (X := {v | Model (M : Set (Submodule ℝ (Vec V))) v}) (fun _ e => e) hx
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add (four_gaussian hn sz) a))
  apply measure_mono
  intro r bad
  by_contra no
  have rip : FourRIP (matrix r) (M : Set _) := not_not.mp (fun b => no (.inl b))
  have noise : Stable (matrix r) x {v | Model (M : Set _) v} := not_not.mp (fun b => no (.inr b))
  apply bad
  intro v hv near
  have hv' : Model (M : Set _) v := hv
  rw [update,dif_pos hv']
  let A := matrix r
  let z := data (A v) (magnitude (A x))
  let h := next_exists A hm z hv'
  have step : Step A (M : Set _) (A x+(z-A x)) v h.choose := by
    rw [add_sub_cancel]
    exact h.choose_spec.1
  refine ⟨h.choose_spec.2,?_⟩
  rw [norm_sub_rev]
  have b := ModelCS.contraction rip hx step
  rw [norm_sub_rev x v] at b
  have nn : ‖z-A x‖ ≤ 0.03*‖v-x‖ := by unfold z; rw [data_mag]; exact noise v hv near
  linarith only [b,nn]
end
end Papers.StructuredPhase
