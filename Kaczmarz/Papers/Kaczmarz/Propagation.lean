import Papers.Kaczmarz.Tree
import Papers.Kaczmarz.Hilbert

/-! Dispersion errors are transported by the remaining linear maps along each path.
Pooling errors are accumulated without transport. Both are weighted by the path probability. -/
noncomputable section
namespace Papers.Kaczmarz.Tree
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def transport (B : ι → E →ₗ[ℝ] E) : List ι → E →ₗ[ℝ] E
  | [] => 1
  | v::p => (transport B p).comp (B v)

def errors (B : ι → E →ₗ[ℝ] E) (ε δ : ι → E) : List ι → E
  | [] => 0
  | v::p => transport B p (ε v) + errors B ε δ p + δ v

theorem propagate (A : ι → E → E) (B : ι → E →ₗ[ℝ] E)
    (lin : ∀ i x e, A i (x+e) = A i x + B i e)
    (ε δ : ι → E) (p : List ι) (x e : E) :
    along (fun i y => A i y + ε i) δ p (x+e) =
    along A 0 p x + transport B p e + errors B ε δ p := by
  induction p generalizing x e with
  | nil => simp [along, transport, errors]
  | cons v p ih =>
    rw [along,lin,add_assoc,ih,along,transport,errors,LinearMap.comp_apply,map_add]
    simp only [Pi.zero_apply]
    abel

theorem transport_bound (B : ι → E →ₗ[ℝ] E)
    (lip : ∀ i v, ‖B i v‖ ≤ ‖v‖) (p : List ι) (x : E) :
    ‖transport B p x‖ ≤ ‖x‖ := by
  induction p generalizing x with
  | nil => exact le_rfl
  | cons v p ih => exact (ih (B v x)).trans (lip v x)

theorem error_bound (B : ι → E →ₗ[ℝ] E)
    (lip : ∀ i v, ‖B i v‖ ≤ ‖v‖) (ε δ : ι → E) {M : ℝ}
    (he : ∀ i, ‖ε i‖ ≤ M) (hd : ∀ i, ‖δ i‖ ≤ M) (p : List ι) :
    ‖errors B ε δ p‖ ≤ 2*p.length*M := by
  induction p with
  | nil => simp [errors]
  | cons v p ih =>
    rw [errors, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (hd v)).trans
    linarith only [ih,(transport_bound B lip p (ε v)).trans (he v)]

/-- Equations (40) and (41) in path order. A node's pooling error appears
once for each descendant leaf, with weights summing to its root weight. -/
theorem lemma17 (T : Tree ι) (A : ι → E → E) (B : ι → E →ₗ[ℝ] E)
    (lin : ∀ i x e, A i (x+e) = A i x + B i e)
    (lip : ∀ i v, ‖B i v‖ ≤ ‖v‖) (ε δ : ι → E) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ i, ‖ε i‖ ≤ M) (hd : ∀ i, ‖δ i‖ ≤ M)
    (d : ℕ) (depth : ∀ l, (T.path l).length ≤ d) (x : E) :
    let D := run (fun i y => A i y + ε i) δ T x - run A 0 T x
    D = ∑ l, T.weight l • errors B ε δ (T.path l) ∧ ‖D‖ ≤ 2*d*M := by
  intro D
  have eq : D = ∑ l, T.weight l • errors B ε δ (T.path l) := by
    unfold D
    rw [unroll,unroll,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← smul_sub]
    have h := propagate A B lin ε δ (T.path l) x 0
    simp only [map_zero,add_zero] at h
    rw [h,add_sub_cancel_left]
  refine ⟨eq,?_⟩
  rw [eq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l, T.weight l * (2*d*M) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (T.weight_nonneg l)]
      apply mul_le_mul_of_nonneg_left _ (T.weight_nonneg l)
      exact (error_bound B lip ε δ he hd _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (depth l)) (by norm_num)) hm)
    _ = _ := by rw [← Finset.sum_mul,weight_sum,one_mul]

end Papers.Kaczmarz.Tree

namespace Papers.Kaczmarz.Hilbert
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

theorem row_lip {ω : ℝ} (hp : 0 < ω) (hu : ω < 2) (K : Submodule 𝕜 E) (x : E) :
    ‖step ω K x‖ ≤ ‖x‖ := (sweep_bound hp hu [K] x).1

open Tree in
/-- Instantiation on translated relaxed orthogonal projections, allowing complex row spaces. -/
theorem row_errors (T : Tree ι) (K : ι → Submodule 𝕜 E) (b : ι → E)
    {ω : ℝ} (hp : 0 < ω) (hu : ω < 2) (ε δ : ι → E) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ i, ‖ε i‖ ≤ M) (hd : ∀ i, ‖δ i‖ ≤ M)
    (d : ℕ) (depth : ∀ l, (T.path l).length ≤ d) (x : E) :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    let A := fun i y => step ω (K i) y + b i
    ‖run (fun i y => A i y + ε i) δ T x - run A 0 T x‖ ≤ 2*d*M := by
  intro A
  letI := InnerProductSpace.rclikeToReal 𝕜 E
  exact (lemma17 T (fun i y => step ω (K i) y + b i)
    (fun i => (step ω (K i)).restrictScalars ℝ)
    (by intro i y e; dsimp only; rw [map_add]; exact add_right_comm _ _ _)
    (fun i v => row_lip hp hu (K i) v) ε δ hm he hd d depth x).2
end Papers.Kaczmarz.Hilbert
