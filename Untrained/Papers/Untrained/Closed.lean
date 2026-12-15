import Papers.Polyhedral
import Papers.Untrained.Decoder

open Papers.Graph Papers.Regions
namespace Papers.Untrained
noncomputable section
variable {D E J V : Type} [Fintype D] [Fintype J] [Fintype V]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (Z : E →ₗ[ℝ] (D → ℝ)) (U : (D → ℝ) →ₗ[ℝ] Vec V)

def stacked : (J → E) →ₗ[ℝ] (J × D → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj i.2).comp (Z.comp (LinearMap.proj i.1))

def signs (σ : J → Bool) (j : J) : ℝ := if σ j then 1 else -1

def readout (σ : J → Bool) : (J × D → ℝ) →ₗ[ℝ] Vec V :=
  U.comp (∑ j, signs σ j • (LinearMap.pi fun i => LinearMap.proj (j,i)))

omit [FiniteDimensional ℝ E] [Fintype D] in
theorem signed_eq (σ : J → Bool) (w : J → E) :
    readout U σ (relu (stacked Z w)) = decoder Z U w (signs σ) := by
  simp only [readout,decoder,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

omit [FiniteDimensional ℝ E] [Fintype D] in
theorem absorb (w : J → E) (c : J → ℝ) :
    ∃ σ : J → Bool, ∃ v : J → E, decoder Z U v (signs σ) = decoder Z U w c := by
  let σ := fun j => decide (0 ≤ c j)
  refine ⟨σ,fun j => |c j| • w j,?_⟩
  unfold decoder
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have a : relu (Z (|c j| • w j)) = |c j| • relu (Z (w j)) := by
    funext i
    simp only [relu,map_smul,Pi.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ (abs_nonneg (c j)),mul_zero]
  rw [a,smul_smul,show signs σ j * |c j| = c j from ?_]
  by_cases b : 0 ≤ c j
  · simp [signs,σ,b,abs_of_nonneg b]
  simp [signs,σ,b,abs_of_neg (lt_of_not_ge b)]

/-- The count for embeddings uses the larger linear spaces. For the
closedness claim one must retain the actual sign constraints. -/
theorem closed_prior : IsClosed (prior (J := J) Z U) := by
  classical
  have eq : prior (J := J) Z U = ⋃ σ : J → Bool,
      Set.range (fun w => readout U σ (relu (stacked Z w))) := by
    ext x
    constructor
    · rintro ⟨w,c,rfl⟩
      obtain ⟨σ,v,h⟩ := absorb Z U w c
      exact Set.mem_iUnion.mpr ⟨σ,v,(signed_eq Z U σ v).trans h⟩
    intro h
    obtain ⟨σ,v,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨v,signs σ,(signed_eq Z U σ v).symm⟩
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro σ
  exact ((Polyhedral.linear (readout U σ)).comp
    (Polyhedral.activation.comp (Polyhedral.linear (stacked Z)))).closed
end
end Papers.Untrained
