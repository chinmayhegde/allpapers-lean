import Mathlib.Analysis.InnerProductSpace.Adjoint
import Papers.Core

open scoped InnerProductSpace
namespace Papers.NuMax
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared distance constraints expressed using normalized secants and a Gram form. -/
theorem secant (A : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E)
    (gram : ∀ v, ⟪v,P v⟫_ℝ = ⟪A v,A v⟫_ℝ)
    {x y : E} (hne : x ≠ y) (δ : ℝ) :
    (let v := ‖x-y‖⁻¹ • (x-y)
     |⟪v,P v⟫_ℝ - 1| ≤ δ) ↔
     (1-δ)*‖x-y‖^2 ≤ ‖A x-A y‖^2 ∧ ‖A x-A y‖^2 ≤ (1+δ)*‖x-y‖^2 := by
  have hn := norm_sub_pos_iff.mpr hne
  dsimp only
  rw [gram,real_inner_self_eq_norm_sq,map_smul,map_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),mul_pow,inv_pow,
    inv_mul_eq_div,abs_le]
  have hp := pow_pos hn 2
  constructor
  · rintro ⟨h1,h2⟩
    rw [le_sub_iff_add_le,le_div_iff₀ hp] at h1
    rw [sub_le_iff_le_add,div_le_iff₀ hp] at h2
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    rw [le_sub_iff_add_le,le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
    constructor <;> linarith

theorem convex_feasible {P Q : E →ₗ[ℝ] E} {δ t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (v : E) (p : |⟪v,P v⟫_ℝ-1| ≤ δ) (q : |⟪v,Q v⟫_ℝ-1| ≤ δ) :
    |⟪v,(t • P + (1-t) • Q) v⟫_ℝ-1| ≤ δ := by
  simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,real_inner_smul_right]
  rw [abs_le] at *
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left p.1 ht,
    mul_le_mul_of_nonneg_left p.2 ht,mul_le_mul_of_nonneg_left q.1 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left q.2 (sub_nonneg.mpr hu)]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem gram (A : E →ₗ[ℝ] F) (v : E) :
    ⟪v,((LinearMap.adjoint A).comp A) v⟫_ℝ = ⟪A v,A v⟫_ℝ :=
  LinearMap.adjoint_inner_right A _ _

theorem kernel (A : E →ₗ[ℝ] F) :
    LinearMap.ker ((LinearMap.adjoint A).comp A) = LinearMap.ker A := by
  ext v; rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    have g := gram A v
    rw [h,inner_zero_right,real_inner_self_eq_norm_sq] at g
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp g.symm)
  intro h; simp [h]

theorem rank (A : E →ₗ[ℝ] F) :
    Module.finrank ℝ (LinearMap.range ((LinearMap.adjoint A).comp A)) =
    Module.finrank ℝ (LinearMap.range A) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((LinearMap.adjoint A).comp A)
  rw [kernel] at h
  exact Nat.add_right_cancel (h.trans (LinearMap.finrank_range_add_finrank_ker A).symm)
end Papers.NuMax
