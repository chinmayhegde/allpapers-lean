import Papers.Kaczmarz.Consistent

open scoped InnerProductSpace
noncomputable section
namespace Papers.Kaczmarz.Tree
open Hilbert
variable {ι 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

def lines (a : ι → E) (i : ι) := Submodule.span 𝕜 {a i}

def update (a : ι → E) (b : ι → 𝕜) (ω : ℝ) (i : ι) (v : E) :=
  v + ((ω:𝕜) * ((b i - ⟪a i,v⟫_𝕜) / (↑(‖a i‖^2:ℝ) : 𝕜))) • a i

theorem row_formula (a : ι → E) (u : E) (ω : ℝ) :
    move (lines (𝕜 := 𝕜) a) ω u = update a (fun i => ⟪a i,u⟫_𝕜) ω := by
  funext i v
  change (v - (ω:𝕜) • (((lines (𝕜 := 𝕜) a i).orthogonalProjection v) : E)) +
    (u - (u - (ω:𝕜) • (((lines (𝕜 := 𝕜) a i).orthogonalProjection u) : E))) = _
  unfold lines update
  rw [Submodule.orthogonalProjection_singleton,Submodule.orthogonalProjection_singleton,
    sub_sub_cancel, sub_div, mul_sub, sub_smul,smul_smul,smul_smul]
  abel

theorem equations (T : Tree ι) (a : ι → E) (u x : E) :
    T.Sol (lines (𝕜 := 𝕜) a) u x ↔
    ∀ l, ∀ i ∈ T.path l, ⟪a i,x⟫_𝕜 = ⟪a i,u⟫_𝕜 := by
  unfold Sol lines
  have he (v : E) : (Submodule.span 𝕜 {v}).orthogonalProjection x =
      (Submodule.span 𝕜 {v}).orthogonalProjection u ↔ ⟪v,x⟫_𝕜 = ⟪v,u⟫_𝕜 := by
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_orthogonalProjection,
      Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,sub_eq_zero]
  simp only [he]

theorem row_lipschitz (a : ι → E) (b : ι → 𝕜) {ω : ℝ} (hp : 0 < ω) (hu : ω < 2)
    (i : ι) (x y : E) : ‖update a b ω i x-update a b ω i y‖ ≤ ‖x-y‖ := by
  have he : update a b ω i x-update a b ω i y =
      step ω (lines (𝕜 := 𝕜) a i) (x-y) := by
    change _ = x-y - (ω:𝕜) • (((lines (𝕜 := 𝕜) a i).orthogonalProjection (x-y)) : E)
    unfold update lines
    rw [add_sub_add_comm,← sub_smul,← mul_sub,← sub_div,sub_sub_sub_cancel_left,
      Submodule.orthogonalProjection_singleton,inner_sub_right,smul_smul,← neg_sub ⟪a i,x⟫_𝕜 ⟪a i,y⟫_𝕜,
      neg_div,mul_neg,neg_smul,← sub_eq_add_neg]

  rw [he]
  exact row_lip hp hu _ _

/-- Path and recursive pooling are nonexpansive even for an inconsistent
right-hand side. No common solution or positive lower weight is needed. -/
theorem lemma3 [NormedSpace ℝ E] (T : Tree ι) (a : ι → E) (b : ι → 𝕜)
    {ω : ℝ} (hp : 0 < ω) (hu : ω < 2) (x y : E) :
    (∀ l, ‖along (update a b ω) 0 (T.path l) x -
      along (update a b ω) 0 (T.path l) y‖ ≤ ‖x-y‖) ∧
    ‖run (update a b ω) 0 T x - run (update a b ω) 0 T y‖ ≤ ‖x-y‖ := by
  let A := update a b ω
  have path_bound (p : List ι) (v w : E) :
      ‖along A 0 p v - along A 0 p w‖ ≤ ‖v-w‖ := by
    induction p generalizing v w with
    | nil => exact le_rfl
    | cons i p ih =>
      simp only [along,Pi.zero_apply,add_zero]
      exact (ih _ _).trans (row_lipschitz a b hp hu i v w)
  refine ⟨fun l => path_bound _ _ _,?_⟩
  rw [unroll,unroll,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have eq : (∑ l, T.weight l * ‖x-y‖) = ‖x-y‖ := by
    rw [← Finset.sum_mul,weight_sum,one_mul]
  apply le_trans _ eq.le
  apply Finset.sum_le_sum
  intro l _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (T.weight_nonneg l)]
  exact mul_le_mul_of_nonneg_left (path_bound _ _ _) (T.weight_nonneg l)
end Papers.Kaczmarz.Tree
