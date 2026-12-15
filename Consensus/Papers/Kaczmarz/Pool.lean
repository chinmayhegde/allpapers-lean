import Papers.Kaczmarz.Hilbert
import Papers.Kaczmarz.Gap

/-! Finite-dimensional real or complex blocks. For individual rows take K to be
the line through each row normal. Paths are stored with the leaf first. -/
noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace Papers.Kaczmarz.Hilbert
variable {𝕜 E I : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Fintype I] {ω : ℝ}

theorem sweep_fixed (hp : 0 < ω) (hu : ω < 2) (t : List (Submodule 𝕜 E)) (x : E) :
    sweep ω t x = x ↔ ∀ K ∈ t, K.orthogonalProjection x = 0 := by
  induction t with
  | nil => simp [sweep]
  | cons K t ih =>
    have h := sweep_bound hp hu t x
    rw [sweep,LinearMap.comp_apply,List.forall_mem_cons]
    constructor
    · intro eq
      have b : ‖x‖ ≤ ‖sweep ω t x‖ :=
        (congrArg norm eq).symm.le.trans ((sweep_bound hp hu [K] (sweep ω t x)).1)
      have he := h.2 b
      rw [he] at eq
      have d := dissipation ω K x
      rw [eq,eq_sub_iff_add_eq,add_eq_left,mul_eq_zero,sq_eq_zero_iff,norm_eq_zero] at d
      exact ⟨d.resolve_left (mul_pos hp (sub_pos.mpr hu)).ne',ih.mp he⟩
    rintro ⟨hk,ht⟩
    rw [ih.mpr ht]
    change x - (ω:𝕜) • (K.orthogonalProjection x : E) = x
    simp [hk]

theorem lemma6 (hp : 0 < ω) (hu : ω < 2) (t : List (Submodule 𝕜 E))
    (z : ℕ → E) (b : ∀ i, ‖z i‖ ≤ 1)
    (h : Tendsto (fun i => ‖sweep ω t (z i)‖) atTop (𝓝 1)) :
    Tendsto (fun i => z i-sweep ω t (z i)) atTop (𝓝 0) := by
  letI := FiniteDimensional.proper 𝕜 E
  exact gap _ (sweep ω t).continuous_of_finiteDimensional
    (fun x => (sweep_bound hp hu t x).2) z b h

structure Family (𝕜 E I : Type) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype I] where
  rows : I → List (Submodule 𝕜 E)
  w : I → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1

namespace Family
variable (s : Family 𝕜 E I)

def P (ω : ℝ) : E →ₗ[𝕜] E := ∑ i, (s.w i : 𝕜) • sweep ω (s.rows i)

def Null (x : E) := ∀ i, ∀ K ∈ s.rows i, K.orthogonalProjection x = 0

theorem bound (hp : 0 < ω) (hu : ω < 2) (x : E) :
    ‖s.P ω x‖ ≤ ‖x‖ ∧ (‖x‖ ≤ ‖s.P ω x‖ → s.Null x) := by
  let f := fun i => sweep ω (s.rows i) x
  have hb (i : I) (_ : i ∈ Finset.univ) : s.w i * ‖f i‖ ≤ s.w i * ‖x‖ :=
    mul_le_mul_of_nonneg_left (sweep_bound hp hu _ _).1 (s.pos i).le
  have hn : ‖s.P ω x‖ ≤ ∑ i, s.w i * ‖f i‖ := by
    rw [P, LinearMap.sum_apply]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun i _ => by
      rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos (s.pos i)])
  have h1 : ∑ i, s.w i * ‖x‖ = ‖x‖ := by rw [← Finset.sum_mul, s.total, one_mul]
  refine ⟨hn.trans ((Finset.sum_le_sum hb).trans h1.le),fun h i => ?_⟩
  have rev : ‖x‖ ≤ ‖f i‖ := by
    apply le_of_not_gt
    intro bad
    exact (Finset.sum_lt_sum hb ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left bad (s.pos i)⟩).not_le
      (h1.le.trans (h.trans hn))
  exact (sweep_fixed hp hu _ _).mp ((sweep_bound hp hu _ _).2 rev)

theorem lemma8 (hp : 0 < ω) (hu : ω < 2) (x : E) : s.P ω x = x ↔ s.Null x := by
  refine ⟨fun eq => (s.bound hp hu x).2 (by rw [eq]),fun h => ?_⟩
  have hs (i) := (sweep_fixed hp hu _ _).mpr (h i)
  rw [P,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,hs,← Finset.sum_smul,← RCLike.ofReal_sum,
    s.total,RCLike.ofReal_one,one_smul]

theorem lemma7 (hp : 0 < ω) (hu : ω < 2) (z : ℕ → E) (b : ∀ i, ‖z i‖ ≤ 1)
    (h : Tendsto (fun i => ‖s.P ω (z i)‖) atTop (𝓝 1)) :
    Tendsto (fun i => z i-s.P ω (z i)) atTop (𝓝 0) := by
  letI := FiniteDimensional.proper 𝕜 E
  exact gap _ (s.P ω).continuous_of_finiteDimensional
    (fun x rev => (s.lemma8 hp hu x).mpr ((s.bound hp hu x).2 rev)) z b h

theorem lemma10_pool (hp : 0 < ω) (hu : ω < 2) (x y : E) :
    ‖s.P ω x - s.P ω y‖ ≤ ‖x-y‖ := by
  rw [← map_sub]
  exact (s.bound hp hu _).1
end Family
end Papers.Kaczmarz.Hilbert
