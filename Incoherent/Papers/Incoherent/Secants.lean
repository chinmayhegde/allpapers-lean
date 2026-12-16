import Papers.Incoherent.Convergence
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace
noncomputable section
namespace Papers.Incoherent
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S T : Set E} {δ ε : ℝ}

/-- Definition 1, with the order of endpoints retained. -/
def secants (S : Set E) : Set E :=
  {x | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ x = ‖a-b‖⁻¹ • (a-b)}

/-- The one-sided upper bound in Definition 2 is sufficient, since the
opposite orientation is also present. -/
theorem apart_iff : Apart S T ε ↔
    ∀ x ∈ secants S, ∀ y ∈ secants T, ⟪x,y⟫_ℝ ≤ ε := by
  have scale (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
      ⟪‖x‖⁻¹ • x,‖y‖⁻¹ • y⟫_ℝ ≤ ε ↔ ⟪x,y⟫_ℝ ≤ ε*‖x‖*‖y‖ := by
    rw [real_inner_smul_left,real_inner_smul_right,
      inv_mul_le_iff₀ (norm_pos_iff.mpr hx),inv_mul_le_iff₀ (norm_pos_iff.mpr hy)]
    ring_nf
  constructor
  · rintro h _ ⟨a,ha,u,hu,ne,rfl⟩ _ ⟨b,hb,v,hv,nv,rfl⟩
    exact (scale _ _ (sub_ne_zero.mpr ne) (sub_ne_zero.mpr nv)).mpr
      ((le_abs_self _).trans (h a ha u hu b hb v hv))
  intro h a ha u hu b hb v hv
  by_cases ne : a = u
  · simp [Inc,ne]
  by_cases nv : b = v
  · simp [Inc,nv]
  have upper (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) (hn : x ≠ y) :=
    (scale _ _ (sub_ne_zero.mpr hn) (sub_ne_zero.mpr nv)).mp
      (h _ ⟨x,hx,y,hy,hn,rfl⟩ _ ⟨b,hb,v,hv,nv,rfl⟩)
  have low := upper u hu a ha (Ne.symm ne)
  rw [← neg_sub a u,inner_neg_left,norm_neg] at low
  exact abs_le.mpr ⟨by linarith,upper a ha u hu ne⟩

/-- Definition 3 on the direct sum in normalized coordinates. -/
theorem sum_rip_of_unit (A : E →ₗ[ℝ] F)
    (h : ∀ y ∈ secants {x | ∃ a ∈ S, ∃ b ∈ T, x = a+b},
      1-δ ≤ ‖A y‖^2 ∧ ‖A y‖^2 ≤ 1+δ) : SumRIP A S T δ := by
  intro a ha u hu b hb v hv
  dsimp only
  rw [sub_add_sub_comm]
  by_cases eq : a+b = u+v
  · simp [eq]
  let x := (a+b)-(u+v)
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  have p := h _ ⟨_,⟨a,ha,b,hb,rfl⟩,_,⟨u,hu,v,hv,rfl⟩,eq,rfl⟩
  have scale : ‖A (‖x‖⁻¹ • x)‖^2 * ‖x‖^2 = ‖A x‖^2 := by
    rw [← mul_pow]
    simp [map_smul,norm_smul,mul_right_comm _ ‖A x‖,hp.ne']
  exact ⟨(mul_le_mul_of_nonneg_right p.1 (sq_nonneg ‖x‖)).trans_eq scale,
    scale.symm.trans_le (mul_le_mul_of_nonneg_right p.2 (sq_nonneg ‖x‖))⟩

omit [InnerProductSpace ℝ E] in
theorem compact_project (hc : IsCompact S) (hne : S.Nonempty) : ∃ P, Project S 0 P := by
  choose P hp h using fun x : E => hc.exists_isMinOn hne
    (show ContinuousOn (fun y => ‖y-x‖^2) S from
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
  exact ⟨P,hp,fun x y hy => by rw [add_zero]; exact h x hy⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def scaledAdjoint (A : E →ₗ[ℝ] F) (δ : ℝ) (y : F) :=
  (1+δ)⁻¹ • LinearMap.adjoint A y

theorem gram_scaled (A : E →ₗ[ℝ] F) (hd : 0 ≤ δ) (x : E) (y : F) :
    (1+δ)*⟪x,scaledAdjoint A δ y⟫_ℝ = ⟪A x,y⟫_ℝ := by
  unfold scaledAdjoint
  rw [real_inner_smul_right,LinearMap.adjoint_inner_right,
    ← mul_assoc,mul_inv_cancel₀ (by positivity : (1:ℝ)+δ ≠ 0),one_mul]

/-- Construct the recovery scheme from compact models and normalized
secant conditions. The same two exact projectors work for every input. -/
theorem compact_precision (A : E →ₗ[ℝ] F)
    (hs : IsCompact S) (ht : IsCompact T) (ns : S.Nonempty) (nt : T.Nonempty)
    (sep : ∀ x ∈ secants S, ∀ y ∈ secants T, ⟪x,y⟫_ℝ ≤ ε)
    (rip : ∀ y ∈ secants {x | ∃ a ∈ S, ∃ b ∈ T, x = a+b},
      1-δ ≤ ‖A y‖^2 ∧ ‖A y‖^2 ≤ 1+δ)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (cond : δ*(3+7*ε) < 1-11*ε) :
    ∃ P Q, Project S 0 P ∧ Project T 0 Q ∧
      ∀ u ∈ S, ∀ v ∈ T, ∀ ν : ℝ, 0 < ν →
        let y := run A (scaledAdjoint A δ) P Q (A (u+v))
        ∃ N : ℕ, 0 < N ∧ ∀ n > N,
          (y n).1 ∈ S ∧ (y n).2 ∈ T ∧ max ‖(y n).1-u‖ ‖(y n).2-v‖ ≤ 1.5*ν := by
  obtain ⟨P,hp⟩ := compact_project hs ns
  obtain ⟨Q,hq⟩ := compact_project ht nt
  have H : Setup S T A (scaledAdjoint A δ) P Q δ ε 0 :=
    ⟨hp,hq,gram_scaled A hd,sum_rip_of_unit A rip,apart_iff.mpr sep,hd,he,le_rfl,cond⟩
  refine ⟨P,Q,hp,hq,fun u hu v hv ν hν => ?_⟩
  obtain ⟨N,hN,b⟩ := H.precision hu hv hν
  refine ⟨N,hN,fun n hn => ?_⟩
  have h := H.feasible (A (u+v)) n (by intro; omega)
  exact ⟨h.1,h.2,b n hn⟩

end Papers.Incoherent
