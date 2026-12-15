import Papers.Kaczmarz.Contraction
open Filter Metric
open scoped InnerProductSpace Topology
namespace Papers.Kaczmarz
noncomputable section
variable {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype L]

/-- The normalized change of a pass extends continuously to zero relaxation. -/
def residual (ω : ℝ) (x : E) : List (E × ℝ) → E
  | [] => 0
  | r::rs => residual ω x rs + (⟪rs.foldr (relax ω) x,r.1⟫_ℝ-r.2) • r.1

def squares (x : E) : List (E × ℝ) → ℝ
  | [] => 0
  | r::rs => squares x rs + (⟪x,r.1⟫_ℝ-r.2)^2

def gram : List (E × ℝ) → E →ₗ[ℝ] E
  | [] => 0
  | r::rs => gram rs +
    { toFun := fun x => ⟪x,r.1⟫_ℝ • r.1
      map_add' := by intro x y; rw [inner_add_left,add_smul]
      map_smul' := by intro c x; rw [real_inner_smul_left,mul_smul]; rfl }

theorem at_zero (rs : List (E × ℝ)) (x : E) : rs.foldr (relax 0) x = x := by
  induction rs <;> simp_all [relax]

theorem pass (rs : List (E × ℝ)) (ω : ℝ) (x : E) :
    rs.foldr (relax ω) x = x - ω • residual ω x rs := by
  induction rs with
  | nil => simp [residual]
  | cons r rs ih =>
    rw [List.foldr_cons,residual,smul_add,← sub_sub,← ih,relax,smul_smul]

theorem continuous_residual (rs : List (E × ℝ)) :
    Continuous (fun p : ℝ × E => residual p.1 p.2 rs) := by
  induction rs with
  | nil => exact continuous_const
  | cons r rs ih =>
    exact ih.add ((((path_continuous rs).inner continuous_const).sub continuous_const).smul continuous_const)

theorem residual_zero (rs : List (E × ℝ)) (x : E) :
    residual 0 x rs = gram rs x + residual 0 0 rs := by
  induction rs with
  | nil => simp [residual,gram]
  | cons r rs ih =>
    simp only [residual,at_zero,gram,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,
      ih,inner_zero_left,zero_sub,sub_smul,neg_smul]
    abel

theorem taylor (rs : List (E × ℝ)) (x y : E) :
    squares y rs = squares x rs + 2*⟪y-x,residual 0 x rs⟫_ℝ + ⟪y-x,gram rs (y-x)⟫_ℝ := by
  induction rs with
  | nil => simp [squares,residual,gram]
  | cons r rs ih =>
    simp only [squares,residual,at_zero,gram,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,
      ih,inner_add_right,real_inner_smul_right,inner_sub_left]
    ring

theorem positive (rs : List (E × ℝ)) (x : E) :
    0 ≤ ⟪x,gram rs x⟫_ℝ ∧ (⟪x,gram rs x⟫_ℝ = 0 → ∀ r ∈ rs, ⟪x,r.1⟫_ℝ = 0) := by
  induction rs with
  | nil => simp [gram]
  | cons r rs ih =>
    simp only [gram,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,inner_add_right,
      real_inner_smul_right,← sq]
    refine ⟨add_nonneg ih.1 (sq_nonneg _),fun eq v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|h
    · exact sq_eq_zero_iff.mp (by linarith [ih.1,sq_nonneg ⟪x,v.1⟫_ℝ])
    exact ih.2 (by linarith [sq_nonneg ⟪x,r.1⟫_ℝ]) v h

namespace System
variable (s : System E L)
def G (ω : ℝ) (x : E) := ∑ i, s.w i • residual ω x (s.rows i)
def B : E →ₗ[ℝ] E := ∑ i, s.w i • gram (s.rows i)
def loss (x : E) := ∑ i, s.w i * squares x (s.rows i)

theorem update_eq (ω : ℝ) (x : E) : s.Q ω x = x - ω • s.G ω x := by
  unfold Q G
  simp_rw [pass,smul_sub,smul_comm (s.w _) ω]
  rw [Finset.sum_sub_distrib,← Finset.sum_smul,s.total,one_smul,Finset.smul_sum]

theorem continuous_G : Continuous (fun p : ℝ × E => s.G p.1 p.2) :=
  continuous_finset_sum _ fun i _ => continuous_const.smul (continuous_residual (s.rows i))

theorem zero_formula (x : E) : s.G 0 x = s.B x + s.G 0 0 := by
  unfold G B
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [residual_zero _ x,smul_add]

theorem G_mem (ω : ℝ) (x : E) : s.G ω x ∈ s.space := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have h (rs : List (E × ℝ)) (a : ∀ r ∈ rs, r.1 ∈ s.space) : residual ω x rs ∈ s.space := by
    induction rs with
    | nil => exact s.space.zero_mem
    | cons r rs ih =>
      exact s.space.add_mem (ih (fun v hv => a v (by simp [hv])))
        (s.space.smul_mem _ (a r (by simp)))
  exact h _ fun r hr => Submodule.subset_span ⟨i,r,hr,rfl⟩

theorem quadratic (x : E) :
    0 ≤ ⟪x,s.B x⟫_ℝ ∧ (⟪x,s.B x⟫_ℝ = 0 → s.Null x) := by
  simp only [B,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,real_inner_smul_right]
  have h (i : L) (_ : i ∈ Finset.univ) := mul_nonneg (s.pos i).le (positive (s.rows i) x).1
  refine ⟨Finset.sum_nonneg h,fun e i => (positive (s.rows i) x).2 ?_⟩
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg h).mp e i (Finset.mem_univ _))).resolve_left
    (s.pos i).ne'

theorem B_ker {x : E} (hx : x ∈ s.space) (e : s.B x = 0) : x = 0 := by
  have h := s.perp ((s.quadratic x).2 (by rw [e,inner_zero_right])) hx
  rw [real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem minimum {u : E} (h : s.G 0 u = 0) (y : E) : s.loss u ≤ s.loss y := by
  have eq : s.loss y = s.loss u + 2*⟪y-u,s.G 0 u⟫_ℝ + ⟪y-u,s.B (y-u)⟫_ℝ := by
    simp only [loss,B,G,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,real_inner_smul_right,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [taylor _ u y]; ring
  rw [eq,h,inner_zero_right]
  linarith only [(s.quadratic (y-u)).1]

variable [FiniteDimensional ℝ E]
theorem normal : ∃ u ∈ s.space, s.G 0 u = 0 := by
  have m (x : s.space) : s.B x ∈ s.space := by
    rw [show s.B x = s.G 0 x - s.G 0 0 by rw [zero_formula,add_sub_cancel_right]]
    exact s.space.sub_mem (s.G_mem _ _) (s.G_mem _ _)
  let f : s.space →ₗ[ℝ] s.space := (s.B.comp s.space.subtype).codRestrict s.space m
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply s.B_ker (s.space.sub_mem x.property y.property)
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val e
  obtain ⟨u,h⟩ := LinearMap.injective_iff_surjective.mp inj ⟨-s.G 0 0,s.space.neg_mem (s.G_mem 0 0)⟩
  exact ⟨u,u.property,by rw [zero_formula,show s.B u = -s.G 0 0 from congrArg Subtype.val h,neg_add_cancel]⟩

end System
end
end Papers.Kaczmarz
