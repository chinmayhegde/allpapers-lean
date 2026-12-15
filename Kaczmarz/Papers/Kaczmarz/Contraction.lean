import Papers.Kaczmarz.Rows
import Papers.Rate
import Mathlib.Topology.MetricSpace.Contracting
open Filter Metric
open scoped InnerProductSpace Topology NNReal
namespace Papers.Kaczmarz
noncomputable section
variable {E L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype L]
variable {ω : ℝ}

/-- Rows on each path are stored leaf first, for foldr. Positive weights
are the products of conditional pooling weights along root-to-leaf paths. -/
structure System (E L : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype L] where
  rows : L → List (E × ℝ)
  w : L → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  unit : ∀ i, ∀ r ∈ rows i, ‖r.1‖ = 1

def zeroRows (rs : List (E × ℝ)) := rs.map fun r => (r.1,(0:ℝ))

theorem difference (ω : ℝ) (rs : List (E × ℝ)) (x y : E) :
    rs.foldr (relax ω) x - rs.foldr (relax ω) y =
      (zeroRows rs).foldr (relax ω) (x-y) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldr_cons,zeroRows,List.map_cons,relax,sub_zero]
    rw [sub_sub_sub_comm,← sub_smul,← mul_sub,sub_sub_sub_cancel_right,← inner_sub_left,ih]
    rfl

theorem homogeneous (ω c : ℝ) (rs : List (E × ℝ)) (x : E) :
    (zeroRows rs).foldr (relax ω) (c • x) = c • (zeroRows rs).foldr (relax ω) x := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change relax ω (r.1,0) ((zeroRows rs).foldr (relax ω) (c • x)) =
      c • relax ω (r.1,0) ((zeroRows rs).foldr (relax ω) x)
    rw [ih,relax,relax,smul_sub,real_inner_smul_left,sub_zero,sub_zero,smul_smul,mul_left_comm]

theorem path_fixed (ω : ℝ) (rs : List (E × ℝ)) (u : E)
    (sol : ∀ r ∈ rs, ⟪u,r.1⟫_ℝ = r.2) : rs.foldr (relax ω) u = u := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldr_cons,ih (fun v hv => sol v (by simp [hv]))]
    simp [relax,sol r (by simp)]

theorem path_continuous (rs : List (E × ℝ)) :
    Continuous (fun p : ℝ × E => rs.foldr (relax p.1) p.2) := by
  induction rs with
  | nil => exact continuous_snd
  | cons r rs ih =>
    simp only [List.foldr_cons,relax]
    exact ih.sub ((continuous_fst.mul ((ih.inner continuous_const).sub continuous_const)).smul
      continuous_const)

namespace System
variable (s : System E L)

def Q (ω : ℝ) (x : E) := ∑ i, s.w i • (s.rows i).foldr (relax ω) x
def P (ω : ℝ) (x : E) := ∑ i, s.w i • (zeroRows (s.rows i)).foldr (relax ω) x
def Sol (x : E) := ∀ i, ∀ r ∈ s.rows i, ⟪x,r.1⟫_ℝ = r.2
def Null (x : E) := ∀ i, ∀ r ∈ s.rows i, ⟪x,r.1⟫_ℝ = 0
def space := Submodule.span ℝ {v | ∃ i, ∃ r ∈ s.rows i, r.1 = v}

theorem diff (ω : ℝ) (x y : E) : s.Q ω x-s.Q ω y = s.P ω (x-y) := by
  simp only [Q,P,← Finset.sum_sub_distrib,← smul_sub,difference]

theorem scale (ω c : ℝ) (x : E) : s.P ω (c • x) = c • s.P ω x := by
  unfold P
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [homogeneous,smul_comm]

theorem fixed (ω : ℝ) {u : E} (h : s.Sol u) : s.Q ω u = u := by
  unfold Q
  simp_rw [fun i => path_fixed ω _ u (h i)]
  rw [← Finset.sum_smul,s.total,one_smul]

theorem continuous_P (ω : ℝ) : Continuous (s.P ω) := by
  apply continuous_finset_sum
  intro i _
  exact continuous_const.smul ((path_continuous _).comp (continuous_const.prodMk continuous_id))

theorem strict (ho : 0 < ω) (hu : ω < 2) (x : E) :
    ‖s.P ω x‖ ≤ ‖x‖ ∧ (‖x‖ ≤ ‖s.P ω x‖ → s.Null x) := by
  let f := fun i => (zeroRows (s.rows i)).foldr (relax ω) x
  have b (i : L) := strict_path ho hu (zeroRows (s.rows i)) x 0
    (by rintro r hr; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr; exact s.unit i z hz)
    (by rintro r hr; obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr; simp)
  simp only [sub_zero] at b
  have u : ‖s.P ω x‖ ≤ ∑ i, s.w i * ‖f i‖ := by
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => by rw [norm_smul,Real.norm_of_nonneg (s.pos i).le]
  have e : ∑ i, s.w i * ‖x‖ = ‖x‖ := by rw [← Finset.sum_mul,s.total,one_mul]
  have m (i : L) (_ : i ∈ Finset.univ) : s.w i * ‖f i‖ ≤ s.w i * ‖x‖ :=
    mul_le_mul_of_nonneg_left (b i).1 (s.pos i).le
  refine ⟨u.trans ((Finset.sum_le_sum m).trans e.le),fun h i r hr => ?_⟩
  have rev : ‖x‖ ≤ ‖f i‖ := by
    apply le_of_not_gt; intro bad
    exact (Finset.sum_lt_sum m ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left bad (s.pos i)⟩).not_le
      (e.le.trans (h.trans u))
  exact ((b i).2 rev).2 (r.1,0) (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem lemma8 (ho : 0 < ω) (hu : ω < 2) (x : E) : s.P ω x = x ↔ s.Null x := by
  refine ⟨fun eq => (s.strict ho hu x).2 (by rw [eq]),fun h => ?_⟩
  have a (i : L) : (zeroRows (s.rows i)).foldr (relax ω) x = x := by
    apply path_fixed
    rintro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact h i v hv
  simp only [P,a,← Finset.sum_smul,s.total,one_smul]

theorem perp {x : E} (h : s.Null x) {z : E} (hz : z ∈ s.space) : ⟪x,z⟫_ℝ = 0 := by
  induction hz using Submodule.span_induction with
  | mem v hv => obtain ⟨i,r,hr,rfl⟩ := hv; exact h i r hr
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
  | smul c v _ hv => rw [real_inner_smul_right,hv,mul_zero]

theorem preserves (ω : ℝ) {x : E} (hx : x ∈ s.space) : s.Q ω x ∈ s.space := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have h (rs : List (E × ℝ)) (a : ∀ r ∈ rs, r.1 ∈ s.space) :
      rs.foldr (relax ω) x ∈ s.space := by
    induction rs with
    | nil => exact hx
    | cons r rs ih =>
      exact s.space.sub_mem (ih (fun v hv => a v (by simp [hv])))
        (s.space.smul_mem _ (a r (by simp)))
  exact h _ fun r hr => Submodule.subset_span ⟨i,r,hr,rfl⟩

variable [FiniteDimensional ℝ E]
theorem uniform (ho : 0 < ω) (hu : ω < 2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ s.space, ‖s.P ω x‖ ≤ q*‖x‖ := by
  letI : ProperSpace s.space := FiniteDimensional.proper ℝ _
  by_cases ne : (sphere (0:s.space) 1).Nonempty
  · obtain ⟨z,hz,mx⟩ := (isCompact_sphere (0:s.space) 1).exists_isMaxOn ne
      ((s.continuous_P ω).comp continuous_subtype_val).norm.continuousOn
    have h1 : ‖z.val‖ = 1 := by simpa using hz
    refine ⟨‖s.P ω z‖,norm_nonneg _,?_,?_⟩
    · by_contra! big
      have a := s.perp ((s.strict ho hu _).2 (h1.le.trans big)) z.property
      rw [real_inner_self_eq_norm_sq,h1] at a
      norm_num at a
    intro x hx
    by_cases e : x = 0
    · subst x; simpa using (s.strict ho hu 0).1
    have p := norm_pos_iff.mpr e
    have h := mx (show ‖x‖⁻¹ • (⟨x,hx⟩ : s.space) ∈ sphere (0:s.space) 1 by
      simp [norm_smul,Real.norm_eq_abs,p.ne'])
    change ‖s.P ω (‖x‖⁻¹ • x)‖ ≤ ‖s.P ω z‖ at h
    rw [scale,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p,mul_comm] at h
    exact h
  refine ⟨0,le_rfl,by norm_num,fun x hx => ?_⟩
  by_cases e : x = 0
  · subst x; simpa using (s.strict ho hu 0).1
  exact (ne ⟨‖x‖⁻¹ • (⟨x,hx⟩ : s.space),by
    simp [norm_smul,Real.norm_eq_abs,(norm_pos_iff.mpr e).ne']⟩).elim
end System
end
end Papers.Kaczmarz
