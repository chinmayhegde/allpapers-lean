import Papers.Incoherent.Convergence
import Mathlib.MeasureTheory.Measure.Real

open scoped InnerProductSpace
open Filter MeasureTheory
noncomputable section
namespace Papers.Incoherent
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S T : Set E} {δ ε K η : ℝ} {net : Finset E}

/-- Directions of all nonzero sum secants, including arbitrarily short ones. -/
structure Mesh (S T : Set E) (net : Finset E) (η : ℝ) : Prop where
  unit : ∀ y ∈ net, ‖y‖ = 1
  cover : ∀ a ∈ S, ∀ u ∈ S, ∀ b ∈ T, ∀ v ∈ T,
    let x := (a-u)+(b-v)
    x ≠ 0 → ∃ y ∈ net, ‖‖x‖⁻¹ • x - y‖ ≤ η

def Cap (A : E →ₗ[ℝ] F) (K : ℝ) := ∀ x, ‖A x‖ ≤ K * ‖x‖

theorem mesh_rip {A : E →ₗ[ℝ] F} (M : Mesh S T net η)
    (hk : 0 ≤ K) (fine : 2*K^2*η ≤ δ/2) (cap : Cap A K)
    (good : ∀ y ∈ net, |‖A y‖^2 - 1| ≤ δ/2) : SumRIP A S T δ := by
  intro a ha u hu b hb v hv
  let x := (a-u)+(b-v)
  change (1-δ)*‖x‖^2 ≤ ‖A x‖^2 ∧ ‖A x‖^2 ≤ (1+δ)*‖x‖^2
  by_cases hx : x = 0
  · simp [hx]
  have pos := norm_pos_iff.mpr hx
  let w := ‖x‖⁻¹ • x
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,inv_mul_cancel₀ pos.ne']
  obtain ⟨y,hy,hwy⟩ := M.cover a ha u hu b hb v hv hx
  have diff : |‖A w‖ - ‖A y‖| ≤ K*η := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [← map_sub]
    exact (cap _).trans (mul_le_mul_of_nonneg_left hwy hk)
  have sum : ‖A w‖ + ‖A y‖ ≤ 2*K := by
    have p := cap w
    have q := cap y
    rw [hw] at p
    rw [M.unit _ hy] at q
    linarith
  have sqdiff : |‖A w‖^2 - ‖A y‖^2| ≤ δ/2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply (mul_le_mul_of_nonneg_left diff (by positivity : 0 ≤ ‖A w‖ + ‖A y‖)).trans
    have h := mul_le_mul_of_nonneg_right sum ((abs_nonneg _).trans diff)
    linarith
  have h : |‖A w‖^2 - 1| ≤ δ :=
    (abs_sub_le _ (‖A y‖^2) _).trans (by linarith only [sqdiff,good y hy])
  have scale : ‖A w‖^2 * ‖x‖^2 = ‖A x‖^2 := by
    rw [← mul_pow]
    simp [w,map_smul,norm_smul,mul_right_comm _ ‖A x‖,pos.ne']
  rw [← scale]
  obtain ⟨lo,hi⟩ := abs_le.mp h
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → E →ₗ[ℝ] F) (G : Ω → F → E) (P Q : E → E)

def failure (S T : Set E) : Set Ω :=
  {ω | ¬ ∀ u ∈ S, ∀ v ∈ T, Tendsto
    (fun n => err u v (run (A ω) (G ω) P Q (A ω (u+v)) n)) atTop (nhds 0)}

/-- Conditional version of Corollary 2. One good draw works for all pairs.
Use outer measures so no measurability of projection tie-breaking is needed. -/
theorem failure_bound (M : Mesh S T net η) (hk : 0 ≤ K) (fine : 2*K^2*η ≤ δ/2)
    (hp : Project S 0 P) (hq : Project T 0 Q)
    (sep : Apart S T ε) (hd : 0 ≤ δ) (he : 0 ≤ ε) (cond : δ*(3+7*ε) < 1-11*ε)
    (gram : ∀ ω x y, (1+δ)*⟪x,G ω y⟫_ℝ = ⟪A ω x,y⟫_ℝ)
    {p₀ p : ℝ} (cap : μ.real {ω | ¬ Cap (A ω) K} ≤ p₀)
    (tail : ∀ y : E, ‖y‖ = 1 → μ.real {ω | δ/2 < |‖A ω y‖^2 - 1|} ≤ p) :
    μ.real (failure A G P Q S T) ≤ p₀ + net.card * p := by
  let bad := fun y : E => {ω | δ/2 < |‖A ω y‖^2 - 1|}
  have sub : failure A G P Q S T ⊆ {ω | ¬ Cap (A ω) K} ∪ ⋃ y ∈ net, bad y := by
    intro ω h
    by_contra outside
    have c : Cap (A ω) K := by by_contra hn; exact outside (Or.inl hn)
    have g : ∀ y ∈ net, |‖A ω y‖^2 - 1| ≤ δ/2 := by
      intro y hy
      exact le_of_not_gt fun hn => outside (Or.inr (Set.mem_iUnion₂.mpr ⟨y,hy,hn⟩))
    have H : Setup S T (A ω) (G ω) P Q δ ε 0 :=
      ⟨hp,hq,gram ω,mesh_rip M hk fine c g,sep,hd,he,le_rfl,cond⟩
    exact h fun _ hu _ hv => H.recovery hu hv
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add cap ((measureReal_biUnion_finset_le net bad).trans ?_)
  simpa using Finset.sum_le_sum (s := net) (fun y hy => tail y (M.unit y hy))

end Papers.Incoherent
