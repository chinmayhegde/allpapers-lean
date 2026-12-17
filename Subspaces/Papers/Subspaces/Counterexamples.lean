import Papers.Subspaces.Iteration
import Papers.Graph.Boost

open scoped InnerProductSpace
open Real
namespace Papers.Subspaces
noncomputable section

theorem negative_z :
    ∃ a w x y z : ℝ, 0 ≤ a ∧ a < 1 ∧ a*z-w ≤ x ∧ y^2 = z^2-x^2 ∧
      √(1-a^2)*z + a*w/√(1-a^2) < y :=
  ⟨0,0,0,1,-1,by norm_num⟩

theorem topP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) : P ⊤ x = x :=
  Submodule.orthogonalProjection_eq_self_iff.mpr Submodule.mem_top

/-- With zero initial residual and unit noise both printed upper bounds are negative. -/
theorem negative_capture :
    let M : Model ℝ := Set.univ
    let H := fun _ : ℝ => (⊤ : Submodule ℝ ℝ)
    let δ : ℝ := 9/10
    ModelRIP LinearMap.id (together (together M M) M) δ ∧
    Fits M 0 ∧ Head (together M M) M 1 H ∧ Tail M M 1 H ∧ capture 1 δ < 1 ∧
    loss 1 δ * ‖(0:ℝ)‖ + spill 1 δ * ‖(1:ℝ)‖ < 0 ∧
    contraction 1 1 δ * ‖(0:ℝ)‖ + amplification 1 1 δ * ‖(1:ℝ)‖ < 0 := by
  intro M H δ
  refine ⟨?_,⟨⊤,Set.mem_univ _,Submodule.mem_top⟩,?_,?_,by norm_num [capture,δ],?_⟩
  · intro W _ u _
    simp only [LinearMap.id_apply,δ]
    constructor <;> nlinarith [sq_nonneg ‖u‖]
  · intro x
    refine ⟨Set.mem_univ _,fun U _ => ?_⟩
    rw [one_mul,show H x = ⊤ from rfl,topP]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [energy U x,sq_nonneg ‖x-P U x‖]
  · intro x
    refine ⟨Set.mem_univ _,fun U _ => ?_⟩
    simp [H,topP]
  have a : capture 1 δ = -4/5 := by norm_num [capture,δ]
  have q : loss 1 δ = 3/5 := by
    rw [loss,a]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 1-(-4/5)^2 by norm_num),sqrt_nonneg (1-(-4/5)^2)]
  have p : 0 < √(1+δ) := by unfold δ; positivity
  simp only [norm_zero,mul_zero,zero_add,norm_one,mul_one,amplification,spill,a,q]
  constructor <;> ring_nf <;> exact mul_neg_of_pos_of_neg p (by norm_num)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem masked (s : Finset ι) (x : Graph.Vec ι) : P (Graph.coord s) x = Graph.mask s x := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero (Graph.restrict_mem s x)
  intro w hw
  rw [inner_sub_left, Graph.pairing s x w hw, sub_self]

def lines (ι : Type) [Fintype ι] [DecidableEq ι] : Model (Graph.Vec ι) :=
  Set.range (fun i : ι => Graph.coord {i})

/-- Theorem 16 fails even if one can optimize over all pairs of output spaces. -/
theorem two_lines (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hd : Fintype.card ι = 81) :
    let a : ℝ := 1/9
    (∃ H, Head {⊤} (lines ι) a H) ∧
    ¬ ∃ G, Head {⊤} (together (lines ι) (lines ι)) (2*a-2*a*√a+a^2) G := by
  intro a
  constructor
  · have pick (x : Graph.Vec ι) : ∃ i, ∀ j, (x j)^2 ≤ (x i)^2 := by
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (x i)^2)
        Finset.univ_nonempty
      exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
    choose f hf using pick
    refine ⟨fun x => Graph.coord {f x}, fun x => ⟨⟨f x,rfl⟩,?_⟩⟩
    rintro U (rfl : U = ⊤)
    rw [topP, masked]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,Graph.energy,Finset.sum_singleton,PiLp.norm_sq_eq_of_L2]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf x j)
    simp only [Finset.sum_const,Finset.card_univ,hd,nsmul_eq_mul,Nat.cast_ofNat] at h
    simp only [Real.norm_eq_abs,sq_abs,a]
    linarith
  rintro ⟨G,hg⟩
  let x : Graph.Vec ι := (WithLp.equiv 2 (ι → ℝ)).symm fun _ => 1
  have hx (i : ι) : x i = 1 := rfl
  have nx : ‖x‖ = 9 := by
    have h : ‖x‖^2 = 81 := by rw [PiLp.norm_sq_eq_of_L2]; simp [hx,hd]
    nlinarith [norm_nonneg x]
  have low := (hg x).2 ⊤ (Set.mem_singleton _)
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,eq⟩ := (hg x).1
  have incl : G x ≤ Graph.coord {i,j} := by
    rw [eq]
    exact sup_le (Graph.inc (by simp)) (Graph.inc (by simp))
  have bound := best_approx (Graph.coord {i,j}) x
    (z := P (G x) x) (incl ((G x).orthogonalProjection x).property)
  have cap : ‖P (Graph.coord {i,j}) x‖^2 ≤ 2 := by
    rw [masked,Graph.energy]
    by_cases h : i = j <;> simp [h,hx]
  have upper : ‖P (G x) x‖^2 ≤ 2 := by
    linarith only [cap,energy (G x) x,energy (Graph.coord {i,j}) x,
      pow_le_pow_left₀ (norm_nonneg _) bound 2]
  have sq : √a = 1/3 := by
    unfold a
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 1/9 by norm_num),sqrt_nonneg (1/9)]
  rw [topP,nx,sq] at low
  unfold a at low
  nlinarith

end
end Papers.Subspaces
