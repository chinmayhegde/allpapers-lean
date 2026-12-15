import Papers.Phase.Iteration
import Papers.GAN.Recovery
open scoped InnerProductSpace
namespace Papers.Untrained
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem phase_step (A : E →ₗ[ℝ] F) (x z w u : E) (y : F) {β α : ℝ}
    (hb : 0 ≤ β) (ha : 0 < α)
    (step : ∀ v, ⟪v,β • (x-w)⟫_ℝ = ⟪A v,A x-y⟫_ℝ)
    (proj : ‖z-w‖ ≤ ‖u-w‖)
    (lower : α*‖x-u‖^2 ≤ ‖A (x-u)‖^2)
    (upper : ‖A (z-x)‖^2 ≤ β*‖z-x‖^2) :
    ‖A z-y‖^2 ≤ ‖A u-y‖^2+(β/α-1)*‖A (x-u)‖^2 := by
  have hp := Generative.projection (x := x) (z := z) (w := w) (u := u)
    (ε := 0) hb rfl (by simpa using pow_le_pow_left₀ (norm_nonneg _) proj 2)
  rw [step,step,norm_sub_rev u x] at hp
  have eq (v : E) : ‖A v-y‖^2 = ‖A (v-x)‖^2+2*⟪A (v-x),A x-y⟫_ℝ+‖A x-y‖^2 := by
    rw [← norm_add_sq_real,map_sub,sub_add_sub_cancel]
  rw [eq z,eq u,← neg_sub x u,map_neg,norm_neg]
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add α _ ((_ - _) * _),← mul_assoc α (_-_),mul_sub α (β/α),mul_div_cancel₀ _ ha.ne']
  rw [← neg_sub x u,map_neg] at hp
  linarith only [mul_le_mul_of_nonneg_left hp ha.le,mul_le_mul_of_nonneg_left upper ha.le,
    mul_le_mul_of_nonneg_left lower hb]
end Papers.Untrained

open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.Phase
noncomputable section
variable {V I : Type} [Fintype V] {n k : ℕ} {X : Set (Vec V)}
  {A : Vec V →ₗ[ℝ] Vec (Fin n)} {x : Vec V}

def projected (cl : IsClosed X) (init : (0:Vec V) ∈ X)
    (A : Vec V →ₗ[ℝ] Vec (Fin n)) (y : Vec (Fin n)) (v : Vec V) : Vec V :=
  (GAN.nearest cl init (GAN.gradient A (data (A v) y) 1.01 v)).choose

/-- Analyze the discrepancy in measurement space. No bound on the full
ambient adjoint of a vector of phase errors is required. -/
theorem projected_step (cl : IsClosed X) (init : (0:Vec V) ∈ X)
    (hx : x ∈ X) (good : GoodAt A x X) :
    Contracts (projected cl init A (magnitude (A x))) x X 0.2 := by
  intro v hv near
  let y := data (A v) (magnitude (A x))
  let w := GAN.gradient A y 1.01 v
  let z := projected cl init A (magnitude (A x)) v
  have hz : z ∈ X := (GAN.nearest cl init w).choose_spec.1
  have pr : ‖z-w‖ ≤ ‖x-w‖ := (GAN.nearest cl init w).choose_spec.2 x hx
  have noise : ‖A x-y‖ ≤ 0.03*‖v-x‖ := by
    unfold y; rw [data_mag,norm_sub_rev]
    exact good.2 v hv near
  have b := Untrained.phase_step A v z w x y (β := 1.01) (α := 0.99)
    (by norm_num) (by norm_num) (GAN.gradient_spec A y (by norm_num) v) pr
    (by convert (good.1 v hv x hx).1 using 2; norm_num)
    (by convert (good.1 z hz v hv).2 using 2; norm_num)
  have d : ‖A z-y‖ ≤ 0.15*‖v-x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [b,pow_le_pow_left₀ (norm_nonneg _) noise 2,(good.1 v hv x hx).2,
      sq_nonneg ‖v-x‖]
  have t := triangle (A z) y (A x)
  rw [norm_sub_rev y (A x)] at t
  exact ⟨hz,by change ‖z-x‖ ≤ _; linarith only [t,d,noise,lower good.1 hz hx,norm_nonneg (v-x)]⟩

theorem projected_prob (hn : 0 < n) (P : Finset I) (S : I → Submodule ℝ (Vec V))
    (dim : ∀ i ∈ P, finrank ℝ (S i) ≤ k)
    (cover : ∀ v ∈ X, ∃ i ∈ P, v ∈ S i) (cl : IsClosed X) (init : (0:Vec V) ∈ X)
    (hx : x ∈ X) :
    iid V n {r | ¬Contracts (projected cl init (matrix r) (magnitude (matrix r x))) x X 0.2}
      ≤ cost n k P.card := by
  apply le_trans _ (good_prob hn P S dim cover hx)
  exact measure_mono fun _ h ok => h (projected_step cl init hx ok)
end
end Papers.Phase
