import Papers.Phase.Local
import Papers.Rate
open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.Phase
noncomputable section
variable {V I : Type} [Fintype V] {n k : ℕ} {X : Set (Vec V)}
  {A : Vec V →ₗ[ℝ] Vec (Fin n)} {x : Vec V}

def magnitude (y : Vec (Fin n)) : Vec (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => |y i|

@[simp] theorem data_mag (w y : Vec (Fin n)) : data w (magnitude y) = data w y := by
  ext i
  change signed (w i) |y i| = signed (w i) (y i)
  simp [signed]

def cost (n k R : ℕ) := (R:ℝ≥0∞)^2 * risk n (2*k) 0.01 + R * price n (2*k)

def GoodAt (A : Vec V →ₗ[ℝ] Vec (Fin n)) (x : Vec V) (X : Set (Vec V)) :=
  REC A X 0.01 ∧ Stable A x X

theorem good_prob (hn : 0 < n) (P : Finset I) (S : I → Submodule ℝ (Vec V))
    (dim : ∀ i ∈ P, finrank ℝ (S i) ≤ k)
    (cover : ∀ v ∈ X, ∃ i ∈ P, v ∈ S i) (hx : x ∈ X) :
    iid V n {r | ¬GoodAt (matrix r) x X} ≤ cost n k P.card := by
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add
    (secants hn (by norm_num : (0:ℝ)<0.01) (by norm_num) P S dim cover)
    (stable_prob hn P S dim cover hx)))
  exact measure_mono fun _ h => not_and_or.mp h

theorem cost_mono {a b : ℕ} (h : a ≤ b) : cost n k a ≤ cost n k b := by
  unfold cost
  gcongr

theorem lower (ok : REC A X 0.01) {u v : Vec V} (hu : u ∈ X) (hv : v ∈ X) :
    0.99*‖u-v‖ ≤ ‖A u-A v‖ := by
  rw [← map_sub]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [(ok u hu v hv).1,sq_nonneg ‖u-v‖]

/-- A local property propagated through every adaptive iterate. -/
def Contracts (F : Vec V → Vec V) (x : Vec V) (X : Set (Vec V)) (c : ℝ) :=
  ∀ v ∈ X, ‖v-x‖ ≤ radius*‖x‖ → F v ∈ X ∧ ‖F v-x‖ ≤ c*‖v-x‖

theorem propagate {F : Vec V → Vec V} {c : ℝ} (hc : 0 ≤ c) (lc : c ≤ 1)
    (h : Contracts F x X c) {v : Vec V} (hv : v ∈ X) (near : ‖v-x‖ ≤ radius*‖x‖)
    (t : ℕ) :
    let z := F^[t] v
    z ∈ X ∧ ‖z-x‖ ≤ radius*‖x‖ ∧ ‖z-x‖ ≤ c^t*‖v-x‖ ∧ ‖F z-x‖ ≤ c*‖z-x‖ := by
  induction t with
  | zero => exact ⟨hv,near,by simp,(h v hv near).2⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    obtain ⟨a,b,d,e⟩ := ih
    have mem := (h _ a b).1
    have next := e.trans ((mul_le_of_le_one_left (norm_nonneg _) lc).trans b)
    exact ⟨mem,next,e.trans (mul_le_mul_of_nonneg_left d hc),(h _ mem next).2⟩

theorem accuracy {F : Vec V → Vec V} {c : ℝ} (hc : 0 ≤ c) (lc : c ≤ 1)
    (h : Contracts F x X c) {v : Vec V} (hv : v ∈ X) (near : ‖v-x‖ ≤ radius*‖x‖)
    {t : ℕ} {ε : ℝ} (he : 0 < ε) (budget : Real.log (‖v-x‖/ε) ≤ t*(1-c)) :
    ‖F^[t] v-x‖ ≤ ε :=
  (propagate hc lc h hv near t).2.2.1.trans (geometric_budget hc he budget)
end
end Papers.Phase
