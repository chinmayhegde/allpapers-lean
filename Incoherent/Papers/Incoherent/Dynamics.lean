import Papers.Incoherent.Main

open scoped InnerProductSpace
noncomputable section
namespace Papers.Incoherent
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Secant incoherence in homogeneous coordinates, including coincident endpoints. -/
def Apart (S T : Set E) (ε : ℝ) :=
  ∀ a ∈ S, ∀ u ∈ S, ∀ b ∈ T, ∀ v ∈ T, Inc ε (a-u) (b-v)

variable {S T : Set E} {δ ε γ : ℝ}

/-- Lemma 2, with the exact coefficient. -/
theorem lemma2 (he : 0 ≤ ε) (he' : ε < 1) (hi : Apart S T ε)
    {a u b v : E} (ha : a ∈ S) (hu : u ∈ S) (hb : b ∈ T) (hv : v ∈ T) :
    |⟪a-u,b-v⟫_ℝ| ≤ ε / (2*(1-ε)) * ‖(a+b)-(u+v)‖^2 := by
  have h := hi a ha u hu b hb v hv
  rw [← sub_add_sub_comm,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 2*(1-ε))]
  have hs := (stable he h).1
  unfold Inc at h
  linarith only [mul_le_mul_of_nonneg_left hs he,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he'.le),
    mul_nonneg (mul_nonneg he (sub_nonneg.mpr he'.le)) (sq_nonneg (‖a-u‖ - ‖b-v‖))]

/-- Includes membership and comparison against every point of the model. -/
structure Project (S : Set E) (γ : ℝ) (P : E → E) : Prop where
  mem : ∀ x, P x ∈ S
  best : ∀ x y, y ∈ S → ‖P x - x‖^2 ≤ ‖y - x‖^2 + γ

def SumRIP (A : E →ₗ[ℝ] F) (S T : Set E) (δ : ℝ) :=
  ∀ a ∈ S, ∀ u ∈ S, ∀ b ∈ T, ∀ v ∈ T,
    let x := (a-u)+(b-v)
    (1-δ)*‖x‖^2 ≤ ‖A x‖^2 ∧ ‖A x‖^2 ≤ (1+δ)*‖x‖^2

/-- G is the transpose scaled by 1/(1+δ). Both projections use the old pair. -/
def run (A : E →ₗ[ℝ] F) (G : F → E) (P Q : E → E) (z : F) : ℕ → E × E
  | 0 => (0,0)
  | n+1 =>
    let y := run A G P Q z n
    let p := G (z - A (y.1 + y.2))
    (P (y.1+p),Q (y.2+p))

variable {A : E →ₗ[ℝ] F} {G : F → E} {P Q : E → E}
    (hp : Project S γ P) (hq : Project T γ Q)
    (hs : (0:E) ∈ S) (ht : (0:E) ∈ T)

include hp hq hs ht in
theorem valid (A : E →ₗ[ℝ] F) (G : F → E) (z : F) (n : ℕ) :
    (run A G P Q z n).1 ∈ S ∧ (run A G P Q z n).2 ∈ T := by
  cases n with
  | zero => exact ⟨hs,ht⟩
  | succ n => rw [run]; exact ⟨hp.mem _,hq.mem _⟩

omit [InnerProductSpace ℝ E] in
theorem Project.shift {u : E} (h : Project S γ P) (hu : u ∈ S) (a p : E) :
    ‖(P (a+p)-u)-(a-u)-p‖^2 ≤ ‖-(a-u)-p‖^2 + γ := by
  rw [show P (a+p)-u-(a-u)-p = P (a+p)-(a+p) by abel,
      show -(a-u)-p = u-(a+p) by abel]
  exact h.best _ _ hu

/-- All secant, proxy and projection hypotheses in the one-step estimate
follow from the global assumptions for Algorithm 1. -/
structure Setup (S T : Set E) (A : E →ₗ[ℝ] F) (G : F → E) (P Q : E → E)
    (δ ε γ : ℝ) : Prop where
  left : Project S γ P
  right : Project T γ Q
  gram : ∀ x y, (1+δ)*⟪x,G y⟫_ℝ = ⟪A x,y⟫_ℝ
  rip : SumRIP A S T δ
  sep : Apart S T ε
  dn : 0 ≤ δ
  en : 0 ≤ ε
  gn : 0 ≤ γ
  cond : δ*(3+7*ε) < 1-11*ε

def residual (A : E →ₗ[ℝ] F) (z : F) (y : E × E) := ‖z - A (y.1+y.2)‖^2

def err (u v : E) (y : E × E) := ‖y.1-u‖^2 + ‖y.2-v‖^2

variable (H : Setup S T A G P Q δ ε γ) {u v : E} (hu : u ∈ S) (hv : v ∈ T)
include H

theorem Setup.bounds : δ < 1 ∧ ε < 1 ∧ 0 < base δ ε := by
  have hd : δ < 1 := by linarith only [H.cond,H.en,mul_nonneg H.dn H.en]
  have he : ε < 1 := by linarith only [H.cond,H.en,H.dn,mul_nonneg H.dn H.en]
  exact ⟨hd,he,mul_pos (sub_pos.mpr hd) (sub_pos.mpr he)⟩

theorem Setup.feasible (z : F) (n : ℕ) (start : n = 0 → (0:E) ∈ S ∧ (0:E) ∈ T) :
    (run A G P Q z n).1 ∈ S ∧ (run A G P Q z n).2 ∈ T := by
  cases n with
  | zero => exact start rfl
  | succ n => rw [run]; exact ⟨H.left.mem _,H.right.mem _⟩

include hu hv

theorem Setup.step (e : F) (n : ℕ) (start : n = 0 → (0:E) ∈ S ∧ (0:E) ∈ T) :
    let z := A (u+v)+e
    let y := run A G P Q z
    residual A z (y (n+1)) ≤ ‖e‖^2 + oldCost δ ε * err u v (y n) +
      newCost δ ε * err u v (y (n+1)) + 2*(1+δ)*γ := by
  let z := A (u+v)+e
  let y := run A G P Q z
  let a := (y n).1
  let b := (y n).2
  let p := G (z - A (a+b))
  let c := P (a+p)
  let d := Q (b+p)
  obtain ⟨ha,hb⟩ := H.feasible z n start
  have hc : c ∈ S := H.left.mem _
  have hd : d ∈ T := H.right.mem _
  have sub (x y : E) : e-A ((x-u)+(y-v)) = z-A (x+y) := by
    rw [sub_add_sub_comm,map_sub]; unfold z; abel
  have h := spin_step A (a-u) (b-v) (c-u) (d-v) p e H.dn H.bounds.1.le H.en
    (by intro x; rw [sub]; exact H.gram _ _)
    (H.left.shift hu a p) (H.right.shift hv b p)
    (H.rip a ha u hu b hb v hv).1
    (by rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]; exact (H.rip c hc a ha d hd b hb).2)
    (H.sep a ha u hu b hb v hv)
    (by rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]; exact H.sep c hc a ha d hd b hb)
  rw [sub] at h
  exact h

theorem Setup.compare (e : F) {τ : ℝ} (hp : 0 < τ) (n : ℕ) (start : n = 0 → (0:E) ∈ S ∧ (0:E) ∈ T) :
    let z := A (u+v)+e
    let y := run A G P Q z n
    base δ ε * err u v y ≤ (1+τ)*residual A z y + (1+1/τ)*‖e‖^2 := by
  let z := A (u+v)+e
  let y := run A G P Q z n
  obtain ⟨ha,hb⟩ := H.feasible z n start
  have h := loss_to_error A (y.1-u) (y.2-v) e H.bounds.1.le H.en hp
    (H.sep _ ha u hu _ hb v hv) (H.rip _ ha u hu _ hb v hv).1
  rw [sub_add_sub_comm,map_sub,show e-(A (y.1+y.2)-A (u+v)) = z - A (y.1+y.2) by unfold z; abel] at h
  exact h

end Papers.Incoherent
