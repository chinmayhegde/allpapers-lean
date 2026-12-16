import Papers.LowRank.ExactPath

open MeasureTheory Real
open scoped ENNReal
open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

/-- A symmetric variant of Algorithm 1. Keep signed eigenvalues.
The retained set need only satisfy a squared-energy threshold ratio γ. -/
def Selects (C B X Z : Mat) (η γ : ℝ) (r : ℕ) : Prop :=
  ∃ (R : Mat) (u : OrthonormalBasis V ℝ E) (S : Finset V) (a : V → ℝ) (t : ℝ),
    R * Rᴴ = 1 ∧ (∀ i, columns R i = u i) ∧ S.card = r ∧ 0 ≤ t ∧
    (∀ i, columns ((X-η • precisionScore C (B+X))*R) i = a i • u i) ∧
    columns (Z*R) = cut S (fun i => a i • u i) ∧
    (∀ i ∈ S, γ*t ≤ (a i)^2) ∧ (∀ i ∈ Sᶜ, (a i)^2 ≤ t)

theorem Selects.feasible {C B X Z : Mat} {η γ : ℝ} {r : ℕ} (h : Selects C B X Z η γ r) :
    dim Z ≤ r ∧ Z.IsHermitian := by
  obtain ⟨R,u,S,a,t,orth,basis,rfl,_,_,out,_,_⟩ := h
  constructor
  · have sub : col (columns Z) ≤ col (columns (Z*R)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simpa only [rotate_columns,Matrix.mul_assoc,orth,mul_one] using
        rotate_mem Rᴴ (columns (Z*R)) i
    refine (Submodule.finrank_mono sub).trans ?_
    rw [out]
    exact cut_rank _ _
  let d := fun i => if i ∈ S then a i else 0
  have eq : Z*R = R*diagonal d := by
    ext i j
    have f := congrArg (fun x : Columns V E => x j i) out
    have e : u j i = R i j := congrArg (fun x : E => x i) (basis j).symm
    change (Z*R) i j = cut S (fun k => a k • u k) j i at f
    rw [f,mul_diagonal]
    by_cases hj : j ∈ S <;> simp [cut,hj,d,e,mul_comm]
  have p : (R * diagonal d * Rᴴ).IsHermitian := by
    simp [IsHermitian,Matrix.mul_assoc]
  rwa [← eq, Matrix.mul_assoc,orth,mul_one] at p

def SignedPath (C B : Mat) (X : ℕ → Mat) (η γ : ℝ) (r : ℕ) :=
  X 0 = 0 ∧ ∀ t, Selects C B (X t) (X (t+1)) η γ r

theorem SignedPath.valid {C B U : Mat} {X : ℕ → Mat} {η γ z : ℝ} {r : ℕ}
    (path : SignedPath C B X η γ r) (hz : 0 < z) (hγ : 0 < γ) (hr : dim U < r)
    (ratio : (dim U:ℝ) ≤ γ*(r-dim U)) (a b : ℝ) :
    ValidPath C B U r η (√(1+2*excess r (dim U) γ)) a b z X := by
  have p (t : ℕ) : dim (X t) ≤ r ∧ (X t).IsHermitian := by
    cases t with
    | zero =>
      rw [path.1]
      refine ⟨?_,isHermitian_zero⟩
      have h : col (columns (0 : Mat)) ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        simp
      unfold dim
      rw [le_bot_iff.mp h]
      simp
    | succ i => exact (path.2 i).feasible
  refine ⟨path.1,fun t => (p t).1,fun t => (p t).2,fun h => (hz.ne' h).elim,?_⟩
  intro t _
  obtain ⟨R,u,S,v,d,orth,_,e,hd,eig,out,keep,drop⟩ := path.2 t
  subst r
  exact selection_tail C B _ _ U R orth u S v hd hγ hr (.inr ratio)
    (fun i => .inl (eig i)) out keep drop

/-- Theorems 12–13 for aligned selection. The full radius is used
both in the curvature constants and in the lower eigenvalue bound. -/
theorem signed_precision {S U : Mat} {n r : ℕ} {l u δ γ : ℝ}
    (hn : 0 < n) (size : Fintype.card V ≤ n) (s : Window S l u)
    (target : U.PosSemidef) (hδ : 0 < δ) (hl : 0 < l) (hu : 0 < u)
    (hγ : 0 < γ) (margin : radius U δ < l)
    (ratio : (dim U:ℝ) ≤ γ*(r-dim U))
    (rank : (dim U : ℝ)+4*dim U/γ*((u+radius U δ)/(l-radius U δ))^8 < r) :
    let z := radius U δ
    let a := l-z
    let b := u+z
    let η := stepLength a b
    let ν := √(1+2*excess r (dim U) γ)
    let q := stepFactor a b
    let hp := (s.positive hl).add_posSemidef target
    ν*q < 1 ∧ (ν*η*scoreLevel (S+U) r n/(1-ν*q) ≤ δ →
      Normal.iid V n {w | ¬ ∀ X : ℕ → Mat,
        SignedPath (Normal.empirical hp w) S X η γ r →
        Certified S U η ν q (scoreLevel (S+U) r n) a b z X} ≤
      2 * ENNReal.ofReal (exp (-(Fintype.card V:ℝ)))) := by
  intro z a b η ν q hp
  have hz : 0 < z := by unfold z radius; positivity
  have ha : 0 < a := sub_pos.mpr margin
  have hb : 0 < b := by unfold b; positivity
  have hη : 0 ≤ η := by unfold η stepLength; positivity
  have hν : 0 ≤ ν := sqrt_nonneg _
  have hq : 0 ≤ q := sqrt_nonneg _
  have hr : dim U < r := by
    have h : (dim U:ℝ) < r := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) rank
    exact_mod_cast h
  have contract : ν*q < 1 := eighth_power (Nat.cast_nonneg (dim U)) hγ ha hb rank
  refine ⟨contract,fun budget => ?_⟩
  have h := gaussian_path hp hn size hr.le s target hδ.le (Or.inr rfl)
    ha hb hη hν hq (sqrt_upper _) contract budget
  refine le_trans (measure_mono ?_) h
  intro w bad good
  apply bad
  exact fun X path => good X (path.valid hz hγ hr ratio a b)

end
end Papers.LowRank
