import Papers.LowRank.Selection
import Papers.LowRank.Iterates

open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

/-- An exact step in an orthonormal eigenbasis of the full update.
Pad the selected set with zero modes if fewer than r eigenvalues are positive. -/
def Clips (C B X Z : Mat) (η : ℝ) (r : ℕ) : Prop :=
  ∃ (R : Mat) (u : OrthonormalBasis V ℝ E) (S : Finset V) (a : V → ℝ) (t : ℝ),
    R * Rᴴ = 1 ∧ (∀ i, columns R i = u i) ∧ S.card = r ∧ 0 ≤ t ∧
    (∀ i, columns ((X-η • precisionScore C (B+X))*R) i = a i • u i) ∧
    columns (Z*R) = cut S (fun i => max (a i) 0 • u i) ∧
    (∀ i ∈ S, t ≤ (max (a i) 0)^2) ∧ (∀ i ∈ Sᶜ, (max (a i) 0)^2 ≤ t)

theorem Clips.feasible {C B X Z : Mat} {η : ℝ} {r : ℕ} (h : Clips C B X Z η r) :
    dim Z ≤ r ∧ Z.PosSemidef := by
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
  let d := fun i => if i ∈ S then max (a i) 0 else 0
  have hd : (diagonal d).PosSemidef := PosSemidef.diagonal (by
    intro i
    simp only [d,Pi.zero_apply]
    split <;> simp)
  have eq : Z*R = R*diagonal d := by
    ext i j
    have f := congrArg (fun x : Columns V E => x j i) out
    have e : u j i = R i j := congrArg (fun x : E => x i) (basis j).symm
    change (Z*R) i j = cut S (fun k => max (a k) 0 • u k) j i at f
    rw [f,mul_diagonal]
    by_cases hj : j ∈ S <;> simp [cut,hj,d,e,mul_comm]
  have p := hd.mul_mul_conjTranspose_same R
  rwa [← eq, Matrix.mul_assoc,orth,mul_one] at p

def multiplier (r k : ℕ) := Real.sqrt (1+2*excess r k 1)

theorem Clips.tail {C B X Z U : Mat} {η : ℝ} {r : ℕ} (h : Clips C B X Z η r)
    (hu : U.PosSemidef) (hr : dim U < r) :
    TailStep C B X Z U η (multiplier r (dim U)) := by
  obtain ⟨R,u,S,a,t,orth,basis,rfl,ht,eig,out,keep,drop⟩ := h
  refine selection_tail C B X Z U R orth u S (fun i => max (a i) 0)
    ht zero_lt_one hr (.inl rfl) ?_ out (by simpa using keep) drop
  intro i
  rw [eig]
  rcases le_total 0 (a i) with p|p
  · exact .inl (by simp [max_eq_left p])
  have e : columns (U*R) i = U.toEuclideanLin (u i) := by
    rw [← basis i]
    rfl
  right
  refine ⟨max_eq_right p,?_⟩
  rw [real_inner_smul_left,e,real_inner_comm]
  exact mul_nonpos_of_nonpos_of_nonneg p ((psd_criterion hu.1).mp hu _)

def ClipPath (C B : Mat) (X : ℕ → Mat) (η : ℝ) (r : ℕ) :=
  X 0 = 0 ∧ ∀ t, Clips C B (X t) (X (t+1)) η r

theorem ClipPath.valid {C B U : Mat} {X : ℕ → Mat} {η : ℝ} {r : ℕ}
    (path : ClipPath C B X η r) (hu : U.PosSemidef) (hr : dim U < r) (a b : ℝ) :
    ValidPath C B U r η (multiplier r (dim U)) a b 0 X := by
  have p (t : ℕ) : dim (X t) ≤ r ∧ (X t).PosSemidef := by
    cases t with
    | zero =>
      rw [path.1]
      refine ⟨?_,PosSemidef.zero⟩
      have h : col (columns (0 : Mat)) ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        simp
      unfold dim
      rw [le_bot_iff.mp h]
      simp
    | succ i => exact (path.2 i).feasible
  exact ⟨path.1,fun t => (p t).1,fun t => (p t).2.1,fun _ t => (p t).2,
    fun t _ => (path.2 t).tail hu hr⟩

end
end Papers.LowRank
