import Papers.LowRank.LocalStep

open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace Papers.LowRank
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "Mat" => Matrix V V ℝ
local notation "E" => EuclideanSpace ℝ V

def radius (U : Mat) (δ : ℝ) := (1+Real.sqrt (dim U))*‖U‖+δ

theorem radius_bound {X U : Mat} {δ : ℝ}
    (h : ‖columns X-columns U‖ ≤ ‖columns U‖+δ) : ‖X‖ ≤ radius U δ := by
  have b := spectral_frobenius (X-U)
  rw [map_sub] at b
  unfold radius
  linarith [rank_frobenius U,norm_sub_norm_le X U]

/-- Choose zero slack for PSD iterates and the full certified radius
for unconstrained symmetric iterates. -/
theorem shift_window {X S : Mat} {d l u z : ℝ} (s : Window S l u)
    (hx : X.IsHermitian) (h : ‖X‖ ≤ d)
    (mode : (z = 0 ∧ X.PosSemidef) ∨ z = d) :
    Window (S+X) (l-z) (u+d) := by
  have w := norm_window hx h
  constructor
  · rcases mode with ⟨rfl,p⟩|rfl
    · convert s.1.add p using 1
      module
    · convert s.1.add w.1 using 1
      module
  · convert s.2.add w.2 using 1
    module

def ValidPath (C S U : Mat) (r : ℕ) (η ν a b z : ℝ) (X : ℕ → Mat) : Prop :=
  X 0 = 0 ∧ (∀ t, dim (X t) ≤ r) ∧ (∀ t, (X t).IsHermitian) ∧
  (z = 0 → ∀ t, (X t).PosSemidef) ∧
  ∀ t, Window (S+X t) a b → TailStep C S (X t) (X (t+1)) U η ν

def Certified (S U : Mat) (η ν q D a b z : ℝ) (X : ℕ → Mat) : Prop :=
  ∀ t : ℕ, ‖columns (X t)-columns U‖ ≤ (ν*q)^t*‖columns U‖ +
      (1-(ν*q)^t)*(ν*η*D/(1-ν*q)) ∧
    Window (S+X t) a b ∧ ∀ (h : (X t).IsHermitian) (i : V), -z ≤ h.eigenvalues i

/-- Induction on the *input* to each step avoids assuming the spectral
bounds for a trajectory that the recurrence has yet to control. -/
theorem certified_path {C S U : Mat} {r : ℕ} {η ν q D l u δ z : ℝ}
    (s : Window S l u) (target : U.PosSemidef) (hδ : 0 ≤ δ)
    (mode : z = 0 ∨ z = radius U δ)
    (ha : 0 < l-z) (hb : 0 < u+radius U δ)
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (rate : 1+(1/(l-z)^2)^2*η^2-2*(1/(u+radius U δ)^2)*η ≤ q^2)
    (contract : ν*q < 1) (budget : ν*η*D/(1-ν*q) ≤ δ)
    (score : ∀ X Z : Mat, dim X ≤ r → dim Z ≤ r → ‖localScore C S X Z U U‖ ≤ D)
    {X : ℕ → Mat} (path : ValidPath C S U r η ν (l-z) (u+radius U δ) z X) :
    Certified S U η ν q D (l-z) (u+radius U δ) z X := by
  obtain ⟨init,rk,sym,pos,tail⟩ := path
  have hu := shift_window s target.1 (show ‖U‖ ≤ radius U δ by
    unfold radius
    nlinarith [mul_nonneg (Real.sqrt_nonneg (dim U)) (norm_nonneg U)])
    (mode.imp_left (fun h => ⟨h,target⟩))
  let ρ := ν*q
  let f := ν*η*D/(1-ρ)
  have hr : 0 ≤ ρ := mul_nonneg hν hq
  have hp : 0 < 1-ρ := sub_pos.mpr contract
  have hf : 0 ≤ f := by unfold f; positivity
  have cert (t : ℕ) (e : ‖columns (X t)-columns U‖ ≤ ρ^t*‖columns U‖+(1-ρ^t)*f) :
      Window (S+X t) (l-z) (u+radius U δ) ∧
      ∀ (h : (X t).IsHermitian) (i : V), -z ≤ h.eigenvalues i := by
    have b : ‖X t‖ ≤ radius U δ := by
      apply radius_bound
      have h1 := mul_le_of_le_one_left (norm_nonneg (columns U))
        (pow_le_one₀ hr contract.le (n := t))
      have h2 := mul_nonneg (pow_nonneg hr t) hf
      change f ≤ δ at budget
      linarith
    have m := mode.imp_left (fun h => And.intro h (pos h t))
    refine ⟨shift_window s (sym t) b m,fun h i => eigen_lower h ?_ i⟩
    rcases m with ⟨rfl,hp⟩|rfl
    · simpa using hp
    exact (norm_window h b).1
  intro t
  induction t with
  | zero =>
    have e : ‖columns (X 0)-columns U‖ ≤ ρ^0*‖columns U‖+(1-ρ^0)*f := by simp [init]
    exact ⟨e,cert 0 e⟩
  | succ t ih =>
    have step := precision_step C S (X t) (X (t+1)) U ha hb hη hν hq rate ih.2.1 hu
      (tail t ih.2.1)
    have e : ‖columns (X (t+1))-columns U‖ ≤ ρ^(t+1)*‖columns U‖+(1-ρ^(t+1))*f := by
      refine step.trans ((add_le_add (mul_le_mul_of_nonneg_left ih.1 hr)
        (mul_le_mul_of_nonneg_left (score _ _ (rk t) (rk _)) (mul_nonneg hν hη))).trans_eq ?_)
      have eq : ν*η*D = (1-ρ)*f := (mul_div_cancel₀ _ hp.ne').symm
      change ρ*(ρ^t*‖columns U‖+(1-ρ^t)*f) + ν*η*D = _
      rw [eq,pow_succ]
      ring
    exact ⟨e,cert _ e⟩

end
end Papers.LowRank
