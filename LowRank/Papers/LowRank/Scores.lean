import Papers.LowRank.Descent

open scoped InnerProductSpace
open Module Finset
namespace Papers.LowRank
noncomputable section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform deterministic implication in Theorem 10. The spectral bound
is written on the transpose, so it controls all adaptive column spaces. -/
theorem projected_score (g : Columns ι E) (J : Submodule ℝ E) {D : ℝ}
    (spectral : ∀ v : E, ∑ i, ‖⟪v,g i⟫_ℝ‖^2 ≤ D*‖v‖^2) :
    ‖compress J g‖^2 ≤ (finrank ℝ J : ℝ)*D := by
  let u := stdOrthonormalBasis ℝ J
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑ i, ‖J.orthogonalProjection (g i)‖^2 ≤ _
  simp_rw [← u.sum_sq_norm_inner, Submodule.inner_orthogonalProjection_eq_of_mem_left]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin (finrank ℝ J), D := by
      apply sum_le_sum
      intro j _
      have hn : ‖(u j : E)‖ = 1 := u.orthonormal.1 j
      exact (spectral (u j)).trans_eq (by rw [hn,one_pow,mul_one])
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem covariance_score (g x z y : Columns ι E) {r : ℕ} {c p n : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hn : 0 < n)
    (hx : finrank ℝ (col x) ≤ r) (hz : finrank ℝ (col z) ≤ r)
    (hy : finrank ℝ (col y) ≤ r)
    (spectral : ∀ v : E, ∑ i, ‖⟪v,g i⟫_ℝ‖^2 ≤ (c*Real.sqrt (p/n))^2*‖v‖^2) :
    ‖compress (joint x z y) g‖ ≤ Real.sqrt 3*c*Real.sqrt (r*p/n) := by
  have h : (finrank ℝ (joint x z y) : ℝ) ≤ 3*r := by
    exact_mod_cast (show finrank ℝ (joint x z y) ≤ 3*r by
      have := joint_dim x z y hx hz
      omega)
  apply le_of_sq_le_sq _ (by positivity)
  refine (projected_score g _ spectral).trans
    ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_)
  rw [mul_pow c,mul_pow (Real.sqrt 3*c),mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

variable {n : ℕ}

def score (A : Fin n → Columns ι E) (g : ℝ → ℝ) (d : Fin n → ℝ)
    (x : Columns ι E) : Columns ι E :=
  (n : ℝ)⁻¹ • ∑ i, (g ⟪A i,x⟫_ℝ - d i) • A i

def readings (A : Fin n → Columns ι E) (v : Columns ι E) : EuclideanSpace ℝ (Fin n) :=
  fun i => ⟪A i,v⟫_ℝ

/-- Equation (5) on the upper RIP event, with the gradient of (4) and
the observation model substituted. -/
theorem sensing_score (A : Fin n → Columns ι E) (g : ℝ → ℝ)
    (u : Columns ι E) (e : EuclideanSpace ℝ (Fin n)) (J : Submodule ℝ E)
    {δ : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ)
    (upper : ∀ v : Columns ι E, (∀ i, v i ∈ J) →
      ‖readings A v‖^2 ≤ n*(1+δ)*‖v‖^2) :
    let d := fun i => g ⟪A i,u⟫_ℝ + e i
    ‖compress J (score A g d u)‖ ≤ (1+δ)/Real.sqrt n * ‖e‖ := by
  intro d
  let v := compress J (score A g d u)
  have hv : ∀ i, v i ∈ J := fun i => (J.orthogonalProjection _).property
  have h : ‖v‖^2 = (n : ℝ)⁻¹ * ⟪-e,readings A v⟫_ℝ := by
    calc
      _ = ⟪compress J (score A g d u),v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
      _ = _ := by
        rw [compress_inner _ _ _ hv,score,real_inner_smul_left,sum_inner,PiLp.inner_apply]
        congr 1
        apply sum_congr rfl
        intro i _
        simp [d,readings,real_inner_smul_left,mul_sum,mul_comm]
  have hA : ‖readings A v‖ ≤ Real.sqrt n * (1+δ) * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact (upper v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (sq_nonneg _))
  apply cancel_sq (norm_nonneg _) (by positivity)
  change ‖v‖^2 ≤ _ * ‖v‖
  rw [h]
  have hh := real_inner_le_norm (-e) (readings A v)
  rw [norm_neg] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hA (norm_nonneg e))) (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq ?_
  field_simp
  linarith only [congrArg (fun a : ℝ => (1+δ)*‖e‖*‖v‖*a) (Real.sq_sqrt (Nat.cast_nonneg n))]

/-- Corollary 7 conditional on the descent recurrence and the RIP event.
The projected score and joint space can change at every iteration. -/
theorem sensing_budget (A : Fin n → Columns ι E) (g : ℝ → ℝ)
    (u : Columns ι E) (e : EuclideanSpace ℝ (Fin n))
    (x : ℕ → Columns ι E) (J : ℕ → Submodule ℝ E)
    {δ ρ ν η θ : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (hc : ρ < 1) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hθ : 0 < θ)
    (init : x 0 = 0)
    (upper : ∀ j, ∀ v : Columns ι E, (∀ i, v i ∈ J j) →
      ‖readings A v‖^2 ≤ n*(1+δ)*‖v‖^2)
    (step : ∀ j, ‖x (j+1)-u‖ ≤ ρ*‖x j-u‖ +
      ν*η*‖compress (J j) (score A g (fun i => g ⟪A i,u⟫_ℝ + e i) u)‖)
    {T : ℕ} (budget : Real.log (‖u‖/θ) ≤ (T+1:ℕ)*(1-ρ)) :
    ‖x (T+1)-u‖ ≤ θ + ν*η*((1+δ)/Real.sqrt n*‖e‖)/(1-ρ) := by
  let b := ν*η*((1+δ)/Real.sqrt n*‖e‖)/(1-ρ)
  have hp := sub_pos.mpr hc
  have h (j : ℕ) : ‖x (j+1)-u‖ ≤ ρ*‖x j-u‖ + (1-ρ)*b := by
    unfold b
    rw [mul_div_cancel₀ _ hp.ne']
    exact (step j).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sensing_score A g u e (J j) hn hδ (upper j)) (mul_nonneg hν hη)))
  have hpath := iterate_bound (fun j => ‖x j-u‖) ρ b hρ h (T+1)
  rw [init,zero_sub,norm_neg] at hpath
  exact hpath.trans (geometric_floor hρ hθ budget (by unfold b; positivity))

end
end Papers.LowRank
