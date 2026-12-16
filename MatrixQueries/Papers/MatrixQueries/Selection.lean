import Papers.MatrixQueries.SignSketch

open Finset Real
namespace Papers.MatrixQueries.Sign
noncomputable section
open scoped Classical
variable {V I J α : Type} [Fintype V] [Fintype I] [Fintype α] {P : Finset J} {n : ℕ}

def pick (hp : P.Nonempty) (S : J → ℝ) := (P.exists_min_image S hp).choose

def accurate (ε : ℝ) (D : J → ℝ) (j : J) (P : Finset J) :=
  j ∈ P ∧ ∀ k ∈ P, √(D j) ≤ (1+ε)*√(D k)

theorem select_bound (hp : P.Nonempty) (S : α → J → ℝ) (D : J → ℝ)
    (hd : ∀ j, 0 ≤ D j) {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (err : ∀ j ∈ P, prob (fun r => ¬((1-ε/4)*D j ≤ S r j ∧ S r j ≤ (1+ε/4)*D j)) ≤ p) :
    prob (fun r => ¬accurate ε D (pick hp (S r)) P) ≤ P.card*p := by
  let bad := fun j r => ¬((1-ε/4)*D j ≤ S r j ∧ S r j ≤ (1+ε/4)*D j)
  have hb : ∑ j ∈ P, prob (bad j) ≤ P.card*p :=
    (sum_le_sum err).trans_eq (by rw [sum_const,nsmul_eq_mul])
  refine le_trans (Sign.union P bad _ ?_) hb
  intro r h
  by_contra hall
  have ok (j) (hj : j ∈ P) := not_not.mp (show ¬bad j r from fun h => hall ⟨j,hj,h⟩)
  apply h
  obtain ⟨hm,hle⟩ := (P.exists_min_image (S r) hp).choose_spec
  refine ⟨hm,fun k hk => ?_⟩
  have b := (ok _ hm).1.trans ((hle k hk).trans (ok k hk).2)
  have factor : 1+ε/4 ≤ (1-ε/4)*(1+ε)^2 := by
    linarith only [he,sq_nonneg ε,mul_nonneg (sub_nonneg.mpr he') (sq_nonneg ε)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (hd k)]
  apply le_of_mul_le_mul_left _ (show 0 < 1-ε/4 by linarith)
  rw [← mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_right factor (hd k))

def query (A : I → V → ℝ) (r : V → Bool) (i : I) := dot univ (A i) r

omit [Fintype I] in
theorem query_sub (A B : I → V → ℝ) (r : V → Bool) :
    query (A-B) r = query A r - query B r := by
  funext i
  simp [query,dot,mul_sub,sum_sub_distrib]

def residual (B : I → V → ℝ) (r : Fin n → V → Bool) (Y : Fin n → I → ℝ) :=
  (∑ t, energy univ (Y t - query B (r t))) / n

theorem residual_eq (A B : I → V → ℝ) (r : Fin n → V → Bool) :
    residual B r (fun t => query A (r t)) = estimate (A-B) r := by
  unfold residual estimate
  simp_rw [← query_sub]
  rfl

/-- Claim 1. The algorithm receives n right products. A singleton family
can be returned without making a query. -/
theorem sign_select (hp : P.Nonempty) (A : I → V → ℝ) (B : J → I → V → ℝ)
    {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hn : 0 < n)
    (size : 512*log (4*P.card/δ)/ε^2 ≤ n) :
    prob (fun r : Fin n → V → Bool =>
      ¬accurate ε (fun j => mass (A-B j))
        (pick hp (fun j => residual (B j) r (fun t => query A (r t)))) P) < δ := by
  have hk : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have hs : 32*log (4*P.card/δ)/(ε/4)^2 ≤ n := by convert size using 1; ring
  refine lt_of_le_of_lt (select_bound hp _ _ (fun j => mass_nn (A-B j)) he he' ?_)
    (risk_budget (by positivity : 0 < ε/4) hd hk hs)
  intro j _
  simp_rw [residual_eq]
  exact two_tails _ hn (by positivity) (by linarith)

end
end Papers.MatrixQueries.Sign
