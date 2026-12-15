import Papers.Rate
import Papers.ApproxModels.Main
import Papers.Core

open scoped InnerProductSpace
namespace Papers.Subspaces
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
noncomputable def P (U : Submodule ℝ E) (x : E) : E := U.orthogonalProjection x

theorem energy (U : Submodule ℝ E) (x : E) :
    ‖x‖^2 = ‖x-P U x‖^2 + ‖P U x‖^2 := by
  have h : ⟪x-P U x,P U x⟫_ℝ = 0 :=
    U.orthogonalProjection_inner_eq_zero x _ (U.orthogonalProjection x).property
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real]
  linarith

theorem gain (U V : Submodule ℝ E) (x : E) :
    ‖P U x‖^2 + ‖P V (x-P U x)‖^2 ≤ ‖P (U ⊔ V) x‖^2 := by
  let W := U ⊔ V
  let z := P U x + P V (x-P U x)
  have hz : z ∈ W := Submodule.add_mem_sup (U.orthogonalProjection x).property
    (V.orthogonalProjection (x-P U x)).property
  have h : ⟪x-P W x,P W x-z⟫_ℝ = 0 :=
    W.orthogonalProjection_inner_eq_zero x _ (W.sub_mem (W.orthogonalProjection x).property hz)
  have eq := norm_add_sq_real (x-P W x) (P W x-z)
  rw [h,sub_add_sub_cancel] at eq
  have e := energy V (x-P U x)
  rw [sub_sub] at e
  change ‖P U x‖^2 + ‖P V (x-P U x)‖^2 ≤ ‖P W x‖^2
  change ‖x-P U x‖^2 = ‖x-z‖^2 + ‖P V (x-P U x)‖^2 at e
  linarith only [e,eq,energy W x,energy U x,sq_nonneg ‖P W x-z‖]

/-- a is the norm ratio, so the input energy ratio is a². -/
theorem improve {a X Y R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : 0 ≤ R)
    (hx : a*R ≤ X) (hy : R ≤ Y+X) :
    (a^2+a^2*(1-a)^2)*R^2 ≤ X^2+a^2*Y^2 := by
  have hs : a^2*(1-a)*R ≤ a*R := by
    apply mul_le_mul_of_nonneg_right _ hr
    nlinarith [mul_nonneg (sq_nonneg a) ha]
  linarith only [sq_nonneg (X-a*R), mul_nonneg (sq_nonneg a) (sq_nonneg (Y-(1-a)*R)),
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx),
    mul_nonneg (show 0 ≤ a^2*(1-a)*R from
      mul_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')) hr) (sub_nonneg.mpr hy)]

theorem boost (U V T : Submodule ℝ E) (x : E) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (first : a*‖P T x‖ ≤ ‖P U x‖)
    (second : a*‖P T (x-P U x)‖ ≤ ‖P V (x-P U x)‖) :
    (a^2 + a^2*(1-a)^2)*‖P T x‖^2 ≤ ‖P (U ⊔ V) x‖^2 := by
  have hsmall : ‖P T (P U x)‖ ≤ ‖P U x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [energy T (P U x),sq_nonneg ‖P U x-P T (P U x)‖]
  have he : P T x = P T (x-P U x) + P T (P U x) := by
    simp [P,map_sub]
  have h : ‖P T x‖ ≤ ‖P T (x-P U x)‖ + ‖P U x‖ :=
    calc
      _ = ‖P T (x-P U x) + P T (P U x)‖ := congrArg norm he
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hsmall)
  linarith only [improve ha ha' (norm_nonneg _) first h,gain U V x,
    pow_le_pow_left₀ (by positivity) second 2]

/-- A sequential residual version of head boosting. Each round adds one subspace. -/
noncomputable def grow (H : E → Submodule ℝ E) (x : E) : ℕ → Submodule ℝ E
  | 0 => ⊥
  | n+1 => let U := grow H x n
           U ⊔ H (x-P U x)

theorem boosted (H : E → Submodule ℝ E) (x : E) (T : Submodule ℝ E)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (head : ∀ y, c * ‖P T y‖ ≤ ‖P (H y) y‖)
    (n : ℕ) (budget : 1 ≤ n*(c*ε)^2) :
    (1-ε)*‖P T x‖ ≤ ‖P (grow H x n) x‖ := by
  let R := ‖P T x‖
  have hr : 0 ≤ R := norm_nonneg _
  have aux (i : ℕ) : (1-ε)*R ≤ ‖P (grow H x i) x‖ ∨
      i*(c*ε)^2*R^2 ≤ ‖P (grow H x i) x‖^2 := by
    induction i with
    | zero => right; simp [sq_nonneg]
    | succ i ih =>
      let U := grow H x i
      let y := x-P U x
      have hg : ‖P U x‖^2 + ‖P (H y) y‖^2 ≤ ‖P (grow H x (i+1)) x‖^2 :=
        gain U (H y) x
      by_cases done : (1-ε)*R ≤ ‖P U x‖
      · left
        apply done.trans
        exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hg) (norm_nonneg _)
      right
      have ih' := ih.resolve_left done
      have short : ‖P T (P U x)‖ ≤ ‖P U x‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        linarith only [energy T (P U x),sq_nonneg ‖P U x-P T (P U x)‖]
      have tr : R ≤ ‖P T y‖ + ‖P U x‖ := by
        have eq : P T x = P T y + P T (P U x) := by simp [P,y,map_sub]
        exact (congrArg norm eq).le.trans ((norm_add_le _ _).trans (add_le_add le_rfl short))
      have hlow := (mul_le_mul_of_nonneg_left (show ε*R ≤ ‖P T y‖ by
        linarith only [tr,lt_of_not_ge done]) hc.le).trans (head y)
      rw [Nat.cast_succ]
      change (i:ℝ)*(c*ε)^2*R^2 ≤ ‖P U x‖^2 at ih'
      linarith only [ih',hg,pow_le_pow_left₀ (by positivity) hlow 2]
  rcases aux n with h|h
  · exact h
  have final : R ≤ ‖P (grow H x n) x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [h,mul_le_mul_of_nonneg_right budget (sq_nonneg R)]
  exact (show (1-ε)*R ≤ R by nlinarith).trans final

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem as_iht (A : E →ₗ[ℝ] F) (x : E) (e : F) (a p : ℕ → E)
    (U V : ℕ → Submodule ℝ E) {δ c d q k : ℝ}
    (hd : 0 ≤ δ) (hk : 0 ≤ k) (hk' : 1+δ ≤ k^2)
    (hc : 0 ≤ c) (ht : 0 ≤ d) (ha : 0 ≤ c*(1-δ)-δ) (hq : 0 < q)
    (unit : q^2+(c*(1-δ)-δ)^2 = 1) (rate : (1+d)*(δ+q) < 1)
    (rip : ∀ i, RIP A (U i ⊔ V i) δ) (hr : ∀ i, x-a i ∈ U i)
    (adj : ∀ i v, ⟪p i,v⟫_ℝ = ⟪A x+e-A (a i),A v⟫_ℝ)
    (head : ∀ i, c*‖P (U i) (p i)‖ ≤ ‖P (V i) (p i)‖)
    (tail : ∀ i, ‖a (i+1)-(a i+P (V i) (p i))‖ ≤ d*‖x-(a i+P (V i) (p i))‖)
    (n : ℕ) :
    let r := (1+d)*(δ+q)
    let noise := (1+d)*(k*‖e‖+(c*(1-δ)-δ)*((1+c)*(k*‖e‖))/q)
    ‖x-a n‖ ≤ r^n*‖x-a 0‖+(1-r^n)*(noise/(1-r)) := by
  apply iterate_bound (fun i => ‖x-a i‖) _ _ (by positivity) _ n
  intro i
  rw [mul_div_cancel₀ _ (sub_pos.mpr rate).ne']
  have h := ApproxModels.projected_iht (rip i) (hr i) hd hk hk' hc ht ha hq unit
    (adj i) (head i) (tail i)
  linarith only [h]

theorem accuracy (A : E →ₗ[ℝ] F) (x : E) (e : F) (a p : ℕ → E)
    (U V : ℕ → Submodule ℝ E) {δ c d q k : ℝ}
    (hd : 0 ≤ δ) (hk : 0 ≤ k) (hk' : 1+δ ≤ k^2)
    (hc : 0 ≤ c) (ht : 0 ≤ d) (ha : 0 ≤ c*(1-δ)-δ) (hq : 0 < q)
    (unit : q^2+(c*(1-δ)-δ)^2 = 1) (rate : (1+d)*(δ+q) < 1)
    (rip : ∀ i, RIP A (U i ⊔ V i) δ) (hr : ∀ i, x-a i ∈ U i)
    (adj : ∀ i v, ⟪p i,v⟫_ℝ = ⟪A x+e-A (a i),A v⟫_ℝ)
    (head : ∀ i, c*‖P (U i) (p i)‖ ≤ ‖P (V i) (p i)‖)
    (tail : ∀ i, ‖a (i+1)-(a i+P (V i) (p i))‖ ≤ d*‖x-(a i+P (V i) (p i))‖)
    {n : ℕ} {ε : ℝ} (he : 0 < ε)
    (budget : Real.log (‖x-a 0‖/ε) ≤ n*(1-(1+d)*(δ+q))) :
    let r := (1+d)*(δ+q)
    let noise := (1+d)*(k*‖e‖+(c*(1-δ)-δ)*((1+c)*(k*‖e‖))/q)
    ‖x-a n‖ ≤ ε+noise/(1-r) := by
  exact (as_iht A x e a p U V hd hk hk' hc ht ha hq unit rate rip hr adj head tail n).trans
    (geometric_floor (by positivity) he budget
      (div_nonneg (by positivity) (sub_nonneg.mpr rate.le)))
end Papers.Subspaces
