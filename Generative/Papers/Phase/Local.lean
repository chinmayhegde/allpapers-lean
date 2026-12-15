import Papers.Phase.Moment
open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.Phase
noncomputable section
variable {V I : Type} [Fintype V] {n k : ℕ}

def signed (w u : ℝ) := if 0 ≤ w then |u| else -|u|
def data (w y : Vec (Fin n)) : Vec (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => signed (w i) (y i)

theorem consistent (y : Vec (Fin n)) : data y y = y := by
  ext i
  change signed _ _ = _
  unfold signed
  split
  · exact abs_of_nonneg (by assumption)
  rw [abs_of_neg (by linarith),neg_neg]

theorem sign_free (w y : Vec (Fin n)) : data w (-y) = data w y := by
  ext i
  change signed (w i) (-(y i)) = signed (w i) (y i)
  simp [signed]

/-- Charge only coordinates at which an incorrect sign actually changed the data. -/
theorem wrong_sign {w u : ℝ} (h : signed w u ≠ u) :
    u^2 ≤ (w-u)^2 ∧ (signed w u-u)^2 = 4*u^2 := by
  unfold signed at *
  split at h
  · have neg : u < 0 := lt_of_not_ge (fun a => h (abs_of_nonneg a))
    rw [if_pos (by assumption),abs_of_neg neg]
    constructor
    · nlinarith
    ring
  have pos : 0 < u := lt_of_not_ge (fun a => h (by rw [abs_of_nonpos a,neg_neg]))
  rw [if_neg (by assumption),abs_of_pos pos]
  constructor
  · nlinarith
  ring

def radius : ℝ := 1/10^17

theorem charge {w u d y x H X : ℝ} (err : w-u = H*(d+y)) (sig : u = X*x)
    (hp : 0 ≤ H) (small : H ≤ radius*X) :
    (signed w u-u)^2 ≤ 16*H^2*(d^2+excess y x) := by
  have hn : 0 ≤ excess y x := le_max_left _ _
  by_cases ok : signed w u = u
  · rw [ok,sub_self]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]; positivity
  obtain ⟨m,r⟩ := wrong_sign ok
  rw [r]
  rw [err,mul_pow] at m
  have head : (d+y)^2 ≤ 2*(d^2+excess y x)+2*10^32*x^2 := by
    linarith only [sq_nonneg (d-y),show y^2-10^32*x^2 ≤ excess y x from le_max_right _ _]
  have tail : H^2*(2*10^32*x^2) ≤ u^2/2 := by
    rw [sig,mul_pow]
    unfold radius at small
    have h : H^2*(2*10^32) ≤ X^2/2 := by
      linarith only [pow_le_pow_left₀ hp small 2,sq_nonneg X]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  linarith only [tail,m,mul_le_mul_of_nonneg_left head (sq_nonneg H)]

def Local (A : Vec V →ₗ[ℝ] Vec (Fin n)) (x : Vec V) (S : Submodule ℝ (Vec V)) :=
  ∀ v : Vec V, v-x ∈ S → ‖v-x‖ ≤ radius*‖x‖ →
    ‖data (A v) (A x)-A x‖ ≤ 0.03*‖v-x‖

theorem transfer {x : Vec V} {S : Submodule ℝ (Vec V)} (A : Vec V →ₗ[ℝ] Vec (Fin n))
    (rip : RIP A S 0.1) {T : Finset S}
    (cover : ∀ u : S, ‖u‖ = 1 → ∃ y ∈ T, dist u y < 1/10000)
    (ok : ∀ y ∈ T, energy (A y) (A (‖x‖⁻¹ • x)) ≤ 0.00004) :
    Local A x S := by
  intro v hv near
  by_cases eq : v = x
  · simp [eq,consistent]
  have h := norm_sub_pos_iff.mpr eq
  have p : 0 < ‖x‖ := by unfold radius at near; linarith
  let H := ‖v-x‖
  let u : S := ⟨H⁻¹ • (v-x), S.smul_mem _ hv⟩
  have unit : ‖u‖ = 1 := by
    change ‖H⁻¹ • (v-x)‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
    exact inv_mul_cancel₀ h.ne'
  obtain ⟨y,hy,d⟩ := cover u unit
  rw [dist_eq_norm] at d
  have l := (rip _ (u-y).property).2
  have b : ‖A (u.val-y.val)‖^2 ≤ 0.000001 := by
    apply l.trans
    change (1+0.1)*‖u-y‖^2 ≤ _
    linarith only [pow_le_pow_left₀ (norm_nonneg _) d.le 2]
  let z := ‖x‖⁻¹ • x
  have r (i : Fin n) : A v i-A x i = H*(A (u.val-y.val) i + A y i) := by
    rw [map_sub,PiLp.sub_apply,sub_add_cancel]
    change _ = H*A (H⁻¹ • (v-x)) i
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ h.ne',map_sub,PiLp.sub_apply]
  have s (i : Fin n) : A x i = ‖x‖*A z i := by
    unfold z
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ p.ne']
  have a := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => charge (r i) (s i) h.le near)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at a
  have nb (q : Vec (Fin n)) : ‖q‖^2 = ∑ i, (q i)^2 := by
    simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  rw [← nb (A (u.val-y.val))] at a
  apply le_of_sq_le_sq _ (by positivity)
  rw [nb]
  apply a.trans
  have cost : ‖A (u.val-y.val)‖^2+energy (A y) (A z) ≤ 0.000041 := by
    linarith only [b,show energy (A y) (A z) ≤ 0.00004 from ok y hy]
  unfold energy at cost
  linarith only [mul_le_mul_of_nonneg_left cost (sq_nonneg ‖v-x‖),sq_nonneg ‖v-x‖]

def price (n k : ℕ) := risk n k 0.1 + (↑(40000^k : ℕ) : ℝ≥0∞)*tail n

theorem local_prob (hn : 0 < n) (x : Vec V) (S : Submodule ℝ (Vec V)) (sz : finrank ℝ S ≤ k) :
    iid V n {r | ¬Local (matrix r) x S} ≤ price n k := by
  by_cases e : x = 0
  · have good : ∀ r : Fin n → V → ℝ, Local (matrix r) x S := by
      intro r v _ near
      simp [e] at near
      simp [e,near,consistent]
    simp [good]
  have p := norm_pos_iff.mpr e
  have unit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul,Real.norm_eq_abs,p.ne']
  obtain ⟨T,num,units,cover⟩ := net S
  let test := fun (y : S) (r : Fin n → V → ℝ) => energy (matrix r y) (matrix r (‖x‖⁻¹ • x)) ≤ 0.00004
  have h : ∀ y ∈ T, iid V n {r | ¬test y r} ≤ tail n := by
    intro y hy
    simpa only [test,not_le] using soft_tail hn y.val _ (units y hy) unit
  have all := combine T test (fun _ => tail n) h
    (goal := fun r => ∀ y ∈ T, test y r) (fun _ a => a)
  rw [Finset.sum_const,nsmul_eq_mul] at all
  have count := num.trans (Nat.pow_le_pow_right (by decide : 0 < 40000) sz)
  have lim : (T.card : ℝ≥0∞) ≤ ↑(40000^k : ℕ) := by exact_mod_cast count
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add
    (ose hn (by norm_num : (0:ℝ)<0.1) (by norm_num) S sz)
    (all.trans (mul_le_mul_of_nonneg_right lim (by simp)))))
  apply measure_mono
  intro r bad
  by_contra no
  exact bad (transfer _ (not_not.mp (fun a => no (.inl a))) cover
    (not_not.mp (fun a => no (.inr a))))

/-- Uniform in the estimated signal, for one fixed true signal.
No fresh measurements or independence of the iterates are required. -/
def Stable (A : Vec V →ₗ[ℝ] Vec (Fin n)) (x : Vec V) (X : Set (Vec V)) :=
  ∀ v ∈ X, ‖v-x‖ ≤ radius*‖x‖ → ‖data (A v) (A x)-A x‖ ≤ 0.03*‖v-x‖

theorem stable_prob (hn : 0 < n) (P : Finset I) (S : I → Submodule ℝ (Vec V))
    (dim : ∀ i ∈ P, finrank ℝ (S i) ≤ k)
    {X : Set (Vec V)} (cover : ∀ v ∈ X, ∃ i ∈ P, v ∈ S i)
    {x : Vec V} (hx : x ∈ X) :
    iid V n {r | ¬Stable (matrix r) x X} ≤ P.card * price n (2*k) := by
  obtain ⟨j,hj,xj⟩ := cover x hx
  let U := fun i => S i ⊔ S j
  have sz (i : I) (hi : i ∈ P) : finrank ℝ (U i) ≤ 2*k := by
    unfold U
    have := Submodule.finrank_sup_add_finrank_inf_eq (S i) (S j)
    have := dim i hi
    have := dim j hj
    omega
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply combine P (fun i r => Local (matrix r) x (U i)) _
    (fun i hi => local_prob hn x _ (sz i hi))
  intro r all v hv near
  obtain ⟨i,hi,vi⟩ := cover v hv
  exact all i hi v (Submodule.sub_mem_sup vi xj) near
end
end Papers.Phase
