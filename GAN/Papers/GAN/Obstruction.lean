import Papers.GAN.Recovery
import Papers.GAN.Curve

/-! An obstruction to exact recovery under the positive slack allowed in Theorem 2.2.
The generator and target are deterministic and independent of the random matrix. -/
open MeasureTheory Filter Papers.Graph Papers.Graph.Normal
open scoped InnerProductSpace ENNReal Topology
namespace Papers.GAN.Curve
noncomputable section

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem slack (A : Ambient →ₗ[ℝ] F) {r γ : ℝ} (hr : 0 < r) (hg : 0 ≤ γ)
    (x : Ambient) (hx : x ∈ Set.range (generator r)) (y : Ambient)
    (hy : y ∈ Set.range (generator r)) :
    γ*‖x-y‖^2 - 4*γ*r^2 ≤ ‖A (x-y)‖^2 := by
  have h : ‖x-y‖ ≤ r+r := (norm_sub_le _ _).trans (add_le_add (bounded hr hx) (bounded hr hy))
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hg,
    sq_nonneg ‖A (x-y)‖]

variable [FiniteDimensional ℝ F]

theorem step_bound (A : Ambient →ₗ[ℝ] F) {r ρ β : ℝ} (hr : 0 < r) (hp : 0 < ρ)
    (hb : 32*ρ^2 ≤ β) (op : ∀ v, ‖A v‖ ≤ ρ*‖v‖) :
    let w := gradient A (A (target r)) β 0
    ‖w‖ ≤ r/32 ∧ 0 ≤ ⟪e,w⟫_ℝ := by
  let w := gradient A (A (target r)) β 0
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hs (v : Ambient) : β * ⟪v,w⟫_ℝ = ⟪A v,A (target r)⟫_ℝ := by
    have hx := gradient_spec A (A (target r)) hβ 0 v
    rw [zero_sub,map_zero,zero_sub,real_inner_smul_right,inner_neg_right,
      inner_neg_right,mul_neg,neg_inj] at hx
    exact hx
  have hn : ‖target r‖ = r := by
    rw [target,norm_smul,unit_e,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  have hm := (real_inner_le_norm (A w) (A (target r))).trans
    (mul_le_mul (op w) (op _) (norm_nonneg _) (by positivity))
  rw [← hs, real_inner_self_eq_norm_sq, hn] at hm
  change ‖w‖ ≤ r/32 ∧ 0 ≤ ⟪e,w⟫_ℝ
  constructor
  · by_contra! h
    have hnw : 0 < ‖w‖ := lt_trans (by positivity) h
    linarith only [hm, mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖),
      mul_lt_mul_of_pos_right h (show 0 < ρ^2 * ‖w‖ by positivity)]
  · apply nonneg_of_mul_nonneg_right _ hβ
    rw [hs, target, map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity

theorem stuck (A : Ambient →ₗ[ℝ] F) {r ρ β : ℝ} (hr : 0 < r) (hp : 0 < ρ)
    (hb : 32*ρ^2 ≤ β) (op : ∀ v, ‖A v‖ ≤ ρ*‖v‖) (n : ℕ) :
    run (closed r) (init r) A (A (target r)) β n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z := run (closed r) (init r) A (A (target r)) β n
    have best : ‖run (closed r) (init r) A (A (target r)) β (n+1) -
        gradient A (A (target r)) β z‖ ≤ ‖0 - gradient A (A (target r)) β z‖ :=
      (nearest (closed r) (init r) _).choose_spec.2 0 (init r)
    rw [show z = 0 from ih] at best
    have h := step_bound A hr hp hb op
    exact trapped hr h.1 h.2 (feasible (closed r) (init r) A (A (target r)) _) best

theorem fails (A : Ambient →ₗ[ℝ] F) {r ρ β : ℝ} (hr : 0 < r) (hp : 0 < ρ)
    (hb : 32*ρ^2 ≤ β) (op : ∀ v, ‖A v‖ ≤ ρ*‖v‖) :
    ¬Tendsto (run (closed r) (init r) A (A (target r)) β) atTop (𝓝 (target r)) := by
  intro h
  rw [funext (stuck A hr hp hb op)] at h
  have ht : target r = 0 := tendsto_nhds_unique h tendsto_const_nhds
  have hn := congrArg norm ht
  rw [target,norm_smul,unit_e,mul_one,Real.norm_eq_abs,abs_of_pos hr,norm_zero] at hn
  exact hr.ne' hn

/-- Continuity in the random entries for each fixed test vector. -/
theorem entries_continuous {V : Type} [Fintype V] (m : ℕ) (v : Vec V) :
    Continuous (fun a : Fin m → V → ℝ => matrix a v) := by
  let L : (Fin m → V → ℝ) →ₗ[ℝ] Vec (Fin m) :=
    { toFun := fun a => matrix a v
      map_add' := by
        intro a b; ext i
        change dot v (a i + b i) / _ = dot v (a i) / _ + dot v (b i) / _
        simp [dot,mul_add,Finset.sum_add_distrib,add_div]
      map_smul' := by
        intro t a; ext i
        change dot v (t • a i) / _ = t * (dot v (a i) / _)
        simp [dot, mul_div_assoc, Finset.mul_sum,mul_left_comm]
        rw [← Finset.mul_sum,mul_div_assoc] }
  exact L.continuous_of_finiteDimensional

/-- A fixed finite quantile suffices. This avoids assuming any tail bound. -/
theorem norm_event (V : Type) [Fintype V] (m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      iid V m {a | ¬∀ v, ‖matrix a v‖ ≤ ρ*‖v‖} ≤ ENNReal.ofReal (1/10) := by
  let B (n : ℕ) := {a : Fin m → V → ℝ | ∀ v, ‖matrix a v‖ ≤ ((n:ℝ)+1)*‖v‖}
  have hm : Monotone B := by
    intro i j h a ha v
    exact (ha v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right h 1)
      (norm_nonneg _))
  have hu : (⋃ n, B n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    let A := (matrix a).toContinuousLinearMap
    obtain ⟨n,hn⟩ := exists_nat_gt ‖A‖
    exact Set.mem_iUnion.mpr ⟨n, fun v => (A.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))⟩
  have hi := hm.measure_iUnion (μ := iid V m)
  rw [hu, measure_univ] at hi
  have h : ENNReal.ofReal (9/10) < ⨆ n, iid V m (B n) := by
    rw [← hi, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)]
    norm_num
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  have hc : IsClosed (B n) := by
    unfold B
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le (entries_continuous m v).norm continuous_const
  refine ⟨(n:ℝ)+1, by positivity, ?_⟩
  change iid V m (B n)ᶜ ≤ _
  rw [prob_compl_eq_one_sub hc.measurableSet]
  apply le_trans (tsub_le_tsub_left hn.le _)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0:ℝ) ≤ 9/10)]
  norm_num

/-- Even at fixed latent dimension one, m = 2 and ambient dimension three,
the probability of convergence is at most 1/10 under the printed assumptions.
The scaling r can be arbitrarily small and the operator threshold is independent of r. -/
theorem gaussian_obstruction :
    ∃ ρ γ : ℝ, 0 < ρ ∧ 0 < γ ∧ ρ^2 ≤ γ ∧
    iid (Fin 3) 2 {a | ¬∀ v, ‖matrix a v‖ ≤ ρ*‖v‖} ≤ ENNReal.ofReal (1/10) ∧
    ∀ r : ℝ, 0 < r → Differentiable ℝ (generator r) ∧ target r ∈ Set.range (generator r) ∧
    (∀ a : Fin 2 → Fin 3 → ℝ, ∀ x ∈ Set.range (generator r), ∀ y ∈ Set.range (generator r),
      γ*‖x-y‖^2 - 4*γ*r^2 ≤ ‖matrix a (x-y)‖^2) ∧
    ∀ β : ℝ, γ ≤ β → iid (Fin 3) 2 {a |
      Tendsto (run (closed r) (init r) (matrix a) (matrix a (target r)) β)
        atTop (𝓝 (target r))} ≤ ENNReal.ofReal (1/10) := by
  obtain ⟨ρ,hp,he⟩ := norm_event (Fin 3) 2
  refine ⟨ρ,32*ρ^2,hp,by positivity,by nlinarith [sq_nonneg ρ],he,fun r hr =>
    ⟨smooth r,hit r,fun a => slack (matrix a) hr (by positivity),fun β hb => ?_⟩⟩
  exact (measure_mono (fun a h op => fails (matrix a) hr hp hb op h)).trans he
end
end Papers.GAN.Curve
