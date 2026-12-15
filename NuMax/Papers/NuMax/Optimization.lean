import Papers.NuMax.Trace

/-! Attainment and rank control for the trace program, including degenerate data. -/
noncomputable section
open scoped InnerProductSpace
open Module
namespace Papers.NuMax
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Feasible (S : Finset E) (δ : ℝ) (P : E →L[ℝ] E) : Prop :=
  PSD P ∧ ∀ v ∈ S, |⟪v, P v⟫_ℝ - 1| ≤ δ

def Optimum (S : Finset E) (δ : ℝ) (P : E →L[ℝ] E) : Prop :=
  Feasible S δ P ∧ ∀ A, Feasible S δ A → cost P ≤ cost A

theorem feasible_closed (S : Finset E) (δ : ℝ) :
    IsClosed {P : E →L[ℝ] E | Feasible S δ P} := by
  simp only [Feasible, Set.setOf_and, Set.setOf_forall]
  refine psd_closed.inter (isClosed_iInter fun v => isClosed_iInter fun _ => ?_)
  exact isClosed_le ((continuous_const.inner
    (continuous_id.clm_apply continuous_const)).sub continuous_const).abs continuous_const

theorem identity_feasible {S : Finset E} (hS : ∀ v ∈ S, ‖v‖ = 1) {δ : ℝ} (hd : 0 ≤ δ) :
    Feasible S δ 1 := by
  refine ⟨⟨fun _ _ => rfl, fun x => real_inner_self_nonneg⟩, fun v hv => ?_⟩
  simpa [real_inner_self_eq_norm_sq, hS _ hv] using hd

variable [FiniteDimensional ℝ E]

theorem optimum_exists {S : Finset E} (hS : ∀ v ∈ S, ‖v‖ = 1) {δ : ℝ} (hd : 0 ≤ δ) :
    ∃ P, Optimum S δ P := by
  obtain ⟨a, ha, hbound⟩ := cost_coercive E
  let I := (1 : E →L[ℝ] E)
  let B := Metric.closedBall (0 : E →L[ℝ] E) (cost I / a)
  have mem : ∀ P, Feasible S δ P → cost P ≤ cost I → P ∈ B := by
    intro P hp hc
    unfold B
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ ha, mul_comm]
    exact (hbound P hp.1).trans hc
  have hi := identity_feasible hS hd
  have hc : IsCompact (B ∩ {P | Feasible S δ P}) :=
    (isCompact_closedBall _ _).inter_right (feasible_closed S δ)
  have hI : I ∈ B ∩ {P | Feasible S δ P} := ⟨mem I hi le_rfl, hi⟩
  obtain ⟨Q, hq, hm⟩ := hc.exists_isMinOn ⟨I, hI⟩ cost_continuous.continuousOn
  refine ⟨Q, hq.2, fun P hp => ?_⟩
  rcases le_total (cost P) (cost I) with h | h
  · exact hm ⟨mem _ hp h, hp⟩
  · exact (hm hI).trans h

def proj (K : Submodule ℝ E) : E →L[ℝ] E := K.subtypeL.comp K.orthogonalProjection

theorem proj_mem (K : Submodule ℝ E) (x : E) : proj K x ∈ K :=
  (K.orthogonalProjection x).property

theorem proj_fixed (K : Submodule ℝ E) {x : E} (hx : x ∈ K) : proj K x = x :=
  Submodule.orthogonalProjection_eq_self_iff.mpr hx

theorem proj_symm (K : Submodule ℝ E) : SymmOp (proj K) := by
  have h : ∀ x y, ⟪x, proj K y⟫_ℝ = ⟪proj K x, proj K y⟫_ℝ := by
    intro x y
    exact sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans
      (Submodule.orthogonalProjection_inner_eq_zero x _ (proj_mem K y)))
  intro x y
  rw [h x y, real_inner_comm y (proj K x), h y x, real_inner_comm]

omit [FiniteDimensional ℝ E] in
theorem SymmOp.complement {Q : E →L[ℝ] E} (hq : SymmOp Q) : SymmOp (1-Q) := by
  intro x y
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    inner_sub_left, inner_sub_right, hq x y]

omit [FiniteDimensional ℝ E] in
theorem PSD.compress {P Q : E →L[ℝ] E} (hp : PSD P) (hq : SymmOp Q) :
    PSD (Q * P * Q) := by
  constructor
  · intro x y
    change ⟪x, Q (P (Q y))⟫_ℝ = ⟪Q (P (Q x)), y⟫_ℝ
    rw [hq, hp.1, hq]
  · intro x
    change 0 ≤ ⟪x, Q (P (Q x))⟫_ℝ
    rw [hq]
    exact hp.2 _

omit [FiniteDimensional ℝ E] in
theorem cost_compress (P Q : E →L[ℝ] E) (hid : Q * Q = Q) :
    cost (Q * P * Q) = cost (Q * P) := by
  have h : Q.toLinearMap * Q.toLinearMap = Q.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hid
  change LinearMap.trace ℝ E (Q.toLinearMap * P.toLinearMap * Q.toLinearMap) =
    LinearMap.trace ℝ E (Q.toLinearMap * P.toLinearMap)
  rw [LinearMap.trace_mul_cycle, h]

omit [FiniteDimensional ℝ E] in
theorem cost_split (P Q : E →L[ℝ] E) (hid : Q * Q = Q) :
    cost ((1-Q) * P * (1-Q)) = cost P - cost (Q * P * Q) := by
  have hr : (1-Q) * (1-Q) = 1-Q := by rw [sub_mul, one_mul, mul_sub, mul_one, hid, sub_self, sub_zero]
  rw [cost_compress _ Q hid, cost_compress _ _ hr, sub_mul, one_mul]
  exact map_sub (LinearMap.trace ℝ E) P.toLinearMap (Q * P).toLinearMap

/-- Compressing an optimizer to a subspace containing all measured directions
preserves feasibility. Equality of traces then forces P to kill its complement. -/
theorem Optimum.factor {S : Finset E} {δ : ℝ} {P : E →L[ℝ] E} (hp : Optimum S δ P)
    (K : Submodule ℝ E) (hs : ∀ v ∈ S, v ∈ K) (x : E) : P (proj K x) = P x := by
  let Q := proj K
  have hid : Q * Q = Q := ContinuousLinearMap.ext fun y => proj_fixed K (proj_mem K y)
  have hq : SymmOp Q := proj_symm K
  have hf : Feasible S δ (Q * P * Q) := by
    refine ⟨hp.1.1.compress hq, fun v hv => ?_⟩
    change |⟪v, Q (P (Q v))⟫_ℝ - 1| ≤ δ
    rw [hq, show Q v = v from proj_fixed K (hs _ hv)]
    exact hp.1.2 _ hv
  have hr := hp.1.1.compress hq.complement
  have hz := hr.zero_of_cost (le_antisymm
    ((cost_split P Q hid).le.trans (sub_nonpos.mpr (hp.2 _ hf))) hr.nonneg)
  have h : ⟪(1-Q) x, P ((1-Q) x)⟫_ℝ = 0 := by
    rw [← hq.complement]
    change ⟪x, ((1-Q) * P * (1-Q)) x⟫_ℝ = 0
    rw [hz]; simp
  have hv := hp.1.1.null h
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, sub_eq_zero] at hv
  exact hv.symm

theorem Optimum.rank_le {S : Finset E} {δ : ℝ} {P : E →L[ℝ] E} (hp : Optimum S δ P)
    (K : Submodule ℝ E) (hs : ∀ v ∈ S, v ∈ K) :
    finrank ℝ (LinearMap.range P.toLinearMap) ≤ finrank ℝ K := by
  apply le_trans _ (Submodule.finrank_map_le P.toLinearMap K)
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨proj K x, proj_mem K x, hp.factor K hs x⟩
end Papers.NuMax
