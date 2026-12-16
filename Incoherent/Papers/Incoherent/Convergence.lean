import Papers.Incoherent.Dynamics

open Filter
noncomputable section
namespace Papers.Incoherent

def denom (δ ε τ : ℝ) := base δ ε - (1+τ)*newCost δ ε
def rate (δ ε τ : ℝ) := (1+τ)*oldCost δ ε / denom δ ε τ
def charge (δ ε τ γ noise : ℝ) :=
  (base δ ε * (noise + 2*(1+δ)*γ) +
    (oldCost δ ε + newCost δ ε)*(1+1/τ)*noise) / denom δ ε τ

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S T : Set E} {δ ε γ τ : ℝ} {A : E →ₗ[ℝ] F} {G : F → E} {P Q : E → E}
    {u v : E}

section
variable (H : Setup S T A G P Q δ ε γ) (ht : 0 < τ)
    (slack : (1+τ)*(oldCost δ ε + newCost δ ε) < base δ ε)
    (hu : u ∈ S) (hv : v ∈ T)
include H ht slack

theorem Setup.rate_bounds :
    0 < denom δ ε τ ∧ 0 ≤ rate δ ε τ ∧ rate δ ε τ < 1 := by
  have hd := H.dn
  have he := H.en
  have ho : 0 ≤ (1+τ)*oldCost δ ε := by unfold oldCost; positivity
  have d : 0 < denom δ ε τ := by unfold denom; linarith
  exact ⟨d,div_nonneg ho d.le,(div_lt_one d).mpr (by unfold denom; linarith)⟩

include hu hv
/-- Replacement for (9) using the full squared residual. The comparison
with the true measurement must include the noise at both steps. -/
theorem Setup.recurrence (e : F) (n : ℕ)
    (start : n = 0 → (0:E) ∈ S ∧ (0:E) ∈ T) :
    let z := A (u+v)+e
    let R := fun i => residual A z (run A G P Q z i)
    R (n+1) ≤ rate δ ε τ * R n + charge δ ε τ γ (‖e‖^2) := by
  have hd := H.dn
  have he := H.en
  have ho : 0 ≤ oldCost δ ε := by unfold oldCost; positivity
  have hn : 0 ≤ newCost δ ε := by unfold newCost; positivity
  have a := H.step hu hv e n start
  have b := H.compare hu hv e ht n start
  have c := H.compare hu hv e ht (n+1) (by simp)
  dsimp only at a b c ⊢
  unfold rate charge
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ (H.rate_bounds ht slack).1]
  unfold denom
  linarith only [mul_le_mul_of_nonneg_left a H.bounds.2.2.le,
    mul_le_mul_of_nonneg_left b ho,mul_le_mul_of_nonneg_left c hn]

/-- Theorems 2 and 3 with corrected constants. Exact projections set γ = 0. -/
theorem Setup.from_iterate (e : F) (m n : ℕ)
    (start : m = 0 → (0:E) ∈ S ∧ (0:E) ∈ T) :
    let z := A (u+v)+e
    residual A z (run A G P Q z (m+n)) ≤ rate δ ε τ ^ n * residual A z (run A G P Q z m) +
      charge δ ε τ γ (‖e‖^2) / (1-rate δ ε τ) := by
  let z := A (u+v)+e
  let R := fun i => residual A z (run A G P Q z (m+i))
  let q := rate δ ε τ
  let c := charge δ ε τ γ (‖e‖^2)
  obtain ⟨hd,hq,hq'⟩ := H.rate_bounds ht slack
  have dp : 0 < 1-q := sub_pos.mpr hq'
  have hc : 0 ≤ c := by
    have h := H.bounds.2.2
    have h₁ := H.dn
    have h₂ := H.en
    have h₃ := H.gn
    unfold c charge
    have o : 0 ≤ oldCost δ ε := by unfold oldCost; positivity
    have p : 0 ≤ newCost δ ε := by unfold newCost; positivity
    positivity
  have b := iterate_bound R q (c/(1-q)) hq (fun i => by
    rw [mul_div_cancel₀ _ dp.ne']
    exact H.recurrence ht slack hu hv e (m+i) (fun h => start (by omega))) n
  exact b.trans (add_le_add le_rfl (mul_le_of_le_one_left
    (div_nonneg hc dp.le) (sub_le_self _ (pow_nonneg hq n))))

theorem Setup.geometric (hs : (0:E) ∈ S) (hb : (0:E) ∈ T) (e : F) (n : ℕ) :
    let z := A (u+v)+e
    residual A z (run A G P Q z n) ≤ rate δ ε τ ^ n * ‖z‖^2 +
      charge δ ε τ γ (‖e‖^2) / (1-rate δ ε τ) := by
  have h := H.from_iterate ht slack hu hv e 0 n (fun _ => ⟨hs,hb⟩)
  dsimp only at h
  rw [zero_add,show residual A (A (u+v)+e) (run A G P Q (A (u+v)+e) 0) =
    ‖A (u+v)+e‖^2 by simp [residual,run]] at h
  exact h

theorem Setup.stopping (hs : (0:E) ∈ S) (hb : (0:E) ∈ T) (e : F) {ν : ℝ} (hν : 0 < ν) (n : ℕ)
    (time : Real.log (‖A (u+v)+e‖^2/ν) ≤ (n:ℝ)*Real.log (1/rate δ ε τ))
    (positive : 0 < rate δ ε τ) :
    let z := A (u+v)+e
    residual A z (run A G P Q z n) ≤ ν + charge δ ε τ γ (‖e‖^2) / (1-rate δ ε τ) := by
  apply (H.geometric ht slack hu hv hs hb e n).trans
  refine add_le_add ?_ le_rfl
  by_cases hz : ‖A (u+v)+e‖^2 = 0
  · rw [hz,mul_zero]; exact hν.le
  have hz' := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  rw [← Real.log_le_log_iff (by positivity) hν,Real.log_mul (by positivity) hz,Real.log_pow]
  rw [Real.log_div hz hν.ne',one_div,Real.log_inv] at time
  linarith
end

theorem Setup.recovery (H : Setup S T A G P Q δ ε 0) (hu : u ∈ S) (hv : v ∈ T) :
    Tendsto (fun n => err u v (run A G P Q (A (u+v)) n)) atTop (nhds 0) := by
  obtain ⟨τ,ht,slack⟩ := spin_rate H.dn H.en H.cond
  obtain ⟨_,hq,hq'⟩ := H.rate_bounds ht slack
  have b := H.bounds.2.2
  rw [← tendsto_add_atTop_iff_nat 1]
  have t := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const
    (residual A (A (u+v)) (run A G P Q (A (u+v)) 1))).const_mul (1+τ)).div_const (base δ ε)
  rw [zero_mul,mul_zero,zero_div] at t
  refine squeeze_zero (fun n => add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun n => ?_) t
  have h := H.from_iterate ht slack hu hv 0 1 n (by simp)
  rw [add_comm 1 n] at h
  have p := H.compare hu hv 0 ht (n+1) (by simp)
  simp only [charge, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero,
    zero_div] at h p
  rw [le_div_iff₀ b,mul_comm]
  exact p.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- The precision conclusion of Theorem 1 for SPIN under (8). -/
theorem Setup.precision (H : Setup S T A G P Q δ ε 0) (hu : u ∈ S) (hv : v ∈ T)
    {ν : ℝ} (hν : 0 < ν) :
    let y := run A G P Q (A (u+v))
    ∃ N : ℕ, 0 < N ∧ ∀ n > N, max ‖(y n).1-u‖ ‖(y n).2-v‖ ≤ 1.5*ν := by
  let y := run A G P Q (A (u+v))
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((H.recovery hu hv).eventually
    (gt_mem_nhds (show (0:ℝ) < (1.5*ν)^2 by positivity)))
  refine ⟨m+1,by omega,fun n hn => ?_⟩
  have h : ‖(y n).1-u‖^2 + ‖(y n).2-v‖^2 < (1.5*ν)^2 := hm n (by omega)
  apply max_le
  · exact le_of_sq_le_sq (by linarith only [h,sq_nonneg ‖(y n).2-v‖]) (by positivity)
  · exact le_of_sq_le_sq (by linarith only [h,sq_nonneg ‖(y n).1-u‖]) (by positivity)

end Papers.Incoherent
