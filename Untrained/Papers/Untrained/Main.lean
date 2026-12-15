import Papers.Untrained.Closed
import Papers.Untrained.Counterexample
import Papers.Untrained.Decoder
import Papers.Core
import Papers.GAN.Recovery

open scoped InnerProductSpace
namespace Papers.Untrained
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Theorem 1 conditional on the restricted eigenvalue event. -/
theorem recovery (A : E →ₗ[ℝ] F) (x w : ℕ → E) (u : E) {γ β : ℝ}
    (hg : 0 < γ) (hgb : γ ≤ β) (cond : β < 2*γ)
    (step : ∀ i v, ⟪v,β • (x i-w i)⟫_ℝ = ⟪A v,A (x i-u)⟫_ℝ)
    (proj : ∀ i, ‖x (i+1)-w i‖ ≤ ‖u-w i‖)
    (lower : ∀ i, γ*‖x i-u‖^2 ≤ ‖A (x i-u)‖^2)
    (upper : ∀ i, ‖A (x (i+1)-x i)‖^2 ≤ β*‖x (i+1)-x i‖^2) (n : ℕ) :
    β/γ-1 < 1 ∧ γ*‖x n-u‖^2 ≤ (β/γ-1)^n * ‖A (x 0-u)‖^2 := by
  have hq : 0 ≤ β/γ-1 := sub_nonneg.mpr ((one_le_div hg).mpr hgb)
  constructor
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hg]
    linarith
  · apply (lower n).trans
    induction n with
    | zero => simp
    | succ i ih =>
      have h := GAN.residual A hg (hg.le.trans hgb) (step i) (proj i)
        (τ := 0) (by simpa using lower i) (upper i)
      rw [pow_succ (β/γ-1)]
      linarith only [h,mul_le_mul_of_nonneg_left ih hq]

end Papers.Untrained

open MeasureTheory Module Papers.Graph Papers.Graph.Normal Papers.Embedding Papers.Phase
open scoped ENNReal
namespace Papers.Untrained
variable {D E J V : Type} [Fintype D] [Fintype J] [Fintype V]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  (Z : E →ₗ[ℝ] (D → ℝ)) (U : (D → ℝ) →ₗ[ℝ] Vec V)

omit [FiniteDimensional ℝ E] [Fintype D] in
theorem zero_prior : (0:Vec V) ∈ prior (J := J) Z U :=
  ⟨0,0,by simp [decoder]⟩

/-- Simultaneous REC and a measurement-space phase error estimate. -/
theorem decoder_good (hn : 0 < n) {x : Vec V} (hx : x ∈ prior (J := J) Z U) :
    iid V n {r | ¬GoodAt (matrix r) x (prior (J := J) Z U)} ≤
      cost n (finrank ℝ E * Fintype.card J) ((Fintype.card D+1)^(finrank ℝ E * Fintype.card J)) := by
  classical
  let P := (Finset.univ : Finset (J → Regions.patterns Z))
  have size : P.card ≤ (Fintype.card D+1)^(finrank ℝ E * Fintype.card J) := by
    simp only [P,Finset.card_univ,Fintype.card_fun,Fintype.card_coe,pow_mul]
    exact Nat.pow_le_pow_left (Regions.count Z) _
  have dim (p : J → Regions.patterns Z) (_ : p ∈ P) :
      finrank ℝ (LinearMap.range (branch Z U p)) ≤ finrank ℝ E * Fintype.card J := by
    apply (branch Z U p).finrank_range_le.trans
    rw [finrank_pi_fintype]
    simp [mul_comm]
  apply le_trans (good_prob hn P (fun p => LinearMap.range (branch Z U p)) dim ?_ hx) (cost_mono size)
  intro v hv
  obtain ⟨p,hp⟩ := cover Z U v hv (J := J)
  exact ⟨p,Finset.mem_univ _,hp⟩

/-- One Gaussian draw works for the entire decoder range. No assumption
on closedness or on the existence of iterates is required. -/
theorem net_linear (hn : 0 < n) {a : ℝ} (ha : 0 < a) (hb : a < 1/3) :
    iid V n {r | ¬∀ x ∈ prior (J := J) Z U, ∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
        Real.log (‖matrix r x‖^2/((1-a)*ε^2)) ≤ t*(1-((1+a)/(1-a)-1)) →
        ‖GAN.run (closed_prior (J := J) Z U) (zero_prior Z U) (matrix r) (matrix r x) (1+a) t-x‖ ≤ ε} ≤
      (↑((Fintype.card D+1)^(finrank ℝ E * Fintype.card J) : ℕ) : ℝ≥0∞)^2 *
        risk n (2*(finrank ℝ E * Fintype.card J)) a := by
  apply le_trans _ (decoder_rec (J := J) Z U hn ha (by linarith))
  apply measure_mono
  intro r bad ok
  exact bad fun x hx _ he _ b => log_steps (closed_prior Z U) (zero_prior Z U)
    (matrix r) ha hb he ok hx b

/-- Theorem 2. Every nearby initialization and every requested accuracy
use the same realized matrix. The step length is 1/1.01. -/
theorem net_phase (hn : 0 < n) {x : Vec V} (hx : x ∈ prior (J := J) Z U) :
    iid V n {r | ¬∀ v ∈ prior (J := J) Z U, ‖v-x‖ ≤ radius*‖x‖ →
        ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, Real.log (‖v-x‖/ε) ≤ t*0.8 →
         ‖(projected (closed_prior (J := J) Z U) (zero_prior Z U) (matrix r) (magnitude (matrix r x)))^[t] v-x‖ ≤ ε} ≤
      cost n (finrank ℝ E * Fintype.card J) ((Fintype.card D+1)^(finrank ℝ E * Fintype.card J)) := by
  apply le_trans _ (decoder_good Z U hn hx)
  apply measure_mono
  intro r bad ok
  apply bad
  intro v hv near ε he t budget
  exact accuracy (by norm_num) (by norm_num) (projected_step (closed_prior Z U) (zero_prior Z U) hx ok)
    hv near he (by linarith)
end Papers.Untrained
