import Papers.Kaczmarz.Powers
import Papers.Consensus.Descent

/-! Disagreement from the network recursion. No independence across times or agents
is needed for this part of the analysis. -/
open Finset Filter
open scoped InnerProductSpace Topology
namespace Papers.Consensus
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Mixing (P : E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ
  pos : ∀ x, 0 ≤ ⟪x,P x⟫_ℝ
  upper : ∀ x, 0 ≤ ⟪x,x-P x⟫_ℝ

variable {P : E →ₗ[ℝ] E}

theorem Mixing.energy (h : Mixing P) (x : E) :
    ‖P x‖^2 + ‖x-P x‖^2 ≤ ‖x‖^2 := by
  have hx := h.pos (x-P x)
  rw [map_sub,inner_sub_left,inner_sub_right,← h.symm x (P x),real_inner_self_eq_norm_sq] at hx
  rw [norm_sub_sq_real]
  linarith only [hx,h.upper (P x)]

theorem Mixing.residual (h : Mixing P) (x : E) : ‖x-P x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (h.energy x)) (norm_nonneg _)

/-- On the range of I-P the strict norm bound follows from the matrix hypotheses. -/
theorem Mixing.gap [FiniteDimensional ℝ E] (h : Mixing P) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖P (x-P x)‖ ≤ q * ‖x-P x‖ := by
  have hr : ∀ v ∈ LinearMap.range (1-P), ‖v‖ ≤ ‖P v‖ → v = 0 := by
    rintro v ⟨x,hx⟩ hv
    have he := h.energy v
    have hz : v-P v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg ‖v-P v‖,pow_le_pow_left₀ (norm_nonneg _) hv 2]))
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change x-P x = v at hx
    conv_lhs => lhs; rw [← hx]
    rw [inner_sub_left,h.symm,← sub_eq_zero.mp hz,sub_self]
  obtain ⟨q,hq,hl,hb⟩ := Kaczmarz.Hilbert.uniform_bound P _ hr
  exact ⟨q,hq,hl,fun x => hb _ ⟨x,rfl⟩⟩

variable {Ω : Type} [Fintype Ω]

def disagreement (P : E →ₗ[ℝ] E) (p : Ω → ℝ) (x : ℕ → Ω → E) (n : ℕ) : ℝ :=
  ∑ a, p a * ‖x n a-P (x n a)‖

theorem disagreement_nonneg (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (x : ℕ → Ω → E) (n : ℕ) :
    0 ≤ disagreement P p x n := sum_nonneg fun a _ => mul_nonneg (hp a) (norm_nonneg _)

theorem Mixing.recurrence (h : Mixing P) (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (x g : ℕ → Ω → E) (α : ℕ → ℝ) (ha : ∀ n, 0 ≤ α n)
    (step : ∀ n a, x (n+1) a = P (x n a) - α n • g n a)
    {L q : ℝ} (grad : ∀ n, ∑ a, p a * ‖g n a‖ ≤ L)
    (gap : ∀ v, ‖P (v-P v)‖ ≤ q * ‖v-P v‖) (n : ℕ) :
    disagreement P p x (n+1) ≤ q * disagreement P p x n + α n*L := by
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (grad n) (ha n)))
  rw [disagreement, disagreement, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have he : x (n+1) a - P (x (n+1) a) =
      P (x n a-P (x n a)) - α n • (g n a-P (g n a)) := by
    rw [step, map_sub, map_smul, map_sub, smul_sub]
    abel
  rw [he]
  have hm := (norm_sub_le (P (x n a-P (x n a))) (α n • (g n a-P (g n a))))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha n)] at hm
  have hb := hm.trans (add_le_add (gap _) (mul_le_mul_of_nonneg_left (h.residual _) (ha n)))
  linarith only [mul_le_mul_of_nonneg_left hb (hp a)]

/-- Lemma 5, equation (35), without the unsupported supremum bound.
Each quotient in (34) is finite for strictly positive steps. -/
theorem lemma5 [FiniteDimensional ℝ E] (h : Mixing P) (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (x g : ℕ → Ω → E) (α : ℕ → ℝ) (ha : ∀ n, 0 < α n)
    (step : ∀ n a, x (n+1) a = P (x n a) - α n • g n a)
    {L : ℝ} (grad : ∀ n, ∑ a, p a * ‖g n a‖ ≤ L) (lim : Tendsto α atTop (𝓝 0)) :
    (∀ n, ∃ b : ℝ, 0 ≤ b ∧ disagreement P p x n = α n*b) ∧
    Tendsto (disagreement P p x) atTop (𝓝 0) := by
  obtain ⟨q,hq,hl,hgap⟩ := h.gap
  have hd : ∀ n, 0 ≤ disagreement P p x n := disagreement_nonneg p hp x
  refine ⟨fun n => ⟨_,div_nonneg (hd n) (ha n).le,(mul_div_cancel₀ _ (ha n).ne').symm⟩,?_⟩
  exact prop2 _ (fun n => α n*L) hq hl (by simpa using lim.mul_const L) hd
    (h.recurrence p hp x g α (fun n => (ha n).le) step grad hgap)

/-- Square-summable input to a contracting recurrence gives square-summable output. -/
theorem square_sum (D b : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hd : ∀ n, 0 ≤ D n) (step : ∀ n, D (n+1) ≤ q*D n + b n)
    (hs : Summable (fun n => b n ^ 2)) : Summable (fun n => D n ^ 2) := by
  have hb := sub_pos.mpr hl
  have one (n : ℕ) : (1-q)*D (n+1)^2 ≤ q*(1-q)*D n^2 + b n^2 := by
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd _) (step n) 2) hb.le
    linarith only [he, mul_nonneg hq (sq_nonneg ((1-q)*D n-b n))]
  have bound (n : ℕ) :
      (1-q)^2*(∑ i ∈ range n, D i^2) + (1-q)*D n^2 ≤
        (1-q)*D 0^2 + ∑ i ∈ range n, b i^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih,one n]
  apply summable_of_sum_range_le (c:=((1-q)*D 0^2 + ∑' i, b i^2)/(1-q)^2)
    (fun n => sq_nonneg _)
  intro n
  rw [le_div_iff₀ (pow_pos hb 2),mul_comm]
  exact (le_add_of_nonneg_right (mul_nonneg hb.le (sq_nonneg _))).trans
    ((bound n).trans (add_le_add le_rfl (hs.sum_le_tsum _ (fun _ _ => sq_nonneg _))))

theorem lemma6 [FiniteDimensional ℝ E] (h : Mixing P) (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (x g : ℕ → Ω → E) (α : ℕ → ℝ) (ha : ∀ n, 0 ≤ α n)
    (step : ∀ n a, x (n+1) a = P (x n a) - α n • g n a)
    {L : ℝ} (grad : ∀ n, ∑ a, p a * ‖g n a‖ ≤ L)
    (hs : Summable (fun n => α n^2)) :
    Summable (fun n => α n * disagreement P p x n) := by
  obtain ⟨q,hq,hl,hgap⟩ := h.gap
  have hd : ∀ n, 0 ≤ disagreement P p x n := disagreement_nonneg p hp x
  have hs' : Summable (fun n => (α n*L)^2) := by
    simp_rw [mul_pow]; exact hs.mul_right _
  have hD := square_sum _ (fun n => α n*L) hq hl hd (h.recurrence p hp x g α ha step grad hgap) hs'
  exact (hs.add hD).of_nonneg_of_le (fun n => mul_nonneg (ha n) (hd n)) (fun n => by
    nlinarith [sq_nonneg (α n-disagreement P p x n)])
end Papers.Consensus
