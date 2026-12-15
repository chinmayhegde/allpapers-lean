import Papers.Core

open scoped InnerProductSpace
namespace Papers.Consensus
/-- Expected Lyapunov descent from the first and second moment bounds. -/
theorem descent {v w g m s γ α ζ Q B : ℝ} (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (smooth : w ≤ v-α*m+γ/2*α^2*s) (align : ζ*g ≤ m) (moment : s ≤ Q+B*g) :
    w-v ≤ -(ζ-γ/2*α*B)*α*g+γ/2*α^2*Q := by
  linarith only [smooth,mul_le_mul_of_nonneg_left align ha,
    mul_le_mul_of_nonneg_left moment (show 0 ≤ γ/2*α^2 by positivity)]

theorem nonconvex (v g : ℕ → ℝ) {γ α ζ Q B lower : ℝ}
    (ha : 0 < α) (hz : 0 < ζ) (step : γ*α*B ≤ ζ)
    (nonneg : ∀ i, 0 ≤ g i) (bounded : ∀ i, lower ≤ v i)
    (desc : ∀ i, v (i+1)-v i ≤ -(ζ-γ/2*α*B)*α*g i + γ/2*α^2*Q) (m : ℕ) :
    ∑ i ∈ Finset.range m, g i ≤ γ*m*α*Q/ζ + 2*(v 0-lower)/(ζ*α) := by
  have aux (n : ℕ) : ζ*α*(∑ i ∈ Finset.range n, g i) ≤
      γ*n*α^2*Q + 2*(v 0-v n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith only [ih,desc n,mul_le_mul_of_nonneg_right step (mul_nonneg ha.le (nonneg n))]
  apply le_of_mul_le_mul_left _ (mul_pos hz ha)
  rw [mul_add,show ζ*α*(γ*m*α*Q/ζ) = γ*m*α^2*Q by field_simp; ring,
    mul_div_cancel₀ _ (mul_pos hz ha).ne']
  linarith only [aux m,bounded m]

theorem strongly_convex (v g : ℕ → ℝ) {γ α ζ Q B H lower : ℝ}
    (ha : 0 < α) (hz : 0 < ζ) (hh : 0 < H) (step : γ*α*B ≤ ζ)
    (rate : α*H*ζ ≤ 1) (nonneg : ∀ i, 0 ≤ g i)
    (pl : ∀ i, 2*H*(v i-lower) ≤ g i)
    (desc : ∀ i, v (i+1)-v i ≤ -(ζ-γ/2*α*B)*α*g i + γ/2*α^2*Q) (m : ℕ) :
    let q := 1-α*H*ζ
    v m-lower ≤ q^m*(v 0-lower)+(1-q^m)*(γ/2*α^2*Q/(α*H*ζ)) := by
  apply iterate_bound (fun i => v i-lower) _ _ (sub_nonneg.mpr rate) _ m
  intro i
  rw [sub_sub_cancel,mul_div_cancel₀ _ (show α*H*ζ ≠ 0 by positivity)]
  linarith only [desc i,mul_le_mul_of_nonneg_right step (mul_nonneg ha.le (nonneg i)),
    mul_le_mul_of_nonneg_left (pl i) (mul_nonneg hz.le ha.le)]

theorem pl_from_curvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H v lower : ℝ} (hh : 0 < H) (grad d : E)
    (strong : v+⟪grad,d⟫_ℝ+H/2*‖d‖^2 ≤ lower) :
    2*H*(v-lower) ≤ ‖grad‖^2 := by
  have q := sq_nonneg ‖grad + H • d‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at q
  linarith only [q,mul_le_mul_of_nonneg_left strong hh.le]
end Papers.Consensus

namespace Papers.Consensus
open Real Finset Filter Topology

theorem lemma1 {I : Type*} [Fintype I] (p w a s : I → ℝ) {v α γ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (smooth : ∀ i, w i ≤ v - α*a i + γ/2*α^2*s i) :
    ∑ i, p i*w i ≤ v - α*(∑ i, p i*a i) + γ/2*α^2*(∑ i, p i*s i) := by
  calc
    _ ≤ ∑ i, (p i*v - α*(p i*a i) + γ/2*α^2*(p i*s i)) := by
      apply sum_le_sum
      intro i _
      linarith only [mul_le_mul_of_nonneg_left (smooth i) (hp i)]
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,total,one_mul]

theorem prop1 (D : ℕ → ℝ) {q b : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hb : 0 ≤ b) (start : D 0 = 0) (step : ∀ i, D (i+1) ≤ q*D i+b) (n : ℕ) :
    D n ≤ b/(1-q) := by
  induction n with
  | zero => rw [start]; exact div_nonneg hb (sub_nonneg.mpr hl.le)
  | succ n h =>
    linarith only [step n,mul_le_mul_of_nonneg_left h hq,
      div_mul_cancel₀ b (sub_pos.mpr hl).ne']

theorem prop2 (D b : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (hb : Tendsto b atTop (𝓝 0)) (pos : ∀ i, 0 ≤ D i)
    (step : ∀ i, D (i+1) ≤ q*D i + b i) :
    Tendsto D atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  have p := sub_pos.mpr hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually
    (gt_mem_nhds (show 0 < (1-q)*(ε/2) by positivity)))
  have geom : Tendsto (fun n : ℕ => q^n*D N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).mul_const (D N)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (geom.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N+M,fun i hi => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  have z := iterate_bound (fun j => D (N+j)) q (ε/2) hq
    (fun j => (step (N+j)).trans (by
      exact add_le_add le_rfl (le_of_lt (hN _ (Nat.le_add_right N j))))) k
  simp only [Nat.add_zero] at z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos _)]
  have w : q^k*D N < ε/2 := hM k (by omega)
  linarith only [z,w,mul_nonneg (pow_nonneg hq k) he.le]

/-- An infinite diminishing schedule cannot have uniform geometric
contraction of the form used following equation (42). -/
theorem no_beta (α : ℕ → ℝ) (c : ℝ) (lim : Tendsto α atTop (𝓝 0)) :
    ¬ ∃ β : ℝ, β < 1 ∧ ∀ i, 1-α i*c ≤ β := by
  rintro ⟨β,hl,all⟩
  have t : Tendsto (fun i => 1-α i*c) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (lim.mul_const c)
  exact hl.not_le (le_of_tendsto t (Eventually.of_forall all))

/-- Exact products of the remaining factors replace the uniform rate. -/
theorem theorem3 (v g α : ℕ → ℝ) {γ ζ Q B H lower : ℝ}
    (ha : ∀ i, 0 ≤ α i) (hz : 0 ≤ ζ) (step : ∀ i, γ*α i*B ≤ ζ)
    (rate : ∀ i, α i*H*ζ ≤ 1) (nonneg : ∀ i, 0 ≤ g i)
    (pl : ∀ i, 2*H*(v i-lower) ≤ g i)
    (desc : ∀ i, v (i+1)-v i ≤ -(ζ-γ/2*α i*B)*α i*g i + γ/2*(α i)^2*Q) (m : ℕ) :
    let r := fun i => 1-α i*H*ζ
    v m-lower ≤ (∏ i ∈ range m, r i)*(v 0-lower) +
      ∑ i ∈ range m, γ/2*(α i)^2*Q * ∏ j ∈ range m, if i < j then r j else 1 := by
  intro r
  induction m with
  | zero => simp
  | succ m ih =>
    have h : v (m+1)-lower ≤ r m*(v m-lower)+γ/2*(α m)^2*Q := by
      unfold r
      linarith only [desc m,mul_le_mul_of_nonneg_right (step m) (mul_nonneg (ha m) (nonneg m)),
        mul_le_mul_of_nonneg_left (pl m) (mul_nonneg hz (ha m))]
    have old : (∑ i ∈ range m, γ/2*(α i)^2*Q * ∏ j ∈ range (m+1), if i < j then r j else 1)
        = (∑ i ∈ range m, γ/2*(α i)^2*Q * ∏ j ∈ range m, if i < j then r j else 1) * r m := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [prod_range_succ,if_pos (mem_range.mp hi)]; ring
    have new : (∏ j ∈ range (m+1), if m < j then r j else 1) = 1 :=
      prod_eq_one (fun j hj => if_neg (by have := mem_range.mp hj; omega))
    rw [prod_range_succ,sum_range_succ,old,new]
    linarith only [h,mul_le_mul_of_nonneg_left ih (show 0 ≤ r m from sub_nonneg.mpr (rate m))]

theorem theorem4 (v g α : ℕ → ℝ) {γ ζ Q B lower : ℝ}
    (ha : ∀ i, 0 ≤ α i) (hz : 0 < ζ) (step : ∀ i, γ*α i*B ≤ ζ)
    (nonneg : ∀ i, 0 ≤ g i) (bounded : ∀ i, lower ≤ v i)
    (desc : ∀ i, v (i+1)-v i ≤ -(ζ-γ/2*α i*B)*α i*g i + γ/2*(α i)^2*Q) (m : ℕ) :
    ∑ i ∈ range m, α i*g i ≤ (2*(v 0-lower)+γ*Q*∑ i ∈ range m, (α i)^2)/ζ := by
  have aux (n : ℕ) : (∑ i ∈ range n, α i*g i)*ζ ≤
      2*(v 0-v n) + γ*Q*∑ i ∈ range n, (α i)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih,desc n,mul_le_mul_of_nonneg_right (step n) (mul_nonneg (ha n) (nonneg n))]
  rw [le_div_iff₀ hz]
  linarith only [aux m,bounded m]
end Papers.Consensus
