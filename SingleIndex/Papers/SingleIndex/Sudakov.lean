import Papers.SingleIndex.GaussianShift
import Papers.SingleIndex.Entropy
import Mathlib.Tactic.FieldSimp

open Real MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Papers.SingleIndex

variable {T : Type}

/-- Greedy packing up to the *internal* covering number. -/
theorem Space.packing (D : Space T) {ε : ℝ} (heps : 0 < ε) (n : ℕ) (hn : n ≤ D.number ε) :
    ∃ s : Finset T, s.card = n ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < D.d x y := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih (by omega)
    have he : ¬ Covers D.d ε s := fun c => by have := D.number_le c; omega
    unfold Covers at he
    push_neg at he
    obtain ⟨z,hz⟩ := he
    have fresh : z ∉ s := by
      intro hmem
      have h0 := hz z hmem
      linarith [D.self z]
    refine ⟨insert z s,by rw [Finset.card_insert_of_not_mem fresh,hs],?_⟩
    intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with rfl|hx1 <;> rcases Finset.mem_insert.mp hy with rfl|hy1
    · contradiction
    · exact hz y hy1
    · rw [D.symm]; exact hz x hx1
    exact h x hx1 y hy1 ne

namespace Gaussian
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem packing_mass {r k : ℝ} (s : Finset T) (z : T → E)
    (norm : ∀ i, ‖z i‖ ≤ k) {p : E → ℝ} (hp : Continuous p)
    (hn : ∀ x, 0 ≤ p x) (hi : Integrable (fun x => p x * weight x))
    (hr : 0 < r) (hm : mean p ≤ r)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 8*r ≤ p (z i - z j))
    (sub : ∀ x y, p (x-y) ≤ p x + p y) :
    (s.card:ℝ) * (3/4) * exp (-k^2/2) ≤ 1 := by
  let K := {y | p y < 4*r}
  let Z := ∫ x : E, weight x
  have hK : MeasurableSet K := (isOpen_lt hp continuous_const).measurableSet
  have one (f : T → E) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 8*r ≤ p (f i - f j)) :
      ∑ i ∈ s, shifted K (f i) ≤ Z := by
    apply disjoint_sum K hK s f
    intro i hi' j hj ne x hx hy
    have he := sub (x-f j) (x-f i)
    rw [show x-f j-(x-f i) = f i-f j by abel] at he
    change p (x-f i) < 4*r at hx
    change p (x-f j) < 4*r at hy
    linarith only [hx,hy,he,h i hi' j hj ne]
  have h₁ := one z hs
  have h₂ := one (fun i => -z i) fun i hi' j hj ne => by
    rw [neg_sub_neg]
    exact hs j hj i hi' ne.symm
  have hZ : 0 < Z := mass_pos
  have low (i : T) (_ : i ∈ s) :
      2*exp (-k^2/2)*(3/4*Z) ≤ shifted K (z i) + shifted K (-z i) := by
    have he : exp (-k^2/2) ≤ weight (z i) :=
      exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm i) 2])
    have hbulk : 3/4*Z ≤ ∫ x in K, weight x := bulk hp hn hi hr hm
    refine le_trans ?_ (shift_integral K (z i))
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hbulk
      (mul_nonneg (by norm_num) hZ.le) (mul_nonneg (by norm_num) (exp_pos _).le)
  have h := Finset.sum_le_sum low
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at h
  apply le_of_mul_le_mul_right _ hZ
  linarith only [h,h₁,h₂]

theorem entropy_of_mass {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : 0 < k)
    (h : (n:ℝ) * (3/4) * exp (-k^2/2) ≤ 1) : √(log (n:ℝ)) ≤ k := by
  rcases (show 1 ≤ n from hn).eq_or_lt with he|he
  · rw [← he,Nat.cast_one,log_one,sqrt_zero]; exact hk.le
  have h₂ := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast he)
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_one] at hl
  have hc : -log (3/4) ≤ 1/3 := by
    rw [← log_inv]
    exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact sqrt_le_iff.mpr ⟨hk.le,by linarith [log_two_gt_d9]⟩

/-- Dual Sudakov for any subset of a Euclidean unit ball with a
continuous seminorm metric. The Gaussian mean is a ratio of integrals. -/
theorem dual [Nonempty T] (D : Space T) (v : T → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    {p : E → ℝ} (hp : Continuous p) (hn : ∀ x, 0 ≤ p x)
    (sub : ∀ x y, p (x-y) ≤ p x + p y) (hom : ∀ t : ℝ, 0 < t → ∀ x, p (t • x) = t*p x)
    {M : ℝ} (hM : 0 ≤ M) (cap : ∀ x, p x ≤ M * ‖x‖)
    (hd : ∀ i j, D.d i j = p (v i - v j)) {ε : ℝ} (he : 0 < ε) :
    ε * √(log (D.number ε)) ≤ 8 * mean p := by
  have hi := integrable_weighted hp hn hM cap
  have hm : 0 ≤ mean p := div_nonneg
    (integral_nonneg (fun x => mul_nonneg (hn x) (exp_pos _).le)) mass_pos.le
  obtain ⟨s,hc,hs⟩ := D.packing he (D.number ε) le_rfl
  apply le_of_forall_pos_le_add
  intro δ hδ
  let r := mean p + δ/8
  have hr : 0 < r := by unfold r; positivity
  let k := 8*r/ε
  have hk : 0 < k := by unfold k; positivity
  have hsep (i : T) (hi' : i ∈ s) (j : T) (hj : j ∈ s) (ne : i ≠ j) :
      8*r ≤ p (k • v i - k • v j) := by
    rw [← smul_sub,hom k hk,← hd]
    have h : 8*r = k*ε := (div_mul_cancel₀ _ he.ne').symm
    exact h.le.trans (mul_le_mul_of_nonneg_left (hs i hi' j hj ne).le hk.le)
  have h := packing_mass (k := k) s (fun i => k • v i) (fun i => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact mul_le_of_le_one_right hk.le (hv _)) hp hn hi hr (by unfold r; linarith) hsep sub
  rw [hc] at h
  have h' := entropy_of_mass (D.number_pos he) hk h
  refine (mul_le_mul_of_nonneg_left h' he.le).trans_eq ?_
  unfold k r
  field_simp
  ring

/-- Support function. For an origin-symmetric body this is the gauge
of its polar. -/
def support (K : Set E) (x : E) := ⨆ t : K, ⟪t.val,x⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_le {K : Set E} (hc : Bornology.IsBounded K) (hk : K.Nonempty) (x : E) {c : ℝ} :
    support K x ≤ c ↔ ∀ t ∈ K, ⟪t,x⟫ ≤ c := by
  -- The forward implication requires the range to be bounded.
  letI : Nonempty ↥K := hk.to_subtype
  have hb : BddAbove (range fun t : K => ⟪t.val,x⟫) := by
    obtain ⟨M,hM⟩ := hc.exists_norm_le
    refine ⟨M*‖x‖, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ t.property) (norm_nonneg _)))
  exact ⟨fun h t ht => (le_ciSup hb ⟨t,ht⟩).trans h,
    fun h => ciSup_le fun t => h t t.property⟩

/-- Lemma 15. The set indexing the Gaussian width need only be bounded
and symmetric. The covered points may be any subset of the Euclidean
unit ball. The polar ball condition is expressed by a support function. -/
theorem lemma15 [Nonempty T] (D : Space T) (v : T → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (K : Set E) (hk : K.Nonempty) (hc : Bornology.IsBounded K)
    (hs : ∀ x ∈ K, -x ∈ K)
    (hd : ∀ i j, D.d i j = support K (v i - v j)) :
    (⨆ ε : {r : ℝ // 0 < r}, ε.val * √(log (D.number ε.val))) ≤ 8 * mean (support K) := by
  letI : Nonempty {r : ℝ // 0 < r} := ⟨1,zero_lt_one⟩
  obtain ⟨M,hM⟩ := hc.exists_norm_le
  obtain ⟨t,ht⟩ := hk
  have hK : K.Nonempty := ⟨t,ht⟩
  have hpos := (norm_nonneg _).trans (hM t ht)
  have bound (x y : E) (h : y ∈ K) : |⟪y,x⟫| ≤ support K x := by
    have he := (support_le hc hK x).mp le_rfl
    rw [abs_le]
    exact ⟨neg_le.mp (by simpa only [inner_neg_left] using he (-y) (hs y h)),he y h⟩
  have hn (x : E) : 0 ≤ support K x := (abs_nonneg _).trans (bound x t ht)
  have cap (x : E) : support K x ≤ M * ‖x‖ := by
    apply (support_le hc hK x).mpr
    intro y hy
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ hy) (norm_nonneg _)))
  have sub (x y : E) : support K (x-y) ≤ support K x + support K y := by
    apply (support_le hc hK _).mpr
    intro w hw
    rw [inner_sub_right]
    exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (bound x w hw) (bound y w hw)))
  have lip (x y : E) : support K x - support K y ≤ M*dist x y := by
    have h' := sub y (y-x)
    rw [sub_sub_cancel] at h'
    rw [dist_comm,dist_eq_norm]
    linarith only [h',cap (y-x)]
  have hp : Continuous (support K) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M,hpos⟩) (f := support K) ?_).continuous
    intro x y
    rw [Real.dist_eq,abs_le]
    have h := lip y x
    rw [dist_comm] at h
    exact ⟨by change -(M*dist x y) ≤ _; linarith only [h],lip x y⟩
  have hom (r : ℝ) (hr : 0 < r) (x : E) : support K (r • x) = r * support K x := by
    unfold support
    rw [Real.mul_iSup_of_nonneg hr.le]
    simp only [real_inner_smul_right]
  exact ciSup_le fun ε => dual D v hv hp hn sub hom hpos cap hd ε.property

end Gaussian
end Papers.SingleIndex
