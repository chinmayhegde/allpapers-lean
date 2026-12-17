import Papers.SingleIndex.Entropy
import Mathlib.Data.Complex.ExponentialBounds

/-! Dudley's upper tail via a tree of minimal internal covers. Only increments
are controlled, so the anchor stays inside the random variable. -/
open Set MeasureTheory Real Filter
open scoped ENNReal
noncomputable section
namespace Papers.SingleIndex
variable {T Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Tail formulation with a positive distance upper bound. This also treats
points at pseudodistance zero without ever dividing by zero. -/
def Increments (μ : Measure Ω) (d : T → T → ℝ) (X : T → Ω → ℝ) : Prop :=
  ∀ x y r u, 0 < r → d x y ≤ r → 0 ≤ u →
    μ.real {ω | r*u < |X x ω - X y ω|} ≤ 2 * exp (-(u^2)/2)

/-- Continuity in the index for each sample path, with no uniform modulus required. -/
def Paths (d : T → T → ℝ) (X : T → Ω → ℝ) : Prop :=
  ∀ ω x ε, 0 < ε → ∃ δ > 0, ∀ y, d x y ≤ δ → |X x ω - X y ω| ≤ ε

namespace Space
variable [Nonempty T] (D : Space T)

theorem dist_le_J (hi : Integrable D.H) (x y : T) : D.d x y ≤ 16 * D.J := by
  rcases (D.nonneg x y).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg (by norm_num) D.J_nonneg
  have hr : 0 < D.d x y / 4 := by positivity
  have hc : (2:ℝ) ≤ D.number (D.d x y / 4) := by
    exact_mod_cast D.separated hr (x := x) (y := y) (by linarith)
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) hc
  rw [← D.H_sq hr] at hl
  have hp : 1/2 ≤ D.H (D.d x y / 4) := by
    nlinarith [Real.log_two_gt_d9, D.H_nonneg (D.d x y / 4)]
  have hb := (D.annulus hi hr).trans
    (setIntegral_le_integral hi (Eventually.of_forall D.H_nonneg))
  have hn : 0 ≤ ∫ t in Ioi (D.d x y / 4), D.H t := integral_nonneg D.H_nonneg
  unfold J
  linarith only [hn, hb, mul_le_mul_of_nonneg_left hp h.le]

def radius (R : ℝ) (n : ℕ) := R * (1/2:ℝ)^n

theorem radius_pos {R : ℝ} (h : 0 < R) (n : ℕ) : 0 < radius R n := by
  unfold radius; positivity

theorem radius_succ (R : ℝ) (n : ℕ) : radius R (n+1) = radius R n / 2 := by
  unfold radius; rw [pow_succ]; ring

theorem small {R δ : ℝ} (h : 0 < R) (hd : 0 < δ) : ∃ n, radius R n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd h) (by norm_num : (1/2:ℝ) < 1)
  exact ⟨n, (mul_comm _ _).le.trans ((lt_div_iff₀ h).mp hn).le⟩

def cost (R u : ℝ) (n : ℕ) := 2 * D.H (radius R (n+1)) + u + 2*((n:ℝ)+1)

omit [Nonempty T] in
theorem cost_nonneg {u : ℝ} (hu : 0 ≤ u) (R : ℝ) (n : ℕ) : 0 ≤ D.cost R u n := by
  have := D.H_nonneg (radius R (n+1))
  unfold cost; positivity

/-- Each fine center has just one parent. The union bound at level n thus
uses one factor of the covering number and consumes a geometric tail budget. -/
theorem level {R u : ℝ} (hr : 0 < R) (hu : 0 ≤ u) (n : ℕ) :
    (D.number (radius R (n+1)) : ℝ) * (2 * exp (-(D.cost R u n)^2/2)) ≤
      exp (-u^2/2) * (1/2:ℝ)^n := by
  have hn := D.one_le (radius_pos hr (n+1))
  have he : 0 < (D.number (radius R (n+1)) : ℝ) := by linarith
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul he.ne' (by positivity),
    log_mul (by norm_num) (by positivity), log_exp, log_mul (by positivity) (by positivity),
    log_exp, log_pow, log_div (by norm_num) (by norm_num), log_one,
    ← D.H_sq (radius_pos hr (n+1))]
  have hx := D.H_nonneg (radius R (n+1))
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hl : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  unfold cost
  nlinarith only [hl,mul_le_mul_of_nonneg_left hl hn',hx,hu,hn',
    mul_nonneg hx hu,mul_nonneg hx hn',mul_nonneg hu hn',
    sq_nonneg (D.H (radius R (n+1))),sq_nonneg (n:ℝ)]

theorem union_geometric [IsFiniteMeasure μ] (A : ℕ → Set Ω) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ n, μ.real (A n) ≤ v * (1/2:ℝ)^n) : μ.real (⋃ n, A n) ≤ 2*v := by
  have hs : HasSum (fun n : ℕ => v * (1/2:ℝ)^n) (2*v) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left v using 1
    ring
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (measure_iUnion_le A).trans ?_
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  exact ENNReal.tsum_le_tsum (fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr (h n))

variable {X : T → Ω → ℝ} {R u : ℝ}

/-- The telescoping estimate includes the unused part of both budgets. -/
theorem along (hi : Integrable D.H) (hr : 0 < R) (hu : 0 ≤ u) (a : T)
    (C : ℕ → Finset T) (h0 : C 0 = {a}) (p : ℕ → T → T) (hp : ∀ n x, p n x ∈ C n)
    (f : T → ℝ) (good : ∀ n x, x ∈ C (n+1) →
      |f x - f (p n x)| ≤ radius R n * D.cost R u n)
    (n : ℕ) (x : T) (hx : x ∈ C n) :
    |f x - f a| ≤ 8 * D.J + (2*u+8)*R := by
  have aux (k : ℕ) (z : T) (hz : z ∈ C k) :
      |f z - f a| + (2*u + 4*(k:ℝ) + 8)*radius R k ≤
        8 * (∫ t in Ioi (radius R (k+1)), D.H t) + (2*u+8)*R := by
    induction k generalizing z with
    | zero =>
      rw [h0, Finset.mem_singleton] at hz
      subst z
      have hn : 0 ≤ ∫ t in Ioi (radius R (0+1)), D.H t := integral_nonneg D.H_nonneg
      rw [sub_self,abs_zero,show radius R 0 = R by simp [radius], Nat.cast_zero]
      linarith
    | succ k ih =>
      have h₁ := ih (p k z) (hp k z)
      have h₂ := good k z hz
      have h₃ := D.annulus hi (radius_pos hr (k+1))
      have h₄ := abs_sub_le (f z) (f (p k z)) (f a)
      unfold cost at h₂
      rw [radius_succ R (k+1), Nat.cast_succ]
      rw [radius_succ R k] at h₁ h₂ h₃ ⊢
      linarith only [h₁,h₂,h₃,h₄]
  have htail := setIntegral_le_integral (s := Ioi (radius R (n+1))) hi
    (Eventually.of_forall D.H_nonneg)
  have hn : 0 ≤ (2*u + 4*(n:ℝ) + 8)*radius R n :=
    mul_nonneg (by positivity) (radius_pos hr n).le
  unfold J
  linarith only [aux n x hx, hn, htail]

theorem anchor_tail [IsProbabilityMeasure μ] (hi : Integrable D.H)
    (inc : Increments μ D.d X) (paths : Paths D.d X) (a : T)
    (hr : 0 < R) (diam : ∀ x, D.d x a ≤ R) (hu : 0 ≤ u) :
    μ.real {ω | ∃ x, 8 * D.J + (2*u+8)*R < |X x ω - X a ω|} ≤
      2*exp (-u^2/2) := by
  classical
  choose S cov size using fun n : ℕ => D.minimal (radius_pos hr n)
  let C : ℕ → Finset T := fun n => if n = 0 then {a} else S n
  have hc (n : ℕ) : Covers D.d (radius R n) (C n) := by
    by_cases hn : n = 0
    · subst n
      exact fun x => ⟨a, by simp [C], by simpa [radius] using diam x⟩
    · simpa [C,hn] using cov n
  choose p hp dp using fun n x => hc n x
  let B (n : ℕ) (x : T) := {ω | radius R n * D.cost R u n < |X x ω - X (p n x) ω|}
  let A (n : ℕ) := ⋃ x ∈ C (n+1), B n x
  refine (measureReal_mono (s₂ := ⋃ n, A n) ?_).trans
    (union_geometric A (exp_pos _).le ?_)
  · rintro ω ⟨x,hx⟩
    by_contra bad
    have g (n : ℕ) (z : T) (hz : z ∈ C (n+1)) :
        |X z ω - X (p n z) ω| ≤ radius R n * D.cost R u n :=
      le_of_not_gt fun h => bad (mem_iUnion.mpr
        ⟨n, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz,h⟩⟩⟩)
    let L := 8 * D.J + (2*u+8)*R
    obtain ⟨δ, hd, hδ⟩ := paths ω x ((|X x ω - X a ω| - L)/2) (by unfold L; linarith)
    obtain ⟨n, hn⟩ := small hr hd
    have h := D.along hi hr hu a C (by simp [C]) p hp (fun z => X z ω) g n (p n x) (hp n x)
    have h' := hδ (p n x) ((dp n x).trans hn)
    unfold L at h'
    linarith only [h, h', hx, abs_sub_le (X x ω) (X (p n x) ω) (X a ω)]
  intro n
  refine (measureReal_biUnion_finset_le (C (n+1)) (B n)).trans ?_
  calc
    _ ≤ ∑ _x ∈ C (n+1), 2 * exp (-(D.cost R u n)^2/2) :=
      Finset.sum_le_sum (fun x _ => inc x (p n x) _ _ (radius_pos hr n)
        (dp n x) (D.cost_nonneg hu R n))
    _ = (D.number (radius R (n+1)) : ℝ) * (2 * exp (-(D.cost R u n)^2/2)) := by
      simp [C, size]
    _ ≤ _ := D.level hr hu n

/-- Lemma 13 with the anchor subtracted. For a process vanishing at the
anchor this is the absolute supremum in the application. -/
theorem lemma13 [IsProbabilityMeasure μ] (hi : Integrable D.H)
    (inc : Increments μ D.d X) (paths : Paths D.d X) (a : T)
    (hr : 0 < R) (diam : ∀ x, D.d x a ≤ R) (hu : 0 ≤ u) :
    μ.real {ω | ∃ x, 136 * D.J + 2*u*R < |X x ω - X a ω|} ≤
      2*exp (-u^2/2) := by
  by_cases h : R ≤ 16 * D.J
  · refine (measureReal_mono ?_).trans (D.anchor_tail hi inc paths a hr diam hu)
    rintro ω ⟨x,hx⟩
    exact ⟨x, by linarith⟩
  by_cases hj : 0 < D.J
  · refine (measureReal_mono ?_).trans (D.anchor_tail hi inc paths a
      (show 0 < 16*D.J by positivity) (fun x => D.dist_le_J hi x a) hu)
    rintro ω ⟨x,hx⟩
    exact ⟨x, by linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hu]⟩
  have he : D.J = 0 := le_antisymm (le_of_not_gt hj) D.J_nonneg
  have hz (ω : Ω) (x : T) : |X x ω - X a ω| ≤ 0 := by
    by_contra! hpos
    obtain ⟨δ, hd, hδ⟩ := paths ω x (|X x ω - X a ω| / 2) (by positivity)
    have ht := hδ a (by linarith [D.dist_le_J hi x a])
    linarith
  have lem : {ω | ∃ x, 136 * D.J + 2*u*R < |X x ω - X a ω|} = ∅ := by
    ext ω
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists, not_lt]
    intro x
    exact (hz ω x).trans (by rw [he]; positivity)
  rw [lem,measureReal_empty]; positivity

end Space
end Papers.SingleIndex
