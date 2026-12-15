import Papers.SingleIndex.Entropy
import Papers.Ball

/-! The ambient norm can be any norm, including the Minkowski norm
of an origin-symmetric convex body. All centers here are internal. -/
open Real Module Set
noncomputable section
namespace Papers.SingleIndex
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A mesh of the unit ball at scale ε/2 costs at most (12/ε)^dim. -/
theorem mesh (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (12/ε)^finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ ≤ 1) ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ s, dist x y ≤ ε/2 := by
  let n := ⌈2/ε⌉₊
  have hn : 2/ε ≤ (n:ℝ) := Nat.le_ceil _
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  obtain ⟨s,hs,hi,hc⟩ := Ball.net E (b := 1) (N := n) (by norm_num) (by exact_mod_cast hp)
  refine ⟨s, ?_, hi, fun x hx => ?_⟩
  · have h : 4 * (n:ℝ) ≤ 12/ε := by
      have hu : (n:ℝ) < 2/ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have hd : 1 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
      simp only [div_eq_mul_inv] at hu hd ⊢
      linarith
    exact le_trans (by exact_mod_cast hs) (pow_le_pow_left₀ (by positivity) h (finrank ℝ E))
  obtain ⟨y,hy,hxy⟩ := hc x hx
  exact ⟨y,hy,hxy.trans ((div_le_iff₀ hp).mpr (by linarith [(div_le_iff₀ he).mp hn]))⟩

theorem log_mesh {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    log (12/ε) ≤ 4*log (2/ε) := by
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num, ← Real.log_pow]
  apply log_le_log (by positivity)
  have h : ε^3 ≤ 1 := pow_le_one₀ he.le he'
  rw [div_pow,div_le_div_iff₀ he (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h he.le, he]

variable [Nonempty T] (D : Space T) (v : T → E)

/-- Lemma 10. For each pair of coarse center and mesh point, choose an
index in the cell if it is occupied. The translated mesh points themselves
need not belong to the set being covered. -/
theorem lemma10 (hd : ∀ x y, D.d x y = dist (v x) (v y))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    log (D.number ε) ≤ (finrank ℝ E : ℝ) * (4*log (2/ε)) + log (D.number 1) := by
  classical
  obtain ⟨s,hs,es⟩ := D.minimal zero_lt_one
  obtain ⟨t,ht,_,htc⟩ := mesh E he he'
  let P (z : T × E) (x : T) := dist (v x - v z.1) z.2 ≤ ε/2
  let c (z : T × E) := Classical.epsilon (P z)
  have hc : Covers D.d ε ((s ×ˢ t).image c) := by
    intro x
    obtain ⟨y,hy,hxy⟩ := hs x
    rw [hd,dist_eq_norm] at hxy
    obtain ⟨u,hu,hxu⟩ := htc _ hxy
    let w := c (y,u)
    have hw : dist (v w - v y) u ≤ ε/2 := Classical.epsilon_spec (p := P (y,u)) ⟨x,hxu⟩
    refine ⟨w, Finset.mem_image.mpr ⟨(y,u),Finset.mem_product.mpr ⟨hy,hu⟩,rfl⟩, ?_⟩
    rw [hd, ← dist_sub_right (v x) (v w) (v y)]
    linarith [dist_triangle_right (v x - v y) (v w - v y) u]
  have hn := (D.number_le hc).trans Finset.card_image_le
  rw [Finset.card_product,es] at hn
  have h : (D.number ε:ℝ) ≤ (D.number 1:ℝ) * (12/ε)^finrank ℝ E :=
    (show (D.number ε:ℝ) ≤ (D.number 1:ℝ) * t.card by exact_mod_cast hn).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (log_le_log (by exact_mod_cast D.number_pos he) h).trans ?_
  rw [log_mul (by exact_mod_cast (D.number_pos zero_lt_one).ne') (by positivity), log_pow, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (log_mesh he he') (by positivity)) le_rfl

/-- Lemma 9, also valid for any subset of the unit ball containing zero. -/
theorem lemma9 (hd : ∀ x y, D.d x y = dist (v x) (v y))
    (unit : ∀ x, ‖v x‖ ≤ 1) (zero : ∃ a, v a = 0)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    log (D.number ε) ≤ (finrank ℝ E : ℝ) * (4*log (2/ε)) := by
  obtain ⟨a,ha⟩ := zero
  have h : Covers D.d 1 {a} := fun x => ⟨a, by simp, by rw [hd,ha,dist_zero_right]; exact unit x⟩
  have hn := D.number_le h
  rw [Finset.card_singleton] at hn
  have eq := le_antisymm hn (D.number_pos zero_lt_one)
  simpa [eq] using lemma10 D v hd he he'

end Papers.SingleIndex
