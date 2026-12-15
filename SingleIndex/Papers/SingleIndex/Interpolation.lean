import Papers.SingleIndex.LinkEntropy
import Mathlib.Data.Int.Interval

/-! Uniform linear interpolation for the embedding in Lemma 26. Real
ordinates include the integer codes of (29). Values outside the grid
are extended by the endpoint value. -/
open Real Set
noncomputable section
namespace Papers.SingleIndex
namespace Spline

def mix (a b t : ℝ) := (1-t)*a + t*b

theorem contract {a b c d t A B : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : |a-c| ≤ A) (hb : |b-d| ≤ B) :
    |mix a b t - mix c d t| ≤ mix A B t := by
  unfold mix
  rw [show (1-t)*a+t*b-((1-t)*c+t*d) = (1-t)*(a-c)+t*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hb ht)

structure Code (n : ℕ) where
  val : ℤ → ℝ
  zero : val 0 = 0
  step : ∀ k : ℤ, -(n:ℤ) ≤ k → k < n → |val (k+1) - val k| ≤ 2

variable {n : ℕ}
abbrev Index (n : ℕ) := ↥(Icc (-(n:ℤ)) (n:ℤ))

def clip (n : ℕ) (k : ℤ) : Index n :=
  ⟨max (-(n:ℤ)) (min k n), le_max_left _ _, max_le (by omega) (min_le_right _ _)⟩

def Code.atGrid (u : Code n) (k : ℤ) := u.val (clip n k)
def distance (u v : Code n) := ‖fun k : Index n => u.val k - v.val k‖

theorem le_distance (u v : Code n) (k : Index n) : |u.val k - v.val k| ≤ distance u v := by
  simpa [distance] using norm_le_pi_norm (fun k : Index n => u.val k - v.val k) k

theorem at_index (u : Code n) (k : Index n) : u.atGrid k = u.val k := by
  simp [Code.atGrid,clip,min_eq_left k.property.2,max_eq_right k.property.1]

theorem step (u : Code n) (k : ℤ) : |u.atGrid (k+1) - u.atGrid k| ≤ 2 := by
  unfold Code.atGrid clip
  dsimp only
  by_cases h : k < -(n:ℤ)
  · rw [max_eq_left (by omega),max_eq_left (by omega),sub_self,abs_zero]; norm_num
  by_cases h' : k ≥ n
  · rw [min_eq_right (by omega),min_eq_right (by omega),sub_self,abs_zero]; norm_num
  rw [min_eq_left (by omega),min_eq_left (by omega),max_eq_right (by omega),max_eq_right (by omega)]
  exact u.step k (by omega) (by omega)

theorem along (u : Code n) {i j : ℤ} (h : i ≤ j) :
    |u.atGrid j - u.atGrid i| ≤ 2*((j:ℝ) - i) := by
  refine Int.le_induction (P := fun k => |u.atGrid k - u.atGrid i| ≤ 2*((k:ℝ) - i)) ?_ ?_ j h
  · simp
  · intro j _ ih
    push_cast
    linarith only [abs_sub_le (u.atGrid (j+1)) (u.atGrid j) (u.atGrid i),step u j,ih]

def interp (u : Code n) (x : ℝ) :=
  mix (u.atGrid ⌊x⌋) (u.atGrid (⌊x⌋+1)) (x-⌊x⌋)

theorem knot (u : Code n) (k : ℤ) : interp u k = u.atGrid k := by simp [interp,mix]

theorem cell (u : Code n) (i : ℤ) {x y : ℝ} (h : x ≤ y) :
    |mix (u.atGrid i) (u.atGrid (i+1)) (y-i) -
      mix (u.atGrid i) (u.atGrid (i+1)) (x-i)| ≤ 2*(y-x) := by
  unfold mix
  rw [show (1-(y-i))*u.atGrid i+(y-i)*u.atGrid (i+1) -
        ((1-(x-i))*u.atGrid i+(x-i)*u.atGrid (i+1)) =
        (u.atGrid (i+1)-u.atGrid i)*(y-x) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_right (step u i) (sub_nonneg.mpr h)

theorem lip_ordered (u : Code n) {x y : ℝ} (h : x ≤ y) :
    |interp u y - interp u x| ≤ 2*(y-x) := by
  rcases (Int.floor_mono h).eq_or_lt with e|e
  · unfold interp
    rw [e]
    exact cell u _ h
  have hx : |u.atGrid (⌊x⌋+1) - interp u x| ≤ 2*((⌊x⌋:ℝ)+1-x) := by
    simpa [interp,mix] using cell u ⌊x⌋ (Int.lt_floor_add_one x).le
  have hy : |interp u y - u.atGrid ⌊y⌋| ≤ 2*(y-⌊y⌋) := by
    simpa [interp,mix] using cell u ⌊y⌋ (Int.floor_le y)
  have hm := along u (i := ⌊x⌋+1) (j := ⌊y⌋) (by omega)
  push_cast at hm
  linarith only [hx,hy,hm,abs_sub_le (interp u y) (u.atGrid ⌊y⌋) (interp u x),
    abs_sub_le (u.atGrid ⌊y⌋) (u.atGrid (⌊x⌋+1)) (interp u x)]

theorem lip (u : Code n) (x y : ℝ) : |interp u x - interp u y| ≤ 2*|x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact lip_ordered u h
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
  exact lip_ordered u h

def embed (hn : 0 < n) (u : Code n) : Link where
  f x := interp u (n*x) / (2*n)
  zero := by
    have hz : u.atGrid 0 = 0 := by simp [Code.atGrid,clip,u.zero]
    simp [interp,mix,hz]
  lip x y := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(n:ℝ)),
      div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))]
    apply (lip u _ _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
    exact le_of_eq (by ring)

theorem node (hn : 0 < n) (u : Code n) (k : Index n) :
    (embed hn u).f ((k.val:ℝ)/n) = u.val k / (2*n) := by
  simp only [embed,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),knot,at_index]

/-- Exact isometry up to the scale factor 2(N+K). -/
theorem lemma26 (hn : 0 < n) (u v : Code n) :
    distance u v = 2*n*Link.gap (embed hn u) (embed hn v) := by
  have hp : 0 < 2*(n:ℝ) := by positivity
  have hd : 0 ≤ distance u v := norm_nonneg _
  have hg := Link.gap_nonneg (embed hn u) (embed hn v)
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp.le hg)).mpr
    intro k
    have hk : |(k.val:ℝ)/n| ≤ 1 := by
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),div_le_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
      exact_mod_cast (abs_le.mpr k.property : |k.val| ≤ (n:ℤ))
    have h := Link.le_gap (embed hn u) (embed hn v) hk
    rw [node,node,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm] at h
    exact (Real.norm_eq_abs _).le.trans h
  rw [mul_comm]
  apply (le_div_iff₀ hp).mp
  apply Link.gap_le (by positivity)
  intro x _
  simp only [embed,← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  let t : ℝ := n*x
  have h := contract (sub_nonneg.mpr (Int.floor_le t))
    (show t - (⌊t⌋:ℝ) ≤ 1 by linarith [Int.lt_floor_add_one t])
    (le_distance u v (clip n ⌊t⌋)) (le_distance u v (clip n (⌊t⌋+1)))
  exact h.trans_eq (by unfold mix; ring)

end Spline
end Papers.SingleIndex
