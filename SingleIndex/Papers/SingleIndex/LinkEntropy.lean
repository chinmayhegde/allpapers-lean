import Papers.SingleIndex.Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-! A binary walk on each half interval gives internal covers of the full
normalized Lipschitz class. Both approximation and counting are constructive
until the final choice of a representative of each occupied code. -/
open Set Real MeasureTheory Filter
noncomputable section
namespace Papers.SingleIndex

structure Link where
  f : ℝ → ℝ
  zero : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ |x-y|

namespace Link
def origin : Link := ⟨fun _ => 0, rfl, by intros; simp⟩
instance : Nonempty Link := ⟨origin⟩

theorem size (g : Link) (x : ℝ) : |g.f x| ≤ |x| := by simpa [g.zero] using g.lip x 0

def gap (f g : Link) := ⨆ x : ℝ, if |x| ≤ 1 then |f.f x - g.f x| else 0

theorem gap_le {f g : Link} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, |x| ≤ 1 → |f.f x - g.f x| ≤ r) : gap f g ≤ r := by
  apply ciSup_le
  intro x
  split
  · exact h x ‹_›
  exact hr

theorem le_gap (f g : Link) {x : ℝ} (hx : |x| ≤ 1) : |f.f x - g.f x| ≤ gap f g := by
  have hb : BddAbove (range (fun y : ℝ => if |y| ≤ 1 then |f.f y - g.f y| else 0)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y,rfl⟩
    dsimp only
    split
    · linarith [f.size y, g.size y, abs_sub (f.f y) (g.f y)]
    norm_num
  simpa only [if_pos hx] using le_ciSup hb x

theorem gap_nonneg (f g : Link) : 0 ≤ gap f g :=
  (abs_nonneg _).trans (le_gap f g (x := 0) (by norm_num))

def direction (b : Bool) : ℝ := if b then 1 else -1

theorem direction_abs (b : Bool) : |direction b| = 1 := by cases b <;> norm_num [direction]

def walk (g : Link) (b : Bool) (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 =>
    let y := walk g b h k
    if y ≤ g.f (direction b * ((k:ℝ)+1) * h) then y+h else y-h

def code (h : ℝ) (n : ℕ) (g : Link) (b : Bool) (k : Fin n) : Bool :=
  decide (walk g b h k ≤ g.f (direction b * ((k:ℝ)+1) * h))

theorem track (g : Link) (b : Bool) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    |g.f (direction b * (k:ℝ) * h) - walk g b h k| ≤ h := by
  induction k with
  | zero => simpa [walk,g.zero] using hh.le
  | succ k ih =>
    have h₁ := g.lip (direction b * ((k:ℝ)+1) * h) (direction b * k * h)
    rw [show direction b * ((k:ℝ)+1) * h - direction b * k * h = direction b*h by ring,
      abs_mul,direction_abs,abs_of_pos hh,one_mul] at h₁
    rw [walk,Nat.cast_succ]
    split <;> apply abs_le.mpr <;> constructor <;>
      linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp ih).1,(abs_le.mp ih).2]

theorem same_walk {f g : Link} {n : ℕ} {h : ℝ} (e : code h n f = code h n g)
    (b : Bool) {k : ℕ} (hk : k ≤ n) : walk f b h k = walk g b h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc := congrFun (congrFun e b) ⟨k,hk⟩
    simp only [code,decide_eq_decide] at hc
    rw [walk,walk]
    rw [if_congr hc rfl rfl, ih (by omega)]

theorem close {f g : Link} {h : ℝ} (hh : 0 < h)
    (e : code h ⌈1/h⌉₊ f = code h ⌈1/h⌉₊ g) : gap f g ≤ 4*h := by
  apply gap_le (by positivity)
  intro x hx
  let k := ⌊|x|/h⌋₊
  let b := decide (0 ≤ x)
  have hb : x = direction b * |x| := by
    rcases le_or_gt 0 x with hn|hn
    · simp [direction,b,hn,abs_of_nonneg hn]
    simp [direction,b,not_le.mpr hn,abs_of_neg hn]
  have hk : k ≤ ⌈1/h⌉₊ :=
    Nat.floor_le_of_le ((div_le_div_of_nonneg_right hx hh.le).trans (Nat.le_ceil _))
  let y := direction b * k * h
  have hxy : |x-y| ≤ h := by
    have h₁ : (k:ℝ)*h ≤ |x| := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
    have h₂ : |x| < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    rw [show x-y = direction b * (|x| - k*h) by unfold y; linear_combination hb,
      abs_mul, direction_abs,one_mul,abs_of_nonneg (by linarith)]
    linarith
  have hf : |f.f y - walk f b h k| ≤ h := track f b hh k
  rw [same_walk e b hk] at hf
  have hg : |g.f y - walk g b h k| ≤ h := track g b hh k
  linarith only [hxy,hf,hg,f.lip x y,g.lip x y, abs_sub_le (f.f x) (f.f y) (g.f x),
    abs_sub_le (f.f y) (walk g b h k) (g.f x), abs_sub_le (walk g b h k) (g.f y) (g.f x),
    abs_sub_comm (walk g b h k) (g.f y),abs_sub_comm (g.f y) (g.f x)]

theorem binary_cover {ε : ℝ} (he : 0 < ε) :
    ∃ s, Covers gap ε s ∧ s.card ≤ (2^⌈1/(ε/4)⌉₊)^2 := by
  classical
  let n := ⌈1/(ε/4)⌉₊
  let chooseLink (w : Bool → Fin n → Bool) := Classical.epsilon (fun f => code (ε/4) n f = w)
  refine ⟨Finset.univ.image chooseLink, ?_, Finset.card_image_le.trans ?_⟩
  · intro g
    let w := code (ε/4) n g
    have hc : code (ε/4) n (chooseLink w) = w := Classical.epsilon_spec
      (p := fun f => code (ε/4) n f = w) ⟨g,rfl⟩
    exact ⟨chooseLink w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,
      (close (by positivity : 0 < ε/4) hc.symm).trans (by linarith)⟩
  simp [Fintype.card_fun,n]

def metric : Space Link where
  d := gap
  self f := le_antisymm (gap_le le_rfl (by simp)) (gap_nonneg _ _)
  symm f g := by unfold gap; simp_rw [abs_sub_comm (f.f _) (g.f _)]
  tri f g k := gap_le (add_nonneg (gap_nonneg _ _) (gap_nonneg _ _)) fun x hx =>
    (abs_sub_le (f.f x) (g.f x) (k.f x)).trans (add_le_add (le_gap _ _ hx) (le_gap _ _ hx))
  nets _ hr := (binary_cover hr).imp (fun _ h => h.1)

theorem large {ε : ℝ} (he : 1 ≤ ε) : metric.number ε = 1 := by
  have hc : Covers metric.d ε {origin} := by
    intro f
    refine ⟨origin,by simp,gap_le (by linarith) fun x hx => ?_⟩
    simpa [origin] using ((f.size x).trans hx).trans he
  exact le_antisymm (by simpa using metric.number_le hc) (metric.number_pos (by linarith))

/-- Lemma 28, including large radii. -/
theorem lemma28 {ε : ℝ} (he : 0 < ε) : log (metric.number ε) ≤ 10/ε := by
  rcases le_or_gt 1 ε with h|h
  · rw [large h,Nat.cast_one,log_one]; positivity
  let n := ⌈1/(ε/4)⌉₊
  obtain ⟨s,hs,hc⟩ := binary_cover he
  have hn : (metric.number ε : ℝ) ≤ ((2:ℝ)^n)^2 := by
    exact_mod_cast (metric.number_le hs).trans hc
  refine (log_le_log (by exact_mod_cast metric.number_pos he) hn).trans ?_
  rw [log_pow,log_pow]
  have hp : (n:ℝ) ≤ 5/ε := by
    have hu : (n:ℝ) < 1/(ε/4)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show 1/(ε/4) = 4/ε by ring] at hu
    have hd : 1 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
    simp only [div_eq_mul_inv] at hu hd ⊢
    linarith
  have ht := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) n)
  push_cast
  simp only [div_eq_mul_inv] at hp ⊢
  linarith

/-- The entropy integral used in the link-net argument, including the
improper endpoint. A single ball centered at zero suffices at radius 1. -/
theorem integral_bound : Integrable metric.H ∧ metric.J ≤ 2*√10 := by
  let g (r : ℝ) := √10 * r ^ (-(1/2:ℝ))
  have hi : IntegrableOn g (Ioc 0 1) := by
    have h : IntegrableOn (fun r : ℝ => r ^ (-(1/2:ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    exact h.const_mul _
  let G := (Ioc (0:ℝ) 1).indicator g
  have hg : Integrable G := hi.integrable_indicator measurableSet_Ioc
  have h (r : ℝ) : metric.H r ≤ G r := by
    by_cases hp : 0 < r
    · rw [Space.H,if_pos hp]
      rcases le_or_gt r 1 with hl|hl
      · unfold G
        rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) 1 from ⟨hp,hl⟩)]
        refine (sqrt_le_sqrt (lemma28 hp)).trans_eq ?_
        unfold g
        rw [sqrt_div (by norm_num), rpow_neg hp.le, ← sqrt_eq_rpow,div_eq_mul_inv]
      · unfold G
        rw [indicator_of_not_mem (show r ∉ Ioc (0:ℝ) 1 from fun hr => not_le.mpr hl hr.2),
          large hl.le,Nat.cast_one,log_one,sqrt_zero]
    unfold G
    rw [Space.H,if_neg hp,indicator_of_not_mem (show r ∉ Ioc (0:ℝ) 1 from fun hr => hp hr.1)]
  have hm : Integrable metric.H := hg.mono' metric.H_meas.aestronglyMeasurable
    (Eventually.of_forall fun r => by rw [Real.norm_eq_abs,abs_of_nonneg (metric.H_nonneg r)]; exact h r)
  refine ⟨hm,(integral_mono hm hg h).trans_eq ?_⟩
  unfold G g
  rw [integral_indicator measurableSet_Ioc,integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]
  ring

end Link
end Papers.SingleIndex
