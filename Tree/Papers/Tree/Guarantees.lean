import Papers.Tree.Greedy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Papers.Tree.Head
open Finset
variable {d a k h q b : ℕ} {T S H : Nodes d}

def Model (T : Nodes d) (k : ℕ) (U : Nodes d) :=
  U ⊆ T ∧ Rooted [] U ∧ U.card = k

def Plus (T : Nodes d) (k : ℕ) (U : Nodes d) :=
  ∃ W, Model T k W ∧ U ⊆ W

theorem plus (ambient : Rooted [] T) (root : Rooted [] H) (sub : H ⊆ T) (size : H.card ≤ b) :
    Plus T (min b T.card) H := by
  obtain ⟨U,hu,ut,⟨r,c⟩,eq⟩ := pad ambient ⟨_,root⟩ sub
    (le_min size (card_le_card sub)) (min_le_right _ _)
  have e := (c.below _ (hu root.root)).eq_of_length_le (Nat.zero_le _)
  subst r
  exact ⟨U,⟨ut,c,eq⟩,hu⟩

theorem impossible_budget (over : T.card < b) : ¬ Plus T b H := by
  rintro ⟨W,⟨wt,_,rfl⟩,_⟩
  exact (not_le_of_gt over) (card_le_card wt)

def power (x : Vertex d → ℝ) (p : ℝ) (v : Vertex d) := |x v| ^ p
def lp (x : Vertex d → ℝ) (p : ℝ) (S : Nodes d) :=
  mass (power x p) S ^ (1/p)

/-- Comparison with every feasible support, hence also any maximizer.
The run performs the ceiling number of exact residual maximizations. -/
theorem theorem1 (ambient : Rooted [] T) (height : ∀ v ∈ T, List.length v ≤ h)
    (hd : 0 < d) (ha : 0 < a) (hk : 0 < k) (x : Vertex d → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (run : Run T (d*a) (power x p) (rounds k a) H) :
    Plus T (min (rounds k a * (d*a+h)) T.card) H ∧
    ∀ S, Model T k S → (1/4:ℝ)^(1/p)*lp x p S ≤ lp x p H := by
  have pos : 0 < rounds k a := by
    have e := (round_bounds (k := k) ha).1
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at e
    omega
  obtain ⟨sub,c,r⟩ := shape ambient height run
  refine ⟨plus ambient (r pos) sub c,?_⟩
  rintro S ⟨st,hs,size⟩
  have cut := lemma1 hd ha (show Connected S from ⟨_,hs⟩)
  rw [size] at cut
  have hw : ∀ v, 0 ≤ power x p v := fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have g := half ambient hw run cut st
  have l : 0 ≤ mass (power x p) S := sum_nonneg (fun v _ => hw v)
  unfold lp
  rw [← Real.mul_rpow (by norm_num) l]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (div_nonneg zero_le_one (by linarith))

theorem corollary1 (ambient : Rooted [] T) (height : ∀ v ∈ T, List.length v ≤ a)
    (hd : 0 < d) (ha : 0 < a) (hk : a ≤ k) (x : Vertex d → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (run : Run T (d*a) (power x p) (rounds k a) H) :
    Plus T (min (k*(2*d+2)) T.card) H ∧
    ∀ S, Model T k S → (1/4:ℝ)^(1/p)*lp x p S ≤ lp x p H := by
  have t := theorem1 ambient height hd ha (ha.trans_le hk) x hp run
  have u : rounds k a * a ≤ 2*k := by have := (round_bounds (k := k) ha).2; omega
  obtain ⟨sub,c,r⟩ := shape ambient height run
  have pos : 0 < rounds k a := by
    have e := (round_bounds (k := k) ha).1
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at e
    omega
  refine ⟨plus ambient (r pos) sub (c.trans ?_),t.2⟩
  nlinarith only [Nat.mul_le_mul_right (d+1) u]

/-- Charge ETP, heap extraction and all affected DP/heap updates in
abstract units. These charges are input costs, not a verified heap. -/
def work (n k d a h : ℕ) :=
  n*d^2*a + rounds k a * (h + (d*a+h)*((d*a)^2+h))

theorem theorem4 (n d h : ℕ) (ha : 0 < a) (hk : a ≤ k) (hd : 0 < d) :
    a * work n k d a h ≤
      a*(n*d^2*a) + 4*k*(d*a+h)*((d*a)^2+h) := by
  have u : a * rounds k a ≤ 2*k := by
    rw [mul_comm]; have := (round_bounds (k := k) ha).2; omega
  have v : h ≤ (d*a+h)*((d*a)^2+h) := by
    have h1 : 1 ≤ d*a+h := by have := Nat.mul_pos hd ha; omega
    exact (show h ≤ (d*a)^2+h by omega).trans (Nat.le_mul_of_pos_left _ h1)
  unfold work
  rw [mul_add,← mul_assoc]
  apply Nat.add_le_add_left
  nlinarith only [Nat.mul_le_mul u (show h + (d*a+h)*((d*a)^2+h) ≤
    2*((d*a+h)*((d*a)^2+h)) by omega)]

/-- At a = ceiling log base d of n this gives the stated fixed-degree
order under the abstract update charges. -/
theorem cost_specialized (n : ℕ) (ha : 0 < a) (hk : a ≤ k) (hd : 0 < d) :
    work n k d a a ≤ n*d^2*a + 4*k*(d+1)*(d^2+1)*a^2 := by
  apply Nat.le_of_mul_le_mul_left _ ha
  apply (theorem4 n d a ha hk hd).trans
  have e : a ≤ a^2 := by nlinarith
  have z := Nat.mul_le_mul_left (4*k*(d*a+a)) (Nat.add_le_add_left e ((d*a)^2))
  nlinarith only [z]

/-- Small perfect binary tree, k=2 and a=2. Both the requested width 4
and the stated output budget 6 exceed the three available addresses. -/
def three : Nodes 2 := {[],[0],[1]}

theorem overflow (H : Nodes 2) :
    three.card = 3 ∧ three.card < 2*2 ∧ ¬ Plus three (rounds 2 2*(2*2+2)) H := by
  have c : three.card = 3 := by decide
  exact ⟨c,by omega,impossible_budget (by rw [c]; decide)⟩

end Papers.Tree.Head
