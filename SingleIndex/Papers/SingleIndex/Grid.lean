import Papers.SingleIndex.Interpolation
import Papers.SingleIndex.Restrictions

/-! The nonuniform interpolation (28). The estimate only uses positivity
of the grid spacings. It applies both below and above the transition
between the linear and the geometric grid. -/
open Real Set
noncomputable section
namespace Papers.SingleIndex.Spline

structure Grid (n : ℕ) where
  z : ℕ → ℝ
  zero : z 0 = 0
  inc : ∀ k, k < n → z k < z (k+1)

namespace Grid
variable {n : ℕ} (G : Grid n)

theorem segment (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ G.z n) :
    ∃ k : ℕ, k < n ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ mix (G.z k) (G.z (k+1)) t = r := by
  let P (k : ℕ) := r ≤ G.z (k+1)
  have h : ∃ k, P k := ⟨n-1, by unfold P; rwa [Nat.sub_add_cancel hn]⟩
  let k := Nat.find h
  have hk : k < n := by
    have hl : k ≤ n-1 := Nat.find_min' h (by unfold P; rwa [Nat.sub_add_cancel hn])
    omega
  have ha : G.z k ≤ r := by
    by_cases e : k = 0
    · rwa [e,G.zero]
    have hl : ¬ P (k-1) := Nat.find_min h (show k-1 < k by omega)
    unfold P at hl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hl
    exact (not_le.mp hl).le
  have hb : r ≤ G.z (k+1) := Nat.find_spec h
  have hp := sub_pos.mpr (G.inc k hk)
  refine ⟨k,hk,(r-G.z k)/(G.z (k+1)-G.z k),div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_one hp).mpr (by linarith),?_⟩
  unfold mix
  field_simp
  ring

def signed (x : ℝ) (k : ℕ) : Index n := clip n (if x < 0 then -(k:ℤ) else k)

def ordinate (u : Code n) (s a x : ℝ) (k : ℕ) :=
  s * max (G.z k) a * u.val (signed (n := n) x k)

/-- Here s = L η' and a = z_N. We only evaluate on the grid interval. -/
def value (hn : 0 < n) (u : Code n) (s a x : ℝ) :=
  if h : |x| ≤ G.z n then
    let h' := G.segment hn (abs_nonneg x) h
    let k := h'.choose
    let t := h'.choose_spec.2.choose
    mix (G.ordinate u s a x k) (G.ordinate u s a x (k+1)) t
  else 0

variable {s a M : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (ha : 0 ≤ a)

include hs ha in
theorem ordinate_le (u v : Code n) (x : ℝ) {k : ℕ} (hk : k ≤ n) :
    |G.ordinate u s a x k - G.ordinate v s a x k| ≤ s * (G.z k + a) * distance u v := by
  have hz : 0 ≤ G.z k := by
    induction k with
    | zero => exact G.zero.ge
    | succ k ih => exact (ih (by omega)).trans (G.inc _ hk).le
  unfold ordinate
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hs (le_max_of_le_right ha))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hs)
    (le_distance u v _) (abs_nonneg _) (by positivity)

include hs ha in
theorem interpolation_error (u v : Code n) {x : ℝ} (hx : |x| ≤ G.z n) :
    |G.value hn u s a x - G.value hn v s a x| ≤ s * (|x|+a) * distance u v := by
  let h := G.segment hn (abs_nonneg x) hx
  let k := h.choose
  let t := h.choose_spec.2.choose
  have hk : k < n := h.choose_spec.1
  have ht : 0 ≤ t ∧ t ≤ 1 ∧ mix (G.z k) (G.z (k+1)) t = |x| := h.choose_spec.2.choose_spec
  simp only [value,dif_pos hx]
  refine (contract ht.1 ht.2.1 (G.ordinate_le hs ha u v x hk.le)
    (G.ordinate_le hs ha u v x hk)).trans_eq ?_
  rw [← ht.2.2]
  unfold mix
  ring

variable {I : Type} [Nonempty I] (q : I → ℝ) (S : Finset I) [DecidableEq I]

def point (hn : 0 < n) (s a M : ℝ) (u v : Code n) (p : I × ℝ) :=
  if p.1 ∉ S ∧ |p.2| ≤ q p.1 * M then
    |G.value hn u s a p.2 - G.value hn v s a p.2| / q p.1 else 0

def large (hn : 0 < n) (s a M : ℝ) (u v : Code n) :=
  ⨆ p, G.point q S hn s a M u v p

variable (pos : ∀ i, 0 < q i) (hm : 0 ≤ M) (window : ∀ i, q i*M ≤ G.z n)
  (cut : ∀ i ∉ S, a ≤ q i*M)

include hs ha pos hm window cut in
omit [Nonempty I] in
theorem point_le (u v : Code n) (p : I × ℝ) :
    G.point q S hn s a M u v p ≤ 2*s*M*distance u v := by
  have hd : 0 ≤ distance u v := norm_nonneg _
  rcases p with ⟨i,x⟩
  simp only [point]
  split
  · next hx =>
      apply (div_le_iff₀ (pos i)).mpr
      refine (G.interpolation_error hn hs ha u v (hx.2.trans (window i))).trans ?_
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hx.2 (cut i hx.1)) hs) hd)
      exact le_of_eq (by ring)
  positivity

include hs ha pos hm window cut in
theorem large_le (u v : Code n) :
    G.large q S hn s a M u v ≤ 2*s*M*distance u v :=
  ciSup_le (G.point_le hn hs ha q S pos hm window cut u v)

/-- The unscaled terms are the large-row supremum and the discrete
term of Lemma 22. The values in the display on page 35 are reversed. -/
def rho (hn : 0 < n) (s a M A B : ℝ) (u v : Code n) :=
  A * G.large q S hn s a M u v +
    B * (by classical exact if G.value hn u s a = G.value hn v s a then (0:ℝ) else 1 : ℝ)

include hs ha pos hm window cut in
/-- Lemma 25, with A = LR ‖A_sample‖ and B = (LM)²√|S|. -/
theorem lemma25 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (u v : Code n) :
    G.rho q S hn s a M A B u v ≤ A*(2*s*M)*distance u v +
      B * (by classical exact if u = v then (0:ℝ) else 1 : ℝ) := by
  classical
  unfold rho
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.large_le hn hs ha q S pos hm window cut u v) hA
  apply mul_le_mul_of_nonneg_left _ hB
  split_ifs with h e <;> norm_num
  subst v
  exact (h rfl).elim

end Grid
end Papers.SingleIndex.Spline
