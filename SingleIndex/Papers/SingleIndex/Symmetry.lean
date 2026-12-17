import Papers.Sampling
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! Symmetrization for arbitrary uniformly bounded classes and iid draws
from a finite law. Expectations use the same product masses as Sampling. -/
open Finset
noncomputable section
namespace Papers.SingleIndex.Symmetry
open Sampling
variable {I W : Type} [Fintype I] [Nonempty W] {m : ℕ}
abbrev Sample (m : ℕ) (I : Type) := Fin m → I

def exchange (b : Fin m → Bool) (st : Sample m I × Sample m I) :=
  (fun i => if b i then st.1 i else st.2 i, fun i => if b i then st.2 i else st.1 i)

def swapAt (b : Fin m → Bool) : Sample m I × Sample m I ≃ Sample m I × Sample m I where
  toFun := exchange b
  invFun := exchange b
  left_inv z := by ext i <;> simp [exchange] <;> split <;> simp_all
  right_inv z := by ext i <;> simp [exchange] <;> split <;> simp_all

omit [Fintype I] in
theorem preserved (p : I → ℝ) (b : Fin m → Bool) (z : Sample m I × Sample m I) :
    mass p (exchange b z).1 * mass p (exchange b z).2 = mass p z.1 * mass p z.2 := by
  unfold mass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases h : b i <;> simp [exchange,h,mul_comm]

def ε (b : Bool) : ℝ := if b then 1 else -1
def total (f : W → I → ℝ) (s : Sample m I) (w : W) := ∑ j, f w (s j)
def signed (f : W → I → ℝ) (s : Sample m I) (b : Fin m → Bool) (w : W) :=
  ∑ j, ε (b j) * f w (s j)
def rad (f : W → I → ℝ) (s : Sample m I) (b : Fin m → Bool) :=
  ⨆ w, |signed f s b w|
def ghost (f : W → I → ℝ) (s t : Sample m I) := ⨆ w, |total f s w - total f t w|
def deviation (p : I → ℝ) (f : W → I → ℝ) (s : Sample m I) :=
  ⨆ w, |total f s w - m * ∑ i, p i * f w i|

variable {p : I → ℝ} {f : W → I → ℝ} {M : ℝ}

omit [Fintype I] [Nonempty W] in
theorem bounded (hf : ∀ w i, |f w i| ≤ M) (s : Sample m I) (w : W) :
    |total f s w| ≤ m*M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun j _ => hf w (s j))

omit [Fintype I] [Nonempty W] in
theorem rad_le (hf : ∀ w i, |f w i| ≤ M) (s : Sample m I) (b : Fin m → Bool) (w : W) :
    |signed f s b w| ≤ rad f s b := by
  refine le_ciSup (f := fun x => |signed f s b x|) ?_ w
  refine ⟨m*M, ?_⟩
  rintro _ ⟨x,rfl⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j : Fin m) (_ : j ∈ univ) : |ε (b j)*f x (s j)| ≤ M := by
    cases he : b j <;> simpa [ε] using hf x (s j)
  simpa using sum_le_sum h

omit [Fintype I] [Nonempty W] in
theorem ghost_le (hf : ∀ w i, |f w i| ≤ M) (s t : Sample m I) (w : W) :
    |total f s w - total f t w| ≤ ghost f s t := by
  refine le_ciSup (f := fun x => |total f s x - total f t x|) ?_ w
  refine ⟨m*M + m*M, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact (abs_sub _ _).trans (add_le_add (bounded hf s x) (bounded hf t x))

theorem max_nonneg (g : W → ℝ) : 0 ≤ ⨆ w, |g w| := by
  by_cases h : BddAbove (Set.range fun w => |g w|)
  · obtain ⟨w⟩ := ‹Nonempty W›
    exact (abs_nonneg _).trans (le_ciSup h w)
  exact (Real.iSup_of_not_bddAbove h).ge

theorem ghost_jensen (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hf : ∀ w i, |f w i| ≤ M) (s : Sample m I) (l : ℕ) :
    deviation p f s ^ l ≤ ∑ t : Sample m I, mass p t * ghost f s t ^ l := by
  have hmass (t : Sample m I) (_ : t ∈ univ) : 0 ≤ mass p t :=
    prod_nonneg (fun _ _ => hp _)
  have hnorm := Sampling.normalized (m := m) ht
  have h : deviation p f s ≤ ∑ t : Sample m I, mass p t * ghost f s t := by
    apply ciSup_le
    intro w
    have he : (∑ t : Sample m I, mass p t * total f t w) = m * ∑ i, p i * f w i := by
      simp only [total,mul_sum]
      rw [sum_comm]
      simp_rw [Sampling.marginal p (f w) ht]
      simp [mul_sum]
    rw [← he, ← one_mul (total f s w), ← hnorm, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht' => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (hmass t ht')]
    exact mul_le_mul_of_nonneg_left (ghost_le hf s t w) (hmass t ht')
  refine (pow_le_pow_left₀ (max_nonneg _) h l).trans ?_
  simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) l).map_sum_le
    (p := ghost f s) hmass hnorm (fun t _ => show 0 ≤ ghost f s t from max_nonneg _)

omit [Fintype I] in
theorem exchanged (hf : ∀ w i, |f w i| ≤ M) (z : Sample m I × Sample m I)
    (b : Fin m → Bool) :
    ghost f (exchange b z).1 (exchange b z).2 ≤ rad f z.1 b + rad f z.2 b := by
  apply ciSup_le
  intro w
  have he : total f (exchange b z).1 w - total f (exchange b z).2 w =
      signed f z.1 b w - signed f z.2 b w := by
    unfold total signed
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases h : b i <;> simp [exchange,h,ε]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (rad_le hf _ _ w) (rad_le hf _ _ w))

theorem pair_average (ht : ∑ i, p i = 1) (g : Sample m I → ℝ) :
    ∑ z : Sample m I × Sample m I, (mass p z.1 * mass p z.2) * (g z.1 + g z.2) =
      2 * ∑ s, mass p s * g s := by
  have hn := Sampling.normalized (m := m) ht
  rw [Fintype.sum_prod_type]
  simp only [mul_add, sum_add_distrib]
  rw [two_mul]
  congr 1
  · apply sum_congr rfl
    intro s _
    simp_rw [mul_right_comm (mass p s) _ (g s), ← mul_sum, hn, mul_one]
  · simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hn, one_mul]

theorem symm_fixed (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hf : ∀ w i, |f w i| ≤ M) {l : ℕ} (hl : 0 < l) (b : Fin m → Bool) :
    ∑ s : Sample m I, mass p s * deviation p f s ^ l ≤
      2^l * ∑ s : Sample m I, mass p s * rad f s b ^ l := by
  let G (z : Sample m I × Sample m I) :=
    mass p z.1 * mass p z.2 * ghost f z.1 z.2 ^ l
  let g (s : Sample m I) := rad f s b ^ l
  have hn (s : Sample m I) : 0 ≤ mass p s := prod_nonneg fun _ _ => hp _
  have he : (2:ℝ)^(l-1) * 2 = 2^l := by
    rw [← pow_succ, Nat.sub_add_cancel hl]
  calc
    _ ≤ ∑ z, G z := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro s _
      simpa only [G,mul_sum,mul_assoc] using
        mul_le_mul_of_nonneg_left (ghost_jensen hp ht hf s l) (hn s)
    _ = ∑ z, G (swapAt b z) := ((swapAt b).sum_comp G).symm
    _ ≤ 2^(l-1) * ∑ z : Sample m I × Sample m I,
          (mass p z.1 * mass p z.2) * (g z.1 + g z.2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      change mass p (exchange b z).1 * mass p (exchange b z).2 *
        ghost f (exchange b z).1 (exchange b z).2 ^ l ≤ _
      rw [preserved, mul_left_comm ((2:ℝ)^(l-1))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hn _) (hn _))
      exact (pow_le_pow_left₀ (max_nonneg _) (exchanged hf z b) l).trans
        (add_pow_le (max_nonneg _) (max_nonneg _) l)
    _ = _ := by rw [pair_average ht,← mul_assoc,he]

def fair (_ : Bool) : ℝ := 1/2

/-- Lemma 18. Use f w i equal to the squared response difference divided
by m pᵢ. W may be the entire product of two balls, with no finite net. -/
theorem lemma18 (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hf : ∀ w i, |f w i| ≤ M) {l : ℕ} (hl : 0 < l) (m : ℕ) :
    ∑ s : Sample m I, mass p s * deviation p f s ^ l ≤
      2^l * ∑ b : Fin m → Bool, mass fair b * ∑ s : Sample m I, mass p s * rad f s b ^ l := by
  have hn := Sampling.normalized (m := m) (p := fair) (by norm_num [Fintype.sum_bool,fair])
  let C := ∑ s : Sample m I, mass p s * deviation p f s ^ l
  calc
    _ = ∑ b : Fin m → Bool, mass fair b * C := by rw [← sum_mul, hn, one_mul]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro b _
      rw [mul_left_comm ((2:ℝ)^l)]
      exact mul_le_mul_of_nonneg_left (symm_fixed hp ht hf hl b)
        (prod_nonneg fun _ _ => by norm_num [fair])

end Papers.SingleIndex.Symmetry
