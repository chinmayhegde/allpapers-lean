import Papers.ApproxModels.Sampling
import Mathlib.NumberTheory.Harmonic.Bounds

open Real Finset
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w : ℕ} {B : ℝ}

theorem harmonic_bound (s : ℕ) : (⌈harmonicSum s⌉₊:ℝ) ≤ 2 + log s := by
  have eq : harmonicSum s = harmonic s := by
    simp [harmonicSum, harmonic,one_div]
    exact Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)⁻¹) s
  have pos : 0 ≤ harmonicSum s := sum_nonneg fun _ _ => by positivity
  linarith [Nat.ceil_lt_add_one pos,harmonic_le_one_add_log s]

def budgetCap (s : ℕ) (B : ℝ) := (2 + log ((s:ℝ)+s))*(3*B)

def entropy (s h w : ℕ) (D : ℝ) :=
  let k := (s:ℝ)*((w:ℝ)+1)
  s*(1+log ((h:ℝ)/s)) + k*(1+log (1+(⌈D⌉₊:ℝ)/k)+log 2)

theorem positive_size (cap : s ≤ h) (w : ℕ) (B : ℝ) : 0 < sizes s h w B :=
  Nat.mul_pos (Nat.choose_pos cap)
    (Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity))

theorem size_log (hs : 0 < s) (cap : s ≤ h) (w : ℕ) {D : ℝ} (hd : B ≤ D) :
    log (sizes s h w B) ≤ entropy s h w D := by
  have b := encoding_log hs cap w ⌈D⌉₊ (sizes s h w B)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose _
      (Nat.add_le_add_left (Nat.ceil_mono hd) _))))
  simpa [entropy] using b

theorem twice (hs : 0 < s) (cap : s ≤ h) (w : ℕ) (D : ℝ) :
    entropy (s+s) h w D ≤ 2*entropy s h w D := by
  have p : 0 < (s:ℝ) := by positivity
  have q : 0 < (h:ℝ) := by exact_mod_cast hs.trans_le cap
  let k := (s:ℝ)*((w:ℝ)+1)
  have hk : 0 < k := by unfold k; positivity
  have a := log_le_log (by positivity : 0 < (h:ℝ)/(s+s:ℝ))
    (div_le_div_of_nonneg_left q.le p (by linarith : (s:ℝ) ≤ s+s))
  have b := log_le_log (by positivity : 0 < 1+(⌈D⌉₊:ℝ)/(k+k))
    (add_le_add_left (div_le_div_of_nonneg_left (Nat.cast_nonneg ⌈D⌉₊) hk
      (by linarith : k ≤ k+k)) 1)
  unfold entropy
  simp only [Nat.cast_add,add_mul]
  unfold k at b hk
  linarith only [mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_left b hk.le]

/-- Logarithmic sufficient row count for the exact threshold in theorem37.
Includes the aspect-ratio term, the failure probability and small budgets. -/
theorem row_bound (hs : 0 < s) (cap : s+s ≤ h) (hb : 0 ≤ B) (w : ℕ) {ε : ℝ}
    (he : 0 < ε) :
    128 * log ((coverCount s h w B:ℝ)*40000^(dimBound s w)*2 / ε) / (1/100)^2 ≤
    128 * ((2+2*(times:ℝ))*entropy s h w (budgetCap s B) +
      dimBound s w * log 40000 + log (2/ε)) / (1/100)^2 := by
  have sc : s ≤ h := by omega
  have hs' : 0 < (s:ℝ) := by positivity
  have hn : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hi : 2*B ≤ budgetCap s B := by
    have l := log_nonneg (by linarith : 1 ≤ (s:ℝ)+s)
    unfold budgetCap
    nlinarith
  have hj : inflation s B ≤ budgetCap s B := by
    have b := harmonic_bound (s+s)
    rw [Nat.cast_add] at b
    exact mul_le_mul_of_nonneg_right b (by positivity)
  have a := size_log hs sc w (show B ≤ budgetCap s B by linarith)
  have b := size_log hs sc w hi
  have c := (size_log (by omega : 0 < s+s) cap w hj).trans (twice hs sc w _)
  have p := positive_size sc w B
  have q := positive_size sc w (2*B)
  have r := positive_size cap w (inflation s B)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_div_assoc,coverCount,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  linarith only [a,b,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg times)]

end
end Papers.ApproxModels.EMD
