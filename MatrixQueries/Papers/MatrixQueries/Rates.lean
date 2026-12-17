import Papers.MatrixQueries.Budget

open Real
namespace Papers.MatrixQueries.Sign.Adaptive
noncomputable section
variable {k r t : ℕ} [NeZero r] {ε δ : ℝ}

def logs (r t : ℕ) (δ : ℝ) :=
  1 + log (16/δ) + log t + log r + log ((r:ℝ)+1)

def divisor (t : ℕ) := ⌈exp t⌉₊
def sampleCount (t : ℕ) (L : ℝ) := ⌈2*exp t*(t*L)⌉₊
def rightCount (L ε : ℝ) := ⌈64*L/(ε/16)^2⌉₊
def leftCount (t : ℕ) (L ε : ℝ) := ⌈128*(t*L)/(ε/16)^2⌉₊

theorem ceiling_bounds (ht : 0 < t) {L : ℝ} (hL : 1 ≤ L) :
    divisor t ≤ (2:ℝ)*exp t ∧ 0 < sampleCount t L ∧
      log (sampleCount t L) ≤ 3*(t*L) := by
  have h : 0 < L := by linarith
  have e : 1 ≤ exp t := one_le_exp_iff.mpr (by positivity)
  have u := Nat.ceil_lt_add_one (exp_pos t).le
  refine ⟨by unfold divisor; linarith, Nat.ceil_pos.mpr (by positivity),?_⟩
  have upper : (sampleCount t L:ℝ) ≤ exp t*(2*(t*L)+1) := by
    unfold sampleCount
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*exp t*(t*L)),e]
  have y := log_le_log (Nat.cast_pos.mpr (show 0 < sampleCount t L from
    Nat.ceil_pos.mpr (by positivity))) upper
  rw [log_mul (by positivity) (by positivity),log_exp] at y
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 2*(t*L)+1),
    mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) t)]

/-- Sufficient for any r with rL ≥ log k, including r = t².
Choose t just above √(log k). -/
theorem optimized (hk : 0 < k) (he : 0 < ε) (hp : 0 < δ) (hu : δ ≤ 1)
    (ht : 0 < t) (hs : log k < (t:ℝ)^2) (hr : log k ≤ r*logs r t δ) :
    let L := logs r t δ
    let m := leftCount t L ε
    let n := rightCount L ε
    let q := sampleCount t L
    k < divisor t ^ t ∧ 0 < divisor t ∧ 0 < m ∧ 0 < n ∧ 0 < q ∧
    riskSum k r n q m t (divisor t) ε < δ ∧
    (m:ℝ)+t*n ≤ 192*t*L/(ε/16)^2+1+t := by
  intro L m n q
  have rr := NeZero.pos r
  have rp : (1:ℝ) ≤ r := by exact_mod_cast rr
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have a := log_nonneg (by rw [le_div_iff₀ hp]; linarith : 1 ≤ 16/δ)
  have b := log_nonneg tp
  have c := log_nonneg rp
  have g := log_nonneg (by linarith : 1 ≤ (r:ℝ)+1)
  have hL : 1 ≤ L := by unfold L logs; linarith
  have p : 0 < L := by linarith
  have aL : L ≤ t*L := by nlinarith
  have d : 0 < divisor t := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨up,pos,sz⟩ := ceiling_bounds ht hL
  have small : k < divisor t ^ t := by
    have e := (log_lt_iff_lt_exp (by positivity : 0 < (k:ℝ))).mp hs
    rw [sq,exp_nat_mul] at e
    exact_mod_cast e.trans_le (pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) t)
  have scale : log (16/δ * tests r t) ≤ t*L := by
    unfold tests
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    unfold L logs
    nlinarith [mul_le_mul_of_nonneg_right tp a,mul_le_mul_of_nonneg_right tp c,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t) b]
  refine ⟨small,d,Nat.ceil_pos.mpr (by positivity),Nat.ceil_pos.mpr (by positivity),pos,
    risk_sum hk he d pos ht hp ?_ ?_ ?_ ?_,?_⟩
  · apply le_trans _ (Nat.le_ceil _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show 4*((t:ℝ)*r)/(δ/4) = 16/δ*(t*r) by ring,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    unfold L logs
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg r))
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show 4*((t:ℝ)*k)/(δ/4) = 16/δ*(t*k) by ring,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    have l : log (16/δ)+log t ≤ L := by unfold L logs; linarith
    change log k ≤ r*L at hr
    nlinarith
  · have bound : log (4*tests r t/δ) ≤ t*L := by
      have h : 0 < tests r t := by unfold tests; positivity
      exact (log_le_log (by positivity) (by rw [div_mul_eq_mul_div]; gcongr; norm_num :
        4*tests r t/δ ≤ 16/δ*tests r t)).trans scale
    exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right up (by positivity)).trans (Nat.le_ceil _))
  · apply le_trans _ (Nat.le_ceil _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : 0 < tests r t := by unfold tests; positivity
    rw [show 4*(tests r t*q)/(δ/4) = 16/δ*tests r t*q by ring,
      log_mul (by positivity) (by unfold q; positivity)]
    unfold q
    linarith
  · have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ 128*(t*L)/(ε/16)^2)
    have y := Nat.ceil_lt_add_one (by positivity : 0 ≤ 64*L/(ε/16)^2)
    unfold m n leftCount rightCount
    exact (add_le_add x.le (mul_le_mul_of_nonneg_left y.le (Nat.cast_nonneg (α := ℝ) t))).trans_eq (by ring)

end
end Papers.MatrixQueries.Sign.Adaptive
