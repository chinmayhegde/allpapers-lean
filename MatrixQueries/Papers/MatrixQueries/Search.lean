import Papers.MatrixQueries.Grid
import Papers.MatrixQueries.Batches

open Finset Real
namespace Papers.MatrixQueries.Sign.Grid
noncomputable section
open scoped Classical
variable {ε O M : ℝ} {R : ℕ}

def top (ε K : ℝ) := ⌈log K/log (1+ε/12)⌉₊
def depth (R : ℕ) := ⌈log (R+1:ℝ)/log 2⌉₊

theorem top_ok {K : ℝ} (he : 0 < ε) (hk : 0 < K) :
    K ≤ (1+ε/12)^top ε K := by
  have h := (div_le_iff₀ (log_pos (show (1:ℝ) < 1+ε/12 by linarith))).mp
    (Nat.le_ceil (log K/log (1+ε/12)))
  rwa [← log_le_log_iff hk (by positivity),log_pow]

theorem depth_ok (R : ℕ) : R < 2^depth R := by
  have h := (div_le_iff₀ (log_pos (show (1:ℝ) < 2 by norm_num))).mp
    (Nat.le_ceil (log (R+1:ℝ)/log 2))
  have b : (R+1:ℝ) ≤ 2^depth R := by
    rwa [← log_le_log_iff (by positivity) (by positivity),log_pow]
  exact_mod_cast b

def accepts (ε M : ℝ) (S : ℕ → ℝ) (i : ℕ) := S i ≤ (3+ε/5)*level ε M i

/-- Deterministic reduction using exactly the accuracy hypotheses (15) and (16).
No monotonicity of the noisy tests is needed. -/
theorem reduction {K : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (ho : 0 ≤ O)
    (hk : 0 < K) (lo : O ≤ M) (hi : M ≤ K*O)
    (D S : ℕ → ℝ)
    (sk : ∀ i ≤ top ε K, (1-ε/24)*D i ≤ S i ∧ S i ≤ (1+ε/24)*D i)
    (alg : ∀ i ≤ top ε K, O ≤ level ε (M/K) i → D i ≤ (3+ε/24)*level ε (M/K) i) :
    let r := top ε K
    let test := accepts ε (M/K) S
    let i := locate test (depth r) 0 r
    i ≤ r ∧ D i ≤ (3+ε)*O ∧ ∃ k ≤ depth r + 1, Trace test 0 r i k := by
  intro r test i
  have passes (j) (hj : j ≤ r) (ok : O ≤ level ε (M/K) j) : test j := by
    refine (sk j hj).2.trans ((mul_le_mul_of_nonneg_left (alg j hj ok) (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (ho.trans ok)
  have last : O ≤ level ε (M/K) r := by
    have hm := ho.trans lo
    calc
      _ ≤ M := lo
      _ = K*(M/K) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (top_ok he hk) (by positivity)
  have start : level ε (M/K) 0 ≤ (1+ε/12)*O := by
    rw [level,pow_zero,one_mul]
    exact ((div_le_iff₀ hk).mpr (by linarith : M ≤ O*K)).trans (by nlinarith)
  obtain ⟨a,b,c,d⟩ := invariant test he passes (depth r) 0 r (Nat.zero_le _) le_rfl
    (by simpa using depth_ok r) start (passes r le_rfl last)
  refine ⟨a,?_,d⟩
  apply le_of_mul_le_mul_left _ (show 0 < 1-ε/24 by linarith)
  refine ((sk i a).1.trans b).trans ((mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ 3+ε/5)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) ho

variable {V I J Ω : Type} [Fintype V] [Fintype I] [Fintype Ω] [Nonempty Ω] {n : ℕ}

/-- The whole table of hypothetical outputs can share arbitrary randomness.
It is independent of the validation sketch. Only the visited indices are needed. -/
theorem validate (C : Ω → ℕ → I → V → ℝ) (R : ℕ) (hn : 0 < n)
    (he : 0 < ε) (hu : ε ≤ 1) :
    prob (fun p : Ω × (Fin n → V → Bool) =>
      ¬∀ i ≤ R, (1-ε/24)*error (C p.1 i) ≤ approx (C p.1 i) p.2 ∧
        approx (C p.1 i) p.2 ≤ (1+ε/24)*error (C p.1 i)) ≤
      ((R+1:ℕ):ℝ)*(2*risk n (ε/24)) := by
  let bad := fun ω i (r : Fin n → V → Bool) =>
    ¬((1-ε/24)*error (C ω i) ≤ approx (C ω i) r ∧ approx (C ω i) r ≤ (1+ε/24)*error (C ω i))
  have h (ω : Ω) : prob (fun r : Fin n → V → Bool => ¬∀ i ≤ R, (1-ε/24)*error (C ω i) ≤ approx (C ω i) r ∧
        approx (C ω i) r ≤ (1+ε/24)*error (C ω i)) ≤ ((R+1:ℕ):ℝ)*(2*risk n (ε/24)) := by
    refine (Sign.union (range (R+1)) (bad ω) _ ?_).trans ?_
    · intro r b
      push_neg at b
      obtain ⟨i,hi,v⟩ := b
      exact ⟨i,mem_range.mpr (by omega),fun g => (not_lt_of_ge g.2) (v g.1)⟩
    · simpa only [sum_const,card_range,nsmul_eq_mul] using
        sum_le_sum (s := range (R+1)) (fun i _ => sketch (C ω i) hn
          (by positivity : 0 < ε/24) (by linarith))
  unfold prob
  rw [av_pair (fun ω (r : Fin n → V → Bool) => bit (¬∀ i ≤ R, (1-ε/24)*error (C ω i) ≤ approx (C ω i) r ∧
        approx (C ω i) r ≤ (1+ε/24)*error (C ω i)))]
  exact (av_mono h).trans_eq (av_const _)

end
end Papers.MatrixQueries.Sign.Grid
