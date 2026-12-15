import Papers.MatrixQueries.Sketch
import Papers.Core

open scoped InnerProductSpace
namespace Papers.MatrixQueries
variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

/-- Algorithm 2 on the good sketch events (4), (7), (12). The minimax
choice is expressed by its universal comparison, avoiding any tie rule. -/
theorem accuracy (A best out : E) (C : Set E) (R : ι → E)
    (right : ι → E → F) (left : F → G) {ε M : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hm : 0 ≤ M)
    (survive : best ∈ C) (member : out ∈ C)
    (good : ∀ j, ‖right j A-right j best‖ ≤ (1+ε/12)*M)
    (sketch : ∀ j, (1-ε/16)*‖right j A-right j (R j)‖ ≤
      ‖left (right j A)-left (right j (R j))‖)
    (stop : ∀ j, ‖left (right j A)-left (right j (R j))‖ ≤ (1+ε/6)*M)
    (detect : ∀ B ∈ C, (3+ε)*M < ‖A-B‖ →
      ∃ j, (3+3*ε/4)*M < ‖right j A-right j B‖)
    (minimax : ∀ B ∈ C, ∀ t : ℝ, (∀ j, ‖right j (R j)-right j B‖ ≤ t) →
      ∀ j, ‖right j (R j)-right j out‖ ≤ t) :
    ‖A-out‖ ≤ (3+ε)*M := by
  have rep (j : ι) : ‖right j A-right j (R j)‖ ≤ (1+ε/4)*M := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-ε/16 by linarith)
    linarith only [sketch j,stop j,mul_nonneg (mul_nonneg he hm) (sub_nonneg.mpr he'),
      mul_nonneg he hm]
  have compare (j : ι) : ‖right j (R j)-right j best‖ ≤ (2+ε/2)*M := by
    have t := triangle (right j (R j)) (right j A) (right j best)
    rw [norm_sub_rev (right j (R j)) (right j A)] at t
    linarith only [t,rep j,good j,mul_nonneg he hm]
  apply le_of_not_gt
  intro bad
  obtain ⟨j,hj⟩ := detect out member bad
  linarith only [hj,rep j,minimax best survive _ compare j,
    triangle (right j A) (right j (R j)) (right j out)]

theorem survives {α : Type*} (c : ℕ → Finset α) (x : α) (accept : ℕ → α → Prop)
    [∀ i, DecidablePred (accept i)] (h : x ∈ c 0)
    (update : ∀ i, c (i+1) = (c i).filter (accept i))
    (pass : ∀ i, accept i x) (n : ℕ) : x ∈ c n := by
  induction n with
  | zero => exact h
  | succ i ih => rw [update]; exact Finset.mem_filter.mpr ⟨ih,pass i⟩

theorem termination {α : Type*} (c : ℕ → Finset α) (stop : ℕ → Prop)
    (x : α) (keep : ∀ i, x ∈ c i) (q n : ℕ) (large : (c 0).card < q^n)
    (shrink : ∀ i < n, ¬stop i → q*(c (i+1)).card ≤ (c i).card) :
    ∃ i < n, stop i := by
  by_contra! fail
  have aux (i : ℕ) (hi : i ≤ n) : q^i*(c i).card ≤ (c 0).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (shrink i hi (fail i hi))).trans (ih (by omega))
  have one : 1 ≤ (c n).card := Finset.card_pos.mpr ⟨_,keep n⟩
  have h := (Nat.mul_le_mul_left (q^n) one).trans (aux n le_rfl)
  rw [mul_one] at h; omega

theorem transcript_count {α : Type*} [DecidableEq α] (r t b : ℕ)
    (tests : (Fin t → Fin r) → Finset α) (bound : ∀ v, (tests v).card ≤ b) :
    (Finset.univ.biUnion tests).card ≤ r^t*b := by
  apply Finset.card_biUnion_le.trans
  simpa [Fintype.card_fun] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
end Papers.MatrixQueries

open MeasureTheory Real Finset Papers.Graph Papers.Graph.Normal Papers.Embedding
open scoped ENNReal
namespace Papers.MatrixQueries
noncomputable section
variable {V I J : Type} [Fintype V] [Fintype I] {n : ℕ}
    {P : Finset J} (B : J → I → Vec V)

/-- The only input dependent on the unknown matrix is the table Y of
its n right products. Ties in the finite minimization are arbitrary. -/
def chooseCandidate (hp : P.Nonempty) (r : Fin n → V → ℝ) (Y : I → Vec (Fin n)) :=
  (P.exists_min_image (fun j => frob (fun i => Y i - matrix r (B j i))) hp).choose

theorem claim1 (A : I → Vec V) (hp : P.Nonempty) (hn : 0 < n)
    {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (size : 512 * log ((P.card:ℝ)*2/δ)/ε^2 ≤ n) :
    iid V n {r | ¬(let u := chooseCandidate B hp r (fun i => matrix r (A i))
      u ∈ P ∧ ∀ j ∈ P, √(frob (A-B u)) ≤ (1+ε)*√(frob (A-B j)))} ≤ ENNReal.ofReal δ := by
  have sz : 128 * log ((P.card:ℝ)*40000^0*2/δ)/(ε/2)^2 ≤ n := by
    rw [pow_zero,mul_one]
    convert size using 1; ring
  have lim := threshold hd (by positivity) sz
  simp only [risk,pow_zero,Nat.cast_one,one_mul,show ε/2/2 = ε/4 by ring] at lim
  apply le_trans _ lim
  rw [← nsmul_eq_mul,← Finset.sum_const]
  let valid := fun j r => (1-ε/4)*frob (A-B j) ≤ score (n := n) r (A-B j) ∧
    score r (A-B j) ≤ (1+ε/4)*frob (A-B j)
  apply combine P valid _ (fun j _ => sketch hn _ (by positivity) (by linarith))
  intro r ok
  let u := chooseCandidate B hp r (fun i => matrix r (A i))
  obtain ⟨mem,minim⟩ := (P.exists_min_image
    (fun j => frob (fun i => matrix r (A i)-matrix r (B j i))) hp).choose_spec
  refine ⟨mem,fun j hj => ?_⟩
  have best : score r (A-B u) ≤ score r (A-B j) := by
    simp only [score,Pi.sub_apply,map_sub]
    exact minim j hj
  have b := (ok u mem).1.trans (best.trans (ok j hj).2)
  have pos : 0 ≤ frob (A-B j) := sum_nonneg (fun _ _ => sq_nonneg _)
  have factor : 1+ε/4 ≤ (1-ε/4)*(1+ε)^2 := by
    linarith only [he,sq_nonneg ε,mul_nonneg (sub_nonneg.mpr he') (sq_nonneg ε)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt pos]
  apply le_of_mul_le_mul_left _ (show 0 < 1-ε/4 by linarith)
  rw [← mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_right factor pos)
end
end Papers.MatrixQueries
