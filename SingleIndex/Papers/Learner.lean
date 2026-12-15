import Papers.Sampling
open Finset Real
open scoped Classical
namespace Papers.Learner
open Sampling
noncomputable section
variable {I W T : Type*} [Fintype I] [Fintype T] {m : ℕ}
def cost (a b : I → ℝ) := ∑ i, (a i - b i)^2
def sketch (p : I → ℝ) (s : Fin m → I) (a b : I → ℝ) :=
  estimate p (fun i => (a i - b i)^2) s

theorem tri (a b c : I → ℝ) : cost a b ≤ 2*cost a c + 2*cost b c := by
  unfold cost
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (a i + b i - 2*c i)]

omit [Fintype I] in
theorem stri {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (s : Fin m → I) (a b c : I → ℝ) :
    sketch p s a b ≤ 2*sketch p s a c + 2*sketch p s b c := by
  unfold sketch estimate
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_sum,mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (hp _)
  dsimp
  nlinarith [sq_nonneg (a (s j) + b (s j) - 2*c (s j))]

/-- Data-dependent choice from an arbitrary class. Only the comparator and
the finite comparison set are fixed before sampling. The cover may be
deterministic, or a singleton witness per hypothesis in a finite class. -/
theorem erm_on (p : I → ℝ) (f : W → I → ℝ) (y : I → ℝ) (ρ : W → ℝ) (u : W)
    (v : (Fin m → I) → W) (t : T → W) {d ε : ℝ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : ∀ w, 0 ≤ ρ w)
    (lev : ∀ j i, (f (t j) i-f u i)^2 ≤ p i*d*(2*ρ (t j)+2*ρ u))
    (lip : ∀ j, cost (f (t j)) (f u) ≤ 2*ρ (t j)+2*ρ u)
    (optimal : ∀ s, sketch p s (f (v s)) y + ε*ρ (v s) ≤ sketch p s (f u) y + ε*ρ u)
    (good : (Fin m → I) → Prop)
    (near : ∀ (s : Fin m → I), good s → ∀ w, ε*ρ w ≤ 1000*cost (f u) y + ε*ρ u →
      ∃ j, ε*ρ (t j) ≤ 1000*cost (f u) y + ε*ρ u ∧
        cost (f w) (f (t j)) ≤ 1000*cost (f u) y + ε*ρ u ∧
        sketch p s (f (t j)) (f w) ≤ 1000*cost (f u) y + ε*ρ u) :
    (∑ s : Fin m → I, if 46004*cost (f u) y + 46*ε*ρ u < cost (f (v s)) y
      then mass p s else 0) ≤ 1/1000 +
      Fintype.card T * (2*exp (-(m:ℝ)*(ε/4)^2/(3*d))) + (∑ s, if good s then 0 else mass p s) := by
  let L := fun j i => (f (t j) i-f u i)^2
  let R := fun j => 2*ρ (t j)+2*ρ u
  have a := markov p (fun i => (f u i-y i)^2) hm hp total (fun _ => sq_nonneg _)
  have b := simultaneous p L R hm hp total hd (fun _ _ => sq_nonneg _) lev lip
    (show 0 < ε/4 by positivity) (by linarith)
  apply le_trans _ (add_le_add (add_le_add a b) le_rfl)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have mm : 0 ≤ mass p s := prod_nonneg (fun _ _ => hp _)
  by_cases g : good s
  swap
  · rw [if_neg g]
    split_ifs <;> linarith only [mm]
  rw [if_pos g,add_zero]
  split_ifs with bad c e e c e e <;> try linarith only [mm]
  have cmp : sketch p s (f u) y ≤ 1000*cost (f u) y := le_of_not_gt c
  have pos : 0 ≤ sketch p s (f (v s)) y :=
    div_nonneg (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp _)) (by positivity)
  have h := optimal s
  have loc : ε*ρ (v s) ≤ 1000*cost (f u) y + ε*ρ u := by linarith
  obtain ⟨j,r,r₁,r₂⟩ := near s g _ loc
  have emb := (abs_le.mp (le_of_not_gt (not_exists.mp e j))).1
  change -(ε/4*(2*ρ (t j)+2*ρ u)) ≤ sketch p s (f (t j)) (f u)-cost (f (t j)) (f u) at emb
  have nn : 0 ≤ cost (f u) y := sum_nonneg fun _ _ => sq_nonneg _
  exfalso
  linarith only [bad,cmp,h,mul_nonneg he.le (hr u),r,r₁,r₂,emb,nn,mul_nonneg he.le (hr (v s)),
    tri (f (v s)) y (f (t j)),tri y (f (t j)) (f u),
    stri hp s (f (t j)) (f u) (f (v s)),stri hp s (f u) (f (v s)) y,
    show cost y (f u) = cost (f u) y from sum_congr rfl (fun i _ => by ring)]

theorem erm (p : I → ℝ) (f : W → I → ℝ) (y : I → ℝ) (ρ : W → ℝ) (u : W)
    (v : (Fin m → I) → W) (t : T → W) {d ε : ℝ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : ∀ w, 0 ≤ ρ w)
    (lev : ∀ j i, (f (t j) i-f u i)^2 ≤ p i*d*(2*ρ (t j)+2*ρ u))
    (lip : ∀ j, cost (f (t j)) (f u) ≤ 2*ρ (t j)+2*ρ u)
    (optimal : ∀ s, sketch p s (f (v s)) y + ε*ρ (v s) ≤ sketch p s (f u) y + ε*ρ u)
    (near : ∀ (s : Fin m → I) w, ε*ρ w ≤ 1000*cost (f u) y + ε*ρ u →
      ∃ j, ε*ρ (t j) ≤ 1000*cost (f u) y + ε*ρ u ∧
        cost (f w) (f (t j)) ≤ 1000*cost (f u) y + ε*ρ u ∧
        sketch p s (f (t j)) (f w) ≤ 1000*cost (f u) y + ε*ρ u) :
    (∑ s : Fin m → I, if 46004*cost (f u) y + 46*ε*ρ u < cost (f (v s)) y
      then mass p s else 0) ≤ 1/1000 +
      Fintype.card T * (2*exp (-(m:ℝ)*(ε/4)^2/(3*d))) := by
  simpa using erm_on p f y ρ u v t hm hp total hd he he' hr lev lip optimal
    (fun _ => True) (fun s _ => near s)
end
end Papers.Learner
