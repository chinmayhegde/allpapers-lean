import Papers.ApproxModels.Boost

open scoped InnerProductSpace
open Real Papers.Graph
namespace Papers.ApproxModels
noncomputable section
variable {ι F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M N L : Family ι} {H T : Vec ι → Finset ι} {A : Vec ι →ₗ[ℝ] F}
  {x old : Vec ι} {c d δ : ℝ}

def gamma (d δ : ℝ) := (√(1-(1/(1+d)-δ)^2)+δ)/(1-δ)
def count (c g : ℝ) := ⌈log (1-g^2)/log (1-c^2)⌉₊ + 1
def improved (c g : ℝ) := √(1-(1-c^2)^(count c g))

theorem strict_gain {g : ℝ} (hc : 0 < c) (hu : c < 1) (hg : 0 ≤ g) (hb : g < 1) :
    g < improved c g ∧ improved c g < 1 := by
  have h : 0 < 1-c^2 := by nlinarith
  have l := log_neg h (show 1-c^2 < 1 by nlinarith)
  have j : 0 < 1-g^2 := by nlinarith
  have bound : log (1-g^2)/log (1-c^2) < (count c g : ℝ) := by
    unfold count
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (by linarith)
  rw [div_lt_iff_of_neg l,← log_pow,log_lt_log_iff (by positivity) j] at bound
  constructor
  · rw [improved,lt_sqrt hg]; linarith
  · rw [improved,sqrt_lt' zero_lt_one]
    linarith [pow_pos h (count c g)]

theorem threshold (hd : 0 ≤ δ) (ht : 1 ≤ d) (hs : δ < 1/(1+d))
    (hc : gamma d δ < c) (hu : c < 1) :
    0 < capture c δ ∧ capture c δ < 1 ∧ 0 < rate c d δ ∧ rate c d δ < 1 := by
  have l : 1/(1+d) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have p : 0 < 1-δ := by linarith
  rw [gamma,div_lt_iff₀ p] at hc
  have a : √(1-(1/(1+d)-δ)^2) < capture c δ := by unfold capture;linarith
  have b := (sqrt_nonneg _).trans_lt a
  have k : capture c δ < 1 := by unfold capture; nlinarith
  have q := (unit_loss b.le k).1
  refine ⟨b,k,by unfold rate; positivity,?_⟩
  have u : loss c δ < 1/(1+d)-δ := by
    rw [loss,sqrt_lt' (sub_pos.mpr hs)]
    have t := sq_sqrt (show 0 ≤ 1-(1/(1+d)-δ)^2 by nlinarith)
    linarith only [t,pow_lt_pow_left₀ a (sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)]
  rw [rate,mul_comm,← lt_div_iff₀ (by linarith : 0 < 1+d)]
  linarith

theorem corollary19 (hx : allowed M x) (hh : selector (joins N M) L c H)
    (ht : truncator M N d T) (e : F) (he : 0 < ‖e‖)
    (hd : 0 ≤ δ) (hc : 0 < c) (hu : c < 1) (ht' : 1 ≤ d) (hδ : δ < 1)
    (hg : gamma d δ < 1)
    (rip : isometry A (joins (joins M N) (unions L (count c (gamma d δ)))) δ) :
    let t := count c (gamma d δ)
    let a := improved c (gamma d δ)
    let r := rate a d δ
    0 < r ∧ r < 1 ∧
    ‖x-ihtRun A (A x+e) (fun b => boost H b t) T (rounds ‖x‖ ‖e‖ r + 1)‖ ≤
      (1+beta a d δ/(1-r))*‖e‖ := by
  intro t a r
  have h : 1/(1+d) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hs : δ < 1/(1+d) := by
    by_contra! hn
    have z : 0 < 1/(1+d) := by positivity
    have a := hg
    rw [gamma,div_lt_iff₀ (by linarith)] at a
    have l : 1-δ ≤ √(1-(1/(1+d)-δ)^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg (show 0 ≤ 2*δ-1/(1+d) by linarith) z.le]
    linarith
  have g : 0 ≤ gamma d δ := div_nonneg (by positivity) (by linarith)
  obtain ⟨low,up⟩ := strict_gain hc hu g hg
  obtain ⟨_,hb,hp,hr⟩ := threshold hd ht' hs low up
  exact ⟨hp,hr,recovery rip hx (boost_two hh hc hu.le t) ht e he hd (g.trans low.le)
    (by linarith) hb hp hr _ (Nat.le_succ _)⟩

end
end Papers.ApproxModels
