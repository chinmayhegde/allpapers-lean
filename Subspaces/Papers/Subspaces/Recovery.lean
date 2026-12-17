import Papers.Subspaces.Iteration

open Real
namespace Papers.Subspaces
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {M N L : Model E} {H T : E → Submodule ℝ E} {A : E →ₗ[ℝ] F}
  {x : E} {c d δ : ℝ}

theorem trajectory (hx : Fits M x) (e : F)
    (hh : Head (together M N) L c H) (ht : Tail M N d T)
    (rip : ModelRIP A (together (together M N) L) δ)
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (ht' : 0 ≤ d) (ha : 0 ≤ capture c δ)
    (hb : capture c δ < 1) (hr : contraction c d δ < 1) (n : ℕ) :
    let r := contraction c d δ
    ‖x-iterate A (A x+e) H T n‖ ≤
      r^n*‖x‖ + (1-r^n)*(amplification c d δ*‖e‖/(1-r)) := by
  intro r
  let a := iterate A (A x+e) H T
  have hr' : 0 ≤ r := by unfold r contraction loss; positivity
  have init : ‖x-a 0‖ = ‖x‖ := by simp [a,iterate]
  rw [← init]
  apply iterate_bound (fun i => ‖x-a i‖) _ _ hr' _ n
  intro i
  rw [mul_div_cancel₀ _ (sub_pos.mpr hr).ne']
  exact step hx (feasible ht A (A x+e) H i) e hh ht rip hd hc ht' ha hb

def rounds (D noise r : ℝ) : ℕ := ⌈log (D/noise) / log (1/r)⌉₊

theorem ceiling_bound {D noise r : ℝ} (hD : 0 ≤ D) (he : 0 < noise)
    (hp : 0 < r) (hr : r < 1) :
    r^(rounds D noise r + 1)*D ≤ noise := by
  rcases hD.eq_or_lt with h|h
  · rw [← h,mul_zero]; exact he.le
  have hl := log_neg hp hr
  have a : log (D/noise) / log (1/r) ≤ (rounds D noise r : ℝ) := Nat.le_ceil _
  rw [one_div,log_inv,div_le_iff₀ (by linarith),log_div h.ne' he.ne'] at a
  rw [← log_le_log_iff (by positivity) he,log_mul (by positivity) h.ne',log_pow,
    Nat.cast_add,Nat.cast_one]
  linarith

/-- Corollary 15 at its ceiling budget, with zero or small signals allowed.
For zero noise the geometric bound in trajectory applies at all n. -/
theorem recovery (hx : Fits M x) (e : F) (he : 0 < ‖e‖)
    (hh : Head (together M N) L c H) (ht : Tail M N d T)
    (rip : ModelRIP A (together (together M N) L) δ)
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (ht' : 0 ≤ d) (ha : 0 ≤ capture c δ)
    (hb : capture c δ < 1) (hr : contraction c d δ < 1) :
    let r := contraction c d δ
    ‖x-iterate A (A x+e) H T (rounds ‖x‖ ‖e‖ r + 1)‖ ≤
      (1+amplification c d δ/(1-r))*‖e‖ := by
  intro r
  have hq := (loss_spec ha hb).1
  have hp : 0 < r := by unfold r contraction; positivity
  have hρ : 0 ≤ amplification c d δ := by unfold amplification spill; positivity
  let n := rounds ‖x‖ ‖e‖ r + 1
  have hg : r^n*‖x‖ ≤ ‖e‖ := ceiling_bound (norm_nonneg x) he hp hr
  refine (trajectory hx e hh ht rip hd hc ht' ha hb hr n).trans ?_
  have hn := div_nonneg (mul_nonneg hρ he.le) (sub_nonneg.mpr hr.le)
  change r^n*‖x‖ + (1-r^n)*(amplification c d δ*‖e‖/(1-r)) ≤ _
  calc
    _ ≤ ‖e‖ + (amplification c d δ*‖e‖/(1-r)) := by
      unfold r at *
      linarith only [hg,mul_nonneg (pow_nonneg hp.le n) hn]
    _ = _ := by ring

/-- A uniform positive slack for both the boosted head error and the RIP level. -/
def slack (d : ℝ) := (1/(4*(1+d)))^2 / 6

theorem small_rate (ht : 0 ≤ d) (hd : 0 ≤ δ) (hs : δ ≤ slack d) :
    let c := 1-slack d
    0 < slack d ∧ 0 ≤ c ∧ 0 ≤ capture c δ ∧ capture c δ < 1 ∧
      contraction c d δ ≤ 1/2 := by
  let b := 1/(4*(1+d))
  let s := slack d
  have bp : 0 < b := by unfold b; positivity
  have bb : b ≤ 1 := by unfold b; rw [div_le_iff₀ (by positivity)]; linarith
  have sp : 0 < s := by unfold s slack; positivity
  have eq : s = b^2 / 6 := rfl
  have sb : s ≤ b := by nlinarith
  have c0 : 0 ≤ 1-s := by linarith
  change δ ≤ s at hs
  have lo : 1-3*s ≤ capture (1-s) δ := by unfold capture; nlinarith
  have mid : 0 ≤ capture (1-s) δ := by nlinarith [show b^2 ≤ 1 by nlinarith]
  have hi : capture (1-s) δ < 1 := by unfold capture; nlinarith
  refine ⟨sp,c0,mid,hi,?_⟩
  have hq : loss (1-s) δ ≤ b := by
    apply sqrt_le_iff.mpr
    exact ⟨bp.le,by nlinarith [sq_nonneg (1-capture (1-s) δ)]⟩
  have he : (1+d)*(b+b) = 1/2 := by unfold b; field_simp; ring
  exact (mul_le_mul_of_nonneg_left (add_le_add (hs.trans sb) hq)
    (show 0 ≤ 1+d by positivity)).trans_eq he

def depth (a d : ℝ) := ⌈1/(a*slack d)^2⌉₊

theorem depth_enough {a : ℝ} (ha : 0 < a) (ht : 0 ≤ d) :
    1 ≤ (depth a d : ℝ)*(a*slack d)^2 := by
  have hp : 0 < slack d := by unfold slack; positivity
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

def boostedRate (d δ : ℝ) := contraction (1-slack d) d δ
def updates (D noise d δ : ℝ) := rounds D noise (boostedRate d δ) + 1
def noiseFactor (d δ : ℝ) := 1+amplification (1-slack d) d δ/(1-boostedRate d δ)

theorem boosted_recovery (hx : Fits M x) (e : F) (he : 0 < ‖e‖)
    (hh : Head (together M N) L c H) (ht : Tail M N d T)
    (rip : ModelRIP A (together (together M N) (copies L (2^depth c d))) δ)
    (hd : 0 ≤ δ) (hc : 0 < c) (hc' : c ≤ 1) (ht' : 0 ≤ d) (hs : δ ≤ slack d) :
    ‖x-iterate A (A x+e) (treeHead H (depth c d)) T (updates ‖x‖ ‖e‖ d δ)‖ ≤
      noiseFactor d δ * ‖e‖ := by
  obtain ⟨hp,ha,hb,hi,hr⟩ := small_rate ht' hd hs
  have head := (boosted_head hc hc' hh hp _ (depth_enough hc ht')).1
  exact recovery hx e he head ht rip hd ha ht' hb hi (hr.trans_lt (by norm_num))

theorem normalize (hh : Head M L c H) : Head M L (min c 1) H :=
  fun z => ⟨(hh z).1,fun _ hu =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ((hh z).2 _ hu)⟩

/-- Theorem 17 with an explicit number of summands, iterations and base calls. -/
theorem repeated_recovery (hx : Fits M x) (e : F) (he : 0 < ‖e‖)
    (hh : Head (together M N) L c H) (ht : Tail M N d T)
    (rip : ModelRIP A (copies (together (together M N) L) (2^depth (min c 1) d)) δ)
    (hd : 0 ≤ δ) (hc : 0 < c) (ht' : 0 ≤ d) (hs : δ ≤ slack d) :
    ‖x-iterate A (A x+e) (treeHead H (depth (min c 1) d)) T (updates ‖x‖ ‖e‖ d δ)‖ ≤
      noiseFactor d δ * ‖e‖ := by
  refine boosted_recovery hx e he (normalize hh) ht ?_ hd (by positivity) (min_le_right _ _) ht' hs
  rintro _ ⟨_,⟨U,hu,V,hv,rfl⟩,W,hw,rfl⟩
  exact rip _ (repeat_joint hu hv hw)

/-- Theorem 5 under the constant-fold output-model assumptions on page 16. -/
theorem single_model_recovery {i j : ℕ} (hx : Fits M x) (e : F) (he : 0 < ‖e‖)
    (hh : Head (together M (copies M i)) (copies M j) c H) (ht : Tail M (copies M i) d T)
    (rip : ModelRIP A (copies M (1+i+2^depth (min c 1) d*j)) δ)
    (hd : 0 ≤ δ) (hc : 0 < c) (ht' : 0 ≤ d) (hs : δ ≤ slack d) :
    ‖x-iterate A (A x+e) (treeHead H (depth (min c 1) d)) T (updates ‖x‖ ‖e‖ d δ)‖ ≤
      noiseFactor d δ * ‖e‖ := by
  refine boosted_recovery hx e he (normalize hh) ht ?_ hd (by positivity) (min_le_right _ _) ht' hs
  rintro _ ⟨_,⟨U,hu,V,hv,rfl⟩,W,hw,rfl⟩
  exact rip _ (SumOf.merge (SumOf.merge (SumOf.leaf hu) hv) (flatten hw))

/-- The sign missing in the single-step statement follows in the convergent regime. -/
theorem positive_capture (hc : 0 ≤ c) (ht : 0 ≤ d) (hd : 0 ≤ δ)
    (hr : contraction c d δ < 1) : 0 < capture c δ := by
  have hp : 0 ≤ loss c δ := sqrt_nonneg _
  unfold contraction at hr
  have h : δ+loss c δ < 1 := by nlinarith
  by_contra! he
  have h' : -δ ≤ capture c δ := by unfold capture; nlinarith
  have t : capture c δ ^ 2 ≤ δ ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ δ-capture c δ by linarith) (show 0 ≤ δ+capture c δ by linarith)]
  have e := sq_sqrt (show 0 ≤ 1-capture c δ ^ 2 by nlinarith)
  change loss c δ ^ 2 = _ at e
  nlinarith [mul_pos (show 0 < 1-δ-loss c δ by linarith)
    (show 0 < 1-δ+loss c δ by linarith)]

theorem corollary15 (hx : Fits M x) (e : F) (he : 0 < ‖e‖)
    (hh : Head (together M N) L c H) (ht : Tail M N d T)
    (rip : ModelRIP A (together (together M N) L) δ)
    (hd : 0 ≤ δ) (hc : 0 < c) (ht' : 0 ≤ d) (hb : capture c δ < 1)
    (hr : contraction c d δ < 1) :
    let r := contraction c d δ
    ‖x-iterate A (A x+e) H T (rounds ‖x‖ ‖e‖ r + 1)‖ ≤
      (1+amplification c d δ/(1-r))*‖e‖ :=
  recovery hx e he hh ht rip hd hc.le ht' (positive_capture hc.le ht' hd hr).le hb hr

/-- Each update spends one forward map, one adjoint and one tail call.
The last two indices count update triples and base head calls. -/
inductive Trace (A : E →ₗ[ℝ] F) (y : F) (H T : E → Submodule ℝ E) :
    E → ℕ → ℕ → Prop
  | init : Trace A y H T 0 0 0
  | next {old U n i j k} : Trace A y H T old n i →
      Run H (proxy A y old) U j k →
      Trace A y H T (P (T (old + P U (proxy A y old))) (old + P U (proxy A y old))) (n+1) (i+j)

theorem work (A : E →ₗ[ℝ] F) (y : F) (H T : E → Submodule ℝ E) (b n : ℕ) :
    Trace A y H T (iterate A y (treeHead H b) T n) n (n*2^b) := by
  induction n with
  | zero => rw [zero_mul]; exact .init
  | succ n ih =>
    rw [Nat.succ_mul]
    exact .next ih (tree_cost H b _)

theorem arbitrary_head (hh : Head M L c H) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    let n := ⌈1/(min c 1 * ε)^2⌉₊
    Head M (copies L (2^n)) (1-ε) (treeHead H n) ∧
      ∀ z, Run H z (treeHead H n z) (2^n) (2^n-1) := by
  have hp : 0 < min c 1 := by positivity
  exact boosted_head hp (min_le_right _ _) (normalize hh) he _
    ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))

end
end Papers.Subspaces
