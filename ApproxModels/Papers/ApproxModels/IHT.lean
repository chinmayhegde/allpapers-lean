import Papers.ApproxModels.Supports

open scoped InnerProductSpace
open Real Papers.Graph
namespace Papers.ApproxModels
noncomputable section
variable {ι F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M N L : Family ι} {H T : Vec ι → Finset ι} {A : Vec ι →ₗ[ℝ] F}
  {x old : Vec ι} {c d δ : ℝ}

def capture (c δ : ℝ) := c*(1-δ)-δ
def loss (c δ : ℝ) := √(1-capture c δ ^ 2)
def noise (c δ : ℝ) := (1+c)*√(1+δ)
def spill (c δ : ℝ) := capture c δ * noise c δ / loss c δ
def rate (c d δ : ℝ) := (1+d)*(δ+loss c δ)
def beta (c d δ : ℝ) := (1+d)*(noise c δ / capture c δ + spill c δ + √(1+δ))

theorem unit_loss (ha : 0 ≤ capture c δ) (hb : capture c δ < 1) :
    0 < loss c δ ∧ loss c δ^2 + capture c δ^2 = 1 := by
  have hp : 0 < 1-capture c δ^2 := by nlinarith
  exact ⟨sqrt_pos.mpr hp,by rw [loss,sq_sqrt hp.le];ring⟩

/-- A returned support can contain zero coordinates. Algorithm 2 uses only
the actual support of the returned vector, as does Lemma 10. -/
def active (H : Vec ι → Finset ι) (b : Vec ι) := supp (mask (H b) b)

theorem cleaned (hh : selector M L c H) : selector M L c (active H) := by
  intro b
  obtain ⟨s,hs,h⟩ := (hh b).1
  have ht : active H b ⊆ H b := support_iff.mpr (restrict_mem _ _)
  refine ⟨⟨s,hs,ht.trans h⟩,fun u hu => ?_⟩
  have eq : mask (active H b) b = mask (H b) b := by
    ext i
    by_cases hi : i ∈ H b <;> by_cases hz : b i = 0 <;>
      simp [active,supp,hi,hz]
  rw [eq]
  exact (hh b).2 _ hu

theorem lemma10 (rip : isometry A (joins (joins M N) L) δ)
    (hx : allowed M x) (ho : allowed N old) (hh : selector (joins N M) L c H)
    (e : F) (hd : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 < capture c δ) (hb : capture c δ < 1) :
    let b := proxy A (A x+e) old
    let r := x-old
    ‖r-mask (active H b) r‖ ≤ loss c δ*‖r‖ + (noise c δ/capture c δ + spill c δ)*‖e‖ := by
  intro b r
  obtain ⟨U,hr,_,h,hc'⟩ := joint rip hx ho (cleaned hh) b
  let V := coord (active H b)
  let a : Vec ι := U.orthogonalProjection b
  let t := mask (active H b) r
  let z := mask (active H b) b
  have eq (v : Vec ι) : ⟪b,v⟫_ℝ = ⟪A r+e,A v⟫_ℝ := by
    unfold b proxy r
    rw [LinearMap.adjoint_inner_left,map_sub,sub_add_eq_add_sub]
  have hs : r ∈ U ⊔ V := Submodule.mem_sup_left hr
  have hl : ‖r-a‖ ≤ δ*‖r‖+√(1+δ)*‖e‖ := proxy_error h hd (sqrt_nonneg _)
    (sq_sqrt (by positivity)).ge le_sup_left hs (U.orthogonalProjection b).property hr
    (fun _ _ => rfl) (fun v hv => by
      have g := U.orthogonalProjection_inner_eq_zero b v hv
      rw [inner_sub_left,eq] at g
      exact (sub_eq_zero.mp g).symm)
  have hu : ‖t-z‖ ≤ δ*‖r‖+√(1+δ)*‖e‖ := proxy_error h hd (sqrt_nonneg _)
    (sq_sqrt (by positivity)).ge le_sup_right hs (restrict_mem _ _) (restrict_mem _ _)
    (pairing _ _) (fun v hv => (pairing _ _ _ hv).trans (eq v))
  have cap : capture c δ*‖r‖ - noise c δ*‖e‖ ≤ ‖t‖ := by
    have g := norm_sub_norm_le z t
    rw [norm_sub_rev] at g
    change c*‖a‖ ≤ ‖z‖ at hc'
    unfold capture noise
    linarith only [hc',hu,g,mul_le_mul_of_nonneg_left ((norm_sub_norm_le r a).trans hl) hc]
  have orth : ⟪r,t⟫_ℝ = ‖t‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (pairing _ _ _ (restrict_mem (active H b) r)).symm
  have py : ‖t‖^2 + ‖r-t‖^2 = ‖r‖^2 := by rw [norm_sub_sq_real,orth];linarith
  obtain ⟨hp,hu'⟩ := unit_loss ha.le hb
  refine (missed ha.le hp (norm_nonneg _) hu' py cap).trans ?_
  have hnn : 0 ≤ noise c δ/capture c δ * ‖e‖ := by unfold noise; positivity
  refine (le_add_of_nonneg_right hnn).trans_eq ?_
  unfold spill
  ring

theorem theorem11 (rip : isometry A (joins (joins M N) L) δ)
    (hx : allowed M x) (hh : selector (joins N M) L c H) (ht : truncator M N d T)
    (e : F) (hd : 0 ≤ δ) (hc : 0 ≤ c) (ht' : 0 ≤ d)
    (ha : 0 < capture c δ) (hb : capture c δ < 1) (i : ℕ) :
    let z := ihtRun A (A x+e) H T
    ‖x-z (i+1)‖ ≤ rate c d δ*‖x-z i‖ + beta c d δ*‖e‖ := by
  intro z
  let b := proxy A (A x+e) (z i)
  obtain ⟨U,hr,_,h,hc'⟩ := joint rip hx (feasible ht A (A x+e) H i) hh b
  obtain ⟨hp,hu⟩ := unit_loss ha.le hb
  let a := z i + mask (H b) b
  have hstep := projected_iht (p := b) (e := e) (next := mask (T a) a) h hr hd
    (sqrt_nonneg _) (sq_sqrt (by positivity)).ge hc ht' ha.le hp hu
    (fun v => by unfold b proxy; rw [LinearMap.adjoint_inner_left])
    (by rw [project]; exact hc') (by rw [project]; exact tail_bound ht ht' hx a)
  refine hstep.trans ?_
  have nn : 0 ≤ (1+d)*(noise c δ/capture c δ)*‖e‖ := by unfold noise; positivity
  refine (le_add_of_nonneg_right nn).trans_eq ?_
  unfold rate beta spill noise capture
  ring

def rounds (X E a : ℝ) := ⌈log (X/E) / log (1/a)⌉₊

theorem contracts (hc : 0 ≤ c) (hd : 0 ≤ δ) (ht : 0 ≤ d) (hr : rate c d δ < 1) :
    0 < capture c δ := by
  have hp : 0 ≤ loss c δ := sqrt_nonneg _
  unfold rate at hr
  have h : δ+loss c δ < 1 := by nlinarith
  by_contra! he
  have h' : -δ ≤ capture c δ := by unfold capture; nlinarith
  have t : capture c δ ^ 2 ≤ δ ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ δ-capture c δ by linarith) (show 0 ≤ δ+capture c δ by linarith)]
  have e := sq_sqrt (show 0 ≤ 1-capture c δ ^ 2 by nlinarith)
  change loss c δ ^ 2 = _ at e
  nlinarith [mul_pos (show 0 < 1-δ-loss c δ by linarith)
    (show 0 < 1-δ+loss c δ by linarith)]

theorem recovery (rip : isometry A (joins (joins M N) L) δ)
    (hx : allowed M x) (hh : selector (joins N M) L c H) (ht : truncator M N d T)
    (e : F) (he : 0 < ‖e‖) (hd : 0 ≤ δ) (hc : 0 ≤ c) (ht' : 0 ≤ d)
    (hb : capture c δ < 1) (hp : 0 < rate c d δ) (hr : rate c d δ < 1) (n : ℕ)
    (hn : rounds ‖x‖ ‖e‖ (rate c d δ) ≤ n) :
    ‖x-ihtRun A (A x+e) H T n‖ ≤ (1+beta c d δ/(1-rate c d δ))*‖e‖ := by
  have ha := contracts hc hd ht' hr
  have hq := (unit_loss ha.le hb).1
  have hβ : 0 ≤ beta c d δ := by unfold beta spill noise; positivity
  let r := fun i => ‖x-ihtRun A (A x+e) H T i‖
  refine corollary12 r hp hr hβ he (theorem11 rip hx hh ht e hd hc ht' ha hb) ?_
  have init : r 0 = ‖x‖ := by simp [r,ihtRun]
  rw [init,← div_le_iff₀ (log_pos (one_lt_div hp |>.mpr hr))]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hn)

end
end Papers.ApproxModels
