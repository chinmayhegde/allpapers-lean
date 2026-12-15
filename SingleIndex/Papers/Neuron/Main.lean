import Papers.Neuron.Estimation
open Real Finset Module
open scoped Classical
namespace Papers.Neuron
open Learner Sampling
noncomputable section
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ} {p : I → ℝ} {X : E →ₗ[ℝ] (I → ℝ)}
  {f : E → I → ℝ}

def failure (p : I → ℝ) (P : (Fin m → I) → Prop) :=
  ∑ s, if P s then 0 else mass p s

theorem combine (hp : ∀ i, 0 ≤ p i) {P Q R : (Fin m → I) → Prop} {a b : ℝ}
    (hP : failure p P ≤ a) (hQ : failure p Q ≤ b) (h : ∀ s, P s → Q s → R s) :
    failure p R ≤ a+b := by
  apply le_trans _ (add_le_add hP hQ)
  unfold failure
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have nn : 0 ≤ mass p s := prod_nonneg fun _ _ => hp _
  split_ifs <;> first | linarith only [nn] | solve_by_elim

def netRisk (m k N : ℕ) (d ε : ℝ) :=
  (((4*N)^k : ℕ):ℝ) * (2*exp (-(m:ℝ)*(ε^2/8)^2/(3*d)))

def localEvent (p : I → ℝ) (f : E → I → ℝ) (u : E) (R ε : ℝ) (s : Fin m → I) :=
  ∀ w, ‖w‖ ≤ R → cost (f w) (f u) ≤
    4*sketch p s (f w) (f u) + ε^2*R^2 + ε^2*‖u‖^2

/-- The fixed comparator may lie outside the ball. This is the
one-sided nonlinear embedding of Lemma 3 together with the linear event. -/
theorem lemma3 (p : I → ℝ) (f : E → I → ℝ) (u : E) {d ε R : ℝ} {N : ℕ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < N)
    (mesh : 20 ≤ ε^2*N^2) (hr : 0 ≤ R)
    (X : E →ₗ[ℝ] (I → ℝ)) (iso : ∀ x, ∑ i, X x i ^ 2 = ‖x‖^2)
    (lev : ∀ x i, X x i ^ 2 ≤ p i*d*‖x‖^2)
    (link : ∀ w z i, (f w i-f z i)^2 ≤ X (w-z) i ^ 2) :
    failure p (m := m) (fun s => Leverage.good p X (1/2) s ∧ localEvent p f u R ε s) ≤
      Leverage.risk m (finrank ℝ E) (1/2) d + netRisk m (finrank ℝ E) N d ε := by
  obtain ⟨T,card,small,near⟩ := Ball.net E hr hn
  let L := fun (w : T) i => (f w.val i-f u i)^2
  let B := fun _ : T => 2*R^2+2*‖u‖^2
  have lip (w z : E) : cost (f w) (f z) ≤ ‖w-z‖^2 :=
    (sum_le_sum fun i _ => link w z i).trans (iso _).le
  have bd (w : T) : ‖w.val-u‖^2 ≤ B w := by
    have a : ‖w.val-u‖^2 ≤ 2*‖w.val‖^2+2*‖u‖^2 := by simpa using sq_triangle w.val (0:E) u
    unfold B
    linarith only [a,pow_le_pow_left₀ (norm_nonneg _) (small w.val w.property) 2]
  have cap (w : T) (i : I) : L w i ≤ p i*d*B w :=
    ((link _ _ _).trans (lev _ _)).trans (mul_le_mul_of_nonneg_left (bd w) (mul_nonneg (hp _) hd.le))
  let Q := fun s : Fin m → I => ¬∃ w : T, ε^2/8*B w < |estimate p (L w) s - ∑ i, L w i|
  have net : failure p Q ≤ netRisk m (finrank ℝ E) N d ε := by
    have a := simultaneous p L B hm hp total hd (fun _ _ => sq_nonneg _) cap
      (fun w => (lip _ _).trans (bd w)) (show 0 < ε^2/8 by positivity) (by nlinarith)
    unfold failure Q netRisk
    apply le_trans _ (a.trans (mul_le_mul_of_nonneg_right (show (Fintype.card T:ℝ) ≤
      (((4*N)^finrank ℝ E : ℕ):ℝ) by exact_mod_cast (Fintype.card_coe T).le.trans card)
      (by positivity)))
    apply sum_le_sum
    intro s _
    split_ifs <;> simp_all only [not_false_eq_true,le_refl,not_true_eq_false]
  apply combine hp (P := Leverage.good p X (1/2))
    (Leverage.uniform p X hm hp total hd (by norm_num) (by norm_num) iso lev) net
  intro s good ok
  refine ⟨good,fun w hw => ?_⟩
  obtain ⟨z,hz,close⟩ := near w hw
  rw [dist_eq_norm] at close
  have gap : 20*‖w-z‖^2 ≤ ε^2*R^2 := by
    apply (mul_le_mul mesh (pow_le_pow_left₀ (norm_nonneg _) close 2) (sq_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  have e := (abs_le.mp (le_of_not_gt (not_exists.mp ok ⟨z,hz⟩))).1
  change -(ε^2/8*(2*R^2+2*‖u‖^2)) ≤ sketch p s (f z) (f u) - cost (f z) (f u) at e
  have up : sketch p s (f z) (f w) ≤ 2*‖w-z‖^2 := by
    have a := (good (z-w)).2
    rw [Leverage.energy _ _ _ hp,norm_sub_rev] at a
    have q : sketch p s (f z) (f w) ≤ estimate p (fun i => X (z-w) i ^ 2) s :=
      div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
        div_le_div_of_nonneg_right (link z w _) (hp _)) (by positivity)
    linarith only [q,a,sq_nonneg ‖w-z‖]
  have c : cost (f u) (f z) = cost (f z) (f u) := sum_congr rfl (fun i _ => by ring)
  have a : sketch p s (f u) (f w) = sketch p s (f w) (f u) := by
    unfold sketch
    congr 1
    exact funext fun i => sub_sq_comm _ _
  linarith only [e,up,gap,c,a,lip w z,tri (f w) (f u) (f z),stri hp s (f z) (f u) (f w),
    mul_nonneg (sq_nonneg ε) (sq_nonneg ‖u‖)]

theorem compare (p : I → ℝ) (a y : I → ℝ)
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) :
    failure (m := m) p (fun s => sketch p s a y ≤ 1000 * cost a y) ≤ 1/1000 := by
  apply le_trans _ (markov p (fun i => (a i-y i)^2) hm hp total (fun _ => sq_nonneg _))
  apply sum_le_sum
  intro s _
  unfold sketch cost
  split_ifs <;> first | exact le_rfl | linarith

def constrained (p : I → ℝ) (X : E →ₗ[ℝ] (I → ℝ)) (f : E → I → ℝ) (y : I → ℝ)
    (ε : ℝ) (s : Fin m → I) (v : E) :=
  ε*‖Leverage.rows p X s v‖^2 ≤ sketch p s 0 y ∧
  ∀ z, ε*‖Leverage.rows p X s z‖^2 ≤ sketch p s 0 y → sketch p s (f v) y ≤ sketch p s (f z) y

omit [FiniteDimensional ℝ E] in
theorem claim1 (s : Fin m → I) {ε : ℝ} (he : 0 < ε) (hp : ∀ i, 0 ≤ p i)
    (v u : E) (y : I → ℝ) (zero : f 0 = 0)
    (opt : constrained p X f y ε s v)
    (good : Leverage.good p X (1/2) s)
    (cmp : sketch p s (f u) y ≤ 1000 * cost (f u) y) :
    sketch p s (f v) y ≤ 1000 * cost (f u) y + 2*ε*‖u‖^2 := by
  by_cases q : ε*‖Leverage.rows p X s u‖^2 ≤ sketch p s 0 y
  · exact (opt.2 u q).trans (cmp.trans (le_add_of_nonneg_right (by positivity)))
  have z : 0 ≤ sketch p s 0 y :=
    div_nonneg (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hp _)) (by positivity)
  have nn : 0 ≤ cost (f u) y := sum_nonneg fun _ _ => sq_nonneg _
  have a := opt.2 0 (by simpa using z)
  rw [zero] at a
  linarith only [a,not_le.mp q,mul_le_mul_of_nonneg_left (good u).2 he.le,
    mul_nonneg he.le (sq_nonneg ‖u‖),nn]

/-- Algorithm 1, using its actual sampled feasibility constraint.
Any optimizer suffices on the event of a well-conditioned linear sketch. -/
theorem algorithm1 (p : I → ℝ) (f : E → I → ℝ) (u : E) (y : I → ℝ) {d ε : ℝ} {N : ℕ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < N)
    (mesh : 20 ≤ ε^2*N^2) (zero : f 0 = 0)
    (X : E →ₗ[ℝ] (I → ℝ)) (iso : ∀ x, ∑ i, X x i ^ 2 = ‖x‖^2)
    (lev : ∀ x i, X x i ^ 2 ≤ p i*d*‖x‖^2)
    (link : ∀ w z i, (f w i-f z i)^2 ≤ X (w-z) i ^ 2)
    (v : (Fin m → I) → E)
    (opt : ∀ s, Leverage.good p X (1/2) s → constrained p X f y ε s (v s)) :
    failure p (fun s => cost (f (v s)) y ≤ 40002*cost (f u) y+8034*ε*‖u‖^2) ≤
      Leverage.risk m (finrank ℝ E) (1/2) d + netRisk m (finrank ℝ E) N d ε + (1/1000+1/1000) := by
  let R := √(2000*cost 0 y/ε)
  have nn : 0 ≤ cost 0 y := sum_nonneg fun _ _ => sq_nonneg _
  have m1 := lemma3 p f u hm hp total hd he he' hn mesh (show 0 ≤ R from sqrt_nonneg _) X iso lev link
  have m2 := combine hp (compare p (f u) y hm hp total) (compare p 0 y hm hp total)
    (R := fun s => sketch p s (f u) y ≤ 1000*cost (f u) y ∧ sketch p s 0 y ≤ 1000*cost 0 y)
    (fun _ a b => ⟨a,b⟩)
  apply combine hp m1 m2
  rintro s ⟨good,localE⟩ ⟨cmp,cy⟩
  have h := opt s good
  have empirical := claim1 s he hp (v s) u y zero h good cmp
  have eq : R^2 = 2000*cost 0 y/ε := Real.sq_sqrt (by positivity)
  have loc : ‖v s‖ ≤ R := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [eq,le_div_iff₀ he]
    linarith only [h.1,cy,mul_le_mul_of_nonneg_left (good (v s)).1 he.le]
  have c : cost y (f u) = cost (f u) y := sum_congr rfl fun _ _ => sub_sq_comm _ _
  have low : cost 0 (f u) ≤ ‖u‖^2 := by
    have l : cost (f 0) (f u) ≤ ‖(0:E)-u‖^2 :=
      (sum_le_sum fun i _ => link 0 u i).trans (iso _).le
    simpa [zero] using l
  have t : ε^2*R^2 ≤ 4000*ε*‖u‖^2+4000*cost (f u) y := by
    have b : cost 0 y ≤ 2*‖u‖^2+2*cost (f u) y := by linarith only [low,c,tri 0 y (f u)]
    have a : ε^2*R^2 = ε*(2000*cost 0 y) := by rw [eq]; field_simp; ring
    linarith only [a,mul_le_mul_of_nonneg_left b he.le,
      mul_le_mul_of_nonneg_right he' (show 0 ≤ cost (f u) y from sum_nonneg fun _ _ => sq_nonneg _)]
  linarith only [t,localE _ loc,empirical,cmp,tri (f (v s)) y (f u),c,
    stri hp s (f (v s)) (f u) y,mul_le_mul_of_nonneg_right
      (show ε^2 ≤ ε by nlinarith) (sq_nonneg ‖u‖)]

omit [Fintype I] in
theorem sampled_argmin (p : I → ℝ) (X : E →ₗ[ℝ] (I → ℝ)) (f : E → I → ℝ)
    (hc : ∀ i, Continuous fun x => f x i) {ε : ℝ} (he : 0 < ε) (hp : ∀ i, 0 ≤ p i)
    (s : Fin m → I) (labels : Fin m → ℝ) :
    ∃ v : E, ∀ y : I → ℝ, y ∘ s = labels → Leverage.good p X (1/2) s →
      constrained p X f y ε s v := by
  by_cases good : Leverage.good p X (1/2) s
  swap
  · exact ⟨0,fun _ _ h => False.elim (good h)⟩
  let F : E → ℝ := fun x => (∑ j, (f x (s j)-labels j)^2/p (s j))/m
  let D : ℝ := (∑ j, (0-labels j)^2/p (s j))/m
  have nn : 0 ≤ D := div_nonneg (sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (hp _)) (by positivity)
  have fc : Continuous F := by
    apply Continuous.div_const
    apply continuous_finset_sum
    intro j _
    exact (((hc _).sub continuous_const).pow _).div_const _
  let A := Leverage.rows p X s
  let S := {w : E | ε*‖A w‖^2 ≤ D}
  have cl : IsClosed S :=
    isClosed_le (continuous_const.mul (A.continuous_of_finiteDimensional.norm.pow 2)) continuous_const
  have sub : S ⊆ Metric.closedBall (0:E) (√(2*D/ε)) := by
    intro w h
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ he]
    change ε*‖Leverage.rows p X s w‖^2 ≤ D at h
    linarith only [h,mul_le_mul_of_nonneg_left (good w).1 he.le]
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have compact := (isCompact_closedBall (0:E) _).of_isClosed_subset cl sub
  have mem : (0:E) ∈ S := by simpa [S] using nn
  obtain ⟨v,hv,best⟩ := compact.exists_isMinOn ⟨0,mem⟩ fc.continuousOn
  refine ⟨v,fun y eq _ => ?_⟩
  subst labels
  exact ⟨hv,fun _ h => best h⟩

theorem constrained_guarantee (p : I → ℝ) (f : E → I → ℝ) {d ε : ℝ} {N : ℕ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < N)
    (mesh : 20 ≤ ε^2*N^2) (zero : f 0 = 0)
    (X : E →ₗ[ℝ] (I → ℝ)) (iso : ∀ x, ∑ i, X x i ^ 2 = ‖x‖^2)
    (lev : ∀ x i, X x i ^ 2 ≤ p i*d*‖x‖^2)
    (link : ∀ w z i, (f w i-f z i)^2 ≤ X (w-z) i ^ 2)
    (b : 3*d*log (50*(((4*N)^finrank ℝ E : ℕ):ℝ)) / (ε^2/8)^2 ≤ m)
    (b' : 3*d*log (50*((40000^finrank ℝ E : ℕ):ℝ)) / ((1/2)/2)^2 ≤ m) :
    ∃ fit : (Fin m → I) → (Fin m → ℝ) → E, ∀ (y : I → ℝ) (u : E),
      failure p (fun s => cost (f (fit s (y ∘ s))) y ≤
        40002*cost (f u) y+8034*ε*‖u‖^2) < 1/10 := by
  have bound (x : E) (i : I) : X x i ^ 2 ≤ ‖x‖^2 :=
    (single_le_sum (s := univ) (f := fun j => X x j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans (iso x).le
  choose fit opt using sampled_argmin (m := m) p X f (regular f X bound link) he hp
  refine ⟨fit,fun y u => ?_⟩
  apply lt_of_le_of_lt (algorithm1 p f u y hm hp total hd he he' hn mesh zero X iso lev link
    (fun s => fit s (y ∘ s)) (fun s => opt s (y ∘ s) y rfl))
  unfold netRisk Leverage.risk
  linarith only [confidence hd (by positivity) (by positivity) b,
    confidence hd (by positivity) (by positivity) b']
end
end Papers.Neuron
