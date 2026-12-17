import Papers.StructuredPhase.Initialize

open Papers.Graph Papers.Graph.Normal Papers.Phase Papers.ModelCS MeasureTheory Module
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Papers.StructuredPhase

variable {V : Type} [Fintype V] {m s : ℕ}
  {M : Finset (Submodule ℝ (Vec V))} {x v w z : Vec V}
  {A : Vec V →ₗ[ℝ] Vec (Fin m)} {y : Vec (Fin m)}

abbrev InModel (M : Finset (Submodule ℝ (Vec V))) : Set (Vec V) := {u | Model (M : Set _) u}

/-- Algorithm 5, lines 1–9 on the first pass. The residual is u, but the
old support is still included in the least-squares search space. -/
def PrintedFirst (A : Vec V →ₗ[ℝ] Vec (Fin m)) (M : Finset (Submodule ℝ (Vec V)))
    (u : Vec (Fin m)) (v w : Vec V) : Prop :=
  ∃ O ∈ M, v ∈ O ∧ ∃ Y ∈ M, ∃ Z ∈ M, ∃ h b : Vec V,
    h ∈ Y ⊔ Z ∧
    (∀ U ∈ M, ∀ W ∈ M, ∀ t ∈ U ⊔ W,
      ‖h-LinearMap.adjoint A u‖ ≤ ‖t-LinearMap.adjoint A u‖) ∧
    b ∈ O ⊔ (Y ⊔ Z) ∧ (∀ t ∈ O ⊔ (Y ⊔ Z), ⟪u-A b,A t⟫_ℝ = 0) ∧
    w ∈ InModel M ∧ (∀ t ∈ InModel M, ‖w-b‖ ≤ ‖t-b‖)

theorem printed_exists (A : Vec V →ₗ[ℝ] Vec (Fin m)) (u : Vec (Fin m))
    (hv : v ∈ InModel M) : ∃ w, PrintedFirst A M u v w ∧ w ∈ InModel M := by
  obtain ⟨O,hO,ho⟩ := hv
  have hm : M.Nonempty := ⟨O,hO⟩
  obtain ⟨⟨Y,Z⟩,mem,h,hh,opt⟩ := best (fun i => i.1 ⊔ i.2) (M ×ˢ M)
    (hm.product hm) (LinearMap.adjoint A u)
  obtain ⟨hY,hZ⟩ := Finset.mem_product.mp mem
  obtain ⟨b,hb,n⟩ := leastSquares A (O ⊔ (Y ⊔ Z)) u
  obtain ⟨U,hU,w,hw,pr⟩ := best id M hm b
  have e : w ∈ InModel M := ⟨U,hU,hw⟩
  refine ⟨w,⟨O,hO,ho,Y,hY,Z,hZ,h,b,hh,?_,hb,n,e,?_⟩,e⟩
  · intro U hu W hw
    exact opt (U,W) (Finset.mem_product.mpr ⟨hu,hw⟩)
  rintro t ⟨T,ht,vt⟩
  exact pr T ht t vt

/-- No proxy accuracy is needed on the first pass. -/
theorem printed_error (rip : FourRIP A (M : Set _)) (hx : x ∈ InModel M)
    (noise : ‖y-A x‖ ≤ 0.03*‖v-x‖) (step : PrintedFirst A M y v w) :
    ‖x-w‖ ≤ 2.3*‖v-x‖ := by
  obtain ⟨O,hO,ho,Y,hY,Z,hZ,_,b,_,_,hb,n,_,pr⟩ := step
  have near := pr x hx
  obtain ⟨X,hX,hx⟩ := hx
  have hv : v ∈ O ⊔ (Y ⊔ Z) := (show O ≤ O ⊔ (Y ⊔ Z) from le_sup_left) ho
  have d := ModelCS.estimate (n := y-A x) (rip X hX O hO Y hY Z hZ)
    (O ⊔ (Y ⊔ Z)) le_sup_right (Submodule.sub_mem_sup hx hb)
    (Submodule.sub_mem _ hv hb) (by
      intro t ht; rw [map_sub,show A x-A b+(y-A x) = y-A b by abel]; exact n t ht)
  rw [sub_sub_sub_cancel_right,norm_sub_rev x v] at d
  rw [norm_sub_rev w b] at near
  linarith only [triangle x b w,near,d,noise,norm_nonneg (v-x)]

/-- One or more inner iterations with a fixed signed observation. -/
inductive Inner (A : Vec V →ₗ[ℝ] Vec (Fin m)) (M : Finset (Submodule ℝ (Vec V)))
    (u : Vec (Fin m)) (v : Vec V) : ℕ → Vec V → Prop
  | first {w} : Step A (M : Set _) u v w → Inner A M u v 1 w
  | printed {a b c d} : PrintedFirst A M u v a → Step A (M : Set _) u a b →
      Step A (M : Set _) u b c → Step A (M : Set _) u c d → Inner A M u v 4 d
  | more {w z l} : Inner A M u v l w → Step A (M : Set _) u w z → Inner A M u v (l+1) z

/-- Algorithm 5 with final refit. Allow L ≥ 4 for initial residual u,
or any L ≥ 1 for the warm residual u − A v.
The input y consists of normalized magnitudes. -/
def RoundAt (l : ℕ) (A : Vec V →ₗ[ℝ] Vec (Fin m)) (M : Finset (Submodule ℝ (Vec V)))
    (y : Vec (Fin m)) (v z : Vec V) :=
  let u := data (A v) y
  ∃ w, Inner A M u v l w ∧ ∃ U ∈ M, w ∈ U ∧ z ∈ U ∧
    ∀ t ∈ U, ⟪u - A z,A t⟫_ℝ = 0

def Round (A : Vec V →ₗ[ℝ] Vec (Fin m)) (M : Finset (Submodule ℝ (Vec V)))
    (y : Vec (Fin m)) (v z : Vec V) := ∃ l, RoundAt l A M y v z

theorem feasible_round (A : Vec V →ₗ[ℝ] Vec (Fin m)) (y : Vec (Fin m))
    (hv : v ∈ InModel M) (l : ℕ) :
    ∃ z, RoundAt (l+1) A M y v z ∧ z ∈ InModel M := by
  have hm : M.Nonempty := by obtain ⟨U,h,_⟩ := hv; exact ⟨U,h⟩
  let u := data (A v) y
  have h : ∃ w, Inner A M u v (l+1) w ∧ w ∈ InModel M := by
    induction l with
    | zero =>
      obtain ⟨w,a,b⟩ := next_exists A hm u hv
      exact ⟨w,.first a,b⟩
    | succ l ih =>
      obtain ⟨w,a,b⟩ := ih
      obtain ⟨z,c,d⟩ := next_exists A hm u b
      exact ⟨z,.more a c,d⟩
  obtain ⟨w,a,U,hU,hw⟩ := h
  obtain ⟨z,hz,n⟩ := leastSquares A U u
  exact ⟨z,⟨w,a,U,hU,hw,hz,n⟩,⟨U,hU,hz⟩⟩

/-- Construct the literal five-step schedule of Appendix E, retaining
the witnesses for each pass and the final normal equations. -/
theorem five_passes (A : Vec V →ₗ[ℝ] Vec (Fin m)) (y : Vec (Fin m))
    (hv : v ∈ InModel M) :
    let u := data (A v) y
    ∃ z, RoundAt 5 A M y v z ∧ z ∈ InModel M ∧
      ∃ a b c d w, PrintedFirst A M u v a ∧ Step A (M : Set _) u a b ∧
        Step A (M : Set _) u b c ∧ Step A (M : Set _) u c d ∧ Step A (M : Set _) u d w ∧
        ∃ U ∈ M, w ∈ U ∧ z ∈ U ∧ ∀ t ∈ U, ⟪u-A z,A t⟫_ℝ = 0 := by
  have hm : M.Nonempty := by obtain ⟨U,h,_⟩ := hv; exact ⟨U,h⟩
  let u := data (A v) y
  obtain ⟨a,f,ha⟩ := printed_exists A u hv
  obtain ⟨b,ab,hb⟩ := next_exists A hm u ha
  obtain ⟨c,bc,hc⟩ := next_exists A hm u hb
  obtain ⟨d,cd,hd⟩ := next_exists A hm u hc
  obtain ⟨w,dw,U,hU,hw⟩ := next_exists A hm u hd
  obtain ⟨z,hz,n⟩ := leastSquares A U u
  exact ⟨z,⟨w,.more (.printed f ab bc cd) dw,U,hU,hw,hz,n⟩,
    ⟨U,hU,hz⟩,a,b,c,d,w,f,ab,bc,cd,dw,U,hU,hw,hz,n⟩

theorem inner_error (rip : FourRIP A (M : Set _)) (hx : x ∈ InModel M)
    (noise : ‖y-A x‖ ≤ 0.03*‖v-x‖) {l : ℕ} (h : Inner A M y v l w) :
    ‖x-w‖ ≤ 0.725*‖v-x‖ := by
  have one {a b} (step : Step A (M : Set _) y a b) :
      ‖x-b‖ ≤ 0.5*‖x-a‖ + 7.5*‖y-A x‖ :=
    contraction rip hx (by rw [add_sub_cancel]; exact step)
  induction h with
  | first step =>
    rw [norm_sub_rev v] at noise ⊢
    linarith only [one step,noise]
  | printed first ab bc cd =>
    linarith only [printed_error rip hx noise first,one ab,one bc,one cd,noise,norm_nonneg (v-x)]
  | more _ step ih => linarith only [one step,noise,ih,norm_nonneg (v-x)]

theorem refitted (rip : FourRIP A (M : Set _)) (hx : x ∈ InModel M)
    (noise : ‖data (A v) y-A x‖ ≤ 0.03*‖v-x‖)
    (h : Round A M y v z) : z ∈ InModel M ∧ ‖z-x‖ ≤ 0.85*‖v-x‖ := by
  obtain ⟨l,w,run,U,hU,hw,hz,n⟩ := h
  refine ⟨⟨U,hU,hz⟩,?_⟩
  have b := inner_error rip hx noise run
  obtain ⟨X,hX,hx⟩ := hx
  have r := rip X hX U hU U hU U hU
  simp only [sup_idem] at r
  have d := ModelCS.estimate (A := A) (n := data (A v) y - A x) r U le_sup_right
    (Submodule.sub_mem_sup hx hz) (U.sub_mem hw hz) (by
      intro t ht; rw [map_sub,show A x-A z+(data (A v) y-A x) = data (A v) y-A z by abel]
      exact n t ht)
  rw [sub_sub_sub_cancel_right,norm_sub_rev x z] at d
  linarith only [b,d,noise,norm_nonneg (v-x)]

def Regular (A : Vec V →ₗ[ℝ] Vec (Fin m)) (M : Finset (Submodule ℝ (Vec V))) (x : Vec V) :=
  FourRIP A (M : Set _) ∧ Stable A x (InModel M) ∧ Stable A (-x) (InModel M)

theorem one_round (ok : Regular A M x) (hx : x ∈ InModel M)
    (hv : v ∈ InModel M) (near : phaseDist v x ≤ radius*‖x‖)
    (h : Round A M (magnitude (A x)) v z) :
    z ∈ InModel M ∧ phaseDist z x ≤ 0.85*phaseDist v x := by
  unfold phaseDist at *
  rcases le_total ‖v-x‖ ‖v-(-x)‖ with a|a
  · rw [min_eq_left a] at near ⊢
    obtain ⟨mem,b⟩ := refitted ok.1 hx (by rw [data_mag]; exact ok.2.1 v hv near) h
    exact ⟨mem,(min_le_left _ _).trans b⟩
  rw [min_eq_right a] at near ⊢
  have hn : -x ∈ InModel M := by
    obtain ⟨U,hU,e⟩ := hx; exact ⟨U,hU,U.neg_mem e⟩
  have b := ok.2.2 v hv (by rwa [norm_neg])
  rw [map_neg,sign_free] at b
  obtain ⟨mem,d⟩ := refitted ok.1 hn (by rw [data_mag,map_neg]; exact b) h
  exact ⟨mem,(min_le_right _ _).trans d⟩

def Descent (A : Vec V →ₗ[ℝ] Vec (Fin m)) (M : Finset (Submodule ℝ (Vec V))) (x : Vec V) :=
  ∀ a : ℕ → Vec V, a 0 ∈ InModel M → phaseDist (a 0) x ≤ radius*‖x‖ →
    (∀ j, Round A M (magnitude (A x)) (a j) (a (j+1))) →
    ∀ j, a j ∈ InModel M ∧ phaseDist (a j) x ≤ (0.85:ℝ)^j * phaseDist (a 0) x ∧
      phaseDist (a (j+1)) x ≤ 0.85*phaseDist (a j) x

theorem trajectory (ok : Regular A M x) (hx : x ∈ InModel M) : Descent A M x := by
  intro a hv near steps j
  induction j with
  | zero => exact ⟨hv,by simp,(one_round ok hx hv near (steps 0)).2⟩
  | succ j ih =>
    have g := ih.2.1.trans ((mul_le_of_le_one_left
      (show 0 ≤ phaseDist (a 0) x from le_min (norm_nonneg _) (norm_nonneg _))
      (pow_le_one₀ (by norm_num) (by norm_num))).trans near)
    have t := one_round ok hx ih.1 g (steps j)
    have next := t.2.trans ((mul_le_of_le_one_left
      (show 0 ≤ phaseDist (a j) x from le_min (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans g)
    refine ⟨t.1,?_,(one_round ok hx t.1 next (steps (j+1))).2⟩
    rw [pow_succ',mul_assoc]
    exact t.2.trans (mul_le_mul_of_nonneg_left ih.2.1 (by norm_num))

def penalty (m s R : ℕ) :=
  (R:ℝ≥0∞)^4 * bound (4*s) m + (R * price m (2*s) + R * price m (2*s))

theorem gaussian_descent (hm : 0 < m) (sz : ∀ U ∈ M, finrank ℝ U ≤ s)
    (hx : x ∈ InModel M) :
    iid V m {r | ¬Descent (matrix r) M x} ≤ penalty m s M.card := by
  have aux (u : Vec V) (hu : u ∈ InModel M) :=
    stable_prob hm M id sz (X := InModel M) (fun _ e => e) hu
  have hn : -x ∈ InModel M := by
    obtain ⟨U,hU,e⟩ := hx; exact ⟨U,hU,U.neg_mem e⟩
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add (four_gaussian hm sz)
    ((measure_union_le _ _).trans (add_le_add (aux x hx) (aux _ hn)))))
  apply measure_mono
  intro r bad
  have h : ¬Regular (matrix r) M x := fun e => bad (trajectory e hx)
  exact (not_and_or.mp h).imp id not_and_or.mp

end Papers.StructuredPhase
