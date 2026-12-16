import Papers.Subspaces.Models

open scoped InnerProductSpace
open Real
namespace Papers.Subspaces
noncomputable section

def capture (c δ : ℝ) := c*(1-δ)-δ
def loss (c δ : ℝ) := √(1-(capture c δ)^2)
def spill (c δ : ℝ) := capture c δ * ((1+c)*√(1+δ)) / loss c δ
def contraction (c d δ : ℝ) := (1+d)*(δ+loss c δ)
def amplification (c d δ : ℝ) := (1+d)*(spill c δ+√(1+δ))

variable {c d δ : ℝ}

theorem loss_spec (ha : 0 ≤ capture c δ) (hb : capture c δ < 1) :
    0 < loss c δ ∧ loss c δ ^ 2 + capture c δ ^ 2 = 1 := by
  have hp : 0 < 1 - capture c δ ^ 2 := by nlinarith
  exact ⟨sqrt_pos.mpr hp,by rw [loss,sq_sqrt hp.le]; ring⟩

/-- Claim 14 with the necessary sign and domain restrictions.
No assumption that a*z-w is positive is used. -/
theorem tangent {a w x y z : ℝ} (ha : 0 ≤ a) (hb : a < 1) (hz : 0 ≤ z)
    (h : a*z-w ≤ x) (e : y^2 = z^2-x^2) :
    y ≤ √(1-a^2)*z + a*w/√(1-a^2) := by
  have hp : 0 < 1-a^2 := by nlinarith
  exact ApproxModels.missed ha (sqrt_pos.mpr hp) hz
    (by rw [sq_sqrt hp.le]; ring) (by linarith) h

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def ModelRIP (A : E →ₗ[ℝ] F) (M : Model E) (δ : ℝ) := ∀ W ∈ M, RIP A W δ

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {M N L : Model E} {H T : E → Submodule ℝ E} {A : E →ₗ[ℝ] F}
  {x old : E} {e : F}

def proxy (A : E →ₗ[ℝ] F) (y : F) (old : E) := LinearMap.adjoint A (y-A old)

def proposal (A : E →ₗ[ℝ] F) (y : F) (H : E → Submodule ℝ E) (old : E) :=
  let b := proxy A y old
  old + P (H b) b

/-- Algorithm 1 with n updates. The printed loop uses n = t + 1. -/
def iterate (A : E →ₗ[ℝ] F) (y : F) (H T : E → Submodule ℝ E) : ℕ → E
  | 0 => 0
  | n+1 =>
    let z := proposal A y H (iterate A y H T n)
    P (T z) z

theorem feasible (ht : Tail M N d T) (A : E →ₗ[ℝ] F) (y : F)
    (H : E → Submodule ℝ E) (n : ℕ) : Fits N (iterate A y H T n) := by
  cases n with
  | zero => exact ⟨T 0,(ht 0).1,(T 0).zero_mem⟩
  | succ n =>
    let z := proposal A y H (iterate A y H T n)
    exact ⟨T z,(ht z).1,((T z).orthogonalProjection z).property⟩

theorem local_proxy {U W : Submodule ℝ E} (rip : RIP A U δ) (hd : 0 ≤ δ)
    (hw : W ≤ U) (hr : x-old ∈ U) (e : F) :
    ‖P W (x-old)-P W (proxy A (A x+e) old)‖ ≤ δ*‖x-old‖+√(1+δ)*‖e‖ := by
  have proj (b v : E) (hv : v ∈ W) : ⟪P W b,v⟫_ℝ = ⟪b,v⟫_ℝ := by
    have h := W.orthogonalProjection_inner_eq_zero b v hv
    rw [inner_sub_left] at h
    exact (sub_eq_zero.mp h).symm
  exact ApproxModels.proxy_error rip hd (sqrt_nonneg _) (sq_sqrt (by positivity)).ge hw hr
    (W.orthogonalProjection _).property (W.orthogonalProjection _).property
    (proj _) (fun v hv => by
      rw [proj _ _ hv,proxy,LinearMap.adjoint_inner_left,map_sub,sub_add_eq_add_sub])

/-- Lemma 13, including the projected proxy error needed in (16). -/
theorem missed_component (hx : Fits M x) (ho : Fits N old) (e : F)
    (hh : Head (together M N) L c H) (rip : ModelRIP A (together (together M N) L) δ)
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 ≤ capture c δ) (hb : capture c δ < 1) :
    let b := proxy A (A x+e) old
    let r := x-old
    ‖r-P (H b) r‖ ≤ loss c δ*‖r‖ + spill c δ*‖e‖ ∧
    ‖P (H b) r-P (H b) b‖ ≤ δ*‖r‖+√(1+δ)*‖e‖ := by
  intro b r
  obtain ⟨U,hu,hx⟩ := hx
  obtain ⟨V,hv,ho⟩ := ho
  have mem : U ⊔ V ∈ together M N := ⟨U,hu,V,hv,rfl⟩
  have hr : x-old ∈ U ⊔ V := Submodule.sub_mem_sup hx ho
  have h := rip (U ⊔ V ⊔ H b) ⟨_,mem,_,(hh b).1,rfl⟩
  have hl := local_proxy h hd le_sup_left (Submodule.mem_sup_left hr) e
  rw [show P (U ⊔ V) (x-old) = x-old from
    Submodule.orthogonalProjection_eq_self_iff.mpr hr] at hl
  have hu' := local_proxy h hd le_sup_right (Submodule.mem_sup_left hr) e
  refine ⟨?_,hu'⟩
  have cap : capture c δ*‖r‖ - (1+c)*(√(1+δ)*‖e‖) ≤ ‖P (H b) r‖ := by
    have hl' := (norm_sub_norm_le r (P (U ⊔ V) b)).trans hl
    have ht := norm_sub_norm_le (P (H b) b) (P (H b) r)
    rw [norm_sub_rev] at ht
    unfold capture
    change ‖P (H b) r-P (H b) b‖ ≤ δ*‖r‖+√(1+δ)*‖e‖ at hu'
    change ‖r‖-‖P (U ⊔ V) b‖ ≤ δ*‖r‖+√(1+δ)*‖e‖ at hl'
    linarith only [ht,hu',mul_le_mul_of_nonneg_left hl' hc,(hh b).2 _ mem]
  have hq := loss_spec ha hb
  have py := energy (H b) r
  have m := ApproxModels.missed ha hq.1 (norm_nonneg _) hq.2
    (show ‖P (H b) r‖^2 + ‖r-P (H b) r‖^2 = ‖r‖^2 by linarith) cap
  unfold spill
  exact m.trans_eq (by ring)

theorem step (hx : Fits M x) (ho : Fits N old) (e : F)
    (hh : Head (together M N) L c H) (ht : Tail M N d T)
    (rip : ModelRIP A (together (together M N) L) δ)
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (ht' : 0 ≤ d) (ha : 0 ≤ capture c δ)
    (hb : capture c δ < 1) :
    let z := proposal A (A x+e) H old
    ‖x-P (T z) z‖ ≤ contraction c d δ*‖x-old‖ + amplification c d δ*‖e‖ := by
  intro z
  let b := proxy A (A x+e) old
  obtain ⟨h,g⟩ := missed_component hx ho e hh rip hd hc ha hb
  have bound := (triangle (x-old) (P (H b) (x-old)) (P (H b) b)).trans (add_le_add h g)
  rw [sub_sub] at bound
  change ‖x-z‖ ≤ _ at bound
  apply (prune (tail_at ht' ht hx z)).trans
  unfold contraction amplification
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ 1+d by positivity)]

/-- Equations (5), (6) and the ambient repair of (7), using P in place of I. -/
theorem projected_bounds {U : Submodule ℝ E} (h : RIP A U δ) (hd : 0 ≤ δ)
    (z : E) (y : F) :
    ‖P U (LinearMap.adjoint A y)‖ ≤ √(1+δ)*‖y‖ ∧
    ‖P U (LinearMap.adjoint A (A (P U z)))‖ ≤ (1+δ)*‖z‖ ∧
    ‖P U z-P U (LinearMap.adjoint A (A (P U z)))‖ ≤ δ*‖z‖ := by
  have hz : P U z ∈ U := (U.orthogonalProjection z).property
  have a := local_proxy (x := (0:E)) (old := 0) h hd le_rfl (by simp) y
  have b := local_proxy (x := P U z) (old := 0) h hd le_rfl (by simpa using hz) 0
  have eq : P U (P U z) = P U z := Submodule.orthogonalProjection_eq_self_iff.mpr hz
  have h0 : P U 0 = 0 := by simp [P]
  simp only [proxy,sub_zero,map_zero,zero_add,h0,zero_sub,norm_neg,norm_zero,mul_zero] at a
  simp only [proxy,sub_zero,map_zero,add_zero,eq,norm_zero,mul_zero] at b
  have p : ‖P U z‖ ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [energy U z,sq_nonneg ‖z-P U z‖]
  have t := b.trans (mul_le_mul_of_nonneg_left p hd)
  refine ⟨a,?_,t⟩
  have q := norm_sub_norm_le (P U (LinearMap.adjoint A (A (P U z)))) (P U z)
  rw [norm_sub_rev] at q
  linarith only [q,t,p]

theorem ambient_failure :
    let B := (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    RIP B ⊥ 0 ∧ 0*‖(1:ℝ)‖ < ‖(1:ℝ)-P ⊥ (LinearMap.adjoint B (B (P ⊥ 1)))‖ := by
  intro B
  have eq (z : ℝ) : P ⊥ z = 0 :=
    ((⊥ : Submodule ℝ ℝ).orthogonalProjection z).property
  exact ⟨fun u _ => by simp [B],by simp [eq]⟩

end
end Papers.Subspaces
