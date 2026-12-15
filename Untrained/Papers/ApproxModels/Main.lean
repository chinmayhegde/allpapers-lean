import Papers.Graph.Boost
import Papers.Restricted
import Papers.Core

open scoped InnerProductSpace
namespace Papers.ApproxModels
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Error of the projected proxy on any allowed support U. -/
theorem proxy_error {A : E →ₗ[ℝ] F} {S U : Submodule ℝ E} {δ k : ℝ}
    (rip : RIP A S δ) (hd : 0 ≤ δ) (hk : 0 ≤ k) (hk' : 1+δ ≤ k^2)
    (sub : U ≤ S) {r h t : E} {e : F} (hr : r ∈ S) (hh : h ∈ U) (ht : t ∈ U)
    (proj : ∀ v ∈ U, ⟪t,v⟫_ℝ = ⟪r,v⟫_ℝ)
    (proxy : ∀ v ∈ U, ⟪h,v⟫_ℝ = ⟪A r + e,A v⟫_ℝ) :
    ‖t-h‖ ≤ δ*‖r‖+k*‖e‖ := by
  have hv := U.sub_mem ht hh
  have hn := rip.noise (sub hv) (-e) hk hk'
  rw [inner_neg_left,norm_neg] at hn
  apply cancel_sq (norm_nonneg _) (by positivity)
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,proj _ hv,proxy _ hv,inner_add_left]
  linarith only [rip.cross hr (sub hv),hn]

/-- A tangent bound on the missed norm. No small-noise case split is needed. -/
theorem missed {a q R H T B : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hr : 0 ≤ R)
    (unit : q^2+a^2 = 1) (pyth : H^2+T^2 = R^2)
    (capture : a*R-B ≤ H) : T ≤ q*R+a*B/q := by
  have cs : a*H+q*T ≤ R := by
    apply le_of_sq_le_sq _ hr
    linarith only [sq_nonneg (a*T-q*H),congrArg (fun x : ℝ => x*(H^2+T^2)) unit,pyth]
  rw [← sub_le_iff_le_add',le_div_iff₀ hq]
  linarith only [cs,mul_le_mul_of_nonneg_left capture ha,congrArg (fun x : ℝ => x*R) unit]

/-- AM-IHT after the two restricted proxy estimates. The noise coefficient
is slightly smaller than the one in Theorem 11. -/
theorem iht {x old next h t p : E} {δ c d N q : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 0 ≤ c*(1-δ)-δ) (hq : 0 < q)
    (unit : q^2+(c*(1-δ)-δ)^2 = 1)
    (trueProxy : ‖x-old-p‖ ≤ δ*‖x-old‖+N)
    (headProxy : ‖t-h‖ ≤ δ*‖x-old‖+N)
    (head : c*‖p‖ ≤ ‖h‖)
    (orth : ⟪x-old-t,t⟫_ℝ = 0)
    (tail : ‖next-(old+h)‖ ≤ d*‖x-(old+h)‖) :
    ‖x-next‖ ≤ (1+d)*((δ+q)*‖x-old‖+N+(c*(1-δ)-δ)*((1+c)*N)/q) := by
  have tr := norm_sub_norm_le (x-old) p
  have th := norm_sub_norm_le h t
  rw [norm_sub_rev h t] at th
  have cap : (c*(1-δ)-δ)*‖x-old‖-(1+c)*N ≤ ‖t‖ := by
    linarith only [mul_le_mul_of_nonneg_left (tr.trans trueProxy) hc,head,th,headProxy]
  have py : ‖t‖^2+‖x-old-t‖^2 = ‖x-old‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at orth
    rw [norm_sub_sq_real]
    linarith
  apply (prune tail).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sub_sub]
  linarith only [triangle (x-old) t h,headProxy,missed ha hq (norm_nonneg _) unit py cap]

variable [FiniteDimensional ℝ E]

theorem projected_iht {A : E →ₗ[ℝ] F} {x old next p : E} {e : F}
    {U V : Submodule ℝ E} {δ c d q k : ℝ}
    (rip : RIP A (U ⊔ V) δ) (hr : x-old ∈ U)
    (hd : 0 ≤ δ) (hk : 0 ≤ k) (hk' : 1+δ ≤ k^2)
    (hc : 0 ≤ c) (ht : 0 ≤ d) (ha : 0 ≤ c*(1-δ)-δ) (hq : 0 < q)
    (unit : q^2+(c*(1-δ)-δ)^2 = 1)
    (adj : ∀ v, ⟪p,v⟫_ℝ = ⟪A x+e-A old,A v⟫_ℝ)
    (head : c*‖(U.orthogonalProjection p : E)‖ ≤ ‖(V.orthogonalProjection p : E)‖)
    (tail : ‖next-(old+(V.orthogonalProjection p : E))‖ ≤
      d*‖x-(old+(V.orthogonalProjection p : E))‖) :
    ‖x-next‖ ≤ (1+d)*((δ+q)*‖x-old‖+k*‖e‖+(c*(1-δ)-δ)*((1+c)*(k*‖e‖))/q) := by
  have proxy (W : Submodule ℝ E) (v : E) (hv : v ∈ W) :
      ⟪(W.orthogonalProjection p : E),v⟫_ℝ = ⟪A (x-old)+e,A v⟫_ℝ := by
    have h := W.orthogonalProjection_inner_eq_zero p v hv
    rw [inner_sub_left,adj] at h
    rw [map_sub,sub_add_eq_add_sub]
    exact (sub_eq_zero.mp h).symm
  have sub : x-old ∈ U ⊔ V := Submodule.mem_sup_left hr
  have left := proxy_error rip hd hk hk' le_sup_left sub
    (U.orthogonalProjection p).property hr (fun _ _ => rfl) (proxy U)
  have right := proxy_error rip hd hk hk' le_sup_right sub
    (V.orthogonalProjection p).property (V.orthogonalProjection (x-old)).property
    (fun v hv => by
      have z := V.orthogonalProjection_inner_eq_zero (x-old) v hv
      rw [inner_sub_left] at z
      exact (sub_eq_zero.mp z).symm) (proxy V)
  exact iht hc ht ha hq unit left right head
    (V.orthogonalProjection_inner_eq_zero (x-old) _ (V.orthogonalProjection (x-old)).property) tail
end Papers.ApproxModels

namespace Papers.ApproxModels
open Finset
section Amplify
variable {ι : Type} [DecidableEq ι]

/-- Run the oracle on the remaining mass. For an ℓp head set μ i = |x i|^p
and c = cH^p. This also applies to arbitrary nonnegative atomic measures. -/
def amplify (H : (ι → ℝ) → Finset ι) (μ : ι → ℝ) : ℕ → Finset ι
  | 0 => ∅
  | t+1 => let S := amplify H μ t
           S ∪ H (fun i => if i ∈ S then 0 else μ i)

theorem theorem18 (H : (ι → ℝ) → Finset ι) (M U : Finset ι → Prop)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (head : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → U (H w) ∧
      ∀ T, M T → c * ∑ i ∈ T, w i ≤ ∑ i ∈ H w, w i)
    (μ : ι → ℝ) (pos : ∀ i, 0 ≤ μ i) (t : ℕ) :
    Graph.unions U t (amplify H μ t) ∧
    ∀ T, M T → (1-(1-c)^t) * ∑ i ∈ T, μ i ≤ ∑ i ∈ amplify H μ t, μ i := by
  induction t with
  | zero => exact ⟨rfl,fun _ _ => by simp [amplify]⟩
  | succ t ih =>
    let S := amplify H μ t
    let w := fun i => if i ∈ S then 0 else μ i
    have hw := head w (fun i => by unfold w; split; exact le_rfl; exact pos i)
    have add (T : Finset ι) : ∑ i ∈ S ∪ T, μ i = (∑ i ∈ S, μ i) + ∑ i ∈ T, w i := by
      have e : (∑ i ∈ T, w i) = ∑ i ∈ T \ S, μ i := by
        rw [show T \ S = T.filter (fun i => i ∉ S) by ext; simp,sum_filter]
        exact sum_congr rfl (fun i _ => by simp [w])
      rw [e,← sum_union (disjoint_sdiff),union_sdiff_self_eq_union]
    refine ⟨⟨_,_,ih.1,hw.1,rfl⟩,fun T hT => ?_⟩
    have mono := sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁ := S) (s₂ := T))
      (fun i _ _ => pos i)
    rw [add] at mono
    change _ ≤ ∑ i ∈ S ∪ H w, μ i
    rw [add,pow_succ]
    have prev : (1-(1-c)^t) * ∑ i ∈ T, μ i ≤ ∑ i ∈ S, μ i := ih.2 T hT
    linarith only [mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr hc'),
      mul_le_mul_of_nonneg_left mono hc,hw.2 T hT]
end Amplify

theorem corollary12 (r : ℕ → ℝ) {α β ε : ℝ} (ha : 0 < α) (hl : α < 1)
    (hb : 0 ≤ β) (he : 0 < ε) (step : ∀ i, r (i+1) ≤ α*r i + β*ε)
    {n : ℕ} (budget : Real.log (r 0/ε) ≤ n*Real.log (1/α)) :
    r n ≤ (1+β/(1-α))*ε := by
  have u := sub_pos.mpr hl
  have h := iterate_bound r α (β*ε/(1-α)) ha.le (fun i => by
    rw [mul_div_cancel₀ _ u.ne']; exact step i) n
  have b : α^n*r 0 ≤ ε := by
    by_cases p : 0 < r 0
    swap
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp p)).trans he.le
    rw [← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity),
      one_div,inv_pow,← one_div,div_le_div_iff₀ he (by positivity),one_mul,mul_comm] at budget
    exact budget
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  linarith only [b,h,show 0 ≤ α^n*(β*ε/(1-α)) by positivity]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E]

/-- Theorem 13. The trial vector is a least-squares competitor in the merged
space. The tangent estimate avoids a case split for small residuals. -/
theorem am_cosamp {A : E →ₗ[ℝ] F} {x old next p z : E} {e : F}
    {U V : Submodule ℝ E} {δ c d q k l : ℝ}
    (rip : RIP A (U ⊔ V) δ) (hr : x-old ∈ U) (feas : x-z ∈ U ⊔ V)
    (hd : 0 ≤ δ) (hk : 0 ≤ k) (hk' : 1+δ ≤ k^2)
    (hl : 0 < l) (hl' : l^2 ≤ 1-δ)
    (hc : 0 ≤ c) (ht : 0 ≤ d) (ha : 0 ≤ c*(1-δ)-δ) (hq : 0 < q)
    (unit : q^2+(c*(1-δ)-δ)^2 = 1)
    (adj : ∀ v, ⟪p,v⟫_ℝ = ⟪A x+e-A old,A v⟫_ℝ)
    (head : c*‖(U.orthogonalProjection p : E)‖ ≤ ‖(V.orthogonalProjection p : E)‖)
    (ls : ∀ v ∈ V, ‖A x+e-A z‖ ≤ ‖A x+e-A (old+v)‖)
    (tail : ‖next-z‖ ≤ d*‖x-z‖) :
    ‖x-next‖ ≤ (1+d)*((k*(q*‖x-old‖+(c*(1-δ)-δ)*((1+c)*(k*‖e‖))/q) + 2*‖e‖)/l) := by
  let r := x-old
  let t : E := V.orthogonalProjection r
  let a : E := U.orthogonalProjection p
  let b : E := V.orthogonalProjection p
  have pr (W : Submodule ℝ E) (v : E) (hv : v ∈ W) :
      ⟪(W.orthogonalProjection p : E),v⟫_ℝ = ⟪A r+e,A v⟫_ℝ := by
    have h := W.orthogonalProjection_inner_eq_zero p v hv
    rw [inner_sub_left,adj] at h
    unfold r; rw [map_sub,sub_add_eq_add_sub]; exact (sub_eq_zero.mp h).symm
  have sub : r ∈ U ⊔ V := Submodule.mem_sup_left hr
  have left : ‖r-a‖ ≤ δ*‖r‖+k*‖e‖ := proxy_error rip hd hk hk' le_sup_left sub
    (U.orthogonalProjection p).property hr (fun _ _ => rfl) (pr U)
  have right : ‖t-b‖ ≤ δ*‖r‖+k*‖e‖ := proxy_error rip hd hk hk' le_sup_right sub
    (V.orthogonalProjection p).property (V.orthogonalProjection r).property
    (fun v hv => by
      have z := V.orthogonalProjection_inner_eq_zero r v hv
      rw [inner_sub_left] at z; exact (sub_eq_zero.mp z).symm) (pr V)
  have h := norm_sub_norm_le b t
  rw [norm_sub_rev] at h
  have cap : (c*(1-δ)-δ)*‖r‖-(1+c)*(k*‖e‖) ≤ ‖t‖ := by
    change c*‖a‖ ≤ ‖b‖ at head
    linarith only [mul_le_mul_of_nonneg_left ((norm_sub_norm_le r a).trans left) hc,head,h,right]
  have ht' : t ∈ V := (V.orthogonalProjection r).property
  have orth := V.orthogonalProjection_inner_eq_zero r t ht'
  change ⟪r-t,t⟫_ℝ = 0 at orth
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at orth
  have py : ‖t‖^2+‖r-t‖^2 = ‖r‖^2 := by rw [norm_sub_sq_real]; linarith
  have lo : l*‖x-z‖ ≤ ‖A (x-z)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_right hl' (sq_nonneg _)).trans (rip _ feas).1
  have up : ‖A (r-t)‖ ≤ k*‖r-t‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (rip _ (Submodule.sub_mem_sup hr ht')).2.trans (mul_le_mul_of_nonneg_right hk' (sq_nonneg _))
  have sol := ls t ht'
  rw [← sub_add_eq_add_sub,← map_sub,← sub_add_eq_add_sub,← map_sub,← sub_sub] at sol
  apply (prune tail).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hl]
  have a' := norm_sub_le (A (x-z)+e) e
  rw [add_sub_cancel_right] at a'
  change ‖A (x-z)+e‖ ≤ ‖A (r-t)+e‖ at sol
  change ‖x-z‖ * l ≤ k*(q*‖r‖+_)+_
  linarith only [lo,up,sol,a',norm_add_le (A (r-t)) e,
    mul_le_mul_of_nonneg_left (missed ha hq (norm_nonneg _) unit py cap) hk]
end Papers.ApproxModels
