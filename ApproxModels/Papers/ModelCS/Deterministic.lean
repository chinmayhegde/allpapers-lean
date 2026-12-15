import Papers.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped InnerProductSpace
namespace Papers.ModelCS
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {A : E →ₗ[ℝ] F} {S : Submodule ℝ E} {n : F}

/-- The proxy is represented by its adjoint identity. Only the comparison
with the true residual is needed from the best two-model approximation. -/
theorem identify (rip : RIP A S 0.1) {s h p : E} (hs : s ∈ S) (hh : h ∈ S)
    (proxy : ∀ v : E, ⟪p,v⟫_ℝ = ⟪A s + n,A v⟫_ℝ)
    (best : ‖h-p‖ ≤ ‖s-p‖) :
    ‖s-h‖ ≤ 0.2*‖s‖ + 2.1*‖n‖ := by
  have hc := rip.cross hs (S.sub_mem hs hh)
  have hn := rip.noise (S.sub_mem hh hs) n (r := 1.05) (by norm_num) (by norm_num)
  rw [norm_sub_rev h s, map_sub, inner_sub_right] at hn
  rw [map_sub, inner_sub_right, inner_sub_right] at hc
  have hb := pow_le_pow_left₀ (norm_nonneg _) best 2
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm p h, real_inner_comm p s,
    proxy, proxy, inner_add_left, inner_add_left] at hb
  rw [real_inner_self_eq_norm_sq] at hc
  apply cancel_sq (norm_nonneg _) (by positivity)
  rw [norm_sub_sq_real s h]
  linarith only [hc,hn,hb]

/-- Least squares on the merged space. Compare its error to any feasible approximation. -/
theorem estimate (rip : RIP A S 0.1) (T : Submodule ℝ E) [T.HasOrthogonalProjection]
    (sub : T ≤ S) {d z : E} (hd : d ∈ S) (hz : z ∈ T)
    (normal : ∀ v ∈ T, ⟪A d+n,A v⟫_ℝ = 0) :
    0.9 * ‖d‖ ≤ ‖d-z‖ + 1.05*‖n‖ := by
  let w : E := T.orthogonalProjection d
  have hw : w ∈ T := (T.orthogonalProjection d).property
  have ho : ∀ v ∈ T, ⟪d-w,v⟫_ℝ = 0 := T.orthogonalProjection_inner_eq_zero d
  have hp := ho w hw
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hp
  have he := normal w hw
  rw [inner_add_left] at he
  have small : ‖w‖ ≤ 0.1*‖d‖ + 1.05*‖n‖ := by
    apply cancel_sq (norm_nonneg _) (by positivity)
    have hn := rip.noise (sub hw) (-n) (r := 1.05) (by norm_num) (by norm_num)
    rw [inner_neg_left, norm_neg] at hn
    linarith only [rip.cross hd (sub hw), hp, he, hn]
  have near : ‖d-w‖ ≤ ‖d-z‖ := by
    have h0 := ho (w-z) (T.sub_mem hw hz)
    have eq : d-z = d-w + (w-z) := by abel
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [eq, norm_add_sq_real, h0]
    nlinarith [sq_nonneg ‖w-z‖]
  have tri := triangle d w 0
  simp only [sub_zero] at tri
  linarith only [tri,near,small]

def Model (M : Set (Submodule ℝ E)) (x : E) : Prop := ∃ U ∈ M, x ∈ U

def FourRIP (A : E →ₗ[ℝ] F) (M : Set (Submodule ℝ E)) : Prop :=
  ∀ X ∈ M, ∀ O ∈ M, ∀ Y ∈ M, ∀ Z ∈ M, RIP A (X ⊔ (O ⊔ (Y ⊔ Z))) 0.1

/-- One execution of Algorithm 1, with arbitrary tie breaking. -/
def Step (A : E →ₗ[ℝ] F) (M : Set (Submodule ℝ E)) (y : F) (old next : E) : Prop :=
  ∃ O ∈ M, old ∈ O ∧ ∃ Y ∈ M, ∃ Z ∈ M, ∃ p h b : E,
    (∀ v, ⟪p,v⟫_ℝ = ⟪y-A old,A v⟫_ℝ) ∧ h ∈ Y ⊔ Z ∧
    (∀ U ∈ M, ∀ V ∈ M, ∀ v ∈ U ⊔ V, ‖h-p‖ ≤ ‖v-p‖) ∧
    b ∈ O ⊔ (Y ⊔ Z) ∧ (∀ v ∈ O ⊔ (Y ⊔ Z), ⟪y-A b,A v⟫_ℝ = 0) ∧
    Model M next ∧ (∀ v, Model M v → ‖next-b‖ ≤ ‖v-b‖)

variable [FiniteDimensional ℝ E] {M : Set (Submodule ℝ E)} {x : E}

theorem contraction (rip : FourRIP A M) (hx : Model M x) {old next : E}
    (step : Step A M (A x+n) old next) :
    ‖x-next‖ ≤ 0.5 * ‖x-old‖ + 7.5 * ‖n‖ := by
  obtain ⟨X,hX,hxX⟩ := hx
  obtain ⟨O,hO,ho,Y,hY,Z,hZ,p,h,b,hp,hh,best,hb,normal,_,pr⟩ := step
  let T := O ⊔ (Y ⊔ Z)
  let S := X ⊔ T
  have hR : RIP A S 0.1 := rip X hX O hO Y hY Z hZ
  have inc : T ≤ S := le_sup_right
  have hxS : x ∈ S := (show X ≤ S from le_sup_left) hxX
  have hoT : old ∈ T := (show O ≤ T from le_sup_left) ho
  have hhT : h ∈ T := (show Y ⊔ Z ≤ T from le_sup_right) hh
  have hs : x-old ∈ X ⊔ O := Submodule.sub_mem_sup hxX ho
  have hi := identify (n := n) hR (S.sub_mem hxS (inc hoT)) (inc hhT)
    (fun v => by rw [hp, map_sub, add_sub_right_comm]) (best X hX O hO _ hs)
  have he := estimate (n := n) hR T inc (S.sub_mem hxS (inc hb))
    (T.sub_mem (T.add_mem hoT hhT) hb)
    (fun v hv => by rw [map_sub, sub_add_eq_add_sub, normal v hv])
  rw [show x-b-(old+h-b) = x-old-h by abel] at he
  have hpr := prune (c := 1) (x := x) (z := next) (y := b)
    (by simpa using pr x ⟨X,hX,hxX⟩)
  linarith only [hi,he,hpr,norm_nonneg (x-old),norm_nonneg n]

/-- Baraniuk, Cevher, Duarte and Hegde, Theorem 4, equation (13). -/
theorem theorem4 (rip : FourRIP A M) (hx : Model M x) (a : ℕ → E) (init : a 0 = 0)
    (steps : ∀ i, Step A M (A x+n) (a i) (a (i+1))) (i : ℕ) :
    ‖x-a i‖ ≤ (1/2:ℝ)^i * ‖x‖ + 15 * ‖n‖ := by
  have h := iterate_bound (fun j => ‖x-a j‖) (1/2) (15*‖n‖) (by norm_num)
    (fun j => by dsimp; linarith only [contraction rip hx (steps j)]) i
  rw [init,sub_zero] at h
  linarith only [h, show 0 ≤ (1/2:ℝ)^i * ‖n‖ by positivity]

/-- A model IHT step needs only a three-model space. -/
def ThreeRIP (A : E →ₗ[ℝ] F) (M : Set (Submodule ℝ E)) : Prop :=
  ∀ X ∈ M, ∀ O ∈ M, ∀ Y ∈ M, RIP A (X ⊔ (O ⊔ Y)) 0.1

def HardStep (A : E →ₗ[ℝ] F) (M : Set (Submodule ℝ E)) (y : F) (old next : E) : Prop :=
  Model M next ∧ ∃ p : E, (∀ v, ⟪p,v⟫_ℝ = ⟪y-A old,A v⟫_ℝ) ∧
    ∀ v, Model M v → ‖next-(old+p)‖ ≤ ‖v-(old+p)‖

omit [FiniteDimensional ℝ E] in
theorem iht (rip : ThreeRIP A M) (hx : Model M x) (a : ℕ → E) (init : a 0 = 0)
    (steps : ∀ i, HardStep A M (A x+n) (a i) (a (i+1))) (i : ℕ) :
    ‖x-a i‖ ≤ (1/5:ℝ)^i * ‖x‖ + 3*‖n‖ := by
  have ha (j : ℕ) : Model M (a j) := by
    cases j with
    | zero =>
      obtain ⟨X,hX,_⟩ := hx
      exact ⟨X,hX,init.symm ▸ X.zero_mem⟩
    | succ j => exact (steps j).1
  induction i with
  | zero => rw [init,sub_zero,pow_zero,one_mul]; exact le_add_of_nonneg_right (by positivity)
  | succ i ih =>
    obtain ⟨X,hX,hxX⟩ := hx
    obtain ⟨O,hO,ho⟩ := ha i
    obtain ⟨⟨Y,hY,hy⟩,p,hp,best⟩ := steps i
    let S := X ⊔ (O ⊔ Y)
    have inc : O ⊔ Y ≤ S := le_sup_right
    have h1 : x-a i ∈ S := S.sub_mem ((show X ≤ S from le_sup_left) hxX)
      (inc ((show O ≤ O ⊔ Y from le_sup_left) ho))
    have h2 : a (i+1)-a i ∈ S := inc (by rw [sup_comm]; exact Submodule.sub_mem_sup hy ho)
    have hh := best x ⟨X,hX,hxX⟩
    rw [← sub_sub,← sub_sub] at hh
    have hi := identify (n := n) (p := p) (rip X hX O hO Y hY) h1 h2
      (fun v => by rw [hp,map_sub,add_sub_right_comm]) hh
    rw [sub_sub_sub_cancel_right] at hi
    rw [pow_succ (1/5:ℝ)]
    linarith only [hi,ih,norm_nonneg n]

/-- A finite harmonic tail starting at 2, proven by telescoping log. -/
theorem harmonicTail (m : ℕ) :
    ∑ i ∈ Finset.range m, (1:ℝ)/((i:ℝ)+2) ≤ Real.log ((m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num]
    have h := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/(m+2) by positivity)
    rw [Real.log_div (by positivity) (by positivity),
      show ((m:ℝ)+1)/(m+2)-1 = -(1/((m:ℝ)+2)) by field_simp; ring] at h
    linarith

omit [FiniteDimensional ℝ E] in
theorem tail_bound {m : ℕ} (b : ℕ → E) {B : ℝ} (hB : 0 ≤ B)
    (blocks : ∀ j < m, ‖A (b j)‖ ≤ B * (1 / ((j:ℝ)+2))) :
    ‖A (∑ j ∈ Finset.range m, b j)‖ ≤ B*Real.log ((m:ℝ)+1) := by
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonicTail m) hB)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => blocks j (Finset.mem_range.mp hj))

/-- Theorem 5 with the combined block estimate from the RAmP argument
exposed. m is the number of blocks beyond the first. -/
theorem compressible (rip : FourRIP A M) {u : E} (hu : Model M u)
    (a : ℕ → E) (init : a 0 = 0)
    (steps : ∀ i, Step A M (A x+n) (a i) (a (i+1)))
    {B : ℝ} (hB : 0 ≤ B) (small : ‖x-u‖ ≤ B) (shorter : ‖u‖ ≤ ‖x‖)
    {m : ℕ} (b : ℕ → E) (split : x-u = ∑ j ∈ Finset.range m, b j)
    (blocks : ∀ j < m, ‖A (b j)‖ ≤ (1.05*B) * (1 / ((j:ℝ)+2))) (i : ℕ) :
    ‖x-a i‖ ≤ (1/2:ℝ)^i*‖x‖ + 35*‖n‖ + 35*B*(1+Real.log ((m:ℝ)+1)) := by
  have he : A u+(A (x-u)+n) = A x+n := by rw [map_sub]; abel
  have h := theorem4 (n := A (x-u)+n) rip hu a init (by rw [he]; exact steps) i
  have ht := tail_bound b (by positivity) blocks
  rw [← split] at ht
  linarith only [h,ht,triangle x u (a i),norm_add_le (A (x-u)) n,small,
    mul_le_mul_of_nonneg_left shorter (show 0 ≤ (1/2:ℝ)^i by positivity),
    norm_nonneg n,hB,mul_nonneg hB (Real.log_nonneg (show 1 ≤ (m:ℝ)+1 by simp))]

/- One annulus of the nested approximation path. D absorbs K^(-s) and
the model compressibility seminorm. -/
omit [FiniteDimensional ℝ E] in
theorem ramp_block {s j D L : ℝ} (hs : 0 ≤ s) (hj : 2 ≤ j) (hd : 0 ≤ D) (hl : 0 ≤ L)
    {u v : E} (prev : ‖x-u‖ ≤ D/(j-1)^s) (curr : ‖x-v‖ ≤ D/j^s)
    (ramp : ‖A (v-u)‖ ≤ L*j^(s-1)*‖v-u‖) :
    ‖A (v-u)‖ ≤ L*((2:ℝ)^s+1)*D*(1/j) := by
  have jp : 0 < j := by linarith
  have jm : 0 < j-1 := by linarith
  have t := triangle v x u
  rw [norm_sub_rev v x] at t
  have bound : j^s/(j-1)^s ≤ (2:ℝ)^s := by
    rw [← Real.div_rpow jp.le jm.le]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ jm).mpr (by linarith)) hs
  have a : j^s * ‖x-u‖ ≤ D*(2:ℝ)^s := by
    calc
      _ ≤ j^s * (D/(j-1)^s) := mul_le_mul_of_nonneg_left prev (by positivity)
      _ = D * (j^s/(j-1)^s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hd
  have b := (le_div_iff₀ (show 0 < j^s by positivity)).mp curr
  have c : j^s*‖v-u‖ ≤ ((2:ℝ)^s+1)*D := by
    linarith only [a,b,mul_le_mul_of_nonneg_left t (show 0 ≤ j^s by positivity)]
  apply ramp.trans
  rw [Real.rpow_sub_one jp.ne' s]
  rw [div_eq_mul_inv,one_div]
  linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ L*j⁻¹ by positivity)]

/- Theorem 3 on a finite nested approximation path with m+1 blocks. -/
omit [FiniteDimensional ℝ E] in
theorem theorem3 {s D L : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ D) (hl : 0 ≤ L)
    {m : ℕ} (u : ℕ → E) (last : u m = x)
    (decay : ∀ i ≤ m, ‖x-u i‖ ≤ D/((i:ℝ)+1)^s)
    (ramp : ∀ i < m, ‖A (u (i+1)-u i)‖ ≤ L*((i:ℝ)+2)^(s-1)*‖u (i+1)-u i‖) :
    ‖A (x-u 0)‖ ≤ L*((2:ℝ)^s+1)*D*Real.log ((m:ℝ)+1) := by
  have sum : ∑ i ∈ Finset.range m, (u (i+1)-u i) = x-u 0 := by
    rw [Finset.sum_range_sub,last]
  rw [← sum]
  apply tail_bound (A := A) (fun i => u (i+1)-u i) (by positivity)
  intro i hi
  apply ramp_block (x := x) hs (show 2 ≤ (i:ℝ)+2 by simp) hd hl _ _ (ramp i hi)
  · rw [show (i:ℝ)+2-1 = i+1 by ring]
    exact decay i hi.le
  · simpa only [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num] using decay (i+1) hi

/-- Theorem 5 for an arbitrary nested path satisfying the paper's
compressibility and RAmP inequalities. -/
theorem theorem5 (rip : FourRIP A M) {s D : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ D)
    {m : ℕ} (u : ℕ → E) (last : u m = x)
    (hu : Model M (u 0)) (shorter : ‖u 0‖ ≤ ‖x‖)
    (decay : ∀ i ≤ m, ‖x-u i‖ ≤ D/((i:ℝ)+1)^s)
    (ramp : ∀ i < m, ‖A (u (i+1)-u i)‖ ≤ 1.05*((i:ℝ)+2)^(s-1)*‖u (i+1)-u i‖)
    (a : ℕ → E) (init : a 0 = 0)
    (steps : ∀ i, Step A M (A x+n) (a i) (a (i+1))) (i : ℕ) :
    ‖x-a i‖ ≤ (1/2:ℝ)^i*‖x‖ + 35*‖n‖ +
      35*(((2:ℝ)^s+1)*D)*(1+Real.log ((m:ℝ)+1)) := by
  have small : ‖x-u 0‖ ≤ D := by simpa using decay 0 (Nat.zero_le m)
  apply compressible rip hu a init steps (by positivity)
    (small.trans (by nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^s by positivity) hd])) shorter
    (m := m) (fun j => u (j+1)-u j) (by rw [Finset.sum_range_sub,last])
  intro j hj
  rw [← mul_assoc (1.05:ℝ)]
  apply ramp_block (x := x) hs (show 2 ≤ (j:ℝ)+2 by simp) hd (by norm_num) _ _ (ramp j hj)
  · rw [show (j:ℝ)+2-1 = j+1 by ring]
    exact decay j hj.le
  · simpa only [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num] using decay (j+1) hj

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem next_group {K : ℕ} (hk : 0 < K) (prev curr : Fin K → ℝ)
    (hc : ∀ i, 0 ≤ curr i) (sorted : ∀ i j, curr i ≤ prev j)
    {z : E} (energy : ‖z‖^2 = ∑ i, curr i ^ 2) :
    ‖z‖ ≤ (∑ i, prev i) / Real.sqrt K := by
  have hp : (0:ℝ) < K := by exact_mod_cast hk
  have cap (i : Fin K) : curr i ≤ (∑ j, prev j)/(K:ℝ) := by
    rw [le_div_iff₀ hp,mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => sorted i j)
  have pos : 0 ≤ ∑ i, prev i := Finset.sum_nonneg
    (fun i _ => (hc i).trans (sorted i i))
  apply le_of_sq_le_sq _ (by positivity)
  rw [energy,div_pow,Real.sq_sqrt hp.le]
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (hc i) (cap i) 2)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

theorem theorem6 (rip : FourRIP A M) {u : E} (hu : Model M u) (shorter : ‖u‖ ≤ ‖x‖)
    (a : ℕ → E) (init : a 0 = 0) (steps : ∀ i, Step A M (A x+n) (a i) (a (i+1)))
    (K m : ℕ) (hk : 0 < K) (b : ℕ → E) (col : ℕ → Fin K → ℝ)
    (split : x-u = b 0 + ∑ j ∈ Finset.range m, b (j+1))
    (member : ∀ j ≤ m, Model M (b j)) (first : ‖b 0‖ ≤ ‖x-u‖)
    (pos : ∀ j i, 0 ≤ col j i)
    (order : ∀ j < m, ∀ i l, col (j+1) i ≤ col j l)
    (energy : ∀ j ≤ m, ‖b j‖^2 = ∑ i, col j i ^ 2) (t : ℕ) :
    let mixed := ∑ j ∈ Finset.range (m+1), ∑ i, col j i
    ‖x-a t‖ ≤ (1/2:ℝ)^t*‖x‖ + 20*(‖x-u‖+mixed / Real.sqrt K + ‖n‖) := by
  have bound (j : ℕ) (hj : j ≤ m) : ‖A (b j)‖ ≤ 1.05*‖b j‖ := by
    obtain ⟨U,hU,hb⟩ := member j hj
    have h := (rip U hU U hU U hU U hU _ (Submodule.mem_sup_left hb)).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]; linarith only [h,sq_nonneg ‖b j‖]
  let L := ∑ j ∈ Finset.range (m+1), ∑ i, col j i
  have aux : ‖A (x-u)‖ ≤ 1.05*(‖x-u‖+L / Real.sqrt K) := by
    rw [split,map_add,map_sum,mul_add]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [← split]
      exact (bound 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left first (by norm_num))
    apply (norm_sum_le _ _).trans
    unfold L
    rw [Finset.sum_div,Finset.mul_sum,Finset.sum_range_succ]
    apply le_trans _ (le_add_of_nonneg_right (by
      apply mul_nonneg (by norm_num)
      exact div_nonneg (Finset.sum_nonneg fun i _ => pos _ i) (Real.sqrt_nonneg _)))
    apply Finset.sum_le_sum
    intro i hi
    have lt := Finset.mem_range.mp hi
    exact (bound (i+1) lt).trans (mul_le_mul_of_nonneg_left
      (next_group hk _ _ (pos _) (order i lt) (energy _ lt)) (by norm_num))
  have eq : A u + (A (x-u)+n) = A x+n := by rw [map_sub]; abel
  have recov := theorem4 (n := A (x-u)+n) rip hu a init (by rw [eq]; exact steps) t
  have lp : 0 ≤ L := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pos _ _))
  dsimp only
  linarith only [recov,aux,norm_add_le (A (x-u)) n,triangle x u (a t),
    mul_le_mul_of_nonneg_left shorter (show 0 ≤ (1/2:ℝ)^t by positivity),
    norm_nonneg n,norm_nonneg (x-u),div_nonneg lp (Real.sqrt_nonneg (K:ℝ))]
end Papers.ModelCS
