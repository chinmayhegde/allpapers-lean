import Papers.Subspaces.Models
import Papers.Graph.Boost

namespace Papers.Subspaces
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def err (b : E) (U : Submodule ℝ E) := ‖b-P U b‖^2

def Oracle (b : E) (M : Model E) (g : Submodule ℝ E → ℝ)
    (α : ℝ) (O : ℝ → Submodule ℝ E) :=
  ∀ p, 0 ≤ p → O p ∈ M ∧ ∀ W ∈ M,
    ‖P W b‖^2 - p*g W ≤ ‖P (O p) b‖^2 - p/α*g (O p)

variable {b : E} {M : Model E} {g : Submodule ℝ E → ℝ}
  {O : ℝ → Submodule ℝ E} {W : Submodule ℝ E} {p α k : ℝ}

/-- Pointwise form of Lemma 20, including arbitrary real penalties. -/
theorem oracle_duality {U : Submodule ℝ E}
    (h : ‖P W b‖^2 - p*g W ≤ ‖P U b‖^2 - p/α*g U) :
    err b U + p/α*g U ≤ err b W + p*g W := by
  unfold err
  linarith only [energy W b,energy U b,h]

theorem penalized (ho : Oracle b M g α O) (hp : 0 ≤ p) (hw : W ∈ M) :
    err b (O p) + p/α*g (O p) ≤ err b W + p*g W :=
  oracle_duality ((ho p hp).2 W hw)

theorem err_zero : err b W = 0 ↔ b ∈ W := by
  rw [err,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm]
  exact Submodule.orthogonalProjection_eq_self_iff

variable {d : ℕ}

abbrev ImageSpace (d : ℕ) := Graph.Vec (Fin d)

/-- The same-piece relation can be any partition's relation. -/
def Blocks (U : Submodule ℝ (ImageSpace d)) :=
  ∃ same : Fin d → Fin d → Prop, ∀ x, x ∈ U ↔ ∀ i j, same i j → x i = x j

def Separated (x : ImageSpace d) (Δ : ℝ) :=
  0 < Δ ∧ ∀ i j, x i ≠ x j → Δ ≤ |x i-x j|

open Classical in
def spacing (x : ImageSpace d) : ℝ :=
  let s := (Finset.univ.image (fun ij : Fin d × Fin d => |x ij.1 - x ij.2|)).erase 0
  if h : s.Nonempty then s.min' h else 1

theorem spacing_spec (x : ImageSpace d) : Separated x (spacing x) := by
  classical
  let s := (Finset.univ.image (fun ij : Fin d × Fin d => |x ij.1 - x ij.2|)).erase 0
  have mem (i j) (h : x i ≠ x j) : |x i-x j| ∈ s :=
    Finset.mem_erase.mpr ⟨(abs_pos.mpr (sub_ne_zero.mpr h)).ne',
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩
  change Separated x (if h : s.Nonempty then s.min' h else 1)
  split
  next h =>
    refine ⟨?_,fun i j hij => Finset.min'_le _ _ (mem i j hij)⟩
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp (s.min'_mem h)
    obtain ⟨ij,_,he⟩ := Finset.mem_image.mp hm
    exact lt_of_le_of_ne (he ▸ abs_nonneg _) (Ne.symm hn)
  next h => exact ⟨zero_lt_one,fun i j hij => (h ⟨_,mem i j hij⟩).elim⟩

def gap (d : ℕ) (Δ : ℝ) := Δ^2/(d:ℝ)^2

theorem coordinate (x : ImageSpace d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |x j|^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem histogram_gap {x : ImageSpace d} {U : Submodule ℝ (ImageSpace d)} {Δ : ℝ}
    (hu : Blocks U) (hs : Separated x Δ) (hx : x ∉ U) : gap d Δ ≤ err x U := by
  obtain ⟨same,h⟩ := hu
  rw [h x] at hx
  push_neg at hx
  obtain ⟨i,j,hij,hne⟩ := hx
  have hd : 2 ≤ d := by
    have ne : i.val ≠ j.val := fun e => hne (congrArg x (Fin.ext e))
    omega
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  let y := P U x
  have eq : y i = y j := (h y).mp (U.orthogonalProjection x).property i j hij
  have diff : x i - x j = (x-y) i - (x-y) j := by simp [eq]
  have a := hs.2 i j hne
  rw [diff] at a
  have b := a.trans ((abs_sub _ _).trans (add_le_add (coordinate _ i) (coordinate _ j)))
  have c : Δ ≤ d*‖x-y‖ := by linarith [mul_le_mul_of_nonneg_right hd' (norm_nonneg (x-y))]
  rw [gap,div_le_iff₀ (by positivity),err,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ hs.1.le c _

def price (D k : ℝ) := D/(2*k)

theorem exact_fit {D : ℝ} (ho : Oracle b M g α O) (hg : ∀ U ∈ M, 0 ≤ g U)
    (ha : 0 < α) (hk : 0 < k) (hd : 0 < D)
    (sep : ∀ U ∈ M, b ∉ U → D ≤ err b U)
    (hw : W ∈ M) (hc : g W ≤ k) (hx : b ∈ W) :
    b ∈ O (price D k) ∧ g (O (price D k)) ≤ α*k := by
  let q := price D k
  have hp : 0 < q := by unfold q price; positivity
  have hp' : q*k = D/2 := by unfold q price; field_simp; ring
  have hm := (ho q hp.le).1
  have h := penalized ho hp.le hw
  rw [err_zero.mpr hx,zero_add] at h
  have t := h.trans (mul_le_mul_of_nonneg_left hc hp.le)
  have e : b ∈ O q := by
    apply Classical.byContradiction
    intro hz
    have hsep := sep _ hm hz
    linarith only [t,hsep,hp',hd,mul_nonneg (div_pos hp ha).le (hg _ hm)]
  rw [err_zero.mpr e, zero_add,div_mul_eq_mul_div,div_le_iff₀ ha] at t
  exact ⟨e,le_of_mul_le_mul_left (by linarith only [t]) hp⟩

variable {ν ξ D : ℝ}

def bisect (O : ℝ → Submodule ℝ E) (g : Submodule ℝ E → ℝ) (cap : ℝ) :
    ℕ → ℝ → ℝ → Submodule ℝ E
  | 0, _, u => O u
  | n+1, l, u =>
    let m := (l+u)/2
    if cap < g (O m) then bisect O g cap n m u else bisect O g cap n l m

theorem expensive (ho : Oracle b M g α O) (ha : 0 < α) (hp : 0 ≤ p)
    (hw : W ∈ M) (hc : g W ≤ k) (h : ν*α*k ≤ g (O p)) :
    (ν-1)*p*k ≤ err b W := by
  have h1 := (penalized ho hp hw).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hp))
  have h2 := mul_le_mul_of_nonneg_left h (div_nonneg hp ha.le)
  rw [show p/α*(ν*α*k) = ν*p*k by field_simp; ring] at h2
  have h3 : 0 ≤ err b (O p) := sq_nonneg _
  linarith only [h1,h2,h3]

theorem bracket (ho : Oracle b M g α O) (hg : ∀ U ∈ M, 0 ≤ g U)
    (ha : 0 < α) (hv : 1 < ν)
    (hw : W ∈ M) (hc : g W ≤ k) (n : ℕ) (l u : ℝ)
    (hl : 0 ≤ l) (hu : l ≤ u) (low : (ν-1)*l*k ≤ err b W)
    (high : g (O u) ≤ ν*α*k) (width : (u-l)*k ≤ 2^n*(ξ*err b W)) :
    let U := bisect O g (ν*α*k) n l u
    U ∈ M ∧ g U ≤ ν*α*k ∧ err b U ≤ (1+1/(ν-1)+ξ)*err b W := by
  induction n generalizing l u with
  | zero =>
    rw [bisect]
    have hp := hl.trans hu
    have hm := (ho u hp).1
    refine ⟨hm,high,?_⟩
    rw [pow_zero,one_mul] at width
    have t := penalized ho hp hw
    have a : l*k ≤ err b W/(ν-1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith only [low]
    have u1 : err b (O u) ≤ err b W + err b W/(ν-1) + ξ*err b W := by
      linarith only [a,width,t,mul_nonneg (div_nonneg hp ha.le) (hg _ hm),
        mul_le_mul_of_nonneg_left hc hp]
    exact u1.trans_eq (by ring)
  | succ n ih =>
    rw [pow_succ] at width
    simp only [bisect]
    have hm : 0 ≤ (l+u)/2 := by linarith
    by_cases h : ν*α*k < g (O ((l+u)/2))
    · rw [if_pos h]
      exact ih _ _ hm (by linarith) (expensive ho ha hm hw hc h.le) high
        (by linarith only [width])
    · rw [if_neg h]
      exact ih _ _ hl (by linarith) low (le_of_not_gt h) (by linarith only [width])

def endpoint (b : E) (D ν k : ℝ) := (‖b‖^2+D)/((ν-1)*k)
def fuel (b : E) (D ν ξ k : ℝ) :=
  ⌈Real.log (endpoint b D ν k*k/(ξ*D)) / Real.log 2⌉₊

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem fuel_bound (b : E) (hd : 0 < D) (hv : 1 < ν) (hx : 0 < ξ) (hk : 0 < k) :
    endpoint b D ν k*k ≤ 2^(fuel b D ν ξ k)*(ξ*D) := by
  have hp : 0 < endpoint b D ν k := by
    have : 0 < ν-1 := by linarith
    unfold endpoint
    positivity
  rw [← div_le_iff₀ (by positivity),← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,← div_le_iff₀ (Real.log_pos (by norm_num))]
  exact Nat.le_ceil _

open Classical in
def histogramTail (b : E) (O : ℝ → Submodule ℝ E) (g : Submodule ℝ E → ℝ) (D ν α ξ k : ℝ) :=
  let U := O (price D k)
  if err b U = 0 ∧ g U ≤ α*k then U
  else bisect O g (ν*α*k) (fuel b D ν ξ k) 0 (endpoint b D ν k)

theorem tail_search (ho : Oracle b M g α O) (hg : ∀ U ∈ M, 0 ≤ g U)
    (ha : 0 < α) (hk : 0 < k) (hd : 0 < D) (hv : 1 < ν) (hx : 0 < ξ)
    (sep : ∀ U ∈ M, b ∉ U → D ≤ err b U)
    (hw : W ∈ M) (hc : g W ≤ k) :
    let U := histogramTail b O g D ν α ξ k
    U ∈ M ∧ g U ≤ ν*α*k ∧ err b U ≤ (1+1/(ν-1)+ξ)*err b W := by
  have hp : 0 < ν-1 := by linarith
  have he : 0 ≤ err b W := sq_nonneg _
  simp only [histogramTail]
  split
  next h =>
    refine ⟨(ho _ (by unfold price; positivity)).1,h.2.trans ?_,?_⟩
    · linarith only [mul_nonneg hp.le (mul_pos ha hk).le]
    · rw [h.1]; positivity
  next h =>
    have hn : b ∉ W := by
      intro hW
      have t := exact_fit ho hg ha hk hd sep hw hc hW
      exact h ⟨err_zero.mpr t.1,t.2⟩
    let u := endpoint b D ν k
    have hu : 0 < u := by unfold u endpoint; positivity
    have hu' : (ν-1)*u*k = ‖b‖^2 + D := by unfold u endpoint; field_simp; ring
    refine bracket ho hg ha hv hw hc _ _ _ le_rfl hu.le (by simpa using he) ?_ ?_
    · apply le_of_not_gt
      intro h'
      have t := expensive ho ha hu.le hw hc h'.le
      unfold err at t
      linarith only [t,hu',hd,energy W b,sq_nonneg ‖P W b‖]
    · rw [sub_zero]
      exact (fuel_bound b hd hv hx hk).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sep W hw hn) hx.le) (by positivity))

theorem hierarchical_tail {x : ImageSpace d} {N : Model (ImageSpace d)}
    {G : Submodule ℝ (ImageSpace d) → ℝ} {Q : ℝ → Submodule ℝ (ImageSpace d)}
    {V : Submodule ℝ (ImageSpace d)} {ε : ℝ}
    (hd : 0 < d) (blocks : ∀ U ∈ N, Blocks U) (ho : Oracle x N G α Q)
    (hg : ∀ U ∈ N, 0 ≤ G U) (ha : 0 < α) (hk : 0 < k) (he : 0 < ε)
    (hw : V ∈ N) (hc : G V ≤ k) :
    let U := histogramTail x Q G (gap d (spacing x)) (1+1/ε) α ε k
    U ∈ N ∧ G U ≤ (1+1/ε)*α*k ∧ ‖x-P U x‖ ≤ (1+ε)*‖x-P V x‖ := by
  intro U
  have hs := spacing_spec x
  have hD : 0 < gap d (spacing x) := by have := hs.1; unfold gap; positivity
  have hv : 1 < 1+1/ε := by linarith [one_div_pos.mpr he]
  obtain ⟨hm,hc',ht⟩ := tail_search ho hg ha hk hD hv he
    (fun W h => histogram_gap (blocks W h) hs) hw hc
  refine ⟨hm,hc',?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  rw [add_sub_cancel_left,one_div_one_div] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (sq_nonneg _))

/-- For the two constant rows 10 and -10 on a 2 by 2 grid, one piece
has error at least 400. Two pieces have error zero. At every queried
price the one-piece cost loses, even for an exact oracle. -/
theorem endpoint_failure :
    let D := gap 4 20
    let r := 2 * (1:ℝ) * Real.sqrt (10^2+10^2+(-10)^2+(-10)^2)
    0 < price D 1 ∧ price D 1 ≤ r ∧ (3:ℝ)/2*1*1 < 2 ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ r → ∀ z : ℝ,
      0 + p*2 < (10-z)^2+(10-z)^2+(-10-z)^2+(-10-z)^2 + p*1 := by
  have h : Real.sqrt 400 = 20 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 400 by norm_num),Real.sqrt_nonneg 400]
  norm_num [gap,price,h]
  intros
  nlinarith

end
end Papers.Subspaces
