import Papers.SingleIndex.ProcessMetric
open Real Finset
noncomputable section
namespace Papers.SingleIndex.Process
variable {I : Type} [Fintype I]

/-- Lemma 22 in normalized coordinates. The two error envelopes can
be evaluated independently for the two links. -/
theorem lemma22_infty {a b c d u v : V I} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B)
    (he : ∀ i, |a i - c i| ≤ u i) (hf : ∀ i, |b i - d i| ≤ v i) :
    ∑ i, |sqdiff a b i - sqdiff c d i| ≤ (‖u‖ + ‖v‖) * (4*B) := by
  let z := (a-b)+(c-d)
  calc
    _ ≤ ∑ i, (u+v) i * |z i| := by
      apply sum_le_sum
      intro i _
      rw [diff_id,PiLp.add_apply _ u v]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simp only [PiLp.sub_apply]
      rw [show a i-b i-(c i-d i) = a i-c i-(b i-d i) by ring]
      exact (abs_sub _ _).trans (add_le_add (he i) (hf i))
    _ ≤ ‖u+v‖ * ‖z‖ := by
      simpa only [norm_formula,sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt
        univ (fun i => (u+v) i) (fun i => |z i|)
    _ ≤ _ := mul_le_mul (norm_add_le _ _) (sum_bound ha hb hc hd)
      (norm_nonneg _) (by positivity)

theorem small_norm [DecidableEq I] (s : Finset I) :
    ‖vec (fun i => if i ∈ s then (1:ℝ) else 0)‖ = √(s.card:ℝ) := by
  classical
  rw [norm_formula]
  simp [ite_pow]

theorem difference_cap {a b c d M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) : |(a-b)^2 - (c-d)^2| ≤ 4*M^2 := by
  have h₁ : |a-b| ≤ 2*M := by linarith [abs_sub a b]
  have h₂ : |c-d| ≤ 2*M := by linarith [abs_sub c d]
  apply abs_le.mpr
  constructor <;> nlinarith [pow_le_pow_left₀ (abs_nonneg _) h₁ 2,
    pow_le_pow_left₀ (abs_nonneg _) h₂ 2,sq_abs (a-b),sq_abs (c-d)]

/-- S is the set of rows below the cutoff. The multiplier δ can be the sum
of the two discrete link distances (or just the distance of the pair). -/
theorem lemma22_two {a b c d : V I} {B M U W δ : ℝ} (S : Finset I)
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B)
    (cap : ∀ i ∈ S, |a i| ≤ M ∧ |b i| ≤ M ∧ |c i| ≤ M ∧ |d i| ≤ M)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hδ : 0 ≤ δ) (change : (a = c ∧ b = d) ∨ 1 ≤ δ)
    (he : ∀ i ∉ S, |a i - c i| ≤ U) (hf : ∀ i ∉ S, |b i - d i| ≤ W) :
    √(∑ i, (sqdiff a b i - sqdiff c d i)^2) ≤
      (U+W) * (4*B) + 4*M^2*δ*√(S.card:ℝ) := by
  classical
  let z := (a-b)+(c-d)
  let u := vec (fun i => |z i|)
  let v := vec (fun i => if i ∈ S then (1:ℝ) else 0)
  let K := 4*M^2*δ
  have hk : 0 ≤ K := by unfold K; positivity
  have h (i : I) : |sqdiff a b i - sqdiff c d i| ≤ (U+W) * u i + K * v i := by
    have hpos : 0 ≤ (U+W) * u i := by unfold u; rw [vec_apply]; positivity
    by_cases hs : i ∈ S
    · refine le_trans ?_ (le_add_of_nonneg_left hpos)
      rw [show v i = 1 by simp [v,hs],mul_one]
      rcases change with ⟨rfl,rfl⟩|hh
      · simpa using hk
      obtain ⟨h₁,h₂,h₃,h₄⟩ := cap i hs
      exact (difference_cap h₁ h₂ h₃ h₄).trans (le_mul_of_one_le_right (by positivity) hh)
    rw [show v i = 0 by simp [v,hs],mul_zero,add_zero,diff_id]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simp only [PiLp.sub_apply]
    rw [show a i-b i-(c i-d i) = a i-c i-(b i-d i) by ring]
    exact (abs_sub _ _).trans (add_le_add (he i hs) (hf i hs))
  let w := vec (fun i => sqdiff a b i - sqdiff c d i)
  have hn : ‖w‖ ≤ ‖(U+W) • u + K • v‖ := by
    apply compare
    intro i
    exact (h i).trans (le_abs_self _)
  have hu' : ‖u‖ = ‖z‖ := by simp only [u,norm_formula,vec_apply,sq_abs]
  have hv' : ‖v‖ = √(S.card:ℝ) := small_norm S
  have h' := hn.trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg hu hw),abs_of_nonneg hk,hu',hv'] at h'
  rw [show √(∑ i, (sqdiff a b i - sqdiff c d i)^2) = ‖w‖ by simp only [w,norm_formula,vec_apply]]
  exact h'.trans (add_le_add (mul_le_mul_of_nonneg_left
    (sum_bound ha hb hc hd) (add_nonneg hu hw)) le_rfl)


/-- A uniform radius M for normalized row evaluations. For leverage
sampling take M = R√d, so qᵢ M = R‖xᵢ‖. -/
structure Design (I E W : Type) [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : E →L[ℝ] V I
  q : I → ℝ
  pos : ∀ i, 0 < q i
  R : ℝ
  M : ℝ
  nonneg : 0 ≤ M
  w : W → E
  ball : ∀ x, ‖w x‖ ≤ R
  row : ∀ x i, |A (w x) i| ≤ M

structure FunctionClass (L : ℝ) where
  f : ℝ → ℝ
  zero : f 0 = 0
  lip : ∀ s t, |f s - f t| ≤ L*|s-t|

namespace Design
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ℝ} (D : Design I E W)

def value (f : FunctionClass L) (x : W) := response D.A D.q f.f (D.w x)
def B (L : ℝ) := L*(‖D.A‖*D.R)

theorem bound (hL : 0 ≤ L) (f : FunctionClass L) (x : W) : ‖D.value f x‖ ≤ D.B L :=
  response_norm D.pos hL f.lip f.zero D.A (D.ball x)

theorem cap (hL : 0 ≤ L) (f : FunctionClass L) (x : W) (i : I) : |D.value f x i| ≤ L*D.M := by
  have h := (response_lip D.pos f.lip D.A (D.w x) 0 i).trans
    (mul_le_mul_of_nonneg_left (by simpa using D.row x i : |D.A (D.w x - 0) i| ≤ D.M) hL)
  simpa [value,response,f.zero] using h

/-- Supremum on each symmetric input interval, normalized by √p. -/
def errors (f g : FunctionClass L) : V I := vec (fun i =>
  ⨆ t : ℝ, if |t| ≤ D.q i * D.M then |f.f t - g.f t| / D.q i else 0)

theorem error_le (hL : 0 ≤ L) (f g : FunctionClass L) (x : W) (i : I) :
    |D.value f x i - D.value g x i| ≤ D.errors f g i := by
  have hp := D.pos i
  have hn := D.nonneg
  have hb : BddAbove (Set.range (fun t : ℝ =>
      if |t| ≤ D.q i * D.M then |f.f t - g.f t| / D.q i else 0)) := by
    refine ⟨(L*(D.q i*D.M) + L*(D.q i*D.M))/D.q i, ?_⟩
    rintro _ ⟨t,rfl⟩
    dsimp only
    split
    · apply div_le_div_of_nonneg_right _ hp.le
      have a : |f.f t| ≤ L*|t| := by simpa [f.zero] using f.lip t 0
      have b : |g.f t| ≤ L*|t| := by simpa [g.zero] using g.lip t 0
      linarith [abs_sub (f.f t) (g.f t),mul_le_mul_of_nonneg_left
        (show |t| ≤ D.q i * D.M from by assumption) hL]
    positivity
  have ht : |D.q i * D.A (D.w x) i| ≤ D.q i * D.M := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (D.row x i) hp.le
  simp only [value,response,vec_apply,← sub_div,abs_div,abs_of_pos hp,errors]
  simpa only [if_pos ht] using le_ciSup hb (D.q i * D.A (D.w x) i)

def G (S : Finset I) (f g : FunctionClass L) : ℝ := by
  classical
  exact ‖fun i => if i ∈ S then 0 else D.errors f g i‖

def disc (f g : FunctionClass L) : ℝ := by
  classical
  exact if f = g then 0 else 1

theorem disc_nonneg (f g : FunctionClass L) : 0 ≤ disc f g := by
  unfold disc; split <;> norm_num

theorem large_le (hL : 0 ≤ L) (S : Finset I) (f g : FunctionClass L)
    (x : W) (i : I) (hi : i ∉ S) : |D.value f x i - D.value g x i| ≤ D.G S f g := by
  classical
  have h := norm_le_pi_norm (fun j => if j ∈ S then 0 else D.errors f g j) i
  simp only [if_neg hi,Real.norm_eq_abs] at h
  exact (D.error_le hL f g x i).trans ((le_abs_self _).trans h)

def pair (f g : FunctionClass L) (x : W × W) :=
  sqdiff (D.value f x.1) (D.value g x.2)

theorem point22 (hL : 0 ≤ L) (S : Finset I) (f g u v : FunctionClass L) (x : W × W) :
    (∑ i, |D.pair f g x i - D.pair u v x i|) ≤
      (‖D.errors f u‖ + ‖D.errors g v‖) * (4*D.B L) ∧
    (√(∑ i, (D.pair f g x i - D.pair u v x i)^2)) ≤
      (D.G S f u + D.G S g v) * (4*D.B L) +
        4*(L*D.M)^2*(disc f u + disc g v)*√(S.card:ℝ) := by
  constructor
  · exact lemma22_infty (D.bound hL f x.1) (D.bound hL g x.2)
      (D.bound hL u x.1) (D.bound hL v x.2) (D.error_le hL _ _ _) (D.error_le hL _ _ _)
  refine lemma22_two S (D.bound hL f x.1) (D.bound hL g x.2)
    (D.bound hL u x.1) (D.bound hL v x.2)
    (fun i _ => ⟨D.cap hL f x.1 i,D.cap hL g x.2 i,D.cap hL u x.1 i,D.cap hL v x.2 i⟩)
    (norm_nonneg _) (norm_nonneg _) (add_nonneg (disc_nonneg _ _) (disc_nonneg _ _))
    ?_ (D.large_le hL S _ _ _) (D.large_le hL S _ _ _)
  by_cases h : f = u
  · by_cases k : g = v
    · subst u; subst v; exact Or.inl ⟨rfl,rfl⟩
    right
    simp [disc,h,k]
  right
  unfold disc
  split_ifs <;> first | contradiction | norm_num

/-- The two uniform estimates of Lemma 22, with arbitrary cutoff set.
The second supremum is taken after the square root. -/
theorem lemma22 [Nonempty W] (hL : 0 ≤ L) (S : Finset I) (f g u v : FunctionClass L) :
    (⨆ x, ∑ i, |D.pair f g x i - D.pair u v x i|) ≤
      (‖D.errors f u‖ + ‖D.errors g v‖) * (4*D.B L) ∧
    (⨆ x, √(∑ i, (D.pair f g x i - D.pair u v x i)^2)) ≤
      (D.G S f u + D.G S g v) * (4*D.B L) +
        4*(L*D.M)^2*(disc f u + disc g v)*√(S.card:ℝ) := by
  exact ⟨ciSup_le fun x => (D.point22 hL S f g u v x).1,
    ciSup_le fun x => (D.point22 hL S f g u v x).2⟩

end Design
end Papers.SingleIndex.Process
