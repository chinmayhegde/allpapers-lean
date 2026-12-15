import Papers.Core

open scoped InnerProductSpace
namespace Papers.Incoherent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quantitative inverse for addition on incoherent secants. -/
theorem stable {u v : E} {ε : ℝ} (he : 0 ≤ ε)
    (h : |⟪u,v⟫_ℝ| ≤ ε*‖u‖*‖v‖) :
    (1-ε)*(‖u‖^2 + ‖v‖^2) ≤ ‖u+v‖^2 ∧
    ‖u+v‖^2 ≤ (1+ε)*(‖u‖^2 + ‖v‖^2) := by
  rw [norm_add_sq_real]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    mul_nonneg he (sq_nonneg (‖u‖-‖v‖))]

theorem uniqueness {a b a' b' : E} {ε : ℝ} (he : 0 ≤ ε) (hlt : ε < 1)
    (h : |⟪a-a',b-b'⟫_ℝ| ≤ ε*‖a-a'‖*‖b-b'‖)
    (eq : a+b = a'+b') : a = a' ∧ b = b' := by
  have hl := (stable he h).1
  rw [sub_add_sub_comm,eq,sub_self,norm_zero] at hl
  have ha : a = a' := by
    by_contra hn
    have pos := mul_pos (sub_pos.mpr hlt)
      (add_pos_of_pos_of_nonneg (pow_pos (norm_sub_pos_iff.mpr hn) 2) (sq_nonneg ‖b-b'‖))
    linarith
  exact ⟨ha,add_left_cancel (ha ▸ eq : a'+b = a'+b')⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Inc (ε : ℝ) (u v : E) : Prop := |⟪u,v⟫_ℝ| ≤ ε*‖u‖*‖v‖
noncomputable def base (δ ε : ℝ) := (1-δ)*(1-ε)
noncomputable def oldCost (δ ε : ℝ) := 2*δ+3*ε+δ*ε
noncomputable def newCost (δ ε : ℝ) := 2*ε*(1+δ)

/-- a,b are the old component errors, c,d the next errors, and p the
common proxy step. The residual is e-A(a+b). -/
theorem spin_step (A : E →ₗ[ℝ] F) (a b c d p : E) (e : F) {δ ε γ : ℝ}
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (he : 0 ≤ ε)
    (same : ∀ v, (1+δ)*⟪v,p⟫_ℝ = ⟪A v,e-A (a+b)⟫_ℝ)
    (pa : ‖c-a-p‖^2 ≤ ‖-a-p‖^2 + γ) (pb : ‖d-b-p‖^2 ≤ ‖-b-p‖^2 + γ)
    (lo : (1-δ)*‖a+b‖^2 ≤ ‖A (a+b)‖^2)
    (hi : ‖A ((c-a)+(d-b))‖^2 ≤ (1+δ)*‖(c-a)+(d-b)‖^2)
    (ia : Inc ε a b) (im : Inc ε (c-a) (d-b)) :
    ‖e-A (c+d)‖^2 ≤ ‖e‖^2 + oldCost δ ε*(‖a‖^2+‖b‖^2) +
      newCost δ ε*(‖c‖^2+‖d‖^2) + 2*(1+δ)*γ := by
  rw [norm_sub_sq_real (c-a),norm_sub_sq_real (-a),norm_neg,inner_neg_left] at pa
  rw [norm_sub_sq_real (d-b),norm_sub_sq_real (-b),norm_neg,inner_neg_left] at pb
  have changeA : A (c+d) = A (a+b) + A ((c-a)+(d-b)) := by
    rw [← map_add]; congr 1; abel
  have eq : ‖e-A (c+d)‖^2 = ‖e‖^2 - ‖A (a+b)‖^2 -
      2*(1+δ)*(⟪c-a,p⟫_ℝ+⟪d-b,p⟫_ℝ+⟪a,p⟫_ℝ+⟪b,p⟫_ℝ) +
      ‖A ((c-a)+(d-b))‖^2 := by
    rw [changeA,← sub_sub,norm_sub_sq_real,real_inner_comm (A _),
      ← same,inner_add_left, norm_sub_sq_real e]
    have z := same (a+b)
    rw [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm e] at z
    linarith only [z]
  have lower := (stable he ia).1
  have upper := (stable he im).2
  have aa := sq_triangle c 0 a
  have bb := sq_triangle d 0 b
  simp only [sub_zero,zero_sub,norm_neg] at aa bb
  have bound : ‖(c-a)+(d-b)‖^2 ≤ ‖c-a‖^2+‖d-b‖^2 +
      2*ε*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
    linarith only [upper,mul_le_mul_of_nonneg_left aa he,mul_le_mul_of_nonneg_left bb he]
  have ld : base δ ε*(‖a‖^2+‖b‖^2) ≤ ‖A (a+b)‖^2 := by
    unfold base; linarith only [lo,mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hd1)]
  unfold base at ld
  unfold oldCost newCost
  have nn : 0 ≤ 1+δ := by positivity
  linarith only [eq,hi,ld,mul_le_mul_of_nonneg_left pa nn,mul_le_mul_of_nonneg_left pb nn,
    mul_le_mul_of_nonneg_left bound nn]

theorem loss_to_error (A : E →ₗ[ℝ] F) (a b : E) (e : F) {δ ε τ : ℝ}
    (hd : δ ≤ 1) (he : 0 ≤ ε) (ht : 0 < τ) (ia : Inc ε a b)
    (lo : (1-δ)*‖a+b‖^2 ≤ ‖A (a+b)‖^2) :
    base δ ε*(‖a‖^2+‖b‖^2) ≤ (1+τ)*‖e-A (a+b)‖^2+(1+1/τ)*‖e‖^2 := by
  have h := mul_le_mul_of_nonneg_left (stable he ia).1 (sub_nonneg.mpr hd)
  have t := triangle (A (a+b)) e 0
  rw [sub_zero,sub_zero,norm_sub_rev] at t
  have q := pow_le_pow_left₀ (norm_nonneg _) t 2
  unfold base
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add τ ((1+τ)*_),← mul_assoc τ (1+1/τ),show τ*(1+1/τ)=τ+1 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left h ht.le,mul_le_mul_of_nonneg_left lo ht.le,
    mul_le_mul_of_nonneg_left q ht.le,sq_nonneg (τ*‖e-A (a+b)‖-‖e‖)]

theorem spin_rate {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (cond : δ*(3+7*ε) < 1-11*ε) :
    ∃ τ : ℝ, 0 < τ ∧ (1+τ)*(oldCost δ ε+newCost δ ε) < base δ ε := by
  let z := oldCost δ ε+newCost δ ε
  have h : z < base δ ε := by
    unfold z base oldCost newCost; nlinarith
  have pos : 0 ≤ z := by unfold z oldCost newCost; positivity
  refine ⟨(base δ ε-z)/(1+z),div_pos (sub_pos.mpr h) (by positivity),?_⟩
  change (1+(base δ ε-z)/(1+z))*z < base δ ε
  rw [add_mul,one_mul,div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  linarith

theorem spin_path (A : E →ₗ[ℝ] F) (a b p : ℕ → E) (e : F) {δ ε γ τ : ℝ}
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (he : 0 ≤ ε) (ht : 0 < τ)
    (slack : (1+τ)*(oldCost δ ε+newCost δ ε) < base δ ε)
    (same : ∀ i v, (1+δ)*⟪v,p i⟫_ℝ = ⟪A v,e-A (a i+b i)⟫_ℝ)
    (pa : ∀ i, ‖a (i+1)-a i-p i‖^2 ≤ ‖-a i-p i‖^2+γ)
    (pb : ∀ i, ‖b (i+1)-b i-p i‖^2 ≤ ‖-b i-p i‖^2+γ)
    (lo : ∀ i, (1-δ)*‖a i+b i‖^2 ≤ ‖A (a i+b i)‖^2)
    (hi : ∀ i, ‖A ((a (i+1)-a i)+(b (i+1)-b i))‖^2 ≤
      (1+δ)*‖(a (i+1)-a i)+(b (i+1)-b i)‖^2)
    (ia : ∀ i, Inc ε (a i) (b i)) (im : ∀ i, Inc ε (a (i+1)-a i) (b (i+1)-b i)) (n : ℕ) :
    let D := base δ ε-(1+τ)*newCost δ ε
    let q := (1+τ)*oldCost δ ε / D
    let floor := ((1+τ)*(‖e‖^2+2*(1+δ)*γ)+(1+1/τ)*‖e‖^2)/D/(1-q)
    q < 1 ∧ ‖a n‖^2+‖b n‖^2 ≤ q^n*(‖a 0‖^2+‖b 0‖^2)+(1-q^n)*floor := by
  let D := base δ ε-(1+τ)*newCost δ ε
  let L := (1+τ)*oldCost δ ε
  let C := (1+τ)*(‖e‖^2+2*(1+δ)*γ)+(1+1/τ)*‖e‖^2
  have hl : 0 ≤ L := by unfold L oldCost; positivity
  have lt : L < D := by unfold L D; linarith only [slack]
  have dp := lt_of_le_of_lt hl lt
  have rate : L/D < 1 := (div_lt_one dp).mpr lt
  refine ⟨rate,iterate_bound (fun i => ‖a i‖^2+‖b i‖^2) (L/D) (C/D/(1-L/D))
    (div_nonneg hl dp.le) ?_ n⟩
  intro i
  rw [mul_div_cancel₀ _ (sub_pos.mpr rate).ne',div_mul_eq_mul_div,← add_div,
    le_div_iff₀ dp]
  have z := spin_step A _ _ _ _ _ _ hd hd1 he (same i) (pa i) (pb i) (lo i) (hi i) (ia i) (im i)
  have w := loss_to_error A _ _ e hd1 he ht (ia (i+1)) (lo (i+1))
  dsimp only [D,L,C]
  linarith only [w,mul_le_mul_of_nonneg_left z (show 0 ≤ 1+τ by positivity)]
end Papers.Incoherent

namespace Papers.Incoherent
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cross_sum {I J : Type*} (S : Finset I) (T : Finset J) (a : I → ℝ) (b : J → ℝ)
    (U : I → E) (V : J → E) {μ : ℝ} (bound : ∀ i ∈ S, ∀ j ∈ T, |⟪U i,V j⟫_ℝ| ≤ μ) :
    |⟪∑ i ∈ S, a i • U i,∑ j ∈ T, b j • V j⟫_ℝ| ≤
      μ*((∑ i ∈ S, |a i|)*(∑ j ∈ T, |b j|)) := by
  rw [sum_inner,sum_mul,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [inner_sum,mul_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [real_inner_smul_left,real_inner_smul_right,mul_left_comm μ,abs_mul,abs_mul,mul_comm μ]
  gcongr
  exact bound i hi j hj

/-- Lemma 4. S and T are supports of differences. The two energy
identities are Parseval's identities for the chosen orthonormal bases. -/
theorem lemma4 {I J : Type*} (S : Finset I) (T : Finset J) (a : I → ℝ) (b : J → ℝ)
    (U : I → E) (V : J → E) {μ : ℝ} (hm : 0 ≤ μ)
    (bound : ∀ i ∈ S, ∀ j ∈ T, |⟪U i,V j⟫_ℝ| ≤ μ)
    {k l : ℕ} (hs : S.card ≤ 2*k) (ht : T.card ≤ 2*l)
    (ea : ∑ i ∈ S, a i ^ 2 = ‖∑ i ∈ S, a i • U i‖^2)
    (eb : ∑ i ∈ T, b i ^ 2 = ‖∑ i ∈ T, b i • V i‖^2) :
    Inc (μ*(k+l)) (∑ i ∈ S, a i • U i) (∑ j ∈ T, b j • V j) := by
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |a i|)
  have ct := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => |b i|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs,ea,eb] at cs ct
  have p : (S.card:ℝ) ≤ 2*k := by exact_mod_cast hs
  have q : (T.card:ℝ) ≤ 2*l := by exact_mod_cast ht
  have r : (S.card:ℝ)*T.card ≤ ((k:ℝ)+l)^2 := by
    apply (mul_le_mul p q (by positivity) (by positivity)).trans
    linarith only [sq_nonneg ((k:ℝ)-l)]
  apply (cross_sum S T a b U V bound).trans
  rw [mul_assoc μ,mul_assoc μ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow]
  apply (mul_le_mul cs ct (sq_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right r (by positivity)

/-- Identity measurements. The exact projection onto the first model
can compare with the true first component, and likewise for the second. -/
theorem exchange {a b : E} {ε : ℝ} (he : 0 ≤ ε) (inc : Inc ε a b)
    (best : ‖a+b‖ ≤ ‖b‖) : ‖a‖ ≤ 2*ε*‖b‖ := by
  apply cancel_sq (norm_nonneg _) (by positivity)
  have z := pow_le_pow_left₀ (norm_nonneg _) best 2
  rw [norm_add_sq_real] at z
  linarith only [z,(abs_le.mp inc).1]

theorem pairs (a b : ℕ → E) {ε : ℝ} (he : 0 ≤ ε) (small : 11*ε < 1)
    (ia : ∀ i, Inc ε (a (i+1)) (b i)) (ib : ∀ i, Inc ε (b (i+1)) (a i))
    (pa : ∀ i, ‖a (i+1)+b i‖ ≤ ‖b i‖) (pb : ∀ i, ‖b (i+1)+a i‖ ≤ ‖a i‖) :
    2*ε < 1 ∧ ∀ t : ℕ, ‖a t‖+‖b t‖ ≤ (2*ε)^t * (‖a 0‖+‖b 0‖) := by
  refine ⟨by linarith,?_⟩
  intro t
  induction t with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    linarith only [exchange he (ia i) (pa i),exchange he (ib i) (pb i),
      mul_le_mul_of_nonneg_left ih (show 0 ≤ 2*ε by positivity)]
end Papers.Incoherent
