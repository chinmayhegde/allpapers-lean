import Papers.Attention.Blocks
import Papers.Attention.Arithmetic
import Papers.Core

open scoped InnerProductSpace
namespace Papers.Attention
open Finset Real
variable {n d : ℕ}

def score (a b : Fin d → ℕ) := ∑ k, a k * b k

noncomputable def row (s : Fin n → ℕ) (C : ℝ) : ℝ := ∑ j, Real.exp (C * s j)

/-- In the first n rows, the zero-valued half contributes exactly zero. -/
theorem gadget (a : Fin d → ℕ) (A B : Fin n → Fin d → ℕ) (C : ℝ) :
    let Q : Fin n ⊕ Fin n → Fin d → ℝ := Sum.elim
      (fun i k => A i k) (fun j k => C * B j k)
    let V : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
    (∑ j, Real.exp (∑ k, (a k : ℝ) * Q j k) * V j) =
      row (fun j => score a (B j)) C := by
  simp [Fintype.sum_sum_type,row,score,Finset.mul_sum,mul_left_comm]

/-- A common threshold decoder handles both absolute and relative error. -/
theorem decode (s : Fin n → Fin n → ℕ) (t : ℕ) {C μ b : ℝ}
    (hc : 0 ≤ C) (hm : 0 ≤ μ) (hm' : μ ≤ 1)
    (gap : (1+μ)*(n*Real.exp (C*(t-1:ℝ))) + b <
      (1-μ)*Real.exp (C*t)-b)
    (y : Fin n → ℝ)
    (approx : ∀ i, |y i-row (s i) C| ≤ μ*row (s i) C + b) :
    (∃ i j, t ≤ s i j) ↔ ∃ i, (1+μ)*(n*Real.exp (C*(t-1:ℝ))) + b < y i := by
  constructor
  · rintro ⟨i,j,h⟩
    have hlo : Real.exp (C*t) ≤ row (s i) C := by
      apply le_trans _ (single_le_sum (f := fun k => Real.exp (C*s i k))
        (fun k _ => (Real.exp_pos _).le) (mem_univ j))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hc)
    exact ⟨i,by linarith only [gap,(abs_le.mp (approx i)).1,
      mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hm')]⟩
  · rintro ⟨i,h⟩
    use i
    by_contra! no
    have hhi : row (s i) C ≤ n*Real.exp (C*(t-1:ℝ)) := by
      calc
        _ ≤ ∑ _j : Fin n, Real.exp (C*(t-1:ℝ)) := by
          apply sum_le_sum
          intro j _
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ hc
          rw [le_sub_iff_add_le]
          exact_mod_cast (show s i j+1 ≤ t from no j)
        _ = _ := by simp
    linarith only [h,(abs_le.mp (approx i)).2,
      mul_le_mul_of_nonneg_left hhi (show 0 ≤ 1+μ by positivity)]

theorem scale {μ b : ℝ} (hm : 0 ≤ μ) (hl : μ < 1) (hb : 0 ≤ b)
    {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ (1+μ)*(n*Real.exp (C*(t-1:ℝ))) + b <
      (1-μ)*Real.exp (C*t)-b := by
  let R := 1+((1+μ)*n+2*b)/(1-μ)
  have hd := sub_pos.mpr hl
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hp : 0 < R := by linarith
  have hc := Real.log_nonneg hR
  refine ⟨Real.log R,hc,?_⟩
  have h1 : (1+μ)*n+2*b < (1-μ)*R := by
    rw [mul_comm (1-μ),← div_lt_iff₀ hd]
    unfold R
    linarith
  have h2 : 1 ≤ Real.exp (Real.log R*(t-1:ℝ)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr (by exact_mod_cast ht)))
  rw [show Real.log R*(t:ℝ) = Real.log R*(t-1:ℝ)+Real.log R by ring,
    Real.exp_add,Real.exp_log hp]
  linarith only [mul_lt_mul_of_pos_right h1 (Real.exp_pos (Real.log R*(t-1:ℝ))),
    mul_le_mul_of_nonneg_left h2 hb]

/-- Reversing the values in the gadget puts the self-block mass in the numerator. -/
noncomputable def soft (K : ℝ) (s : Fin n → ℕ) (C : ℝ) := K / (K + row s C)

theorem self_mass (s : Fin n → ℕ) (hd : ∀ j, s j ≤ d) :
    (n:ℝ) ≤ row s 1 ∧ row s 1 ≤ n*Real.exp d := by
  constructor
  · calc
      _ = ∑ _j : Fin n, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun _ _ => Real.one_le_exp_iff.mpr (by positivity))
  · calc
      _ ≤ ∑ _j : Fin n, Real.exp d := by
        apply sum_le_sum
        intro j _
        rw [one_mul]
        exact Real.exp_le_exp.mpr (by exact_mod_cast hd j)
      _ = _ := by simp

theorem soft_scale {μ : ℝ} (hm : 0 ≤ μ) (hl : μ < 1) {t : ℕ}
    (ht : 1 ≤ t) (n d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ (1+μ)*(n*Real.exp d)*(1+Real.exp (C*(t-1:ℝ))) <
      (1-μ)*Real.exp (C*t) := by
  let L := (1+μ)*(n*Real.exp d)
  let R := 1+2*L/(1-μ)
  have hd := sub_pos.mpr hl
  have hn : 0 ≤ L := by unfold L; positivity
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hp : 0 < R := by linarith
  have hc := Real.log_nonneg hR
  refine ⟨Real.log R,hc,?_⟩
  have h1 : 2*L < (1-μ)*R := by
    rw [mul_comm (1-μ),← div_lt_iff₀ hd]
    unfold R
    linarith
  have h2 : 1 ≤ Real.exp (Real.log R*(t-1:ℝ)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr (by exact_mod_cast ht)))
  rw [show Real.log R*(t:ℝ) = Real.log R*(t-1:ℝ)+Real.log R by ring,
    Real.exp_add,Real.exp_log hp]
  change L * _ < _
  linarith only [mul_lt_mul_of_pos_right h1 (Real.exp_pos (Real.log R*(t-1:ℝ))),
    mul_le_mul_of_nonneg_left h2 hn]

theorem soft_decode (s : Fin n → Fin n → ℕ) (K : Fin n → ℝ) (t : ℕ)
    {C μ : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ μ) (hl : μ < 1)
    (bounds : ∀ i, (n:ℝ) ≤ K i ∧ K i ≤ n*Real.exp d)
    (gap : (1+μ)*(n*Real.exp d)*(1+Real.exp (C*(t-1:ℝ))) < (1-μ)*Real.exp (C*t))
    (y : Fin n → ℝ) (approx : ∀ i, |y i-soft (K i) (s i) C| ≤ μ*soft (K i) (s i) C) :
    (∃ i j, t ≤ s i j) ↔ ∃ i, y i < (1-μ)/(1+Real.exp (C*(t-1:ℝ))) := by
  have hn (i : Fin n) : (0:ℝ) < K i := lt_of_lt_of_le
    (by exact_mod_cast Nat.zero_lt_of_lt i.isLt) (bounds i).1
  have hrow (i : Fin n) : 0 ≤ row (s i) C := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  constructor
  · rintro ⟨i,j,h⟩
    have hlo : Real.exp (C*t) ≤ row (s i) C := by
      apply le_trans _ (single_le_sum (f := fun k => Real.exp (C*s i k))
        (fun k _ => (Real.exp_pos _).le) (mem_univ j))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hc)
    use i
    apply lt_of_le_of_lt (show y i ≤ (1+μ)*soft (K i) (s i) C by
      linarith only [(abs_le.mp (approx i)).2])
    rw [soft,← mul_div_assoc,div_lt_div_iff₀ (add_pos_of_pos_of_nonneg (hn i) (hrow i))
      (by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bounds i).2 (by positivity : 0 ≤ 1+μ)) (by positivity))
    exact gap.trans_le (mul_le_mul_of_nonneg_left
      (hlo.trans (le_add_of_nonneg_left (hn i).le)) (sub_nonneg.mpr hl.le))
  · rintro ⟨i,hi⟩
    use i
    by_contra! no
    have hhi : row (s i) C ≤ K i*Real.exp (C*(t-1:ℝ)) := by
      calc
        _ ≤ ∑ _j : Fin n, Real.exp (C*(t-1:ℝ)) := by
          apply sum_le_sum
          intro j _
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ hc
          rw [le_sub_iff_add_le]
          exact_mod_cast (show s i j+1 ≤ t from no j)
        _ = n * Real.exp (C*(t-1:ℝ)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (bounds i).1 (by positivity)
    have low : 1/(1+Real.exp (C*(t-1:ℝ))) ≤ soft (K i) (s i) C := by
      rw [soft,div_le_div_iff₀ (by positivity) (add_pos_of_pos_of_nonneg (hn i) (hrow i))]
      linarith only [hhi]
    have bound := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hl.le)
    rw [← mul_div_assoc,mul_one] at bound
    linarith only [hi,bound,(abs_le.mp (approx i)).1]

theorem binary_score (a b : Fin d → ℕ) (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) :
    score a b ≤ d := by
  have t : (∑ k, a k*b k) ≤ ∑ _k : Fin d, 1 :=
    sum_le_sum fun k _ => by simpa using Nat.mul_le_mul (ha k) (hb k)
  simpa [score] using t

theorem normalized (a : Fin d → ℕ) (A B : Fin n → Fin d → ℕ) (C : ℝ) :
    let Q : Fin n ⊕ Fin n → Fin d → ℝ := Sum.elim
      (fun i k => A i k) (fun j k => C * B j k)
    let V : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
    let L := fun j => Real.exp (∑ k, (a k : ℝ) * Q j k)
    (∑ j, L j * V j) / (∑ j, L j) =
      soft (row (fun j => score a (A j)) 1) (fun j => score a (B j)) C := by
  simp [Fintype.sum_sum_type,soft,row,score,Finset.mul_sum,mul_left_comm]

theorem soft_reduction (A B : Fin n → Fin d → ℕ) (binary : ∀ i k, A i k ≤ 1)
    {μ : ℝ} (hm : 0 ≤ μ) (hl : μ < 1) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C θ : ℝ, 0 ≤ C ∧ ∀ y : Fin n → ℝ,
      (∀ i, let u := soft (row (fun j => score (A i) (A j)) 1) (fun j => score (A i) (B j)) C; |y i-u| ≤ μ*u) →
      ((∃ i j, t ≤ score (A i) (B j)) ↔ ∃ i, y i < θ) := by
  obtain ⟨C,hc,gap⟩ := soft_scale hm hl ht n d
  refine ⟨C,(1-μ)/(1+Real.exp (C*(t-1:ℝ))),hc,fun y approx => ?_⟩
  exact soft_decode (fun i j => score (A i) (B j))
    (fun i => row (fun j => score (A i) (A j)) 1) t hc hm hl
    (fun i => self_mass _ (fun j => binary_score _ _ (binary i) (binary j))) gap y approx

/-- Exact polynomial attention using the ordered tensor basis. -/
def tensor {p : ℕ} (v : Fin d → ℝ) (a : Fin p → Fin d) : ℝ := ∏ i, v (a i)

theorem tensor_dot (q k : Fin d → ℝ) (p : ℕ) :
    (∑ i, q i*k i)^p = ∑ a : Fin p → Fin d, tensor q a * tensor k a := by
  rw [Fintype.sum_pow]
  simp only [tensor,Finset.prod_mul_distrib]

theorem power_row (q : Fin d → ℝ) (K : Fin n → Fin d → ℝ) (V : Fin n → ℝ) (p : ℕ) :
    (∑ j, (∑ i, q i*K j i)^p * V j) =
      ∑ a : Fin p → Fin d, tensor q a * ∑ j, tensor (K j) a * V j := by
  simp only [tensor_dot,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

noncomputable def factor {P : ℕ} (c : Fin P → ℝ) (q : Fin d → ℝ)
    (K : Fin n → Fin d → ℝ) (V : Fin n → ℝ) :=
  ∑ p, c p * ∑ a : Fin p.val → Fin d, tensor q a * ∑ j, tensor (K j) a * V j

theorem polynomial_row {P : ℕ} (c : Fin P → ℝ) (q : Fin d → ℝ)
    (K : Fin n → Fin d → ℝ) (V : Fin n → ℝ) :
    (∑ j, (∑ p, c p * (∑ i, q i*K j i)^p.val) * V j) = factor c q K V := by
  unfold factor
  simp only [← power_row]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem polynomial_normalized {P : ℕ} (c : Fin P → ℝ) (q : Fin d → ℝ)
    (K : Fin n → Fin d → ℝ) (V : Fin n → ℝ) :
    let s := fun j => ∑ p, c p * (∑ i, q i*K j i)^p.val
    (∑ j, (s j / ∑ l, s l) * V j) = factor c q K V / factor c q K (fun _ => 1) := by
  simp only [← polynomial_row,one_mul,mul_one,div_mul_eq_mul_div]
  rw [← Finset.sum_div]

theorem tensor_width (p : ℕ) : Fintype.card (Fin p → Fin d) = d^p := by
  simp [Fintype.card_fun]
end Papers.Attention

namespace Papers.Attention
open Real Finset
variable {n d : ℕ}

def bit (x : Bool) : ℕ := if x then 1 else 0
def ov (a b : Fin d → Bool) := ∑ i, bit (a i)*bit (b i)

/-- Inner product of the concatenations (a,1-a) and (1-b,1). -/
theorem tvpp (a b : Fin d → Bool) :
    d ≤ ∑ i, (bit (a i)*bit (!b i) + bit (!a i)) ↔ ov a b = 0 := by
  have e : (∑ i, (bit (a i)*bit (!b i) + bit (!a i))) + ov a b = d := by
    rw [ov,← sum_add_distrib]
    calc
      _ = ∑ _ : Fin d, 1 := sum_congr rfl fun i _ => by cases a i <;> cases b i <;> decide
      _ = _ := by simp
  omega

def mismatch (x y : Bool) : ℕ := if x = y then 0 else 1
def far (a b : Fin d → Bool) := ∑ i, (mismatch (a i) (b i) +
    mismatch (!a i) false + mismatch false (!b i))

theorem bhf (a b : Fin d → Bool) : 2*d ≤ far a b ↔ ov a b = 0 := by
  have e : far a b + 2 * ov a b = 2*d := by
    rw [ov,far,mul_sum,← sum_add_distrib]
    calc
      _ = ∑ _ : Fin d, 2 := sum_congr rfl fun i _ => by cases a i <;> cases b i <;> decide
      _ = _ := by simp [mul_comm]
  omega

theorem bhc (a b : Fin d → Bool) :
    (∑ i, (mismatch (a i) (!b i) + mismatch (!a i) true + mismatch false (b i))) ≤ d
      ↔ ov a b = 0 := by
  have e : (∑ i, (mismatch (a i) (!b i) + mismatch (!a i) true +
      mismatch false (b i))) + far a b = 3*d := by
    rw [far,← sum_add_distrib]
    calc
      _ = ∑ _ : Fin d, 3 := sum_congr rfl fun i _ => by cases a i <;> cases b i <;> decide
      _ = _ := by simp [mul_comm]
  rw [← bhf]
  omega

/-- Entrywise errors in the cross block before multiplying by the binary value vector. -/
theorem theorem6 (s : Fin n → Fin n → ℕ) {μ b : ℝ} (hm : 0 ≤ μ)
    (hl : μ < 1) (hb : 0 ≤ b) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C θ : ℝ, 0 ≤ C ∧ ∀ H : Fin n → Fin n → ℝ,
      (∀ i j, |H i j - exp (C*s i j)| ≤ μ*exp (C*s i j) + b) →
      ((∃ i j, t ≤ s i j) ↔ ∃ i, θ < ∑ j, H i j) := by
  obtain ⟨C,hc,gap⟩ := scale hm hl (show 0 ≤ n*b by positivity) ht n
  refine ⟨C,_,hc,fun H a => decode s t hc hm hl.le gap (fun i => ∑ j, H i j) ?_⟩
  intro i
  rw [row,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => a i j)).trans
    (by simp [sum_add_distrib,mul_sum]))

/-- For binary data squared Euclidean distance is Hamming distance.
A common exponential rescaling turns the RBF sum into a score sum. -/
theorem rbf (D : Fin n → Fin n → ℕ) (bound : ∀ i j, D i j ≤ d)
    {μ : ℝ} (hm : 0 ≤ μ) (hl : μ < 1) {t : ℕ} (ht : t < d) :
    ∃ C θ : ℝ, 0 ≤ C ∧ ∀ y : Fin n → ℝ,
      (∀ i, let u := ∑ j, exp (-C*D i j); |y i-u| ≤ μ*u) →
      ((∃ i j, D i j ≤ t) ↔ ∃ i, θ < exp (C*d)*y i) := by
  let s := fun i j => d - D i j
  obtain ⟨C,hc,gap⟩ := scale hm hl (b := 0) le_rfl (show 1 ≤ d-t by omega) n
  have eq (i) : row (s i) C = exp (C*d)*(∑ j, exp (-C*D i j)) := by
    rw [row,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [s,Nat.cast_sub (bound i j),← exp_add]
    ring_nf
  refine ⟨C,(1+μ)*(n*exp (C*((↑(d-t) : ℝ)-1)))+0,hc,fun y a => ?_⟩
  have ok (i) : |exp (C*d)*y i-row (s i) C| ≤ μ*row (s i) C+0 := by
    rw [eq,← mul_sub,abs_mul,abs_of_pos (exp_pos _),add_zero,mul_left_comm μ]
    exact mul_le_mul_of_nonneg_left (a i) (exp_pos _).le
  rw [← decode s (d-t) hc hm hl.le gap (fun i => exp (C*d)*y i) ok]
  exact exists_congr fun i => exists_congr fun j => by unfold s; omega

/-- Pad a window's omitted entries with ones, whose total is known. -/
theorem window (s : Fin n → Fin n → ℕ) (keep : Fin n → Fin n → Bool)
    {t : ℕ} (ht : 1 ≤ t) {μ : ℝ} (hm : 0 ≤ μ) (hl : μ < 1) :
    ∃ C θ : ℝ, 0 ≤ C ∧ ∀ y : Fin n → ℝ,
      (∀ i, let u := ∑ j, if keep i j then exp (C*s i j) else 0; |y i-u| ≤ μ*u) →
      ((∃ i j, keep i j = true ∧ t ≤ s i j) ↔
        ∃ i, θ < y i + ∑ j, if keep i j then (0:ℝ) else 1) := by
  let a := fun i j => if keep i j then s i j else 0
  let k := fun i => ∑ j, if keep i j then (0:ℝ) else 1
  obtain ⟨C,hc,gap⟩ := scale hm hl (b := 0) le_rfl ht n
  refine ⟨C,(1+μ)*(n*exp (C*((t:ℝ)-1)))+0,hc,fun y h => ?_⟩
  have ok (i) : |y i + k i - row (a i) C| ≤ μ*row (a i) C+0 := by
    have eq : row (a i) C = (∑ j, if keep i j then exp (C*s i j) else 0) + k i := by
      rw [row,show k i = _ from rfl,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by cases e : keep i j <;> simp [a,e]
    have nn : 0 ≤ k i := sum_nonneg fun _ _ => by split <;> norm_num
    rw [eq,add_sub_add_right_eq_sub,add_zero]
    exact (h i).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nn) hm)
  have z := decode a t hc hm hl.le gap (fun i => y i+k i) ok
  apply Iff.trans _ z
  exact exists_congr fun i => exists_congr fun j => by
    cases e : keep i j <;> simp [a,e,show ¬ t ≤ 0 by omega]
end Papers.Attention

namespace Papers.Attention.Arithmetic
noncomputable section
variable {Ω : Type} {n d v : ℕ} {S : Store Ω}
abbrev Data (Ω : Type) (m k : ℕ) := Ω → Fin m → Fin k → ℝ

def Readable (S : Store Ω) (Q : Data Ω n d) : Prop :=
  ∀ i j, (fun x => Q x i j) ∈ S

def cost (n d p : ℕ) := n*d^p*(2*p+5)

variable {Q K : Data Ω n d} {V : Data Ω n v}

theorem monomial {p : ℕ} (h : Readable S Q) (i : Fin n) (a : Fin p → Fin d) :
    Calc S p {fun x => tensor (Q x i) a} := by
  simpa only [Fintype.card_fin,tensor] using
    product (f:=fun r x => Q x i (a r)) (fun r => h i (a r))

def column (p : ℕ) (c : ℝ) (Q K : Data Ω n d) (w : Ω → Fin n → ℝ) (i : Fin n) : Wire Ω :=
  fun x => c * ∑ j, (∑ r, Q x i r * K x j r)^p * w x j

/-- One key-side table is shared by all n queries. The bound includes
forming each tensor coordinate from the original entries. -/
theorem power_cost (hd : 0 < d) (hq : Readable S Q) (hk : Readable S K)
    (p : ℕ) (c : ℝ) (w : Ω → Fin n → ℝ) (hw : ∀ j, Calc S 0 {fun x => w x j}) :
    Calc S (cost n d p) (Set.range (column p c Q K w)) := by
  let T : (Fin p → Fin d) → Wire Ω := fun a x => ∑ j, tensor (K x j) a * w x j
  have pre : Calc S (d^p*(n*(p+2))) (Set.range T) := by
    rw [← tensor_width,← Fintype.card_fin n]
    apply table
    intro a
    exact sum (f:=fun j x => tensor (K x j) a * w x j)
      (fun j => mul (monomial hk j a) (hw j))
  have out : Calc (S ∪ Set.range T) (n*(d^p*(p+2)+1)) (Set.range (column p c Q K w)) := by
    have hr : Readable (S ∪ Set.range T) Q := fun i r => Or.inl (hq i r)
    rw [show n*(d^p*(p+2)+1) = Fintype.card (Fin n)*(d^p*(p+2)+1) by simp]
    apply table
    intro i
    have q := sum (k:=p+1) (f:=fun a x => tensor (Q x i) a * T a x)
      (fun a => mul (monomial hr i a) (load (show T a ∈ S ∪ Set.range T from Or.inr ⟨a,rfl⟩)))
    have z := mul (literal c) q
    unfold column
    simpa only [zero_add,tensor_width,power_row,T, Nat.add_assoc] using z
  apply (pre.thenDo out).pad
  have lim : n ≤ n*d^p := Nat.le_mul_of_pos_right n (pow_pos hd p)
  unfold cost
  nlinarith only [lim]

/-- Lemma 4, all value channels, including the scalar coefficient. -/
theorem lemma4 (hd : 0 < d) (hq : Readable S Q) (hk : Readable S K)
    (hv : Readable S V) (p : ℕ) (c : ℝ) :
    Calc S (v*cost n d p)
      (⋃ l, Set.range (column p c Q K (fun x j => V x j l))) := by
  rw [show v*cost n d p = Fintype.card (Fin v)*cost n d p by simp]
  exact many fun l => power_cost hd hq hk p c _ (fun j => load (hv j l))

/-- Lemma 5, compute all row sums with a single constant value channel. -/
theorem lemma5 (hd : 0 < d) (hq : Readable S Q) (hk : Readable S K) (p : ℕ) (c : ℝ) :
    Calc S (cost n d p)
      (Set.range (fun i x => c * ∑ j, (∑ r, Q x i r * K x j r)^p)) := by
  have h := power_cost hd hq hk p c (fun _ _ => 1) (fun _ => literal 1)
  unfold column at h
  simpa only [mul_one] using h

def poly (p : ℕ) (c : Fin (p+1) → ℝ) (Q K : Data Ω n d) (w : Ω → Fin n → ℝ)
    (i : Fin n) : Wire Ω := fun x =>
  ∑ j, (∑ r, c r * (∑ k, Q x i k * K x j k)^r.val) * w x j

def polyCost (n d p : ℕ) := n*d^p*((p+1)*(2*p+6))

theorem poly_cost (hd : 0 < d) (hq : Readable S Q) (hk : Readable S K)
    (p : ℕ) (c : Fin (p+1) → ℝ) (w : Ω → Fin n → ℝ) (hw : ∀ j, Calc S 0 {fun x => w x j}) :
    Calc S (polyCost n d p) (Set.range (poly p c Q K w)) := by
  let T := fun r : Fin (p+1) => column r.val (c r) Q K w
  have pre : Calc S ((p+1)*cost n d p) (⋃ r, Set.range (T r)) := by
    rw [show (p+1)*cost n d p = Fintype.card (Fin (p+1))*cost n d p by simp]
    apply many
    intro r
    apply (power_cost hd hq hk r.val (c r) w hw).pad
    unfold cost
    have le : r.val ≤ p := Nat.le_of_lt_succ r.isLt
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd le)) (by omega)
  have out : Calc (S ∪ ⋃ r, Set.range (T r)) (n*(p+1)) (Set.range (poly p c Q K w)) := by
    rw [show n*(p+1) = Fintype.card (Fin n)*(p+1) by simp]
    apply table
    intro i
    have z := sum (S:=S ∪ ⋃ r, Set.range (T r)) (k:=0) (f:=fun r => T r i)
      (fun r => load (Or.inr (Set.mem_iUnion.mpr ⟨r,⟨i,rfl⟩⟩)))
    have eq : poly p c Q K w i = fun x => ∑ r, T r i x := by
      funext x
      simp only [poly,T,column,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    rw [eq]
    simpa using z
  apply (pre.thenDo out).pad
  have lim := Nat.mul_le_mul_right (p+1) (Nat.le_mul_of_pos_right n (pow_pos hd p))
  unfold cost polyCost
  nlinarith only [lim]

end
end Papers.Attention.Arithmetic

namespace Papers.Attention.Arithmetic
noncomputable section
variable {Ω : Type} {n d v : ℕ} {S : Store Ω}
variable {Q K : Data Ω n d} {V : Data Ω n v}

def entry {p : ℕ} (c : Fin (p+1) → ℝ) (Q K : Data Ω n d)
    (x : Ω) (i j : Fin n) := ∑ r, c r * (∑ k, Q x i k * K x j k)^r.val

def normalized {p : ℕ} (c : Fin (p+1) → ℝ) (Q K : Data Ω n d)
    (V : Data Ω n v) (l : Fin v) (i : Fin n) : Wire Ω :=
  fun x => ∑ j, (entry c Q K x i j / ∑ k, entry c Q K x i k) * V x j l

def budget (n d v p : ℕ) := n*d^p*v*(2*((p+1)*(2*p+6))+1)

theorem together {A B : Store Ω} {a b : ℕ} (u : Calc S a A) (w : Calc S b B) :
    Calc S (a+b) (A ∪ B) := by
  intro T st
  obtain ⟨U,r,m,f⟩ := u T st
  obtain ⟨Z,s,t,g⟩ := w U (st.trans m)
  exact ⟨Z,r.chain s,m.trans t,Set.union_subset (f.trans t) g⟩

/-- Theorem 5 as a bound on individual additions, multiplications and
divisions. The normalization must be defined on the input domain. -/
theorem theorem5 (hd : 0 < d) (hq : Readable S Q) (hk : Readable S K)
    (hv : Readable S V) (p : ℕ) (c : Fin (p+1) → ℝ)
    (defined : ∀ x i, ∑ j, entry c Q K x i j ≠ 0) :
    Calc S (budget n d v p) (⋃ l, Set.range (normalized c Q K V l)) := by
  suffices each : ∀ l, Calc S (polyCost n d p + polyCost n d p + n)
      (Set.range (normalized c Q K V l)) by
    apply (many each).pad
    rw [Fintype.card_fin]
    have lim := Nat.mul_le_mul_left v (Nat.le_mul_of_pos_right n (pow_pos hd p))
    unfold budget polyCost
    nlinarith only [lim]
  intro l
  let a := poly p c Q K (fun x j => V x j l)
  let b := poly p c Q K (fun _ _ => 1)
  have h1 : Calc S (polyCost n d p) (Set.range a) :=
    poly_cost hd hq hk p c _ (fun j => load (hv j l))
  have h2 : Calc S (polyCost n d p) (Set.range b) :=
    poly_cost hd hq hk p c _ (fun _ => literal 1)
  apply (together h1 h2).thenDo
  let R := S ∪ (Set.range a ∪ Set.range b)
  conv => arg 2; rw [show n = Fintype.card (Fin n)*1 by simp]
  apply table
  intro i
  have e : normalized c Q K V l i = fun x => a i x / b i x := by
    funext x
    simp only [normalized,entry,a,b,poly,mul_one,div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [e]
  exact div (load (show a i ∈ R from Or.inr (Or.inl ⟨i,rfl⟩)))
    (load (show b i ∈ R from Or.inr (Or.inr ⟨i,rfl⟩)))
    (fun x => by simpa [b,poly,entry] using defined x i)

def taylor (p : ℕ) (r : Fin (p+1)) : ℝ := 1 / (r.val.factorial:ℝ)

/-- Corollary 1 concerns the truncated kernel, with no extra claim
about uniform approximation to exponential attention. -/
theorem corollary1 (hd : 0 < d) (hq : Readable S Q) (hk : Readable S K)
    (hv : Readable S V) (p : ℕ)
    (defined : ∀ x i, ∑ j, entry (taylor p) Q K x i j ≠ 0) :
    Calc S (budget n d v p) (⋃ l, Set.range (normalized (taylor p) Q K V l)) :=
  theorem5 hd hq hk hv p _ defined

theorem zero_mass :
    ∑ j, entry (taylor 1) (fun (_ : Unit) (_ _ : Fin 1) => -1)
      (fun _ _ _ => 1) () 0 j = 0 := by
  simp [entry,taylor,Fin.sum_univ_two]
end
end Papers.Attention.Arithmetic

namespace Papers.Attention
open Real Finset

/-- Appendix G, second Theorem 5. The strict distance test is stable
even at the stated additive tolerance. The score is the sum of the
Gaussian distance kernel over the value-one block. -/
theorem additive_rbf {n d t : ℕ} (ht : t ≤ d) (D : Fin n → Fin n → ℕ)
    (y : Fin n → ℝ) :
    let C := 2*log ((n:ℝ)+2)
    (∀ i, |y i - ∑ j, exp (-C*D i j)| ≤ (((n:ℝ)+2)^(2*d))⁻¹) →
    ((∃ i j, D i j < t) ↔ ∃ i, ((n:ℝ)+1)*exp (-C*t) < y i) := by
  intro C err
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have poweq : exp C = ((n:ℝ)+2)^2 := by
    unfold C
    rw [two_mul,exp_add,exp_log (by positivity),sq]
  have small : (((n:ℝ)+2)^(2*d))⁻¹ ≤ exp (-C*t) := by
    rw [neg_mul,exp_neg,pow_mul,← poweq,← exp_nat_mul,mul_comm (d:ℝ)]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hc))
  constructor
  · rintro ⟨i,j,hij⟩
    have term : exp (-C*t)*((n:ℝ)+2)^2 ≤ ∑ k, exp (-C*D i k) := by
      apply le_trans _ (single_le_sum (f:=fun k => exp (-C*D i k))
        (fun k _ => (exp_pos _).le) (mem_univ j))
      rw [← poweq,← exp_add,exp_le_exp]
      have h : (D i j:ℝ)+1 ≤ t := by exact_mod_cast hij
      linarith only [mul_le_mul_of_nonneg_left h hc]
    have gap : (n:ℝ)+2 < ((n:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    exact ⟨i,by linarith only [term,(abs_le.mp (err i)).1,small,
      mul_lt_mul_of_pos_left gap (exp_pos (-C*t))]⟩
  · rintro ⟨i,h⟩
    use i
    by_contra! bad
    have bound : ∑ j, exp (-C*D i j) ≤ (n:ℝ)*exp (-C*t) := by
      calc
        _ ≤ ∑ _j : Fin n, exp (-C*t) := by
          apply sum_le_sum
          intro j _
          exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast bad j) (by simpa using hc))
        _ = _ := by simp
    linarith only [bound,(abs_le.mp (err i)).2,small,h]
end Papers.Attention
