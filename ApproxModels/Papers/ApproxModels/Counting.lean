import Papers.ApproxModels.Greedy
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

open Finset Real
namespace Papers.ApproxModels.EMD
noncomputable section
variable {s h w B : ℕ}

def firstCol (Q : Paths s h w) : {S : Finset (Fin h) // S.card = s} :=
  ⟨univ.image (Q 0),by rw [card_image_of_injective _ (Q 0).injective,card_fin]⟩

def jump (Q : Paths s h w) (ij : Fin s × Fin w) : ℕ :=
  let x := (Q ij.2.castSucc ij.1).val
  let y := (Q ij.2.succ ij.1).val
  (x-y)+(y-x)

def dir (Q : Paths s h w) (ij : Fin s × Fin w) : Bool :=
  decide ((Q ij.2.castSucc ij.1).val ≤ (Q ij.2.succ ij.1).val)

theorem jump_sum (Q : Paths s h w) : (↑(∑ ij, jump Q ij) : ℝ) = emd Q := by
  rw [← exact_fare,Fintype.sum_prod_type,Nat.cast_sum]
  unfold fare bill
  exact sum_congr rfl (fun i _ => moves_eq (strands Q i))

def bins (Q : Paths s h w) (B : ℕ) : Option (Fin s × Fin w) → ℕ
  | none => B - ∑ ij, jump Q ij
  | some ij => jump Q ij

def code (Q : Paths s h w) (ok : emd Q ≤ B) :
    {S : Finset (Fin h) // S.card = s} ×
    Sym (Option (Fin s × Fin w)) B × (Fin s × Fin w → Bool) :=
  (firstCol Q,(Sym.equivNatSumOfFintype _ B).symm ⟨bins Q B,by
    have b : ∑ ij, jump Q ij ≤ B := by rw [← jump_sum] at ok; exact_mod_cast ok
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel b⟩,dir Q)

theorem decode {Q R : Paths s h w} {b : emd Q ≤ (B:ℝ)} {c : emd R ≤ (B:ℝ)}
    (e : code Q b = code R c) : Q = R := by
  obtain ⟨hf,hd⟩ := Prod.mk.inj e
  obtain ⟨hm,hs⟩ := Prod.mk.inj hd
  have same : bins Q B = bins R B :=
    congrArg Subtype.val ((Sym.equivNatSumOfFintype _ B).symm.injective hm)
  have first : Q 0 = R 0 := by
    have g (P : Paths s h w) : P 0 = (firstCol P).val.orderEmbOfFin (firstCol P).property :=
      orderEmbOfFin_unique' _ (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    exact (g Q).trans ((congrArg (fun S : {S : Finset (Fin h) // S.card = s} =>
      S.val.orderEmbOfFin S.property) hf).trans (g R).symm)
  funext t
  induction t using Fin.induction with
  | zero => exact first
  | succ j ih =>
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    have d : jump Q (i,j) = jump R (i,j) := congrFun same (some (i,j))
    have v : dir Q (i,j) = dir R (i,j) := congrFun hs (i,j)
    simp only [jump,dir,ih,decide_eq_decide] at d v
    omega

open Classical in
def supports (s h w B : ℕ) := univ.filter (model (h := h) (w := w) s (B:ℝ))

theorem count_bound (s h w B : ℕ) :
    (supports s h w B).card ≤ h.choose s * ((s*w+B).choose (s*w) * 2^(s*w)) := by
  classical
  have rep (S : ↥(supports s h w B)) : ∃ Q : Paths s h w, emd Q ≤ (B:ℝ) ∧ S.val = sites Q :=
    (mem_filter.mp S.property).2
  choose Q ok eq using rep
  let f := fun S => code (Q S) (ok S)
  have inj : Function.Injective f := by
    intro S T e
    exact Subtype.ext ((eq S).trans ((congrArg sites (decode e)).trans (eq T).symm))
  have b := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_finset_len,Fintype.card_fin,
    Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool,
    show s*w+1+B-1 = s*w+B by omega,← Nat.choose_symm_add] at b
  exact b

theorem log_choose {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    log (n.choose k) ≤ k * (1 + log ((n:ℝ)/k)) := by
  have hn' := hk.trans_le hn
  have b : (n.choose k : ℝ) ≤ exp k * ((n:ℝ)/k)^k := by
    apply le_trans (Nat.choose_le_pow_div k n)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_div_factorial_le_exp k (by positivity) k) (by positivity : 0 ≤ ((n:ℝ)/k)^k))
    rw [div_pow]
    exact le_of_eq (by field_simp; ring)
  have pos : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have l := log_le_log pos b
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at l
  linarith


/-- An all-budget bound, with k = s(w+1) and no aspect ratio assumption. -/
theorem encoding_log (hs : 0 < s) (cap : s ≤ h) (w B N : ℕ)
    (bound : N ≤ h.choose s * ((s*w+B).choose (s*w) * 2^(s*w))) :
    let k := s*(w+1)
    log (N:ℝ) ≤ s*(1+log ((h:ℝ)/s)) +
      k*(1+log (1+(B:ℝ)/k)+log 2) := by
  intro k
  have hk : 0 < k := by unfold k; positivity
  have l : s*w ≤ k := Nat.mul_le_mul_left s (by omega)
  have cmp : (s*w+B).choose (s*w) ≤ (k+B).choose k := by
    rw [Nat.choose_symm_add,Nat.choose_symm_add (a := k)]
    exact Nat.choose_le_choose _ (by omega)
  have b := bound.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul cmp (Nat.pow_le_pow_right (by norm_num : 0 < 2) l)))
  have hp : 0 < (h.choose s : ℝ) := by exact_mod_cast Nat.choose_pos cap
  have kp : 0 < ((k+B).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+B)
  have hb : log (N:ℝ) ≤
      log ((h.choose s : ℝ) * (((k+B).choose k : ℝ) * 2^k)) := by
    by_cases zero : N = 0
    · rw [zero,Nat.cast_zero,log_zero]
      exact log_nonneg (by exact_mod_cast
        (show 1 ≤ h.choose s * ((k+B).choose k * 2^k) from
          Nat.mul_pos (Nat.choose_pos cap) (Nat.mul_pos
            (Nat.choose_pos (by omega : k ≤ k+B)) (by positivity))))
    · exact log_le_log (by positivity) (by exact_mod_cast b)
  rw [log_mul hp.ne' (by positivity),log_mul kp.ne' (by positivity),log_pow] at hb
  have aux := log_choose hk (by omega : k ≤ k+B)
  rw [Nat.cast_add,add_div,div_self (by positivity : (k:ℝ) ≠ 0)] at aux
  linarith only [hb,aux,log_choose hs cap]

/-- An all-budget bound, with k = s(w+1) and no aspect ratio assumption. -/
theorem theorem23 (hs : 0 < s) (cap : s ≤ h) (w B : ℕ) :
    let k := s*(w+1)
    log (supports s h w B).card ≤ s*(1+log ((h:ℝ)/s)) +
      k*(1+log (1+(B:ℝ)/k)+log 2) := by
  exact encoding_log hs cap w B _ (count_bound s h w B)

/-- Two different constant rows already defeat k log(B/k) at B=k
for arbitrarily many columns. -/
theorem zero_log_failure (w : ℕ) (C : ℝ) :
    C*(w+1:ℝ)*log ((w+1:ℝ)/(w+1)) < log (supports 1 2 w (w+1)).card := by
  let P : Fin 2 → Paths 1 2 w := fun a _ =>
    ⟨⟨fun _ => a,fun _ _ _ => Subsingleton.elim _ _⟩,by
      intro i j; rw [Subsingleton.elim i j]; simp⟩
  classical
  have hm (a) : sites (P a) ∈ supports 1 2 w (w+1) := by
    refine mem_filter.mpr ⟨mem_univ _,P a,?_,rfl⟩
    have same (i : Fin (w+1)) (j) : P a i j = a := rfl
    simp [emd,cost,travel,same]; positivity
  have ne : sites (P 0) ≠ sites (P 1) := by
    intro e
    have h : (0,0) ∈ sites (P 0) := mem_image.mpr ⟨(0,0),mem_univ _,rfl⟩
    rw [e] at h
    obtain ⟨⟨i,j⟩,_,v⟩ := mem_image.mp h
    exact one_ne_zero (show (1:Fin 2) = 0 from congrArg Prod.snd v)
  rw [div_self (by positivity),log_one,mul_zero]
  exact log_pos (by exact_mod_cast one_lt_card.mpr ⟨_,hm 0,_,hm 1,ne⟩)

end
end Papers.ApproxModels.EMD
