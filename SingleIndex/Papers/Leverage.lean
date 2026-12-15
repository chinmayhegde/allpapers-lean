import Papers.Embedding
import Papers.Sampling

open Real Module Finset
open scoped Classical
namespace Papers.Leverage
open Sampling
noncomputable section
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] {m : ℕ}

def rows (p : I → ℝ) (X : E →ₗ[ℝ] (I → ℝ)) (s : Fin m → I) :
    E →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun w := (WithLp.equiv 2 (Fin m → ℝ)).symm
    (fun j => X w (s j) / √(p (s j)*m))
  map_add' x y := by ext j; simp [add_div]
  map_smul' c x := by ext j; simp [mul_div_assoc]

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem energy (p : I → ℝ) (X : E →ₗ[ℝ] (I → ℝ)) (s : Fin m → I)
    (hp : ∀ i, 0 ≤ p i) (x : E) :
    ‖rows p X s x‖^2 = estimate p (fun i => X x i ^ 2) s := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),estimate,sum_div]
  apply sum_congr rfl
  intro j _
  change ‖X x (s j) / √(p (s j)*m)‖^2 = X x (s j)^2 / p (s j) / m
  rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (mul_nonneg (hp _) (by positivity))]
  simp [div_eq_mul_inv,mul_inv,mul_assoc,mul_comm,mul_left_comm]

def good (p : I → ℝ) (X : E →ₗ[ℝ] (I → ℝ)) (a : ℝ) (s : Fin m → I) :=
  ∀ x, (1-a)*‖x‖^2 ≤ ‖rows p X s x‖^2 ∧ ‖rows p X s x‖^2 ≤ (1+a)*‖x‖^2

def risk (m k : ℕ) (a d : ℝ) :=
  ((40000^k : ℕ):ℝ) * (2*exp (-(m:ℝ)*(a/2)^2/(3*d)))

/-- Leverage sampling on every direction. The scalar net route pays
an extra dimension compared with the matrix Chernoff bound. -/
theorem uniform (p : I → ℝ) (X : E →ₗ[ℝ] (I → ℝ)) {a d : ℝ}
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hd : 0 < d) (ha : 0 < a) (ha' : a ≤ 2)
    (iso : ∀ x, ∑ i, X x i ^ 2 = ‖x‖^2)
    (lev : ∀ x i, X x i ^ 2 ≤ p i*d*‖x‖^2) :
    (∑ s : Fin m → I, if good p X a s then 0 else mass p s) ≤ risk m (finrank ℝ E) a d := by
  obtain ⟨T,card,unit,cover⟩ := Graph.Normal.net E
  let L := fun (w : T) i => X w.val i ^ 2
  have size (w : T) : ∑ i, L w i = 1 := by simp [L,iso,unit w.val w.property]
  have cap (w : T) (i : I) : L w i ≤ p i*d*1 := by
    simpa [L,unit w.val w.property] using lev w.val i
  have b := simultaneous p L (fun _ => 1) hm hp total hd (fun _ _ => sq_nonneg _)
    cap (fun w => (size w).le) (show 0 < a/2 by positivity) (by linarith)
  apply le_trans _ (b.trans (mul_le_mul_of_nonneg_right (show (Fintype.card T : ℝ) ≤
    ((40000^(finrank ℝ E) : ℕ):ℝ) by exact_mod_cast (Fintype.card_coe T).le.trans card)
    (by positivity)))
  apply sum_le_sum
  intro s _
  have nn : 0 ≤ mass p s := prod_nonneg (fun _ _ => hp _)
  split_ifs with ok bad bad <;> try linarith only [nn]
  apply False.elim
  apply ok
  apply Embedding.transfer _ unit cover
  intro x hx
  have u := le_of_not_gt (not_exists.mp bad ⟨x,hx⟩)
  rw [size,mul_one] at u
  rw [energy _ _ _ hp]
  exact u
end
end Papers.Leverage
