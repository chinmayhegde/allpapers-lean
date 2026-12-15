import Papers.Embedding
open Real MeasureTheory Papers.Graph Papers.Graph.Normal
open scoped ENNReal
namespace Papers.Phase
noncomputable section
variable {V : Type} [Fintype V] {n : ℕ}

/-- The excess of perturbation energy over a large multiple of signal
energy. Both arguments are real scalar measurements. -/
def excess (y x : ℝ) := max 0 (y^2-10^32*x^2)

def envelope (y x : ℝ) :=
  1 + 0.0000001 * factor (1/4) 0 y + 10000000 * factor (-(10^32)/4) 0 x

/-- A separable upper bound avoids assuming independence of two projections
of the same Gaussian row. -/
theorem dominate (y x : ℝ) : exp (excess y x / 8) ≤ envelope y x := by
  unfold envelope excess factor
  rcases le_total (y^2-10^32*x^2) 0 with h|h
  · rw [max_eq_left h,zero_div,exp_zero]
    linarith only [exp_pos (1/4*(y^2-0)),exp_pos (-(10^32)/4*(x^2-0))]
  rw [max_eq_right h]
  let a := 1/4*(y^2-0)
  let b := -(10^32)/4*(x^2-0)
  have m := sq_nonneg (exp (a/2)-10000000*exp (b/2))
  have u (c : ℝ) : exp (c/2)^2 = exp c := by rw [sq,← exp_add]; ring_nf
  have v : exp (a/2)*exp (b/2) = exp ((y^2-10^32*x^2)/8) := by
    rw [← exp_add]; unfold a b; ring_nf
  change _ ≤ 1 + 0.0000001 * exp a + 10000000 * exp b
  linarith only [u a,u b,v,m,exp_pos ((y^2-10^32*x^2)/8)]

theorem projection_moment (x : Vec V) (hx : ‖x‖ = 1) (t : ℝ) :
    (∫ r, factor t 0 (dot x r) ∂rowLaw V) = moment t 0 := by
  rw [← mgf,← row_normal x hx]
  exact (integral_map (show Measurable (dot x) by unfold dot; fun_prop).aemeasurable
    (show Measurable (factor t 0) by unfold factor; fun_prop).aestronglyMeasurable).symm

theorem estimate {t c : ℝ} (ht : t < 1/2) (hc : 0 ≤ c) (check : 1 ≤ c^2*2*(1/2-t)) :
    0 < moment t 0 ∧ moment t 0 ≤ c := by
  have p : 0 < 1/2-t := by linarith
  unfold moment
  rw [mul_zero,neg_zero,exp_zero,one_mul]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,(div_le_iff₀ p).mpr
    (by linarith only [mul_le_mul_of_nonneg_right check Real.pi_pos.le])⟩

def row (y x : Vec V) (r : V → ℝ) := envelope (dot y r) (dot x r)

theorem row_bound (y x : Vec V) (hy : ‖y‖ = 1) (hx : ‖x‖ = 1) :
    0 < (∫ r, row y x r ∂rowLaw V) ∧
    (∫ r, row y x r ∂rowLaw V) ≤ exp 0.000001 := by
  have f := estimate (t := 1/4) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  have g := estimate (t := -(10^32)/4) (c := 0.000000000000001)
    (by norm_num) (by norm_num) (by norm_num)
  have integr (v : Vec V) (hv : ‖v‖ = 1) (t : ℝ) (ht : 0 < moment t 0) :
      Integrable (fun r => factor t 0 (dot v r)) (rowLaw V) := by
    by_contra no
    exact ht.ne' ((projection_moment v hv t).symm.trans (integral_undef no))
  have a := (integr y hy _ f.1).const_mul 0.0000001
  have b := (integr x hx _ g.1).const_mul 10000000
  unfold row envelope
  have i : Integrable (fun r => 1 + 0.0000001 * factor (1/4) 0 (dot y r)) (rowLaw V) :=
    (integrable_const (1:ℝ)).add a
  rw [integral_add i b,integral_add (integrable_const (1:ℝ)) a,
    integral_const,integral_const_mul,integral_const_mul,projection_moment y hy,
    projection_moment x hx,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  constructor <;> linarith [add_one_le_exp 0.000001]

def energy (v u : Vec (Fin n)) := ∑ i, excess (v i) (u i)
def tail (n : ℕ) := ENNReal.ofReal (exp (n * (-0.000004)))

theorem soft_tail (hn : 0 < n) (y x : Vec V) (hy : ‖y‖ = 1) (hx : ‖x‖ = 1) :
    iid V n {r | 0.00004 < energy (matrix r y) (matrix r x)} ≤ tail n := by
  let f := fun (r : Fin n → V → ℝ) => exp (n*(-0.000005))*∏ i, row y x (r i)
  have prod : (∫ r, f r ∂iid V n) =
      exp (n*(-0.000005))*(∫ r, row y x r ∂rowLaw V)^n := by
    unfold f
    rw [integral_const_mul]
    congr 1
    letI : MeasureSpace (V → ℝ) := ⟨rowLaw V⟩
    haveI : SigmaFinite (volume : Measure (V → ℝ)) := inferInstanceAs (SigmaFinite (rowLaw V))
    simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin n) (row y x)
  obtain ⟨p,h⟩ := row_bound y x hy hx
  have hi : Integrable f (iid V n) := by
    by_contra no
    apply (mul_pos (exp_pos _) (pow_pos p n)).ne'
    exact prod.symm.trans (integral_undef no)
  have nn : ∀ r, 0 ≤ f r := by
    intro r
    exact mul_nonneg (exp_pos _).le (Finset.prod_nonneg (fun i _ =>
      (exp_pos _).le.trans (dominate (dot y (r i)) (dot x (r i)))))
  have meas : Measurable f := by unfold f row envelope factor dot; fun_prop
  have a := meas_ge_le_lintegral_div (μ := iid V n) (meas.ennreal_ofReal.aemeasurable)
    (ε := 1) one_ne_zero ENNReal.one_ne_top
  rw [div_one,← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall nn),prod] at a
  apply le_trans _ (a.trans ?_)
  · apply measure_mono
    intro r bad
    suffices 1 ≤ f r by simpa using ENNReal.ofReal_le_ofReal this
    have e (i : Fin n) : excess (dot y (r i)) (dot x (r i)) =
        (n:ℝ)*excess (matrix r y i) (matrix r x i) := by
      change _ = (n:ℝ)*excess (dot y (r i) / √n) (dot x (r i) / √n)
      unfold excess
      rw [mul_max_of_nonneg _ _ (by positivity),mul_zero,div_pow,div_pow,Real.sq_sqrt (by positivity)]
      congr 1
      have pos : (0:ℝ) < n := by exact_mod_cast hn
      field_simp
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (s := Finset.univ) (fun i _ => (exp_pos _).le)
        (fun i _ => dominate (dot y (r i)) (dot x (r i)))) (exp_pos _).le)
    rw [← Real.exp_sum,← exp_add,one_le_exp_iff,← Finset.sum_div]
    simp_rw [e]
    rw [← Finset.mul_sum]
    change 0.00004 < ∑ i, excess (matrix r y i) (matrix r x i) at bad
    linarith only [mul_le_mul_of_nonneg_left bad.le (Nat.cast_nonneg (α := ℝ) n)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h n) (exp_pos _).le)
  rw [← Real.exp_nat_mul,← exp_add]
  exact le_of_eq (by ring_nf)
end
end Papers.Phase
