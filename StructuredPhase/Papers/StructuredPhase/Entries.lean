import Papers.StructuredPhase.Initialize

open Papers.Graph Papers.Graph.Normal Finset
open scoped InnerProductSpace
noncomputable section
namespace Papers.StructuredPhase
variable {V : Type} [Fintype V] [DecidableEq V] {m s : ℕ}
  {D : Finset (Finset V)} {x : Vec V} {a : ℝ} {r : Fin m → V → ℝ}

def entry (r : Fin m → V → ℝ) (y : Vec (Fin m)) (i j : V) :=
  ∑ l, y l ^ 2 * r l i * r l j

def center (x : Vec V) (i j : V) :=
  (if i = j then ‖x‖^2 else 0) + 2*x i*x j

def quad (T : Finset V) (v : Vec V) (C : V → V → ℝ) :=
  ∑ i ∈ T, ∑ j ∈ T, v i * v j * C i j

omit [DecidableEq V] in
theorem restrict_dot {T : Finset V} {v : Vec V} (hv : v ∈ coord T) (u : V → ℝ) :
    dot v u = ∑ i ∈ T, v i*u i :=
  (sum_subset (subset_univ _) (fun i _ hi => by simp [hv i hi])).symm

omit [DecidableEq V] in
theorem ray_eq (y : Vec (Fin m)) {T : Finset V} {v : Vec V} (hv : v ∈ coord T) :
    ray r y v = quad T v (entry r y) := by
  unfold ray quad entry
  simp_rw [restrict_dot hv,sq (∑ i ∈ T, v i * _),sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => by ring))

theorem center_eq (x : Vec V) {T : Finset V} {v : Vec V} (hv : v ∈ coord T) (hu : ‖v‖ = 1) :
    quad T v (center x) = ‖x‖^2 + 2*⟪x,v⟫_ℝ^2 := by
  have h : ⟪x,v⟫_ℝ = ∑ i ∈ T, v i*x i := by
    rw [← restrict_dot hv,PiLp.inner_apply]
    simp [dot]
  have e := energy T v
  rw [fixed hv,hu,one_pow] at e
  unfold quad center
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp only [mul_ite,mul_zero,sum_ite_eq,ite_mul,zero_mul]
    simp [← sum_mul,← sq,← e]
  · rw [h,sq]
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))

theorem quad_gap {C H : V → V → ℝ} {η : ℝ}
    (ok : ∀ i j, |C i j - H i j| ≤ η)
    {T : Finset V} {v : Vec V} (hv : v ∈ coord T) (hu : ‖v‖ = 1) :
    |quad T v C - quad T v H| ≤ T.card * η := by
  have e := energy T v
  rw [fixed hv,hu,one_pow] at e
  unfold quad
  simp only [← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (v i^2 + v j^2)/2 * η := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_mul]
      apply mul_le_mul _ (ok i j) (abs_nonneg _) (by positivity)
      nlinarith [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
    _ = _ := by
      simp only [← sum_mul,← sum_div,sum_add_distrib,← e,sum_const,nsmul_eq_mul,mul_one,
        ← mul_sum]
      ring

theorem square_gap {d c E η : ℝ} (he : 0 ≤ E) (lo : 0 ≤ c) (hi : c ≤ 3*E)
    (small : η ≤ E) (bound : |d-c| ≤ η) :
    |d^2-c^2| ≤ 7*E*η := by
  rw [sq_sub_sq,abs_mul]
  apply mul_le_mul _ bound (abs_nonneg _) (by positivity)
  obtain ⟨l,u⟩ := abs_le.mp bound
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem entries_suffice (size : ∀ T ∈ D, T.card = s)
    (pos : 0 < s) (ha : 0 < a) (hb : a ≤ 1)
    (ok : ∀ i j, |entry r (amplitudes r x) i j - center x i j| ≤ a*‖x‖^2/(4*s))
    {p : ℕ} (choice : p = 1 ∨ p = 2) : Moments D p s x a r := by
  let η := a*‖x‖^2/(4*s)
  have h : (1:ℝ) ≤ s := by exact_mod_cast pos
  have eq : (s:ℝ)*η = a*‖x‖^2/4 := by unfold η; field_simp; ring
  have small : η ≤ ‖x‖^2 := by
    unfold η
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*s),mul_comm a]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  let d := marginal r (amplitudes r x)
  have diag (j : V) : |d j - pop x j| ≤ η := by
    simpa [d,marginal,pop,entry,center,sq,mul_assoc,η] using ok j j
  refine ⟨?_,?_⟩
  · intro T ht v hv hu
    rw [ray_eq _ hv,← center_eq x hv hu]
    apply (quad_gap ok hv hu).trans
    rw [size T ht,eq]
    linarith [show 0 ≤ a*‖x‖^2 by positivity]
  rcases choice with rfl|rfl
  · refine Or.inl ⟨rfl,fun j => (diag j).trans ?_⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Or.inr ⟨rfl,?_⟩
  intro U hu
  unfold score
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have b (j : V) : |d j^2 - pop x j^2| ≤ 7*‖x‖^2*η := by
    have z := monotone (subset_univ ({j} : Finset V)) x
    rw [energy,sum_singleton,fixed (show x ∈ coord univ by intro i hi; simp at hi)] at z
    apply square_gap (sq_nonneg _) (by unfold pop; positivity) _ small (diag j)
    unfold pop; linarith
  apply (sum_le_sum (s := U) (fun j _ => b j)).trans
  rw [sum_const,nsmul_eq_mul,size _ hu,mul_left_comm,eq]
  linarith only [show 0 ≤ a*‖x‖^2*‖x‖^2 by positivity]

end Papers.StructuredPhase
