import Papers.StructuredPhase.Spectral

open Papers.Graph Papers.Graph.Normal Papers.Phase Papers.Embedding Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace Papers.StructuredPhase

variable {V : Type} [Fintype V] [DecidableEq V] {m s : ℕ}
  {D : Finset (Finset V)} {p : ℕ} {x : Vec V} {a : ℝ}

/-- All top-set and eigenvector tie choices are allowed. -/
def Init (D : Finset (Finset V)) (p : ℕ) (r : Fin m → V → ℝ) (y : Vec (Fin m)) (z : Vec V) :=
  ∃ T v, Top D p (marginal r y) T ∧ Leading (ray r y) T v ∧ z = ‖y‖ • v

theorem init_exists (hd : D.Nonempty) (hs : ∀ T ∈ D, T.Nonempty)
    (p : ℕ) (r : Fin m → V → ℝ) (y : Vec (Fin m)) : ∃ z, Init D p r y z := by
  obtain ⟨T,top⟩ := top_exists hd p (marginal r y)
  obtain ⟨v,hv⟩ := leading_exists r y (hs _ top.1)
  exact ⟨_,T,v,top,hv,rfl⟩

def amplitudes (r : Fin m → V → ℝ) (x : Vec V) := magnitude (matrix r x)

omit [DecidableEq V] in
theorem amp_norm (r : Fin m → V → ℝ) (x : Vec V) :
    ‖amplitudes r x‖^2 = ‖matrix r x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun i _ => ?_
  change ‖|(matrix r x) i|‖^2 = ‖(matrix r x) i‖^2
  simp

omit [DecidableEq V] in
theorem power_tail (hm : 0 < m) (ha : 0 < a) (hb : a ≤ 1) (hx : 0 < ‖x‖) :
    iid V m {r | a*‖x‖^2 < |‖amplitudes r x‖^2-‖x‖^2|} ≤ 2*rate m a := by
  apply le_trans _ (chi hm ha hb (‖x‖⁻¹ • x) (by simp [norm_smul,hx.ne']))
  apply measure_mono
  intro r h
  change a*‖x‖^2 < |‖amplitudes r x‖^2-‖x‖^2| at h
  rw [amp_norm] at h
  change a < |‖matrix r (‖x‖⁻¹ • x)‖^2 - 1|
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖x‖)
  rwa [show |‖matrix r (‖x‖⁻¹ • x)‖^2 - 1| * ‖x‖^2 =
      |‖matrix r x‖^2 - ‖x‖^2| by
    conv_lhs => rhs; rw [← abs_of_nonneg (sq_nonneg ‖x‖)]
    rw [← abs_mul,sub_mul,one_mul,← mul_pow]
    simp [map_smul,norm_smul,mul_right_comm _ ‖matrix r x‖,hx.ne']]

/-- The two empirical moment events still needed, separated from power. -/
def Moments (D : Finset (Finset V)) (p s : ℕ) (x : Vec V) (a : ℝ)
    (r : Fin m → V → ℝ) :=
  let y := amplitudes r x
  let d := marginal r y
  (∀ T ∈ D, Accurate (ray r y) x T (a*‖x‖^2)) ∧
  ((p = 1 ∧ ∀ j, |d j - pop x j| ≤ a*‖x‖^2/s) ∨
   (p = 2 ∧ ∀ U ∈ D, |score 2 d U - score 2 (pop x) U| ≤ 2*‖x‖^2*(a*‖x‖^2)))

theorem init_error {S : Finset V} (hs : S ∈ D) (size : ∀ T ∈ D, T.card = s)
    (pos : 0 < s) (hx : x ∈ coord S) (hn : 0 < ‖x‖)
    {r : Fin m → V → ℝ} {z : Vec V} (init : Init D p r (amplitudes r x) z)
    (ok : Moments D p s x a r)
    (power : |‖amplitudes r x‖^2-‖x‖^2| ≤ a*‖x‖^2) :
    phaseDist z x ^ 2 ≤ 18*a*‖x‖^2 := by
  obtain ⟨T,v,top,lead,rfl⟩ := init
  have eq := (size _ hs).trans (size _ top.1).symm
  have cap : ‖x‖^2 - ‖mask T x‖^2 ≤ a*‖x‖^2 := by
    rcases ok.2 with ⟨rfl,h⟩|⟨rfl,h⟩
    · have b := sparse_capture top hs hx eq h
      rwa [size _ hs,mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)] at b
    · exact block_capture top hs hx eq hn h
  exact (spectral lead (ok.1 T top.1) cap (norm_nonneg _)).trans (by linarith only [power])

/-- Both initializers, including the strict 1−8/m probability if the
moment failure plus the displayed chi-square tail is strictly below 8/m. -/
theorem init_probability {S : Finset V} (hs : S ∈ D) (size : ∀ T ∈ D, T.card = s)
    (pos : 0 < s) (hx : x ∈ coord S) (hn : 0 < ‖x‖)
    (hm : 0 < m) (ha : 0 < a) (hb : a ≤ 1) (p : ℕ) :
    iid V m {r | ∃ z, Init D p r (amplitudes r x) z ∧
      18*a*‖x‖^2 < phaseDist z x ^ 2} ≤
      iid V m {r | ¬Moments D p s x a r} + 2*rate m a := by
  apply le_trans _ ((measure_union_le _ _).trans
    (add_le_add le_rfl (power_tail hm ha hb hn)))
  apply measure_mono
  rintro r ⟨z,init,bad⟩
  by_cases h : Moments D p s x a r
  · exact Or.inr (lt_of_not_ge fun hp => not_le_of_gt bad (init_error hs size pos hx hn init h hp))
  exact Or.inl h

end Papers.StructuredPhase
