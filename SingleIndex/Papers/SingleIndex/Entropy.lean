import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Internal covering numbers for totally bounded pseudometrics. The zero extension
to nonpositive radii lets us integrate over the whole real line. -/
open Set MeasureTheory Real
noncomputable section
namespace Papers.SingleIndex

variable {T U : Type}

def Covers (d : T → T → ℝ) (r : ℝ) (s : Finset T) :=
  ∀ x, ∃ y ∈ s, d x y ≤ r

structure Space (T : Type) where
  d : T → T → ℝ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  nets : ∀ r : ℝ, 0 < r → ∃ s, Covers d r s

namespace Space
variable (D : Space T)

theorem nonneg (x y : T) : 0 ≤ D.d x y := by
  have h := D.tri x y x
  rw [D.self, D.symm y x] at h
  linarith

def number (r : ℝ) := sInf {n : ℕ | ∃ s : Finset T, Covers D.d r s ∧ s.card = n}

theorem minimal {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset T, Covers D.d r s ∧ s.card = D.number r := by
  obtain ⟨s, hs⟩ := D.nets r hr
  exact Nat.sInf_mem (s := {n : ℕ | ∃ s : Finset T, Covers D.d r s ∧ s.card = n})
    ⟨s.card, s, hs, rfl⟩

theorem number_le {r : ℝ} {s : Finset T} (h : Covers D.d r s) : D.number r ≤ s.card :=
  Nat.sInf_le (s := {n : ℕ | ∃ s : Finset T, Covers D.d r s ∧ s.card = n}) ⟨s, h, rfl⟩

theorem number_pos [Nonempty T] {r : ℝ} (hr : 0 < r) : 0 < D.number r := by
  obtain ⟨s, hs, he⟩ := D.minimal hr
  obtain ⟨x⟩ := ‹Nonempty T›
  obtain ⟨y, hy, _⟩ := hs x
  exact he ▸ Finset.card_pos.mpr ⟨y, hy⟩

theorem anti {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : D.number s ≤ D.number r := by
  obtain ⟨C, hC, e⟩ := D.minimal hr
  rw [← e]
  apply D.number_le
  intro x
  obtain ⟨y, hy, hxy⟩ := hC x
  exact ⟨y, hy, hxy.trans h⟩

def H (r : ℝ) := if 0 < r then √(log (D.number r)) else 0

def J := ∫ r, D.H r

theorem H_nonneg (r : ℝ) : 0 ≤ D.H r := by unfold H; split <;> positivity

theorem J_nonneg : 0 ≤ D.J := integral_nonneg D.H_nonneg

variable [Nonempty T]

theorem one_le {r : ℝ} (hr : 0 < r) : (1:ℝ) ≤ D.number r := by
  exact_mod_cast D.number_pos hr

theorem H_sq {r : ℝ} (hr : 0 < r) : D.H r ^ 2 = log (D.number r) := by
  rw [H, if_pos hr, sq_sqrt (log_nonneg (D.one_le hr))]

theorem H_anti : AntitoneOn D.H (Ioi 0) := by
  intro r hr s hs h
  rw [H, H, if_pos (mem_Ioi.mp hr), if_pos (mem_Ioi.mp hs)]
  exact sqrt_le_sqrt (log_le_log (by exact_mod_cast D.number_pos hs)
    (by exact_mod_cast D.anti hr h))

theorem H_meas : Measurable D.H := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a := (0:ℝ)))
  · exact Antitone.measurable (fun x y h => D.H_anti x.property y.property h)
  · have he : ((Ioi (0:ℝ))ᶜ).restrict D.H = fun _ => 0 := by
      funext x
      exact if_neg (show ¬ 0 < x.val from x.property)
    rw [he]
    exact measurable_const

omit [Nonempty T] in
theorem J_eq : D.J = ∫ r in Ioi (0:ℝ), D.H r := by
  rw [← integral_indicator measurableSet_Ioi]
  unfold J
  congr 1
  funext r
  by_cases hr : 0 < r
  · exact (indicator_of_mem (mem_Ioi.mpr hr) D.H).symm
  rw [indicator_of_not_mem (show r ∉ Ioi (0:ℝ) from hr), H, if_neg hr]

omit [Nonempty T] in
/-- Every pair at distance larger than twice the radius needs two centers. -/
theorem separated {r : ℝ} (hr : 0 < r) {x y : T} (h : 2*r < D.d x y) : 2 ≤ D.number r := by
  obtain ⟨s, hc, he⟩ := D.minimal hr
  obtain ⟨u, hu, hx⟩ := hc x
  obtain ⟨v, hv, hy⟩ := hc y
  by_contra! hn
  have eq := Finset.card_le_one.mp (show s.card ≤ 1 by omega) u hu v hv
  subst v
  linarith [D.tri x u y, D.symm u y]

/-- One dyadic annulus pays for one layer of the chain. -/
theorem annulus (hi : Integrable D.H) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi r, D.H t) + r/2 * D.H r ≤ ∫ t in Ioi (r/2), D.H t := by
  have h : r/2 ≤ r := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi h, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hi.integrableOn hi.integrableOn, add_comm]
  refine add_le_add ?_ le_rfl
  calc
    _ = ∫ _t in Ioc (r/2) r, D.H r := by
      rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, max_eq_left (by linarith)]
      ring
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const.mpr (Or.inr (by simp))) hi.integrableOn measurableSet_Ioc
      intro t ht
      exact D.H_anti (show 0 < t from lt_trans (by positivity : 0 < r/2) ht.1) hr ht.2

end Space
end Papers.SingleIndex
