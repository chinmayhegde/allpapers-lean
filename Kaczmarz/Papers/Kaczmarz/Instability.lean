import Papers.Kaczmarz.Tree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! A path with nonnormal sweep. Even with zero errors at both endpoints,
one cannot substitute spectral radius for the Euclidean contraction factor. -/
noncomputable section
namespace Papers.Kaczmarz.Instability
open scoped InnerProductSpace ENNReal
open Filter Tree

abbrev V := EuclideanSpace ℝ (Fin 2)
def point (x y : ℝ) : V := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x,y]
@[simp] theorem p0 (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem p1 (x y : ℝ) : point x y 1 = y := rfl
@[simp] theorem zero : point 0 0 = 0 := by ext i; fin_cases i <;> rfl
theorem point_sq (x y : ℝ) : ‖point x y‖^2 = x^2+y^2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]

inductive Row where
  | first | tilt | noisy | last
open Row

def a : Row → V
  | first => point 0 1
  | tilt => point 1 (-1)
  | noisy | last => point 1 0

def Q : Row → V → V
  | first, v => point (v 0) 0
  | tilt, v => point ((v 0 + v 1)/2) ((v 0 + v 1)/2)
  | noisy, v | last, v => point 0 (v 1)

/-- All four row types are ordinary homogeneous Kaczmarz projections at relaxation one. -/
theorem actual (i : Row) (v : V) :
    a i ≠ 0 ∧ Q i v = v - (⟪a i,v⟫_ℝ / ‖a i‖^2) • a i := by
  constructor
  · intro h
    have h0 := congrArg (fun u : V => u 0) h
    have h1 := congrArg (fun u : V => u 1) h
    cases i <;> simp [a] at h0 h1
  · ext j
    cases i <;> fin_cases j <;>
      simp [a,Q,point_sq,PiLp.inner_apply, Fin.sum_univ_two] <;> ring

theorem unique (v : V) (h : ∀ i, ⟪a i,v⟫_ℝ = 0) : v = 0 := by
  have x := h first
  have y := h last
  simp [a,PiLp.inner_apply, Fin.sum_univ_two] at x y
  ext i
  fin_cases i
  · exact y
  · exact x

def push (i : Row) (T : Tree Row) : Tree Row :=
  fork i (n:=1) (fun _ => 1) (by simp) (by simp) (fun _ => T)

def tail : ℕ → Tree Row
  | 0 => leaf last
  | n+1 => push noisy (tail n)

def chain := push first (push tilt (tail 17))

theorem push_apply (i : Row) (T : Tree Row) (A : Row → V → V) (δ : Row → V) (x : V) :
    run A δ (push i T) x = run A δ T (A i x) + δ i := by
  simp [push,run]

theorem depth (l : chain.Leaves) : (chain.path l).length = 20 := by
  have h (n : ℕ) (u : (tail n).Leaves) : ((tail n).path u).length = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_,u⟩ := u
      exact congrArg Nat.succ (ih u)
  obtain ⟨_,_,u⟩ := l
  exact congrArg (fun n => n+2) (h 17 u)

def perturb (d : V) : Row → V
  | noisy => d
  | _ => 0

theorem tail_run (n : ℕ) (x : V) (b : ℝ) (d : V) :
    run (fun i v => Q i v + perturb (point 0 b) i) (perturb d) (tail n) x =
      point 0 (x 1 + n*b) + n • d := by
  induction n generalizing x with
  | zero => simp [tail, run, Q, perturb]
  | succ n ih =>
    rw [tail, push_apply, ih, Nat.cast_succ, succ_nsmul]
    simp only [Q,perturb,PiLp.add_apply,p1]
    rw [← add_assoc,show x 1 + b + n*b = x 1 + (n+1)*b by ring]

def B : Module.End ℝ V where
  toFun x := point 0 (x 0/2)
  map_add' := by intro x y; ext i; fin_cases i <;> simp; ring
  map_smul' := by intro t x; ext i; fin_cases i <;> simp; ring

theorem one_pass (x : V) (b : ℝ) (d : V) :
    run (fun i v => Q i v + perturb (point 0 b) i) (perturb d) chain x =
      point 0 (x 0/2 + 17*b) + 17 • d := by
  rw [chain, push_apply, push_apply, tail_run]
  simp [perturb,Q]

theorem clean (x : V) : run Q 0 chain x = B x := by
  have hz : perturb 0 = 0 := by funext i; cases i <;> rfl
  have h := one_pass x 0 0
  simp only [zero, hz, Pi.zero_apply, add_zero,mul_zero,smul_zero] at h
  exact h

theorem nilpotent : B^2 = 0 := by
  ext x i
  change point 0 (point 0 (x 0/2) 0 / 2) i = 0
  simp

theorem radius : spectralRadius ℝ B = 0 := by
  apply le_antisymm _ bot_le
  unfold spectralRadius
  refine iSup_le fun c => iSup_le fun hc => ?_
  have he := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hc).pow 2
  rw [nilpotent] at he
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have hz : (0:V) = c^2 • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hh := (smul_eq_zero.mp hz.symm).resolve_right hv.2
  simp [sq_eq_zero_iff.mp hh]

/-- The first pass pools in direction e₁. The second pools in direction e₂,
where the surviving part of the first error adds constructively. -/
def d (n : ℕ) := if n % 2 = 0 then point 1 0 else point 0 1
def ε : Row → V := perturb (point 0 1)
def δ (n : ℕ) : Row → V := perturb (d n)

theorem bounded (n : ℕ) (i : Row) : ‖ε i‖ ≤ 1 ∧ ‖δ n i‖ ≤ 1 := by
  have e1 : ‖point 1 0‖ ≤ 1 :=
    le_of_sq_le_sq (by norm_num [point_sq]) zero_le_one
  have e2 : ‖point 0 1‖ ≤ 1 :=
    le_of_sq_le_sq (by norm_num [point_sq]) zero_le_one
  cases i <;> simp only [ε,δ,perturb,norm_zero,zero_le_one,true_and]
  exact ⟨e2,by unfold d; split <;> assumption⟩

def x : ℕ → V
  | 0 => 0
  | n+1 => if n % 2 = 0 then point 17 17 else point 0 (85/2)

theorem first_coordinate (n : ℕ) : x n 0 = if n % 2 = 0 then 0 else 17 := by
  cases n with
  | zero => simp [x]
  | succ n =>
    rw [x]
    split <;> split <;> first | rfl | omega

theorem recurrence (n : ℕ) :
    x (n+1) = run (fun i v => Q i v + ε i) (δ n) chain (x n) := by
  rw [δ,ε,one_pass,x,first_coordinate,d]
  split <;> ext i <;> fin_cases i <;> norm_num [point,show ∀ v : V, (17:ℕ) • v = (17:ℝ) • v by
    intro v; exact_mod_cast (Nat.cast_smul_eq_nsmul ℝ 17 v).symm]

theorem limit_size : limsup (fun n => ‖x n‖) atTop = 85/2 := by
  have h : ∀ n, ‖x n‖ ≤ 85/2 := by
    intro n
    apply le_of_sq_le_sq _ (by norm_num)
    cases n with
    | zero => norm_num [x]
    | succ n => rw [x]; split <;> norm_num [point_sq]
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop 
      (fun n => norm_nonneg (x n))) (Eventually.of_forall h)
  apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le (Eventually.of_forall h))
  rw [frequently_atTop]
  intro n
  refine ⟨2*n+1+1,by omega,?_⟩
  rw [x,if_neg (by omega : (2*n+1)%2 ≠ 0)]
  exact le_of_sq_le_sq (by norm_num [point_sq]) (norm_nonneg _)

/-- Equation (43) fails with K = 20 nodes, M = 1 and spectral radius zero. -/
theorem theorem18_refuted :
    x 0 = 0 ∧ (∀ v, run Q 0 chain v = B v) ∧ spectralRadius ℝ B = 0 ∧
    (∀ l : chain.Leaves, (chain.path l).length = 20) ∧
    (∀ n i, ‖ε i‖ ≤ 1 ∧ ‖δ n i‖ ≤ 1) ∧
    (∀ n, x (n+1) = run (fun i v => Q i v + ε i) (δ n) chain (x n)) ∧
    2*20*1/(1-(spectralRadius ℝ B).toReal) < limsup (fun n => ‖x n‖) atTop := by
  exact ⟨rfl,clean,radius,depth,bounded,recurrence,by rw [limit_size,radius]; norm_num⟩
end Papers.Kaczmarz.Instability
