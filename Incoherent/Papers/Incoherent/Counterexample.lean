import Papers.Incoherent.Dynamics

open scoped InnerProductSpace
noncomputable section
namespace Papers.Incoherent.Example

def sensor : ℝ →ₗ[ℝ] ℝ := (9/10:ℝ) • LinearMap.id
def proxy (y : ℝ) := 90/119*y
def roundPair (x : ℝ) : ℝ := if x ≤ 1/2 then 0 else 1
def zeroMap (_ : ℝ) : ℝ := 0

theorem nearest : Project {0,1} 0 roundPair := by
  constructor
  · intro x; unfold roundPair; split <;> simp
  · intro x y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    simp only [Real.norm_eq_abs,sq_abs,add_zero,roundPair]
    rcases hy with rfl | rfl <;> split <;> nlinarith

/-- The paper explicitly takes ε = 0 for the zero second model on p. 7. -/
theorem instance_ok : Setup {0,1} {0} sensor proxy roundPair zeroMap (19/100) 0 0 := by
  refine ⟨nearest,⟨by simp [zeroMap],?_⟩,?_,?_,?_,by norm_num,
    by norm_num,le_rfl,by norm_num⟩
  · simp [zeroMap]
  · intro x y; simp [sensor,proxy]; ring
  · intro a _ u _ b _ v _
    dsimp only
    simp only [sensor,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,
      Real.norm_eq_abs,sq_abs]
    constructor <;> nlinarith [sq_nonneg (a-u+(b-v))]
  · intro a _ u _ b hb v hv
    simp only [Set.mem_singleton_iff] at hb hv
    simp [Inc,hb,hv]

def data := sensor (1+0) + (-3/10)
def loss (n : ℕ) := residual sensor data (run sensor proxy roundPair zeroMap data n) / 2

theorem stuck (n : ℕ) : run sensor proxy roundPair zeroMap data n = (0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih]
    norm_num [data,sensor,proxy,roundPair,zeroMap]

theorem loss_value (n : ℕ) : loss n = 9/50 := by
  unfold loss; rw [stuck]; norm_num [residual,data,sensor,Real.norm_eq_abs]

-- Constants in (9) and the proof on pp. 11–12.
def ratio : ℝ := (1+19/100)/(1-19/100)*0/(1-0)
def alpha : ℝ := (2*(19/100)/(1-19/100)+6*ratio)/(1-4*ratio)
def cost : ℝ := (1/2+5*ratio)/(1-4*ratio)
def beta : ℝ := cost/(1-alpha)

/-- Equation (9) fails at every step, and no stopping time gives the
advertised squared residual bound at ν = 1/20, even with γ = 0. -/
theorem noisy_failure (n : ℕ) :
    loss (n+1) > alpha * loss n + cost * (-3/10)^2 ∧
    2 * loss n > beta * (-3/10)^2 + 1/20 := by
  rw [loss_value,loss_value]
  norm_num [beta,cost,alpha,ratio]

/-- The printed time budget also fails independently of β. With noiseless
data z = 9/10 and ν = ‖z‖²/2, it permits only the initial iterate. -/
theorem time_failure (q : ℝ) :
    let z := sensor (1+0)
    let ν := ‖z‖^2/2
    0 < ν ∧ ⌈Real.log (‖z‖^2/(2*ν))/Real.log (1/q)⌉₊ = 0 ∧
    residual sensor z (run sensor proxy roundPair zeroMap z 0) > ν := by
  norm_num [residual,run,sensor,Real.norm_eq_abs,Real.log_one]

end Papers.Incoherent.Example
