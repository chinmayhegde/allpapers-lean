import Papers.Graph.Growth.IID
import Papers.Graph.Exact
import Papers.ModelCS.Solver
open scoped InnerProductSpace ENNReal
namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] {F : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def pursuit (A : Vec V →ₗ[ℝ] F) (choose cut : Vec V → Finset V) (y : F) :
    ℕ → Finset V × Vec V
  | 0 => (∅,0)
  | i+1 =>
    let a := pursuit A choose cut y i
    let p := LinearMap.adjoint A (y-A a.2)
    let J := a.1 ∪ boost choose p 100
    let z := (ModelCS.leastSquares A (coord J) y).choose
    (cut z,mask (cut z) z)

theorem pursuit_step {A : Vec V →ₗ[ℝ] F} {choose cut : Vec V → Finset V}
    {M T H : Family V} (head : Head M T H choose) (y : F) (i : ℕ) :
    let b := pursuit A choose cut y
    Step A choose cut y (b i).1 (b (i+1)).1 (b i).2 (b (i+1)).2 ∧
      ∃ u z, unions H 100 u ∧ z ∈ coord ((b i).1 ∪ u) ∧
        (∀ v ∈ coord ((b i).1 ∪ u), ⟪y-A z,A v⟫_ℝ = 0) ∧ (b (i+1)).2 = mask (cut z) z := by
  let a := pursuit A choose cut y i
  let p := LinearMap.adjoint A (y-A a.2)
  let u := boost choose p 100
  let ls := ModelCS.leastSquares A (coord (a.1 ∪ u)) y
  simp only [pursuit]
  exact ⟨⟨p,ls.choose,fun v => LinearMap.adjoint_inner_left A v _,.inl ls.choose_spec,rfl,rfl⟩,
    u,ls.choose,boost_mem head p _,ls.choose_spec.1,ls.choose_spec.2,rfl⟩

variable [Fintype E] {z : Ends E V} {c : E → ℝ} {B : ℝ} {k g : ℕ}
def exactDecoder (z : Ends E V) (hc : ∀ i, 0 ≤ c i) (g k : ℕ) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F) : F → ℕ → Finset V × Vec V :=
  let hh : 0 < B+5*B := by positivity
  let head := fun (p : Vec V) (nz : p ≠ 0) =>
    makeHead hh (symmetric z c) (task z hc (g+g) (k+5*k) hh nz)
  let tail := fun (p : Vec V) (nz : p ≠ 0) => task z hc g k hp nz
  pursuit A (headFn head) (tailFn tail)

theorem noiseless (hc : ∀ i, 0 ≤ c i) (hk : 0 < k) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F)
    (rip : UnionRIP A (WGM (network z c) g k B) (Targets (network z c) g k B)
      (Heads (network z c) g k B))
    {x : Vec V} {S : Finset V} (hs : WGM (network z c) g k B S) (hx : x ∈ coord S) :
    ∃ N, ∀ j ≥ N, (exactDecoder z hc g k hp A (A x) j).2 = x := by
  have hh : 0 < B+5*B := by positivity
  let h := fun (p : Vec V) (nz : p ≠ 0) =>
    makeHead hh (symmetric z c) (task z hc (g+g) (k+5*k) hh nz)
  let t := fun (p : Vec V) (nz : p ≠ 0) => task z hc g k hp nz
  let a := pursuit A (headFn h) (tailFn t) (A x)
  have head := graphHead (g := g) hk hp h
  have steps := pursuit_step (A := A) (cut := tailFn t) head (A x)
  exact exactRecovery rip head (graphTail hk hp t) hs hx (fun i => (a i).2)
    (fun i => (a i).1) rfl (empty_model _ _ (by positivity))
    (fun i => (steps i).1) (fun i => (steps i).2)

open Normal MeasureTheory
theorem iid_noiseless {n q ρ : ℕ} {ε : ℝ} {f : Code.Table V ρ}
    (hn : 0 < n) (he : 0 < ε)
    (size : 100000000 * Real.log ((multiplicity (Fintype.card V) g k q ρ : ℝ)/ε) ≤ n)
    (ports : Code.Ports (network z c) f)
    (hq : 0 < q) (scale : 1206*B ≤ (1206*(k:ℝ)+202*g)*q)
    (hc : ∀ i, 0 ≤ c i) (hk : 0 < k) (hp : 0 < B) :
    iid V n {r | ¬ (∀ (x : Vec V) (S : Finset V), WGM (network z c) g k B S → x ∈ coord S →
      ∃ N, ∀ j ≥ N, (exactDecoder z hc g k hp (matrix r) (matrix r x) j).2 = x)} ≤
      ENNReal.ofReal ε := by
  apply le_trans _ ((uniform (iid_law V hn) ports hq scale).trans (sample_size he size))
  apply measure_mono
  intro r bad rip
  exact bad fun _ _ hs hx => noiseless hc hk hp _ rip hs hx
end
end Papers.Graph.Growth
