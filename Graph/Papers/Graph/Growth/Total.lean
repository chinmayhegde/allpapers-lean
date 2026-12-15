import Papers.Graph.Growth.Invoice
namespace Papers.Graph.Growth
noncomputable section
open Runtime (iteration levels nearlyLinear)
open Schedule
variable {V : Type} [Fintype V] [DecidableEq V] {m g k C b q : ℕ}
  {z : Ends (Fin m) V} {c : Fin m → ℝ} {B : ℝ} {p : Vec V}

structure Job (V : Type) [Fintype V] where
  p : Vec V
  g : ℕ
  k : ℕ
  B : ℝ
  hp : 0 < B
  head : Bool

def compact (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (q b : ℕ) (J : Job V) :=
  ∀ nz : J.p ≠ 0,
    ‖J.p‖^2 ≤ (Fintype.card V:ℝ)^q * (problem (network z c) J.g J.k J.hp nz).gap ∧
    ∀ x ∈ (searchLog z hc J.g J.k J.hp nz J.head).2, precise J.p c J.B J.k b x

def Billed (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (C b : ℕ) (J : Job V) (w : ℕ) :=
  let d := Fintype.card V
  (J.p = 0 ∧ w = 2*(d+m)*C) ∨
  ∃ nz : J.p ≠ 0, let L := (searchLog z hc J.g J.k J.hp nz J.head).2
                  ∃ a : Fin L.length → Invocation d m C b,
                    (∀ i, realizes z hc J.p J.hp J.g J.k (L.get i) (a i)) ∧
                    w = (∑ i, work (a i)) + 2*(d+m)*C

theorem price_job (hc : ∀ e, 0 ≤ c e) (C : ℕ) (J : Job V) (limit : compact z hc q b J)
    (hd : Fintype.card V ≤ 2*m) :
    let d := Fintype.card V
    ∃ w, Billed z hc C b J w ∧
      w ≤ (10+q*levels d+3)*((12+b)*m*C*(levels d)^2)+2*(d+m)*C := by
  by_cases zero : J.p = 0
  · exact ⟨_,.inl ⟨zero,rfl⟩,Nat.le_add_left _ _⟩
  obtain ⟨a,h,w⟩ := search_time z hc J.g J.k C J.hp zero J.head hd
    (limit zero).1 (limit zero).2
  exact ⟨_,.inr ⟨zero,a,h,rfl⟩,w⟩

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def select (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ) (hp : 0 < B) :=
  let hh : 0 < B+5*B := by positivity
  headFn (fun _ nz => makeHead hh (symmetric z c) (task z hc (g+g) (k+5*k) hh nz))

def truncateTo (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ) (hp : 0 < B) :=
  tailFn (fun _ nz => task z hc g k hp nz)

/-- The first 100 calls use successive residuals. The last uses the
restricted gradient step on the old support and all selected heads. -/
def requests (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F) (y : F) (i : ℕ) (j : Fin 101) : Job V :=
  let a := recover z hc g k hp A y i
  let p := LinearMap.adjoint A (y-A a.2)
  let H := boost (select z hc g k hp) p
  if j.val < 100 then
    ⟨p-mask (H j.val) p,g+g,k+5*k,B+5*B,by positivity,true⟩
  else
    ⟨a.2+mask (a.1 ∪ H 100) p,g,k,B,hp,false⟩

theorem head_request (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F) (y : F) (i : ℕ) (j : Fin 101) (hj : j.val < 100) :
    let a := recover z hc g k hp A y i
    let H := boost (select z hc g k hp) (LinearMap.adjoint A (y-A a.2))
    H (j.val+1) = H j.val ∪ select z hc g k hp (requests z hc g k hp A y i j).p := by
  simp only [requests,hj,ite_true]; rw [boost]

theorem tail_request (z : Ends (Fin m) V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F) (y : F) (i : ℕ) :
    let v := (requests z hc g k hp A y i 100).p
    let S := truncateTo z hc g k hp v
    recover z hc g k hp A y (i+1) = (S,mask S v) := by
  rfl

/-- Joint noisy recovery and operation bound. The precision and prize
conditions concern only the queries reached by this particular run.
C is the price per level and tx includes the matrix-vector work. -/
theorem total (hc : ∀ e, 0 ≤ c e) (hk : 0 < k) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F) (x : Vec V) (e : F) {S : Finset V}
    (model : WGM (network z c) g k B S) (hx : x ∈ coord S)
    (rip : UnionRIP A (WGM (network z c) g k B) (Targets (network z c) g k B)
      (Heads (network z c) g k B)) (he : 0 < ‖e‖)
    (C tx : ℕ) (hd : Fintype.card V ≤ 2*m)
    (limit : ∀ i < iterations ‖x‖ ‖e‖, ∀ j, compact z hc q b
      (requests z hc g k hp A (A x+e) i j)) :
    let d := Fintype.card V
    let it := iterations ‖x‖ ‖e‖
    let y := recover z hc g k hp A (A x+e) it
    Targets (network z c) g k B y.1 ∧ y.1.card ≤ 5*(k+g) ∧ y.2 ∈ coord y.1 ∧
      ‖x-y.2‖ ≤ 441*‖e‖ ∧
      ∃ w : Fin it → Fin 101 → ℕ,
        (∀ i j, Billed z hc C b (requests z hc g k hp A (A x+e) i.val j) (w i j)) ∧
        (∑ i, (2*tx + ∑ j, w i j)) ≤
          it*(2*tx+101*((13+q)*(12+b)+6)*m*C*(levels d)^3) := by
  let d := Fintype.card V
  let it := iterations ‖x‖ ‖e‖
  obtain ⟨r,s,t,u⟩ := recovery hc hk hp A x e model hx rip he
  choose w h using fun (i : Fin it) (j : Fin 101) =>
    price_job hc C _ (limit i i.isLt j) hd
  refine ⟨r,s,t,u,w,fun i j => (h i j).1,?_⟩
  apply le_trans _ (nearlyLinear (C := C) tx q b it hd)
  have each (i : Fin it) : 2*tx + ∑ j, w i j ≤ iteration tx d m C b q := by
    apply Nat.add_le_add_left
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h i j).2)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
end
end Papers.Graph.Growth
