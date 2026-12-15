import Papers.Graph.Growth.Progress
import Papers.Graph.Certified

namespace Papers.Graph.Growth
noncomputable section
variable {V E : Type} [DecidableEq V] {z : Ends E V} {s : Finset V}
  {l : List E} {g k j : ℕ} {B a b w : ℝ} {c : E → ℝ}

def network (z : Ends E V) (c : E → ℝ) : Network V :=
  fun x y w => ∃ e, Arc z e x y ∧ w = c e

omit [DecidableEq V] in
theorem symmetric (z : Ends E V) (c : E → ℝ) : Undirected (network z c) := by
  rintro x y w ⟨e,h,rfl⟩
  exact ⟨e,h.rev,rfl⟩

theorem realize (hc : ∀ e, 0 ≤ c e) (h : Build z s l g) :
    Spans (network z c) s g l.length (sumL l c) := by
  induction h with
  | empty => exact .empty
  | root _ n ih => exact ih.root n
  | @link S L r e x y _ a hx n ih =>
    rw [List.length_cons,sum_cons,add_comm (c e)]
    exact ih.link hx n ⟨e,a,rfl⟩ (hc _)
  | perm _ q ih => rw [← q.length_eq,← sum_perm q]; exact ih

theorem represent (h : Spans (network z c) s g j w) :
    ∃ l, Cover z s l g ∧ l.length = j ∧ sumL l c = w := by
  induction h with
  | empty => exact ⟨[],.empty,rfl,rfl⟩
  | root _ _ ih =>
    obtain ⟨l,t,e,q⟩ := ih
    exact ⟨l,t.root,e,q⟩
  | link _ hx _ a _ ih =>
    obtain ⟨e,h,rfl⟩ := a
    obtain ⟨l,t,rfl,rfl⟩ := ih
    exact ⟨e::l,t.link h hx,rfl,by rw [sum_cons,add_comm]⟩

def fee (c : E → ℝ) (a B : ℝ) (k : ℕ) (e : E) := Cuts.bill a B k 1 (c e)
theorem fees (l : List E) (c : E → ℝ) (a B : ℝ) (k : ℕ) :
    sumL l (fee c a B k) = Cuts.bill a B k l.length (sumL l c) := by
  induction l with
  | nil => simp [Cuts.bill]
  | cons e l ih =>
    rw [sum_cons,ih,sum_cons,List.length_cons]
    unfold fee Cuts.bill; push_cast; ring

variable [Fintype V] {p : Vec V}

theorem penalty (p : Vec V) (b : ℝ) (s : Finset V) :
    loss (fun v => b * p v ^ 2) s = b * (‖p‖^2 - prize p s) := by
  rw [remaining,prize,energy,Finset.mul_sum]; rfl

def rootsNeeded (V : Type) [Fintype V] (g : ℕ) := min g (Fintype.card V)
theorem root_limit (x : Forest (network z c) g) : x.roots ≤ rootsNeeded V g := by
  apply le_min x.limit
  have q := Finset.card_le_univ x.vertices
  rw [(forest_size x.valid).1] at q
  omega

/-- Theorem 5 on a finite undirected edge list. Every legal run meets
the prize-collecting guarantee, including any choices at ties. -/
theorem theorem5 {money : V → ℝ} (hc : ∀ e, 0 ≤ c e) (hp : ∀ x, 0 ≤ money x) {n : ℕ}
    (h : Run (rootsNeeded V g) z money c Finset.univ s l n) :
    Spans (network z c) s (rootsNeeded V g) l.length (sumL l c) ∧
    ∀ x : Forest (network z c) g,
      sumL l c + 2*loss money s ≤ 2*x.weight + 2*loss money x.vertices := by
  have r := correctness h ⟨hp,hc,by simp⟩
  refine ⟨realize hc r.built,fun x => ?_⟩
  obtain ⟨m,t,_,eq⟩ := represent x.valid
  rw [← eq]
  exact r.optimal _ _ _ t (root_limit x)

variable [Fintype E]

def Produced (p : Vec V) (a b B : ℝ) (k : ℕ) (x : Forest (network z c) g) :=
  ∃ l n, Run (rootsNeeded V g) z (fun v => b * p v ^ 2) (fee c a B k) Finset.univ
    x.vertices l n ∧ n + 2*rootsNeeded V g ≤ 2*Fintype.card V ∧
      x.edges = l.length ∧ x.weight = sumL l c

theorem produce (z : Ends E V) (hc : ∀ e, 0 ≤ c e) (p : Vec V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < B) (g k : ℕ) :
    ∃ x : Forest (network z c) g, Produced p a b B k x := by
  have pos (e) : 0 ≤ fee c a B k e := by
    have := hc e
    unfold fee Cuts.bill; positivity
  obtain ⟨s,l,n,run,sz,r⟩ := solve z (fun v => mul_nonneg hb (sq_nonneg (p v))) pos
    (show rootsNeeded V g ≤ Fintype.card V from min_le_right _ _)
  exact ⟨⟨_,_,_,_,realize hc r.built,min_le_left _ _⟩,l,n,run,sz,rfl,rfl⟩

def answer (z : Ends E V) (hc : ∀ e, 0 ≤ c e) (p : Vec V) (hp : 0 < B)
    (g k : ℕ) (a b : ℝ) : Forest (network z c) g :=
  if h : 0 ≤ a ∧ 0 ≤ b then (produce z hc p h.1 h.2 hp g k).choose
  else ⟨∅,0,0,0,.empty,Nat.zero_le _⟩

theorem answer_spec (z : Ends E V) (hc : ∀ e, 0 ≤ c e) (p : Vec V) (hp : 0 < B)
    (g k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Produced p a b B k (answer z hc p hp g k a b) := by
  rw [answer,dif_pos (And.intro ha hb)]
  exact (produce z hc p ha hb hp g k).choose_spec

theorem gw (z : Ends E V) (hc : ∀ e, 0 ≤ c e) (hp : 0 < B) (nz : p ≠ 0) :
    GW (problem (network z c) g k hp nz) (answer z hc p hp g k) := by
  intro a b ha hb x
  let f := answer z hc p hp g k a b
  obtain ⟨l,n,h,_,len,cost⟩ := answer_spec z hc p hp g k ha hb
  have pos (e) : 0 ≤ fee c a B k e := by
    have := hc e
    unfold fee Cuts.bill; positivity
  have r := correctness h ⟨fun v => mul_nonneg hb (sq_nonneg (p v)),pos,by simp⟩
  obtain ⟨m,t,em,wm⟩ := represent x.valid
  have q := r.optimal _ _ _ t (root_limit x)
  rw [fees,fees,← len,← cost,em,wm,penalty,penalty] at q
  change a * charge k B f + 2*b*(‖p‖^2-prize p f.vertices) ≤
    2*a*charge k B x + 2*b*(‖p‖^2-prize p x.vertices)
  unfold charge
  unfold Cuts.bill at q
  dsimp only [f]
  linarith only [q]

def task (z : Ends E V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ) (hp : 0 < B) (nz : p ≠ 0) :
    Task (network z c) g k B p :=
  let I := problem (network z c) g k hp nz
  ⟨I,fun _ => rfl,fun _ => rfl,rfl,answer z hc p hp g k,gw z hc hp nz,
    Nat.find (enough I),Nat.find_spec (enough I)⟩

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def recover (z : Ends E V) (hc : ∀ e, 0 ≤ c e) (g k : ℕ) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F) : F → ℕ → Finset V × Vec V :=
  let hh : 0 < B+5*B := by positivity
  let head := fun (p : Vec V) (nz : p ≠ 0) =>
    makeHead hh (symmetric z c) (task z hc (g+g) (k+5*k) hh nz)
  let tail := fun (p : Vec V) (nz : p ≠ 0) => task z hc g k hp nz
  Graph.run A (headFn head) (tailFn tail)

/-- Corrected Theorem 12 using actual growth and pruning runs. No PCSF
backend, primal-dual certificate, or projection hypothesis is needed. -/
theorem recovery (hc : ∀ e, 0 ≤ c e) (hk : 0 < k) (hp : 0 < B)
    (A : Vec V →ₗ[ℝ] F) (x : Vec V) (e : F)
    (model : WGM (network z c) g k B s) (hx : x ∈ coord s)
    (rip : UnionRIP A (WGM (network z c) g k B) (Targets (network z c) g k B)
      (Heads (network z c) g k B)) (he : 0 < ‖e‖) :
    let y := recover z hc g k hp A (A x+e) (iterations ‖x‖ ‖e‖)
    Targets (network z c) g k B y.1 ∧ y.1.card ≤ 5*(k+g) ∧ y.2 ∈ coord y.1 ∧
      ‖x-y.2‖ ≤ 441*‖e‖ := by
  have hh : 0 < B+5*B := by positivity
  exact decoder hk hp
    (fun _ nz => makeHead hh (symmetric z c) (task z hc (g+g) (k+5*k) hh nz))
    (fun _ nz => task z hc g k hp nz) A x e model hx rip he

end
end Papers.Graph.Growth
