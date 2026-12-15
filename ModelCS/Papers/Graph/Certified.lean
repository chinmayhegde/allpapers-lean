import Papers.Graph.Decoder
import Papers.Graph.Cuts
import Papers.Graph.Tour
import Papers.Graph.Runtime

namespace Papers.Graph
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Network ι}
  {g k : ℕ} {B : ℝ} {p : Vec ι}

theorem gap_exists (nz : p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ‖p‖^2 ∧ ∀ S, prize p S = 0 ∨ δ ≤ prize p S := by
  classical
  have eq : prize p Finset.univ = ‖p‖^2 := by
    have h : mask Finset.univ p = p := by ext; simp
    simp [prize,h]
  have pos : 0 < prize p Finset.univ := eq.symm ▸ pow_pos (norm_pos_iff.mpr nz) 2
  let pool := Finset.univ.filter (fun s => 0 < prize p s)
  have mem : Finset.univ ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩
  obtain ⟨s,hs,h⟩ := pool.exists_min_image (prize p) ⟨_,mem⟩
  refine ⟨_,(Finset.mem_filter.mp hs).2,(h _ mem).trans_eq eq,fun S => ?_⟩
  rcases (show 0 ≤ prize p S from sq_nonneg _).eq_or_lt with a|a
  · exact .inl a.symm
  exact .inr (h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩))

theorem remaining (p : Vec ι) (S : Finset ι) : ‖p‖^2-prize p S = prize p (Finset.univ \ S) := by
  have z : mask Finset.univ p = p := by ext; simp
  have h := Finset.sum_sdiff (f := fun i => p i ^ 2) (Finset.subset_univ S)
  simp only [prize,energy]
  rw [← energy Finset.univ p,z] at h
  linarith

def problem (G : Network ι) (g k : ℕ) (hp : 0 < B) (nz : p ≠ 0) : Instance (Forest G g) where
  cost := charge k B
  prize := fun f => Graph.prize p f.vertices
  total := ‖p‖^2
  gap := Classical.choose (gap_exists nz)
  positive := (Classical.choose_spec (gap_exists nz)).1
  range := (Classical.choose_spec (gap_exists nz)).2.1
  nonneg := by
    intro f
    have h := (forest_size f.valid).2
    unfold charge; positivity
  lower := fun _ => sq_nonneg _
  upper := by
    intro f
    rw [← sub_nonneg,remaining]
    exact sq_nonneg _
  discrete := fun f => (Classical.choose_spec (gap_exists nz)).2.2 f.vertices
  remainder := by
    intro f
    rw [remaining]
    exact (Classical.choose_spec (gap_exists nz)).2.2 _
  free := ⟨⟨∅,0,0,0,.empty,Nat.zero_le _⟩,by simp [charge]⟩

structure Backend (G : Network ι) (g : ℕ) where
  solve : Instance (Forest G g) → ℝ → ℝ → Forest G g
  certify : ∀ (k : ℕ) {B : ℝ} (hp : 0 < B) {p : Vec ι} (nz : p ≠ 0)
    (a b : ℝ), 0 ≤ a → 0 ≤ b →
    let I := problem G g k hp nz
    Cuts.Evidence G g k B a (fun v => b * p v ^ 2) (solve I a b)

theorem cut_oracle (backend : Backend G g) (hp : 0 < B) (nz : p ≠ 0) :
    GW (problem G g k hp nz) (backend.solve (problem G g k hp nz)) := by
  intro a b ha hb f
  have aux (S : Finset ι) :
      (∑ v ∈ Finset.univ \ S, b * p v ^ 2) = b * (‖p‖^2 - prize p S) := by
    rw [remaining,← Finset.mul_sum,prize,energy]
  have eq := Cuts.approximation (backend.certify k hp nz a b ha hb) f
  dsimp only at eq
  rw [aux,aux] at eq
  rw [← mul_assoc 2 b,← mul_assoc 2 b] at eq
  exact eq

omit [Fintype ι] in
theorem enough (I : Instance (Forest G g)) : ∃ n : ℕ, 676*I.total ≤ 2^n*I.gap := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (676*I.total/I.gap) (show (1:ℝ) < 2 by norm_num)
  exact ⟨n,(div_le_iff₀ I.positive).mp h.le⟩

def makeTask (backend : Backend G g) (k : ℕ) (hp : 0 < B) (nz : p ≠ 0) : Task G g k B p :=
  let I := problem G g k hp nz
  ⟨I,fun _ => rfl,fun _ => rfl,rfl,backend.solve I,
    cut_oracle backend hp nz,Nat.find (enough I),Nat.find_spec (enough I)⟩

theorem search_depth (backend : Backend G g) (hp : 0 < B) (nz : p ≠ 0) {q : ℕ}
    (bound : ‖p‖^2 ≤ (Fintype.card ι:ℝ)^q * (problem G g k hp nz).gap) :
    (makeTask backend k hp nz).rounds ≤ 10+q*Runtime.levels (Fintype.card ι) := by
  apply Nat.find_min'
  exact Runtime.rounds (problem G g k hp nz).positive bound

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The only graph-specific oracle input is certified PCSF at the two
component budgets. No step, projection quality, or bisection is assumed. -/
theorem certifiedRecovery (sym : Undirected G) (hk : 0 < k) (hp : 0 < B)
    (h : Backend G (g+g)) (t : Backend G g)
    (A : Vec ι →ₗ[ℝ] F)
    (rip : UnionRIP A (WGM G g k B) (Targets G g k B) (Heads G g k B)) :
    ∃ D : F → ℕ → Finset ι × Vec ι, ∀ x : Vec ι, ∀ e : F, ∀ s, WGM G g k B s →
    x ∈ coord s → 0 < ‖e‖ →
    let z := D (A x+e) (iterations ‖x‖ ‖e‖)
    Targets G g k B z.1 ∧ z.1.card ≤ 5*(k+g) ∧ z.2 ∈ coord z.1 ∧ ‖x-z.2‖ ≤ 441*‖e‖ := by
  have hh : 0 < B+5*B := by positivity
  let head := fun (p : Vec ι) (nz : p ≠ 0) =>
    makeHead hh sym (makeTask h (k+5*k) hh nz)
  let tail := fun (p : Vec ι) (nz : p ≠ 0) => makeTask t k hp nz
  exact ⟨run A (headFn head) (tailFn tail),
    fun x e _ hs hx he => decoder hk hp head tail A x e hs hx rip he⟩
end
end Papers.Graph
