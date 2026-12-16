import Papers.ApproxModels.Counting
import Papers.ApproxModels.Oracles
import Papers.Embedding

open Real Finset Papers.Graph Papers.Graph.Normal MeasureTheory
open scoped ENNReal
namespace Papers.ApproxModels.EMD
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {M N : Family V}
  {m n k l : ℕ}

def Size (L : Family V) (m k : ℕ) :=
  ∃ S : Finset (Finset V), S.card ≤ m ∧ (∀ U ∈ S, U.card ≤ k) ∧ ∀ U, L U → U ∈ S

omit [Fintype V] in
theorem size_join (p : Size M m k) (q : Size N n l) :
    Size (joins M N) (m*n) (k+l) := by
  obtain ⟨P,a,b,c⟩ := p
  obtain ⟨Q,d,e,f⟩ := q
  refine ⟨(P ×ˢ Q).image (fun x => x.1 ∪ x.2),card_image_le.trans ?_,?_,?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul a d
  · intro U hu
    obtain ⟨⟨A,B⟩,h,rfl⟩ := mem_image.mp hu
    obtain ⟨u,v⟩ := mem_product.mp h
    exact (card_union_le A B).trans (Nat.add_le_add (b A u) (e B v))
  · rintro _ ⟨A,B,i,j,rfl⟩
    exact mem_image.mpr ⟨(A,B),mem_product.mpr ⟨c _ i,f _ j⟩,rfl⟩

omit [Fintype V] in
theorem size_unions (p : Size M m k) (t : ℕ) : Size (unions M t) (m^t) (t*k) := by
  induction t with
  | zero => exact ⟨{∅},by simp,by simp,by simp [unions]⟩
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    exact size_join ih p

/-- Fact 6 specialized to normalized Gaussian matrices, with explicit failure probability. -/
theorem sample_ok (p : Size M m k) (hn : 0 < n) {ε a : ℝ} (he : 0 < ε)
    (ha : 0 < a) (hb : a ≤ 2)
    (size : 128 * log ((m:ℝ)*40000^k*2 / ε) / a^2 ≤ n) :
    iid V n {r | ¬isometry (matrix r) M a} ≤ ENNReal.ofReal ε := by
  obtain ⟨P,u,v,z⟩ := p
  refine le_trans ?_ (Papers.Embedding.threshold he ha size)
  have b := Papers.Embedding.family hn ha hb P coord (k := k)
    (fun i hi => (dimension i).trans (v i hi))
  refine le_trans ?_ (b.trans (mul_le_mul_right' (by exact_mod_cast u : (P.card:ℝ≥0∞) ≤ m) _))
  apply measure_mono
  exact fun r bad good => bad fun i hi => good i (z _ hi)

variable {s h w : ℕ}
def sizes (s h w : ℕ) (B : ℝ) := h.choose s * ((s*w+⌈B⌉₊).choose (s*w) * 2^(s*w))

theorem size_model (s h w : ℕ) (B : ℝ) :
    Size (model (h := h) (w := w) s B) (sizes s h w B) (s*(w+1)) := by
  classical
  refine ⟨supports s h w ⌈B⌉₊,count_bound ..,?_,?_⟩
  · intro U hu
    obtain ⟨Q,_,rfl⟩ := (mem_filter.mp hu).2
    exact card_image_le.trans (by simp [mul_comm])
  · rintro _ ⟨Q,b,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,Q,b.trans (Nat.le_ceil _),rfl⟩

def times := Papers.ApproxModels.count (1/2) (gamma 2 (1/100))
def boostedRatio := improved (1/2) (gamma 2 (1/100))
def rho := rate boostedRatio 2 (1/100)

theorem small : gamma 2 (1/100) < 1 := by
  rw [gamma,div_lt_iff₀ (by norm_num),← lt_sub_iff_add_lt,Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The ℓ₂ part of Theorem 1 with the joint model, boost and RIP conditions
made explicit. The first bound also works at zero noise and for any iteration
budget selected without knowledge of the signal or noise. -/
theorem all_steps {H T : Vec V → Finset V} {L : Family V} {x : Vec V}
    {A : Vec V →ₗ[ℝ] Vec (Fin n)} {c d δ : ℝ}
    (hx : allowed M x) (hh : selector (joins N M) L c H)
    (ht : truncator M N d T) (e : Vec (Fin n))
    (hd : 0 ≤ δ) (hc : 0 < c) (hu : c < 1) (ht' : 1 ≤ d) (hs : δ < 1/(1+d))
    (hg : gamma d δ < 1)
    (rip : isometry A (joins (joins M N) (unions L (Papers.ApproxModels.count c (gamma d δ)))) δ) :
    let t := Papers.ApproxModels.count c (gamma d δ)
    let a := improved c (gamma d δ)
    let r := rate a d δ
    let z := ihtRun A (A x+e) (fun b => boost H b t) T
    0 < r ∧ r < 1 ∧
    (∀ i, allowed N (z i) ∧ ‖x-z i‖ ≤ r^i*‖x‖ + beta a d δ/(1-r)*‖e‖) ∧
    (0 < ‖e‖ → ∀ i ≥ rounds ‖x‖ ‖e‖ r, ‖x-z i‖ ≤ (1+beta a d δ/(1-r))*‖e‖) := by
  intro t a r z
  have hd1 : δ < 1 := hs.trans_le (by rw [div_le_iff₀ (by linarith)]; linarith)
  have g : 0 ≤ gamma d δ := div_nonneg (by positivity) (by linarith)
  obtain ⟨low,up⟩ := strict_gain hc hu g hg
  obtain ⟨ha,hb,hp,hr⟩ := Papers.ApproxModels.threshold hd ht' hs low up
  have sel := boost_two hh hc hu.le t
  have nn : 0 ≤ d := by linarith
  have hpos : 0 ≤ a := g.trans low.le
  have hβ : 0 ≤ beta a d δ := by
    change 0 < capture a δ at ha
    have hl : 0 < loss a δ := (unit_loss ha.le hb).1
    unfold beta spill noise
    positivity
  have h1 : 0 < 1-r := sub_pos.mpr hr
  refine ⟨hp,hr,?_,fun he i hi => recovery rip hx sel ht e he hd hpos nn hb hp hr i hi⟩
  intro i
  refine ⟨Papers.ApproxModels.feasible ht _ _ _ _,?_⟩
  induction i with
  | zero =>
    simp only [z,ihtRun,sub_zero,pow_zero,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ i ih =>
    have step : ‖x-z (i+1)‖ ≤ r*‖x-z i‖ + beta a d δ*‖e‖ :=
      theorem11 rip hx sel ht e hd hpos nn ha hb i
    refine step.trans ((add_le_add_right (mul_le_mul_of_nonneg_left ih hp.le) _).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by field_simp; ring)

def coverCount (s h w : ℕ) (B : ℝ) :=
  sizes s h w B * sizes s h w (2*B) * sizes (s+s) h w (inflation s B)^times

def dimBound (s w : ℕ) := s*(w+1)+s*(w+1)+times*((s+s)*(w+1))

/-- Uniform CEMD recovery. The algorithm is fixed before drawing the matrix.
Counting products of support families avoids a capacity assumption involving
the number of boosts. -/
theorem theorem37 [NeZero h] (cap : s+s ≤ h) {B ε : ℝ} (hb : 0 ≤ B)
    (hn : 0 < n) (he : 0 < ε)
    (size : 128 * log ((coverCount s h w B:ℝ)*40000^(dimBound s w)*2 / ε) / (1/100)^2 ≤ n) :
    ∃ T : Vec (Grid h w) → Finset (Grid h w),
      (∀ X, ∃ O : ℝ → Paths s h w, Solver (weights X 2) O ∧
        T X = sites (tailApprox (weights X 2) O B 2 2 (smallest (weights X 2)))) ∧
      iid (Grid h w) n {r | ¬∀ x, allowed (model s B) x → ∀ e : Vec (Fin n),
        let A := matrix r
        let z := ihtRun A (A x+e) (fun b => boost (headMap s B) b times) T
        let C := beta boostedRatio 2 (1/100)/(1-rho)
        0 < rho ∧ rho < 1 ∧
        (∀ i, allowed (model s (2*B)) (z i) ∧ ‖x-z i‖ ≤ rho^i*‖x‖ + C*‖e‖) ∧
        (0 < ‖e‖ → ∀ i ≥ rounds ‖x‖ ‖e‖ rho, ‖x-z i‖ ≤ (1+C)*‖e‖)} ≤ ENNReal.ofReal ε := by
  let flat : Paths s h w := fun _ => Fin.castLEOrderEmb (by omega)
  obtain ⟨T,ht,alg⟩ := tail_exists (NeZero.pos h) flat hb
  refine ⟨T,alg,?_⟩
  have cover := size_join (size_join (size_model s h w B) (size_model s h w (2*B)))
    (size_unions (size_model (s+s) h w (inflation s B)) times)
  refine le_trans ?_ (sample_ok cover hn he (by norm_num : (0:ℝ) < 1/100) (by norm_num) size)
  apply measure_mono
  intro r bad good
  apply bad
  intro x hx e
  exact all_steps hx (head_ok cap hb) ht e (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) small good

end
end Papers.ApproxModels.EMD
