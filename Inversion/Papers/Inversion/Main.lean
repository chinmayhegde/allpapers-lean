import Papers.Core

open scoped InnerProductSpace
namespace Papers.Inversion
/-- A literal is a variable index paired with the truth value satisfying it. -/
abbrev Lit (n : ℕ) := Fin n × Bool
variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def weight (z : Fin n → Bool) (l : Lit n) : ℝ := -sign l.2 * sign (z l.1)

def unitOut (z : Fin n → Bool) (c : List (Lit n)) : ℝ :=
  max 0 ((c.map (weight z)).sum - ((c.length : ℝ)-1))

def network (cs : List (List (Lit n))) (z : Fin n → Bool) : ℝ :=
  (cs.map (unitOut z)).sum

theorem score (z : Fin n → Bool) (c : List (Lit n)) :
    (c.map (weight z)).sum = (c.length : ℝ) -
      2 * (c.filter (fun l => z l.1 == l.2)).length := by
  induction c with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,ih,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    unfold weight
    cases z l.1 <;> cases l.2 <;> simp [sign] <;> ring

def Sat (z : Fin n → Bool) (c : List (Lit n)) := ∃ l ∈ c, z l.1 = l.2

theorem output (z : Fin n → Bool) (c : List (Lit n)) : unitOut z c = 0 ↔ Sat z c := by
  let hits := c.filter (fun l => z l.1 == l.2)
  have h : Sat z c ↔ 0 < hits.length := by
    simp [Sat,hits,List.length_pos_iff_exists_mem,List.mem_filter]
  rw [h,unitOut,score,max_eq_left_iff]
  change (c.length : ℝ) - 2 * (hits.length : ℝ) - ((c.length : ℝ)-1) ≤ 0 ↔ _
  constructor
  · intro h0
    by_contra! h1
    rw [Nat.eq_zero_of_le_zero h1,Nat.cast_zero] at h0
    linarith
  · intro h0
    have h1 : (1:ℝ) ≤ hits.length := by exact_mod_cast h0
    linarith

theorem network_nonneg (z : Fin n → Bool) (cs : List (List (Lit n))) : 0 ≤ network cs z := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    change 0 ≤ unitOut z c + network cs z
    exact add_nonneg (le_max_left _ _) ih

theorem reduction (z : Fin n → Bool) (cs : List (List (Lit n))) :
    network cs z = 0 ↔ ∀ c ∈ cs, Sat z c := by
  induction cs with
  | nil => simp [network]
  | cons c cs ih =>
    change unitOut z c + network cs z = 0 ↔ _
    rw [add_eq_zero_iff_of_nonneg (show 0 ≤ unitOut z c from le_max_left _ _)
      (network_nonneg z cs),output,ih]
    simp

theorem invertible (cs : List (List (Lit n))) :
    (∃ z, network cs z = 0) ↔ ∃ z, ∀ c ∈ cs, Sat z c :=
  exists_congr (fun z => reduction z cs)

def clip (x : ℝ) : ℝ := min (max x (-1)) 1

def realNet (cs : List (List (Lit n))) (z : Fin n → ℝ) : ℝ :=
  (cs.map fun c => max 0 ((c.map (fun l => -sign l.2 * clip (z l.1))).sum
    - ((c.length:ℝ)-1))).sum

theorem saturation (z : Fin n → ℝ) :
    (∑ i, |clip (z i)|) = n ↔ ∃ b : Fin n → Bool, ∀ i, clip (z i) = sign (b i) := by
  constructor
  · intro h
    have cap (i : Fin n) : |clip (z i)| ≤ 1 := by
      rw [abs_le]; unfold clip
      exact ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
    have h0 : ∑ i, (1-|clip (z i)|) = 0 := by rw [Finset.sum_sub_distrib,h]; simp
    have tight := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (cap i))).mp h0
    refine ⟨fun i => decide (0 ≤ clip (z i)),fun i => ?_⟩
    have hi := tight i (Finset.mem_univ i)
    by_cases p : 0 ≤ clip (z i)
    · rw [abs_of_nonneg p] at hi
      simp [sign,p]; linarith
    rw [abs_of_neg (lt_of_not_ge p)] at hi
    simp [sign,p]; linarith
  rintro ⟨b,h⟩
  have one (i : Fin n) : |clip (z i)| = 1 := by rw [h]; cases b i <;> simp [sign]
  simp [one]

theorem real_agrees (cs : List (List (Lit n))) (z : Fin n → ℝ) (b : Fin n → Bool)
    (agree : ∀ i, clip (z i) = sign (b i)) : realNet cs z = network cs b := by
  simp only [realNet,network,unitOut,weight,agree]
  rfl

theorem real_reduction (cs : List (List (Lit n))) :
    (∃ z : Fin n → ℝ, realNet cs z = 0 ∧ (∑ i, |clip (z i)|) = n) ↔
    ∃ b : Fin n → Bool, ∀ c ∈ cs, Sat b c := by
  constructor
  · rintro ⟨z,h,m⟩
    obtain ⟨b,agree⟩ := (saturation z).mp m
    rw [real_agrees _ _ _ agree,reduction] at h
    exact ⟨b,h⟩
  rintro ⟨b,h⟩
  let z := fun i => sign (b i)
  have agree : ∀ i, clip (z i) = sign (b i) := by
    intro i; unfold z; cases b i <;> norm_num [clip,sign]
  exact ⟨z,by rw [real_agrees _ _ _ agree,reduction]; exact h,
    (saturation z).mpr ⟨b,agree⟩⟩

theorem rounding_gap {v : ℝ} (tight : 1/4 < |v-1/2|) :
    max 0 (1 - 4*max 0 (1/2-v)) = 0 ∨ max 0 (1 - 4*max 0 (1/2-v)) = 1 := by
  rcases lt_or_ge v (1/2) with a|a
  · rw [abs_of_neg (by linarith)] at tight
    left; rw [max_eq_right (by linarith : 0 ≤ 1/2-v),max_eq_left (by linarith)]
  right; rw [max_eq_left (by linarith : 1/2-v ≤ 0)]; norm_num
end Papers.Inversion

namespace Papers.Inversion
open Finset
noncomputable section
variable {n p : ℕ} {I : Type} [Fintype I]

def splitLoss (p : ℕ) (r : I → ℝ) :=
  ∑ i, ((max 0 (r i))^p + (max 0 (-r i))^p)

theorem split_identity (hp : 0 < p) (r : I → ℝ) :
    splitLoss p r = ∑ i, |r i|^p := by
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (r i) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),zero_pow hp.ne',add_zero,abs_of_nonneg h]
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_pow hp.ne',zero_add,abs_of_nonpos h]

/-- Sign splitting is exact without a restriction on parity. The comparison
uses the same endpoint convention on both sides of the reduction. -/
theorem cvp (hp : 0 < p) (B : I → Fin n → ℝ) (t : I → ℝ) (D : ℝ) :
    (∃ z : Fin n → Bool, splitLoss p (fun i => (∑ j, if z j then B i j else 0)-t i) ≤ D) ↔
    ∃ z : Fin n → Bool, (∑ i, |(∑ j, if z j then B i j else 0)-t i|^p) ≤ D := by
  simp_rw [split_identity hp]

/-- For a strict oracle the cutoff can be moved in a finite decision
problem. This existence lemma does not supply a bit complexity estimate. -/
theorem strict_cutoff {A : Type} [Fintype A] (loss : A → ℝ) (r : ℝ) :
    ∃ R > r, ∀ z, loss z < R ↔ loss z ≤ r := by
  let S := univ.filter (fun z => r < loss z)
  by_cases h : S.Nonempty
  · obtain ⟨z,hz,low⟩ := exists_min_image S loss h
    have l := (mem_filter.mp hz).2
    refine ⟨loss z,l,fun v => ⟨fun e => ?_,fun e => e.trans_lt l⟩⟩
    exact le_of_not_gt fun g => e.not_le (low v (mem_filter.mpr ⟨mem_univ _,g⟩))
  refine ⟨r+1,by linarith,fun z => ?_⟩
  have a : loss z ≤ r := le_of_not_gt fun g => h ⟨z,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  exact iff_of_true (by linarith) a

def pairVal (x y : Bool) (a : ℝ) : ℝ :=
  2*a*((if x then 1 else 0)+(if y then 1 else 0))-a

/-- Each pair row has baseline aᵖ. Selecting both endpoints gives the
extra charge (3ᵖ−1)aᵖ for either an edge or a penalized nonedge. -/
theorem clique_rows (hp : 0 < p) (u v : I → Fin n) (z : Fin n → Bool)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    splitLoss p (fun i => pairVal (z (u i)) (z (v i)) (a i)) =
      (∑ i, (a i)^p) + ((3:ℝ)^p-1) * ∑ i, if z (u i) && z (v i) then (a i)^p else 0 := by
  rw [split_identity hp,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := ha i
  cases z (u i) <;> cases z (v i) <;> simp [pairVal,abs_of_nonneg h] <;>
    ring_nf <;> simp [abs_of_nonneg h,abs_mul,mul_pow]

theorem clique_cutoff {base penalty threshold extra w : ℝ}
    (h : 0 < penalty) (hn : 0 ≤ w) (b : 0 ≤ extra)
    (gap : extra = 0 ∨ penalty*threshold < extra) :
    base+penalty*w+extra ≤ base+penalty*threshold ↔ extra = 0 ∧ w ≤ threshold := by
  constructor
  · intro l
    rcases gap with e|e
    · exact ⟨e,le_of_mul_le_mul_left (by linarith) h⟩
    linarith [mul_nonneg h.le hn]
  rintro ⟨rfl,u⟩
  linarith only [mul_le_mul_of_nonneg_left u h.le]

def gate (v : ℝ) := max 0 (1 - 4*max 0 (1/2-v))
def barrier (v : ℝ) := max 0 (1-2*|v-1/2|)

/-- Transfer any binary loss to real inputs. A small total barrier
forces exact binary gate outputs, without rounding a near solution. -/
theorem real_gap (loss : (Fin n → ℝ) → ℝ) (nonneg : ∀ x, 0 ≤ loss x)
    {B D : ℝ} (hb : 0 < B) (gap : D < B/2) :
    (∃ x : Fin n → ℝ, loss (gate ∘ x) + B*(∑ i, barrier (x i)) ≤ D) ↔
    (∃ z : Fin n → Bool, loss (fun i => if z i then 1 else 0) ≤ D) := by
  constructor
  · rintro ⟨x,h⟩
    have hn (i) : 0 ≤ barrier (x i) := le_max_left _ _
    have tight (i) : 1/4 < |x i-1/2| := by
      have a := single_le_sum (fun j _ => hn j) (mem_univ i)
      have c : barrier (x i) < 1/2 :=
        lt_of_mul_lt_mul_left (by linarith only [h,gap,nonneg (gate ∘ x),
          mul_le_mul_of_nonneg_left a hb.le]) hb.le
      linarith only [c,show 1-2*|x i-1/2| ≤ barrier (x i) from le_max_right _ _]
    let z := fun i => decide (gate (x i) = 1)
    have eq : (fun i => if z i then (1:ℝ) else 0) = gate ∘ x := by
      funext i
      rcases (show gate (x i) = 0 ∨ gate (x i) = 1 from rounding_gap (tight i)) with e|e <;>
        simp [z,e]
    exact ⟨z,by rw [eq]; linarith only [h,mul_nonneg hb.le (sum_nonneg (s := univ) (fun j _ => hn j))]⟩
  rintro ⟨z,h⟩
  let x := fun i => if z i then (1:ℝ) else 0
  have eq : gate ∘ x = x := by funext i; cases a : z i <;> norm_num [x,a,gate]
  have low (i) : barrier (x i) = 0 := by cases a : z i <;> norm_num [barrier,x,a,abs_div,abs_of_pos]
  exact ⟨x,by simpa [eq,low] using (show loss x ≤ D from h)⟩
end
end Papers.Inversion
