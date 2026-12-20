import Lax998107Proofs.DiameterBatch066
import Lax998107Proofs.PolyFramework

namespace Lax998107Proofs

-- PolyTupleWeights.lean
section

-- PolyManyRestore
section

/-! # Removing exceptional rows of a tuple operator

An exceptional input or output prefix costs the square root of its
density and one copy of the operator norm at the shorter length.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] {i s : ℕ} {p₀ δ ε : ℝ}

lemma norm1_aux {X : Type} [Fintype X] (x : X → ℝ)
    (h : (∑ a, x a ^ 2) ≤ 1) (a : Finset X) (hz : ∀ u ∉ a, x u = 0) :
    (∑ u, x u) ^ 2 ≤ (a.card : ℝ) := by
  rw [← sum_subset (subset_univ a) (fun u _ hu => hz u hu)]
  have ht := (sum_mul_sq_le_sq_mul_sq a x (fun _ => (1:ℝ))).trans
    (mul_le_mul_of_nonneg_right (le_trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ a) (fun _ _ _ => sq_nonneg _)) h)
      (sum_nonneg (fun _ _ => sq_nonneg _)))
  simpa using ht

lemma norm1_density {X : Type} [Fintype X] (x : X → ℝ)
    (h : (∑ a, x a ^ 2) ≤ 1) (a : Finset X) (hz : ∀ u ∉ a, x u = 0)
    (he : 0 ≤ ε) (ha : (a.card:ℝ) ≤ ε^2 * Fintype.card X) :
    (∑ u, x u) ≤ ε * √(Fintype.card X:ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact (norm1_aux x h a hz).trans ha

def lens (v : Tuple V i → (Fin s → V) → ℝ) (P : Tuple V i) : ℝ :=
  √(∑ z, v P z ^ 2)

lemma lens_nonneg (v : Tuple V i → (Fin s → V) → ℝ) (P : Tuple V i) :
    0 ≤ lens v P := sqrt_nonneg _

lemma lens_sq (v : Tuple V i → (Fin s → V) → ℝ) (P : Tuple V i) :
    lens v P ^ 2 = ∑ z, v P z ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma lens_shift (v u : Tuple V i → (Fin s → V) → ℝ) (g : Perm V)
    (P Q : Tuple V i) :
    |∑ z, v P z * u Q (postperm (Fin s) g z)| ≤ lens v P * lens u Q := by
  apply le_of_sq_le_sq _ (mul_nonneg (lens_nonneg _ _) (lens_nonneg _ _))
  rw [sq_abs,mul_pow,lens_sq,lens_sq]
  have h := sum_mul_sq_le_sq_mul_sq univ (v P) (fun z => u Q (postperm (Fin s) g z))
  rw [← Equiv.sum_comp (postperm (Fin s) g) (fun z => u Q z ^ 2)]
  exact h

def vanish (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ) : Prop :=
  ∀ P ∈ A, ∀ z, v P z = 0

section
variable [DecidableEq V]

def keep (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ) :=
  fun P z => if P ∈ A then 0 else v P z

lemma keep_sub (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ) :
    keep A v + keep (univ \ A) v = v := by
  funext P z
  by_cases h : P ∈ A <;> simp [keep,h]

lemma keep_energy (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) :
    (∑ P, ∑ z, keep A v P z ^ 2) ≤ 1 := by
  refine le_trans ?_ hv
  refine sum_le_sum fun P _ => sum_le_sum fun z _ => ?_
  unfold keep
  split
  · simpa using sq_nonneg (v P z)
  · exact le_rfl

lemma keep_harmonic (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : ∀ P, harmonic prefixRow P (v P)) (P : Tuple V i) :
    harmonic prefixRow P (keep A v P) := by
  by_cases h : P ∈ A
  · change harmonic prefixRow P (fun z => if P ∈ A then 0 else v P z)
    simp only [if_pos h]
    exact harmonic_zero _ _
  change harmonic prefixRow P (fun z => if P ∈ A then 0 else v P z)
  simpa only [if_neg h] using hv P

lemma keep_l1 (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) (he : 0 ≤ ε)
    (ha : (A.card:ℝ) ≤ ε^2 * Fintype.card (Tuple V i)) :
    (∑ P, lens (keep (univ \ A) v) P) ≤ ε * √(Fintype.card (Tuple V i):ℝ) := by
  refine norm1_density _ ?_ A ?_ he ha
  · simp only [lens_sq]
    exact keep_energy _ _ hv
  · intro P hp
    simp [lens,keep,hp]

end

lemma full_l1 (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) :
    (∑ P, lens v P) ≤ 1 * √(Fintype.card (Tuple V i):ℝ) :=
  norm1_density _ (by simpa only [lens_sq] using hv) univ (by simp) zero_le_one (by simp)

variable [DecidableEq V] {p : Prob V}

lemma uniform_form (x y : Tuple V i → ℝ) :
    (Prob.unif V).E (fun g => ∑ P, x P * y (onTuple i g P)) =
      (∑ P, x P) * (∑ Q, y Q) / Fintype.card (Tuple V i) := by
  rw [Prob.E]
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  have hh (P : Tuple V i) : (Prob.unif V).E (fun g => x P * y (onTuple i g P)) =
      x P * ((Fintype.card (Tuple V i):ℝ)⁻¹ * ∑ Q, y Q) := by
    rw [Prob.E_mul,Prob.E_unif,← mul_sum]
  change (∑ P, (Prob.unif V).E (fun g => x P * y (onTuple i g P))) = _
  simp_rw [hh]
  rw [← sum_mul, div_eq_mul_inv]
  ring

lemma limited (hp : PrefixBound i p δ) (hi : i ≤ Fintype.card V)
    (v u : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1)
    {a b : ℝ}
    (ha : (∑ P, lens v P) ≤ a * √(Fintype.card (Tuple V i):ℝ))
    (hb : (∑ P, lens u P) ≤ b * √(Fintype.card (Tuple V i):ℝ)) :
    |form i s p v u| ≤ δ + a*b := by
  have h := hp (lens v) (lens u) (by simpa only [lens_sq] using hv)
    (by simpa only [lens_sq] using hu)
  rw [uniform_form] at h
  have hn : 0 < (Fintype.card (Tuple V i):ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
      (Function.Embedding.nonempty_of_card_le (by simpa using hi)))
  have h₁ : 0 ≤ ∑ P, lens v P := sum_nonneg (fun _ _ => lens_nonneg _ _)
  have h₂ : 0 ≤ ∑ P, lens u P := sum_nonneg (fun _ _ => lens_nonneg _ _)
  have hvu : (∑ P, lens v P) * (∑ P, lens u P) / Fintype.card (Tuple V i) ≤ a*b := by
    apply (div_le_iff₀ hn).mpr
    refine (mul_le_mul ha hb h₂ (h₁.trans ha)).trans_eq ?_
    rw [mul_mul_mul_comm,← _root_.sq,sq_sqrt hn.le]
  refine le_trans (b := p.E (fun g => ∑ P, lens v P * lens u (onTuple i g P))) ?_
    (by linarith only [(abs_le.mp h).2,hvu])
  unfold form Prob.E
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
  rw [abs_mul,abs_of_nonneg (p.nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun P _ => lens_shift _ _ _ _ _)) (p.nonneg _)

theorem restore (hp : PrefixBound i p δ) (hi : i ≤ Fintype.card V)
    (he : 0 ≤ ε) (A B : Finset (Tuple V i))
    (ha : (A.card:ℝ) ≤ ε^2 * Fintype.card (Tuple V i))
    (hb : (B.card:ℝ) ≤ ε^2 * Fintype.card (Tuple V i))
    (h : ∀ v u : Tuple V i → (Fin s → V) → ℝ,
      (∀ P, harmonic prefixRow P (v P)) →
      (∑ P, ∑ z, v P z ^ 2) ≤ 1 → (∑ P, ∑ z, u P z ^ 2) ≤ 1 →
      vanish A v → vanish B u → |form i s p v u| ≤ p₀) :
    RowBound i s p (2*δ+2*ε+p₀) := by
  intro v u hrow hv hu
  have h₁ := limited hp hi _ u (keep_energy (univ \ A) _ hv) hu
    (keep_l1 A _ hv he ha) (full_l1 _ hu)
  have h₂ := limited hp hi _ _ (keep_energy A _ hv) (keep_energy (univ \ B) _ hu)
    (full_l1 _ (keep_energy A _ hv)) (keep_l1 B _ hu he hb)
  have h₃ := h _ _ (keep_harmonic A _ hrow) (keep_energy A _ hv) (keep_energy B _ hu)
    (by intro P hP z; simp [keep,hP]) (by intro P hP z; simp [keep,hP])
  rw [← keep_sub A v,form_sum,← keep_sub B u,form_sum_right,keep_sub B u]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

end
end PolyDiam.ManyStep


end

-- PolyManyMean
section

/-! # Expectation over the finite records of the experiment -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

structure Mean (X : Type) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Mean
variable {X Y : Type} [Fintype X] [Fintype Y]
variable (p : Mean X) (q : Mean Y)

def E (f : X → ℝ) : ℝ := ∑ x, p.w x * f x

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : p.E f ≤ p.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nn x)

theorem mono_on {f g : X → ℝ} (h : ∀ x, p.w x ≠ 0 → f x ≤ g x) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro x _
  by_cases hh : p.w x = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (h x hh) (p.nn x)

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : p.E f = p.E g :=
  congrArg p.E (funext h)

theorem const (a : ℝ) : p.E (fun _ => a) = a := by
  rw [E,← sum_mul,p.total,one_mul]

theorem left (a : ℝ) (f : X → ℝ) : p.E (fun x => a * f x) = a * p.E f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem right (a : ℝ) (f : X → ℝ) : p.E (fun x => f x * a) = p.E f * a := by
  simp only [E,sum_mul,mul_assoc]

theorem add (f g : X → ℝ) : p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem sub (f g : X → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem swap (f : X → Y → ℝ) :
    p.E (fun x => q.E (fun y => f x y)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem through (f : X → Y → ℝ) :
    p.E (fun x => ∑ y, f x y) = ∑ y, p.E (fun x => f x y) := by
  simp only [E,mul_sum]
  rw [sum_comm]

theorem abs_le (f : X → ℝ) : |p.E f| ≤ p.E (fun x => |f x|) :=
  (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by
    rw [abs_mul,abs_of_nonneg (p.nn x)])

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  (p.const 0).symm.le.trans (p.mono h)

theorem bounded {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : p.E f ≤ a :=
  (p.mono h).trans_eq (p.const a)

theorem squares (f : X → ℝ) : p.E f ^ 2 ≤ p.E (fun x => f x ^ 2) := by
  have h : p.E (fun x => 2*p.E f*f x - (p.E f)^2) ≤ p.E (fun x => f x ^ 2) :=
    p.mono fun x => by nlinarith only [sq_nonneg (p.E f - f x)]
  rw [sub,left,const] at h
  linarith only [h]

theorem prod (f g : X → ℝ) :
    p.E f * p.E g = p.E (fun x => p.E fun y => f x * g y) := by
  simp only [left,right]

def law {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V) : Mean (Perm V) :=
  ⟨σ.w, σ.nonneg, σ.total⟩

theorem expectation {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V)
    (f : Perm V → ℝ) : (law σ).E f = σ.E f := rfl

def uniform [Nonempty X] : Mean X where
  w _ := (Fintype.card X:ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hn : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']

theorem all [Nonempty X] (f : X → ℝ) :
    uniform.E f = (∑ x, f x) / Fintype.card X := by
  rw [E,div_eq_inv_mul,mul_sum]
  rfl

def pair (t : X → Mean Y) : Mean (X × Y) where
  w xy := p.w xy.1 * (t xy.1).w xy.2
  nn xy := mul_nonneg (p.nn _) ((t _).nn _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,total,mul_one]

theorem pair_E (t : X → Mean Y) (f : X × Y → ℝ) :
    (p.pair t).E f = p.E fun x => (t x).E fun y => f (x,y) := by
  simp only [E,pair,Fintype.sum_prod_type,mul_sum,mul_assoc]

def map (f : X → Y) [DecidableEq Y] : Mean Y where
  w y := ∑ x, if f x = y then p.w x else 0
  nn _ := sum_nonneg fun x _ => by split; exact p.nn _; exact le_rfl
  total := by rw [sum_comm]; simp [p.total]

theorem map_E [DecidableEq Y] (f : X → Y) (g : Y → ℝ) :
    (p.map f).E g = p.E (fun x => g (f x)) := by
  simp only [E,map,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

end Mean

end
end PolyDiam.ManyStep


end

-- PolyManyWeight
section

/-! # The weighted representation and its two quadratic forms

The first record consists of h and z. Each possible second record x
within that fibre gives a word d and a set on which d agrees with
the representative. All expectations below are taken before weighting.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V R X : Type} [Fintype V] [Fintype R] [Fintype X] {i s : ℕ}

structure Record (V R X : Type) [Fintype R] [Fintype X] (i : ℕ) where
  outer : Mean R
  inner : R → Mean X
  word : R → X → Perm V
  rep : R → Perm V
  weight : R → X → Tuple V i → ℝ
  pool : R → Tuple V i → Prop
  scale : R → ℝ
  pos : ∀ r, 0 < scale r
  same : ∀ r x P, weight r x P ≠ 0 → pool r P ∧ onTuple i (word r x) P = onTuple i (rep r) P

abbrev Row (V : Type) (s : ℕ) := (Fin s → V) → ℝ
abbrev Rows (V : Type) (i s : ℕ) := Tuple V i → Row V s

def energy (v : Row V s) : ℝ := ∑ z, v z ^ 2

def corr (v u : Row V s) (d : Perm V) : ℝ :=
  ∑ z, v z * u (postperm (Fin s) d z)

lemma corr_shift (v u : Row V s) (γ d : Perm V) :
    corr v u (γ*d) =
      ∑ z, v (postperm (Fin s) d⁻¹ z) * u (postperm (Fin s) γ z) := by
  apply Fintype.sum_equiv (postperm (Fin s) d)
  intro z
  have h : postperm (Fin s) d⁻¹ (postperm (Fin s) d z) = z :=
    (postperm (Fin s) d).symm_apply_apply z
  rw [h]
  rfl

lemma corr_zero (u : Row V s) (d : Perm V) :
    corr (fun _ => 0) u d = 0 := by simp [corr]

omit [Fintype V] in
lemma mov (a b : Perm V) (P : Tuple V i) :
    onTuple i (a*b) P = onTuple i a (onTuple i b P) := rfl

namespace Record
open scoped Classical
variable (A : Record V R X i)

def bill (r : R) (S : Tuple V i) : ℝ :=
  if A.pool r S then (A.scale r)⁻¹ else 0

omit [Fintype V] in
lemma bill_nn (r : R) (S : Tuple V i) : 0 ≤ A.bill r S := by
  unfold bill
  split
  · exact inv_nonneg.mpr (A.pos _).le
  exact le_rfl

def row (r : R) (g : Perm V) (P : Tuple V i) (v : Row V s) : Row V s :=
  fun z => (A.inner r).E fun x => A.weight r x (onTuple i g P) *
    v (postperm (Fin s) (A.word r x * g)⁻¹ z)

def term (r : R) (g γ : Perm V) (P : Tuple V i) (v : Row V s) (u : Rows V i s) : ℝ :=
  (A.inner r).E fun x => A.weight r x (onTuple i g P) *
    corr v (u (onTuple i (γ*(A.word r x * g)) P)) (γ*(A.word r x * g))

lemma term_eq (r : R) (g γ : Perm V) (P : Tuple V i) (v : Row V s) (u : Rows V i s) :
    A.term r g γ P v u =
      corr (A.row r g P v) (u (onTuple i (γ*A.rep r*g) P)) γ := by
  simp only [term,corr_shift v _ γ,mov]
  simp only [corr,row,← Mean.right,← Mean.through]
  apply Mean.congr
  intro x
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases he : A.weight r x (onTuple i g P) = 0
  · simp [he]
  rw [(A.same r x _ he).2,mul_assoc]

lemma term_bound (r : R) (g γ : Perm V) (P : Tuple V i)
    (v : Row V s) (u : Rows V i s) (t : ℝ) (ht : 0 ≤ t) :
    t * |A.term r g γ P v u| ≤
      t^2 * (A.bill r (onTuple i g P) * energy (u (onTuple i (γ*A.rep r*g) P))) +
      A.scale r * energy (A.row r g P v) := by
  rw [term_eq]
  let a := A.row r g P v
  let b := u (onTuple i (γ*A.rep r*g) P)
  have hd := A.pos r
  by_cases h : A.pool r (onTuple i g P)
  · rw [bill,if_pos h]
    have hb : energy b = ∑ z, b (postperm (Fin s) γ z)^2 :=
      (Equiv.sum_comp (postperm (Fin s) γ) (fun z => b z^2)).symm
    change t * |∑ z, a z * b (postperm (Fin s) γ z)| ≤
      t^2*((A.scale r)⁻¹ * energy b) + A.scale r * (∑ z, a z ^ 2)
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
    rw [hb,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    let c := b (postperm (Fin s) γ z)
    change t * |a z * c| ≤ t^2 * ((A.scale r)⁻¹ * c^2) + A.scale r * a z^2
    apply (mul_le_mul_iff_right₀ hd).mp
    have he := sq_nonneg (A.scale r * |a z| - t*|c|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at he
    rw [abs_mul]
    have h₁ : A.scale r * (t^2 * ((A.scale r)⁻¹ * c^2)) = t^2*c^2 := by
      field_simp
    rw [mul_add,h₁]
    nlinarith only [he,sq_nonneg (t*c),sq_nonneg (A.scale r*a z)]
  · have hv : A.row r g P v = fun _ => 0 := by
      funext z
      have he (x : X) : A.weight r x (onTuple i g P) = 0 :=
        by_contra fun h₀ => h (A.same r x _ h₀).1
      simp only [row,he,zero_mul,Mean.const]
    simp [hv,corr_zero,bill,h,energy]

variable [DecidableEq V]

/-- The weighting exactly multiplies every test of d by l(S). -/
def Represents (d : Prob V) (l : Tuple V i → ℝ) : Prop :=
  ∀ (S : Tuple V i) (f : Perm V → ℝ),
    A.outer.E (fun r => (A.inner r).E fun x => A.weight r x S * f (A.word r x)) =
      l S * (Mean.law d).E f

def rightCost (P : Tuple V i) (v : Row V s) (σ : Prob V) : ℝ :=
  (Mean.law σ).E fun g => A.outer.E fun r =>
    A.scale r * energy (A.row r g P v)

def leftCost (Q : Tuple V i) (σ : Prob V) : ℝ :=
  (Mean.law σ).E fun γ => A.outer.E fun r =>
    A.bill r (onTuple i (A.rep r)⁻¹ (onTuple i γ⁻¹ Q))

end Record
end
end PolyDiam.ManyStep


end

-- PolyManyInsert
section

/-! # Inserting the mean weight on the input prefix -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}

def triple (σ d : Prob V) := (σ.thenP d).thenP σ

def tilted (σ d : Prob V) (v u : Rows V i s) (l : Tuple V i → ℝ) : ℝ :=
  (Mean.law σ).E fun g => (Mean.law σ).E fun γ => (Mean.law d).E fun a =>
    ∑ P, l (onTuple i g P) *
      corr (v P) (u (onTuple i (γ * (a*g)) P)) (γ * (a*g))

lemma initial_tilt (σ d : Prob V) (v u : Rows V i s) :
    form i s (triple σ d) v u = tilted σ d v u (fun _ => 1) := by
  rw [form,triple,Prob.E_thenP,Prob.E_thenP]
  unfold tilted
  simp only [one_mul]
  apply congrArg σ.E
  funext g
  exact Mean.swap (Mean.law d) (Mean.law σ) _
  
def residual (l : Tuple V i → ℝ) (v : Rows V i s) (g : Perm V) :=
  ∑ P, (l (onTuple i g P)-1)^2 * energy (v P)

omit [DecidableEq V] in
lemma residual_bound (v u : Rows V i s) (g w : Perm V) (l : Tuple V i → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1) :
    t * |∑ P, (l (onTuple i g P)-1) * corr (v P) (u (onTuple i w P)) w| ≤
      residual l v g + t^2 := by
  have hh := mul_le_mul_of_nonneg_left ((move_squares u w).trans_le hu) (sq_nonneg t)
  rw [mul_one] at hh
  refine le_trans ?_ (add_le_add le_rfl hh)
  unfold residual corr energy
  simp only [mul_sum,← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro P _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  let a := (l (onTuple i g P)-1) * v P z
  let b := u (onTuple i w P) (postperm (Fin s) w z)
  rw [← mul_assoc,← mul_pow,← mul_pow]
  change t * |a*b| ≤ a^2 + (t*b)^2
  rw [abs_mul]
  have h₁ := sq_nonneg (|a|-t*|b|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₁
  linarith only [h₁,
    mul_nonneg ht (mul_nonneg (abs_nonneg a) (abs_nonneg b))]

lemma tilted_residual (σ d : Prob V) (v u : Rows V i s) (l : Tuple V i → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1) :
    t * |tilted σ d v u l - form i s (triple σ d) v u| ≤
      (Mean.law σ).E (residual l v) + t^2 := by
  rw [initial_tilt]
  simp only [tilted,← Mean.sub,← sum_sub_distrib,← sub_mul]
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left,← Mean.const (Mean.law σ) (t^2),← Mean.add]
  refine Mean.mono _ fun g => ?_
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left]
  refine Mean.bounded _ fun γ => ?_
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left]
  exact Mean.bounded _ fun a => residual_bound _ _ _ _ _ _ ht hu

lemma inserted (σ d : Prob V) (v u : Rows V i s) (l : Tuple V i → ℝ)
    {t : ℝ} (ht : 0 < t) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1)
    (he : (Mean.law σ).E (residual l v) ≤ t^2) :
    |form i s (triple σ d) v u| ≤ |tilted σ d v u l| + 2*t := by
  have h₁ := tilted_residual σ d v u l ht.le hu
  have h₂ : |tilted σ d v u l - form i s (triple σ d) v u| ≤ 2*t := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [h₁,he]
  linarith only [h₂,abs_sub_abs_le_abs_sub (form i s (triple σ d) v u) (tilted σ d v u l),
    le_abs_self (|form i s (triple σ d) v u|-|tilted σ d v u l|),
    abs_sub_comm (form i s (triple σ d) v u) (tilted σ d v u l)]

lemma residual_test (σ : Prob V) (v : Rows V i s) (l : Tuple V i → ℝ)
    {t : ℝ} (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1)
    (h : ∀ P, (∀ z, v P z = 0) ∨
      (Mean.law σ).E (fun g => (l (onTuple i g P)-1)^2) ≤ t^2) :
    (Mean.law σ).E (residual l v) ≤ t^2 := by
  unfold residual
  rw [Mean.through]
  refine le_trans (b := t^2 * ∑ P, energy (v P)) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro P _
    rw [Mean.right]
    rcases h P with hz | hp
    · simp [energy,hz]
    exact mul_le_mul_of_nonneg_right hp (sum_nonneg fun _ _ => sq_nonneg _)
  exact mul_le_of_le_one_right (sq_nonneg _) hv

end
end PolyDiam.ManyStep


end

-- PolyTriple
section

/-! # Prefix bounds after further independent permutations -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}


theorem then_reverse_order (q p : Prob V) (f : Perm V → ℝ) :
    (p.thenP q).E f = q.E fun h => p.E fun g => f (h*g) := by
  rw [Prob.E_thenP]
  simp only [Prob.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem PrefixBound.thenP (h : PrefixBound i p δ) (q : Prob V) :
    PrefixBound i (p.thenP q) δ := by
  intro x y hx hy
  rw [← Prob.unif_thenP q,then_reverse_order,then_reverse_order,← Prob.E_sub]
  apply Prob.abs_E_le
  intro a
  simp only [onTuple_mul]
  apply h x (fun z => y (onTuple i a z)) hx
  exact (Equiv.sum_comp (onTuple i a) (fun z => y z ^ 2)).trans_le hy

theorem precise_triple (h : Precise p k) (hi : i ≤ k) (d : Prob V) :
    PrefixBound i (triple p d) ((Fintype.card V:ℝ)^(-100*(k:ℝ))) :=
  ((prefix_of_close (by positivity) (h i hi)).thenP d).thenP p

end
end PolyDiam.ManyStep


end

-- PolyManyFactors
section

/-! # Weighted Cauchy estimate and restoration of the exceptional rows -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Record
variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}
  {l : Tuple V i → ℝ} {σ d : Prob V} {A : Record V R X i}

def weighted (A : Record V R X i) (σ : Prob V) (v u : Rows V i s) :=
  (Mean.law σ).E fun g => (Mean.law σ).E fun γ =>
    A.outer.E fun r => ∑ P, A.term r g γ P (v P) u

lemma weighted_eq (ha : A.Represents d l) (v u : Rows V i s) :
    A.weighted σ v u = tilted σ d v u l := by
  apply Mean.congr
  intro g
  apply Mean.congr
  intro γ
  rw [Mean.through, Mean.through]
  apply sum_congr rfl
  intro P _
  rw [Mean.left]
  exact ha _ (fun a => corr (v P) (u (onTuple i (γ*(a*g)) P)) (γ*(a*g)))

omit [DecidableEq V] in
lemma left_bill (r : R) (g γ : Perm V) (u : Rows V i s) :
    (∑ P, A.bill r (onTuple i g P) * energy (u (onTuple i (γ*A.rep r*g) P))) =
     ∑ Q, A.bill r (onTuple i (A.rep r)⁻¹ (onTuple i γ⁻¹ Q)) * energy (u Q) := by
  refine Fintype.sum_equiv (onTuple i (γ*A.rep r*g)) _ _ fun P => ?_
  rw [← mov,← mov,mul_assoc γ,mul_assoc (A.rep r)⁻¹,inv_mul_cancel_left,inv_mul_cancel_left]

lemma bill_total (u : Rows V i s) (g : Perm V) :
    ((Mean.law σ).E fun γ => A.outer.E fun r => ∑ P,
      A.bill r (onTuple i g P) * energy (u (onTuple i (γ*A.rep r*g) P))) =
      ∑ Q, A.leftCost Q σ * energy (u Q) := by
  simp_rw [left_bill,Mean.through,Mean.right]
  rfl

lemma weighted_bound (A : Record V R X i) (σ : Prob V) (v u : Rows V i s)
    (t : ℝ) (ht : 0 ≤ t) :
    t * |A.weighted σ v u| ≤
      t^2 * (∑ Q, A.leftCost Q σ * energy (u Q)) + ∑ P, A.rightCost P (v P) σ := by
  let f (g : Perm V) (r : R) (P : Tuple V i) := A.scale r * energy (A.row r g P (v P))
  let L (g γ : Perm V) (r : R) (P : Tuple V i) :=
    A.bill r (onTuple i g P) * energy (u (onTuple i (γ*A.rep r*g) P))
  have hu (g γ : Perm V) (r : R) :
      t * |∑ P, A.term r g γ P (v P) u| ≤ t^2 * (∑ P, L g γ r P) + ∑ P, f g r P := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun P _ => A.term_bound _ _ _ _ _ _ _ ht
  unfold weighted
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left]
  have hm : (∑ P, A.rightCost P (v P) σ) =
      (Mean.law σ).E (fun g => A.outer.E (fun r => ∑ P, f g r P)) := by
    simp_rw [Mean.through]
    rfl
  rw [hm,← Mean.const (Mean.law σ) (t^2 * ∑ Q, A.leftCost Q σ * energy (u Q)),← Mean.add]
  apply Mean.mono
  intro g
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left,← bill_total u g,← Mean.left,
    ← Mean.const (Mean.law σ) (A.outer.E (fun r => ∑ P, f g r P)),← Mean.add]
  apply Mean.mono
  intro γ
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left,← Mean.left,← Mean.add]
  exact Mean.mono _ (hu g γ)

lemma bound_on_good (ha : A.Represents d l) (v u : Rows V i s)
    {t : ℝ} (ht : 0 < t)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1)
    (hi : ∀ P, (∀ z, v P z = 0) ∨ (Mean.law σ).E (fun g => (l (onTuple i g P)-1)^2) ≤ t^2)
    (hl : ∀ Q, (∀ z, u Q z = 0) ∨ A.leftCost Q σ ≤ 2)
    (hr : ∀ P, A.rightCost P (v P) σ ≤ t^2 * energy (v P)) :
    |form i s (triple σ d) v u| ≤ 5*t := by
  refine (inserted σ d v u l ht hu (residual_test σ v l hv hi)).trans ?_
  rw [← weighted_eq ha]
  have h₁ : (∑ Q, A.leftCost Q σ * energy (u Q)) ≤ 2 := by
    refine le_trans (b := 2 * ∑ Q, energy (u Q)) ?_ (mul_le_of_le_one_right (by norm_num) hu)
    rw [mul_sum]
    apply sum_le_sum
    intro Q _
    rcases hl Q with h|h
    · simp [energy,h]
    exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)
  have h₂ : (∑ P, A.rightCost P (v P) σ) ≤ t^2 := by
    refine le_trans (b := t^2 * ∑ P, energy (v P)) ?_ (mul_le_of_le_one_right (sq_nonneg _) hv)
    rw [mul_sum]
    exact sum_le_sum fun P _ => hr P
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [A.weighted_bound σ v u t ht.le,h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]

lemma right_zero (P : Tuple V i) (v : Row V s) (hv : ∀ z, v z = 0) :
    A.rightCost P v σ = 0 := by
  simp [rightCost,energy,row,hv,Mean.const]

/-- The only input that involves harmonic vectors is the estimate for the second factor. -/
theorem weighted_step (ha : A.Represents d l)
    {t δ : ℝ} (ht : 0 < t) (hi : i ≤ Fintype.card V)
    (hp : PrefixBound i (triple σ d) δ)
    (I O : Finset (Tuple V i))
    (hi' : (I.card:ℝ) ≤ t^2 * Fintype.card (Tuple V i))
    (ho' : (O.card:ℝ) ≤ t^2 * Fintype.card (Tuple V i))
    (he : ∀ P ∉ I, (Mean.law σ).E (fun g => (l (onTuple i g P)-1)^2) ≤ t^2)
    (hl : ∀ Q ∉ O, A.leftCost Q σ ≤ 2)
    (hr : ∀ P ∉ I, ∀ v : Row V s, harmonic prefixRow P v →
      A.rightCost P v σ ≤ t^2 * energy v) :
    RowBound i s (triple σ d) (2*δ+7*t) := by
  rw [show 2*δ+7*t = 2*δ+2*t+5*t by ring]
  refine restore hp hi ht.le I O hi' ho' ?_
  intro v u hh hv hu hvi huo
  apply bound_on_good ha v u ht hv hu
  · exact fun P => (em (P ∈ I)).imp (hvi P) (he P)
  · exact fun Q => (em (Q ∈ O)).imp (huo Q) (hl Q)
  · intro P
    by_cases h : P ∈ I
    · rw [right_zero _ _ (hvi P h)]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    exact hr _ h _ (hh P)

end Record
end
end PolyDiam.ManyStep


end

-- PolyManyPairs
section

/-! # Squaring inside the fibre leaves a fixed-set test on the intersection -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}

def rho (i : ℕ) (H : Finset V) : ℝ :=
  (H.card.descFactorial i : ℝ) / (Fintype.card V).descFactorial i

omit [DecidableEq V] in
lemma rho_nn (H : Finset V) : 0 ≤ rho i H := by
  unfold rho
  positivity

omit [DecidableEq V] in
lemma rho_le (H : Finset V) : rho i H ≤ 1 := by
  have he : (H.card.descFactorial i:ℝ) ≤ (Fintype.card V).descFactorial i := by
    norm_cast
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right (card_le_univ H) _) ih
  unfold rho
  exact div_le_one_of_le₀ he (by positivity)

omit [DecidableEq V] in
lemma rho_pos (H : Finset V) (h : i ≤ H.card) : 0 < rho i H :=
  div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (h.trans (card_le_univ H))))

def gate (H : Finset V) (P : Tuple V i) : ℝ := if ∀ j, P j ∈ H then 1 else 0

omit [Fintype V] in
lemma gate_inter (B C : Finset V) (P : Tuple V i) :
    gate (B ∩ C) P = gate B P * gate C P := by
  simp only [gate,mem_inter,forall_and]
  split_ifs <;> simp_all

def tile (H : Finset V) (P : Tuple V i) := gate H P / rho i H

structure Packet (V R X : Type) [Fintype R] [Fintype X] (i : ℕ) where
  outer : Mean R
  inner : R → Mean X
  word : R → X → Perm V
  rep : R → Perm V
  U : R → Finset V
  F : R → X → Finset V
  rich : ∀ r x, i ≤ (F r x).card
  full : ∀ r, i ≤ (U r).card
  sub : ∀ r x, F r x ⊆ U r
  action : ∀ r x y, y ∈ F r x → word r x y = rep r y

def test (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i) (v : Row V s) :=
  (Mean.law σ).E fun g => gate H (onTuple i g P) * corr v v (g⁻¹*w*g)

namespace Packet
variable (A : Packet V R X i)

def data : Record V R X i where
  outer := A.outer
  inner := A.inner
  word := A.word
  rep := A.rep
  pool r P := ∀ j, P j ∈ A.U r
  weight r x := tile (A.F r x)
  scale r := rho i (A.U r)
  pos r := rho_pos _ (A.full r)
  same r x P hh := by
    have h : ∀ j, P j ∈ A.F r x := by
      by_contra h
      exact hh (by simp [tile,gate,h])
    exact ⟨fun j => A.sub r x (h j),Function.Embedding.ext fun j => A.action r x _ (h j)⟩

def overlap (r : R) (x y : X) : Finset V := A.F r x ∩ A.F r y

def quot (r : R) (x y : X) := (A.word r y)⁻¹ * A.word r x

omit [Fintype V] in
lemma fixes (r : R) (x y : X) (z : V) (hz : z ∈ A.overlap r x y) :
    A.quot r x y z = z := by
  obtain ⟨hx,hy⟩ := mem_inter.mp hz
  change (A.word r y).symm (A.word r x z) = z
  rw [A.action _ _ _ hx,← A.action _ _ _ hy,Equiv.symm_apply_apply]

def factor (r : R) (x y : X) :=
  rho i (A.U r) / (rho i (A.F r x) * rho i (A.F r y))

omit [DecidableEq V] in
lemma factor_nn (r : R) (x y : X) : 0 ≤ A.factor r x y :=
  div_nonneg (rho_nn _) (mul_nonneg (rho_nn _) (rho_nn _))

lemma bill_eq (r : R) (P : Tuple V i) : A.data.bill r P = tile (A.U r) P := by
  by_cases h : ∀ j, P j ∈ A.U r <;> simp [data, Record.bill,tile,gate,h]

/-- The same c,c' are used in both factors of the quadratic form. -/
def both (f : R → X → X → ℝ) :=
  A.outer.E fun r => (A.inner r).E fun x => (A.inner r).E fun y => f r x y

omit [Fintype V] [DecidableEq V] in
lemma both_const (c : ℝ) : A.both (fun _ _ _ => c) = c := by
  simp only [both,Mean.const]

omit [Fintype V] [DecidableEq V] in
lemma both_mono {a b : R → X → X → ℝ} (h : ∀ r x y, a r x y ≤ b r x y) :
    A.both a ≤ A.both b :=
  A.outer.mono fun r => (A.inner r).mono fun x => (A.inner r).mono (h r x)

lemma inside (r : R) (g : Perm V) (P : Tuple V i) (v : Row V s) :
    A.data.scale r * energy (A.data.row r g P v) =
      (A.inner r).E fun x => (A.inner r).E fun y =>
        A.factor r x y * (gate (A.overlap r x y) (onTuple i g P) *
          corr v v (g⁻¹ * A.quot r x y * g)) := by
  change rho i (A.U r) * (∑ z, ((A.inner r).E fun x =>
    tile (A.F r x) (onTuple i g P) *
      v (postperm (Fin s) (A.word r x*g)⁻¹ z))^2) = _
  simp only [_root_.sq,Mean.prod]
  simp only [← Mean.through,← Mean.left]
  apply Mean.congr
  intro x
  apply Mean.congr
  intro y
  have he : g⁻¹ * A.quot r x y * g = (A.word r y*g)⁻¹*(A.word r x*g) := by
    rw [quot,mul_inv_rev]
    simp only [mul_assoc]
  rw [he,corr_shift,overlap,gate_inter]
  simp only [mul_sum,factor,tile,div_eq_mul_inv,mul_inv]
  exact sum_congr rfl fun z _ => by ring

theorem right_eq (P : Tuple V i) (v : Row V s) (σ : Prob V) :
    A.data.rightCost P v σ = A.both fun r x y =>
      A.factor r x y * test σ (A.overlap r x y) (A.quot r x y) P v := by
  change (Mean.law σ).E (fun g => A.outer.E (fun r =>
    A.data.scale r * energy (A.data.row r g P v))) = _
  simp_rw [inside]
  rw [Mean.swap]
  apply Mean.congr
  intro r
  rw [Mean.swap]
  apply Mean.congr
  intro x
  rw [Mean.swap]
  simp only [Mean.left,test]

end Packet
end
end PolyDiam.ManyStep


end

-- PolyManyEntries
section

/-! # Replacing the relabelling in the second factor by the uniform law

An entry on two suffix lists tests at most 2s labels in addition to
the prefix membership test. Invalid suffixes are discarded at the start.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}

def cell (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : ℝ :=
  (Mean.law σ).E fun g =>
    if postperm (Fin s) w (postperm (Fin s) g z) = postperm (Fin s) g u
      then gate H (onTuple i g P) else 0

open scoped Classical in
def validCell (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : ℝ :=
  if valid (prefixRow P) z ∧ valid (prefixRow P) u then cell σ H w P z u else 0

lemma test_by_cells (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    test σ H w P v = ∑ z, ∑ u, v z * v u * validCell σ H w P z u := by
  have h₁ (z u : Fin s → V) :
      v z * v u * validCell σ H w P z u = v z * v u * cell σ H w P z u := by
    by_cases hz : valid (prefixRow P) z
    · by_cases hu : valid (prefixRow P) u
      · simp [validCell,hz,hu]
      simp [hv.1 _ hu]
    simp [hv.1 _ hz]
  simp only [h₁,cell,test,← Mean.left,← Mean.through]
  apply Mean.congr
  intro g
  rw [corr,mul_sum]
  apply sum_congr rfl
  intro z _
  let f := postperm (Fin s) g
  let y := postperm (Fin s) (g⁻¹*w*g) z
  have he (u : Fin s → V) :
      postperm (Fin s) w (postperm (Fin s) g z) = postperm (Fin s) g u ↔ y = u :=
    (f.symm_apply_eq).symm
  simp only [he,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  exact mul_comm _ _

def cellError (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : ℝ :=
  validCell σ H w P z u - validCell (Prob.unif V) H w P z u

def Smooth (σ : Prob V) (i s : ℕ) (ε : ℝ) : Prop :=
  ∀ H : Finset V, ∀ w : Perm V, ∀ z u : Fin s → V,
    (∑ P : Tuple V i, cellError σ H w P z u ^ 2) ≤ Fintype.card (Tuple V i) * ε^2

omit [DecidableEq V] in
lemma entry_square (v : Row V s) (B : (Fin s → V) → (Fin s → V) → ℝ) :
    (∑ z, ∑ u, v z * v u * B z u) ^ 2 ≤
      energy v ^ 2 * ∑ z, ∑ u, B z u ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun p : (Fin s → V) × (Fin s → V) => v p.1 * v p.2)
    (fun p => B p.1 p.2)
  simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul] at h
  rw [_root_.sq (energy v)]
  exact h

namespace Packet
variable (A : Packet V R X i) (σ : Prob V)

def errCell (P : Tuple V i) (z u : Fin s → V) :=
  A.both fun r x y => A.factor r x y * cellError σ (A.overlap r x y) (A.quot r x y) P z u

def cost (s : ℕ) (P : Tuple V i) :=
  ∑ z : Fin s → V, ∑ u : Fin s → V, A.errCell σ P z u ^ 2

lemma right_diff (P : Tuple V i) (v : Row V s) (hv : harmonic prefixRow P v) :
    A.data.rightCost P v σ - A.data.rightCost P v (Prob.unif V) =
      ∑ z, ∑ u, v z * v u * A.errCell σ P z u := by
  rw [right_eq,right_eq]
  simp only [both,← Mean.sub,← mul_sub,test_by_cells _ _ _ _ _ hv,← sum_sub_distrib]
  simp only [mul_sum,Mean.through]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro u _
  simp only [errCell,both,← Mean.left,cellError]
  apply Mean.congr
  intro r
  apply Mean.congr
  intro x
  apply Mean.congr
  intro y
  ring

lemma right_transfer (P : Tuple V i) (v : Row V s) (hv : harmonic prefixRow P v)
    {ε : ℝ} (he : 0 ≤ ε) (hc : A.cost σ s P ≤ ε^2) :
    A.data.rightCost P v σ ≤ A.data.rightCost P v (Prob.unif V) + ε * energy v := by
  rw [add_comm,← sub_le_iff_le_add,right_diff A σ P v hv]
  have hn : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg he hn)
  rw [mul_comm,mul_pow]
  exact (entry_square v (A.errCell σ P)).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

omit [Fintype V] [DecidableEq V] in
lemma both_sq (f : R → X → X → ℝ) :
    A.both f ^ 2 ≤ A.both (fun r x y => f r x y ^ 2) :=
  (A.outer.squares _).trans (A.outer.mono fun r =>
    ((A.inner r).squares _).trans ((A.inner r).mono fun _ => (A.inner r).squares _))

lemma entry_total (z u : Fin s → V) {ε M : ℝ} (hs : Smooth σ i s ε)
    (ha : ∀ r x y, A.factor r x y ≤ M) :
    (∑ P, A.errCell σ P z u ^ 2) ≤ M^2 * (Fintype.card (Tuple V i) * ε^2) := by
  refine (sum_le_sum (s := univ) fun P _ => A.both_sq (fun r x y =>
    A.factor r x y * cellError σ (A.overlap r x y) (A.quot r x y) P z u)).trans ?_
  simp only [both,← Mean.through]
  apply Mean.bounded
  intro r
  apply Mean.bounded
  intro x
  apply Mean.bounded
  intro y
  simp only [mul_pow,← mul_sum]
  refine mul_le_mul (pow_le_pow_left₀ (A.factor_nn _ _ _) (ha _ _ _) 2) (hs _ _ z u)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem cost_total {ε M : ℝ} (hs : Smooth σ i s ε)
    (ha : ∀ r x y, A.factor r x y ≤ M) :
    (∑ P, A.cost σ s P) ≤
      Fintype.card (Tuple V i) * ((Fintype.card V:ℝ)^s * M * ε)^2 := by
  unfold cost
  rw [sum_comm]
  let B := M^2 * (Fintype.card (Tuple V i) * ε^2)
  refine le_trans (b := ∑ _ : Fin s → V, ∑ _ : Fin s → V, B) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun u _ => A.entry_total σ z u hs ha
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,B]
  exact le_of_eq (by ring)

end Packet
end
end PolyDiam.ManyStep


end

end

-- PolyBlockIteration.lean
section

-- PolyManyTarget
section

/-! # Slow step with many fixed points, pages A3–A10 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}


/-- Block recurrence. The fresh suffix length is fixed throughout one step. -/
def BlocksAt (q : Prob V) (k J s : ℕ) (t : ℝ) : Prop :=
  ∀ j, k < j → j ≤ J → ∀ δ : ℝ, 0 ≤ δ →
    PrefixBound (j-s) q δ → RowBound (j-s) s q (2*δ+7*t)

def ManyGain (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  let n := Fintype.card V
  let L := log n
  ∃ r : ℝ, (10:ℝ)^20 ≤ r ∧ r ≤ 2*L^((1:ℝ)/12) ∧
    ∀ V' : ℕ, W ≤ V' → (V':ℝ) ≤ r^20*W →
      ((ball S (V'+11*W)).card:ℝ) ≤
        ((ball S V').card:ℝ) * (n:ℝ)^(exponent S W / (4*r^8)) →
      ∃ σ d : Prob V, Precise σ k ∧ σ.Supported S W ∧ d.Supported S V' ∧
        BlocksAt (triple σ d) k ⌊r*k⌋₊ (k/100)
          ((n:ℝ)^(-(1/10^8 : ℝ)*(r^12)⁻¹*k))

def ManySlow (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Start S U → U ≤ W → Many S W →
    mark (Fintype.card X) ≤ k → (k:ℝ) ≤ gate (Fintype.card X) →
    exponent S W ≤ gate (Fintype.card X) → ExactAt S W k →
    ((ball S (30*W)).card:ℝ) ≤ ((ball S W).card:ℝ)^(1+(1:ℝ)/10^26) →
    ¬Small S (30*W) → ManyGain S W k

end
end PolyDiam


end

-- PolyBlocks
section

/-! # Iterating the row bound in blocks -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {J s : ℕ} {t : ℝ}

theorem block_bound (hb : BlocksAt p k J s t) (ht : 0 ≤ t)
    (h₀ : ∀ i, i ≤ k → PrefixBound i p t) (hs : 1 ≤ s) (hs' : s ≤ k) (m : ℕ) :
    ∀ j, j ≤ J → j ≤ k+m*s → PrefixBound j p (9^m*t) := by
  induction m with
  | zero =>
    intro j _ hj
    simpa only [pow_zero,one_mul] using h₀ j (by simpa using hj)
  | succ m ih =>
    intro j hj hu
    have hl : t ≤ 9^m*t := le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))
    have hl' : 2*(9^m*t)+7*t ≤ 9^(m+1)*t := by rw [pow_succ]; linarith only [hl]
    have hm : t ≤ 9^(m+1)*t := le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))
    rcases le_or_gt j k with hjk|hjk
    · exact (h₀ _ hjk).weaken hm
    refine extend_general (by positivity) ((h₀ k le_rfl).weaken hm) ?_ hjk.le
    intro l hk hlj
    rw [Nat.succ_mul] at hu
    have hh := hb l hk (hlj.trans hj) _ (by positivity : 0 ≤ 9^m*t)
      (ih (l-s) (by omega) (by omega))
    exact ⟨l-s,s,by omega,hs,fun v u hf hv hu' => (hh v u hf hv hu').trans hl'⟩

theorem block_end {d : Prob V} (h : Precise p k) (hb : BlocksAt (triple p d) k J s t)
    (ht : 0 ≤ t) (h₀ : (Fintype.card V:ℝ)^(-100*(k:ℝ)) ≤ t)
    (hs : 1 ≤ s) (hs' : s ≤ k) {m : ℕ} (hm : J ≤ k+m*s) :
    PrefixBound J (triple p d) (9^m*t) :=
  block_bound hb ht (fun _ hi => (precise_triple h hi d).weaken h₀) hs hs' m J le_rfl hm

end
end PolyDiam


end

-- PolyBlockSize
section

/-! # The error after all blocks -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r : ℝ}

def repeats (r : ℝ) := ⌈10^12*r^13⌉₊

lemma range_size (hL : 100000000 ≤ log n) (hr : (10:ℝ)^20 ≤ r)
    (hl : r ≤ 2 * (log n)^((1:ℝ)/12)) :
    r ≤ 2*log n ∧ r^12 ≤ 4096 * log n := by
  have hp : 1 ≤ log n := by linarith only [hL]
  refine ⟨hl.trans (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hp (by norm_num))
    (by norm_num)),?_⟩
  have h := pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ r) hl 12
  rw [mul_pow, ← rpow_mul_natCast (zero_le_one.trans hp)] at h
  norm_num at h
  exact h

lemma final_degree (hL : 100000000 ≤ log n) (hn : 1 ≤ n)
    (hr : (10:ℝ)^20 ≤ r) (hl : r ≤ 2*log n) (hk : 100000000 ≤ k)
    (hk' : (k:ℝ) ≤ gate n) :
    k ≤ ⌊r*k⌋₊ ∧ ⌊r*k⌋₊ ≤ n ∧ r/2*k ≤ (⌊r*k⌋₊:ℝ) ∧ ⌊r*k⌋₊ ≤ k + ⌈200*r⌉₊*(k/100) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hk₀ : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hr₀ : 1 ≤ r := by linarith only [hr]
  have hhigh : r*k ≤ (n:ℝ) := by
    have hl' : log (2*log n) ≤ log n/2 := by
      have he := log_le_sub_one_of_pos (show 0 < log n/4 by linarith only [hL])
      rw [show 2*log n = 8*(log n/4) by ring,log_mul (by norm_num) (by linarith only [hL])]
      linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),hL]
    refine (mul_le_mul hl hk' (Nat.cast_nonneg _) (by linarith only [hL])).trans ?_
    rw [gate]
    apply (log_le_log_iff (mul_pos (by linarith only [hL]) (rpow_pos_of_pos hp _)) hp).mp
    rw [log_mul (by linarith only [hL]) (by positivity),log_rpow hp]
    linarith only [hl',hL]
  have hu : (⌊r*k⌋₊:ℝ) ≤ r*k := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) hr₀),
    Nat.cast_le (α:=ℝ) |>.mp (hu.trans hhigh),?_,?_⟩
  · have hh : (2:ℝ) ≤ r*k := by
      exact le_trans (by linarith only [hr]) (le_mul_of_one_le_right (zero_le_one.trans hr₀) hk₀)
    linarith only [hh,Nat.lt_floor_add_one (r*k)]
  · have hh : (k:ℝ) ≤ 200*↑(k/100 : ℕ) := by
      exact_mod_cast (show k ≤ 200*(k/100) by omega)
    have hg : r*k ≤ ↑⌈200*r⌉₊*↑(k/100:ℕ) := by
      linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr₀),
        mul_le_mul_of_nonneg_right (Nat.le_ceil (200*r)) (Nat.cast_nonneg (α:=ℝ) (k/100))]
    exact le_trans (Nat.cast_le (α:=ℝ) |>.mp (by push_cast; exact hu.trans hg) :
      ⌊r*k⌋₊ ≤ ⌈200*r⌉₊*(k/100)) (Nat.le_add_left _ _)

lemma block_decay_charge (hL : 100000000 ≤ log n) (hk : log n^4 ≤ k)
    (hr : (10:ℝ)^20 ≤ r) (hl : r ≤ 2*log n) (hp : r^12 ≤ 4096*log n) :
    (⌈200*r⌉₊:ℝ)*log 9 ≤ log n * ((1/10^9:ℝ)*(r^12)⁻¹*k) := by
  have hr₁ : 0 < r := by linarith only [hr]
  have hm : (⌈200*r⌉₊:ℝ) ≤ 401*log n :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 200*r)).le.trans (by linarith only [hl,hL])
  have hl' : 0 < log n := by linarith only [hL]
  have ha : 10^24 ≤ log n^3 := by
    exact le_trans (by norm_num : (10:ℝ)^24 ≤ 100000000^3)
      (pow_le_pow_left₀ (by norm_num) hL 3)
  have hb : 10^24 * log n ≤ k := (mul_le_mul_of_nonneg_right ha hl'.le).trans
    (by rw [← pow_succ]; exact hk)
  have hc := mul_le_mul hm (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9))
    (log_nonneg (by norm_num)) (by positivity)
  have hh : (1:ℝ)/4096 ≤ log n * (r^12)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hp]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) k),hb,hc,hL]

end
end PolyDiam


end

-- PolyBlockPower
section

/-! # Powering the law to precision at the end of a block -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r : ℝ}

def blockError (n k : ℕ) (r : ℝ) : ℝ :=
  (n:ℝ)^(-(1/10^9:ℝ)*(r^12)⁻¹*k)

lemma block_decay (hL : 100000000 ≤ log n) (hn : 1 ≤ n) (hk : log n^4 ≤ k)
    (hr : (10:ℝ)^20 ≤ r) (hl : r ≤ 2*log n) (hp : r^12 ≤ 4096*log n) :
    (n:ℝ)^(-100*(k:ℝ)) ≤ (n:ℝ)^(-(1/10^8:ℝ)*(r^12)⁻¹*k) ∧
    9^⌈200*r⌉₊ * (n:ℝ)^(-(1/10^8:ℝ)*(r^12)⁻¹*k) ≤ blockError n k r := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnr := zero_lt_one.trans_le hn'
  have hr' : 1 ≤ r := by linarith only [hr]
  constructor
  · apply rpow_le_rpow_of_exponent_le hn'
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [inv_le_one_of_one_le₀ (one_le_pow₀ hr' (n:=12))]
  · have hb := block_decay_charge hL hk hr hl hp
    unfold blockError
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_rpow hnr,log_rpow hnr]
    have ht : 0 ≤ log n * ((r^12)⁻¹*k) := by have := log_nonneg hn'; positivity
    linarith only [hb,ht]

lemma power_decay (hn : 1 ≤ n) (hr : (10:ℝ)^20 ≤ r) (k : ℕ) :
    (blockError n k r)^repeats r * (n:ℝ)^⌊r*k⌋₊ ≤ (n:ℝ)^(-100*(⌊r*k⌋₊:ℝ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : 0 < r := by linarith only [hr]
  unfold blockError
  rw [← rpow_mul_natCast (zero_le_one.trans hn'),← rpow_natCast (n:ℝ) ⌊r*k⌋₊,← rpow_add (zero_lt_one.trans_le hn')]
  apply rpow_le_rpow_of_exponent_le hn'
  have he : 10^12*r^13 ≤ (repeats r:ℝ) := Nat.le_ceil _
  have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ (r^12)⁻¹*k by positivity)
  rw [show 10^12*r^13*((r^12)⁻¹*k) = 10^12*(r*k) by field_simp] at hm
  linarith only [hm,Nat.floor_le (by positivity : 0 ≤ r*k),
    mul_nonneg hr'.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma block_radius (hr : (10:ℝ)^20 ≤ r) (hR : (R:ℝ) ≤ r^20*W) :
    repeats r * (W+R+W) ≤ ⌈r^40⌉₊ * W := by
  have h1 : 1 ≤ r := by linarith only [hr]
  have h3 := one_le_pow₀ h1 (n:=13)
  have h4 : (repeats r:ℝ) ≤ r^14 := calc
    _ ≤ 10^12*r^13 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ r^13*r := by linarith only [h3,mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r^13)]
    _ = _ := (pow_succ r 13).symm
  have h5 : (W:ℝ)+R+W ≤ r^21*W := by
    have hh : (1:ℝ) ≤ r^20 := one_le_pow₀ h1
    have hg : r^20 + 2 ≤ r^21 := by
      rw [pow_succ]
      linarith only [hh,mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r^20)]
    linarith only [hR,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) W)]
  have hu := mul_le_mul h4 h5 (by positivity) (by positivity)
  rw [← mul_assoc,← pow_add] at hu
  exact_mod_cast hu.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ h1 (by decide : 14+21 ≤ 40)).trans (Nat.le_ceil _)) (Nat.cast_nonneg _))

end
end PolyDiam


end

-- PolyBlockLaw
section

/-! # Recovering precision in the large fixed set case -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r : ℝ} {σ d : Prob V}

theorem block_law (h : Frame S) (hr : (10:ℝ)^20 ≤ r)
    (hl : r ≤ 2*(log (Fintype.card V))^((1:ℝ)/12))
    (hk : mark (Fintype.card V) ≤ k) (hk' : (k:ℝ) ≤ gate (Fintype.card V))
    (hR : (R:ℝ) ≤ r^20*W)
    (hσ : Precise σ k) (hσw : σ.Supported S W) (hd : d.Supported S R)
    (hb : BlocksAt (triple σ d) k ⌊r*k⌋₊ (k/100)
          ((Fintype.card V:ℝ)^(-(1/10^8 : ℝ)*(r^12)⁻¹*k))) :
    ExactAt S (⌈r^40⌉₊ * W) ⌊r*k⌋₊ := by
  let n := Fintype.card V
  have hL := h.large
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  have hN := (mark_large h).trans hk
  have h₀ : log n^4 ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  obtain ⟨h₁,h₂⟩ := range_size hL hr hl
  obtain ⟨_,hj,_,hm⟩ := final_degree hL hn hr h₁ hN hk'
  obtain ⟨ht,hb'⟩ := block_decay hL hn h₀ hr h₁ h₂
  have hlaw := (block_end hσ hb (by positivity) ht (by omega) (by omega) hm).weaken hb'
  have htr : (triple σ d).Supported S (W+R+W) := (hσw.thenP hd).thenP hσw
  have hd0 : 0 ≤ blockError n k r := by unfold blockError; positivity
  have hr' : 0 < r := by linarith only [hr]
  have hrp : 1 ≤ repeats r := Nat.ceil_pos.mpr (by positivity)
  exact (hlaw.power hd0 htr hj _ hrp (power_decay hn hr k)).mono (block_radius hr hR)

end
end PolyDiam


end

-- PolyA11
section

/-! # Charging a variable radius in the large fixed set case -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r ρ : ℝ}

lemma rise_price (hp : 0 < ρ) (hr : (10:ℝ)^20 ≤ r) :
    1 ≤ ⌈r^40⌉₊ ∧ fee ρ ≤ log (r/2) ∧ log ⌈r^40⌉₊ ≤ price ρ 1 * log (r/2) := by
  have h1 : 1 ≤ r := by linarith only [hr]
  have h₂ : fee ρ ≤ log (r/2) := (min_le_right _ _).trans
    (log_le_log (by norm_num) (by linarith only [hr]))
  have hrp : 0 < r := zero_lt_one.trans_le h1
  have hh := log_le_log (by norm_num : (0:ℝ) < 4) (by linarith only [hr] : 4 ≤ r)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at hh
  have hm : 1 ≤ ⌈r^40⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hu : (⌈r^40⌉₊:ℝ) ≤ 2*r^40 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ r^40)).le.trans
    (by linarith only [one_le_pow₀ h1 (n:=40)])
  have ha := log_le_log (Nat.cast_pos.mpr hm) hu
  rw [log_mul (by norm_num) (by positivity),log_pow] at ha
  push_cast at ha
  refine ⟨hm,h₂,le_trans ?_ (mul_le_mul_of_nonneg_right (price_bound hp le_rfl).1
    ((fee_pos hp).le.trans h₂))⟩
  rw [log_div hrp.ne' (by norm_num)]
  linarith only [hh,ha,log_nonneg h1]

theorem many_advance (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (ht : exponent S W < stop (Fintype.card V)) (hp : 0 < ρ) (hg : ManyGain S W k) :
    Advance S R W k (fee ρ) (price ρ 1) := by
  obtain ⟨r,hr,hl,hg⟩ := hg
  obtain ⟨hm,hfee,hcost⟩ := rise_price hp hr
  have hf := h.frame
  have ha := (zero_le_one.trans (h.mass (hu.trans hw.reach)))
  have hr' : 0 < r := by linarith only [hr]
  have hq := price_nn hp (le_rfl : 1 ≤ (1:ℕ))
  rcases select_radius hf ha hr with hfast|⟨V',hV,hV',he⟩
  · apply advance_mass h hu hw hm hq hcost hfee
    rw [exp_log (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hr] : r/2 ≤ r) ha).trans hfast
  obtain ⟨σ,d,hσ,hσw,hd,hb⟩ := hg V' hV hV' he
  have hk := (slow_small h hu hw ht).1
  have hx := block_law hf hr hl hw.lower hk hV' hσ hσw hd hb
  have hn := le_trans (by decide : 1 ≤ 9) hf.nine_le
  obtain ⟨hj,hjn,hj',_⟩ := final_degree hf.large hn hr (range_size hf.large hr hl).1
    (hw.k_large hf) hk
  exact advance_law h hu hw hm hq hcost hfee hj hjn hx (by rwa [exp_log (by positivity)])

theorem many_finish {n₀ : ℕ} (hs : ManySlow n₀) :
    ∃ C : ℝ, ManyFinish C n₀ := by
  let ρ := (1:ℝ)/10^26
  have hp : 0 < ρ := by unfold ρ; positivity
  let D := (1:ℝ)+400
  refine ⟨((0:ℕ):ℝ)+2+(2*price ρ 1+max D exitCost),?_⟩
  intro X _ _ S U R hn h hur hmany
  obtain ⟨hu,hlog,he⟩ := prepare_phase h hur 0
  have hr := h.pos.trans hur
  apply Covers.mono _ (radius_cost h.frame hr (hr.trans hu) hlog le_rfl)
  apply iteration h (hur.trans hu) he (fee_pos hp) (price_nn hp le_rfl)
  intro W k hw ht
  have hW := hu.trans hw.reach
  have hW' := hr.trans hW
  by_cases hg : ((ball S (30*W)).card : ℝ) ≤ ((ball S W).card : ℝ)^(1+ρ)
  · by_cases small : Small S (30*W)
    · exact Or.inl ((rad_small h.frame (by omega) small).mono (factor_thirty h.frame hW'))
    obtain ⟨hk,ht'⟩ := slow_small h (hur.trans hu) hw ht
    obtain ⟨g,hg',he',hf⟩ := hmany
    exact Or.inr (many_advance h (hur.trans hu) hw ht hp (hs S U W k hn h (hur.trans hW)
      ⟨g,ball_mono hW hg',he',hf⟩ hw.lower hk ht' hw.law hg small))
  exact Or.inr (fast h (hur.trans hu) hw hp le_rfl (le_of_not_ge hg))

end
end PolyDiam


end

end
