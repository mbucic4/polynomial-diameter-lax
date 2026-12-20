import Lax998107Proofs.DiameterBatch023
import Lax998107Proofs.DiameterBatch019

namespace Lax998107Proofs

-- SetScheme.lean
section

/-! # Sets encoded by finitely many labels

The relation between U and W is built into the sampling scheme.
After moving the labels by g one can compute W directly. Its
distribution is that of U by a weight-preserving permutation.
-/
namespace Four
open Finset Equiv Law Five
universe u
noncomputable section

structure Scheme (V : Type u) where
  I : Type u
  K : Type
  [indices : Fintype I]
  [labels : Fintype K]
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  P : I → K → V
  R : (K → V) → Finset V
  U : I → Finset V
  W : I → Perm V → Finset V
  decode : ∀ i g, W i g = R (g ∘ P i)
  action : ∀ g, ∃ e : I ≃ I, ∀ i, w (e i) = w i ∧ W i g = U (e i)

attribute [instance] Scheme.indices Scheme.labels

namespace Scheme
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma distribution (S : Scheme V) (g : Perm V) (f : Finset V → ℝ) :
    ∑ i, S.w i * f (S.W i g) = ∑ i, S.w i * f (S.U i) := by
  obtain ⟨e,he⟩ := S.action g
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [(he i).1,(he i).2]

def first (hn : 0 < Fintype.card V) : Scheme V where
  I := V
  K := Unit
  w _ := (Fintype.card V:ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hp : (Fintype.card V:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp]
  P x _ := x
  R y := {y ()}
  U x := {x}
  W x g := {g x}
  decode _ _ := rfl
  action g := ⟨g,fun _ => ⟨rfl,rfl⟩⟩

def transport (S : Scheme V) (p : Prob V) :=
  ∑ i, S.w i * p.E (fun g => setChange (S.U i) (S.W i g) g)

def deficit (S : Scheme V) (t : ℝ) :=
  ∑ i, S.w i * max (t - ((S.U i).card:ℝ)) 0

def marginal (S : Scheme V) (x : V) := ∑ i, S.w i * bit (S.U i) x

theorem first_transport (hn : 0 < Fintype.card V) (p : Prob V) :
    (first hn).transport p = 0 := by
  have h (g : Perm V) (x : V) : setChange {x} {g x} g = 0 := by
    simp [setChange,bit,g.injective.eq_iff]
  simp [transport,first,h,Prob.E]

theorem first_marginal (hn : 0 < Fintype.card V) (x : V) :
    (first hn).marginal x = (Fintype.card V:ℝ)⁻¹ := by
  simp [marginal,first,bit,mul_ite]
  exact fun h => (h (mem_univ _)).elim

end Scheme
end
end Four

end

-- ScaleOps.lean
section

/-! # The deterministic parts of the two operations on sets

An expansion uses the union of two neighborhoods. A discrepancy of
membership at a vertex costs at least one unit of discrepancy in one
of the two incoming counts.
-/
namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def expandSet (U : Finset V) (A B : Finset (V × V)) : Finset V :=
  univ.filter fun x => 0 < incoming A U 1 x + incoming B U 1 x

theorem mem_expandSet (x : V) (U : Finset V) (A B : Finset (V × V)) :
    x ∈ expandSet U A B ↔ 0 < incoming A U 1 x + incoming B U 1 x := by simp [expandSet]

theorem expand_occupied (x : V) (U : Finset V) (A B : Finset (V × V)) :
    bit (expandSet U A B) x ≤ (incoming A U 1 x:ℝ) + incoming B U 1 x := by
  unfold bit
  split
  · rename_i h
    exact_mod_cast (show 1 ≤ incoming A U 1 x + incoming B U 1 x from (mem_expandSet _ _ _ _).mp h)
  · positivity

private lemma occupied_diff (a b c d : ℕ) :
    |(if 0 < a+b then (1:ℝ) else 0) - (if 0 < c+d then 1 else 0)| ≤
      |(a:ℝ)-c| + |(b:ℝ)-d| := by
  split_ifs with h k k
  · rw [sub_self,abs_zero]
    positivity
  · have hu : (1:ℝ) + (c+d) ≤ a+b := by exact_mod_cast (show 1+(c+d) ≤ a+b by omega)
    rw [sub_zero,abs_one]
    linarith only [hu,le_abs_self ((a:ℝ)-c),le_abs_self ((b:ℝ)-d)]
  · have hu : (1:ℝ) + (a+b) ≤ c+d := by exact_mod_cast (show 1+(a+b) ≤ c+d by omega)
    rw [zero_sub,abs_neg,abs_one]
    linarith only [hu,neg_le_abs ((a:ℝ)-c),neg_le_abs ((b:ℝ)-d)]
  · rw [sub_self,abs_zero]
    positivity

theorem change_expandSet (A B C R : Finset (V × V)) (U W : Finset V)
    (g : Perm V) {D : ℝ} (hc : rowBound C D) (hr : rowBound R D) :
    setChange (expandSet U A B) (expandSet W C R) g ≤
      ((∑ z ∈ U, rowChange A C g z) + D * setChange U W g) +
      ((∑ z ∈ U, rowChange B R g z) + D * setChange U W g) := by
  have single (F G : Finset (V × V)) (hg : rowBound G D) :
      (∑ x, |(incoming F U 1 x:ℝ)-incoming G W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange F G g z) + D * setChange U W g := by
    have hz (z : V) : rowChange F F 1 z = 0 := by simp [rowChange]
    simpa only [hz,sum_const_zero,zero_add] using change_counts F F G U W 1 g hg
  refine le_trans ?_ (add_le_add (single A C hc) (single B R hr))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [bit,mem_expandSet]
  exact occupied_diff _ _ _ _

end
end Four

end

-- ScaleMeans.lean
section

/-! # One or two independent draws from a finite set of labels -/

namespace Four.Scale
open Finset Five Law
noncomputable section
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

def drawOne (w : I → ℝ) (p : I × J) := w p.1 * (Fintype.card J:ℝ)⁻¹

def drawTwo (w : I → ℝ) (p : I × J × J) := w p.1 * ((Fintype.card J:ℝ)⁻¹)^2

lemma drawOne_eq (w : I → ℝ) (F : I → J → ℝ) :
    (∑ p : I × J, drawOne w p * F p.1 p.2) =
      (Fintype.card J:ℝ)⁻¹ * ∑ j, ∑ i, w i * F i j := by
  rw [Fintype.sum_prod_type,sum_comm (f := fun j i => w i * F i j),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawOne]
  rw [← mul_sum,← mul_sum]
  ring

lemma drawTwo_eq (w : I → ℝ) (F : I → J → ℝ) (hj : 0 < Fintype.card J) :
    (∑ p : I × J × J, drawTwo w p * (F p.1 p.2.1 + F p.1 p.2.2)) =
      2*((Fintype.card J:ℝ)⁻¹ * ∑ j, ∑ i, w i * F i j) := by
  rw [Fintype.sum_prod_type,sum_comm (f := fun j i => w i * F i j),mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawTwo]
  rw [← mul_sum,← mul_sum,Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have hj' : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  field_simp
  ring

theorem drawOne_total (w : I → ℝ) (ht : ∑ i, w i = 1) (hj : 0 < Fintype.card J) :
    ∑ p : I × J, drawOne w p = 1 := by
  have hj' : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  simpa only [mul_one,ht,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ hj'.ne'] using
    drawOne_eq w (fun _ (_j : J) => 1)

theorem drawTwo_total (w : I → ℝ) (ht : ∑ i, w i = 1) (hj : 0 < Fintype.card J) :
    ∑ p : I × J × J, drawTwo w p = 1 := by
  have hj' : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr hj
  have hh := drawTwo_eq w (fun _ _ => 1) hj
  simp only [mul_one,ht,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ hj'.ne',
    mul_add,sum_add_distrib] at hh
  linarith only [hh]

theorem mean_mask {r : ℝ} (w : I → ℝ) (U : I → Finset V)
    (hm : ∀ x, ∑ i, w i * bit (U i) x ≤ r) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, w i * ∑ x ∈ U i, f x) ≤ r * ∑ x, f x := by
  have he (i : I) : (∑ x ∈ U i, f x) = ∑ x, bit (U i) x * f x := by
    unfold bit
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (hf x)

theorem mean_E (w : I → ℝ) (ρ : Prob V) (f : I → Equiv.Perm V → ℝ) :
    (∑ i, w i * ρ.E (f i)) = ρ.E (fun g => ∑ i, w i * f i g) := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma E_mono (ρ : Prob V) {f h : Equiv.Perm V → ℝ} (hf : ∀ g, f g ≤ h g) :
    ρ.E f ≤ ρ.E h := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hf g) (ρ.nonneg g)

lemma E_add (ρ : Prob V) (f h : Equiv.Perm V → ℝ) :
    ρ.E (fun g => f g + h g) = ρ.E f + ρ.E h := by
  simp only [Prob.E,mul_add,sum_add_distrib]

end
end Four.Scale

end

-- ScaleExpand.lean
section

/-! # Propagating inclusion probabilities and equivariance under expansion -/

namespace Four.Scale
open Finset Law Five LowDegree Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {D r η a : ℝ}

def expandU (U : I → Finset V) (A : Tuple V 5 → Finset (V × V))
    (p : I × Tuple V 5 × Tuple V 5) : Finset V :=
  expandSet (U p.1) (A p.2.1) (A p.2.2)

def expandW (W : I → Perm V → Finset V) (A : Tuple V 5 → Finset (V × V))
    (p : I × Tuple V 5 × Tuple V 5) (g : Perm V) : Finset V :=
  expandSet (W p.1 g) (A (onTuple 5 g p.2.1)) (A (onTuple 5 g p.2.2))

variable (w : I → ℝ) (U : I → Finset V) (W : I → Perm V → Finset V)
  (A : Tuple V 5 → Finset (V × V))

end
end Four.Scale

end

-- ScaleIntersect.lean
section

/-! # Propagating inclusion probabilities and equivariance under intersection -/

namespace Four.Scale
open Finset Law Five LowDegree Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {q r η a : ℝ}

def interU (U : I → Finset V) (D : Tuple V 6 → Finset V)
    (p : I × Tuple V 6) : Finset V := U p.1 ∩ D p.2

def interW (W : I → Perm V → Finset V) (D : Tuple V 6 → Finset V)
    (p : I × Tuple V 6) (g : Perm V) : Finset V :=
  W p.1 g ∩ D (onTuple 6 g p.2)

variable (w : I → ℝ) (U : I → Finset V) (W : I → Perm V → Finset V)
    (D : Tuple V 6 → Finset V)

end
end Four.Scale

end

-- SetOperations.lean
section

/-! # Append new, independent labels to the current sampling scheme -/
namespace Four.Scheme
open Finset Equiv LowDegree Law Scale Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def expand (S : Scheme V) (A : Family V) (hn : 0 < Fintype.card (Tuple V 5)) : Scheme V where
  I := S.I × Tuple V 5 × Tuple V 5
  K := S.K ⊕ Fin 5 ⊕ Fin 5
  w := drawTwo S.w
  nn p := mul_nonneg (S.nn p.1) (sq_nonneg _)
  total := drawTwo_total S.w S.total hn
  P p := Sum.elim (S.P p.1) (Sum.elim p.2.1 p.2.2)
  R Y := expandSet (S.R (Y ∘ Sum.inl))
    (lookupGraph A (Y ∘ Sum.inr ∘ Sum.inl)) (lookupGraph A (Y ∘ Sum.inr ∘ Sum.inr))
  U := expandU S.U A
  W := expandW S.W A
  decode p g := by
    change expandSet (S.W p.1 g) (A (onTuple 5 g p.2.1)) (A (onTuple 5 g p.2.2)) =
      expandSet (S.R (g ∘ S.P p.1)) (lookupGraph A (g ∘ p.2.1)) (lookupGraph A (g ∘ p.2.2))
    rw [S.decode,lookup_image,lookup_image]
  action g := by
    obtain ⟨e,he⟩ := S.action g
    refine ⟨e.prodCongr ((onTuple 5 g).prodCongr (onTuple 5 g)),fun p => ?_⟩
    constructor
    · unfold drawTwo
      exact congrArg (fun c => c * ((Fintype.card (Tuple V 5):ℝ)⁻¹)^2) (he p.1).1
    · unfold expandW
      rw [(he p.1).2]
      rfl

def lookupSet (D : Tuple V 6 → Finset V) (Z : Fin 6 → V) : Finset V :=
  if h : Function.Injective Z then D ⟨Z,h⟩ else ∅

omit [Fintype V] in
lemma lookupSet_image (D : Tuple V 6 → Finset V) (Z : Tuple V 6) (g : Perm V) :
    lookupSet D (g ∘ Z) = D (onTuple 6 g Z) := by
  unfold lookupSet
  rw [dif_pos (g.injective.comp Z.injective)]
  rfl

def inter (S : Scheme V) (D : Tuple V 6 → Finset V)
    (hn : 0 < Fintype.card (Tuple V 6)) : Scheme V where
  I := S.I × Tuple V 6
  K := S.K ⊕ Fin 6
  w := drawOne S.w
  nn p := mul_nonneg (S.nn p.1) (by positivity)
  total := drawOne_total S.w S.total hn
  P p := Sum.elim (S.P p.1) p.2
  R Y := S.R (Y ∘ Sum.inl) ∩ lookupSet D (Y ∘ Sum.inr)
  U := interU S.U D
  W := interW S.W D
  decode p g := by
    change S.W p.1 g ∩ D (onTuple 6 g p.2) =
      S.R (g ∘ S.P p.1) ∩ lookupSet D (g ∘ p.2)
    rw [S.decode,lookupSet_image]
  action g := by
    obtain ⟨e,he⟩ := S.action g
    refine ⟨e.prodCongr (onTuple 6 g),fun p => ?_⟩
    constructor
    · unfold drawOne
      exact congrArg (fun c => c * (Fintype.card (Tuple V 6):ℝ)⁻¹) (he p.1).1
    · unfold interW
      rw [(he p.1).2]
      rfl

end
end Four.Scheme

end

-- MoveDeficit.lean
section

/-! # Moving the current set before the next random operation

The set decoded from the moved labels has the original distribution.
Replace it by the permutation image of the set. This makes estimates
for a fixed set under a nearly uniform permutation applicable.
-/
namespace Four
open Finset Law Equiv Five LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma change_nn (U W : Finset V) (g : Perm V) : 0 ≤ setChange U W g :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem deficit_diff (U W : Finset V) (t : ℝ) :
    max (t - (W.card:ℝ)) 0 ≤ max (t - (U.card:ℝ)) 0 + setChange U W 1 := by
  have he (S : Finset V) : (∑ x, bit S x) = (S.card:ℝ) := by
    unfold bit
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  have hc : (U.card:ℝ) - W.card ≤ setChange U W 1 := by
    rw [← he,← he,← sum_sub_distrib]
    exact sum_le_sum fun x _ => le_abs_self _
  exact max_le (by linarith only [hc,le_max_left (t - (U.card:ℝ)) 0])
    (add_nonneg (le_max_right _ _) (change_nn _ _ _))

theorem change_map (U W : Finset V) (g : Perm V) :
    setChange (U.map g.toEmbedding) W 1 = setChange U W g := by
  unfold setChange
  rw [← Equiv.sum_comp g (fun x => |bit (U.map g.toEmbedding) x - bit W ((1:Perm V) x)|)]
  refine sum_congr rfl fun x _ => ?_
  have hx : g x ∈ U.map g.toEmbedding ↔ x ∈ U := by
    change g.toEmbedding x ∈ U.map g.toEmbedding ↔ x ∈ U
    simp
  simp only [bit,hx,Perm.one_apply]
  rfl

theorem expand_diff (U W : Finset V) (A B : Finset (V × V)) (g : Perm V)
    (t : ℝ) {D : ℝ} (ha : rowBound A D) (hb : rowBound B D) :
    max (t - ((expandSet W A B).card:ℝ)) 0 ≤
      max (t - ((expandSet (U.map g.toEmbedding) A B).card:ℝ)) 0 + 2*D*setChange U W g := by
  refine (deficit_diff _ _ t).trans (add_le_add le_rfl ?_)
  have h := change_expandSet A B A B (U.map g.toEmbedding) W 1 ha hb
  have he (C : Finset (V × V)) (z : V) : rowChange C C 1 z = 0 := by
    simp [rowChange]
  simp only [he,sum_const_zero,zero_add,change_map] at h
  linarith only [h]

end
end Four

end

-- OperationRisk.lean
section

/-! # The expected deficit after appending new labels -/
namespace Four
open Finset Equiv Law Five LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def interRisk (D : Tuple V 6 → Finset V) (t : ℝ) (U : Finset V) :=
  (Fintype.card (Tuple V 6):ℝ)⁻¹ * ∑ Z, max (t - ((U ∩ D Z).card:ℝ)) 0

def expandRisk (A : Family V) (t : ℝ) (U : Finset V) :=
  ((Fintype.card (Tuple V 5):ℝ)⁻¹)^2 *
    ∑ Z, ∑ Y, max (t - ((expandSet U (A Z) (A Y)).card:ℝ)) 0

end
end Four

end

-- TestBudget.lean
section

/-! # Explicit label and error budgets

Choose s proportional to log n. Even after multiplying the one-test
error by s, the available power of log n absorbs all constants.
-/
namespace Four
open Real

noncomputable def repetitions (L : ℝ) : ℕ := ⌈4*10^95*L⌉₊

end Four

end

-- ScalePacking.lean
section

/-!
# Packing the target sizes in the proof of Lemma 4

All the sizes encountered, including those produced by different
operations, are separated by a ratio of at least 16/9. Summing charges
in increasing order of size gives three telescoping estimates.
-/
namespace Four.Scale
open Finset Real
noncomputable section

def B : ℝ := 1000000000000

def Apart (x y : ℝ) : Prop := 16*x ≤ 9*y ∨ 16*y ≤ 9*x

def Packed (A : Finset ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Apart x y

def charge (n x : ℝ) : ℝ := 20*x/n + if B ≤ x then 3/√x else 0

variable {n : ℝ} {A : Finset ℝ}

end
end Four.Scale


end

-- ScaleTrace.lean
section

/-!
# The two operations on target sizes

A path keeps all previously visited targets as a finite set. Recording
one predecessor for each noninitial target proves that every new value
is separated from all older ones.
-/
namespace Four.Scale
open Finset Real
noncomputable section

inductive Reach (n d δ : ℝ) : ℕ → ℝ → ℝ → Prop
  | start : Reach n d δ 0 1 0
  | expand {i : ℕ} {t b : ℝ} :
      Reach n d δ i t b → t*d/n < 1/(2*B) →
      Reach n d δ (i+1) (2*d*t) (b + 10*δ + 20*(2*d*t)/n)
  | intersect {i : ℕ} {t b : ℝ} :
      Reach n d δ i t b → B < t*d/n →
      Reach n d δ (i+1) (t*d/n) (b + 10*δ + 3/√(t*d/n))

variable {n d δ t b x y r : ℝ} {i : ℕ} {A : Finset ℝ}

private def Link (n d x y : ℝ) : Prop := y = 2*d*x ∨ y = x*d/n

private structure Path (n d δ : ℝ) (i : ℕ) (t b : ℝ) (A : Finset ℝ) : Prop where
  here : t ∈ A
  count : A.card = i+1
  box : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n/B
  packed : Packed A
  prev : ∀ y ∈ A, y = 1 ∨ ∃ x ∈ A, x ≠ t ∧ Link n d x y
  paid : b ≤ (i:ℝ)*(10*δ) + ∑ x ∈ A, charge n x

end
end Four.Scale

end

-- TrimFamily.lean
section

/-!
# Numerical data of the graph and completion families

Graph labels and completion labels are independent, each uniformly
distributed on the corresponding set of injective tuples.
-/
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V]

structure FamilyChange (A : Family V) (D : Tuple V 6 → Finset V) (ρ : Prob V)
    (d ε : ℝ) : Prop where
  edges : ∑ z, rowMean A ρ z ≤ ε*(Fintype.card V:ℝ)*d
  points : (Fintype.card (Tuple V 6):ℝ)⁻¹ *
    ∑ W, ρ.E (fun g => setChange (D W) (D (onTuple 6 g W)) g) ≤ ε*d

structure RegularFamily (A : Family V) (D : Tuple V 6 → Finset V) (σ ν : Prob V)
    (d a ε : ℝ) : Prop where
  lower : 16/9 ≤ 2*d
  upper : d ≤ (Fintype.card V:ℝ)
  cap_pos : 1 ≤ (1+a)*d
  cap_upper : (1+a)*d ≤ 0.52*((Fintype.card V:ℝ)-1)
  loopless : ∀ Z x, (x,x) ∉ A Z
  row : ∀ Z, rowBound (A Z) ((1+a)*d)
  indegree : ∀ Z x, ((univ.filter (fun z => (z,x) ∈ A Z)).card:ℝ) ≤ (1+a)*d
  column : ∀ Z x, ∑ z, bit (A Z) (z,x) ≤ (1+a)*d
  size : ∀ W, ((D W).card:ℝ) ≤ (1+a)*d
  mean_row : ∀ x, (Fintype.card (Tuple V 5):ℝ)⁻¹ * (∑ Z, ∑ y, bit (A Z) (x,y)) ≤ (1+a)*d
  mean_column : ∀ x, (Fintype.card (Tuple V 5):ℝ)⁻¹ * (∑ Z, ∑ y, bit (A Z) (y,x)) ≤ (1+a)*d
  pair : ∀ x y, (Fintype.card (Tuple V 5):ℝ)⁻¹ * (∑ Z, bit (A Z) (x,y)) ≤
    (1+a)*d / ((Fintype.card V:ℝ)-1)
  incidence : ∀ x, (Fintype.card (Tuple V 6):ℝ)⁻¹ * (∑ W, bit (D W) x) ≤
    (1+a)*d / Fintype.card V
  edges : (1-ε)*((Fintype.card V:ℝ)-5)*d ≤
    (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, ((A Z).card:ℝ)
  points : (1-ε)*d ≤ (Fintype.card (Tuple V 6):ℝ)⁻¹ * ∑ W, ((D W).card:ℝ)
  sigma : FamilyChange A D σ d ε
  nu : FamilyChange A D ν d ε

end Four

end

-- SetPrice.lean
section

/-! # Choosing the starting set for all the tests -/
namespace Four
open Finset Law Five LowDegree
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d t : ℝ}

def eta (n : ℕ) : ℝ := Real.log n ^ (-35:ℝ)
def slack (n : ℕ) : ℝ := Real.log n ^ (-10:ℝ)

end
end Four

end

-- SetRates.lean
section

/-! # Induction bounds for the random set determined by the labels -/
namespace Four
open Finset Equiv Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def pointRate (n i : ℕ) (t : ℝ) := (1+slack n)^i*t/(n:ℝ)
def lossRate (n i : ℕ) (t : ℝ) := (i:ℝ)*eta n*(1+slack n)^i*t

structure Built (S : Scheme V) (σ ν : Prob V) (i : ℕ) (t b : ℝ) : Prop where
  labels : Fintype.card S.K ≤ 1 + 10*i
  point : ∀ x, S.marginal x ≤ pointRate (Fintype.card V) i t
  source : S.transport σ ≤ lossRate (Fintype.card V) i t
  target : S.transport ν ≤ lossRate (Fintype.card V) i t
  deficit : S.deficit t ≤ b*t

variable {n i : ℕ} {t d : ℝ}

end
end Four

end

-- SetRisk.lean
section

/-! # The two deficit recurrences

The estimates for fixed sets are the two only probabilistic inputs.
Changing the current set costs at most two units of the slack at each step.
-/
namespace Four
open Finset Law Equiv LowDegree Five Scale
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Scheme V}
    {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d t b : ℝ}

def ExpansionEstimate (A : Family V) (σ : Prob V) (d t : ℝ) : Prop :=
  ∀ U : Finset V, σ.E (fun g => expandRisk A (2*d*t) (U.map g.toEmbedding)) ≤
    2*d*max (t-U.card) 0 +
      (8*slack (Fintype.card V) + 20*(2*d*t)/(Fintype.card V:ℝ))*(2*d*t)

def IntersectionEstimate (D : Tuple V 6 → Finset V) (σ : Prob V) (d t : ℝ) : Prop :=
  let n : ℝ := Fintype.card V
  ∀ U : Finset V, σ.E (fun g => interRisk D (t*d/n) (U.map g.toEmbedding)) ≤
    d/n*max (t-U.card) 0 + (8*slack (Fintype.card V) + 3/Real.sqrt (t*d/n))*(t*d/n)

end
end Four

end
