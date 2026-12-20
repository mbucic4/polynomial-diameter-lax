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

theorem mean_size (S : Scheme V) {r : ℝ} (hr : ∀ x, S.marginal x ≤ r) :
    (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ r * Fintype.card V := by
  have h := weighted_rows S.w S.U hr (fun _ => 1) (fun _ => zero_le_one)
  simpa using h

theorem first_transport (hn : 0 < Fintype.card V) (p : Prob V) :
    (first hn).transport p = 0 := by
  have h (g : Perm V) (x : V) : setChange {x} {g x} g = 0 := by
    simp [setChange,bit,g.injective.eq_iff]
  simp [transport,first,h,Prob.E]

theorem first_marginal (hn : 0 < Fintype.card V) (x : V) :
    (first hn).marginal x = (Fintype.card V:ℝ)⁻¹ := by
  simp [marginal,first,bit,mul_ite]
  exact fun h => (h (mem_univ _)).elim

omit [DecidableEq V] in
theorem first_deficit (hn : 0 < Fintype.card V) : (first hn).deficit 1 = 0 := by
  simp [deficit,first]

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

theorem change_inter (U S W T : Finset V) (g : Perm V) :
    setChange (U ∩ S) (W ∩ T) g ≤
      (∑ z, bit U z * |bit S z - bit T (g z)|) +
      ∑ z, |bit U z - bit W (g z)| * bit T (g z) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hu : z ∈ U <;> by_cases hs : z ∈ S <;> by_cases hw : g z ∈ W <;>
    by_cases ht : g z ∈ T <;> norm_num [bit,hu,hs,hw,ht]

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

lemma expand_point (hn : 0 < Fintype.card (Tuple V 5)) (hw : ∀ i, 0 ≤ w i)
    (hr : 0 ≤ r) (hm : ∀ x, (∑ i, w i * bit (U i) x) ≤ r)
    (hd : ∀ Z x, (∑ z, bit (A Z) (z,x)) ≤ D) (x : V) :
    (∑ p, drawTwo w p * bit (expandU U A p) x) ≤ 2*(r*D) := by
  let F (i : I) (Z : Tuple V 5) : ℝ := incoming (A Z) (U i) 1 x
  have hs (Z : Tuple V 5) : (∑ i, w i * F i Z) ≤ r * D := by
    have he (i : I) : F i Z = ∑ z ∈ U i, bit (A Z) (z,x) := by
      simp only [F,incoming,Perm.one_apply,Nat.cast_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases hx : (z,x) ∈ A Z <;> simp [bit,hx]
    simp_rw [he]
    refine (mean_mask w U hm _ (fun z => ?_)).trans (mul_le_mul_of_nonneg_left (hd Z x) hr)
    unfold bit
    split <;> norm_num
  refine le_trans (b := ∑ p : I × Tuple V 5 × Tuple V 5, drawTwo w p *
    (F p.1 p.2.1 + F p.1 p.2.2)) ?_ ?_
  · refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (expand_occupied _ _ _ _) ?_
    exact mul_nonneg (hw _) (sq_nonneg _)
  · rw [drawTwo_eq w F hn]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun Z _ => hs Z)
      (by positivity : 0 ≤ (Fintype.card (Tuple V 5):ℝ)⁻¹)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀
      (Nat.cast_pos.mpr hn : (0:ℝ) < Fintype.card (Tuple V 5)).ne',one_mul]

private lemma row_error (ρ : Prob V) (hD : 0 ≤ D)
    (hm : ∀ x, (∑ i, w i * bit (U i) x) ≤ r)
    (he : (∑ i, w i * ρ.E (fun g => setChange (U i) (W i g) g)) ≤ η)
    (Z : Tuple V 5) :
    (∑ i, w i * ρ.E (fun g => (∑ z ∈ U i, rowChange (A Z) (A (onTuple 5 g Z)) g z) +
      D * setChange (U i) (W i g) g)) ≤
    r * ρ.E (fun g => ∑ z, rowChange (A Z) (A (onTuple 5 g Z)) g z) + D*η := by
  simp only [E_add,Prob.E_mul,mul_add,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [mean_E w ρ (fun i g => ∑ z ∈ U i, rowChange (A Z) (A (onTuple 5 g Z)) g z),
      ← Prob.E_mul]
    refine E_mono ρ fun g => ?_
    exact mean_mask w U hm _ (fun z => sum_nonneg fun _ _ => abs_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he hD)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem expand_change (ρ : Prob V) (hn : 0 < Fintype.card (Tuple V 5))
    (hw : ∀ i, 0 ≤ w i) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hm : ∀ x, (∑ i, w i * bit (U i) x) ≤ r)
    (he : (∑ i, w i * ρ.E (fun g => setChange (U i) (W i g) g)) ≤ η)
    (hd : ∀ Z, rowBound (A Z) D)
    (ha : (Fintype.card (Tuple V 5):ℝ)⁻¹ *
      (∑ Z, ρ.E (fun g => ∑ z, rowChange (A Z) (A (onTuple 5 g Z)) g z)) ≤ a) :
    (∑ p, drawTwo w p * ρ.E (fun g => setChange (expandU U A p) (expandW W A p g) g)) ≤
      2 * (r*a + D*η) := by
  let F (i : I) (Z : Tuple V 5) := ρ.E (fun g =>
    (∑ z ∈ U i, rowChange (A Z) (A (onTuple 5 g Z)) g z) + D * setChange (U i) (W i g) g)
  refine le_trans (b := ∑ p : I × Tuple V 5 × Tuple V 5, drawTwo w p *
    (F p.1 p.2.1 + F p.1 p.2.2)) ?_ ?_
  · refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _) (sq_nonneg _))
    unfold F
    rw [← E_add]
    exact E_mono ρ fun g => change_expandSet _ _ _ _ _ _ _ (hd _) (hd _)
  · rw [drawTwo_eq w F hn]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hc : 0 < (Fintype.card (Tuple V 5):ℝ) := Nat.cast_pos.mpr hn
    have hs := sum_le_sum (s := univ) fun Z _ => row_error w U W A ρ hD hm he Z
    refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc.le)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_add,
      ← mul_assoc _ (Fintype.card (Tuple V 5):ℝ),inv_mul_cancel₀ hc.ne',one_mul,mul_left_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ha hr) _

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

theorem inter_point (hr : 0 ≤ r)
    (hm : ∀ x, (∑ i, w i * bit (U i) x) ≤ r)
    (hd : ∀ x, (Fintype.card (Tuple V 6):ℝ)⁻¹ * (∑ Z, bit (D Z) x) ≤ q) (x : V) :
    (∑ p, drawOne w p * bit (interU U D p) x) ≤ r * q := by
  let F (i : I) (Z : Tuple V 6) := bit (U i) x * bit (D Z) x
  have he (p : I × Tuple V 6) : bit (interU U D p) x = F p.1 p.2 := by
    by_cases hx : x ∈ U p.1 <;> simp [F,interU,bit,hx]
  have hf (Z : Tuple V 6) :
      (∑ i, w i * F i Z) = (∑ i, w i * bit (U i) x) * bit (D Z) x := by
    unfold F
    simp only [← mul_assoc,← sum_mul]
  simp_rw [he]
  rw [drawOne_eq w F]
  simp_rw [hf]
  rw [← mul_sum,mul_left_comm]
  refine mul_le_mul (hm x) (hd x) ?_ hr
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by unfold bit; split <;> norm_num)

private lemma unweighted_E {J : Type*} [Fintype J] (ρ : Prob V) (f : J → Perm V → ℝ) :
    (∑ j, ρ.E (f j)) = ρ.E (fun g => ∑ j, f j g) := by
  simpa only [one_mul] using mean_E (fun _ => 1) ρ f

private lemma error_graph (ρ : Prob V) (hr : 0 ≤ r)
    (hm : ∀ x, (∑ i, w i * bit (U i) x) ≤ r)
    (ha : (Fintype.card (Tuple V 6):ℝ)⁻¹ *
      (∑ Z, ρ.E (fun g => setChange (D Z) (D (onTuple 6 g Z)) g)) ≤ a) :
    (Fintype.card (Tuple V 6):ℝ)⁻¹ *
      (∑ Z, ∑ i, w i * ρ.E (fun g => ∑ x, bit (U i) x *
        |bit (D Z) x - bit (D (onTuple 6 g Z)) (g x)|)) ≤ r*a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hr)
  rw [mul_left_comm r]
  conv_rhs => arg 2; rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun Z _ => ?_) (by positivity)
  rw [mean_E w ρ (fun i g => ∑ x, bit (U i) x *
      |bit (D Z) x - bit (D (onTuple 6 g Z)) (g x)|),← Prob.E_mul]
  refine E_mono ρ fun g => ?_
  simp only [setChange,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (abs_nonneg _)

private lemma error_set (ρ : Prob V) (hw : ∀ i, 0 ≤ w i) (hq : 0 ≤ q)
    (he : (∑ i, w i * ρ.E (fun g => setChange (U i) (W i g) g)) ≤ η)
    (hd : ∀ x, (Fintype.card (Tuple V 6):ℝ)⁻¹ * (∑ Z, bit (D Z) x) ≤ q) :
    (Fintype.card (Tuple V 6):ℝ)⁻¹ *
      (∑ Z, ∑ i, w i * ρ.E (fun g => ∑ x, |bit (U i) x - bit (W i g) (g x)| *
        bit (D (onTuple 6 g Z)) (g x))) ≤ q*η := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hq)
  rw [sum_comm,mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,mul_left_comm,mul_left_comm q]
  refine mul_le_mul_of_nonneg_left ?_ (hw _)
  rw [unweighted_E ρ (fun Z g => ∑ x, |bit (U i) x - bit (W i g) (g x)| *
    bit (D (onTuple 6 g Z)) (g x)),← Prob.E_mul,← Prob.E_mul]
  refine E_mono ρ fun g => ?_
  rw [sum_comm,mul_sum,setChange,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,Equiv.sum_comp (onTuple 6 g) (fun Z => bit (D Z) (g x)),mul_left_comm,mul_comm q]
  exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)

theorem inter_change (ρ : Prob V) (hw : ∀ i, 0 ≤ w i) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hm : ∀ x, (∑ i, w i * bit (U i) x) ≤ r)
    (he : (∑ i, w i * ρ.E (fun g => setChange (U i) (W i g) g)) ≤ η)
    (hd : ∀ x, (Fintype.card (Tuple V 6):ℝ)⁻¹ * (∑ Z, bit (D Z) x) ≤ q)
    (ha : (Fintype.card (Tuple V 6):ℝ)⁻¹ *
      (∑ Z, ρ.E (fun g => setChange (D Z) (D (onTuple 6 g Z)) g)) ≤ a) :
    (∑ p, drawOne w p * ρ.E (fun g => setChange (interU U D p) (interW W D p g) g)) ≤
      r*a + q*η := by
  let F (i : I) (Z : Tuple V 6) :=
    ρ.E (fun g => (∑ x, bit (U i) x * |bit (D Z) x - bit (D (onTuple 6 g Z)) (g x)|) +
      ∑ x, |bit (U i) x - bit (W i g) (g x)| * bit (D (onTuple 6 g Z)) (g x))
  refine le_trans (b := ∑ p : I × Tuple V 6, drawOne w p * F p.1 p.2) ?_ ?_
  · refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _) (by positivity))
    exact E_mono ρ fun g => change_inter _ _ _ _ _
  · rw [drawOne_eq w F]
    simp only [F,E_add,mul_add,sum_add_distrib]
    exact add_le_add (error_graph w U D ρ hr hm ha) (error_set w U W D ρ hw hq he hd)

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

lemma expand_labels (S : Scheme V) (A : Family V) (hn : 0 < Fintype.card (Tuple V 5)) :
    Fintype.card (S.expand A hn).K = Fintype.card S.K + 10 := by
  change Fintype.card (S.K ⊕ Fin 5 ⊕ Fin 5) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]

lemma inter_labels (S : Scheme V) (D : Tuple V 6 → Finset V) (hn : 0 < Fintype.card (Tuple V 6)) :
    Fintype.card (S.inter D hn).K = Fintype.card S.K + 6 := by
  change Fintype.card (S.K ⊕ Fin 6) = _
  rw [Fintype.card_sum,Fintype.card_fin]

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

theorem transport_deficit (S : Scheme V) (p : Prob V) (f : Finset V → ℝ)
    (t r e K : ℝ)
    (hlip : ∀ U W : Finset V, ∀ g : Perm V,
      f W ≤ f (U.map g.toEmbedding) + K * setChange U W g)
    (hb : ∀ U : Finset V,
      p.E (fun g => f (U.map g.toEmbedding)) ≤ r * max (t - (U.card:ℝ)) 0 + e) :
    ∑ i, S.w i * f (S.U i) ≤ r * S.deficit t + e + K * S.transport p := by
  have hsame : (∑ i, S.w i * p.E (fun g => f (S.W i g))) = ∑ i, S.w i * f (S.U i) := by
    rw [Scale.mean_E S.w p (fun i g => f (S.W i g))]
    simp_rw [S.distribution]
    exact p.E_const _
  have hi (i : S.I) : p.E (fun g => f (S.W i g)) ≤
      r * max (t - ((S.U i).card:ℝ)) 0 + e +
        K * p.E (fun g => setChange (S.U i) (S.W i g) g) := by
    refine (Scale.E_mono p fun g => hlip (S.U i) (S.W i g) g).trans ?_
    rw [Scale.E_add,Prob.E_mul]
    exact add_le_add (hb _) le_rfl
  rw [← hsame]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (S.nn i)).trans_eq ?_
  unfold Scheme.deficit Scheme.transport
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul,S.total,one_mul,mul_sum,mul_sum]
  exact congrArg₂ (· + ·) (congrArg (· + e) (sum_congr rfl fun i _ => mul_left_comm _ _ _))
    (sum_congr rfl fun i _ => mul_left_comm _ _ _)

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

lemma inter_risk (D : Tuple V 6 → Finset V) (t q : ℝ)
    (hd : ∀ x, (Fintype.card (Tuple V 6):ℝ)⁻¹ * (∑ Z, bit (D Z) x) ≤ q)
    (U W : Finset V) (g : Perm V) :
    interRisk D t W ≤ interRisk D t (U.map g.toEmbedding) + q * setChange U W g := by
  let T := U.map g.toEmbedding
  let c (x : V) := |bit T x - bit W x|
  let r := (Fintype.card (Tuple V 6):ℝ)⁻¹
  have h (Z : Tuple V 6) :
      max (t - ((W ∩ D Z).card:ℝ)) 0 ≤ max (t - ((T ∩ D Z).card:ℝ)) 0 +
        ∑ x, c x * bit (D Z) x := by
    refine (deficit_diff _ _ t).trans (add_le_add le_rfl ?_)
    simpa only [c,Perm.one_apply,sub_self,abs_zero,mul_zero,sum_const_zero,zero_add] using
      change_inter T (D Z) W (D Z) 1
  have hh := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun Z _ => h Z)
    (by unfold r; positivity : 0 ≤ r)
  rw [sum_add_distrib,mul_add] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [← change_map,sum_comm]
  change r * (∑ x, ∑ Z, c x * bit (D Z) x) ≤ q * ∑ x, c x
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,mul_left_comm,mul_comm q]
  exact mul_le_mul_of_nonneg_left (hd x) (abs_nonneg _)

lemma expand_risk (A : Family V) (t D : ℝ)
    (hn : 0 < Fintype.card (Tuple V 5)) (hd : ∀ Z, rowBound (A Z) D)
    (U W : Finset V) (g : Perm V) :
    expandRisk A t W ≤ expandRisk A t (U.map g.toEmbedding) + 2*D*setChange U W g := by
  let k : ℝ := Fintype.card (Tuple V 5)
  have hk : 0 < k := Nat.cast_pos.mpr hn
  have h := sum_le_sum (s := univ) fun Z _ =>
    sum_le_sum (s := univ) fun Y _ => expand_diff U W (A Z) (A Y) g t (hd Z) (hd Y)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_add]
  refine add_le_add le_rfl (le_of_eq ?_)
  change k⁻¹^2 * (k * (k * (2*D*setChange U W g))) = _
  field_simp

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

theorem repetitions_range {L : ℝ} (hL : 100000000 ≤ L) :
    4*L ≤ (1/10^95:ℝ)*(repetitions L:ℝ) ∧ (repetitions L:ℝ) ≤ 10^96 * L := by
  have hp : 0 ≤ L := by linarith only [hL]
  unfold repetitions
  constructor
  · rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) (Nat.le_ceil (4*10^95*L))
  · linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*10^95*L),hL]

theorem labels_bound {L : ℝ} {m : ℕ} (hL : 100000000 ≤ L) (hm : (m:ℝ) ≤ 41*L) :
    (m:ℝ) + (repetitions L:ℝ)*5 + 1 ≤ ((10^98:ℕ):ℝ)*L := by
  push_cast
  linarith only [hm,(repetitions_range hL).2,hL]

theorem error_budget {n L t d D : ℝ}
    (hn : 0 < n) (hL : 100000000 ≤ L) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hD : D ≤ 2*d) (hu : t*d ≤ 10^12*n) :
    (repetitions L:ℝ) * (2*t/n * (L^(-35:ℝ)*n*d) + 2*t/n * (L^(-35:ℝ)*n*d) +
      D * (8*L*L^(-35:ℝ)*t)) ≤ n/100 := by
  let ε := L^(-35:ℝ)
  have hpos : 0 < L := by linarith only [hL]
  have hε : 0 < ε := Real.rpow_pos_of_pos hpos _
  have hc : 20*10^96*10^12*100 ≤ L^33 := by
    exact (by norm_num : (20:ℝ)*10^96*10^12*100 ≤ 100000000^33).trans
      (pow_le_pow_left₀ (by norm_num) hL _)
  have ha : 20*10^96*10^12*100*L^2*ε ≤ 1 := by
    calc
      _ ≤ L^33*L^2*ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hε.le
      _ = 1 := by
        unfold ε
        rw [← pow_add,show (-35:ℝ) = -((35:ℕ):ℝ) by norm_num,Real.rpow_neg hpos.le,
          Real.rpow_natCast]
        exact mul_inv_cancel₀ (by positivity)
  have hbase : 2*t/n * (ε*n*d) + 2*t/n * (ε*n*d) +
      D * (8*L*ε*t) ≤ 20*L*ε*(10^12*n) := by
    have hx : 2*t/n * (ε*n*d) = 2*ε*(t*d) := by field_simp
    rw [hx]
    calc
      _ ≤ 2*ε*(t*d) + 2*ε*(t*d) + 2*d*(8*L*ε*t) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (by positivity))
      _ = (4+16*L)*ε*(t*d) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith only [hL] : 4+16*L ≤ 20*L) hε.le)
        hu (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (repetitions L))).trans ?_
  refine (mul_le_mul_of_nonneg_right (repetitions_range hL).2
    (by positivity : 0 ≤ 20*L*ε*(10^12*n))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha hn.le]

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

lemma B_pos : 0 < B := by norm_num [B]
lemma B_large : 16/9 ≤ B := by norm_num [B]

def Apart (x y : ℝ) : Prop := 16*x ≤ 9*y ∨ 16*y ≤ 9*x

def Packed (A : Finset ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Apart x y

def charge (n x : ℝ) : ℝ := 20*x/n + if B ≤ x then 3/√x else 0

variable {n : ℝ} {A : Finset ℝ}

/-- If the accumulated charge up through x would be at most f(x),
the two hypotheses on f propagate this bound to the next size y. -/
private lemma telescope (hp : Packed A) (hl : ∀ x ∈ A, 1 ≤ x)
    (w f : ℝ → ℝ) (hfirst : ∀ x ∈ A, w x ≤ f x)
    (hstep : ∀ x ∈ A, ∀ y ∈ A, 16*x ≤ 9*y → f x + w y ≤ f y) :
    A = ∅ ∨ ∃ x ∈ A, ∑ y ∈ A, w y ≤ f x := by
  induction A using Finset.induction_on_max with
  | empty => exact Or.inl rfl
  | insert y A hlt ih =>
    have hh := mem_insert_self y A
    have ha : y ∉ A := fun hm => (hlt y hm).false
    have hu : A ⊆ insert y A := subset_insert _ _
    refine Or.inr ⟨y,hh,?_⟩
    rw [sum_insert ha,add_comm]
    rcases ih (fun x hx z hz => hp x (hu hx) z (hu hz)) (fun x hx => hl x (hu hx))
      (fun x hx => hfirst x (hu hx))
      (fun x hx z hz => hstep x (hu hx) z (hu hz)) with h|⟨x,hx,hf⟩
    · rw [h,sum_empty,zero_add]
      exact hfirst y hh
    · have he := hlt x hx
      have hs : 16*x ≤ 9*y := by
        rcases hp x (hu hx) y hh he.ne with hu'|hu'
        · exact hu'
        · linarith only [hu',he,hl x (hu hx)]
      exact (add_le_add_left hf _).trans (hstep x (hu hx) y hh hs)

private lemma log_step (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : 16*x ≤ 9*y) : 1 + 4*log x + 1 ≤ 1 + 4*log y := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have h₁ : x/y ≤ 9/16 := (div_le_iff₀ hy').mpr (by linarith only [hs])
  have h₂ := log_le_sub_one_of_pos (div_pos hx' hy')
  rw [log_div hx'.ne' hy'.ne'] at h₂
  linarith only [h₁,h₂]

theorem packed_card (hn : B ≤ n) (hp : Packed A)
    (hb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n/B) : (A.card:ℝ) ≤ 1 + 4*log n := by
  have hn' : 1 ≤ n := by linarith only [B_large,hn]
  have hl : ∀ x ∈ A, 1 ≤ x := fun x hx => (hb x hx).1
  rcases telescope hp hl (fun _ => 1) (fun x => 1+4*log x)
    (fun x hx => by linarith only [log_nonneg (hl x hx)])
    (fun x hx y hy => log_step _ _ (hl x hx) (hl y hy)) with h|⟨x,hx,hf⟩
  · rw [h,card_empty,Nat.cast_zero]
    linarith only [log_nonneg hn']
  · simp only [sum_const,nsmul_eq_mul,mul_one] at hf
    have hx' : x ≤ n := (hb x hx).2.trans
      (div_le_self (by linarith only [hn']) (by linarith only [B_large]))
    linarith only [hf,log_le_log (zero_lt_one.trans_le (hl x hx)) hx']

private lemma intersection_step {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : 16*x ≤ 9*y) : 9/√x - 9/√y ≥ 3/√y := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hu : 4 * √x ≤ 3 * √y := by
    nlinarith only [sq_sqrt hx'.le,sq_sqrt hy'.le,hs,sqrt_nonneg x,sqrt_nonneg y]
  have h : 12/√y ≤ 9/√x :=
    (div_le_div_iff₀ (sqrt_pos.mpr hy') (sqrt_pos.mpr hx')).mpr (by linarith only [hu])
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

private lemma intersection_cost (hp : Packed A)
    (hl : ∀ x ∈ A, 1 ≤ x) :
    (∑ x ∈ A, if B ≤ x then 3/√x else 0) ≤ 12/√B := by
  rw [← sum_filter]
  let S := A.filter (B ≤ ·)
  have hm : S ⊆ A := filter_subset _ _
  have hp' : Packed S := fun x hx y hy => hp x (hm hx) y (hm hy)
  have hl' : ∀ x ∈ S, 1 ≤ x := fun x hx => hl x (hm hx)
  have hb (x : ℝ) (hx : x ∈ S) : 3/√x ≤ 12/√B - 9/√x := by
    have hu := sqrt_le_sqrt (mem_filter.mp hx).2
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 12) (sqrt_pos.mpr B_pos) hu
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hf (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (hs : 16*x ≤ 9*y) :
      12/√B - 9/√x + 3/√y ≤ 12/√B - 9/√y := by
    linarith only [intersection_step (hl' x hx) (hl' y hy) hs]
  change ∑ x ∈ S, 3/√x ≤ 12/√B
  rcases telescope hp' hl' (fun x => 3/√x) (fun x => 12/√B-9/√x) hb hf with h|⟨x,_,h⟩
  · rw [h,sum_empty]
    positivity
  · exact h.trans (sub_le_self _ (by positivity))

theorem packed_charge (hn : B ≤ n) (hp : Packed A)
    (hb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n/B) :
    (∑ x ∈ A, charge n x) ≤ 80/B + 12/√B := by
  have hn' : 0 < n := B_pos.trans_le hn
  have hl : ∀ x ∈ A, 1 ≤ x := fun x hx => (hb x hx).1
  unfold charge
  rw [sum_add_distrib,← sum_div,← mul_sum]
  refine add_le_add ?_ (intersection_cost hp hl)
  rcases telescope hp hl id (fun x => 4*x)
    (fun x hx => by change x ≤ 4*x; linarith only [hl x hx])
    (fun x _ y hy hs => by change 4*x+y ≤ 4*y; linarith only [hs,hl y hy]) with h|⟨x,hx,hf⟩
  · rw [h,sum_empty,mul_zero,zero_div]
    exact div_nonneg (by norm_num) B_pos.le
  · change ∑ y ∈ A, y ≤ 4*x at hf
    rw [div_le_iff₀ hn']
    linarith only [hf,(hb x hx).2,show 80/B*n = 80*(n/B) by ring]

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

lemma expand_box (hn : B ≤ n) (hd : 16/9 ≤ 2*d)
    (ht : 1 ≤ t) (hc : t*d/n < 1/(2*B)) : 16/9 ≤ 2*d*t ∧ 2*d*t ≤ n/B := by
  have hn' : 0 < n := B_pos.trans_le hn
  rw [div_lt_iff₀ hn'] at hc
  have he : 1/(2*B)*n = (n/B)/2 := by ring
  refine ⟨hd.trans (le_mul_of_one_le_right (by linarith only [hd]) ht),?_⟩
  linarith only [hc,he]

lemma intersect_box (hn : B ≤ n) (hd' : d ≤ n) (ht : 1 ≤ t) (ht' : t ≤ n/B)
    (hc : B < t*d/n) : 16/9 ≤ t*d/n ∧ t*d/n ≤ n/B := by
  have hn' : 0 < n := B_pos.trans_le hn
  exact ⟨B_large.trans hc.le, le_trans ((div_le_iff₀ hn').mpr
    (mul_le_mul_of_nonneg_left hd' (by linarith only [ht]))) ht'⟩

lemma Reach.bounds (h : Reach n d δ i t b) (hn : B ≤ n) (hd : 16/9 ≤ 2*d) (hd' : d ≤ n) :
    1 ≤ t ∧ t ≤ n/B := by
  induction h with
  | start => exact ⟨le_rfl,(one_le_div B_pos).mpr hn⟩
  | expand _ hc ih =>
    have hu := expand_box hn hd ih.1 hc
    exact ⟨by linarith only [hu.1],hu.2⟩
  | intersect _ hc ih =>
    have hu := intersect_box hn hd' ih.1 ih.2 hc
    exact ⟨by linarith only [hu.1],hu.2⟩

private def Link (n d x y : ℝ) : Prop := y = 2*d*x ∨ y = x*d/n

private lemma Apart.symm (h : Apart x y) : Apart y x := Or.symm h

private lemma Apart.neq (h : Apart x y) (hx : 1 ≤ x) : x ≠ y := by
  intro he
  subst y
  rcases h with h|h <;> linarith only [h,hx]

private lemma Apart.scale (h : Apart x y) (u : ℝ) (hu : 0 ≤ u) : Apart (u*x) (u*y) := by
  rcases h with h|h
  · exact Or.inl (by linarith only [mul_le_mul_of_nonneg_left h hu])
  · exact Or.inr (by linarith only [mul_le_mul_of_nonneg_left h hu])

private lemma apart_different (hn : B ≤ n) (hd : 16/9 ≤ 2*d)
    (hx : x ≤ n/B) (hy : 1 ≤ y) : Apart (x*d/n) (2*d*y) := by
  have hn' : 0 < n := B_pos.trans_le hn
  have hd' : 0 ≤ d := by linarith only [hd]
  have hx' := hx.trans (div_le_self hn'.le (by linarith only [B_large]))
  have hx'' : x*d/n ≤ d := (div_le_iff₀ hn').mpr
    (by linarith only [mul_le_mul_of_nonneg_right hx' hd'])
  exact Or.inl (by linarith only [hx'',hd',le_mul_of_one_le_right hd' hy])

private lemma Link.preserve (hn : B ≤ n) (hd : 16/9 ≤ 2*d)
    (hx : 1 ≤ x ∧ x ≤ n/B) (ht : 1 ≤ t ∧ t ≤ n/B) (h : Apart x t)
    (hy : Link n d x y) (hr : Link n d t r) : Apart y r := by
  rcases hy with rfl|rfl <;> rcases hr with rfl|rfl
  · exact h.scale _ (by linarith only [hd])
  · exact (apart_different hn hd ht.2 hx.1).symm
  · exact apart_different hn hd hx.2 ht.1
  · rw [show x*d/n = (d/n)*x by ring,show t*d/n = (d/n)*t by ring]
    exact h.scale _ (div_nonneg (by linarith only [hd]) (B_pos.trans_le hn).le)

private structure Path (n d δ : ℝ) (i : ℕ) (t b : ℝ) (A : Finset ℝ) : Prop where
  here : t ∈ A
  count : A.card = i+1
  box : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n/B
  packed : Packed A
  prev : ∀ y ∈ A, y = 1 ∨ ∃ x ∈ A, x ≠ t ∧ Link n d x y
  paid : b ≤ (i:ℝ)*(10*δ) + ∑ x ∈ A, charge n x

private lemma Path.next (p : Path n d δ i t b A) (hn : B ≤ n) (hd : 16/9 ≤ 2*d)
    (hr : 16/9 ≤ r ∧ r ≤ n/B) (hlink : Link n d t r) {c : ℝ} (hc : c ≤ charge n r) :
    Path n d δ (i+1) r (b+10*δ+c) (insert r A) := by
  have hs (y : ℝ) (hy : y ∈ A) : Apart y r := by
    rcases p.prev y hy with rfl|⟨x,hx,hxt,hl⟩
    · exact Or.inl (by linarith only [hr.1])
    · exact Link.preserve hn hd (p.box x hx) (p.box t p.here)
        (p.packed x hx t p.here hxt) hl hlink
  have hf (x : ℝ) (hx : x ∈ A) : x ≠ r := (hs x hx).neq (p.box x hx).1
  have ha : r ∉ A := fun hx => hf r hx rfl
  have hu : A ⊆ insert r A := subset_insert _ _
  refine ⟨mem_insert_self _ _,by rw [card_insert_of_notMem ha,p.count],?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨by linarith only [hr.1],hr.2⟩
    · exact p.box x hx
  · intro x hx y hy hne
    rcases mem_insert.mp hx with hx₁|hx₁
    · subst x
      rcases mem_insert.mp hy with hy₁|hy₁
      · exact False.elim (hne hy₁.symm)
      · exact (hs y hy₁).symm
    · rcases mem_insert.mp hy with hy₁|hy₁
      · subst y
        exact hs x hx₁
      · exact p.packed x hx₁ y hy₁ hne
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact Or.inr ⟨t,hu p.here,hf t p.here,hlink⟩
    · rcases p.prev y hy with h|⟨x,hx,_,hl⟩
      · exact Or.inl h
      · exact Or.inr ⟨x,hu hx,hf x hx,hl⟩
  · rw [sum_insert ha,Nat.cast_add,Nat.cast_one]
    linarith only [p.paid,hc]

private lemma trace (h : Reach n d δ i t b) (hn : B ≤ n) (hd : 16/9 ≤ 2*d) (hd' : d ≤ n) :
    ∃ A, Path n d δ i t b A := by
  have hn' : 0 < n := B_pos.trans_le hn
  induction h with
  | start =>
    refine ⟨{1},by simp,by simp,?_,?_,?_,?_⟩
    · simpa only [mem_singleton,forall_eq] using
        (show (1:ℝ) ≤ 1 ∧ 1 ≤ n/B from ⟨le_rfl,(one_le_div B_pos).mpr hn⟩)
    · simp [Packed]
    · simp
    · simp only [Nat.cast_zero,zero_mul,zero_add,sum_singleton,charge]
      split <;> positivity
  | expand _ hc ih =>
    obtain ⟨A,p⟩ := ih
    have hb := expand_box hn hd (p.box _ p.here).1 hc
    refine ⟨_,p.next hn hd hb (Or.inl rfl) ?_⟩
    unfold charge
    apply le_add_of_nonneg_right
    split <;> positivity
  | intersect _ hc ih =>
    obtain ⟨A,p⟩ := ih
    have hb := intersect_box hn hd' (p.box _ p.here).1 (p.box _ p.here).2 hc
    refine ⟨_,p.next hn hd hb (Or.inr rfl) ?_⟩
    unfold charge
    rw [if_pos hc.le]
    exact le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) (B_pos.trans hc).le) hn'.le)

theorem Reach.packing (h : Reach n d δ i t b) (hn : B ≤ n) (hd : 16/9 ≤ 2*d) (hd' : d ≤ n) :
    (i:ℝ) ≤ 4*log n ∧ b ≤ (i:ℝ)*(10*δ) + (80/B + 12/√B) := by
  obtain ⟨A,p⟩ := trace h hn hd hd'
  have hk := packed_card hn p.packed p.box
  rw [p.count,Nat.cast_add,Nat.cast_one] at hk
  exact ⟨by linarith only [hk],p.paid.trans
    (add_le_add_right (packed_charge hn p.packed p.box) _)⟩

end
end Four.Scale

end

-- ScaleSchedule.lean
section

/-!
# Finding a terminal size for a short list of labels

At each step the interval of acceptable final estimates either contains
the current ratio, or prescribes the next operation. A run that never
stops would contradict the packing estimate.
-/
namespace Four.Scale
open Real
noncomputable section

variable {n d δ t b : ℝ} {i : ℕ}

theorem terminal (hn : B ≤ n) (hd : 16/9 ≤ 2*d) (hd' : d ≤ n) (δ : ℝ) :
    ∃ (i : ℕ) (t b : ℝ), Reach n d δ i t b ∧ 1/(2*B) ≤ t*d/n ∧ t*d/n ≤ B := by
  by_contra! hf
  have h (k : ℕ) : ∃ t b, Reach n d δ k t b := by
    induction k with
    | zero => exact ⟨_,_,Reach.start⟩
    | succ k ih =>
      obtain ⟨x,b,p⟩ := ih
      rcases lt_or_ge (x*d/n) (1/(2*B)) with he|he
      · exact ⟨_,_,p.expand he⟩
      · exact ⟨_,_,p.intersect (hf _ _ _ p he)⟩
  obtain ⟨_,_,p⟩ := h (⌈4*log n⌉₊+1)
  have hcap := (p.packing hn hd hd').1
  rw [Nat.cast_add,Nat.cast_one] at hcap
  linarith only [hcap,Nat.le_ceil (4*log n)]

theorem Reach.accumulated (p : Reach n d δ i t b)
    (hn : B ≤ n) (hd : 16/9 ≤ 2*d) (hd' : d ≤ n)
    (hδ : 0 ≤ δ) (hsmall : 4*log n*δ ≤ 1/100000) : b ≤ 1/1000 := by
  obtain ⟨hsteps,hcost⟩ := p.packing hn hd hd'
  have hs : √B = 1000000 := by
    rw [show B = (1000000:ℝ)^2 by norm_num [B],sqrt_sq (by norm_num)]
  rw [hs] at hcost
  unfold B at hcost
  linarith only [hcost,hsmall,mul_le_mul_of_nonneg_right hsteps hδ]

theorem budget {L : ℝ} (hL : 100 ≤ L) : 4*L*(L^10)⁻¹ ≤ 1/100000 := by
  have hl : 0 < L := by linarith only [hL]
  have hh : 400000 ≤ L^9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 9)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < L^10),pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hh hl.le]

theorem schedule (hn : B ≤ n) (hd : 16/9 ≤ 2*d) (hd' : d ≤ n) (hL : 100 ≤ log n) :
    ∃ (i : ℕ) (t b : ℝ), Reach n d (log n ^ 10)⁻¹ i t b ∧
      (i:ℝ) ≤ 4*log n ∧ 1 ≤ t ∧ t ≤ n/B ∧
      1/(2*B) ≤ t*d/n ∧ t*d/n ≤ B ∧ b ≤ 1/1000 := by
  obtain ⟨k,t,b,p,hl,hu⟩ := terminal hn hd hd' (log n ^ 10)⁻¹
  obtain ⟨h₁,h₂⟩ := p.bounds hn hd hd'
  exact ⟨k,t,b,p,(p.packing hn hd hd').1,h₁,h₂,hl,hu,
    p.accumulated hn hd hd' (by positivity) (budget hL)⟩

end
end Four.Scale

end

-- ScaleBudget.lean
section

/-!
# Accumulated errors and concentration of the size of U

The power factor in the marginal bound stays very close to one through
all stages. The upper bound on the mean and the one-sided loss together
control the probability of leaving the desired interval.
-/
namespace Four.Scale
open Real Finset
noncomputable section

variable {n d δ ε t b : ℝ} {i : ℕ}

private lemma product_estimate (hδ : 0 ≤ δ) (k : ℕ) :
    (1-(k:ℝ)*δ) * (1+δ)^k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (1-((k:ℝ)+1)*δ) * (1+δ) ≤ 1-(k:ℝ)*δ := by
      linarith only [show 0 ≤ ((k:ℝ)+1)*δ^2 by positivity]
    rw [Nat.cast_succ,pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans ih

theorem power_estimate (hδ : 0 ≤ δ) (hsmall : (i:ℝ)*δ ≤ 1/100000) :
    (1+δ)^i ≤ 1001/1000 := by
  have h := (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1)
    (by positivity : 0 ≤ (1+δ)^i)).trans (product_estimate hδ i)
  linarith only [h]

theorem Reach.power (p : Reach n d (log n ^ 10)⁻¹ i t b)
    (hn : B ≤ n) (hd : 16/9 ≤ 2*d) (hd' : d ≤ n) (hL : 100 ≤ log n) :
    (1+(log n ^ 10)⁻¹)^i ≤ 1001/1000 :=
  power_estimate (by positivity)
    ((mul_le_mul_of_nonneg_right (p.packing hn hd hd').1 (by positivity)).trans (budget hL))

theorem equivariance_step {e e' : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (he : e ≤ (i:ℝ)*ε*(1+δ)^i) (hstep : e' ≤ (1+δ)*e+(1+δ)^i*ε) :
    e' ≤ ((i+1:ℕ):ℝ)*ε*(1+δ)^(i+1) := by
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  linarith only [hstep,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+δ),
    show 0 ≤ δ*ε*(1+δ)^i by positivity]

theorem equivariance_bound {e : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (he : e ≤ (i:ℝ)*ε*(1+δ)^i) (hsmall : (i:ℝ)*δ ≤ 1/100000) :
    e ≤ 2*(i:ℝ)*ε := by
  refine he.trans ?_
  have h : (1+δ)^i ≤ 2 := (power_estimate hδ hsmall).trans (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (i:ℝ)*ε)]

variable {I : Type*} [Fintype I]

theorem good_mass (w T : I → ℝ) (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (ht : 0 < t) (hu : (∑ j, w j * T j) ≤ 1001/1000*t)
    (hb : (∑ j, w j * max (t-T j) 0) ≤ t/1000) :
    9/10 ≤ ∑ j, if t/2 ≤ T j ∧ T j ≤ 2*t then w j else 0 := by
  have h (j : I) : t/2 * w j ≤ w j*T j - w j*t + 2 * (w j * max (t-T j) 0) +
      t/2 * (if t/2 ≤ T j ∧ T j ≤ 2*t then w j else 0) := by
    have ha : w j*(t-T j) ≤ w j * max (t-T j) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hw j)
    have ha' : 0 ≤ w j * max (t-T j) 0 := mul_nonneg (hw j) (le_max_right _ _)
    split
    · linarith only [ha,ha']
    · rename_i hz
      rw [mul_zero]
      rcases lt_or_ge (T j) (t/2) with hlo|hlo
      · linarith only [ha,mul_le_mul_of_nonneg_left hlo.le (hw j)]
      · have hhi : 2*t ≤ T j := le_of_not_ge (fun hhi => hz ⟨hlo,hhi⟩)
        linarith only [ha',mul_le_mul_of_nonneg_left hhi (hw j),
          mul_nonneg (hw j) ht.le]
  have hall := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,
    ← mul_sum,hw',one_mul,mul_one] at hall
  apply le_of_mul_le_mul_left _ ht
  linarith only [hall,hu,hb,ht]

/-- One choice of labels has acceptable size and incurs small test error. -/
theorem choose_size (w T C : I → ℝ) (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (ht : 0 < t) (hu : (∑ j, w j * T j) ≤ 1001/1000*t)
    (hb : (∑ j, w j * max (t-T j) 0) ≤ t/1000)
    {c : ℝ} (hc : 0 < c) (hC : ∀ j, 0 ≤ C j)
    (hsmall : (∑ j, w j * C j) ≤ c/2) :
    ∃ j, w j ≠ 0 ∧ t/2 ≤ T j ∧ T j ≤ 2*t ∧ C j ≤ c := by
  by_contra! hf
  have h (j : I) : (if t/2 ≤ T j ∧ T j ≤ 2*t then w j else 0) * c ≤ w j * C j := by
    split
    · rename_i hz
      by_cases hwz : w j = 0
      · simp [hwz]
      exact mul_le_mul_of_nonneg_left (hf j hwz hz.1 hz.2).le (hw j)
    · rw [zero_mul]
      exact mul_nonneg (hw j) (hC j)
  have he := sum_le_sum (s := univ) fun j _ => h j
  rw [← sum_mul] at he
  have hg := mul_le_mul_of_nonneg_right (good_mass w T hw hw' ht hu hb) hc.le
  linarith only [he,hg,hsmall,hc]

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

lemma slack_bounds {n : ℕ} (hL : 100000000 ≤ Real.log n) :
    0 < slack n ∧ slack n ≤ 1 ∧ 0 < eta n ∧ eta n ≤ 1/100 := by
  have h : 0 < Real.log n := by linarith only [hL]
  have hu : 1 ≤ Real.log n := by linarith only [hL]
  refine ⟨Real.rpow_pos_of_pos h _,Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num),
    Real.rpow_pos_of_pos h _,?_⟩
  unfold eta
  exact (Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (-35:ℝ) ≤ -1)).trans
    (by rw [Real.rpow_neg_one,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hL]))

theorem cost_total (S : Scheme V)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : 1 ≤ t) (hu : t*d ≤ 10^12*(Fintype.card V:ℝ))
    (hm : ∀ x, S.marginal x ≤ 2*t/(Fintype.card V:ℝ))
    (he : S.transport ν ≤ 8*Real.log (Fintype.card V)*eta (Fintype.card V)*t) :
    (∑ i, S.w i * ((repetitions (Real.log (Fintype.card V)):ℝ) *
      predictionCost A σ ν (S.U i) (S.W i))) ≤ (Fintype.card V:ℝ)/100 := by
  let n := Fintype.card V
  let L := Real.log n
  have hn : 100000000 ≤ n := n_of_log _ hL
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₅ : 0 < Fintype.card (Tuple V 5) := by
    rw [WordBall.label_card,Nat.descFactorial_pos]
    unfold n at hn
    omega
  have hd : 0 ≤ d := by linarith only [hf.lower]
  have hs : slack n ≤ 1 := (slack_bounds hL).2.1
  have hcap : (1+slack n)*d ≤ 2*d :=
    mul_le_mul_of_nonneg_right (by linarith only [hs]) hd
  have htr : 0 ≤ 2*t/(n:ℝ) := by have ht' := zero_lt_one.trans_le ht; positivity
  have hp : 0 ≤ (1+slack n)*d := zero_le_one.trans hf.cap_pos
  have hbound := average_cost A σ ν S.w S.U S.W h₅ S.nn hm hf.row
  have hc := hbound.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hf.sigma.edges htr)
      (mul_le_mul_of_nonneg_left hf.nu.edges htr)) (mul_le_mul_of_nonneg_left he hp))
  refine le_trans ?_ (error_budget hn' hL (zero_le_one.trans ht) hd hcap hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (repetitions L)))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem choose_starting_set (S : Scheme V)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : 1 ≤ t) (hu : t*d ≤ 10^12*(Fintype.card V:ℝ))
    (hm : ∀ x, S.marginal x ≤ (1001/1000)*t/(Fintype.card V:ℝ))
    (he : S.transport ν ≤ 8*Real.log (Fintype.card V)*eta (Fintype.card V)*t)
    (hb : S.deficit t ≤ t/1000) :
    ∃ i, t/2 ≤ ((S.U i).card:ℝ) ∧ ((S.U i).card:ℝ) ≤ 2*t ∧
      (repetitions (Real.log (Fintype.card V)):ℝ) *
        predictionCost A σ ν (S.U i) (S.W i) ≤ (Fintype.card V:ℝ)/50 := by
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (by have := n_of_log _ hL; omega)
  have ht' := zero_lt_one.trans_le ht
  have hmean := S.mean_size hm
  rw [div_mul_cancel₀ _ hn.ne'] at hmean
  have hm' (x : V) : S.marginal x ≤ 2*t/(Fintype.card V:ℝ) :=
    (hm x).trans (div_le_div_of_nonneg_right (by linarith only [ht']) hn.le)
  have hv := cost_total S hL hf ht hu hm' he
  have hc : (Fintype.card V:ℝ)/100 ≤ (Fintype.card V:ℝ)/50/2 := by linarith
  obtain ⟨i,_,hi,hj,hk⟩ := Scale.choose_size S.w (fun i => ((S.U i).card:ℝ))
    (fun i => (repetitions (Real.log (Fintype.card V)):ℝ) * predictionCost A σ ν (S.U i) (S.W i))
    S.nn S.total ht' hmean hb (by positivity : 0 < (Fintype.card V:ℝ)/50)
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _ _ _ _ _)) (hv.trans hc)
  exact ⟨i,hi,hj,hk⟩

end
end Four

end

-- ScaleSizes.lean
section

/-! # The terminal size estimates in terms of the ambient cardinality -/
namespace Four.Scale
open Finset Real
noncomputable section

lemma big_n {n : ℝ} (hn : 0 < n) (hL : 100000000 ≤ log n) : B ≤ n := by
  have h : (1000000:ℝ) ≤ exp (log n/2) := by
    linarith only [hL,add_one_le_exp (log n/2)]
  have h' := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq (exp _),← exp_add,add_halves,exp_log hn] at h'
  exact le_trans (by norm_num [B]) h'

theorem start_bounds {n d : ℝ} (hn : 0 < n) (hL : 100000000 ≤ log n)
    (hD : 1 ≤ (1+(log n)^(-10:ℝ))*d) : B ≤ n ∧ 16/9 ≤ 2*d := by
  have hp : 0 < log n := by linarith only [hL]
  have h : (log n)^(-10:ℝ) ≤ 1/8 := by
    refine le_trans (rpow_le_rpow_of_exponent_le (by linarith only [hL] : 1 ≤ log n)
      (by norm_num : (-10:ℝ) ≤ -1)) ?_
    rw [rpow_neg_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hL])
  have hd : 0 ≤ d := by
    by_contra! he
    have := mul_neg_of_pos_of_neg (by positivity : 0 < 1+(log n)^(-10:ℝ)) he
    linarith only [hD,this]
  exact ⟨big_n hn hL,by linarith only [hD,mul_le_mul_of_nonneg_right h hd]⟩

theorem schedule_for_size {N : ℕ} {d : ℝ} (hL : 100000000 ≤ log N)
    (hD : 1 ≤ (1+(log N)^(-10:ℝ))*d) (hd : d ≤ N) :
    ∃ (i : ℕ) (t b : ℝ), Reach N d ((log N)^(-10:ℝ)) i t b ∧
      (i:ℝ) ≤ 4*log N ∧ 1 ≤ t ∧ t ≤ (N:ℝ)/B ∧
      (N:ℝ)/(2*10^12) ≤ t*d ∧ t*d ≤ 10^12*(N:ℝ) ∧ b ≤ 1/1000 ∧
      (1+(log N)^(-10:ℝ))^i ≤ 1001/1000 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by have := Five.n_of_log N hL; omega)
  have hp : 0 < log N := by linarith only [hL]
  obtain ⟨hn',hd'⟩ := start_bounds hn hL hD
  have hL' : 100 ≤ log N := by linarith only [hL]
  obtain ⟨i,t,b,p,hi,ht,ht',hl,hu,hb⟩ := schedule hn' hd' hd hL'
  have hw := p.power hn' hd' hd hL'
  rw [le_div_iff₀ hn] at hl
  rw [div_le_iff₀ hn] at hu
  have he : (log N)^(-10:ℝ) = (log N ^ 10)⁻¹ := by
    rw [show (-10:ℝ) = -((10:ℕ):ℝ) by norm_num,rpow_neg hp.le,rpow_natCast]
  rw [he]
  refine ⟨i,t,b,p,hi,ht,ht',?_,?_,hb,hw⟩
  · exact le_trans (by unfold B; linarith) hl
  · exact hu.trans (by norm_num [B])

theorem good_size {N u : ℕ} {d t : ℝ} (hd : 0 ≤ d)
    (ht : t ≤ (N:ℝ)/B) (hl : (N:ℝ)/(2*10^12) ≤ t*d) (hu : t*d ≤ 10^12*(N:ℝ))
    (hu₁ : t/2 ≤ u) (hu₂ : (u:ℝ) ≤ 2*t) :
    20*u ≤ N ∧ (N:ℝ)/(4*10^12) ≤ u*d ∧ (u:ℝ)*d ≤ 2*10^12*(N:ℝ) := by
  unfold B at ht
  have h : 20*(u:ℝ) ≤ N := by linarith only [ht,hu₂,Nat.cast_nonneg (α:=ℝ) N]
  exact ⟨by exact_mod_cast h,by linarith only [hl,mul_le_mul_of_nonneg_right hu₁ hd],
    by linarith only [hu,mul_le_mul_of_nonneg_right hu₂ hd]⟩

end
end Four.Scale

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

theorem built_start (hn : 0 < Fintype.card V) (σ ν : Prob V) :
    Built (Scheme.first hn) σ ν 0 1 0 := by
  constructor
  · change Fintype.card Unit ≤ 1
    decide
  · intro x
    rw [Scheme.first_marginal]
    simp [pointRate]
  · simp [Scheme.first_transport,lossRate]
  · simp [Scheme.first_transport,lossRate]
  · simp [Scheme.first_deficit]

variable {n i : ℕ} {t d : ℝ}

lemma pointRate_nn (hL : 100000000 ≤ Real.log n) (ht : 0 ≤ t) :
    0 ≤ pointRate n i t := by
  have hs := (slack_bounds hL).1
  unfold pointRate
  positivity

lemma pointRate_expand (n i : ℕ) (d t : ℝ) :
    2*(pointRate n i t*((1+slack n)*d)) = pointRate n (i+1) (2*d*t) := by
  unfold pointRate
  rw [pow_succ]
  ring

lemma pointRate_inter (n i : ℕ) (d t : ℝ) :
    pointRate n i t*((1+slack n)*d/n) = pointRate n (i+1) (t*d/n) := by
  unfold pointRate
  rw [pow_succ]
  ring

lemma lossRate_expand (hL : 100000000 ≤ Real.log n) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    2*(pointRate n i t*(eta n*n*d)+(1+slack n)*d*lossRate n i t) ≤
      lossRate n (i+1) (2*d*t) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := n_of_log n hL; omega)
  obtain ⟨hs,_,he,_⟩ := slack_bounds hL
  have h : pointRate n i t*(eta n*n*d) = (1+slack n)^i*t*eta n*d := by
    unfold pointRate
    field_simp
  rw [h]
  unfold lossRate
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  linarith only [show 0 ≤ slack n*(1+slack n)^i*t*eta n*d by positivity]

lemma lossRate_inter (hL : 100000000 ≤ Real.log n) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    pointRate n i t*(eta n*d) + (1+slack n)*d/n*lossRate n i t ≤
      lossRate n (i+1) (t*d/n) := by
  obtain ⟨hs,_,he,_⟩ := slack_bounds hL
  unfold pointRate lossRate
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ slack n*(1+slack n)^i*t*eta n*d*(n:ℝ)⁻¹ by positivity]

lemma lossRate_bound (hL : 100000000 ≤ Real.log n)
    (hi : (i:ℝ) ≤ 4*Real.log n) (hp : (1+slack n)^i ≤ 1001/1000) (ht : 0 ≤ t) :
    lossRate n i t ≤ 8*Real.log n*eta n*t := by
  have he := (slack_bounds hL).2.2.1
  have hl := (slack_bounds hL).1
  have hlog : 0 < Real.log n := by linarith only [hL]
  unfold lossRate
  apply mul_le_mul_of_nonneg_right _ ht
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hi he.le)
    (hp.trans (by norm_num : (1001:ℝ)/1000 ≤ 2)) (by positivity) (by positivity)).trans_eq
      (by ring)

lemma lossRate_small (hL : 100000000 ≤ Real.log n)
    (hi : (i:ℝ) ≤ 4*Real.log n) (hp : (1+slack n)^i ≤ 1001/1000) (ht : 0 ≤ t) :
    lossRate n i t ≤ slack n*t := by
  have h : 0 < Real.log n := by linarith only [hL]
  refine (lossRate_bound hL hi hp ht).trans (mul_le_mul_of_nonneg_right ?_ ht)
  unfold eta slack
  rw [show (-35:ℝ) = -((35:ℕ):ℝ) by norm_num,show (-10:ℝ) = -((10:ℕ):ℝ) by norm_num,
    Real.rpow_neg h.le,Real.rpow_neg h.le,Real.rpow_natCast,Real.rpow_natCast,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hp' : (8:ℝ) ≤ Real.log n^24 :=
    (by linarith only [hL] : 8 ≤ Real.log n).trans
      (le_self_pow₀ (by linarith only [hL]) (by decide : 24 ≠ 0))
  linarith only [mul_le_mul_of_nonneg_right hp' (pow_pos h 11).le]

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

theorem Scheme.expand_deficit_eq (S : Scheme V) (A : Family V)
    (hn : 0 < Fintype.card (Tuple V 5)) (u : ℝ) :
    (S.expand A hn).deficit u = ∑ i, S.w i * expandRisk A u (S.U i) := by
  change (∑ p : S.I × Tuple V 5 × Tuple V 5,
    drawTwo S.w p * max (u - ((expandU S.U A p).card:ℝ)) 0) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [drawTwo,expandRisk,expandU,mul_assoc,← mul_sum]

theorem Scheme.inter_deficit_eq (S : Scheme V) (D : Tuple V 6 → Finset V)
    (hn : 0 < Fintype.card (Tuple V 6)) (u : ℝ) :
    (S.inter D hn).deficit u = ∑ i, S.w i * interRisk D u (S.U i) := by
  change (∑ p : S.I × Tuple V 6,
    drawOne S.w p * max (u - ((interU S.U D p).card:ℝ)) 0) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawOne,interRisk,interU,mul_assoc,← mul_sum]

def ExpansionEstimate (A : Family V) (σ : Prob V) (d t : ℝ) : Prop :=
  ∀ U : Finset V, σ.E (fun g => expandRisk A (2*d*t) (U.map g.toEmbedding)) ≤
    2*d*max (t-U.card) 0 +
      (8*slack (Fintype.card V) + 20*(2*d*t)/(Fintype.card V:ℝ))*(2*d*t)

def IntersectionEstimate (D : Tuple V 6 → Finset V) (σ : Prob V) (d t : ℝ) : Prop :=
  let n : ℝ := Fintype.card V
  ∀ U : Finset V, σ.E (fun g => interRisk D (t*d/n) (U.map g.toEmbedding)) ≤
    d/n*max (t-U.card) 0 + (8*slack (Fintype.card V) + 3/Real.sqrt (t*d/n))*(t*d/n)

private lemma finish_deficit {r a E K u : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hu : u = r*t) (hk : 0 ≤ K) (hk' : K ≤ 2*r)
    (hb : S.deficit t ≤ b*t) (he : S.transport σ ≤ a*t) :
    r*S.deficit t + (8*a+E)*u + K*S.transport σ ≤ (b+10*a+E)*u := by
  rw [hu]
  have h1 := mul_le_mul_of_nonneg_left hb hr
  have h2 := (mul_le_mul_of_nonneg_left he hk).trans
    (mul_le_mul_of_nonneg_right hk' (mul_nonneg ha ht))
  linarith only [h1,h2]

theorem expansion_step (hn : 0 < Fintype.card (Tuple V 5))
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : 1 ≤ t) (hb : S.deficit t ≤ b*t)
    (he : S.transport σ ≤ slack (Fintype.card V)*t)
    (hfix : ExpansionEstimate A σ d t) :
    (S.expand A hn).deficit (2*d*t) ≤
      (b+10*slack (Fintype.card V)+20*(2*d*t)/(Fintype.card V:ℝ))*(2*d*t) := by
  rw [Scheme.expand_deficit_eq]
  have hd : 0 ≤ d := by linarith only [hf.lower]
  obtain ⟨ha,ha',_⟩ := slack_bounds hL
  refine (transport_deficit S σ _ _ _ _ _ (expand_risk A _ _ hn hf.row) hfix).trans ?_
  refine finish_deficit (by positivity) ha.le (zero_le_one.trans ht) rfl
    (by positivity) ?_ hb he
  linarith only [mul_le_mul_of_nonneg_right ha' hd]

theorem intersection_step (hn : 0 < Fintype.card (Tuple V 6))
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : 1 ≤ t) (hb : S.deficit t ≤ b*t)
    (he : S.transport σ ≤ slack (Fintype.card V)*t)
    (hfix : IntersectionEstimate D σ d t) :
    (S.inter D hn).deficit (t*d/Fintype.card V) ≤
      (b+10*slack (Fintype.card V)+3/Real.sqrt (t*d/Fintype.card V))*(t*d/Fintype.card V) := by
  rw [Scheme.inter_deficit_eq]
  have hd : 0 ≤ d := by linarith only [hf.lower]
  obtain ⟨ha,ha',_⟩ := slack_bounds hL
  refine (transport_deficit S σ _ _ _ _ _ (inter_risk D _ _ hf.incidence) hfix).trans ?_
  refine finish_deficit (by positivity) ha.le (zero_le_one.trans ht) (by ring)
    (by positivity) ?_ hb he
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right ha' hd]

end
end Four

end

-- SetBuild.lean
section

/-! # Maintaining the four estimates as labels are appended -/
namespace Four
open Finset LowDegree Five Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ ν : Prob V}
    {A : Family V} {D : Tuple V 6 → Finset V} {d t b : ℝ} {i : ℕ} {S : Scheme V}

theorem Built.expand (h : Built S σ ν i t b)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hn : 0 < Fintype.card (Tuple V 5))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : 1 ≤ t) (hs : lossRate (Fintype.card V) i t ≤ slack (Fintype.card V)*t)
    (hfix : ExpansionEstimate A σ d t) :
    Built (S.expand A hn) σ ν (i+1) (2*d*t)
      (b+10*slack (Fintype.card V)+20*(2*d*t)/(Fintype.card V:ℝ)) := by
  have ht' := zero_le_one.trans ht
  have hd : 0 ≤ d := by linarith only [hf.lower]
  have hr := pointRate_nn (i := i) hL ht'
  have hh (p : Prob V) (hc : FamilyChange A D p d (eta (Fintype.card V)))
      (he : S.transport p ≤ lossRate (Fintype.card V) i t) :
      (S.expand A hn).transport p ≤ lossRate (Fintype.card V) (i+1) (2*d*t) := by
    have ha := hc.edges
    rw [rowMean_total] at ha
    exact (Scale.expand_change S.w S.U S.W A p hn S.nn hr
      (zero_le_one.trans hf.cap_pos) h.point he hf.row ha).trans (lossRate_expand hL hd ht')
  refine ⟨?_,?_,hh σ hf.sigma h.source,hh ν hf.nu h.target,
    expansion_step hn hL hf ht h.deficit (h.source.trans hs) hfix⟩
  · rw [Scheme.expand_labels]
    have := h.labels
    omega
  · intro x
    exact (Scale.expand_point S.w S.U A hn S.nn hr h.point hf.column x).trans_eq
      (pointRate_expand _ _ _ _)

theorem Built.inter (h : Built S σ ν i t b)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hn : 0 < Fintype.card (Tuple V 6))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : 1 ≤ t) (hs : lossRate (Fintype.card V) i t ≤ slack (Fintype.card V)*t)
    (hfix : IntersectionEstimate D σ d t) :
    Built (S.inter D hn) σ ν (i+1) (t*d/Fintype.card V)
      (b+10*slack (Fintype.card V)+3/Real.sqrt (t*d/Fintype.card V)) := by
  have ht' := zero_le_one.trans ht
  have hd : 0 ≤ d := by linarith only [hf.lower]
  have hr := pointRate_nn (i := i) hL ht'
  have hh (p : Prob V) (hc : FamilyChange A D p d (eta (Fintype.card V)))
      (he : S.transport p ≤ lossRate (Fintype.card V) i t) :
      (S.inter D hn).transport p ≤ lossRate (Fintype.card V) (i+1) (t*d/Fintype.card V) := by
    exact (Scale.inter_change S.w S.U S.W D p S.nn hr
      (div_nonneg (zero_le_one.trans hf.cap_pos) (Nat.cast_nonneg _))
      h.point he hf.incidence hc.points).trans (lossRate_inter hL hd ht')
  refine ⟨?_,?_,hh σ hf.sigma h.source,hh ν hf.nu h.target,
    intersection_step hn hL hf ht h.deficit (h.source.trans hs) hfix⟩
  · rw [Scheme.inter_labels]
    have := h.labels
    omega
  · intro x
    exact (Scale.inter_point S.w S.U D hr h.point hf.incidence x).trans_eq
      (pointRate_inter _ _ _ _)

end
end Four

end
