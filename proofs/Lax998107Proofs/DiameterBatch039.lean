import Lax998107Proofs.DiameterBatch037
import Lax998107Proofs.DiameterBatch036
import Lax998107Proofs.DiameterBatch035
import Lax998107Proofs.DiameterBatch032
import Lax998107Proofs.DiameterBatch001
import Lax998107Proofs.DiameterBatch029
import Lax998107Proofs.DiameterBatch034
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Ring.Fin
import Lax998107Proofs.DiameterBatch027
import Lax998107Proofs.DiameterBatch024

namespace Lax998107Proofs

-- HexErrorCost.lean
section

/-! # Error allowance at a strict decrease in rank -/
namespace Hexagon
open Real
variable {P r t L k : ℕ} {u : ℝ}

theorem double_room (hp : (2:ℝ) ≤ P) (ht : t < r) :
    room P k r + room P k r ≤ room P k t := by
  have h₀ : 0 < (P:ℝ) := by linarith only [hp]
  unfold room
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show t+1 ≤ r from ht)
  rw [pow_succ] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h₀.le k)]

theorem word_errors (hp : (2:ℝ) ≤ P) (hr : (2:ℝ)^r ≤ (P:ℝ)^2)
    (hu : u ≤ (P:ℝ)) (hl : L ≤ P^102) :
    (L:ℝ)^2*(1/(P:ℝ)^1200)^2 ≤ room P 1850 r ∧
    (L:ℝ)^2*(1/(P:ℝ)^1200)*u ≤ room P 800 r := by
  have hp' : (1:ℝ) ≤ P := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le hp'
  have hl' : (L:ℝ) ≤ (P:ℝ)^102 := by exact_mod_cast hl
  have he : (L:ℝ)^2 ≤ (P:ℝ)^204 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2).trans_eq (by rw [← pow_mul])
  have h (k : ℕ) : 1/(P:ℝ)^(k+2) ≤ room P k r := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  constructor
  · refine le_trans ?_ (h 1850)
    rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hp' (by decide)
  · refine le_trans ?_ (h 800)
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hb := (mul_le_mul_of_nonneg_left hu (sq_nonneg (L:ℝ))).trans
      (mul_le_mul_of_nonneg_right he h₀.le)
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [← pow_succ,← pow_add]
    exact pow_le_pow_right₀ hp' (by decide)

theorem repeat_cost {n m : ℕ} (hn : n ≤ P) (hm : m ≤ n^2) (hl : L ≤ (P^10)^10) :
    L*m ≤ P^102 := by
  refine (Nat.mul_le_mul hl (hm.trans (Nat.pow_le_pow_left hn _))).trans_eq ?_
  rw [← pow_mul,← pow_add]

end Hexagon


end

-- HexFactorCenter.lean
section

/-! # Centering and the two-term comparison operator -/
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}

omit [DecidableEq V] in
lemma center_cost (G K : Kernel V) (hz : ∀ x p, ∑ z, G x p z = 0) :
    frob G (center K) ≤ frob G K := by
  refine sum_le_sum fun p _ => sum_le_sum fun x _ => ?_
  have ht := center_contraction K x p (G x p) (hz x p)
  have hs (a b : ℝ) : (a-b)^2 = (b-a)^2 := by ring
  exact le_trans (sum_congr rfl (fun z _ => hs (G x p z) (center K x p z))).le
    (ht.trans_eq (sum_congr rfl (fun z _ => hs _ _)))

omit [DecidableEq V] in
lemma center_sub (G K : Kernel V) (x : V) (p : Test V) (z : V) :
    center G x p z - center K x p z =
      center (fun i j v => G i j v - K i j v) x p z := by
  unfold center mean
  rw [sum_sub_distrib]
  ring

omit [DecidableEq V] in
lemma center_dist (G K : Kernel V) : frob (center G) (center K) ≤ frob G K := by
  refine sum_le_sum fun p _ => sum_le_sum fun x _ => ?_
  simp only [center_sub]
  exact center_squares (fun i j v => G i j v - K i j v) x p

omit [DecidableEq V] in
lemma center_op (K : Kernel V) (h : Operator K θ) (ht : 0 ≤ θ) :
    Operator (center K) θ := by
  intro u
  let v (x z : V) := u x z - Observe.mean (u x)
  have hs : ∑ x, ∑ z, v x z ^ 2 ≤ ∑ x, ∑ z, u x z ^ 2 :=
    sum_le_sum fun x _ => center_squares (fun y _ => u y) x (fun _ => x)
  have he (x : V) (p : Test V) :
      (∑ z, u x z * center K x p z) = ∑ z, v x z * K x p z := by
    simp only [center,v,Observe.mean,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum]
    ring
  simp_rw [he]
  exact (h v).trans (mul_le_mul_of_nonneg_left hs (by positivity))

lemma model_op (a b : ℝ) (u : V → V → ℝ) :
    ∑ i, ∑ j, act (model a b) u i j ^ 2 ≤
      2*(a^2+b^2)*(∑ i, ∑ j, u i j ^ 2) := by
  have he (i j : V) :
      act (model a b) u i j ^ 2 ≤ 2*a^2*u i j^2 + 2*b^2*u j i^2 := by
    rw [act_model]
    linarith only [sq_nonneg (a*u i j-b*u j i)]
  have h := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => he i j
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm (f:=fun i j => u j i^2)] at h
  exact h.trans_eq (by ring)

end
end Hexagon.Factor



end

-- HexFactorModel.lean
section

/-! # A canonical matrix on pairs

Taking a positive square root after multiplying out the triple
coordinates keeps a total of at most four free indices. -/
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] {a b θ : ℝ}


abbrev Pairs (V : Type) := Rows (V × V)
abbrev Triples (V : Type) := Rows (Test V)

def column (G : Kernel V) (s : V × V) (p : Test V) := G s.1 p s.2
def op (G : Kernel V) := asMap (column G)
def readOp (T : Pairs V →ₗ[ℝ] Triples V) : Kernel V :=
  fun x p z => entries T (x,z) p
def square (H : PairOp V) := asMap (fun s t : V × V => H t.1 t.2 s.1 s.2)
def readSq (T : Pairs V →ₗ[ℝ] Pairs V) : PairOp V :=
  fun i j x z => entries T (x,z) (i,j)
def root (G : Kernel V) := readSq (make (op G)).H
def vec (u : V → V → ℝ) : Pairs V :=
  WithLp.toLp 2 (fun s : V × V => u s.1 s.2)

lemma op_read (T : Pairs V →ₗ[ℝ] Triples V) : op (readOp T) = T := map_entries T

lemma square_read (T : Pairs V →ₗ[ℝ] Pairs V) : square (readSq T) = T := map_entries T

lemma vec_sq (u : V → V → ℝ) : ‖vec u‖^2 = ∑ x, ∑ z, u x z ^ 2 := by
  rw [rows_sq,Fintype.sum_prod_type]
  rfl

lemma op_sq (G : Kernel V) (u : V → V → ℝ) :
    ‖op G (vec u)‖^2 = ∑ p, (∑ x, ∑ z, u x z*G x p z)^2 := by
  rw [rows_sq]
  refine sum_congr rfl fun p _ => ?_
  rw [op,as_apply,Fintype.sum_prod_type]
  rfl

lemma square_sq (H : PairOp V) (u : V → V → ℝ) :
    ‖square H (vec u)‖^2 = ∑ i, ∑ j, act H u i j ^ 2 := by
  rw [rows_sq,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [square,as_apply,Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => mul_comm _ _

lemma root_rep (G : Kernel V) : Represents G (root G) := by
  intro u
  rw [← square_sq,← op_sq,root,square_read]
  exact (make (op G)).represent _

lemma op_distance (G K : Kernel V) :
    mass (unitVec (V × V)) (op G - op K) = frob G K := by
  rw [distance,sum_comm]
  simp only [op,entries_map,column,frob,Fintype.sum_prod_type]

lemma sq_distance (A B : PairOp V) :
    mass (unitVec (V × V)) (square A - square B) =
       ∑ i, ∑ j, ∑ x, ∑ z, (A i j x z - B i j x z)^2 := by
  rw [distance,sum_comm]
  simp only [square,entries_map,Fintype.sum_prod_type]

lemma root_error [DecidableEq V] (G : Kernel V) (a b : ℝ) :
    mass (unitVec (V × V)) ((make (op G)).H - square (model a b)) = defect (root G) a b := by
  have h := sq_distance (root G) (model a b)
  rw [root,square_read] at h
  exact h

end
end Hexagon.Factor



end

-- HexFactorSurrogate.lean
section

/-! # A substitute for singular-value truncation

Apply the contractive polar part to the two-term model, and center
each row again. The Frobenius error cannot exceed the error of the
model, while its operator bound is inherited from the model. -/
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}

def candidate (G : Kernel V) (a b : ℝ) :=
  readOp ((make (op G)).lift.comp (square (model a b)))

theorem candidate_cost (G : Kernel V) (a b : ℝ) :
    frob G (candidate G a b) ≤ defect (root G) a b := by
  rw [← op_distance,candidate,op_read,← root_error]
  exact approximation _ _ _

theorem candidate_size (G : Kernel V) (a b : ℝ)
    (h : a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ) :
    Operator (candidate G a b) θ := by
  intro u
  rw [← op_sq,candidate,op_read,LinearMap.comp_apply]
  refine ((make (op G)).contract _).trans ?_
  rw [square_sq]
  refine (model_op a b u).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith only [h]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {r : ℕ} {ν : Law.Prob V}
theorem matrix_input (G : (Fin r → V) → Kernel V)
    (ht : 0 ≤ θ)
    (hg : ∀ Y x p z, |G Y x p z| ≤ 1)
    (hs : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ)
    (hz : ∀ Y x p, ∑ z, G Y x p z = 0)
    (hm : (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => frob (G X) (Observe.pull (G (g ∘ X)) g))) ≤
      (Fintype.card V:ℝ)^5*θ/10^27)
    (hl : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (hu : a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (root (G X)) a b) ≤
      (Fintype.card V:ℝ)^5*θ/10^27) :
    MatrixInput ν θ a b G (fun Y => center (candidate (G Y) a b))
      (fun X => root (G X)) := by
  refine ⟨hg,hs,fun _ => sum_center _,fun Y =>
    center_op _ (candidate_size _ _ _ hu) ht,?_,hm,fun _ => root_rep _,hl,he⟩
  refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ?_) he
  · exact (center_cost _ _ (hz _)).trans (candidate_cost _ _ _)
  · unfold prefixWeight
    positivity

end
end Hexagon.Factor



end

-- HexFixedEntries.lean
section

/-! # Comparing an entry with the model on the two marked points -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [DecidableEq V] {r : ℕ}

private lemma fresh_mark {X : Tuple V r} {i j x z : V}
    (hx : x ∉ Set.range X) (hne : x ≠ z) (hm : x ∈ fringe X i j z) :
    x = i ∨ x = j := by
  simp only [fringe,mem_insert,mem_map,mem_univ,true_and] at hm
  rcases hm with e|e|e|e
  · exact (hne e).elim
  · exact Or.inl e
  · exact Or.inr e
  · exact (hx e).elim

private lemma fresh_case {X : Tuple V r} {i j x z : V}
    (hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X)
    (h₁ : ¬ (i = x ∧ j = z)) (h₂ : ¬ (i = z ∧ j = x)) :
    z ∉ fringe X i j x ∨ x ∉ fringe X i j z := by
  by_contra! h
  rcases fresh_mark hx.2.1 hx.1 h.2 with he|he <;>
    rcases fresh_mark hx.2.2 hx.1.symm h.1 with hf|hf
  · exact hx.1 (he.trans hf.symm)
  · exact h₁ ⟨he.symm,hf.symm⟩
  · exact h₂ ⟨hf.symm,he.symm⟩
  · exact hx.1 (he.trans hf.symm)

lemma entries_le {f : Tuple V r → PairOp V} {a b : ℝ}
    (hd : ∀ (X : Tuple V r) (i j : V), i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b)
    (X : Tuple V r) (H : PairOp V) (i j x z : V) :
    (H i j x z - model a b i j x z)^2 ≤
      (H i j x z - f X i j x z)^2 +
      (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) +
      (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) +
      2*(if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else H i j x z ^ 2) +
      2*(if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else model a b i j x z ^ 2) := by
  have h₁ : 0 ≤ (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₂ : 0 ≤ (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₃ := sq_nonneg (H i j x z - f X i j x z)
  by_cases hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X
  · simp only [if_pos hx,mul_zero,add_zero]
    by_cases hs : i = x ∧ j = z
    · obtain ⟨hs₁,hs₂⟩ := hs
      subst x z
      have hm : model a b i j i j = f X i j i j := by simp [model,hx.1,(hd X i j hx).1]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    by_cases ht : i = z ∧ j = x
    · obtain ⟨ht₁,ht₂⟩ := ht
      subst x z
      have hh := (hd X i j ⟨hx.1.symm,hx.2.2,hx.2.1⟩).2
      have hm : model a b i j j i = f X i j j i := by simp [model,hx.1.symm,hh]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    have hm : model a b i j x z = 0 := by simp only [model,hs,ht,↓reduceIte,add_zero]
    rw [hm,sub_zero]
    rcases fresh_case hx hs ht with hz|hz
    · rw [if_neg hz]
      linarith only [h₂,h₃]
    · rw [if_neg hz]
      linarith only [h₁,h₃]
  simp only [hx,↓reduceIte]
  linarith only [h₁,h₂,h₃,sq_nonneg (H i j x z + model a b i j x z)]

end
end Hexagon.Variance

end

-- HexFixedOrbits.lean
section

/-! # The free coordinates of an invariant matrix

Appending the two marked points to a tuple makes one orbit of
all admissible triples. A transposition suffices when only one
of the last two labels varies. Both arguments allow empty orbits.
-/
namespace Hexagon.Variance
open Finset Equiv LowDegree Observe
noncomputable section
variable {V : Type} {r : ℕ} {f : Tuple V r → PairOp V}

private def marked (X : Tuple V r) (i j : V)
    (h : i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X) : (Fin r ⊕ Bool) ↪ V where
  toFun := Sum.elim X (fun b => if b then i else j)
  inj' := by
    rintro (a|u) (b|v) e
    · exact congrArg Sum.inl (X.injective e)
    · cases v
      · exact (h.2.2 ⟨a,e⟩).elim
      · exact (h.2.1 ⟨a,e⟩).elim
    · cases u
      · exact (h.2.2 ⟨b,e.symm⟩).elim
      · exact (h.2.1 ⟨b,e.symm⟩).elim
    · cases u <;> cases v
      · rfl
      · exact (h.1 e.symm).elim
      · exact (h.1 e).elim
      · rfl

theorem invariant.diagonals [Fintype V] (h : invariant f) :
    ∃ a b : ℝ, ∀ (X : Tuple V r) (i j : V),
      i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b := by
  by_cases hex : ∃ (Y : Tuple V r) (u v : V),
      u ≠ v ∧ u ∉ Set.range Y ∧ v ∉ Set.range Y
  · obtain ⟨Y,u,v,hy⟩ := hex
    refine ⟨f Y u v u v, f Y u v v u, fun X i j hx => ?_⟩
    obtain ⟨g,hg⟩ := ExtendTuples.extend (marked Y u v hy) (marked X i j hx)
    have hX : onTuple r g Y = X := Function.Embedding.ext fun t => hg (.inl t)
    have hi : g u = i := hg (.inr true)
    have hj : g v = j := hg (.inr false)
    simpa only [hX,hi,hj] using And.intro (h g Y u v u v) (h g Y u v v u)
  exact ⟨0,0,fun X i j hi => (hex ⟨X,i,j,hi⟩).elim⟩

variable [DecidableEq V]

theorem invariant.fringe_pair (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ a b : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = a ∧ f X i j z x = b := by
  by_cases hex : ∃ y, y ∉ fringe X i j x
  · obtain ⟨y,hy⟩ := hex
    refine ⟨f X i j x y, f X i j y x, fun z hz => ?_⟩
    let g := swap y z
    have hg (a : V) (ha : a ∈ fringe X i j x) : g a = a :=
      swap_apply_of_ne_of_ne (fun e => hy (e ▸ ha)) (fun e => hz (e ▸ ha))
    have hX : onTuple r g X = X := by
      refine Function.Embedding.ext fun t => hg (X t) ?_
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr
        ⟨t,mem_univ _,rfl⟩)))
    have hi := hg i (by simp [fringe])
    have hj := hg j (by simp [fringe])
    have hx := hg x (by simp [fringe])
    have hyz : g y = z := swap_apply_left _ _
    simpa only [hX,hi,hj,hx,hyz] using And.intro (h g X i j x y) (h g X i j y x)
  exact ⟨0,0,fun z hz => (hex ⟨z,hz⟩).elim⟩

theorem invariant.fringe_right (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = c := by
  obtain ⟨a,_,ha⟩ := h.fringe_pair X i j x
  exact ⟨a,fun z hz => (ha z hz).1⟩

theorem invariant.fringe_left (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j z x = c := by
  obtain ⟨_,b,hb⟩ := h.fringe_pair X i j x
  exact ⟨b,fun z hz => (hb z hz).2⟩

end
end Hexagon.Variance

end

-- HexGeometry.lean
section

/-! # Geometric input for the compression in Lemma 16

The assumptions concern one intermediate rotation at the current
dimension. The conclusion only involves the original letters.
-/
namespace Hexagon
open RotationWord Module

def Geometry : Prop :=
  ∀ {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P : ℕ}
    (A : Action J E) (_hp : 100 ≤ P) (_hn : 2 ≤ n) (_hnp : n ≤ P)
    (_hr : finrank ℝ E ≤ P) (_hj : ∀ a, ‖A.step a‖ ≤ (P:ℝ))
    (_hP : A.PowerBound ((P^4)^10) n (error (P^4)))
    (_hR : ∀ u v : List J, u.length ≤ 4*P → v.length ≤ 4*P →
      gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
      gap (A.rot u*A.rot v) (A.rot v*A.rot u) ≤ 1/(P:ℝ)^1700)
    (w : List J) (_hw : w.length ≤ 2*P) (_hlo : cutoff n ≤ gap (A.rot w) 1)
    (_hhi : gap (A.rot w) 1 ≤ 1/10) {m : ℕ} (_hm : 1 ≤ m) (_hm' : m ≤ n^2)
    (_hpw : gap (A.rot w ^ m) 1 ≤ 1/(P:ℝ)^1700),
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
          1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16

end Hexagon


end

-- HexLastBridge.lean
section

/-! # Combining the second and last ranges

After lifting from one smaller action there is no further call to induction.
The original accurate law at the starting radius remains available.
-/
namespace Hexagon.Middle
open Real Equiv WordBall BoundaryDecay Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W R D n : ℕ} {f : Perm V} {B C H c₀ : ℝ}

theorem transfer (hw : 1 ≤ W) (hr : 1 ≤ R)
    (hlog : log R ≤ log W + C*log n*gain n) (B : ℝ) :
    reach n R B ≤ reach n W (C+B) := by
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hw' : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  have h := exp_le_exp.mpr hlog
  rw [exp_log hr',exp_add,exp_log hw'] at h
  apply Nat.floor_mono
  unfold budget
  rw [add_mul,add_mul,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem small_reach (h : Ready S) (hr : 1 ≤ R) (hs : Small S R) (hB : 400 ≤ B) :
    Covers S (reach (Fintype.card V) R B) := by
  refine (small_covers h hr hs).mono (Nat.le_floor ?_)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
    (power_cost (b := 400) h.large (by exact_mod_cast hB))).trans
    (Nat.floor_le (exp_pos _).le)) (Nat.cast_nonneg _)

theorem prepare (h : Ready S) (ha : 100000 ≤ log (log (Fintype.card V)))
    (hH : 10^30 ≤ H) (hw : 1 ≤ W) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (hf : f ∈ ball S W) (hlo : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ (fixed f).card)
    (hup : ((fixed f).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hd : (100/alpha)*log (Fintype.card V) ≤ D) (hdn : D ≤ Fintype.card V)
    (hdt : (D:ℝ) ≤ target (Fintype.card V)) (hr : Sixteen.Ready S W D)
    (hC : 0 ≤ C) (ih : Induction V H C) :
    let n := Fintype.card V
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + (10^27+999/1000*C)*log n*gain n ∧
      (Small S R ∨ target n ≤ exponent S R) := by
  intro n
  have hn : 9 ≤ n := le_trans (by decide) h.degree
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  obtain ⟨U,hu,hlog,ht⟩ := run h.symm hn hL ha hH hw hT hf hlo hup hd hdn hdt hr
  have hg := gain_large hL
  have hb : log U + log n + 999/1000*C*log n*gain n ≤
      log W + (10^27+999/1000*C)*log n*gain n := by
    change log U ≤ log W + 10^26*log n at hlog
    linarith only [hlog,hl,mul_le_mul_of_nonneg_left hg hl.le]
  have hb' : log U ≤ log W + (10^27+999/1000*C)*log n*gain n := by
    have hpos : 0 ≤ gain n := zero_le_one.trans hg
    linarith only [hb,hl,show 0 ≤ C*log n*gain n by positivity]
  rcases ht with hs | hc | ht'
  · exact ⟨U,hu,hb',Or.inl hs⟩
  · obtain ⟨X,hx,hcost,hgain⟩ := lift hL ha (hw.trans hu) hC hc ih
    exact ⟨X,hu.trans hx,hcost.trans hb,Or.inr hgain⟩
  · exact ⟨U,hu,hb',Or.inr ht'⟩

/-- From a retained word and a law to the final radius. The input on
prefixes is asked for only after reaching the last volume threshold. -/
theorem after_word (h : Ready S) (ha : 100000 ≤ log (log (Fintype.card V)))
    (hH : 10^30 ≤ H) (hw : 1 ≤ W) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (hf : f ∈ ball S W) (hlo : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ (fixed f).card)
    (hup : ((fixed f).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hd : (100/alpha)*log (Fintype.card V) ≤ D) (hdn : D ≤ Fintype.card V)
    (hdt : (D:ℝ) ≤ target (Fintype.card V)) (hr : Sixteen.Ready S W D)
    (hC : 0 ≤ C) (ih : Induction V H C) (hc : 0 < c₀)
    (hp : ∀ U, W ≤ U → target (Fintype.card V) ≤ exponent S U → Sixteen.Ready S U D →
      Last.PrefixInput S U (1/log (log (Fintype.card V))) c₀) :
    Covers S (reach (Fintype.card V) W (10^27+999/1000*C+Last.cost (Last.coefficient c₀))) := by
  obtain ⟨R,hwR,hlog,hend⟩ := prepare h ha hH hw hT hf hlo hup hd hdn hdt hr hC ih
  have hR := hw.trans hwR
  refine Covers.mono ?_ (transfer hw hR hlog (Last.cost (Last.coefficient c₀)))
  rcases hend with hs | ht
  · apply small_reach h hR hs
    have hc' := Last.coefficient_pos hc
    unfold Last.cost
    linarith only [show 0 < (2+Last.coefficient c₀)/Last.coefficient c₀ by positivity]
  · exact Last.reach_of_prefix h hR hc ht (hp R hwR ht (hr.mono hwR le_rfl hdn))

end Hexagon.Middle

end

-- HexLastHub.lean
section

/-! # Inputs for the induction on the degree

The smaller actions are only known to be nine-transitive and their
generating sets may be large. All estimates in this part therefore
use the same hypotheses on the action.
-/
namespace Hexagon.Induct
open Real WordBall Equiv Sixteen Diameter
noncomputable section

structure Frame {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  nine : Nine S
  degree : 10^16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)
  logs : 100000 ≤ log (log (Fintype.card V))

def base (n : ℕ) := ⌈(100/alpha)*log n⌉₊
def mark (n : ℕ) := ⌈log n^4⌉₊

/-- A first accurate law at a polynomial radius suffices. -/
def Initial (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → H*log n ≤ exponent S R →
      ∃ W : ℕ, R ≤ W ∧ log W ≤ log R + B*log n ∧
        (Small S W ∨ Sixteen.Ready S W (base n))

/-- Stop at the first smaller action, before applying induction. -/
def First (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → H*log n ≤ exponent S W → Sixteen.Ready S W (base n) →
      ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + B*log n ∧
        (Small S R ∨ 4*(mark n:ℝ) ≤ exponent S R ∨ Child S R H (19*log (log n)))

def Prefix (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → Middle.target n ≤ exponent S W →
      Sixteen.Ready S W (mark n) → Last.PrefixInput S W (1/log (log n)) c

def Recurse (V : Type) [Fintype V] [DecidableEq V] (H C : ℝ) : Prop :=
  ∀ (Y : Finset V) (P : Finset (Perm ↥Y)), 9 ≤ Y.card → Y.card < Fintype.card V →
    (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → H*log Y.card ≤ exponent P 1 →
    Covers P ⌊budget Y.card C⌋₊

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R W : ℕ} {A B C H : ℝ}

theorem Frame.nine_le (h : Frame S) : 9 ≤ Fintype.card V :=
  le_trans (by decide) h.degree

theorem Frame.pos (h : Frame S) : 0 < log (Fintype.card V) := by
  linarith only [h.large]

theorem Frame.small (h : Frame S) (hr : 1 ≤ R) (hs : Small S R) (hB : 400 ≤ B) :
    Covers S (reach (Fintype.card V) R B) := by
  obtain ⟨a,ha,hne,hsize⟩ := hs
  refine Covers.mono (proposition_three h.symm h.nine h.degree R hr a ha hne hsize) (Nat.le_floor ?_)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
    (power_cost (b := 400) h.large (by exact_mod_cast hB))).trans
    (Nat.floor_le (exp_pos _).le)) (Nat.cast_nonneg _)

theorem Frame.increase (h : Frame S) (hab : A ≤ B) :
    reach (Fintype.card V) W A ≤ reach (Fintype.card V) W B := by
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab h.pos.le)
    (zero_le_one.trans (gain_large h.large)))

theorem Recurse.specialize (ih : Recurse V H C) : Middle.Induction V H C :=
  fun Y P hy hlt _ _ => ih Y P hy hlt

theorem Frame.cost (h : Frame S) (hw : 1 ≤ W) (hr : W ≤ R)
    (hlog : log R ≤ log W + A*log (Fintype.card V)*gain (Fintype.card V))
    (hcost : A+B ≤ C) (hc : Covers S (reach (Fintype.card V) R B)) :
    Covers S (reach (Fintype.card V) W C) :=
  hc.mono ((Middle.transfer hw (hw.trans hr) hlog B).trans (h.increase hcost))

end
end Hexagon.Induct

end

-- HexLastLarge.lean
section

/-! # A large order from one accurate law

Use one disjoint cycle of each length through ⌈10 log n⌉. The direct
sum of finite cyclic types records all marked points and avoids a
choice of labels for the rest. -/
namespace Hexagon.Middle
open Equiv Finset Real WordBall LowDegree

theorem many_lengths {n m : ℕ} (hL : 100000000 ≤ log n)
    (hm : m = ⌈10*log n⌉₊) :
    n < Nat.lcmUpto m ∧ m^2 ≤ ⌈log n^4⌉₊ := by
  have hp : 0 < log n := by linarith only [hL]
  have hl : 10*log n ≤ (m:ℝ) := hm.symm ▸ Nat.le_ceil _
  constructor
  · have hn : (0:ℝ) < n := Nat.cast_pos.mpr
      ((by decide : 0 < 100000000).trans_le (Five.n_of_log _ hL))
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < ((m:ℝ)+1)/4)
    rw [log_div (by positivity) (by norm_num)] at hlog
    have hg := Chebyshev.psi_ge m
    rw [Chebyshev.psi_eq_log_lcmUpto] at hg
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply (log_lt_log_iff hn (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))).mp
    linarith only [hl,hL,hg,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]
  · have hs : (m:ℝ) ≤ (log n)^2 := by
      rw [hm]
      have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * log n by positivity)
      nlinarith only [h,hL]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
      ((show ((log n)^2)^2 = log n^4 by ring).le.trans (Nat.le_ceil _))

abbrev Blocks (m : ℕ) := Σ i : Fin m, Fin (i.val+1)

theorem blocks_fit (m : ℕ) : Fintype.card (Blocks m) ≤ m^2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin m, m := sum_le_sum fun i _ => by rw [Fintype.card_fin]; exact i.isLt
    _ = m^2 := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]

variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W D m : ℕ}

omit [Fintype V] [DecidableEq V] in
open Fin.NatCast in
theorem forced_order (e : Blocks m ↪ V) (g : Perm V)
    (hg : ∀ (i : Fin m) (j : Fin (i.val+1)), g (e ⟨i,j⟩) = e ⟨i,j+1⟩) :
    Nat.lcmUpto m ∣ orderOf g := by
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  let i : Fin m := ⟨d-1, by omega⟩
  have h (k : ℕ) : (g^k) (e ⟨i,0⟩) = e ⟨i,(Nat.cast k:Fin (i.val+1))⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : (Nat.cast k : Fin (i.val + 1)) + 1 = Nat.cast (k+1) := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_natCast,Fin.val_natCast,Fin.val_one',← Nat.add_mod]
      rw [pow_succ',Perm.mul_apply,ih,hg,hsucc]
  have hp := h (orderOf g)
  rw [pow_orderOf_eq_one,Perm.one_apply] at hp
  have ht : (Nat.cast (orderOf g) : Fin (i.val+1)) = 0 := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hp.symm)).2
  have ha := Fin.natCast_eq_zero.mp ht
  rwa [show i.val+1 = d by unfold i; simp; omega] at ha

theorem large_word (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ log (Fintype.card V)) (hd : ⌈log (Fintype.card V)^4⌉₊ ≤ D)
    (hn : D ≤ Fintype.card V) (hr : Sixteen.Ready S W D) :
    ∃ g ∈ ball S (2*W), Fintype.card V < orderOf g := by
  let m := ⌈10*log (Fintype.card V)⌉₊
  obtain ⟨h₁,h₂⟩ := many_lengths (m:=m) hL rfl
  let k := Fintype.card (Blocks m)
  have hkm : k ≤ D := (blocks_fit m).trans (h₂.trans hd)
  have hm : 0 < m := Nat.ceil_pos.mpr (by linarith only [hL])
  have hk : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨⟨⟨0,hm⟩,0⟩⟩
  obtain ⟨σ,hσ,_,ha⟩ := hr.mono le_rfl hkm hn
  obtain ⟨e⟩ : Nonempty (Blocks m ↪ V) :=
    Function.Embedding.nonempty_of_card_le (hkm.trans hn)
  let b : Fin k ≃ Blocks m := (Fintype.equivFin _).symm
  let τ : Perm (Blocks m) := Equiv.sigmaCongrRight (fun i => Equiv.addRight (1:Fin (i.val+1)))
  obtain ⟨g,hg,hgp⟩ := reach_accurate hs hk hσ ha
    (b.toEmbedding.trans e) ((b.trans τ).toEmbedding.trans e)
  refine ⟨g,hg,h₁.trans_le (Nat.le_of_dvd (orderOf_pos _) (forced_order e g ?_))⟩
  intro i j
  obtain ⟨x,hx⟩ := b.surjective ⟨i,j⟩
  have h : g (e (b x)) = e (τ (b x)) := hgp x
  rw [hx] at h
  exact h

end Hexagon.Middle

end

-- HexLastMimic.lean
section

/-! # A law on words fixing a prefix

The two laws below can be supported on permutations with exactly the
same number of moved points. This lets the orbit argument use a
constant multiplier for every edge of a path.
-/
namespace Hexagon.Anchor
open Equiv Real LowDegree Law WordBall Induct
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}

def width (n : ℕ) := ⌈10*log n⌉₊
def error (n : ℕ) := exp (-1000*(log n)^2)

def fixes (P : Tuple V i) (g : Perm V) : Prop := ∀ j, g (P j) = P j

def localOn (U : Finset V) (f : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ x ∈ U, g x = h x) → f g = f h

structure Witness (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) where
  κ : Prob V
  ρ : Prob V
  d : ℕ
  many : 51*Fintype.card V < 100*d
  supported : κ.Supported S (4*R)
  fixed : ∀ g, κ.w g ≠ 0 → fixes P g ∧ g.support.card = d
  model : ∀ g, ρ.w g ≠ 0 → fixes P g ∧ g.support.card = d
  symm : ∀ t, fixes P t → ∀ g, ρ.w (t*g*t⁻¹) = ρ.w g
  approx : ∀ U : Finset V, U.card ≤ width (Fintype.card V) →
    ∀ f : Perm V → ℝ, localOn U f → (∀ g, |f g| ≤ 1) →
      |κ.E f - ρ.E f| ≤ error (Fintype.card V)

def law (S : Finset (Perm V)) (R i : ℕ) : Prop :=
  ∃ G : Finset (Tuple V i),
    ((Finset.univ \ G).card:ℝ) ≤ error (Fintype.card V)*Fintype.card (Tuple V i) ∧
      ∀ P ∈ G, Nonempty (Witness S R P)

def LemmaSeven : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → Middle.target n ≤ exponent S R →
      Sixteen.Ready S R (mark n) → ¬ Small S (12*R) →
      ∀ i : ℕ, (i:ℝ) ≤ (1-(log (exponent S R)/log n)/100000000/4)*exponent S R →
      law S R i

theorem error_small {n : ℕ} (hL : 100000000 ≤ log n) :
    error n ≤ (n:ℝ)^(-100:ℝ) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le (Sixteen.two_le n hL))
  rw [error,rpow_def_of_pos hn,exp_le_exp]
  nlinarith only [hL]

end
end Hexagon.Anchor

end

-- HexLastPeriod.lean
section

/-! # A power with many fixed points

If every period class has size below X, then every period is below X
and there are at most X classes. Use X² ≤ n. -/
namespace Hexagon.Middle
open Finset Equiv Real WordBall Seventeen BoundaryDecay
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W D : ℕ}

theorem frequent_period (g : Perm V) (hn : 1 ≤ Fintype.card V)
    {X : ℝ} (hx : 0 ≤ X) (hsq : X^2 ≤ Fintype.card V) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ Fintype.card V ∧ X ≤ ((fixed (g^d)).card:ℝ) := by
  let f (x : V) := orderOf (g.cycleOf x)
  let D := univ.image f
  let w (d : ℕ) := (univ.filter fun x => f x = d).card
  have hD : D.Nonempty := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn
    exact ⟨f x,mem_image_of_mem f (mem_univ x)⟩
  have hd (d) (hd : d ∈ D) : 1 ≤ d ∧ d ≤ Fintype.card V ∧ d ≤ w d := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    exact ⟨orderOf_pos _,period_le _ _,by simpa [w,f] using period_class g 0 x (by simp)⟩
  have hs (d) : w d ≤ (fixed (g^d)).card := by
    refine card_le_card fun x h => mem_filter.mpr ⟨mem_univ _,(power_fixes g x d).mpr ?_⟩
    exact (mem_filter.mp h).2.dvd
  by_contra! he
  have hu (d) (h : d ∈ D) : (w d:ℝ) < X :=
    (Nat.cast_le.mpr (hs d)).trans_lt (he d (hd d h).1 (hd d h).2.1)
  have hsub : D ⊆ Icc 1 ⌊X⌋₊ := fun d h =>
    mem_Icc.mpr ⟨(hd d h).1,Nat.le_floor ((Nat.cast_le.mpr (hd d h).2.2).trans (hu d h).le)⟩
  have hc : D.card ≤ ⌊X⌋₊ := by simpa using card_le_card hsub
  have heq : (∑ d ∈ D, w d) = Fintype.card V := by
    unfold w
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun x h => mem_image_of_mem _ h),
      card_univ]
  have hc' := (Nat.cast_le.mpr hc).trans (Nat.floor_le hx)
  exact hsq.not_gt (calc
    (Fintype.card V:ℝ) = ∑ d ∈ D, (w d:ℝ) := by exact_mod_cast heq.symm
    _ < ∑ _d ∈ D, X := sum_lt_sum_of_nonempty hD hu
    _ = (D.card:ℝ)*X := by rw [sum_const,nsmul_eq_mul]
    _ ≤ X^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hc' hx)

theorem powered_word (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ log (Fintype.card V)) (hd : ⌈log (Fintype.card V)^4⌉₊ ≤ D)
    (hn : D ≤ Fintype.card V) (hr : Sixteen.Ready S W D) :
    let n := Fintype.card V
    ∃ g ∈ ball S (2*W*n), g ≠ 1 ∧ (n:ℝ)^((49:ℝ)/100) ≤ (fixed g).card := by
  intro n
  have hn' : 1 ≤ n := le_trans (by decide) (Five.n_of_log _ hL)
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨g,hg,ho⟩ := large_word hs hL hd hn hr
  have hpow : ((n:ℝ)^((49:ℝ)/100))^2 ≤ (n:ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact (rpow_le_rpow_of_exponent_le hp (by norm_num : (49:ℝ)/100*(2:ℕ) ≤ 1)).trans_eq
      (rpow_one _)
  obtain ⟨d,h₁,h₂,hf⟩ := frequent_period g hn' (by positivity) hpow
  exact ⟨g^d,ball_mono (Nat.mul_le_mul_left _ h₂) (word_power hg d),
    fun h => (h₂.trans_lt ho).not_ge (Nat.le_of_dvd h₁ (orderOf_dvd_iff_pow_eq_one.mpr h)),hf⟩

end Hexagon.Middle

end

-- HexLastSecond.lean
section

/-! # Constructing the retained word in one polynomial enlargement -/
namespace Hexagon.Induct
open Equiv Finset Real WordBall BoundaryDecay Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ}

theorem mark_bounds (h : Frame S) :
    let n := Fintype.card V
    let L := log n
    L ≤ (base n:ℝ) ∧ base n ≤ mark n ∧ mark n ≤ n ∧
      (mark n:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) ∧
      (mark n:ℝ) ≤ Middle.target n ∧ log (mark n) ≤ 10*log L := by
  intro n L
  have hl : 100000000 ≤ L := h.large
  have hl' : 1 ≤ L := by linarith only [hl]
  have ha : 100000 ≤ log L := h.logs
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) h.nine_le)
  have hb : (base n:ℝ) ≤ L^3 := (Sixteen.start_degree n hl ha).2.2.1
  have hm : L^4 ≤ (mark n:ℝ) := Nat.le_ceil _
  have hs : (mark n:ℝ) ≤ L^5 := by
    have hu : 4*(mark n:ℝ) ≤ 5*L^4 := (Sixteen.threshold n hl).1
    rw [pow_succ L 4]
    linarith only [hu,mul_le_mul_of_nonneg_left hl (show 0 ≤ L^4 by positivity),hm,
      show 0 ≤ L^4 by positivity]
  have hL : L ≤ (base n:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold L
    norm_num [alpha,eta]
    linarith only [h.pos]
  have hM : base n ≤ mark n := Nat.cast_le.mp
    (hb.trans ((pow_le_pow_right₀ hl' (by decide : 3 ≤ 4)).trans hm))
  have hp := (zero_lt_one.trans_le hl').trans_le (hL.trans (Nat.cast_le.mpr hM))
  have hc : (mark n:ℝ) ≤ (n:ℝ)^((1:ℝ)/1000) := by
    have hbound := (Sixteen.threshold n hl).1.trans (Sixteen.threshold n hl).2.1
    exact (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 4)).trans
      (hbound.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have ht := log_le_log hp hs
  rw [log_pow,Nat.cast_ofNat] at ht
  refine ⟨hL,hM,Nat.cast_le.mp (hc.trans ((rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (rpow_one _))),hc,?_,by linarith only [ht,ha]⟩
  change (mark n:ℝ) ≤ exp (L/log L)
  rw [← log_le_iff_le_exp hp,le_div_iff₀ (by linarith only [ha] : 0 < log L)]
  have hh : 5*(log L)^2 ≤ L := by
    have hu := log_le_sub_one_of_pos (by positivity : 0 < √L/10)
    rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity)] at hu
    have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
    have hh : 3*log L ≤ √L := by linarith only [hu,h10,ha]
    have hn := pow_le_pow_left₀ (by linarith only [ha]) hh 2
    rw [sq_sqrt (by positivity)] at hn
    linarith only [hn,sq_nonneg (log L)]
  linarith only [hh,mul_le_mul_of_nonneg_right ht (by linarith only [ha] : 0 ≤ log L)]

theorem word_radius (n W : ℕ) (hn : 9 ≤ n) :
    2*W*n ≤ W*n^4 ∧ ⌊3*((2*W*n:ℕ):ℝ)*log n⌋₊ ≤ W*n^4 := by
  have h : 6 ≤ n^2 := by nlinarith
  have hu : 6*W*n*n ≤ W*n^4 := by
    calc
      _ = W*n^2*6 := by ring
      _ ≤ W*n^2*n^2 := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  refine ⟨le_trans ?_ hu,Nat.floor_le_of_le ?_⟩
  · exact (Nat.mul_le_mul_right n (Nat.mul_le_mul_right W (by decide : 2 ≤ 6))).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  · have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hc := Nat.cast_le (α:=ℝ) |>.mpr hu
    push_cast at *
    refine le_trans (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hp).trans
      (sub_le_self _ zero_le_one)) (by positivity)) ?_
    exact (by ring_nf; linarith only [hc])

theorem retained (h : Frame S) (hr : Sixteen.Ready S W (mark (Fintype.card V))) :
    let n := Fintype.card V
    let R := W*n^4
    Small S R ∨ ∃ f ∈ ball S R, (n:ℝ)^((49:ℝ)/100) ≤ (fixed f).card ∧
      ((fixed f).card:ℝ) ≤ (n:ℝ)^((999:ℝ)/1000) := by
  intro n R
  obtain ⟨hL,hb,hd,_⟩ := mark_bounds h
  obtain ⟨g,hg,he,hlo⟩ := powered_word h.symm h.large le_rfl hd hr
  obtain ⟨h₁,h₂⟩ := word_radius n W h.nine_le
  by_cases hmov : 51*n < 100*g.support.card
  swap
  · exact Or.inl ⟨g,ball_mono h₁ hg,he,le_of_not_gt hmov⟩
  right
  by_cases hu : ((fixed g).card:ℝ) ≤ (n:ℝ)^((999:ℝ)/1000)
  · exact ⟨g,ball_mono h₁ hg,hlo,hu⟩
  obtain ⟨p,hp,_,ha⟩ := hr
  have hn : 9 ≤ n := h.nine_le
  have hc : W ≤ 2*W*n := (by omega : W ≤ 2*W).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [show g.support = univ.filter (fun x => g x ≠ x) by ext; simp] at hmov
  obtain ⟨f,hf,hf₁,hf₂⟩ := lemma_fifteen_of_accurate h.symm h.large p hp hc
    (hL.trans (Nat.cast_le.mpr hb)) hd ha g hg (lt_of_not_ge hu) hmov
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact ⟨f,ball_mono h₂ hf,(rpow_le_rpow_of_exponent_le hn' (by norm_num :
    (49:ℝ)/100 ≤ 98/100)).trans hf₁,hf₂⟩

end Hexagon.Induct

end

-- HexLastSeed.lean
section

/-! # A single separating point for the two generators

Coding a lift by its inverse at one point and its two commutators
suffices. All the binary words in the two generators must have
distinct images at the chosen point. -/
namespace Hexagon.Seed
open Finset Equiv Real WordBall LowDegree BoundaryDecay Twelve
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    {S : Finset (Perm V)} {U W j : ℕ} {F : ℝ}

theorem separate (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hf : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hu : 0 ≤ F) (hc : (Fintype.card ι:ℝ)^2 * F < Fintype.card V)
    (g : ι → Perm V) (hg : ∀ a, g a ∈ ball S W) (hi : Function.Injective g) :
    ∃ z : V, Function.Injective fun a => g a z := by
  classical
  let bad (p : ι × ι) := if p.1 = p.2 then (∅ : Finset V) else fixed ((g p.2)⁻¹ * g p.1)
  have hh (p : ι × ι) : ((bad p).card:ℝ) ≤ F := by
    unfold bad
    split
    · simpa using hu
    · rename_i hne
      exact hf _ (quotient_mem hs (hg p.1) (hg p.2)) (fun h => hne (hi (inv_mul_eq_one.mp h).symm))
  have hsmall : (univ.biUnion bad).card < Fintype.card V := by
    refine Nat.cast_lt (α:=ℝ) |>.mp (lt_of_le_of_lt ?_ hc)
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum fun p _ => hh p).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq])
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion bad).card < (univ : Finset V).card by simpa using hsmall)
  refine ⟨z,fun a b he => ?_⟩
  by_contra hne
  apply hz
  refine mem_biUnion.mpr ⟨(a,b),mem_univ _,?_⟩
  simp only [bad,hne,↓reduceIte]
  exact mem_filter.mpr ⟨mem_univ _,(show (g b)⁻¹ (g a z) = z by
    rw [show g a z = g b z from he]; exact (g b).symm_apply_apply _)⟩

private def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (8*U)).filter (fun g => onTuple j g x = x)

/-- Each tuple image has at least as many representatives as there
are short words fixing the original tuple. -/
private theorem product_count (x : Tuple V j) :
    (Eleven.imagesOf S U x).card * (stab S U x).card ≤ (ball S (10*U)).card := by
  let Y := Eleven.imagesOf S U x
  have hy (y : ↥Y) : ∃ g ∈ ball S U, onTuple j g x = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S U x) → ↥(ball S (10*U)) :=
    fun a => ⟨g a.1 * a.2.val, ball_mono (by omega : U + 8*U ≤ 10*U)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥(stab S U x)) : onTuple j (f a).val x = a.1.val := by
    change onTuple j (g a.1 * a.2.val) x = _
    rw [onTuple_mul, (mem_filter.mp a.2.property).2, he]
  have hinj : Function.Injective f := by
    rintro ⟨y,a⟩ ⟨z,b⟩ h
    have hyz : y = z := Subtype.ext ((hf (y,a)).symm.trans
      ((congrArg (fun t => onTuple j t.val x) h).trans (hf (z,b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

private def comm (v h : Equiv.Perm V) := (v*h)⁻¹ * (h*v)

private theorem comm_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (v h : Equiv.Perm V) (hv : v ∈ ball S (2*U)) (hh : h ∈ ball S (2*U))
    (he : ∀ t, v (h (x t)) = h (v (x t))) :
    comm v h ∈ stab S U x := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact ball_mono (by omega : 2*(2*U + 2*U) ≤ 8*U)
      (quotient_mem hs (WordBall.mul_mem hh hv) (WordBall.mul_mem hv hh))
  · have hfix : onTuple j (h*v) x = onTuple j (v*h) x :=
      Function.Embedding.ext fun t => (he t).symm
    rw [comm, onTuple_mul, hfix, ← onTuple_mul, inv_mul_cancel, onTuple_one]

omit [Fintype V] [DecidableEq V] in
private theorem commute {a b h : Equiv.Perm V} (he : comm a h = comm b h) :
    (b*a⁻¹)*h = h*(b*a⁻¹) := by
  simp only [comm, mul_inv_rev, mul_assoc] at he
  have he' : a⁻¹ * (h*a) = b⁻¹ * (h*b) := mul_left_cancel he
  suffices ((b*a⁻¹)*h)*a = (h*(b*a⁻¹))*a from mul_right_cancel this
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [he', mul_inv_cancel_left]


omit [Fintype V] [DecidableEq V] in
private lemma comm_prod (d : Perm V) (h : Bool → Perm V) (he : ∀ b, d*h b = h b*d)
    (w : List Bool) : d*(w.map h).prod = (w.map h).prod*d := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,he,mul_assoc,ih,mul_assoc]

theorem code (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (t : ℕ) (ht : 1 ≤ t) (htj : 2*t ≤ j)
    (hf : ∀ g ∈ ball S (2*(2*U*t)), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hF : 0 ≤ F) (hlo : F < (2:ℝ)^t) (hhi : ((2:ℝ)^t)^2 * F < Fintype.card V) :
    ∃ C : ℕ, 1 ≤ C ∧ (j-2*t).factorial ≤ Fintype.card V * C^25 ∧
      (Fintype.card V).descFactorial j * C ≤ 2*(ball S (10*U)).card := by
  obtain ⟨h,_,v,words,hb,_,hv,hvB,hcomm,hw,hi,_⟩ := seeds hs x hx t ht htj
  let f (a : Fin t → Bool) := ((words a).map h).prod
  have hw' (a) : f a ∈ ball S (2*U*t) :=
    ball_mono (Nat.mul_le_mul_left _ (hw a)) (word_length hb _)
  obtain ⟨z,hz⟩ := separate hs hf hF (by simpa using hhi :
    (Fintype.card (Fin t → Bool):ℝ)^2 * F < Fintype.card V) f hw' hi
  have hc : 1 ≤ (stab S U x).card := card_pos.mpr
    ⟨1,mem_filter.mpr ⟨one_mem _ _,onTuple_one _ _⟩⟩
  refine ⟨(stab S U x).card,hc,?_,?_⟩
  · let enc (a : Perm (Fin (j-2*t))) : V × (Bool → ↥(stab S U x)) :=
      ((v a)⁻¹ z, fun b => ⟨comm (v a) (h b),
        comm_mem hs x _ _ (hvB a) (hb b) (hcomm a b)⟩)
    have hinj : Function.Injective enc := by
      intro a b he
      have he' : (v a)⁻¹ z = (v b)⁻¹ z := congrArg Prod.fst he
      let d := v b * (v a)⁻¹
      have hbase : d z = z := by
        change v b ((v a)⁻¹ z) = z
        rw [he']
        exact (v b).apply_symm_apply _
      have heq (i) : d*h i = h i*d :=
        commute (congrArg Subtype.val (congrFun (congrArg Prod.snd he) i))
      have hball : d ∈ ball S (2*(2*U*t)) := by
        have hl := Nat.le_mul_of_pos_right (2*U) ht
        exact ball_mono (by omega : 2*U+2*U ≤ 2*(2*U*t))
          (WordBall.mul_mem (hvB b) (inv_mem hs (hvB a)))
      have hone : d = 1 := by
        by_contra hdne
        have hh : Fintype.card (Fin t → Bool) ≤ (fixed d).card := by
          refine Fintype.card_le_of_injective
            (fun w => (⟨f w z,mem_filter.mpr ⟨mem_univ _,?_⟩⟩ : ↥(fixed d))) ?_ |>.trans_eq
              (Fintype.card_coe _)
          · change (d*f w) z = f w z
            rw [show d*f w = f w*d from comm_prod d h heq (words w),Perm.mul_apply,hbase]
          · exact fun a b h => hz (congrArg Subtype.val h)
        simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hh
        exact hlo.not_ge ((by exact_mod_cast hh : (2:ℝ)^t ≤ (fixed d).card).trans (hf d hball hdne))
      exact hv (mul_inv_eq_one.mp hone).symm
    have hcard := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Fintype.card_perm,Fintype.card_fin] at hcard
    exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by decide)))
  · rw [WordBall.label_card] at hx
    refine (Nat.mul_le_mul_right _ hx.le).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (product_count x)

end
end Hexagon.Seed

end

-- HexLastSlice.lean
section

/-! # Restricting a transition matrix to one movement count

No regularity of a conjugacy class is assumed. A single relatively
frequent positive movement count suffices, at a loss of order n.
-/
namespace Hexagon.Anchor
open Equiv LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {s d : ℕ} {δ : ℝ}

theorem conjugate_size (h g : Perm V) : (h*g*h⁻¹).support.card = g.support.card := by
  have he : (h*g*h⁻¹).support = g.support.map h.toEmbedding := by
    ext x
    rw [Perm.mem_support,mem_map]
    constructor
    · intro hx
      refine ⟨h⁻¹ x,Perm.mem_support.mpr ?_,h.apply_symm_apply x⟩
      intro h'
      apply hx
      rw [Perm.mul_apply,Perm.mul_apply,h']
      exact h.apply_symm_apply x
    · rintro ⟨y,hy,rfl⟩
      change h (g (h⁻¹ (h y))) ≠ h y
      simpa using (Perm.mem_support.mp hy)
  rw [he,card_map]

def cut (p : Prob V) (d : ℕ) (g : Perm V) := if g.support.card = d then p.w g else 0
def weight (p : Prob V) (d : ℕ) := ∑ g, cut p d g

theorem cut_nn (p : Prob V) (d : ℕ) (g : Perm V) : 0 ≤ cut p d g := by
  unfold cut
  split
  · exact p.nonneg g
  exact le_rfl

theorem choose_weight (p : Prob V) (hn : 1 < Fintype.card V) (hp : p.w 1 ≤ 1/2) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card V ∧ 1/2 ≤ Fintype.card V * weight p d := by
  let n := Fintype.card V
  have ht : ∑ d ∈ range (n+1), weight p d = 1 := by
    unfold weight
    rw [sum_comm]
    refine Eq.trans ?_ p.total
    refine sum_congr rfl fun g _ => ?_
    have hg : g.support.card ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    simp [cut,hg]
  have hz : weight p 0 = p.w 1 := by simp [weight,cut]
  let D := (range (n+1)).erase 0
  have h0 : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  have hc : D.card = n := by unfold D; rw [card_erase_of_mem h0,card_range]; omega
  obtain ⟨d,hd,hm⟩ := D.exists_max_image (weight p)
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_range.mpr (by unfold n; omega)⟩⟩
  have ha : (∑ k ∈ D, weight p k) + weight p 0 = 1 :=
    (sum_erase_add _ _ h0).trans ht
  have hb := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,hc] at hb
  obtain ⟨hd',h⟩ := mem_erase.mp hd
  exact ⟨d,Nat.pos_of_ne_zero hd',Nat.le_of_lt_succ (mem_range.mp h),
    by change 1/2 ≤ (n:ℝ)*weight p d; linarith only [ha,hb,hz,hp]⟩

def conditioned (p : Prob V) (d : ℕ) (h : 0 < weight p d) : Prob V where
  w g := cut p d g / weight p d
  nonneg g := div_nonneg (cut_nn p d g) h.le
  total := by rw [← sum_div]; exact div_self h.ne'

theorem conditioned_mem {p : Prob V} {h : 0 < weight p d} {g : Perm V}
    (hg : (conditioned p d h).w g ≠ 0) : p.w g ≠ 0 ∧ g.support.card = d := by
  by_cases he : g.support.card = d
  · exact ⟨fun hz => hg (by simp [conditioned,cut,he,hz]),he⟩
  exact False.elim (hg (by simp [conditioned,cut,he]))

def entry (p : Prob V) (d : ℕ) (z t : Tuple V s) :=
  ∑ g, if onTuple s g z = t then cut p d g else 0

theorem entry_le (p : Prob V) (d : ℕ) (z t : Tuple V s) : |entry p d z t| ≤ 1 := by
  have h : 0 ≤ entry p d z t :=
    sum_nonneg fun g _ => by split; exact cut_nn p d g; exact le_rfl
  rw [abs_of_nonneg h]
  refine le_trans ?_ p.total.le
  refine sum_le_sum fun g _ => ?_
  unfold cut
  split_ifs <;> first | exact le_rfl | exact p.nonneg _

theorem test_lift (hs : s ≤ Fintype.card V) (U : Finset V) (hu : U.card ≤ s)
    (f : Perm V → ℝ) (hf : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
    ∃ (z : Tuple V s) (a : Tuple V s → ℝ), (∀ t, |a t| ≤ 1) ∧
      ∀ g : Perm V, f g = a (onTuple s g z) := by
  classical
  obtain ⟨B,hB,hc⟩ := exists_superset_card_eq hu hs
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)).symm
  let z : Tuple V s := e.toEmbedding.trans (Function.Embedding.subtype _)
  let a (t : Tuple V s) := if h : ∃ g, onTuple s g z = t then f h.choose else 0
  refine ⟨z,a,fun t => ?_,fun g => ?_⟩
  · unfold a
    split
    · exact hb _
    simp
  have hex : ∃ g', onTuple s g' z = onTuple s g z := ⟨g,rfl⟩
  unfold a
  rw [dif_pos hex]
  apply hf
  intro x hx
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hB hx⟩
  have hh : g (e j).val = hex.choose (e j).val := DFunLike.congr_fun hex.choose_spec.symm j
  rwa [hj] at hh

theorem test_compare {p q : Prob V} (hs : s ≤ Fintype.card V) (hδ : 0 ≤ δ)
    (he : ∀ z t : Tuple V s, |entry p d z t - entry q d z t| ≤ δ)
    (U : Finset V) (hu : U.card ≤ s) (f : Perm V → ℝ) (hf : localOn U f)
    (hb : ∀ g, |f g| ≤ 1) :
    |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ (Fintype.card V:ℝ)^s*δ := by
  obtain ⟨z,a,ha,h⟩ := test_lift hs U hu f hf hb
  have hsum (u : Prob V) : (∑ g, cut u d g * f g) = ∑ t, entry u d z t * a t := by
    simp only [entry,sum_mul]
    rw [sum_comm (s := (univ : Finset (Tuple V s)))]
    exact sum_congr rfl fun g _ => by simp [h g,ite_mul]
  rw [hsum,hsum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Tuple V s, δ := by
      refine sum_le_sum fun t _ => ?_
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha t)).trans (he z t)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,label_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _) hδ

theorem condition_compare {p q : Prob V} {a b : ℝ}
    (hp : 0 < weight p d) (hq : 0 < weight q d)
    (h₁ : |weight p d-weight q d| ≤ a) (h₂ : 2*a ≤ b*weight p d)
    (f : Perm V → ℝ) (hb : ∀ g, |f g| ≤ 1)
    (h₃ : |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ a) :
    |(conditioned p d hp).E f - (conditioned q d hq).E f| ≤ b := by
  have he (u : Prob V) (h : 0 < weight u d) :
      weight u d*(conditioned u d h).E f = ∑ g, cut u d g * f g := by
    rw [Prob.E,mul_sum]
    refine sum_congr rfl fun g _ => ?_
    change _ * (cut u d g / weight u d * f g) = _
    rw [← mul_assoc,mul_div_cancel₀ _ h.ne']
  rw [← he p hp,← he q hq] at h₃
  have h₄ := mul_le_of_le_one_right (abs_nonneg (weight p d-weight q d))
    ((conditioned q d hq).abs_E_le f hb)
  rw [← abs_mul] at h₄
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← show ∀ x, |weight p d*x| = weight p d*|x| from
    fun x => by rw [abs_mul,abs_of_pos hp]]
  apply abs_le.mpr
  constructor <;> linarith only [h₂,(abs_le.mp (h₄.trans h₁)).1,(abs_le.mp (h₄.trans h₁)).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2]

end
end Hexagon.Anchor

end

-- HexLastToEnd.lean
section

/-! # Reaching the retained degree and leaving the middle range

The iteration on the sum of the logs also handles the one-time
increase to the marked degree. The first coordinate is constant
in this application.
-/
namespace Hexagon.Induct
open Real Equiv WordBall Diameter Sixteen Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {H C : ℝ}

theorem up_to_mark (h : Frame S) (hw : 1 ≤ W)
    (ht : 4*(mark (Fintype.card V):ℝ) ≤ exponent S W)
    (hr : Sixteen.Ready S W (base (Fintype.card V))) :
    let n := Fintype.card V
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^26*log n ∧
      (Small S R ∨ Sixteen.Ready S R (mark n)) := by
  intro n
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  obtain ⟨hd,hb,hm,hcap,hmt,_⟩ := mark_bounds h
  have hd' : 1 ≤ base n := by
    exact_mod_cast (show 1 ≤ (base n:ℝ) by change L ≤ (base n:ℝ) at hd; linarith only [hL,hd])
  let Good (R d : ℕ) := base n ≤ d ∧ d ≤ mark n ∧ Sixteen.Ready S R d
  let Done (R : ℕ) := Small S R ∨ Sixteen.Ready S R (mark n)
  refine Middle.loop (fun _ => 1) Good Done hL hw
    (show Good W (base n) from ⟨le_rfl,hb,hr⟩) ?_ ?_ ?_
  · intro R d _ hg
    exact ⟨le_rfl,hd'.trans hg.1,(Nat.cast_le.mpr hg.2.1).trans hmt⟩
  · intro R _ ha
    have hp : 0 < L/log L := div_pos hl (by linarith only [show 100000 ≤ log L from h.logs])
    exact False.elim ((one_lt_exp_iff.mpr hp).not_ge ha)
  intro R d hwr hg _
  obtain ⟨hbd,hdm,hrd⟩ := hg
  have hR := hw.trans hwr
  have h₂ : 2*R ≤ rad R L 10 := by
    simpa only [rad,pow_zero,mul_one] using
      rad_factor R hL (by decide : 2 ≤ 100000000) (by decide : 0 < 10)
  have hc := rad_cost R 10 L hR (by decide) hL
  by_cases hns : Small S (2*R)
  · have hp : 0 < ((2*R:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    exact Or.inl ⟨2*R,by omega,(log_le_log hp (Nat.cast_le.mpr h₂)).trans hc,Or.inl hns⟩
  have hno : NoSmall S R := by
    intro g hg hne
    by_contra! hle
    apply hns
    refine ⟨g,hg,hne,?_⟩
    rwa [show g.support = Finset.univ.filter (fun x => g x ≠ x) by ext; simp]
  have hmark : (mark n:ℝ) ≤ (1-eta)*exponent S R := by
    have hh := ht.trans (exp_mono S h.large hwr)
    change 4*(mark n:ℝ) ≤ exponent S R at hh
    norm_num [eta]
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (mark n)]
  have hbase : (100/alpha)*log (Fintype.card V) ≤ (base n:ℝ) := Nat.le_ceil _
  rcases extend_law h.symm hno hL (hbase.trans (Nat.cast_le.mpr hbd))
    (hdm.trans hm) hmark hcap hrd with ⟨e,he,hem,hgap,hready⟩ | ⟨hfull,_⟩
  · exact Or.inr ⟨rad R L 10,e,by omega,hc,⟨hbd.trans he.le,hem,hready⟩,
      by simpa only [log_one,zero_add] using hgap⟩
  · exact Or.inl ⟨rad R L 10,by omega,hc,Or.inr hfull⟩

theorem middle_end (h : Frame S) (hw : 1 ≤ W)
    (hH : 10^30 ≤ H) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (hr : Sixteen.Ready S W (mark (Fintype.card V))) (hC : 0 ≤ C) (ih : Recurse V H C) :
    let n := Fintype.card V
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + (10^27+999/1000*C)*log n*gain n ∧
      (Small S R ∨ Middle.target n ≤ exponent S R) := by
  intro n
  let U := W*n^4
  have hn : 9 ≤ n := h.nine_le
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := h.pos
  have hW : W ≤ U := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hU := hw.trans hW
  have hlog : log U = log W + 4*log n := by
    rw [show U = W*n^4 from rfl,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity)
      (by positivity),log_pow,Nat.cast_ofNat]
  obtain ⟨_,hb,hm,_,hmt,_⟩ := mark_bounds h
  have hbase : (100/alpha)*log n ≤ (base n:ℝ) := Nat.le_ceil _
  have hd := hbase.trans (Nat.cast_le.mpr hb)
  have hg := gain_large hL
  have hp : 0 ≤ gain n := zero_le_one.trans hg
  have hcost : log U + 10^26*log n + log n + 999/1000*C*log n*gain n ≤
      log W + (10^27+999/1000*C)*log n*gain n := by
    linarith only [hlog,hl,mul_le_mul_of_nonneg_left hg hl.le]
  have hcost' : log U + 10^26*log n ≤ log W + (10^27+999/1000*C)*log n*gain n := by
    linarith only [hcost,hl,show 0 ≤ C*log n*gain n by positivity]
  rcases retained h hr with hs|⟨f,hf,hlo,hup⟩
  · exact ⟨U,hW,by linarith only [hcost',hl],Or.inl hs⟩
  obtain ⟨R,hR,hc,he⟩ := run h.symm hn hL h.logs hH hU
    (hT.trans (exp_mono S hL hW)) hf hlo hup hd hm hmt (hr.mono hW le_rfl hm)
  change log R ≤ log U + 10^26*log n at hc
  rcases he with hs|hc'|hg'
  · exact ⟨R,hW.trans hR,hc.trans hcost',Or.inl hs⟩
  · obtain ⟨X,hx,hX,hgain⟩ := lift hL h.logs (hU.trans hR) hC hc' ih.specialize
    change log X ≤ log R + log n + 999/1000*C*log n*gain n at hX
    exact ⟨X,hW.trans (hR.trans hx),by linarith only [hc,hcost,hX],Or.inr hgain⟩
  · exact ⟨R,hW.trans hR,hc.trans hcost',Or.inr hg'⟩

end Hexagon.Induct

end

-- HexLastTrace.lean
section

/-! # Averaging the error over the last coordinate

A first collision contributes the average diagonal of the collision
matrix over the permitted last points. The trace bound on the full
space survives both relabelling and averaging over supersets. -/

namespace Hexagon.Pairing
open Finset LowDegree PrefixMixing MatrixTransfer WordBall
open Law Law.Prob StepBridge TupleSplit Complement Ten
open WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i m : ℕ}

theorem relabel_trace (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Prob V) (M : Rows (Entry V m 1)) {B : ℝ}
    (hM : ∀ Q : Layer V m, (∑ z : V, M (Q,WordBall.single z,WordBall.single z)) ≤ B) (x : Tuple V i) :
    (∑ z : V, relabel i σ.w M (index x,WordBall.single z,WordBall.single z)) ≤ B := by
  have he (z : V) : relabel i σ.w M (index x,WordBall.single z,WordBall.single z) =
      ∑ h : Equiv.Perm V, ∑ Q : Layer V m,
        ClassWalk.coeff i m σ.w x h Q * M (Q,WordBall.single (h z),WordBall.single (h z)) := by
    unfold relabel
    rw [walk_apply]
    apply sum_congr rfl
    intro h _
    change σ.w h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
      ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
        M (Q,WordBall.single (h z),WordBall.single (h z)) else 0) = _
    rw [← mul_assoc,mul_one_div,mul_sum]
    apply sum_congr rfl
    intro Q _
    unfold ClassWalk.coeff
    split
    · rfl
    · rw [zero_mul,mul_zero]
  simp only [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ h, σ.w h * B := by
      refine sum_le_sum fun h _ => ?_
      rw [sum_comm,← ClassWalk.coeff_sum hi hm σ.w x h,sum_mul]
      refine sum_le_sum fun Q _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (ClassWalk.coeff_nonneg σ.w σ.nonneg x h Q)
      rw [Equiv.sum_comp h (fun z => M (Q,WordBall.single z,WordBall.single z))]
      exact hM Q
    _ = _ := by rw [← sum_mul,σ.total,one_mul]

private lemma valid_one {x : Tuple V i} {z : Fin 1 → V} (hz : z 0 ∈ outside x) :
    valid (prefixRow x) z := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro j
  rw [show j = 0 from Subsingleton.elim _ _]
  exact mem_outside.mp hz

private lemma last_outside (y : Tuple V (i+1)) :
    right y 0 ∈ outside (left y) :=
  mem_outside.mpr ((ok y).2 0)

private lemma outside_size (x : Tuple V i) : (outside x).card = Fintype.card V - i := by
  rw [← Fintype.card_coe,Complement.card]

private lemma row_const {x : Tuple V i} {v : V} (hv : v ∈ outside x)
    (f : Tuple V (i+1) → ℝ) :
    rowTest f x (fun _ => v) =
      f (TupleSplit.join x (fun _ : Fin 1 => v) (valid_one (z := fun _ => v) hv)) := by
  unfold rowTest
  rw [dif_pos (valid_one (z := fun _ => v) hv)]



omit [DecidableEq V] in
private lemma denom_pos (hi : i < Fintype.card V) :
    0 < ((Fintype.card V-i : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)

theorem average (hi : i < Fintype.card V) (d : Tuple V i → (Fin 1 → V) → ℝ)
    {l B c : ℝ} (hl : 0 ≤ l) (hd : ∀ x z, 0 ≤ d x z)
    (ht : ∀ x, (∑ z : V, d x (fun _ => z)) ≤ B) :
    av (fun y : Tuple V (i+1) => l*d (left y) (right y)+c) ≤
      l*B/((Fintype.card V-i:ℕ):ℝ) + c := by
  let f (y : Tuple V (i+1)) := l*d (left y) (right y)+c
  have h (x : Tuple V i) : bar f x ≤ l*B/((Fintype.card V-i:ℕ):ℝ) + c := by
    have hs : (∑ z ∈ outside x, d x (fun _ => z)) ≤ B :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ (outside x)) fun _ _ _ => hd x _).trans (ht x)
    unfold bar
    have he : (∑ y ∈ outside x, rowTest f x (fun _ => y)) =
        ∑ y ∈ outside x, (l*d x (fun _ => y)+c) := by
      refine sum_congr rfl fun y hy => ?_
      rw [row_const hy]
      simp only [f,left_join,right_join]
    rw [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,outside_size,add_div,
      mul_div_cancel_left₀ _ (denom_pos hi).ne']
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl)
      (denom_pos hi).le) le_rfl
  rw [← av_bar]
  refine (av_mono h).trans_eq ?_
  have hc : (Fintype.card (Tuple V i):ℝ) ≠ 0 := by
    rw [label_card]
    exact (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi.le)).ne'
  rw [av,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc]

private def centered (f : Tuple V (i+1) → ℝ) (x : Tuple V i) (z : Fin 1 → V) : ℝ :=
  if z 0 ∈ outside x then rowTest f x z - bar f x else 0

private lemma centered_harmonic (hi : i < Fintype.card V) (f : Tuple V (i+1) → ℝ)
    (x : Tuple V i) : harmonic prefixRow x (centered f x) := by
  constructor
  · intro z hz
    rw [centered,if_neg (fun h => hz (valid_one h))]
  · intro z j
    have hu (y : V) : Function.update z j y = (fun _ => y) := by
      funext k
      rw [show k = j from Subsingleton.elim _ _, Function.update_self]
    simp only [centered,hu]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
      sum_const,nsmul_eq_mul,outside_size,bar,mul_div_cancel₀ _ (denom_pos hi).ne',sub_self]

private lemma centered_bound (hi : i < Fintype.card V) {f : Tuple V (i+1) → ℝ}
    (hf : unitTest f) (x : Tuple V i) (z : Fin 1 → V) : |centered f x z| ≤ 1 := by
  unfold centered
  split
  · rename_i hz
    have hb := unit_bar hi hf x
    unfold rowTest
    rw [dif_pos (valid_one hz)]
    have hf' := hf (TupleSplit.join x z (valid_one hz))
    exact abs_le.mpr ⟨by linarith only [hb.2,hf'.1],by linarith only [hb.1,hf'.2]⟩
  · simp


def Strong (w : Prob V) (i : ℕ) (a : Tuple V i → (Fin 1 → V) → ℝ) : Prop :=
  ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
    (∀ x z, |f x z| ≤ 1) → ∀ x z, |w.E (act f x z)| ≤ a x z

theorem Strong.mean {w : Prob V} {a : Tuple V i → (Fin 1 → V) → ℝ}
    (hw : Strong w i a) (hi : i < Fintype.card V) :
    meanTV w (i+1) ≤ meanTV w i + av (fun y : Tuple V (i+1) => a (left y) (right y)) := by
  have row (y : Tuple V (i+1)) :
      Ten.dist w y ≤ Ten.dist w (left y) + a (left y) (right y) := by
    apply dist_le
    intro f hf
    have h := hw (centered f) (centered_harmonic hi f) (centered_bound hi hf)
      (left y) (right y)
    have he : act (centered f) (left y) (right y) =
        fun g => f (onTuple (i+1) g y) - bar f (onTuple i g (left y)) := by
      funext g
      unfold act centered
      rw [← left_act, ← right_act, if_pos (last_outside _), row_full]
    rw [he,E_sub] at h
    have h' := eval_le w (left y) (unit_bar hi hf)
    rw [av_bar] at h'
    change |evalRow w y f - evalRow w (left y) (bar f)| ≤ a (left y) (right y) at h
    linarith only [(abs_le.mp h).2,h']
  refine (av_mono row).trans_eq ?_
  rw [av_add,av_left hi]
  rfl

end
end Hexagon.Pairing

end

-- HexLastYoung.lean
section

/-! # Two steps of the conditional walk

Apply the weighted inequality for a product to the two factors in
the cell pairing. This keeps the diagonal entry of the collision
matrix visible until the last point is averaged.
-/
namespace Hexagon.Pairing
open PrefixMixing Finset

variable {G A B C : Type} [Fintype G] [Fintype B] [Fintype C]
    {W : Walk G A B} {l : ℝ}

private theorem young (hl : 0 < l) (a b : ℝ) : |a*b| ≤ l*a^2 + b^2/l := by
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add, mul_div_cancel₀ _ hl.ne',abs_mul]
  have h := sq_nonneg (l*|a|-|b|)
  have he : l^2 * |a|^2 = l^2 * a^2 := by rw [sq_abs]
  linarith only [h,he,sq_abs b,sq_nonneg (l*|a|),sq_nonneg |b|]

private theorem pair (hl : 0 < l) (a b : B → ℝ) :
    |∑ z, a z*b z| ≤ l*PrefixMixing.sq a + PrefixMixing.sq b/l := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold PrefixMixing.sq
  rw [mul_sum,sum_div,← sum_add_distrib]
  exact sum_le_sum fun _ _ => young hl _ _

variable [DecidableEq B]

private def point (z : B) (t : B) := if t = z then (1:ℝ) else 0

private theorem diagonal (J : Cells W C) (s : G → Equiv.Perm B) (x : A) (z : B) :
    J.energy s x (point z) = J.matrix s x z z := by
  rw [J.energy_eq_form]
  simp [form,point,mul_ite]

theorem diag_nonneg (J : Cells W C) (s : G → Equiv.Perm B) (x : A) (z : B) :
    0 ≤ J.matrix s x z z := by
  rw [← diagonal]
  exact sum_nonneg fun t _ => mul_nonneg (J.wt_nonneg x t) (sum_nonneg fun _ _ => sq_nonneg _)

theorem step (J : Cells W C) (s : G → Equiv.Perm B) (hs : ∀ g z, W.s g z = s g z)
    (hl : 0 < l) {f : A → B → ℝ} {R : ℝ} (hR : ∀ y, PrefixMixing.sq (f y) ≤ R) (x : A) (z : B) :
    |W.step f x z| ≤ l * J.matrix s x z z + R/l := by
  let a := J.action s x (point z)
  have he : W.step f x z = ∑ t, J.wt x t * ∑ y, a t y * f (J.Y x t) y := by
    simpa [point,ite_mul,a] using J.pairing s hs x f (point z)
  rw [he, ← diagonal]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t, J.wt x t * (l * PrefixMixing.sq (a t) + R/l) := by
      refine sum_le_sum fun t _ => ?_
      rw [abs_mul,abs_of_nonneg (J.wt_nonneg x t)]
      exact mul_le_mul_of_nonneg_left ((pair hl (a t) (f (J.Y x t))).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (hR _) hl.le))) (J.wt_nonneg x t)
    _ = _ := by
      unfold Cells.energy
      simp only [a,mul_add,sum_add_distrib,← sum_mul,J.wt_one,one_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem two (J : Cells W C) (s : G → Equiv.Perm B) (hs : ∀ g z, W.s g z = s g z)
    (hl : 0 < l) {f : A → B → ℝ} (hf : ∀ x z, |f x z| ≤ 1)
    (bad : A → Prop) [DecidablePred bad] {R : ℝ} (hr : 0 ≤ R)
    (hR : ∀ y, ¬ bad y → PrefixMixing.sq (W.step f y) ≤ R) (x : A) (z : B) :
    |(W.step^[2] f) x z| ≤ W.avg (fun y => if bad y then 1 else 0) x +
      (l * J.matrix s x z z + R/l) := by
  let g (y : A) (u : B) := if bad y then 0 else W.step f y u
  have hg : ∀ y, PrefixMixing.sq (g y) ≤ R := by
    intro y
    by_cases h : bad y
    · simpa [g,h,PrefixMixing.sq] using hr
    · simpa [g,h,PrefixMixing.sq] using hR y h
  have hdiff (y : A) (u : B) :
      |W.step f y u - g y u| ≤ if bad y then 1 else 0 := by
    by_cases h : bad y
    · simpa [g,h] using W.step_le hf y u
    · simp [g,h]
  have ha := W.diff_le hdiff x z
  have hb := step J s hs hl hg x z
  change |W.step (W.step f) x z| ≤ _
  exact (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]))

end Hexagon.Pairing

end

-- HexObserveAcceptance.lean
section

/-! # Simultaneous control of the size and matrix error of a trial -/
namespace Hexagon.Observe
open Finset Equiv Law Four LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

lemma accepted {I : Type} [Fintype I] (w s E : I → ℝ) {L t : ℝ}
    (hl : 0 < L) (ht : 0 < t) (hnn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hs : ∀ i, s i ≤ t) (he : ∀ i, 0 ≤ E i)
    (hs' : t - (∑ i, w i*s i) ≤ t/10^6) (he' : ∑ i, w i*E i ≤ L*t/10^20) :
    ∃ H : Finset I, 9/10 ≤ ∑ i ∈ H, w i ∧
      ∀ i ∈ H, t/2 ≤ s i ∧ E i ≤ L*t/10^6 := by
  classical
  let good (i : I) := t/2 ≤ s i ∧ E i ≤ L*t/10^6
  let H := univ.filter good
  refine ⟨H,?_,fun i hi => (mem_filter.mp hi).2⟩
  have h (i : I) : w i * (L*t) ≤ (if good i then w i else 0)*(L*t) +
      2*L*(w i*t - w i*s i) + 10^6*(w i * E i) := by
    have h₁ := mul_le_mul_of_nonneg_left (hs i) (mul_nonneg hl.le (hnn i))
    have h₂ := mul_nonneg (hnn i) (he i)
    split
    · linarith only [h₁,h₂]
    rename_i hh
    by_cases hx : t/2 ≤ s i
    · have hh' := (lt_of_not_ge (fun h' => hh ⟨hx,h'⟩))
      linarith only [h₁,mul_le_mul_of_nonneg_left hh'.le (hnn i)]
    linarith only [h₂,mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le
      (mul_nonneg hl.le (hnn i))]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,
    ← mul_sum,← mul_sum,sum_sub_distrib,← sum_mul,hw,one_mul,one_mul] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hl ht)
  unfold H
  linarith only [hh,mul_le_mul_of_nonneg_left hs' hl.le,he',mul_pos hl ht]

abbrev Trial (S : Scheme V) (r : ℕ) := (Tuple V r × S.I) × Perm V

def weight (S : Scheme V) (ξ : Prob V) (p : Trial S r) :=
  prefixWeight p.1.1 * S.w p.1.2 * ξ.w p.2

omit [DecidableEq V] in
lemma prefix_total (hr : r ≤ Fintype.card V) :
    ∑ X : Tuple V r, prefixWeight X = 1 := by
  have : Nonempty (Tuple V r) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hr)
  unfold prefixWeight
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

lemma weight_nn (S : Scheme V) (ξ : Prob V) (p : Trial S r) : 0 ≤ weight S ξ p :=
  mul_nonneg (mul_nonneg (by unfold prefixWeight; positivity) (S.nn _)) (ξ.nonneg _)

lemma by_prefix (S : Scheme V) (ξ : Prob V) (F : Trial S r → ℝ) :
    (∑ p, weight S ξ p * F p) =
      ∑ X, prefixWeight X * ∑ i, S.w i * ξ.E (fun h => F ((X,i),h)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [weight,Prob.E,mul_assoc,← mul_sum]

lemma weight_total (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    ∑ p : Trial S r, weight S ξ p = 1 := by
  simpa only [mul_one,Prob.E_const,S.total,prefix_total hr] using
    by_prefix S ξ (fun _ : Trial S r => (1:ℝ))

lemma weight_size (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    (∑ p : Trial S r, weight S ξ p * ((S.U p.1.2).card:ℝ)) =
      ∑ i, S.w i * ((S.U i).card:ℝ) := by
  rw [by_prefix S ξ (fun p : Trial S r => ((S.U p.1.2).card:ℝ))]
  simp only [Prob.E_const,← sum_mul,prefix_total hr,one_mul]

end
end Hexagon.Observe

end
