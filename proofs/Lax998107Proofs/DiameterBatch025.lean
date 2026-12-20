import Lax998107Proofs.DiameterBatch019
import Lax998107Proofs.DiameterBatch024
import Lax998107Proofs.DiameterBatch023
import Mathlib.Tactic.FinCases

namespace Lax998107Proofs

-- DistLocal.lean
section

/-! # Transferring moments from the uniform law

A power of a sum of bounded functions, each depending on one new
coordinate, can be compared to its uniform expectation one term at a
time. The same expansion handles repeated indices. -/
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {e : ℝ}
  {k : ℕ}

def LocalOn (S : Finset V) (F : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ z ∈ S, g z = h z) → F g = F h

theorem err_of_close (hc : Five.Close σ k e) : σ.Err k e := by
  rw [err_iff]
  intro x
  let n := Fintype.card (Tuple V k)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => e) ?_) ?_
  · intro y _
    change (n:ℝ) * |σ.imageMass x y - (n:ℝ)⁻¹| ≤ e
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub,mul_inv_cancel₀ hn.ne']
    exact hc x y
  · rw [sum_const,card_univ,nsmul_eq_mul]

theorem local_transfer (hσ : σ.Err k e) {S : Finset V} (hs : S.card ≤ k)
    (hn : k ≤ Fintype.card V) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E F - (unif V).E F| ≤ e := by
  let a := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : Tuple V S.card := a.toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun y : Tuple V S.card => ExtendTuples.extend x y
  have eqn : (fun g : Perm V => F (p (onTuple S.card g x))) = F := by
    funext g
    refine hF _ _ fun z hz => ?_
    obtain ⟨i,hi⟩ := a.surjective ⟨z,hz⟩
    have hx : x i = z := congrArg Subtype.val hi
    rw [← hx]
    exact hp _ i
  have h := hσ.mono hs hn x (fun y => F (p y)) fun _ => hb _
  rwa [eqn] at h

theorem e_sum {I : Type*} (p : Prob V) (A : Finset I) (f : I → Perm V → ℝ) :
    p.E (fun g => ∑ i ∈ A, f i g) = ∑ i ∈ A, p.E (f i) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]

theorem e_mono (p : Prob V) {F G : Perm V → ℝ} (h : ∀ g, F g ≤ G g) :
    p.E F ≤ p.E G :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)

theorem e_nn (p : Prob V) {F : Perm V → ℝ} (h : ∀ g, 0 ≤ F g) : 0 ≤ p.E F :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (h g)

theorem e_right (p : Perm V) (F : Perm V → ℝ) :
    (unif V).E (fun g => F (g*p)) = (unif V).E F := by
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ fun g => rfl

theorem expand (p : Prob V) (U : Finset V) (F : Perm V → ℝ)
    (f : V → Perm V → ℝ) (r : ℕ) :
    p.E (fun g => F g * (∑ z ∈ U, f z g)^(r+1)) =
      ∑ z ∈ U, p.E (fun g => (F g * f z g) * (∑ w ∈ U, f w g)^r) := by
  rw [← e_sum p U (fun z g => (F g * f z g) * (∑ w ∈ U, f w g)^r)]
  refine congrArg p.E (funext fun g => ?_)
  rw [← sum_mul,← mul_sum,pow_succ']
  ring

omit [Fintype V] in
theorem local_product {S : Finset V} {F G : Perm V → ℝ} {z : V}
    (hF : LocalOn S F) (hG : LocalOn (insert z S) G) :
    LocalOn (insert z S) (fun g => F g * G g) := by
  intro g h hh
  change F g * G g = F h * G h
  rw [hF g h (fun a ha => hh a (mem_insert_of_mem ha)), hG g h hh]

theorem transfer (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E (fun g => F g * (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => F g * (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  induction r generalizing S F with
  | zero =>
    simpa only [pow_zero,mul_one,one_mul] using local_transfer hσ hsize hn F hF hb
  | succ r ih =>
    rw [expand,expand,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g := fun _ => (U.card:ℝ)^r * e) ?_) ?_
    · intro z _
      apply ih (S := insert z S) _ _ _ (local_product hF (hl z))
      · intro g
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hf z g)).trans (hb g)
      · have h := card_insert_le z S
        omega
      · intro w g h hh
        apply hl w g h
        intro i hi
        apply hh
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hi)
    · rw [sum_const,nsmul_eq_mul,pow_succ',mul_assoc]

theorem transfer_power (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) :
    |σ.E (fun g => (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  simpa only [one_mul] using transfer hσ hn U f hf r hsize hl
    (fun _ => 1) (fun _ _ _ => rfl) (by simp)

end
end Four.Dist

end

-- DistUpper.lean
section

/-! # Upper moment bound for sampling without replacement

Given a bounded product depending on a few images, the remaining source
points are exchangeable. The conditional mean of the next factor is at
most the total mass divided by the number of remaining points. -/
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {U S T : Finset V}
  {D B : ℝ} {F : Perm V → ℝ} {X : V → Perm V → ℝ}

def Covariant (T : Finset V) (X : V → Perm V → ℝ) : Prop :=
  ∀ (p : Perm V), (∀ v ∈ T, p v = v) → ∀ z g, X z (g*p) = X (p z) g

end
end Four.Dist

end

-- DistLower.lean
section

/-! # A lower second moment for exchangeable signed summands

The off-diagonal moment may be negative. Nonnegativity of the second
moment on the whole population bounds its magnitude from below. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {U T : Finset V}
  {X : V → Perm V → ℝ} {a b z w : V}

private def cross (X : V → Perm V → ℝ) (z w : V) :=
  (unif V).E (fun g => X z g * X w g)

end
end Four.Dist

end

-- DistGraph.lean
section

/-! # Distinguishing two points by the outgoing edges of one source

For a fixed source the number of pairs with unequal indicators is twice
the out-degree times the number of other non-neighbors. Averaging the
source and the pair under one uniform permutation gives a lower bound
in terms of the total number of edges. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Finset (V × V)} {x y z : V} {D : ℝ}

def edge (A : Finset (V × V)) (v w : V) : ℝ := if (v,w) ∈ A then 1 else 0

def degree (A : Finset (V × V)) (v : V) : ℝ := ∑ w, edge A v w

def score (A : Finset (V × V)) (x y z : V) (g : Perm V) :=
  edge A (g z) (g x) - edge A (g z) (g y)

def count (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z,h x) ∈ A then 1 else 0

end
end Four.Dist

end

-- SetConclusion.lean
section

/-! # From a set of the target size to the seven-point estimate -/
namespace Four
open Finset Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ ν : Prob V}
    {A : Family V} {D : Tuple V 6 → Finset V} {d t : ℝ}

/-- The required output from the construction of a random set. -/
structure TargetSet (S : Scheme V) (ν : Prob V) (d t : ℝ) : Prop where
  pos : 1 ≤ t
  small : t ≤ (Fintype.card V:ℝ)/Scale.B
  lower : (Fintype.card V:ℝ)/(2*10^12) ≤ t*d
  upper : t*d ≤ 10^12*(Fintype.card V:ℝ)
  labels : (Fintype.card S.K:ℝ) ≤ 41*Real.log (Fintype.card V)
  point : ∀ x, S.marginal x ≤ (1001/1000)*t/(Fintype.card V:ℝ)
  error : S.transport ν ≤ 8*Real.log (Fintype.card V)*eta (Fintype.card V)*t
  deficit : S.deficit t ≤ t/1000

end
end Four

end

-- TrimSections.lean
section

/-! # Slicing a finite relation by an injective encoding

The ambient product can contain invalid tuples. Both indicators vanish
off the range of the encoding, so their change still sums exactly.
-/
namespace Four
open Finset Five
noncomputable section

variable {X I Y : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y]

def slices (F : X ↪ I × Y) (E : Finset X) (i : I) : Finset Y :=
  univ.filter (fun y => (i,y) ∈ E.map F)

end
end Four

end

-- TrimGraph.lean
section

/-! # Graphs and completions defined by a seven-tuple relation -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def pre5 : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)
def pre6 : Fin 6 ↪ Fin 7 := Fin.castLEEmb (by decide)
def pre6' : Fin 6 ↪ Fin 7 where
  toFun i := ⟨if i.val < 5 then i.val else 6,by split <;> omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change (if i.val < 5 then i.val else 6) = (if j.val < 5 then j.val else 6) at h
    apply Fin.ext
    split_ifs at h <;> omega

def graphMap : Tuple V 7 ↪ Tuple V 5 × (V × V) where
  toFun x := (pre5.trans x,x 5,x 6)
  inj' := by
    intro x y h
    change (pre5.trans x,x 5,x 6) = (pre5.trans y,y 5,y 6) at h
    obtain ⟨h₀,hxy⟩ := Prod.mk.inj h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 5)
    · exact DFunLike.congr_fun h₀ (1 : Fin 5)
    · exact DFunLike.congr_fun h₀ (2 : Fin 5)
    · exact DFunLike.congr_fun h₀ (3 : Fin 5)
    · exact DFunLike.congr_fun h₀ (4 : Fin 5)
    · exact h₁
    · exact h₂

def graphs (E : Finset (Tuple V 7)) : Tuple V 5 → Finset (V × V) := slices graphMap E

def completionMap : Tuple V 7 ↪ Tuple V 6 × V where
  toFun x := (pre6.trans x,x 6)
  inj' := by
    intro x y h
    change (pre6.trans x,x 6) = (pre6.trans y,y 6) at h
    obtain ⟨h₀,hxy⟩ := Prod.mk.inj h
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 6)
    · exact DFunLike.congr_fun h₀ (1 : Fin 6)
    · exact DFunLike.congr_fun h₀ (2 : Fin 6)
    · exact DFunLike.congr_fun h₀ (3 : Fin 6)
    · exact DFunLike.congr_fun h₀ (4 : Fin 6)
    · exact DFunLike.congr_fun h₀ (5 : Fin 6)
    · exact hxy

def completions (E : Finset (Tuple V 7)) : Tuple V 6 → Finset V := slices completionMap E

end
end Four

end

-- TrimDegrees.lean
section

/-! # Bounds on graphs obtained by fixing six coordinates -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Tuple V 7)} {D : ℝ}

def SixCap (E : Finset (Tuple V 7)) (D : ℝ) : Prop :=
  ∀ (i : Fin 6 ↪ Fin 7) (x : Tuple V 6),
    ((E.filter (fun z => i.trans z = x)).card:ℝ) ≤ D

end
end Four

end

-- TrimPairs.lean
section

/-! # Probability of a prescribed edge in a random graph -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def lastTwo : Fin 2 ↪ Fin 7 where
  toFun i := ⟨5+i.val,by omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change 5+i.val = 5+j.val at h
    omega

private def orderedPair (x y : V) (h : x ≠ y) : Tuple V 2 where
  toFun j := if j = 0 then x else y
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

end
end Four

end

-- TrimBoundary.lean
section

/-! # Boundary cost of discarding tuples -/
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem bit_sum {X : Type*} [Fintype X] [DecidableEq X] (E : Finset X) :
    (∑ x, bit E x) = E.card := by
  simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem trim_change {E F : Finset (Tuple V k)} (h : F ⊆ E) (g : Equiv.Perm V) :
    changeSum F g ≤ changeSum E g + 2 * ((E.card:ℝ) - F.card) := by
  let D (x : Tuple V k) := bit E x - bit F x
  have hp (x) : 0 ≤ D x := by
    by_cases hx : x ∈ F
    · simp [D,bit,hx,h hx]
    · unfold D bit
      simp only [hx,↓reduceIte,sub_zero]
      split <;> norm_num
  have hd : (∑ x, D x) = (E.card:ℝ) - F.card := by
    unfold D
    rw [sum_sub_distrib,bit_sum,bit_sum]
  have ha (x y) : |bit F x - bit F y| ≤ |bit E x - bit E y| + (D x + D y) := by
    have hh := abs_le.mp (le_refl |bit E x - bit E y|)
    have hx := hp x
    have hy := hp y
    unfold D at hx hy ⊢
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,hx,hy]
  have hu := sum_le_sum (s := univ) fun x _ => ha x (onTuple k g x)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (onTuple k g) D,hd,← two_mul] at hu
  exact hu

theorem trim_boundary {E F : Finset (Tuple V k)} (h : F ⊆ E) (ρ : Prob V) :
    boundary ρ F ≤ boundary ρ E + 2 * ((E.card:ℝ) - F.card) := by
  have hu := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (trim_change h g) (ρ.nonneg g)
  simp only [mul_add,sum_add_distrib,← sum_mul,ρ.total,one_mul] at hu
  exact hu

end Four

end

-- TrimHeavy.lean
section

/-! # Discarding all projections with too many completions -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ} {σ : Prob V} {δ a b : ℝ}

/-- Heavy fibres over a projection onto r coordinates. -/
def heavy (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) : Finset (Tuple V r) :=
  univ.filter fun x => (1+a)*E.card/Fintype.card (Tuple V r) <
    ((E.filter fun z => i.trans z = x).card:ℝ)

def discard (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) :=
  E.filter fun z => i.trans z ∈ heavy E a i

abbrev ProjSeven := Σ r : Fin 7, Fin r.val ↪ Fin 7

def trimOut (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) :=
  univ.biUnion (fun p : ProjSeven => discard E a p.2)

def trim (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) := E \ trimOut E a

end
end Four


end

-- TrimScales.lean
section

/-! # The natural size of a one-point completion -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V]

def completionScale (E : Finset (Tuple V 7)) : ℝ := E.card / (Fintype.card (Tuple V 6):ℝ)

end
end Four

end
