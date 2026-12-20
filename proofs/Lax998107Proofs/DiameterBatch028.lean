import Lax998107Proofs.DiameterBatch027
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.DiameterBatch021
import Lax998107Proofs.DiameterBatch023
import Lax998107Proofs.DiameterBatch019
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Set.Card
import Lax998107Proofs.MixNine
import Lax998107Proofs.DiameterBatch006
import Lax998107Proofs.DiameterBatch002
import Mathlib.Data.Finset.Sort
import Lax998107Proofs.DiameterBatch026
import Lax998107Proofs.DiameterBatch025
import Lax998107Proofs.DiameterBatch024
import Lax998107Proofs.DiameterBatch008
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Chebyshev

namespace Lax998107Proofs

-- ConditionBlock.lean
section

/-! # Conditioning the walk on the two tests in (25) -/
namespace Twenty.Tail
open Finset Real
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D d : ℕ} {h u : ℝ}

private theorem inv_pow (D k : ℕ) : (D:ℝ)^(-(k:ℝ)) = 1/(D:ℝ)^k := by
  rw [rpow_neg (by positivity),rpow_natCast,one_div]

end Twenty.Tail

end

-- GroupCayleyMetric.lean
section

/-! # The word metric on a finite group

Mathlib uses right multiplication for the edges of a multiplicative Cayley
graph. The product spelling a walk from x to y is therefore x⁻¹ * y.
We first use extended distance so that the comparison of balls makes sense
even when the generators lie in a proper subgroup. -/
namespace GroupGrowth
open SimpleGraph
variable {G : Type*} [Group G] {S : Finset G} {x y : G} {r : ℕ}

private theorem prod_edist (x : G) (l : List G) (hl : ∀ a ∈ l, a ∈ S) :
    (mulCayley (S : Set G)).edist x (x * l.prod) ≤ l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    have h : (mulCayley (S : Set G)).edist x (x*a) ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      exact or_iff_not_imp_right.mpr fun hne =>
        (mulCayley_adj' _ _ _).mpr ⟨hne,a,hl a List.mem_cons_self,Or.inl rfl⟩
    rw [List.prod_cons,← mul_assoc,List.length_cons,Nat.cast_succ,add_comm]
    exact (SimpleGraph.edist_triangle (v := x*a)).trans
      (add_le_add h (ih _ fun c hc => hl c (List.mem_cons_of_mem a hc)))

private theorem walk_spells (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (p : (mulCayley (S : Set G)).Walk x y) : spells S p.length (x⁻¹ * y) := by
  induction p with
  | nil => exact ⟨[],by simp⟩
  | @cons x z y h p ih =>
    have hz : x⁻¹ * z ∈ S := by
      rcases ((mulCayley_adj _ _ _).mp h).2 with ha|ha
      · exact ha
      · simpa only [mul_inv_rev,inv_inv] using hs _ ha
    obtain ⟨l,hl,hk,he⟩ := ih
    refine ⟨x⁻¹*z :: l,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hz
      · exact hl a ha
    · rw [List.length_cons,Walk.length_cons]
      exact Nat.succ_le_succ hk
    · rw [List.prod_cons,he,mul_assoc,mul_inv_cancel_left]

variable [Fintype G]

/-- Extended distance exactly detects membership in a translated word ball. -/
theorem cayley_edist_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x y : G) :
    (mulCayley (S : Set G)).edist x y ≤ r ↔ x⁻¹ * y ∈ words S r := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
    exact words_mono (Nat.cast_le.mp (hp.trans_le h)) (mem_words.mpr (walk_spells hs p))
  · intro h
    obtain ⟨l,hl,hk,he⟩ := mem_words.mp h
    have hu := prod_edist x l hl
    rw [he,mul_inv_cancel_left] at hu
    exact hu.trans (Nat.cast_le.mpr hk)

variable [DecidableEq G]

theorem cayley_connected (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) : (mulCayley (S : Set G)).Connected := by
  have h : (mulCayley (S : Set G)).ediam ≤ Fintype.card G :=
    ediam_le_of_edist_le fun x y => (cayley_edist_le_iff hs x y).mpr (short hs hg _)
  exact connected_of_ediam_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne

theorem cayley_dist_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    (mulCayley (S : Set G)).dist x y ≤ r ↔ x⁻¹*y ∈ words S r := by
  rw [← cayley_edist_le_iff hs,← (cayley_connected hs hg x y).coe_dist_eq_edist,
    Nat.cast_le]

theorem mem_words_iff_dist (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) {g : G} :
    g ∈ words S r ↔ (mulCayley (S : Set G)).dist 1 g ≤ r := by
  rw [cayley_dist_le_iff hs hg,inv_one,one_mul]

theorem diameter_eq_cayley_diam (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) :
    diameter S = (mulCayley (S : Set G)).diam := by
  apply le_antisymm
  · apply (diameter_le_iff hs hg).mpr
    intro g
    exact (mem_words_iff_dist hs hg).mpr
      (dist_le_diam (connected_iff_ediam_ne_top.mp (cayley_connected hs hg)))
  · obtain ⟨x,y,h⟩ := exists_dist_eq_diam (G := mulCayley (S : Set G))
    rw [← h,cayley_dist_le_iff hs hg]
    exact (diameter_le_iff hs hg).mp le_rfl _

end GroupGrowth

end

-- LemmaSeven.lean
section

/-! # Decomposition on injective tuples

The construction used for the mixing estimate allows a prescribed prefix
and an arbitrary enumeration of each set of positions. Taking the empty
prefix, sorting the positions and rescaling gives the paper's statement.
-/

namespace Decompose
open Finset LowDegree PrefixMixing MatrixTransfer Conjugation HarmonicFill
variable {V : Type*} [Fintype V] [DecidableEq V] {r s : ℕ}

def subtuple (x : Tuple V r) (S : Finset (Fin r)) : Tuple V S.card :=
  (S.orderEmbOfFin rfl).toEmbedding.trans x

private noncomputable def indices (S : Finset (Fin r)) : Equiv.Perm (Fin S.card) :=
  (order S).trans (S.orderIsoOfFin rfl).toEquiv.symm

end Decompose


end

-- HexBatchUnion.lean
section

/-! # Superposing the graphs

Form a single graph by taking the union. The loss is bounded by
ordered pairs of coincident edges. After this step the ordinary
two-point estimate for a single graph suffices. -/
namespace Hexagon.Batch
open Finset Five Four Four.Grow
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]

abbrev Edges (V : Type) := Finset (V × V)

def join (A : I → Edges V) : Edges V := univ.biUnion A

omit [Fintype V] [DecidableEq I] in
lemma join_upper (A : I → Edges V) (e : V × V) :
    bit (join A) e ≤ ∑ i, bit (A i) e := by
  by_cases h : e ∈ join A
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    rw [show bit (join A) e = bit (A i) e by simp [bit,h,hi]]
    exact single_le_sum (f:=fun j => bit (A j) e)
      (fun j _ => by unfold bit; split <;> norm_num) (mem_univ i)
  · rw [show bit (join A) e = 0 by simp [bit,h]]
    exact sum_nonneg fun _ _ => by unfold bit; split <;> norm_num

def hit (A B : Edges V) : ℝ := ∑ e, bit A e * bit B e

omit [Fintype V] in
lemma pair_le (A : I → Edges V) (e : V × V) :
    ∑ i, bit (A i) e ≤ bit (join A) e +
      ∑ i, ∑ j, if i = j then 0 else bit (A i) e*bit (A j) e := by
  let B := univ.filter fun i => e ∈ A i
  have hB : ∑ i, bit (A i) e = (B.card:ℝ) := by simp [B,bit]
  have h₂ (i j : I) :
      (if i = j then 0 else bit (A i) e*bit (A j) e) =
        bit (A i) e * bit (A j) e - (if i = j then bit (A i) e else 0) := by
    by_cases h : i = j
    · subst j
      unfold bit
      split_ifs <;> norm_num
    · simp [h]
  simp only [h₂,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,← mul_sum,← sum_mul,hB]
  by_cases h : e ∈ join A
  · rw [show bit (join A) e = 1 by simp [bit,h]]
    linarith only [sq_nonneg ((B.card:ℝ)-1)]
  · have hb : B = ∅ := eq_empty_of_forall_notMem (fun i hi => h
      (mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩))
    simp [bit,h,hb]

theorem join_lower (A : I → Edges V) :
    ∑ i, ((A i).card:ℝ) ≤ (join A).card + (∑ i, ∑ j, if i = j then 0 else hit (A i) (A j)) := by
  have h := sum_le_sum (s:=univ) fun e => fun _ => pair_le A e
  rw [sum_comm,sum_add_distrib,bit_sum] at h
  simp only [bit_sum] at h
  refine h.trans_eq ?_
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hh : i = j <;> simp [hh,hit]

omit [Fintype V] [DecidableEq I] in
lemma join_lipschitz (A B : I → Edges V) (e f : V × V) :
    |bit (join A) e - bit (join B) f| ≤ ∑ i, |bit (A i) e - bit (B i) f| := by
  have h (C D : I → Edges V) (a b : V × V) :
      bit (join C) a - bit (join D) b ≤ ∑ i, |bit (C i) a-bit (D i) b| := by
    by_cases hb : b ∈ join D
    · refine le_trans ?_ (sum_nonneg (fun _ _ => abs_nonneg _))
      rw [show bit (join D) b = 1 by simp [bit,hb]]
      unfold bit
      split <;> norm_num
    · have hn (i : I) : b ∉ D i := fun hi => hb (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
      rw [show bit (join D) b = 0 by simp [bit,hb],sub_zero]
      refine (join_upper C a).trans (sum_le_sum fun i _ => ?_)
      rw [show bit (D i) b = 0 by simp [bit,hn],sub_zero]
      exact le_abs_self _
  apply abs_sub_le_iff.mpr
  exact ⟨h A B e f,by simpa only [abs_sub_comm] using h B A f e⟩

omit [DecidableEq I] in
lemma join_degrees (A : I → Edges V) {D : ℝ}
    (hr : ∀ i, rowBound (A i) D) (hc : ∀ i x, col (A i) x ≤ D) :
    rowBound (join A) (Fintype.card I*D) ∧ ∀ x, col (join A) x ≤ Fintype.card I*D := by
  constructor
  · intro z
    have h := sum_le_sum (s:=univ) fun x _ => join_upper A (z,x)
    rw [sum_comm (f:=fun x i => bit (A i) (z,x))] at h
    have hh (i : I) : ∑ x, bit (A i) (z,x) ≤ D := by simpa [bit] using hr i z
    simpa [bit] using h.trans (sum_le_sum (s:=univ) fun i _ => hh i)
  · intro x
    have h := sum_le_sum (s:=univ) fun z _ => join_upper A (z,x)
    rw [sum_comm (f:=fun z i => bit (A i) (z,x))] at h
    simpa [col] using h.trans (sum_le_sum (s:=univ) fun i _ => hc i x)

end
end Hexagon.Batch


end

-- HexBlockSample.lean
section

/-! # A single family of graphs at each step

A block of labels determines the union graph. Its common degree cap
d, including the number of lists, is used as the exact multiplier of
the target size. In particular all realised sets stay below target.
-/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (Fintype.card I:ℝ)⁻¹*∑ i, f i

section
variable {I K : Type} [Fintype I] [Fintype K]

lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_const [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have hi : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [avg,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hi,one_mul]

lemma avg_add (f g : I → ℝ) : avg (fun i => f i+g i) = avg f+avg g := by
  rw [avg,avg,avg,sum_add_distrib,mul_add]

lemma avg_sub (f g : I → ℝ) : avg (fun i => f i-g i) = avg f-avg g := by
  rw [avg,avg,avg,sum_sub_distrib,mul_sub]

lemma avg_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c*f i) = c*avg f := by
  rw [avg,avg,← mul_sum,mul_left_comm]

lemma avg_sum (f : I → K → ℝ) : avg (fun i => ∑ k, f i k) = ∑ k, avg (fun i => f i k) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]

lemma avg_upper [Nonempty I] {c : ℝ} {f : I → ℝ} (h : (∑ i, f i) ≤ c*Fintype.card I) :
    avg f ≤ c := by
  rw [avg,inv_mul_eq_div,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact h

end
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

def disturbance (A : (J → V) → Finset (V × V)) (p : Prob V) :=
  avg fun P => p.E fun g => ∑ z, rowChange (A P) (A (g ∘ P)) g z

structure Quality (A : (J → V) → Finset (V × V)) (a d : ℝ) (ξ ν : Prob V) : Prop where
  row : ∀ P, rowBound (A P) d
  col : ∀ P x, Grow.col (A P) x ≤ d
  mass : (1-10*a)*Fintype.card V*d - 4*d^2 ≤ avg fun P => ((A P).card:ℝ)
  low : disturbance A ξ ≤ 1000*a^9*Fintype.card V*d
  high : disturbance A ν ≤ 1000*a^9*Fintype.card V*d

def nb (U : Finset V) (G : Finset (V × V)) := expandSet U G ∅

def advance [Nonempty V] (S : Scheme V) (A : (J → V) → Finset (V × V)) : Scheme V where
  I := S.I × (J → V)
  K := S.K ⊕ J
  w i := S.w i.1 * (Fintype.card (J → V):ℝ)⁻¹
  nn i := mul_nonneg (S.nn _) (by positivity)
  total := by
    have hp : (Fintype.card (J → V):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_left_comm (Fintype.card (J → V):ℝ),
      mul_inv_cancel₀ hp,mul_one,S.total]
  P i := Sum.elim (S.P i.1) i.2
  R Y := nb (S.R (Y ∘ Sum.inl)) (A (Y ∘ Sum.inr))
  U i := nb (S.U i.1) (A i.2)
  W i g := nb (S.W i.1 g) (A (g ∘ i.2))
  decode i g := by
    change nb (S.W i.1 g) (A (g ∘ i.2)) = nb (S.R (g ∘ S.P i.1)) (A (g ∘ i.2))
    rw [S.decode]
  action g := by
    obtain ⟨e,he⟩ := S.action g
    refine ⟨e.prodCongr (Equiv.arrowCongr (Equiv.refl J) g),fun i => ?_⟩
    exact ⟨congrArg (· * (Fintype.card (J → V):ℝ)⁻¹) (he i.1).1,
      congrArg (fun U => nb U (A (g ∘ i.2))) (he i.1).2⟩

end
end Hexagon.Block


end

-- HexBounds.lean
section

/-! # Radius arithmetic for the improved estimate -/
namespace Hexagon
open Diameter Real WordBall Sixteen Seventeen Equiv
noncomputable section

def gain (n : ℕ) := log (2 + log (log n))
def budget (n : ℕ) (C : ℝ) := exp (C * log n * gain n)
def reach (n R : ℕ) (C : ℝ) := ⌊(R:ℝ)*budget n C⌋₊

variable {n N b : ℕ} {A C : ℝ}

end
end Hexagon


end

-- HexCondition.lean
section

/-! # Conditioning with separate trace and directional parameters -/
namespace Twenty.Tail.Wide
open Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D h k : ℝ} {d : ℕ}

theorem conditional (g : I → Prop) [DecidablePred g] (w b : I → ℝ) (Y Z : I → E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D) (hk : h ≤ k)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hY : ∀ i, ‖Y i‖ ≤ b i) (hZ : ∀ i, ‖Z i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ D^(-9:ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D^(-10:ℝ))
    (hv : (d:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖Z i‖^2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x,Y i⟫^2) ≤ (6*k+3*D^(-10:ℝ))*‖x‖^2) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        (∀ i, v i ≠ 0 → g i) ∧ ‖∑ i, v i • Y i‖ ≤ D^(-8:ℝ) ∧
        2/5*((d:ℝ)*h) ≤ ∑ i, v i * ‖Z i‖^2 ∧
        ∀ x : E, (∑ i, v i * ⟪x,Y i⟫^2) ≤ 7*k*‖x‖^2 := by
  let s := univ.filter g
  let m := ∑ i ∈ s, w i
  let v := fun i => if g i then m⁻¹*w i else 0
  obtain ⟨h₁,h₂⟩ := retained_mass g hw ht b htail
  obtain ⟨hm₀,hm',hv',_⟩ := loss hd hD hh (m := m) h₁
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hk (by linarith only [hD]))
  have hu' := (loss hd hD hh' (m := m) h₁).2.2.2
  have he (a : I → ℝ) : ∑ i, v i * a i = m⁻¹ * (∑ i ∈ s, w i * a i) := by
    unfold v s
    simp only [ite_mul,zero_mul,mul_assoc,← sum_filter,mul_sum]
  refine ⟨v,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold v
    split
    · exact mul_nonneg (inv_nonneg.mpr hm₀.le) (hw i)
    · exact le_rfl
  · change (∑ i, if g i then m⁻¹*w i else 0) = 1
    rw [← sum_filter,← mul_sum]
    exact inv_mul_cancel₀ hm₀.ne'
  · intro i hi
    exact Classical.byContradiction fun h => hi (if_neg h)
  · have hy : ∑ i, v i • Y i = m⁻¹ • (∑ i ∈ s, w i • Y i) := by
      unfold v s
      simp only [ite_smul,zero_smul,mul_smul,← sum_filter,smul_sum]
    rw [hy,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hm₀]
    exact (retained_mean g b Y hw hY htail hm).trans hm'
  · rw [he (fun i => ‖Z i‖^2),le_inv_mul_iff₀ hm₀]
    have hpos : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (by positivity)
    have hb : m * (2/5*((d:ℝ)*h)) ≤ 2/5*((d:ℝ)*h) := mul_le_of_le_one_left
      (by positivity) h₂
    refine hb.trans ?_
    exact le_of_add_le_add_right (hv'.trans (hv.trans (retained_second g b Z hw hZ htail)))
  · intro x
    rw [he (fun i => ⟪x,Y i⟫^2),inv_mul_le_iff₀ hm₀,← mul_assoc]
    refine le_trans ?_ ((hu x).trans (mul_le_mul_of_nonneg_right hu' (sq_nonneg _)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

end Twenty.Tail.Wide


/-! # Conditional moments on the subtype of allowed words -/
namespace Twenty.Tail.Wide
open Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D u h k : ℝ} {d : ℕ}

private theorem restricted_sum {F : Type*} [AddCommMonoid F] (g : I → Prop)
    [DecidablePred g] (f : I → F) (hf : ∀ i, ¬g i → f i = 0) :
    ∑ i : univ.filter g, f i.val = ∑ i, f i := by
  rw [sum_coe_sort,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · rename_i h
    exact (hf i h).symm

theorem condition (w C : I → ℝ) (Y : I → E) (P : E →L[ℝ] E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D) (hk : h ≤ k)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    (htail : (∑ i, if C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ u then 0 else w i * (1+‖Y i‖^2)) ≤ D^(-9:ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D^(-10:ℝ))
    (hv : (d:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖P (Y i)‖^2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x,P (Y i)⟫^2) ≤ (6*k+3*D^(-10:ℝ))*‖x‖^2) :
    ∃ (s : Finset I) (v : s → ℝ), (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1 ∧
        (∀ a : s, ‖Y a.val‖ ≤ u) ∧ (∀ a : s, C a.val ≤ D^(-400:ℝ)) ∧
        ‖∑ a, v a • P (Y a.val)‖ ≤ D^(-8:ℝ) ∧
        2/5*((d:ℝ)*h) ≤ ∑ a, v a * ‖P (Y a.val)‖^2 ∧
        ∀ x : E, (∑ a, v a * ⟪x,P (Y a.val)⟫^2) ≤ 7*k*‖x‖^2 := by
  let g := fun i => C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ u
  have hm' : ‖∑ i, w i • P (Y i)‖ ≤ D^(-10:ℝ) := by
    simpa only [map_sum,map_smul] using (hp _).trans hm
  obtain ⟨v,hn,h₁,h₂,h₃,h₄,h₅⟩ := conditional g w (fun i => ‖Y i‖)
    (fun i => P (Y i)) (fun i => P (Y i)) hd hD hh hk hw ht
    (fun i => hp (Y i)) (fun i => hp (Y i)) htail hm' hv hu
  have hz (i) (hi : ¬g i) : v i = 0 := not_ne_iff.mp fun hv => hi (h₂ i hv)
  refine ⟨univ.filter g,fun a => v a.val,fun a => hn a.val,
    (restricted_sum g v hz).trans h₁,?_,?_,?_,?_,?_⟩
  · intro a
    exact (mem_filter.mp a.property).2.2
  · intro a
    exact (mem_filter.mp a.property).2.1
  · rw [restricted_sum g (fun i => v i • P (Y i)) (fun i hi => by rw [hz i hi,zero_smul])]
    exact h₃
  · rw [restricted_sum g (fun i => v i * ‖P (Y i)‖^2) (fun i hi => by rw [hz i hi,zero_mul])]
    exact h₄
  · intro x
    rw [restricted_sum g (fun i => v i * ⟪x,P (Y i)⟫^2) (fun i hi => by rw [hz i hi,zero_mul])]
    exact h₅ x

end Twenty.Tail.Wide


end

-- HexInputs.lean
section

/-! # Three sufficient inputs for the improved diameter theorem

All statements are specialized to the alternating group. Only the
growth implication, one polynomial time scale for the large-order
alternative, and one return estimate at that scale are needed.
-/

namespace Hexagon
open Real Diameter WordBall Equiv Sixteen Seventeen
variable {V : Type} [Fintype V] [DecidableEq V]

structure Ready (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  gen : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V
  few : S.card ≤ (Fintype.card V)^3
  nine : Nine S
  degree : 10^16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)

def Small (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ g ∈ ball S W, g ≠ 1 ∧ 100*g.support.card ≤ 51*Fintype.card V

/-- The part of Proposition 6 needed in the final application. -/
def Volume (H A : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R → H*log n ≤ exponent S R →
      Covers S (reach n R A)

/-- Proposition 7 is used at one tuple size only. -/
def LargeOrder (C : ℝ) (b n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R →
    ∀ g ∈ ball S R, n^2 < orderOf g →
      Small S (R*n^b) ∨ Routes S ⌈C*log n⌉₊ (R*n^b)

/-- It suffices to prove the bounded-order estimate in Proposition 8
for balls that miss a point even at the expanded radius. -/
def BoundedOrder (H : ℝ) (b n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ¬ Covers S ((n^b)^40) →
    (∀ g ∈ ball S (n^b), orderOf g ≤ n^2) →
      H * (log n)^2 ≤ log (ball S (n^b)).card

theorem small_covers {S : Finset (Perm V)} (h : Ready S) {R : ℕ}
    (hr : 1 ≤ R) (ha : Small S R) : Covers S (R*(Fintype.card V)^400) := by
  obtain ⟨a,ha,hne,hsize⟩ := ha
  exact proposition_three h.symm h.nine h.degree R hr a ha hne hsize

theorem routes_give_volume {n : ℕ} {S : Finset (Perm V)} {H : ℝ}
    (hn : n = Fintype.card V) (h : Ready S) (hp : 0 < H)
    (hc : 2*H+3 ≤ log n) {W : ℕ}
    (ht : Routes S ⌈(2*H+2)*log n⌉₊ W) :
    H*log n ≤ exponent S W := by
  subst n
  have hl := h.large
  have hn := h.degree
  have hroom := tuple_room hl (by linarith only [hp] : 0 < 2*H+2) (by linarith only [hc])
  let k := ⌈(2*H+2)*log (Fintype.card V)⌉₊
  have hkn : 2*k ≤ Fintype.card V :=
    (Nat.mul_le_mul_left 2 (show k ≤ k^2 by nlinarith)).trans hroom
  exact ht.exponent_lower (by omega) hkn (Nat.le_ceil _)

end Hexagon


end

-- HexLastCap.lean
section

/-! # Cap on the volume when support is large -/
namespace Hexagon.Last
open Equiv WordBall LowDegree RestrictedQuotient Finset Real
variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {R : ℕ}

/-- Distinct words as permutations have different values on any fixed
ordered list of `⌈0.49 n⌉` distinct points. -/
theorem cap (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 2 ≤ Fintype.card V)
    (h : ¬ Small S (12*R)) :
    exponent S R ≤ (((49*Fintype.card V+99)/100:ℕ):ℝ) := by
  let m := (49*Fintype.card V+99)/100
  have hm : m ≤ Fintype.card V := by unfold m; omega
  have hns : NoSmall S R := by
    intro g hg hne
    by_contra! he
    apply h
    refine ⟨g,ball_mono (by omega : 2*R ≤ 12*R) hg,hne,?_⟩
    rwa [show g.support = univ.filter (fun x => g x ≠ x) by ext; simp]
  obtain ⟨P⟩ : Nonempty (Tuple V m) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hm)
  have hi : Function.Injective (fun a : ↥(ball S R) => onTuple m a.val P) := by
    intro a b hab
    by_contra hne
    have hb := agreements_lt hs hns a b hne
    have hr : univ.image P ⊆ agreements a.val b.val := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_agreements.mpr (congrArg (fun t : Tuple V m => t i) hab)
    have hu := card_le_card hr
    rw [card_image_of_injective _ P.injective,card_univ,Fintype.card_fin] at hu
    unfold m at hu
    omega
  have hu := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,label_card] at hu
  have hb : ((ball S R).card:ℝ) ≤ (Fintype.card V:ℝ)^m := by
    exact_mod_cast hu.trans (Nat.descFactorial_le_pow _ _)
  have hp : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem S R⟩)
  have hn' : (1:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  apply (div_le_iff₀ (log_pos hn')).mpr
  simpa only [log_pow] using log_le_log hp hb

end Hexagon.Last

end

-- HexLastIteration.lean
section

/-! # The last range in Proposition 5

With `T = log |B| / L`, a volume gain of `1 + c * (log T / L)` in the
exponent of `|B|` increases `log (log T)` by at least `c / (2+c) / L`.
This gives the stopping bound without a uniform positive lower bound on
`log T / L` independent of the initial scale.
-/
namespace Hexagon.Last
open Real

variable {c L δ T U : ℝ}

/-- The elementary one-step estimate works for every positive gain constant. -/
theorem loglog_gain (hc : 0 < c) (hL : 1 ≤ L) (ht : 0 < log T)
    (hp : 0 < T) (hu : log T ≤ L) (hg : T * (1 + c * (log T / L)) ≤ U) :
    log (log T) + c / (2+c) / L ≤ log (log U) := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  let r := c / (2+c)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity : 0 < 2+c)).mpr (by linarith)
  let z := c * (log T / L)
  have hz : 0 < z := by unfold z; positivity
  have hzc : z ≤ c := mul_le_of_le_one_right hc.le ((div_le_one hl).mpr hu)
  have hx : 2*r*(log T/L) ≤ log (1+z) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hz.le)
    calc
      _ = 2*z/(c+2) := by unfold z r; rw [add_comm c]; ring
      _ ≤ 2*z/(z+2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_left hzc _)
  have h₁ : log T * (1 + 2*r/L) ≤ log U := by
    have h := log_le_log (show 0 < T * (1+z) by positivity) hg
    rw [log_mul hp.ne' (by positivity)] at h
    calc
      _ = log T + 2*r*(log T/L) := by ring
      _ ≤ _ := (add_le_add_right hx _).trans h
  have h₂ : r/L ≤ log (1 + 2*r/L) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg (by positivity : 0 ≤ 2*r/L))
    have hm : 2*r/L ≤ 2 := (div_le_iff₀ hl).mpr (by linarith only [hr',hL])
    calc
      _ = 2*(2*r/L)/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [hm])
  have h := log_le_log (by positivity) h₁
  rw [log_mul ht.ne' (by positivity)] at h
  exact (add_le_add_right h₂ _).trans h

/-- A stopping rule for arbitrary sequences. The growth assumption is needed
only where the initial volume threshold has been met and we have not stopped. -/
theorem stop (hc : 0 < c) (hL : 1 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (T : ℕ → ℝ) (Done : ℕ → Prop)
    (h₀ : exp (δ*L) ≤ T 0) (hu : ∀ j, T j ≤ exp L)
    (step : ∀ j, exp (δ*L) ≤ T j → ¬ Done j →
      T j * (1 + c * (log (T j) / L)) ≤ T (j+1)) :
    ∃ j : ℕ, (j:ℝ) ≤ ((2+c)/c)*L*log (1/δ) ∧ Done j := by
  let B := ((2+c)/c)*L*log (1/δ)
  let r := c/(2+c)/L
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 ≤ B := by
    have h := log_nonneg ((one_le_div hd).mpr hd')
    unfold B
    positivity
  have hid : log (δ*L) + B*r = log L := by
    unfold B r
    rw [log_mul hd.ne' hl.ne',one_div,log_inv]
    field_simp
    ring
  by_contra! h
  have bound (j : ℕ) (hj : j ≤ ⌊B⌋₊+1) :
      exp (δ*L) ≤ T j ∧ log (δ*L) + (j:ℝ)*r ≤ log (log (T j)) := by
    induction j with
    | zero =>
      refine ⟨h₀,?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact log_le_log (by positivity) ((le_log_iff_exp_le ((exp_pos _).trans_le h₀)).mpr h₀)
    | succ j ih =>
      obtain ⟨ht,hx⟩ := ih (by omega)
      have hp := (exp_pos _).trans_le ht
      have ht' : 0 < log (T j) :=
        (show 0 < δ*L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
      have hj' : (j:ℝ) ≤ B :=
        (Nat.cast_le.mpr (by omega : j ≤ ⌊B⌋₊)).trans (Nat.floor_le hb)
      have hg := step j ht (h j hj')
      refine ⟨ht.trans ((le_mul_of_one_le_right hp.le (by
        exact le_add_of_nonneg_right (by positivity))).trans hg),?_⟩
      have hu' := (log_le_iff_le_exp hp).mpr (hu j)
      have hgain : log (log (T j)) + r ≤ log (log (T (j+1))) :=
        loglog_gain hc hL ht' hp hu' hg
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (add_le_add_left hx _).trans hgain
  obtain ⟨ht,hx⟩ := bound (⌊B⌋₊+1) le_rfl
  have hp := (exp_pos _).trans_le ht
  have ht' := (show 0 < δ*L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
  have hupper := hx.trans (log_le_log ht' ((log_le_iff_le_exp hp).mpr (hu _)))
  have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one B) hr
  rw [Nat.cast_add,Nat.cast_one] at hupper
  exact (add_lt_add_right hlt (log (δ*L))).not_ge (hupper.trans_eq hid.symm)

end Hexagon.Last


end

-- HexLastLabels.lean
section

/-! # Labeling ordered images of a prefix

For each underlying set, fix a base image of the prefix. Quotienting each
representative by the corresponding base word gives a word preserving the
prefix setwise. Its conjugates of prefix stabilizers thus fix the prefix.
-/
namespace Hexagon.Last
open Equiv Finset LowDegree WordBall Eleven
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {k R : ℕ}

def stab (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :=
  (ball S (16*R)).filter (fun g => onTuple k g P = P)

/-- The short stabilizer can be multiplied by representatives of all the
images of the prefix. -/
theorem product_bound (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :
    (imagesOf S (3*R) P).card * (stab S R P).card ≤ (ball S (19*R)).card := by
  let Y := imagesOf S (3*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3*R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S R P) → ↥(ball S (19*R)) :=
    fun p => ⟨g p.1 * p.2.val,ball_mono (by omega : 3*R+16*R ≤ 19*R)
      (WordBall.mul_mem (hg p.1) (mem_filter.mp p.2.property).1)⟩
  have hf (p : ↥Y × ↥(stab S R P)) : onTuple k (f p).val P = p.1.val := by
    change onTuple k (g p.1 * p.2.val) P = _
    rw [onTuple_mul,(mem_filter.mp p.2.property).2,he]
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hxy : x = y := Subtype.ext ((hf (x,a)).symm.trans
      ((congrArg (fun t => onTuple k t.val P) h).trans (hf (y,b))))
    subst y
    have hh : g x * a.val = g x * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hh))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem representatives (hs : ∀ g ∈ S, g⁻¹ ∈ S) (R : ℕ) (P : Tuple V k) :
    ∃ (Q : ↥(imagesOf S (3*R) P) → ↥((univ : Finset V).powersetCard k))
      (v : ↥(imagesOf S (3*R) P) → Perm V),
      (∀ a, v a ∈ ball S (6*R)) ∧
      (∀ a b, Q a = Q b → v a = v b → a = b) ∧
      ∀ a h, h ∈ ball S (4*R) → (∀ i, h (P i) = P i) → v a*h*(v a)⁻¹ ∈ stab S R P := by
  let Y := imagesOf S (3*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3*R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let Q : ↥Y → ↥((univ : Finset V).powersetCard k) := fun y =>
    ⟨univ.image y.val,mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_image_of_injective _ y.val.injective,card_univ,Fintype.card_fin]⟩⟩
  let base (A : Set.range Q) : ↥Y := Classical.choose A.property
  let B (y : ↥Y) := base ⟨Q y,Set.mem_range_self y⟩
  have hB (y : ↥Y) : Q (B y) = Q y :=
    Classical.choose_spec (show Q y ∈ Set.range Q from Set.mem_range_self y)
  let v (y : ↥Y) := (g (B y))⁻¹ * g y
  have hv (y : ↥Y) : v y ∈ ball S (6*R) :=
    ball_mono (by omega : 2*(3*R) ≤ 6*R) (quotient_mem hs (hg y) (hg (B y)))
  refine ⟨Q,v,hv,?_,?_⟩
  · intro a b hab h
    have hh : B a = B b := congrArg base (Subtype.ext hab)
    unfold v at h
    rw [hh] at h
    exact Subtype.ext ((he a).symm.trans ((congrArg (fun t => onTuple k t P)
      (mul_left_cancel h)).trans (he b)))
  · intro a h hh hfix
    refine mem_filter.mpr ⟨ball_mono (by omega : 6*R+4*R+6*R ≤ 16*R)
      (WordBall.mul_mem (WordBall.mul_mem (hv a) hh) (WordBall.inv_mem hs (hv a))),?_⟩
    refine Function.Embedding.ext fun i => ?_
    have hset : univ.image (B a).val = univ.image a.val := congrArg Subtype.val (hB a)
    have hmem : (B a).val i ∈ univ.image a.val := hset ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hmem
    rw [← he a,← he (B a)] at hj
    have hi : v a (P j) = P i := by
      change (g (B a)).symm (g a (P j)) = P i
      exact (g (B a)).symm_apply_eq.mpr hj
    change v a (h ((v a).symm (P i))) = P i
    rw [← hi,(v a).symm_apply_apply,hfix]

end
end Hexagon.Last

end

-- HexLastLoop.lean
section

/-! # Paying for accuracy increments in the second range

An extension by a fixed factor in the tuple length is enough. Both the
logarithm of the required accuracy degree and that of the volume parameter
are bounded by `L / log L`. Thus charges of order `log L` per increment
still give a total charge of order `L`.
-/
namespace Hexagon.Middle
open Real Finset

theorem loop {L : ℝ} {W D : ℕ} (T : ℕ → ℝ) (Good : ℕ → ℕ → Prop) (Done : ℕ → Prop)
    (hL : 100000000 ≤ L) (hW : 1 ≤ W) (hinit : Good W D)
    (bounds : ∀ R d, W ≤ R → Good R d →
      1 ≤ T R ∧ 1 ≤ d ∧ (d:ℝ) ≤ exp (L/log L))
    (finish : ∀ R, W ≤ R → exp (L/log L) ≤ T R → Done R)
    (next : ∀ R d, W ≤ R → Good R d → T R ≤ exp (L/log L) →
      (∃ U : ℕ, R ≤ U ∧ log U ≤ log R + 200*log L ∧ Done U) ∨
      ∃ U e : ℕ, R < U ∧ log U ≤ log R + 200*log L ∧ Good U e ∧
        log (T R) + log d + 1/10^22 ≤ log (T U) + log e) :
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^26*L ∧ Done R := by
  classical
  have ha : 0 < log L := log_pos (by linarith only [hL])
  let B := log W + 10^26*L
  let fee (R d : ℕ) := 10^25*log L*(log (T R)+log d)
  let P (R : ℕ) := W ≤ R ∧ ∃ d, Good R d ∧ log R ≤ log W + fee R d
  by_contra! he
  have base : P W := by
    obtain ⟨ht,hd,_⟩ := bounds W D le_rfl hinit
    have ht' := log_nonneg ht
    have hd' := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ D)
    exact ⟨le_rfl,D,hinit,le_add_of_nonneg_right (by unfold fee; positivity)⟩
  let F := (range (⌊exp B⌋₊+1)).filter P
  have mem (R : ℕ) (h : P R) (hb : log R ≤ B) : R ∈ F := by
    have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans h.1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))),h⟩
  obtain ⟨R,hR,hmax⟩ := F.exists_max_image id
    ⟨W,mem W base (by unfold B; linarith only [hL])⟩
  obtain ⟨hr,d,hd,hcost⟩ := (mem_filter.mp hR).2
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans hr)
  have hb : log R ≤ B := by
    have hm : R ≤ ⌊exp B⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
    exact (log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
  have ht : T R ≤ exp (L/log L) :=
    le_of_not_ge (fun h => he R hr hb (finish R hr h))
  have hroom : log R + 200*log L ≤ B := by
    obtain ⟨ht₀,hd₀,hdu⟩ := bounds R d hr hd
    have hh := add_le_add ((log_le_iff_le_exp (zero_lt_one.trans_le ht₀)).mpr ht)
      ((log_le_iff_le_exp (Nat.cast_pos.mpr hd₀)).mpr hdu)
    have hx := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne'] at hx
    unfold fee at hcost
    unfold B
    linarith only [hx,hcost,hL,log_le_sub_one_of_pos (by linarith only [hL] : 0 < L)]
  rcases next R d hr hd ht with ⟨U,hu,hlog,hs⟩ | ⟨U,e,hu,hlog,hg,hinc⟩
  · exact he U (hr.trans hu) (hlog.trans hroom) hs
  have hpaid : log U ≤ log W + fee U e := by
    have h := mul_le_mul_of_nonneg_left hinc ha.le
    unfold fee at hcost ⊢
    linarith only [h,hlog,hcost,ha]
  exact hu.not_ge (hmax U (mem U ⟨hr.trans hu.le,e,hg,hpaid⟩ (hlog.trans hroom)))

end Hexagon.Middle

end

-- HexLastMass.lean
section

/-! # Lemma 10. A deterministic consequence of the two moments

Test the mass deficit and the squared row norm together. Each passing row
forces its own orbit to have at least `n / A` points, so at most `A` orbits
are needed. This bypasses the separate classification by the fraction of
exceptional points in each orbit.
-/
namespace Hexagon.Last
open Finset Twelve
variable {V : Type} [Fintype V] {A : ℝ} {E : Setoid V} {P : V → V → ℝ}

noncomputable def rowCost (A : ℝ) (p : V → ℝ) : ℝ :=
  A*(1 - ∑ y, p y)^2 + (Fintype.card V:ℝ)*(∑ y, (p y)^2)

end Hexagon.Last

end
