import Lax998107Proofs.DiameterBatch003
import Lax998107Proofs.DiameterBatch002
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring

namespace Lax998107Proofs

-- InvariantEntries.lean
section

/-!
# Restriction of the uniformly relabelled field to the complement

A permutation of the complement extends by the identity on the prefix.
The uniform average is unchanged by this extension. The support condition
on a harmonic row lets us evaluate its form entirely on the complement.
-/
namespace InvariantEntries
open Finset LowDegree MatrixTransfer Complement

variable {V : Type*} [Fintype V] [DecidableEq V] {m i s : ℕ}

def lift (x : Tuple V i) (z : Fin s ↪ ↥(outside x)) : Tuple V s :=
  ⟨fun k => (z k).val, fun _ _ h => z.injective (Subtype.ext h)⟩

theorem invariant (M : Rows (Entry V m s)) (x : Tuple V i)
    (u : Equiv.Perm ↥(outside x)) (z t : Fin s ↪ ↥(outside x)) :
    relabel i (uniformWeight _) M
      (index x,lift x (onTuple s u z),lift x (onTuple s u t)) =
    relabel i (uniformWeight _) M (index x,lift x z,lift x t) := by
  let r := Equiv.refl {a : V // a ∉ outside x}
  let p := Equiv.Perm.subtypeCongr (p := fun a => a ∈ outside x) u r
  have hp (a : V) (ha : a ∈ (index x).val) : p a = a := by
    have hn : a ∉ outside x := by
      rw [index_val] at ha
      simpa only [outside, mem_compl, not_not] using ha
    exact Equiv.Perm.subtypeCongr.right_apply u r hn
  have hP : onLayer i p (index x) = index x := by
    apply Subtype.ext
    change (index x).val.map p.toEmbedding = (index x).val
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨b,hb,h⟩
      change p b = a at h
      rw [hp b hb] at h
      exact h ▸ hb
    · exact fun ha => ⟨a,ha,hp a ha⟩
  have hT (v : Fin s ↪ ↥(outside x)) :
      onTuple s p (lift x v) = lift x (onTuple s u v) := by
    apply Function.Embedding.ext
    intro j
    exact Equiv.Perm.subtypeCongr.left_apply_subtype u r (v j)
  have he : onEntry i s p (index x,lift x z,lift x t) =
      (index x,lift x (onTuple s u z),lift x (onTuple s u t)) := by
    change (onLayer i p (index x), onTuple s p (lift x z), onTuple s p (lift x t)) = _
    rw [hP, hT, hT]
  rw [← he]
  exact uniform_invariant (onEntry i s) (onEntry_mul i s) _ p _

private lemma supported_sum (x : Tuple V i) (v : (Fin s → V) → ℝ)
    (hv : PrefixMixing.harmonic prefixRow x v) (F : (Fin s → V) → ℝ)
    (hF : ∀ z, v z = 0 → F z = 0) :
    (∑ z, F z) = ∑ z : Fin s ↪ ↥(outside x), F (lift x z) := by
  classical
  let embed := fun z : Fin s ↪ ↥(outside x) => (lift x z : Fin s → V)
  have he : (∑ z ∈ univ.image embed, F z) =
      ∑ z : Fin s ↪ ↥(outside x), F (lift x z) := by
    rw [sum_image]
    intro a _ b _ h
    exact Function.Embedding.ext fun k => Subtype.ext (congrFun h k)
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  apply hF
  apply hv.1
  intro h
  let w : Fin s ↪ ↥(outside x) :=
    ⟨fun k => ⟨z k, mem_outside.mpr (h.2 k)⟩, fun _ _ heq => h.1 (congrArg Subtype.val heq)⟩
  exact hz (mem_image.mpr ⟨w, mem_univ _, rfl⟩)

/-- Both indices of the quadratic form can be restricted to injective
tuples avoiding all entries of x. -/
theorem form_eq (Z : Rows (Entry V i s)) (x : Tuple V i) (v : (Fin s → V) → ℝ)
    (hv : PrefixMixing.harmonic prefixRow x v) :
    PrefixMixing.form (block Z (index x)) v =
      ∑ z : Fin s ↪ ↥(outside x), ∑ t : Fin s ↪ ↥(outside x),
        Z (index x,lift x z,lift x t) * (restrict x v z * restrict x v t) := by
  let F := fun z t => block Z (index x) z t * (v z * v t)
  have h₁ : ∀ z, v z = 0 → (∑ t, F z t) = 0 := by
    intro z hz
    simp [F,hz]
  have h₂ (z : Fin s → V) : ∀ t, v t = 0 → F z t = 0 := by
    intro t ht
    simp [F,ht]
  change (∑ z, ∑ t, F z t) = _
  rw [supported_sum x v hv _ h₁]
  apply sum_congr rfl
  intro z _
  rw [supported_sum x v hv _ (h₂ (lift x z))]
  apply sum_congr rfl
  intro t _
  unfold F block
  rw [dif_pos (lift x z).injective, dif_pos (lift x t).injective]
  rfl

end InvariantEntries



end

-- QuotientExpansion.lean
section

/-!
## From an entrywise expansion to the mean test estimate

The expansion is on the complement of the prefix. It uses ordinary
permutations, with no assumption about uniformity on conjugacy classes.
-/
open Finset LowDegree MatrixTransfer ConditionalMixing Complement BoundaryDecay
namespace QuotientExpansion
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] {i m s : ℕ}

structure Data (Ω : Type*) [Fintype Ω] (Z : Rows (Entry V i s)) (a : ℝ) where
  diag : Tuple V i → ℝ
  diagonal : ∀ x, diag x ≤ a
  perm : ∀ x : Tuple V i, Ω → Equiv.Perm ↥(outside x)
  mass : Tuple V i → Ω → ℝ
  nonneg : ∀ x j, 0 ≤ mass x j
  total : ∀ x, ∑ j, mass x j ≤ 1
  few : ∀ x j, mass x j ≠ 0 → 2 * (fixed (perm x j)).card ≤ Fintype.card V - i
  entries : ∀ x : Tuple V i, ∀ z t : Fin s ↪ ↥(outside x),
    Z (index x,InvariantEntries.lift x z,InvariantEntries.lift x t) =
      InvariantMixture.kernel (diag x) (mass x) (perm x) z t

/-- The uniform law in Z supplies invariance for free. -/
def toQuotients {a : ℝ} {M : Rows (Entry V m s)}
    (Q : Data Ω (relabel i (uniformWeight _) M) a) :
    Quotients Ω (relabel i (uniformWeight _) M) a where
  diag := Q.diag
  diagonal := Q.diagonal
  perm := Q.perm
  mass := Q.mass
  nonneg := Q.nonneg
  total := Q.total
  few := Q.few
  expansion x v hv := by
    rw [InvariantEntries.form_eq _ x v hv, ← Complement.sq_eq hv]
    simp only [Q.entries]
    apply InvariantMixture.average (Q.diag x) (Q.mass x) (Q.perm x) (restrict x v)
    intro h z t
    rw [← Q.entries, ← Q.entries, InvariantEntries.invariant]

end
end QuotientExpansion

end

-- ContractionChecks.lean
section

/-! Start here for the combined theorem. The input Q contains an ordinary
mixture of permutations on the complement, with no orbit averaging assumed. -/
open Finset LowDegree LayerNorm PrefixMixing MatrixTransfer ConditionalMixing
open BallMixing
namespace ContractionChecks
noncomputable section
variable {V A L Ω : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L]
    [Fintype Ω] {i m s D : ℕ}

/-- Equation (M) for the walk choosing h and then an independent b from the ball. -/
theorem mean_test [DecidableEq L] (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (a : A → Equiv.Perm V) (ν : A → ℝ) (hν : ∀ b, 0 ≤ ν b) (ht : ∑ b, ν b = 1)
    (label : Layer V m → A → L)
    (ha : ∀ Q b d, label Q b = label Q d → ∀ v ∈ Q.val, a b v = a d v)
    (c p δ α r : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hrate : α + (4/5 : ℝ)^s + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * (Fintype.card V : ℝ)^s ≤ p * δ^2)
    (Q : QuotientExpansion.Data Ω (relabel i (uniformWeight _)
         (ClassField.field s a (weights label ν))) α)
    (hsize : 100*s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |((ClassWalk.walk i s a σ ν hσ hone hν ht).step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * Real.sqrt ((Fintype.card V : ℝ)^s) := by
  exact BallMixing.mean_test hi hm hs hn σ hσ hone hinv hξ hmix a ν hν ht label ha
    c p δ α r hc hc1 hδ hr hrate hnum (QuotientExpansion.toQuotients Q) hsize q hf hf1 μ hμ hprob

end
end ContractionChecks


end

-- WordBall.lean
section

/-! The word ball is a finite set of permutations. Different spellings of
the same group element are counted only once. -/
namespace WordBall
open Finset BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {W : ℕ}

def spells (S : Finset (Equiv.Perm V)) (W : ℕ) (g : Equiv.Perm V) : Prop :=
  ∃ l : List (Equiv.Perm V), (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g

def ball (S : Finset (Equiv.Perm V)) (W : ℕ) : Finset (Equiv.Perm V) := by
  classical
  exact univ.filter (spells S W)

variable {S : Finset (Equiv.Perm V)} {a b : Equiv.Perm V}

@[simp] theorem mem_ball : a ∈ ball S W ↔ spells S W a := by
  classical
  simp [ball]

theorem one_mem (S : Finset (Equiv.Perm V)) (W : ℕ) : 1 ∈ ball S W :=
  mem_ball.mpr ⟨[],by simp⟩

instance (S : Finset (Equiv.Perm V)) (W : ℕ) : Nonempty ↥(ball S W) := ⟨⟨1,one_mem S W⟩⟩

theorem mul_mem {R : ℕ} (ha : a ∈ ball S W) (hb : b ∈ ball S R) :
    a*b ∈ ball S (W+R) := by
  obtain ⟨u,hu,hU,rfl⟩ := mem_ball.mp ha
  obtain ⟨v,hv,hV,rfl⟩ := mem_ball.mp hb
  refine mem_ball.mpr ⟨u ++ v, ?_, ?_, List.prod_append⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (hu c) (hv c)
  · rw [List.length_append]
    exact Nat.add_le_add hU hV

theorem inv_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) : a⁻¹ ∈ ball S W := by
  obtain ⟨u,hu,hU,rfl⟩ := mem_ball.mp ha
  refine mem_ball.mpr ⟨(u.reverse.map fun g => g⁻¹), ?_, by simpa, ?_⟩
  · intro c hc
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    exact hs g (hu g (List.mem_reverse.mp hg))
  · clear hu hU ha
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [List.reverse_cons,List.map_append,List.prod_append,ih]
      simp

theorem quotient_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hb : b ∈ ball S W) :
    b⁻¹*a ∈ ball S (2*W) := by
  rw [two_mul]
  exact mul_mem (inv_mem hs hb) ha

/-- No nonidentity element of the doubled ball moves at most 51 percent
of the labels. All comparisons here are exact integer inequalities. -/
def NoSmall (S : Finset (Equiv.Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ ball S (2*W), g ≠ 1 →
    51 * Fintype.card V < 100 * (univ.filter (fun v => g v ≠ v)).card

theorem fixed_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (fixed (b.val⁻¹*a.val)).card < 49 * Fintype.card V := by
  have hd : b.val⁻¹ * a.val ≠ 1 := by
    intro he
    exact hne (Subtype.ext (inv_mul_eq_one.mp he).symm)
  have hp := h _ (quotient_mem hs a.property b.property) hd
  have he := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => (b.val⁻¹ * a.val) v = v)
  rw [card_univ] at he
  change 51 * Fintype.card V <
    100 * (univ.filter (fun v => ¬ (b.val⁻¹ * a.val) v = v)).card at hp
  unfold fixed
  omega

end
end WordBall


end

-- RestrictedQuotient.lean
section

/-!
# Quotients on the complement of a prefix

If a and b agree on the entries of hx, the permutation h⁻¹ b⁻¹ a h
fixes x pointwise. Its restriction to the remaining points encodes the
equality of the two output suffixes.
-/

namespace RestrictedQuotient
open Finset LowDegree Complement BoundaryDecay

variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}

def agreements (a b : Equiv.Perm V) := univ.filter (fun v => a v = b v)

theorem mem_agreements {a b : Equiv.Perm V} {v : V} :
    v ∈ agreements a b ↔ a v = b v := by simp [agreements]

private def ambient (h a b : Equiv.Perm V) : Equiv.Perm V :=
  h.trans (a.trans (b.symm.trans h.symm))

omit [Fintype V] [DecidableEq V] in
private lemma ambient_eq (h a b : Equiv.Perm V) (v w : V) :
    ambient h a b v = w ↔ a (h v) = b (h w) := by
  change h.symm (b.symm (a (h v))) = w ↔ _
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]

private lemma preserves (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) (v : V) :
    v ∈ outside x ↔ ambient h a b v ∈ outside x := by
  have hf (j : Fin i) : ambient h a b (x j) = x j := (ambient_eq _ _ _ _ _).mpr (hag j)
  rw [mem_outside, mem_outside]
  constructor
  · intro hv j hEq
    exact hv j ((ambient h a b).injective (hEq.trans (hf j).symm))
  · intro hv j hEq
    exact hv j ((congrArg (ambient h a b) hEq).trans (hf j))

/-- The fallback value on pairs outside the agreement condition is the identity. -/
noncomputable def perm (x : Tuple V i) (h a b : Equiv.Perm V) : Equiv.Perm ↥(outside x) :=
  if hag : ∀ j, a (h (x j)) = b (h (x j)) then
    (ambient h a b).subtypeEquiv (preserves x h a b hag)
  else Equiv.refl _

theorem perm_eq (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) (v w : ↥(outside x)) :
    perm x h a b v = w ↔ a (h v.val) = b (h w.val) := by
  rw [perm, dif_pos hag, ← ambient_eq h a b v.val w.val]
  exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

theorem action (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) (z t : Fin s ↪ ↥(outside x)) :
    onTuple s (perm x h a b) z = t ↔
      onTuple s a (onTuple s h (InvariantEntries.lift x z)) =
      onTuple s b (onTuple s h (InvariantEntries.lift x t)) := by
  constructor
  · intro he
    apply Function.Embedding.ext
    intro k
    apply (perm_eq x h a b hag (z k) (t k)).mp
    exact congrArg (fun y : Fin s ↪ ↥(outside x) => y k) he
  · intro he
    apply Function.Embedding.ext
    intro k
    apply (perm_eq x h a b hag (z k) (t k)).mpr
    exact congrArg (fun y : Tuple V s => y k) he

/-- Each fixed point of the restricted permutation is an agreement outside
the prescribed prefix. The i prefix positions account for all others. -/
theorem fixed_count (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) :
    (fixed (perm x h a b)).card + i = (agreements a b).card := by
  let S := univ.image x
  let E := agreements (h.trans a) (h.trans b)
  have hc : S.card = i := by
    unfold S
    rw [card_image_of_injective _ x.injective, card_univ, Fintype.card_fin]
  have hsub : S ⊆ E := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact mem_agreements.mpr (hag j)
  have he : E.card = (agreements a b).card := by
    refine card_bij' (fun v _ => h v) (fun v _ => h.symm v) ?_ ?_
      (fun v _ => h.symm_apply_apply v) (fun v _ => h.apply_symm_apply v)
    · intro v hv
      exact mem_agreements.mpr ((mem_agreements (a := h.trans a) (b := h.trans b) (v := v)).mp hv)
    · intro v hv
      apply mem_agreements.mpr
      change a (h (h.symm v)) = b (h (h.symm v))
      rw [h.apply_symm_apply]
      exact mem_agreements.mp hv
  have hf : (fixed (perm x h a b)).card = (E \ S).card := by
    refine card_bij (fun v _ => v.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    · intro v hv
      refine mem_sdiff.mpr ⟨?_, mem_compl.mp v.property⟩
      exact mem_agreements.mpr ((perm_eq x h a b hag v v).mp (mem_filter.mp hv).2)
    · intro v hv
      obtain ⟨he',hs⟩ := mem_sdiff.mp hv
      let w : ↥(outside x) := ⟨v,mem_compl.mpr hs⟩
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, (perm_eq x h a b hag w w).mpr
        ((mem_agreements (a := h.trans a) (b := h.trans b) (v := v)).mp he')⟩, rfl⟩
  rw [hf, card_sdiff_of_subset hsub, ← hc, Nat.sub_add_cancel (card_le_card hsub), he]

end RestrictedQuotient



end

-- PairWeights.lean
section

/-!
# Weights in the quotient expansion

The raw weights sample two indices in the same restriction class. We
separate the equal-index pairs, since these contribute the identity on
every tuple. A class of zero mass contributes zero to both sums.
-/

namespace PairWeights
open Finset LowDegree
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype L] [DecidableEq L] {i m : ℕ}

abbrev Idx (V A L : Type*) (m : ℕ) := Equiv.Perm V × Layer V m × L × A × A

noncomputable def raw (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : ℝ :=
  let u := BallMixing.weights label (uniformWeight A)
  let (h,Q,l,b,c) := j
  ClassWalk.coeff i m (uniformWeight _) x h Q * (u Q l b * u Q l c / (∑ k, u Q l k))

noncomputable def diag (label : Layer V m → A → L) (x : Tuple V i) : ℝ :=
  ∑ j : Idx V A L m, if j.2.2.2.1 = j.2.2.2.2 then raw label x j else 0

noncomputable def mass (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : ℝ :=
  if j.2.2.2.1 = j.2.2.2.2 then 0 else raw label x j

omit [DecidableEq A] [Nonempty A] [Fintype L] in
theorem raw_nonneg (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : 0 ≤ raw label x j := by
  obtain ⟨h,Q,l,b,c⟩ := j
  have hu (d : A) : 0 ≤ BallMixing.weights label (uniformWeight A) Q l d := by
    unfold BallMixing.weights uniformWeight
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  exact mul_nonneg (ClassWalk.coeff_nonneg (uniformWeight _)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) x h Q)
    (div_nonneg (mul_nonneg (hu b) (hu c)) (sum_nonneg fun k _ => hu k))

omit [Nonempty A] [Fintype L] in
theorem nonneg (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : 0 ≤ mass label x j := by
  unfold mass
  split
  · exact le_rfl
  · exact raw_nonneg label x j

omit [Nonempty A] in
theorem diag_nonneg (label : Layer V m → A → L) (x : Tuple V i) :
    0 ≤ diag label x := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact raw_nonneg label x j
  · exact le_rfl

omit [DecidableEq A] in
theorem raw_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    ∑ j, raw label x j = 1 := by
  have hw (Q : Layer V m) :
      ∑ l, ∑ b, BallMixing.weights label (uniformWeight A) Q l b = 1 := by
    rw [sum_comm]
    simp only [BallMixing.weights, sum_ite_eq, mem_univ, ↓reduceIte, uniformWeight_sum]
  simp only [Fintype.sum_prod_type, raw, ← mul_sum, ClassField.class_mass, hw,
    mul_one, ClassWalk.coeff_sum hi hm, uniformWeight_sum]

theorem diag_add_mass (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    diag label x + (∑ j, mass label x j) = 1 := by
  rw [diag, ← sum_add_distrib, ← raw_sum hi hm label x]
  apply sum_congr rfl
  intro j _
  unfold mass
  split <;> simp

theorem total (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    ∑ j, mass label x j ≤ 1 := by
  rw [← diag_add_mass hi hm label x]
  exact le_add_of_nonneg_left (diag_nonneg label x)

omit [Nonempty A] in
theorem diagonal (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    diag label x ≤ (Fintype.card L : ℝ) / Fintype.card A := by
  let r := (Fintype.card L : ℝ) / Fintype.card A
  have havg : (∑ h, ∑ Q, ClassWalk.coeff i m (uniformWeight _) x h Q * r) = r := by
    simp only [← sum_mul, ClassWalk.coeff_sum hi hm, uniformWeight_sum, one_mul]
  refine le_trans ?_ havg.le
  simp only [diag, Fintype.sum_prod_type, sum_ite_eq, mem_univ, ↓reduceIte, raw, ← mul_sum]
  refine sum_le_sum fun h _ => sum_le_sum fun Q _ => ?_
  apply mul_le_mul_of_nonneg_left _ (ClassWalk.coeff_nonneg (uniformWeight _)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) x h Q)
  apply ClassField.diagonal_mass_le (BallMixing.weights label (uniformWeight A) Q)
  intro l b
  unfold BallMixing.weights uniformWeight
  split
  · exact Or.inr (one_div _).symm
  · exact Or.inl rfl

end PairWeights

end

-- PairKernel.lean
section

/-! Expand the uniformly relabelled class field using all choices of
(h,Q,l,b,c). The zero-weight cases do not require a conditional law. -/
open Finset LowDegree Complement MatrixTransfer PairWeights
namespace PairKernel
noncomputable section
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq L] {i m s : ℕ}

def hit (a : A → Equiv.Perm V) (z t : Tuple V s) (j : Idx V A L m) : Prop :=
  onTuple s (a j.2.2.2.1) (onTuple s j.1 z) =
    onTuple s (a j.2.2.2.2) (onTuple s j.1 t)

instance (a : A → Equiv.Perm V) (z t : Tuple V s) (j : Idx V A L m) :
    Decidable (hit a z t j) := by unfold hit; infer_instance

theorem support (a : A → Equiv.Perm V) (label : Layer V m → A → L)
    (ha : ∀ Q b c, label Q b = label Q c → ∀ v ∈ Q.val, a b v = a c v)
    (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L) (b c : A)
    (hne : raw label x (h,Q,l,b,c) ≠ 0) :
    ∀ j, a b (h (x j)) = a c (h (x j)) := by
  have hsub : (onLayer i h (index x)).val ⊆ Q.val := by
    by_contra hn
    simp [raw,ClassWalk.coeff,hn] at hne
  have hb : label Q b = l := by
    by_contra hn
    simp [raw,BallMixing.weights,hn] at hne
  have hc : label Q c = l := by
    by_contra hn
    simp [raw,BallMixing.weights,hn] at hne
  intro j
  apply ha Q b c (hb.trans hc.symm)
  apply hsub
  change h (x j) ∈ (index x).val.map h.toEmbedding
  rw [index_val]
  exact mem_map.mpr ⟨x j,mem_image_of_mem _ (mem_univ j),rfl⟩

variable [Fintype L]

def field (s i : ℕ) (a : A → Equiv.Perm V) (label : Layer V m → A → L) :=
  relabel i (uniformWeight _) (ClassField.field s a (BallMixing.weights label (uniformWeight A)))

theorem expansion (a : A → Equiv.Perm V) (label : Layer V m → A → L)
    (x : Tuple V i) (z t : Tuple V s) :
    field s i a label (index x,z,t) =
      ∑ j : Idx V A L m, if hit a z t j then raw label x j else 0 := by
  let u := BallMixing.weights label (uniformWeight A)
  unfold field relabel
  rw [walk_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  change uniformWeight _ h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
      ClassField.field s a u (Q,onTuple s h z,onTuple s h t) else 0) = _
  rw [← mul_assoc,mul_one_div,mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro Q _
  by_cases hs : (onLayer i h (index x)).val ⊆ Q.val
  · rw [if_pos hs,ClassField.field_apply]
    simp only [Fintype.sum_prod_type,hit,raw,ClassWalk.coeff,hs,↓reduceIte,mul_sum,
      mul_ite,mul_zero,u]
  · simp [hs,raw,ClassWalk.coeff]

end
end PairKernel


end

-- PairReduction.lean
section

/-! Match the positive-weight pairs to permutations on the complement.
Equal indices contribute a scalar times the identity. -/

open Finset LowDegree Complement MatrixTransfer PairWeights InvariantEntries
namespace PairKernel
noncomputable section
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [DecidableEq L] {i m s : ℕ}

def quotient (a : A → Equiv.Perm V) (x : Tuple V i) (j : Idx V A L m) :
    Equiv.Perm ↥(outside x) :=
  RestrictedQuotient.perm x j.1 (a j.2.2.2.1) (a j.2.2.2.2)

variable (a : A → Equiv.Perm V) (label : Layer V m → A → L)
    (ha : ∀ Q b c, label Q b = label Q c → ∀ v ∈ Q.val, a b v = a c v)

omit [Fintype A] [DecidableEq A] [DecidableEq L] in
lemma hit_self (x : Tuple V i) (z t : Fin s ↪ ↥(outside x))
    (h : Equiv.Perm V) (Q : Layer V m) (l : L) (b : A) :
    hit a (lift x z) (lift x t) (h,Q,l,b,b) ↔ z = t := by
  unfold hit
  rw [Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq]
  constructor
  · intro he
    exact Function.Embedding.ext fun j => Subtype.ext
      (congrArg (fun w : Tuple V s => w j) he)
  · exact congrArg (lift x)

include ha in
lemma term (x : Tuple V i) (z t : Fin s ↪ ↥(outside x)) (j : Idx V A L m) :
    (if hit a (lift x z) (lift x t) j then raw label x j else 0) =
    (if z = t then (if j.2.2.2.1 = j.2.2.2.2 then raw label x j else 0) else 0) +
    (if onTuple s (quotient a x j) z = t then mass label x j else 0) := by
  obtain ⟨h,Q,l,b,c⟩ := j
  by_cases he : b = c
  · subst c
    simp only [mass,↓reduceIte,hit_self,ite_self,add_zero]
  · by_cases hw : raw label x (h,Q,l,b,c) = 0
    · simp [mass,hw]
    · have hag := support a label ha x h Q l b c hw
      have hh : onTuple s (quotient a x (h,Q,l,b,c)) z = t ↔
          hit a (lift x z) (lift x t) (h,Q,l,b,c) :=
        RestrictedQuotient.action x h (a b) (a c) hag z t
      simp only [mass,he,↓reduceIte,ite_self,zero_add,hh]

include ha in
theorem fixed_card (x : Tuple V i) (j : Idx V A L m) (hj : mass label x j ≠ 0) :
    (BoundaryDecay.fixed (quotient a x j)).card + i =
      (RestrictedQuotient.agreements (a j.2.2.2.1) (a j.2.2.2.2)).card := by
  obtain ⟨h,Q,l,b,c⟩ := j
  have hr : raw label x (h,Q,l,b,c) ≠ 0 := by
    intro he
    simp [mass,he] at hj
  exact RestrictedQuotient.fixed_count x h (a b) (a c) (support a label ha x h Q l b c hr)

variable [Fintype L]
include ha in
theorem entries (x : Tuple V i) (z t : Fin s ↪ ↥(outside x)) :
    field s i a label (index x,lift x z,lift x t) =
      InvariantMixture.kernel (PairWeights.diag label x) (mass label x) (quotient a x) z t := by
  rw [expansion]
  simp only [term a label ha, sum_add_distrib,InvariantMixture.kernel]
  by_cases he : z = t <;> simp [he,PairWeights.diag]

end
end PairKernel


end

-- WordLabels.lean
section

/-! ## Canonical restriction classes for a symmetric word ball -/

open Finset LowDegree BoundaryDecay RestrictedQuotient
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m : ℕ}

def enumerate (Q : Layer V m) : Fin m ≃ ↥Q.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,Q.property])

/-- The restriction of a permutation is an ordered sample of m distinct labels. -/
def label (Q : Layer V m) (a : ↥(ball S W)) : Tuple V m where
  toFun k := a.val (enumerate Q k).val
  inj' _ _ h := (enumerate Q).injective (Subtype.ext (a.val.injective h))

theorem label_iff (Q : Layer V m) (a b : ↥(ball S W)) :
    label Q a = label Q b ↔ ∀ v ∈ Q.val, a.val v = b.val v := by
  constructor
  · intro he v hv
    obtain ⟨k,hk⟩ := (enumerate Q).surjective ⟨v,hv⟩
    have hh : a.val (enumerate Q k).val = b.val (enumerate Q k).val :=
      congrArg (fun z : Tuple V m => z k) he
    rwa [hk] at hh
  · intro h
    exact Function.Embedding.ext fun k => h _ (enumerate Q k).property

theorem label_card (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (Tuple V m) = (Fintype.card V).descFactorial m := by
  unfold Tuple
  rw [Fintype.card_embedding_eq,Fintype.card_fin]

theorem agreements_eq (a b : Equiv.Perm V) :
    agreements a b = fixed (b⁻¹*a) := by
  ext v
  rw [mem_agreements, fixed, mem_filter, and_iff_right (mem_univ _)]
  change a v = b v ↔ b.symm (a v) = v
  exact (b.symm_apply_eq).symm

theorem agreements_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (agreements a.val b.val).card < 49 * Fintype.card V := by
  rw [agreements_eq]
  exact fixed_lt hs h a b hne

end
end WordBall



end

-- BallBounds.lean
section

/-!
# The identity weight and numerical estimates for the word ball

Here B is the size of the ball, T is log B / log n, and A stands for αD.
Thus ηD = 100000 A. The estimates distinguish the root mean square error
exp (−1000 A) from the threshold exp (−100 A) outside the exceptional set.
-/

namespace BallBounds

/-- The last inequality of (9), including the case m > n. -/
theorem identity_bound (n m B : ℕ) (hn : 1 < n) (hB : 0 < B) :
    (n.descFactorial m : ℝ) / B ≤
      (n : ℝ) ^ ((m : ℝ) - Real.log (B : ℝ) / Real.log (n : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by positivity
  have hlog := (Real.log_pos hn').ne'
  have he : (n : ℝ) ^ (Real.log (B : ℝ) / Real.log (n : ℝ)) = B := by
    rw [Real.rpow_def_of_pos hp, mul_div_cancel₀ _ hlog, Real.exp_log (by positivity)]
  rw [Real.rpow_sub hp, Real.rpow_natCast, he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow n m

/-- With m = J + ⌊ηD/2⌋, the gap T − m is at least ηD/2. -/
theorem gap_of_floor (D J : ℕ) (T η α : ℝ) (hη : 0 ≤ η)
    (hα : 100000 * α = η) (hD : D ≤ J) (hT : 0 ≤ T)
    (hJ : (J : ℝ) ≤ (1 - η) * T) :
    50000 * (α * D) ≤ T - ((J + ⌊η * D / 2⌋₊ : ℕ) : ℝ) := by
  have hd : (D : ℝ) ≤ J := by exact_mod_cast hD
  have ht : (D : ℝ) ≤ T := by nlinarith
  have hfloor := Nat.floor_le (show 0 ≤ η * (D : ℝ) / 2 by positivity)
  rw [Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left ht hη, congrArg (fun x : ℝ => x * D) hα]

/-- The gap and log n ≥ 1 make the identity term exponentially small. -/
theorem identity_gap (n m : ℕ) (T A : ℝ) (hlog : 1 ≤ Real.log (n : ℝ))
    (hA : 0 ≤ A) (hgap : 50000 * A ≤ T - m) :
    (n : ℝ) ^ ((m : ℝ) - T) ≤ Real.exp (-50000 * A) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; norm_num at hlog)
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ T - m by linarith)]

/-- Both error terms fit in the difference between the two exponentials.
The larger threshold exp (−100 A) suffices for this step. -/
theorem theta_of_errors (s : ℕ) (A a δ : ℝ) (hA : 1 ≤ A) (hs : 1 ≤ s)
    (hsize : (s : ℝ) ≤ 2 * A) (ha : a ≤ Real.exp (-100 * A))
    (hδ : δ ≤ Real.exp (-100 * A)) :
    Real.exp (-(s : ℝ) / 8) + a + δ ≤ Real.exp (-(s : ℝ) / 10) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have he : 80 * Real.exp (-100 * A) ≤ Real.exp (-(s : ℝ) / 8) := calc
    _ ≤ Real.exp (100 * A - s / 8) * Real.exp (-100 * A) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact le_trans (by linarith) (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ht : (1 + 1/40) * Real.exp (-(s : ℝ) / 8) ≤ Real.exp (-(s : ℝ) / 10) := calc
    _ ≤ Real.exp ((s : ℝ) / 40) * Real.exp (-(s : ℝ) / 8) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact le_trans (by linarith) (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith

theorem theta_bound (n m s : ℕ) (T A : ℝ) (hlog : 1 ≤ Real.log (n : ℝ))
    (hgap : 50000 * A ≤ T - m) (hA : 1 ≤ A) (hs : 1 ≤ s)
    (hsize : (s : ℝ) ≤ 2 * A) {δ : ℝ} (hδ : δ ≤ Real.exp (-100 * A)) :
    Real.exp (-(s : ℝ) / 8) + (n : ℝ) ^ ((m : ℝ) - T) + δ ≤
      Real.exp (-(s : ℝ) / 10) := by
  apply theta_of_errors s A _ _ hA hs hsize _ hδ
  exact (identity_gap n m T A hlog (by linarith) hgap).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- The rate hypothesis with the diagonal weight bounded by n^(m−T). -/
theorem rate_log_bound (n m s : ℕ) (T A : ℝ) (hlog : 1 ≤ Real.log (n : ℝ))
    (hgap : 50000 * A ≤ T - m)
    (hA : 1 ≤ A) (hs : 1 ≤ s) (hsize : (s : ℝ) ≤ 2 * A) :
    (n : ℝ) ^ ((m : ℝ) - T) + (4/5 : ℝ)^s + Real.exp (-100 * A) ≤
      Real.exp (-(s : ℝ) / 20)^2 := by
  have hc : (4/5 : ℝ)^s ≤ Real.exp (-(s : ℝ) / 8) := by
    rw [show -(s : ℝ)/8 = (s : ℝ) * (-1/8) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    exact le_trans (by norm_num) (Real.add_one_le_exp (-1/8))
  rw [sq, ← Real.exp_add, show -(s : ℝ)/20 + -(s : ℝ)/20 = -(s : ℝ)/10 by ring]
  refine le_trans ?_ (theta_bound n m s _ A hlog hgap hA hs hsize le_rfl)
  rw [add_comm (Real.exp _)]
  exact add_le_add (add_le_add le_rfl hc) le_rfl

/-- The numerical rate hypothesis of BallMixing.mean_test with the
falling factorial diagonal bound and r = exp (−s/20). -/
theorem rate_bound (n m B s : ℕ) (A : ℝ) (hn : 1 < n) (hB : 0 < B)
    (hlog : 1 ≤ Real.log (n : ℝ))
    (hgap : 50000 * A ≤ Real.log (B : ℝ) / Real.log (n : ℝ) - m)
    (hA : 1 ≤ A) (hs : 1 ≤ s) (hsize : (s : ℝ) ≤ 2 * A) :
    (n.descFactorial m : ℝ) / B + (4/5 : ℝ)^s + Real.exp (-100 * A) ≤
      Real.exp (-(s : ℝ) / 20)^2 := by
  refine le_trans ?_ (rate_log_bound n m s _ A hlog hgap hA hs hsize)
  exact add_le_add (add_le_add (identity_bound n m B hn hB) le_rfl) le_rfl

open LayerNorm

/-- The square of the second singular value bound is at most (3/4)^(m-i).
The exponent 32000 A is smaller than the paper's ηD/3. -/
theorem beta_bound (m i d : ℕ) (A : ℝ) (hm : 0 < m) (hd : m ≤ 4 * (d+1))
    (hgap : 32000 * A ≤ ((m - i : ℕ) : ℝ)) :
    beta m i d ≤ Real.exp (-4000 * A) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd' : (m : ℝ) ≤ 4 * ((d+1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hfrac : (1 : ℝ)/4 ≤ ((d+1 : ℕ) : ℝ) / m := (le_div_iff₀ hp).mpr (by linarith)
  have hx : max (1 - ((d+1 : ℕ) : ℝ) / m) 0 ≤ Real.exp (-1/4) :=
    max_le (le_trans (by linarith) (Real.add_one_le_exp _)) (Real.exp_pos _).le
  apply (sq_le_sq₀ (beta_nonneg _ _ _) (Real.exp_pos _).le).mp
  rw [beta_sq]
  refine le_trans (pow_le_pow_left₀ (le_max_right _ _) hx (m-i)) ?_
  rw [← Real.exp_nat_mul, sq, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The direct L² estimate before removing exceptional prefixes. -/
theorem error_sq (n m i D s : ℕ) (A : ℝ) (hn : 0 < n)
    (hA : 1 ≤ A) (hD : 1000 * A ≤ D) (hm : 0 < m)
    (hd : m ≤ 4 * (D - 2*s + 1))
    (hgap : 32000 * A ≤ ((m - i : ℕ) : ℝ))
    (hsize : (s : ℝ) * Real.log n ≤ 2 * A) :
    (max (2 * Real.exp (-10 * D)) (beta m i (D - 2*s)))^2 * (n : ℝ)^s ≤
      Real.exp (-1000 * A)^2 := by
  have hξ : 2 * Real.exp (-10 * D) ≤ Real.exp (-4000 * A) := calc
    _ ≤ Real.exp 1 * Real.exp (-10 * D) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact le_trans (by norm_num) (Real.add_one_le_exp (1 : ℝ))
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hx := max_le hξ (beta_bound m i _ A hm hd hgap)
  have he : (n : ℝ)^s = Real.exp ((s : ℝ) * Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (le_trans (beta_nonneg _ _ _) (le_max_right _ _)) hx 2) (by positivity)).trans ?_
  rw [he, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The numerical exceptional-set hypothesis of BallMixing.mean_test for
p = δ = exp (−100 A). -/
theorem num_bound (n m i D s : ℕ) (A : ℝ) (hn : 0 < n)
    (hA : 1 ≤ A) (hD : 1000 * A ≤ D) (hm : 0 < m)
    (hd : m ≤ 4 * (D - 2*s + 1))
    (hgap : 32000 * A ≤ ((m - i : ℕ) : ℝ))
    (hsize : (s : ℝ) * Real.log n ≤ 2 * A) :
    (max (2 * Real.exp (-10 * D)) (beta m i (D - 2*s)))^2 * (n : ℝ)^s ≤
      Real.exp (-100 * A) * Real.exp (-100 * A)^2 := by
  refine (error_sq n m i D s A hn hA hD hm hd hgap hsize).trans ?_
  rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Equation (14), written with r^q and the square root as in the conclusion
of BallMixing.mean_test. Here q satisfies the two ceiling bounds. -/
theorem walk_bound (n s q : ℕ) (A : ℝ) (hn : 0 < n)
    (hlog : 1 ≤ Real.log (n : ℝ)) (hA : 100 * Real.log n ≤ A)
    (hs : A ≤ 2 * (s : ℝ) * Real.log n)
    (hq : 100000 * Real.log n ≤ (q : ℝ)) (hq' : (q : ℝ) ≤ 100000 * Real.log n + 1) :
    (q : ℝ) * Real.exp (-100 * A) +
      Real.exp (-(s : ℝ) / 20)^q * Real.sqrt ((n : ℝ)^s) ≤ Real.exp (-50 * A) := by
  have hroot : Real.sqrt ((n : ℝ)^s) = Real.exp ((s : ℝ) * Real.log n / 2) := by
    have he : (n : ℝ)^s = Real.exp ((s : ℝ) * Real.log n / 2)^2 := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  have hw : Real.exp (-(s : ℝ) / 20)^q * Real.sqrt ((n : ℝ)^s) ≤
      Real.exp (-100 * A) := by
    rw [hroot, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ (s : ℝ) by positivity)]
  have hq1 : (q : ℝ) + 1 ≤ Real.exp (50 * A) := calc
    _ ≤ (25 * A + 1)^2 := by
      nlinarith [show 0 ≤ A * (A - 100) from mul_nonneg (by linarith) (by linarith)]
    _ ≤ Real.exp (25 * A)^2 := by
      exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (q + 1 : ℝ) * Real.exp (-100 * A) := by rw [add_mul, one_mul]; exact add_le_add le_rfl hw
    _ ≤ Real.exp (50 * A) * Real.exp (-100 * A) :=
      mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- All three numerical bounds with the floors and ceiling used in the
proof. The two upper bounds on J give the gaps for the diagonal and
the layer estimates separately. -/
theorem paper_bounds (n m i D J s q B : ℕ) (η α : ℝ)
    (hn : 1 < n) (hB : 0 < B) (hlog : 1 ≤ Real.log (n : ℝ))
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hα : 100000 * α = η)
    (hD : 100 * Real.log n ≤ α * D) (hJ : D ≤ J)
    (hJ₁ : (J : ℝ) ≤ (1 + α/1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - η) * (Real.log B / Real.log n))
    (hm : m = J + ⌊η * D / 2⌋₊) (hi : i ≤ J)
    (hs : ⌊α * D / Real.log n⌋₊ ≤ s) (hs' : s ≤ 2 * ⌊α * D / Real.log n⌋₊)
    (hq : q = ⌈100000 * Real.log n⌉₊) :
    let A := α * D
    ((n.descFactorial m : ℝ) / B + (4/5 : ℝ)^s + Real.exp (-100 * A) ≤
      Real.exp (-(s : ℝ) / 20)^2) ∧
    ((max (2 * Real.exp (-10 * D)) (beta m i (D - 2*s)))^2 * (n : ℝ)^s ≤
      Real.exp (-100 * A) * Real.exp (-100 * A)^2) ∧
    ((q : ℝ) * Real.exp (-100 * A) +
      Real.exp (-(s : ℝ) / 20)^q * Real.sqrt ((n : ℝ)^s) ≤ Real.exp (-50 * A)) := by
  let A := α * D
  let L := Real.log (n : ℝ)
  let t := ⌊A / L⌋₊
  have hL : 0 < L := by unfold L; linarith only [hlog]
  have hA : 1 ≤ A := by unfold A; linarith only [hD,hlog]
  have hAL : 100 * L ≤ A := hD
  have hηD : η * D = 100000 * A := by rw [← hα]; unfold A; ring
  have hAD : 100000 * A ≤ D := by
    rw [← hηD]
    exact mul_le_of_le_one_left (by positivity) hη'
  have hts : (t : ℝ) ≤ s := by exact_mod_cast (show t ≤ s from hs)
  have hst : (s : ℝ) ≤ 2 * t := by exact_mod_cast (show s ≤ 2*t from hs')
  have ht₁ : (t : ℝ) * L ≤ A := (le_div_iff₀ hL).mp
    (Nat.floor_le (div_nonneg (by linarith only [hA]) hL.le))
  have ht₂ : A < (t + 1 : ℝ) * L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
  have hlow : A ≤ 2 * (s : ℝ) * L := by
    linarith only [ht₂, hAL, hL, mul_le_mul_of_nonneg_right hts hL.le]
  have hupp : (s : ℝ) * L ≤ 2 * A := by
    linarith only [ht₁, mul_le_mul_of_nonneg_right hst hL.le]
  have hs₁ : 1 ≤ s := Nat.pos_of_ne_zero (by
    intro he
    rw [he, Nat.cast_zero, mul_zero, zero_mul] at hlow
    linarith only [hlow,hA])
  have hs₂ : (s : ℝ) ≤ 2 * A :=
    (le_mul_of_one_le_right (by positivity) hlog).trans hupp
  have hT : 0 ≤ Real.log B / Real.log n :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hB)) hL.le
  have hgap := gap_of_floor D J _ η α hη hα hJ hT hJ₂
  rw [← hm] at hgap
  refine ⟨rate_bound n m B s A hn hB hlog hgap hA hs₁ hs₂, ?_, ?_⟩
  · have hmi : 32000 * A ≤ ((m-i : ℕ) : ℝ) := by
      have hi' : (i : ℝ) ≤ J := by exact_mod_cast hi
      rw [Nat.cast_sub (by omega : i ≤ m), hm, Nat.cast_add]
      linarith only [Nat.lt_floor_add_one (η * D / 2), hηD, hA, hi']
    have hmd : m ≤ 2 * D := by
      have hu : (m : ℝ) ≤ 2 * D := by
        rw [hm, Nat.cast_add]
        have hf := Nat.floor_le (show 0 ≤ η * D / 2 by positivity)
        change 100000 * (α * D) ≤ D at hAD
        change η * D = 100000 * (α * D) at hηD
        linarith only [hJ₁,hf,hηD,hAD,show 0 ≤ (D : ℝ) by positivity]
      exact_mod_cast hu
    have hsd : 4 * s ≤ D := by
      have hu : 4 * (s : ℝ) ≤ D := by linarith only [hs₂,hAD,hA]
      exact_mod_cast hu
    exact num_bound n m i D s A (by omega) hA (by linarith only [hAD,hA])
      (by omega) (by omega) hmi hupp
  · apply walk_bound n s q A (by omega) hlog hD hlow
    · rw [hq]; exact Nat.le_ceil _
    · rw [hq]; exact (Nat.ceil_lt_add_one (by positivity)).le

end BallBounds


end

-- WordQuotients.lean
section

/-!
## Equation (9) and the quotient decomposition for B_W

Every summation index consists of a permutation h, an m-set Q, the
ordered image of Q and two elements of the actual ball. Zero weights
pad out impossible choices. No quotient data are assumed.
-/
open Finset LowDegree BoundaryDecay Complement MatrixTransfer
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {S : Finset (Equiv.Perm V)} {W m i s : ℕ}

abbrev Choices (S : Finset (Equiv.Perm V)) (W m : ℕ) :=
  PairWeights.Idx V ↥(ball S W) (Tuple V m) m

def images (S : Finset (Equiv.Perm V)) (W m : ℕ) :
    Layer V m → ↥(ball S W) → Tuple V m := label

def element (S : Finset (Equiv.Perm V)) (W : ℕ) : ↥(ball S W) → Equiv.Perm V :=
  Subtype.val

theorem agree (S : Finset (Equiv.Perm V)) (W m : ℕ) (Q : Layer V m)
    (b c : ↥(ball S W)) (he : images S W m Q b = images S W m Q c) :
    ∀ v ∈ Q.val, element S W b v = element S W c v := (label_iff Q b c).mp he

def identityCap (S : Finset (Equiv.Perm V)) (W m : ℕ) : ℝ :=
  ((Fintype.card V).descFactorial m : ℝ) / (ball S W).card

def exponent (S : Finset (Equiv.Perm V)) (W : ℕ) : ℝ :=
  Real.log (ball S W).card / Real.log (Fintype.card V)

theorem diag_bound (S : Finset (Equiv.Perm V)) (W : ℕ)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (x : Tuple V i) :
    PairWeights.diag (images S W m) x ≤ identityCap S W m := by
  have h := PairWeights.diagonal hi hm (images S W m) x
  rw [label_card,Fintype.card_coe] at h
  exact h

theorem identity_bound (S : Finset (Equiv.Perm V)) (W : ℕ)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 1 < Fintype.card V) (x : Tuple V i) :
    PairWeights.diag (images S W m) x ≤
      (Fintype.card V : ℝ) ^ ((m : ℝ) - exponent S W) :=
  (diag_bound S W hi hm x).trans
    (BallBounds.identity_bound _ _ _ hn (card_pos.mpr ⟨1,one_mem S W⟩))

theorem distinct (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) : j.2.2.2.1 ≠ j.2.2.2.2 := by
  intro he
  exact hj (if_pos he)

theorem fixed_eq (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) :
    (fixed (PairKernel.quotient (element S W) x j)).card + i =
      (fixed (j.2.2.2.2.val⁻¹ * j.2.2.2.1.val)).card := by
  rw [← agreements_eq]
  exact PairKernel.fixed_card (element S W) (images S W m) (agree S W m) x j hj

/-- The general F-i bound, without the numerical support hypothesis. -/
theorem fixed_le {F : ℕ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) :
    (fixed (PairKernel.quotient (element S W) x j)).card ≤ F-i := by
  have he := fixed_eq x j hj
  have hn : j.2.2.2.2.val⁻¹ * j.2.2.2.1.val ≠ 1 :=
    fun h => distinct x j hj (Subtype.ext (inv_mul_eq_one.mp h).symm)
  have hb := hF _ (quotient_mem hs j.2.2.2.1.property j.2.2.2.2.property) hn
  omega

theorem few (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) :
    100 * (fixed (PairKernel.quotient (element S W) x j)).card <
      49 * (Fintype.card V - i) := by
  have he := fixed_eq x j hj
  have hb := fixed_lt hs h _ _ (distinct x j hj)
  omega

/-- Entrywise expansion of the actual word-ball field on a prefix complement. -/
theorem entries (S : Finset (Equiv.Perm V)) (W m : ℕ)
    (x : Tuple V i) (z t : Fin s ↪ ↥(outside x)) :
    PairKernel.field s i (element S W) (images S W m)
      (index x,InvariantEntries.lift x z,InvariantEntries.lift x t) =
    InvariantMixture.kernel (PairWeights.diag (images S W m) x)
      (PairWeights.mass (images S W m) x)
      (PairKernel.quotient (element S W) x) z t :=
  PairKernel.entries (element S W) (images S W m) (agree S W m) x z t

/-- Construct the former structural hypothesis of the conditional mixing
theorem, with the sharper falling-factorial bound for the identity mass. -/
def quotientData (s : ℕ) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) :
    QuotientExpansion.Data (Choices S W m)
      (PairKernel.field s i (element S W) (images S W m)) (identityCap S W m) where
  diag := PairWeights.diag (images S W m)
  diagonal := diag_bound S W hi hm
  perm := PairKernel.quotient (element S W)
  mass := PairWeights.mass (images S W m)
  nonneg := PairWeights.nonneg (images S W m)
  total := PairWeights.total hi hm (images S W m)
  few x j hj := by
    have hb := few hs h x j hj
    omega
  entries := entries S W m

end
end WordBall


end

-- RestrictionCount.lean
section

/-!
# Counting restrictions on a fixed set

A label is the ordered image of Q. We sum only over labels that occur
on the word ball. Each corresponding class contributes exactly one
copy of the uniform point mass to the coefficient of the identity.
-/

namespace RestrictionCount
open Finset LowDegree WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m s : ℕ}
    (S : Finset (Equiv.Perm V)) (W : ℕ) (Q : Layer V m)

def labels : Finset (Tuple V m) := univ.image (images S W m Q)

def fiber (l : Tuple V m) : Finset ↥(ball S W) :=
  univ.filter (fun b => images S W m Q b = l)

abbrev weight (Q : Layer V m) :=
  BallMixing.weights (images S W m) (uniformWeight ↥(ball S W)) Q

theorem unit_ne : (1 : ℝ) / (ball S W).card ≠ 0 :=
  div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1,one_mem S W⟩).ne')

theorem weight_eq (l : Tuple V m) (b : ↥(ball S W)) :
    weight S W Q l b =
      if images S W m Q b = l then (1 : ℝ) / (ball S W).card else 0 := by
  simp only [weight, BallMixing.weights, uniformWeight, Fintype.card_coe, one_div]

theorem fiber_mass (l : Tuple V m) :
    (∑ b, weight S W Q l b) = (fiber S W Q l).card * ((1 : ℝ) / (ball S W).card) := by
  simp only [weight_eq, ← sum_filter, sum_const, nsmul_eq_mul, fiber]

theorem support :
    (univ.filter fun l => (∑ b, weight S W Q l b) ≠ 0) = labels S W Q := by
  ext l
  simp only [mem_filter, mem_univ, true_and, fiber_mass, mul_ne_zero_iff,
    and_iff_left (unit_ne S W), Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  simp [Finset.Nonempty, fiber, labels]

/-- The contribution of equal pairs b = c, before averaging over Q. -/
def diag : ℝ := ∑ l, ∑ b, weight S W Q l b * weight S W Q l b / (∑ k, weight S W Q l k)

theorem diagonal : diag S W Q = ((labels S W Q).card : ℝ) / (ball S W).card := by
  have hv (l : Tuple V m) (b : ↥(ball S W)) :
      weight S W Q l b = 0 ∨ weight S W Q l b = 1 / (Fintype.card ↥(ball S W) : ℝ) := by
    rw [weight_eq, Fintype.card_coe]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [diag, ClassField.diagonal_mass (weight S W Q) hv, support, Fintype.card_coe]

theorem diagonal_le : diag S W Q ≤ identityCap S W m := by
  rw [diagonal, identityCap, ← label_card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

theorem power_bound (hn : 1 < Fintype.card V) :
    diag S W Q ≤ (Fintype.card V : ℝ) ^ ((m : ℝ) - exponent S W) :=
  (diagonal_le S W Q).trans
    (BallBounds.identity_bound _ _ _ hn (card_pos.mpr ⟨1,one_mem S W⟩))

theorem quotient_iff (b c : ↥(ball S W)) (z t : Tuple V s) :
    onTuple s (c.val⁻¹ * b.val) z = t ↔ onTuple s b.val z = onTuple s c.val t := by
  rw [← (onTuple s c.val).injective.eq_iff, ← onTuple_mul, mul_inv_cancel_left]

/-- Row z and column t of the field for a fixed Q. In particular, the
quotient appearing in the indicator sends z to t. -/
theorem entry (z t : Tuple V s) :
    ClassField.field s (element S W) (weight S W) (Q,z,t) =
      (1 : ℝ) / (ball S W).card * ∑ l ∈ labels S W Q,
        (1 / ((fiber S W Q l).card : ℝ)) *
        ∑ b ∈ fiber S W Q l, ∑ c ∈ fiber S W Q l,
          if onTuple s (c.val⁻¹ * b.val) z = t then (1 : ℝ) else 0 := by
  rw [ClassField.field_apply, mul_sum]
  rw [← sum_subset (subset_univ (labels S W Q)) ?_]
  · apply sum_congr rfl
    intro l _
    rw [← mul_assoc, mul_sum, ← sum_subset (subset_univ (fiber S W Q l)) ?_]
    · apply sum_congr rfl
      intro b hb
      rw [mul_sum, ← sum_subset (subset_univ (fiber S W Q l)) ?_]
      · apply sum_congr rfl
        intro c hc
        rw [fiber_mass, weight_eq, weight_eq, if_pos (mem_filter.mp hb).2,
          if_pos (mem_filter.mp hc).2]
        unfold element
        by_cases he : onTuple s b.val z = onTuple s c.val t
        · rw [if_pos he, if_pos ((quotient_iff S W b c z t).mpr he),
            mul_one, mul_div_mul_right _ _ (unit_ne S W), ← mul_div_assoc, mul_one]
        · rw [if_neg he, if_neg (mt (quotient_iff S W b c z t).mp he), mul_zero]
      · intro c hc he
        have h : images S W m Q c ≠ l := fun heq => he (mem_filter.mpr ⟨hc,heq⟩)
        simp [weight_eq, h]
    · intro b hb he
      have h : images S W m Q b ≠ l := fun heq => he (mem_filter.mpr ⟨hb,heq⟩)
      simp [weight_eq, h]
  · intro l _ hl
    apply sum_eq_zero
    intro b hb
    have h : images S W m Q b ≠ l := fun heq => hl (mem_image.mpr ⟨b,hb,heq⟩)
    simp [weight_eq, h]

end
end RestrictionCount


end

-- BlockNumbers.lean
section

/-!
# Numerical choices for a block

Write L for log n. Both possible block lengths are covered by the
interval from ⌊αD/L⌋ to twice this quantity. The integer part in the
choice of m costs less than one in the estimate of m − i.
-/

namespace BlockNumbers

theorem choices (D J i s : ℕ) (L η α : ℝ) (hL : 1 ≤ L) (ha : 0 < α)
    (he : 100000 * α = η) (heta : η ≤ 1/2) (hA : 100 * L ≤ α * D)
    (hJ : D ≤ J) (hJ' : 2*J ≤ 3*D) (hi : i ≤ J)
    (hs : ⌊α * D / L⌋₊ ≤ s) (hs' : s ≤ 2 * ⌊α * D / L⌋₊) :
    let m := J + ⌊η * D / 2⌋₊
    i ≤ m ∧ 0 < m ∧ m ≤ 2 * D ∧ 1000 * (α * D) ≤ D ∧
      32000 * (α * D) ≤ ((m-i : ℕ) : ℝ) ∧ 1 ≤ s ∧ 100 * s ≤ D ∧
      (s : ℝ) * L ≤ 2 * (α * D) ∧ α * D ≤ 2 * (s : ℝ) * L := by
  intro m
  have hLp : 0 < L := by linarith only [hL]
  have hη : 0 < η := by linarith only [he,ha]
  have hηD : η * D = 100000 * (α * D) := by rw [← he, mul_assoc]
  have hsmall : 200000 * (α * D) ≤ D := by
    linarith only [hηD, mul_le_mul_of_nonneg_right heta (Nat.cast_nonneg (α := ℝ) D)]
  have hD : 0 < D := Nat.cast_pos.mp (show (0 : ℝ) < D by linarith only [hL,hA,hsmall])
  have hJm : J ≤ m := Nat.le_add_right _ _
  have him := hi.trans hJm
  have hlow : 1 ≤ s := by
    apply le_trans _ hs
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hLp]
    linarith only [hA,hL]
  have hsL : (s : ℝ) * L ≤ 2 * (α * D) := by
    have htop : (s : ℝ) ≤ 2 * (⌊α * D / L⌋₊ : ℝ) := by exact_mod_cast hs'
    have hfloor := (le_div_iff₀ hLp).mp (Nat.floor_le (show 0 ≤ α * D / L by positivity))
    linarith only [hfloor,mul_le_mul_of_nonneg_right htop hLp.le]
  refine ⟨him, hD.trans_le (hJ.trans hJm), ?_, ?_, ?_, hlow, ?_, hsL, ?_⟩
  · have hJr : 2 * (J : ℝ) ≤ 3 * D := by exact_mod_cast hJ'
    have hfloor := Nat.floor_le (show 0 ≤ η * D / 2 by positivity)
    have hub : (J : ℝ) + (⌊η * D / 2⌋₊ : ℝ) ≤ 2 * D := by
      linarith only [hJr,hfloor,hηD,hsmall,Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast hub
  · linarith only [hsmall,hA,hL]
  · rw [Nat.cast_sub him]
    unfold m
    rw [Nat.cast_add]
    have hir : (i : ℝ) ≤ J := Nat.cast_le.mpr hi
    linarith only [hir,Nat.lt_floor_add_one (η * D / 2),hηD,hA,hL]
  · have hub : 100 * (s : ℝ) ≤ D := by
      linarith only [hsL,hsmall,hL,hA,
        mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) s)]
    exact_mod_cast hub
  · have hsr : (⌊α * D / L⌋₊ : ℝ) ≤ s := Nat.cast_le.mpr hs
    have hfloor := (div_lt_iff₀ hLp).mp (Nat.lt_floor_add_one (α * D / L))
    linarith only [hfloor,mul_le_mul_of_nonneg_right hsr hLp.le,hA,hL]

theorem ceil_choices (L : ℝ) (hL : 1 ≤ L) :
    100000 * L ≤ (⌈100000 * L⌉₊ : ℝ) ∧
      (⌈100000 * L⌉₊ : ℝ) ≤ 100000 * L + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩

end BlockNumbers


end

-- Accuracy.lean
section

/-!
# From total variation on tuples to an operator bound

Subtract the uniform matrix. Inversion symmetry gives the same absolute
sum bound in each column as in each row. Weighted Cauchy--Schwarz then
gives the operator bound. The subtraction does not change the walk on
vectors of mean zero.
-/

namespace Accuracy
open Finset LowDegree

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-- Every row on ordered D-tuples has total variation distance at most
exp(−10D) from the uniform law. -/
def Accurate (D : ℕ) (σ : Equiv.Perm V → ℝ) : Prop :=
  ∀ z : Tuple V D, (∑ t : Tuple V D,
    |(∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
      (Fintype.card (Tuple V D) : ℝ)⁻¹|) / 2 ≤ Real.exp (-10 * D)

private noncomputable def entry (σ : Equiv.Perm V → ℝ) (z t : Tuple V D) : ℝ :=
  (∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
    (Fintype.card (Tuple V D) : ℝ)⁻¹

private lemma entry_symm (σ : Equiv.Perm V → ℝ) (hinv : ∀ g, σ g⁻¹ = σ g)
    (z t : Tuple V D) : entry σ z t = entry σ t z := by
  unfold entry
  congr 1
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple D g z = t then σ g else 0) =
    (if onTuple D g⁻¹ t = z then σ g⁻¹ else 0)
  have he : onTuple D g z = t ↔ onTuple D g⁻¹ t = z := by
    constructor
    · intro e
      rw [← e, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro e
      rw [← e, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he, hinv]

private lemma centered_action (σ : Equiv.Perm V → ℝ) (u : Rows (Tuple V D))
    (hu : (∑ t, u t) = 0) (z : Tuple V D) :
    walk σ (onTuple D) u z = ∑ t, entry σ z t * u t := by
  rw [walk_apply]
  unfold entry
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hu, mul_zero, sub_zero]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp [ite_mul]

private lemma row_sq {X : Type*} [Fintype X] (a v : X → ℝ)
    {r : ℝ} (hr : (∑ t, |a t|) ≤ r) :
    (∑ t, a t * v t)^2 ≤ r * ∑ t, |a t| * (v t)^2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun t => Real.sqrt |a t|) (fun t => Real.sqrt |a t| * |v t|)
  have he (t : X) : Real.sqrt |a t| * (Real.sqrt |a t| * |v t|) = |a t * v t| := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (abs_nonneg _), abs_mul]
  simp only [he, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at hcs
  calc
    _ = |∑ t, a t * v t|^2 := (sq_abs _).symm
    _ ≤ (∑ t, |a t * v t|)^2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _
    _ ≤ (∑ t, |a t|) * ∑ t, |a t| * (v t)^2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hr
      (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

private lemma norm_sq {X : Type*} [Fintype X] (u : Rows X) :
    ‖u‖ ^ 2 = ∑ t, (u t)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply, sq]

theorem spectral (σ : Equiv.Perm V → ℝ) (hinv : ∀ g, σ g⁻¹ = σ g)
    (h : Accurate D σ) (u : Rows (Tuple V D)) (hu : (∑ x, u x) = 0) :
    ‖walk σ (onTuple D) u‖ ≤ (2 * Real.exp (-10 * D)) * ‖u‖ := by
  let r := 2 * Real.exp (-10 * D)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hrow (z : Tuple V D) : (∑ t, |entry σ z t|) ≤ r := by
    unfold entry r
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (h z)
  have hcol (t : Tuple V D) : (∑ z, |entry σ z t|) ≤ r := by
    simp_rw [fun z => entry_symm σ hinv z t]
    exact hrow t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [norm_sq, mul_pow, norm_sq]
  calc
    _ ≤ ∑ z, r * ∑ t, |entry σ z t| * (u t)^2 := by
      apply sum_le_sum
      intro z _
      rw [centered_action σ u hu]
      exact row_sq (entry σ z) (fun t => u t) (hrow z)
    _ = r * ∑ t, (∑ z, |entry σ z t|) * (u t)^2 := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ r * ∑ t, r * (u t)^2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hcol t) (sq_nonneg _)) hr
    _ = _ := by rw [← mul_sum, ← mul_assoc, ← sq]

end Accuracy



end

-- WordMixing.lean
section

/-! ## Conditional contraction with a uniform word from the actual ball -/
open Finset LowDegree LayerNorm PrefixMixing MatrixTransfer
namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W i m s D : ℕ}

def experiment (S : Finset (Equiv.Perm V)) (W i s : ℕ)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g) (hone : ∑ g, σ g = 1) :=
  ClassWalk.walk i s (element S W) σ (uniformWeight _) hσ hone
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum

def tv (μ : Tuple V i → (Fin s → V) → ℝ) : ℝ :=
  (∑ x, |(∑ z, μ x z) - (Fintype.card (Tuple V i) : ℝ)⁻¹|) / 2

/-- The law is independent of all the auxiliary restriction choices. -/
theorem step (S : Finset (Equiv.Perm V)) (W i s : ℕ)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g) (hone : ∑ g, σ g = 1)
    (f : Tuple V i → (Fin s → V) → ℝ) (x : Tuple V i) (z : Fin s → V) :
    (experiment S W i s σ hσ hone).step f x z =
      ∑ h, σ h * ((∑ a : ↥(ball S W),
        f (onTuple i (h.trans a.val) x) (postperm (Fin s) (h.trans a.val) z)) /
          (ball S W).card) := by
  unfold Walk.step
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  simp only [experiment,ClassWalk.walk,ClassWalk.move,element,uniformWeight,
    Fintype.card_coe,div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  ring

/-- Equation (M). The quotient expansion, its weights and its fixed-point
bounds are now conclusions of the word-ball construction. -/
theorem mean_test (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (p δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hrate : identityCap S W m + (4/5 : ℝ)^s + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * (Fintype.card V : ℝ)^s ≤ p * δ^2)
    (hsize : 100*s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |((experiment S W i s σ hσ hone).step^[q] f) x z|) ≤
      tv μ + (q : ℝ) * p + r^q * Real.sqrt ((Fintype.card V : ℝ)^s) := by
  have hc : 0 < Fintype.card (Tuple V i) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, (Fintype.card (Tuple V i) : ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  exact BallMixing.mean_test hi hm hs hn σ hσ hone hinv hξ hmix (element S W)
    (uniformWeight _) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum
    (images S W m) (agree S W m) _ p δ _ r (by positivity) hc1 hδ hr hrate hnum
    (QuotientExpansion.toQuotients (M := ClassField.field s (element S W)
      (BallMixing.weights (images S W m) (uniformWeight _))) (quotientData s hsymm h hi hm))
    hsize q hf hf1 μ hμ hprob


/-- Proposition 9 through (14). The accuracy assumption is total variation
on D-tuples. No matrix or quotient estimate is a hypothesis. -/
theorem block_estimate (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    {J : ℕ} (η α : ℝ) (ha : 0 < α) (he : 100000 * α = η) (heta : η ≤ 1/2)
    (hn : 1 < Fintype.card V) (hlog : 1 ≤ Real.log (Fintype.card V))
    (hlarge : 3*D ≤ Fintype.card V) (hD : 100 * Real.log (Fintype.card V) ≤ α * D)
    (hJ : D ≤ J) (hJ₁ : (J : ℝ) ≤ (1 + α/1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - η) * exponent S W) (hi : i ≤ J)
    (hs : ⌊α * D / Real.log (Fintype.card V)⌋₊ ≤ s)
    (hs' : s ≤ 2 * ⌊α * D / Real.log (Fintype.card V)⌋₊)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g)
    (hmix : Accuracy.Accurate D σ)
    {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1) :
    let q := ⌈100000 * Real.log (Fintype.card V)⌉₊
    (∑ x, ∑ z, μ x z * |((experiment S W i s σ hσ hone).step^[q] f) x z|) ≤
      tv μ + Real.exp (-50 * (α * D)) := by
  intro q
  let m := J + ⌊η * D / 2⌋₊
  have hη : 0 ≤ η := by linarith only [he,ha]
  have hJ' : 2*J ≤ 3*D := by
    have hle := mul_le_mul_of_nonneg_right
      (show 1 + α/1000 ≤ (3:ℝ)/2 by linarith only [he,heta]) (Nat.cast_nonneg (α := ℝ) D)
    have h' : 2 * (J : ℝ) ≤ 3 * D := by linarith only [hJ₁,hle]
    exact_mod_cast h'
  obtain ⟨him,_,hm,_,_,_,hsD,_,_⟩ :=
    BlockNumbers.choices D J i s _ η α hlog ha he heta hD hJ hJ' hi hs hs'
  change i ≤ m at him
  change m ≤ 2 * D at hm
  obtain ⟨hrate,hnum,hwalk⟩ := BallBounds.paper_bounds (Fintype.card V) m i D J s q
    (ball S W).card η α hn (card_pos.mpr ⟨1,one_mem S W⟩) hlog hη
    (by linarith only [heta]) he hD hJ hJ₁ hJ₂ rfl hi hs hs' rfl
  have hb := mean_test hsymm h him (by omega) (by omega : 2*s ≤ D) (by omega)
    σ hσ hone hinv (by positivity : 0 ≤ 2 * Real.exp (-10 * D)) (Accuracy.spectral σ hinv hmix)
    (Real.exp (-100 * (α * D))) (Real.exp (-100 * (α * D))) (Real.exp (-(s : ℝ) / 20))
    (Real.exp_pos _) (Real.exp_pos _).le hrate hnum (by omega) q hf hf1 μ hμ hprob
  rw [add_assoc] at hb
  exact hb.trans (add_le_add le_rfl hwalk)

end
end WordBall


end

-- ClassFrobenius.lean
section

/-!
# The squared Frobenius norm of the restriction matrix

For a fixed input z, write its row as a convex combination indexed by a
class and one permutation. Each summand is a relabelling of the conditional
distribution of the image of z. Its squared norm is independent of that
permutation. The weighted sum of these squared norms is the diagonal entry.
-/

namespace ClassField
open Finset LowDegree
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {m s : ℕ}

private lemma weighted_sq (w v : L → A → ℝ) (hw : ∀ l b, 0 ≤ w l b)
    (hone : (∑ l, ∑ b, w l b) = 1) :
    (∑ l, ∑ b, w l b * v l b)^2 ≤ ∑ l, ∑ b, w l b * (v l b)^2 := by
  let M := ∑ l, ∑ b, w l b * v l b
  have hv : 0 ≤ ∑ l, ∑ b,
      (w l b * (v l b)^2 - (2 * M) * (w l b * v l b) + M^2 * w l b) := by
    apply sum_nonneg
    intro l _
    apply sum_nonneg
    intro b _
    convert mul_nonneg (hw l b) (sq_nonneg (v l b - M)) using 1
    ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hone] at hv
  unfold M at hv
  linarith only [hv]

/-- Unnormalized distribution of the image of z within a single class. -/
private noncomputable def pushed (a : A → Equiv.Perm V) (w : A → ℝ)
    (z y : Tuple V s) : ℝ :=
  ∑ b, if onTuple s (a b) z = y then w b else 0

omit [Fintype V] in
private lemma row_expansion (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (Q : Layer V m) (z t : Tuple V s) :
    field s a u (Q,z,t) =
      ∑ l, ∑ b, u Q l b * (pushed a (u Q l) z (onTuple s (a b) t) / ∑ c, u Q l c) := by
  rw [field_apply]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  unfold pushed
  rw [← mul_div_assoc, mul_sum, sum_div]
  apply sum_congr rfl
  intro c _
  split
  · rw [mul_comm]
  · simp

private lemma pushed_sq (a : A → Equiv.Perm V) (w : A → ℝ) (z : Tuple V s) :
    (∑ y, pushed a w z y ^ 2) = ∑ b, w b * pushed a w z (onTuple s (a b) z) := by
  calc
    _ = ∑ y, ∑ b, (if onTuple s (a b) z = y then w b else 0) * pushed a w z y := by
      apply sum_congr rfl
      intro y _
      rw [← sum_mul, pow_two]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp [ite_mul]

private lemma class_second_moment (a : A → Equiv.Perm V) (w : A → ℝ) (z : Tuple V s) :
    (∑ b, w b * ∑ t, (pushed a w z (onTuple s (a b) t) / ∑ c, w c)^2) =
      ∑ b, w b * (pushed a w z (onTuple s (a b) z) / ∑ c, w c) := by
  have he (b : A) : (∑ t, (pushed a w z (onTuple s (a b) t) / ∑ c, w c)^2) =
      ∑ y, (pushed a w z y / ∑ c, w c)^2 :=
    Equiv.sum_comp (onTuple s (a b)) (fun y => (pushed a w z y / ∑ c, w c)^2)
  simp only [he, ← sum_mul]
  simp only [div_pow, ← mul_div_assoc, ← sum_div]
  rw [pushed_sq]
  by_cases h : (∑ c, w c) = 0
  · simp [h]
  · rw [pow_two, mul_div_mul_left _ _ h]

/-- The estimate holds for each row separately. -/
theorem row_sq_le_diag (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) (z : Tuple V s) :
    (∑ t, field s a u (Q,z,t)^2) ≤ field s a u (Q,z,z) := by
  simp only [row_expansion]
  calc
    _ ≤ ∑ t, ∑ l, ∑ b, u Q l b *
          (pushed a (u Q l) z (onTuple s (a b) t) / ∑ c, u Q l c)^2 := by
      apply sum_le_sum
      intro t _
      exact weighted_sq (u Q) (fun l b =>
        pushed a (u Q l) z (onTuple s (a b) t) / ∑ c, u Q l c) (hu Q) (h1 Q)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_comm]
      simp only [← mul_sum]
      exact class_second_moment a (u Q l) z

theorem frob_trace (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) :
    (∑ z, ∑ t, field s a u (Q,z,t)^2) ≤ ∑ z, field s a u (Q,z,z) :=
  sum_le_sum fun z _ => row_sq_le_diag s a u hu h1 Q z

theorem trace_le (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) :
    (∑ z, field s a u (Q,z,z)) ≤ ((Fintype.card V).descFactorial s : ℝ) := by
  calc
    _ ≤ ∑ _z : Tuple V s, (1 : ℝ) := by
      apply sum_le_sum
      intro z _
      rw [← row s a u hu h1 Q z]
      exact single_le_sum (f := fun t => field s a u (Q,z,t))
        (fun t _ => nonneg s a u hu Q z t) (mem_univ z)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_embedding_eq,
        Fintype.card_fin]

end ClassField



end

-- BallTrace.lean
section

/-!
# Trace of the field on single points

For distinct elements b and c, the points giving a diagonal entry
are precisely the fixed points of the nonidentity quotient c⁻¹ b.
For equal elements every point contributes.
-/

namespace WordBall
open Finset LowDegree RestrictedQuotient
variable {V : Type*} [Fintype V] [DecidableEq V] {m F : ℕ}
    {S : Finset (Equiv.Perm V)} {W : ℕ}

def single (z : V) : Tuple V 1 :=
  ⟨fun _ => z, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem trace_pair (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F)
    (b c : ↥(ball S W)) (p : ℝ) (hp : 0 ≤ p) :
    (∑ z : V, if onTuple 1 b.val (single z) = onTuple 1 c.val (single z)
      then p else 0) ≤ (F : ℝ) * p + if b = c then (Fintype.card V : ℝ) * p else 0 := by
  have hhit : (univ.filter (fun z : V =>
      onTuple 1 b.val (single z) = onTuple 1 c.val (single z))) =
      agreements b.val c.val := by
    ext z
    rw [mem_filter, and_iff_right (mem_univ _), mem_agreements]
    exact ⟨fun he => congrArg (fun t : Tuple V 1 => t 0) he,
      fun he => Function.Embedding.ext fun _ => he⟩
  rw [← sum_filter, hhit, sum_const, nsmul_eq_mul]
  by_cases he : b = c
  · rw [if_pos he]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hp)
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp))
  · have hne : c.val⁻¹ * b.val ≠ 1 :=
      fun h => he (Subtype.ext (inv_mul_eq_one.mp h).symm)
    rw [if_neg he, add_zero, agreements_eq]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hF _ (quotient_mem hs b.property c.property) hne)) hp

/-- The estimate with the exact coefficient of the identity. -/
theorem trace_le_diag (Q : Layer V m) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F) :
    (∑ z : V, ClassField.field 1 (element S W)
      (BallMixing.weights (images S W m) (uniformWeight _)) (Q,single z,single z)) ≤
        (F : ℝ) + (Fintype.card V : ℝ) * RestrictionCount.diag S W Q := by
  let u := RestrictionCount.weight S W Q
  let p (l : Tuple V m) (b c : ↥(ball S W)) := u l b * u l c / (∑ k, u l k)
  have hu (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u l b := by
    unfold u
    rw [RestrictionCount.weight_eq]
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hp (l : Tuple V m) (b c : ↥(ball S W)) : 0 ≤ p l b c :=
    div_nonneg (mul_nonneg (hu l b) (hu l c)) (sum_nonneg fun k _ => hu l k)
  have ht : (∑ l, ∑ b, ∑ c, p l b c) = 1 := by
    simp only [p, ClassField.class_mass]
    rw [sum_comm]
    simp only [u, RestrictionCount.weight, BallMixing.weights, sum_ite_eq,
      mem_univ, ↓reduceIte, uniformWeight_sum]
  calc
    _ ≤ ∑ l, ∑ b, ∑ c, ((F : ℝ) * p l b c +
        if b = c then (Fintype.card V : ℝ) * p l b c else 0) := by
      simp only [ClassField.field_apply]
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun c _ => trace_pair hs hF b c _ (hp l b c)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, ht, mul_one]
      rfl

theorem trace_le (Q : Layer V m) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : 1 < Fintype.card V)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F) :
    (∑ z : V, ClassField.field 1 (element S W)
      (BallMixing.weights (images S W m) (uniformWeight _)) (Q,single z,single z)) ≤
        (F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W) := by
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [add_sub_assoc, Real.rpow_add hn', Real.rpow_one]
  exact (trace_le_diag Q hs hF).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (RestrictionCount.power_bound S W Q hn) hn'.le))

end WordBall

end
