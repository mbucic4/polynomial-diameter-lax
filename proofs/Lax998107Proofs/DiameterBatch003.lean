import Lax998107Proofs.DiameterBatch002
import Lax998107Proofs.DiameterBatch001
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Lax998107Proofs

-- SupersetCount.lean
section

open Finset LowDegree
namespace SupersetMap

variable {V : Type*} [Fintype V] [DecidableEq V] {m i : ℕ}

/-- Removing the prescribed i-set identifies its m-set extensions with
the (m-i)-subsets of its complement. -/
theorem count_supersets (hi : i ≤ m) (A : Layer V i) :
    (((univ : Finset V).powersetCard m).filter (fun S => A.val ⊆ S)).card =
      (Fintype.card V - i).choose (m-i) := by
  have hc : ((univ : Finset V) \ A.val).card = Fintype.card V - i := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, A.property]
  rw [← hc, ← card_powersetCard]
  refine card_bij' (fun S _ => S \ A.val) (fun R _ => R ∪ A.val) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h, ha⟩ := mem_filter.mp hS
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset ha, (mem_powersetCard.mp h).2, A.property]
  · intro R hR
    obtain ⟨hr, hcard⟩ := mem_powersetCard.mp hR
    have hd : Disjoint R A.val :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hr hx)).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hcard, A.property, Nat.sub_add_cancel hi]
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.mp hS).2
  · intro R hR
    have hr := (mem_powersetCard.mp hR).1
    ext x
    rw [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hr hx)).2⟩⟩

end SupersetMap



end

-- Contraction.lean
section

/-!
## From a mean square matrix estimate to the conditional mixing inequality

The prefix and suffix need not be independent. No hypothesis on the
probability of an individual prefix is needed.
-/

open Finset
namespace PrefixMixing
variable {A G C I J α : Type*} [Fintype A]

lemma exceptional {c p δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (E : A → ℝ)
    (h0 : ∀ x, 0 ≤ E x) (hE : c * ∑ x, E x ≤ p * δ^2) :
    c * (∑ x, if δ^2 < E x then (1 : ℝ) else 0) ≤ p := by
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  rw [mul_assoc, sum_mul]
  apply le_trans _ hE
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro x _
  split
  · rw [one_mul]; exact le_of_lt ‹_›
  · rw [zero_mul]; exact h0 x

variable [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] [Fintype G] [Fintype C]

theorem harmonic_mixing (W : Walk G A (I → α)) (D : Cells W C)
    (X : A → J → α) (w : G → Equiv.Perm α)
    (hprefix : ∀ g x j, X (W.p g x) j = w g (X x j))
    (hs : ∀ g z, W.s g z = postperm I (w g) z)
    (Z : A → (I → α) → (I → α) → ℝ)
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : A, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r^2)
    (hE : c * ∑ x, frobSq (D.matrix (fun g => postperm I (w g)) x - Z x) ≤ p * δ^2)
    (hZ : ∀ x (v : (I → α) → ℝ), harmonic X x v → form (Z x) v ≤ lam * sq v)
    (q : ℕ) {f : A → (I → α) → ℝ} (hf : Walk.GoodTest (harmonic X) f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, sq (f x) ≤ R^2)
    (μ : A → (I → α) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * R := by
  let s := fun g => postperm I (w g)
  let E := fun x => frobSq (D.matrix s x - Z x)
  let bad := fun x => δ^2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ^2 < E x))
  have h0 (x : A) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : A) (hx : ¬ bad x) (v : (I → α) → ℝ) (hv : harmonic X x v) :
      ∑ t, D.wt x t * sq (D.action s x v t) ≤ r^2 * sq v := by
    change D.energy s x v ≤ _
    rw [D.energy_eq_form]
    have hb := form_bound (D.matrix s x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hZ x v hv]
  have hwalk := W.mean_test_bound bad (harmonic X) (harmonic_zero X)
    (harmonic_step W X w hprefix hs) D.wt D.Y (D.action s) D.wt_nonneg D.wt_one
    (D.pairing s hs) r R hr hR hsmall q hf hf1 hf2 μ hμ hprob c hc hc1
  apply hwalk.trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exceptional hc hδ E h0 hE) (Nat.cast_nonneg q))) le_rfl

end PrefixMixing


end

-- Mixture.lean
section

open Finset Conjugation BoundaryDecay HarmonicFill

namespace Mixture

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]

/-- Cauchy--Schwarz turns the squared-norm estimate for each conjugacy
class into a correlation bound. Only the classes of positive mass matter. -/
theorem bound (w : Ω → Equiv.Perm α) (b : Ω → ℝ) (hb : ∀ j, 0 ≤ b j)
    (ht : ∑ j, b j ≤ 1)
    (hfix : ∀ j, b j ≠ 0 → 2 * (fixed (w j)).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ j, b j * (∑ z : κ ↪ α, f z * conjugateMean (w j) f z)) ≤
      (4/5 : ℝ) ^ Fintype.card κ * ∑ z : κ ↪ α, f z ^ 2 := by
  let E := ∑ z : κ ↪ α, f z ^ 2
  let a := (4/5 : ℝ) ^ Fintype.card κ
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have hright := mul_nonneg ha hE
  calc
    _ ≤ ∑ j, b j * (a * E) := by
      apply sum_le_sum
      intro j _
      by_cases hj : b j = 0
      · simp [hj]
      apply mul_le_mul_of_nonneg_left _ (hb j)
      have hs : (∑ z : κ ↪ α, f z * conjugateMean (w j) f z)^2 ≤ (a * E)^2 := by
        calc
          _ ≤ E * ∑ z : κ ↪ α, (conjugateMean (w j) f z)^2 :=
            sum_mul_sq_le_sq_mul_sq univ (fun z : κ ↪ α => f z) (conjugateMean (w j) f)
          _ ≤ E * (a^2 * E) :=
            mul_le_mul_of_nonneg_left (conjugation_sq_le (w j) (hfix j hj) hsize hf hz) hE
          _ = _ := by ring
      exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg hright))
    _ = (∑ j, b j) * (a * E) := (sum_mul _ _ _).symm
    _ ≤ 1 * (a * E) := mul_le_mul_of_nonneg_right ht hright
    _ = _ := one_mul _

end Mixture



end

-- Complement.lean
section

/-!
# Restricting an ambient row to the complement of its prefix

The ambient row is zero on repeated suffixes and whenever the suffix
meets the prefix. Restriction therefore preserves its coordinate sums
and the squared counting norm.
-/
namespace Complement
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}

def outside (x : Fin i ↪ V) : Finset V := (univ.image x)ᶜ

def restrict (x : Fin i ↪ V) (f : (Fin s → V) → ℝ)
    (z : Fin s → ↥(outside x)) : ℝ := f (fun a => (z a).val)

theorem card (x : Fin i ↪ V) : Fintype.card ↥(outside x) = Fintype.card V - i := by
  rw [Fintype.card_coe, outside, card_compl, card_image_of_injective _ x.injective,
    card_univ, Fintype.card_fin]

theorem mem_outside {x : Fin i ↪ V} {a : V} :
    a ∈ outside x ↔ ∀ j, a ≠ x j := by
  simp [outside, eq_comm]

variable {x : Fin i ↪ V} {f : (Fin s → V) → ℝ}

omit [DecidableEq V] in
private theorem valid_of_ne
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f)
    {z : Fin s → V} (hz : f z ≠ 0) : PrefixMixing.valid x z := by
  by_contra h
  exact hz (hf.1 _ h)

/-- A nonzero restricted row still has distinct entries. -/
theorem support
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    ∀ z, restrict x f z ≠ 0 → Function.Injective z := by
  intro z hz a b hab
  have h := valid_of_ne hf (z := fun t => (z t).val) hz
  exact h.1 (congrArg Subtype.val hab)

/-- A coordinate sum loses only zero terms on restriction. -/
theorem harmonic
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    HarmonicFill.Harmonic (restrict x f) := by
  intro j z
  let u : Fin s → V := fun t => (z t).val
  calc
    _ = ∑ a ∈ outside x, f (Function.update u j a) := by
      refine sum_bij' (fun a _ => a.val) (fun a ha => ⟨a,ha⟩)
        (fun a _ => a.property) (fun _ _ => mem_univ _) (fun _ _ => rfl)
        (fun _ _ => rfl) ?_
      intro a _
      unfold restrict
      apply congrArg f
      funext t
      by_cases h : t = j <;> simp [h, u]
    _ = ∑ a, f (Function.update u j a) := by
      apply sum_subset (subset_univ _)
      intro a _ ha
      by_contra hne
      apply ha
      apply mem_outside.mpr
      intro k
      simpa only [Function.update_self] using (valid_of_ne hf hne).2 j k
    _ = 0 := hf.2 u j

/-- The squared norm on injections into the complement equals the
ambient squared norm, including when there are no such injections. -/
theorem sq_eq
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    (∑ z : Fin s ↪ ↥(outside x), restrict x f z ^ 2) = PrefixMixing.sq f := by
  classical
  let lift (z : Fin s ↪ ↥(outside x)) : Fin s → V := fun k => (z k).val
  let S := univ.image lift
  have hS : (∑ z ∈ S, f z ^ 2) = ∑ z : Fin s ↪ ↥(outside x), restrict x f z ^ 2 := by
    unfold S
    rw [sum_image]
    · rfl
    · intro a _ b _ h
      exact Function.Embedding.ext fun k => Subtype.ext (congrFun h k)
  rw [← hS, PrefixMixing.sq]
  apply sum_subset (subset_univ _)
  intro z _ hz
  have h0 : f z = 0 := by
    by_contra hne
    have hv := valid_of_ne hf hne
    let v : Fin s ↪ ↥(outside x) :=
      ⟨fun k => ⟨z k, mem_outside.mpr (hv.2 k)⟩,
        fun _ _ h => hv.1 (congrArg Subtype.val h)⟩
    exact hz (mem_image.mpr ⟨v, mem_univ _, rfl⟩)
  rw [h0, zero_pow (by decide : 2 ≠ 0)]

end
end Complement



end

-- SupersetMap.lean
section

/-! ## Normalized averages between layers as linear maps -/
open Finset LowDegree LayerNorm
namespace SupersetMap
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m i s : ℕ}

def avg (V : Type*) [Fintype V] [DecidableEq V] (m i s : ℕ) (b : ℝ) :
    Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s) where
  toFun f := WithLp.toLp 2 (fun e =>
    (b / (Fintype.card V - i).choose (m-i)) *
      ∑ P : Layer V m, if e.1.val ⊆ P.val then f (P,e.2) else 0)
  map_add' x y := by
    ext e
    simp only [PiLp.add_apply, ← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro P _
    split <;> simp
  map_smul' r x := by
    ext e
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_left_comm r]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro P _
    split <;> simp

theorem commutes {G : Type*} [Fintype G] (w : G → ℝ) (a : G → Equiv.Perm V)
    (b : ℝ) (x : Rows (Entry V m s)) :
    walk w (fun g => onEntry i s (a g)) (avg V m i s b x) =
      avg V m i s b (walk w (fun g => onEntry m s (a g)) x) :=
  supersets_intertwine w a _ (b / (Fintype.card V - i).choose (m-i)) (fun _ _ => rfl) x


theorem avg_apply (hi : i ≤ m) (b : ℝ) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s b x e = b * HighDegree.average univ m (field x e.2) e.1.val := by
  change (b / (Fintype.card V - i).choose (m-i)) *
    (∑ P : Layer V m, if e.1.val ⊆ P.val then x (P,e.2) else 0) = _
  unfold HighDegree.average
  dsimp only
  rw [count_supersets hi e.1, sum_filter, div_mul_eq_mul_div, ← mul_div_assoc]
  congr 2
  symm
  apply sum_bij (fun S hS => (⟨S,(mem_powersetCard.mp hS).2⟩ : Layer V m))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  · exact fun P _ => ⟨P.val,mem_powersetCard.mpr ⟨subset_univ _, P.property⟩,rfl⟩
  · intro S hS
    rw [field, dif_pos (mem_powersetCard.mp hS).2]



theorem unscaled (hi : i ≤ m) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s 1 x e = HighDegree.average univ m (field x e.2) e.1.val := by
  rw [avg_apply hi, one_mul]

theorem avg_smul (hi : i ≤ m) (b : ℝ) (f : Rows (Entry V m s)) :
    avg V m i s b f = b • avg V m i s 1 f := by
  ext e
  rw [avg_apply hi, PiLp.smul_apply, unscaled hi]
  rfl

/-- Equation (8) in counting norms, with the scale conversion inside the average. -/
theorem scaled_bound {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (avg V m i s (scale V m i) f)‖ ≤
        max ξ (beta m i (D-2*s)) * ‖f‖ := by
  let t := min m (D-2*s)
  have ht : t ≤ m := min_le_left _ _
  have hd : t + 2*s ≤ D := by unfold t; omega
  let B := avg V m i s (scale V m i)
  let L := avg V m t s 1
  have h1 := havg hi hm B (avg_apply hi _)
  have h2 := hhigh hi hm ht B L (avg_apply hi _) (unscaled ht)
  rw [← beta_min m i (D-2*s)]
  exact probability_layer_bound hd hn w hw hone hinv B L
    (commutes (centeredWeight w) id _) (commutes (centeredWeight w) id _)
    hξ hmix h1 h2 f

/-- Average over sets, sum over the two matrix indices. -/
def meanSq {j : ℕ} (f : Rows (Entry V j s)) : ℝ := ‖f‖^2 / count V j

/-- Lemma 6. We use the squared Frobenius norm averaged over the sets.
Here avg ... 1 is the ordinary uniform average over actual m-set extensions,
and centeredWeight is the law of the given permutation minus the uniform law. -/
theorem lemma_six {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    meanSq (walk (centeredWeight w) (onEntry i s) (avg V m i s 1 f)) ≤
        (max ξ (beta m i (D-2*s)))^2 * meanSq f := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (scaled_bound hi hm hs hn w hw hone hinv hξ hmix f) 2
  rw [avg_smul hi, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    scale_sq, mul_pow, div_mul_eq_mul_div, mul_div_assoc] at h
  unfold meanSq
  rw [← mul_div_assoc, le_div_iff₀ (count_pos hm), mul_comm _ (count V m)]
  exact h

end
end SupersetMap


end

-- MatrixTransfer.lean
section

/-!
# From the set norm in Lemma 6 to the prefix norm in (M)

Order each prefix set in all possible ways. Extend a discrepancy matrix by
zero on non-injective suffixes. Both operations preserve its mean square.
-/
open Finset LowDegree LayerNorm SupersetMap PrefixMixing

namespace MatrixTransfer
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}

def layerEquiv (V : Type*) [Fintype V] (i : ℕ) :
    PatternDecay.Layer V (Fintype.card (Fin i)) ≃ Layer V i where
  toFun S := ⟨S.val, (PatternDecay.layer_card S).trans (Fintype.card_fin i)⟩
  invFun S := ⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,
    S.property.trans (Fintype.card_fin i).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ord (V : Type*) [Fintype V] [DecidableEq V] (i : ℕ) :
    Tuple V i ≃ Layer V i × Equiv.Perm (Fin i) :=
  PatternDecay.tupleEquiv.trans ((layerEquiv V i).prodCongr (Equiv.refl _))

def index (x : Tuple V i) : Layer V i := (ord V i x).1

theorem index_val (x : Tuple V i) : (index x).val = univ.image x :=
  (PatternDecay.tupleEquiv_entries x).symm

omit [DecidableEq V] in
lemma card_layer : (Fintype.card (Layer V i) : ℝ) = count V i := by
  rw [← Fintype.card_congr (layerEquiv V i)]
  simp [PatternDecay.Layer,count]

lemma mean_index (c : ℝ) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (f : Layer V i → ℝ) :
    c * ∑ x : Tuple V i, f (index x) = (∑ S, f S) / count V i := by
  have hc : (Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr (ord V i),
      Fintype.card_prod, Nat.cast_mul, card_layer] at hc1
    exact Eq.trans (by ring) hc1
  have hn : count V i ≠ 0 := by intro he; rw [he, mul_zero] at hc; exact zero_ne_one hc
  unfold index
  rw [Equiv.sum_comp (ord V i) (fun p => f p.1), Fintype.sum_prod_type_right]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  apply (eq_div_iff hn).mpr
  calc
    _ = ((Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i) * ∑ S, f S := by ring
    _ = _ := by rw [hc,one_mul]

def block (E : Rows (Entry V i s)) (S : Layer V i) (z t : Fin s → V) : ℝ :=
  if hz : Function.Injective z then
    if ht : Function.Injective t then E (S,⟨z,hz⟩,⟨t,ht⟩) else 0
  else 0

lemma inj_sum (f : (Fin s → V) → ℝ) (g : Tuple V s → ℝ)
    (hi : ∀ z : Tuple V s, f z = g z)
    (hz : ∀ z, ¬ Function.Injective z → f z = 0) :
    (∑ z, f z) = ∑ z, g z := by
  let u := fun z : Tuple V s => (z : Fin s → V)
  have he : (∑ z ∈ univ.image u, f z) = ∑ z, g z := by
    rw [sum_image]
    · exact sum_congr rfl fun z _ => hi z
    · exact fun _ _ _ _ h => Function.Embedding.ext (congrFun h)
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hn
  exact hz z (fun h => hn (mem_image.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩))

lemma block_norm (E : Rows (Entry V i s)) :
    (∑ S, frobSq (block E S)) = ‖E‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro S _
  rw [Fintype.sum_prod_type]
  unfold frobSq
  apply inj_sum
  · intro z
    apply inj_sum
    · intro t
      simp [block,z.injective,t.injective,pow_two]
    · intro t ht
      simp [block,ht]
  · intro z hz
    simp [block,hz]

theorem mean_block (E : Rows (Entry V i s)) (c : ℝ)
    (hc1 : (∑ _x : Tuple V i, c) = 1) :
    c * ∑ x : Tuple V i, frobSq (block E (index x)) = meanSq E := by
  rw [mean_index c hc1 (fun S => frobSq (block E S)), block_norm]
  rfl


def relabel (i : ℕ) (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) :=
  walk σ (onEntry i s) (avg V m i s 1 M)

theorem centered_entry (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) (e : Entry V i s) :
    relabel i (centeredWeight σ) M e =
      relabel i σ M e - relabel i (uniformWeight _) M e := by
  simp only [relabel,walk_apply,centeredWeight,sub_mul,sum_sub_distrib]

def prefixRow (x : Tuple V i) : Fin i → V := x

/-- Only the block on injective suffixes enters the harmonic quadratic form. -/
theorem form_congr (x : Tuple V i) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v)
    (M N : (Fin s → V) → (Fin s → V) → ℝ)
    (h : ∀ z t : Tuple V s, M z t = N z t) : form M v = form N v := by
  unfold form
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro t _
  by_cases hz : Function.Injective z
  · by_cases ht : Function.Injective t
    · rw [show M z t = N z t from h ⟨z,hz⟩ ⟨t,ht⟩]
    · simp [hv.1 t (fun h => ht h.1)]
  · simp [hv.1 z (fun h => hz h.1)]

variable {G C : Type*} [Fintype G] [Fintype C]

/-- Apply Lemma 6 directly to the discrepancy in the conditional mixing bound. -/
theorem field_mixing (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x,z,t))
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * meanSq M ≤ p * δ^2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, PrefixMixing.sq (f x) ≤ R^2)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * R := by
  let R₁ := J.matrix (fun g => postperm (Fin s) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  refine harmonic_mixing W J prefixRow w hpref hsuf Z c p δ lam r R hc hc1 hδ hr hR hrate
    ?_ ?_ q hf hf1 hf2 μ hμ hprob
  · change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm hs hn σ hσ hone hinv hξ hmix M).trans hnum
  · intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z,R₁,Pi.sub_apply,hmat,block,z.injective,t.injective,↓reduceDIte,
      E,centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x,z,t)) (relabel i (uniformWeight _) M (index x,z,t))

end
end MatrixTransfer



end

-- ConditionalMixing.lean
section

/-!
# Conditional contraction from the two finite counting identities

The data left to the application are the law on the original D positions,
the cell matrix identity, the quotient expansion of the invariant part,
and scalar bounds. No contraction or exceptional-family estimate is assumed.
-/

open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open BoundaryDecay Conjugation

namespace ConditionalMixing
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}
variable {G C Ω : Type*} [Fintype G] [Fintype C] [Fintype Ω]

/-- A mixture on the complement of each prefix. The identity term is kept
separate. The remaining elements need the fixed point bound only when
their mass is nonzero. -/
structure Quotients (Ω : Type*) [Fintype Ω] (Z : Rows (Entry V i s)) (a : ℝ) where
  diag : Tuple V i → ℝ
  diagonal : ∀ x, diag x ≤ a
  perm : ∀ x : Tuple V i, Ω → Equiv.Perm ↥(Complement.outside x)
  mass : Tuple V i → Ω → ℝ
  nonneg : ∀ x j, 0 ≤ mass x j
  total : ∀ x, ∑ j, mass x j ≤ 1
  few : ∀ x j, mass x j ≠ 0 → 2 * (fixed (perm x j)).card ≤ Fintype.card V - i
  expansion : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
    form (block Z (index x)) v = diag x * PrefixMixing.sq v +
      ∑ j, mass x j * ∑ z : Fin s ↪ ↥(Complement.outside x),
        Complement.restrict x v z * conjugateMean (perm x j) (Complement.restrict x v) z

theorem invariant_bound {a : ℝ} {Z : Rows (Entry V i s)}
    (Q : Quotients Ω Z a) (hsize : 100*s ≤ Fintype.card V - i)
    (x : Tuple V i) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v) :
    form (block Z (index x)) v ≤ (a + (4/5 : ℝ)^s) * PrefixMixing.sq v := by
  have hb := Mixture.bound (Q.perm x) (Q.mass x) (Q.nonneg x) (Q.total x)
    (fun j hj => by rw [Complement.card]; exact Q.few x j hj)
    (by rw [Fintype.card_fin, Complement.card]; exact hsize)
    (Complement.harmonic hv) (Complement.support hv)
  rw [Fintype.card_fin, Complement.sq_eq hv] at hb
  rw [Q.expansion x v hv, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Q.diagonal x)
    (sum_nonneg fun _ _ => sq_nonneg _)) hb

omit [DecidableEq V] in
theorem bounded_sq {f : (Fin s → V) → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    PrefixMixing.sq f ≤ (Fintype.card V : ℝ)^s := by
  calc
    _ ≤ ∑ _z : Fin s → V, (1 : ℝ) := by
      apply sum_le_sum
      intro z _
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
    _ = _ := by simp

omit [DecidableEq V] in
/-- A stochastic matrix field has mean squared Frobenius norm at most n^s. -/
theorem stochastic_sq (M : Rows (Entry V m s))
    (hm : m ≤ Fintype.card V)
    (hpos : ∀ S z t, 0 ≤ M (S,z,t)) (hrow : ∀ S z, ∑ t, M (S,z,t) = 1) :
    meanSq M ≤ (Fintype.card V : ℝ)^s := by
  have hb (S : Layer V m) (z : Tuple V s) : ∑ t, (M (S,z,t))^2 ≤ 1 := by
    rw [← hrow S z]
    apply sum_le_sum
    intro t ht
    rw [pow_two]
    apply mul_le_of_le_one_right (hpos S z t)
    exact (single_le_sum (f := fun a => M (S,z,a)) (fun a _ => hpos S z a) ht).trans_eq
      (hrow S z)
  have hcount : (Fintype.card (Tuple V s) : ℝ) ≤ (Fintype.card V : ℝ)^s := by
    have le := Fintype.card_le_of_injective (fun z : Tuple V s => (z : Fin s → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rw [Fintype.card_fun, Fintype.card_fin] at le
    exact_mod_cast le
  unfold meanSq
  rw [div_le_iff₀ (count_pos hm), ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _S : Layer V m, ∑ _z : Tuple V s, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro z _
      simpa only [Real.inner_apply, pow_two] using hb S z
    _ = (Fintype.card (Tuple V s) : ℝ) * count V m := by
      rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, card_layer, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (count_nonneg _ _)

/-- The mean test estimate (M) with the error from Lemma 6 and the rate from Lemma 8. -/
theorem mean_test (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x,z,t))
    (c p δ a r : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hrate : a + (4/5 : ℝ)^s + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * (Fintype.card V : ℝ)^s ≤ p * δ^2)
    (hpos : ∀ S z t, 0 ≤ M (S,z,t)) (hrow : ∀ S z, ∑ t, M (S,z,t) = 1)
    (Q : Quotients Ω (relabel i (uniformWeight _) M) a)
    (hsize : 100*s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * Real.sqrt ((Fintype.card V : ℝ)^s) := by
  apply field_mixing hi hm hs hn σ hσ hone hinv hξ hmix M W J w hpref hsuf hmat
    c p δ (a + (4/5 : ℝ)^s) r _ hc hc1 hδ hr (Real.sqrt_nonneg _) hrate
    _ (invariant_bound Q hsize) q hf hf1 _ μ hμ hprob
  · exact (mul_le_mul_of_nonneg_left (stochastic_sq M hm hpos hrow) (sq_nonneg _)).trans hnum
  · intro x
    rw [Real.sq_sqrt (by positivity)]
    exact bounded_sq (hf1 x)

end
end ConditionalMixing


end

-- CentralizerGraph.lean
section

/-!
# The graph argument in Lemma 14

A loopless directed graph with at most b edges entering or leaving any
vertex and more than 4 m b edges has a set of m vertices with at least m
and at most m b out-neighbours outside the set. We do not need regularity.
-/

namespace CentralizerGraph
open Finset

variable {V : Type*} [DecidableEq V] {b m : ℕ}

def leaving (E : Finset (V × V)) (v : V) := E.filter fun e => e.1 = v
def entering (E : Finset (V × V)) (v : V) := E.filter fun e => e.2 = v

omit [DecidableEq V] in
private lemma union_bound {W : Type*} [DecidableEq W]
    (A : Finset V) (f : V → Finset W) (h : ∀ x, (f x).card ≤ b) :
    (A.biUnion f).card ≤ A.card * b := by
  calc
    _ ≤ ∑ x ∈ A, (f x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ A, b := sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Choose tails and heads by successively avoiding the occupied vertices. -/
theorem choose_endpoints (E : Finset (V × V))
    (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (hout : ∀ x, (leaving E x).card ≤ b)
    (hin : ∀ x, (entering E x).card ≤ b)
    (large : 4 * m * b < E.card) :
    ∃ A B : Finset V, A.card = m ∧ B.card = m ∧
      (∀ x ∈ A, x ∉ B) ∧ (∀ y ∈ B, ∃ x ∈ A, (x, y) ∈ E) := by
  induction m with
  | zero => exact ⟨∅, ∅, by simp⟩
  | succ m ih =>
    have smaller : 4 * m * b < E.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 4 (Nat.le_succ m))) large
    obtain ⟨A, B, ha, hb, hab, hedge⟩ := ih smaller
    let R := A ∪ B
    let bad := R.biUnion (leaving E) ∪ R.biUnion (entering E)
    have hr : R.card ≤ m + m := by
      simpa only [ha, hb] using card_union_le A B
    have hbad : bad.card < E.card := by
      calc
        _ ≤ (R.biUnion (leaving E)).card + (R.biUnion (entering E)).card :=
          card_union_le _ _
        _ ≤ R.card * b + R.card * b := Nat.add_le_add
          (union_bound R _ hout) (union_bound R _ hin)
        _ = (R.card + R.card) * b := (Nat.add_mul _ _ _).symm
        _ ≤ 4 * (m + 1) * b := Nat.mul_le_mul_right b (by omega)
        _ < E.card := large
    obtain ⟨⟨u,v⟩, huv, hfree⟩ := exists_mem_notMem_of_card_lt_card hbad
    have hu : u ∉ R := fun h => hfree (mem_union.mpr (.inl
      (mem_biUnion.mpr ⟨u, h, mem_filter.mpr ⟨huv, rfl⟩⟩)))
    have hv : v ∉ R := fun h => hfree (mem_union.mpr (.inr
      (mem_biUnion.mpr ⟨v, h, mem_filter.mpr ⟨huv, rfl⟩⟩)))
    have hne : u ≠ v := loopless _ huv
    simp only [R, mem_union, not_or] at hu hv
    refine ⟨insert u A, insert v B, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hu.1, ha]
    · rw [card_insert_of_notMem hv.2, hb]
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [hne, hu.2]
      · exact fun h => (mem_insert.mp h).elim (fun e => hv.1 (e ▸ hz)) (hab _ hz)
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨u, mem_insert_self _ _, huv⟩
      · obtain ⟨x,hx,hxz⟩ := hedge z hz
        exact ⟨x, mem_insert_of_mem hx, hxz⟩

/-- All external out-neighbours, including the chosen heads. -/
def outside (E : Finset (V × V)) (A : Finset V) :=
  ((A.biUnion (leaving E)).image Prod.snd) \ A

theorem outside_size (E : Finset (V × V))
    (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (hout : ∀ x, (leaving E x).card ≤ b)
    (hin : ∀ x, (entering E x).card ≤ b)
    (large : 4 * m * b < E.card) :
    ∃ A : Finset V, A.card = m ∧ m ≤ (outside E A).card ∧ (outside E A).card ≤ m * b := by
  obtain ⟨A,B,ha,hb,hab,hedge⟩ := choose_endpoints E loopless hout hin large
  refine ⟨A, ha, ?_, ?_⟩
  · rw [← hb]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hedge _ hy
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(x,y), ?_, rfl⟩, fun h => hab _ h hy⟩
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hxy, rfl⟩⟩
  · rw [← ha]
    exact (card_le_card sdiff_subset).trans (card_image_le.trans (union_bound A _ hout))

end CentralizerGraph


end

-- RotationBound.lean
section

/-!
# A dimension bound from almost commutation

The input is a family of real square matrices, given by their entries, orthonormal
for the Frobenius inner product. The cross term in the squared commutators is
a scalar product of a four-index array with a rearrangement of itself.
All norms below are expanded as finite sums of squares.
-/

open Finset
namespace RotationBound

variable {d k : ℕ}
abbrev Family (k d : ℕ) := Fin k → Fin d → Fin d → ℝ

def Orthonormal (A : Family k d) : Prop :=
  ∀ i j, (∑ a, ∑ b, A i a b * A j a b) = if i = j then 1 else 0

/-- The (a,c) entry of Aᵢ Aⱼᵀ. -/
def rows (A : Family k d) (i j : Fin k) (a c : Fin d) :=
  ∑ b, A i a b * A j c b

/-- The (a,c) entry of Aⱼᵀ Aᵢ. -/
def cols (A : Family k d) (i j : Fin k) (a c : Fin d) :=
  ∑ e, A j e a * A i e c

def energy (A : Family k d) :=
  ∑ i, ∑ j, ∑ a, ∑ c, (rows A i j a c - cols A i j a c)^2

private lemma pairSwap {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    (f : I → J → X → Y → ℝ) :
    (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y := by
  have shift {U V W : Type} [Fintype U] [Fintype V] [Fintype W] (g : U → V → W → ℝ) :
      (∑ u, ∑ v, ∑ w, g u v w) = ∑ v, ∑ w, ∑ u, g u v w := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [sum_comm]
  calc
    _ = ∑ i, ∑ x, ∑ y, ∑ j, f i j x y := by
      apply sum_congr rfl
      intro i _
      rw [shift]
    _ = _ := by rw [shift]

private lemma exchange {I X : Type} [Fintype I] [Fintype X]
    (f : I → I → X → X → X → X → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ c, ∑ b, ∑ e, f i j a c b e) =
    ∑ a, ∑ c, ∑ b, ∑ e, ∑ i, ∑ j, f i j a c b e := by
  rw [pairSwap]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  rw [pairSwap]

private def P (A : Family k d) (a c b e : Fin d) :=
  ∑ i, A i a b * A i e c


private lemma crossEq (A : Family k d) :
    (∑ i, ∑ j, ∑ a, ∑ c, rows A i j a c * cols A i j a c) =
    ∑ a, ∑ c, ∑ b, ∑ e, P A a c b e * P A c a b e := by
  simp only [rows, cols, P, sum_mul_sum]
  rw [exchange]
  repeat' (apply sum_congr rfl; intro x _)
  ring

private lemma pSq {A : Family k d} (h : Orthonormal A) :
    (∑ a, ∑ c, ∑ b, ∑ e, P A a c b e ^ 2) = (k : ℝ) := by
  have eq : (∑ a, ∑ c, ∑ b, ∑ e, P A a c b e ^ 2) =
      ∑ i, ∑ j, (∑ a, ∑ b, A i a b * A j a b)^2 := by
    simp only [P, sq, sum_mul, mul_sum]
    rw [← exchange]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro c _
    ring
  rw [eq]
  simp [h _ _]

private lemma crossBound {A : Family k d} (h : Orthonormal A) :
    2 * (∑ i, ∑ j, ∑ a, ∑ c, rows A i j a c * cols A i j a c) ≤ 2 * (k : ℝ) := by
  rw [crossEq]
  have hx : (∑ a, ∑ c, ∑ b, ∑ e, P A c a b e ^ 2) = (k : ℝ) := by
    rw [sum_comm, pSq h]
  have hnon : 0 ≤ ∑ a, ∑ c, ∑ b, ∑ e, (P A a c b e - P A c a b e)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hnon
  rw [pSq h, hx] at hnon
  linarith

private def gram (A : Family k d) (b e : Fin d) :=
  ∑ i, ∑ a, A i a b * A i a e

private lemma gramEq (A : Family k d) :
    (∑ i, ∑ j, ∑ a, ∑ c, rows A i j a c ^ 2) =
    ∑ b, ∑ e, gram A b e ^ 2 := by
  simp only [rows, gram, sq, sum_mul_sum]
  rw [exchange, pairSwap]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro e _
  rw [pairSwap]
  repeat' (apply sum_congr rfl; intro x _)
  ring

private lemma rowLower {A : Family k d} (h : Orthonormal A) :
    (k : ℝ)^2 ≤ (d : ℝ) * (∑ i, ∑ j, ∑ a, ∑ c, rows A i j a c ^ 2) := by
  rw [gramEq]
  have ht : (∑ b, gram A b b) = (k : ℝ) := by
    unfold gram
    rw [sum_comm]
    have hd (i : Fin k) : (∑ b, ∑ a, A i a b * A i a b) = 1 := by
      rw [sum_comm]
      simpa using h i i
    simp [hd]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun b => gram A b b)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ht] at cs
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro b _
  exact single_le_sum (f := fun e => gram A b e ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)


private lemma colLower {A : Family k d} (h : Orthonormal A) :
    (k : ℝ)^2 ≤ (d : ℝ) * (∑ i, ∑ j, ∑ a, ∑ c, cols A i j a c ^ 2) := by
  let B : Family k d := fun i a b => A i b a
  have hb : Orthonormal B := by
    intro i j
    rw [sum_comm]
    exact h i j
  have hswap (i j : Fin k) (a c : Fin d) : cols A i j a c = rows B j i a c := rfl
  simp only [hswap]
  rw [sum_comm]
  exact rowLower hb

/-- d times the sum of squared Frobenius norms of the commutators
of Aᵢ with Aⱼᵀ is at least 2k(k-d). -/
theorem commutator_lower {A : Family k d} (h : Orthonormal A) :
    2 * (k : ℝ) * ((k : ℝ) - (d : ℝ)) ≤ (d : ℝ) * energy A := by
  have hx := mul_le_mul_of_nonneg_left (crossBound h) (Nat.cast_nonneg (α := ℝ) d)
  unfold energy
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [hx, rowLower h, colLower h]

/-- In particular d+1 such matrices have total squared commutator norm
at least 2, which rules out the greedy construction in the paper. -/
theorem no_extra_matrix {A : Family (d+1) d} (h : Orthonormal A) (hsmall : energy A < 2) :
    False := by
  have lower := commutator_lower h
  simp only [Nat.cast_add, Nat.cast_one] at lower
  have upper := mul_le_mul_of_nonneg_left hsmall.le (Nat.cast_nonneg (α := ℝ) d)
  linarith only [lower, upper]

end RotationBound


end

-- HarmonicSwap.lean
section

/-!
# Two cancellations for functions on tuples

The mixed difference on the positions in a finite set is a signed sum over all subsets.
The first identity reconstructs a value by summing the differences. The second
cancels the difference when a chosen entry is exchanged with its auxiliary entry.
-/

open Finset
namespace HarmonicSwap

variable {ι α : Type*} [DecidableEq ι]

noncomputable def diff (T : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * F R

lemma diff_insert {i : ι} {T : Finset ι} (hi : i ∉ T) (F : Finset ι → ℝ) :
    diff (insert i T) F = diff T (fun R => F (insert i R)) - diff T F := by
  unfold diff
  rw [sum_powerset_insert hi, card_insert_of_notMem hi, sub_eq_add_neg, add_comm,
      ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro R hR
    have hiR : i ∉ R := notMem_mono (mem_powerset.mp hR) hi
    rw [card_insert_of_notMem hiR, Nat.add_sub_add_right]
  · apply sum_congr rfl
    intro R hR
    have hRT := card_le_card (mem_powerset.mp hR)
    rw [show T.card + 1 - R.card = T.card - R.card + 1 by omega, pow_succ,
        mul_neg_one, neg_mul]

/-- Summing the mixed differences on the subsets of A reconstructs F A. -/
theorem sum_diff (A : Finset ι) (F : Finset ι → ℝ) :
    ∑ T ∈ A.powerset, diff T F = F A := by
  induction A using Finset.induction_on generalizing F with
  | empty => simp [diff]
  | @insert i A hi ih =>
    rw [sum_powerset_insert hi]
    have h : (∑ T ∈ A.powerset, diff (insert i T) F) =
        ∑ T ∈ A.powerset, (diff T (fun R => F (insert i R)) - diff T F) := by
      apply sum_congr rfl
      intro T hT
      exact diff_insert (notMem_mono (mem_powerset.mp hT) hi) F
    rw [h, sum_sub_distrib, ih, ih, add_sub_cancel]

def mix (x y : ι → α) (R : Finset ι) : ι → α :=
  fun i => if i ∈ R then x i else y i

/-- The tuple version of the reconstruction identity. -/
theorem sum_mixed (A : Finset ι) (f : (ι → α) → ℝ) (x y : ι → α) :
    ∑ T ∈ A.powerset, diff T (fun R => f (mix x y R)) = f (mix x y A) :=
  sum_diff A _

/-- The masked identity for any allowed set A. In the application A consists of
the positions whose entries do not occur in the auxiliary tuple. -/
theorem sum_masked [Fintype ι] (A : Finset ι) (f : (ι → α) → ℝ) (x y : ι → α) :
    (∑ T ∈ (univ : Finset ι).powerset,
      if T ⊆ A then diff T (fun R => f (mix x y R)) else 0) =
    f (mix x y A) := by
  have eq : (univ : Finset ι).powerset.filter (fun T => T ⊆ A) = A.powerset := by
    ext T
    simp
  rw [← sum_filter, eq, sum_mixed]

omit [DecidableEq ι] in
private lemma diff_congr {T : Finset ι} {F G : Finset ι → ℝ}
    (h : ∀ R ⊆ T, F R = G R) : diff T F = diff T G := by
  apply sum_congr rfl
  intro R hR
  rw [h R (mem_powerset.mp hR)]

/-- Exchanging the two entries at one active coordinate reverses the sign. -/
theorem diff_swap {T : Finset ι} {i : ι} (hi : i ∈ T)
    (f : (ι → α) → ℝ) (x y : ι → α) :
    diff T (fun R => f (mix (Function.update x i (y i)) (Function.update y i (x i)) R)) =
      -diff T (fun R => f (mix x y R)) := by
  let F := fun R => f (mix x y R)
  let G := fun R => f (mix (Function.update x i (y i)) (Function.update y i (x i)) R)
  have left : diff (T.erase i) (fun R => G (insert i R)) = diff (T.erase i) F := by
    apply diff_congr
    intro R hR
    have h : i ∉ R := notMem_mono hR (notMem_erase i T)
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [mix, h]
    · simp [mix, hj]
  have right : diff (T.erase i) G = diff (T.erase i) (fun R => F (insert i R)) := by
    apply diff_congr
    intro R hR
    have h : i ∉ R := notMem_mono hR (notMem_erase i T)
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [mix, h]
    · simp [mix, hj]
  change diff T G = -diff T F
  rw [← insert_erase hi, diff_insert (notMem_erase i T), diff_insert (notMem_erase i T),
    left, right, neg_sub]

def swapEntry (i : ι) (p : α × (ι → α)) : α × (ι → α) :=
  (p.2 i, Function.update p.2 i p.1)

lemma swapEntry_twice (i : ι) (p : α × (ι → α)) : swapEntry i (swapEntry i p) = p := by
  simp [swapEntry, Function.update_idem]

/-- Fix x off i. A pair consists of a possible new value at i and an auxiliary
tuple y. It is allowed if the new value avoids the fixed entries, y has distinct
entries, and the two lists on T and on all positions respectively are disjoint. -/
def Allowed (T : Finset ι) (i : ι) (x : ι → α) (p : α × (ι → α)) : Prop :=
  Function.Injective p.2 ∧
  (∀ j ∈ T, j ≠ i → p.1 ≠ x j) ∧
  (∀ j ∈ T, ∀ k, Function.update x i p.1 j ≠ p.2 k)

lemma swapEntry_allowed {T : Finset ι} {i : ι} (hi : i ∈ T)
    {x : ι → α} {p : α × (ι → α)} (hp : Allowed T i x p) :
    Allowed T i x (swapEntry i p) := by
  obtain ⟨hY, hx, hd⟩ := hp
  have ha (k : ι) : p.1 ≠ p.2 k := by simpa using hd i hi k
  have hb (j : ι) (hj : j ∈ T) (hji : j ≠ i) (k : ι) : x j ≠ p.2 k := by
    simpa [hji] using hd j hj k
  unfold Allowed swapEntry
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j k he
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · exact hki.symm
      · exact False.elim (ha k (by simpa [hki] using he))
    · by_cases hki : k = i
      · subst k
        exact False.elim (ha j (by simpa [hji] using he.symm))
      · exact hY (by simpa [hji, hki] using he)
  · intro j hj hji
    exact (hb j hj hji i).symm
  · intro j hj k
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k; simpa using (ha i).symm
      · simpa [hki] using (show p.2 i ≠ p.2 k from fun he => hki (hY he.symm))
    · by_cases hki : k = i
      · subst k; simpa [hji] using (hx j hj hji).symm
      · simpa [hji, hki] using hb j hj hji k

variable [Fintype ι] [Fintype α]

noncomputable def pairs (T : Finset ι) (i : ι) (x : ι → α) :
    Finset (α × (ι → α)) := by
  classical
  exact univ.filter (Allowed T i x)

/-- The numerator of the harmonicity assertion for the masked mixed difference.
The sum runs jointly over the free coordinate and all allowed auxiliary tuples. -/
theorem sum_swap_zero {T : Finset ι} {i : ι} (hi : i ∈ T)
    (f : (ι → α) → ℝ) (x : ι → α) :
    ∑ p ∈ pairs T i x, diff T (fun R => f (mix (Function.update x i p.1) p.2 R)) = 0 := by
  classical
  have mem (p : α × (ι → α)) : p ∈ pairs T i x ↔ Allowed T i x p := by
    simp [pairs]
  refine sum_involution (fun p _ => swapEntry i p) ?_ ?_ ?_ ?_
  · intro p _
    have h := diff_swap hi f (Function.update x i p.1) p.2
    simp only [Function.update_self, Function.update_idem] at h
    simp only [swapEntry, h, add_neg_cancel]
  · intro p hp _ he
    have h := (mem p |>.mp hp).2.2 i hi i
    rw [Function.update_self] at h
    exact h (congrArg Prod.fst he).symm
  · intro p hp
    exact (mem _).mpr (swapEntry_allowed hi ((mem _).mp hp))
  · intro p _
    exact swapEntry_twice i p

end HarmonicSwap


end

-- ClassField.lean
section

/-!
# Matrix fields from restriction classes

The class weights are joint masses of a class label and a permutation
index. Empty classes contribute zero. For a nonempty class we sum over
two samples from its conditional law, weighted by the mass of the class.
-/

namespace ClassField
open LowDegree Finset
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {m s : ℕ}

noncomputable def field (s : ℕ) (a : A → Equiv.Perm V)
    (u : Layer V m → L → A → ℝ) : Rows (Entry V m s) :=
  WithLp.toLp 2 (fun e => ∑ l, ∑ b, ∑ c,
    if onTuple s (a b) e.2.1 = onTuple s (a c) e.2.2 then
      u e.1 l b * u e.1 l c / (∑ k, u e.1 l k) else 0)

omit [Fintype V] in
theorem field_apply (s : ℕ) (a : A → Equiv.Perm V)
    (u : Layer V m → L → A → ℝ) (Q : Layer V m) (z t : Tuple V s) :
    field s a u (Q,z,t) = ∑ l, ∑ b, ∑ c,
      if onTuple s (a b) z = onTuple s (a c) t then
        u Q l b * u Q l c / (∑ k, u Q l k) else 0 := rfl

omit [Fintype V] in
theorem nonneg (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (Q : Layer V m) (z t : Tuple V s) :
    0 ≤ field s a u (Q,z,t) := by
  rw [field_apply]
  refine sum_nonneg fun l _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
  split
  · exact div_nonneg (mul_nonneg (hu _ _ _) (hu _ _ _))
      (sum_nonneg fun _ _ => hu _ _ _)
  · exact le_rfl

/-- The probability weight of a class is recovered even when it is zero. -/
theorem class_mass (v : A → ℝ) :
    (∑ b, ∑ c, v b * v c / (∑ k, v k)) = ∑ k, v k := by
  simp only [← sum_div, ← mul_sum, ← sum_mul]
  by_cases h : (∑ k, v k) = 0
  · simp [h]
  · exact mul_div_cancel_right₀ _ h

theorem row (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) (z : Tuple V s) :
    ∑ t, field s a u (Q,z,t) = 1 := by
  have _ := hu
  simp only [field_apply]
  rw [sum_comm, ← h1 Q]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  refine Eq.trans ?_ (class_mass (u Q l))
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [Equiv.sum_comp (onTuple s (a c))
    (fun y => if onTuple s (a b) z = y then
      u Q l b * u Q l c / (∑ k, u Q l k) else 0)]
  simp

omit [Fintype V] in
theorem symmetric (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (Q : Layer V m) (z t : Tuple V s) :
    field s a u (Q,z,t) = field s a u (Q,t,z) := by
  simp only [field_apply]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  by_cases h : onTuple s (a b) z = onTuple s (a c) t
  · rw [if_pos h, if_pos h.symm, mul_comm (u Q l b)]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem column (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) (z : Tuple V s) :
    ∑ t, field s a u (Q,t,z) = 1 := by
  rw [← row s a u hu h1 Q z]
  exact sum_congr rfl fun t _ => symmetric s a u Q t z

/-- Total mass of the terms b = c in the pair expansion, for uniform
weights split by a deterministic class label. This need not bound a
diagonal *matrix entry*, since unequal permutations can agree on z. -/
theorem diagonal_mass (v : L → A → ℝ)
    (hv : ∀ l b, v l b = 0 ∨ v l b = 1 / (Fintype.card A : ℝ)) :
    (∑ l, ∑ b, v l b * v l b / (∑ k, v l k)) =
      ((univ.filter (fun l => (∑ k, v l k) ≠ 0)).card : ℝ) / Fintype.card A := by
  classical
  let c := (1 : ℝ) / (Fintype.card A : ℝ)
  let M (l : L) := ∑ k, v l k
  have hmul (l : L) (b : A) : v l b * v l b = c * v l b := by
    rcases hv l b with h | h
    · simp only [h, mul_zero]
    · rw [h]
  have hdiag (l : L) :
      (∑ b, v l b * v l b / (∑ k, v l k)) = if M l ≠ 0 then c else 0 := by
    simp only [hmul, ← sum_div, ← mul_sum]
    change c * M l / M l = _
    by_cases h : M l = 0
    · simp [h]
    · rw [if_pos h, mul_div_cancel_right₀ _ h]
  simp only [hdiag, ← sum_filter, sum_const, nsmul_eq_mul, c, M, ← mul_div_assoc, mul_one]

theorem diagonal_mass_le (v : L → A → ℝ)
    (hv : ∀ l b, v l b = 0 ∨ v l b = 1 / (Fintype.card A : ℝ)) :
    (∑ l, ∑ b, v l b * v l b / (∑ k, v l k)) ≤
      (Fintype.card L : ℝ) / Fintype.card A := by
  rw [diagonal_mass v hv]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

end ClassField



end

-- ClassWalk.lean
section

/-!
# The walk and its restriction classes

Draw h and b independently. For a prefix x, split the mass of (h,b)
uniformly over the m-sets containing the entries of hx, and then according
to the prescribed masses of the restriction classes on that set.
-/

namespace ClassWalk
open LowDegree Finset PrefixMixing

variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L]
  {i m s : ℕ}

def move (a : A → Equiv.Perm V) (g : Equiv.Perm V × A) : Equiv.Perm V :=
  g.1.trans (a g.2)

noncomputable def coeff (i m : ℕ) (σ : Equiv.Perm V → ℝ) (x : Tuple V i)
    (h : Equiv.Perm V) (Q : Layer V m) :=
  if (onLayer i h (MatrixTransfer.index x)).val ⊆ Q.val then
    σ h / (Fintype.card V - i).choose (m-i)
  else 0

noncomputable def mass (i : ℕ) (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) (g : Equiv.Perm V × A) : ℝ :=
  if t.1 = g.1 then coeff i m σ x t.1 t.2.1 * u t.2.1 t.2.2 g.2 else 0

noncomputable def walk (i s : ℕ) (a : A → Equiv.Perm V)
    (σ : Equiv.Perm V → ℝ) (μ : A → ℝ)
    (hσ : ∀ h, 0 ≤ σ h) (hσ1 : ∑ h, σ h = 1)
    (hμ : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1) :
    Walk (Equiv.Perm V × A) (Tuple V i) (Fin s → V) where
  w g := σ g.1 * μ g.2
  nonneg g := mul_nonneg (hσ _) (hμ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hμ1, mul_one, hσ1]
  p g := onTuple i (move a g)
  s g := postperm (Fin s) (move a g)

theorem coeff_nonneg (σ : Equiv.Perm V → ℝ) (hσ : ∀ h, 0 ≤ σ h)
    (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) : 0 ≤ coeff i m σ x h Q := by
  unfold coeff
  split
  · exact div_nonneg (hσ h) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Summing over the auxiliary sets recovers the weight of h. -/
theorem coeff_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ)
    (x : Tuple V i) (h : Equiv.Perm V) : (∑ Q, coeff i m σ x h Q) = σ h := by
  let P := onLayer i h (MatrixTransfer.index x)
  have hc : ((univ : Finset (Layer V m)).filter (fun Q => P.val ⊆ Q.val)).card =
      (Fintype.card V - i).choose (m-i) := by
    rw [← SupersetMap.count_supersets hi P]
    refine card_bij' (fun Q _ => Q.val)
      (fun S hs => ⟨S,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩) ?_ ?_ ?_ ?_
    · intro Q hQ
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, Q.property⟩,
        (mem_filter.mp hQ).2⟩
    · intro S hs
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hp : 0 < (((Fintype.card V - i).choose (m-i)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold coeff
  rw [← sum_filter, sum_const, nsmul_eq_mul, hc, mul_div_cancel₀ _ hp.ne']

omit [Fintype A] in
theorem mass_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Equiv.Perm V → ℝ) (μ : A → ℝ) (u : Layer V m → L → A → ℝ)
    (hu1 : ∀ Q b, ∑ l, u Q l b = μ b)
    (x : Tuple V i) (g : Equiv.Perm V × A) :
    (∑ t, mass i σ u x t g) = σ g.1 * μ g.2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [mass, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hu1, ← sum_mul, coeff_sum hi hm]

omit [Fintype A] [Fintype L] in
private lemma mass_info (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) (g : Equiv.Perm V × A)
    (hg : mass i σ u x t g ≠ 0) :
    t.1 = g.1 ∧ (onLayer i t.1 (MatrixTransfer.index x)).val ⊆ t.2.1.val ∧
      u t.2.1 t.2.2 g.2 ≠ 0 := by
  unfold mass coeff at hg
  split at hg
  · rename_i he
    split at hg
    · rename_i hsub
      exact ⟨he,hsub,fun hz => hg (by rw [hz,mul_zero])⟩
    · simp at hg
  · exact (hg rfl).elim

omit [Fintype A] [Fintype L] in
/-- A class of positive mass determines the image of the prefix.
For an empty class we may use the original prefix. -/
theorem output_exists (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ)
    (u : Layer V m → L → A → ℝ)
    (ha : ∀ Q l b c, u Q l b ≠ 0 → u Q l c ≠ 0 → ∀ v ∈ Q.val, a b v = a c v)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) :
    ∃ y : Tuple V i, ∀ g, mass i σ u x t g ≠ 0 → onTuple i (move a g) x = y := by
  by_cases h : ∃ g, mass i σ u x t g ≠ 0
  · obtain ⟨g₀,h₀⟩ := h
    refine ⟨onTuple i (move a g₀) x, fun g hg => ?_⟩
    obtain ⟨he,hsub,hu⟩ := mass_info σ u x t g hg
    obtain ⟨he₀,_,hu₀⟩ := mass_info σ u x t g₀ h₀
    apply Function.Embedding.ext
    intro j
    change a g.2 (g.1 (x j)) = a g₀.2 (g₀.1 (x j))
    rw [← he, ← he₀]
    apply ha _ _ _ _ hu hu₀
    apply hsub
    change t.1 (x j) ∈ (MatrixTransfer.index x).val.map t.1.toEmbedding
    rw [MatrixTransfer.index_val]
    exact mem_map.mpr ⟨x j,mem_image_of_mem _ (mem_univ j),rfl⟩
  · exact ⟨x,fun g hg => (h ⟨g,hg⟩).elim⟩

noncomputable def cells (i m s : ℕ) (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ) (μ : A → ℝ)
    (hσ : ∀ h, 0 ≤ σ h) (hσ1 : ∑ h, σ h = 1)
    (hμ : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1)
    (u : Layer V m → L → A → ℝ) (hu : ∀ Q l b, 0 ≤ u Q l b)
    (hu1 : ∀ Q b, ∑ l, u Q l b = μ b)
    (ha : ∀ Q l b c, u Q l b ≠ 0 → u Q l c ≠ 0 → ∀ v ∈ Q.val, a b v = a c v) :
    Cells (walk i s a σ μ hσ hσ1 hμ hμ1) (Equiv.Perm V × Layer V m × L) where
  mass := mass i σ u
  nonneg x t g := by
    unfold mass
    split
    · exact mul_nonneg (coeff_nonneg σ hσ x _ _) (hu _ _ _)
    · exact le_rfl
  split_mass := mass_sum hi hm σ μ u hu1
  Y x t := Classical.choose (output_exists a σ u ha x t)
  agree x t := Classical.choose_spec (output_exists a σ u ha x t)

end ClassWalk



end

-- ClassMatrix.lean
section

/-!
## The restriction class matrix

Summing a pair of moves in the same cell removes both copies of h.
The resulting matrix is exactly the relabelled superset average in Lemma 6.
-/

open Finset LowDegree PrefixMixing MatrixTransfer ClassWalk
namespace ClassMatrix
noncomputable section

variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {i m s : ℕ}

lemma scaled (p x y r : ℝ) : (p*x)*(p*y)/(p*r) = p * (x*y/r) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [show (p*x)*(p*y) = p*(p*(x*y)) by ring, mul_div_mul_left _ _ hp, mul_div_assoc]

variable (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    {W : Walk (Equiv.Perm V × A) (Tuple V i) (Fin s → V)}
    (J : Cells W (Equiv.Perm V × Layer V m × L))
    (hj : J.mass = mass i σ u)

include hj in
lemma weight (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L) :
    J.wt x (h,Q,l) = coeff i m σ x h Q * ∑ b, u Q l b := by
  unfold Cells.wt
  rw [Fintype.sum_prod_type,hj,sum_eq_single h]
  · simp [mass,mul_sum]
  · intro k _ hk
    simp [mass,Ne.symm hk]
  · simp

omit [Fintype V] [DecidableEq V] [Fintype A] in
lemma same_image (h : Equiv.Perm V) (b c : A) (z t : Tuple V s) :
    postperm (Fin s) (move a (h,b)) z = postperm (Fin s) (move a (h,c)) t ↔
    onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t) :=
  ⟨fun he => Function.Embedding.ext (congrFun he),
   fun he => congrArg (fun u : Tuple V s => (u : Fin s → V)) he⟩

lemma delta_sum {X Y : Type*} [Fintype X] [Fintype Y] (x : X)
    (f : X × Y → ℝ) (hz : ∀ p : X × Y, x ≠ p.1 → f p = 0) :
    ∑ p, f p = ∑ y, f (x,y) := by
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · exact fun _ _ h => sum_eq_zero fun _ _ => hz _ (Ne.symm h)
  · simp

include hj in
lemma class_pair (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L)
    (z t : Tuple V s) :
    (∑ g, ∑ g', if postperm (Fin s) (move a g) z = postperm (Fin s) (move a g') t then
      J.mass x (h,Q,l) g * J.mass x (h,Q,l) g' / J.wt x (h,Q,l) else 0) =
    coeff i m σ x h Q * ∑ b, ∑ c,
      if onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t) then
        u Q l b * u Q l c / (∑ k, u Q l k) else 0 := by
  rw [delta_sum h, mul_sum]
  case hz => intro p hp; simp [hj,mass,hp]
  apply sum_congr rfl
  intro b _
  rw [delta_sum h, mul_sum]
  case hz => intro p hp; simp [hj,mass,hp]
  apply sum_congr rfl
  intro c _
  rw [weight σ u J hj, hj]
  by_cases he : onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t)
  · rw [if_pos ((same_image a h b c z t).mpr he), if_pos he]
    simp only [mass, ↓reduceIte, scaled]
  · rw [if_neg (mt (same_image a h b c z t).mp he), if_neg he, mul_zero]


include hj in
theorem matrix_eq (x : Tuple V i) (z t : Tuple V s) :
    J.matrix (fun g => postperm (Fin s) (move a g)) x z t =
      relabel i σ (ClassField.field s a u) (index x,z,t) := by
  unfold Cells.matrix relabel
  rw [Fintype.sum_prod_type,walk_apply]
  apply sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  change _ = σ h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
      ClassField.field s a u (Q,onTuple s h z,onTuple s h t) else 0)
  rw [← mul_assoc, mul_one_div, mul_sum]
  apply sum_congr rfl
  intro Q _
  simp only [class_pair a σ u J hj, ← mul_sum]
  unfold coeff
  split
  · rfl
  · rw [zero_mul,mul_zero]

end
end ClassMatrix



end

-- BallMixing.lean
section

/-!
# The restriction-class walk

The class label of b on Q can be taken to be the restriction of a b to Q.
The structural input is the invariant quotient formula on the complement
of each prefix, with its fixed-point and diagonal bounds.
-/
open Finset LowDegree LayerNorm PrefixMixing MatrixTransfer ConditionalMixing
namespace BallMixing
noncomputable section
variable {V A L Ω : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L]
    [Fintype Ω] {i m s D : ℕ}

def weights (label : Layer V m → A → L) [DecidableEq L] (ν : A → ℝ)
    (Q : Layer V m) (l : L) (b : A) : ℝ := if label Q b = l then ν b else 0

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
    (Q : Quotients Ω (relabel i (uniformWeight _)
         (ClassField.field s a (weights label ν))) α)
    (hsize : 100*s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |((ClassWalk.walk i s a σ ν hσ hone hν ht).step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * Real.sqrt ((Fintype.card V : ℝ)^s) := by
  let u := weights label ν
  have hu (P : Layer V m) (l : L) (b : A) : 0 ≤ u P l b := by
    unfold u weights
    split
    · exact hν _
    · exact le_rfl
  have hu1 (P : Layer V m) (b : A) : ∑ l, u P l b = ν b := by simp [u,weights]
  have hu2 (P : Layer V m) : ∑ l, ∑ b, u P l b = 1 := by
    rw [sum_comm]
    simp only [hu1,ht]
  have hag (P : Layer V m) (l : L) (b d : A) (hb : u P l b ≠ 0) (hd : u P l d ≠ 0) :
      ∀ v ∈ P.val, a b v = a d v := by
    have he (j : A) (hj : u P l j ≠ 0) : label P j = l := by
      by_contra hne
      simp [u,weights,hne] at hj
    exact ha P b d ((he b hb).trans (he d hd).symm)
  let J := ClassWalk.cells i m s hi hm a σ ν hσ hone hν ht u hu hu1 hag
  exact ConditionalMixing.mean_test hi hm hs hn σ hσ hone hinv hξ hmix (ClassField.field s a u)
    _ J (ClassWalk.move a) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq a σ u J rfl) c p δ α r hc hc1 hδ hr hrate hnum
    (ClassField.nonneg s a u hu) (ClassField.row s a u hu hu2) Q hsize q hf hf1 μ hμ hprob

end
end BallMixing


end

-- InvariantMixture.lean
section

/-! ## Replacing an invariant matrix by the average of its conjugates -/

open Finset Conjugation LowDegree
namespace InvariantMixture
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] {s : ℕ}

/-- A plain mixture of permutation matrices. The identity weight is d. -/
def kernel (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (z t : Tuple V s) : ℝ :=
  (if z = t then d else 0) + ∑ j, if onTuple s (w j) z = t then b j else 0

theorem row (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (v : (Fin s → V) → ℝ) (z : Tuple V s) (h : Equiv.Perm V) :
    (∑ t : Tuple V s, kernel d b w (onTuple s h z) (onTuple s h t) * (v z * v t)) =
      d * v z ^ 2 + ∑ j, b j * (v z * v (conjugate (w j) h z)) := by
  have he (j : Ω) (t : Tuple V s) :
      onTuple s (w j) (onTuple s h z) = onTuple s h t ↔
        (onTuple s h).symm (onTuple s (w j) (onTuple s h z)) = t :=
    ((onTuple s h).symm_apply_eq).symm
  simp only [kernel, Equiv.apply_eq_iff_eq, he, add_mul, sum_add_distrib, sum_mul,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_comm, pow_two]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  rfl

/-- Invariance of the entries suffices. No uniformity of the original
coefficients on conjugacy classes is required. -/
theorem average (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (v : (Fin s → V) → ℝ)
    (hi : ∀ h : Equiv.Perm V, ∀ z t : Tuple V s,
      kernel d b w (onTuple s h z) (onTuple s h t) = kernel d b w z t) :
    (∑ z : Tuple V s, ∑ t, kernel d b w z t * (v z * v t)) =
      d * (∑ z : Tuple V s, v z ^ 2) +
        ∑ j, b j * (∑ z : Tuple V s, v z * conjugateMean (w j) v z) := by
  have he (z : Tuple V s) :
      (∑ t, kernel d b w z t * (v z * v t)) =
        d * v z ^ 2 + ∑ j, b j * (v z * conjugateMean (w j) v z) := by
    let T := ∑ t, kernel d b w z t * (v z * v t)
    have hT (h : Equiv.Perm V) : T - d * v z ^ 2 =
        ∑ j, b j * (v z * v (conjugate (w j) h z)) := by
      have hr := row d b w v z h
      simp only [hi] at hr
      exact sub_eq_iff_eq_add'.mpr hr
    have hsum := sum_congr (s₁ := univ) rfl (fun h _ => hT h)
    rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hsum
    have hpos : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    apply sub_eq_iff_eq_add'.mp
    apply mul_left_cancel₀ hpos
    rw [show (∑ t, kernel d b w z t * (v z * v t)) = T from rfl, hsum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← mul_sum, conjugateMean, ← mul_div_assoc, ← mul_div_assoc,
      mul_div_cancel₀ _ hpos]
  simp only [he, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]

end
end InvariantMixture


end
