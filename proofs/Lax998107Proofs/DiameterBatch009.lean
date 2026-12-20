import Lax998107Proofs.DiameterBatch008
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace Lax998107Proofs

-- PathConditions.lean
section

/-!
# Conditions prescribing the path of a point

Each letter prescribes one tuple of distinct inputs and distinct outputs.
The realized assignment is unique, since the image of the root determines
the image of every vertex of the tree.
-/
open Finset
namespace Thirteen
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {x : X} {T : Tree}

lemma member {i : Letter} (e : ↥(fiber T i)) : (i,e.val.2) ∈ T := by
  obtain ⟨he,hi⟩ := mem_filter.mp e.property
  have heq : (i,e.val.2) = e.val := Prod.ext hi.symm rfl
  rw [heq]
  exact he

lemma parent (ht : Closed T) {i : Letter} (e : ↥(fiber T i)) : valid T e.val.2 :=
  ht e.val (mem_filter.mp e.property).1

lemma same_edge {i : Letter} {e f : ↥(fiber T i)} (h : e.val.2 = f.val.2) : e = f :=
  Subtype.ext (Prod.ext ((mem_filter.mp e.property).2.trans
    (mem_filter.mp f.property).2.symm) h)

def sources (ht : Closed T) (a : Assignment T x) (i : Letter) : ↥(fiber T i) ↪ X where
  toFun e := atPath a e.val.2
  inj' e f he := same_edge (path_injective a (parent ht e) (parent ht f) he)

def targets (a : Assignment T x) (i : Letter) : ↥(fiber T i) ↪ X where
  toFun e := atPath a (i::e.val.2)
  inj' e f he := same_edge (List.cons.inj (path_injective a
    (show valid T (i::e.val.2) from member e)
    (show valid T (i::f.val.2) from member f) he)).2

def fits (a : Assignment T x) (i : Letter) (s : Equiv.Perm X) : Prop :=
  ∀ e : ↥(fiber T i), s (atPath a e.val.2) = atPath a (i::e.val.2)

end
end Thirteen


end

-- ThreeDraws.lean
section

/-!
# Three independent draws from a permutation law

A prescription with an arbitrary finite index set is reindexed to an
ordered tuple. Its probability is controlled by a marginal of the given
law. Taking a product handles all three letters, including unused letters.
-/
open Finset LowDegree Law Law.Prob
open scoped Classical
namespace Thirteen
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

def Relative (p : Prob X) (k : ℕ) : Prop :=
  ∀ u v : Tuple X k, |(Fintype.card (Tuple X k):ℝ) * p.imageMass u v - 1| ≤
    (Fintype.card X:ℝ)^(-5:ℝ)

def draw (p : Prob X) (g : Letter → Equiv.Perm X) : ℝ := ∏ i, p.w (g i)

end
end Thirteen


end

-- WordCollision.lean
section

/-!
# Collision probability of two distinct words

A labelling by distinct points other than the root has a uniform lower
bound on its probability. At most one such labelling is realized by any
triple of permutations. When there is a collision, none can be realized.
-/
open Finset Law
open scoped Classical
namespace Thirteen
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {x : X} {T : Tree} {k r : ℕ}

def contribution (p : Prob X) (a : Assignment T x) (g : Letter → Equiv.Perm X) : ℝ :=
  if ∀ i, fits a i (g i) then draw p g else 0

end
end Thirteen


end

-- LemmaThirteen.lean
section

/-!
# From the mixing law on a complement to four short generators

Theorem Thirteen.lemma_thirteen is the statement on a finite set.
Here we apply it to the output of Lemma 11. The four permutations
come from the original word ball and fix the same tuple, retaining
its lower bound on the number of images.
-/
open LowDegree _root_.Lax998107Proofs.Complement Law Twelve Thirteen
namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j r U k : ℕ}

def FourOnComplement (S : Finset (Equiv.Perm V)) (U j : ℕ) : Prop :=
  ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card ∧
    ∃ L : List (Equiv.Perm V), L.length = 4 ∧
      (∀ g ∈ L, g ∈ ball S (2*U) ∧ ∀ i, g (x i) = x i) ∧ Connected x L ∧
      ∀ a b : ↥(outside x), ∃ g : Equiv.Perm V,
        g ∈ Subgroup.closure {s | s ∈ L} ∧ g a.val = b.val

end WordBall


end

-- CentralDefs.lean
section

/-! # Short elements of the centralizer fixing a set pointwise -/
namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W : ℕ} {g h : Equiv.Perm V} {X Y : Finset V}

def central (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : Finset (Equiv.Perm V) :=
  (ball S (2*W)).filter fun g => g*h = h*g ∧ ∀ z ∈ X, g z = z

theorem mem_central : g ∈ central S W h X ↔
    g ∈ ball S (2*W) ∧ g*h = h*g ∧ ∀ z ∈ X, g z = z := mem_filter

def restrictions (C : Finset (Equiv.Perm V)) (U : Finset V) : Finset (↥U → V) :=
  C.image (fun g z => g z.val)

lemma central_anti (hx : X ⊆ Y) : central S W h Y ⊆ central S W h X := by
  intro g hg
  obtain ⟨hb,hc,hf⟩ := mem_central.mp hg
  exact mem_central.mpr ⟨hb,hc,fun z hz => hf z (hx hz)⟩

theorem central_fixed (hg : g ∈ central S W h X) (x : V) (hx : x ∈ fixed h) :
    g x ∈ fixed h := by
  have hc := (mem_central.mp hg).2.1
  have he : g (h x) = h (g x) := congrArg (fun a : Equiv.Perm V => a x) hc
  exact mem_filter.mpr ⟨mem_univ _,he.symm.trans (congrArg g (mem_filter.mp hx).2)⟩

end
end Fourteen


end

-- CentralCount.lean
section

/-!
# Counting restrictions of a short centralizer

Both counts use the same pointwise stabilizer of a single k-tuple.
Keeping its cardinality as an integer avoids any division by the
number of ordered tuples or by a fiber size.
-/

namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k ℓ : ℕ}

private def fixers (S : Finset (Equiv.Perm V)) (W : ℕ) (p : Tuple V k) :=
  (ball S (3*W)).filter (fun g => ∀ i, g (p i) = p i)

/-- Translate the stabilizer on the left by a representative for each
possible ordered image. The image determines the translate. -/
private theorem fixer_count
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i) (p : Tuple V k) :
    (fixers S W p).card * (Fintype.card V).descFactorial k ≤ (ball S (4*W)).card := by
  choose v hv he using ht p
  let A := fixers S W p
  let f : ↥A × Tuple V k → ↥(ball S (4*W)) :=
    fun b => ⟨v b.2 * b.1.val, ball_mono (by omega : W + 3*W ≤ 4*W)
      (WordBall.mul_mem (hv _) (mem_filter.mp b.1.property).1)⟩
  have hval (b : ↥A × Tuple V k) (i : Fin k) : (f b).val (p i) = b.2 i := by
    change v b.2 (b.1.val (p i)) = _
    rw [(mem_filter.mp b.1.property).2 i, he]
  have hinj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hxy : x = y := Function.Embedding.ext fun i =>
      (hval (a,x) i).symm.trans ((congrArg (fun z => z.val (p i)) h).trans (hval (b,y) i))
    subst y
    have hmul : v x * a.val = v x * b.val := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (mul_left_cancel hmul)) rfl
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,WordBall.label_card] at hc
  exact hc

omit [Fintype V] [DecidableEq V] in
/-- Equal conjugates give a quotient in the centralizer. -/
private lemma commute {a b h : Equiv.Perm V}
    (he : a⁻¹ * (h*a) = b⁻¹ * (h*b)) : (a*b⁻¹)*h = h*(a*b⁻¹) := by
  suffices ((a*b⁻¹)*h)*b = (h*(a*b⁻¹))*b from mul_right_cancel this
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [← he, mul_inv_cancel_left]

/-- Record the conjugate, and the quotient by a fixed representative
of that conjugate. Together these two entries recover v. -/
private theorem lower_count {A : Type*} [Fintype A]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S W)
    (X : Finset V) (p : Tuple V k) (v : A → Equiv.Perm V)
    (hv : ∀ a, v a ∈ ball S W) (hinj : Function.Injective v)
    (hX : ∀ a, ∀ z ∈ X, v a z = z)
    (hf : ∀ a i, h (v a (p i)) = v a (p i)) :
    Fintype.card A ≤ (central S W h X).card * (fixers S W p).card := by
  let w (a : A) := (v a)⁻¹ * (h * v a)
  have hw (a : A) : w a ∈ fixers S W p := by
    refine mem_filter.mpr ⟨ball_mono (by omega : W+(W+W) ≤ 3*W)
      (WordBall.mul_mem (inv_mem hs (hv a)) (WordBall.mul_mem hh (hv a))),?_⟩
    intro i
    change (v a).symm (h (v a (p i))) = _
    rw [hf,Equiv.symm_apply_apply]
  let Q := univ.image w
  have hex (q : ↥Q) : ∃ a, w a = q.val := by
    obtain ⟨a,_,ha⟩ := mem_image.mp q.property
    exact ⟨a,ha⟩
  choose rep hrep using hex
  let pick (a : A) : ↥Q := ⟨w a,mem_image_of_mem w (mem_univ a)⟩
  let u (a : A) := v (rep (pick a))
  have hcentral (a : A) : v a * (u a)⁻¹ ∈ central S W h X := by
    refine mem_central.mpr ⟨ball_mono (by omega : W+W ≤ 2*W)
      (WordBall.mul_mem (hv a) (inv_mem hs (hv _))),commute (hrep (pick a)).symm,?_⟩
    intro z hz
    change v a ((u a).symm z) = z
    rw [show (u a).symm z = z from (u a).symm_apply_eq.mpr (hX _ z hz).symm, hX _ z hz]
  let code (a : A) : ↥(central S W h X) × ↥(fixers S W p) :=
    (⟨v a * (u a)⁻¹,hcentral a⟩,⟨w a,hw a⟩)
  have hcode : Function.Injective code := by
    intro a b he
    have hw' : w a = w b := congrArg (fun c => c.2.val) he
    have hp : pick a = pick b := Subtype.ext hw'
    have heq : v a * (u a)⁻¹ = v b * (u b)⁻¹ := congrArg (fun c => c.1.val) he
    unfold u at heq
    rw [hp] at heq
    exact hinj (mul_right_cancel heq)
  have hc := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

/-- When a label determines the image of p, multiply on the left by
the inverse of a short representative for that image. The result fixes p. -/
private theorem upper_count {B : Type*} [DecidableEq B]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (p : Tuple V k) (C : Finset (Equiv.Perm V)) (hc : ∀ g ∈ C, g ∈ ball S (2*W))
    (label : Equiv.Perm V → B)
    (hlabel : ∀ a ∈ C, ∀ b ∈ C, label a = label b → ∀ i, a (p i) = b (p i)) :
    C.card ≤ (C.image label).card * (fixers S W p).card := by
  let R := C.image label
  have hex (y : ↥R) : ∃ g ∈ ball S W,
      ∀ a ∈ C, label a = y.val → ∀ i, g (p i) = a (p i) := by
    obtain ⟨b,hb,he⟩ := mem_image.mp y.property
    obtain ⟨g,hg,hgp⟩ := ht p (onTuple k b p)
    exact ⟨g,hg,fun a ha hy i => (hgp i).trans (hlabel b hb a ha (he.trans hy.symm) i)⟩
  choose v hv he using hex
  let r (a : ↥C) : ↥R := ⟨label a.val,mem_image_of_mem label a.property⟩
  have hfix (a : ↥C) : (v (r a))⁻¹ * a.val ∈ fixers S W p := by
    refine mem_filter.mpr ⟨ball_mono (by omega : W+2*W ≤ 3*W)
      (WordBall.mul_mem (inv_mem hs (hv _)) (hc _ a.property)),?_⟩
    intro i
    exact (v (r a)).symm_apply_eq.mpr (he (r a) a.val a.property rfl i).symm
  let code (a : ↥C) : ↥R × ↥(fixers S W p) :=
    (r a,⟨(v (r a))⁻¹ * a.val,hfix a⟩)
  have hinj : Function.Injective code := by
    intro a b h
    have hr : r a = r b := congrArg Prod.fst h
    have hm : (v (r a))⁻¹ * a.val = (v (r b))⁻¹ * b.val := congrArg (fun z => z.2.val) h
    rw [hr] at hm
    exact Subtype.ext (mul_left_cancel hm)
  have hcount := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hcount
  exact hcount

private def assemble {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) : Tuple V k :=
  e.symm.toEmbedding.trans
    { toFun := Sum.elim Subtype.val (fun i => (z i).val)
      inj' := by
        rintro (x|i) (y|j) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · change x.val = (z j).val at h
          exact (hY _ (z j).property (h ▸ x.property)).elim
        · change (z i).val = y.val at h
          exact (hY _ (z i).property (h.symm ▸ y.property)).elim
        · exact congrArg Sum.inr (z.injective (Subtype.ext h)) }

omit [Fintype V] [DecidableEq V] in
private theorem assemble_left {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) (x : ↥X) :
    assemble e hY z (e (.inl x)) = x.val := by
  change Sum.elim Subtype.val (fun i => (z i).val) (e.symm (e (.inl x))) = x.val
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem assemble_right {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) (i : Fin ℓ) :
    assemble e hY z (e (.inr i)) = (z i).val := by
  change Sum.elim Subtype.val (fun i => (z i).val) (e.symm (e (.inr i))) = (z i).val
  rw [Equiv.symm_apply_apply]
  rfl

private def record {U : Finset V} (u : Tuple ↥U ℓ) (g : Equiv.Perm V) : Fin ℓ → V :=
  fun i => g (u i).val

omit [Fintype V] in
/-- The record counts restrictions to the chosen positions in U. -/
private theorem record_bounds (C : Finset (Equiv.Perm V)) (U : Finset V)
    (u : Tuple ↥U ℓ) (hi : ∀ g ∈ C, ∀ a ∈ U, g a ∈ U) :
    (C.image (record u)).card ≤ U.card^ℓ ∧
    (C.image (record u)).card ≤ (restrictions C U).card := by
  constructor
  · let φ (z : Fin ℓ → ↥U) := fun i => (z i).val
    have hsub : C.image (record u) ⊆ univ.image φ := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨fun i => ⟨g (u i).val,hi g hg _ (u i).property⟩,mem_univ _,rfl⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  · let ψ (a : ↥U → V) := fun i => a (u i)
    have hsub : C.image (record u) ⊆ (restrictions C U).image ψ := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨fun a => g a.val,mem_image_of_mem _ hg,rfl⟩
    exact (card_le_card hsub).trans card_image_le

/-- In the notation of (18), M counts the distinct images of a fixed
ordered tuple of k − |X| points of U under the short centralizer. -/
theorem central_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S W)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (X U : Finset V) (hx : X ⊆ fixed h) (ha : X.card ≤ k)
    (hu : U ⊆ fixed h \ X) (hsize : k-X.card ≤ U.card)
    (hi : ∀ g ∈ central S W h X, ∀ a ∈ U, g a ∈ U) :
    ∃ M : ℕ, ((fixed h).card-X.card).descFactorial (k-X.card) *
        ((Fintype.card V).descFactorial k)^2 ≤ M * (ball S (4*W)).card^2 ∧
      M ≤ U.card^(k-X.card) ∧ M ≤ (restrictions (central S W h X) U).card := by
  let l := k-X.card
  let C := central S W h X
  let Y := fixed h \ X
  let e : ↥X ⊕ Fin l ≃ Fin k := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact Nat.add_sub_of_le ha)
  obtain ⟨u⟩ : Nonempty (Tuple ↥U l) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,Fintype.card_coe]; exact hsize)
  have hU : ∀ y ∈ U, y ∉ X := fun _ hy => (mem_sdiff.mp (hu hy)).2
  have hY : ∀ y ∈ Y, y ∉ X := fun _ hy => (mem_sdiff.mp hy).2
  let p := assemble e hU u
  let q (z : Tuple ↥Y l) := assemble e hY z
  let M := (C.image (record u)).card
  refine ⟨M,?_,record_bounds C U u hi⟩
  choose v hv he using fun z => ht p (q z)
  have hleft (z : Tuple ↥Y l) (x : ↥X) : v z x.val = x.val := by
    have hh' := he z (e (.inl x))
    unfold p q at hh'
    rwa [assemble_left,assemble_left] at hh'
  have hright (z : Tuple ↥Y l) (i : Fin l) : v z (u i).val = (z i).val := by
    have hh' := he z (e (.inr i))
    unfold p q at hh'
    rwa [assemble_right,assemble_right] at hh'
  have hinj : Function.Injective v := by
    intro a b hab
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [← hright,← hright,hab]
  have hfix (z : Tuple ↥Y l) (i : Fin k) : h (v z (p i)) = v z (p i) := by
    rw [he]
    unfold q
    obtain ⟨x|a,rfl⟩ := e.surjective i
    · rw [assemble_left]
      exact (mem_filter.mp (hx x.property)).2
    · rw [assemble_right]
      exact (mem_filter.mp (mem_sdiff.mp (z a).property).1).2
  have hlo := lower_count hs h hh X p v hv hinj (fun z x hx => hleft z ⟨x,hx⟩) hfix
  rw [WordBall.label_card,Fintype.card_coe] at hlo
  have hycard : Y.card = (fixed h).card - X.card := card_sdiff_of_subset hx
  rw [hycard] at hlo
  have hup : C.card ≤ M * (fixers S W p).card := by
    refine upper_count hs ht p C (fun _ hg => (mem_central.mp hg).1) (record u) ?_
    intro a ha b hb hab i
    unfold p
    obtain ⟨x|j,rfl⟩ := e.surjective i
    · rw [assemble_left,(mem_central.mp ha).2.2 _ x.property,
        (mem_central.mp hb).2.2 _ x.property]
    · rw [assemble_right]
      exact congrFun hab j
  have hcard := fixer_count ht p
  calc
    _ ≤ (M * (fixers S W p).card * (fixers S W p).card) *
        ((Fintype.card V).descFactorial k)^2 :=
      Nat.mul_le_mul_right _ (hlo.trans (Nat.mul_le_mul_right _ hup))
    _ = M * ((fixers S W p).card * (Fintype.card V).descFactorial k)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hcard 2)

end
end Fourteen


end

-- CentralNums.lean
section

/-!
# Counting restrictions and finding a large orbit

Only the last k factors of the two falling factorials enter the count.
For both factorials, replacing each factor by the last one costs at most
one ten-millionth per factor on the logarithmic scale.
-/

namespace Fourteen
open Real

private lemma room {k n : ℕ} (hk : 100000000 ≤ k) (hn : k^3 ≤ n) :
    10000001*k ≤ n := by
  calc
    _ ≤ k*k := Nat.mul_le_mul_right _ (by omega)
    _ = k^2 := (sq _).symm
    _ ≤ k^3 := pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide)
    _ ≤ n := hn

private lemma log_gap {n k : ℕ} (hk : 100000000 ≤ k) (hn : k^3 ≤ n) :
    log n - 1/10000000 ≤ log ((n-k:ℕ):ℝ) := by
  have hs := room hk hn
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (n:ℝ) / ((n-k:ℕ):ℝ) ≤ 1 + 1/10000000 := by
    apply (div_le_iff₀ hd).mpr
    rw [Nat.cast_sub (show k ≤ n by omega)]
    have hs' : 10000001*(k:ℝ) ≤ n := by exact_mod_cast hs
    linarith only [hs']
  have h := log_le_sub_one_of_pos (div_pos hn0 hd)
  rw [log_div hn0.ne' hd.ne'] at h
  linarith only [h,hr]

private lemma fall_log (n k a : ℕ) (hk : 100000000 ≤ k) (hn : k^3 ≤ n)
    (ha : a ≤ k) :
    ((k-a:ℕ):ℝ) * (log n - 1/10000000) ≤ log ((n-a).descFactorial (k-a)) := by
  have hs := room hk hn
  have hd : 0 < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (n-k)^(k-a) ≤ (n-a).descFactorial (k-a) :=
    (Nat.pow_le_pow_left (show n-k ≤ n-a+1-(k-a) by omega) _).trans
      (Nat.pow_sub_le_descFactorial (n-a) (k-a))
  have h : log (((n-k:ℕ):ℝ)^(k-a)) ≤ log ((n-a).descFactorial (k-a)) :=
    log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [log_pow] at h
  exact (mul_le_mul_of_nonneg_left (log_gap hk hn) (Nat.cast_nonneg _)).trans h


theorem restriction_bound (n f k a B M : ℕ) (hk : 100000000 ≤ k)
    (hf : k^3 ≤ f) (hfn : f ≤ n) (ha : 4*a ≤ 3*k) (hB : 0 < B)
    (hlog : Real.log B ≤ (k:ℝ)*Real.log n + (1/10000000:ℝ)*k*Real.log f)
    (hcount : (f-a).descFactorial (k-a) * (n.descFactorial k)^2 ≤ M * B^2) :
    (f:ℝ)^(((k-a:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M := by
  have hf' := room hk hf
  have hf0 : 0 < (f:ℝ) := Nat.cast_pos.mpr (by omega)
  have hF : 0 < (f-a).descFactorial (k-a) := Nat.descFactorial_pos.mpr (by omega)
  have hN : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  have hM : 0 < M := by
    by_contra! h
    have hp := (Nat.mul_pos hF (pow_pos hN 2)).trans_le hcount
    rw [show M = 0 by omega,zero_mul] at hp
    exact lt_irrefl _ hp
  have hc : log (((f-a).descFactorial (k-a):ℝ) * (n.descFactorial k:ℝ)^2) ≤
      log ((M:ℝ)* (B:ℝ)^2) := log_le_log (by positivity) (by exact_mod_cast hcount)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_ofNat] at hc
  have h₁ := fall_log f k a hk hf (by omega)
  have h₂ := fall_log n k 0 hk (hf.trans hfn) (Nat.zero_le _)
  rw [Nat.sub_zero,Nat.sub_zero] at h₂
  have hflog : 1 ≤ log f := (le_log_iff_exp_le hf0).mpr
    (exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ f by omega)))
  have hlarge := mul_le_mul_of_nonneg_left hflog (Nat.cast_nonneg k)
  have hka : ((k-a:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [rpow_def_of_pos hf0]
  apply (le_log_iff_exp_le (Nat.cast_pos.mpr hM)).mp
  linarith only [hc,h₁,h₂,hlog,hlarge,hka,Nat.cast_nonneg (α := ℝ) k]


theorem large_orbit (f k a u M : ℕ) (hk : 100000000 ≤ k) (hf : k^3 ≤ f)
    (ha : 4*a ≤ 3*k)
    (hM : (f:ℝ)^(((k-a:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M)
    (hu : M ≤ u^(k-a)) :
    (f:ℝ)^((9999:ℝ)/10000) ≤ u := by
  have hs := room hk hf
  have hf1 : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have hka : (k:ℝ) ≤ 4*((k-a:ℕ):ℝ) := by exact_mod_cast (show k ≤ 4*(k-a) by omega)
  apply le_of_pow_le_pow_left₀ (show k-a ≠ 0 by omega) (Nat.cast_nonneg _)
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  refine (rpow_le_rpow_of_exponent_le hf1 ?_).trans (hM.trans ?_)
  · linarith only [hka,Nat.cast_nonneg (α := ℝ) (k-a)]
  · exact_mod_cast hu

theorem large_image (f k a u M : ℕ) (hk : 100000000 ≤ k) (hf : k^3 ≤ f)
    (ha : 100000*a ≤ k) (huf : u ≤ f)
    (hM : (f:ℝ)^(((k-a:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M) :
    (u:ℝ)^((9998:ℝ)/10000*k) ≤ M := by
  have hs := room hk hf
  have hf1 : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have ha' : 100000*(a:ℝ) ≤ k := by exact_mod_cast ha
  refine (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr huf) (by positivity)).trans
    ((rpow_le_rpow_of_exponent_le hf1 ?_).trans hM)
  rw [Nat.cast_sub (show a ≤ k by omega)]
  linarith only [ha',Nat.cast_nonneg (α := ℝ) k]

end Fourteen


end

-- InducedAction.lean
section

/-!
# Induced permutations on an invariant subset

On a finite invariant subset each generator restricts to a bijection.
Restrictions of products and inverses therefore remain in the subgroup
generated by the induced permutations.
-/

namespace Fourteen
open Finset LowDegree

variable {V : Type*}

private lemma generated_restriction (C : Finset (Equiv.Perm V)) (Y : Finset V)
    (P : Finset (Equiv.Perm ↥Y))
    (hgen : ∀ g ∈ C, ∃ s ∈ P, ∀ y : ↥Y, (s y).val = g y.val)
    (g : Equiv.Perm V) (hg : g ∈ Subgroup.closure (C : Set (Equiv.Perm V))) :
    ∃ s ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)), ∀ y : ↥Y, (s y).val = g y.val := by
  let G := Subgroup.closure (P : Set (Equiv.Perm ↥Y))
  refine Subgroup.closure_induction
    (p := fun a _ => ∃ s ∈ G, ∀ y : ↥Y, (s y).val = a y.val) ?_ ?_ ?_ ?_ hg
  · intro a ha
    obtain ⟨s,hs,he⟩ := hgen a ha
    exact ⟨s, Subgroup.subset_closure hs, he⟩
  · exact ⟨1,G.one_mem,fun _ => rfl⟩
  · rintro a b _ _ ⟨s,hs,he⟩ ⟨t,ht,hf⟩
    refine ⟨s*t,G.mul_mem hs ht,fun y => ?_⟩
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,hf]
  · rintro a _ ⟨s,hs,he⟩
    refine ⟨s⁻¹,G.inv_mem hs,fun y => ?_⟩
    apply a.injective
    change a (s.symm y).val = a (a.symm y.val)
    rw [← he,s.apply_symm_apply,a.apply_symm_apply]

theorem induced_action [Fintype V] [DecidableEq V] (C : Finset (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ C, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (C : Set (Equiv.Perm V)),
      ∀ i, g (p i).val = (q i).val) :
    ∃ P : Finset (Equiv.Perm ↥Y),
      (∀ s, s ∈ P ↔ ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val) ∧
      P.card = (restrictions C Y).card ∧
      ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)),
        ∀ i, g (p i) = q i := by
  classical
  let P := univ.filter (fun s : Equiv.Perm ↥Y => ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val)
  have hP (s : Equiv.Perm ↥Y) : s ∈ P ↔ ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val := by
    simp only [P,mem_filter,mem_univ,true_and]
  have hgen (g : Equiv.Perm V) (hg : g ∈ C) : ∃ s ∈ P, ∀ y : ↥Y, (s y).val = g y.val := by
    let f : ↥Y → ↥Y := fun y => ⟨g y.val,hp g hg y.val y.property⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (g.injective (congrArg Subtype.val he))
    let s := Equiv.ofBijective f hi.bijective_of_finite
    exact ⟨s,(hP s).mpr ⟨g,hg,fun _ => rfl⟩,fun _ => rfl⟩
  refine ⟨P,hP,?_,?_⟩
  · let R : Equiv.Perm ↥Y → (↥Y → V) := fun s y => (s y).val
    have hi : Function.Injective R := by
      intro s t he
      exact Equiv.ext (fun y => Subtype.ext (congrFun he y))
    have him : P.image R = restrictions C Y := by
      ext f
      constructor
      · intro hf
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hf
        obtain ⟨g,hg,he⟩ := (hP s).mp hs
        exact mem_image.mpr ⟨g,hg,(funext he).symm⟩
      · intro hf
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
        obtain ⟨s,hs,he⟩ := hgen g hg
        exact mem_image.mpr ⟨s,hs,funext he⟩
    rw [← him,card_image_of_injective _ hi]
  · intro p q
    obtain ⟨g,hg,he⟩ := ht p q
    obtain ⟨s,hs,hf⟩ := generated_restriction C Y P hgen g hg
    exact ⟨s,hs,fun i => Subtype.ext ((hf (p i)).trans (he i))⟩

end Fourteen


end

-- PinAction.lean
section

/-!
# Pointwise stabilizers and transitivity on tuples

An action can be tested one coordinate at a time. In the induction the
set of already matched images has at most eight elements.
-/
namespace Fourteen
open Finset LowDegree
noncomputable section
variable {V : Type*} [DecidableEq V] {X Y Z : Finset V}
    {G : Subgroup (Equiv.Perm V)}

def pin (G : Subgroup (Equiv.Perm V)) (Z : Finset V) : Subgroup (Equiv.Perm V) where
  carrier := {g | g ∈ G ∧ ∀ a ∈ Z, g a = a}
  one_mem' := ⟨G.one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    refine ⟨G.mul_mem hg hh,fun a ha => ?_⟩
    rw [Equiv.Perm.mul_apply,hh' _ ha,hg' _ ha]
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    refine ⟨G.inv_mem hg,fun a ha => ?_⟩
    exact g.symm_apply_eq.mpr (hg' _ ha).symm

omit [DecidableEq V] in
lemma mem_pin {g : Equiv.Perm V} : g ∈ pin G Z ↔ g ∈ G ∧ ∀ a ∈ Z, g a = a := Iff.rfl

def invariant (G : Subgroup (Equiv.Perm V)) (Y : Finset V) : Prop :=
  ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y

def moves (G : Subgroup (Equiv.Perm V)) (Y : Finset V) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b

lemma pin_invariant (hy : invariant G Y) (Z : Finset V) :
    invariant (pin G Z) (Y \ Z) := by
  intro g hg a ha
  obtain ⟨hg,hz⟩ := mem_pin.mp hg
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨hy _ hg _ ha,fun h => hn (g.injective (hz (g a) h) ▸ h)⟩

lemma invariant_diff (hy : invariant G Y) (hz : invariant G Z) : invariant G (Y \ Z) := by
  intro g hg a ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨hy _ hg _ ha,fun h => hn ?_⟩
  simpa only [show g⁻¹ (g a) = a from g.symm_apply_apply a] using hz g⁻¹ (G.inv_mem hg) (g a) h

lemma split_action (hy : invariant G Y) (ht : ¬ moves G Y) :
    ∃ A : Finset V, A ⊆ Y ∧ A.Nonempty ∧ (Y \ A).Nonempty ∧ invariant G A := by
  classical
  unfold moves at ht
  push Not at ht
  obtain ⟨x,hx,y,hy',hne⟩ := ht
  let A := Y.filter fun z => ∃ g ∈ G, g x = z
  refine ⟨A,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,1,G.one_mem,rfl⟩⟩,
    ⟨y,mem_sdiff.mpr ⟨hy',?_⟩⟩,?_⟩
  · intro h
    obtain ⟨g,hg,he⟩ := (mem_filter.mp h).2
    exact hne g hg he
  · intro g hg z hz
    obtain ⟨hz,h,hh,rfl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hy _ hg _ hz,g*h,G.mul_mem hg hh,rfl⟩

lemma small_piece (hy : invariant G Y) (ht : ¬ moves G Y) :
    ∃ A : Finset V, A ⊆ Y ∧ A.Nonempty ∧ 2*A.card ≤ Y.card ∧ invariant G A := by
  obtain ⟨A,hs,ha,hb,hi⟩ := split_action hy ht
  by_cases h : 2*A.card ≤ Y.card
  · exact ⟨A,hs,ha,h,hi⟩
  · refine ⟨Y \ A,sdiff_subset,hb,?_,invariant_diff hy hi⟩
    rw [card_sdiff_of_subset hs]
    omega

/-- Match a tuple by moving one coordinate at a time in the stabilizer
of the coordinates already matched. -/
theorem nine_of_pin (hy : invariant G Y)
    (ht : ∀ Z ⊆ Y, Z.card ≤ 8 → moves (pin G Z) (Y \ Z))
    (p q : Tuple ↥Y 9) :
    ∃ g ∈ G, ∀ i, g (p i).val = (q i).val := by
  have aux (s : Finset (Fin 9)) : ∃ g ∈ G, ∀ i ∈ s, g (p i).val = (q i).val := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,he⟩ := ih
      let Z := s.image fun j => (q j).val
      have hz : Z ⊆ Y := by
        intro a ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp ha
        exact (q j).property
      have hn : Z.card ≤ 8 := by
        have hs := card_le_univ (insert i s)
        rw [card_insert_of_notMem hi,Fintype.card_fin] at hs
        exact card_image_le.trans (by omega)
      have ha : g (p i).val ∈ Y \ Z := by
        refine mem_sdiff.mpr ⟨hy g hg _ (p i).property,?_⟩
        intro h
        obtain ⟨j,hj,hj'⟩ := mem_image.mp h
        have hji := p.injective (Subtype.ext (g.injective ((he j hj).trans hj')))
        exact hi (hji ▸ hj)
      have hb : (q i).val ∈ Y \ Z := by
        refine mem_sdiff.mpr ⟨(q i).property,?_⟩
        intro h
        obtain ⟨j,hj,hj'⟩ := mem_image.mp h
        exact hi (q.injective (Subtype.ext hj') ▸ hj)
      obtain ⟨u,hu,hu'⟩ := ht Z hz hn _ ha _ hb
      obtain ⟨hu,hfix⟩ := mem_pin.mp hu
      refine ⟨u*g,G.mul_mem hu hg,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact hu'
      · rw [Equiv.Perm.mul_apply,he j h,hfix _ (mem_image_of_mem _ h)]
  obtain ⟨g,hg,he⟩ := aux univ
  exact ⟨g,hg,fun i => he i (mem_univ _)⟩

end
end Fourteen


end

-- SmallOrbit.lean
section

/-!
# Enlarging a small orbit of a point stabilizer

Choose a second point v in B. Transitivity lets us place disjoint copies
of the pair (u,v). Each first point forces the corresponding translate
of B to be preserved. The second points give a lower bound on the size
of the union even after removing all the first points.
-/

open Finset
namespace Fourteen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each of the two points has a uniform image in Y. Thus some translate
misses D in both coordinates whenever D occupies less than half of Y. -/
private theorem avoid_pair (G : Subgroup (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b)
    {u v : V} (hu : u ∈ Y) (hv : v ∈ Y)
    (D : Finset V) (hD : D ⊆ Y) (hsmall : 2*D.card < Y.card) :
    ∃ g ∈ G, g u ∉ D ∧ g v ∉ D := by
  classical
  let f (z : V) : ℝ := if z ∈ D then 1 else 0
  have hsum (a : V) (ha : a ∈ Y) :
      (∑ g : G, f (g.val a)) = (Fintype.card G : ℝ) * (D.card / (Y.card : ℝ)) := by
    let act (g : G) : ↥Y := ⟨g.val a, hp _ g.property a ha⟩
    have hbal : Conjugation.Balanced act := by
      intro b c
      obtain ⟨h,hh,he⟩ := ht b.val b.property c.val c.property
      refine ⟨Equiv.mulLeft (⟨h,hh⟩ : G), fun g => ?_⟩
      constructor
      · intro hgb
        exact Subtype.ext ((congrArg h (congrArg Subtype.val hgb)).trans he)
      · intro hgc
        exact Subtype.ext (h.injective ((congrArg Subtype.val hgc).trans he.symm))
    have hs : (∑ z : ↥Y, f z.val) = (D.card : ℝ) := by
      rw [univ_eq_attach, sum_attach]
      simp only [f, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hD,
        sum_const, nsmul_eq_mul, mul_one]
    have h := Conjugation.sum_balanced hbal (fun z => f z.val)
    rw [hs, Fintype.card_coe] at h
    exact h
  by_contra! hall
  have hbad : (∑ _g : G, (1 : ℝ)) ≤ ∑ g : G, (f (g.val u) + f (g.val v)) := by
    apply sum_le_sum
    intro g _
    by_cases h : g.val u ∈ D
    · unfold f
      rw [if_pos h]
      split <;> norm_num
    · have h' : g.val v ∈ D := hall g.val g.property h
      simp [f,h,h']
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib,
      hsum u hu, hsum v hv] at hbad
  have hG : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨u,hu⟩)
  have hsize : 2 * (D.card : ℝ) < Y.card := by exact_mod_cast hsmall
  have hhalf : (D.card : ℝ) / Y.card < 1/2 := (div_lt_iff₀ hY).mpr (by linarith)
  linarith only [hbad,mul_lt_mul_of_pos_left hhalf hG]

omit [Fintype V] in
/-- A translate of B is preserved by every element fixing the translated
base point. -/
private theorem stable_image (G : Subgroup (Equiv.Perm V)) (u : V) (B : Finset V)
    (hi : ∀ g ∈ G, g u = u → ∀ a ∈ B, g a ∈ B)
    {g k : Equiv.Perm V} (hg : g ∈ G) (hk : k ∈ G) (hfix : k (g u) = g u)
    {z : V} (hz : z ∈ B.image g) : k z ∈ B.image g := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have hbase : (g⁻¹ * (k*g)) u = u := by
    change g.symm (k (g u)) = u
    rw [hfix, Equiv.symm_apply_apply]
  have hmem := hi _ (G.mul_mem (G.inv_mem hg) (G.mul_mem hk hg)) hbase a ha
  exact mem_image.mpr ⟨_,hmem,g.apply_symm_apply (k (g a))⟩

theorem amplify (G : Subgroup (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b)
    (u : V) (hu : u ∈ Y) (B : Finset V) (hb : B.Nonempty)
    (hsub : B ⊆ Y.erase u)
    (hi : ∀ g ∈ G, g u = u → ∀ a ∈ B, g a ∈ B)
    (m : ℕ) (hn : 4*m < Y.card) :
    ∃ A U : Finset V, A ⊆ Y ∧ A.card = m ∧ U ⊆ Y \ A ∧ m ≤ U.card ∧
      U.card ≤ m * B.card ∧ ∀ g ∈ G, (∀ a ∈ A, g a = a) → ∀ z ∈ U, g z ∈ U := by
  induction m with
  | zero => exact ⟨∅,∅,by simp⟩
  | succ m ih =>
    obtain ⟨A,U,hA,hAc,hU,hlower,hupper,hstable⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := hb
    obtain ⟨hne,hvY⟩ := mem_erase.mp (hsub hv)
    -- Keep just m witnesses to the old lower bound.
    obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq hlower
    have hDY : D ⊆ Y := fun _ hz => (mem_sdiff.mp (hU (hD hz))).1
    have hsize : 2 * (A ∪ D).card < Y.card := by
      have hsum := card_union_le A D
      omega
    obtain ⟨g,hg,htail,hhead⟩ :=
      avoid_pair G Y hp ht hu hvY (A ∪ D) (union_subset hA hDY) hsize
    have hgu : g u ∉ A := fun h => htail (mem_union_left _ h)
    have hgv : g v ∉ D := fun h => hhead (mem_union_right _ h)
    let A' := insert (g u) A
    let U' := (U ∪ B.image g) \ A'
    have hUY : U ∪ B.image g ⊆ Y := by
      apply union_subset
      · exact fun _ hz => (mem_sdiff.mp (hU hz)).1
      · intro z hz
        obtain ⟨b,hb',rfl⟩ := mem_image.mp hz
        exact hp g hg b (mem_erase.mp (hsub hb')).2
    refine ⟨A',U',insert_subset (hp g hg u hu) hA,?_,?_,?_,?_,?_⟩
    · unfold A'
      rw [card_insert_of_notMem hgu, hAc]
    · intro z hz
      exact mem_sdiff.mpr ⟨hUY (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    · have hincl : insert (g v) D ⊆ U' := by
        apply insert_subset
        · refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem g hv),?_⟩
          intro h
          rcases mem_insert.mp h with he | ha
          · exact hne (g.injective he)
          · exact hhead (mem_union_left _ ha)
        · intro z hz
          refine mem_sdiff.mpr ⟨mem_union_left _ (hD hz),?_⟩
          intro h
          rcases mem_insert.mp h with he | ha
          · exact htail (mem_union_right _ (he ▸ hz))
          · exact (mem_sdiff.mp (hU (hD hz))).2 ha
      have hc := card_le_card hincl
      rwa [card_insert_of_notMem hgv, hDc] at hc
    · rw [Nat.succ_mul]
      exact (card_le_card (sdiff_subset : U' ⊆ U ∪ B.image g)).trans
        ((card_union_le _ _).trans (Nat.add_le_add hupper card_image_le))
    · intro k hk hfix z hz
      obtain ⟨hzU,hzA⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · rcases mem_union.mp hzU with h | h
        · exact mem_union_left _ (hstable k hk (fun a ha => hfix a (mem_insert_of_mem ha)) z h)
        · exact mem_union_right _
            (stable_image G u B hi hg hk (hfix _ (mem_insert_self _ _)) h)
      · intro h
        have he : k z = z := k.injective (hfix _ h)
        exact hzA (he ▸ h)

end Fourteen


end

-- MinimumCost.lean
section

/-!
# Minimizing the cost of an invariant set

The weight of one further fixed point is two. This lets us halve the
invariant set at the cost of fixing at most eight more points.
-/
namespace Fourteen
open Finset
noncomputable section

def cost (a n : ℕ) := 2^a * n^9

lemma cost_smaller {a n m : ℕ} (h : m < n) : cost a m < cost a n :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 9 ≠ 0)) (by positivity)

lemma cost_half {a b n m : ℕ} (hn : 0 < n) (hb : b ≤ a+8) (h : 2*m ≤ n) :
    cost b m < cost a n := by
  by_cases hm : m = 0
  · subst m
    change 0 < 2^a * n^9
    positivity
  calc
    cost b m ≤ 2^(a+8) * m^9 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    _ < 2^(a+9) * m^9 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) (by positivity)
    _ = 2^a * (2*m)^9 := by rw [pow_add,mul_pow,mul_assoc]
    _ ≤ cost a n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma cost_size (a n f k : ℕ) (hn : 1 ≤ n) (hf : 1 ≤ f)
    (h : cost a n ≤ cost 0 f) (hk : 100000000 * Real.log f ≤ (k:ℝ)) :
    (a:ℝ) ≤ 1000 * Real.log f ∧ 100000*a ≤ k := by
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hlog := Real.log_nonneg hf'
  have hnat : 2^a ≤ f^9 := by
    have ha : 2^a ≤ cost a n := Nat.le_mul_of_pos_right _ (by positivity)
    simpa [cost] using ha.trans h
  have hreal : (2:ℝ)^a ≤ (f:ℝ)^9 := by exact_mod_cast hnat
  have ht := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow,Real.log_pow] at ht
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hb
    linarith only [hb]
  have ha : (a:ℝ) ≤ 1000 * Real.log f := by
    push_cast at ht
    linarith only [hlog,ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)]
  exact ⟨ha,by exact_mod_cast (show (100000:ℝ)*a ≤ k by linarith only [ha,hk])⟩

lemma cube_bound (k f : ℕ) (hf : (k:ℝ) ≤ (f:ℝ)^((1:ℝ)/3)) : k^3 ≤ f := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hf 3
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg f),
    show (1:ℝ)/3*(↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at h
  exact_mod_cast h

lemma gap_size (k f : ℕ) (hk : 100000000 ≤ k) (hf : k^3 ≤ f) :
    (k:ℝ)^2 < (f:ℝ)^((9999:ℝ)/10000) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  calc
    (k:ℝ)^2 = (k:ℝ)^((2:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ < (k:ℝ)^(((3:ℕ):ℝ)*((9999:ℝ)/10000)) :=
      Real.rpow_lt_rpow_of_exponent_lt hk' (by norm_num)
    _ = ((k:ℝ)^3)^((9999:ℝ)/10000) := by
      rw [Real.rpow_mul (Nat.cast_nonneg k),Real.rpow_natCast]
    _ ≤ (f:ℝ)^((9999:ℝ)/10000) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hf) (by norm_num)

theorem minimize {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset V → Finset V → Prop) (F : Finset V) (h : P ∅ F) :
    ∃ X Y, P X Y ∧ ∀ A B, P A B → cost X.card Y.card ≤ cost A.card B.card := by
  classical
  let s := (univ : Finset (Finset V × Finset V)).filter (fun q => P q.1 q.2)
  obtain ⟨⟨X,Y⟩,hm,hmin⟩ := exists_min_image s
    (fun q => cost q.1.card q.2.card) ⟨(∅,F),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨X,Y,(mem_filter.mp hm).2,fun A B hp => hmin (A,B) (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩

end
end Fourteen


end
