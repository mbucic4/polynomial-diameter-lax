import Lax998107Proofs.DiameterBatch009

namespace Lax998107Proofs

-- OrbitGap.lean
section

/-!
# The small orbit obstruction

When the stabilizer of Z is transitive, a nonempty invariant set of
size less than k after fixing one more point would produce an invariant
set of intermediate size after fixing about k/2 more points.
-/
namespace Fourteen
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : Finset V → Subgroup (Equiv.Perm V)} {X Y Z F : Finset V} {k : ℕ}

/-- Fixing more points may also shrink the generating set. -/
def descends (J : Finset V → Subgroup (Equiv.Perm V)) : Prop :=
  ∀ X T, J (X ∪ T) ≤ pin (J X) T

def gap (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ) : Prop :=
  ∀ X ⊆ F, 4*X.card ≤ 3*k → ∀ U ⊆ F \ X, k-X.card ≤ U.card →
    invariant (J X) U → k^2 < U.card

omit [Fintype V] in
lemma pin_union {G : Subgroup (Equiv.Perm V)} :
    pin G (X ∪ Z) ≤ pin (pin G X) Z := by
  intro g hg
  obtain ⟨h,hf⟩ := mem_pin.mp hg
  exact mem_pin.mpr ⟨mem_pin.mpr ⟨h,fun a ha => hf a (mem_union_left _ ha)⟩,
    fun a ha => hf a (mem_union_right _ ha)⟩

omit [Fintype V] in
lemma rem_subset {T U : Finset V} (hy : Y ⊆ F \ X) (hu : U ⊆ Y \ T) :
    U ⊆ F \ (X ∪ T) := by
  intro z hz
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (hu hz)
  obtain ⟨hc,hd⟩ := mem_sdiff.mp (hy ha)
  exact mem_sdiff.mpr ⟨hc,fun h => (mem_union.mp h).elim hd hb⟩

theorem exclude_small (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (hx : X ⊆ F) (ha : 100000*X.card ≤ k) (hy : Y ⊆ F \ X)
    (hn : k^2 < Y.card) (hi : invariant (J X) Y) (hz : Z ⊆ Y) (hs : Z.card ≤ 7)
    (ht : moves (pin (J X) Z) (Y \ Z))
    (u : V) (hu : u ∈ Y \ Z) (B : Finset V) (hb : B.Nonempty)
    (hsub : B ⊆ (Y \ Z).erase u)
    (hstab : ∀ g ∈ pin (J X) Z, g u = u → ∀ a ∈ B, g a ∈ B) :
    k ≤ B.card := by
  by_contra! hsmall
  let m := (k+1)/2
  have hroom : 4*m < (Y \ Z).card := by
    rw [card_sdiff_of_subset hz]
    have hsq : 100*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
    unfold m
    omega
  obtain ⟨A,U,hA,hc,hU,hl,hh,hpres⟩ :=
    amplify _ _ (pin_invariant hi Z) ht u hu B hb hsub hstab m hroom
  let T := Z ∪ A
  have hty : T ⊆ Y := union_subset hz (hA.trans sdiff_subset)
  have hxf : X ∪ T ⊆ F := union_subset hx (hty.trans (hy.trans sdiff_subset))
  have hA' : A ⊆ X ∪ T := subset_union_right.trans subset_union_right
  have hm : m ≤ (X ∪ T).card := hc ▸ card_le_card hA'
  have hcap : 4*(X ∪ T).card ≤ 3*k := by
    have hu' := card_union_le X T
    have ht' : T.card ≤ Z.card + A.card := card_union_le _ _
    unfold m at hc
    omega
  have hsU : U ⊆ Y \ T := by
    intro x h
    obtain ⟨hyz,hna⟩ := mem_sdiff.mp (hU h)
    obtain ⟨hy',hnz⟩ := mem_sdiff.mp hyz
    exact mem_sdiff.mpr ⟨hy',fun h => (mem_union.mp h).elim hnz hna⟩
  have hlow : k - (X ∪ T).card ≤ U.card := by
    unfold m at hm hl
    omega
  have hp : invariant (J (X ∪ T)) U := by
    intro g hg
    obtain ⟨hg',hfix⟩ := mem_pin.mp (pin_union (X:=Z) (Z:=A) (hj X T hg))
    exact hpres g hg' hfix
  have hbad := hgap (X ∪ T) hxf hcap U (rem_subset hy hsU) hlow hp
  have hm' : m ≤ k := by unfold m; omega
  exact hbad.not_ge (hh.trans ((Nat.mul_le_mul hm' hsmall.le).trans_eq (sq k).symm))

end
end Fourteen



end

-- MinTransitive.lean
section

/-!
# Nine-transitivity at a minimum

If the action splits, the larger of two complementary invariant pieces
is admissible and shrinks Y. After fixing a positive number of points
we use the smaller piece instead. The orbit gap makes it admissible,
and halving Y pays for the extra points in X.
-/
namespace Fourteen
open Finset LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : Finset V → Subgroup (Equiv.Perm V)} {X Y F : Finset V} {k : ℕ}

def eligible (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ)
    (X Y : Finset V) : Prop :=
  X ⊆ F ∧ 4*X.card ≤ 3*k ∧ Y ⊆ F \ X ∧ k ≤ Y.card ∧ invariant (J X) Y

def optimal (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ)
    (X Y : Finset V) : Prop :=
  ∀ A B, eligible J F k A B → cost X.card Y.card ≤ cost A.card B.card

omit [Fintype V] in
theorem minimal_moves (he : eligible J F k X Y) (hm : optimal J F k X Y)
    (hn : 2*k ≤ Y.card) : moves (J X) Y := by
  obtain ⟨hx,ha,hy,_,hi⟩ := he
  by_contra h
  obtain ⟨A,hs,hA,hB,hst⟩ := split_action hi h
  have heq := card_sdiff_of_subset hs
  have hpos := card_pos.mpr hA
  have hpos' := card_pos.mpr hB
  by_cases hl : k ≤ A.card
  · exact (cost_smaller (a:=X.card) (show A.card < Y.card by omega)).not_ge
      (hm X A ⟨hx,ha,hs.trans hy,hl,hst⟩)
  · exact (cost_smaller (a:=X.card) (show (Y \ A).card < Y.card by omega)).not_ge
      (hm X (Y \ A) ⟨hx,ha,sdiff_subset.trans hy,by omega,invariant_diff hi hst⟩)

/-- Every stabilizer of at most eight points is transitive on the rest. -/
theorem minimal_pin (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (he : eligible J F k X Y) (hm : optimal J F k X Y) (ha : 100000*X.card ≤ k)
    (T : Finset V) (hT : T ⊆ Y) (hs : T.card ≤ 8) :
    moves (pin (J X) T) (Y \ T) := by
  have hn := hgap X he.1 he.2.1 Y he.2.2.1
    ((Nat.sub_le _ _).trans he.2.2.2.1) he.2.2.2.2
  have hbig : 2*k ≤ Y.card :=
    (Nat.mul_le_mul_right _ (show 2 ≤ k by omega)).trans ((sq k).symm.le.trans hn.le)
  induction T using Finset.induction_on with
  | empty =>
    rw [sdiff_empty]
    intro a ha b hb
    obtain ⟨g,hg,hg'⟩ := minimal_moves he hm hbig a ha b hb
    exact ⟨g,mem_pin.mpr ⟨hg,by simp⟩,hg'⟩
  | @insert u Z hu ih =>
    obtain ⟨huy,hz⟩ := insert_subset_iff.mp hT
    have hcard : Z.card ≤ 7 := by rw [card_insert_of_notMem hu] at hs; omega
    have ht := ih hz (by omega)
    obtain ⟨hx,_,hy,_,hi⟩ := he
    by_contra h
    obtain ⟨B,hsub,hB,hhalf,hI⟩ := small_piece (pin_invariant hi (insert u Z)) h
    have hsu : B ⊆ (Y \ Z).erase u := by
      intro a ha'
      obtain ⟨hay,han⟩ := mem_sdiff.mp (hsub ha')
      exact mem_erase.mpr ⟨fun h => han (mem_insert.mpr (Or.inl h)),
        mem_sdiff.mpr ⟨hay,fun h => han (mem_insert.mpr (Or.inr h))⟩⟩
    have hb : k ≤ B.card := by
      apply exclude_small hj hgap hk hx ha hy hn hi hz hcard ht u
        (mem_sdiff.mpr ⟨huy,hu⟩) B hB hsu
      intro g hg hu'
      obtain ⟨hg,hg'⟩ := mem_pin.mp hg
      refine hI g (mem_pin.mpr ⟨hg,?_⟩)
      intro a h
      rcases mem_insert.mp h with rfl|hm'
      · exact hu'
      · exact hg' a hm'
    have hcap := card_union_le X (insert u Z)
    have hey : eligible J F k (X ∪ insert u Z) B :=
      ⟨union_subset hx (hT.trans (hy.trans sdiff_subset)),by omega,rem_subset hy hsub,
        hb,fun g hg => hI g (hj _ _ hg)⟩
    have hhalf' : 2*B.card ≤ Y.card := hhalf.trans (card_le_card sdiff_subset)
    exact (cost_half (a:=X.card) (b:=(X ∪ insert u Z).card)
      (by omega : 0 < Y.card) (by omega) hhalf').not_ge (hm _ _ hey)

theorem nine_at_minimum (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (he : eligible J F k X Y) (hm : optimal J F k X Y) (ha : 100000*X.card ≤ k)
    (p q : Tuple ↥Y 9) :
    ∃ g ∈ J X, ∀ i, g (p i).val = (q i).val :=
  nine_of_pin he.2.2.2.2 (minimal_pin hj hgap hk he hm ha) p q

end
end Fourteen



end

-- CentralGap.lean
section

/-! # The action of the short centralizer on the fixed points, and equation (18) -/
namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W k : ℕ} {X : Finset V}

def generated (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : Subgroup (Equiv.Perm V) :=
  Subgroup.closure (central S W h X : Set (Equiv.Perm V))

lemma in_generated {h g : Equiv.Perm V} (hg : g ∈ central S W h X) :
    g ∈ generated S W h X := Subgroup.subset_closure hg

theorem generated_descends (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V) :
    descends (generated S W h) := by
  intro X T
  rw [generated,Subgroup.closure_le]
  intro g hg
  change g ∈ central S W h (X ∪ T) at hg
  exact mem_pin.mpr ⟨in_generated (central_anti subset_union_left hg),
    fun a ha => (mem_central.mp hg).2.2 a (mem_union_right _ ha)⟩

theorem generated_fixed (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : invariant (generated S W h X) (fixed h) := by
  intro g hg a ha
  have hiff : ∀ z, z ∈ fixed h ↔ g z ∈ fixed h := by
    refine Subgroup.closure_induction
      (p := fun b _ => ∀ z, z ∈ fixed h ↔ b z ∈ fixed h) ?_ ?_ ?_ ?_ hg
    · intro b hb z
      change b ∈ central S W h X at hb
      refine ⟨central_fixed hb z,fun hz => mem_filter.mpr ⟨mem_univ _,b.injective ?_⟩⟩
      have hc : b (h z) = h (b z) :=
        congrArg (fun s : Equiv.Perm V => s z) (mem_central.mp hb).2.1
      exact hc.trans (mem_filter.mp hz).2
    · exact fun _ => Iff.rfl
    · exact fun b c _ _ hb hc z => (hc z).trans (hb (c z))
    · intro b _ hb z
      change z ∈ fixed h ↔ b.symm z ∈ fixed h
      simpa only [b.apply_symm_apply] using (hb (b.symm z)).symm
  exact (hiff a).mp ha

/-- Equation (18). The integer M counts restrictions to k-|X| points of U. -/
theorem equation_eighteen (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k) (hf : k^3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4*W)).card ≤ (k:ℝ)*Real.log (Fintype.card V) +
      (1/10000000:ℝ)*k*Real.log (fixed h).card)
    (X U : Finset V) (hx : X ⊆ fixed h) (ha : 4*X.card ≤ 3*k)
    (hu : U ⊆ fixed h \ X) (hsize : k-X.card ≤ U.card)
    (hi : ∀ g ∈ central S W h X, ∀ a ∈ U, g a ∈ U) :
    ∃ M : ℕ, ((fixed h).card:ℝ)^(((k-X.card:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M ∧
      M ≤ U.card^(k-X.card) ∧ M ≤ (restrictions (central S W h X) U).card ∧
      ((fixed h).card:ℝ)^((9999:ℝ)/10000) ≤ U.card := by
  obtain ⟨M,hc,hm,hr⟩ := central_count hs h hh ht X U hx (by omega) hu hsize hi
  have hB : 0 < (ball S (4*W)).card := card_pos.mpr ⟨1,one_mem S _⟩
  have he := restriction_bound _ _ _ _ _ M hk hf (card_le_univ (fixed h)) ha hB hlog hc
  exact ⟨M,he,hm,hr,large_orbit _ _ _ _ _ hk hf ha he hm⟩

theorem central_gap (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k) (hf : k^3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4*W)).card ≤ (k:ℝ)*Real.log (Fintype.card V) +
      (1/10000000:ℝ)*k*Real.log (fixed h).card) :
    gap (generated S W h) (fixed h) k := by
  intro X hx ha U hu hsize hi
  obtain ⟨_,_,_,_,hlarge⟩ := equation_eighteen hs h hh hk hf ht hlog X U hx ha hu hsize
    (fun g hg => hi g (in_generated hg))
  exact_mod_cast (gap_size _ _ hk hf).trans_le hlarge

end
end Fourteen



end

-- LemmaFourteen.lean
section

/-!
# Lemma 14. The action of the centralizer on the fixed points

The lower and upper bounds on f in the manuscript are unnecessary here.
The proof uses k³ ≤ f, f ≤ n and a logarithmic lower bound on k.
The image size counts the restrictions of the short generators themselves.
-/

open Finset LowDegree BoundaryDecay Fourteen
namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W k : ℕ}

/-- A strengthened form with the integer and logarithmic size estimates
as separate assumptions. -/
theorem lemma_fourteen_of_bounds (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k)
    (hfk : 100000000 * Real.log (fixed h).card ≤ (k:ℝ))
    (hf : k^3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4*W)).card ≤ (k:ℝ)*Real.log (Fintype.card V) +
      (1/10000000:ℝ)*k*Real.log (fixed h).card) :
    ∃ X Y : Finset V, X ⊆ fixed h ∧ Y ⊆ fixed h \ X ∧
      (X.card:ℝ) ≤ 1000 * Real.log (fixed h).card ∧ 100000*X.card ≤ k ∧
      ((fixed h).card:ℝ)^((9999:ℝ)/10000) ≤ Y.card ∧ k ≤ Y.card ∧
      (∀ g ∈ central S W h X, Y.image g = Y) ∧
      (∀ p q : Tuple ↥Y 9, ∃ g ∈ generated S W h X, ∀ i, g (p i).val = (q i).val) ∧
      ∃ P : Finset (Equiv.Perm ↥Y),
        (∀ s, s ∈ P ↔ ∃ g ∈ central S W h X, ∀ y : ↥Y, (s y).val = g y.val) ∧
        (Y.card:ℝ)^((9998:ℝ)/10000*k) ≤ P.card ∧
        ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)),
          ∀ i, g (p i) = q i := by
  have hkl : k ≤ (fixed h).card :=
    (show k ≤ k^3 by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 3)).trans hf
  let J := generated S W h
  have hinit : eligible J (fixed h) k ∅ (fixed h) :=
    ⟨empty_subset _,by simp,by simp,hkl,generated_fixed S W h ∅⟩
  obtain ⟨X,Y,he,hm⟩ := minimize (eligible J (fixed h) k) (fixed h) hinit
  have hbest : optimal J (fixed h) k X Y := hm
  have hcost : cost X.card Y.card ≤ cost 0 (fixed h).card := hm _ _ hinit
  have h9 := nine_at_minimum (generated_descends S W h)
    (central_gap hs h hh hk hf ht hlog) (by omega) he hbest
  obtain ⟨hx,ha,hy,hky,hi⟩ := he
  obtain ⟨hbudget,hsmall⟩ := cost_size _ _ _ _ (by omega : 1 ≤ Y.card)
    (by omega : 1 ≤ (fixed h).card) hcost hfk
  have hp : ∀ g ∈ central S W h X, ∀ z ∈ Y, g z ∈ Y :=
    fun g hg => hi g (in_generated hg)
  obtain ⟨M,hM,_,hr,hbig⟩ :=
    equation_eighteen hs h hh hk hf ht hlog X Y hx ha hy ((Nat.sub_le _ _).trans hky) hp
  have hrest := large_image _ _ _ _ M hk hf hsmall
    (card_le_card (hy.trans sdiff_subset)) hM
  have ht9 := h9 hsmall
  obtain ⟨P,hP,hc,htrans⟩ := induced_action _ Y hp ht9
  refine ⟨X,Y,hx,hy,hbudget,hsmall,hbig,hky,?_,ht9,P,hP,?_,htrans⟩
  · intro g hg
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
      exact hp g hg x hx'
    · exact (card_image_of_injective Y g.injective).symm.le
  · rw [hc]
    exact hrest.trans (Nat.cast_le.mpr hr)

/-- Lemma 14 with H = 10^8 and log n ≥ 1. The last two lines express
nine-transitivity of the subgroup of permutations of Y itself. -/
theorem lemma_fourteen (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hL : 1 ≤ Real.log (Fintype.card V))
    (hl : 100000000 * Real.log (Fintype.card V) ≤ (k:ℝ))
    (hu : (k:ℝ) ≤ ((fixed h).card:ℝ)^((1:ℝ)/3))
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4*W)).card ≤ (k:ℝ)*Real.log (Fintype.card V) +
      (1/10000000:ℝ)*k*Real.log (fixed h).card) :
    ∃ X Y : Finset V, X ⊆ fixed h ∧ Y ⊆ fixed h \ X ∧
      (X.card:ℝ) ≤ 1000 * Real.log (fixed h).card ∧
      ((fixed h).card:ℝ)^((9999:ℝ)/10000) ≤ Y.card ∧
      (∀ g ∈ central S W h X, Y.image g = Y) ∧
      ∃ P : Finset (Equiv.Perm ↥Y),
        (∀ s, s ∈ P ↔ ∃ g ∈ central S W h X, ∀ y : ↥Y, (s y).val = g y.val) ∧
        (Y.card:ℝ)^((9998:ℝ)/10000*k) ≤ P.card ∧
        ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)),
          ∀ i, g (p i) = q i := by
  have hk : 100000000 ≤ k := by
    exact_mod_cast (show (100000000:ℝ) ≤ k by linarith only [hL,hl])
  have hf := cube_bound _ _ hu
  have hf0 : 0 < (fixed h).card := (pow_pos (by omega : 0 < k) 3).trans_le hf
  have he := Real.log_le_log (Nat.cast_pos.mpr hf0) (Nat.cast_le.mpr (card_le_univ (fixed h)))
  have hfk : 100000000 * Real.log (fixed h).card ≤ (k:ℝ) := by linarith only [he,hl]
  obtain ⟨X,Y,hx,hy,hbudget,_,hbig,_,hp,_,hact⟩ :=
    lemma_fourteen_of_bounds hs h hh hk hfk hf ht hlog
  exact ⟨X,Y,hx,hy,hbudget,hbig,hp,hact⟩

end WordBall



end

-- ConjDefs.lean
section

/-! # Independent products of conjugates -/
namespace Fifteen
open Finset Law Law.Prob LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def turn (h g : Equiv.Perm V) := g*h*g⁻¹

def Mix (p : Prob V) : Prop :=
  ∀ a b : Tuple V 2, |(Fintype.card (Tuple V 2):ℝ)*p.imageMass a b - 1| ≤
    (Fintype.card V:ℝ)^(-3:ℝ)

def mass (p : Prob V) (P : Equiv.Perm V → Prop) : ℝ := by
  classical
  exact ∑ g, if P g then p.w g else 0

def draw (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : ℝ :=
  ∏ i, p.w (g i)

def word (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :=
  (List.ofFn fun i => turn h (g i)).prod

def common (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) : Finset V :=
  univ.filter fun x => ∀ i, turn h (g i) x = x

lemma draw_nn (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : 0 ≤ draw p g :=
  prod_nonneg fun _ _ => p.nonneg _

lemma draw_total (p : Prob V) (q : ℕ) : ∑ g : Fin q → Equiv.Perm V, draw p g = 1 := by
  unfold draw
  rw [← Fintype.prod_sum (κ := fun _ : Fin q => Equiv.Perm V) (fun _ => p.w)]
  simp only [p.total,prod_const_one]

lemma mass_nn (p : Prob V) (P : Equiv.Perm V → Prop) : 0 ≤ mass p P := by
  unfold mass
  refine sum_nonneg fun a _ => ?_
  split
  · exact p.nonneg a
  · exact le_rfl

end
end Fifteen



end

-- ConjLength.lean
section

/-! # Length of a product of conjugates and the initial fixed fraction -/

namespace Fifteen
open Finset WordBall BoundaryDecay Law

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem word_length {S : Finset (Equiv.Perm V)} {U q : ℕ} {h : Equiv.Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hh : h ∈ ball S U)
    (g : Fin q → Equiv.Perm V) (hg : ∀ i, g i ∈ ball S U) :
    word h g ∈ ball S (3*U*q) := by
  induction q with
  | zero => exact WordBall.one_mem _ _
  | succ q ih =>
    have h0 : turn h (g 0) ∈ ball S (3*U) := by
      rw [show 3*U = U+U+U by omega]
      exact WordBall.mul_mem (WordBall.mul_mem (hg 0) hh) (WordBall.inv_mem hs (hg 0))
    rw [word,List.ofFn_succ,List.prod_cons,Nat.mul_succ,Nat.add_comm]
    exact WordBall.mul_mem h0 (ih (fun i => g i.succ) (fun i => hg i.succ))

theorem fraction (h : Equiv.Perm V) (hn : 3 ≤ Fintype.card V)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    let s := ((fixed h).card:ℝ)/(Fintype.card V:ℝ)
    (Fintype.card V:ℝ)^(-(1:ℝ)/1000) < s ∧ s ≤ 49/100 := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(lt_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · have he : (999:ℝ)/1000 = -1/1000 + 1 := by norm_num
    rw [he,Real.rpow_add hp,Real.rpow_one] at hf
    exact hf
  · have he := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun a => h a = a)
    rw [card_univ] at he
    change 51 * Fintype.card V < 100 * (univ.filter (fun a => ¬ h a = a)).card at hm
    have hl : 100 * (fixed h).card < 49 * Fintype.card V := by
      unfold fixed
      omega
    have hr : 100 * ((fixed h).card:ℝ) < 49 * Fintype.card V := by exact_mod_cast hl
    linarith only [hr]

end Fifteen



end

-- OneConjugate.lean
section

/-!
# A single random conjugate

For a fixed target tuple there is a unique preimage under each draw.
We sum the transition probabilities over the possible preimages,
first for a tuple of fixed points and then for a prescribed move.
-/

namespace Fifteen
open Finset Law LowDegree BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

private theorem event_bounds {A : Type*} [Fintype A] (p : Prob V) {δ : ℝ}
    (hp : ∀ z y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass z y - 1| ≤ δ)
    (P : Equiv.Perm V → Prop) (a : A → Tuple V k) (b : Tuple V k)
    (ha : Function.Injective a) (he : ∀ g, P g ↔ ∃ i, onTuple k g (a i) = b) :
    (1-δ) * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) ≤ mass p P ∧
    mass p P ≤ (1+δ) * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) := by
  classical
  have hsum : mass p P = ∑ i, p.imageMass (a i) b := by
    unfold mass Prob.imageMass
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : P g
    · obtain ⟨i,hi⟩ := (he g).mp h
      rw [if_pos h, sum_eq_single i, if_pos hi]
      · intro j _ hj
        exact if_neg (fun hj' => hj (ha ((onTuple k g).injective (hj'.trans hi.symm))))
      · simp
    · rw [if_neg h]
      exact (sum_eq_zero (fun i _ => if_neg (fun hi => h ((he g).mpr ⟨i,hi⟩)))).symm
  have hc : 0 < (Fintype.card (Tuple V k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
  have hconst (r : ℝ) : r * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) =
      ∑ _ : A, r / (Fintype.card (Tuple V k) : ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [hconst,hconst,hsum]
  constructor
  · refine sum_le_sum fun i _ => (div_le_iff₀ hc).mpr ?_
    linarith only [(abs_le.mp (hp (a i) b)).1]
  · refine sum_le_sum fun i _ => (le_div_iff₀ hc).mpr ?_
    linarith only [(abs_le.mp (hp (a i) b)).2]

private def forget (h : Equiv.Perm V) (z : Tuple ↥(fixed h) k) : Tuple V k where
  toFun i := (z i).val
  inj' _ _ he := z.injective (Subtype.ext he)

private theorem fixed_event (p : Prob V) {δ : ℝ}
    (hp : ∀ z y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass z y - 1| ≤ δ)
    (h : Equiv.Perm V) (b : Tuple V k) :
    let s := (Fintype.card (Tuple ↥(fixed h) k) : ℝ) / Fintype.card (Tuple V k)
    (1-δ)*s ≤ mass p (fun g => ∀ i, turn h g (b i) = b i) ∧
      mass p (fun g => ∀ i, turn h g (b i) = b i) ≤ (1+δ)*s := by
  apply event_bounds p hp _ (forget h) b
  · intro z y he
    exact Function.Embedding.ext fun i => Subtype.ext
      (congrArg (fun a : Tuple V k => a i) he)
  intro g
  constructor
  · intro hg
    have hf (i : Fin k) : g.symm (b i) ∈ fixed h := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      apply g.injective
      rw [g.apply_symm_apply]
      exact hg i
    let z : Tuple ↥(fixed h) k :=
      ⟨fun i => ⟨g.symm (b i),hf i⟩,
        fun _ _ he => b.injective (g.symm.injective (congrArg Subtype.val he))⟩
    exact ⟨z,Function.Embedding.ext fun i => g.apply_symm_apply _⟩
  · rintro ⟨z,hz⟩ i
    have hi : g (z i).val = b i := congrArg (fun a : Tuple V k => a i) hz
    change g (h (g.symm (b i))) = b i
    rw [← hi,g.symm_apply_apply,(mem_filter.mp (z i).property).2]

private def pair (x y : V) (hxy : x ≠ y) : Tuple V 2 where
  toFun i := if i = 0 then x else y
  inj' := by
    intro i j he
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exact (hxy (by simpa only [hi,hj,↓reduceIte] using he)).elim
    · exact (hxy (by simpa only [hi,hj,↓reduceIte] using he.symm)).elim
    · omega

private theorem move_event (p : Prob V) (h : Equiv.Perm V) (hp : Mix p)
    (x y : V) (hxy : x ≠ y) :
    mass p (fun g => turn h g y = x) ≤
      (1 + (Fintype.card V : ℝ)^(-3 : ℝ)) *
        ((((fixed h)ᶜ).card : ℝ) / Fintype.card (Tuple V 2)) := by
  have hm (z : ↥(fixed h)ᶜ) : z.val ≠ h z.val := fun he =>
    mem_compl.mp z.property (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
  let a (z : ↥(fixed h)ᶜ) := pair z.val (h z.val) (hm z)
  have ha : Function.Injective a := fun _ _ he => Subtype.ext
    (congrArg (fun t : Tuple V 2 => t 0) he)
  have he (g : Equiv.Perm V) :
      turn h g y = x ↔ ∃ z, onTuple 2 g (a z) = pair y x hxy.symm := by
    change g (h (g.symm y)) = x ↔ _
    constructor
    · intro hv
      have hz : g.symm y ∉ fixed h := by
        intro hmem
        rw [(mem_filter.mp hmem).2,g.apply_symm_apply] at hv
        exact hxy hv.symm
      refine ⟨⟨g.symm y,mem_compl.mpr hz⟩,Function.Embedding.ext (fun i => ?_)⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact g.apply_symm_apply y
      · exact hv
    · rintro ⟨z,hz⟩
      have hy : g z.val = y := congrArg (fun t : Tuple V 2 => t 0) hz
      have hx : g (h z.val) = x := congrArg (fun t : Tuple V 2 => t 1) hz
      rw [← hy,g.symm_apply_apply,hx]
  have h' := (event_bounds p hp (fun g => turn h g y = x) a _ ha he).2
  rw [Fintype.card_coe] at h'
  exact h'

private theorem card_two (X : Type*) [Fintype X] :
    (Fintype.card (Tuple X 2) : ℝ) = ((Fintype.card X : ℝ)-1) * Fintype.card X := by
  rw [WordBall.label_card, Nat.descFactorial_succ, Nat.descFactorial_one]
  by_cases hx : 1 ≤ Fintype.card X
  · rw [Nat.cast_mul,Nat.cast_sub hx,Nat.cast_one]
  · simp [show Fintype.card X = 0 by omega]

private lemma two_ratio (n f : ℝ) (hn : 3 ≤ n) (hf : 0 ≤ f) (hle : f ≤ n) :
    (f-1)*f / ((n-1)*n) ≤ (f/n)^2 := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hle hf]

private lemma move_ratio (n m : ℝ) (hn : 3 ≤ n) (hm : 0 ≤ m) (hle : m ≤ n) :
    (1+n^(-3 : ℝ)) * (m / ((n-1)*n)) ≤ 2/n := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  have he : n^(-3 : ℝ) ≤ n⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ ≤ (1+n⁻¹) * (n / ((n-1)*n)) :=
      mul_le_mul (add_le_add le_rfl he) (div_le_div_of_nonneg_right hle (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by field_simp; linarith

/-- Marginal and joint fixed point probabilities, and a bound for moving
a specified point to a different specified point. -/
theorem one_conjugate (p : Prob V) (h : Equiv.Perm V)
    (hn : 3 ≤ Fintype.card V) (hp : Mix p) :
    let n := (Fintype.card V : ℝ)
    let s := ((fixed h).card : ℝ) / n
    (∀ x : V, (1-n^(-3 : ℝ))*s ≤ mass p (fun g => turn h g x = x) ∧
      mass p (fun g => turn h g x = x) ≤ (1+n^(-3 : ℝ))*s) ∧
    (∀ x y : V, x ≠ y → mass p (fun g => turn h g x = x ∧ turn h g y = y) ≤
      (1+n^(-3 : ℝ))*s^2) ∧
    (∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/n) := by
  intro n s
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · intro x
    have hp₁ := Eleven.relative_mono (by decide : 1 ≤ 2) (by omega : 2 ≤ Fintype.card V) hp
    have hm := fixed_event p hp₁ h (WordBall.single x)
    have he : (fun g => ∀ i, turn h g (WordBall.single x i) = WordBall.single x i) =
        (fun g => turn h g x = x) := by
      funext g
      exact propext ⟨fun h => h 0,fun h _ => h⟩
    simpa only [he,WordBall.label_card,Nat.descFactorial_one,Fintype.card_coe] using hm
  · intro x y hxy
    let b := pair x y hxy
    have hm := (fixed_event p hp h b).2
    have he : (fun g => ∀ i, turn h g (b i) = b i) =
        (fun g => turn h g x = x ∧ turn h g y = y) := by
      funext g
      apply propext
      refine ⟨fun hh => ⟨hh 0,hh 1⟩,?_⟩
      intro hh i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact hh.1
      · exact hh.2
    rw [he,card_two,card_two,Fintype.card_coe] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact two_ratio _ _ hn' (by positivity) (Nat.cast_le.mpr (card_le_univ _))
  · intro x y hxy
    have hm := move_event p h hp x y hxy
    rw [card_two] at hm
    exact hm.trans (move_ratio _ _ hn' (by positivity) (Nat.cast_le.mpr (card_le_univ _)))

end
end Fifteen


end

-- CommonPoints.lean
section

/-!
# Common fixed points of independent conjugates

The one-point probability is raised to the q-th power. The same is true
of the two-point probability. In the second moment the equal pairs of
points are treated separately.
-/
namespace Fifteen
open Finset Law
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem independent (p : Prob V) (q : ℕ) (P : Equiv.Perm V → Prop) :
    (∑ g : Fin q → Equiv.Perm V, if ∀ i, P (g i) then draw p g else 0) = (mass p P)^q := by
  let f (a : Equiv.Perm V) := if P a then p.w a else 0
  have h : (mass p P)^q = ∏ _i : Fin q, ∑ a, f a := by
    rw [prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [h,Fintype.prod_sum (κ := fun _ : Fin q => Equiv.Perm V) (fun _ => f)]
  refine sum_congr rfl fun g _ => ?_
  unfold draw f
  rw [Fintype.prod_ite_zero]
  by_cases hg : ∀ i, P (g i) <;> simp only [hg,↓reduceIte]

private lemma indicator_card (s : Finset V) : (s.card:ℝ) =
    ∑ x : V, if x ∈ s then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp

theorem first_moment (p : Prob V) (h : Equiv.Perm V) (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * (common h g).card) =
      ∑ x, (mass p (fun a => turn h a x = x))^q := by
  simp_rw [indicator_card, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← independent]
  refine sum_congr rfl fun g _ => ?_
  by_cases hh : ∀ i, turn h (g i) x = x <;> simp [common,hh]

private lemma pair_card (s : Finset V) : (s.card:ℝ)^2 =
    ∑ x : V, ∑ y : V, if x ∈ s ∧ y ∈ s then (1:ℝ) else 0 := by
  rw [sq,indicator_card,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx,hy]

theorem second_moment (p : Prob V) (h : Equiv.Perm V) (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * ((common h g).card:ℝ)^2) =
      ∑ x, ∑ y, (mass p (fun a => turn h a x = x ∧ turn h a y = y))^q := by
  simp_rw [pair_card,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← independent]
  refine sum_congr rfl fun g _ => ?_
  have he : x ∈ common h g ∧ y ∈ common h g ↔
      ∀ i, turn h (g i) x = x ∧ turn h (g i) y = y := by
    simp [common,forall_and]
  by_cases hh : x ∈ common h g ∧ y ∈ common h g
  · rw [if_pos hh,if_pos (he.mp hh),mul_one]
  · rw [if_neg hh,if_neg (mt he.mpr hh),mul_zero]

end
end Fifteen



end

-- PowerError.lean
section

/-!
# Accumulation of the relative error

Bernoulli's inequality suffices for both sides. For the upper bound
multiply by (1-δ)^q and use (1-δ)(1+δ) ≤ 1.
-/
namespace Fifteen

theorem power_error (n q : ℕ) (hL : 100000000 ≤ Real.log n)
    (hq : (q:ℝ) ≤ Real.log n) :
    3 ≤ n ∧ 0 ≤ 1-(n:ℝ)^(-3:ℝ) ∧
    99/100 ≤ (1-(n:ℝ)^(-3:ℝ))^q ∧ (1+(n:ℝ)^(-3:ℝ))^q ≤ 101/100 := by
  have hn : (100:ℝ) ≤ n := by
    by_cases h0 : 0 < (n:ℝ)
    · linarith only [hL,Real.log_le_sub_one_of_pos h0]
    · linarith only [hL,Real.log_nonpos (Nat.cast_nonneg _) (by linarith only [h0] : (n:ℝ) ≤ 1)]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn]
  have hn3 : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith only [hn])
  let δ := (n:ℝ)^(-3:ℝ)
  have hd : 0 ≤ δ := (Real.rpow_pos_of_pos hn0 _).le
  have hd' : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith only [hn]) (by norm_num)
  have hsmall : (q:ℝ) * δ ≤ 1/1000 := by
    unfold δ
    rw [Real.rpow_neg hn0.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have hsq : 1000 ≤ (n:ℝ)^2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 2)
    rw [pow_succ]
    linarith only [hq,Real.log_le_sub_one_of_pos hn0,mul_le_mul_of_nonneg_right hsq hn0.le]
  have hlow : 999/1000 ≤ (1-δ)^q := by
    have hb := one_add_mul_le_pow (by linarith only [hd'] : -2 ≤ -δ) q
    rw [sub_eq_add_neg]
    linarith only [hb,hsmall]
  refine ⟨hn3,sub_nonneg.mpr hd',le_trans (by norm_num) hlow,?_⟩
  have hmul : (999/1000) * (1+δ)^q ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ (1+δ)^q)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hd') (by positivity))
      (by nlinarith only [sq_nonneg δ])
  change (1+δ)^q ≤ 101/100
  linarith only [hmul]

end Fifteen



end

-- CommonMoments.lean
section

/-!
# Estimates for the common fixed-point count

Only an upper bound is needed on the contribution of distinct pairs.
The inequality (f)₂/(n)₂ ≤ (f/n)^2 removes any loss from replacing
the exact ratio by the square of the one-point probability.
-/
namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem common_moments (p : Prob V) (h : Equiv.Perm V) (q : ℕ)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hq : (q:ℝ) ≤ Real.log (Fintype.card V)) (hp : Mix p) :
    let n := (Fintype.card V:ℝ)
    let s := ((fixed h).card:ℝ)/n
    let m := n*s^q
    (99/100)*m ≤ (∑ g : Fin q → Equiv.Perm V, draw p g * (common h g).card) ∧
    (∑ g : Fin q → Equiv.Perm V, draw p g * ((common h g).card:ℝ)^2) ≤
      (101/100)*(m+m^2) := by
  intro n s m
  obtain ⟨hn,hd,hl,hu⟩ := power_error _ q hL hq
  obtain ⟨h₁,h₂,_⟩ := one_conjugate p h hn hp
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlo (x : V) : (99/100)*s^q ≤ (mass p (fun a => turn h a x = x))^q := by
    refine (mul_le_mul_of_nonneg_right hl (pow_nonneg hs q)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hd hs) (h₁ x).1 q
  have hup (x : V) : (mass p (fun a => turn h a x = x))^q ≤ (101/100)*s^q := by
    refine (pow_le_pow_left₀ (mass_nn p _) (h₁ x).2 q).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg hs q)
  have hpair (x y : V) :
      (mass p (fun a => turn h a x = x ∧ turn h a y = y))^q ≤
        (if x = y then (101/100)*s^q else 0) + (101/100)*(s^q)^2 := by
    by_cases hxy : x = y
    · subst y
      simp only [and_self,↓reduceIte]
      exact (hup x).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hxy,zero_add]
      refine (pow_le_pow_left₀ (mass_nn p _) (h₂ x y hxy) q).trans ?_
      rw [mul_pow,← pow_mul, Nat.mul_comm 2 q, pow_mul]
      exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  constructor
  · rw [first_moment]
    refine le_trans ?_ (sum_le_sum (s := univ) fun x _ => hlo x)
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold m n
    exact (mul_left_comm _ _ _).le
  · rw [second_moment]
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hpair x y).trans_eq ?_
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
    unfold m n
    ring

end
end Fifteen



end

-- Returns.lean
section

/-!
# Fixed points created by a return

Expose a product from the right. If the tail fixes x, prepending a
factor cannot create a new fixed point at x outside the common fixed
set. If the tail moves x, the new factor must send its image back to x.
-/

namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def prepend {q : ℕ} (a : Equiv.Perm V) (g : Fin q → Equiv.Perm V) :
    Fin (q+1) → Equiv.Perm V := Fin.cons a g

omit [Fintype V] [DecidableEq V] in
private theorem word_prepend (h a : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    word h (prepend a g) = turn h a * word h g := by
  simp [word, prepend, List.ofFn_succ]

private theorem common_prepend (h a : Equiv.Perm V) {q : ℕ}
    (g : Fin q → Equiv.Perm V) (x : V) :
    x ∈ common h (prepend a g) ↔ turn h a x = x ∧ x ∈ common h g := by
  simp [common, prepend, Fin.forall_fin_succ]

theorem common_sub (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    common h g ⊆ fixed (word h g) := by
  induction q with
  | zero => simp [word,fixed]
  | succ q ih =>
    obtain ⟨⟨a,t⟩,rfl⟩ :=
      (Fin.consEquiv (fun _ : Fin (q+1) => Equiv.Perm V)).surjective g
    change common h (prepend a t) ⊆ fixed (word h (prepend a t))
    intro x hx
    obtain ⟨ha,ht⟩ := (common_prepend h a t x).mp hx
    have he := (mem_filter.mp (ih t ht)).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [word_prepend, Equiv.Perm.mul_apply, he, ha]⟩

private def extra (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) (x : V) : ℝ :=
  if word h g x = x ∧ x ∉ common h g then 1 else 0

private theorem sum_extra (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    ((fixed (word h g)).card : ℝ) - (common h g).card = ∑ x, extra h g x := by
  have he : fixed (word h g) \ common h g =
      univ.filter (fun x => word h g x = x ∧ x ∉ common h g) := by
    ext x
    simp [fixed]
  rw [← Nat.cast_sub (card_le_card (common_sub h g)), ← card_sdiff_of_subset (common_sub h g),
    he]
  simp only [extra, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem one_step (p : Prob V) (h : Equiv.Perm V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/(Fintype.card V : ℝ))
    {q : ℕ} (g : Fin q → Equiv.Perm V) (x : V) :
    (∑ a, p.w a * extra h (prepend a g) x) ≤ extra h g x + 2/(Fintype.card V : ℝ) := by
  by_cases he : word h g x = x
  · have hle (a : Equiv.Perm V) : extra h (prepend a g) x ≤ extra h g x := by
      by_cases ha : turn h a x = x
      · simp only [extra, word_prepend, Equiv.Perm.mul_apply, he, common_prepend,
          ha, true_and, le_rfl]
      · simp only [extra, word_prepend, Equiv.Perm.mul_apply, he, ha, false_and,
          ↓reduceIte, true_and]
        split <;> norm_num
    calc
      _ ≤ ∑ a, p.w a * extra h g x :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (p.nonneg a)
      _ ≤ _ := by
        rw [← sum_mul, p.total, one_mul]
        exact le_add_of_nonneg_right (by positivity)
  · have hzero : extra h g x = 0 := by simp [extra,he]
    rw [hzero, zero_add]
    refine le_trans ?_ (hret x (word h g x) (Ne.symm he))
    unfold mass
    apply sum_le_sum
    intro a _
    by_cases ha : turn h a (word h g x) = x
    · rw [if_pos ha]
      exact mul_le_of_le_one_right (p.nonneg a) (by unfold extra; split <;> norm_num)
    · simp [extra,word_prepend,Equiv.Perm.mul_apply,ha]

private theorem point_mean (p : Prob V) (h : Equiv.Perm V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/(Fintype.card V : ℝ))
    (q : ℕ) (x : V) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * extra h g x) ≤
      (q : ℝ) * (2/(Fintype.card V : ℝ)) := by
  induction q with
  | zero => simp [extra,common]
  | succ q ih =>
    let e := Fin.consEquiv (fun _ : Fin (q+1) => Equiv.Perm V)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    change (∑ g : Fin q → Equiv.Perm V, ∑ a, draw p (prepend a g) * extra h (prepend a g) x) ≤ _
    let c := 2/(Fintype.card V : ℝ)
    calc
      _ ≤ ∑ g : Fin q → Equiv.Perm V, draw p g * (extra h g x + c) := by
        refine sum_le_sum fun g _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_step p h hret g x) (draw_nn p g))
        rw [mul_sum]
        refine le_of_eq (sum_congr rfl fun a _ => ?_)
        have hd : draw p (prepend a g) = p.w a * draw p g := by
          simp [draw,prepend,Fin.prod_univ_succ]
        rw [hd]
        ac_rfl
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, draw_total, one_mul, Nat.cast_succ,
          add_mul]
        exact add_le_add ih le_rfl

theorem extra_mean (p : Prob V) (h : Equiv.Perm V) (hn : 3 ≤ Fintype.card V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/(Fintype.card V : ℝ))
    (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g *
      (((fixed (word h g)).card : ℝ) - (common h g).card)) ≤ 2*(q : ℝ) := by
  simp only [sum_extra, mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ => point_mean p h hret q x) ?_
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, mul_div_cancel₀ _ hp.ne', mul_comm]

end
end Fifteen


end

-- Concentration.lean
section

/-!
# A simultaneous estimate for the common and extra fixed points

Let Z count common fixed points and F count fixed points of the product.
The single nonnegative quantity (Z-m)^2 + m(F-Z) controls both tails.
-/
namespace Fifteen
open Finset
noncomputable section

private lemma outside_cost {z f m : ℝ} (hm : 0 ≤ m) (hz : z ≤ f)
    (h : ¬ (m/2 ≤ f ∧ f ≤ 2*m)) :
    m^2/4 ≤ (z-m)^2 + m*(f-z) := by
  by_cases hlow : m/2 ≤ f
  · have hh : 2*m < f := lt_of_not_ge (fun hf => h ⟨hlow,hf⟩)
    by_cases hmid : z ≤ 3*m/2
    · have he : m/2 ≤ f-z := by linarith only [hmid,hh]
      linarith only [sq_nonneg (z-m),sq_nonneg m,mul_le_mul_of_nonneg_left he hm]
    · have he : m/2 ≤ z-m := by linarith only [hmid]
      linarith only [pow_le_pow_left₀ (by positivity) he 2,
        mul_nonneg hm (sub_nonneg.mpr hz)]
  · have he : m/2 ≤ m-z := by linarith only [hlow,hz]
    linarith only [pow_le_pow_left₀ (by positivity) he 2,mul_nonneg hm (sub_nonneg.mpr hz)]

/-- Under the moment estimates at least three quarters of the probability
is on products with between m/2 and 2m fixed points. -/
theorem good_mass {A : Type*} [Fintype A] (w Z F : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (hf : ∀ a, Z a ≤ F a)
    (m q : ℝ) (hq : 0 ≤ q) (hm : 100*(q+1) ≤ m)
    (hl : (99/100)*m ≤ ∑ a, w a * Z a)
    (h₂ : (∑ a, w a * (Z a)^2) ≤ (101/100)*(m+m^2))
    (he : (∑ a, w a * (F a - Z a)) ≤ 2*q) :
    3/4 ≤ ∑ a, if m/2 ≤ F a ∧ F a ≤ 2*m then w a else 0 := by
  have hp : 0 < m := by linarith only [hm,hq]
  let score (a : A) := (Z a - m)^2 + m*(F a - Z a)
  have hs : (∑ a, w a * score a) ≤ m^2/16 := by
    have heq (a : A) : w a * score a = w a * (Z a)^2 - 2*m*(w a * Z a) +
        w a * m^2 + m*(w a*(F a - Z a)) := by unfold score; ring
    simp only [heq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,ht,one_mul]
    linarith only [h₂,mul_le_mul_of_nonneg_left hl hp.le,
      mul_le_mul_of_nonneg_left he hp.le,mul_le_mul_of_nonneg_left hm hp.le,
      hp,sq_nonneg m]
  have hpoint (a : A) : m^2/4 * w a ≤ w a * score a +
      m^2/4 * (if m/2 ≤ F a ∧ F a ≤ 2*m then w a else 0) := by
    split
    · have hnn : 0 ≤ score a := add_nonneg (sq_nonneg _)
        (mul_nonneg hp.le (sub_nonneg.mpr (hf a)))
      exact le_add_of_nonneg_left (mul_nonneg (hw a) hnn)
    · rename_i h
      rw [mul_zero,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (outside_cost hp.le (hf a) h) (hw a)
  have h := sum_le_sum (s := univ) fun a _ => hpoint a
  rw [sum_add_distrib,← mul_sum,← mul_sum,ht,mul_one] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < m^2/4)).mp
  linarith only [h,hs]

theorem choose_positive {A : Type*} [Fintype A] (w : A → ℝ) (P : A → Prop)
    [DecidablePred P] (h : (3/4:ℝ) ≤ ∑ a, if P a then w a else 0) :
    ∃ a, w a ≠ 0 ∧ P a := by
  by_contra! hn
  have hzero (a : A) : (if P a then w a else 0) = 0 := by
    by_cases ha : w a = 0
    · simp [ha]
    · exact if_neg (hn a ha)
  rw [sum_eq_zero (fun a _ => hzero a)] at h
  norm_num at h

end
end Fifteen



end

-- ReductionLength.lean
section

/-! # Choosing the number of factors in the support reduction -/

namespace Fifteen
open Real

private lemma positive {n : ℕ} (hL : 100000000 ≤ log n) : 0 < (n:ℝ) := by
  by_contra! hn
  linarith only [hL,log_nonpos (Nat.cast_nonneg n) (hn.trans zero_le_one)]

/-- Round up the number of factors needed to decrease the logarithm by
one hundredth. The last factor costs at most one further thousandth. -/
theorem reduction_length (n : ℕ) (s : ℝ) (hL : 100000000 ≤ Real.log n)
    (hs : (n:ℝ)^(-(1:ℝ)/1000) < s) (hu : s ≤ 49/100) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log n ∧
      (n:ℝ)^((989:ℝ)/1000) ≤ (n:ℝ)*s^q ∧
      (n:ℝ)*s^q ≤ (n:ℝ)^((99:ℝ)/100) := by
  have hn := positive hL
  have hs0 : 0 < s := (rpow_pos_of_pos hn _).trans hs
  have hlo : 1/2 ≤ -log s := by
    linarith only [hu,log_le_sub_one_of_pos hs0]
  have hhi : -log s ≤ log n/1000 := by
    rw [rpow_def_of_pos hn] at hs
    linarith only [(le_log_iff_exp_le hs0).mpr hs.le]
  have hd : 0 < -log s := by linarith only [hlo]
  have hp : 0 < (log n/100)/(-log s) := div_pos (by linarith only [hL]) hd
  let q := ⌈(log n/100)/(-log s)⌉₊
  have hq : (log n/100)/(-log s) ≤ (q:ℝ) := Nat.le_ceil _
  have hq0 : 0 < q := Nat.cast_pos.mp (hp.trans_le hq)
  have hl := (div_le_iff₀ hd).mp hq
  have hr : ((q:ℝ)-1)*(-log s) < log n/100 := by
    apply (lt_div_iff₀ hd).mp
    have hc : (q:ℝ) < (log n/100)/(-log s) + 1 := Nat.ceil_lt_add_one hp.le
    linarith only [hc]
  have he : (n:ℝ)*s^q = exp (log n + (q:ℝ)*log s) := by
    rw [exp_add,exp_nat_mul,exp_log hn,exp_log hs0]
  refine ⟨q,hq0,?_,?_,?_⟩
  · linarith only [hr,hhi,hL,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg q)]
  · rw [he,rpow_def_of_pos hn,exp_le_exp]
    linarith only [hr,hhi]
  · rw [he,rpow_def_of_pos hn,exp_le_exp]
    linarith only [hl]


private lemma double_le {n a b : ℝ} (hn : 0 < n)
    (h : 1 ≤ log n * (b-a)) : 2*n^a ≤ n^b := by
  rw [rpow_def_of_pos hn,rpow_def_of_pos hn]
  calc
    _ ≤ exp (log n * (b-a)) * exp (log n * a) :=
      mul_le_mul_of_nonneg_right (by linarith only [h,add_one_le_exp (log n*(b-a))])
        (exp_pos _).le
    _ = _ := by rw [← exp_add,mul_sub,sub_add_cancel]

theorem room (n q : ℕ) (m : ℝ) (hL : 100000000 ≤ Real.log n)
    (hq : (q:ℝ) ≤ Real.log n) (hm : (n:ℝ)^((989:ℝ)/1000) ≤ m)
    (hm' : m ≤ (n:ℝ)^((99:ℝ)/100)) :
    (n:ℝ)^((98:ℝ)/100) ≤ m/2 ∧ 2*m ≤ (n:ℝ)^((999:ℝ)/1000) ∧
      100*((q:ℝ)+1) ≤ m := by
  have hn := positive hL
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact (double_le hn (by linarith only [hL])).trans hm
  · exact (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 2)).trans
      (double_le hn (by linarith only [hL]))
  · calc
      _ = ((q:ℝ)+1)/2 * 200 := by ring
      _ ≤ exp (log n/2) * exp (log n*(489/1000)) :=
        mul_le_mul (by linarith only [hq,add_one_le_exp (log n/2)])
          (by linarith only [hL,add_one_le_exp (log n*(489/1000))])
          (by norm_num) (exp_pos _).le
      _ = (n:ℝ)^((989:ℝ)/1000) := by
        rw [← exp_add,rpow_def_of_pos hn]
        congr 1
        ring
      _ ≤ m := hm

end Fifteen



end

-- ReductionLaw.lean
section

/-!
# A positive probability of reducing the number of fixed points

We choose q before drawing any conjugators. The mean for the reference
uniform law is m = n (f/n)^q. For the given law the common fixed points
and the extra fixed points are controlled simultaneously.
-/
namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem typical (p : Prob V) (h : Equiv.Perm V) (q : ℕ)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hq : (q:ℝ) ≤ Real.log (Fintype.card V)) (hp : Mix p) :
    let n := (Fintype.card V:ℝ)
    let s := ((fixed h).card:ℝ)/n
    let m := n*s^q
    100*((q:ℝ)+1) ≤ m →
    3/4 ≤ ∑ g : Fin q → Equiv.Perm V,
      if m/2 ≤ ((fixed (word h g)).card:ℝ) ∧ ((fixed (word h g)).card:ℝ) ≤ 2*m
      then draw p g else 0 := by
  intro n s m hm
  have hn := (power_error _ q hL hq).1
  obtain ⟨hl,hu⟩ := common_moments p h q hL hq hp
  have he := extra_mean p h hn (one_conjugate p h hn hp).2.2 q
  exact good_mass (draw p) (fun g => ((common h g).card:ℝ))
    (fun g => ((fixed (word h g)).card:ℝ)) (draw_nn p) (draw_total p q)
    (fun g => Nat.cast_le.mpr (card_le_card (common_sub h g))) m q (Nat.cast_nonneg _) hm hl hu he

/-- The event in Lemma 15 has probability at least 3/4. -/
theorem reduction_probability (p : Prob V) (h : Equiv.Perm V)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hp : Mix p)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log (Fintype.card V) ∧
      3/4 ≤ ∑ g : Fin q → Equiv.Perm V,
        if (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed (word h g)).card:ℝ) ∧
          ((fixed (word h g)).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)
        then draw p g else 0 := by
  have hn := (power_error _ 0 hL (by push_cast; linarith only [hL])).1
  obtain ⟨hs,hu⟩ := fraction h hn hf hm
  obtain ⟨q,hq,hq',hl,hh⟩ := reduction_length _ _ hL hs hu
  obtain ⟨hlo,hhi,hbig⟩ := room _ q _ hL hq' hl hh
  refine ⟨q,hq,hq',(typical p h q hL hq' hp hbig).trans ?_⟩
  refine sum_le_sum fun g _ => ?_
  split
  · rename_i hgood
    exact (if_pos (And.intro (hlo.trans hgood.1) (hgood.2.trans hhi))).symm.le
  · split
    · exact draw_nn p g
    · exact le_rfl

end
end Fifteen



end

-- ConjugateProduct.lean
section

/-! # A product of conjugates with the desired number of fixed points -/
namespace WordBall
open Finset LowDegree BoundaryDecay Law Fifteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U : ℕ}

theorem lemma_fifteen_product (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U) (hp : Mix p)
    (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log (Fintype.card V) ∧
      ∃ g : Fin q → Equiv.Perm V, (∀ i, p.w (g i) ≠ 0 ∧ g i ∈ ball S U) ∧
        word h g ∈ ball S (3*U*q) ∧
        (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed (word h g)).card:ℝ) ∧
        ((fixed (word h g)).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) := by
  obtain ⟨q,hq,hq',he⟩ := reduction_probability p h hL hp hf hm
  let good (g : Fin q → Equiv.Perm V) :=
    (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed (word h g)).card:ℝ) ∧
    ((fixed (word h g)).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)
  let _ : DecidablePred good := fun g => by unfold good; infer_instance
  obtain ⟨g,hg,hgood⟩ := choose_positive (draw p) good he
  have hpos (i : Fin q) : p.w (g i) ≠ 0 := prod_ne_zero_iff.mp hg i (mem_univ _)
  have hw (i : Fin q) := hsup (g i) (hpos i)
  exact ⟨q,hq,hq',g,fun i => ⟨hpos i,hw i⟩,Fifteen.word_length hs hh g hw,hgood⟩

/-- Lemma 15. All q conjugators come from the support of the same law.
Each of the q factors has radius at most 3U. -/
theorem lemma_fifteen (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U)
    (hp : ∀ a b : Tuple V 2, |(Fintype.card (Tuple V 2):ℝ)*p.imageMass a b - 1| ≤
      (Fintype.card V:ℝ)^(-3:ℝ))
    (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ w ∈ ball S ⌊3*(U:ℝ)*Real.log (Fintype.card V)⌋₊,
      (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed w).card:ℝ) ∧
      ((fixed w).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) := by
  obtain ⟨q,_,hq,g,_,hw,hbounds⟩ := lemma_fifteen_product hs hL p hsup hp h hh hf hm
  refine ⟨word h g,ball_mono (Nat.le_floor ?_) hw,hbounds⟩
  push_cast
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end WordBall



end

-- AccuratePair.lean
section

/-! # Passing from an accurate law on D-tuples to relative error on pairs -/

namespace Fifteen
open Finset LowDegree Law Law.Prob

theorem mix_of_accurate {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (p : Prob V) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hd : Real.log (Fintype.card V) ≤ (D : ℝ)) (hn : D ≤ Fintype.card V)
    (hp : Accuracy.Accurate D p.w) : Mix p := by
  have hD : 2 ≤ D := by
    exact_mod_cast (show (2 : ℝ) ≤ D by linarith only [hL,hd])
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hD.trans hn
  have hN₀ : 0 < (Fintype.card V : ℝ) := by linarith only [hN]
  have hpair := ((accurate_iff p D).mp hp).mono hD hn
  have hc : (Fintype.card (Tuple V 2) : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    rw [WordBall.label_card]
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) 2
  intro a b
  let M : ℝ := Fintype.card (Tuple V 2)
  have hM : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  have he : |p.imageMass a b - M⁻¹| ≤ 2 * Real.exp (-10 * D) := by
    refine le_trans ?_ ((err_iff p 2 _).mp hpair a)
    exact single_le_sum (f := fun y => |p.imageMass a y - M⁻¹|)
      (fun _ _ => abs_nonneg _) (mem_univ b)
  calc
    _ = M * |p.imageMass a b - M⁻¹| := by
      have hh := abs_mul M (p.imageMass a b - M⁻¹)
      rw [abs_of_pos hM, mul_sub, mul_inv_cancel₀ hM.ne'] at hh
      exact hh
    _ ≤ (Fintype.card V : ℝ)^2 * ((Fintype.card V : ℝ) * Real.exp (-10 * D)) :=
      mul_le_mul hc (he.trans (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le))
        (abs_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hN₀,sq]
      conv_lhs => rw [← Real.exp_log hN₀]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hL,hd]

end Fifteen


end

-- LemmaFifteen.lean
section

/-!
# Using Lemma 15 with an accurate tuple law

WordBall.lemma_fifteen gives the fixed-point interval from mixing on pairs.
We can also start from the accurate law used in the growth argument.
The final corollary treats the two alternatives at the radius in Lemma 12.
-/
namespace WordBall
open Finset LowDegree BoundaryDecay Law Fifteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U R D j r : ℕ}

theorem lemma_fifteen_of_accurate (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U) (hur : U ≤ R)
    (hd : Real.log (Fintype.card V) ≤ (D:ℝ)) (hn : D ≤ Fintype.card V)
    (hp : Accuracy.Accurate D p.w) (h : Equiv.Perm V) (hh : h ∈ ball S R)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ w ∈ ball S ⌊3*(R:ℝ)*Real.log (Fintype.card V)⌋₊,
      (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed w).card:ℝ) ∧
      ((fixed w).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) :=
  lemma_fifteen hs hL p (fun g hg => ball_mono hur (hsup g hg))
    (mix_of_accurate p hL hd hn hp) h hh hf hm

/-- At the radius where Lemma 12 tests fixed points, either its growth
conclusion holds or we obtain a word in the fixed-point range of Lemma 15. -/
theorem lemma_twelve_or_reduction (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U)
    (hd : Real.log (Fintype.card V) ≤ (D:ℝ)) (hn : D ≤ Fintype.card V)
    (hp : Accuracy.Accurate D p.w)
    (hl : Real.log (Fintype.card V) ≤ (j:ℝ))
    (hu : (j:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)+1)
    (hr : 1 ≤ r) (hmix : StabilizerMixing S U j r) :
    let L := Real.log (Fintype.card V)
    let R := ⌊(U:ℝ)*L^12⌋₊
    (∀ h ∈ ball S R, h ≠ 1 →
      51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) →
    (j:ℝ)*L + (1/1000:ℝ)*j*Real.log j ≤ Real.log (ball S (10*U)).card ∨
    ∃ w ∈ ball S ⌊3*(R:ℝ)*L⌋₊,
      (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed w).card:ℝ) ∧
      ((fixed w).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) := by
  intro L R hm
  by_cases hcap : ∀ h ∈ ball S R, h ≠ 1 →
      ((fixed h).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)
  · exact Or.inl (lemma_twelve_from_eleven hs hL hl hu hr hmix hcap)
  · push Not at hcap
    obtain ⟨h,hh,hne,hf⟩ := hcap
    have hR : U ≤ R := by
      have h1 : 1 ≤ L := by unfold L; linarith only [hL]
      exact Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1))
    exact Or.inr (lemma_fifteen_of_accurate hs hL p hsup hR hd hn hp h hh hf (hm h hh hne))

end WordBall



end

-- GrowthBasics.lean
section

/-! Shared radius estimates for the three cases of Proposition 16. -/
namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section

def rad (W : ℕ) (L : ℝ) (a : ℕ) := W * ⌈L⌉₊ ^ a

variable {L : ℝ} {a b W R c : ℕ}

lemma large_ceil (hL : 100000000 ≤ L) : 100000000 ≤ ⌈L⌉₊ := by
  exact_mod_cast hL.trans (Nat.le_ceil L)

lemma rad_mono (W : ℕ) (hL : 100000000 ≤ L) (hab : a ≤ b) :
    rad W L a ≤ rad W L b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := large_ceil hL; omega) hab)

lemma rad_base (W a : ℕ) (hL : 100000000 ≤ L) : W ≤ rad W L a := by
  simpa only [rad,pow_zero,mul_one] using rad_mono W hL (Nat.zero_le a)

lemma rad_factor (W : ℕ) (hL : 100000000 ≤ L) (hc : c ≤ 100000000) (hab : a < b) :
    c * rad W L a ≤ rad W L b := by
  refine le_trans ?_ (rad_mono W hL (show a+1 ≤ b from hab))
  unfold rad
  rw [pow_succ,mul_comm c,← mul_assoc W]
  exact Nat.mul_le_mul_left _ (hc.trans (large_ceil hL))

lemma rad_real (W a b : ℕ) (hL : 100000000 ≤ L) :
    (rad W L a:ℝ) * L^b ≤ (rad W L (a+b):ℝ) := by
  unfold rad
  rw [pow_add,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [hL]) (Nat.le_ceil _) _) (by positivity)

lemma rad_floor (W a : ℕ) (hL : 100000000 ≤ L) :
    ⌊(rad W L a:ℝ)*L^12⌋₊ ≤ rad W L (a+12) := by
  exact Nat.floor_le_of_le (rad_real W a 12 hL)

lemma rad_product (W : ℕ) (hL : 100000000 ≤ L) :
    ⌊3*(rad W L 32:ℝ)*L⌋₊ ≤ rad W L 40 := by
  apply Nat.floor_le_of_le
  have h := rad_real W 32 1 hL
  rw [pow_one] at h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  exact_mod_cast rad_factor W hL (by decide : 3 ≤ 100000000) (by decide : 32+1 < 40)

lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log n) : 2 ≤ n := by
  by_contra! h
  have hu : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL, Real.log_nonpos (Nat.cast_nonneg n) hu]

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

lemma narrow (h : NoSmall S R) (hr : W ≤ R) : NoSmall S W :=
  fun g hg => h g (ball_mono (Nat.mul_le_mul_left 2 hr) hg)

lemma log_ball_mono (S : Finset (Equiv.Perm V)) (hr : W ≤ R) :
    Real.log (ball S W).card ≤ Real.log (ball S R).card :=
  Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S W⟩))
    (Nat.cast_le.mpr (card_le_card (ball_mono hr)))

lemma exp_mono (S : Finset (Equiv.Perm V)) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hr : W ≤ R) : exponent S W ≤ exponent S R :=
  div_le_div_of_nonneg_right (log_ball_mono S hr) (by linarith only [hL])

lemma stab_mono {j r : ℕ} (h : StabilizerMixing S W j r) (hr : W ≤ R) :
    StabilizerMixing S R j r := by
  obtain ⟨x,hx,u,hu,hf,hw⟩ := h
  exact ⟨x,hx.trans_le (Nat.mul_le_mul_left _ (card_le_card (image_mono _ (ball_mono (S:=S) hr)))),
    u,fun g hg => ball_mono (Nat.mul_le_mul_left 2 hr) (hu g hg),hf,hw⟩

end
end Sixteen



end

-- FirstMix.lean
section

/-!
# Reaching ordered tuples and conditioning in the first range

An accurate law gives a supported representative of every tuple image
after doubling the radius. For a stabilizer we first repeat the law of
Lemma 10 (1) enough times to apply the conditional estimate of Lemma 11.
-/

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten
namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W U D : ℕ} {σ : Prob V}

theorem reach_mass {R : ℕ} {u : Prob V} (hu : u.Supported S R)
    (hmin : ∀ x y : Tuple V D,
      1 / (2 * (Fintype.card (Tuple V D) : ℝ)) ≤ u.imageMass x y) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S R, ∀ i, g (p i) = q i := by
  intro p q
  have hc : 0 < (Fintype.card (Tuple V D) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hpos : 0 < u.imageMass p q := lt_of_lt_of_le (by positivity) (hmin p q)
  obtain ⟨g,hg,he⟩ : ∃ g ∈ ball S R, onTuple D g p = q := by
    by_contra! hnone
    apply hpos.ne'
    refine sum_eq_zero fun g _ => ?_
    split
    · rename_i he
      by_contra hg
      exact hnone g (hu g hg) he
    · exact rfl
  exact ⟨g,hg,fun i => congrArg (fun t : Tuple V D => t i) he⟩

theorem reach_accurate (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hd : 1 ≤ D)
    (hσ : σ.Supported S U) (hmix : Accuracy.Accurate D σ.w) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S (2*U), ∀ i, g (p i) = q i := by
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hlow : 16 ≤ Real.exp (10 * D) := calc
    _ = (4 : ℝ)^2 := by norm_num
    _ ≤ Real.exp (5 * D)^2 :=
      pow_le_pow_left₀ (by norm_num)
        (le_trans (by linarith only [hd']) (Real.add_one_le_exp _)) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have he : 2 * Real.exp (-10 * D) ≤ 1/8 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hlow]
  have herr : σ.Err D (1/8) := fun x f hf => (((accurate_iff σ D).mp hmix) x f hf).trans he
  obtain ⟨u,hu,hmin⟩ := Ten.mixing hs hσ herr
  exact reach_mass hu hmin

private theorem repeated_mean {k q : ℕ} (u : Prob V)
    (hn : 2 ≤ Fintype.card V)
    (hk : k ≤ Fintype.card V) (hq : 100 * Real.log (Fintype.card V) ≤ (q : ℝ))
    (he : u.Err k ((1/8 : ℝ)^q)) :
    meanTV u k ≤ (Fintype.card V : ℝ)^(-40 : ℝ) := by
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (1/8 : ℝ)^q ≤ (Fintype.card V : ℝ)^(-40 : ℝ) := calc
    _ ≤ Real.exp (-1/2)^q := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hn', Real.exp_le_exp]
      linarith only [hq,Nat.cast_nonneg (α := ℝ) q]
  have hb (z : Tuple V k) : Ten.dist u z ≤ (Fintype.card V : ℝ)^(-40 : ℝ) := by
    have hrow := (err_iff u k _).mp he z
    unfold Ten.dist imageMass
    linarith only [hrow,hpow,Real.rpow_pos_of_pos hn' (-40 : ℝ)]
  have hc : (Fintype.card (Tuple V k) : ℝ) ≠ 0 := by
    rw [label_card]
    exact (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)).ne'
  refine (av_mono hb).trans_eq ?_
  rw [av, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

private theorem repeat_radius {k q : ℕ} {L : ℝ} (hL : 100000000 ≤ L)
    (hk : (k : ℝ) ≤ 5 * L^4) (hq : q = ⌈100 * L⌉₊) (W U : ℕ) :
    ((2*q*(k*(q*(W+U))) : ℕ) : ℝ) ≤ 10^7 * ((W : ℝ)+U) * L^6 := by
  have h : 0 ≤ L := by linarith
  have hc : (q : ℝ) ≤ 101*L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100*L by positivity)).le.trans (by linarith)
  push_cast
  calc
    _ ≤ 2*(101*L)*(5*L^4*(101*L*((W : ℝ)+U))) := by gcongr
    _ = 102010 * ((W : ℝ)+U) * L^6 := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma first_two_le (n : ℕ) (hL : 100000000 ≤ Real.log (n:ℝ)) : 2 ≤ n := by
  by_contra! h
  have h1 : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) h1]

/-- Amplifying the first-range law before conditioning allows any prefix
with room for two additional points. -/
theorem first_stabilizer (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V)^4)
    (hD : D = ⌊(1-eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V)^20 ≤ F)
    (hF' : F ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hσ : σ.Supported S U) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    ∀ j : ℕ, j+2 ≤ k → ∃ R : ℕ,
      (R:ℝ) ≤ 10^7 * ((W:ℝ)+U) * Real.log (Fintype.card V)^6 ∧
      StabilizerMixing S R j 1 := by
  intro m k j hj
  have hn := first_two_le _ hL
  have ht : 2 ≤ exponent S W := by linarith only [hL,hT]
  obtain ⟨hm,hhalf,hmt,htn⟩ := sizes hs h hn ht m rfl
  have hcap : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hd : 2 ≤ D := by
    rw [hD]
    apply Nat.le_floor
    norm_num [eta]
    linarith only [hT,hL]
  have hd' : D ≤ Fintype.card V := by
    rw [hD]
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
    · norm_num [eta]
      linarith only [ht]
    · unfold eta
      linarith only [htn,ht]
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈100 * Real.log (Fintype.card V)⌉₊
  have hg : Good (chunk S W σ q) k (1/16) := by
    refine budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p,hp,herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1/8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  have hq : 100 * Real.log (Fintype.card V) ≤ (q : ℝ) := Nat.le_ceil _
  have hq1 : 1 ≤ q := by
    exact_mod_cast (show (1 : ℝ) ≤ q by linarith only [hL,hq])
  obtain ⟨u,he',hu,_⟩ := Law.Prob.amplify hs he (by norm_num) hp q hq1
  have hk : (k : ℝ) ≤ 5 * Real.log (Fintype.card V)^4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  refine ⟨_,repeat_radius (q := q) hL hk rfl W U,?_⟩
  apply stabilizer_mixing hs hu le_rfl (by simpa only [mul_one] using hj : j+2*1 ≤ k)
    (hkm.trans hm)
  simpa only [Nat.cast_one, mul_one] using repeated_mean u hn (hkm.trans hm) hq he'

end
end WordBall


end
