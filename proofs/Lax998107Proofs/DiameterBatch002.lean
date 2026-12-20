import Lax998107Proofs.DiameterBatch001
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

namespace Lax998107Proofs

-- BoundaryDecay.lean
section

/-!
## A boundary estimate for a single permutation
For a set S of size s at most one hundredth of the ambient size,
average 2^(-|wS \ S|) over the s-subsets. The result is at most (4/5)^s
when at most half the labels are fixed. This is the counting step in Lemma 8.
-/

open Finset
namespace BoundaryDecay
variable {α : Type*} [DecidableEq α]
def boundary (w : Equiv.Perm α) (S : Finset α) : Finset α := S.image w \ S
noncomputable def weight (w : Equiv.Perm α) (S : Finset α) : ℝ :=
  (1/2 : ℝ) ^ (boundary w S).card
def touch (w : Equiv.Perm α) (S : Finset α) : Finset α :=
  S.image w ∪ S.image w.symm

lemma weight_nonneg (w : Equiv.Perm α) (S : Finset α) : 0 ≤ weight w S := by
  unfold weight
  positivity

/-- Insertion can lose only the point which is inserted. -/
lemma loss (w : Equiv.Perm α) (S : Finset α) (z : α) :
    weight w (insert z S) ≤ 2 * weight w S := by
  have sub : boundary w S ⊆ insert z (boundary w (insert z S)) := by
    intro y hy
    obtain ⟨h,hs⟩ := mem_sdiff.mp hy
    by_cases he : y = z
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨image_mono w (subset_insert _ _) h,
      fun hh => (mem_insert.mp hh).elim he hs⟩))
  have hc := (card_le_card sub).trans (card_insert_le _ _)
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1) hc
  rw [pow_succ] at h
  unfold weight
  linarith only [h]

lemma untouched (w : Equiv.Perm α) (S : Finset α) (z : α) (hz : z ∉ touch w S) :
    boundary w (insert z S) = if w z = z then boundary w S else insert (w z) (boundary w S) := by
  have hx : z ∉ S.image w := fun h => hz (mem_union.mpr (.inl h))
  have hw : w z ∉ S := fun h => hz (mem_union.mpr (.inr
    (mem_image.mpr ⟨w z, h, w.symm_apply_apply z⟩)))
  unfold boundary
  rw [image_insert]
  ext y
  split
  · next h =>
    rw [h]
    simp only [mem_sdiff, mem_insert]
    by_cases h' : y = z
    · subst y; simp [hx]
    · simp [h']
  · next h =>
    simp only [mem_sdiff, mem_insert]
    by_cases h' : y = z
    · subst y; simp [hx, Ne.symm h]
    by_cases h'' : y = w z
    · subst y; simp [hw,h]
    simp [h',h'']

lemma per_point (w : Equiv.Perm α) (S : Finset α) (z : α) (hz : z ∉ S) :
    weight w (insert z S) ≤
      (1/2 + (if w z = z then 1/2 else 0) + (if z ∈ touch w S then 3/2 else 0)) *
      weight w S := by
  have hp := weight_nonneg w S
  by_cases hb : z ∈ touch w S
  · simp only [hb, ↓reduceIte]
    split <;> linarith only [hp, loss w S z]
  have hn : w z ∉ boundary w S := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact hz (w.injective he ▸ hx)
  unfold weight
  rw [untouched w S z hb]
  by_cases he : w z = z
  · simp only [hb, he, ↓reduceIte]
    exact le_of_eq (by ring)
  · simp only [hb, he, ↓reduceIte, card_insert_of_notMem hn, pow_succ]
    exact le_of_eq (by ring)

variable [Fintype α]
def fixed (w : Equiv.Perm α) := univ.filter (fun z => w z = z)

lemma one_step (w : Equiv.Perm α) (S : Finset α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * S.card ≤ Fintype.card α) :
    (∑ z ∈ univ \ S, weight w (insert z S)) ≤
      ((univ \ S).card : ℝ) * ((4/5) * weight w S) := by
  let L := univ \ S
  have hf : (L.filter fun z => w z = z).card ≤ (fixed w).card :=
    card_le_card (filter_subset_filter _ (subset_univ L))
  have ht : (L.filter fun z => z ∈ touch w S).card ≤ S.card + S.card := by
    have hs : (L.filter fun z => z ∈ touch w S) ⊆ touch w S :=
      fun _ h => (mem_filter.mp h).2
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hc : L.card = Fintype.card α - S.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have hnat : 5 * (L.filter fun z => w z = z).card +
      15 * (L.filter fun z => z ∈ touch w S).card ≤ 3 * L.card := by omega
  have hreal : 5 * ((L.filter fun z => w z = z).card : ℝ) +
      15 * ((L.filter fun z => z ∈ touch w S).card : ℝ) ≤ 3 * (L.card : ℝ) := by
    exact_mod_cast hnat
  have hh : (∑ z ∈ L, (1/2 + (if w z = z then 1/2 else 0) +
      (if z ∈ touch w S then 3/2 else 0) : ℝ)) ≤ L.card * (4/5 : ℝ) := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    linarith only [hreal]
  refine (sum_le_sum (s := L) fun z h => per_point w S z (mem_sdiff.mp h).2).trans ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (weight_nonneg w S)


/-- Average over actual subsets, with no conditional distributions.
The right hand side has the layer size so no division is needed. -/
theorem boundary_decay (w : Equiv.Perm α) (s : ℕ)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * s ≤ Fintype.card α) :
    (∑ S ∈ (univ : Finset α).powersetCard s, weight w S) ≤
      (((univ : Finset α).powersetCard s).card : ℝ) * (4/5)^s := by
  let U : Finset α := univ
  induction s with
  | zero => simp [weight, boundary]
  | succ s ih =>
    specialize ih (by omega)
    have count := DeletionStep.count_edges U s
    have hpos : 0 < ((s+1 : ℕ) : ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = ∑ S ∈ U.powersetCard (s+1), ∑ _z ∈ S, weight w S := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hs
        rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hs).2]
      _ = ∑ R ∈ U.powersetCard s, ∑ z ∈ U \ R, weight w (insert z R) :=
        DeletionStep.incidence U s (fun S _ => weight w S)
      _ ≤ ∑ R ∈ U.powersetCard s, ((U.card - s : ℕ) : ℝ) * (4/5 * weight w R) := by
        apply sum_le_sum
        intro R hr
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hr
        have h := one_step w R hfix (by omega)
        change ((∑ z ∈ U \ R, weight w (insert z R)) ≤
          ((U \ R).card : ℝ) * ((4/5) * weight w R)) at h
        rw [card_sdiff_of_subset hsub, hcard] at h
        exact h
      _ ≤ ((U.card - s : ℕ) : ℝ) * (4/5 * (((U.powersetCard s).card : ℝ) * (4/5)^s)) := by
        rw [← mul_sum, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
      _ = _ := by
        change _ = ((s+1 : ℕ) : ℝ) * (((U.powersetCard (s+1)).card : ℝ) * (4/5)^(s+1))
        rw [pow_succ, ← mul_assoc ((s+1 : ℕ) : ℝ), mul_comm ((s+1 : ℕ) : ℝ), count]
        ring

end BoundaryDecay


end

-- HighDegree.lean
section

/-!
# High-degree contraction by averaging over supersets

For a scalar field on m-subsets, the high-degree condition is orthogonality
to each indicator of containing a set of size less than d. The final theorem
sums the estimate over arbitrary finite coordinate sets, giving the squared
Euclidean or Frobenius norm bound for vector or matrix fields.
-/

namespace HighDegree
open Finset DeletionStep

variable {α : Type*} [DecidableEq α]

noncomputable def pairing (U : Finset α) (m : ℕ) (f g : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard m, f S * g S) / (U.powersetCard m).card

def contains (A S : Finset α) : ℝ := if A ⊆ S then 1 else 0

/-- Orthogonality to the spanning indicators of degree less than d. -/
def High (U : Finset α) (m d : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ A ⊆ U, A.card < d → pairing U m f (contains A) = 0

omit [DecidableEq α] in
theorem energy_nonneg (U : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    0 ≤ energy U m f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq α] in
theorem pairing_self (U : Finset α) (m : ℕ) (f : Finset α → ℝ) :
    pairing U m f f = energy U m f := by simp only [pairing, energy, sq]

omit [DecidableEq α] in
theorem pairing_sq_le (U : Finset α) (m : ℕ) (f g : Finset α → ℝ) :
    (pairing U m f g)^2 ≤ energy U m f * energy U m g := by
  unfold pairing energy
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

omit [DecidableEq α] in
private lemma layer_pos (U : Finset α) {m : ℕ} (hm : m ≤ U.card) :
    0 < ((U.powersetCard m).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr hm))

/-- Averaging over extensions is adjoint to averaging over deletions. -/
theorem adjoint (U : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    pairing U k (down U k f) g = pairing U (k+1) f (up (k+1) g) := by
  have h : (∑ R ∈ U.powersetCard k, extSum U f R * g R) =
      ∑ S ∈ U.powersetCard (k+1), f S * del g S := by
    unfold extSum del
    simp only [sum_mul, mul_sum]
    rw [incidence U k (fun S x => f S * g (S.erase x))]
    apply sum_congr rfl
    intro R _
    apply sum_congr rfl
    intro x hx
    rw [erase_insert (mem_sdiff.mp hx).2]
  have hd : ((U.card - k : ℕ) : ℝ) * (U.powersetCard k).card =
      ((k+1 : ℕ) : ℝ) * (U.powersetCard (k+1)).card := by
    rw [mul_comm, ← count_edges, mul_comm]
  unfold pairing down up
  simp only [div_mul_eq_mul_div, ← mul_div_assoc]
  have sumDiv (S : Finset (Finset α)) (v : Finset α → ℝ) (r : ℝ) :
      (∑ x ∈ S, v x / r) = (∑ x ∈ S, v x) / r := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sumDiv, sumDiv, div_div, div_div, h, hd]

/-- Deleting one point preserves the indicator, up to the fraction
of deletion choices not hitting A. -/
theorem del_contains (A S : Finset α) :
    del (contains A) S = ((S.card - A.card : ℕ) : ℝ) * contains A S := by
  by_cases hs : A ⊆ S
  · have hf : S.filter (fun x => A ⊆ S.erase x) = S \ A := by
      ext x
      rw [mem_filter, mem_sdiff]
      constructor
      · exact fun h => ⟨h.1, fun hx => notMem_erase _ _ (h.2 hx)⟩
      · rintro ⟨hx, hn⟩
        exact ⟨hx, fun y hy => mem_erase.mpr ⟨fun e => hn (e ▸ hy), hs hy⟩⟩
    unfold del contains
    rw [if_pos hs, mul_one, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one,
      card_sdiff_of_subset hs]
  · have hn (x : α) : ¬ A ⊆ S.erase x := fun h => hs (h.trans (erase_subset _ _))
    simp [del, contains, hn, hs]

theorem pairing_down_contains (U : Finset α) (k : ℕ) (f : Finset α → ℝ) (A : Finset α) :
    pairing U k (down U k f) (contains A) =
      (((k+1 - A.card : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ)) *
      pairing U (k+1) f (contains A) := by
  rw [adjoint]
  unfold pairing
  rw [← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  unfold up
  rw [del_contains, (mem_powersetCard.mp hS).2]
  ring

theorem High.down_step {U : Finset α} {k d : ℕ} {f : Finset α → ℝ}
    (h : High U (k+1) d f) : High U k d (down U k f) := by
  intro A ha hc
  rw [pairing_down_contains, h A ha hc, mul_zero]

/-- On its own layer the indicator of containing A is a point mass. -/
theorem pairing_point {U A : Finset α} {k : ℕ} (ha : A ∈ U.powersetCard k)
    (f : Finset α → ℝ) :
    pairing U k f (contains A) = f A / (U.powersetCard k).card := by
  unfold pairing
  rw [sum_eq_single_of_mem A ha]
  · simp [contains]
  · intro B hb hn
    have hn' : ¬ A ⊆ B := by
      intro h
      have hc : B.card ≤ A.card := by
        rw [(mem_powersetCard.mp hb).2, (mem_powersetCard.mp ha).2]
      exact hn (eq_of_subset_of_card_le h hc).symm
    simp [contains, hn']

theorem High.energy_zero {U : Finset α} {k d : ℕ} {f : Finset α → ℝ}
    (h : High U k d f) (hk : k < d) : energy U k f = 0 := by
  unfold energy
  have hv : ∀ A ∈ U.powersetCard k, f A ^ 2 = 0 := by
    intro A ha
    have hp := h A (mem_powersetCard.mp ha).1 (by rw [(mem_powersetCard.mp ha).2]; exact hk)
    have hn : 0 < ((U.powersetCard k).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨A, ha⟩)
    rw [pairing_point ha] at hp
    have hz := (div_eq_zero_iff.mp hp).resolve_right hn.ne'
    rw [hz, zero_pow (by decide : 2 ≠ 0)]
  rw [sum_eq_zero hv, zero_div]

/-- Equivalently, every sum over m-sets containing fewer than d given
points vanishes. The test does not require a choice of a basis. -/
theorem high_iff_zero_sum {U : Finset α} {m d : ℕ} (hm : m ≤ U.card)
    (f : Finset α → ℝ) :
    High U m d f ↔ ∀ A ⊆ U, A.card < d →
      (∑ S ∈ U.powersetCard m with A ⊆ S, f S) = 0 := by
  simp only [High, pairing, contains, mul_ite, mul_one, mul_zero, ← sum_filter,
    div_eq_zero_iff, (layer_pos U hm).ne', or_false]

/-- Positive part, allowing the induction to go below the degree cutoff. -/
noncomputable def factor (d j : ℕ) : ℝ := max (1 - (d : ℝ) / j) 0

theorem factor_nonneg (d j : ℕ) : 0 ≤ factor d j := le_max_right _ _

private lemma factor_eq {d j : ℕ} (hj : 0 < j) (hd : d ≤ j) :
    factor d j = 1 - (d : ℝ) / j :=
  max_eq_left (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hd)))

private lemma coeff {d k : ℕ} (hd : d ≤ k+1) :
    1 / ((k+2 : ℕ) : ℝ) + ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) * factor d (k+1)
      = factor d (k+2) := by
  have h₁ : 0 < ((k+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < ((k+2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [factor_eq (by omega) hd, factor_eq (by omega) (by omega), div_mul_eq_mul_div,
    ← add_div, mul_sub, mul_one, mul_div_cancel₀ _ h₁.ne']
  have he : 1 + (((k+1 : ℕ) : ℝ) - d) = ((k+2 : ℕ) : ℝ) - d := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [he, sub_div, div_self h₂.ne']

private lemma pullback {U : Finset α} {k : ℕ} {f : Finset α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : energy U (k+1) (up (k+1) (down U k f)) ≤ c * energy U k (down U k f)) :
    energy U k (down U k f) ≤ c * energy U (k+1) f := by
  let g := down U k f
  have hs := pairing_sq_le U (k+1) f (up (k+1) g)
  rw [← adjoint] at hs
  change (pairing U k g g)^2 ≤ _ at hs
  rw [pairing_self] at hs
  rcases (energy_nonneg U k g).eq_or_lt with hz | hp
  · change energy U k g ≤ _
    rw [← hz]
    exact mul_nonneg hc (energy_nonneg _ _ _)
  · apply (mul_le_mul_iff_left₀ hp).mp
    calc
      energy U k g * energy U k g = (energy U k g)^2 := (sq _).symm
      _ ≤ energy U (k+1) f * energy U (k+1) (up (k+1) g) := hs
      _ ≤ energy U (k+1) f * (c * energy U k g) :=
        mul_le_mul_of_nonneg_left hu (energy_nonneg _ _ _)
      _ = _ := by ring

private lemma pairing_down_one (U : Finset α) {k : ℕ} (hk : k+1 ≤ U.card)
    (g : Finset α → ℝ) :
    pairing U k (down U k (fun _ => 1)) g = pairing U k (fun _ => 1) g := by
  unfold pairing
  congr 1
  apply sum_congr rfl
  intro S hs
  have hm : 0 < ((U.card - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold down extSum
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (mem_powersetCard.mp hs).1,
    (mem_powersetCard.mp hs).2, div_self hm.ne']

-- For d = 0 we do not assume any orthogonality. At the bottom step
-- each singleton has just one deletion, so the energy is unchanged.
private lemma energy_up_one (U : Finset α) (hu : 1 ≤ U.card) (g : Finset α → ℝ) :
    energy U 1 (up 1 g) = energy U 0 g := by
  let gs := fun S => g S ^ 2
  calc
    _ = pairing U 1 (fun _ => 1) (up 1 gs) := by
      unfold energy pairing
      congr 1
      apply sum_congr rfl
      intro S hs
      obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      simp [up, del, gs]
    _ = pairing U 0 (down U 0 (fun _ => 1)) gs := (adjoint U 0 _ _).symm
    _ = pairing U 0 (fun _ => 1) gs := pairing_down_one U hu _
    _ = _ := by simp only [pairing, energy, gs, one_mul]

/-- One high-degree contraction step on the actual subset layers. -/
theorem High.step {U : Finset α} {d : ℕ} (k : ℕ)
    (hk : k+1 ≤ U.card) {f : Finset α → ℝ} (h : High U (k+1) d f) :
    energy U k (down U k f) ≤ factor d (k+1) * energy U (k+1) f := by
  induction k generalizing f with
  | zero =>
      by_cases hd : d = 0
      · subst d
        apply pullback (factor_nonneg _ _)
        rw [show factor 0 (0+1) = 1 by simp [factor], one_mul]
        exact (energy_up_one U hk _).le
      · rw [h.down_step.energy_zero (by omega)]
        exact mul_nonneg (factor_nonneg _ _) (energy_nonneg _ _ _)
  | succ k ih =>
      by_cases hs : k+1 < d
      · rw [h.down_step.energy_zero hs]
        exact mul_nonneg (factor_nonneg _ _) (energy_nonneg _ _ _)
      have hlo : d ≤ k+1 := by omega
      let g := down U (k+1) f
      have hi := ih (by omega) h.down_step
      apply pullback (factor_nonneg _ _)
      calc
        energy U (k+2) (up (k+2) g)
          ≤ 1 / ((k+2 : ℕ) : ℝ) * energy U (k+1) g +
            ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) * energy U k (down U k g) :=
          deletion_recurrence U k hk g
        _ ≤ 1 / ((k+2 : ℕ) : ℝ) * energy U (k+1) g +
            ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) *
              (factor d (k+1) * energy U (k+1) g) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity)) _
        _ = _ := by rw [← mul_assoc, ← add_mul, coeff hlo]

/-- Direct uniform average of f over m-sets in U which contain A.
This formula has no reference to an ordering of the added points. -/
noncomputable def average (U : Finset α) (m : ℕ) (f : Finset α → ℝ)
    (A : Finset α) : ℝ :=
  let T := (U.powersetCard m).filter (fun S => A ⊆ S)
  (∑ S ∈ T, f S) / T.card

private lemma average_ratio (U : Finset α) {m : ℕ} (hm : m ≤ U.card)
    (f : Finset α → ℝ) (A : Finset α) :
    average U m f A = pairing U m f (contains A) / pairing U m (fun _ => 1) (contains A) := by
  unfold pairing
  rw [div_div_div_cancel_right₀ (layer_pos U hm).ne']
  simp only [contains, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- The direct average agrees with averaging first over a single extra point. -/
theorem average_next (U : Finset α) {k : ℕ} (hk : k+1 ≤ U.card)
    (f : Finset α → ℝ) {A : Finset α} (ha : A.card ≤ k) :
    average U (k+1) f A = average U k (down U k f) A := by
  have hc : 0 < (((k+1 - A.card : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [average_ratio U hk, average_ratio U (by omega : k ≤ U.card),
    ← pairing_down_one U hk (contains A), pairing_down_contains, pairing_down_contains,
    mul_div_mul_left _ _ hc.ne']

theorem average_point {U A : Finset α} {i : ℕ} (ha : A ∈ U.powersetCard i)
    (f : Finset α → ℝ) : average U i f A = f A := by
  have hi : i ≤ U.card := powersetCard_nonempty.mp ⟨A, ha⟩
  rw [average_ratio U hi, pairing_point ha, pairing_point ha,
    div_div_div_cancel_right₀ (layer_pos U hi).ne', div_one]

omit [DecidableEq α] in
private lemma energy_eq {U : Finset α} {i : ℕ} {f g : Finset α → ℝ}
    (h : ∀ S ∈ U.powersetCard i, f S = g S) : energy U i f = energy U i g := by
  unfold energy
  congr 1
  exact sum_congr rfl fun S hs => congrArg (fun x : ℝ => x^2) (h S hs)

/-- The test in degree r suffices to test all degrees up to r. -/
private lemma high_iff_layer_aux (U : Finset α) (r k : ℕ) (hk : r+k ≤ U.card)
    (f : Finset α → ℝ) :
    High U (r+k) (r+1) f ↔
      ∀ A ∈ U.powersetCard r, average U (r+k) f A = 0 := by
  constructor
  · intro h A ha
    rw [average_ratio U hk, h A (mem_powersetCard.mp ha).1 (by
      rw [(mem_powersetCard.mp ha).2]
      omega), zero_div]
  · intro hz
    induction k generalizing f with
    | zero =>
        intro B _ _
        unfold pairing
        have hv : ∀ A ∈ U.powersetCard r, f A * contains B A = 0 := by
          intro A ha
          have hA := hz A ha
          rw [Nat.add_zero, average_point ha] at hA
          rw [hA, zero_mul]
        rw [Nat.add_zero, sum_eq_zero hv, zero_div]
    | succ k ih =>
        have hr : High U (r+k) (r+1) (down U (r+k) f) := by
          apply ih (by omega)
          intro A ha
          have ha' : A.card ≤ r+k := by rw [(mem_powersetCard.mp ha).2]; omega
          rw [← average_next U (by omega : r+k+1 ≤ U.card) f ha']
          exact hz A ha
        intro B hb hB
        have hv := hr B hb hB
        rw [pairing_down_contains] at hv
        have hc : 0 < (((r+k+1 - B.card : ℕ) : ℝ) / ((r+k+1 : ℕ) : ℝ)) :=
          div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
        exact (mul_eq_zero.mp hv).resolve_left hc.ne'

/-- For d = r+1 ≤ m+1, high degree is equivalent to the vanishing
of all direct extension averages on the single layer of r-sets. -/
theorem high_iff_average_zero {U : Finset α} {r m : ℕ} (hr : r ≤ m) (hm : m ≤ U.card)
    (f : Finset α → ℝ) :
    High U m (r+1) f ↔ ∀ A ∈ U.powersetCard r, average U m f A = 0 := by
  have h := high_iff_layer_aux U r (m-r) (by omega) f
  rw [Nat.add_sub_of_le hr] at h
  exact h

private lemma factor_mono (d : ℕ) {j m : ℕ} (hj : 0 < j) (hle : j ≤ m) :
    factor d j ≤ factor d m := by
  apply max_le_max _ le_rfl
  exact sub_le_sub_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (Nat.cast_pos.mpr hj)
      (Nat.cast_le.mpr hle)) 1

/-- Retaining the exact one-step factors yields the product estimate. -/
theorem High.product_aux {U : Finset α} {d : ℕ} (i k : ℕ)
    (hm : i+k ≤ U.card) {f : Finset α → ℝ} (h : High U (i+k) d f) :
    energy U i (average U (i+k) f) ≤
      (∏ r ∈ range k, factor d (i+r+1)) * energy U (i+k) f := by
  induction k generalizing f with
  | zero =>
      simp only [range_zero, prod_empty, one_mul, Nat.add_zero]
      exact le_of_eq (energy_eq fun _ hS => average_point hS f)
  | succ k ih =>
      have hprev := ih (by omega) h.down_step
      have hstep := h.step (i+k) hm
      have hE : energy U i (average U (i+k+1) f) =
          energy U i (average U (i+k) (down U (i+k) f)) := by
        apply energy_eq
        intro S hs
        exact average_next U hm f (by rw [(mem_powersetCard.mp hs).2]; exact Nat.le_add_right i k)
      rw [prod_range_succ, mul_assoc]
      apply le_trans (le_of_eq hE)
      apply le_trans hprev
      exact mul_le_mul_of_nonneg_left hstep (prod_nonneg fun _ _ => factor_nonneg _ _)

/-- Squared norm of the direct average over m-sets containing an i-set. -/
theorem High.product {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) {f : Finset α → ℝ} (h : High U m d f) :
    energy U i (average U m f) ≤
      (∏ r ∈ range (m-i), factor d (i+r+1)) * energy U m f := by
  have he := Nat.add_sub_of_le hi
  have h' : High U (i+(m-i)) d f := by rw [he]; exact h
  have hv := h'.product_aux i (m-i) (by omega)
  rw [he] at hv
  exact hv

private lemma product_le_power (d i k m : ℕ) (hk : i+k ≤ m) :
    (∏ r ∈ range k, factor d (i+r+1)) ≤ factor d m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [prod_range_succ, pow_succ]
      exact mul_le_mul (ih (by omega)) (factor_mono d (by omega) hk)
        (factor_nonneg _ _) (pow_nonneg (factor_nonneg _ _) _)

/-- The positive-part estimate in the paper. If m = i the factor is 1,
including when d exceeds m. -/
theorem High.contraction {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) {f : Finset α → ℝ} (h : High U m d f) :
    energy U i (average U m f) ≤
      max (1 - (d : ℝ) / m) 0 ^ (m-i) * energy U m f := by
  apply le_trans (h.product hi hm)
  exact mul_le_mul_of_nonneg_right (product_le_power d i (m-i) m (by omega))
    (energy_nonneg _ _ _)

/-- Taking d = 0 gives the usual contraction with no vanishing assumption. -/
theorem contraction {U : Finset α} {i m : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) (f : Finset α → ℝ) :
    energy U i (average U m f) ≤ energy U m f := by
  have h : High U m 0 f := fun _ _ hc => (Nat.not_lt_zero _ hc).elim
  simpa using h.contraction hi hm

/-- The exact product bound also holds for vector and matrix fields. -/
theorem vector_product {ι : Type*} (I : Finset ι) {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) (F : ι → Finset α → ℝ)
    (h : ∀ a ∈ I, High U m d (F a)) :
    (∑ a ∈ I, energy U i (average U m (F a))) ≤
      (∏ r ∈ range (m-i), factor d (i+r+1)) * ∑ a ∈ I, energy U m (F a) := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => (h a ha).product hi hm

/-- Sum the scalar estimate over the coordinates of a vector or matrix. -/
theorem vector_contraction {ι : Type*} (I : Finset ι) {U : Finset α} {i m d : ℕ}
    (hi : i ≤ m) (hm : m ≤ U.card) (F : ι → Finset α → ℝ)
    (h : ∀ a ∈ I, High U m d (F a)) :
    (∑ a ∈ I, energy U i (average U m (F a))) ≤
      max (1 - (d : ℝ) / m) 0 ^ (m-i) * ∑ a ∈ I, energy U m (F a) := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => (h a ha).contraction hi hm

end HighDegree



end

-- CellMatrix.lean
section

/-!
## The matrix of a finite family of restriction classes

Each matrix entry is a sum over weighted pairs from the same class.
A permutation matrix appears as an equality of two output labels.
-/

open Finset
namespace PrefixMixing
variable {B : Type*} [Fintype B]

def form (M : B → B → ℝ) (v : B → ℝ) := ∑ i, ∑ j, M i j * (v i * v j)
def frobSq (M : B → B → ℝ) := ∑ i, ∑ j, M i j ^ 2

theorem form_sub (M N : B → B → ℝ) (v : B → ℝ) :
    form (M - N) v = form M v - form N v := by
  simp only [form, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem form_bound (M : B → B → ℝ) (v : B → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hM : frobSq M ≤ δ^2) : form M v ≤ δ * sq v := by
  have hcs := sum_mul_sq_le_sq_mul_sq ((univ : Finset B) ×ˢ (univ : Finset B))
    (fun p => M p.1 p.2) (fun p => v p.1 * v p.2)
  simp only [sum_product, mul_pow] at hcs
  have prod : (∑ i, ∑ j, v i ^ 2 * v j ^ 2) = (sq v)^2 := by
    rw [pow_two]
    simp only [sq,sum_mul_sum]
  rw [prod] at hcs
  apply le_of_sq_le_sq
  · rw [mul_pow]
    exact hcs.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  · exact mul_nonneg hδ (sum_nonneg fun _ _ => sq_nonneg _)

theorem form_sum {ι : Type*} [Fintype ι] (K : ι → B → B → ℝ) (v : B → ℝ) :
    form (fun i j => ∑ t, K t i j) v = ∑ t, form (K t) v := by
  simp only [form, sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem form_pair [DecidableEq B] (s t : Equiv.Perm B) (a : ℝ) (v : B → ℝ) :
    form (fun i j => if s i = t j then a else 0) v =
      a * (∑ z, v (s.symm z) * v (t.symm z)) := by
  unfold form
  have he (i j : B) : s i = t j ↔ t.symm (s i) = j := (t.symm_apply_eq).symm
  simp only [he, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← Equiv.sum_comp s (fun z => v (s.symm z) * v (t.symm z))]
  simp only [Equiv.symm_apply_apply, mul_sum]

variable {A G C : Type*} [Fintype G] [Fintype C] {W : Walk G A B}

namespace Cells
variable [DecidableEq B] (D : Cells W C) (s : G → Equiv.Perm B)

noncomputable def matrix (x : A) (i j : B) : ℝ :=
  ∑ t, ∑ g, ∑ h, if s g i = s h j then
    D.mass x t g * D.mass x t h / D.wt x t else 0

theorem energy_eq_form (x : A) (v : B → ℝ) :
    D.energy s x v = form (D.matrix s x) v := by
  rw [D.pairs_energy]
  unfold matrix
  simp only [form_sum, form_pair]

end Cells
end PrefixMixing


end

-- HarmonicWalk.lean
section

/-!
## Harmonic rows with a fixed ambient suffix type

A prefix is represented by its coordinates. The rows live on all functions
from the suffix index type into the label type. A row is zero on repeats
and on suffixes meeting the prefix.
-/

open Finset
namespace PrefixMixing

variable {α I J A G : Type*}

def postperm (I : Type*) (w : Equiv.Perm α) : Equiv.Perm (I → α) where
  toFun z i := w (z i)
  invFun z i := w.symm (z i)
  left_inv z := funext fun i => w.symm_apply_apply (z i)
  right_inv z := funext fun i => w.apply_symm_apply (z i)

def valid (x : J → α) (z : I → α) : Prop :=
  Function.Injective z ∧ ∀ i j, z i ≠ x j

variable [DecidableEq I] [Fintype α]

def harmonic (X : A → J → α) (x : A) (f : (I → α) → ℝ) : Prop :=
  (∀ z, ¬ valid (X x) z → f z = 0) ∧
  (∀ z i, ∑ y, f (Function.update z i y) = 0)

lemma harmonic_zero (X : A → J → α) (x : A) :
    harmonic (I := I) X x 0 := by simp [harmonic]

variable [Fintype G]

theorem harmonic_step (W : Walk G A (I → α)) (X : A → J → α) (w : G → Equiv.Perm α)
    (hp : ∀ g x j, X (W.p g x) j = w g (X x j))
    (hs : ∀ g z, W.s g z = postperm I (w g) z)
    (f : A → (I → α) → ℝ) (hf : Walk.GoodTest (harmonic X) f) :
    Walk.GoodTest (harmonic X) (W.step f) := by
  intro x
  constructor
  · intro z hv
    unfold Walk.step
    apply sum_eq_zero
    intro g _
    have hbad : ¬ valid (X (W.p g x)) (W.s g z) := by
      rw [hs]
      intro h
      apply hv
      constructor
      · intro i j hij
        exact h.1 (show w g (z i) = w g (z j) by rw [hij])
      · intro i j he
        apply h.2 i j
        rw [hp, ← he]
        rfl
    rw [(hf _).1 _ hbad, mul_zero]
  · intro z i
    unfold Walk.step
    rw [sum_comm]
    apply sum_eq_zero
    intro g _
    rw [← mul_sum]
    have hu (y : α) : W.s g (Function.update z i y) =
        Function.update (W.s g z) i (w g y) := by
      rw [hs, hs]
      funext j
      change w g ((Function.update z i y) j) =
        Function.update (fun k => w g (z k)) i (w g y) j
      by_cases h : j = i <;> simp [h]
    simp only [hu]
    rw [Equiv.sum_comp (w g) (fun a => f (W.p g x) (Function.update (W.s g z) i a)),
      (hf _).2, mul_zero]

end PrefixMixing


end

-- CenteredWalk.lean
section

/-!
# Subtracting the uniform relabelling average

For any finite group action, the uniform average is a projection. The
argument works even for fields with many orbits. The orthogonal
complement of the invariant vectors consists of mean-zero vectors, so
an estimate on all mean-zero vectors is sufficient on the tuple layer.
-/

namespace LowDegree
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {V X G : Type*}

def uniformWeight (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹

def centeredWeight [Fintype G] (w : G → ℝ) (g : G) : ℝ :=
  w g - uniformWeight G g

theorem uniformWeight_sum [Fintype G] [Nonempty G] :
    (∑ g : G, uniformWeight G g) = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

variable [Fintype G] [Fintype X]

theorem walk_sum (w : G → ℝ) (a : G → Equiv.Perm X) (f : Rows X) :
    walk w a f = ∑ g, w g • pull (a g) f := by
  ext x
  let ev : Rows X →ₗ[ℝ] ℝ :=
    { toFun := fun u => u x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change (∑ g, w g * f (a g x)) = ev (∑ g, w g • pull (a g) f)
  rw [map_sum]
  rfl

theorem pull_isometry (p : Equiv.Perm X) (f : Rows X) : ‖pull p f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp p (fun x => ‖f x‖ ^ 2)

theorem probability_contraction (w : G → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) : ‖walk w a f‖ ≤ ‖f‖ := by
  rw [walk_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ g, w g * ‖f‖ := by
      apply sum_congr rfl
      intro g _
      rw [norm_smul, pull_isometry, Real.norm_of_nonneg (hw g)]
    _ ≤ ‖f‖ := by rw [← sum_mul, hone, one_mul]

theorem walk_preserves_sum (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) :
    (∑ x, walk w a f x) = ∑ x, f x := by
  simp only [walk_apply]
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, hone, one_mul]

variable [Group G]

/-- Applying the uniform average and then relabelling fixes every value. -/
theorem uniform_invariant (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (f : Rows X) (k : G) (x : X) :
    walk (uniformWeight G) a f (a k x) = walk (uniformWeight G) a f x := by
  rw [walk_apply, walk_apply]
  apply Fintype.sum_equiv (Equiv.mulRight k)
  intro g
  change uniformWeight G g * f (a g (a k x)) = uniformWeight G (g*k) * f (a (g*k) x)
  rw [ha]
  rfl

theorem uniform_absorb (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (f : Rows X) : walk w a (walk (uniformWeight G) a f) = walk (uniformWeight G) a f := by
  ext x
  rw [walk_apply]
  simp only [uniform_invariant a ha, ← sum_mul, hone, one_mul]

theorem uniform_residual (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖f - walk (uniformWeight G) a f‖ ≤ ‖f‖ := by
  have hs : (walk (uniformWeight G) a).IsSymmetric := by
    apply walk_symmetric _ _ (Equiv.inv G) (fun _ => rfl)
    intro g x
    change a g⁻¹ (a g x) = x
    rw [← ha, inv_mul_cancel, ha1]
  have he := hs f (walk (uniformWeight G) a f)
  rw [uniform_absorb _ uniformWeight_sum a ha, real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, ← he]
  linarith only [sq_nonneg ‖walk (uniformWeight G) a f‖]

theorem centered_eq (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (f : Rows X) :
    walk (centeredWeight w) a f = walk w a (f - walk (uniformWeight G) a f) := by
  rw [map_sub, uniform_absorb _ hone a ha]
  ext x
  change (∑ g, (w g - uniformWeight G g) * f (a g x)) =
    (∑ g, w g * f (a g x)) - ∑ g, uniformWeight G g * f (a g x)
  simp only [sub_mul, sum_sub_distrib]

/-- Gives the unit bound for the target layer of the averaging lemma. -/
theorem centered_contraction (w : G → ℝ) (hw : ∀ g, 0 ≤ w g)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ‖f‖ := by
  rw [centered_eq _ hone a ha]
  exact (probability_contraction w hw hone a _).trans (uniform_residual a ha ha1 f)

/-- A bound on the original walk restricted to mean-zero vectors
controls the centered walk on the entire space. -/
theorem centered_of_mean_zero (w : G → ℝ)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows X, (∑ x, u x) = 0 → ‖walk w a u‖ ≤ ξ * ‖u‖)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ξ * ‖f‖ := by
  rw [centered_eq _ hone a ha]
  have h0 : (∑ x, (f - walk (uniformWeight G) a f) x) = 0 := by
    change (∑ x, (f x - walk (uniformWeight G) a f x)) = 0
    rw [sum_sub_distrib, walk_preserves_sum _ uniformWeight_sum, sub_self]
  exact (hmix _ h0).trans (mul_le_mul_of_nonneg_left (uniform_residual a ha ha1 f) hξ)

/-! ## The action of the full permutation group on tuples and fields -/

theorem onTuple_mul (D : ℕ) (g h : Equiv.Perm V) (z : Tuple V D) :
    onTuple D (g*h) z = onTuple D g (onTuple D h z) :=
  Function.Embedding.ext fun _ => rfl

theorem onTuple_one (D : ℕ) (z : Tuple V D) :
    onTuple D (1 : Equiv.Perm V) z = z :=
  Function.Embedding.ext fun _ => rfl

theorem onEntry_mul (i s : ℕ) (g h : Equiv.Perm V) (z : Entry V i s) :
    onEntry i s (g*h) z = onEntry i s g (onEntry i s h z) := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (g*h).toEmbedding =
      (z.1.val.map h.toEmbedding).map g.toEmbedding
    rw [map_map]
    rfl
  · exact Prod.ext (onTuple_mul s g h _) (onTuple_mul s g h _)

theorem onEntry_one (i s : ℕ) (z : Entry V i s) :
    onEntry i s (1 : Equiv.Perm V) z = z := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (1 : Equiv.Perm V).toEmbedding = z.1.val
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      exact (show y = x from h) ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  · exact Prod.ext (onTuple_one s _) (onTuple_one s _)

variable [Fintype V] [DecidableEq V]

theorem centered_field_contraction (i s : ℕ)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (f : Rows (Entry V i s)) :
    ‖walk (centeredWeight w) (onEntry i s) f‖ ≤ ‖f‖ :=
  centered_contraction w hw hone _ (onEntry_mul i s) (onEntry_one i s) f

theorem centered_tuple_contraction (D : ℕ)
    (w : Equiv.Perm V → ℝ) (hone : ∑ g, w g = 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖) (f : Rows (Tuple V D)) :
    ‖walk (centeredWeight w) (onTuple D) f‖ ≤ ξ * ‖f‖ :=
  centered_of_mean_zero w hone _ (onTuple_mul D) (onTuple_one D) hξ hmix f

/-- LowDegree.field_layer_bound for a symmetric probability law.
This version uses the original mean-zero hypothesis on ordered tuples. -/
theorem probability_layer_bound {t s D i m : ℕ}
    (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hB : ∀ x, walk (centeredWeight w) (onEntry i s) (B x) =
      B (walk (centeredWeight w) (onEntry m s) x))
    (hL : ∀ x, walk (centeredWeight w) (onEntry t s) (L x) =
      L (walk (centeredWeight w) (onEntry m s) x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (havg : ∀ x, ‖B x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖B x‖ ≤ β * ‖x‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (B f)‖ ≤ max ξ β * ‖f‖ := by
  have hw' (g : Equiv.Perm V) : centeredWeight w g⁻¹ = centeredWeight w g := by
    simp only [centeredWeight, uniformWeight, hinv]
  exact field_layer_bound hd hn (centeredWeight w) id (Equiv.inv _) hw'
    (fun g x => g.symm_apply_apply x) B L hB hL hξ
    (centered_tuple_contraction D w hone hξ hmix)
    (centered_field_contraction i s w hw hone) havg hhigh f

end
end LowDegree



end

-- LayerNorm.lean
section

/-!
# Counting and probability norms on layers of matrix fields

Rows uses counting measure on all triples (set, tuple, tuple).
DeletionStep.energy averages over the set coordinate. Their conversion
factor depends only on the number of sets in the layer.
-/
namespace LayerNorm
open LowDegree Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i m s t : ℕ}

/-- The size of the m-layer, as a real number. -/
def count (V : Type*) [Fintype V] (m : ℕ) : ℝ :=
  ((univ : Finset V).powersetCard m).card

/-- Convert a probability-normalized average to a map on counting spaces. -/
def scale (V : Type*) [Fintype V] (m i : ℕ) : ℝ :=
  Real.sqrt (count V m / count V i)

/-- The high-degree bound for the kernel of the average down to t-sets. -/
def beta (m i t : ℕ) : ℝ :=
  Real.sqrt (max (1 - ((t+1 : ℕ) : ℝ) / m) 0 ^ (m-i))

/-- A single matrix coordinate, extended by zero off the m-layer. -/
def field (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s) (S : Finset V) : ℝ :=
  if h : S.card = m then x (⟨S,h⟩,p) else 0

omit [Fintype V] [DecidableEq V] in
@[simp] theorem field_apply (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s)
    (S : Layer V m) : field x p S.val = x (S,p) := by
  unfold field
  rw [dif_pos S.property]

omit [DecidableEq V] in
theorem count_nonneg (V : Type*) [Fintype V] (m : ℕ) : 0 ≤ count V m := Nat.cast_nonneg _

omit [DecidableEq V] in
theorem count_pos (hm : m ≤ Fintype.card V) : 0 < count V m := by
  unfold count
  apply Nat.cast_pos.mpr
  rw [card_pos, powersetCard_nonempty, card_univ]
  exact hm

omit [DecidableEq V] in
theorem scale_sq (V : Type*) [Fintype V] (m i : ℕ) :
    (scale V m i)^2 = count V m / count V i :=
  Real.sq_sqrt (div_nonneg (count_nonneg _ _) (count_nonneg _ _))

theorem beta_sq (m i t : ℕ) :
    (beta m i t)^2 = max (1 - ((t+1 : ℕ) : ℝ) / m) 0 ^ (m-i) :=
  Real.sq_sqrt (pow_nonneg (le_max_right _ _) _)

theorem beta_nonneg (m i t : ℕ) : 0 ≤ beta m i t := Real.sqrt_nonneg _

/-- Truncating the layer used to detect low degree at m does not change
the norm bound. Both positive parts vanish when t ≥ m > 0. -/
theorem beta_min (m i t : ℕ) : beta m i (min m t) = beta m i t := by
  by_cases hm : m = 0
  · subst m
    simp [beta]
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz (r : ℕ) (hr : m ≤ r) : max (1 - ((r+1 : ℕ) : ℝ) / m) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr (by omega))))
  rcases le_total t m with ht | ht
  · rw [min_eq_right ht]
  · unfold beta
    rw [min_eq_left ht, hz m le_rfl, hz t ht]

omit [DecidableEq V] in
private lemma layer_sum (j : ℕ) (g : Layer V j → ℝ) (f : Finset V → ℝ)
    (h : ∀ S, g S = f S.val) :
    (∑ S, g S) = ∑ S ∈ (univ : Finset V).powersetCard j, f S := by
  refine sum_bij' (fun S _ => S.val) (fun S hS => ⟨S,(mem_powersetCard.mp hS).2⟩)
    (fun S _ => mem_powersetCard.mpr ⟨subset_univ _,S.property⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun S _ => h S)

omit [DecidableEq V] in
private lemma count_mul_energy (j : ℕ) (f : Finset V → ℝ) :
    count V j * DeletionStep.energy univ j f =
      ∑ S ∈ (univ : Finset V).powersetCard j, f S ^ 2 := by
  unfold count DeletionStep.energy
  by_cases hc : ((univ : Finset V).powersetCard j).card = 0
  · rw [card_eq_zero.mp hc]
    simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)

omit [DecidableEq V] in
/-- The norm calculation also allows a common scalar on the output. -/
theorem norm_formula (y : Rows (Entry V i s)) (a : ℝ)
    (F : Tuple V s × Tuple V s → Finset V → ℝ)
    (h : ∀ e : Entry V i s, y e = a * F e.2 e.1.val) :
    ‖y‖ ^ 2 = count V i * (a^2 * ∑ p, DeletionStep.energy univ i (F p)) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type, sum_comm]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_assoc, mul_comm _ (a^2), mul_assoc, count_mul_energy, mul_sum]
  apply layer_sum
  intro S
  rw [Real.inner_apply, h]
  ring

omit [DecidableEq V] in
/-- The exact conversion between the two norms, also on empty layers. -/
theorem norm_sq (x : Rows (Entry V m s)) :
    ‖x‖ ^ 2 = count V m * ∑ p, DeletionStep.energy univ m (field x p) := by
  have h := norm_formula x 1 (field x) (by
    rintro ⟨S,p⟩
    rw [one_mul]
    exact (field_apply x p S).symm)
  simpa only [one_pow, one_mul] using h

/-- Under this choice of scale both sides involve the size of the m-layer. -/
theorem average_norm_sq (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) :
    ‖B x‖ ^ 2 = count V m *
      ∑ p, DeletionStep.energy univ i (HighDegree.average univ m (field x p)) := by
  rw [norm_formula (B x) (scale V m i)
    (fun p => HighDegree.average univ m (field x p)) (hb x)]
  rw [scale_sq, ← mul_assoc, mul_div_cancel₀ _ (count_pos (hi.trans hm)).ne']

/-- This is the unrestricted averaging hypothesis of LowDegree.field_layer_bound. -/
theorem havg (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) : ‖B x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [average_norm_sq hi hm B hb x, norm_sq x]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact sum_le_sum fun p _ => HighDegree.contraction hi (by rw [card_univ]; exact hm) (field x p)

/-- Vanishing of the unscaled t-layer output is precisely the high-degree
test needed for each matrix coordinate. -/
theorem high_of_kernel (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) (p : Tuple V s × Tuple V s) :
    HighDegree.High univ m (t+1) (field x p) := by
  apply (HighDegree.high_iff_average_zero ht (by rw [card_univ]; exact hm) (field x p)).mpr
  intro S hS
  let e : Entry V t s := (⟨S,(mem_powersetCard.mp hS).2⟩,p)
  change HighDegree.average univ m (field x e.2) e.1.val = 0
  rw [← hl x e, hz]
  rfl

/-- The squared-norm estimate on the kernel implies the precise hypothesis
hhigh in LowDegree.field_layer_bound, with d = t+1. -/
theorem hhigh (hi : i ≤ m) (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) : ‖B x‖ ≤ beta m i t * ‖x‖ := by
  have hβ := beta_nonneg m i t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ (norm_nonneg _))).mp
  rw [average_norm_sq hi hm B hb x, mul_pow, beta_sq, norm_sq x, mul_left_comm _ (count V m)]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact HighDegree.vector_contraction univ hi (by rw [card_univ]; exact hm)
    (field x) (fun p _ => high_of_kernel hm ht L hl x hz p)

end
end LayerNorm



end

-- PatternDecay.lean
section

/-!
# Averaging the harmonic estimates over overlap patterns

For each ordered sample X let A be its underlying set. The free coordinates are
counted by |wA ∖ A|. The input and output position orderings can depend on the
entire sample. We first allow any fixed number of orderings of each set. A finite
bijection then gives the statement for uniformly sampled embeddings.
-/

open Finset BoundaryDecay HarmonicFill

namespace PatternDecay

abbrev Layer (α : Type*) [Fintype α] (s : ℕ) :=
  ↥((univ : Finset α).powersetCard s)

variable {α κ Ω O : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] [Fintype O]

omit [DecidableEq α] in
lemma layer_nonempty {s : ℕ} (h : s ≤ Fintype.card α) : Nonempty (Layer α s) := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (show s ≤ (univ : Finset α).card by simpa)
  exact ⟨⟨A,hA⟩⟩

omit [DecidableEq α] in
lemma layer_card {s : ℕ} (A : Layer α s) : A.val.card = s :=
  (mem_powersetCard.mp A.property).2

lemma boundary_le {s : ℕ} (w : Equiv.Perm α) (A : Layer α s) :
    (boundary w A.val).card ≤ s :=
  (card_le_card sdiff_subset).trans (card_image_le.trans (layer_card A).le)

/-- The number of orderings is constant, so the average of the scalar weights
is unchanged by attaching one of these orderings to every set. -/
theorem ordered_weight_le (w : Equiv.Perm α) (s : ℕ)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * s ≤ Fintype.card α) :
    (∑ p : Layer α s × O, weight w p.1.val) ≤
      (Fintype.card (Layer α s × O) : ℝ) * (4/5)^s := by
  have base : (∑ A : Layer α s, weight w A.val) ≤
      (Fintype.card (Layer α s) : ℝ) * (4/5)^s := by
    have h := boundary_decay w s hfix hsize
    rw [← sum_attach _ (weight w)] at h
    simpa only [Layer, Fintype.card_coe, univ_eq_attach] using h
  rw [Fintype.sum_prod_type_right]
  change (∑ _ : O, ∑ A : Layer α s, weight w A.val) ≤ _
  rw [sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card (Layer α s) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left base (by positivity)

abbrev Slots (κ : Type*) [Fintype κ] (k : ℕ) :=
  Fin (Fintype.card κ - k) ⊕ Fin k

/-- The estimate is invariant under a reindexing of the samples into a set
and an ordering. The final norm sums are over injective tuples. -/
theorem reindexed_decay [Nonempty O] (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    (e : Ω ≃ Layer α (Fintype.card κ) × O) (k : Ω → ℕ)
    (hk : ∀ a, k a = (boundary w (e a).1.val).card)
    (inp out : ∀ a, Slots κ (k a) ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ a, pattern (inp a) (out a) f x) / (Fintype.card Ω : ℝ)) ^ 2) ≤
      ((4/5 : ℝ)^Fintype.card κ)^2 * ∑ x : κ ↪ α, f x ^ 2 := by
  have hs : Nonempty (Layer α (Fintype.card κ)) := layer_nonempty (by omega)
  have hne : (univ : Finset Ω).Nonempty := by
    obtain ⟨A⟩ := hs
    exact ⟨e.symm (A, Classical.arbitrary O), mem_univ _⟩
  have hm (a : Ω) (_ : a ∈ (univ : Finset Ω)) : 3 * k a ≤ Fintype.card α - Fintype.card κ := by
    rw [hk]
    have h := boundary_le w (e a).1
    omega
  have hw : (∑ a, (1/2 : ℝ)^k a) ≤
      ((univ : Finset Ω).card : ℝ) * (4/5)^Fintype.card κ := by
    rw [card_univ, Fintype.card_congr e]
    refine le_trans ?_ (ordered_weight_le (O := O) w _ hfix hsize)
    rw [← e.sum_comp (fun p => weight w p.1.val)]
    exact le_of_eq (sum_congr rfl (fun a _ => by rw [hk]; rfl))
  have bound := averaged_patterns_sq_le hf hz univ hne k inp out hm _ hw
  rw [card_univ] at bound
  exact restrict_sq_le f (fun x => (∑ a, pattern (inp a) (out a) f x) /
    (Fintype.card Ω : ℝ)) _ hz bound

/-- Sample every s-set equally, with the same nonempty finite set of orderings
on each. In particular O can be the permutations of the positions. -/
theorem ordered_decay [Nonempty O] (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    (inp out : ∀ p : Layer α (Fintype.card κ) × O,
      Slots κ (boundary w p.1.val).card ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ p, pattern (inp p) (out p) f x) /
      (Fintype.card (Layer α (Fintype.card κ) × O) : ℝ)) ^ 2) ≤
      ((4/5 : ℝ)^Fintype.card κ)^2 * ∑ x : κ ↪ α, f x ^ 2 :=
  reindexed_decay w hfix hsize (Equiv.refl (Layer α (Fintype.card κ) × O))
    (fun p => (boundary w p.1.val).card) (fun _ => rfl) inp out hf hz

/-! ### Ordered tuples as an underlying set with an ordering -/

omit [DecidableEq α] [DecidableEq κ] in
noncomputable def enumerate (A : Layer α (Fintype.card κ)) : κ ≃ ↥A.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, layer_card])

noncomputable def orderedTuple (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    κ ↪ α where
  toFun i := (enumerate p.1 (p.2 i)).val
  inj' _ _ h := p.2.injective ((enumerate p.1).injective (Subtype.ext h))

def entries (a : κ ↪ α) : Finset α := univ.image a

omit [DecidableEq κ] in
lemma entries_ordered (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    entries (orderedTuple p) = p.1.val := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact (enumerate p.1 (p.2 i)).property
  · intro ha
    let b : ↥p.1.val := ⟨a,ha⟩
    refine mem_image.mpr ⟨p.2.symm ((enumerate p.1).symm b), mem_univ _, ?_⟩
    change (enumerate p.1 (p.2 (p.2.symm ((enumerate p.1).symm b)))).val = a
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [DecidableEq κ] in
lemma ordered_bijective :
    Function.Bijective (orderedTuple (κ := κ) (α := α)) := by
  constructor
  · rintro ⟨A,σ⟩ ⟨B,τ⟩ he
    have he' := congrArg entries he
    rw [entries_ordered, entries_ordered] at he'
    have hAB : A = B := Subtype.ext he'
    subst B
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply (enumerate A).injective
      exact Subtype.ext (congrArg (fun a : κ ↪ α => a i) he)
    rw [hστ]
  · intro a
    let A : Layer α (Fintype.card κ) := ⟨entries a, mem_powersetCard.mpr
      ⟨subset_univ _, (card_image_of_injective _ a.injective).trans card_univ⟩⟩
    let r : κ → ↥A.val := fun i => ⟨a i, mem_image_of_mem a (mem_univ i)⟩
    let t := (enumerate A).symm ∘ r
    have ht : Function.Injective t := by
      intro i j he
      exact a.injective (congrArg Subtype.val ((enumerate A).symm.injective he))
    let σ : Equiv.Perm κ := Equiv.ofBijective t ht.bijective_of_finite
    refine ⟨(A,σ), ?_⟩
    apply Function.Embedding.ext
    intro i
    change (enumerate A ((enumerate A).symm (r i))).val = a i
    rw [Equiv.apply_symm_apply]

noncomputable def tupleEquiv :
    (κ ↪ α) ≃ Layer α (Fintype.card κ) × Equiv.Perm κ :=
  (Equiv.ofBijective orderedTuple ordered_bijective).symm

omit [DecidableEq κ] in
lemma tupleEquiv_entries (a : κ ↪ α) :
    entries a = (tupleEquiv a).1.val := by
  have h : orderedTuple (tupleEquiv a) = a := tupleEquiv.symm_apply_apply a
  exact (congrArg entries h).symm.trans (entries_ordered _)

/-- The squared Euclidean norm of the uniform average over actual ordered
injective samples X is at most (4/5)^(2s) times the squared input norm.
For each X, the two position orderings may be chosen arbitrarily, as long as
the number of free entries is |wX ∖ X|. -/
theorem embedding_decay (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    (inp out : ∀ X : κ ↪ α, Slots κ (boundary w (entries X)).card ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ X, pattern (inp X) (out X) f x) /
      (Fintype.card (κ ↪ α) : ℝ)) ^ 2) ≤
      ((4/5 : ℝ)^Fintype.card κ)^2 * ∑ x : κ ↪ α, f x ^ 2 := by
  refine reindexed_decay w hfix hsize tupleEquiv
    (fun X => (boundary w (entries X)).card) ?_ inp out hf hz
  intro X
  rw [tupleEquiv_entries]

/-! ### Choosing the two orderings from the overlap -/

omit [Fintype α] in
private theorem order_prefix (X : κ ↪ α) {k : ℕ} (hk : k ≤ Fintype.card κ)
    {D : Finset α} (hD : D ⊆ entries X)
    (e : Fin (Fintype.card κ - k) ≃ ↥D) :
    ∃ p : Slots κ k ≃ κ, ∀ j, X (p (.inl j)) = (e j).val := by
  have ex (j : Fin (Fintype.card κ - k)) : ∃ i, X i = (e j).val := by
    obtain ⟨i, _, he⟩ := mem_image.mp (hD (e j).property)
    exact ⟨i,he⟩
  choose a ha using ex
  have ia : Function.Injective a := by
    intro i j he
    exact e.injective (Subtype.ext ((ha i).symm.trans ((congrArg X he).trans (ha j))))
  let C := (univ.image a)ᶜ
  have hc : C.card = k := by
    unfold C
    rw [card_compl, card_image_of_injective _ ia, card_univ, Fintype.card_fin]
    omega
  let b : Fin k ≃ ↥C := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hc])
  let p : Slots κ k → κ := Sum.elim a (fun j => (b j).val)
  have hne (i : Fin (Fintype.card κ - k)) (j : Fin k) : a i ≠ (b j).val := by
    intro h
    exact mem_compl.mp (b j).property (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have hp : Function.Bijective p := by
    apply (Fintype.bijective_iff_injective_and_card p).mpr
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (ia h)
      · exact False.elim (hne i j h)
      · exact False.elim (hne j i h.symm)
      · exact congrArg Sum.inr (b.injective (Subtype.ext h))
    · simp only [Slots, Fintype.card_sum, Fintype.card_fin]
      omega
  exact ⟨Equiv.ofBijective p hp,ha⟩

omit [Fintype α] in
/-- For X, order the shared labels first, in the same order in X and wX.
The remaining output labels all lie outside X. -/
theorem overlap_orderings (w : Equiv.Perm α) (X : κ ↪ α) :
    ∃ inp out : Slots κ (boundary w (entries X)).card ≃ κ,
      (∀ j, X (inp (.inl j)) = w (X (out (.inl j)))) ∧
      (∀ j, w (X (out (.inr j))) ∉ entries X) := by
  let Z : κ ↪ α := X.trans w.toEmbedding
  let D := entries Z ∩ entries X
  let k := (boundary w (entries X)).card
  have him : entries Z = (entries X).image w := by
    unfold entries
    rw [image_image]
    rfl
  have hc : k + D.card = Fintype.card κ := by
    unfold k boundary D
    rw [← him, card_sdiff_add_card_inter, entries, card_image_of_injective _ Z.injective, card_univ]
  have hk : k ≤ Fintype.card κ := by omega
  let e : Fin (Fintype.card κ - k) ≃ ↥D := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]; omega)
  obtain ⟨inp,hi⟩ := order_prefix X hk inter_subset_right e
  obtain ⟨out,ho⟩ := order_prefix Z hk inter_subset_left e
  refine ⟨inp,out,fun j => (hi j).trans (ho j).symm,?_⟩
  intro j hj
  have hm : Z (out (.inr j)) ∈ D :=
    mem_inter.mpr ⟨mem_image_of_mem Z (mem_univ _),hj⟩
  obtain ⟨i, he⟩ := e.surjective ⟨_,hm⟩
  have h : Z (out (.inl i)) = Z (out (.inr j)) := (ho i).trans (congrArg Subtype.val he)
  exact Sum.inl_ne_inr (out.injective (Z.injective h))

end PatternDecay

end

-- Conjugation.lean
section

/-!
# Averaging uniform conjugates on harmonic functions

After specifying the image of the input tuple, the still unknown output
positions are filled by a uniform ordered sample on the complement. We
prove both uniformity assertions by bijections of finite fibers.
-/

open Finset PatternDecay BoundaryDecay HarmonicFill

namespace Conjugation

/-- Any two fibers can be matched by a permutation of the sample space. -/
def Balanced {A B : Type*} (p : A → B) : Prop :=
  ∀ b c, ∃ e : Equiv.Perm A, ∀ a, p a = b ↔ p (e a) = c

theorem sum_balanced {A B : Type*} [Fintype A] [Fintype B] {p : A → B}
    (hp : Balanced p) (f : B → ℝ) :
    (∑ a, f (p a)) = (Fintype.card A : ℝ) * ((∑ b, f b) / (Fintype.card B : ℝ)) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h => simp
  | inr h =>
    let b₀ := p (Classical.arbitrary A)
    let c := Fintype.card {a // p a = b₀}
    have card (b : B) : Fintype.card {a // p a = b} = c := by
      obtain ⟨e, he⟩ := hp b b₀
      exact Fintype.card_congr (e.subtypeEquiv he)
    have eq (g : B → ℝ) : (∑ a, g (p a)) = (c : ℝ) * ∑ b, g b := by
      rw [← Fintype.sum_fiberwise' p g, mul_sum]
      apply sum_congr rfl
      intro b _
      rw [sum_const, card_univ, nsmul_eq_mul, card b]
    have count := eq (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at count
    have hb : 0 < (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from ⟨b₀⟩)
    rw [eq, count, mul_assoc, ← mul_div_assoc, mul_comm (Fintype.card B : ℝ),
        mul_div_cancel_right₀ _ hb.ne']

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def imageTuple (x : κ ↪ α) (h : Equiv.Perm α) : κ ↪ α := x.trans h.toEmbedding

omit [DecidableEq α] [DecidableEq κ] in
theorem image_balanced (x : κ ↪ α) : Balanced (imageTuple x) := by
  intro X Y
  obtain ⟨p,hp⟩ := ExtendTuples.extend X Y
  let e : Equiv.Perm (Equiv.Perm α) :=
    { toFun := fun h => h.trans p
      invFun := fun h => h.trans p.symm
      left_inv := by intro h; ext; simp
      right_inv := by intro h; ext; simp }
  refine ⟨e, fun h => ?_⟩
  constructor
  · intro he
    apply Function.Embedding.ext
    intro i
    change p (imageTuple x h i) = Y i
    rw [he, hp]
  · intro he
    apply Function.Embedding.ext
    intro i
    apply p.injective
    rw [hp]
    exact congrArg (fun z : κ ↪ α => z i) he

abbrev Fiber (x X : κ ↪ α) := {h : Equiv.Perm α // imageTuple x h = X}

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
lemma fiber_apply {x X : κ ↪ α} (h : Fiber x X) (i : κ) : h.val (x i) = X i :=
  congrArg (fun y : κ ↪ α => y i) h.property

/-- If p fixes the input tuple, h ↦ h ∘ p⁻¹ preserves the constraint hx = X. -/
def rightChange (x X : κ ↪ α) (p : Equiv.Perm α) (hp : ∀ i, p (x i) = x i) :
    Equiv.Perm (Fiber x X) where
  toFun h := ⟨p.symm.trans h.val, by
    apply Function.Embedding.ext
    intro i
    change h.val (p.symm (x i)) = X i
    rw [show p.symm (x i) = x i from p.symm_apply_eq.mpr (hp i).symm, fiber_apply]⟩
  invFun h := ⟨p.trans h.val, by
    apply Function.Embedding.ext
    intro i
    change h.val (p (x i)) = X i
    rw [hp, fiber_apply]⟩
  left_inv h := by apply Subtype.ext; ext; simp
  right_inv h := by apply Subtype.ext; ext; simp

section Free

variable {ι : Type*}

/-- Take inverse images of distinct labels outside X. Their inverse images
must lie outside the original tuple x. -/
def free (x X : κ ↪ α) (u : ι ↪ α) (hu : ∀ i, u i ∉ entries X) (h : Fiber x X) :
    ι ↪ ↥(entries x)ᶜ where
  toFun i := ⟨h.val.symm (u i), by
    apply mem_compl.mpr
    intro hm
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    apply hu i
    refine mem_image.mpr ⟨j,mem_univ _,?_⟩
    rw [← fiber_apply h j, hj, Equiv.apply_symm_apply]⟩
  inj' i j he := u.injective (h.val.symm.injective (congrArg Subtype.val he))

omit [DecidableEq κ] in
theorem free_balanced [Fintype ι] (x X : κ ↪ α) (u : ι ↪ α)
    (hu : ∀ i, u i ∉ entries X) : Balanced (free x X u hu) := by
  intro y z
  obtain ⟨p, hfix, hp⟩ := ExtendTuples.extend_away (entries x) y z
  let e := rightChange x X p (fun i => hfix _ (mem_image_of_mem x (mem_univ i)))
  refine ⟨e, fun h => ?_⟩
  have he (i : ι) : (free x X u hu (e h) i).val = p (free x X u hu h i).val := rfl
  constructor
  · intro eq
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [he, eq, hp]
  · intro eq
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    apply p.injective
    rw [← he, eq, hp]

end Free

def conjugate (w h : Equiv.Perm α) (x : κ ↪ α) : κ → α :=
  fun i => h.symm (w (h (x i)))

section Conditional
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

omit [DecidableEq κ] [DecidableEq J] in
/-- On the fiber hx = X the positions with images already in X are forced.
The other positions have the uniform distribution over injective fillings. -/
theorem fiber_sum (w : Equiv.Perm α) (x X : κ ↪ α) (inp out : J ⊕ ι ≃ κ)
    (hfixed : ∀ j, X (inp (.inl j)) = w (X (out (.inl j))))
    (hfree : ∀ i, w (X (out (.inr i))) ∉ entries X)
    {f : (κ → α) → ℝ} (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ h : Fiber x X, f (conjugate w h.val x)) =
      (Fintype.card (Fiber x X) : ℝ) * pattern inp out f x := by
  let u : ι ↪ α := ⟨fun i => w (X (out (.inr i))), fun _ _ h =>
    Sum.inr.inj (out.injective (X.injective (w.injective h)))⟩
  have hu : ∀ i, u i ∉ entries X := hfree
  let F (z : ι ↪ ↥(entries x)ᶜ) :=
    row out f (splitTuple inp α x).1 (fun i => (z i).val)
  rw [pattern_eq_average hz inp out x x.injective]
  refine Eq.trans ?_ (sum_balanced (free_balanced x X u hu) F)
  apply sum_congr rfl
  intro h _
  apply congrArg f
  apply (splitTuple out α).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change h.val.symm (w (h.val (x (out (.inl j))))) = x (inp (.inl j))
    rw [fiber_apply, ← hfixed, ← fiber_apply h (inp (.inl j)), Equiv.symm_apply_apply]
  · funext i
    change h.val.symm (w (h.val (x (out (.inr i))))) =
      h.val.symm (w (X (out (.inr i))))
    rw [fiber_apply]

end Conditional

noncomputable def conjugateMean (w : Equiv.Perm α) (f : (κ → α) → ℝ) (x : κ ↪ α) : ℝ :=
  (∑ h : Equiv.Perm α, f (conjugate w h x)) / (Fintype.card (Equiv.Perm α) : ℝ)

omit [DecidableEq κ] in
/-- The average over conjugates agrees entry by entry with the average of
the conditional pattern operators over uniformly sampled ordered tuples. -/
theorem mean_eq (w : Equiv.Perm α) (x : κ ↪ α)
    (inp out : ∀ X : κ ↪ α, Slots κ (boundary w (entries X)).card ≃ κ)
    (hord : ∀ X, (∀ j, X (inp X (.inl j)) = w (X (out X (.inl j)))) ∧
      (∀ j, w (X (out X (.inr j))) ∉ entries X))
    {f : (κ → α) → ℝ} (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    conjugateMean w f x =
    (∑ X, pattern (inp X) (out X) f x) / (Fintype.card (κ ↪ α) : ℝ) := by
  let G (X : κ ↪ α) := pattern (inp X) (out X) f x
  have hs : (∑ h : Equiv.Perm α, f (conjugate w h x)) = ∑ h, G (imageTuple x h) := by
    rw [← Fintype.sum_fiberwise (imageTuple x) (fun h => f (conjugate w h x)),
        ← Fintype.sum_fiberwise' (imageTuple x) G]
    apply sum_congr rfl
    intro X _
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact fiber_sum w x X (inp X) (out X) (hord X).1 (hord X).2 hz
  have hpos : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by positivity
  rw [conjugateMean, hs, sum_balanced (image_balanced x) G, mul_comm, mul_div_cancel_right₀ _ hpos]

/-- The squared Euclidean norm of the averaged conjugation operator on
zero-extended harmonic tests is at most ((4/5)^s)^2 times the input norm squared. -/
theorem conjugation_sq_le (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ x : κ ↪ α, (conjugateMean w f x) ^ 2) ≤
      ((4/5 : ℝ) ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  choose inp out hord using (overlap_orderings (κ := κ) w)
  refine le_trans ?_ (embedding_decay w hfix hsize inp out hf hz)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [mean_eq w x inp out hord hz]

/-- Replace one entry by any label unused in all other positions. -/
def replaceEntry (x : κ ↪ α) (i : κ) (a : ↥(available x i)) : κ ↪ α where
  toFun := Function.update x i a.val
  inj' := by
    have hne (j : κ) (hji : j ≠ i) : x j ≠ a.val := fun h =>
      mem_compl.mp a.property (mem_image.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩, h⟩)
    intro j k h
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · exact hk.symm
      · simp [hk, (hne k hk).symm] at h
    · by_cases hk : k = i
      · subst k
        simp [hj, hne j hj] at h
      · apply x.injective
        simpa [hj,hk] using h

/-- Coordinate sums on the space of injective ordered tuples. -/
def TupleHarmonic (f : (κ ↪ α) → ℝ) : Prop :=
  ∀ (x : κ ↪ α) (i : κ), ∑ a : ↥(available x i), f (replaceEntry x i a) = 0

noncomputable def zeroExtend (f : (κ ↪ α) → ℝ) (z : κ → α) : ℝ := by
  classical
  exact if h : Function.Injective z then f ⟨z,h⟩ else 0

omit [Fintype α] [DecidableEq κ] in
lemma extend_apply (f : (κ ↪ α) → ℝ) (x : κ ↪ α) : zeroExtend f x = f x := by
  simp [zeroExtend,x.injective]

omit [Fintype α] [DecidableEq κ] in
lemma extend_supported (f : (κ ↪ α) → ℝ) (z : κ → α) (h : zeroExtend f z ≠ 0) :
    Function.Injective z := by
  by_contra hn
  exact h (by simp [zeroExtend,hn])

lemma extend_harmonic {f : (κ ↪ α) → ℝ} (hf : TupleHarmonic f) :
    Harmonic (zeroExtend f) := by
  apply harmonic_of_available (extend_supported f)
  intro z hz i
  let x : κ ↪ α := ⟨z,hz⟩
  rw [← sum_attach _ (fun a => zeroExtend f (Function.update z i a))]
  refine Eq.trans ?_ (hf x i)
  rw [univ_eq_attach]
  apply sum_congr rfl
  intro a _
  exact extend_apply f (replaceEntry x i a)

/-- For the permutation matrix U of h⁻¹wh, (Uf)(x) is f evaluated at h⁻¹w⁻¹hx. -/
def conjugateInput (w h : Equiv.Perm α) (x : κ ↪ α) : κ ↪ α :=
  ((x.trans h.toEmbedding).trans w.symm.toEmbedding).trans h.symm.toEmbedding

noncomputable def avgAction (w : Equiv.Perm α) (f : (κ ↪ α) → ℝ) (x : κ ↪ α) : ℝ :=
  (∑ h : Equiv.Perm α, f (conjugateInput w h x)) / (Fintype.card (Equiv.Perm α) : ℝ)

theorem action_sq_le (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    {f : (κ ↪ α) → ℝ} (hf : TupleHarmonic f) :
    (∑ x, (avgAction w f x) ^ 2) ≤
      ((4/5 : ℝ) ^ Fintype.card κ) ^ 2 * ∑ x, f x ^ 2 := by
  have hsymm : fixed w.symm = fixed w := by
    ext a
    simp only [fixed, mem_filter, mem_univ, true_and, Equiv.symm_apply_eq]
    exact eq_comm
  have hmean (x : κ ↪ α) : conjugateMean w.symm (zeroExtend f) x = avgAction w f x := by
    unfold conjugateMean avgAction
    congr 1
    apply sum_congr rfl
    intro h _
    exact extend_apply f (conjugateInput w h x)
  have b := conjugation_sq_le w.symm (hsymm ▸ hfix) hsize (extend_harmonic hf)
    (extend_supported f)
  simpa only [hmean, extend_apply] using b

lemma size_bound (N s : ℕ) (hN : 10000 ≤ N) (hs : (s : ℝ) ≤ (N : ℝ)^((1 : ℝ)/50)) :
    100 * s ≤ N := by
  by_cases h : s < 100
  · omega
  have hpow : s ^ 50 ≤ N := by
    have ht := pow_le_pow_left₀ (by positivity) hs 50
    rw [show (1 : ℝ)/50 = ((50 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.rpow_inv_natCast_pow (by positivity) (by decide)] at ht
    exact_mod_cast ht
  calc
    100 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    _ = s^2 := (sq s).symm
    _ ≤ s^50 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ N := hpow

/-- Lemma 8. The Euclidean norm inequality for the uniform conjugation
average, with an explicit sufficient threshold N ≥ 10000. -/
theorem lemma8 (w : Equiv.Perm α)
    (hN : 10000 ≤ Fintype.card α)
    (hfix : 100 * (fixed w).card ≤ 49 * Fintype.card α)
    (hs : (Fintype.card κ : ℝ) ≤ (Fintype.card α : ℝ)^((1 : ℝ)/50))
    {f : (κ ↪ α) → ℝ} (hf : TupleHarmonic f) :
    Real.sqrt (∑ x, (avgAction w f x)^2) ≤
      Real.exp (-(Fintype.card κ : ℝ) / 8) * Real.sqrt (∑ x, f x^2) := by
  have b := action_sq_le w (by omega) (size_bound _ _ hN hs) hf
  have bound := Real.sqrt_le_sqrt b
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at bound
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [show -(Fintype.card κ : ℝ)/8 = (Fintype.card κ : ℝ) * (-1/8) by ring,
      Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  exact le_trans (by norm_num) (Real.add_one_le_exp (-1/8))


end Conjugation

end
