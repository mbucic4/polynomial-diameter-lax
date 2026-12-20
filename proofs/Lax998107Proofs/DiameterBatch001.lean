import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Lax998107Proofs

-- PrefixMixing.lean
section

/-!
# Averaging a test function on a prefix and a suffix

The two coordinates live in fixed finite types. In the paper the suffix
function is zero on tuples meeting the prefix. The predicate H can express
both this support constraint and the zero coordinate sums.

Theorems 'row_bound' and 'test_bound' concern the one-step estimate
and its iteration in Sections 6 and 7 respectively.
-/

open Finset

namespace PrefixMixing

variable {A B G C : Type*} [Fintype A] [Fintype B] [Fintype G] [Fintype C]

def sq (f : B → ℝ) : ℝ := ∑ z, (f z)^2

/-- A row is a convex average of pairings with vectors u c. If those vectors
have small mean square, the row contracts. Use the output row as test vector. -/
theorem row_bound (w : C → ℝ) (u v : C → B → ℝ) (out : B → ℝ) (r R : ℝ)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (hpair : sq out = ∑ c, w c * (∑ z, u c z * v c z))
    (hsmall : ∑ c, w c * sq (u c) ≤ r^2 * sq out)
    (hv : ∀ c, sq (v c) ≤ R^2) :
    sq out ≤ (r * R)^2 := by
  let a (c : C) := ∑ z, u c z * v c z
  have hmean : ∑ c, w c * a c = sq out := hpair.symm
  have hvar : 0 ≤ ∑ c, (w c * (a c)^2 - 2 * sq out * (w c * a c) + (sq out)^2 * w c) := by
    apply sum_nonneg
    intro c _
    convert mul_nonneg (hw c) (sq_nonneg (a c - sq out)) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hmean, hw1] at hvar
  have hsecond : ∑ c, w c * (a c)^2 ≤ r^2 * sq out * R^2 := by
    calc
      _ ≤ ∑ c, w c * sq (u c) * R^2 := by
        apply sum_le_sum
        intro c _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hw c)
        exact (sum_mul_sq_le_sq_mul_sq univ (u c) (v c)).trans
          (mul_le_mul_of_nonneg_left (hv c) (sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  by_contra! h
  have hp : 0 < sq out := lt_of_le_of_lt (sq_nonneg _) h
  nlinarith only [hvar, hsecond, mul_pos (sub_pos.mpr h) hp]

/-- Prefix moves must be permutations. No invertibility assumption is needed
on the suffix moves in the iteration itself. -/
structure Walk (G A B : Type*) [Fintype G] where
  w : G → ℝ
  nonneg : ∀ g, 0 ≤ w g
  total : ∑ g, w g = 1
  p : G → Equiv.Perm A
  s : G → B → B

namespace Walk

variable (W : Walk G A B)

def step (f : A → B → ℝ) (x : A) (z : B) : ℝ :=
  ∑ g, W.w g * f (W.p g x) (W.s g z)

def avg (e : A → ℝ) (x : A) : ℝ := ∑ g, W.w g * e (W.p g x)

omit [Fintype B] in
lemma sum_avg (e : A → ℝ) : ∑ x, W.avg e x = ∑ x, e x := by
  unfold avg
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, W.total, one_mul]

omit [Fintype A] [Fintype B] in
lemma step_le {f : A → B → ℝ} (hf : ∀ x z, |f x z| ≤ 1) (x : A) (z : B) :
    |W.step f x z| ≤ 1 := by
  calc
    _ ≤ ∑ g, |W.w g * f (W.p g x) (W.s g z)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, W.w g := by
      apply sum_le_sum
      intro g _
      rw [abs_mul, abs_of_nonneg (W.nonneg g)]
      exact mul_le_of_le_one_right (W.nonneg g) (hf _ _)
    _ = 1 := W.total

omit [Fintype A] [Fintype B] in
lemma diff_le {f h : A → B → ℝ} {e : A → ℝ}
    (hd : ∀ x z, |f x z - h x z| ≤ e x) (x : A) (z : B) :
    |W.step f x z - W.step h x z| ≤ W.avg e x := by
  unfold step avg
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g _
  rw [← mul_sub, abs_mul, abs_of_nonneg (W.nonneg g)]
  exact mul_le_mul_of_nonneg_left (hd _ _) (W.nonneg g)

variable (bad : A → Prop) [DecidablePred bad]

def err : ℕ → A → ℝ
  | 0 => fun _ => 0
  | q+1 => fun x => (if bad x then 1 else 0) + W.avg (err q) x

omit [Fintype A] [Fintype B] in
lemma err_nonneg (q : ℕ) (x : A) : 0 ≤ W.err bad q x := by
  induction q generalizing x with
  | zero => exact le_rfl
  | succ q ih =>
    rw [err]
    exact add_nonneg (by split <;> simp)
      (sum_nonneg fun g _ => mul_nonneg (W.nonneg g) (ih _))

omit [Fintype B] in
/-- The sum of the exceptional errors is exact and independent of the test. -/
theorem sum_err (q : ℕ) :
    ∑ x, W.err bad q x = (q : ℝ) * ∑ x : A, (if bad x then (1 : ℝ) else 0) := by
  induction q with
  | zero => simp [err]
  | succ q ih =>
    simp only [err, sum_add_distrib, W.sum_avg, ih, Nat.cast_succ]
    ring

variable (H : A → (B → ℝ) → Prop)

def GoodTest (f : A → B → ℝ) : Prop := ∀ x, H x (f x)

def cut (f : A → B → ℝ) (x : A) : B → ℝ :=
  if bad x then 0 else W.step f x

omit [Fintype A] [Fintype B] in
/-- Iterate the original average and the one with the exceptional rows
set to zero. The same error function works for every bounded input. -/
theorem compare (q : ℕ) {f : A → B → ℝ} (hf : ∀ x z, |f x z| ≤ 1) :
    (∀ x z, |(W.step^[q] f) x z| ≤ 1) ∧
    (∀ x z, |(W.step^[q] f) x z - ((W.cut bad)^[q] f) x z| ≤ W.err bad q x) := by
  induction q with
  | zero => exact ⟨hf, by simp [err]⟩
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨W.step_le ih.1, ?_⟩
    intro x z
    rw [err, cut]
    by_cases hx : bad x
    · simp only [hx, ↓reduceIte]
      simp only [Pi.zero_apply, sub_zero]
      exact (W.step_le ih.1 x z).trans (le_add_of_nonneg_right
        (sum_nonneg fun g _ => mul_nonneg (W.nonneg g) (W.err_nonneg bad q _)))
    · simp only [hx, ↓reduceIte, zero_add]
      exact W.diff_le ih.2 x z

omit [Fintype A] in
/-- The contraction is required only on the indicated test subspaces.
Both the prefix and the suffix types stay fixed throughout the induction. -/
theorem test_bound (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hz : ∀ x, H x 0)
    (hstep : ∀ f, GoodTest H f → GoodTest H (W.step f))
    (hcontract : ∀ (f : A → B → ℝ) (M : ℝ), GoodTest H f →
      (∀ y, sq (f y) ≤ M^2) → ∀ x, ¬ bad x → sq (W.step f x) ≤ (r * M)^2)
    (q : ℕ) {f : A → B → ℝ} (hf : GoodTest H f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, sq (f x) ≤ R^2)
    (x : A) (z : B) :
    |(W.step^[q] f) x z| ≤ W.err bad q x + r^q * R := by
  have aux (j : ℕ) : GoodTest H ((W.cut bad)^[j] f) ∧
      ∀ y, sq (((W.cut bad)^[j] f) y) ≤ (r^j * R)^2 := by
    induction j with
    | zero => simpa using And.intro hf hf2
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · intro y
        rw [cut]
        split
        · exact hz _
        · exact hstep _ ih.1 _
      · intro y
        rw [cut]
        split
        · simp only [sq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, sum_const_zero]
          exact sq_nonneg _
        · next hy =>
          rw [pow_succ' r j, mul_assoc]
          exact hcontract _ _ ih.1 ih.2 _ hy
  have hsq : (((W.cut bad)^[q] f) x z)^2 ≤ (r^q * R)^2 :=
    (single_le_sum (f := fun y => (((W.cut bad)^[q] f) x y)^2)
      (fun _ _ => sq_nonneg _) (mem_univ z)).trans ((aux q).2 x)
  have hnorm : |((W.cut bad)^[q] f) x z| ≤ r^q * R := by
    rw [← sq_abs] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  simpa only [sub_add_cancel] using
    (abs_add_le ((W.step^[q] f) x z - ((W.cut bad)^[q] f) x z)
      (((W.cut bad)^[q] f) x z)).trans (add_le_add ((W.compare bad q hf1).2 x z) hnorm)

end Walk

/-- Apply a pointwise majorant which depends only on the prefix. The cost of
changing the prefix marginal is half the ℓ¹ distance, even if the suffix
depends arbitrarily on the prefix. No positivity of individual row masses
is needed. -/
theorem prefix_transfer (p : A → B → ℝ) (u bound : A → ℝ) (F : A → B → ℝ)
    (hp : ∀ x z, 0 ≤ p x z) (hu : ∀ x, 0 ≤ u x)
    (hmass : (∑ x, ∑ z, p x z) = ∑ x, u x)
    (hb : ∀ x, 0 ≤ bound x) (h1 : ∀ x z, F x z ≤ 1)
    (hmaj : ∀ x z, F x z ≤ bound x) :
    (∑ x, ∑ z, p x z * F x z) ≤ (∑ x, u x * bound x) +
      (∑ x, |(∑ z, p x z) - u x|) / 2 := by
  let m (x : A) := ∑ z, p x z
  have per (x : A) : (∑ z, p x z * F x z) ≤ u x * bound x +
      (|m x - u x| + (m x - u x)) / 2 := by
    let t := min 1 (bound x)
    have h0 : 0 ≤ t := le_min zero_le_one (hb x)
    have hle : t ≤ 1 := min_le_left _ _
    calc
      _ ≤ m x * t := by
        unfold m
        rw [sum_mul]
        exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (le_min (h1 x z) (hmaj x z)) (hp x z)
      _ = u x * t + (m x - u x) * t := by ring
      _ ≤ _ := by
        apply add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (hu x))
        rcases le_total 0 (m x - u x) with h | h
        · rw [abs_of_nonneg h]
          linarith only [mul_le_of_le_one_right h hle]
        · rw [abs_of_nonpos h]
          linarith only [mul_nonpos_of_nonpos_of_nonneg h h0]
  have h := sum_le_sum (s := univ) fun x _ => per x
  have hzero : (∑ x, (m x - u x)) = 0 := by
    rw [sum_sub_distrib, show (∑ x, m x) = ∑ x, u x from hmass, sub_self]
  have sumDiv (a : A → ℝ) : (∑ x, a x / 2) = (∑ x, a x) / 2 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, sumDiv, sum_add_distrib, hzero, add_zero] at h
  exact h

/-- The combined estimate used to add a block of positions. Cell data consist of
weights w, output prefixes Y and the averaged action U on a row vector.
In the paper a cell is indexed by h, Q and the restriction class of a word.
One may pad each row's finite index set by zero-weight cells.

The initial distribution p can be arbitrary. The scalar c is the mass of
one prefix under the uniform distribution. The three terms on the right
are the prefix error, the cost of exceptional rows and the decaying term. -/
theorem Walk.mean_test_bound (W : Walk G A B) (bad : A → Prop) [DecidablePred bad]
    (H : A → (B → ℝ) → Prop) (hz : ∀ x, H x 0)
    (hstep : ∀ f, Walk.GoodTest H f → Walk.GoodTest H (W.step f))
    (w : A → C → ℝ) (Y : A → C → A) (U : A → (B → ℝ) → C → B → ℝ)
    (hw : ∀ x t, 0 ≤ w x t) (hw1 : ∀ x, ∑ t, w x t = 1)
    (hpair : ∀ x (f : A → B → ℝ) (v : B → ℝ),
      (∑ z, v z * W.step f x z) =
        ∑ t, w x t * (∑ z, U x v t z * f (Y x t) z))
    (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hsmall : ∀ x, ¬ bad x → ∀ v, H x v → ∑ t, w x t * sq (U x v t) ≤ r^2 * sq v)
    (q : ℕ) {f : A → B → ℝ} (hf : Walk.GoodTest H f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, sq (f x) ≤ R^2)
    (p : A → B → ℝ) (hp : ∀ x z, 0 ≤ p x z) (hprob : (∑ x, ∑ z, p x z) = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : A, c) = 1) :
    (∑ x, ∑ z, p x z * |(W.step^[q] f) x z|) ≤
      (∑ x, |(∑ z, p x z) - c|) / 2 +
      (q : ℝ) * (c * ∑ x : A, if bad x then (1 : ℝ) else 0) + r^q * R := by
  have contraction : ∀ (F : A → B → ℝ) (M : ℝ), Walk.GoodTest H F →
      (∀ y, sq (F y) ≤ M^2) → ∀ x, ¬ bad x → sq (W.step F x) ≤ (r * M)^2 := by
    intro F M hF hFM x hx
    apply row_bound (w x) (U x (W.step F x)) (fun t => F (Y x t)) _ r M (hw x) (hw1 x)
    · simpa only [sq, pow_two] using hpair x F (W.step F x)
    · exact hsmall x hx _ (hstep F hF x)
    · exact fun _ => hFM _
  have ht := W.test_bound bad H r R hr hR hz hstep contraction q hf hf1 hf2
  have transfer := prefix_transfer p (fun _ => c) (fun x => W.err bad q x + r^q * R)
    (fun x z => |(W.step^[q] f) x z|) hp (fun _ => hc) (hprob.trans hc1.symm)
    (fun x => add_nonneg (W.err_nonneg bad q x) (by positivity))
    (W.compare bad q hf1).1 ht
  have he : (∑ x, c * (W.err bad q x + r^q * R)) =
      (q : ℝ) * (c * ∑ x : A, if bad x then (1 : ℝ) else 0) + r^q * R := by
    simp only [mul_add, sum_add_distrib]
    rw [← mul_sum, W.sum_err, ← sum_mul, hc1]
    ring
  rw [he] at transfer
  exact transfer.trans_eq (by ring)

end PrefixMixing



end

-- DeletionStep.lean
section

/-!
# Comparing two deletions from a uniform set

The proof uses ordinary finite sums of real numbers.  A field with values in
a real coordinate space is handled by summing the scalar estimate over its
coordinates.  Throughout, the three consecutive set sizes are k, k+1 and k+2.
-/

namespace DeletionStep
open Finset

variable {α : Type*} [DecidableEq α]

/-- Sum over ordered pairs of distinct points. -/
def distinctSum (A : Finset α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A.erase x, f x * f y

theorem distinctSum_eq (A : Finset α) (f : α → ℝ) :
    distinctSum A f = (∑ x ∈ A, f x)^2 - ∑ x ∈ A, f x ^ 2 := by
  unfold distinctSum
  rw [sq, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum, ← sum_erase_add _ f hx]
  ring

/-- Sampling without replacement compared with independent samples.
The denominators are cleared to include sets of size zero or one. -/
theorem distinctSum_le (A : Finset α) (f : α → ℝ) :
    (A.card : ℝ) * distinctSum A f ≤ ((A.card : ℝ) - 1) * (∑ x ∈ A, f x)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [distinctSum_eq]
  linarith only [cs]

/-- The same bound for the inner product of two real vectors. -/
theorem vector_distinct_le {ι : Type*} (I : Finset ι) (A : Finset α) (f : α → ι → ℝ) :
    (A.card : ℝ) * (∑ x ∈ A, ∑ y ∈ A.erase x, ∑ i ∈ I, f x i * f y i) ≤
    ((A.card : ℝ) - 1) * ∑ i ∈ I, (∑ x ∈ A, f x i)^2 := by
  have h := sum_le_sum (s := I) fun i _ => distinctSum_le A (fun x => f x i)
  rw [← mul_sum, ← mul_sum] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  unfold distinctSum
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

/-- Count incidences by deleting a distinguished point, or by adjoining it. -/
theorem incidence (U : Finset α) (k : ℕ) (f : Finset α → α → ℝ) :
    (∑ S ∈ U.powersetCard (k+1), ∑ x ∈ S, f S x) =
      ∑ R ∈ U.powersetCard k, ∑ x ∈ U \ R, f (insert x R) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, x⟩ h
    rcases mem_sigma.mp h with ⟨hS, hx⟩
    rcases mem_powersetCard.mp hS with ⟨hs, hc⟩
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset x S).trans hs, ?_⟩,
      mem_sdiff.mpr ⟨hs hx, notMem_erase _ _⟩⟩
    change (S.erase x).card = k
    rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel]
  · rintro ⟨R, x⟩ h
    rcases mem_sigma.mp h with ⟨hR, hx⟩
    rcases mem_powersetCard.mp hR with ⟨hs, hc⟩
    rcases mem_sdiff.mp hx with ⟨hu, hn⟩
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu hs, ?_⟩, mem_insert_self _ _⟩
    change (insert x R).card = k+1
    rw [card_insert_of_notMem hn, hc]
  · rintro ⟨S,x⟩ h
    have hx : x ∈ S := (mem_sigma.mp h).2
    simp only [insert_erase hx]
  · rintro ⟨R,x⟩ h
    have hx : x ∉ R := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp only [erase_insert hx]
  · rintro ⟨S,x⟩ h
    have hx : x ∈ S := (mem_sigma.mp h).2
    simp only [insert_erase hx]

/-- Unnormalized deletion and extension sums. -/
def del (f : Finset α → ℝ) (S : Finset α) := ∑ x ∈ S, f (S.erase x)
def extSum (U : Finset α) (f : Finset α → ℝ) (R : Finset α) :=
  ∑ x ∈ U \ R, f (insert x R)

private lemma del_insert (f : Finset α → ℝ) {B : Finset α} {x : α} (hx : x ∉ B) :
    del f (insert x B) = f B + ∑ y ∈ B, f (insert x (B.erase y)) := by
  unfold del
  rw [sum_insert hx, erase_insert hx]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [erase_insert_of_ne (show x ≠ y from fun h => hx (h.symm ▸ hy))]

/-- Equal deletions contribute a diagonal term. Two different deletions
have a common remainder of size k and two different extension points. -/
theorem deletion_identity (U : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard (k+2), (del f S)^2) =
      ((U.card - (k+1) : ℕ) : ℝ) * (∑ B ∈ U.powersetCard (k+1), f B ^ 2) +
        ∑ R ∈ U.powersetCard k, distinctSum (U \ R) (fun x => f (insert x R)) := by
  let g := fun (B : Finset α) (y : α) => ∑ x ∈ U \ B, f B * f (insert x (B.erase y))
  calc
    _ = ∑ S ∈ U.powersetCard (k+2), ∑ x ∈ S, f (S.erase x) * del f S := by
      apply sum_congr rfl
      intro S _
      rw [← sum_mul, sq]
      rfl
    _ = ∑ B ∈ U.powersetCard (k+1), ∑ x ∈ U \ B,
          f ((insert x B).erase x) * del f (insert x B) :=
        incidence U (k+1) (fun S x => f (S.erase x) * del f S)
    _ = ∑ B ∈ U.powersetCard (k+1),
          (((U.card - (k+1) : ℕ) : ℝ) * (f B)^2 + ∑ y ∈ B, g B y) := by
      apply sum_congr rfl
      intro B hB
      have hc : (U \ B).card = U.card - (k+1) := by
        rw [card_sdiff_of_subset (mem_powersetCard.mp hB).1, (mem_powersetCard.mp hB).2]
      have hdiag : ((U.card - (k+1) : ℕ) : ℝ) * (f B)^2 =
          ∑ _x ∈ U \ B, f B ^ 2 := by rw [sum_const, hc, nsmul_eq_mul]
      unfold g
      rw [hdiag, sum_comm (s := B), ← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      have hn := (mem_sdiff.mp hx).2
      rw [erase_insert hn, del_insert f hn, mul_add, mul_sum, sq]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, incidence U k g]
      congr 1
      apply sum_congr rfl
      intro R _
      unfold distinctSum
      apply sum_congr rfl
      intro y hy
      unfold g
      rw [erase_insert (mem_sdiff.mp hy).2, sdiff_insert]

/-- The deletion estimate before dividing by the size of each layer. -/
theorem deletion_bound (U : Finset α) (k : ℕ) (hk : k+2 ≤ U.card)
    (f : Finset α → ℝ) :
    ((U.card - k : ℕ) : ℝ) * (∑ S ∈ U.powersetCard (k+2), (del f S)^2) ≤
      ((U.card - k : ℕ) : ℝ) * (((U.card - (k+1) : ℕ) : ℝ) *
        ∑ B ∈ U.powersetCard (k+1), f B ^ 2) +
      ((U.card - (k+1) : ℕ) : ℝ) * (∑ R ∈ U.powersetCard k, (extSum U f R)^2) := by
  rw [deletion_identity, mul_add]
  apply add_le_add_right
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro R hR
  have hc : (U \ R).card = U.card - k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hR).1, (mem_powersetCard.mp hR).2]
  have hq : ((U.card - k : ℕ) : ℝ) - 1 = ((U.card - (k+1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ U.card), Nat.cast_sub (by omega : k+1 ≤ U.card),
      Nat.cast_add, Nat.cast_one]
    ring
  have h := distinctSum_le (U \ R) (fun x => f (insert x R))
  rw [hc, hq] at h
  exact h

/-- Number of incidences between adjacent layers, counted in two ways. -/
theorem count_edges (U : Finset α) (k : ℕ) :
    ((U.powersetCard (k+1)).card : ℝ) * ((k+1 : ℕ) : ℝ) =
      ((U.powersetCard k).card : ℝ) * ((U.card - k : ℕ) : ℝ) := by
  have h := incidence U k (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  calc
    _ = ∑ S ∈ U.powersetCard (k+1), (S.card : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S hS => congrArg Nat.cast (mem_powersetCard.mp hS).2.symm
    _ = ∑ R ∈ U.powersetCard k, ((U \ R).card : ℝ) := h
    _ = _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro R hR
      rw [card_sdiff_of_subset (mem_powersetCard.mp hR).1, (mem_powersetCard.mp hR).2]

-- a, b, c are the layer sizes. The incidences have counts a*j=b*q and b*r=c*m.
private lemma normalize {a b c j r q m x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hj : 0 < j) (hm : 0 < m)
    (hab : a * j = b * q) (hbc : b * r = c * m)
    (h : m * x ≤ m * (q * y) + q * z) :
    x / j^2 / a ≤ 1 / j * (y / b) + r / j * (z / m^2 / c) := by
  have hx : m * a * j^2 * (x / j^2 / a) = m * x := by
    calc
      _ = m * (x / j^2 / a * a * j^2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hj.ne')]
  have hy : m * a * j^2 * (1 / j * (y / b)) = m * (q * y) := by
    calc
      _ = m * (a*j) * (1 / j * j) * (y / b) := by ring
      _ = m * (b*q) * 1 * (y / b) := by rw [hab, div_mul_cancel₀ _ hj.ne']
      _ = m * (q * (y / b * b)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hb.ne']
  have hz : m * a * j^2 * (r / j * (z / m^2 / c)) = q * z := by
    calc
      _ = m * (a*j) * (r / j * j) * (z / m^2 / c) := by ring
      _ = m * (b*q) * r * (z / m^2 / c) := by rw [hab, div_mul_cancel₀ _ hj.ne']
      _ = q * (b*r) * m * (z / m^2 / c) := by ring
      _ = q * (c*m) * m * (z / m^2 / c) := by rw [hbc]
      _ = q * (z / m^2 / c * c * m^2) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
  apply (mul_le_mul_iff_right₀ (show 0 < m * a * j^2 by positivity)).mp
  rw [mul_add, hx, hy, hz]
  exact h

/-- Mean squared norm on the layer of t-subsets of U. -/
noncomputable def energy (U : Finset α) (t : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard t, f S ^ 2) / (U.powersetCard t).card

/-- On the t-layer, average over all deletions of one element. -/
noncomputable def up (t : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ := del f S / t

/-- On the t-layer, average over all extensions by one element. -/
noncomputable def down (U : Finset α) (t : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  extSum U f S / (U.card - t : ℕ)

private lemma div_sum_sq {β : Type*} (S : Finset β) (f : β → ℝ) (r : ℝ) :
    (∑ x ∈ S, (f x / r)^2) = (∑ x ∈ S, f x^2) / r^2 := by
  simp only [div_pow]
  simp only [div_eq_mul_inv, sum_mul]

/-- Deletion recurrence, with j = k+2. All averages are uniform. -/
theorem deletion_recurrence (U : Finset α) (k : ℕ) (hk : k+2 ≤ U.card)
    (f : Finset α → ℝ) :
    energy U (k+2) (up (k+2) f) ≤
      1 / ((k+2 : ℕ) : ℝ) * energy U (k+1) f +
      ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) * energy U k (down U k f) := by
  have hp (t : ℕ) (ht : t ≤ U.card) : 0 < ((U.powersetCard t).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr ht))
  unfold energy up down
  rw [div_sum_sq, div_sum_sq]
  exact normalize (hp _ hk) (hp (k+1) (by omega)) (hp k (by omega))
    (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    (count_edges U (k+1)) (count_edges U k) (deletion_bound U k hk f)

/-- Coordinatewise version for any finite real vector or matrix field.
The sum over I is its squared Euclidean or Frobenius norm. -/
theorem vector_deletion_recurrence {ι : Type*} (I : Finset ι) (U : Finset α)
    (k : ℕ) (hk : k+2 ≤ U.card) (F : ι → Finset α → ℝ) :
    (∑ i ∈ I, energy U (k+2) (up (k+2) (F i))) ≤
      1 / ((k+2 : ℕ) : ℝ) * (∑ i ∈ I, energy U (k+1) (F i)) +
      ((k+1 : ℕ) : ℝ) / ((k+2 : ℕ) : ℝ) * (∑ i ∈ I, energy U k (down U k (F i))) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => deletion_recurrence U k hk (F i)

end DeletionStep



end

-- HarmonicFill.lean
section

/-!
# The free coordinates of a harmonic function

The type ι indexes the free positions and α is the set of all labels. We fix the
other entries, so f is a real function of the free entries only. The convention
in the paper makes f zero on repetitions and on tuples meeting the fixed entries.
We first change the summation domain in each free position using harmonicity.
-/

open Finset

namespace HarmonicFill

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]

/-- A harmonic row, extended by zero, sums to zero on every coordinate line. -/
def Harmonic (f : (ι → α) → ℝ) : Prop :=
  ∀ i z, ∑ a, f (Function.update z i a) = 0

private lemma total_zero (i : ι) (f : (ι → α) → ℝ)
    (h : ∀ z, ∑ a, f (Function.update z i a) = 0) :
    ∑ z, f z = 0 := by
  classical
  let e := Equiv.funSplitAt i α
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro y _
  cases isEmpty_or_nonempty α with
  | inl hm => exact sum_of_isEmpty _
  | inr hn =>
    obtain ⟨b⟩ := hn
    have aux (a : α) : Function.update (e.symm (b, y)) i a = e.symm (a, y) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [e, Equiv.funSplitAt]
      · simp [e, Equiv.funSplitAt, hj]
    simpa only [aux] using h (e.symm (b, y))

variable [DecidableEq α]

/-- The available labels in position i are those not used in other positions. -/
def available (z : ι → α) (i : ι) : Finset α :=
  ((univ.erase i).image z)ᶜ

/-- It suffices to check harmonicity at injective tuples and to sum there over
the available labels only. This justifies extending the original row by zero. -/
theorem harmonic_of_available {f : (ι → α) → ℝ} (hz : ∀ z, f z ≠ 0 → Function.Injective z)
    (hf : ∀ z, Function.Injective z → ∀ i,
      ∑ a ∈ available z i, f (Function.update z i a) = 0) : Harmonic f := by
  intro i z
  by_cases h : ∃ a, f (Function.update z i a) ≠ 0
  · obtain ⟨a, ha⟩ := h
    let x := Function.update z i a
    have hx := hf x (hz x ha) i
    have eq : (∑ b ∈ available x i, f (Function.update x i b)) =
        ∑ b, f (Function.update x i b) := by
      apply sum_subset (subset_univ _)
      intro b _ hb
      by_contra hne
      apply hb
      apply mem_compl.mpr
      intro hmem
      obtain ⟨j, hj, he⟩ := mem_image.mp hmem
      have hji := (mem_erase.mp hj).1
      apply hji
      apply hz _ hne
      rw [Function.update_of_ne hji, Function.update_self, he]
    rw [eq] at hx
    simpa only [x, Function.update_idem] using hx
  · apply sum_eq_zero
    intro a _
    exact not_not.mp (fun ha => h ⟨a, ha⟩)

/-- One unrestricted coordinate makes the whole rectangular sum vanish. -/
private lemma box_zero {f : (ι → α) → ℝ} (hf : Harmonic f)
    (S : ι → Finset α) (i : ι) :
    ∑ z ∈ Fintype.piFinset (Function.update S i univ), f z = 0 := by
  classical
  let U := Fintype.piFinset (Function.update S i univ)
  have hu : (univ : Finset (ι → α)).filter (· ∈ U) = U := by ext; simp
  change ∑ z ∈ U, f z = 0
  rw [← hu, sum_filter]
  apply total_zero i
  intro z
  have mem (a : α) : Function.update z i a ∈ U ↔ z ∈ U := by
    simp only [U, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simp
      · simpa only [Function.update_of_ne hj] using h j
    · intro h j
      by_cases hj : j = i
      · subst j; simp
      · simpa only [Function.update_of_ne hj] using h j
  by_cases hz : z ∈ U
  · simp only [mem, hz, ite_true, hf i z]
  · simp only [mem, hz, ite_false, sum_const_zero]

lemma flip_one {f : (ι → α) → ℝ} (hf : Harmonic f)
    (S : ι → Finset α) (i : ι) (B : Finset α) :
    (∑ z ∈ Fintype.piFinset (Function.update S i Bᶜ), f z) =
      -∑ z ∈ Fintype.piFinset (Function.update S i B), f z := by
  let R := Function.update S i (univ : Finset α)
  have aux (E : Finset α) :
      Fintype.piFinset (Function.update S i E) =
      (Fintype.piFinset R).filter (fun z => z i ∈ E) := by
    have h : E ⊆ R i := by simp [R]
    simpa only [R, Function.update_idem] using
      Fintype.piFinset_update_eq_filter_piFinset_mem R i h
  rw [aux Bᶜ, aux B, eq_neg_iff_add_eq_zero, add_comm]
  simp only [mem_compl, sum_filter_add_sum_filter_not]
  exact box_zero hf S i

/-- Replace the free labels outside B by labels in B, with one sign per position. -/
theorem sum_outside_eq {f : (ι → α) → ℝ} (hf : Harmonic f) (B : Finset α) :
    (∑ z ∈ Fintype.piFinset (fun _ : ι => Bᶜ), f z) =
    (-1 : ℝ) ^ Fintype.card ι * ∑ z ∈ Fintype.piFinset (fun _ : ι => B), f z := by
  let S (T : Finset ι) (j : ι) := if j ∈ T then Bᶜ else B
  have aux (T : Finset ι) :
      (∑ z ∈ Fintype.piFinset (S T), f z) =
      (-1 : ℝ) ^ T.card * ∑ z ∈ Fintype.piFinset (fun _ : ι => B), f z := by
    induction T using Finset.induction_on with
    | empty => simp [S]
    | @insert i T hi ih =>
      have h₁ : Function.update (S T) i Bᶜ = S (insert i T) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [S]
        · simp [S, hj]
      have h₂ : Function.update (S T) i B = S T := by
        funext j
        by_cases hj : j = i
        · subst j; simp [S, hi]
        · simp [hj]
      have step := flip_one hf (S T) i B
      rw [h₁, h₂, ih] at step
      rw [step, card_insert_of_notMem hi, pow_succ, mul_neg_one, neg_mul]
  simpa [S] using aux univ

/-- The fixed labels are Y. The other labels in the input are listed by x. -/
def labels (Y : Finset α) (x : ι → α) : Finset α := Y ∪ univ.image x

/-- The row vanishes on repeated entries and entries already fixed. -/
def Supported (Y : Finset α) (f : (ι → α) → ℝ) : Prop :=
  ∀ z, f z ≠ 0 → Function.Injective z ∧ ∀ i, z i ∉ Y

omit [Fintype α] in
/-- Every nonzero summand is a reordering of x. This also holds if x itself
has a repetition, in which case both sides are zero. -/
theorem sum_inside_eq {Y : Finset α} {f : (ι → α) → ℝ} (hs : Supported Y f)
    (x : ι → α) :
    (∑ z ∈ Fintype.piFinset (fun _ : ι => labels Y x), f z) =
      ∑ σ : Equiv.Perm ι, f (x ∘ σ) := by
  symm
  refine sum_bij_ne_zero (fun σ _ _ => x ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _ _
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    exact mem_union_right _ (mem_image_of_mem x (mem_univ (σ i)))
  · intro σ _ hσ τ _ _ heq
    have hinj := (hs (x ∘ σ) hσ).1
    have hx : Function.Injective x := by
      intro i j hij
      have h : σ.symm i = σ.symm j := hinj (by simpa using hij)
      exact σ.symm.injective h
    exact Equiv.ext (fun i => hx (congrFun heq i))
  · intro z hz hne
    obtain ⟨hinj, hout⟩ := hs z hne
    have ex (i : ι) : ∃ j, x j = z i := by
      have h : z i ∈ labels Y x := Fintype.mem_piFinset.mp hz i
      obtain ⟨j, _, hj⟩ := mem_image.mp ((mem_union.mp h).resolve_left (hout i))
      exact ⟨j, hj⟩
    choose r hr using ex
    have hrinj : Function.Injective r := by
      intro i j he
      exact hinj ((hr i).symm.trans ((congrArg x he).trans (hr j)))
    let σ := Equiv.ofBijective r hrinj.bijective_of_finite
    have heq : x ∘ σ = z := funext hr
    exact ⟨σ, mem_univ _, by rw [heq]; exact hne, heq⟩
  · intros; rfl

noncomputable def outside (Y : Finset α) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ z ∈ Fintype.piFinset (fun _ : ι => (labels Y x)ᶜ), f z

theorem outside_eq {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) (x : ι → α) :
    outside Y f x = (-1 : ℝ) ^ Fintype.card ι * ∑ σ : Equiv.Perm ι, f (x ∘ σ) := by
  rw [outside, sum_outside_eq hf, sum_inside_eq hs]

omit [DecidableEq α] in
private lemma reorder_sq (σ : Equiv.Perm ι) (f : (ι → α) → ℝ) :
    ∑ x, f (x ∘ σ) ^ 2 = ∑ x, f x ^ 2 := by
  exact (σ.symm.arrowCongr (Equiv.refl α)).sum_comp (fun x => f x ^ 2)

/-- The unnormalized sum has Euclidean operator norm at most k! on harmonic rows. -/
theorem outside_sq_le {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) :
    ∑ x, outside Y f x ^ 2 ≤
      ((Fintype.card ι).factorial : ℝ)^2 * ∑ x, f x ^ 2 := by
  let d : ℝ := (Fintype.card ι).factorial
  have pointwise (x : ι → α) :
      outside Y f x ^ 2 ≤ d * ∑ σ : Equiv.Perm ι, f (x ∘ σ) ^ 2 := by
    rw [outside_eq hf hs x, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow,
      one_mul]
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Equiv.Perm ι => (1 : ℝ))
      (fun σ => f (x ∘ σ))
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ,
      Fintype.card_perm, d] using cs
  calc
    _ ≤ ∑ x, d * ∑ σ : Equiv.Perm ι, f (x ∘ σ) ^ 2 :=
      sum_le_sum fun x _ => pointwise x
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp only [reorder_sq, sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, d]
      rw [sq, mul_assoc]

theorem factorial_ratio_nat (k m : ℕ) (h : 3 * k ≤ m) :
    2 ^ k * k.factorial ≤ m.descFactorial k := by
  calc
    _ ≤ 2 ^ k * k ^ k := Nat.mul_le_mul_left _ k.factorial_le_pow
    _ = (2 * k)^k := (mul_pow _ _ _).symm
    _ ≤ (m + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_sub_le_descFactorial m k

/-- With at least 3k available outside labels the ratio is at most 2⁻ᵏ. -/
theorem factorial_ratio (k m : ℕ) (h : 3 * k ≤ m) :
    (k.factorial : ℝ) / (m.descFactorial k : ℝ) ≤ (1 / 2 : ℝ)^k := by
  have hp : 0 < m.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast factorial_ratio_nat k m h

/-- The conditional averaging bound in squared Euclidean norm. Here m is the
number of labels outside the original tuple. The zero extension allows summing
over the full Cartesian product before dividing by the falling factorial. -/
theorem conditional_sq_le {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) (m : ℕ) (hm : 3 * Fintype.card ι ≤ m) :
    ∑ x, (outside Y f x / (m.descFactorial (Fintype.card ι) : ℝ)) ^ 2 ≤
      ((1 / 2 : ℝ) ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  let k := Fintype.card ι
  let d : ℝ := m.descFactorial k
  calc
    _ = (∑ x, outside Y f x ^ 2) / d ^ 2 := by simp only [k, d, div_pow, sum_div]
    _ ≤ ((k.factorial : ℝ) ^ 2 * ∑ x, f x ^ 2) / d ^ 2 :=
        div_le_div_of_nonneg_right (outside_sq_le hf hs) (sq_nonneg _)
    _ = ((k.factorial : ℝ) / d) ^ 2 * ∑ x, f x ^ 2 := by rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (factorial_ratio k m hm) 2)
      (sum_nonneg fun _ _ => sq_nonneg _)

/-! ### A prescribed pattern of fixed and free entries

The input and output orderings may differ. The first block, indexed by J,
is prescribed by the pattern. Only the second block, indexed by ι, is resampled.
-/

variable {κ J : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J]

def splitTuple (e : J ⊕ ι ≃ κ) (α : Type*) :
    (κ → α) ≃ (J → α) × (ι → α) :=
  (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow J ι α)

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
    [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J] in
private lemma fixed_entry (e : J ⊕ ι ≃ κ) (y : J → α) (z : ι → α) (j : J) :
    (splitTuple e α).symm (y, z) (e (.inl j)) = y j := by
  simp [splitTuple]

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [Fintype α]
    [DecidableEq κ] [Fintype κ] [DecidableEq J] [Fintype J] in
private lemma free_entry (e : J ⊕ ι ≃ κ) (y : J → α) (z : ι → α) (i : ι) :
    (splitTuple e α).symm (y, z) (e (.inr i)) = z i := by
  simp [splitTuple]

def row (e : J ⊕ ι ≃ κ) (f : (κ → α) → ℝ) (y : J → α) (z : ι → α) : ℝ :=
  f ((splitTuple e α).symm (y, z))

omit [Fintype ι] [DecidableEq α] [Fintype κ] [DecidableEq J] [Fintype J] in
lemma row_harmonic {f : (κ → α) → ℝ} (hf : Harmonic f)
    (e : J ⊕ ι ≃ κ) (y : J → α) : Harmonic (row e f y) := by
  intro i z
  refine Eq.trans ?_ (hf (e (.inr i)) ((splitTuple e α).symm (y, z)))
  apply sum_congr rfl
  intro a _
  apply congrArg f
  funext j
  obtain ⟨q, rfl⟩ := e.surjective j
  cases q with
  | inl t =>
    rw [fixed_entry, Function.update_of_ne (by simp), fixed_entry]
  | inr t =>
    by_cases ht : t = i
    · subst t; rw [free_entry, Function.update_self, Function.update_self]
    · rw [free_entry, Function.update_of_ne ht, Function.update_of_ne (by simp [ht]), free_entry]

omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq κ] [DecidableEq J] [DecidableEq ι] in
lemma row_supported {f : (κ → α) → ℝ} (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (e : J ⊕ ι ≃ κ) (y : J → α) : Supported (univ.image y) (row e f y) := by
  intro z h
  have inj := hz ((splitTuple e α).symm (y, z)) h
  constructor
  · intro i j he
    have heq := inj ((free_entry e y z i).trans (he.trans (free_entry e y z j).symm))
    exact Sum.inr.inj (e.injective heq)
  · intro i hi
    obtain ⟨j, _, he⟩ := mem_image.mp hi
    have heq := inj ((fixed_entry e y z j).trans (he.trans (free_entry e y z i).symm))
    exact Sum.inl_ne_inr (e.injective heq)

/-- The conditional averaging operator of a fixed overlap pattern, using zero
extension. On an injective input the number of available labels is N − s. -/
noncomputable def pattern (inp out : J ⊕ ι ≃ κ) (f : (κ → α) → ℝ) (x : κ → α) : ℝ :=
  let y := (splitTuple inp α x).1
  let z := (splitTuple inp α x).2
  outside (univ.image y) (row out f y) z /
    ((Fintype.card α - Fintype.card κ).descFactorial (Fintype.card ι) : ℝ)

/-- Sum the row estimates, allowing arbitrary input and output position orderings.
The squared operator norm is bounded by (2⁻ᵏ)². -/
theorem pattern_sq_le {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (inp out : J ⊕ ι ≃ κ)
    (hm : 3 * Fintype.card ι ≤ Fintype.card α - Fintype.card κ) :
    ∑ x, pattern inp out f x ^ 2 ≤
      ((1 / 2 : ℝ) ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  rw [← (splitTuple inp α).symm.sum_comp (fun x => pattern inp out f x ^ 2),
      ← (splitTuple out α).symm.sum_comp (fun x => f x ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro y _
  simpa only [pattern, Equiv.apply_symm_apply, row] using
    conditional_sq_le (row_harmonic hf out y) (row_supported hz out y) _ hm

omit [DecidableEq ι] [Fintype α] [DecidableEq κ] [DecidableEq J] in
lemma labels_eq_image (inp : J ⊕ ι ≃ κ) (x : κ → α) :
    labels (univ.image (splitTuple inp α x).1) (splitTuple inp α x).2 =
      univ.image x := by
  ext a
  simp only [labels, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
    · exact ⟨inp (.inl j), hj⟩
    · exact ⟨inp (.inr i), hi⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl⟩ := inp.surjective k
    cases j with
    | inl j => exact Or.inl ⟨j, hk⟩
    | inr i => exact Or.inr ⟨i, hk⟩

omit [DecidableEq κ] [DecidableEq J] in
/-- For an injective input, the pattern operator is exactly the uniform average
over ordered injective fillings outside the input labels. -/
theorem pattern_eq_average {f : (κ → α) → ℝ} (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (inp out : J ⊕ ι ≃ κ) (x : κ → α) (hx : Function.Injective x) :
    pattern inp out f x =
      (∑ z : ι ↪ ↥(univ.image x)ᶜ,
        row out f (splitTuple inp α x).1 (fun i => (z i).val)) /
      (Fintype.card (ι ↪ ↥(univ.image x)ᶜ) : ℝ) := by
  unfold pattern outside
  dsimp only
  rw [labels_eq_image, Fintype.card_embedding_eq, Fintype.card_coe, card_compl,
      card_image_of_injective _ hx, card_univ]
  congr 1
  symm
  refine sum_bij_ne_zero (fun z _ _ i => (z i).val) ?_ ?_ ?_ ?_
  · intro z _ _
    exact Fintype.mem_piFinset.mpr (fun i => (z i).property)
  · intro z _ _ w _ _ he
    exact Function.Embedding.ext fun i => Subtype.ext (congrFun he i)
  · intro z hmem hne
    have hi := (row_supported hz out (splitTuple inp α x).1 z hne).1
    let e : ι ↪ ↥(univ.image x)ᶜ :=
      ⟨fun i => ⟨z i, Fintype.mem_piFinset.mp hmem i⟩,
       fun _ _ h => hi (congrArg Subtype.val h)⟩
    exact ⟨e, mem_univ _, hne, rfl⟩
  · intros; rfl

section Mixture

variable {Ω β : Type*} [Fintype β]

/-- Combine a finite collection of conditional bounds. Taking c ω = 2⁻ᵏ
and R to be the squared norm of the input gives the precise dependence on
the sum of the boundary weights, before division by the number of patterns. -/
theorem mixture_sq_le (S : Finset Ω) (g : Ω → β → ℝ) (c : Ω → ℝ) (R : ℝ)
    (hc : ∀ ω ∈ S, 0 ≤ c ω) (hR : 0 ≤ R)
    (hb : ∀ ω ∈ S, ∑ x, (g ω x) ^ 2 ≤ (c ω) ^ 2 * R) :
    ∑ x, (∑ ω ∈ S, g ω x) ^ 2 ≤ (∑ ω ∈ S, c ω) ^ 2 * R := by
  have pair (u : Ω) (hu : u ∈ S) (v : Ω) (hv : v ∈ S) :
      (∑ x, g u x * g v x) ≤ c u * c v * R := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (hc _ hu) (hc _ hv)) hR)
    calc
      _ ≤ (∑ x, (g u x) ^ 2) * ∑ x, (g v x) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq univ (g u) (g v)
      _ ≤ (c u ^ 2 * R) * (c v ^ 2 * R) := mul_le_mul (hb u hu) (hb v hv)
        (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) hR)
      _ = _ := by ring
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro u hu
  rw [sum_comm]
  exact sum_le_sum (fun v hv => pair v hv u hu)

/-- A uniform average of overlap patterns with varying numbers of free entries.
The last hypothesis is a scalar bound on the sum of the boundary weights. -/
theorem averaged_patterns_sq_le {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (S : Finset Ω) (hne : S.Nonempty) (k : Ω → ℕ)
    (inp out : ∀ ω, Fin (Fintype.card κ - k ω) ⊕ Fin (k ω) ≃ κ)
    (hm : ∀ ω ∈ S, 3 * k ω ≤ Fintype.card α - Fintype.card κ)
    (C : ℝ) (hc : ∑ ω ∈ S, (1 / 2 : ℝ) ^ k ω ≤ (S.card : ℝ) * C) :
    ∑ x, ((∑ ω ∈ S, pattern (inp ω) (out ω) f x) / (S.card : ℝ)) ^ 2 ≤
      C ^ 2 * ∑ x, f x ^ 2 := by
  let g := fun ω => pattern (inp ω) (out ω) f
  let c := fun ω => (1 / 2 : ℝ) ^ k ω
  have hb (ω : Ω) (hω : ω ∈ S) :
      ∑ x, g ω x ^ 2 ≤ c ω ^ 2 * ∑ x, f x ^ 2 := by
    have h : 3 * Fintype.card (Fin (k ω)) ≤ Fintype.card α - Fintype.card κ := by
      simpa using hm ω hω
    simpa only [Fintype.card_fin] using pattern_sq_le hf hz (inp ω) (out ω) h
  have hc0 (ω : Ω) (_ : ω ∈ S) : 0 ≤ c ω := by unfold c; positivity
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hC : (∑ ω ∈ S, c ω) / (S.card : ℝ) ≤ C := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact hc
  have hR : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = (∑ x, (∑ ω ∈ S, g ω x) ^ 2) / (S.card : ℝ) ^ 2 := by
      simp only [g, div_pow]
      rw [← sum_div]
    _ ≤ ((∑ ω ∈ S, c ω) ^ 2 * ∑ x, f x ^ 2) / (S.card : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mixture_sq_le S g c _ hc0 hR hb) (sq_nonneg _)
    _ = ((∑ ω ∈ S, c ω) / (S.card : ℝ)) ^ 2 * ∑ x, f x ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (sum_nonneg hc0) hpos.le) hC 2) hR

end Mixture

omit [DecidableEq α] in
/-- Restrict a Cartesian-product norm estimate to ordered tuples of distinct
labels. Only the input f needs to be extended by zero. -/
theorem restrict_sq_le (f g : (κ → α) → ℝ) (R : ℝ)
    (hz : ∀ z, f z ≠ 0 → Function.Injective z)
    (hb : ∑ z, g z ^ 2 ≤ R * ∑ z, f z ^ 2) :
    (∑ z : κ ↪ α, g z ^ 2) ≤ R * ∑ z : κ ↪ α, f z ^ 2 := by
  classical
  let val := fun z : κ ↪ α => (z : κ → α)
  let U := (univ : Finset (κ ↪ α)).image val
  have eq (u : (κ → α) → ℝ) :
      (∑ z ∈ U, u z ^ 2) = ∑ z : κ ↪ α, u z ^ 2 := by
    unfold U
    rw [sum_image]
    intro a _ b _ h
    exact Function.Embedding.ext (fun i => congrFun h i)
  have sum_f : (∑ z ∈ U, f z ^ 2) = ∑ z, f z ^ 2 := by
    refine sum_subset (subset_univ _) ?_
    intro z _ h
    have he : f z = 0 := by
      by_contra he
      exact h (mem_image.mpr ⟨⟨z, hz z he⟩, mem_univ _, rfl⟩)
    rw [he, zero_pow (by decide : 2 ≠ 0)]
  rw [← eq, ← eq, sum_f]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun _ _ _ => sq_nonneg _)) hb

end HarmonicFill

end

-- ExtendTuples.lean
section

/-!
# Extending bijections of ordered tuples

We first extend a bijection between the two images of an index type.
For tuples in the complement of a prescribed set we extend there and
take the identity on the remaining points.
-/

namespace ExtendTuples

theorem extend {α ι : Type*} [Fintype α] [Fintype ι] (x y : ι ↪ α) :
    ∃ p : Equiv.Perm α, ∀ i, p (x i) = y i :=
  Equiv.Perm.exists_extending_pair x y x.injective y.injective

theorem extend_away {α ι : Type*} [Fintype α] [Fintype ι]
    (B : Finset α) [DecidableEq α] (x y : ι ↪ ↥(Bᶜ)) :
    ∃ p : Equiv.Perm α, (∀ a ∈ B, p a = a) ∧ ∀ i, p (x i).val = (y i).val := by
  classical
  obtain ⟨q,hq⟩ := extend x y
  let r := Equiv.refl {a : α // a ∉ Bᶜ}
  refine ⟨Equiv.Perm.subtypeCongr (p := fun a => a ∈ Bᶜ) q r, ?_, ?_⟩
  · intro a ha
    have hn : a ∉ Bᶜ := by simpa using ha
    exact Equiv.Perm.subtypeCongr.right_apply q r hn
  · intro i
    exact (Equiv.Perm.subtypeCongr.left_apply_subtype q r (x i)).trans
      (congrArg Subtype.val (hq i))

end ExtendTuples



end

-- RestrictionCells.lean
section

/-!
## From grouped permutations to the prefix estimate

A move may contribute to several cells, for instance one per choice of
a larger set. Its masses in those cells must sum to its original mass.
Cells of mass zero are allowed. The conditional average in a cell is
computed explicitly from the weights of the individual permutations.
-/

open Finset
namespace PrefixMixing

variable {A B C G : Type*} [Fintype G] [Fintype C]

structure Cells (W : Walk G A B) (C : Type*) [Fintype C] where
  mass : A → C → G → ℝ
  nonneg : ∀ x t g, 0 ≤ mass x t g
  split_mass : ∀ x g, ∑ t, mass x t g = W.w g
  Y : A → C → A
  agree : ∀ x t g, mass x t g ≠ 0 → W.p g x = Y x t

namespace Cells

variable {W : Walk G A B} (D : Cells W C)

def wt (x : A) (t : C) := ∑ g, D.mass x t g

lemma wt_nonneg (x : A) (t : C) : 0 ≤ D.wt x t :=
  sum_nonneg fun _ _ => D.nonneg _ _ _

lemma wt_one (x : A) : ∑ t, D.wt x t = 1 := by
  unfold wt
  rw [sum_comm]
  simp only [D.split_mass]
  exact W.total

variable (s : G → Equiv.Perm B)
noncomputable def action (x : A) (v : B → ℝ) (t : C) (z : B) : ℝ :=
  (∑ g, D.mass x t g * v ((s g).symm z)) / D.wt x t

lemma cancel_wt (x : A) (v : B → ℝ) (t : C) (z : B) :
    D.wt x t * D.action s x v t z = ∑ g, D.mass x t g * v ((s g).symm z) := by
  unfold action
  by_cases he : D.wt x t = 0
  · rw [he,zero_mul]
    symm
    apply sum_eq_zero
    intro g hg
    have hi : D.mass x t g ≤ D.wt x t :=
      single_le_sum (f := D.mass x t) (fun i _ => D.nonneg x t i) hg
    rw [le_antisymm (hi.trans he.le) (D.nonneg x t g), zero_mul]
  · exact mul_div_cancel₀ _ he

variable [Fintype B]

/-- The grouped pairing before (R), obtained by permuting summation indices. -/
theorem pairing (hs : ∀ g z, W.s g z = s g z) (x : A) (f : A → B → ℝ) (v : B → ℝ) :
    (∑ z, v z * W.step f x z) =
      ∑ t, D.wt x t * ∑ z, D.action s x v t z * f (D.Y x t) z := by
  have part (t : C) : D.wt x t * (∑ z, D.action s x v t z * f (D.Y x t) z) =
      ∑ g, D.mass x t g * (∑ z, v z * f (W.p g x) (W.s g z)) := by
    rw [mul_sum]
    simp only [← mul_assoc, D.cancel_wt, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    by_cases h : D.mass x t g = 0
    · simp [h]
    rw [D.agree x t g h, ← Equiv.sum_comp (s g)
      (fun z => D.mass x t g * v ((s g).symm z) * f (D.Y x t) z)]
    simp only [Equiv.symm_apply_apply,hs,mul_sum,mul_assoc]
  simp only [part]
  rw [sum_comm (s := (univ : Finset C))]
  simp only [← sum_mul, D.split_mass]
  unfold Walk.step
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset B))]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro z _
  ring

/-- The quadratic form of the concrete restriction classes. -/
noncomputable def energy (x : A) (v : B → ℝ) :=
  ∑ t, D.wt x t * sq (D.action s x v t)

/-- The class energy is a weighted sum of correlations of pairs in one cell.
Unlike the probability of a particular output prefix, the denominator is
just the mass of a single explicit cell. -/
theorem pairs_energy (x : A) (v : B → ℝ) :
    D.energy s x v = ∑ t, ∑ g, ∑ h, D.mass x t g * D.mass x t h / D.wt x t *
      (∑ z, v ((s g).symm z) * v ((s h).symm z)) := by
  unfold energy sq
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  calc
    _ = ∑ z, ∑ g, ∑ h, D.mass x t g * D.mass x t h / D.wt x t *
        (v ((s g).symm z) * v ((s h).symm z)) := by
      apply sum_congr rfl
      intro z _
      rw [pow_two, ← mul_assoc,D.cancel_wt]
      unfold action
      simp only [div_eq_mul_inv, sum_mul, mul_sum]
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro h _
      ring
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      rw [sum_comm]

end Cells
end PrefixMixing


end

-- LowDegree.lean
section

/-!
# Combining mixing on short tuples with contraction on a kernel

T, S and U are the relabelling averages minus uniform averaging on the
m-, i- and t-layers. D and L average over supersets of size m starting
at i- and t-sets. In the application t = min m (D₀ - 2s).
The auxiliary target for L can also consist of all lifts to D₀-tuples.

The estimate on L's kernel and the estimate on relabelled short tuples
enter only as separate hypotheses. Their maximum is sufficient.
-/
namespace LowDegree
open Module.End Finset
open scoped RealInnerProductSpace
noncomputable section

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Each summand may be zero. Grouping by eigenvalue avoids choosing a
basis inside any eigenspace. -/
theorem eigen_sum_sq {ι : Type*} [Fintype ι] {T : E →ₗ[ℝ] E}
    (hs : T.IsSymmetric) (r : ι → ℝ) (hr : Function.Injective r)
    (v : ι → E) (hv : ∀ i, T (v i) = r i • v i) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, sum_eq_single i, ← real_inner_self_eq_norm_sq]
  · intro j _ hj
    have eq := hs (v i) (v j)
    rw [hv, hv, real_inner_smul_left, real_inner_smul_right] at eq
    exact (mul_eq_mul_right_iff.mp eq).resolve_left (fun e => hj (hr e.symm))
  · simp

/-- An intertwiner between symmetric operators respects all the orthogonal
eigenspace decompositions. A bound checked on each eigenspace suffices. -/
theorem bound_of_eigen [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {S : F →ₗ[ℝ] F}
    (ht : T.IsSymmetric) (hs : S.IsSymmetric)
    (A : E →ₗ[ℝ] F) (hA : ∀ x, S (A x) = A (T x))
    {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ (r : ℝ) (x : E), T x = r • x → ‖A x‖ ≤ b * ‖x‖)
    (x : E) : ‖A x‖ ≤ b * ‖x‖ := by
  classical
  let v : Eigenvalues T → E := fun i => (ht.diagonalization x i).val
  have hsum : x = ∑ i, v i := by
    exact (ht.diagonalization.symm_apply_apply x).symm.trans
      (ht.diagonalization_symm_apply (ht.diagonalization x))
  have hv (i : Eigenvalues T) : T (v i) = i.val • v i :=
    mem_eigenspace_iff.mp (ht.diagonalization x i).property
  have hw (i : Eigenvalues T) : S (A (v i)) = i.val • A (v i) := by
    rw [hA, hv, map_smul]
  have hinj : Function.Injective (fun i : Eigenvalues T => i.val) := Subtype.val_injective
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [hsum, map_sum, mul_pow, eigen_sum_sq ht _ hinj v hv,
    eigen_sum_sq hs _ hinj (fun i => A (v i)) hw, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr (he _ _ (hv i))

/-- On an eigenvector of T either its eigenvalue is already at most ξ
in absolute value, or its image under L is zero. -/
theorem kernel_of_large_eigen {T : E →ₗ[ℝ] E} {U : H →ₗ[ℝ] H}
    (L : E →ₗ[ℝ] H) (hL : ∀ x, U (L x) = L (T x))
    {ξ : ℝ} (hU : ∀ z, ‖U z‖ ≤ ξ * ‖z‖)
    {r : ℝ} {x : E} (he : T x = r • x) (hr : ξ < |r|) : L x = 0 := by
  by_contra hx
  have h := hU (L x)
  rw [hL, he, map_smul, norm_smul, Real.norm_eq_abs] at h
  exact (mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr hx)).not_ge h

/-- The operator reduction for the low and high layers. -/
theorem layer_bound [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} {S : F →ₗ[ℝ] F} {U : H →ₗ[ℝ] H}
    (ht : T.IsSymmetric) (hs : S.IsSymmetric)
    (D : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] H)
    (hD : ∀ x, S (D x) = D (T x)) (hL : ∀ x, U (L x) = L (T x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hU : ∀ z, ‖U z‖ ≤ ξ * ‖z‖)
    (hS : ∀ y, ‖S y‖ ≤ ‖y‖)
    (havg : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖D x‖ ≤ β * ‖x‖)
    (x : E) : ‖S (D x)‖ ≤ max ξ β * ‖x‖ := by
  have heq (u : E) : S ((S.comp D) u) = (S.comp D) (T u) :=
    congrArg S (hD u)
  refine bound_of_eigen ht hs (S.comp D) heq (hξ.trans (le_max_left _ _)) ?_ x
  intro r u hu
  change ‖S (D u)‖ ≤ _
  rcases le_or_gt |r| ξ with hr | hr
  · rw [hD, hu, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hr.trans (le_max_left _ _)) (havg u) (norm_nonneg _)
      (hξ.trans (le_max_left _ _))
  · have hz := kernel_of_large_eigen L hL hU hu hr
    exact (hS _).trans ((hhigh _ hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-! ## Lifting a contraction to relabelled fields -/

variable {G X Y : Type*}

abbrev Rows (X : Type*) := EuclideanSpace ℝ X

/-- An arbitrary weighted sum of pullbacks. In particular, the weights
may be the difference between a symmetric law and the uniform law. -/
def walk [Fintype G] [Fintype X] (w : G → ℝ) (a : G → Equiv.Perm X) :
    Rows X →ₗ[ℝ] Rows X where
  toFun f := WithLp.toLp 2 (fun x => ∑ g, w g * f (a g x))
  map_add' f h := by
    ext x
    change (∑ g, w g * (f (a g x) + h (a g x))) =
      (∑ g, w g * f (a g x)) + ∑ g, w g * h (a g x)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => mul_add _ _ _
  map_smul' r f := by
    ext x
    change (∑ g, w g * (r * f (a g x))) = r * ∑ g, w g * f (a g x)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem walk_apply [Fintype G] [Fintype X] (w : G → ℝ) (a : G → Equiv.Perm X)
    (f : Rows X) (x : X) :
    walk w a f x = ∑ g, w g * f (a g x) := rfl

theorem walk_symmetric [Fintype G] [Fintype X]
    (w : G → ℝ) (a : G → Equiv.Perm X) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g)
    (ha : ∀ g x, a (inv g) (a g x) = x) : (walk w a).IsSymmetric := by
  intro f h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply, walk_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset X))]
  apply Fintype.sum_equiv inv
  intro g
  apply Fintype.sum_equiv (a g)
  intro x
  rw [hw, ha]
  ring

def pull [Fintype X] [Fintype Y] (p : X → Y) : Rows Y →ₗ[ℝ] Rows X where
  toFun f := WithLp.toLp 2 (fun i => f (p i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- It is enough that every entry lies in the image of some equivariant
map. No comparison between different orbit sizes is needed. -/
theorem lift_contraction [Fintype G] [Fintype X] [Fintype Y]
    (w : G → ℝ) (a : G → Equiv.Perm X) (b : G → Equiv.Perm Y)
    (hs : (walk w b).IsSymmetric)
    (hcover : ∀ y, ∃ p : X → Y, (∀ g x, p (a g x) = b g (p x)) ∧ ∃ z, p z = y)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w a u‖ ≤ ξ * ‖u‖)
    (f : Rows Y) : ‖walk w b f‖ ≤ ξ * ‖f‖ := by
  refine bound_of_eigen hs hs (walk w b) (fun _ => rfl) hξ ?_ f
  intro r v hv
  rcases le_or_gt |r| ξ with hr | hr
  · rw [hv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hz : v = 0 := by
    ext y
    obtain ⟨p, hp, z, rfl⟩ := hcover y
    have heq (u : Rows Y) : walk w a (pull p u) = pull p (walk w b u) := by
      ext x
      change (∑ g, w g * u (p (a g x))) = ∑ g, w g * u (b g (p x))
      simp only [hp]
    have h := kernel_of_large_eigen (pull p) heq hsmall hv hr
    exact congrArg (fun u : Rows X => u z) h
  simp [hz]

variable {V : Type*} {t s D : ℕ}

abbrev Tuple (V : Type*) (s : ℕ) := Fin s ↪ V
abbrev Layer (V : Type*) (t : ℕ) := {P : Finset V // P.card = t}
abbrev Entry (V : Type*) (t s : ℕ) := Layer V t × Tuple V s × Tuple V s

def onTuple (s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Tuple V s) :=
  (Equiv.refl (Fin s)).embeddingCongr g

def onLayer (t : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Layer V t) :=
  g.finsetCongr.subtypeEquiv (by intro P; simp [Equiv.finsetCongr_apply])

def onEntry (t s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Entry V t s) :=
  (onLayer t g).prodCongr ((onTuple s g).prodCongr (onTuple s g))

theorem entry_cancel (g k : Equiv.Perm V) (h : ∀ x, k (g x) = x) (y : Entry V t s) :
    onEntry t s k (onEntry t s g y) = y := by
  obtain ⟨P,x,z⟩ := y
  have ht (v : Tuple V s) : onTuple s k (onTuple s g v) = v :=
    Function.Embedding.ext fun i => h (v i)
  have hp : onLayer t k (onLayer t g P) = P := by
    apply Subtype.ext
    change (P.val.map g.toEmbedding).map k.toEmbedding = P.val
    ext x
    simp only [mem_map]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, he⟩
      have hx : k (g a) = x := he
      rw [h] at hx
      exact hx ▸ ha
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, h x⟩
  change (onLayer t k (onLayer t g P), onTuple s k (onTuple s g x),
    onTuple s k (onTuple s g z)) = _
  rw [hp, ht, ht]

/-- Specify each of the three objects by positions in one D-tuple. -/
def place (p : Entry (Fin D) t s) (z : Tuple V D) : Entry V t s :=
  (⟨p.1.val.map z, by rw [card_map, p.1.property]⟩, p.2.1.trans z, p.2.2.trans z)

theorem place_relabel (p : Entry (Fin D) t s) (g : Equiv.Perm V) (z : Tuple V D) :
    place p (onTuple D g z) = onEntry t s g (place p z) := by
  apply Prod.ext
  · apply Subtype.ext
    change p.1.val.map (onTuple D g z) = (p.1.val.map z).map g.toEmbedding
    rw [map_map]
    rfl
  · apply Prod.ext <;> exact Function.Embedding.ext fun _ => rfl

/-- Every triple (P,x,y) can be encoded by one D-tuple when t + 2s ≤ D.
Overlaps between the three objects are allowed. -/
theorem exists_place [Fintype V] (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (y : Entry V t s) :
    ∃ (p : Entry (Fin D) t s) (z : Tuple V D), place p z = y := by
  classical
  obtain ⟨P,x,y⟩ := y
  let A := P.val ∪ univ.map x ∪ univ.map y
  have ha : A.card ≤ D := by
    have hx : (univ.map x).card = s := by simp
    have hy : (univ.map y).card = s := by simp
    have h₁ := card_union_le P.val (univ.map x)
    have h₂ := card_union_le (P.val ∪ univ.map x) (univ.map y)
    have hp := P.property
    unfold A
    omega
  obtain ⟨B, hB, hcard⟩ := exists_superset_card_eq ha hn
  let e : ↥B ≃ Fin D := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hcard)
  let z : Tuple V D := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hz (u : ↥B) : z (e u) = u.val := by
    change (e.symm (e u)).val = u.val
    rw [e.symm_apply_apply]
  let J := univ.filter (fun i => z i ∈ P.val)
  have hJ : J.map z = P.val := by
    ext a
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    · intro h
      have hu : a ∈ B := hB (mem_union_left _ (mem_union_left _ h))
      have he : z (e ⟨a, hu⟩) = a := hz _
      exact mem_map.mpr ⟨e ⟨a, hu⟩, mem_filter.mpr ⟨mem_univ _, he.symm ▸ h⟩, he⟩
  have lift (v : Tuple V s) (hv : ∀ i, v i ∈ B) :
      ∃ u : Tuple (Fin D) s, u.trans z = v := by
    let u : Tuple (Fin D) s :=
      ⟨fun i => e ⟨v i, hv i⟩, by
        intro i j hij
        exact v.injective (congrArg Subtype.val (e.injective hij))⟩
    exact ⟨u, Function.Embedding.ext fun i => hz ⟨v i, hv i⟩⟩
  obtain ⟨u, hu⟩ := lift x (fun i => hB <| mem_union_left _ <|
    mem_union_right _ <| mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨v, hv⟩ := lift y (fun i => hB <| mem_union_right _ <|
    mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have hj : J.card = t := by rw [← card_map z, hJ, P.property]
  refine ⟨(⟨J,hj⟩,u,v),z, ?_⟩
  exact Prod.ext (Subtype.ext hJ) (Prod.ext hu hv)

/-- The required low-layer estimate for matrix fields. Inputs are actual
ordered tuples and the field coordinates are indexed by triples (P,x,y).
Take t = min m (D - 2*s), with 2*s ≤ D. -/
theorem field_contraction [Fintype V] [Fintype G]
    (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : G → ℝ) (a : G → Equiv.Perm V) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g)
    (ha : ∀ g x, a (inv g) (a g x) = x)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w (fun g => onTuple D (a g)) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V t s)) :
    ‖walk w (fun g => onEntry t s (a g)) f‖ ≤ ξ * ‖f‖ := by
  apply lift_contraction w (fun g => onTuple D (a g)) (fun g => onEntry t s (a g))
    (walk_symmetric _ _ inv hw (fun g y => entry_cancel _ _ (ha g) y)) _ hξ hsmall f
  intro y
  obtain ⟨p,z,h⟩ := exists_place hd hn y
  exact ⟨place p, fun g v => place_relabel p (a g) v, z, h⟩


/-- Relabelling commutes with averaging over supersets. The common
multiplier may include the change of normalization between layers. -/
theorem supersets_intertwine [Fintype V] [DecidableEq V] [Fintype G] {m i : ℕ}
    (w : G → ℝ) (a : G → Equiv.Perm V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s)) (r : ℝ)
    (hB : ∀ f e, B f e = r * ∑ P : Layer V m,
      if e.1.val ⊆ P.val then f (P, e.2) else 0)
    (x : Rows (Entry V m s)) :
    walk w (fun g => onEntry i s (a g)) (B x) =
      B (walk w (fun g => onEntry m s (a g)) x) := by
  ext e
  rw [walk_apply, hB]
  have hfix (g : G) :
      B x (onEntry i s (a g) e) = r * ∑ P : Layer V m,
        if e.1.val ⊆ P.val then x (onEntry m s (a g) (P,e.2)) else 0 := by
    rw [hB]
    apply congrArg (r * ·)
    symm
    apply Fintype.sum_equiv (onLayer m (a g))
    intro P
    have hcond : (onEntry i s (a g) e).1.val ⊆ (onLayer m (a g) P).val ↔
        e.1.val ⊆ P.val := map_subset_map (f := (a g).toEmbedding)
    by_cases hc : e.1.val ⊆ P.val
    · rw [if_pos hc, if_pos (hcond.mpr hc)]
      rfl
    · rw [if_neg hc, if_neg (mt hcond.mp hc)]
  calc
    _ = r * ∑ g, ∑ P : Layer V m, w g *
        (if e.1.val ⊆ P.val then x (onEntry m s (a g) (P,e.2)) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [hfix, ← mul_sum, mul_left_comm]
    _ = _ := by
      rw [sum_comm]
      apply congrArg (r * ·)
      apply sum_congr rfl
      intro P _
      by_cases hc : e.1.val ⊆ P.val <;> simp [hc, walk_apply]

/-- The two steps together, specialized to the three layers of fields.
Use the counting norm on each layer. A sub/superset average from m to i
is multiplied by √(card(layer m) / card(layer i)) in this convention.
The scale on L does not affect its kernel or the intertwining relation. -/
theorem field_layer_bound [Fintype V] [Fintype G] {m i : ℕ}
    (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : G → ℝ) (a : G → Equiv.Perm V) (inv : Equiv.Perm G)
    (hw : ∀ g, w (inv g) = w g) (ha : ∀ g x, a (inv g) (a g x) = x)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hB : ∀ x, walk w (fun g => onEntry i s (a g)) (B x) =
      B (walk w (fun g => onEntry m s (a g)) x))
    (hL : ∀ x, walk w (fun g => onEntry t s (a g)) (L x) =
      L (walk w (fun g => onEntry m s (a g)) x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : ∀ u, ‖walk w (fun g => onTuple D (a g)) u‖ ≤ ξ * ‖u‖)
    (hS : ∀ y, ‖walk w (fun g => onEntry i s (a g)) y‖ ≤ ‖y‖)
    (havg : ∀ x, ‖B x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖B x‖ ≤ β * ‖x‖)
    (f : Rows (Entry V m s)) :
    ‖walk w (fun g => onEntry i s (a g)) (B f)‖ ≤ max ξ β * ‖f‖ := by
  have hsym (j : ℕ) : (walk w (fun g => onEntry j s (a g))).IsSymmetric :=
    walk_symmetric _ _ inv hw (fun g y => entry_cancel _ _ (ha g) y)
  exact layer_bound (hsym m) (hsym i) B L hB hL hξ
    (field_contraction hd hn w a inv hw ha hξ hsmall) hS havg hhigh f


end
end LowDegree




end
