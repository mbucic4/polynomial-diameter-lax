import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
---
title: Word balls, tuples and accuracy
type: definition
---
Let $V$ have $n$ elements. The ball $B_W$ consists of the distinct
products of at most $W$ letters of $S$. When inverses are needed we
include them in $S$. Write $T(W)=\log |B_W|/\log n$. We write
$\operatorname{Covers}(S,W)$ if every even permutation belongs to $B_W$.

We distinguish two hypotheses on the generators. At the start we may
choose a symmetric set of at most $n^3$ generators of the alternating
group. In the induction the group need only be nine-transitive and the
generating set need only be symmetric. The explicit lower bounds on the
degree in these two hypotheses are used inside the proof.

A tuple is an ordered list of distinct points. A law on permutations
is *ready* at length $k$ if it is symmetric under inversion and sends
each $k$-tuple to within $e^{-10k}$ of uniform in total variation.
We also use a stronger relative error bound $n^{-100k}$ for every
length up to $k$. The initial and final tuple lengths of the first
range are denoted by $\mathrm{base}(n)$ and $\mathrm{mark}(n)$.

In a reduction to a smaller action the generators on $Y$ are required
to give a large ball back on $V$ whenever they cover the alternating
group of $Y$. This is the last implication in the definition of Child.
-/

namespace Lax998107.Setup
open Real Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def ball (S : Finset (Perm V)) (W : ℕ) : Finset (Perm V) :=
  Finset.univ.filter fun g =>
    ∃ w : List (Perm V), (∀ a ∈ w, a ∈ S) ∧ w.length ≤ W ∧ w.prod = g

def Covers (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ alternatingGroup V, g ∈ ball S W

def exponent (S : Finset (Perm V)) (W : ℕ) : ℝ :=
  log (ball S W).card / log (Fintype.card V)

def radius (n W : ℕ) (C : ℝ) : ℕ := ⌊(W : ℝ) * exp (C * log n)⌋₊

def Small (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ g ∈ ball S W, g ≠ 1 ∧ 100 * g.support.card ≤ 51 * Fintype.card V

abbrev Tuple (X : Type) (k : ℕ) := Fin k ↪ X

def onTuple (k : ℕ) (g : Perm V) : Perm (Tuple V k) :=
  (Equiv.refl (Fin k)).embeddingCongr g

def Nine (S : Finset (Perm V)) : Prop :=
  ∀ x y : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (x i) = y i

def Prepared (S : Finset (Perm V)) : Prop :=
  (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set (Perm V)) = alternatingGroup V ∧
  S.card ≤ (Fintype.card V)^3 ∧ Nine S ∧ 10^16 ≤ Fintype.card V ∧
  100000000 ≤ log (Fintype.card V)

def Frame (S : Finset (Perm V)) : Prop :=
  (∀ g ∈ S, g⁻¹ ∈ S) ∧ Nine S ∧ 10^16 ≤ Fintype.card V ∧
  100000000 ≤ log (Fintype.card V) ∧ 100000 ≤ log (log (Fintype.card V))

def IsLaw (p : Perm V → ℝ) : Prop := (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1

def Supported (p : Perm V → ℝ) (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ g, p g ≠ 0 → g ∈ ball S W

def imageMass (p : Perm V → ℝ) {k : ℕ} (x y : Tuple V k) : ℝ :=
  ∑ g : Perm V, if onTuple k g x = y then p g else 0

def Ready (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Perm V → ℝ, IsLaw p ∧ Supported p S W ∧ (∀ g, p g⁻¹ = p g) ∧
    ∀ x : Tuple V k, (∑ y : Tuple V k,
      |imageMass p x y - (Fintype.card (Tuple V k) : ℝ)⁻¹|) / 2 ≤ exp (-10 * k)

def Precise (p : Perm V → ℝ) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∀ x y : Tuple V j, |(Fintype.card (Tuple V j) : ℝ) * imageMass p x y - 1|
    ≤ (Fintype.card V : ℝ) ^ (-100 * (k : ℝ))

def base (n : ℕ) : ℕ := ⌈(100 / ((1 / 10^12 : ℝ) / 10^5)) * log n⌉₊
def mark (n : ℕ) : ℕ := ⌈log n ^ 4⌉₊

def Child (S : Finset (Perm V)) (U : ℕ) (H lo : ℝ) : Prop :=
  ∃ (Y : Finset V) (P : Finset (Perm ↥Y)),
    9 ≤ Y.card ∧ Y.card < Fintype.card V ∧ lo ≤ log Y.card ∧
    log Y.card ≤ (999/1000 : ℝ) * log (Fintype.card V) ∧
    (∀ g ∈ P, g⁻¹ ∈ P) ∧ Nine P ∧ H * log Y.card ≤ exponent P 1 ∧
    ∀ R : ℕ, Covers P R → Y.card.factorial ≤ 2 * (ball S (2*U*R)).card

end
end Lax998107.Setup
