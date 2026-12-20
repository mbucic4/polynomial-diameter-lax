import Lax998107.Setup

/-!
---
title: Changing the law after observing an overlap
type: lemma
---
Let $p$ be a precise law through length $k$ and let $|E|\geq n^{0.49}$.
Take independent permutations $h,g$ of law $p$. Retain the outcome
only when $g$ sends a fixed $b$-tuple into $h(E)$, with $b=\lfloor k/4\rfloor$.
A test bounded by one may read $h$ and the images under $g$ of at
most $k-b+4\lfloor k/100000\rfloor$ other points.

Replace the law of $g$ by the uniform law. The change in the
expectation of the test times the indicator of retention is at most
$n^{-k/100}$ times the uniform retention probability. The estimate
uses the expectations before dividing by the probability of retention.
-/

open Equiv
open scoped Classical
noncomputable section
namespace Lax998107.Comparison

variable {V : Type} [Fintype V] [DecidableEq V]

def mean (p : Perm V → ℝ) (f : Perm V → ℝ) : ℝ :=
  ∑ g, p g * f g

def hit {b : ℕ} (H : Finset V) (x : Setup.Tuple V b) : ℝ :=
  if ∀ j, x j ∈ H then 1 else 0

def TestBound (p : Perm V → ℝ) (E : Finset V) (b m : ℕ) (δ : ℝ) : Prop :=
  let uniform := fun _ : Perm V => (Fintype.card (Perm V) : ℝ)⁻¹
  let mass := (E.card.descFactorial b : ℝ) / (Fintype.card V).descFactorial b
  ∀ (R : Setup.Tuple V b) (B : Finset V), B.card ≤ m → (∀ j, R j ∉ B) →
    ∀ F : Perm V → Perm V → ℝ, (∀ h g, |F h g| ≤ 1) →
    (∀ h g g' : Perm V, (∀ x ∈ B, g x = g' x) → F h g = F h g') →
    |mean p (fun h => mean p (fun g =>
        hit (E.image h) (Setup.onTuple b g R) * F h g)) -
      mean p (fun h => mean uniform (fun g =>
        hit (E.image h) (Setup.onTuple b g R) * F h g))| ≤ mass * δ

axiom compare :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (p : Perm V → ℝ) (k : ℕ) (E : Finset V),
      let n := Fintype.card V
      Setup.IsLaw p → n₀ ≤ n → 100000000 ≤ Real.log n →
      Setup.mark n ≤ k → (k : ℝ) ≤ (n : ℝ)^((1 : ℝ)/10000) →
      Setup.Precise p k → (n : ℝ)^((49 : ℝ)/100) ≤ E.card →
      TestBound p E (k/4) (k - k/4 + 4*(k/100000)) ((n : ℝ)^(-(k : ℝ)/100))

end Lax998107.Comparison
end
