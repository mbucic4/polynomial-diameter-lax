import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Lax998107Proofs

/-! # The polynomial bound in Mathlib notation

This module imports only Mathlib. Each assertion uses one exponent
uniform over both groups, all degrees at least three and all generators.
-/
namespace PolynomialSpecification

/-- Theorem 1 together with its symmetric group consequence. -/
def claim : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C)

/-- The signed word formulation, using only natural numbers for lengths
and exponents. Each generator set is arbitrary. -/
def signedWords : Prop :=
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g)

end PolynomialSpecification
