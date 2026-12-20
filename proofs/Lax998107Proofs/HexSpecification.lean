import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Lax998107Proofs

/-! # The improved bound in Mathlib notation

This module imports no part of the proof. Its proposition requires
one constant uniform over generators, over all degrees at least three,
and over the two groups. The word bound is for the alternating group.
-/
namespace HexagonSpecification

def claim : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n)))) ∧
      (∀ S : Finset (Equiv.Perm (Fin n)),
        Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
        ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))) ∧
          w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))))

end HexagonSpecification
