import Lax998107Proofs.DiameterBatch062
import Lax998107Proofs.DiameterBatch061
import Lax998107Proofs.DiameterBatch053
import Lax998107Proofs.HexSpecification

namespace Lax998107Proofs

-- HexImproved.lean
section

/-!
# An improved diameter bound for alternating groups

The three conclusions use a single absolute constant. Both graph
statements refer to the undirected Cayley graph in Mathlib. The word
statement uses arbitrary generators together with their inverses.
-/
namespace Hexagon

theorem matrices : Matrices := by
  intro V _ _ r σ ξ ν E δ cut D
  obtain ⟨a,b,h⟩ := Variance.approximation D cut.expands
  exact ⟨a,b,_,_,_,D.of_approximation h⟩

theorem lemma_two : Start.Separation ((10:ℝ)^66) Start.constant := separation matrices

theorem bounds : GraphBound ∧ WordBound ∧ SymmetricGraphBound :=
  diameter_from_section_four matrices

/-- The improved diameter estimate for every generating set in degree at least three. -/
theorem diameter :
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
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n)))) :=
  unify bounds

/-- Theorem 1, in the notation of the undirected Cayley graph. -/
theorem alternating_group_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))) :=
  bounds.1

theorem symmetric_group_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))) :=
  bounds.2.2

end Hexagon



end

-- HexVerified.lean
section

/-! # Matching the formulation elaborated with Mathlib alone -/

/-- The estimate for all degrees, both groups and all generating sets.
See `HexSpecification.lean` for the full statement. -/
theorem verified_hexagon_diameter : HexagonSpecification.claim :=
  Hexagon.diameter



end
