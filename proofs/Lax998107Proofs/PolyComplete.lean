import Lax998107Proofs.DiameterBatch077
import Lax998107Proofs.DiameterBatch070
import Lax998107Proofs.PolyShortLists

namespace Lax998107Proofs

/-!
# Polynomial diameter of the alternating and symmetric groups

The constant is common to both groups and all generating sets.
The graph is Mathlib's undirected multiplicative Cayley graph.
-/

namespace PolyDiam

/-- Theorem 1 of the proposed proof, with the index-two extension. -/
theorem polynomial_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C) := by
  obtain ⟨_,h⟩ := ManyStep.verified
  exact reduction h Short.product_step Switch.verified

/-- The alternating group formulation with no additional hypotheses. -/
theorem theorem_one :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C := by
  obtain ⟨C,hC,h⟩ := polynomial_diameter
  exact ⟨C,hC,fun n hn => (h n hn).1⟩

theorem symmetric_group_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C := by
  obtain ⟨C,hC,h⟩ := polynomial_diameter
  exact ⟨C,hC,fun n hn => (h n hn).2⟩

end PolyDiam
