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

end Hexagon


end
