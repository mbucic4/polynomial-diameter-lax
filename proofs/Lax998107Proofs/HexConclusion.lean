import Lax998107Proofs.DiameterBatch036
import Lax998107Proofs.HexGraph
import Lax998107Proofs.DiameterBatch050
import Lax998107Proofs.DiameterBatch040

namespace Lax998107Proofs

/-! # Conditional diameter theorem for the Hexagon extension -/
namespace Hexagon
open Equiv Real SimpleGraph

def SymmetricGraphBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Set (Perm (Fin n)), Subgroup.closure S = ⊤ →
      (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤
        exp (C * log n * log (2 + log (log n)))

end Hexagon
