import Lax998107Proofs.DiameterBatch029
import Lax998107Proofs.DiameterBatch027

namespace Lax998107Proofs

/-! # Graph and word forms of the improved bound -/
namespace Hexagon
open Real Diameter WordBall Equiv
open scoped Pointwise

def GraphBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ exp (C * log n * log (2 + log (log n)))

def WordBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Finset (Perm (Fin n)),
        Subgroup.closure (S : Set (Perm (Fin n))) = alternatingGroup (Fin n) →
      ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Perm (Fin n)),
        (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
        (w.length:ℝ) ≤ exp (C * log n * log (2 + log (log n))) ∧ w.prod = g

end Hexagon
