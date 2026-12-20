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

theorem conditional_diameter {H A : ℝ} {E e d₁ d₂ : ℕ}
    (hp : 0 < H) (volume : Volume H A d₁)
    (cycles : HexOrder.CycleInput (2*H+2) E e d₂)
    (drop : RankDrop) :
    GraphBound ∧ WordBound ∧ SymmetricGraphBound := by
  have ho : LargeOrder (2*H+2) (HexOrder.exponent (2*H+2) (E+3) (e*4))
      (max d₂ ⌈exp (2*H+2+1)⌉₊) :=
    HexOrder.large_order_of_cycles (by linarith only [hp] : 0 < 2*H+2) cycles
  have ha : AlternatingBound := diameter_from_blocks hp volume ho (quadratic_exit drop)
  exact ⟨graph ha,words ha,HexSym.symmetric_graph ha⟩

end Hexagon
