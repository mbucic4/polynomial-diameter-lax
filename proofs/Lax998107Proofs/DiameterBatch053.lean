import Lax998107Proofs.HexProject
import Lax998107Proofs.HexConclusion

namespace Lax998107Proofs

-- HexSlice.lean
section

/-! # A geometric sufficient condition for the remaining rank drop -/
namespace Hexagon
open RotationWord Module Real

/-- It suffices to find a proper compression with small energy loss.
All bounds on words in the smaller law follow from the letter estimates. -/
def Slice : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P d : ℕ} {u h : ℝ} (A : Action J E) (w : J → ℝ),
    100000000 ≤ log n → P = n^100000000000 → u = (n:ℝ)^1000000000 →
    1 ≤ d → 1/log n ≤ h → (d:ℝ) ≤ 2/h → Stage A w n P d u h → Middle A n P →
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Cut A U B (1/(P:ℝ)^1200) ∧
        (∑ a, w a * ‖A.step a‖^2) ≤ (∑ a, w a * ‖B.step a‖^2) + h/10

end Hexagon


end
