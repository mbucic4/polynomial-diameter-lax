import Lax998107Proofs.HexGeometryJoin
import Lax998107Proofs.DiameterBatch045
import Lax998107Proofs.DiameterBatch050
import Lax998107Proofs.DiameterBatch046
import Lax998107Proofs.DiameterBatch047

namespace Lax998107Proofs

/-! # Reduction to the growth estimates

Both order alternatives are unconditional. The only input to the
first theorem is the growth assertion at a single large constant.
The second theorem splits this into estimates on ordered tuples.
-/
namespace Hexagon
open Real Induct Start

theorem diameter_of_volume {H A : ℝ} {d : ℕ} (hp : 0 < H)
    (h : Volume H A d) : GraphBound ∧ WordBound ∧ SymmetricGraphBound := by
  obtain ⟨E,d',hc⟩ := HexOrder.cycle_input (by linarith : 0 < 2*H+2)
  exact diameter_of_geometry hp h hc HexRotation.verified_geometry

theorem diameter_of_estimates {H A B C c : ℝ}
    (hH : exp (exp 100000) ≤ H) (hA : A < H) (hB : 0 ≤ B) (hC : 1 ≤ C) (hc : 0 < c)
    (s : Separation A C) (f : First H B) (p : Prefix c) :
    GraphBound ∧ WordBound ∧ SymmetricGraphBound :=
  diameter_of_volume ((exp_pos _).trans_le hH)
    (Induct.volume hH hc (le_trans (by norm_num) (cost_ge hC)) hB (initial s hA hC) f p)

end Hexagon
