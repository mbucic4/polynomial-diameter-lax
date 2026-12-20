import Lax998107Proofs.HexCompression
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch047

namespace Lax998107Proofs

/-! # Passing to a smaller subspace, with no change of alphabet -/
namespace Hexagon
open RotationWord Module Real Finset
open scoped RealInnerProductSpace
variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {U : Submodule ℝ E}
    {B : Action J U} {w : J → ℝ} {n P d : ℕ} {u h : ℝ}

omit [Fintype J] in
theorem Cut.rotation_bound {δ q : ℝ} (c : Cut A U B δ)
    (v : List J) (hq : gap (A.rot v) 1 ≤ q) :
    gap (B.rot v) 1 ≤ (v.length:ℝ)^2*δ^2 + q := by
  have hq' := (gap_nonneg _ _).trans hq
  refine gap_le (by positivity) fun x => ?_
  rw [rot_one,add_mul]
  have ha := dist_triangle (B.rot v x) (U.orthogonalProjectionOnto (A.rot v x.val)) x
  simp only [dist_eq_norm] at ha
  refine ha.trans (add_le_add (c.projected_word v x) ?_)
  have hb := (U.norm_orthogonalProjectionOnto_apply_le (A.rot v x.val - x.val)).trans
    ((apply_gap (A.rot v) 1 x.val).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
  rw [map_sub,U.orthogonalProjectionOnto_mem_subspace_eq_self x] at hb
  exact hb

end Hexagon
