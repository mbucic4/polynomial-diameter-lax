import Lax998107Proofs.HexPolarCut

namespace Lax998107Proofs

/-! # Energy lost on the orthogonal complement

Put z = c − Q c. On the complement the affine steps are close to
z − V z. Expanding the square about z makes the linear term the
original drift, which is already small. No symmetry of the letter
law is used.
-/
namespace Hexagon
open RotationWord Finset Module Real
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def remainder (Q : Submodule ℝ E) (c : E) := c - Q.starProjection c

lemma remainder_norm (Q : Submodule ℝ E) (c : E) : ‖remainder Q c‖ ≤ ‖c‖ := by
  unfold remainder
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (norm_split Q c).symm.le

lemma remainder_inner (Q : Submodule ℝ E) (c v : E) :
    ⟪remainder Q c,remainder Q v⟫ = ⟪remainder Q c,v⟫ := by
  have hz : Q.starProjection (remainder Q c) = 0 := by
    rw [remainder,map_sub,Q.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem c),sub_self]
  change ⟪remainder Q c,v-Q.starProjection v⟫ = _
  rw [inner_sub_right,← Q.inner_starProjection_left_eq_right,hz,inner_zero_left,sub_zero]

lemma affine_remainder (Q : Submodule ℝ E) (c v : E) (V : Rot E)
    {ε δ : ℝ}
    (hc : ‖Q.starProjection (V c) - V (Q.starProjection c)‖ ≤ ε)
    (hv : ‖remainder Q (v + V c - c)‖ ≤ δ) :
    ‖remainder Q v - remainder Q c‖ ≤ ‖remainder Q c‖ + (δ+ε) := by
  have he : remainder Q v - remainder Q c =
      -(V (remainder Q c)) + (remainder Q (v+V c-c) +
        (Q.starProjection (V c)-V (Q.starProjection c))) := by
    simp only [remainder,map_add,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add hv hc)))
  rw [norm_neg,V.norm_map]

theorem one_energy (Q : Submodule ℝ E) (c v : E) {δ M : ℝ}
    (hδ : 0 ≤ δ) (hc : ‖c‖ ≤ M)
    (hv : ‖remainder Q v - remainder Q c‖ ≤ ‖remainder Q c‖ + δ) :
    ‖v‖^2 ≤ ‖Q.orthogonalProjectionOnto v‖^2 + 2 * ⟪remainder Q c,v⟫ + (2*M*δ + δ^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [norm_sub_rev,norm_sub_sq_real,remainder_inner] at h
  have hm := mul_le_mul_of_nonneg_right ((remainder_norm Q c).trans hc) hδ
  have hs : ‖v‖^2 = ‖Q.orthogonalProjectionOnto v‖^2 + ‖remainder Q v‖^2 := norm_split Q v
  linarith only [hs,h,hm]

variable [Fintype J]

theorem mean_energy (Q : Submodule ℝ E) (c : E) (v : J → E) (w : J → ℝ)
    {δ M μ : ℝ} (hδ : 0 ≤ δ) (hc : ‖c‖ ≤ M) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ‖∑ i, w i • v i‖ ≤ μ)
    (hv : ∀ i, ‖remainder Q (v i) - remainder Q c‖ ≤ ‖remainder Q c‖ + δ) :
    (∑ i, w i * ‖v i‖^2) ≤ (∑ i, w i * ‖Q.orthogonalProjectionOnto (v i)‖^2) +
      (2*M*μ + 2*M*δ + δ^2) := by
  have he (i : J) : w i * ‖v i‖^2 ≤ w i * ‖Q.orthogonalProjectionOnto (v i)‖^2 +
      2 * ⟪remainder Q c,w i • v i⟫ + w i * (2*M*δ + δ^2) := by
    refine (mul_le_mul_of_nonneg_left (one_energy Q c (v i) hδ hc (hv i)) (hw i)).trans_eq ?_
    rw [real_inner_smul_right]
    ring
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← inner_sum,← sum_mul,ht,one_mul] at h
  have ha := (le_abs_self ⟪remainder Q c,∑ i, w i • v i⟫).trans
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((remainder_norm Q c).trans hc) hm (norm_nonneg _) ((norm_nonneg _).trans hc)))
  linarith only [h,ha]

end
end Hexagon
