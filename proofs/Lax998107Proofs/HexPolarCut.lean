import Lax998107Proofs.DiameterBatch030
import Lax998107Proofs.HexCompression

namespace Lax998107Proofs

/-! # Compressing a law on its original alphabet

The norm loss of projecting a unit vector is at most the squared
distance to the subspace. This is the quadratic estimate needed in
a long relation. The polar factor commutes with taking transposes.
-/
namespace Hexagon
open RotationWord Module
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε δ : ℝ}

theorem norm_split (Q : Submodule ℝ E) (x : E) :
    ‖x‖^2 = ‖Q.orthogonalProjectionOnto x‖^2 + ‖x-Q.starProjection x‖^2 := by
  have he : x-Q.starProjection x = Qᗮ.starProjection x := by
    rw [sub_eq_iff_eq_add,add_comm,Q.starProjection_add_starProjection_orthogonal]
  rw [he]
  exact Q.norm_sq_eq_add_norm_sq_projection x

namespace Polar

def restricted (Q : Submodule ℝ E) (V : Rot E) : Q →ₗ[ℝ] Q :=
  Q.orthogonalProjectionOnto.toLinearMap.comp (V.toLinearEquiv.toLinearMap.comp Q.subtype)

lemma transpose_restricted (Q : Submodule ℝ E) (V : Rot E) (x y : Q) :
    ⟪restricted Q V x,y⟫ = ⟪x,restricted Q V⁻¹ y⟫ := by
  change ⟪Q.orthogonalProjectionOnto (V x.val),y⟫ =
    ⟪x,Q.orthogonalProjectionOnto (V⁻¹ y.val)⟫
  rw [Q.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Q.inner_orthogonalProjectionOnto_eq_of_mem_left,← V.inner_map_map x.val (V⁻¹ y.val),
    ← rot_mul,mul_inv_cancel,rot_one]

lemma restricted_le (Q : Submodule ℝ E) (V : Rot E) (x : Q) :
    ‖restricted Q V x‖ ≤ ‖x‖ :=
  (Q.norm_orthogonalProjectionOnto_apply_le (V x.val)).trans_eq (V.norm_map _)

lemma restricted_lower (Q : Submodule ℝ E) (V : Rot E)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (x : Q) : (1-ε^2)*‖x‖ ≤ ‖restricted Q V x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos := norm_pos_iff.mpr hx
  apply le_of_mul_le_mul_right _ hpos
  have h := hc x.val
  rw [Q.starProjection_eq_self_iff.mpr x.property,norm_sub_rev] at h
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h₂
  have hp := norm_split Q (V x.val)
  rw [V.norm_map] at hp
  have h₃ := mul_le_mul_of_nonneg_left (restricted_le Q V x) (norm_nonneg (restricted Q V x))
  change (1-ε^2)*‖x.val‖*‖x.val‖ ≤ ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖
  change ‖Q.orthogonalProjectionOnto (V x.val)‖*‖Q.orthogonalProjectionOnto (V x.val)‖ ≤
    ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖ at h₃
  linarith only [hp,h₂,h₃]

lemma upward (Q : Submodule ℝ E) (V : Rot E) (R : Rot Q)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (hr : ∀ x, ‖R x - restricted Q V x‖ ≤ ε^2*‖x‖) (x : Q) :
    ‖(R x).val - V x.val‖ ≤ (ε^2+ε)*‖x‖ := by
  have hs := hc x.val
  rw [Q.starProjection_eq_self_iff.mpr x.property] at hs
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q.starProjection (V x.val)) _).trans
    (add_le_add (hr x) hs)

lemma downward (Q : Submodule ℝ E) (V : Rot E) (R : Rot Q)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (hr : ∀ x, ‖R x - restricted Q V x‖ ≤ ε^2*‖x‖) (x : E) :
    ‖R (Q.orthogonalProjectionOnto x) - Q.orthogonalProjectionOnto (V x)‖ ≤
      (ε^2+ε)*‖x‖ := by
  let y := Q.orthogonalProjectionOnto x
  have h := Q.norm_orthogonalProjectionOnto_apply_le (Q.starProjection (V x) - V (Q.starProjection x))
  have he : Q.orthogonalProjectionOnto (Q.starProjection (V x)) = Q.orthogonalProjectionOnto (V x) :=
    Q.orthogonalProjectionOnto_mem_subspace_eq_self (Q.orthogonalProjectionOnto (V x))
  have hs := h.trans (hc x)
  rw [map_sub,he,norm_sub_rev] at hs
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (restricted Q V y) _).trans (add_le_add ?_ hs)
  exact (hr _).trans (mul_le_mul_of_nonneg_left (Q.norm_orthogonalProjectionOnto_apply_le x)
    (sq_nonneg _))

theorem make_cut (A : Action J E) (Q : Submodule ℝ E)
    (he : 0 ≤ ε) (he' : ε < 1) (hd : 2*ε ≤ δ)
    (hc : ∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
      ε * ‖x‖) :
    ∃ B : Action J Q, Cut A Q B δ := by
  have hl := mul_le_of_le_one_right he he'.le
  have hq : ε^2 < 1 := by linarith only [he',hl]
  have hδ : ε ≤ δ := by linarith only [he,hd]
  have hs : ε^2+ε ≤ δ := by linarith only [hl,hd]
  choose R hR hB using fun a => exists_factor (restricted Q (A.letter a))
    (sq_nonneg ε) hq (restricted_lower _ _ (hc a)) (restricted_le _ _)
  have inv (a : J) : R (A.rev a) = (R a)⁻¹ := by
    have hr := hR (A.rev a)
    rw [A.undo] at hr
    exact transpose (transpose_restricted Q (A.letter a)) (hR a) hr
  let B : Action J Q := ⟨R,fun a => Q.orthogonalProjectionOnto (A.step a),A.rev,inv⟩
  refine ⟨B,he.trans hδ,fun _ => rfl,?_,?_,?_⟩
  · intro a x
    exact (downward _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · intro a x
    exact (upward _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · intro a x
    exact (hB a x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hδ _) (norm_nonneg _))

end Polar
end
end Hexagon
