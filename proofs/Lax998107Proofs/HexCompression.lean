import Lax998107Proofs.DiameterBatch037

namespace Lax998107Proofs

/-! # Compression errors for a word

Insert the orbit of the compressed word after each letter. The error
on a vector in the subspace is quadratic. On the difference of the
two orbits the linear error already gains a second small factor.
-/
namespace Hexagon
open RotationWord Real
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Cut (A : Action J E) (U : Submodule ℝ E) (B : Action J U) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  step : ∀ a, B.step a = U.orthogonalProjectionOnto (A.step a)
  down : ∀ a x, ‖B.letter a (U.orthogonalProjectionOnto x) -
    U.orthogonalProjectionOnto (A.letter a x)‖ ≤ δ * ‖x‖
  up : ∀ a (x : U), ‖(B.letter a x).val - A.letter a x.val‖ ≤ δ * ‖x‖
  sharp : ∀ a (x : U), ‖B.letter a x -
    U.orthogonalProjectionOnto (A.letter a x.val)‖ ≤ δ^2 * ‖x‖

namespace Cut
variable {A : Action J E} {U : Submodule ℝ E} {B : Action J U} {δ u : ℝ} (c : Cut A U B δ)
include c

theorem lift_word (v : List J) (x : U) :
    ‖(B.rot v x).val - A.rot v x.val‖ ≤ (v.length:ℝ)*δ*‖x‖ := by
  induction v with
  | nil => simp [Action.rot,rot_one]
  | cons a v ih =>
    rw [show A.rot (a::v) = A.letter a * A.rot v by simp [Action.rot],
      show B.rot (a::v) = B.letter a * B.rot v by simp [Action.rot],
      rot_mul,rot_mul,List.length_cons,Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.rot v x)).val
      (A.letter a (B.rot v x).val) (A.letter a (A.rot v x.val))
    simp only [dist_eq_norm,norm_difference] at ht
    have h := c.up a (B.rot v x)
    rw [LinearIsometryEquiv.norm_map] at h
    linarith only [ht,ih,h]

theorem projected_letter (a : J) (x : E) (y : U) :
    ‖B.letter a (U.orthogonalProjectionOnto x) - U.orthogonalProjectionOnto (A.letter a x)‖ ≤
      δ^2 * ‖y‖ + δ * ‖x-y.val‖ := by
  let e := fun t => B.letter a (U.orthogonalProjectionOnto t) - U.orthogonalProjectionOnto (A.letter a t)
  have h : e x = e y.val + e (x-y.val) := by
    simp only [e,map_sub]
    abel
  change ‖e x‖ ≤ _
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (c.down a _))
  unfold e
  rw [U.orthogonalProjectionOnto_mem_subspace_eq_self y]
  exact c.sharp a y

theorem projected_word (v : List J) (x : U) :
    ‖B.rot v x - U.orthogonalProjectionOnto (A.rot v x.val)‖ ≤ (v.length:ℝ)^2*δ^2*‖x‖ := by
  induction v with
  | nil => simp [Action.rot,rot_one]
  | cons a v ih =>
    rw [show A.rot (a::v) = A.letter a * A.rot v by simp [Action.rot],
      show B.rot (a::v) = B.letter a * B.rot v by simp [Action.rot],
      rot_mul,rot_mul,List.length_cons,Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.rot v x))
      (B.letter a (U.orthogonalProjectionOnto (A.rot v x.val)))
      (U.orthogonalProjectionOnto (A.letter a (A.rot v x.val)))
    simp only [dist_eq_norm,norm_difference] at ht
    have h := c.projected_letter a (A.rot v x.val) (B.rot v x)
    rw [LinearIsometryEquiv.norm_map,norm_sub_rev (A.rot v x.val)] at h
    have hl := mul_le_mul_of_nonneg_left (c.lift_word v x) c.nonneg
    have hn : 0 ≤ (v.length:ℝ)*δ^2*‖x‖ := by positivity
    linarith only [ht,ih,h,hl,hn]

theorem shifted_word (hu : 0 ≤ u) (hj : ∀ a, ‖A.step a‖ ≤ u) (v : List J) :
    ‖B.shift v - U.orthogonalProjectionOnto (A.shift v)‖ ≤ (v.length:ℝ)^2*δ*u := by
  have he := c.nonneg
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [Action.shift,Action.shift,c.step,map_add,add_sub_add_left_eq_sub,
      List.length_cons,Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.shift v))
      (B.letter a (U.orthogonalProjectionOnto (A.shift v)))
      (U.orthogonalProjectionOnto (A.letter a (A.shift v)))
    simp only [dist_eq_norm,norm_difference] at ht
    have h := (c.down a (A.shift v)).trans (mul_le_mul_of_nonneg_left (A.shift_bound hj v) he)
    have hn : 0 ≤ (v.length:ℝ)*δ*u := by positivity
    linarith only [ht,ih,h,hn,mul_nonneg he hu]

end Cut
end
end Hexagon
