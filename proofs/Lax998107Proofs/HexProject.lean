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

theorem Stage.reduce (s : Stage A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h)
    (ht : finrank ℝ U < finrank ℝ E) (c : Cut A U B (1/(P:ℝ)^1200))
    (hv : (∑ a, w a * ‖A.step a‖^2) ≤ (∑ a, w a * ‖B.step a‖^2) + h/10) :
    Stage B w n P d u h := by
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  have h₀ := (one_div_pos.mpr hl).trans_le hh
  have hr : (2:ℝ)^(finrank ℝ E) ≤ (P:ℝ)^2 := by
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 100).trans_le b.degree)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) s.rank).trans
      ((rank_factor hn hh hl hd).trans (pow_le_pow_left₀ hn.le (Nat.cast_le.mpr b.hD) _))
  refine ⟨ht.le.trans s.rank,s.nn,s.total,?_,?_,?_,?_,?_⟩
  · intro a
    rw [c.step]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans (s.jump _)
  · have hm := (U.norm_orthogonalProjectionOnto_apply_le
        (∑ a, w a • A.step a)).trans s.mean
    simp only [c.step,← map_smul,← map_sum]
    exact hm.trans ((le_add_of_nonneg_right (by unfold room; positivity)).trans
      (double_room hp ht))
  · have ha : (finrank ℝ U:ℝ)+1 ≤ (finrank ℝ E:ℝ) := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right ha h₀.le,s.variance,hv]
  · intro x
    simp only [c.step,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact s.direction x.val
  · intro v hlen
    obtain ⟨m,hm,hm',hg,hy⟩ := s.powers v hlen
    have hlen' : (repeatWord v m).length ≤ P^102 := by
      rw [repeat_length]
      exact repeat_cost b.hD hm' hlen
    obtain ⟨hg',hy'⟩ := word_errors hp hr b.to_time hlen'
    have he (C : Action J E) : C.rot (repeatWord v m) = C.rot v ^ m := repeat_eval C.letter v m
    rw [← he] at hg
    refine ⟨m,hm,hm',?_,?_⟩
    · rw [show B.rot v ^ m = B.rot (repeatWord v m) from (repeat_eval B.letter v m).symm]
      exact (c.rotation_bound _ hg).trans
        ((add_le_add hg' le_rfl).trans (double_room hp ht))
    · have hh' := (c.shifted_word b.pos.le s.jump (repeatWord v m)).trans hy'
      have hh'' := (U.norm_orthogonalProjectionOnto_apply_le _).trans hy
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh' hh'').trans (double_room hp ht))

end Hexagon
