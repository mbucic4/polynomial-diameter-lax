import Lax998107Proofs.DiameterBatch047
import Lax998107Proofs.HexCenterEnergy
import Lax998107Proofs.DiameterBatch053

namespace Lax998107Proofs

/-! # The geometric statement implies the bounded-order alternative

Only the conjugate averages remain in the geometric input. The choice
of the shorter period, polar compression, the energy estimate and
preservation of all the bounds for the next rank are internal.
-/
namespace Hexagon
open RotationWord Real Module
variable {n P : ℕ} {x h : ℝ}

theorem polar_prices (hp : 100 ≤ x) :
    1/x^1202 < 1 ∧ 2*(1/x^1202) ≤ 1/x^1200 ∧
    1/x^1202*x^10 ≤ 1/x^16 := by
  have h₁ : 1 ≤ x := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le h₁
  refine ⟨(div_lt_one (by positivity : 0 < x^1202)).mpr
    ((by linarith only [hp] : 1 < x).trans_le (le_self_pow₀ h₁ (by decide))),?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h₂ : 2 ≤ x^2 := le_trans (by linarith only [hp] : 2 ≤ x) (le_self_pow₀ h₁ (by decide))
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by rw [← pow_add])
  · rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ h₁ (by decide)

theorem energy_price (hp : 100 ≤ x) (hh : 1/x ≤ h) :
    2*x^10*(1/x^16) + 2*x^10*(1/x^16+1/x^16) + (1/x^16+1/x^16)^2 ≤ h/10 := by
  have h₁ : 1 ≤ x := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le h₁
  have hb : 1/x^16 ≤ x^10 := ((div_le_one (by positivity : 0 < x^16)).mpr
    (one_le_pow₀ h₁)).trans (one_le_pow₀ h₁)
  have he : 10*x^10*(1/x^16) ≤ 1/x/10 := by
    rw [← mul_div_assoc,mul_one,show 1/x/10 = 1/(x*10) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have ht := hp.trans (le_self_pow₀ h₁ (by decide : 5 ≠ 0))
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x^11)]
  linarith only [he,hh,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/x^16)]

theorem slice_of_geometry (geo : Geometry) : Slice := by
  intro J E _ _ _ _ n P d u h A w hL he hu _ hh hd s hm
  have b := inner_budget ((by decide : 100 ≤ 100000000).trans (Five.n_of_log _ hL)) he hu
  have hl : 0 < log n := by linarith only [hL]
  obtain ⟨Q,c,hr,hc,hp,hc'⟩ := s.space geo b hl hh hd hm
  have hp' := b.time_large
  have hP := b.time_pos
  obtain ⟨hε,hδ,hγ⟩ := polar_prices hp'
  obtain ⟨B,C⟩ := Polar.make_cut A Q (by positivity) hε hδ hp
  refine ⟨Q,hr,B,C,?_⟩
  have h₀ : 1/(P:ℝ) ≤ h := by
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.degree)
    refine (one_div_le_one_div_of_le hl ?_).trans hh
    exact (log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr b.hD))
  have hβ := s.mean.trans (room_le (by linarith only [hp']) (by decide : 16 ≤ 20))
  have ha (a : J) : ‖remainder Q (A.step a) - remainder Q c‖ ≤
      ‖remainder Q c‖ + (1/(P:ℝ)^16+1/(P:ℝ)^16) := by
    have hv := (hp a c).trans ((mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ 1/(P:ℝ)^1202)).trans hγ)
    exact affine_remainder Q c (A.step a) (A.letter a) hv (hc' a)
  have hvar := mean_energy Q c A.step w (by positivity) hc s.nn s.total hβ ha
  simp only [C.step]
  exact hvar.trans (add_le_add le_rfl (energy_price hp' h₀))

theorem diameter_of_geometry {H A : ℝ} {E e d₁ d₂ : ℕ}
    (hp : 0 < H) (volume : Volume H A d₁)
    (cycles : HexOrder.CycleInput (2*H+2) E e d₂)
    (geo : Geometry) : GraphBound ∧ WordBound ∧ SymmetricGraphBound :=
  diameter_of_slice hp volume cycles (slice_of_geometry geo)

end Hexagon
