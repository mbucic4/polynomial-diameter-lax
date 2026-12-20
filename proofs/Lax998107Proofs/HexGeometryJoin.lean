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

end Hexagon
