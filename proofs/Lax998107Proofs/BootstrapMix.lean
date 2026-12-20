import Lax998107Proofs.DiameterBatch011

namespace Lax998107Proofs

/-!
# Turning a pointwise lower bound into an accurate symmetric law

Every row contains half the uniform law. Removing that common part
leaves a nonnegative measure of mass one half. A test bounded by one
therefore gives a residual test bounded by one half after one step.
-/

namespace Sixteen
open WordBall LowDegree Law Law.Prob Finset

def Mix {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ ∀ x y : Tuple V k,
    1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k : ℕ}

private theorem half_test (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y)
    (x : Tuple V k) (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) / 2| ≤
      1/2 := by
  let M : ℝ := Fintype.card (Tuple V k)
  let c := 1 / (2*M)
  have hM : 0 < M := by
    unfold M
    rw [label_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have hc : (∑ _y : Tuple V k, c) = 1/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change M * (1 / (2*M)) = 1/2
    field_simp
  have htot : ∑ y, p.imageMass x y = 1 := by
    have h := p.E_image x (fun _ => 1)
    simp only [E_const, mul_one] at h
    exact h.symm
  have hu : (unif V).E (fun g => f (onTuple k g x)) / 2 = ∑ y, c * f y := by
    rw [E_unif, sum_div]
    refine sum_congr rfl fun y _ => ?_
    change M⁻¹ * f y / 2 = (1 / (2*M)) * f y
    ring
  rw [E_image, hu, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, (p.imageMass x y - c) := by
      refine sum_le_sum fun y _ => ?_
      have hnn : 0 ≤ p.imageMass x y - c := sub_nonneg.mpr (hp x y)
      rw [← sub_mul, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (hf y)
    _ = _ := by rw [sum_sub_distrib, htot, hc]; norm_num

private theorem two_steps (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k, 1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y) :
    (p.thenP p).Err k (1/2) := by
  have he : p.Err k 1 := by
    intro x f hf
    have hr := abs_le.mp (half_test p hn hp x f hf)
    have hu := abs_le.mp ((unif V).abs_E_le (fun g => f (onTuple k g x)) (fun _ => hf _))
    exact abs_le.mpr ⟨by linarith only [hr.1,hu.2], by linarith only [hr.2,hu.1]⟩
  intro x f hf
  let c := (∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y) / 2
  let F (y : Tuple V k) := p.E (fun g => f (onTuple k g y))
  have hF (y) : |F y - c| ≤ 1/2 := by
    have h := half_test p hn hp y f hf
    rw [E_unif] at h
    exact h
  have hh := he.scaled (by norm_num : (0 : ℝ) ≤ 1/2) x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right, one_mul] at hh
  rw [← unif_thenP p, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hh

/-- The argument gives the stated radius without using the large-n
assumption of the surrounding induction. -/
theorem bootstrap_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hk : 6 ≤ k)
    (hn : k ≤ Fintype.card V) (h : Mix S W k) : Ready S (100*k*W) k := by
  have _ := hL
  obtain ⟨p,hp,hentry⟩ := h
  obtain ⟨σ,herr,hσ,hinv⟩ := Law.Prob.amplify hs (two_steps p hn hentry)
    (by norm_num) (hp.thenP hp) (25*k) (by omega)
  rw [show 2*(25*k)*(W+W) = 100*k*W by ring] at hσ
  refine ⟨σ,hσ,hinv,(accurate_iff σ k).mpr ?_⟩
  intro x f hf
  calc
    _ ≤ (1/2 : ℝ)^(25*k) := herr x f hf
    _ ≤ Real.exp (-1/2)^(25*k) :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
    _ ≤ Real.exp (-10 * k) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ 2 * Real.exp (-10 * k) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

end Sixteen
