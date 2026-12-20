import Lax998107.Diameter
import Lax998107.GroupOrder
import Lax998107Proofs.PolyVerified

namespace Lax998107Proofs

/-! # Diameter in terms of the order of the group

For both families, n! ≤ 2 |G| gives n ≤ 8 log |G|. Since |G| ≥ 3,
a fixed power of log |G| absorbs the factor eight even at degree three.
-/

namespace PolyDiam
open Real

private lemma order_factorial {n : ℕ} (hn : 3 ≤ n) : 2^n ≤ 2 * n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      2^(n+1) = 2^n * 2 := pow_succ _ _
      _ ≤ 2 * n.factorial * (n+1) := Nat.mul_le_mul ih (by omega)
      _ = 2 * (n+1).factorial := by rw [Nat.factorial_succ]; ring

private lemma order_degree {n m : ℕ} (hn : 3 ≤ n) (hm : n.factorial ≤ 2*m) :
    log 3 ≤ log m ∧ (n : ℝ) ≤ 8 * log m := by
  have hf : 6 ≤ n.factorial :=
    (show 6 ≤ Nat.factorial 3 by decide).trans (Nat.factorial_le hn)
  have h₃ : 3 ≤ m := by omega
  have hl := log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast h₃ : (3 : ℝ) ≤ m)
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 2^n ≤ 4*m := (order_factorial hn).trans (by omega)
  have h := log_le_log (by positivity : (0 : ℝ) < 2^n) (by exact_mod_cast h₂ : (2 : ℝ)^n ≤ 4*m)
  rw [log_pow, log_mul (by norm_num) hp.ne'] at h
  have hs : (1 : ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  refine ⟨hl, ?_⟩
  linarith only [h, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4), Diameter.log_three, hl]

/--
---
conclusion: Lax998107.GroupOrder.bound
assumptions:
- Lax998107.Diameter.bound
---
Both families satisfy $n!\le 2|G|$, hence $n\le8\log|G|$.
Since $\log|G|\ge\log 3>1$, a fixed power of $\log|G|$ absorbs
the factor eight, including at degree three.
-/
theorem order_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (alternatingGroup (Fin n)) : ℝ)) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (Equiv.Perm (Fin n)) : ℝ)) ^ C) := by
  obtain ⟨D, hD, H⟩ := Lax998107.Diameter.bound
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 : ℝ) Diameter.log_three
  refine ⟨((k : ℝ)+1)*D, by positivity, ?_⟩
  intro n hn
  have transfer (m : ℕ) (hm : n.factorial ≤ 2*m) :
      (n : ℝ)^D ≤ (log m)^(((k : ℝ)+1)*D) := by
    obtain ⟨hl, hb⟩ := order_degree hn hm
    have hp := zero_lt_one.trans Diameter.log_three
    have hp' := hp.trans_le hl
    have h₈ := hk.le.trans (pow_le_pow_left₀ hp.le hl k)
    rw [Real.rpow_mul hp'.le, Real.rpow_add hp', Real.rpow_natCast, Real.rpow_one]
    exact Real.rpow_le_rpow (Nat.cast_nonneg n)
      (hb.trans (mul_le_mul_of_nonneg_right h₈ hp'.le)) hD.le
  let _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    omega)
  have hs : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have ha : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    rw [two_mul_nat_card_alternatingGroup, hs]
  obtain ⟨hA, hS⟩ := H n hn
  constructor
  · intro S h
    obtain ⟨hc, hd⟩ := hA S h
    exact ⟨hc, hd.trans (transfer _ ha.ge)⟩
  · intro S h
    obtain ⟨hc, hd⟩ := hS S h
    exact ⟨hc, hd.trans (transfer (Nat.card (Equiv.Perm (Fin n))) (by omega))⟩

end PolyDiam
