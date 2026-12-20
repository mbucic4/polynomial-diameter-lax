import Lax998107Proofs.DiameterBatch006

namespace Lax998107Proofs

-- LargeNums.lean
section

/-!
# Numerical estimates for Lemma 10, parts (2) and (3)

We use exp (−1000 L²) for both the norm threshold and the exceptional
fraction. This allows the same estimate in the two ranges. Only the
choice of the contraction rate and the walk length will differ.
-/

open LayerNorm
namespace Ten
noncomputable section

private def threshold (L : ℝ) := Real.exp (-1000 * L^2)

private lemma powers {L : ℝ} (hL : 100000000 ≤ L) :
    L ≤ L^2 ∧ 4000 * L^3 + 1 ≤ L^4 ∧ 4000 * L^2 + 1 ≤ L^4 := by
  have hl : 1 ≤ L := by linarith
  have h₂ : L ≤ L^2 := by nlinarith
  have h₃ : L^2 ≤ L^3 := pow_le_pow_right₀ hl (by decide)
  have h₄ := mul_le_mul_of_nonneg_right hL (show 0 ≤ L^3 by positivity)
  exact ⟨h₂, by linarith, by linarith⟩

/-- Since (m-i)L ≥ m and D-1 ≥ 4000 L³, the exponent in beta²
has magnitude at least 4000 L², even if m is much larger than D. -/
private lemma layer_estimate {m i D : ℕ} {L : ℝ} (hL : 100000000 ≤ L)
    (hm : 0 < m) (hgap : (m : ℝ) ≤ ((m-i : ℕ) : ℝ) * L) (hD : L^4 ≤ D) :
    max (2 * Real.exp (-10 * D)) (beta m i (D-2)) ≤ Real.exp (-2000 * L^2) := by
  obtain ⟨h₂,h₃,h₄⟩ := powers hL
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hδ : 4000 * L^3 ≤ ((D-2+1 : ℕ) : ℝ) := by
    have hh : (D : ℝ) ≤ ((D-2+1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show D ≤ D-2+1+1 by omega)
    linarith only [h₃,hD,hh]
  let d := ((D-2+1 : ℕ) : ℝ)
  have he : 4000 * L^2 ≤ ((m-i : ℕ) : ℝ) * (d / m) := by
    rw [← mul_div_assoc, le_div_iff₀ hm']
    calc
      _ ≤ 4000 * L^2 * (((m-i : ℕ) : ℝ) * L) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = ((m-i : ℕ) : ℝ) * (4000 * L^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity)
  apply max_le
  · calc
      _ ≤ Real.exp 1 * Real.exp (-10 * D) := by
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1])
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        linarith only [h₄,hD,sq_nonneg L]
  · have hx : max (1 - d / m) 0 ≤ Real.exp (-(d/m)) :=
      max_le (le_trans (by linarith only) (Real.add_one_le_exp _)) (Real.exp_pos _).le
    apply (sq_le_sq₀ (beta_nonneg _ _ _) (Real.exp_pos _).le).mp
    rw [beta_sq]
    refine (pow_le_pow_left₀ (le_max_right _ _) hx (m-i)).trans ?_
    rw [← Real.exp_nat_mul,sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [he]

private lemma common_error {n m k D i F : ℕ} {T L : ℝ}
    (hn : 2 ≤ n) (hlog : L = Real.log n) (hL : 100000000 ≤ L)
    (hm : (m : ℝ) ≤ T - 1) (hk : k = m - ⌈T/L⌉₊)
    (hD : L^4 ≤ D) (hi : i < k) (hF : (F : ℝ) ≤ n) :
    (max (2 * Real.exp (-10 * D)) (beta m i (D-2)))^2 *
        ((F : ℝ) + (n : ℝ)^((1 : ℝ)+m-T)) ≤ threshold L * threshold L ^ 2 := by
  have hp : 0 < L := by linarith only [hL]
  have hm' : 0 < m := by omega
  have hgap : (m : ℝ) ≤ ((m-i : ℕ) : ℝ) * L := by
    have hceil : ⌈T/L⌉₊ ≤ m-i := by omega
    have h := (div_le_iff₀ hp).mp ((Nat.le_ceil (T/L)).trans (Nat.cast_le.mpr hceil))
    linarith only [h,hm]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ)^((1 : ℝ)+m-T) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn']) ?_
    linarith only [hm]
  have hs : (F : ℝ) + (n : ℝ)^((1 : ℝ)+m-T) ≤ Real.exp (2*L) := by
    rw [two_mul, Real.exp_add, hlog, Real.exp_log (by positivity)]
    nlinarith only [hn',hF,hpow]
  have he := layer_estimate (i := i) hL hm' hgap hD
  have hx := pow_le_pow_left₀ (le_trans (beta_nonneg _ _ _) (le_max_right _ _)) he 2
  refine (mul_le_mul hx hs (by positivity) (by positivity)).trans ?_
  unfold threshold
  rw [sq (Real.exp _),sq (Real.exp _),← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [(powers hL).1,hL]

private lemma ratio_le {n i F : ℕ} {u : ℝ}
    (hn : 1000 ≤ (n : ℝ)) (hi : i ≤ F) (hF : (F : ℝ) ≤ n / 2)
    (hu : u ≤ 1) (hcap : (F : ℝ) + 1 ≤ u * ((n : ℝ) - 1)) :
    (((F-i : ℕ) : ℝ)+1) / (((n-i : ℕ) : ℝ)-1) ≤ u := by
  have hi' : (i : ℝ) ≤ F := by exact_mod_cast hi
  have hin : i ≤ n := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  rw [Nat.cast_sub hi, Nat.cast_sub hin, div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg i)]

private lemma diag_le {n m : ℕ} {T L : ℝ} (hn : 2 ≤ n)
    (hlog : L = Real.log n) (hL : 100000000 ≤ L) (hm : (m : ℝ) ≤ T - 1) :
    (n : ℝ)^((m : ℝ)-T) ≤ Real.exp (-L) := by
  rw [Real.rpow_def_of_pos (by positivity), ← hlog, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ L by linarith)]

private lemma log_estimates {n : ℕ} {L : ℝ} (hn : 2 ≤ n)
    (hlog : L = Real.log n) (hL : 100000000 ≤ L) :
    1000 ≤ (n : ℝ) ∧ threshold L ≤ Real.exp (-L) ∧
      Real.exp (-L) ≤ Real.exp (-L / 1000) ∧ Real.exp (-L / 1000) ≤ 1/100 := by
  have h₁ := Real.add_one_le_exp L
  have he : Real.exp L = n := by rw [hlog,Real.exp_log (by positivity)]
  refine ⟨by linarith, Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr (by linarith), ?_⟩
  · linarith only [hL,(powers hL).1]
  · have hh : 100 * Real.exp (-L / 1000) ≤ 1 := calc
      _ ≤ Real.exp (L/1000) * Real.exp (-L/1000) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (L/1000)])
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,show L/1000 + -L/1000 = 0 by ring,Real.exp_zero]
    linarith only [hh]

/-- If q log r ≤ −H − 3L, the factor k, the square root and the
exceptional term together still leave the bound exp (−H). -/
private lemma final_estimate {n k q : ℕ} {L H r : ℝ}
    (hn : 2 ≤ n) (hlog : L = Real.log n) (hL : 100000000 ≤ L)
    (hk : k ≤ n) (hH : H ≤ 100 * L^2) (hq : (q : ℝ) ≤ 1001 * L^2)
    (hr : r^q ≤ Real.exp (-H - 3*L)) :
    (k : ℝ) * (q * threshold L + r^q * Real.sqrt n) ≤ Real.exp (-H) := by
  have he : Real.exp L = n := by rw [hlog,Real.exp_log (by positivity)]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ Real.exp L := he.symm ▸ (Nat.cast_le.mpr hk : (k : ℝ) ≤ n)
  have hs : Real.sqrt n ≤ Real.exp L := by
    rw [he]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg n)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hn']
  have hq' : (q : ℝ) ≤ Real.exp (3*L) := calc
    _ ≤ 1001 * L^2 := hq
    _ ≤ Real.exp L * Real.exp L^2 :=
      mul_le_mul (by linarith [Real.add_one_le_exp L])
        (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp L]) 2)
        (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [sq,← Real.exp_add,← Real.exp_add]; congr 1; ring
  have hfirst : (q : ℝ) * threshold L ≤ Real.exp (-H - 2*L) := by
    refine (mul_le_mul_of_nonneg_right hq' (Real.exp_pos (-1000 * L^2)).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hH,hL,(powers hL).1]
  have hsecond : r^q * Real.sqrt n ≤ Real.exp (-H - 2*L) := by
    refine (mul_le_mul hr hs (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (k : ℝ) * (2 * Real.exp (-H - 2*L)) := by
      rw [two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ ≤ Real.exp L * (Real.exp L * Real.exp (-H - 2*L)) :=
      mul_le_mul hk' (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

/-- Part (2). The rate r = exp (−L/3000) suffices for 200000 steps. -/
theorem case_two (n m k D i F : ℕ) (T : ℝ) (hn : 2 ≤ n)
    (hL : 100000000 ≤ Real.log n) (hT : 2 ≤ T)
    (hm : m = ⌊T-1⌋₊) (hk : k = m - ⌈T / Real.log n⌉₊)
    (hD : D = ⌈Real.log n ^ 4⌉₊) (hi : i < k) (hmF : m ≤ F)
    (hF : (F : ℝ) ≤ (n : ℝ)^((999 : ℝ)/1000)) :
    ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      ((((F-i : ℕ) : ℝ)+1) / (((n-i : ℕ) : ℝ)-1) +
        (n : ℝ)^((m : ℝ)-T) + δ ≤ r^2) ∧
      (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F : ℝ) + (n : ℝ)^((1 : ℝ)+m-T)) ≤ p * δ^2 ∧
      (k : ℝ) * (200000 * p + r^200000 * Real.sqrt n) ≤ (n : ℝ)^(-50 : ℝ) := by
  let L := Real.log n
  let w := Real.exp (-L / 1000)
  have he : Real.exp L = n := Real.exp_log (by positivity)
  have hm' : (m : ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hT])
  have hD' : L^4 ≤ D := by rw [hD]; exact Nat.le_ceil _
  obtain ⟨hn',hp,hw₁,hw₂⟩ := log_estimates (L := L) hn rfl hL
  have hw : w ≤ 1/100 := hw₂
  have hw₀ : 1 ≤ w * n := by
    calc
      _ = Real.exp (-L) * (n : ℝ) := by
        rw [← he, ← Real.exp_add,neg_add_cancel,Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hw₁ (by positivity)
  have hFw : (F : ℝ) ≤ w * n := calc
    _ ≤ (n : ℝ)^((999 : ℝ)/1000) := hF
    _ = Real.exp (L * (999/1000)) := Real.rpow_def_of_pos (by positivity) _
    _ = Real.exp (-L/1000) * Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    _ = _ := by rw [he]
  have hhalf : (F : ℝ) ≤ n / 2 := by
    linarith only [hn',hFw,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg n)]
  have hFn : (F : ℝ) ≤ n := by linarith only [hhalf,hn']
  refine ⟨threshold L,threshold L,Real.exp (-L/3000),Real.exp_pos _,(Real.exp_pos _).le,
    ?_,common_error hn rfl hL hm' hk hD' hi hFn,?_⟩
  · have hratio := ratio_le (u := 3*w) hn' (show i ≤ F by omega) hhalf
      (by linarith only [hw]) (by linarith only [hw₀,hw,hFw])
    have hdiag : (n : ℝ)^((m : ℝ)-T) ≤ w := (diag_le hn rfl hL hm').trans hw₁
    have hsmall : threshold L ≤ w := hp.trans hw₁
    refine (add_le_add (add_le_add hratio hdiag) hsmall).trans ?_
    calc
      _ = 5*w := by ring
      _ ≤ Real.exp (L/3000) * w := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact le_trans (by unfold L; linarith only [hL]) (Real.add_one_le_exp _)
      _ = _ := by unfold w; rw [sq,← Real.exp_add,← Real.exp_add]; congr 1; ring
  · have hkn : k ≤ n := by
      have h : F ≤ n := by exact_mod_cast hFn
      omega
    have htarget : (n : ℝ)^(-50 : ℝ) = Real.exp (-(50*L)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; unfold L; congr 1; ring
    rw [htarget]
    have hq : ((200000 : ℕ) : ℝ) ≤ 1001 * L^2 := by
      norm_num
      unfold L
      linarith only [hL,(powers hL).1]
    have hr : Real.exp (-L/3000)^200000 ≤ Real.exp (-(50*L) - 3*L) := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      unfold L
      linarith only [hL]
    have hH : 50*L ≤ 100 * L^2 := by unfold L; linarith only [hL,(powers hL).1]
    simpa only [Nat.cast_ofNat] using final_estimate hn rfl hL hkn hH hq hr

/-- Part (3). Here r = exp (−1/5) is independent of n. -/
theorem case_three (n m k D i F : ℕ) (T : ℝ) (hn : 2 ≤ n)
    (hL : 100000000 ≤ Real.log n) (hT : 2 ≤ T)
    (hm : m = ⌊T-1⌋₊) (hk : k = m - ⌈T / Real.log n⌉₊)
    (hD : D = ⌈Real.log n ^ 4⌉₊) (hi : i < k) (hmF : m ≤ F)
    (hF : (F : ℝ) ≤ 49/100 * n) :
    let q := ⌈1000 * Real.log n ^ 2⌉₊
    ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      ((((F-i : ℕ) : ℝ)+1) / (((n-i : ℕ) : ℝ)-1) +
        (n : ℝ)^((m : ℝ)-T) + δ ≤ r^2) ∧
      (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F : ℝ) + (n : ℝ)^((1 : ℝ)+m-T)) ≤ p * δ^2 ∧
      (k : ℝ) * ((q : ℝ) * p + r^q * Real.sqrt n) ≤ (n : ℝ)^(-100 * Real.log n) := by
  intro q
  let L := Real.log n
  have hm' : (m : ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hT])
  have hD' : L^4 ≤ D := by rw [hD]; exact Nat.le_ceil _
  obtain ⟨hn',hp,hw₁,hw₂⟩ := log_estimates (L := L) hn rfl hL
  have hhalf : (F : ℝ) ≤ n / 2 := by linarith only [hF,hn']
  have hFn : (F : ℝ) ≤ n := by linarith only [hhalf,hn']
  refine ⟨threshold L,threshold L,Real.exp (-1/5),Real.exp_pos _,(Real.exp_pos _).le,
    ?_,common_error hn rfl hL hm' hk hD' hi hFn,?_⟩
  · have hratio := ratio_le (u := 1/2) hn' (show i ≤ F by omega) hhalf
      (by norm_num) (by linarith only [hF,hn'])
    have hsmall : Real.exp (-L) ≤ 1/100 := hw₁.trans hw₂
    have hdiag := (diag_le hn rfl hL hm').trans hsmall
    refine (add_le_add (add_le_add hratio hdiag) (hp.trans hsmall)).trans ?_
    rw [sq, ← Real.exp_add]
    exact le_trans (by norm_num) (Real.add_one_le_exp _)
  · have hkn : k ≤ n := by
      have h : F ≤ n := by exact_mod_cast hFn
      omega
    have htarget : (n : ℝ)^(-100 * Real.log n) = Real.exp (-(100*L^2)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; unfold L; congr 1; ring
    rw [htarget]
    have hq : (q : ℝ) ≤ 1001 * L^2 := by
      refine (Nat.ceil_lt_add_one (show 0 ≤ 1000 * L^2 by positivity)).le.trans ?_
      unfold L
      linarith only [hL,(powers hL).1]
    refine final_estimate hn rfl hL hkn le_rfl hq ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hq' : 1000 * L^2 ≤ (q : ℝ) := Nat.le_ceil _
    unfold L at hq' ⊢
    linarith only [hq',hL,(powers hL).1]

end
end Ten


end

-- Overlap.lean
section

/-!
# From a uniform error bound to a pointwise lower bound

After a sample from p, apply the inverse of an independent sample.
The probability of taking x to y is then the inner product of the two
image distributions. Their pointwise minimum has mass at least 3/4,
so Cauchy--Schwarz gives the required lower bound.
-/

namespace Ten
open Finset LowDegree Law

theorem overlap {X : Type*} [Fintype X] [Nonempty X] (a b : X → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hea : ∑ z, |a z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8)
    (heb : ∑ z, |b z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8) :
    1 / (2 * (Fintype.card X : ℝ)) ≤ ∑ z, a z * b z := by
  let c := (Fintype.card X : ℝ)⁻¹
  let d (z : X) := min (a z) (b z)
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : 3/4 ≤ ∑ z, d z := calc
    _ ≤ ∑ z, (c - |a z - c| - |b z - c|) := by
      unfold c
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hn.ne']
      linarith only [hea,heb]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => le_min ?_ ?_
      · linarith only [neg_le_abs (a z - c), abs_nonneg (b z - c)]
      · linarith only [neg_le_abs (b z - c), abs_nonneg (a z - c)]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hprod : (∑ z, d z ^ 2) ≤ ∑ z, a z * b z := by
    refine sum_le_sum fun z _ => ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (ha z) (hb z)) (ha z)
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hmass 2, hcs,
    mul_le_mul_of_nonneg_left hprod hn.le]

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem image_nonneg (p : Prob V) (x y : Tuple V k) : 0 ≤ p.imageMass x y := by
  refine sum_nonneg fun g _ => ?_
  split
  · exact p.nonneg _
  · exact le_rfl

theorem image_indicator (p : Prob V) (x y : Tuple V k) :
    p.imageMass x y = p.E (fun g => if onTuple k g x = y then (1 : ℝ) else 0) := by
  simp only [Prob.imageMass, Prob.E, mul_ite, mul_one, mul_zero]

theorem reverse_image (p : Prob V) (x y : Tuple V k) :
    p.reverse.imageMass x y = p.imageMass y x := by
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple k g x = y then p.w g⁻¹ else 0) =
    (if onTuple k g⁻¹ y = x then p.w g⁻¹ else 0)
  have he : onTuple k g x = y ↔ onTuple k g⁻¹ y = x := by
    constructor
    · intro h
      rw [← h, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro h
      rw [← h, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he]

theorem collision (p : Prob V) (x y : Tuple V k) :
    (p.thenP p.reverse).imageMass x y = ∑ z, p.imageMass x z * p.imageMass y z := by
  have h (z : Tuple V k) :
      p.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = p.imageMass y z :=
    (image_indicator p.reverse z y).symm.trans (reverse_image p z y)
  rw [image_indicator, Prob.E_thenP]
  simp only [onTuple_mul, h]
  exact p.E_image x (p.imageMass y)

theorem mixing {S : Finset (Equiv.Perm V)} {k R : ℕ} {p : Prob V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S R) (he : p.Err k (1/8)) :
    ∃ u : Prob V, u.Supported S (2*R) ∧ ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ u.imageMass x y := by
  refine ⟨p.thenP p.reverse, ?_, ?_⟩
  · rw [two_mul]
    exact hp.thenP (hp.reverse hs)
  · intro x y
    let : Nonempty (Tuple V k) := ⟨x⟩
    rw [collision]
    have herr := (Prob.err_iff p k _).mp he
    exact overlap _ _ (image_nonneg p x) (image_nonneg p y) (herr x) (herr y)

end Ten


end

-- PointBudget.lean
section

/-!
# The one-point error for all prefixes below k

Only the exceptional set and its bound may vary with i. The permutation
law, including the number q of independent steps, stays fixed.
-/
namespace Ten
open Finset LowDegree WordBall BoundaryDecay StepBridge Law Law.Prob
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U F k q D m : ℕ} {σ : Prob V} {b : ℝ}

def Good (w : Prob V) (k : ℕ) (b : ℝ) : Prop :=
  ∀ i < k, ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ b / k ∧ Envelope w i a

theorem budget (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hk : k ≤ m) (hm : (m:ℝ) ≤ 49/100 * (Fintype.card V:ℝ))
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (hnum : ∀ i < k, ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      singleRate S W m i F + δ ≤ r^2 ∧
      (max (2*Real.exp (-10*D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F:ℝ)+(Fintype.card V:ℝ)^((1:ℝ)+m-exponent S W)) ≤ p*δ^2 ∧
      (k:ℝ)*((q:ℝ)*p + r^q*Real.sqrt (Fintype.card V)) ≤ b) :
    Good (chunk S W σ q) k b := by
  have hhalf : 2*m ≤ Fintype.card V := by
    have h : 2*(m:ℝ) ≤ Fintype.card V := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
    exact_mod_cast h
  intro i hi
  obtain ⟨p,δ,r,hδ,hr,hrate,hnum',hfinal⟩ := hnum i hi
  obtain ⟨a,ha,hav,hpoint⟩ := one_point_envelope hs hF (hi.le.trans hk)
    (by omega : m ≤ Fintype.card V) (by omega) hd hD σ hinv hmix p δ r hδ hr hrate hnum' q
  refine ⟨a,ha,hav.trans ?_,hpoint⟩
  rw [le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast Nat.zero_lt_of_lt hi),mul_comm]
  exact hfinal

theorem length_bound (hσ : σ.Supported S U) (W q : ℕ) :
    (chunk S W σ q).Supported S (q*(W+U)) := by
  induction q with
  | zero =>
    intro g hg
    have he : g = 1 := by by_contra h; simp [chunk,ident,h] at hg
    rw [he]
    exact one_mem _ _
  | succ q ih =>
    rw [chunk,show (q+1)*(W+U) = U+W+q*(W+U) by ring]
    exact (hσ.thenP (onBall_support S W)).thenP ih

theorem small_radius {L : ℝ} (hL : 100000000 ≤ L) (hk : (k:ℝ) ≤ 5*L^4)
    (hq : q = ⌈100*L⌉₊) (W U : ℕ) :
    ((2*(k*(q*(W+U))) : ℕ) : ℝ) ≤ 1010 * ((W:ℝ)+U) * L^5 := by
  have h : 0 ≤ L := by linarith
  have hc : (q:ℝ) ≤ 101*L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100*L by positivity)).le.trans (by linarith)
  push_cast
  calc
    _ ≤ 2*(5*L^4*(101*L*((W:ℝ)+U))) := by gcongr
    _ = _ := by ring

theorem large_radius {L : ℝ} (hL : 100000000 ≤ L)
    (hq : q = ⌈1000*L^2⌉₊) (hU : U ≤ W) :
    ((q*(W+U) : ℕ) : ℝ) ≤ 2002 * (W:ℝ) * L^2 := by
  have hc : (q:ℝ) ≤ 1001*L^2 := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 1000*L^2 by positivity)).le.trans (by nlinarith)
  push_cast
  calc
    _ ≤ 1001*L^2*((W:ℝ)+W) := by gcongr
    _ = _ := by ring

end
end Ten


end

-- PointIteration.lean
section

/-!
# Average and worst-case error from (S)

The average estimate uses one copy of the law for every position.
The worst-case estimate applies an independent copy after each new point.
-/
open Finset LowDegree Law Law.Prob StepBridge TupleSplit
namespace Ten
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {w : Prob V} {i k R : ℕ} {e b : ℝ} {a : Tuple V i → ℝ}

def meanTV (w : Prob V) (i : ℕ) := av (fun y : Tuple V i => Ten.dist w y)

lemma av_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

lemma av_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  rw [av,sum_add_distrib,mul_add]
  rfl

theorem Single.row (hw : Single w i a) (hi : i < Fintype.card V) (y : Tuple V (i+1)) :
    Ten.dist w y ≤ Ten.dist w (left y) + a (left y) := by
  apply dist_le
  intro f hf
  have h := (abs_le.mp (hw f hf y)).2
  have h' := eval_le w (left y) (unit_bar hi hf)
  rw [av_bar] at h'
  linarith only [h,h']

theorem Single.average (hw : Single w i a) (hi : i < Fintype.card V) :
    meanTV w (i+1) ≤ meanTV w i + av a := by
  refine (av_mono (hw.row hi)).trans_eq ?_
  rw [av_add,av_left hi,av_left hi]
  rfl

/-- B can be expectation under any joint law of the prefix and last point.
Truncation at one lets us use just the prefix error, once. -/
theorem Single.transfer (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (B : (Tuple V (i+1) → ℝ) → ℝ) (hB : Monotone B)
    (hpre : ∀ g, unitTest g → B (fun y => g (left y)) ≤ av g + e)
    {f : Tuple V (i+1) → ℝ} (hf : unitTest f) :
    B (fun y => evalRow w y f) ≤ av f + (e + av a) := by
  let g := fun x => min (evalRow w x (bar f) + a x) 1
  have hg : unitTest g := fun x => ⟨le_min
    (add_nonneg (unit_eval w (unit_bar hi hf) x).1 (ha x)) zero_le_one,min_le_right _ _⟩
  have h1 (y : Tuple V (i+1)) : evalRow w y f ≤ g (left y) := by
    refine le_min ?_ (unit_eval w hf y).2
    linarith only [(abs_le.mp (hw f hf y)).2]
  have h2 : av g ≤ av (fun x => evalRow w x (bar f) + a x) :=
    av_mono fun _ => min_le_left _ _
  rw [av_add,av_eval,av_bar] at h2
  exact (hB h1).trans ((hpre g hg).trans (by linarith only [h2]))

theorem Single.independent (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (p : Prob V) (y : Tuple V (i+1)) :
    Ten.dist (p.thenP w) y ≤ Ten.dist p (left y) + av a := by
  apply dist_le
  intro f hf
  rw [eval_then]
  refine hw.transfer hi ha (evalRow p y) ?_ ?_ hf
  · intro g h hgh
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hgh _) (p.nonneg u)
  · intro g hg
    exact eval_le p (left y) hg

lemma total_le (k : ℕ) (hb : 0 ≤ b) : (k:ℝ) * (b / k) ≤ b := by
  by_cases hk : k = 0
  · simpa [hk] using hb
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

/-- A single product w is sufficient for the average over all inputs. -/
theorem Good.mean (hw : Good w k b) (hk : k ≤ Fintype.card V) (hb : 0 ≤ b) :
    meanTV w k ≤ b := by
  have aux (j : ℕ) (hj : j ≤ k) : meanTV w j ≤ (j:ℝ)*(b / k) := by
    induction j with
    | zero => simp only [meanTV,av,dist_zero,sum_const_zero,mul_zero,Nat.cast_zero,zero_mul,le_refl]
    | succ j ih =>
      obtain ⟨a,_,havg,henv⟩ := hw j hj
      have hi : j < Fintype.card V := by omega
      refine ((single hi henv).average hi).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (ih (by omega)) havg
  exact (aux k le_rfl).trans (total_le k hb)

/-- Successive independent copies yield the bound for each starting tuple. -/
theorem Good.every (hw : Good w k b) (hk : k ≤ Fintype.card V) (hb : 0 ≤ b)
    (hR : w.Supported S R) :
    ∃ p : Prob V, p.Supported S (k*R) ∧ ∀ y : Tuple V k, Ten.dist p y ≤ b := by
  have aux (j : ℕ) (hj : j ≤ k) :
      ∃ p : Prob V, p.Supported S (j*R) ∧ ∀ y : Tuple V j, Ten.dist p y ≤ (j:ℝ)*(b/k) := by
    induction j with
    | zero =>
      refine ⟨ident V,?_,fun y => by rw [dist_zero,Nat.cast_zero,zero_mul]⟩
      intro g hg
      have he : g = 1 := by by_contra h; simp [ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    | succ j ih =>
      obtain ⟨p,hp,hp'⟩ := ih (by omega)
      obtain ⟨a,ha,havg,henv⟩ := hw j hj
      have hi : j < Fintype.card V := by omega
      rw [Nat.succ_mul]
      refine ⟨p.thenP w,hp.thenP hR,fun y => ?_⟩
      refine ((single hi henv).independent hi ha p y).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (hp' _) havg
  obtain ⟨p,hp,hp'⟩ := aux k le_rfl
  exact ⟨p,hp,fun y => (hp' y).trans (total_le k hb)⟩

end
end Ten


end

-- AdditionalPoint.lean
section

/-! # The one-point inequalities for a product of q steps from the ball -/

open Finset LowDegree BoundaryDecay StepBridge Law Law.Prob TupleSplit Ten
namespace WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W m i F D : ℕ}

/-- A single error function controls every event and extra point.
The average bound uses just w. The last estimate allows any independent
initial permutation, with no independence between the input coordinates. -/
theorem additional_point (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (p δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hrate : singleRate S W m i F + δ ≤ r^2)
    (hnum : (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ^2)
    (q : ℕ) :
    let w := chunk S W σ q
    let e := (q:ℝ)*p + r^q * Real.sqrt (Fintype.card V)
    ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ e ∧
      (∀ f : Tuple V (i+1) → ℝ, unitTest f → ∀ y : Tuple V (i+1),
        |evalRow w y f - evalRow w (left y) (bar f)| ≤ a (left y)) ∧
      (∀ y : Tuple V (i+1), Ten.dist w y ≤ Ten.dist w (left y) + a (left y)) ∧
      meanTV w (i+1) ≤ meanTV w i + e ∧
      ∀ (v : Prob V) (y : Tuple V (i+1)),
        Ten.dist (v.thenP w) y ≤ Ten.dist v (left y) + e := by
  obtain ⟨a,ha,hav,hpoint⟩ := one_point_envelope hs hF hi hm hn hd hD σ hinv hmix
    p δ r hδ hr hrate hnum q
  have hi' : i < Fintype.card V := by omega
  have h := Ten.single hi' hpoint
  exact ⟨a,ha,hav,h,h.row hi',(h.average hi').trans (add_le_add le_rfl hav),
    fun v y => (h.independent hi' ha v y).trans (add_le_add le_rfl hav)⟩

end WordBall

namespace Ten

/-- Both tuple lengths in Lemma 10 are positive. Thus natural subtraction
agrees with ordinary subtraction in the statements of the three cases. -/
lemma offset_pos {T c : ℝ} (hc : 0 ≤ c) (h : c+3 ≤ T) :
    0 < ⌊T-1⌋₊ - ⌈c⌉₊ := by
  have hh : ⌈c⌉₊ + 1 ≤ ⌊T-1⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.ceil_lt_add_one hc,h]
  omega

theorem small_k_pos {n : ℕ} {T F : ℝ}
    (hL : 100000000 ≤ Real.log n) (hT : 100000 * Real.log n ≤ T)
    (hF : Real.log n ^ 20 ≤ F) (hF' : F ≤ (n:ℝ)^((999:ℝ)/1000)) :
    0 < ⌊T-1⌋₊ - ⌈10000*Real.log F⌉₊ := by
  have hn : (1:ℝ) ≤ n := by
    by_contra! he
    linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) he.le]
  have h1 : 1 ≤ F := (one_le_pow₀ (by linarith only [hL])).trans hF
  have h2 : F ≤ n := hF'.trans (Real.rpow_le_self_of_one_le hn (by norm_num))
  have hlog := Real.log_le_log (by linarith only [h1] : 0 < F) h2
  exact offset_pos (mul_nonneg (by norm_num) (Real.log_nonneg h1))
    (by linarith only [hL,hT,hlog])

theorem large_k_pos {L T : ℝ} (hL : 100000000 ≤ L) (hT : 6 ≤ T) :
    0 < ⌊T-1⌋₊ - ⌈T/L⌉₊ := by
  have hl : 0 < L := by linarith
  have ht : 0 ≤ T := by linarith
  have h : T/L ≤ T/2 := div_le_div_of_nonneg_left ht (by norm_num) (by linarith)
  exact offset_pos (by positivity) (by linarith)

end Ten


end

-- LemmaTen.lean
section

/-!
# Lemma 10. The image of one additional point

The letter U below is the radius called V in the manuscript. V is the
type of points. All logarithms are natural.
-/

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten

namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U D : ℕ} {σ : Prob V}

private lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log (n:ℝ)) : 2 ≤ n := by
  by_contra! h
  have h1 : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) h1]

/-- Lemma 10 (1). The mixing law gives a lower bound on each transition
probability, for every pair of ordered injective k-tuples. -/
theorem lemma_ten_one (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V)^4)
    (hD : D = ⌊(1-eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V)^20 ≤ F)
    (hF' : F ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hσ : σ.Supported S U) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    ∃ (R : ℕ) (u : Prob V), (R:ℝ) ≤ 1010 * ((W:ℝ)+U) * Real.log (Fintype.card V)^5 ∧
      u.Supported S R ∧ ∀ x y : Tuple V k,
        1 / (2 * (Fintype.card (Tuple V k):ℝ)) ≤ u.imageMass x y := by
  intro m k
  have hn := two_le _ hL
  have ht : 2 ≤ exponent S W := by linarith only [hL,hT]
  obtain ⟨hm,hhalf,hmt,htn⟩ := sizes hs h hn ht m rfl
  have hcap : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hd : 2 ≤ D := by
    rw [hD]
    apply Nat.le_floor
    norm_num [eta]
    linarith only [hT,hL]
  have hd' : D ≤ Fintype.card V := by
    rw [hD]
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
    · norm_num [eta]
      linarith only [ht]
    · unfold eta
      linarith only [htn,ht]
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈100 * Real.log (Fintype.card V)⌉₊
  have hg : Good (chunk S W σ q) k (1/16) := by
    refine budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p,hp,herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1/8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u,hu,hmix'⟩ := Ten.mixing hs hp he
  have hk : (k:ℝ) ≤ 5 * Real.log (Fintype.card V)^4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  exact ⟨_,u,small_radius (q:=q) hL hk rfl W U,hu,hmix'⟩

/-- Lemma 10 (2). One product of 200000 independent steps suffices
for the average over all starting tuples. -/
theorem lemma_ten_two (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 4 * (⌈Real.log (Fintype.card V)^4⌉₊:ℝ) ≤ exponent S W)
    (hD : D = ⌈Real.log (Fintype.card V)^4⌉₊)
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hσ : σ.Supported S U) (hU : U ≤ W) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈exponent S W / Real.log (Fintype.card V)⌉₊
    ∃ w : Prob V, w.Supported S (400000 * W) ∧
      meanTV w k ≤ (Fintype.card V:ℝ)^(-50:ℝ) := by
  intro m k
  have hn := two_le _ hL
  obtain ⟨hd,hd'⟩ : 2 ≤ D ∧ D ≤ Fintype.card V := hD.symm ▸ large_D _ hn hL
  have ht : 2 ≤ exponent S W := by
    rw [← hD] at hT
    linarith only [hT,show (2:ℝ) ≤ D by exact_mod_cast hd]
  obtain ⟨hm,hhalf,hmt,_⟩ := sizes hs h hn ht m rfl
  let F := ⌊(Fintype.card V:ℝ)^((999:ℝ)/1000)⌋₊
  have hcap : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hkm : k ≤ m := Nat.sub_le _ _
  have hg : Good (chunk S W σ 200000) k ((Fintype.card V:ℝ)^(-50:ℝ)) := by
    refine budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    obtain ⟨p,δ,r,hδ,hr,hrate,hnum,hfinal⟩ :=
      case_two _ m k D i F _ hn hL ht rfl rfl hD hi hmF (Nat.floor_le (by positivity))
    refine ⟨p,δ,r,hδ,hr,hrate,hnum,?_⟩
    rw [Nat.cast_ofNat]
    exact hfinal
  refine ⟨_,?_,hg.mean (hkm.trans hm) (by positivity)⟩
  intro g hg'
  exact ball_mono (by omega : 200000*(W+U) ≤ 400000*W) (length_bound hσ W 200000 g hg')


/-- Lemma 10 (3). Only the 49 percent fixed-point cap from the doubled ball
is used. The same law controls the error averaged over all input tuples. -/
theorem lemma_ten_three (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : (Fintype.card V:ℝ)^((1:ℝ)/10000) ≤ exponent S W)
    (hD : D = ⌈Real.log (Fintype.card V)^4⌉₊)
    (hσ : σ.Supported S U) (hU : U ≤ W) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈exponent S W / Real.log (Fintype.card V)⌉₊
    ∃ (R : ℕ) (w : Prob V), (R:ℝ) ≤ 2002 * W * Real.log (Fintype.card V)^2 ∧
      w.Supported S R ∧ meanTV w k ≤
        (Fintype.card V:ℝ)^(-100 * Real.log (Fintype.card V)) := by
  intro m k
  have hn := two_le _ hL
  obtain ⟨hd,hd'⟩ : 2 ≤ D ∧ D ≤ Fintype.card V := hD.symm ▸ large_D _ hn hL
  have ht : 2 ≤ exponent S W := by
    refine le_trans ?_ hT
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
    exact le_trans (by linarith only [hL]) (Real.add_one_le_exp _)
  obtain ⟨hm,hhalf,hmt,_⟩ := sizes hs h hn ht m rfl
  let F := ⌊49/100 * (Fintype.card V:ℝ)⌋₊
  have hmF : m ≤ F := Nat.le_floor hhalf
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈1000 * Real.log (Fintype.card V)^2⌉₊
  have hg : Good (chunk S W σ q) k
      ((Fintype.card V:ℝ)^(-100 * Real.log (Fintype.card V))) := by
    refine budget hs (fixed_cap h) hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact case_three _ m k D i F _ hn hL ht rfl rfl hD hi hmF (Nat.floor_le (by positivity))
  exact ⟨_,_,large_radius (q:=q) hL rfl hU,length_bound hσ W q,
    hg.mean (hkm.trans hm) (by positivity)⟩

end
end WordBall


end

-- StabBasic.lean
section

/-! # Averaging, support, and relative errors for Lemma 11 -/

open Finset LowDegree WordBall Law Law.Prob Complement
namespace Eleven
noncomputable section

lemma choose_below {A : Type*} [Fintype A] (ha : 0 < Fintype.card A)
    (f : A → ℝ) {c : ℝ} (h : ∑ x, f x ≤ (Fintype.card A : ℝ)*c) :
    ∃ x, f x ≤ c := by
  by_contra! h'
  have he : ∑ _ : A, c < ∑ x, f x :=
    sum_lt_sum_of_nonempty (card_pos.mp (by simpa only [card_univ] using ha)) (fun x _ => h' x)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact he.not_ge h

lemma scale_entry {a b ε t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |t - (a*b)⁻¹| ≤ 2*b*ε/a) :
    |a*b*t - 1| ≤ 2*b^2*ε := by
  calc
    _ = (a*b) * |t - (a*b)⁻¹| := by
      rw [show a*b*t-1 = (a*b)*(t - (a*b)⁻¹) by
        rw [mul_sub,mul_inv_cancel₀ (mul_pos ha hb).ne'], abs_mul,abs_of_pos (mul_pos ha hb)]
    _ ≤ (a*b) * (2*b*ε/a) := mul_le_mul_of_nonneg_left h (mul_pos ha hb).le
    _ = _ := by field_simp

lemma divide_entry {a b t d γ : ℝ} (ha : 0 < a) (hg : γ ≤ 1/2)
    (hd : |a*d-1| ≤ γ) (ht : |a*b*t-1| ≤ γ) :
    0 < d ∧ |b*(t/d)-1| ≤ 4*γ := by
  have hlow : 1/2 ≤ a*d := by linarith only [(abs_le.mp hd).1,hg]
  have hpos : 0 < d := pos_of_mul_pos_right (by linarith only [hlow] : 0 < a*d) ha.le
  refine ⟨hpos,?_⟩
  rw [show b*(t/d)-1 = ((a*b*t-1)-(a*d-1))/(a*d) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos ha hpos),div_le_iff₀ (mul_pos ha hpos)]
  have hγ := (abs_nonneg _).trans hd
  exact (abs_sub _ _).trans (by linarith only [hd,ht,mul_le_mul_of_nonneg_left hlow hγ])

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j s U : ℕ} {p : Prob V}

lemma suffix_card (x : Tuple V j) (s : ℕ) :
    Fintype.card (Tuple ↥(outside x) s) = (Fintype.card V-j).descFactorial s := by
  rw [label_card,Complement.card]

lemma full_card (V : Type*) [Fintype V] (j s : ℕ) :
    Fintype.card (Tuple V (j+s)) =
      Fintype.card (Tuple V j) * (Fintype.card V-j).descFactorial s := by
  rw [label_card,label_card,Nat.mul_comm]
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.descFactorial_mul_descFactorial (n:=Fintype.card V) (Nat.le_add_right j s)).symm

/-- All images of a prefix under the ball, regardless of their probability. -/
def imagesOf (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S U).image (fun g => onTuple j g x)

lemma many_images (hp : p.Supported S U) (x : Tuple V j) (hd : Ten.dist p x < 1/2) :
    Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card := by
  let A := imagesOf S U x
  let f (y : Tuple V j) := if y ∈ A then (1:ℝ) else 0
  have he : Ten.evalRow p x f = 1 := by
    rw [Ten.evalRow,E,← p.total]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : p.w g = 0
    · simp [hg]
    · have hA : onTuple j g x ∈ A := mem_image.mpr ⟨g,hp g hg,rfl⟩
      simp [f,hA]
  have hu : Ten.av f = (A.card:ℝ) / Fintype.card (Tuple V j) := by
    simp only [Ten.av,f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one,div_eq_inv_mul]
  have ht := Ten.eval_le p x (f:=f) (by intro y; unfold f; split <;> norm_num)
  rw [he,hu] at ht
  have ha : 0 < (Fintype.card (Tuple V j):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h : (1:ℝ)/2 < (A.card:ℝ) / Fintype.card (Tuple V j) := by linarith only [hd,ht]
  rw [lt_div_iff₀ ha] at h
  have h' : (Fintype.card (Tuple V j):ℝ) < 2*A.card := by linarith only [h]
  exact_mod_cast h'

end
end Eleven


end

-- StabNums.lean
section

/-!
# Room for the remaining coordinates and numerical bounds in Lemma 11
-/

namespace Eleven

theorem room (n j r : ℕ) (hn : 11 ≤ n) (hj : 2*j ≤ n)
    (hr : r ≤ ⌈Real.log n⌉₊) : j+2*r ≤ n := by
  have hn' : (11 : ℝ) ≤ n := by exact_mod_cast hn
  have h16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc
      _ ≤ (13/5 : ℝ)^3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [Real.exp_one_pow]; norm_num
  by_cases h : n < 16
  · have hl : Real.log n ≤ 3 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast h.le)).trans h16
    have hceil : ⌈Real.log n⌉₊ ≤ 3 := Nat.ceil_le.mpr (by norm_num; exact hl)
    omega
  · have hn₁ : (16 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt h
    have hl := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/16 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hl
    have hr' : (r : ℝ) < Real.log n + 1 :=
      (Nat.cast_le.mpr hr).trans_lt (Nat.ceil_lt_add_one (Real.log_nonneg (by linarith)))
    have h₄ : 4 * (r : ℝ) ≤ n := by linarith only [h16,hn₁,hl,hr']
    have h₄' : 4 * r ≤ n := by exact_mod_cast h₄
    omega

/-- The pair of image tuples costs at most n^(4r). The remaining powers
cover the constant 8 and leave a fifth inverse power of the complement size. -/
theorem numerical (n j r : ℕ) (hn : 2 ≤ n) (hs : j+2*r ≤ n) (hr : 1 ≤ r) :
    let b : ℝ := (n-j).descFactorial (2*r)
    let ε := (n : ℝ)^(-(40*(r : ℝ)))
    let γ := 2*b^2*ε
    0 ≤ ε ∧ 0 ≤ γ ∧ γ ≤ 1/2 ∧ 4*γ ≤ ((n-j : ℕ) : ℝ)^(-5 : ℝ) ∧
      2*b*ε < 1 ∧ ((n-j : ℕ) : ℝ)^(-5 : ℝ) ≤ 1/2 := by
  intro b ε γ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (2 : ℝ) ≤ ((n-j : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n-j by omega)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hb₁ : 1 ≤ b := by
    have hh := Nat.descFactorial_pos.mpr (show 2*r ≤ n-j by omega)
    unfold b
    exact_mod_cast hh
  have hb₂ : b ≤ (n : ℝ)^(2*r) := by
    have hh := (Nat.descFactorial_le_pow (n-j) (2*r)).trans
      (Nat.pow_le_pow_left (Nat.sub_le n j) (2*r))
    unfold b
    exact_mod_cast hh
  have h₈ : (8 : ℝ) ≤ (n : ℝ)^3 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn' 3)
  have hγ : 4*γ ≤ ((n-j : ℕ) : ℝ)^(-5 : ℝ) := calc
    _ = 8*b^2*ε := by unfold γ; ring
    _ ≤ (n : ℝ)^3 * ((n : ℝ)^(2*r))^2 * ε := by
      apply mul_le_mul_of_nonneg_right _ hε
      exact mul_le_mul h₈ (pow_le_pow_left₀ (by linarith) hb₂ 2) (sq_nonneg _) (by positivity)
    _ = (n : ℝ)^(((3 + (2*r)*2 : ℕ) : ℝ) + -(40 * (r : ℝ))) := by
      rw [← pow_mul, ← pow_add, Real.rpow_add (by positivity), Real.rpow_natCast]
    _ ≤ (n : ℝ)^(-5 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith only [hr']
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith)
      (Nat.cast_le.mpr (Nat.sub_le n j)) (by norm_num)
  have hhalf : ((n-j : ℕ) : ℝ)^(-5 : ℝ) ≤ 1/2 := calc
    _ ≤ (2 : ℝ)^(-5 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hm (by norm_num)
    _ ≤ (2 : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = _ := by rw [Real.rpow_neg_one, one_div]
  have hsmall : γ ≤ 1/2 := by linarith only [hγ,hhalf]
  refine ⟨hε, by unfold γ; positivity, hsmall, hγ, ?_, hhalf⟩
  have hb : b ≤ b^2 := by nlinarith only [hb₁]
  have hle : 2*b*ε ≤ γ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hε
  linarith only [hle,hsmall]

end Eleven


end

-- Condition.lean
section

/-!
# Conditioning on an image and returning to the starting tuple

Choose a supported permutation h taking x to y. Conditional on sending
x to y, translate the sample by h⁻¹ on the left. The resulting law
fixes x pointwise and has word length at most twice the original bound.
-/

open Finset LowDegree Law Law.Prob WordBall
namespace Eleven

theorem condition {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {U j : ℕ} {p : Prob V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S U)
    (x y : Tuple V j) (hpos : 0 < p.imageMass x y) :
    ∃ (h : Equiv.Perm V) (u : Prob V), h ∈ ball S U ∧ onTuple j h x = y ∧
      u.Supported S (2*U) ∧ (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
      ∀ (s : ℕ) (z v : Tuple V s), u.imageMass z v =
        (∑ g, if onTuple j g x = y ∧ onTuple s g z = onTuple s h v then p.w g else 0) /
          p.imageMass x y := by
  obtain ⟨h,hh,hxy⟩ : ∃ h ∈ ball S U, onTuple j h x = y := by
    by_contra! hnone
    apply hpos.ne'
    refine sum_eq_zero fun g _ => ?_
    split
    · rename_i he
      by_contra hg
      exact hnone g (hp g hg) he
    · exact rfl
  let a (g : Equiv.Perm V) := if onTuple j g x = y then p.w g else 0
  have hmass : ∑ g, a (h*g) = p.imageMass x y :=
    Equiv.sum_comp (Equiv.mulLeft h) a
  let u : Prob V := {
    w := fun g => a (h*g) / p.imageMass x y
    nonneg := by
      intro g
      apply div_nonneg _ hpos.le
      unfold a
      split
      · exact p.nonneg _
      · exact le_rfl
    total := by rw [← sum_div, hmass, div_self hpos.ne'] }
  have hsupp (g : Equiv.Perm V) (hg : u.w g ≠ 0) :
      onTuple j (h*g) x = y ∧ p.w (h*g) ≠ 0 := by
    change a (h*g) / p.imageMass x y ≠ 0 at hg
    unfold a at hg
    split at hg
    · rename_i he
      exact ⟨he, fun hz => hg (by rw [hz, zero_div])⟩
    · exact (hg (zero_div _)).elim
  refine ⟨h,u,hh,hxy,?_,?_,?_⟩
  · intro g hg
    have hm := quotient_mem hs (hp _ (hsupp g hg).2) hh
    rwa [inv_mul_cancel_left] at hm
  · intro g hg t
    have he := (hsupp g hg).1.trans hxy.symm
    rw [onTuple_mul] at he
    exact congrArg (fun z : Tuple V j => z t) ((onTuple j h).injective he)
  · intro s z v
    rw [imageMass, sum_div]
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change (if onTuple s g z = v then a (h*g) / p.imageMass x y else 0) =
      (if onTuple j (h*g) x = y ∧ onTuple s (h*g) z = onTuple s h v
        then p.w (h*g) else 0) / p.imageMass x y
    have he : onTuple s (h*g) z = onTuple s h v ↔ onTuple s g z = v := by
      rw [onTuple_mul]
      exact (onTuple s h).injective.eq_iff
    by_cases hz : onTuple s g z = v <;> simp [he,hz,a]

end Eleven


end

-- RestrictLaw.lean
section

/-!
# The induced law on the unused points

If every supported permutation fixes the prefix, restriction gives a
permutation of its complement. Summing the original weights over equal
restrictions preserves every transition probability on that complement.
-/

open Finset LowDegree Law Law.Prob Complement
namespace Eleven

theorem restrict_law {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (x : Tuple V j) (u : Prob V) (hfix : ∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) :
    ∃ w : Prob ↥(outside x),
      (∀ h, w.w h ≠ 0 → ∃ g : Equiv.Perm V, u.w g ≠ 0 ∧
        ∀ a : ↥(outside x), (h a).val = g a.val) ∧
      ∀ (s : ℕ) (z v : Tuple ↥(outside x) s),
        w.imageMass z v = u.imageMass (InvariantEntries.lift x z) (InvariantEntries.lift x v) := by
  let r (g : Equiv.Perm V) := RestrictedQuotient.perm x 1 g 1
  let w : Prob ↥(outside x) := {
    w := fun h => ∑ g, if r g = h then u.w g else 0
    nonneg := by
      intro h
      refine sum_nonneg fun g _ => ?_
      split
      · exact u.nonneg _
      · exact le_rfl
    total := by
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, u.total] }
  have hw (f : Equiv.Perm ↥(outside x) → ℝ) : w.E f = u.E (fun g => f (r g)) := by
    simp only [E, w, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  refine ⟨w,?_,?_⟩
  · intro h hh
    obtain ⟨g,hg,rfl⟩ : ∃ g, u.w g ≠ 0 ∧ r g = h := by
      by_contra! hnone
      apply hh
      refine sum_eq_zero fun g _ => ?_
      split
      · rename_i he
        by_contra hg
        exact hnone g hg he
      · exact rfl
    refine ⟨g,hg,fun a => ?_⟩
    exact ((RestrictedQuotient.perm_eq x 1 g 1 (hfix g hg) a (r g a)).mp rfl).symm
  · intro s z v
    rw [Ten.image_indicator, hw, Ten.image_indicator]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : u.w g = 0
    · simp only [hg, zero_mul]
    have he : onTuple s (r g) z = v ↔
        onTuple s g (InvariantEntries.lift x z) = InvariantEntries.lift x v :=
      RestrictedQuotient.action x 1 g 1 (hfix g hg) z v
    simp only [he]

end Eleven


end

-- Completions.lean
section

/-!
# Completing a prefix by an ordered tuple in its complement

Splitting a full tuple gives a prefix and a completion. The complement
depends on the prefix, so the inner sum is taken in its own tuple space.
-/

namespace Eleven
open LowDegree Finset Law Law.Prob Complement InvariantEntries TupleSplit

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

/-- Append all entries of the completion in order. -/
def complete (x : Tuple V j) (z : Tuple ↥(outside x) s) : Tuple V (j+s) :=
  TupleSplit.join x (lift x z)
    ⟨(lift x z).injective,fun a => mem_outside.mp (z a).property⟩

lemma left_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    left (complete x z) = x := left_join _ _ _

lemma right_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    right (complete x z) = (lift x z : Fin s → V) := right_join _ _ _

private lemma lift_injective (x : Tuple V j) :
    Function.Injective (lift (s := s) x) := by
  intro z t h
  apply Function.Embedding.ext
  intro a
  exact Subtype.ext (congrArg (fun u : Tuple V s => u a) h)

omit [Fintype V] [DecidableEq V] in
private lemma split_ext {u v : Tuple V (j+s)}
    (hl : left u = left v) (hr : right u = right v) : u = v := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl b => exact congrArg (fun x : Tuple V j => x b) hl
  | inr b => exact congrFun hr b


theorem sum_complete (f : Tuple V (j+s) → ℝ) :
    ∑ y, f y = ∑ x : Tuple V j, ∑ z : Tuple ↥(outside x) s, f (complete x z) := by
  rw [sum_sigma' (σ := fun x : Tuple V j => Tuple ↥(outside x) s)]
  symm
  refine sum_bij (fun p _ => complete p.1 p.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,z⟩ _ ⟨y,v⟩ _ he
    have h : x = y := by
      simpa only [left_complete] using congrArg (left (i := j) (r := s)) he
    subst y
    have ht : lift x z = lift x v := by
      have h := congrArg (right (i := j) (r := s)) he
      rw [right_complete,right_complete] at h
      exact Function.Embedding.ext (congrFun h)
    rw [lift_injective x ht]
  · intro y _
    let z : Tuple ↥(outside (left y)) s :=
      ⟨fun a => ⟨right y a,mem_outside.mpr ((ok y).2 a)⟩,
        fun _ _ he => (ok y).1 (congrArg Subtype.val he)⟩
    exact ⟨⟨left y,z⟩,mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩,join_parts y⟩


theorem move_outside (x y : Tuple V j) (h : Equiv.Perm V)
    (hh : onTuple j h x = y) (v : Tuple ↥(outside x) s) :
    ∃ t : Tuple ↥(outside y) s, lift y t = onTuple s h (lift x v) := by
  subst y
  have ho (a : Fin s) : h (v a).val ∈ outside (onTuple j h x) := by
    apply mem_outside.mpr
    intro b he
    exact mem_outside.mp (v a).property b (h.injective he)
  refine ⟨⟨fun a => ⟨h (v a).val,ho a⟩,?_⟩,rfl⟩
  intro a b he
  exact v.injective (Subtype.ext (h.injective (congrArg Subtype.val he)))

lemma move_complete (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) (g : Equiv.Perm V) :
    onTuple (j+s) g (complete x z) = complete y v ↔
      onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v := by
  constructor
  · intro he
    have hl := congrArg (left (i := j) (r := s)) he
    have hr := congrArg (right (i := j) (r := s)) he
    rw [left_act,left_complete,left_complete] at hl
    rw [right_act,right_complete,right_complete] at hr
    exact ⟨hl,Function.Embedding.ext (congrFun hr)⟩
  · rintro ⟨hl,hr⟩
    apply split_ext
    · rw [left_act,left_complete,left_complete,hl]
    · rw [right_act,right_complete,right_complete]
      exact congrArg (fun t : Tuple V s => (t : Fin s → V)) hr

theorem mass_complete (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) :
    p.imageMass (complete x z) (complete y v) =
      ∑ g, if onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v then p.w g else 0 := by
  simp only [imageMass, move_complete]

theorem marginal (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s) :
    (∑ v : Tuple ↥(outside y) s, p.imageMass (complete x z) (complete y v)) =
      p.imageMass x y := by
  simp only [mass_complete]
  rw [sum_comm,imageMass]
  apply sum_congr rfl
  intro g _
  by_cases hg : onTuple j g x = y
  · obtain ⟨t,ht⟩ := move_outside x y g hg z
    rw [if_pos hg, sum_eq_single t]
    · exact if_pos ⟨hg,ht.symm⟩
    · intro v _ hvt
      exact if_neg (fun h => hvt (lift_injective y (h.2.symm.trans ht.symm)))
    · simp
  · simp [hg]


end Eleven



end

-- SelectPrefix.lean
section

/-!
# The two averages in Lemma 11

First minimize the sum of row distances over all completions of the
input prefix. Then choose one output prefix using all pairs of
completions at once. Neither choice depends on a particular suffix.
-/

open Finset LowDegree Law Law.Prob WordBall Complement
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ} {ε : ℝ}

abbrev Rest (x : Tuple V j) (s : ℕ) := Tuple ↥(outside x) s

def count (V : Type*) [Fintype V] (j : ℕ) : ℝ := Fintype.card (Tuple V j)
def width (V : Type*) [Fintype V] (j s : ℕ) : ℝ := (Fintype.card V-j).descFactorial s

omit [DecidableEq V] in
lemma count_pos (hj : j ≤ Fintype.card V) : 0 < count V j := by
  unfold count
  rw [label_card,Nat.cast_pos,Nat.descFactorial_pos]
  exact hj

omit [DecidableEq V] in
lemma width_pos (hs : j+s ≤ Fintype.card V) : 0 < width V j s := by
  unfold width
  rw [Nat.cast_pos,Nat.descFactorial_pos]
  omega

lemma full_size (V : Type*) [Fintype V] (j s : ℕ) :
    (Fintype.card (Tuple V (j+s)) : ℝ) = count V j * width V j s := by
  rw [full_card,Nat.cast_mul]
  rfl

lemma rest_size (x : Tuple V j) (s : ℕ) :
    (Fintype.card (Rest x s) : ℝ) = width V j s := by
  rw [suffix_card]
  rfl

lemma rest_exists (x : Tuple V j) (hs : j+s ≤ Fintype.card V) :
    Nonempty (Rest x s) := by
  apply Fintype.card_pos_iff.mp
  rw [suffix_card,Nat.descFactorial_pos]
  omega

/-- Select a prefix with small total error over its completions. -/
theorem input_prefix (p : Prob V) (hs : j+s ≤ Fintype.card V)
    (h : Ten.meanTV p (j+s) ≤ ε) :
    ∃ x : Tuple V j, (∑ z : Rest x s, Ten.dist p (complete x z)) ≤ width V j s * ε := by
  have ha := count_pos (by omega : j ≤ Fintype.card V)
  have hb := width_pos hs
  unfold Ten.meanTV Ten.av at h
  rw [full_size V j s,inv_mul_le_iff₀ (mul_pos ha hb),sum_complete (j:=j) (s:=s),mul_assoc] at h
  exact choose_below (Nat.cast_pos.mp ha) _ h

def cost (p : Prob V) (s : ℕ) (x y : Tuple V j) : ℝ :=
  ∑ z : Rest x s, ∑ v : Rest y s,
    |p.imageMass (complete x z) (complete y v) - (count V j * width V j s)⁻¹|

lemma total_cost (p : Prob V) (s : ℕ) (x : Tuple V j) :
    ∑ y, cost p s x y = 2 * ∑ z : Rest x s, Ten.dist p (complete x z) := by
  unfold cost
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Ten.dist,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),full_size V j s,
    sum_complete (j:=j) (s:=s)]

/-- The same output prefix works for every pair of completions. -/
theorem output_prefix (p : Prob V) (x : Tuple V j)
    (hx : (∑ z : Rest x s, Ten.dist p (complete x z)) ≤ width V j s * ε) :
    ∃ y : Tuple V j, cost p s x y ≤ 2 * width V j s * ε / count V j := by
  have ha : 0 < Fintype.card (Tuple V j) := Fintype.card_pos_iff.mpr ⟨x⟩
  apply choose_below ha
  change ∑ y, cost p s x y ≤ count V j * _
  rw [total_cost,mul_div_cancel₀ _ (show count V j ≠ 0 from Nat.cast_ne_zero.mpr ha.ne'),mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

lemma cost_entry (p : Prob V) (x y : Tuple V j) (z : Rest x s) (v : Rest y s) :
    |p.imageMass (complete x z) (complete y v) - (count V j * width V j s)⁻¹| ≤ cost p s x y := by
  unfold cost
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ z))
  exact single_le_sum (f:=fun t : Rest y s =>
      |p.imageMass (complete x z) (complete y t) - (count V j * width V j s)⁻¹|)
    (fun _ _ => abs_nonneg _) (mem_univ v)


lemma prefix_distance (p : Prob V) (hs : j+s ≤ Fintype.card V)
    (x : Tuple V j) (z : Rest x s) :
    Ten.dist p x ≤ Ten.dist p (complete x z) := by
  have hb := width_pos hs
  have hi (y : Tuple V j) :
      ∑ _v : Rest y s, (count V j * width V j s)⁻¹ = (count V j)⁻¹ := by
    rw [sum_const,card_univ,nsmul_eq_mul,rest_size,mul_inv,mul_left_comm,mul_inv_cancel₀ hb.ne',
      mul_one]
  unfold Ten.dist
  rw [full_size V j s,sum_complete (j:=j) (s:=s)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun y _ => ?_
  change |p.imageMass x y - (count V j)⁻¹| ≤ _
  rw [← marginal p x y z,← hi y,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

lemma mass_error (p : Prob V) (x y : Tuple V j) (z : Rest x s)
    {γ : ℝ} (hb : 0 < width V j s)
    (hentry : ∀ v : Rest y s, |count V j * width V j s *
      p.imageMass (complete x z) (complete y v) - 1| ≤ γ) :
    |count V j * p.imageMass x y - 1| ≤ γ := by
  have ha := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun v _ => hentry v)
  rw [sum_sub_distrib,← mul_sum,marginal,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,rest_size,mul_one,mul_comm (count V j),mul_assoc,← mul_sub_one,abs_mul,
    abs_of_pos hb] at ha
  exact (mul_le_mul_iff_right₀ hb).mp ha

end
end Eleven


end

-- StabExtract.lean
section

/-!
# Conditioning on one good prefix image

For b possible completions and mean error ε, all relative errors after
translation are at most 8 b² ε. The number of possible prefixes cancels.
-/

open Finset LowDegree Law Law.Prob WordBall Complement InvariantEntries
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j s U : ℕ} {p : Prob V} {ε : ℝ}

/-- Scalar relative error of every full transition at the chosen pair of prefixes. -/
lemma joint_relative (hs : j+s ≤ Fintype.card V) (x y : Tuple V j)
    (hy : cost p s x y ≤ 2 * width V j s * ε / count V j)
    (z : Rest x s) (v : Rest y s) :
    |count V j * width V j s * p.imageMass (complete x z) (complete y v) - 1| ≤
      2 * (width V j s)^2 * ε :=
  scale_entry (count_pos (by omega)) (width_pos hs) ((cost_entry p x y z v).trans hy)

/-- The chosen prefix image has positive probability. The same denominator
normalizes all the full tuple probabilities. -/
theorem conditional_relative (hs : j+s ≤ Fintype.card V)
    (hγ : 2 * (width V j s)^2 * ε ≤ 1/2) (x y : Tuple V j)
    (hy : cost p s x y ≤ 2 * width V j s * ε / count V j) :
    0 < p.imageMass x y ∧ ∀ (z : Rest x s) (v : Rest y s),
      |width V j s * (p.imageMass (complete x z) (complete y v) / p.imageMass x y) - 1| ≤
        4 * (2 * (width V j s)^2 * ε) := by
  obtain ⟨z₀⟩ := rest_exists x hs
  obtain ⟨v₀⟩ := rest_exists y hs
  have he := joint_relative hs x y hy
  have hm := mass_error p x y z₀ (width_pos hs) (he z₀)
  have hd (z : Rest x s) (v : Rest y s) := divide_entry (count_pos (by omega : j ≤ Fintype.card V))
    hγ hm (he z v)
  exact ⟨(hd z₀ v₀).1,fun z v => (hd z v).2⟩


/-- General version of Lemma 11 for any suffix length that fits.
The same prefix has many images and a nearly uniform stabilizer law. -/
theorem extract (hsym : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S U)
    (hs : j+s ≤ Fintype.card V) (herr : Ten.meanTV p (j+s) ≤ ε)
    (hsmall : 2 * width V j s * ε < 1) (hγ : 2 * (width V j s)^2 * ε ≤ 1/2) :
    ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card ∧
      ∃ u : Prob V, u.Supported S (2*U) ∧ (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
        ∀ z v : Rest x s, |width V j s * u.imageMass (lift x z) (lift x v) - 1| ≤
          4 * (2 * (width V j s)^2 * ε) := by
  obtain ⟨x,hx⟩ := input_prefix p hs herr
  have hd : Ten.dist p x < 1/2 := by
    obtain ⟨z⟩ := rest_exists x hs
    have hz : Ten.dist p (complete x z) ≤ width V j s * ε := by
      refine le_trans ?_ hx
      refine single_le_sum (f:=fun v : Rest x s => Ten.dist p (complete x v)) ?_ (mem_univ z)
      intro v _
      unfold Ten.dist
      positivity
    exact (prefix_distance p hs x z).trans_lt (by linarith only [hz,hsmall])
  obtain ⟨y,hy⟩ := output_prefix p x hx
  obtain ⟨hpos,hrel⟩ := conditional_relative hs hγ x y hy
  obtain ⟨h,u,_,hh,hu,hfix,hformula⟩ := condition hsym hp x y hpos
  refine ⟨x,many_images hp x hd,u,hu,hfix,?_⟩
  intro z v
  obtain ⟨t,ht⟩ := move_outside x y h hh v
  have he := hrel z t
  rw [mass_complete,ht] at he
  rw [hformula]
  exact he

end
end Eleven


end

-- StabProjection.lean
section

/-!
# Projection to shorter ordered tuples

A uniformly chosen prefix has the same number of completions for every
value. This preserves the mean bound upon projection. For a relative
bound on individual masses it suffices to fix one input completion and
sum over all output completions.
-/

namespace Eleven
open Finset LowDegree Law Law.Prob

variable {V : Type*} [Fintype V] [DecidableEq V] {i k : ℕ}

/-- Discarding the final coordinates cannot increase mean total variation. -/
theorem meanTV_mono (p : Prob V) (hi : i ≤ k) (hk : k ≤ Fintype.card V) :
    Ten.meanTV p i ≤ Ten.meanTV p k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
  have ha := count_pos (hi.trans hk)
  have hb := width_pos hk
  unfold Ten.meanTV Ten.av
  rw [full_size V i s, sum_complete (j := i) (s := s), mul_inv, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
  rw [le_inv_mul_iff₀ hb, mul_sum]
  refine sum_le_sum fun x _ => ?_
  calc
    _ = ∑ _z : Rest x s, Ten.dist p x := by rw [sum_const, card_univ, nsmul_eq_mul, rest_size]
    _ ≤ _ := sum_le_sum fun z _ => prefix_distance p hk x z

/-- The same relative error holds for every pair of shorter tuples. -/
theorem relative_mono {p : Prob V} {δ : ℝ} (hi : i ≤ k) (hk : k ≤ Fintype.card V)
    (h : ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ δ) :
    ∀ x y : Tuple V i, |(Fintype.card (Tuple V i):ℝ)*p.imageMass x y - 1| ≤ δ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
  intro x y
  obtain ⟨z⟩ := rest_exists x hk
  apply mass_error p x y z (width_pos hk)
  intro v
  rw [← full_size]
  exact h (complete x z) (complete y v)

end Eleven



end

-- LemmaEleven.lean
section

/-!
# Lemma 11. A nearly uniform law on the pointwise stabilizer

The inequality |b p - 1| ≤ (n-j)⁻⁵ expresses relative error with
respect to the uniform transition probability 1/b. Here b counts
ordered injective tuples on the complement of x.
-/
open Finset LowDegree Law Law.Prob Eleven Complement InvariantEntries

namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U j r : ℕ} {p : Prob V}

/-- The proof only needs the full tuple to fit. -/
theorem lemma_eleven_of_room (hsym : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S U)
    (hr : 1 ≤ r) (hs : j+2*r ≤ Fintype.card V)
    (herr : Ten.meanTV p (j+2*r) ≤ (Fintype.card V:ℝ)^(-(40 * (r:ℝ)))) :
    ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card ∧
      ∃ u : Prob V, u.Supported S (2*U) ∧
        (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
        ∀ z v : Tuple ↥(outside x) (2*r),
          |(((Fintype.card V-j).descFactorial (2*r)):ℝ) *
            u.imageMass (lift x z) (lift x v) - 1| ≤ ((Fintype.card V-j:ℕ):ℝ)^(-5:ℝ) := by
  obtain ⟨_,_,hγ,hbound,hsmall,_⟩ := numerical _ j r (by omega) hs hr
  obtain ⟨x,hx,u,hu,hfix,hrel⟩ := Eleven.extract hsym hp hs herr hsmall hγ
  exact ⟨x,hx,u,hu,hfix,fun z v => (hrel z v).trans hbound⟩

/-- Lemma 11 in the manuscript's range. For n ≥ 11 the stated range
of j and r already implies j + 2r ≤ n. -/
theorem lemma_eleven (hsym : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S U)
    (hn : 11 ≤ Fintype.card V) (hj : 2*j ≤ Fintype.card V)
    (hr : 1 ≤ r) (hr' : r ≤ ⌈Real.log (Fintype.card V)⌉₊)
    (herr : Ten.meanTV p (j+2*r) ≤ (Fintype.card V:ℝ)^(-(40 * (r:ℝ)))) :
    ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card ∧
      ∃ u : Prob V, u.Supported S (2*U) ∧
        (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
        ∀ z v : Tuple ↥(outside x) (2*r),
          |(((Fintype.card V-j).descFactorial (2*r)):ℝ) *
            u.imageMass (lift x z) (lift x v) - 1| ≤ ((Fintype.card V-j:ℕ):ℝ)^(-5:ℝ) := by
  exact lemma_eleven_of_room hsym hp hr (room _ j r hn hj hr') herr

end WordBall


end

-- StabMixing.lean
section

/-!
# The mixing law on the remaining points

The same law on the complement works for all lengths up to 2r.
Every permutation with positive weight comes from the stated word ball.
-/
open Finset LowDegree Law Law.Prob Eleven Complement InvariantEntries
namespace WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U j k r : ℕ} {p : Prob V}

/-- Both laws are included so one can use word lengths in the original
group and tuple probabilities directly in the smaller symmetric group. -/
def StabilizerMixing (S : Finset (Equiv.Perm V)) (U j r : ℕ) : Prop :=
  ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card ∧
    ∃ u : Prob V, u.Supported S (2*U) ∧ (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
      ∃ w : Prob ↥(outside x),
        (∀ h, w.w h ≠ 0 → ∃ g : Equiv.Perm V, u.w g ≠ 0 ∧
          ∀ a : ↥(outside x), (h a).val = g a.val) ∧
        ∀ s ≤ 2*r, ∀ z v : Tuple ↥(outside x) s,
          w.imageMass z v = u.imageMass (lift x z) (lift x v) ∧
          |(Fintype.card (Tuple ↥(outside x) s):ℝ) * w.imageMass z v - 1| ≤
            ((Fintype.card V-j:ℕ):ℝ)^(-5:ℝ) ∧
          1 / (2 * (Fintype.card (Tuple ↥(outside x) s):ℝ)) ≤ w.imageMass z v

/-- One can start with an average-error bound at any longer tuple length. -/
theorem stabilizer_mixing (hsym : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S U)
    (hr : 1 ≤ r) (hs : j + 2*r ≤ k) (hk : k ≤ Fintype.card V)
    (herr : Ten.meanTV p k ≤ (Fintype.card V:ℝ)^(-(40 * (r:ℝ)))) :
    StabilizerMixing S U j r := by
  have hfit := hs.trans hk
  obtain ⟨x,hx,u,hu,hfix,hrel⟩ := lemma_eleven_of_room hsym hp hr hfit
    ((meanTV_mono p hs hk).trans herr)
  obtain ⟨w,hw,he⟩ := restrict_law x u hfix
  have hroom : 2*r ≤ Fintype.card ↥(outside x) := by rw [Complement.card]; omega
  have hfull (z v : Tuple ↥(outside x) (2*r)) :
      |(Fintype.card (Tuple ↥(outside x) (2*r)):ℝ) * w.imageMass z v - 1| ≤
        ((Fintype.card V-j:ℕ):ℝ)^(-5:ℝ) := by
    rw [he,suffix_card]
    exact hrel z v
  obtain ⟨_,_,_,_,_,hh⟩ := numerical _ j r (by omega) hfit hr
  refine ⟨x,hx,u,hu,hfix,w,hw,?_⟩
  intro s hs' z v
  have ht := relative_mono hs' hroom hfull z v
  refine ⟨he s z v,ht,?_⟩
  have ha : 0 < (Fintype.card (Tuple ↥(outside x) s):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  rw [div_le_iff₀ (by positivity)]
  linarith only [(abs_le.mp ht).1,hh]

end WordBall


end

-- StabApplication.lean
section

/-! # Applying Lemma 11 directly to the two average bounds of Lemma 10 -/

open Finset LowDegree Law Law.Prob BoundaryDecay Ten
namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {U W D j r : ℕ} {σ : Prob V}

private lemma length_le (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) {k : ℕ}
    (hk : k ≤ ⌊exponent S W-1⌋₊) (hk' : 2 ≤ k) : k ≤ Fintype.card V := by
  have hn : 2 ≤ Fintype.card V := by
    by_contra! h'
    have h1 : (Fintype.card V:ℝ) ≤ 1 := by exact_mod_cast (by omega : Fintype.card V ≤ 1)
    linarith only [hL,Real.log_nonpos (Nat.cast_nonneg _) h1]
  have hT : 2 ≤ exponent S W := by
    by_contra! h'
    have hu : ⌊exponent S W-1⌋₊ ≤ ⌊(1:ℝ)⌋₊ := Nat.floor_mono (by linarith only [h'])
    rw [show ⌊(1:ℝ)⌋₊ = 1 by norm_num] at hu
    omega
  exact hk.trans (sizes hs h hn hT _ rfl).1

/-- The constant-length product from Lemma 10 (2) gives mixing on ordered pairs. -/
theorem stabilizer_from_ten_two (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 4 * (⌈Real.log (Fintype.card V)^4⌉₊:ℝ) ≤ exponent S W)
    (hD : D = ⌈Real.log (Fintype.card V)^4⌉₊)
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hσ : σ.Supported S U) (hU : U ≤ W) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈exponent S W / Real.log (Fintype.card V)⌉₊
    j + 2 ≤ k → StabilizerMixing S (400000*W) j 1 := by
  intro m k hj
  have hk : k ≤ Fintype.card V := length_le hs h hL (Nat.sub_le _ _) (by omega)
  obtain ⟨p,hp,herr⟩ := lemma_ten_two hs h hL hT hD hfix hσ hU hinv hmix
  refine stabilizer_mixing hs hp le_rfl (by omega : j+2*1 ≤ k) hk (herr.trans ?_)
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

/-- The law from Lemma 10 (3) works for every eligible logarithmic suffix. -/
theorem stabilizer_from_ten_three (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : (Fintype.card V:ℝ)^((1:ℝ)/10000) ≤ exponent S W)
    (hD : D = ⌈Real.log (Fintype.card V)^4⌉₊)
    (hσ : σ.Supported S U) (hU : U ≤ W) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈exponent S W / Real.log (Fintype.card V)⌉₊
    1 ≤ r → r ≤ ⌈Real.log (Fintype.card V)⌉₊ → j + 2*r ≤ k →
    ∃ R : ℕ, (R:ℝ) ≤ 2002 * W * Real.log (Fintype.card V)^2 ∧
      StabilizerMixing S R j r := by
  intro m k hr hr' hj
  have hk : k ≤ Fintype.card V := length_le hs h hL (Nat.sub_le _ _) (by omega)
  obtain ⟨R,p,hR,hp,herr⟩ := lemma_ten_three hs h hL hT hD hσ hU hinv hmix
  refine ⟨R,hR,stabilizer_mixing hs hp hr hj hk (herr.trans ?_)⟩
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  apply Real.rpow_le_rpow_of_exponent_le hn
  have hh := (Nat.cast_le (α:=ℝ) |>.mpr hr').trans
    (Nat.ceil_lt_add_one (show 0 ≤ Real.log (Fintype.card V) by linarith only [hL])).le
  linarith only [hh,hL]

end WordBall


end
