import Lax998107Proofs.DiameterBatch047
import Lax998107Proofs.DiameterBatch045

namespace Lax998107Proofs

/-! # The extension length and the two error allowances

Taking an extra ceiling of T/L is sufficient for a single suffix
point. The ratio (T−m)/(T−i) stays above one half throughout.
-/
namespace HexPrefix
open Real Hexagon Hexagon.Induct Hexagon.Anchor
noncomputable section
variable {n m i : ℕ} {η T L : ℝ}

theorem window (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (hn : T ≤ n)
    (he : η = (log T/L)/100000000)
    (hi : (i:ℝ) ≤ (1-η)*T) (hm : m = i+⌈T/L⌉₊) :
    i ≤ m ∧ m ≤ n ∧ 0 < (m:ℝ) ∧ (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ) ∧
    (m:ℝ) ≤ (1-η/4)*T ∧ price η T m ≤ 2*price η T i ∧
    ((m-i:ℕ):ℝ)*L ≤ 2*(n:ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hT := (exp_pos _).trans_le ht
  have hη := large_scale hL ha ht he
  have hηp := pos_of_mul_pos_left (by linarith only [hη] : 0 < η*L) hl.le
  have h₁ : L ≤ T :=
    (by simpa using (pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L)
      (by decide : 1 ≤ 4)).trans (Last.threshold hL ht).2)
  have hi' : i ≤ m := by omega
  have h₂ : T ≤ ((m:ℝ)-i)*L := by
    rw [hm,Nat.cast_add,add_sub_cancel_left]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h₃ : ((m:ℝ)-i)*L ≤ 2*T := by
    rw [hm,Nat.cast_add,add_sub_cancel_left]
    have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ T/L)) hl
    rw [add_mul,div_mul_cancel₀ _ hl.ne'] at hu
    linarith only [hu,h₁]
  have h₄ : 2*((m:ℝ)-i) ≤ η*T := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [h₃,mul_le_mul_of_nonneg_right hη hT.le,hT]
  have h₅ : (m:ℝ) ≤ (1-η/4)*T := by linarith only [h₄,hi,mul_pos hηp hT]
  have h₆ : (m:ℝ) < T := by linarith only [h₅,mul_pos hηp hT]
  have h₇ : (i:ℝ) < T := by linarith only [hi,mul_pos hηp hT]
  refine ⟨hi',Nat.cast_le.mp (h₆.le.trans hn),?_,?_,h₅,?_,?_⟩
  · have hp := pos_of_mul_pos_left (hT.trans_le h₂) hl.le
    linarith only [hp,Nat.cast_nonneg (α:=ℝ) i]
  · rw [Nat.cast_sub hi']
    linarith only [h₂,h₆,hT]
  · have h₈ : 0 < T-i := sub_pos.mpr h₇
    have h₉ : 0 < T-m := sub_pos.mpr h₆
    unfold price rate
    field_simp
    linarith only [hi,h₄]
  · rw [Nat.cast_sub hi']
    linarith only [h₃,hn]

theorem tiny (hn : 1 < (n:ℝ)) (hL : 100000000 ≤ log n) :
    error n * ((n:ℝ)*(log n+1)) ≤ 1 ∧ (n:ℝ)*error n^2 ≤ 1 ∧ error n^2*log n ≤ 1 := by
  have h := zero_lt_one.trans hn
  have he : ((n:ℝ)^2)*error n ≤ 1 := by
    rw [error,← exp_log h,log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
    nlinarith only [hL]
  have hl := log_le_sub_one_of_pos h
  have he0 : 0 < error n := exp_pos _
  have hu : error n ≤ 1 := by
    rw [error,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hh : (n:ℝ)*error n^2 ≤ 1 := by
    have h₂ : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hn]
    exact (mul_le_mul h₂ (by nlinarith only [he0,hu] : error n^2 ≤ error n)
      (sq_nonneg _) (sq_nonneg _)).trans he
  refine ⟨?_,hh,?_⟩
  · have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hl] : log n+1 ≤ n) h.le
    linarith only [mul_le_mul_of_nonneg_left h₂ he0.le,he]
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (error n)),hh,sq_nonneg (error n)]

theorem row_budget {U W : ℝ} (hn : 1 < (n:ℝ)) (hL : 100000000 ≤ log n)
    (hi : i ≤ m) (hd : n ≤ 3*(n-i))
    (hc : 1000000 ≤ price η T i*log n) (he : price η T m ≤ 2*price η T i)
    (hgap : ((m-i:ℕ):ℝ)*log n ≤ 2*n)
    (hu : ((n-i:ℕ):ℝ)*U*log n ≤ 3*price η T m*log n*(n-m:ℕ) +
      ((m-i:ℕ):ℝ)*log n) (hw : |W-U| ≤ error n^2) :
    W ≤ rate η T i := by
  let N := ((n-i:ℕ):ℝ)
  let M := ((n-m:ℕ):ℝ)
  have hn' : (n:ℝ) ≤ 3*N := by unfold N; exact_mod_cast hd
  have hN : 0 < N := by linarith only [hn',hn]
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hs : M ≤ N := Nat.cast_le.mpr (Nat.sub_le_sub_left hi n)
  have hl := log_pos hn
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hw).2 (mul_pos hN hl).le
  have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).2.2 hN.le
  have h₃ := mul_le_mul_of_nonneg_right hc hN.le
  have h₄ := mul_le_mul_of_nonneg_right he (mul_nonneg hl.le hM)
  have h₅ := mul_le_mul_of_nonneg_left hs (by linarith only [hc] : 0 ≤ price η T i*log n)
  apply le_of_mul_le_mul_right _ (mul_pos hN hl)
  change N*U*log n ≤ 3*price η T m*log n*M + _ at hu
  unfold price at *
  linarith only [h₁,h₂,h₃,h₄,h₅,hgap,hu,hn',hN]

end
end HexPrefix
