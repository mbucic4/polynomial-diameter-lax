import Lax998107Proofs.DiameterBatch019
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Lax998107Proofs.DiameterBatch020
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Abel

namespace Lax998107Proofs

-- SmallBallScalar.lean
section

/-! # An inverse-power potential for the small-ball estimate

The drift and second-moment bounds on the increment of the energy
suffice. The Taylor estimate uses Bernoulli's inequality and only a
lower bound on that increment.
-/
namespace Twenty
open Finset
variable {p : ℕ} {Z B r δ z : ℝ}

/-- Shift in the inverse-power potential. -/
def offset (B : ℝ) (p : ℕ) : ℝ := (100*B*p)^4

theorem offset_pos (hB : 1 ≤ B) (hp : 1 ≤ p) : 0 < offset B p := by
  unfold offset
  have : (0:ℝ) < p := Nat.cast_pos.mpr hp
  positivity

theorem offset_budget (hB : 1 ≤ B) (hp : 1 ≤ p) :
    10*(p:ℝ)^2*(B^2+1)^2 ≤ offset B p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hh : B^2+1 ≤ 2*B^2 := by linarith only [one_le_pow₀ hB (n := 2)]
  calc
    _ ≤ 10*(p:ℝ)^4*(2*B^2)^2 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' (by decide : 2 ≤ 4)) (by norm_num))
        (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by positivity)
    _ = 40*(B^4*(p:ℝ)^4) := by ring
    _ ≤ 100^4*(B^4*(p:ℝ)^4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold offset; ring

theorem shift_lower (hB : 1 ≤ B) (hp : 1 ≤ p) (hz : r^2 + offset B p ≤ Z)
    (hd : -(2*r*B + 1/2) ≤ δ) : Z/2 ≤ Z + (p:ℝ)*δ := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 4*(p:ℝ)^2*B^2 + p ≤ 10*(p:ℝ)^2*(B^2+1)^2 := by
    have h₁ : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [hp']
    linarith only [h₁,sq_nonneg (p:ℝ),
      mul_nonneg (sq_nonneg (p:ℝ)) (sq_nonneg B),
      mul_nonneg (sq_nonneg (p:ℝ)) (show 0 ≤ B^4 by positivity)]
  linarith only [h₀.trans (offset_budget hB hp),hz,sq_nonneg (r-2*(p:ℝ)*B),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p)]

private lemma bernoulli {p : ℕ} (hz : 0 < 1+z)
    (hl : 1/2 ≤ 1+(p:ℝ)*z) :
    ((1+z)^p)⁻¹ ≤ 1-(p:ℝ)*z+2*((p:ℝ)*z)^2 := by
  have ht : 0 < 1+(p:ℝ)*z := by linarith only [hl]
  calc
    _ ≤ (1+(p:ℝ)*z)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le ht (one_add_mul_le_pow (by linarith only [hz]) p)
    _ = 1-(p:ℝ)*z + ((p:ℝ)*z)^2/(1+(p:ℝ)*z) := by
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_le_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ((p:ℝ)*z))]

theorem reciprocal_jump (hz : 0 < Z) (hd : 0 < Z+δ)
    (hl : Z/2 ≤ Z + (p:ℝ)*δ) :
    ((Z+δ)^p)⁻¹ ≤ (Z^p)⁻¹ *
      (1-((p:ℝ)/Z)*δ + 2*((p:ℝ)/Z)^2*δ^2) := by
  have hx : Z * (1+δ/Z) = Z+δ := by field_simp
  have hy : Z * (1+(p:ℝ)*(δ/Z)) = Z+(p:ℝ)*δ := by field_simp
  have ha : 0 < 1+δ/Z := pos_of_mul_pos_right (hx.symm ▸ hd) hz.le
  have hb : 1/2 ≤ 1+(p:ℝ)*(δ/Z) := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [hy,hl]
  rw [← hx,mul_pow,mul_inv]
  refine mul_le_mul_of_nonneg_left ((bernoulli ha hb).trans_eq ?_) (by positivity)
  ring

end Twenty

end

-- SmallBallMean.lean
section

/-! # One-step decrease of the inverse-power potential -/
namespace Twenty
open Finset
variable {A : Type*} [Fintype A] {p : ℕ} {Z M Q r B : ℝ}

theorem drift_budget (hz : 0 < Z) (hm : 2/5 ≤ M) (hq : 5*(p:ℝ)*Q ≤ Z) :
    1-((p:ℝ)/Z)*M + 2*((p:ℝ)/Z)^2*Q ≤ 1 := by
  have h : (p:ℝ)/Z * (2*Q) ≤ M := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hz]
    linarith only [hq,hz,mul_le_mul_of_nonneg_right hm hz.le]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p:ℝ)/Z)]

theorem second_budget (hB : 1 ≤ B) (hp : 1 ≤ p) (hz : r^2+offset B p ≤ Z)
    {D : ℝ} (hd : D ≤ r^2/(50*p))
    (hq : Q ≤ 8*D + 2*(B^2+1)^2) :
    5*(p:ℝ)*Q ≤ Z := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by positivity)] at hd
  have h : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [hp']
  linarith only [hd,hz,offset_budget hB hp,sq_nonneg r,
    mul_le_mul_of_nonneg_left h (sq_nonneg (B^2+1)),
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)]

theorem mean_jump (w Δ : A → ℝ) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hz : 0 < Z)
    (hd : ∀ a, w a ≠ 0 → 0 < Z+Δ a)
    (hl : ∀ a, w a ≠ 0 → Z/2 ≤ Z+(p:ℝ)*Δ a)
    (hm : 2/5 ≤ ∑ a, w a * Δ a) (hq : 5*(p:ℝ)*(∑ a, w a*(Δ a)^2) ≤ Z) :
    (∑ a, w a * ((Z+Δ a)^p)⁻¹) ≤ (Z^p)⁻¹ := by
  let t := (p:ℝ)/Z
  have hu (a : A) : w a * ((Z+Δ a)^p)⁻¹ ≤ (Z^p)⁻¹ *
      (w a - t*(w a*Δ a) + (2*t^2)*(w a*(Δ a)^2)) := by
    by_cases ha : w a = 0
    · simp [ha]
    refine (mul_le_mul_of_nonneg_left
      (reciprocal_jump hz (hd _ ha) (hl _ ha)) (hw a)).trans_eq ?_
    unfold t
    ring
  apply (sum_le_sum (s := univ) fun a _ => hu a).trans
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,ht]
  exact mul_le_of_le_one_right (by positivity) (drift_budget hz hm hq)

end Twenty

end

-- SmallBallMoments.lean
section

/-! # First and second moments of an energy increment -/
namespace Twenty
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p m : ℕ} {B : ℝ}

def jump (x y : E) : ℝ := 2*⟪x,y⟫ + ‖y‖^2 - 1/2

theorem jump_energy (x y : E) (O : E ≃ₗᵢ[ℝ] E) :
    ‖x + O y‖^2 = ‖x‖^2 + jump (O.symm x) y + 1/2 := by
  have he : ⟪O.symm x,y⟫ = ⟪x,O y⟫ := by
    rw [← O.inner_map_map,O.apply_symm_apply]
  rw [norm_add_sq_real,O.norm_map,jump,he]
  ring

theorem jump_lower (x y : E) (hy : ‖y‖ ≤ B) :
    -(2*‖x‖*B + 1/2) ≤ jump x y := by
  have h := (abs_le.mp (abs_real_inner_le_norm x y)).1
  unfold jump
  linarith only [h,mul_le_mul_of_nonneg_left hy (norm_nonneg x),sq_nonneg ‖y‖]

theorem jump_upper (x y : E) (hy : ‖y‖ ≤ B) :
    jump x y ^ 2 ≤ 8*⟪x,y⟫^2 + 2*(B^2+1)^2 := by
  have h : |‖y‖^2 - 1/2| ≤ B^2+1 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg B,sq_nonneg ‖y‖]
    · linarith only [pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  unfold jump
  linarith only [hh,sq_nonneg (2*⟪x,y⟫ - (‖y‖^2-1/2))]

theorem mean_lower (w : A → ℝ) (Y : A → E) (x : E) (ht : ∑ a, w a = 1)
    (hx : ‖x‖ ≤ 2*(m:ℝ)*B)
    (hm : (m:ℝ)*B*‖∑ a, w a • Y a‖ ≤ 1/10)
    (hv : 3/2 ≤ ∑ a, w a * ‖Y a‖^2) :
    2/5 ≤ ∑ a, w a * jump x (Y a) := by
  let M := ∑ a, w a • Y a
  have hi := (abs_le.mp (abs_real_inner_le_norm x M)).1
  have h : -(2/10:ℝ) ≤ ⟪x,M⟫ := by
    have hhm : (m:ℝ)*B*‖M‖ ≤ 1/10 := hm
    linarith only [hi,hhm,mul_le_mul_of_nonneg_right hx (norm_nonneg M)]
  have he (a : A) : w a * jump x (Y a) =
      2*⟪x,w a • Y a⟫ + w a * ‖Y a‖^2 - w a * (1/2) := by
    rw [jump,real_inner_smul_right]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← inner_sum,← sum_mul,ht]
  unfold M at h
  linarith only [h,hv]

theorem mean_upper (w : A → ℝ) (Y : A → E) (x : E)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hb : ∀ a, w a ≠ 0 → ‖Y a‖ ≤ B) :
    (∑ a, w a * (jump x (Y a))^2) ≤
      8 * (∑ a, w a * ⟪x,Y a⟫^2) + 2*(B^2+1)^2 := by
  have h (a : A) :
      w a * (jump x (Y a))^2 ≤ 8*(w a * ⟪x,Y a⟫^2) + w a * (2*(B^2+1)^2) := by
    by_cases ha : w a = 0
    · simp [ha]
    exact (mul_le_mul_of_nonneg_left (jump_upper x (Y a) (hb _ ha)) (hw a)).trans_eq (by ring)
  have hu := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_add_distrib,← mul_sum,← sum_mul,ht,one_mul] at hu
  exact hu

end
end Twenty

end

-- SmallBallStep.lean
section

/-! # Conditional estimate after an arbitrary history

The rotation can depend on the past. It is fixed when taking the
expectation in this lemma.
-/
namespace Twenty
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}

structure Hyp (w : A → ℝ) (Y : A → E) (m p : ℕ) (B : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  p_pos : 1 ≤ p
  B_pos : 1 ≤ B
  bounded : ∀ a, w a ≠ 0 → ‖Y a‖ ≤ B
  drift : (m:ℝ)*B*‖∑ a, w a • Y a‖ ≤ 1/10
  variance : 3/2 ≤ ∑ a, w a * ‖Y a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x,Y a⟫^2) ≤ ‖x‖^2/(50*p)

/-- k is the number of letters yet to be read. -/
def energy (B : ℝ) (p k : ℕ) (x : E) := ‖x‖^2 + offset B p + (k:ℝ)/2
def potential (B : ℝ) (p k : ℕ) (x : E) := ((energy B p k x)^p)⁻¹

omit [InnerProductSpace ℝ E] in
theorem energy_pos (hB : 1 ≤ B) (hp : 1 ≤ p) (k : ℕ) (x : E) :
    0 < energy B p k x := by
  have := offset_pos hB hp
  unfold energy
  positivity

theorem energy_step (B : ℝ) (p k : ℕ) (x y : E) (O : E ≃ₗᵢ[ℝ] E) :
    energy B p k (x + O y) = energy B p (k+1) x + jump (O.symm x) y := by
  unfold energy
  rw [jump_energy,Nat.cast_add,Nat.cast_one]
  ring

theorem step (h : Hyp w Y m p B) (k : ℕ) (x : E) (O : E ≃ₗᵢ[ℝ] E)
    (hx : ‖x‖ ≤ 2*(m:ℝ)*B) :
    (∑ a, w a * potential B p k (x + O (Y a))) ≤ potential B p (k+1) x := by
  let Z := energy B p (k+1) x
  have hpos := energy_pos h.B_pos h.p_pos (k+1) x
  have hz : ‖O.symm x‖^2 + offset B p ≤ Z := by
    rw [O.symm.norm_map]
    exact le_add_of_nonneg_right (by positivity)
  have hx' : ‖O.symm x‖ ≤ 2*(m:ℝ)*B := by rwa [O.symm.norm_map]
  unfold potential
  simp_rw [energy_step]
  refine mean_jump w (fun a => jump (O.symm x) (Y a)) h.nn h.total hpos ?_ ?_
    (mean_lower w Y _ h.total hx' h.drift h.variance)
    (second_budget h.B_pos h.p_pos hz (h.direction _) (mean_upper w Y _ h.nn h.total h.bounded))
  · intro a _
    rw [← energy_step]
    exact energy_pos h.B_pos h.p_pos _ _
  · intro a ha
    exact shift_lower h.B_pos h.p_pos hz (jump_lower _ _ (h.bounded a ha))

end
end Twenty

end

-- SmallBallIterate.lean
section

/-! # Iteration on independent letters -/
namespace Twenty
open Finset Five
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

theorem radius (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Predictable Y X m) {j : ℕ} (hj : j ≤ m) (q : Fin j → A)
    (hq : trials w q ≠ 0) : ‖X j q‖ ≤ (j:ℝ)*B := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => A)).surjective q
    change trials w (extend q a) ≠ 0 at hq
    rw [weight_extend] at hq
    have hq₁ := left_ne_zero_of_mul hq
    have ha := right_ne_zero_of_mul hq
    obtain ⟨O,hO⟩ := hX j hj q
    change ‖X (j+1) (extend q a)‖ ≤ _
    rw [hO,Nat.cast_succ,add_mul,one_mul]
    apply le_trans (norm_add_le _ _)
    rw [O.norm_map]
    exact add_le_add (ih (by omega) q hq₁) (h.bounded a ha)

/-- Center the event at any point in the reachable ball. This allows a
direct estimate on each fibre of an encoding, with no symmetry assumption. -/
theorem mean_potential (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Predictable Y X m) (c : E) (hc : ‖c‖ ≤ (m:ℝ)*B) (j : ℕ) (hj : j ≤ m) :
    (∑ q, trials w q * potential B p (m-j) (X j q - c)) ≤ potential B p m (0:E) := by
  induction j with
  | zero =>
    simp_rw [h₀,Nat.sub_zero]
    rw [← sum_mul,trials_total w h.total,one_mul]
    have hle : energy B p m (0:E) ≤ energy B p m (0-c) := by
      unfold energy
      rw [norm_zero]
      exact add_le_add_left (add_le_add_left (pow_le_pow_left₀ le_rfl (norm_nonneg _) 2) _) _
    unfold potential
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (pow_pos (energy_pos h.B_pos h.p_pos m (0:E)) p)
      (pow_le_pow_left₀ (energy_pos h.B_pos h.p_pos m (0:E)).le hle p)
  | succ j ih =>
    rw [condition_last w (fun q => potential B p (m-(j+1)) (X (j+1) q - c))]
    refine le_trans ?_ (ih (by omega))
    refine sum_le_sum fun q _ => ?_
    by_cases hq : trials w q = 0
    · simp [hq]
    obtain ⟨O,hO⟩ := hX j hj q
    have hx : ‖X j q‖ ≤ (m:ℝ)*B := (radius h h₀ hX (by omega) q hq).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le_one.trans h.B_pos))
    apply mul_le_mul_of_nonneg_left _ (trials_nn w h.nn q)
    have hu : ‖X j q - c‖ ≤ 2*(m:ℝ)*B := by
      linarith only [norm_sub_le (X j q) c,hx,hc]
    have he (a) : X (j+1) (extend q a) - c = X j q - c + O (Y a) := by
      rw [hO,add_sub_right_comm]
    simp_rw [he]
    rw [show m-j = m-(j+1)+1 by omega]
    exact step h _ _ O hu

end Twenty

end

-- SmallBallConclusion.lean
section

/-! # Lemma 20. Anti-concentration under predictable rotations

There is no dimension restriction. Letter weights can vanish, and the
jump bound only applies to letters of positive probability. The result
also holds for a word of length zero.
-/
namespace Twenty
open Finset Five
open scoped RealInnerProductSpace
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

omit [InnerProductSpace ℝ E] in
private lemma terminal (hB : 1 ≤ B) (hp : 1 ≤ p) (x : E) (hx : ‖x‖ ≤ 1) :
    1 ≤ (offset B p + 1)^p * potential B p 0 x := by
  have h : energy B p 0 x ≤ offset B p + 1 := by
    unfold energy
    rw [Nat.cast_zero,zero_div,add_zero,add_comm]
    exact add_le_add_right ((pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (one_pow _)) _
  have he := energy_pos hB hp 0 x
  rw [potential,← div_eq_mul_inv,one_le_div (pow_pos he p)]
  exact pow_le_pow_left₀ he.le h p

theorem small_ball_center (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m) (c : E) (hc : ‖c‖ ≤ (m:ℝ)*B) :
    (∑ q, if ‖X m q - c‖ ≤ 1 then trials w q else 0) ≤
      ((offset B p+1)/(offset B p+(m:ℝ)/2))^p := by
  let C := (offset B p + 1)^p
  have hpos := offset_pos h.B_pos h.p_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hq (q : Fin m → A) : (if ‖X m q - c‖ ≤ 1 then trials w q else 0) ≤
      C * (trials w q * potential B p 0 (X m q - c)) := by
    have hw := trials_nn w h.nn q
    split
    · rename_i hx
      rw [mul_left_comm]
      exact le_mul_of_one_le_right hw (terminal h.B_pos h.p_pos _ hx)
    · have := energy_pos h.B_pos h.p_pos 0 (X m q - c)
      unfold potential
      positivity
  have hsum := mean_potential h h₀ hX c hc m le_rfl
  rw [Nat.sub_self] at hsum
  refine (sum_le_sum (s := univ) fun q _ => hq q).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum hC).trans_eq ?_
  rw [div_pow,div_eq_mul_inv]
  simp [C,potential,energy]

end Twenty

end

-- SmallBallEncoding.lean
section

/-! # Direct counting by fibres of an endpoint map

An encoding of an independent word must have many possible values
if the endpoint vectors in each fibre lie within distance one of
one another. The letter law need not be symmetric.
-/
namespace Twenty
open Finset Five
variable {A E K : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq K] {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

theorem fibre_prob (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m)
    (F : (Fin m → A) → K)
    (hd : ∀ q r, trials w q ≠ 0 → trials w r ≠ 0 → F q = F r → ‖X m q - X m r‖ ≤ 1)
    (k : K) :
    (∑ q, if F q = k then trials w q else 0) ≤
      ((offset B p+1)/(offset B p+(m:ℝ)/2))^p := by
  by_cases hk : ∃ r, trials w r ≠ 0 ∧ F r = k
  · obtain ⟨r,hr,rfl⟩ := hk
    have hu := small_ball_center h h₀ hX (X m r) (radius h h₀ hX le_rfl r hr)
    refine le_trans (sum_le_sum ?_) hu
    intro q _
    split
    · rename_i hq
      by_cases hw : trials w q = 0
      · simp [hw]
      rw [if_pos (hd q r hw hr hq)]
    · split
      · exact trials_nn _ h.nn _
      · exact le_rfl
  · have hz (q) : (if F q = k then trials w q else 0) = 0 := by
      split
      · rename_i hq
        exact Classical.byContradiction fun he => hk ⟨q,he,hq⟩
      · rfl
    simp_rw [hz,sum_const_zero]
    have := offset_pos h.B_pos h.p_pos
    positivity

theorem encoding_card (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m)
    (T : Finset K) (F : (Fin m → A) → K)
    (hs : ∀ q, trials w q ≠ 0 → F q ∈ T)
    (hd : ∀ q r, trials w q ≠ 0 → trials w r ≠ 0 → F q = F r → ‖X m q - X m r‖ ≤ 1) :
    ((offset B p+(m:ℝ)/2)/(offset B p+1))^p ≤ (T.card:ℝ) := by
  have hm := sum_le_sum (s := T) fun k _ => fibre_prob h h₀ hX F hd k
  rw [sum_comm,sum_const,nsmul_eq_mul] at hm
  have he (q) : (∑ k ∈ T, if F q = k then trials w q else 0) = trials w q := by
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i hq
      exact (not_ne_iff.mp fun hu => hq (hs _ hu)).symm
  simp_rw [he,trials_total w h.total] at hm
  have hu := offset_pos h.B_pos h.p_pos
  have hx : 0 < ((offset B p+1)/(offset B p+(m:ℝ)/2))^p := by positivity
  refine le_of_mul_le_mul_right (le_trans ?_ hm) hx
  have heq : ((offset B p+(m:ℝ)/2)/(offset B p+1)) *
      ((offset B p+1)/(offset B p+(m:ℝ)/2)) = 1 := by
    field_simp
  rw [← mul_pow,heq,one_pow]

end Twenty

end

-- SmallBallBudget.lean
section

/-! # The parameters in the small-norm branch of Proposition 19 -/
namespace Twenty
open Real
variable {n T p : ℕ} {R B : ℝ}

theorem block_bound (hn : 2 ≤ n) (hT : 10 ≤ (T:ℝ)) (ht : (n:ℝ)^6 ≤ T)
    (hp : 1 ≤ p) (hu : 200*(p:ℝ) ≤ n)
    (hb : B = 2*(n:ℝ)^2*sqrt T) :
    1 ≤ B ∧ B ≤ T ∧ offset B p ≤ (T:ℝ)^4 := by
  have ht' : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 1 ≤ B := by
    rw [hb]
    refine one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn')) ?_
    exact (le_sqrt (by norm_num) ht').mpr (by linarith only [hT])
  have h₂ : 100*B*p ≤ (T:ℝ) := by
    have hc : (n:ℝ)^3 ≤ sqrt T :=
      (le_sqrt (by positivity) ht').mpr (by rw [← pow_mul]; exact ht)
    calc
      _ = (200*(p:ℝ))*((n:ℝ)^2*sqrt T) := by rw [hb]; ring
      _ ≤ (n:ℝ)*((n:ℝ)^2*sqrt T) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (n:ℝ)^3*sqrt T := by ring
      _ ≤ sqrt T * sqrt T := mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)
      _ = _ := mul_self_sqrt ht'
  refine ⟨h₁,?_,pow_le_pow_left₀ (by positivity) h₂ 4⟩
  have h₃ := mul_le_mul_of_nonneg_left hp' (zero_le_one.trans h₁)
  linarith only [h₁,h₂,h₃]

end Twenty

end

-- SmallBallLog.lean
section

/-! # Converting the small-ball ratio to logarithmic growth -/
namespace Twenty
open Real
variable {T p n : ℕ} {u R : ℝ}

theorem ratio_lower (ht : 10 ≤ (T:ℝ)) (hu : u ≤ (T:ℝ)^4) (hp : 0 ≤ u) :
    (T:ℝ)^2 ≤ (u + ((T^10:ℕ):ℝ)/2) / (u+1) := by
  have h₁ : (1:ℝ) ≤ T := by linarith only [ht]
  rw [Nat.cast_pow,le_div_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (T:ℝ))
  have h₃ := mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6)
  linarith only [h₂,h₃,hp,pow_le_pow_right₀ h₁ (by decide : 2 ≤ 6),
    pow_le_pow_right₀ h₁ (by decide : 7 ≤ 10),pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6]

end Twenty

end

-- WalkEnergy.lean
section

/-! # A short walk supplies an almost harmonic displacement

We iterate lazy averaging. Its Dirichlet energy decreases by at least
half the squared drift. This gives the vector we need without a spectral
decomposition of the regular representation.
-/
namespace Walk
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Kernel (A E : Type*) [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  rot : A → E ≃ₗᵢ[ℝ] E
  rev : A ≃ A
  back : ∀ a, rot (rev a) = (rot a).symm
  even : ∀ a, w (rev a) = w a

namespace Kernel
variable (K : Kernel A E)

def drift (x : E) := ∑ a, K.w a • (K.rot a x - x)
def energy (x : E) : ℝ := -⟪x,K.drift x⟫
def step (x : E) := x + (1/2:ℝ) • K.drift x

theorem symmetric (x y : E) : ⟪x,K.drift y⟫ = ⟪y,K.drift x⟫ := by
  unfold drift
  rw [inner_sum,inner_sum,← Equiv.sum_comp K.rev]
  refine sum_congr rfl fun a _ => ?_
  rw [K.back,K.even,real_inner_smul_right,real_inner_smul_right,
    inner_sub_right,inner_sub_right,← (K.rot a).inner_map_map x ((K.rot a).symm y),
    (K.rot a).apply_symm_apply,real_inner_comm y (K.rot a x),real_inner_comm x y]

theorem squared (x : E) :
    (∑ a, K.w a * ‖K.rot a x - x‖^2) = 2*K.energy x := by
  unfold energy drift
  rw [inner_sum,← sum_neg_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [norm_sub_sq_real,(K.rot a).norm_map,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm x (K.rot a x)]
  ring

theorem nonneg (x : E) : 0 ≤ K.energy x := by
  have h := sum_nonneg (s := univ) fun a _ =>
    mul_nonneg (K.nn a) (sq_nonneg ‖K.rot a x - x‖)
  rw [K.squared] at h
  linarith only [h]

theorem upper (x : E) : K.energy x ≤ 2*‖x‖^2 := by
  have h (a : A) : ‖K.rot a x - x‖^2 ≤ 4*‖x‖^2 := by
    have h' := norm_sub_le (K.rot a x) x
    rw [(K.rot a).norm_map] at h'
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (by ring)
  have hh := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (h a) (K.nn a)
  rw [K.squared,← sum_mul,K.total,one_mul] at hh
  linarith only [hh]

theorem drift_add (x y : E) : K.drift (x + y) = K.drift x + K.drift y := by
  unfold drift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [map_add,← smul_add,add_sub_add_comm]

theorem drift_smul (c : ℝ) (x : E) : K.drift (c • x) = c • K.drift x := by
  unfold drift
  rw [smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,← smul_sub,smul_comm]

theorem descent (x : E) : K.energy (K.step x) ≤ K.energy x - ‖K.drift x‖^2/2 := by
  have h := K.upper (K.drift x)
  unfold energy at *
  unfold step
  rw [K.drift_add,K.drift_smul,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    K.symmetric x (K.drift x),real_inner_self_eq_norm_sq]
  linarith only [h]

end Kernel
end
end Walk

end

-- WalkDecay.lean
section

/-! # Slow decay implies a small normalized drift -/
namespace Walk.Kernel
open Real
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : Kernel A E)

theorem slow {T : ℕ} (ht : 0 < T) (v : E) (hv : ‖v‖ = 1)
    (hl : 2 * exp (-(T:ℝ)/2) < K.energy (K.step^[T^40] v)) :
    ∃ x, 0 < K.energy x ∧ ‖K.drift x‖^2 * (T:ℝ)^39 ≤ K.energy x := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  let c := (2*(T:ℝ)^39)⁻¹
  by_contra! hf
  have bound (x : E) : K.energy (K.step x) ≤ K.energy x * exp (-c) := by
    have hs : K.energy x ≤ ‖K.drift x‖^2 * (T:ℝ)^39 := by
      rcases (K.nonneg x).eq_or_lt with h|h
      · rw [← h]
        positivity
      · exact (hf x h).le
    have hd : K.energy x * c ≤ ‖K.drift x‖^2 / 2 := by
      unfold c
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith only [hs]
    refine (K.descent x).trans ?_
    linarith only [hd,mul_le_mul_of_nonneg_left (add_one_le_exp (-c)) (K.nonneg x)]
  have total (j : ℕ) : K.energy (K.step^[j] v) ≤ 2*exp (j*(-c)) := by
    induction j with
    | zero => simpa [hv] using K.upper v
    | succ j ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,exp_add,← mul_assoc]
      exact (bound _).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
  have he : (↑(T^40 : ℕ):ℝ)*(-c) = -(T:ℝ)/2 := by
    unfold c
    rw [Nat.cast_pow]
    field_simp
  have hu := total (T^40)
  rw [he] at hu
  exact hl.not_ge hu

end Walk.Kernel

end

-- WalkRegular.lean
section

/-! # The lazy walk in the real regular representation -/
namespace Walk
open Finset Equiv WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Space (V : Type*) [Fintype V] [DecidableEq V] := EuclideanSpace ℝ (Perm V)

def regular (g : Perm V) : Space V ≃ₗᵢ[ℝ] Space V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g)

lemma regular_apply (g : Perm V) (v : Space V) (x : Perm V) :
    regular g v x = v (g⁻¹*x) := rfl

lemma regular_mul (g h : Perm V) (v : Space V) :
    regular (g*h) v = regular g (regular h v) := by
  ext x
  simp only [regular_apply,mul_inv_rev,mul_assoc]

lemma regular_inv (g : Perm V) : regular g⁻¹ = (regular g).symm := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (regular g).injective
  rw [← regular_mul,mul_inv_cancel,(regular g).apply_symm_apply]
  ext x
  simp [regular_apply]

variable {S : Finset (Perm V)}

def reverse (hs : ∀ g ∈ S, g⁻¹ ∈ S) : S ≃ S where
  toFun g := ⟨g.val⁻¹,hs g.val g.property⟩
  invFun g := ⟨g.val⁻¹,hs g.val g.property⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)

def simple (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card) :
    Kernel S (Space V) where
  w _ := (S.card:ℝ)⁻¹
  nn _ := by positivity
  total := by simp [Nat.ne_of_gt hp]
  rot a := regular a.val
  rev := reverse hs
  back g := regular_inv g.val
  even _ := rfl

variable (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)

lemma step_apply (v : Space V) (x : Perm V) :
    (simple hs hp).step v x =
      v x + (1/2:ℝ) * ∑ a : S, (S.card:ℝ)⁻¹ * (v (a.val⁻¹*x) - v x) := by
  let L : Space V →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ => ℝ) x
  change L ((simple hs hp).step v) = _
  rw [Kernel.step,map_add,map_smul,Kernel.drift,map_sum]
  simp only [map_smul,map_sub]
  rfl

lemma step_mass (v : Space V) :
    ∑ x, (simple hs hp).step v x = ∑ x, v x := by
  simp only [step_apply]
  rw [sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun x (a : S) => (S.card:ℝ)⁻¹ * (v (a.val⁻¹*x) - v x))]
  have h (a : S) : ∑ x, (S.card:ℝ)⁻¹ * (v (a.val⁻¹*x) - v x) = 0 := by
    have he : ∑ x, v (a.val⁻¹*x) = ∑ x, v x := Equiv.sum_comp (Equiv.mulLeft a.val⁻¹) v
    rw [← mul_sum,sum_sub_distrib,he,sub_self,mul_zero]
  simp [h]

def density (j : ℕ) : Space V :=
  ((simple hs hp).step)^[j] (PiLp.single 2 1 1)

theorem density_mass (j : ℕ) : ∑ x, density hs hp j x = 1 := by
  induction j with
  | zero => simp [density,PiLp.single_apply]
  | succ j ih =>
    unfold density
    rw [Function.iterate_succ_apply',step_mass]
    exact ih

lemma letter_mem {a : Perm V} (ha : a ∈ S) : a ∈ ball S 1 := by
  exact mem_ball.mpr ⟨[a],by simp [ha]⟩

theorem density_zero (j : ℕ) (x : Perm V) (hx : x ∉ ball S j) :
    density hs hp j x = 0 := by
  induction j generalizing x with
  | zero =>
    have h : x ≠ 1 := fun h => hx (h.symm ▸ one_mem S 0)
    simp [density,h]
  | succ j ih =>
    have hz := ih x fun h => hx (ball_mono (Nat.le_succ _) h)
    have ha (a : S) : density hs hp j (a.val⁻¹*x) = 0 := by
      apply ih
      intro h
      have hh := WordBall.mul_mem (letter_mem a.property) h
      rw [mul_inv_cancel_left,add_comm] at hh
      exact hx hh
    have he : density hs hp (j+1) = (simple hs hp).step (density hs hp j) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,step_apply]
    simp [hz,ha]

end
end Walk

end

-- WalkLower.lean
section

/-! # A missed point prevents arbitrarily fast decay

The mass of the lazy walk is one and its support stays in the current
ball. If a point y of the group is missed, the value at any other point
is bounded by comparing it with y along a path of length at most n!.
-/
namespace Walk
open Finset Equiv WordBall Real
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)

theorem letter_square (v : Space V) (a : S) :
    ‖regular a.val v - v‖^2 ≤ 2*S.card*(simple hs hp).energy v := by
  let K := simple hs hp
  have hh := single_le_sum (f := fun g => K.w g * ‖K.rot g v - v‖^2)
    (fun g _ => mul_nonneg (K.nn g) (sq_nonneg _)) (mem_univ a)
  rw [K.squared] at hh
  have h : (0:ℝ) < S.card := by exact_mod_cast hp
  change (S.card:ℝ)⁻¹ * ‖regular a.val v - v‖^2 ≤ _ at hh
  rw [inv_mul_le_iff₀ h] at hh
  exact hh.trans_eq (by unfold K; ring)

theorem regular_subadd (v : Space V) (x y : Perm V) :
    ‖regular (x*y) v - v‖ ≤ ‖regular x v - v‖ + ‖regular y v - v‖ := by
  rw [regular_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (regular x v) _).trans ?_
  rw [← map_sub,(regular x).norm_map]

theorem mass_lower (v : Space V) (hm : ∑ x, v x = 1)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hz : ∀ x, v x ≠ 0 → x ∈ alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (h0 : v y = 0) :
    1 ≤ ((Fintype.card V).factorial:ℝ)^4 * 2 * S.card * (simple hs hp).energy v := by
  let B := √(2*S.card*(simple hs hp).energy v)
  have hB : B^2 = 2*S.card*(simple hs hp).energy v :=
    sq_sqrt (mul_nonneg (by positivity) ((simple hs hp).nonneg _))
  have hb : 0 ≤ B := sqrt_nonneg _
  have h1 : ‖regular (1 : Perm V) v - v‖ = 0 := by
    have h : regular 1 v = v := by ext; simp [regular_apply]
    rw [h,sub_self,norm_zero]
  have ha (x : Perm V) (hx : x ∈ S) : ‖regular x v - v‖ ≤ B := by
    have h := letter_square hs hp v ⟨x,hx⟩
    exact le_of_sq_le_sq ((show ‖regular x v - v‖^2 ≤ _ from h).trans_eq hB.symm) hb
  have hx (x : Perm V) : v x ≤ (Fintype.card V).factorial * B := by
    by_cases h : v x = 0
    · rw [h]
      positivity
    have hxy : x*y⁻¹ ∈ alternatingGroup V :=
      (alternatingGroup V).mul_mem (hz _ h) ((alternatingGroup V).inv_mem hy)
    have hu := word_bound (fun g => ‖regular g v - v‖) hb h1 (regular_subadd v)
      ha (short hs hg hxy)
    have hh := (PiLp.norm_apply_le (regular (x*y⁻¹) v - v) x).trans hu
    change ‖regular (x*y⁻¹) v x - v x‖ ≤ _ at hh
    rw [regular_apply,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,
      h0,zero_sub,norm_neg,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have hu := sum_le_sum (s := univ) fun x _ => hx x
  rw [hm,sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] at hu
  have hh := pow_le_pow_left₀ zero_le_one hu 2
  rw [one_pow,mul_pow,mul_pow,hB] at hh
  exact hh.trans_eq (by ring)

theorem lower {T : ℕ} (hn : 2 ≤ Fintype.card V) (ht : (Fintype.card V)^10 ≤ T)
    (hc : S.card ≤ (Fintype.card V)^3)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (hy' : y ∉ ball S (T^40)) :
    2*exp (-(T:ℝ)/2) < (simple hs hp).energy (density hs hp (T^40)) := by
  have hz (x : Perm V) (hx : density hs hp (T^40) x ≠ 0) : x ∈ alternatingGroup V := by
    exact in_group (r := T^40) hg (by by_contra h; exact hx (density_zero hs hp _ x h))
  have h := mass_lower hs hp _ (density_mass hs hp (T^40)) hg hz y hy (density_zero hs hp _ _ hy')
  exact lt_of_mul_lt_mul_left ((factorial_budget hn ht hc).trans_le h) (by positivity)

end
end Walk

end

-- WalkNormalized.lean
section

/-! # Constructing a normalized cocycle directly from a missed point -/
namespace Walk
open Finset Equiv WordBall Real
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {T : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)
    (v : Space V)

def displacement (g : Perm V) : Space V :=
  (√((simple hs hp).energy v))⁻¹ • (regular g v - v)

theorem displacement_add (g h : Perm V) :
    displacement hs hp v (g*h) =
      displacement hs hp v g + regular g (displacement hs hp v h) := by
  unfold displacement
  rw [regular_mul,map_smul,map_sub,← smul_add,add_comm (_ - v),sub_add_sub_cancel]

theorem displacement_sq (g : Perm V) :
    ‖displacement hs hp v g‖^2 =
      ((simple hs hp).energy v)⁻¹ * ‖regular g v - v‖^2 := by
  rw [displacement,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    sq_sqrt ((simple hs hp).nonneg _)]

variable {v}

def normalized (hc : S.card ≤ (Fintype.card V)^3) (hn : 2 ≤ Fintype.card V)
    (hv : 0 < (simple hs hp).energy v)
    (hd : ‖(simple hs hp).drift v‖^2 * (T:ℝ)^39 ≤ (simple hs hp).energy v) :
    Model S (Space V) T where
  w := (simple hs hp).w
  nn := (simple hs hp).nn
  total := (simple hs hp).total
  ρ := regular
  mul := regular_mul
  b := displacement hs hp v
  zero := by
    have he : regular 1 v = v := by ext; simp [regular_apply]
    rw [displacement,he,sub_self,smul_zero]
  add := displacement_add hs hp v
  bound a := by
    have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have hc' : (S.card:ℝ) ≤ (Fintype.card V:ℝ)^3 := by exact_mod_cast hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [displacement_sq,inv_mul_le_iff₀ hv]
    refine (letter_square hs hp v a).trans ?_
    rw [mul_comm _ ((simple hs hp).energy v)]
    apply mul_le_mul_of_nonneg_left _ hv.le
    have hh := mul_le_mul_of_nonneg_left hn' (show 0 ≤ (Fintype.card V:ℝ)^3 by positivity)
    linarith only [hc',hh,show 0 ≤ (Fintype.card V:ℝ)^3 by positivity]
  second := by
    simp_rw [displacement_sq]
    let K := simple hs hp
    calc
      _ = (K.energy v)⁻¹ * ∑ a, K.w a * ‖K.rot a v - v‖^2 := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        exact mul_left_comm _ _ _
      _ = _ := by rw [K.squared]; unfold K; field_simp
  drift := by
    have he : ∑ a : S, (simple hs hp).w a • displacement hs hp v a.val =
        (√((simple hs hp).energy v))⁻¹ • (simple hs hp).drift v := by
      rw [Kernel.drift,smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [displacement,smul_comm]
      rfl
    rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
      sq_sqrt hv.le,mul_assoc,inv_mul_le_iff₀ hv,mul_one]
    exact hd

include hs in
theorem exists_model (hn : 2 ≤ Fintype.card V) (ht : (Fintype.card V)^10 ≤ T)
    (hc : S.card ≤ (Fintype.card V)^3)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (hy' : y ∉ ball S (T^40)) :
    Nonempty (Model S (Space V) T) := by
  have hp : 0 < S.card := by
    obtain ⟨l,hl,_,rfl⟩ := mem_ball.mp (short hs hg hy)
    cases l with
    | nil => exact False.elim (hy' (one_mem _ _))
    | cons a l => exact card_pos.mpr ⟨a,hl _ List.mem_cons_self⟩
  have hl := lower hs hp hn ht hc hg y hy hy'
  have ht' : 0 < T := lt_of_lt_of_le (pow_pos (by omega) _) ht
  have hv : ‖(PiLp.single 2 1 1 : Space V)‖ = 1 := by simp
  obtain ⟨x,hx,hd⟩ := (simple hs hp).slow ht' _ hv hl
  exact ⟨normalized hs hp hc hn hx hd⟩

end
end Walk

end

-- SmallBallTailStep.lean
section

/-! # A high moment of one orthogonally rotated increment -/
namespace Twenty.Tail
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {f : A → E} {B s : ℝ} {k : ℕ}

def Z (s B : ℝ) (x : E) := ‖x‖^2 + s*B^2
def Δ (x y : E) := 2*⟪x,y⟫ + ‖y‖^2

end
end Twenty.Tail

end

-- SmallBallTailJoint.lean
section

/-! # Joint truncation by the commutator and displacement thresholds

Use the displacement tail at the higher moment order, and the commutator
bound only on the remaining words. No independence of these tests is needed.
-/
namespace Twenty.Tail
open Finset Real
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {D q c : ℝ}

private theorem combine (w C : I → ℝ) (Y : I → E) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) :
    (∑ i, if C i ≤ c ∧ ‖Y i‖ ≤ q then 0 else w i * (1+‖Y i‖^2)) ≤
      (∑ i, if q < ‖Y i‖ then w i * (1 + ‖Y i‖^2) else 0) +
        (1+q^2)/c^2 * (∑ i, w i * C i ^ 2) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw' := hw i
  have hb : 0 ≤ (1+q^2)/c^2 * (w i * C i ^ 2) := by positivity
  by_cases hy : q < ‖Y i‖
  · rw [if_neg (fun h => hy.not_ge h.2),if_pos hy]
    exact le_add_of_nonneg_right hb
  rw [if_neg hy,zero_add]
  replace hy := le_of_not_gt hy
  by_cases hi : C i ≤ c
  · rwa [if_pos ⟨hi,hy⟩]
  rw [if_neg (fun h => hi h.1)]
  have hu := pow_le_pow_left₀ hc.le ((lt_of_not_ge hi).le) 2
  calc
    _ ≤ w i * (1+q^2) := mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) _) hw'
    _ = (1+q^2)/c^2 * (w i * c^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hw') (by positivity)

private theorem cutoff (hd : 2 ≤ D) (hq : 0 ≤ q) (hqd : q ≤ D) :
    D^(-10:ℝ) + (1+q^2)/(D^(-400:ℝ))^2 * D^(-1999:ℝ) ≤ D^(-9:ℝ) := by
  have hd' : 1 ≤ D := by linarith only [hd]
  have hd₀ : 0 < D := zero_lt_one.trans_le hd'
  have hu : 1 + q^2 ≤ D^(3:ℝ) := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
    linarith only [pow_le_pow_left₀ hq hqd 2,one_le_pow₀ hd' (n := 2),
      mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
  have h : (1+q^2)/(D^(-400:ℝ))^2 * D^(-1999:ℝ) ≤ D^(-10:ℝ) := by
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hu (sq_nonneg _)) (by positivity)).trans ?_
    rw [← rpow_mul_natCast hd₀.le,← rpow_sub hd₀,← rpow_add hd₀]
    exact rpow_le_rpow_of_exponent_le hd' (by norm_num)
  have h' : D * D^(-10:ℝ) = D^(-9:ℝ) := by
    rw [show (-9:ℝ) = 1 + (-10:ℝ) by norm_num,rpow_add hd₀,rpow_one]
  linarith only [h,h',mul_le_mul_of_nonneg_right hd (show 0 ≤ D^(-10:ℝ) by positivity)]

theorem joint (w C : I → ℝ) (Y : I → E)
    (hd : 2 ≤ D) (hq : 0 ≤ q) (hqd : q ≤ D) (hw : ∀ i, 0 ≤ w i)
    (hc : (∑ i, w i * C i ^ 2) ≤ D^(-1999:ℝ))
    (hy : (∑ i, if q < ‖Y i‖ then w i * (1 + ‖Y i‖^2) else 0) ≤ D^(-10:ℝ)) :
    (∑ i, if C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ q then 0 else w i * (1+‖Y i‖^2)) ≤
      D^(-9:ℝ) := by
  refine (combine w C Y hw (by positivity)).trans ?_
  exact (add_le_add hy (mul_le_mul_of_nonneg_left hc (by positivity))).trans (cutoff hd hq hqd)

end Twenty.Tail

end

-- RotationWordMetric.lean
section

/-! # Operator distance between rotations

Work on an arbitrary real normed space. Surjective isometries suffice,
so no compactness or eigenvalue decomposition is needed here.
-/
namespace RotationWord
noncomputable section
abbrev Rot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃ₗᵢ[ℝ] E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def op (X : Rot E) : E →L[ℝ] E := X.toLinearIsometry.toContinuousLinearMap

def gap (X Y : Rot E) : ℝ := ‖op X - op Y‖

lemma gap_nonneg (X Y : Rot E) : 0 ≤ gap X Y := norm_nonneg _

@[simp] lemma gap_self (X : Rot E) : gap X X = 0 := by simp [gap]

lemma gap_symm (X Y : Rot E) : gap X Y = gap Y X := norm_sub_rev _ _

lemma gap_triangle (X Y Z : Rot E) : gap X Z ≤ gap X Y + gap Y Z :=
  calc
    _ = ‖(op X - op Y) + (op Y - op Z)‖ := by rw [sub_add_sub_cancel]; rfl
    _ ≤ _ := norm_add_le _ _

lemma apply_gap (X Y : Rot E) (x : E) : ‖X x - Y x‖ ≤ gap X Y * ‖x‖ :=
  (op X - op Y).le_opNorm x

lemma gap_le {X Y : Rot E} {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ x, ‖X x - Y x‖ ≤ r * ‖x‖) : gap X Y ≤ r :=
  (op X - op Y).opNorm_le_bound hr hn

lemma rot_mul (X Y : Rot E) (x : E) : (X*Y) x = X (Y x) := rfl
lemma rot_one (x : E) : (1 : Rot E) x = x := rfl

lemma norm_difference (X : Rot E) (u v : E) : ‖X u - X v‖ = ‖u - v‖ := by
  rw [← map_sub,X.norm_map]

private lemma left_le (X Y Z : Rot E) : gap (X*Y) (X*Z) ≤ gap Y Z := by
  refine gap_le (gap_nonneg _ _) fun x => ?_
  rw [rot_mul,rot_mul,norm_difference]
  exact apply_gap _ _ _

private lemma right_le (X Y Z : Rot E) : gap (X*Z) (Y*Z) ≤ gap X Y := by
  refine gap_le (gap_nonneg _ _) fun x => ?_
  simpa only [rot_mul,Z.norm_map] using apply_gap X Y (Z x)

lemma gap_left (X Y Z : Rot E) : gap (X*Y) (X*Z) = gap Y Z := by
  refine le_antisymm (left_le _ _ _) ?_
  simpa only [inv_mul_cancel_left] using left_le X⁻¹ (X*Y) (X*Z)

lemma gap_right (X Y Z : Rot E) : gap (X*Z) (Y*Z) = gap X Y := by
  refine le_antisymm (right_le _ _ _) ?_
  simpa only [mul_inv_cancel_right] using right_le (X*Z) (Y*Z) Z⁻¹

lemma power_gap (X : Rot E) (j : ℕ) : gap (X^j) 1 ≤ (j:ℝ)*gap X 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := gap_triangle (X^(j+1)) (X^j) 1
    have he : gap (X^(j+1)) (X^j) = gap X 1 := by
      simpa only [← pow_succ,mul_one] using gap_left (X^j) X 1
    rw [he] at h
    rw [Nat.cast_succ]
    linarith only [h,ih]

def comm (X Y : Rot E) : Rot E := X * Y * X⁻¹ * Y⁻¹

lemma comm_gap (X Y : Rot E) : gap (comm X Y) 1 = gap (X*Y) (Y*X) := by
  rw [← gap_right (comm X Y) 1 (Y*X),one_mul,comm]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

lemma comm_bound (X Y : Rot E) : gap (comm X Y) 1 ≤ 2*gap X 1 * gap Y 1 := by
  rw [comm_gap]
  refine gap_le (mul_nonneg (mul_nonneg (by norm_num) (gap_nonneg _ _))
    (gap_nonneg _ _)) fun x => ?_
  have he : (X*Y) x - (Y*X) x =
      (X (Y x-x)-(Y x-x)) - (Y (X x-x)-(X x-x)) := by
    rw [rot_mul,rot_mul,map_sub,map_sub]
    abel
  have h (P Q : Rot E) :
      ‖P (Q x-x)-(Q x-x)‖ ≤ gap P 1 * (gap Q 1 * ‖x‖) :=
    (apply_gap P 1 (Q x-x)).trans
      (mul_le_mul_of_nonneg_left (apply_gap Q 1 x) (gap_nonneg P 1))
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (h X Y) (h Y X)).trans_eq (by ring))

end
end RotationWord

end
