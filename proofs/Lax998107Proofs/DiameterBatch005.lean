import Lax998107Proofs.DiameterBatch004
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Lax998107Proofs

-- SingleLetter.lean
section

/-!
# The one-point estimate (10)

For a single fixed input x, right multiplication by a transposition away
from x identifies all the off-diagonal fibers. The diagonal fiber is
counted by choosing the image of x uniformly.
-/

open Finset BoundaryDecay Conjugation
namespace SingleLetter
noncomputable section

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

def mean (w : Equiv.Perm V) (f : V → ℝ) (x : V) : ℝ :=
  (∑ h : Equiv.Perm V, f (h.symm (w (h x)))) / (Fintype.card (Equiv.Perm V) : ℝ)

def scalar (w : Equiv.Perm V) : ℝ :=
  ((fixed w).card - 1 : ℝ) / ((Fintype.card V : ℝ) - 1)

omit [Fintype V] in
lemma eval_balanced (x : V) : Balanced (fun h : Equiv.Perm V => h x) := by
  intro y z
  let p := Equiv.swap y z
  let e : Equiv.Perm (Equiv.Perm V) :=
    { toFun h := h.trans p
      invFun h := h.trans p.symm
      left_inv := by intro h; ext; simp
      right_inv := by intro h; ext; simp }
  refine ⟨e, fun h => ?_⟩
  change h x = y ↔ p (h x) = z
  rw [← p.injective.eq_iff (a := h x) (b := y), show p y = z by simp [p]]

theorem mean_eq (hn : 2 ≤ Fintype.card V) (w : Equiv.Perm V)
    (f : V → ℝ) (hf : (∑ x, f x) = 0) (x : V) :
    mean w f x = scalar w * f x := by
  let u (h : Equiv.Perm V) := h.symm (w (h x))
  let μ (t : V) := ∑ h, if u h = t then (1 : ℝ) else 0
  let N := (Fintype.card V : ℝ)
  let H := (Fintype.card (Equiv.Perm V) : ℝ)
  let b := ((fixed w).card : ℝ)
  have hn' : (2 : ℝ) ≤ N := by unfold N; exact_mod_cast hn
  have hn0 : 0 < N := by linarith
  have hd : μ x = H * (b / N) := by
    have h := sum_balanced (eval_balanced x) (fun t => if w t = t then (1 : ℝ) else 0)
    have hb : (∑ t, if w t = t then (1 : ℝ) else 0) = b := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hb] at h
    simpa only [μ, u, Equiv.symm_apply_eq] using h
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨y,hy⟩ := exists_ne x
  let K := μ y
  have hoff (t : V) (ht : t ≠ x) : μ t = K := by
    let p := Equiv.swap y t
    have hx : p x = x := Equiv.swap_apply_of_ne_of_ne hy.symm ht.symm
    let e : Equiv.Perm (Equiv.Perm V) :=
      { toFun h := p.symm.trans h
        invFun h := p.trans h
        left_inv := by intro h; ext; simp
        right_inv := by intro h; ext; simp }
    have hu (h : Equiv.Perm V) : u (e h) = p (u h) := by
      change p (h.symm (w (h (p.symm x)))) = p (u h)
      rw [show p.symm x = x from p.symm_apply_eq.mpr hx.symm]
    unfold K μ
    rw [← Equiv.sum_comp e (fun h => if u h = t then (1 : ℝ) else 0)]
    apply sum_congr rfl
    intro h _
    have he : p (u h) = t ↔ u h = y := by
      have hh := p.injective.eq_iff (a := u h) (b := y)
      rw [show p y = t by simp [p]] at hh
      exact hh
    simp only [hu,he]
  have hsum (g : V → ℝ) :
      (∑ h, g (u h)) = (μ x - K) * g x + K * ∑ t, g t := by
    calc
      _ = ∑ h, ∑ t, (if u h = t then (1 : ℝ) else 0) * g t := by simp
      _ = ∑ t, μ t * g t := by rw [sum_comm]; simp only [μ, sum_mul]
      _ = ∑ t, ((if x = t then μ x - K else 0) + K) * g t := by
        apply sum_congr rfl
        intro t _
        by_cases ht : t = x
        · simp [ht]
        · simp [Ne.symm ht, hoff t ht]
      _ = _ := by simp [add_mul, sum_add_distrib, ite_mul, mul_sum]
  have count : H = μ x - K + K * N := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using hsum (fun _ => 1)
  have hh : H ≠ 0 := by unfold H; positivity
  have hc : (μ x - K) / H = (b - 1) / (N - 1) := by
    have hfix : μ x * N = H * b := by
      rw [hd, mul_assoc, div_mul_cancel₀ _ hn0.ne']
    apply (div_eq_div_iff hh (by linarith : N - 1 ≠ 0)).mpr
    linarith
  change (∑ h, f (u h)) / H = (b - 1) / (N - 1) * f x
  rw [hsum, hf, mul_zero, add_zero, mul_div_right_comm, hc]

theorem scalar_le (hn : 2 ≤ Fintype.card V) (w : Equiv.Perm V)
    (F : ℕ) (hF : (fixed w).card ≤ F) :
    |scalar w| ≤ (F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hF' : ((fixed w).card : ℝ) ≤ F := by exact_mod_cast hF
  have hN : 0 ≤ (Fintype.card V : ℝ) - 1 := by linarith
  rw [scalar,abs_div,abs_of_nonneg hN]
  apply div_le_div_of_nonneg_right _ hN
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fixed w).card]

/-- The identity has mass d. All other terms are uniform conjugates. -/
def mixture (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (f : V → ℝ) (x : V) :=
  d * f x + ∑ j, b j * mean (w j) f x

theorem mixture_eq (hn : 2 ≤ Fintype.card V)
    (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (f : V → ℝ) (hf : (∑ x, f x) = 0) (x : V) :
    mixture d b w f x = (d + ∑ j, b j * scalar (w j)) * f x := by
  simp only [mixture,mean_eq hn _ f hf,add_mul,sum_mul,mul_assoc]

/-- Equation (10) on the complement, with N the complement size, F the
fixed point bound there and a the upper bound for the identity weight. -/
theorem mixture_scalar_le (hn : 2 ≤ Fintype.card V)
    (d a : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (F : ℕ)
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : ∀ j, 0 ≤ b j) (ht : ∑ j, b j ≤ 1)
    (hF : ∀ j, b j ≠ 0 → (fixed (w j)).card ≤ F) :
    |d + ∑ j, b j * scalar (w j)| ≤ (F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1) + a := by
  let C := (F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1)
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hc : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hsum : |∑ j, b j * scalar (w j)| ≤ C := calc
    _ ≤ ∑ j, |b j * scalar (w j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, b j * C := by
      apply sum_le_sum
      intro j _
      by_cases hj : b j = 0
      · simp [hj]
      rw [abs_mul, abs_of_nonneg (hb j)]
      exact mul_le_mul_of_nonneg_left (scalar_le hn _ F (hF j hj)) (hb j)
    _ ≤ C := by rw [← sum_mul]; exact mul_le_of_le_one_left hc ht
  rw [add_comm d]
  exact (abs_add_le _ _).trans (add_le_add hsum ((abs_of_nonneg hd).le.trans ha))

theorem mixture_sq_le (hn : 2 ≤ Fintype.card V)
    (d a : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (F : ℕ)
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : ∀ j, 0 ≤ b j) (ht : ∑ j, b j ≤ 1)
    (hF : ∀ j, b j ≠ 0 → (fixed (w j)).card ≤ F)
    (f : V → ℝ) (hf : (∑ x, f x) = 0) :
    (∑ x, mixture d b w f x ^ 2) ≤
      ((F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1) + a)^2 * ∑ x, f x ^ 2 := by
  have h := mixture_scalar_le hn d a b w F hd ha hb ht hF
  simp only [mixture_eq hn d b w f hf,mul_pow,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

open LowDegree InvariantMixture

/-- For the one-letter kernel used by the entrywise expansion, invariance
lets us replace each permutation by its conjugacy average in every row. -/
theorem kernel_apply (hn : 2 ≤ Fintype.card V)
    (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (hi : ∀ h : Equiv.Perm V, ∀ z t : Tuple V 1,
      kernel d b w (onTuple 1 h z) (onTuple 1 h t) = kernel d b w z t)
    (v : (Fin 1 → V) → ℝ) (hv : (∑ x : V, v (fun _ => x)) = 0) (z : Tuple V 1) :
    (∑ t : Tuple V 1, kernel d b w z t * v t) =
      (d + ∑ j, b j * scalar (w j)) * v z := by
  let f (x : V) := v (fun _ => x)
  have hv' (t : Tuple V 1) : v t = f (t 0) := by
    apply congrArg v
    funext i
    exact congrArg t (Subsingleton.elim _ _)
  let T := (∑ t : Tuple V 1, kernel d b w z t * v t)
  have hr (h : Equiv.Perm V) : T - d * v z =
      ∑ j, b j * f (h.symm (w j (h (z 0)))) := by
    have he (j : Ω) (t : Tuple V 1) :
        onTuple 1 (w j) (onTuple 1 h z) = onTuple 1 h t ↔
          (onTuple 1 h).symm (onTuple 1 (w j) (onTuple 1 h z)) = t :=
      ((onTuple 1 h).symm_apply_eq).symm
    apply sub_eq_iff_eq_add'.mpr
    unfold T
    simp only [← hi h z]
    simp only [kernel, Equiv.apply_eq_iff_eq, he, add_mul, sum_add_distrib,
      sum_mul, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, hv']
    rfl
  have hs := sum_congr (s₁ := univ) rfl (fun h _ => hr h)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hs
  have hpos : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := by positivity
  rw [hv' z, ← mixture_eq hn d b w f hv]
  unfold mixture
  rw [← hv' z]
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ hpos
  rw [show (∑ t : Tuple V 1, kernel d b w z t * v t) = T from rfl, hs, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, mean, ← mul_div_assoc, mul_div_cancel₀ _ hpos]

/-- The quadratic bound in exactly the coordinates of InvariantEntries.form_eq. -/
theorem kernel_form_bound (hn : 2 ≤ Fintype.card V)
    (d a : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (F : ℕ)
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : ∀ j, 0 ≤ b j) (ht : ∑ j, b j ≤ 1)
    (hF : ∀ j, b j ≠ 0 → (fixed (w j)).card ≤ F)
    (hi : ∀ h : Equiv.Perm V, ∀ z t : Tuple V 1,
      kernel d b w (onTuple 1 h z) (onTuple 1 h t) = kernel d b w z t)
    (v : (Fin 1 → V) → ℝ) (hv : (∑ x : V, v (fun _ => x)) = 0) :
    |∑ z : Tuple V 1, ∑ t : Tuple V 1, kernel d b w z t * (v z * v t)| ≤
      ((F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1) + a) * ∑ z : Tuple V 1, v z ^ 2 := by
  have he (z : Tuple V 1) :
      (∑ t : Tuple V 1, kernel d b w z t * (v z * v t)) =
        (d + ∑ j, b j * scalar (w j)) * v z ^ 2 := by
    simp_rw [mul_left_comm (kernel d b w z _) (v z), ← mul_sum, kernel_apply hn d b w hi v hv]
    ring
  simp only [he, ← mul_sum, abs_mul]
  have hpos : 0 ≤ ∑ z : Tuple V 1, v z ^ 2 := by positivity
  rw [abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (mixture_scalar_le hn d a b w F hd ha hb ht hF) hpos

end
end SingleLetter

end

-- OnePoint.lean
section

/-! ## The one-point bound (10) for the invariant field of a word ball -/
open Finset LowDegree MatrixTransfer Complement BoundaryDecay InvariantMixture
namespace OnePoint
noncomputable section

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

def point (v : V) : Tuple V 1 :=
  ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩

omit [Fintype V] [DecidableEq V] in
theorem point_eq (x y : V) : point x = point y ↔ x = y :=
  ⟨fun h => congrArg (fun z : Tuple V 1 => z 0) h,congrArg point⟩

omit [Fintype V] [DecidableEq V] in
theorem point_perm (p : Equiv.Perm V) (x : V) : onTuple 1 p (point x) = point (p x) :=
  Function.Embedding.ext fun _ => rfl

/-- At a single coordinate, apply the invariant matrix after an arbitrary
relabeling of both indices. -/
theorem row (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (f : V → ℝ) (x : V) (h : Equiv.Perm V) :
    (∑ y : V, kernel d b w (point (h x)) (point (h y)) * f y) =
      d * f x + ∑ j, b j * f (h.symm (w j (h x))) := by
  have he (j : Ω) (y : V) : w j (h x) = h y ↔ h.symm (w j (h x)) = y :=
    h.symm_apply_eq.symm
  simp only [kernel,point_perm,point_eq,Equiv.apply_eq_iff_eq,he,add_mul,
    sum_add_distrib,sum_mul,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  rw [sum_comm]
  simp

theorem row_average (K : V → V → ℝ) (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (hk : ∀ x y, K x y = kernel d b w (point x) (point y))
    (hi : ∀ (h : Equiv.Perm V) x y, K (h x) (h y) = K x y) (f : V → ℝ) (x : V) :
    (∑ y, K x y * f y) = SingleLetter.mixture d b w f x := by
  have hT (h : Equiv.Perm V) : (∑ y, K x y * f y) - d * f x =
      ∑ j, b j * f (h.symm (w j (h x))) := by
    have hr := row d b w f x h
    simp only [← hk,hi] at hr
    exact sub_eq_iff_eq_add'.mpr hr
  have hsum := sum_congr (s₁ := univ) rfl (fun h _ => hT h)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hsum
  have hpos : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold SingleLetter.mixture
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ hpos
  rw [hsum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,SingleLetter.mean,← mul_div_assoc,mul_div_cancel₀ _ hpos]

open WordBall
variable {S : Finset (Equiv.Perm V)} {W m i : ℕ}

/-- The entries of Z_i(P) for one suffix letter, restricted to labels
outside the ordered prefix. -/
def Z (S : Finset (Equiv.Perm V)) (W m : ℕ) (x : Tuple V i)
    (z t : ↥(outside x)) : ℝ :=
  PairKernel.field 1 i (element S W) (images S W m)
    (index x,InvariantEntries.lift x (point z),InvariantEntries.lift x (point t))

theorem action (S : Finset (Equiv.Perm V)) (W m : ℕ) (x : Tuple V i)
    (f : ↥(outside x) → ℝ) (z : ↥(outside x)) :
    (∑ t, Z S W m x z t * f t) = SingleLetter.mixture
      (PairWeights.diag (images S W m) x) (PairWeights.mass (images S W m) x)
      (PairKernel.quotient (element S W) x) f z := by
  apply row_average _ _ _ _ (fun a b => entries S W m x (point a) (point b))
  intro h a b
  rw [← point_perm, ← point_perm]
  exact InvariantEntries.invariant (ClassField.field 1 (element S W)
    (BallMixing.weights (images S W m) (uniformWeight _))) x h (point a) (point b)

/-- Equation (10) in squared counting norm. F-i is natural subtraction,
so the estimate is meaningful even when there are no distinct pairs. -/
theorem equation_ten (hs : ∀ g ∈ S, g⁻¹ ∈ S) {F : ℕ}
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (x : Tuple V i) (f : ↥(outside x) → ℝ) (hf : (∑ z, f z) = 0) :
    (∑ z, (∑ t, Z S W m x z t * f t) ^ 2) ≤
      ((((F-i : ℕ) : ℝ) + 1) / (((Fintype.card V - i : ℕ) : ℝ) - 1)
         + (Fintype.card V : ℝ) ^ ((m : ℝ) - exponent S W))^2 * ∑ z, f z ^ 2 := by
  have hcard : 2 ≤ Fintype.card ↥(outside x) := by rw [Complement.card]; exact hn
  have hb := SingleLetter.mixture_sq_le hcard
    (PairWeights.diag (images S W m) x) _ (PairWeights.mass (images S W m) x)
    (PairKernel.quotient (element S W) x) (F-i)
    (PairWeights.diag_nonneg _ _) (identity_bound S W hi hm (by omega) x)
    (PairWeights.nonneg _ _) (PairWeights.total hi hm _ x) (fixed_le hs hF x) f hf
  rw [Complement.card] at hb
  simp only [action]
  exact hb

end
end OnePoint


end

-- MeanTrace.lean
section

/-! ## Mean squared Frobenius norm in Section 6.1 -/
open Finset LowDegree MatrixTransfer SupersetMap
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W m s : ℕ}

def M (S : Finset (Equiv.Perm V)) (W m s : ℕ) :=
  ClassField.field s (element S W) (BallMixing.weights (images S W m) (uniformWeight _))

private theorem nonneg (S : Finset (Equiv.Perm V)) (W m : ℕ)
    (Q : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) :
    0 ≤ BallMixing.weights (images S W m) (uniformWeight _) Q l b := by
  unfold BallMixing.weights uniformWeight
  split <;> positivity

private theorem unit (S : Finset (Equiv.Perm V)) (W m : ℕ) (Q : Layer V m) :
    ∑ l, ∑ b, BallMixing.weights (images S W m) (uniformWeight _) Q l b = 1 := by
  rw [sum_comm]
  simp only [BallMixing.weights, sum_ite_eq, mem_univ, ↓reduceIte, uniformWeight_sum]

theorem mean_trace (S : Finset (Equiv.Perm V)) (W m s : ℕ) (hm : m ≤ Fintype.card V)
    {C : ℝ} (h : ∀ Q : Layer V m, (∑ z, M S W m s (Q,z,z)) ≤ C) :
    meanSq (M S W m s) ≤ C := by
  unfold meanSq
  rw [div_le_iff₀ (LayerNorm.count_pos hm), ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _Q : Layer V m, C := by
      apply sum_le_sum
      intro Q _
      rw [Fintype.sum_prod_type]
      apply le_trans _ (h Q)
      simpa only [M,Real.inner_apply,pow_two] using
        ClassField.frob_trace s (element S W) _ (nonneg S W m) (unit S W m) Q
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,card_layer,mul_comm]

theorem matrix_bound (S : Finset (Equiv.Perm V)) (W m s : ℕ) (hm : m ≤ Fintype.card V) :
    meanSq (M S W m s) ≤ ((Fintype.card V).descFactorial s : ℝ) :=
  mean_trace S W m s hm (ClassField.trace_le s (element S W) _ (nonneg S W m) (unit S W m))

def singletonEquiv (V : Type*) : V ≃ Tuple V 1 where
  toFun := single
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := Function.Embedding.ext fun i =>
    congrArg z (Subsingleton.elim (0 : Fin 1) i)

/-- The sharper bound used in the one-letter application. -/
theorem single_bound {F : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : 1 < Fintype.card V) (hm : m ≤ Fintype.card V)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F) :
    meanSq (M S W m 1) ≤ (F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W) := by
  refine mean_trace S W m 1 hm ?_
  intro Q
  rw [← Equiv.sum_comp (singletonEquiv V) (fun z => M S W m 1 (Q,z,z))]
  exact trace_le Q hs hn hF

end
end WordBall


end

-- SectionEight.lean
section

/-! ## The harmonic block estimate with the constants of Section 8 -/
open Finset LowDegree MatrixTransfer PrefixMixing
namespace WordBall
noncomputable section

def eta : ℝ := 1/10^12
def alpha : ℝ := eta/10^5

private theorem large (n D : ℕ) (hn : 9 ≤ n)
    (hD : (D : ℝ) ≤ (n : ℝ)^((1 : ℝ)/1000)) : 3 * D ≤ n := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have hle : (D : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact hD.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hs : (3 : ℝ) ≤ Real.sqrt n := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hu : 3 * (D : ℝ) ≤ n :=
    (mul_le_mul hs hle (by positivity) (by positivity)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  exact_mod_cast hu

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W i s D : ℕ}

/-- Proposition 9 through (14). The accuracy assumption is total variation
on D-tuples. No matrix or quotient estimate is a hypothesis. -/
theorem equation_fourteen (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    {J : ℕ} (hn : 9 ≤ Fintype.card V)
    (hD : (100/alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha/1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W) (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ)^((1 : ℝ)/1000))
    (hi : i ≤ J)
    (hs : ⌊alpha * D / Real.log (Fintype.card V)⌋₊ ≤ s)
    (hs' : s ≤ 2 * ⌊alpha * D / Real.log (Fintype.card V)⌋₊)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g)
    (hmix : Accuracy.Accurate D σ)
    {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1) :
    let q := ⌈100000 * Real.log (Fintype.card V)⌉₊
    (∑ x, ∑ z, μ x z * |((experiment S W i s σ hσ hone).step^[q] f) x z|) ≤
      tv μ + Real.exp (-50 * (alpha * D)) := by
  have ha : 0 < alpha := by norm_num [alpha,eta]
  have hn' : (9 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (Fintype.card V) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have hd : 100 * Real.log (Fintype.card V) ≤ alpha * D := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha] at hD
    rwa [mul_comm alpha]
  have hlarge := large _ D hn ((Nat.cast_le.mpr hJ.le).trans hJ₃)
  exact block_estimate hsymm h eta alpha ha (by norm_num [alpha,eta]) (by norm_num [eta])
    (by omega) hlog hlarge hd hJ.le hJ₁ hJ₂ hi hs hs' σ hσ hone hinv hmix hf hf1 μ hμ hprob

end
end WordBall


end

-- OnePointMixing.lean
section

/-! ## The sharper one-letter application

For one additional coordinate the trace bound is useful even when
a nonidentity quotient may fix more than half of the complement.
-/
open Finset LowDegree MatrixTransfer BoundaryDecay SupersetMap PrefixMixing
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W i m F D : ℕ}

/-- If |B_W| > n^m then two distinct elements agree on any prescribed
m-set. Consequently the natural subtraction F-i in (10) is exact. -/
theorem le_fixed_cap (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hn : 1 < Fintype.card V) (hm : m ≤ Fintype.card V) (hT : (m : ℝ) < exponent S W) :
    m ≤ F := by
  have hn' : (1 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hp := Real.rpow_lt_rpow_of_exponent_lt hn' hT
  have hB : 0 < (ball S W).card := card_pos.mpr ⟨1,one_mem S W⟩
  rw [Real.rpow_natCast,exponent,Real.rpow_def_of_pos (by positivity),
    mul_div_cancel₀ _ (Real.log_pos hn').ne',Real.exp_log (by positivity)] at hp
  have hc : (Fintype.card V).descFactorial m < (ball S W).card :=
    (Nat.descFactorial_le_pow _ _).trans_lt (by exact_mod_cast hp)
  obtain ⟨Q,hQ⟩ := powersetCard_nonempty.mpr (show m ≤ (univ : Finset V).card by simpa)
  let P : Layer V m := ⟨Q,(mem_powersetCard.mp hQ).2⟩
  have hni : ¬ Function.Injective (images S W m P) := by
    intro hi
    have he := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe,label_card] at he
    exact hc.not_ge he
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨a,b,hab,hne⟩ := hni
  have hsub : P.val ⊆ RestrictedQuotient.agreements a.val b.val :=
    fun v hv => RestrictedQuotient.mem_agreements.mpr ((label_iff P a b).mp hab v hv)
  have he := card_le_card hsub
  rw [P.property,agreements_eq] at he
  exact he.trans (hF _ (quotient_mem hs a.property b.property)
    (fun h => hne (Subtype.ext (inv_mul_eq_one.mp h).symm)))

def singleRate (S : Finset (Equiv.Perm V)) (W m i F : ℕ) :=
  (((F-i : ℕ) : ℝ) + 1) / (((Fintype.card V - i : ℕ) : ℝ) - 1)
    + (Fintype.card V : ℝ)^((m : ℝ) - exponent S W)

/-- Equation (10) in the form consumed by the conditional walk. -/
theorem single_form (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (x : Tuple V i) (v : (Fin 1 → V) → ℝ) (hv : harmonic prefixRow x v) :
    form (block (relabel i (uniformWeight _) (M S W m 1)) (index x)) v ≤
      singleRate S W m i F * PrefixMixing.sq v := by
  have hc : 2 ≤ Fintype.card ↥(Complement.outside x) := by rw [Complement.card]; exact hn
  have hf : (∑ z : ↥(Complement.outside x), Complement.restrict x v (fun _ => z)) = 0 := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ↥(Complement.outside x))
    have hu (z : ↥(Complement.outside x)) :
        Function.update (fun _ : Fin 1 => a) 0 z = (fun _ => z) := by
      funext j
      rw [Subsingleton.elim j 0,Function.update_self]
    simpa only [hu] using Complement.harmonic hv 0 (fun _ => a)
  have hk (u : Equiv.Perm ↥(Complement.outside x)) (z t : Tuple ↥(Complement.outside x) 1) :
      InvariantMixture.kernel (PairWeights.diag (images S W m) x)
        (PairWeights.mass (images S W m) x) (PairKernel.quotient (element S W) x)
        (onTuple 1 u z) (onTuple 1 u t) =
      InvariantMixture.kernel (PairWeights.diag (images S W m) x)
        (PairWeights.mass (images S W m) x) (PairKernel.quotient (element S W) x) z t := by
    rw [← entries,← entries]
    exact InvariantEntries.invariant (M S W m 1) x u z t
  have h := SingleLetter.kernel_form_bound hc _ _ _ _ (F-i)
    (PairWeights.diag_nonneg (images S W m) x) (identity_bound S W hi hm (by omega) x)
    (PairWeights.nonneg _ _) (PairWeights.total hi hm _ x)
    (fixed_le hs hF x) hk (Complement.restrict x v) hf
  rw [Complement.card,Complement.sq_eq hv] at h
  rw [InvariantEntries.form_eq _ x v hv]
  change (∑ z, ∑ t, PairKernel.field 1 i (element S W) (images S W m)
      (index x,InvariantEntries.lift x z,InvariantEntries.lift x t) *
      (Complement.restrict x v z * Complement.restrict x v t)) ≤ _
  simp only [entries]
  exact (le_abs_self _).trans h


/-- The mean estimate with the improved matrix norm and one-point scalar.
Only the fixed point bound F on the doubled ball is used. -/
theorem single_mean_test (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (p δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hrate : singleRate S W m i F + δ ≤ r^2)
    (hnum : (max ξ (LayerNorm.beta m i (D-2)))^2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ^2)
    (q : ℕ) {f : Tuple V i → (Fin 1 → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin 1 → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |((experiment S W i 1 σ hσ hone).step^[q] f) x z|) ≤
      tv μ + (q : ℝ) * p + r^q * Real.sqrt (Fintype.card V : ℝ) := by
  let u := BallMixing.weights (images S W m) (uniformWeight _)
  have hu (P : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u P l b := by
    unfold u BallMixing.weights uniformWeight
    split <;> positivity
  have h1 (P : Layer V m) (b : ↥(ball S W)) :
      ∑ l, u P l b = uniformWeight _ b := by simp [u,BallMixing.weights]
  have hag (P : Layer V m) (l : Tuple V m) (b c : ↥(ball S W))
      (hb : u P l b ≠ 0) (hc : u P l c ≠ 0) :
      ∀ v ∈ P.val, element S W b v = element S W c v := by
    have he (d : ↥(ball S W)) (hd' : u P l d ≠ 0) : images S W m P d = l := by
      by_contra hh
      simp [u,BallMixing.weights,hh] at hd'
    exact agree S W m P b c ((he b hb).trans (he c hc).symm)
  let J := ClassWalk.cells i m 1 hi hm (element S W) σ (uniformWeight _) hσ hone
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum u hu h1 hag
  have hp : 0 < Fintype.card (Tuple V i) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, (Fintype.card (Tuple V i) : ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have he := (mul_le_mul_of_nonneg_left (single_bound hs (by omega) hm hF)
      (sq_nonneg _)).trans hnum
  have hf2 (x : Tuple V i) : PrefixMixing.sq (f x) ≤ Real.sqrt (Fintype.card V : ℝ)^2 := by
    rw [Real.sq_sqrt (by positivity)]
    simpa only [pow_one] using ConditionalMixing.bounded_sq (hf1 x)
  exact field_mixing hi hm (by omega : 2*1 ≤ D) hD σ hσ hone hinv hξ hmix
    (M S W m 1) _ J (ClassWalk.move (element S W)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq (element S W) σ u J rfl) _ p δ _ r _
    (by positivity) hc1 hδ hr (Real.sqrt_nonneg _) hrate he (single_form hs hF hi hm hn)
    q hf hf1 hf2 μ hμ hprob

end
end WordBall


end

-- WordBallChecks.lean
section

/-!
# Word-ball contraction checks

The main theorems are WordBall.quotientData (construction),
OnePoint.equation_ten (one suffix letter), and WordBall.equation_fourteen
(a harmonic block). The last theorem below records the case of an
exactly uniform prefix, with arbitrary dependence of the suffix.
-/
open Finset LowDegree MatrixTransfer PrefixMixing
namespace WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W i s D : ℕ}

theorem uniform_prefix (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    {J : ℕ} (hn : 9 ≤ Fintype.card V)
    (hD : (100/alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha/1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W) (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ)^((1 : ℝ)/1000))
    (hi : i ≤ J)
    (hs : ⌊alpha * D / Real.log (Fintype.card V)⌋₊ ≤ s)
    (hs' : s ≤ 2 * ⌊alpha * D / Real.log (Fintype.card V)⌋₊)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g)
    (hmix : Accuracy.Accurate D σ)
    {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1)
    (hprefix : ∀ x, ∑ z, μ x z = (Fintype.card (Tuple V i) : ℝ)⁻¹) :
    let q := ⌈100000 * Real.log (Fintype.card V)⌉₊
    (∑ x, ∑ z, μ x z * |((experiment S W i s σ hσ hone).step^[q] f) x z|) ≤
      Real.exp (-50 * (alpha * D)) := by
  have hb := equation_fourteen hsymm h hn hD hJ hJ₁ hJ₂ hJ₃ hi hs hs'
    σ hσ hone hinv hmix hf hf1 μ hμ hprob
  have hz : tv μ = 0 := by simp [tv,hprefix]
  simpa only [hz,zero_add] using hb

end WordBall


end

-- Law.lean
section

/-!
# Laws on permutations

The expectation convention follows the order of the steps. In p.thenP q
the first permutation is drawn from p, so that the product acting on the
tuple is h * g with g drawn from p and h drawn from q.
-/

namespace Law
open Finset LowDegree
noncomputable section

abbrev G (V : Type*) := Equiv.Perm V

structure Prob (V : Type*) [Fintype V] [DecidableEq V] where
  w : Equiv.Perm V → ℝ
  nonneg : ∀ g, 0 ≤ w g
  total : ∑ g, w g = 1

namespace Prob
variable {V : Type*} [Fintype V] [DecidableEq V]
    {p q : Prob V} {S : Finset (Equiv.Perm V)} {R T i k : ℕ} {e : ℝ}

def E (p : Prob V) (f : Equiv.Perm V → ℝ) : ℝ := ∑ g, p.w g * f g

def unif (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w := uniformWeight _
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := uniformWeight_sum

def Supported (p : Prob V) (S : Finset (Equiv.Perm V)) (R : ℕ) : Prop :=
  ∀ g, p.w g ≠ 0 → g ∈ WordBall.ball S R

def Err (p : Prob V) (k : ℕ) (e : ℝ) : Prop :=
  ∀ x : Tuple V k, ∀ f : Tuple V k → ℝ, (∀ y, |f y| ≤ 1) →
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e

@[ext] theorem ext (h : ∀ g, p.w g = q.w g) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem E_const (p : Prob V) (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem E_sub (p : Prob V) (f g : Equiv.Perm V → ℝ) :
    p.E (fun h => f h - g h) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_mul (p : Prob V) (c : ℝ) (f : Equiv.Perm V → ℝ) :
    p.E (fun h => c * f h) = c * p.E f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun h _ => mul_left_comm _ _ _

theorem abs_E_le (p : Prob V) (f : Equiv.Perm V → ℝ) {a : ℝ}
    (hf : ∀ g, |f g| ≤ a) : |p.E f| ≤ a := by
  unfold E
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (p.E_const a).le
  refine sum_le_sum fun g _ => ?_
  rw [abs_mul, abs_of_nonneg (p.nonneg g)]
  exact mul_le_mul_of_nonneg_left (hf g) (p.nonneg g)

def thenP (p q : Prob V) : Prob V where
  w k := ∑ h, q.w h * p.w (h⁻¹ * k)
  nonneg _ := sum_nonneg fun h _ => mul_nonneg (q.nonneg h) (p.nonneg _)
  total := by
    rw [sum_comm]
    have hsum (h : Equiv.Perm V) : ∑ k, p.w (h⁻¹ * k) = 1 :=
      (Equiv.sum_comp (Equiv.mulLeft h⁻¹) p.w).trans p.total
    simp only [← mul_sum, hsum, mul_one, q.total]

theorem E_thenP (p q : Prob V) (f : Equiv.Perm V → ℝ) :
    (p.thenP q).E f = p.E (fun g => q.E (fun h => f (h*g))) := by
  simp only [E, thenP, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun g h =>
    p.w g * (q.w h * f (h * g)))]
  refine sum_congr rfl fun h _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  change p.w g * (q.w h * f (h*g)) = q.w h * p.w (h⁻¹ * (h*g)) * f (h*g)
  rw [inv_mul_cancel_left]
  ac_rfl

theorem unif_thenP (p : Prob V) : (unif V).thenP p = unif V := by
  apply ext
  intro g
  simp only [thenP, unif, uniformWeight, ← sum_mul, p.total, one_mul]

theorem Supported.thenP (hp : p.Supported S R) (hq : q.Supported S T) :
    (p.thenP q).Supported S (R+T) := by
  intro k hk
  by_contra h
  apply hk
  refine sum_eq_zero fun b _ => ?_
  by_cases hb : q.w b = 0
  · rw [hb, zero_mul]
  by_cases ha : p.w (b⁻¹ * k) = 0
  · rw [ha, mul_zero]
  have hm := WordBall.mul_mem (hq b hb) (hp _ ha)
  rw [mul_inv_cancel_left, Nat.add_comm] at hm
  exact (h hm).elim

theorem Err.thenP (hp : p.Err k e) (q : Prob V) : (p.thenP q).Err k e := by
  intro x f hf
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hp x (fun y => q.E (fun h => f (onTuple k h y)))
    (fun _ => q.abs_E_le _ (fun _ => hf _))

theorem Err.mono (hp : p.Err k e) (hk : i ≤ k) (hn : k ≤ Fintype.card V) :
    p.Err i e := by
  intro x f hf
  let inc : Fin i ↪ Fin k :=
    ⟨fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩, fun _ _ h => Fin.ext (congrArg (fun t : Fin k => t.val) h)⟩
  obtain ⟨y⟩ : Nonempty (Tuple V k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  obtain ⟨b,hb⟩ := ExtendTuples.extend (inc.trans y) x
  let z := onTuple k b y
  have he (g : Equiv.Perm V) : inc.trans (onTuple k g z) = onTuple i g x :=
    Function.Embedding.ext fun a => congrArg g (hb a)
  have h := hp z (fun t => f (inc.trans t)) (fun _ => hf _)
  simpa only [he] using h

end Prob
end
end Law


end

-- LawMix.lean
section

/-!
# Tuple discrepancy and amplification

The supremum over tests bounded by one equals the sum of the absolute
coordinate errors. We work directly with the tests to multiply errors
of independent steps, then use the inverse law for symmetry.
-/

namespace Law.Prob
open Finset LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {p q : Prob V} {S : Finset (Equiv.Perm V)} {R k : ℕ} {e d : ℝ}

/-- The distribution of the image of a tuple. -/
def imageMass (p : Prob V) (x y : Tuple V k) : ℝ :=
  ∑ g, if onTuple k g x = y then p.w g else 0

theorem E_image (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) = ∑ y, p.imageMass x y * f y := by
  simp only [imageMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, E]

theorem E_unif (x : Tuple V k) (f : Tuple V k → ℝ) :
    (unif V).E (fun g => f (onTuple k g x)) =
      ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y := by
  have hu := Conjugation.sum_balanced (Conjugation.image_balanced x) f
  have hG : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [E, unif, uniformWeight, ← mul_sum]
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
    (∑ g, f (Conjugation.imageTuple x g)) = _
  rw [hu, inv_mul_cancel_left₀ hG, div_eq_inv_mul]

theorem E_diff (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) =
    ∑ y, (p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹) * f y := by
  rw [E_image, E_unif, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => (sub_mul _ _ _).symm

theorem err_iff (p : Prob V) (k : ℕ) (e : ℝ) :
    p.Err k e ↔ ∀ x : Tuple V k,
      (∑ y : Tuple V k, |(∑ g : Equiv.Perm V, if onTuple k g x = y then p.w g else 0) -
        (Fintype.card (Tuple V k) : ℝ)⁻¹|) ≤ e := by
  constructor
  · intro hp x
    let r (y : Tuple V k) := p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹
    let f (y : Tuple V k) : ℝ := if 0 ≤ r y then 1 else -1
    have hf (y : Tuple V k) : |f y| ≤ 1 := by unfold f; split <;> simp
    have hr (y : Tuple V k) : r y * f y = |r y| := by
      unfold f
      split
      · rename_i hy
        rw [abs_of_nonneg hy, mul_one]
      · rename_i hy
        rw [abs_of_neg (lt_of_not_ge hy), mul_neg_one]
    have h := hp x f hf
    rw [E_diff] at h
    change |∑ y, r y * f y| ≤ e at h
    simp only [hr] at h
    exact (le_abs_self _).trans h
  · intro hp x f hf
    rw [E_diff]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp x))
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf y)

/-- Rescale a bounded test. The case of a zero bound needs no division. -/
theorem Err.scaled (hp : p.Err k e) (hd : 0 ≤ d) (x : Tuple V k)
    (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ d) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e*d := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    have hz (y) : f y = 0 := abs_eq_zero.mp (le_antisymm (hf y) (abs_nonneg _))
    simp only [hz, E_const, sub_self, abs_zero, mul_zero, le_rfl]
  · have hf' (y) : |f y / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact hf y
    have h := hp x (fun y => f y / d) hf'
    simp only [E, ← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos hd] at h
    exact (div_le_iff₀ hd).mp h

/-- The uniform expectation on tuples is independent of the starting
point. Subtracting it from the second test leaves a function bounded by d. -/
theorem Err.mul (hp : p.Err k e) (hq : q.Err k d) (hd : 0 ≤ d) :
    (p.thenP q).Err k (e*d) := by
  intro x f hf
  let c := ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y
  let F (y : Tuple V k) := q.E (fun h => f (onTuple k h y))
  have hF (y) : |F y - c| ≤ d := by
    have h := hq y f hf
    rw [E_unif] at h
    exact h
  have h := hp.scaled hd x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right] at h
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact h

def reverse (p : Prob V) : Prob V where
  w g := p.w g⁻¹
  nonneg _ := p.nonneg _
  total := (Equiv.sum_comp (Equiv.inv _) p.w).trans p.total

theorem Supported.reverse (hp : p.Supported S R) (hs : ∀ g ∈ S, g⁻¹ ∈ S) :
    p.reverse.Supported S R := by
  intro g hg
  simpa only [inv_inv] using WordBall.inv_mem hs (hp g⁻¹ hg)

theorem thenP_reverse (p : Prob V) (g : Equiv.Perm V) :
    (p.thenP p.reverse).w g⁻¹ = (p.thenP p.reverse).w g := by
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change p.w h⁻¹ * p.w (h⁻¹ * g⁻¹) =
    p.w (g * h)⁻¹ * p.w ((g * h)⁻¹ * g)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_comm]

theorem copies (hp : p.Err k e) (he : 0 ≤ e) (hb : p.Supported S R) (l : ℕ) :
    ∃ q : Prob V, q.Err k (e^(l+1)) ∧ q.Supported S ((l+1)*R) := by
  induction l with
  | zero =>
    rw [zero_add, pow_one, one_mul]
    exact ⟨p,hp,hb⟩
  | succ l ih =>
    obtain ⟨q,hq,hbq⟩ := ih
    rw [pow_succ, Nat.succ_mul]
    exact ⟨q.thenP p,hq.mul hp he,hbq.thenP hb⟩

/-- Take l independent steps and then the inverse of a second,
independent copy of the product. The latter makes the law symmetric
and preserves the first product's error bound. -/
theorem amplify (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Err k e) (he : 0 ≤ e)
    (hb : p.Supported S R) (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Err k (e^l) ∧ q.Supported S (2*l*R) ∧ ∀ g, q.w g⁻¹ = q.w g := by
  have h := copies hp he hb (l-1)
  rw [Nat.sub_add_cancel hl] at h
  obtain ⟨q,hq,hbq⟩ := h
  rw [two_mul, add_mul]
  exact ⟨q.thenP q.reverse, hq.thenP _, hbq.thenP (hbq.reverse hs), thenP_reverse q⟩

end
end Law.Prob


end

-- Iteration.lean
section

/-!
# Numerical iteration in Proposition 9

The recurrence uses the sum over subsets in (15) and includes
the factor two in the initial error. We count
the final, possibly shorter, step with the same cost as a full step.
-/

namespace Iteration
open WordBall
noncomputable section

def err (t : ℕ) (A : ℝ) (D : ℕ) : ℕ → ℝ
  | 0 => 2 * Real.exp (-10 * D)
  | b+1 => 4 * (3 : ℝ)^(2*t) * (err t A D b + Real.exp (-50 * A))

lemma factor_le (t : ℕ) :
    4 * (3 : ℝ)^(2*t) ≤ Real.exp 1 ^ (4*t+2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ 4 * ((2:ℝ)^2)^(2*t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = (2:ℝ)^(4*t+2) := by
      rw [← pow_mul,show 4*t+2 = 2+2*(2*t) by omega,pow_add]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) htwo _

lemma factor_exp (t : ℕ) (ht : 1 ≤ t) :
    4 * (3 : ℝ)^(2*t) ≤ Real.exp (10*t) := by
  refine (factor_le t).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith [show (1:ℝ) ≤ t by exact_mod_cast ht]

theorem err_nonneg (t : ℕ) (A : ℝ) (D b : ℕ) : 0 ≤ err t A D b := by
  induction b with
  | zero => rw [err]; positivity
  | succ b ih => rw [err]; positivity

/-- One step increases the logarithm of the error bound by at most 7t.
This includes adding the error of the harmonic terms at that step. -/
theorem err_bound (t : ℕ) (A : ℝ) (D b : ℕ) (ht : 1 ≤ t) (hD : 5 * A ≤ D) :
    err t A D b ≤ Real.exp (1 + 7 * ((b : ℝ) * t) - 50 * A) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  induction b with
  | zero =>
    rw [err]
    calc
      _ ≤ Real.exp 1 * Real.exp (-10 * D) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_zero]; linarith
  | succ b ih =>
    let X := 1 + 7 * ((b : ℝ) * t) - 50 * A
    have hx : Real.exp (-50 * A) ≤ Real.exp X := by
      rw [Real.exp_le_exp]
      unfold X
      linarith [show 0 ≤ (b : ℝ) * t by positivity]
    have hsum : err t A D b + Real.exp (-50 * A) ≤ Real.exp 1 * Real.exp X := by
      refine (add_le_add ih hx).trans ?_
      change Real.exp X + Real.exp X ≤ _
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    rw [err]
    calc
      _ ≤ Real.exp 1 ^ (4*t+2) * (Real.exp 1 * Real.exp X) :=
        mul_le_mul (factor_le t) hsum
          (add_nonneg (err_nonneg _ _ _ _) (Real.exp_pos _).le) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        unfold X
        push_cast
        linarith

/-- The error before taking independent products is at most exp (−20A). -/
theorem err_small (t : ℕ) (A : ℝ) (D b : ℕ) (ht : 1 ≤ t) (hA : 1 ≤ A)
    (hD : 5 * A ≤ D) (hb : (b : ℝ) * t ≤ 2 * A) :
    err t A D b ≤ Real.exp (-20 * A) := by
  exact (err_bound t A D b ht hD).trans (Real.exp_le_exp.mpr (by linarith))

theorem amplify (t : ℕ) (A : ℝ) (D b l J : ℕ) (ht : 1 ≤ t) (hA : 1 ≤ A)
    (hD : 5 * A ≤ D) (hb : (b : ℝ) * t ≤ 2 * A) (hl : (J : ℝ) ≤ 2 * (l * A)) :
    (err t A D b)^l ≤ Real.exp (-10 * J) := by
  refine (pow_le_pow_left₀ (err_nonneg _ _ _ _) (err_small t A D b ht hA hD hb) l).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

/-- The least number of blocks needed to reach J. -/
def count (D J t : ℕ) := ⌈((J : ℝ) - D) / t⌉₊

theorem count_le_iff (D J t b : ℕ) (ht : 1 ≤ t) :
    count D J t ≤ b ↔ J ≤ D + b * t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [count, Nat.ceil_le, div_le_iff₀ ht', sub_le_iff_le_add, add_comm (_ * _)]
  norm_cast

theorem count_pos (D J t : ℕ) (hJ : D < J) (ht : 1 ≤ t) : 1 ≤ count D J t := by
  have hh := count_le_iff D J t 0 ht
  simp only [zero_mul, add_zero] at hh
  omega

/-- The last block adds less than t unused places. -/
theorem count_mul_lt (D J t : ℕ) (hJ : D < J) (ht : 1 ≤ t) :
    (count D J t : ℝ) * t < (J : ℝ) - D + t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hj : (D : ℝ) < J := by exact_mod_cast hJ
  have h := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hj.le) ht'.le)
  have he := mul_lt_mul_of_pos_right h ht'
  rw [add_mul, div_mul_cancel₀ _ ht'.ne', one_mul] at he
  exact he

theorem count_bounds (D J t : ℕ) (A L : ℝ) (hJ : D < J)
    (hd : (J : ℝ) ≤ D + A / 1000) (ht : 1 ≤ t) (htu : (t : ℝ) ≤ A)
    (htl : A ≤ 2 * t * L) :
    (count D J t : ℝ) * t ≤ 2 * A ∧ (count D J t : ℝ) ≤ 4 * L := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hb : (count D J t : ℝ) * t ≤ 2 * A := by
    linarith [count_mul_lt D J t hJ ht]
  refine ⟨hb, (mul_le_mul_iff_left₀ ht').mp ?_⟩
  linarith

/-- Bounds on the floor t used both in the recurrence and in the count. -/
theorem block_size (A L : ℝ) (hL : 1 ≤ L) (hA : 100 * L ≤ A) :
    1 ≤ ⌊A / L⌋₊ ∧ (⌊A / L⌋₊ : ℝ) ≤ A ∧ A ≤ 2 * (⌊A / L⌋₊ : ℝ) * L := by
  let t := ⌊A / L⌋₊
  have hpos : 0 < L := by linarith
  have ht₁ : (t : ℝ) * L ≤ A :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (by linarith) hpos.le))
  have ht₂ : A < ((t : ℝ) + 1) * L :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  have ht : 1 ≤ t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero] at ht₂
    linarith
  exact ⟨ht, (le_mul_of_one_le_right (by positivity) hL).trans ht₁, by
    change A ≤ 2 * (t : ℝ) * L
    linarith⟩

private theorem log_bounds (n D : ℕ) (hn : 9 ≤ n)
    (hD : 100 / alpha * Real.log n ≤ D) :
    1 ≤ Real.log n ∧ 100 * Real.log n ≤ alpha * D := by
  have ha : 0 < alpha := by norm_num [alpha,eta]
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  refine ⟨hlog, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hD
  rwa [mul_comm alpha]

theorem t_pos (n D : ℕ) (hn : 9 ≤ n) (hD : 100 / alpha * Real.log n ≤ D) :
    1 ≤ ⌊alpha * D / Real.log n⌋₊ := by
  obtain ⟨hl,ha⟩ := log_bounds n D hn hD
  exact (block_size _ _ hl ha).1

/-- The condition on J leaves enough points for every prefix of size at
most J in the decomposition on 2t positions. -/
theorem room (n J t : ℕ) (hn : 9 ≤ n) (ht : 1 ≤ t) (htJ : 8 * t ≤ J)
    (hJ : (J : ℝ) ≤ (n : ℝ)^((1 : ℝ)/1000)) : 16*t^2 + J ≤ n := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (J : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact hJ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hj₂ : J^2 ≤ n := by
    have hh := (Real.le_sqrt (by positivity : 0 ≤ (J : ℝ))
      (by positivity : 0 ≤ (n : ℝ))).mp hx
    exact_mod_cast hh
  have ht₂ : (8*t)^2 ≤ J^2 := Nat.pow_le_pow_left htJ 2
  have hj₁ : 2 * J ≤ J^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right J (by omega)
  rw [mul_pow] at ht₂
  norm_num at ht₂
  omega

theorem radius (b l q : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hb : (b : ℝ) ≤ 4 * L) (hl : (l : ℝ) ≤ 10^18)
    (hq : (q : ℝ) ≤ 100001 * L) :
    (2*l*(1+2*b*q) : ℝ) ≤ 10^30 * L^2 := by
  have hL₂ : 1 ≤ L^2 := by nlinarith
  have hq' : (b : ℝ) * q ≤ (4 * L) * (100001 * L) :=
    mul_le_mul hb hq (by positivity) (by linarith)
  calc
    _ ≤ 2 * (10 : ℝ)^18 * (1 + 2 * (b : ℝ) * (q : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num))
        (by positivity)
    _ ≤ _ := by linarith only [hL₂, hq']

theorem bounds (n D J : ℕ) (hn : 9 ≤ n) (hD : 100 / alpha * Real.log n ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha/1000) * D)
    (hJ₃ : (J : ℝ) ≤ (n : ℝ)^((1 : ℝ)/1000)) :
    let t := ⌊alpha * D / Real.log n⌋₊
    let q := ⌈100000 * Real.log n⌉₊
    ∃ b l : ℕ, D + b*t ≥ J ∧ 2*t ≤ D ∧ 16*t^2 + J ≤ n ∧ 1 ≤ l ∧
      (2*l*(1+2*b*q) : ℝ) ≤ 10^30 * (Real.log n)^2 ∧
      (err t (alpha * D) D b)^l ≤ Real.exp (-10 * J) := by
  intro t q
  obtain ⟨hL,hA⟩ := log_bounds n D hn hD
  obtain ⟨ht,hu,hd⟩ := block_size _ _ hL hA
  let b := count D J t
  let l := ⌈2 / alpha⌉₊
  have h₁ : 1 ≤ alpha * D := by linarith only [hL,hA]
  have h₂ : 8 * (alpha * D) ≤ (D : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by norm_num [alpha,eta])
  have h₃ : (J : ℝ) ≤ D + alpha * D / 1000 := by linarith only [hJ₁]
  have htD : 8 * t ≤ D := by
    have hu' : (t : ℝ) ≤ alpha * D := hu
    have hh : 8 * (t : ℝ) ≤ D := by linarith only [h₂,hu']
    exact_mod_cast hh
  have ha : 0 < alpha := by norm_num [alpha,eta]
  have hl : 2 ≤ (l : ℝ) * alpha := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hl₁ : 1 ≤ l := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.cast_zero,zero_mul] at hl
    norm_num at hl
  have hl₂ : (l : ℝ) ≤ 10^18 := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ 2 / alpha by positivity)).le.trans ?_
    norm_num [alpha,eta]
  have hq : (q : ℝ) ≤ 100001 * Real.log n := by
    have hh : 0 ≤ 100000 * Real.log n := by linarith only [hL]
    refine (Nat.ceil_lt_add_one hh).le.trans ?_
    linarith only [hL]
  obtain ⟨hb₁,hb₂⟩ := count_bounds D J t _ _ hJ h₃ ht hu hd
  refine ⟨b,l,(count_le_iff D J t b ht).mp le_rfl, by omega,
    room n J t hn ht (by omega) hJ₃, hl₁, radius b l q _ hL hb₂ hl₂ hq, ?_⟩
  apply amplify t _ D b l J ht h₁ (by linarith only [h₁,h₂]) hb₁
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg D)]

end
end Iteration


end

-- IterateLaw.lean
section

/-!
# Iteration of the extension step

After r blocks the length of the tuple is min (D + rt) J. Once J has
been reached, the same law works for every larger budget of blocks.
-/

open Law LowDegree Finset

namespace WordBall

theorem ball_mono {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {R T : ℕ} (h : R ≤ T) : ball S R ⊆ ball S T := by
  intro g hg
  obtain ⟨l,hs,hr,he⟩ := mem_ball.mp hg
  exact mem_ball.mpr ⟨l,hs,hr.trans h,he⟩

end WordBall

namespace Iteration

theorem err_le_succ (t : ℕ) (A : ℝ) (D b : ℕ) :
    err t A D b ≤ err t A D (b+1) := by
  rw [err]
  have h : 0 ≤ Real.exp (-50 * A) := (Real.exp_pos _).le
  exact (le_add_of_nonneg_right h).trans
    (le_mul_of_one_le_left (add_nonneg (err_nonneg _ _ _ _) h)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))

theorem grow {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W q J D t : ℕ} (A : ℝ) (hJ : D < J) (p : Prob V)
    (hp : p.Err D (2 * Real.exp (-10 * D))) (hs : p.Supported S W)
    (step : ∀ (k : ℕ) (e : ℝ) (v : Prob V) (R : ℕ),
      D ≤ k → k < J → 0 ≤ e → v.Err k e → v.Supported S R →
      ∃ u : Prob V, u.Err (min (k+t) J) (4 * (3 : ℝ)^(2*t) * (e + Real.exp (-50*A))) ∧
        u.Supported S (R + 2*q*W))
    (b : ℕ) (hb : D + b*t ≥ J) :
    ∃ u : Prob V, u.Err J (err t A D b) ∧ u.Supported S ((1+2*b*q)*W) := by
  have laws (r : ℕ) : ∃ u : Prob V,
      u.Err (min (D + r*t) J) (err t A D r) ∧ u.Supported S ((1+2*r*q)*W) := by
    induction r with
    | zero =>
      refine ⟨p, ?_, ?_⟩
      · simpa only [zero_mul,add_zero,min_eq_left hJ.le,err] using hp
      · simpa using hs
    | succ r ih =>
      obtain ⟨v,hv,hR⟩ := ih
      rw [Nat.succ_mul, ← Nat.add_assoc D,
        show (1+2*(r+1)*q)*W = (1+2*r*q)*W + 2*q*W by ring]
      by_cases hk : D + r*t < J
      · rw [min_eq_left hk.le] at hv
        rw [err]
        exact step _ _ v _ (Nat.le_add_right _ _) hk (err_nonneg _ _ _ _) hv hR
      · rw [min_eq_right (le_of_not_gt hk)] at hv
        rw [min_eq_right (show J ≤ D + r*t + t by omega)]
        refine ⟨v, ?_, ?_⟩
        · exact fun x f hf => (hv x f hf).trans (err_le_succ t A D r)
        · exact fun g hg => WordBall.ball_mono (Nat.le_add_right _ _) (hR g hg)
  simpa only [min_eq_right hb] using laws b

end Iteration


end

-- MaskedInverse.lean
section

/-! ## Inverting the masked average in the decomposition of bounded tests

Use the full Cartesian power as the domain. A collision can only occur
at one of r² pairs of positions. No independence between pairs is needed.
-/
open Finset HarmonicSwap
namespace MaskedInverse
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}

def safe (z y : Fin r → α) := univ.filter (fun i => ∀ j, z i ≠ y j)

def hits (z : Fin r → α) (y : Fin r ↪ α) : ℝ :=
  ∑ i, ∑ j, if y j = z i then (1 : ℝ) else 0

theorem hit_count (z : Fin r → α) :
    ∑ y, hits z y = (r : ℝ)^2 *
      ((Fintype.card (Fin r ↪ α) : ℝ) * (1 / Fintype.card α)) := by
  have he (i j : Fin r) :
      (∑ y : Fin r ↪ α, if y j = z i then (1:ℝ) else 0) =
      (Fintype.card (Fin r ↪ α) : ℝ) * (1 / Fintype.card α) := by
    have hb : Conjugation.Balanced (fun y : Fin r ↪ α => y j) := by
      intro a b
      let p := Equiv.swap a b
      refine ⟨LowDegree.onTuple r p, fun y => ?_⟩
      change y j = a ↔ p (y j) = b
      rw [← p.injective.eq_iff (a := y j) (b := a), show p a = b by simp [p]]
    simpa using Conjugation.sum_balanced hb (fun t => if t = z i then (1:ℝ) else 0)
  unfold hits
  rw [sum_comm]
  have ht (i : Fin r) :
      (∑ y : Fin r ↪ α, ∑ j, if y j = z i then (1:ℝ) else 0) =
        (r : ℝ) * ((Fintype.card (Fin r ↪ α) : ℝ) * (1 / Fintype.card α)) := by
    rw [sum_comm]
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc]

theorem hit_small (hs : 4*r^2 ≤ Fintype.card α) (z : Fin r → α) :
    4 * ∑ y, hits z y ≤ (Fintype.card (Fin r ↪ α) : ℝ) := by
  rw [hit_count]
  by_cases hn : Fintype.card α = 0
  · simp [hn]
  have hh : 4 * (r : ℝ)^2 ≤ Fintype.card α := by exact_mod_cast hs
  calc
    _ = 4 * (r : ℝ)^2 / Fintype.card α * Fintype.card (Fin r ↪ α) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one (by positivity)).mpr hh)

def D (α : Type*) [Fintype α] [DecidableEq α] (r : ℕ) :
    ((Fin r → α) → ℝ) →ₗ[ℝ] ((Fin r → α) → ℝ) where
  toFun f z := (∑ y : Fin r ↪ α, f (mix z y (safe z y))) / (Fintype.card (Fin r ↪ α) : ℝ)
  map_add' f g := by ext z; simp [sum_add_distrib,add_div]
  map_smul' a f := by ext z; simp [← mul_sum,mul_div_assoc]

theorem bound (hs : 4*r^2 ≤ Fintype.card α) (f : (Fin r → α) → ℝ)
    {b : ℝ} (hf : ∀ z, |D α r f z| ≤ b) (x : Fin r → α) : |f x| ≤ 2*b := by
  obtain ⟨z,_,hz⟩ := exists_max_image (univ : Finset (Fin r → α)) (fun y => |f y|)
    ⟨x,mem_univ _⟩
  have h (w : Fin r → α) := hz w (mem_univ _)
  let n : ℝ := Fintype.card (Fin r ↪ α)
  have hn : 0 < n := by
    apply Nat.cast_pos.mpr
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Nat.descFactorial_pos]
    nlinarith
  have hdiff (y : Fin r ↪ α) :
      |f z - f (mix z y (safe z y))| ≤ 2 * |f z| * hits z y := by
    by_cases he : ∀ i j, z i ≠ y j
    · have heq : mix z y (safe z y) = z := by
        funext i
        simp [mix,safe,he]
      rw [heq,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
    · push Not at he
      obtain ⟨i,j,hij⟩ := he
      have h1 : 1 ≤ hits z y := by
        unfold hits
        rw [← sum_product' ]
        have ht := single_le_sum (f := fun p : Fin r × Fin r => if y p.2 = z p.1 then (1:ℝ) else 0)
          (s := (univ : Finset (Fin r)) ×ˢ univ) (fun _ _ => by split <;> norm_num)
          (show (i,j) ∈ _ from mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
        simpa only [hij,↓reduceIte] using ht
      apply le_trans (abs_sub _ _)
      apply le_trans _ (le_mul_of_one_le_right (by positivity) h1)
      linarith only [h (mix z y (safe z y))]
  have hsum := sum_le_sum (s := univ) (fun y _ => hdiff y)
  rw [← mul_sum] at hsum
  have hsmall : |f z - D α r f z| ≤ |f z| / 2 := by
    change |f z - (∑ y : Fin r ↪ α, f (mix z y (safe z y))) / n| ≤ _
    conv_lhs => rw [← mul_div_cancel_left₀ (f z) hn.ne', ← sub_div, abs_div,abs_of_pos hn]
    rw [div_le_iff₀ hn]
    have he : n * f z = ∑ _y : Fin r ↪ α, f z := by rw [sum_const,card_univ,nsmul_eq_mul]
    rw [he,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply hsum.trans
    have hu : 4 * ∑ y, hits z y ≤ n := hit_small hs z
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (f z))]
  have htri := abs_add_le (f z - D α r f z) (D α r f z)
  rw [sub_add_cancel] at htri
  linarith only [htri,hsmall,hf z,h x]

theorem invert (hs : 4*r^2 ≤ Fintype.card α)
    (f : (Fin r → α) → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    ∃ F : (Fin r → α) → ℝ, (∀ z, |F z| ≤ 2) ∧
      ∀ z, f z = (∑ y : Fin r ↪ α, F (mix z y (safe z y))) /
        (Fintype.card (Fin r ↪ α) : ℝ) := by
  have hinj : Function.Injective (D α r) := by
    intro u v he
    have hb := bound hs (u - v) (b := 0) (by simp [map_sub,he])
    funext z
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb z : |u z - v z| ≤ 0))
  obtain ⟨F,hF⟩ := (LinearMap.surjective_of_injective hinj) f
  refine ⟨F,?_,fun z => congrFun hF.symm z⟩
  intro z
  have hb := bound hs F (b := 1) (by rw [hF]; exact hf) z
  rwa [mul_one] at hb

end
end MaskedInverse


end
