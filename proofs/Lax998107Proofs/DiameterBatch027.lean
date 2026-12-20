import Lax998107Proofs.DiameterBatch026
import Lax998107Proofs.DiameterBatch019
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Basic
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.DiameterBatch021
import Lax998107Proofs.DiameterBatch023
import Mathlib.Analysis.Complex.ExponentialBounds
import Lax998107Proofs.DiameterBatch004
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.OrderOfElement
import Lax998107Proofs.SixMix

namespace Lax998107Proofs

-- DisplaceEstimate.lean
section

/-! # A radius bound for a logarithmic number of coordinates -/
namespace Seventeen
open Finset WordBall LowDegree Sixteen Equiv Real

lemma iterated_radius {n K : ℕ} {D : ℝ} (hL : 100 ≤ log n)
    (hK : (K:ℝ) ≤ D*log n) (R : ℕ) :
    R*n^5 * factor n^K ≤ ⌊(R:ℝ) * exp ((5+2*D)*log n*log (log n))⌋₊ := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h
    subst n
    norm_num at hL))
  have hp : 0 < log n := by linarith only [hL]
  have hl : 1 ≤ log (log n) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    norm_num at h
    have hu := log_le_log (by norm_num : (0:ℝ) < 2^2)
      (by linarith only [hL] : (2:ℝ)^2 ≤ log n)
    rw [log_pow] at hu
    push_cast at hu
    linarith only [hu,h]
  have hf : (factor n:ℝ) ≤ (log n)^2 := by
    unfold factor
    push_cast
    nlinarith only [hL,Nat.floor_le (show 0 ≤ 8*log n by positivity)]
  apply Nat.le_floor
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ (n:ℝ)^5 * ((log n)^2)^K :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hf K) (by positivity)
    _ = exp (5*log n + (K:ℝ)*(2*log (log n))) := by
      rw [exp_add,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hn,
        exp_nat_mul,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hp]
    _ ≤ _ := by
      rw [exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hl hp.le,
        mul_le_mul_of_nonneg_right hK (zero_le_one.trans hl)]

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U V : Finset X} {R K : ℕ} {C : ℝ} {x₀ y₀ : X}

theorem logarithmic_routes (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hr : 1 ≤ R)
    (hL : 100 ≤ log (Fintype.card X)) (hC : 0 < C)
    (hk : K = ⌈C*log (Fintype.card X)⌉₊)
    (hs : 6*V.card + K ≤ Fintype.card X) (hu : K ≤ U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hmove : ∀ T : Finset X, T.card < K → Disjoint T V → (T \ U).card ≤ 3 →
      ∃ b ∈ ball A (R*(Fintype.card X)^5), b x₀ = y₀ ∧ ∀ z ∈ T, b z = z) :
    Routes A K ⌊(R:ℝ)*exp ((7+2*C)*log (Fintype.card X)*log (log (Fintype.card X)))⌋₊ := by
  have hl : 0 < log (Fintype.card X) := by linarith only [hL]
  have hK : (K:ℝ) ≤ (C+1)*log (Fintype.card X) := by
    rw [hk]
    linarith only [hL,Nat.ceil_lt_add_one (by positivity : 0 ≤ C*log (Fintype.card X))]
  have h := iterate_moves ha h9 hn hr (by linarith only [hL]) hs hu hd hx₀ hy₀ hne hmove
  rw [show 7+2*C = 5+2*(C+1) by ring]
  exact h.mono (iterated_radius hL hK R)

end Seventeen

end

-- OrderPowerCycles.lean
section

/-! # Point periods of a permutation -/
namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Taking the order of the cycle also gives the right period at a fixed point. -/
theorem power_fixes (h : Perm V) (x : V) (m : ℕ) :
    (h^m) x = x ↔ orderOf (h.cycleOf x) ∣ m := by
  rw [← h.cycleOf_pow_apply_self x m,orderOf_dvd_iff_pow_eq_one]
  by_cases hx : h x = x
  · simp [(h.cycleOf_eq_one_iff).mpr hx]
  · exact ((h.isCycle_cycleOf hx).pow_eq_one_iff'
      (show h.cycleOf x x ≠ x by rwa [h.cycleOf_apply_self])).symm

theorem period_le (h : Perm V) (x : V) : orderOf (h.cycleOf x) ≤ Fintype.card V := by
  by_cases hx : h x = x
  · rw [(h.cycleOf_eq_one_iff).mpr hx,orderOf_one]
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  · rw [(h.isCycle_cycleOf hx).orderOf]
    exact card_le_univ _

theorem period_dvd (h : Perm V) (x : V) : orderOf (h.cycleOf x) ∣ orderOf h :=
  h.orderOf_cycleOf_dvd_orderOf x

/-- All points on a cycle have the same period and the same fixed-point
status under a given power. -/
theorem period_class (h : Perm V) (m : ℕ) (x : V) (hx : x ∉ (h^m).support) :
    orderOf (h.cycleOf x) ≤
      ((((h^m).support)ᶜ).filter fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)).card := by
  by_cases he : h x = x
  · have hmem : x ∈ (((h^m).support)ᶜ).filter
        (fun y => orderOf (h.cycleOf y) = orderOf (h.cycleOf x)) :=
      mem_filter.mpr ⟨mem_compl.mpr hx,rfl⟩
    exact le_trans (by rw [(h.cycleOf_eq_one_iff).mpr he,orderOf_one] : orderOf (h.cycleOf x) ≤ 1)
      (card_pos.mpr ⟨x,hmem⟩)
  · refine (h.isCycle_cycleOf he).orderOf.le.trans (card_le_card ?_)
    intro y hy
    have hy' := (Perm.mem_support_cycleOf_iff.mp hy).1.cycleOf_eq
    have hd := (power_fixes h x m).mp (Perm.notMem_support.mp hx)
    have hdy : orderOf (h.cycleOf y) ∣ m := by rw [← hy']; exact hd
    exact mem_filter.mpr ⟨mem_compl.mpr (Perm.notMem_support.mpr
      ((power_fixes h y m).mpr hdy)),congrArg orderOf hy'.symm⟩

end Seventeen

end

-- OrderPowerFactors.lean
section

/-! # Counting points carrying a full prime-power divisor

If d divides m but not m/p, then d retains the full exponent of p
in m. This avoids constructing the prime powers or multiplying them
in any particular order.
-/
namespace Seventeen
open Finset

theorem full_factor {d m p : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hp : p.Prime) (hpm : p ∣ m) (hne : ¬ d ∣ m / p) :
    m.factorization p ≤ d.factorization p := by
  by_contra! hl
  have hd' : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  have ht : 0 < m/p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos
  apply hne
  rw [← Nat.factorization_le_iff_dvd hd' ht.ne']
  intro q
  rw [Nat.factorization_div hpm,hp.factorization,Finsupp.tsub_apply,Finsupp.single_apply]
  split
  · rename_i he
    subst q
    omega
  · rw [Nat.sub_zero]
    exact (Nat.factorization_le_iff_dvd hd' hm).mpr hd q

/-- A uniform lower bound on the sizes of the exceptional sets yields
a divisibility between the two products in the order estimate. -/
theorem order_prod_dvd {V : Type*} [Fintype V] {m s : ℕ} (d : V → ℕ)
    (hm : m ≠ 0) (hd : ∀ x, d x ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → s ≤ (univ.filter (fun x => ¬ d x ∣ m/p)).card) :
    m^s ∣ ∏ x, d x := by
  have hd' (x : V) : d x ≠ 0 := ne_zero_of_dvd_ne_zero hm (hd x)
  have hn : (∏ x, d x) ≠ 0 := prod_ne_zero_iff.mpr fun x _ => hd' x
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero s hm) hn]
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_prod_apply (fun x _ => hd' x)]
  by_cases hz : m.factorization p = 0
  · rw [hz,mul_zero]
    exact Nat.zero_le _
  · have hp : p.Prime := by
      by_contra he
      exact hz (Nat.factorization_eq_zero_of_not_prime m he)
    have hpm : p ∣ m := by
      by_contra he
      exact hz (Nat.factorization_eq_zero_of_not_dvd he)
    let U := univ.filter (fun x => ¬ d x ∣ m/p)
    calc
      _ ≤ U.card * m.factorization p := Nat.mul_le_mul_right _ (hs p hp hpm)
      _ = ∑ _x ∈ U, m.factorization p := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ U, (d x).factorization p :=
        sum_le_sum fun x hx => full_factor hm (hd x) hp hpm (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => Nat.zero_le _)

end Seventeen

end

-- OrderPowerSmall.lean
section

/-! # A nontrivial power with small support

Choose a minimum-support nonidentity power. For each prime divisor p
of the order M, the power with exponent M/p is a competitor. Comparing
p-adic exponents lets us use the same minimum for all primes.
-/
namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem minimum_support (h : Perm V) (ho : 1 < orderOf h) :
    ∃ m ≤ orderOf h, h^m ≠ 1 ∧
      (orderOf h)^(h^m).support.card ∣ ∏ x, orderOf (h.cycleOf x) := by
  let B := (range (orderOf h + 1)).filter fun i => h^i ≠ 1
  have h₁ : h ≠ 1 := by
    intro he
    rw [he,orderOf_one] at ho
    exact lt_irrefl _ ho
  have hb : 1 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [pow_one]⟩
  obtain ⟨m,hm,hmin⟩ := exists_min_image B (fun i => (h^i).support.card) ⟨1,hb⟩
  obtain ⟨hm₀,hm₁⟩ := mem_filter.mp hm
  refine ⟨m,Nat.le_of_lt_succ (mem_range.mp hm₀),hm₁,
    order_prod_dvd _ (by omega) (period_dvd h) ?_⟩
  intro p hp hpm
  have hq : 0 < orderOf h / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
  have hu : orderOf h / p < orderOf h := Nat.div_lt_self (by omega) hp.one_lt
  have hn : h^(orderOf h / p) ≠ 1 := by
    intro hh
    exact hu.not_ge (Nat.le_of_dvd hq (orderOf_dvd_iff_pow_eq_one.mpr hh))
  have hmem : orderOf h / p ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  have he : (h^(orderOf h / p)).support =
      univ.filter (fun x => ¬ orderOf (h.cycleOf x) ∣ orderOf h / p) := by
    ext x
    simp only [Perm.mem_support,ne_eq,power_fixes,mem_filter,mem_univ,true_and]
  rw [← he]
  exact hmin _ hmem

theorem small_support_power (h : Perm V) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (ho : (Fintype.card V)^r < orderOf h) :
    ∃ m ≤ orderOf h, h^m ≠ 1 ∧ r*(h^m).support.card < Fintype.card V := by
  have hn₀ : 0 < Fintype.card V := by omega
  have h₁ : 1 < orderOf h := lt_of_le_of_lt (one_le_pow₀ (by omega : 1 ≤ Fintype.card V) (n := r)) ho
  obtain ⟨m,hm,he,hdiv⟩ := minimum_support h h₁
  have hpos : 0 < ∏ x, orderOf (h.cycleOf x) :=
    prod_pos fun _ _ => orderOf_pos _
  have hu : (orderOf h)^(h^m).support.card ≤ (Fintype.card V)^Fintype.card V := by
    refine le_trans (Nat.le_of_dvd hpos hdiv) ?_
    calc
      _ ≤ ∏ _ : V, Fintype.card V :=
        prod_le_prod' (s := univ) (fun x _ => period_le h x)
      _ = _ := by rw [prod_const,card_univ]
  refine ⟨m,hm,he,?_⟩
  have hs : (h^m).support.card ≠ 0 := by
    intro hz
    exact he (Perm.support_eq_empty_iff.mp (card_eq_zero.mp hz))
  have hl := Nat.pow_lt_pow_left ho hs
  by_contra! hh
  rw [← pow_mul] at hl
  exact hl.not_ge (hu.trans (Nat.pow_le_pow_right hn₀ hh))

end Seventeen

end

-- OrderPowerEqual.lean
section

/-! # Many points of the same period outside a power's support -/
namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem equal_periods (h : Perm V) (m K : ℕ)
    (hn : K^2 < Fintype.card V - (h^m).support.card) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card V ∧ d ∣ m ∧
      ∃ U : Finset V, K < U.card ∧
        ∀ x ∈ U, x ∉ (h^m).support ∧ orderOf (h.cycleOf x) = d := by
  let T := (h^m).supportᶜ
  let f (x : V) := orderOf (h.cycleOf x)
  let C (d : ℕ) := T.filter fun x => f x = d
  obtain ⟨d,hd⟩ : ∃ d, K < (C d).card := by
    by_contra! hsmall
    have hl (x : V) (hx : x ∈ T) : f x ∈ Icc 1 K :=
      mem_Icc.mpr ⟨orderOf_pos _,(period_class h m x (mem_compl.mp hx)).trans (hsmall (f x))⟩
    have hc : T.card ≤ K^2 := by
      calc
        _ = ∑ d ∈ Icc 1 K, (C d).card := by
          unfold C
          rw [sum_card_fiberwise_eq_card_filter T (Icc 1 K) f,filter_eq_self.mpr hl]
        _ ≤ ∑ _d ∈ Icc 1 K, K := sum_le_sum fun d _ => hsmall d
        _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,pow_two]
    exact hn.not_ge (by simpa only [T,card_compl] using hc)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le K |>.trans_lt hd)
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  have hfix := (power_fixes h x m).mp (Perm.notMem_support.mp (mem_compl.mp hx'))
  change orderOf (h.cycleOf x) = d at he
  refine ⟨d,he ▸ orderOf_pos _,he ▸ period_le h x,he ▸ hfix,C d,hd,?_⟩
  intro y hy
  obtain ⟨hy',he'⟩ := mem_filter.mp hy
  exact ⟨mem_compl.mp hy',he'⟩

end Seventeen

end

-- ShortPower.lean
section

/-! # Compress a power on a prescribed set of points

A single long power already fixes the desired points and sends the
distinguished point to its required image. Reduce its exponent modulo
a product of at most five periods. No coprimality is needed.
-/
namespace Seventeen
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {U T : Finset V} {R c : ℕ} {h : Perm V}

theorem word_power (hh : h ∈ ball S R) (m : ℕ) : h^m ∈ ball S (R*m) := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem S _
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact mul_mem ih hh

theorem reduce_power (h : Perm V) (x : V) (m a : ℕ)
    (hx : orderOf (h.cycleOf x) ∣ a) : (h^(m%a)) x = (h^m) x := by
  have hf := (power_fixes h x (a*(m/a))).mpr (hx.trans (dvd_mul_right _ _))
  calc
    _ = (h^(m%a) * h^(a*(m/a))) x := by rw [Perm.mul_apply,hf]
    _ = _ := by rw [← pow_add,Nat.mod_add_div]

lemma period_product_bound (h : Perm V) (B : Finset V)
    (hb : B.card ≤ 3) (hn : 0 < Fintype.card V) :
    (∏ z ∈ B, orderOf (h.cycleOf z)) ≤ (Fintype.card V)^3 := by
  calc
    _ ≤ ∏ _z ∈ B, Fintype.card V := Finset.prod_le_prod' (fun z _ => period_le h z)
    _ = (Fintype.card V)^B.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hn hb

theorem short_power (h : Perm V) (m : ℕ) (x : V)
    (hu : U.Nonempty) (hc : ∀ z ∈ U, orderOf (h.cycleOf z) = c)
    (ht : (T \ U).card ≤ 3) :
    ∃ q ≤ (Fintype.card V)^5, (h^q) x = (h^m) x ∧
      ∀ z ∈ T, (h^q) z = (h^m) z := by
  let a := orderOf (h.cycleOf x) * c * ∏ z ∈ T \ U, orderOf (h.cycleOf z)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨u,hu'⟩ := hu
  have hc' : 0 < c := by rw [← hc u hu']; exact orderOf_pos _
  have hc'' : c ≤ Fintype.card V := by rw [← hc u hu']; exact period_le h u
  have hp : 0 < a := mul_pos (mul_pos (orderOf_pos _) hc')
    (prod_pos fun _ _ => orderOf_pos _)
  have ha : a ≤ (Fintype.card V)^5 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (period_le h x) hc'')
      (period_product_bound h _ ht hn)).trans_eq ?_
    ring
  refine ⟨m%a,(Nat.mod_lt _ hp).le.trans ha,reduce_power h x m a ?_,?_⟩
  · exact (dvd_mul_right _ c).trans (dvd_mul_right _ _)
  · intro z hz
    apply reduce_power
    by_cases hu'' : z ∈ U
    · rw [hc z hu'']
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact (dvd_prod_of_mem (fun y => orderOf (h.cycleOf y)) (mem_sdiff.mpr ⟨hz,hu''⟩)).trans
        (dvd_mul_left _ _)

theorem short_move (hh : h ∈ ball S R) (m : ℕ) (x : V)
    (hu : U.Nonempty) (hc : ∀ z ∈ U, orderOf (h.cycleOf z) = c)
    (hs : Disjoint T (h^m).support) (ht : (T \ U).card ≤ 3) :
    ∃ b ∈ ball S (R * (Fintype.card V)^5), b x = (h^m) x ∧ ∀ z ∈ T, b z = z := by
  obtain ⟨q,hq,hx,hf⟩ := short_power h m x hu hc ht
  exact ⟨h^q,ball_mono (Nat.mul_le_mul_left R hq) (word_power hh q),hx,
    fun z hz => (hf z hz).trans (Perm.notMem_support.mp (disjoint_left.mp hs hz))⟩

end Seventeen

end

-- LargeRoutes.lean
section

/-! # The large-order case of Proposition 17 -/
namespace Seventeen
open Equiv Finset WordBall Sixteen Real
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {h : Perm V} {K R : ℕ} {C : ℝ}

theorem routes_of_large_order (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hnine : Nine S)
    (hn : 9 ≤ Fintype.card V) (hr : 1 ≤ R) (hh : h ∈ ball S R)
    (hL : 100 ≤ log (Fintype.card V)) (hC : 0 < C)
    (hk : K = ⌈C*log (Fintype.card V)⌉₊) (hk' : 2*K^2 ≤ Fintype.card V)
    (ho : (Fintype.card V)^16 < orderOf h) :
    Routes S K ⌊(R:ℝ)*exp ((7+2*C)*log (Fintype.card V)*log (log (Fintype.card V)))⌋₊ := by
  obtain ⟨m,_,hm,hV⟩ := small_support_power h 16 (by omega) ho
  obtain ⟨d,_,_,_,U,hu,hU⟩ := equal_periods h m K (by omega)
  obtain ⟨x,hx⟩ : ∃ x, (h^m) x ≠ x := by
    by_contra! he
    exact hm (Equiv.ext he)
  have hv : x ∈ (h^m).support := Perm.mem_support.mpr hx
  have hw : (h^m) x ∈ (h^m).support :=
    Perm.mem_support.mpr (fun e => hx ((h^m).injective e))
  have hku : K ≤ K^2 := by nlinarith
  have hdis : Disjoint U (h^m).support := disjoint_left.mpr fun z hz => (hU z hz).1
  refine logarithmic_routes hs hnine hn hr hL hC hk (by omega) hu.le hdis hv hw
    (Ne.symm hx) ?_
  intro T _ hdisT hT
  exact short_move hh m x (card_pos.mp (by omega : 0 < U.card))
    (c := d) (fun z hz => (hU z hz).2) hdisT hT

theorem small_order_alternative (hn : 2 ≤ Fintype.card V) (hh : h ∈ ball S R)
    (hlo : (Fintype.card V)^2 < orderOf h) (hu : orderOf h ≤ (Fintype.card V)^16) :
    ∃ a ∈ ball S (R*(Fintype.card V)^16), a ≠ 1 ∧
      100*a.support.card ≤ 51*Fintype.card V := by
  obtain ⟨m,hq,hm,hV⟩ := small_support_power h 2 hn hlo
  exact ⟨_,ball_mono (Nat.mul_le_mul_left _ (hq.trans hu)) (word_power hh m),hm,by omega⟩

end Seventeen

end

-- PropositionSeventeen.lean
section

/-! # Proposition 17. A word of order exceeding n²

The two branches are separated at order n^16. Both fit into a single
radius. The proof only requires 9-transitivity.
-/
namespace Seventeen
open WordBall Sixteen Real

theorem tuple_room {n : ℕ} {C : ℝ} (hL : 100000000 ≤ log n)
    (hc : 0 < C) (hu : C+1 ≤ log n) : 2*⌈C*log n⌉₊^2 ≤ n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := two_le n hL; omega)
  have h₀ : 0 < log n := by linarith only [hL]
  have he : (⌈C*log n⌉₊:ℝ) ≤ log n^2 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ C*log n),
      mul_le_mul_of_nonneg_right hu h₀.le,hL]
  have hh := (threshold n hL).2.1.trans
    ((rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/10000 ≤ 1)).trans_eq (rpow_one _))
  exact_mod_cast (show 2*(⌈C*log n⌉₊:ℝ)^2 ≤ n by
    linarith only [hh,pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,pow_nonneg h₀.le 4])

theorem loglog_lower {n : ℕ} (hL : 100000000 ≤ log n) : 1 ≤ log (log n) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  norm_num at h
  have hl := log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith only [hL] : (2:ℝ)^2 ≤ log n)
  rw [log_pow] at hl
  push_cast at hl
  linarith only [hl,h]

lemma polynomial_cost {n : ℕ} (R j : ℕ) (hL : 100000000 ≤ log n) :
    R*n^j ≤ ⌊(R:ℝ)*exp ((j:ℝ)*log n*log (log n))⌋₊ := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by have := two_le n hL; omega)
  apply Nat.le_floor
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg R)
  calc
    _ = exp ((j:ℝ)*log n) := by rw [exp_nat_mul,exp_log hn]
    _ ≤ _ := exp_le_exp.mpr (le_mul_of_one_le_right
      (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hL])) (loglog_lower hL))

lemma enlarge_radius {n : ℕ} {a b : ℝ} (R : ℕ)
    (hL : 100000000 ≤ log n) (hab : a ≤ b) :
    ⌊(R:ℝ)*exp (a*log n*log (log n))⌋₊ ≤
      ⌊(R:ℝ)*exp (b*log n*log (log n))⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab
      (by linarith only [hL])) (zero_le_one.trans (loglog_lower hL)))) (Nat.cast_nonneg _))

end Seventeen

namespace WordBall
open Seventeen Sixteen Real Equiv

theorem proposition_seventeen {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {C : ℝ} {R : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hr : 1 ≤ R) (hC : 0 < C)
    (hL : 100000000 ≤ log (Fintype.card V)) (hu : C+1 ≤ log (Fintype.card V))
    (h : Perm V) (hh : h ∈ ball S R) (ho : (Fintype.card V)^2 < orderOf h) :
    let L := log (Fintype.card V)
    let T := ⌊(R:ℝ)*exp ((23+2*C)*L*log L)⌋₊
    (∃ a ∈ ball S T, a ≠ 1 ∧ 100*a.support.card ≤ 51*Fintype.card V) ∨
      Routes S ⌈C*L⌉₊ T := by
  have hn := Five.n_of_log _ hL
  by_cases hb : orderOf h ≤ (Fintype.card V)^16
  · obtain ⟨a,ha,hne,hc⟩ := small_order_alternative (by omega) hh ho hb
    exact Or.inl ⟨a,ball_mono ((polynomial_cost R 16 hL).trans (enlarge_radius R hL
      (by push_cast; linarith only [hC]))) ha,hne,hc⟩
  · exact Or.inr ((routes_of_large_order hs h9 (by omega) hr hh (by linarith only [hL])
      hC rfl (tuple_room hL hC hu) (lt_of_not_ge hb)).mono
        (enlarge_radius R hL (by linarith)))

end WordBall

end

-- FinalRadius.lean
section

/-! # Combining the radii in the final diameter bound -/
namespace Diameter
open Real WordBall Equiv Seventeen

noncomputable def size (n : ℕ) (A : ℝ) : ℝ := exp (A*log n*log (log n))
noncomputable def radius (n W : ℕ) (A : ℝ) : ℕ := ⌊(W:ℝ)*size n A⌋₊

variable {n M R W : ℕ} {A B : ℝ}

lemma size_pos (n : ℕ) (A : ℝ) : 0 < size n A := exp_pos _

lemma size_ge (hL : 100000000 ≤ log n) (ha : 0 ≤ A) : 1 ≤ size n A := by
  have hl : 0 ≤ log n := by linarith only [hL]
  exact one_le_exp_iff.mpr (mul_nonneg (mul_nonneg ha hl) (zero_le_one.trans (loglog_lower hL)))

lemma radius_ge (hL : 100000000 ≤ log n) (W : ℕ) (ha : 0 ≤ A) : W ≤ radius n W A :=
  Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (size_ge hL ha))

lemma radius_mono (hL : 100000000 ≤ log n) (hW : W ≤ R) (hA : A ≤ B) :
    radius n W A ≤ radius n R B := by
  refine (enlarge_radius W hL hA).trans ?_
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) (size_pos _ _).le)

lemma radius_add (n W : ℕ) (A B : ℝ) :
    radius n (radius n W A) B ≤ radius n W (A+B) := by
  apply Nat.floor_mono
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) W) (size_pos n A).le)
  refine (mul_le_mul_of_nonneg_right h (size_pos n B).le).trans_eq ?_
  unfold size
  rw [mul_assoc,← exp_add]
  ring_nf

lemma radius_power (n j : ℕ) (A : ℝ) :
    (⌊size n A⌋₊)^j ≤ ⌊size n ((j:ℝ)*A)⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (size_pos n A).le) j).trans_eq ?_
  unfold size
  rw [← exp_nat_mul]
  ring_nf

lemma radius_extend (n : ℕ) (A B : ℝ) :
    radius n ⌊size n A⌋₊ B ≤ ⌊size n (A+B)⌋₊ := by
  simpa only [radius,Nat.cast_one,one_mul] using radius_add n 1 A B

lemma radius_short (hL : 100000000 ≤ log n) (hA : A ≤ B) :
    ⌊size n A⌋₊ ≤ ⌊size n B⌋₊ := by
  simpa only [radius,Nat.cast_one,one_mul] using radius_mono hL (le_refl 1) hA

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

def Covers (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ alternatingGroup V, g ∈ ball S W

lemma Covers.mono (h : Covers S W) (hR : W ≤ R) : Covers S R :=
  fun g hg => ball_mono hR (h g hg)

lemma Covers.subset {T : Finset (Perm V)} (h : Covers S W) (hs : S ⊆ T) : Covers T W := by
  intro g hg
  obtain ⟨l,hl,hw,hg⟩ := mem_ball.mp (h g hg)
  exact mem_ball.mpr ⟨l,fun z hz => hs (hl z hz),hw,hg⟩

end Diameter

end

-- RouteMass.lean
section

/-! # A tuple orbit supplies the ball size in Proposition 16 -/
namespace Seventeen
open Real WordBall Sixteen LowDegree Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {k W : ℕ}

theorem Routes.card_lower (h : Routes S k W) (hk : k ≤ Fintype.card V) :
    (Fintype.card V-k)^k ≤ (ball S W).card := by
  have hp : 0 < Fintype.card (Tuple V k) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hk
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
  have hf : Function.Surjective (fun g : ↥(ball S W) => onTuple k g.val x) := by
    intro y
    obtain ⟨g,hg,he⟩ := h x y
    exact ⟨⟨g,hg⟩,he⟩
  have hcard := Fintype.card_le_of_surjective _ hf
  rw [Fintype.card_coe,label_card] at hcard
  exact (Nat.pow_le_pow_left (by omega : Fintype.card V-k ≤ Fintype.card V+1-k) k).trans
    ((Nat.pow_sub_le_descFactorial _ _).trans hcard)

theorem route_lower_log {n k : ℕ} {H : ℝ}
    (hn : 9 ≤ n) (hk : 2*k ≤ n)
    (ht : (2*H+2)*log n ≤ k) :
    H*log n*log n ≤ log (((n-k)^k:ℕ):ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := log_nonneg hn'
  have h₂ : (n:ℝ) ≤ ((n-k:ℕ):ℝ)^2 := by
    exact_mod_cast (show n ≤ (n-k)^2 by
      have hm : 2 ≤ n-k := by omega
      have hu : n ≤ 2*(n-k) := by omega
      nlinarith only [hm,hu])
  have hd := log_le_log (zero_lt_one.trans_le hn') h₂
  rw [log_pow] at hd
  rw [Nat.cast_pow,log_pow]
  push_cast at hd
  linarith only [mul_le_mul_of_nonneg_right ht hl,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) k),sq_nonneg (log n)]

theorem Routes.exponent_lower {H : ℝ} (h : Routes S k W)
    (hn : 9 ≤ Fintype.card V) (hk : 2*k ≤ Fintype.card V)
    (ht : (2*H+2)*log (Fintype.card V) ≤ k) :
    H*log (Fintype.card V) ≤ exponent S W := by
  have h₀ : 0 < (Fintype.card V-k)^k := Nat.pow_pos (by omega)
  have h₁ : (1:ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  apply (le_div_iff₀ (log_pos h₁)).mpr
  exact (route_lower_log hn hk ht).trans (log_le_log (Nat.cast_pos.mpr h₀)
    (Nat.cast_le.mpr (h.card_lower (by omega))))

end Seventeen

end

-- OrderCase.lean
section

/-! # Alternating group diameter when one short word has large order -/
namespace Diameter
open Real WordBall Sixteen Seventeen Equiv
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {A H : ℝ}

def Criterion (S : Finset (Perm V)) (H A : ℝ) : Prop :=
  ∀ W : ℕ, 1 ≤ W → H*log (Fintype.card V) ≤ exponent S W →
    Covers S (radius (Fintype.card V) W A)

/-- The same two constants work on finite sets of all sufficiently large sizes. -/
theorem criterion :
    ∃ H A : ℝ, 0 < H ∧ 0 < A ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] (T : Finset (Perm X)),
        (∀ g ∈ T, g⁻¹ ∈ T) → Nine T → 9 ≤ Fintype.card X → Criterion T H A := by
  obtain ⟨H,A,hH,hA,h⟩ := proposition_sixteen.{u}
  exact ⟨H,A,hH,hA,fun T hs h9 hn W hW hm => h T W hs h9 hn hW hm⟩

set_option exponentiation.threshold 512 in
theorem order_case
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hw : 1 ≤ W)
    (hn : 10^16 ≤ Fintype.card V) (hL : 100000000 ≤ log (Fintype.card V))
    (hH : 0 < H) (hA : 0 < A) (hC : 2*H+3 ≤ log (Fintype.card V))
    (hc : Criterion S H A)
    (h : Perm V) (hh : h ∈ ball S W) (ho : (Fintype.card V)^2 < orderOf h) :
    Covers S (radius (Fintype.card V) W ((23+2*(2*H+2))+(400+A))) := by
  let n := Fintype.card V
  let C := 2*H+2
  let b := 23+2*C
  let T := radius n W b
  have hcp : 0 < C := by unfold C; positivity
  have hcn : C+1 ≤ log n := by unfold C n; linarith only [hC]
  have ht : 1 ≤ T := hw.trans (radius_ge hL W (by unfold b; positivity))
  have hT : Covers S (radius n T (400+A)) := by
    rcases proposition_seventeen hs h9 hw hcp hL hcn h hh ho with ha|hk
    · obtain ⟨a,hmem,hne,hsize⟩ := ha
      have hsmall : Covers S (T*n^400) :=
        proposition_three hs h9 hn T ht a hmem hne hsize
      exact hsmall.mono ((polynomial_cost T 400 hL).trans (enlarge_radius T hL
        (by push_cast; linarith only [hA])))
    · have hroom := tuple_room hL hcp hcn
      let k := ⌈C*log n⌉₊
      have hkn : 2*k ≤ n := (Nat.mul_le_mul_left 2
        (show k ≤ k^2 by nlinarith)).trans hroom
      have hexp : H*log n ≤ exponent S T :=
        hk.exponent_lower (by omega) hkn (Nat.le_ceil _)
      exact (hc T ht hexp).mono (enlarge_radius T hL (by linarith))
  exact hT.mono (radius_add n W b (400+A))

end Diameter

end

-- TwoScales.lean
section

/-! # The bounded-order input to the diameter theorem

We need Proposition 19 only for the alternating group with a small
symmetric generating set. A failure of coverage at the given radius
expresses the diameter hypothesis.
-/
namespace Diameter
open Real WordBall Sixteen Equiv
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {A H B : ℝ}

def TwoScales (n₀ : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (T : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → (∀ g ∈ T, g⁻¹ ∈ T) → Subgroup.closure (T : Set (Perm X)) = alternatingGroup X →
    T.card ≤ n^3 → ∀ R : ℝ, 10^20*log n*log (log n) ≤ R →
      let M := ⌊exp R⌋₊
      ¬ Covers T (M^40) → (∀ g ∈ ball T M, orderOf g ≤ n^2) →
      (R*log n)/2000 ≤ log (ball T (M^11)).card

theorem bounded_order {n₀ : ℕ} (h19 : TwoScales.{u} n₀)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hn : n₀ ≤ Fintype.card V) (hS : S.card ≤ Fintype.card V^3)
    (hL : 100000000 ≤ log (Fintype.card V)) (hH : 0 < H)
    (hc : Criterion S H A) (hB : 10^20+2000*H ≤ B)
    (hdiam : ¬ Covers S (⌊size (Fintype.card V) B⌋₊^40))
    (ho : ∀ g ∈ ball S ⌊size (Fintype.card V) B⌋₊, orderOf g ≤ Fintype.card V^2) :
    Covers S ⌊size (Fintype.card V) (11*B+A)⌋₊ := by
  let n := Fintype.card V
  let L := log n
  let M := ⌊size n B⌋₊
  have hl : 0 < L := by unfold L n; linarith only [hL]
  have hll : 1 ≤ log L := Seventeen.loglog_lower hL
  have hb : 0 ≤ B := by linarith only [hB,hH]
  have hstart : 10^20*L*log L ≤ B*L*log L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hB,hH]) hl.le)
      (zero_le_one.trans hll)
  have h19' := h19 S hn hs hg hS (B*L*log L) hstart hdiam ho
  have hsize : 2000*H*L ≤ B*L*log L :=
    (mul_le_mul_of_nonneg_right (by linarith only [hB] : 2000*H ≤ B) hl.le).trans
      (le_mul_of_one_le_right (mul_nonneg hb hl.le) hll)
  have he : H*L ≤ exponent S (M^11) := by
    apply (le_div_iff₀ hl).mpr
    change B*L*log L*L/2000 ≤ log (ball S (M^11)).card at h19'
    linarith only [mul_le_mul_of_nonneg_right hsize hl.le,h19']
  have hm : 1 ≤ M := Nat.le_floor (by simpa using size_ge hL hb)
  have hp : M^11 ≤ ⌊size n (11*B)⌋₊ := by simpa using radius_power n 11 B
  exact (hc (M^11) (one_le_pow₀ hm) he).mono
    ((radius_mono hL hp le_rfl).trans (radius_extend _ _ _))

noncomputable def totalCost (B H A : ℝ) : ℝ :=
  max (40*B) (max (11*B+A) (B+((23+2*(2*H+2))+(400+A))))

theorem dichotomy {n₀ : ℕ} (h19 : TwoScales.{u} n₀)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hn : n₀ ≤ Fintype.card V) (hS : S.card ≤ Fintype.card V^3)
    (h9 : Nine S) (hn' : 10^16 ≤ Fintype.card V)
    (hL : 100000000 ≤ log (Fintype.card V)) (hH : 0 < H) (hA : 0 < A)
    (hC : 2*H+3 ≤ log (Fintype.card V)) (hc : Criterion S H A)
    (hB : 10^20+2000*H ≤ B) :
    Covers S ⌊size (Fintype.card V) (totalCost B H A)⌋₊ := by
  let n := Fintype.card V
  let M := ⌊size n B⌋₊
  have hb : 0 ≤ B := by linarith only [hB,hH]
  have hm : 1 ≤ M := Nat.le_floor (by simpa using size_ge hL hb)
  by_cases hshort : Covers S (M^40)
  · have hp : M^40 ≤ ⌊size n (40*B)⌋₊ := by simpa using radius_power n 40 B
    exact hshort.mono (hp.trans (radius_short hL (le_max_left _ _)))
  by_cases ho : ∀ g ∈ ball S M, orderOf g ≤ n^2
  · exact (bounded_order h19 hs hg hn hS hL hH hc hB hshort ho).mono
      (radius_short hL ((le_max_left _ _).trans (le_max_right _ _)))
  · push Not at ho
    obtain ⟨g,hg',ho⟩ := ho
    exact (order_case hs h9 hm hn' hL hH hA hC hc g hg' ho).mono
      ((radius_extend _ _ _).trans (radius_short hL
        ((le_max_right _ _).trans (le_max_right _ _))))

end Diameter

end

-- PropositionNineteen.lean
section

/-! # Growth of balls containing only permutations of bounded order

The argument for Proposition 19 is applied with the alternating group
inside the full permutation group. The construction uses an element
missed at radius T^40 and the two cases are exhaustive.
-/
namespace WordBall
open Walk Real Equiv Diameter
universe u

theorem proposition_nineteen {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R : ℝ} {T : ℕ}
    (hL : 100000000 ≤ log (Fintype.card V))
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hc : S.card ≤ (Fintype.card V)^3)
    (hR : 10^20*log (Fintype.card V)*log (log (Fintype.card V)) ≤ R)
    (hT : T = ⌊exp R⌋₊)
    (hm : ¬ Covers S (T^40)) (ho : ∀ g ∈ ball S T, orderOf g ≤ (Fintype.card V)^2) :
    R*log (Fintype.card V)/2000 ≤ log (ball S (T^11)).card := by
  have hn : 2 ≤ Fintype.card V :=
    (by decide : 2 ≤ 100000000).trans (Five.n_of_log _ hL)
  unfold Covers at hm
  push Not at hm
  obtain ⟨y,hy,hy'⟩ := hm
  obtain ⟨M⟩ := exists_model hs hn ((time_large hL hR).trans_eq hT.symm) hc hg y hy hy'
  rcases M.dichotomy hL hR hT with h|⟨D,s,t,h,U,B,P,hd⟩
  · exact M.small_growth hL hR hT h
  · obtain ⟨g,hg',hg''⟩ := RotationWord.large_operator_exit M U B hs P.pos P.rank
      (M.defect_bound B P) (M.projected_block B P) hd
    exact False.elim ((ho g hg').not_gt hg'')

theorem two_scales : TwoScales.{u} ⌈exp 100000000⌉₊ := by
  intro V _ _ S n hn hs hg hc R hR T hm ho
  have hr : exp 100000000 ≤ n := Nat.ceil_le.mp hn
  have hp : (0:ℝ) < n := (exp_pos _).trans_le hr
  exact proposition_nineteen ((le_log_iff_exp_le hp).mpr hr) hs hg hc hR rfl hm ho

end WordBall

end

-- SmallDegree.lean
section

/-! # Uniform coverage of the finitely many smaller degrees -/
namespace Diameter
open Real

lemma log_three : 1 < log 3 :=
  (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).mpr exp_one_lt_three

lemma positive_logs {n : ℕ} (hn : 3 ≤ n) :
    1 < log n ∧ 0 < log (log n) := by
  have hl := log_three.trans_le
    (log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hn : (3:ℝ) ≤ n))
  exact ⟨hl,log_pos hl⟩

noncomputable def smallCost (N : ℕ) : ℝ :=
  (N.factorial:ℝ)/(log 3*log (log 3))

lemma smallCost_pos (N : ℕ) : 0 < smallCost N :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
    (mul_pos (zero_lt_one.trans log_three) (log_pos log_three))

theorem small_degrees {n N : ℕ} {C : ℝ} (hn : 3 ≤ n) (hN : n ≤ N) (hc : smallCost N ≤ C) :
    n.factorial ≤ ⌊size n C⌋₊ := by
  have hp := zero_lt_one.trans log_three
  have hq := log_pos log_three
  have hl := log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hn : (3:ℝ) ≤ n)
  have hl' := log_le_log hp hl
  have hv : (N.factorial:ℝ) ≤ C*(log 3*log (log 3)) := (div_le_iff₀ (mul_pos hp hq)).mp hc
  have hv' : (N.factorial:ℝ) ≤ C*log n*log (log n) := by
    rw [mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hl hl' hq.le (hp.le.trans hl)) ((smallCost_pos _).le.trans hc))
  apply Nat.le_floor
  unfold size
  have hfac : (n.factorial:ℝ) ≤ N.factorial :=
    Nat.cast_le.mpr (Nat.factorial_le hN)
  linarith only [hv',hfac,Real.add_one_le_exp (C*log n*log (log n))]

end Diameter

end

-- MainOfGrowth.lean
section

/-! # The diameter theorem from growth in the bounded-order case

The generating set here may be arbitrary. Word length uses generators
and their inverses. The constants are independent of the finite set.
-/
namespace WordBall
open Diameter Equiv Real
open scoped Pointwise
universe u

theorem main_of_nineteen {n₀ : ℕ} (h19 : TwoScales.{u} n₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      ∀ g ∈ alternatingGroup V,
        g ∈ ball (S ∪ S⁻¹)
          ⌊exp (C * log (Fintype.card V) * log (log (Fintype.card V)))⌋₊ := by
  obtain ⟨H,A,hH,hA,hc⟩ := criterion.{u}
  let B : ℝ := 10^20+2000*H
  let N : ℕ := max (max n₀ (10^16)) ⌈exp (max 100000000 (2*H+3))⌉₊
  let C := max (smallCost N) (totalCost B H A)
  refine ⟨C,(smallCost_pos N).trans_le (le_max_left _ _),?_⟩
  intro V _ _ hn S hS
  by_cases hN : N ≤ Fintype.card V
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
    obtain ⟨hn₀,hn'⟩ := max_le_iff.mp h₁
    have hp : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hr := (le_log_iff_exp_le hp).mpr (Nat.ceil_le.mp h₂)
    obtain ⟨hL,hC⟩ := max_le_iff.mp hr
    obtain ⟨T,hT,hs,hsize,hg,h9⟩ := generate (by omega) hS
    have hu := dichotomy h19 hs hg hn₀ hsize h9 hn' hL hH hA hC
      (hc T hs h9 (by omega)) (B := B) le_rfl
    exact (hu.subset hT).mono (radius_short hL (le_max_right _ _))
  · intro g hg
    exact ball_mono (small_degrees hn (le_of_not_ge hN) (le_max_left _ _))
      (factorial_bound hS hg)

end WordBall

end

-- AlternatingDiameter.lean
section

/-! # The diameter of the alternating group

Here a word can use a generator or its inverse. The ambient finite
set and the generating set are chosen after the absolute constant.
-/
open Real Equiv
open scoped Pointwise
universe u

theorem alternating_diameter :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      ∀ g ∈ alternatingGroup V,
        g ∈ WordBall.ball (S ∪ S⁻¹)
          ⌊exp (C * log (Fintype.card V) * log (log (Fintype.card V)))⌋₊ :=
  WordBall.main_of_nineteen WordBall.two_scales

/-- The same result in terms of explicit lists of generators. -/
theorem alternating_word_length :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Finset (Perm (Fin n)),
        Subgroup.closure (S : Set (Perm (Fin n))) = alternatingGroup (Fin n) →
      ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Perm (Fin n)),
        (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
        (w.length:ℝ) ≤ exp (C * log n * log (log n)) ∧ w.prod = g := by
  obtain ⟨C,hC,H⟩ := alternating_diameter.{0}
  refine ⟨C,hC,fun n hn S hS g hg => ?_⟩
  have hh := H (by simpa using hn) S hS g hg
  rw [Fintype.card_fin] at hh
  obtain ⟨w,hw,hl,hg'⟩ := WordBall.mem_ball.mp hh
  refine ⟨w,?_,(Nat.cast_le.mpr hl).trans (Nat.floor_le (exp_pos _).le),hg'⟩
  intro a ha
  rcases Finset.mem_union.mp (hw _ ha) with h|h
  · exact Or.inl h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_inv.mp h
    exact Or.inr (by simpa only [inv_inv] using hx)


end

-- CayleyGraph.lean
section

/-! # The Cayley graph on the alternating group

The input generators are permutations. The vertices are elements of
the alternating group. Mathlib's undirected Cayley graph ignores identity
generators and allows traversing every edge in either direction.
-/
namespace WordBall
open Equiv Finset SimpleGraph
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ}

def cayleyGraph (S : Finset (Perm V)) : SimpleGraph (alternatingGroup V) :=
  SimpleGraph.mulCayley {a : alternatingGroup V | a.val ∈ S}

theorem cayleyGraph_adj (x y : alternatingGroup V) :
    (cayleyGraph S).Adj x y ↔ x ≠ y ∧ x.val⁻¹ * y.val ∈ S ∪ S⁻¹ := by
  rw [cayleyGraph,mulCayley_adj,mem_union,mem_inv',mul_inv_rev,inv_inv]
  rfl

private theorem letter_mem (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {a : Perm V} (ha : a ∈ S ∪ S⁻¹) : a ∈ alternatingGroup V := by
  rw [← hS]
  rcases mem_union.mp ha with h|h
  · exact Subgroup.subset_closure h
  · obtain ⟨b,hb,rfl⟩ := mem_inv.mp h
    exact Subgroup.inv_mem _ (Subgroup.subset_closure hb)

private theorem word_edist (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (x y : alternatingGroup V) (l : List (Perm V))
    (hl : ∀ a ∈ l, a ∈ S ∪ S⁻¹) (hp : l.prod = x.val⁻¹ * y.val) :
    (cayleyGraph S).edist x y ≤ l.length := by
  induction l generalizing x with
  | nil =>
    have he : x = y := Subtype.ext (inv_mul_eq_one.mp hp.symm)
    simp [he]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    let z : alternatingGroup V := x * ⟨a,letter_mem hS ha⟩
    have hu : (cayleyGraph S).edist x z ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      exact or_iff_not_imp_right.mpr fun h => (cayleyGraph_adj _ _).mpr
        ⟨h,by change x.val⁻¹ * (x.val*a) ∈ _; rwa [inv_mul_cancel_left]⟩
    have hv : l.prod = z.val⁻¹ * y.val := by
      change l.prod = (x.val * a)⁻¹ * y.val
      rw [mul_inv_rev,mul_assoc,← hp,List.prod_cons,inv_mul_cancel_left]
    refine (SimpleGraph.edist_triangle (v := z)).trans ?_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (l.length : ℕ∞)]
    exact add_le_add hu (ih z (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hv)

/-- A word for the quotient gives a route of at most the same length. -/
theorem cayleyGraph_edist_le_of_mem_ball
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (x y : alternatingGroup V) (h : x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).edist x y ≤ W := by
  obtain ⟨l,hl,hW,hp⟩ := mem_ball.mp h
  exact (word_edist hS x y l hl hp).trans (Nat.cast_le.mpr hW)

/-- Coverage of the alternating group by a word ball gives an upper bound
on the extended diameter, even if the generating set contains the identity. -/
theorem cayleyGraph_ediam_le
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hc : ∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).ediam ≤ W :=
  ediam_le_of_edist_le fun x y =>
    cayleyGraph_edist_le_of_mem_ball hS x y (hc _ (x⁻¹ * y).property)

theorem cayleyGraph_connected_diam_le
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hc : ∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).Connected ∧ (cayleyGraph S).diam ≤ W := by
  have he := cayleyGraph_ediam_le hS hc
  refine ⟨connected_of_ediam_ne_top ((he.trans_lt (ENat.natCast_lt_top W)).ne),?_⟩
  simpa only [SimpleGraph.diam,ENat.toNat_natCast] using ENat.toNat_le_toNat he (by simp)

end WordBall

end

-- CayleyGraphMetric.lean
section

/-! # Word balls and metric balls coincide -/
namespace WordBall
open Equiv SimpleGraph
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {x y : alternatingGroup V}

private theorem walk_mem (p : (cayleyGraph S).Walk x y) :
    x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) p.length := by
  induction p with
  | nil =>
    rw [inv_mul_cancel]
    exact one_mem _ _
  | @cons x z y h p ih =>
    have hs : x.val⁻¹ * z.val ∈ ball (S ∪ S⁻¹) 1 := by
      have ha := ((cayleyGraph_adj _ _).mp h).2
      refine mem_ball.mpr ⟨[x.val⁻¹ * z.val],?_,le_rfl,by simp⟩
      intro a ha'
      rwa [List.mem_singleton.mp ha']
    have ht := mul_mem hs ih
    rw [mul_assoc,mul_inv_cancel_left] at ht
    rw [Walk.length_cons,add_comm]
    exact ht

theorem cayleyGraph_mem_ball_of_edist_le
    (h : (cayleyGraph S).edist x y ≤ W) : x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) W := by
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
  have hl : p.length ≤ W := Nat.cast_le.mp (hp.trans_le h)
  obtain ⟨l,ha,hw,he⟩ := mem_ball.mp (walk_mem p)
  exact mem_ball.mpr ⟨l,ha,hw.trans hl,he⟩

theorem cayleyGraph_edist_le_iff
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (x y : alternatingGroup V) :
    (cayleyGraph S).edist x y ≤ W ↔ x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) W :=
  ⟨cayleyGraph_mem_ball_of_edist_le,cayleyGraph_edist_le_of_mem_ball hS x y⟩

theorem cayleyGraph_coverage_iff
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) :
    (∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) ↔
      (cayleyGraph S).Connected ∧ (cayleyGraph S).diam ≤ W := by
  refine ⟨cayleyGraph_connected_diam_le hS,?_⟩
  rintro ⟨hc,hd⟩ g hg
  have he : (cayleyGraph S).ediam ≤ W := by
    rw [← ENat.natCast_toNat_eq_self.mpr (connected_iff_ediam_ne_top.mp hc)]
    exact Nat.cast_le.mpr hd
  have ht : (cayleyGraph S).edist 1 ⟨g,hg⟩ ≤ W := edist_le_ediam.trans he
  have hh : (1 : Perm V)⁻¹ * g ∈ ball (S ∪ S⁻¹) W := cayleyGraph_mem_ball_of_edist_le ht
  simpa only [inv_one,one_mul] using hh

end WordBall

end

-- CayleyGraphDiameter.lean
section

/-! # The diameter of the undirected Cayley graph of the alternating group -/
namespace WordBall
open Real Equiv
universe u

/-- The same absolute constant works for every finite label type of size
at least three and every generating set of the alternating group. -/
theorem alternating_cayley_diameter :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      (cayleyGraph S).Connected ∧
      ((cayleyGraph S).diam : ℝ) ≤
        exp (C * log (Fintype.card V) * log (log (Fintype.card V))) := by
  obtain ⟨C,hC,H⟩ := alternating_diameter.{u}
  refine ⟨C,hC,?_⟩
  intro V _ _ hn S hS
  obtain ⟨hc,hd⟩ := cayleyGraph_connected_diam_le hS (H hn S hS)
  exact ⟨hc,(Nat.cast_le.mpr hd).trans (Nat.floor_le (exp_pos _).le)⟩

/-- The formulation for a generating set whose elements already have
type `alternatingGroup V`, using Mathlib's graph directly. -/
theorem alternating_mulCayley_diameter :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ S : Finset (alternatingGroup V),
      Subgroup.closure (S : Set (alternatingGroup V)) = ⊤ →
      (SimpleGraph.mulCayley (S : Set (alternatingGroup V))).Connected ∧
      ((SimpleGraph.mulCayley (S : Set (alternatingGroup V))).diam : ℝ) ≤
        exp (C * log (Fintype.card V) * log (log (Fintype.card V))) := by
  obtain ⟨C,hC,H⟩ := alternating_cayley_diameter.{u}
  refine ⟨C,hC,?_⟩
  intro V _ _ hn S hS
  let T := S.image (alternatingGroup V).subtype
  have hT : Subgroup.closure (T : Set (Perm V)) = alternatingGroup V := by
    unfold T
    rw [Finset.coe_image,← MonoidHom.map_closure,hS,
      ← MonoidHom.range_eq_map,Subgroup.range_subtype]
  have he : cayleyGraph T = SimpleGraph.mulCayley (S : Set (alternatingGroup V)) := by
    unfold cayleyGraph
    congr 1
    ext g
    change g.val ∈ T ↔ g ∈ S
    unfold T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,he⟩
      exact (show a = g from Subtype.ext he) ▸ ha
    · exact fun h => ⟨g,h,rfl⟩
  rw [← he]
  exact H hn T hT

end WordBall

end

-- GroupRotationExit.lean
section

/-! # Large orders for a walk with a separate size parameter

The order threshold and the bound on each generator displacement
depend on n. The ambient permutation domain may have a different size.
-/
namespace GroupRotation
open Walk WordBall Five Finset Real Module RotationWord
open scoped RealInnerProductSpace
noncomputable section

variable {F V : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s t T : ℕ} {h : ℝ}

omit [DecidableEq V] [FiniteDimensional ℝ F] in
theorem truncate (M : Walk.Model S F T) (C : (Fin s → S) → ℝ)
    (B : Walk.Schedule n D T s t h)
    (hstep : ∀ a : S, ‖M.b a.val‖ ≤ 2*(n:ℝ)^2)
    (hc : (∑ q : Fin s → S, trials M.w q * C q^2) ≤ (D:ℝ)^(-1999:ℝ)) :
    (∑ q : Fin s → S, if C q ≤ (D:ℝ)^(-400:ℝ) ∧
      ‖M.block s q‖ ≤ (n:ℝ)^1000000000
      then 0 else trials M.w q * (1 + ‖M.block s q‖^2)) ≤ (D:ℝ)^(-9:ℝ) := by
  have b := Budget.of_power ((by decide : 100 ≤ 100000000).trans B.degree) B.size
  have hp := (block_prices M B.Dpos B.lower B.order_length).2
  refine Twenty.Tail.joint (trials M.w) C (M.block s)
    (by linarith only [b.time_large]) b.pos.le b.to_time (trials_nn M.w M.nn) hc ?_
  refine Twenty.Tail.scaled B.large (by rw [B.size,Nat.cast_pow]; rfl) rfl
    (B.horizon.trans B.lower) M.nn M.total (fun a _ => hstep a) hp ?_
    (M.predictable s) (M.block s) ?_
  · intro r
    exact M.zero
  · intro r
    rw [Walk.Model.block,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_eq_mul_inv,mul_comm]

theorem large_operator_exit (M : Walk.Model S F T) (U : Submodule ℝ F)
    (B : Walk.Schedule n D T s t h) (hs : ∀ x ∈ S, x⁻¹ ∈ S)
    (hstep : ∀ a : S, ‖M.b a.val‖ ≤ 2*(n:ℝ)^2)
    (h₁ : 1 ≤ finrank ℝ U) (hd : (finrank ℝ U:ℝ) ≤ 2/h)
    (hc : (∑ q : Fin s → S, trials M.w q *
      defectNorm U (M.ρ (Walk.value s q))^2) ≤ 1/(D:ℝ)^1999)
    (hv : (finrank ℝ U:ℝ)*h/2 - 3*√(s:ℝ)*M.eps ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2)
    (hu : ∀ x : F, (∑ q : Fin s → S, trials M.w q * ⟪x,M.block s q⟫^2) ≤
      (6*h + 3*√(s:ℝ)*M.eps)*‖x‖^2) :
    ∃ g ∈ ball S T, n^2 < orderOf g := by
  classical
  let C : (Fin s → S) → ℝ := fun q => defectNorm U (M.ρ (Walk.value s q))
  let u := (n:ℝ)^1000000000
  have b : Budget n D u :=
    Budget.of_power ((by decide : 100 ≤ 100000000).trans B.degree) B.size
  have hh := B.hmul.trans (mul_le_mul_of_nonneg_left b.lower B.hpos.le)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left b.to_time B.hpos.le)
  have hc' : (∑ q : Fin s → S, trials M.w q * C q^2) ≤ (D:ℝ)^(-1999:ℝ) := by
    rw [Real.rpow_neg (by positivity),show (1999:ℝ) = ↑(1999:ℕ) by norm_num,Real.rpow_natCast,
      ← one_div]
    exact hc
  have ht := GroupRotation.truncate M C B hstep hc'
  have hp := (block_prices M B.Dpos B.lower B.order_length).1
  have hm := (M.block_mean s B.spos).trans hp
  have hv' : (finrank ℝ U:ℝ)*h/2 - 3*(D:ℝ)^(-10:ℝ) ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2 := by
    linarith only [hv,hp]
  have hu' (x : F) : (∑ q : Fin s → S, trials M.w q *
      ⟪x,U.starProjection (M.block s q)⟫^2) ≤ (6*h + 3*(D:ℝ)^(-10:ℝ))*‖x‖^2 := by
    have h₀ := B.hpos
    refine projection_direction U (trials M.w) (M.block s) (by positivity) ?_ x
    intro y
    exact (hu y).trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) (sq_nonneg _))
  obtain ⟨A,w,hw,htot,hq,hC,hmean,hvar,hdir⟩ :=
    Twenty.Tail.condition (trials M.w) C (M.block s) U.starProjection
      h₁ b.time_large hh' (trials_nn M.w M.nn) (trials_total M.w M.total)
      U.norm_starProjection_apply_le ht hm hv' hu'
  exact projected_order M U b (hd.trans B.log_rank) h₁ hh hs B.order_length
    A w hw htot hq hC hmean hvar hdir

end
end GroupRotation

end

-- GroupWalkSmall.lean
section

/-! # Small-covariance growth with a separate numerical parameter

At block length T the hypotheses are precisely the moment estimates
on the scaled displacement. Take T^10 independent blocks and count
each product directly. The block count does not require rounding to
an even number.
-/
namespace Twenty
open Finset Equiv Real
open scoped RealInnerProductSpace
variable {A V E : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℕ} {R : ℝ}

theorem growth_parameter {n : ℕ} (S : Finset (Perm V))
    (hL : 100000000 ≤ log (n))
    (hR : 10^20*log (n)*log (log (n)) ≤ R)
    (hT : T = ⌊exp R⌋₊)
    (w : A → ℝ) (f : A → Perm V) (Y : A → E) (b : Perm V → E)
    (ρ : Perm V → E ≃ₗᵢ[ℝ] E)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hf : ∀ a, w a ≠ 0 → f a ∈ WordBall.ball S T)
    (h₀ : b 1 = 0) (hb : ∀ g a, b (g*f a) = b g + ρ g (Y a))
    (hbounded : ∀ a, w a ≠ 0 → ‖Y a‖ ≤ 2*(n:ℝ)^2 * sqrt T)
    (hm : ‖∑ a, w a • Y a‖ ≤ (T:ℝ)^(-19:ℝ))
    (hv : 3/2 ≤ ∑ a, w a * ‖Y a‖^2)
    (hu : ∀ x : E, (∑ a, w a * ⟪x,Y a⟫^2) ≤ 5/log (n) * ‖x‖^2) :
    R*log (n)/2000 ≤ log (WordBall.ball S (T^11)).card := by
  let p := ⌊log n/1000⌋₊
  let B := 2*(n:ℝ)^2 * sqrt T
  have hn : 2 ≤ n := (by decide : 2 ≤ 100000000).trans (Five.n_of_log _ hL)
  obtain ⟨hr,h₁,h₂,h₃⟩ := block_time hL hR hT
  obtain ⟨hp,hp',hpl,hpn⟩ := block_power (p := p) hL rfl
  obtain ⟨hB,hbt,hbu⟩ := block_bound (B := B) hn h₁ h₃ hp hpn rfl
  have h : Hyp w Y (T^10) p B :=
    ⟨hw,ht,hp,hB,hbounded,block_mean h₁ hbt hB hm,hv,
      fun x => (hu x).trans (block_direction hL hp hpl ‖x‖)⟩
  have hc := word_ball_lower h f b ρ h₀ hb hf
  rw [show T^10*T = T^11 by rw [pow_succ T 10]] at hc
  exact log_lower h₁ hbu (offset_pos hB hp).le hr h₂ hp' hc

end Twenty

namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

lemma parameter_error {n : ℕ} (hn : 2 ≤ n) (hl : 0 < log (n))
    (ht : (n)^10 ≤ T) :
    3*√(T:ℝ)*M.eps ≤ 1/log (n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hn₂ : (3:ℝ) ≤ (n:ℝ)^9 :=
    le_trans (by norm_num : (3:ℝ) ≤ 2^9) (pow_le_pow_left₀ (by norm_num) hn' 9)
  have hu : 3*log n ≤ (n:ℝ)^10 := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hn₂ hn₀.le,log_le_sub_one_of_pos hn₀]
  have ht' : 1 ≤ T := (one_le_pow₀ (by omega : 1 ≤ n)).trans ht
  have ht'' : (1:ℝ) ≤ T := by exact_mod_cast ht'
  have hm : 3*log n ≤ (T:ℝ)^19 :=
    hu.trans ((show (n:ℝ)^10 ≤ T by exact_mod_cast ht).trans
      (le_self_pow₀ ht'' (by decide)))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (M.small_eps le_rfl ht') (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hl,one_mul]
  exact hm

lemma parameter_bound [DecidableEq V] {n : ℕ} (hb : ∀ a : S, ‖M.b a.val‖ ≤ 2*(n:ℝ)^2)
    (hp : 0 < T) (q : Fin T → S) : ‖M.block T q‖ ≤ 2*(n:ℝ)^2 * √(T:ℝ) := by
  rw [block,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  have he := word_bound (fun g => ‖M.b g‖) (by positivity : 0 ≤ 2*(n:ℝ)^2)
    (by rw [M.zero,norm_zero]) M.subadd (fun g hg => hb ⟨g,hg⟩) (in_ball T q)
  rw [mul_left_comm (√(T:ℝ)),← sq,sq_sqrt (by positivity),mul_comm]
  exact he

theorem small_parameter [DecidableEq V] {R : ℝ} {n : ℕ}
    (hstep : ∀ a : S, ‖M.b a.val‖ ≤ 2*(n:ℝ)^2)
    (hL : 100000000 ≤ log (n))
    (hR : 10^20*log (n)*log (log (n)) ≤ R)
    (hT : T = ⌊exp R⌋₊)
    (hu : ∀ x : E, M.H T (fun y => ⟪x,y⟫^2) ≤ 1/log (n) * ‖x‖^2) :
    R*log (n)/2000 ≤ log (WordBall.ball S (T^11)).card := by
  have hn : 2 ≤ n := (by decide : 2 ≤ 100000000).trans (n_of_log _ hL)
  have ht : (n)^10 ≤ T := hT.symm ▸ time_large hL hR
  have ht' : 2 ≤ T := hn.trans ((le_self_pow₀ (by omega) (by decide : 10 ≠ 0)).trans ht)
  have hp : 0 < T := by omega
  let b := fun g => (√(T:ℝ))⁻¹ • M.b g
  refine growth_parameter S hL hR hT (trials M.w) (value T) (M.block T) b M.ρ
    (trials_nn _ M.nn) (trials_total _ M.total) (fun q _ => in_ball T q)
    (by simp [b,M.zero]) ?_ (fun q _ => M.parameter_bound hstep hp q) ?_ ?_ ?_
  · intro g q
    unfold b block
    rw [M.add,smul_add,map_smul]
  · have he : (T:ℝ)^(-19:ℝ) = ((T:ℝ)^19)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [he]
    exact (M.block_mean T hp).trans (M.small_eps le_rfl hp)
  · exact le_trans (by linarith only [M.eps_bound ht']) (M.variance_lower ht' hp le_rfl)
  · intro x
    refine (M.directional_bound ht' hp le_rfl hu x).trans (mul_le_mul_of_nonneg_right ?_
      (sq_nonneg _))
    have hb := M.parameter_error hn (by linarith only [hL]) ht
    rw [div_eq_mul_inv,div_eq_mul_inv]
    rw [div_eq_mul_inv] at hb
    linarith only [hb]

end
end Walk.Model

end

-- GroupSlow.lean
section

/-! # A missed point at distance at least T^40

Use one fewer lazy step so that equality at the diameter threshold
is covered. The loss in the energy exponent is bounded by a factor two. -/
namespace Walk.Kernel
open Real
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : Kernel A E)

theorem slow_before {T : ℕ} (ht : 2 ≤ T) (v : E) (hv : ‖v‖ = 1)
    (hl : 2 * exp (-(↑(T/2:ℕ):ℝ)/2) < K.energy (K.step^[T^40-1] v)) :
    ∃ x, 0 < K.energy x ∧ ‖K.drift x‖^2 * (T:ℝ)^39 ≤ K.energy x := by
  have ht' : (0:ℝ) < T := Nat.cast_pos.mpr (by omega)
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
  have hT : 2 ≤ T^40 :=
    ht.trans (le_self_pow₀ (by omega) (by decide : 40 ≠ 0))
  have ht2 : 2*(↑(T/2:ℕ):ℝ) ≤ T := by exact_mod_cast (show 2*(T/2) ≤ T by omega)
  have hj : (T:ℝ)^40 ≤ 2*(↑(T^40-1:ℕ):ℝ) := by
    exact_mod_cast (show T^40 ≤ 2*(T^40-1) by omega)
  have he : (↑(T^40-1:ℕ):ℝ)*(-c) ≤ -(↑(T/2:ℕ):ℝ)/2 := by
    unfold c
    field_simp
    linarith only [hj,mul_le_mul_of_nonneg_right ht2 (show 0 ≤ (T:ℝ)^39 by positivity)]
  exact hl.not_ge ((total (T^40-1)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr he) (by norm_num)))

end Walk.Kernel

end

-- GroupBall.lean
section

/-! # Spelling words in a finite group

The left regular action embeds the original group in a symmetric group.
Taking the image commutes with forming a word ball of any radius. -/
namespace GroupGrowth
open Finset Equiv
noncomputable section
variable {G : Type*} [Group G]

def left : G →* Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' g h := by ext x; exact mul_assoc g h x

@[simp] lemma left_apply (g x : G) : left g x = g*x := rfl

theorem left_injective : Function.Injective (left : G →* Perm G) := by
  intro g h he
  simpa using congrArg (fun p : Perm G => p 1) he

@[simp] theorem order_left (g : G) : orderOf (left g) = orderOf g :=
  orderOf_injective left left_injective g

def spells (S : Finset G) (W : ℕ) (g : G) : Prop :=
  ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g

variable [Fintype G]

def words (S : Finset G) (W : ℕ) : Finset G := by
  classical
  exact univ.filter (spells S W)

variable {S : Finset G} {g : G} {W : ℕ}

@[simp] theorem mem_words : g ∈ words S W ↔ spells S W g := by
  classical
  simp [words]

theorem words_mono {R : ℕ} (h : W ≤ R) : words S W ⊆ words S R := by
  intro x hx
  obtain ⟨l,hl,hw,he⟩ := mem_words.mp hx
  exact mem_words.mpr ⟨l,hl,hw.trans h,he⟩

variable [DecidableEq G]

def T (S : Finset G) : Finset (Perm G) := S.image left

@[simp] theorem card_T (S : Finset G) : (T S).card = S.card :=
  card_image_of_injective _ left_injective

theorem symmetric (hs : ∀ g ∈ S, g⁻¹ ∈ S) : ∀ p ∈ T S, p⁻¹ ∈ T S := by
  intro p hp
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨g⁻¹,hs g hg,map_inv left g⟩

private lemma lift_letters (l : List (Perm G)) (hl : ∀ p ∈ l, p ∈ T S) :
    ∃ u : List G, (∀ g ∈ u, g ∈ S) ∧ u.map left = l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons p l ih =>
    obtain ⟨g,hg,rfl⟩ := mem_image.mp (hl p List.mem_cons_self)
    obtain ⟨u,hu,rfl⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    refine ⟨g::u,?_,rfl⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hg
    · exact hu a ha

theorem image_words (S : Finset G) (W : ℕ) :
    (words S W).image left = WordBall.ball (T S) W := by
  ext p
  constructor
  · intro hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    obtain ⟨l,hl,hk,rfl⟩ := mem_words.mp hg
    refine WordBall.mem_ball.mpr ⟨l.map left,?_,by simpa using hk,(map_list_prod left l).symm⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact mem_image_of_mem _ (hl x hx)
  · intro hp
    obtain ⟨l,hl,hk,rfl⟩ := WordBall.mem_ball.mp hp
    obtain ⟨u,hu,rfl⟩ := lift_letters l hl
    exact mem_image.mpr ⟨u.prod,mem_words.mpr ⟨u,hu,by simpa using hk,rfl⟩,map_list_prod left u⟩

theorem card_ball (S : Finset G) (W : ℕ) :
    (WordBall.ball (T S) W).card = (words S W).card := by
  rw [← image_words,card_image_of_injective _ left_injective]

@[simp] theorem left_mem_ball : left g ∈ WordBall.ball (T S) W ↔ g ∈ words S W := by
  rw [← image_words]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rwa [← left_injective he]
  · exact mem_image_of_mem _

theorem order_ball {m : ℕ} (ho : ∀ x ∈ words S W, orderOf x ≤ m) :
    ∀ p ∈ WordBall.ball (T S) W, orderOf p ≤ m := by
  rw [← image_words]
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  rw [order_left]
  exact ho x hx

end
end GroupGrowth

end

-- GroupBallPath.lean
section

/-! # The regular subgroup and the bound on shortest paths

A single point determines an element of the left regular subgroup.
Consequently it suffices to apply the tuple path bound with one label. -/
namespace GroupGrowth
open Finset Equiv LowDegree
noncomputable section
variable {G : Type*} [Group G]

abbrev H (G : Type*) [Group G] := (left : G →* Perm G).range

lemma mem_H {p : Perm G} : p ∈ H G ↔ ∃ g, left g = p := MonoidHom.mem_range

lemma left_mem_H (g : G) : left g ∈ H G := mem_H.mpr ⟨g,rfl⟩

def regularEquiv (G : Type*) [Group G] : G ≃ ↥(H G) where
  toFun g := ⟨left g,left_mem_H g⟩
  invFun p := p.val 1
  left_inv g := by simp
  right_inv p := by
    obtain ⟨g,hg⟩ := mem_H.mp p.property
    apply Subtype.ext
    change left (p.val 1) = p.val
    rw [← hg,left_apply,mul_one]

variable [Fintype G] [DecidableEq G] {S : Finset G} {W : ℕ} {p : Perm G}

omit [DecidableEq G] in
lemma card_H [Fintype ↥(H G)] : Fintype.card ↥(H G) = Fintype.card G :=
  Fintype.card_congr (regularEquiv G).symm

lemma closure_T (hg : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure (T S : Set (Perm G)) = H G := by
  rw [T,coe_image,← MonoidHom.map_closure,hg,H,MonoidHom.range_eq_map]

lemma ball_mem_H (hp : p ∈ WordBall.ball (T S) W) : p ∈ H G := by
  rw [← image_words] at hp
  obtain ⟨g,_,rfl⟩ := mem_image.mp hp
  exact left_mem_H g

lemma ball_iff_H (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    p ∈ WordBall.ball (T S) (Fintype.card G) ↔ p ∈ H G := by
  refine ⟨ball_mem_H,?_⟩
  intro hp
  have hc : p ∈ Subgroup.closure (T S : Set (Perm G)) := by rwa [closure_T hg]
  let e : Tuple G 1 := ⟨fun _ => 1,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨a,ha,he⟩ := Sixteen.short_path (symmetric hs) e p hc
  have he' : a 1 = p 1 := DFunLike.congr_fun he 0
  have hap : a = p := by
    obtain ⟨x,hx⟩ := mem_H.mp (ball_mem_H ha)
    obtain ⟨y,hy⟩ := mem_H.mp hp
    rw [← hx,← hy,left_apply,left_apply,mul_one,mul_one] at he'
    rw [← hx,← hy,he']
  rw [hap,WordBall.label_card,Nat.descFactorial_one] at ha
  exact ha

theorem short (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (g : G) : g ∈ words S (Fintype.card G) :=
  left_mem_ball.mp ((ball_iff_H hs hg).mpr (left_mem_H g))

theorem short_regular (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (hp : p ∈ H G) :
    p ∈ WordBall.ball (T S) (Fintype.card G) := (ball_iff_H hs hg).mpr hp

end
end GroupGrowth

end

-- GroupWalkLower.lean
section

/-! # The regular walk of an arbitrary finite group

The walk is indexed by permutations of G but stays on the left
regular subgroup. This gives a denominator |G|, even when the full
permutation group is much larger than n!.
-/
namespace GroupGrowth
open Finset Equiv Real
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}
    {n r : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (hp : 0 < (T S).card)

theorem density_sum (j : ℕ) :
    ∑ x : G, Walk.density (symmetric hs) hp j (left x) = 1 := by
  let v := Walk.density (symmetric hs) hp j
  have h : ∑ p ∈ univ.image (left : G →* Perm G), v p = ∑ p, v p := by
    refine sum_subset (subset_univ _) ?_
    intro p _ h
    apply Walk.density_zero
    rw [← image_words]
    intro hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact h (mem_image_of_mem _ (mem_univ x))
  rw [sum_image (left_injective.injOn)] at h
  exact h.trans (Walk.density_mass _ _ _)

include hg in
theorem norm_gap (v : Walk.Space G) (y x : G) (hy : v (left y) = 0) :
    v (left x) ≤ Fintype.card G * √(2*(T S).card*(Walk.simple (symmetric hs) hp).energy v) := by
  let K := Walk.simple (symmetric hs) hp
  let B := √(2*(T S).card*K.energy v)
  have hb : 0 ≤ B := sqrt_nonneg _
  have hB : B^2 = 2*(T S).card*K.energy v :=
    sq_sqrt (mul_nonneg (by positivity) (K.nonneg v))
  have h1 : ‖Walk.regular (1 : Perm G) v - v‖ = 0 := by
    have h : Walk.regular 1 v = v := by ext; simp [Walk.regular_apply]
    rw [h,sub_self,norm_zero]
  have ha (p : Perm G) (h : p ∈ T S) : ‖Walk.regular p v - v‖ ≤ B :=
    le_of_sq_le_sq ((Walk.letter_square (symmetric hs) hp v ⟨p,h⟩).trans_eq hB.symm) hb
  have hxy : left x * (left y)⁻¹ ∈ H G :=
    (H G).mul_mem (left_mem_H _) ((H G).inv_mem (left_mem_H _))
  have hu := Walk.word_bound (fun g => ‖Walk.regular g v - v‖) hb h1
    (Walk.regular_subadd v) ha (short_regular hs hg hxy)
  have hh := (PiLp.norm_apply_le (Walk.regular (left x*(left y)⁻¹) v - v) (left x)).trans hu
  change ‖Walk.regular (left x*(left y)⁻¹) v (left x) - v (left x)‖ ≤ _ at hh
  rw [Walk.regular_apply,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,
    hy,zero_sub,norm_neg,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

include hg in
theorem slow_energy {j : ℕ} (hn : 2 ≤ n) (ht : n^10 ≤ r) (hc : S.card ≤ n^3)
    (hG : Fintype.card G ≤ n.factorial) (y : G) (hy : y ∉ words S j) :
    2*exp (-(r:ℝ)/2) < (Walk.simple (symmetric hs) hp).energy
      (Walk.density (symmetric hs) hp j) := by
  let K := Walk.simple (symmetric hs) hp
  let v := Walk.density (symmetric hs) hp j
  have hz : v (left y) = 0 :=
    Walk.density_zero _ _ _ _ (fun h => hy (left_mem_ball.mp h))
  have h := sum_le_sum (s := univ) fun x _ => norm_gap hs hg hp v y x hz
  unfold v at h
  rw [density_sum hs hp,sum_const,card_univ,nsmul_eq_mul] at h
  have hh := pow_le_pow_left₀ zero_le_one h 2
  rw [one_pow,mul_pow,mul_pow,sq_sqrt (mul_nonneg (by positivity) (K.nonneg v))] at hh
  have hlow : 1 ≤ (Fintype.card G:ℝ)^4 * 2 * (T S).card * K.energy v :=
    hh.trans_eq (by unfold K v; ring)
  have hu := Walk.factorial_budget hn ht (show (T S).card ≤ n^3 by rwa [card_T])
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (Fintype.card G:ℝ)^4 * 2 * (T S).card by positivity)
  exact (lt_of_le_of_lt (by gcongr) hu).trans_le hlow

end
end GroupGrowth

end

-- GroupBallDiameter.lean
section

/-! # Diameter and support in the left regular action -/
namespace GroupGrowth
open Finset Equiv
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}

/-- The least radius covering the group, with zero used when no radius works. -/
def diameter (S : Finset G) : ℕ := by
  classical
  exact if h : ∃ r, ∀ x : G, x ∈ words S r then Nat.find h else 0

theorem diameter_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    {r : ℕ} : diameter S ≤ r ↔ ∀ x : G, x ∈ words S r := by
  classical
  have he : ∃ r, ∀ x : G, x ∈ words S r := ⟨Fintype.card G,short hs hg⟩
  rw [diameter,dif_pos he]
  exact ⟨fun hr x => words_mono hr (Nat.find_spec he x),Nat.find_min' he⟩

theorem diameter_card (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    diameter S ≤ Fintype.card G := (diameter_le_iff hs hg).mpr (short hs hg)

theorem missed (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    {r : ℕ} (hd : r < diameter S) :
    ∃ p ∈ H G, p ∉ WordBall.ball (T S) r := by
  have hh := (diameter_le_iff hs hg).not.mp hd.not_ge
  obtain ⟨x,hx⟩ := not_forall.mp hh
  exact ⟨left x,left_mem_H x,mt left_mem_ball.mp hx⟩

theorem missed_pred (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    {r : ℕ} (hr : 0 < r) (hd : r ≤ diameter S) :
    ∃ p ∈ H G, p ∉ WordBall.ball (T S) (r-1) :=
  missed hs hg (by omega)

/-- Sum over the regular subgroup, avoiding the much larger ambient permutation group. -/
theorem regular_sum (v : Perm G → ℝ) (hz : ∀ p, v p ≠ 0 → p ∈ H G) :
    ∑ p, v p = ∑ x : G, v (left x) := by
  rw [← sum_image (s := univ) (f := v) (g := left) (fun _ _ _ _ he => left_injective he)]
  symm
  refine sum_subset (subset_univ _) fun p _ hp => ?_
  by_contra h
  obtain ⟨x,hx⟩ := mem_H.mp (hz _ h)
  exact hp (mem_image.mpr ⟨x,mem_univ _,hx⟩)

theorem regular_sum_le (v : Perm G → ℝ) (hz : ∀ p, v p ≠ 0 → p ∈ H G)
    {B : ℝ} (hb : ∀ p ∈ H G, v p ≤ B) :
    ∑ p, v p ≤ Fintype.card G * B := by
  rw [regular_sum v hz]
  have h := sum_le_sum (s := univ) fun x _ => hb (left x) (left_mem_H x)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using h

end
end GroupGrowth

end
