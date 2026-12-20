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

end Seventeen

namespace WordBall
open Seventeen Sixteen Real Equiv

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

noncomputable def totalCost (B H A : ℝ) : ℝ :=
  max (40*B) (max (11*B+A) (B+((23+2*(2*H+2))+(400+A))))

end Diameter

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

end Diameter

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

@[simp] theorem left_mem_ball : left g ∈ WordBall.ball (T S) W ↔ g ∈ words S W := by
  rw [← image_words]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rwa [← left_injective he]
  · exact mem_image_of_mem _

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

end
end GroupGrowth

end
