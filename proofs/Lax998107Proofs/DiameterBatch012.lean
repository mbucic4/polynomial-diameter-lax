import Lax998107Proofs.DiameterBatch011

namespace Lax998107Proofs

-- Bonus.lean
section

/-!
# Paying for a recursive call by passing a threshold

The two jumps are disjoint increments of one bounded function. A small
child needs only the first increment. A larger child takes the parent
past the second threshold, even if it began in the middle range.
-/

namespace Sixteen
open Real

noncomputable def bonus (n : ℕ) (A T : ℝ) : ℝ :=
  let L := Real.log n
  (if T < 4*(⌈L^4⌉₊:ℝ) then 0 else
    if T < (n:ℝ)^((1:ℝ)/10000) then 25/100000 else 9996/10000) * A * L * Real.log L


end Sixteen


end

-- Budget.lean
section

/-! # The logarithmic budget for a recursive call -/

namespace Sixteen

noncomputable def allowance (n : ℕ) (A C T d : ℝ) : ℝ :=
  let L := Real.log n
  C*L*Real.log L + fuel L T d + bonus n A T

end Sixteen


end

-- ChildStep.lean
section

/-! # Lifting a diameter bound from a smaller permutation action -/

namespace Sixteen
open WordBall Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def Target (S : Finset (Equiv.Perm V)) (R : ℕ) (A : ℝ) : Prop :=
  ∃ X : ℕ, 1 ≤ X ∧
    Real.log X ≤ Real.log R + A * Real.log (Fintype.card V) * Real.log (Real.log (Fintype.card V)) ∧
    ∀ g ∈ alternatingGroup V, g ∈ ball S X

end Sixteen


end

-- GrowthIteration.lean
section

/-!
# Iteration by a maximal admissible radius

The invariant bounds the logarithm of the radius in terms of the *current*
ball and the tuple length of the law retained there. The bound is uniform
even if several applications of Proposition 9 intervene between growth steps.
-/
namespace Sixteen
open WordBall Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The initial law needed before the growth argument can start. -/
def Start (S : Finset (Equiv.Perm V)) (R : ℕ) (C : ℝ) : Prop :=
  let L := Real.log (Fintype.card V)
  ∃ W D : ℕ, R ≤ W ∧ Real.log W ≤ Real.log R + C*L*Real.log L ∧
    1 ≤ D ∧ (100/alpha)*L ≤ D ∧ D ≤ Fintype.card V ∧ Ready S W D

def Admissible (S : Finset (Equiv.Perm V)) (R : ℕ) (A C : ℝ) (W : ℕ) : Prop :=
  let n := Fintype.card V
  R ≤ W ∧ ∃ D : ℕ, 1 ≤ D ∧ (100/alpha)*Real.log n ≤ D ∧ D ≤ n ∧ Ready S W D ∧
    Real.log W ≤ Real.log R + allowance n A C (exponent S W) D

variable {S : Finset (Equiv.Perm V)} {R : ℕ} {A C H : ℝ}

end
end Sixteen

end

-- DegreeInduction.lean
section

/-! Strong induction on the degree, allowing the initial mixing argument
itself to end by producing a small-support word. -/
namespace Sixteen
open Finset WordBall
universe u

def Entry {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
    (R : ℕ) (C : ℝ) : Prop :=
  Start S R C ∨ ∃ W : ℕ, 1 ≤ W ∧
    Real.log W ≤ Real.log R + C*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)) ∧
    ¬ NoSmall S W

end Sixteen

end

-- BootstrapNums.lean
section

/-! # The size and cost of the initial mixing step -/

namespace Sixteen
open WordBall Real

theorem start_degree (n : ℕ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) :
    let L := Real.log n
    let D := ⌈(100/alpha)*L⌉₊
    6 ≤ D ∧ D ≤ n ∧ (D:ℝ) ≤ L^3 ∧ (D:ℝ) ≤ 10^21*L := by
  intro L D
  change 100000000 ≤ L at hL
  change 100000 ≤ log L at hll
  have hn : 0 < (n:ℝ) := by
    have hl : 0 < log n := by change 0 < L; linarith only [hL]
    by_contra! hh
    exact hl.not_ge (log_nonpos (Nat.cast_nonneg n) (hh.trans zero_le_one))
  have hL0 : 0 < L := by linarith only [hL]
  have hbig : (10:ℝ)^21 ≤ L := calc
    _ ≤ (1000:ℝ)^10 := by norm_num
    _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
    _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL0).mp hll
  have ha : (100/alpha:ℝ) = 10^19 := by norm_num [alpha,eta]
  have hl : (100/alpha)*L ≤ (D:ℝ) := Nat.le_ceil _
  have hu : (D:ℝ) < (100/alpha)*L+1 := Nat.ceil_lt_add_one (by rw [ha]; positivity)
  rw [ha] at hl hu
  have hD : (D:ℝ) ≤ 10^21*L := by linarith only [hu,hL]
  have hD3 : (D:ℝ) ≤ L^3 := calc
    _ ≤ 10^21*L := hD
    _ ≤ L*L := mul_le_mul_of_nonneg_right hbig hL0.le
    _ = L^2 := (sq _).symm
    _ ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  refine ⟨?_,?_,hD3,hD⟩
  · exact_mod_cast (show (6:ℝ) ≤ D by linarith only [hl,hL])
  · have hlog := log_le_sub_one_of_pos (show 0 < L/4 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hlog
    apply (Nat.cast_le (α := ℝ)).mp
    refine hD3.trans ((log_le_log_iff (by positivity) hn).mp ?_)
    rw [log_pow,Nat.cast_ofNat]
    change 3*log L ≤ L
    linarith only [hlog,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]


end Sixteen


end
