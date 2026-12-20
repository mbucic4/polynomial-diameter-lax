import Lax998107.Setup

/-!
---
title: The last range of the iteration
type: definition
---
Write $B_W$ for the word ball, $n$ for the degree and
$T(W)=\log |B_W|/\log n$. At the starting radius $U$ we have
$T(U)\geq 4m$ and an accurate law on $m=\lceil(\log n)^4\rceil$
points. We retain this law as the current radius $W$ increases.

The two quantities we track are $T(W)$ and the length $k$ up to
which some law on $B_W$ has pointwise relative error at most
$n^{-100k}$. A word has many fixed points if it is nontrivial and
fixes at least $n^{1-10^{-160}}$ points.

The sparse case arises when $W\geq Un^b$, both quantities are at
most $n^{1/10000}$, the ball grows slowly up to radius $30W$ and
there is still no such word. The parameters $b$ and $\rho$ specify
the initial cost and the threshold for growth.
-/

open Equiv
open scoped Classical
noncomputable section
namespace Lax998107.Stage

variable {V : Type} [Fintype V] [DecidableEq V]

def Start (S : Finset (Perm V)) (U : ℕ) : Prop :=
  Setup.Frame S ∧ 1 ≤ U ∧
    4 * (Setup.mark (Fintype.card V) : ℝ) ≤ Setup.exponent S U ∧
    Setup.Ready S U (Setup.mark (Fintype.card V))

def Many (S : Finset (Perm V)) (R : ℕ) : Prop :=
  ∃ g ∈ Setup.ball S R, g ≠ 1 ∧
    (Fintype.card V : ℝ) ^ (1 - (1 : ℝ) / 10^160) ≤
      ((Finset.univ.filter fun x => g x = x).card : ℝ)

def PreciseAt (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Perm V → ℝ, Setup.IsLaw p ∧ Setup.Supported p S W ∧ Setup.Precise p k

def Sparse (S : Finset (Perm V)) (U W k b : ℕ) (ρ : ℝ) : Prop :=
  let n := Fintype.card V
  Start S U ∧ U * n^b ≤ W ∧
    Setup.mark n ≤ k ∧ (k : ℝ) ≤ (n : ℝ)^((1 : ℝ)/10000) ∧
    Setup.exponent S W ≤ (n : ℝ)^((1 : ℝ)/10000) ∧
    PreciseAt S W k ∧
    ((Setup.ball S (30*W)).card : ℝ) ≤ ((Setup.ball S W).card : ℝ) ^ (1+ρ) ∧
    ¬ Many S (30*W)

end Lax998107.Stage
end
