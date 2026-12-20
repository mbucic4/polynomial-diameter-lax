import Lax998107.Setup

/-!
---
title: From volume to diameter
type: proposition
---
There are absolute constants $H>0$ and $A\ge 0$ with the following
property. For a prepared generating set on $n$ points, if
$\log_n|B_R|\ge H\log n$ at some radius $R\ge1$, then the ball of
radius $\lfloor R n^A\rfloor$ contains every even permutation.

Thus a single lower bound on the size of a word ball suffices. The
cost of going from that ball to the entire group is a polynomial
factor independent of the degree and the generators.
-/

namespace Lax998107.Volume
open Equiv Real

axiom cover :
    ∃ H A : ℝ, 0 < H ∧ 0 ≤ A ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
        let n := Fintype.card V
        Setup.Prepared S → ∀ R : ℕ, 1 ≤ R → H * log n ≤ Setup.exponent S R →
          Setup.Covers S (Setup.radius n R A)

end Lax998107.Volume
