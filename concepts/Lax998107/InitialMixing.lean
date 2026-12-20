import Lax998107.Setup

/-!
---
title: Mixing on logarithmic tuples
type: proposition
---
Write $T(R)=\log_n|B_R|$. In a nine-transitive action satisfying the
size hypotheses of the frame, suppose $T(R)\ge H\log n$ for some
$H>10^{66}$. We can increase the radius from $R$ to at most $R n^A$
for an absolute $A$ and obtain one of two outcomes.

Either a nonidentity word moves at most $0.51n$ points, or a symmetric
probability law on the new ball mixes every ordered tuple of the
initial length, a fixed multiple of $\log n$ rounded up.
-/

namespace Lax998107.InitialMixing
open Equiv Real

axiom start :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ H : ℝ, 10^66 < H →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
        let n := Fintype.card V
        Setup.Frame S → ∀ R : ℕ, 1 ≤ R → H * log n ≤ Setup.exponent S R →
          ∃ W : ℕ, R ≤ W ∧ log W ≤ log R + A * log n ∧
            (Setup.Small S W ∨ Setup.Ready S W (Setup.base n))

end Lax998107.InitialMixing
