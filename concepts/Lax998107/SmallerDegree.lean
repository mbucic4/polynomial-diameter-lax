import Lax998107.Setup

/-!
---
title: Growth or a smaller action
type: proposition
---
In the frame, assume the initial tuple law is available at radius $W$
and $\log_n|B_W|\ge H\log n$ with $H\ge 10^{30}$. At a radius
$R$ between $W$ and $W n^{10^{28}}$, one of three things happens.

* A nonidentity word moves at most $0.51n$ points.
* The volume exponent reaches $4\lceil(\log n)^4\rceil$.
* There is a nine-transitive action of degree $m$ with
  $(\log n)^{19}\le m\le n^{999/1000}$. Its radius-one ball already
  meets the volume hypothesis. Covering its alternating group at
  radius $r$ forces $2|B_{2Rr}|\ge m!$ in the original action.
-/

namespace Lax998107.SmallerDegree
open Equiv Real

axiom split :
    ∀ H : ℝ, 10^30 ≤ H →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
        let n := Fintype.card V
        Setup.Frame S → ∀ W : ℕ, 1 ≤ W → H * log n ≤ Setup.exponent S W →
          Setup.Ready S W (Setup.base n) →
          ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^28 * log n ∧
            (Setup.Small S R ∨ 4 * (Setup.mark n : ℝ) ≤ Setup.exponent S R ∨
              Setup.Child S R H (19 * log (log n)))

end Lax998107.SmallerDegree
