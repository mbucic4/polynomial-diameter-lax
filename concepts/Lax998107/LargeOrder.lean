import Lax998107.Setup

/-!
---
title: Routing tuples from a large order
type: proposition
---
Suppose $B_R$ contains a permutation of order greater than $n^2$.
For fixed $C>0$ and sufficiently large $n$, a polynomial increase
of the radius either yields a nonidentity permutation moving at most
$0.51n$ points or allows us to send any ordered $\lceil C\log n\rceil$-tuple
of distinct points to any other such tuple.
-/

namespace Lax998107.LargeOrder
open Equiv Real

axiom routes :
    ∀ C : ℝ, 0 < C → ∃ j d : ℕ,
      ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
        let n := Fintype.card X
        d ≤ n → Setup.Prepared S → ∀ R : ℕ, 1 ≤ R →
          ∀ g ∈ Setup.ball S R, n^2 < orderOf g →
            Setup.Small S (R*n^j) ∨
              ∀ x y : Setup.Tuple X ⌈C*log n⌉₊, ∃ a ∈ Setup.ball S (R*n^j),
                Setup.onTuple ⌈C*log n⌉₊ a x = y

end Lax998107.LargeOrder
