import Lax998107.Setup

/-!
---
title: Reducing support by commutators
type: proposition
---
Suppose a nonidentity word of length at most $R$ moves at most $51\%$
of the points. Then every even permutation is a word of length at most
$Rn^{400}$ in the prepared generators.
-/

namespace Lax998107.SmallSupport
open Equiv Real

axiom cover :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Setup.Prepared S → ∀ R : ℕ, 1 ≤ R → Setup.Small S R →
        Setup.Covers S (R * (Fintype.card V)^400)

end Lax998107.SmallSupport
