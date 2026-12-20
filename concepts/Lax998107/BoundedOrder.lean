import Lax998107.Setup

/-!
---
title: Growth when orders are bounded
type: proposition
---
Fix $H>0$. For all sufficiently large $n$ there is a polynomial
scale $R=n^b$, with $b$ depending only on $H$, at which the following
holds. Suppose $B_{R^{40}}$ misses an even permutation. If every
element of $B_R$ has order at most $n^2$, then
$\log |B_R|\ge H(\log n)^2$.
-/

namespace Lax998107.BoundedOrder
open Equiv Real

axiom growth :
    ∀ H : ℝ, 0 < H → ∃ b n₀ : ℕ, 1 ≤ b ∧
      ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
        let n := Fintype.card X
        n₀ ≤ n → Setup.Prepared S → ¬ Setup.Covers S ((n^b)^40) →
          (∀ g ∈ Setup.ball S (n^b), orderOf g ≤ n^2) →
            H * (log n)^2 ≤ log (Setup.ball S (n^b)).card

end Lax998107.BoundedOrder
