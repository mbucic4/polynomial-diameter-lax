import Lax998107.Stage

/-!
---
title: Iteration at polynomial cost
type: proposition
---
Suppose $B_U$ has the volume and the law required at the beginning
of the last range. Then $B_{\lfloor U n^D\rfloor}$ contains every even
permutation. Both $D$ and the threshold on $n$ are absolute.
-/

open Equiv
open scoped Classical
noncomputable section
namespace Lax998107.LastRange

axiom finish :
    ∃ (D : ℝ) (n₀ : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V]
      (S : Finset (Perm V)) (U : ℕ),
      n₀ ≤ Fintype.card V → Stage.Start S U →
      Setup.Covers S (Setup.radius (Fintype.card V) U D)

end Lax998107.LastRange
end
