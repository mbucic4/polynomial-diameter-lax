import Lax998107.Setup
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
---
title: A uniform word bound for the alternating group
type: proposition
---
For one absolute $C>0$, every even permutation of a set of $n\ge3$
points has a word of length at most $\lfloor n^C\rfloor$ over any
generating set of the alternating group and its inverses.
-/

namespace Lax998107.WordBound
open Equiv Real
open scoped Pointwise

axiom cover :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
        Setup.Covers (S ∪ S⁻¹) ⌊(Fintype.card V : ℝ)^C⌋₊

end Lax998107.WordBound
