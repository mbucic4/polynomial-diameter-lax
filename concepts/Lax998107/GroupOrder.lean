import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
---
title: A polylogarithmic bound in the group order
type: corollary
---
In terms of $|G|$, one absolute $C>0$ gives
$$\operatorname{diam}(G,S)\le(\log |G|)^C$$
for all generating sets of $A_n$ and $S_n$ in every degree $n\ge3$.
Here the logarithm is natural.
-/

namespace Lax998107.GroupOrder

axiom bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (alternatingGroup (Fin n)) : ℝ)) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (Equiv.Perm (Fin n)) : ℝ)) ^ C)

end Lax998107.GroupOrder
