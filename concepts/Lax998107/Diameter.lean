import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
---
title: Polynomial diameter of alternating and symmetric groups
type: theorem
---
There is an absolute constant $C>0$ such that for every $n\ge3$,
every $G\in\{A_n,S_n\}$ and every generating set $S$ of $G$, the
undirected Cayley graph is connected and
$$\operatorname{diam}(G,S)\le n^C.$$
The same $C$ works for both families. The generating set may be
arbitrary, since the graph allows each generator in either direction.
-/

namespace Lax998107.Diameter

axiom bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C)

end Lax998107.Diameter
