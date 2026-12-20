import Lax998107.Stage

/-!
---
title: A word fixing many points gives coverage
type: proposition
---
Suppose we are in the last range at radius $U$. If a nonidentity
word of length at most $R\geq U$ fixes at least $n^{1-10^{-160}}$
points, then every even permutation is a word of length at most
$Rn^C$. The constant $C$ and the threshold on $n$ are absolute.
-/

open Equiv
open scoped Classical
noncomputable section
namespace Lax998107.FixedPoints

axiom finish :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V]
      (S : Finset (Perm V)) (U R : ℕ),
      n₀ ≤ Fintype.card V → Stage.Start S U → U ≤ R → Stage.Many S R →
      Setup.Covers S (Setup.radius (Fintype.card V) R C)

end Lax998107.FixedPoints
end
