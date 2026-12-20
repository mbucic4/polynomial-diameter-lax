import Lax998107.Stage

/-!
---
title: Precision on longer tuples
type: proposition
---
In the sparse case there is a law on $B_{MW}$ that is precise
through $k+\lfloor k/100000\rfloor$. The factor $M$ in radius is
absolute. Thus when the ball grows too slowly and no word fixes many
points, we can increase the number of points whose images are
controlled.
-/

open Equiv
open scoped Classical
noncomputable section
namespace Lax998107.Extension

axiom extend :
    ∃ (b M n₀ : ℕ) (ρ : ℝ), 0 < ρ ∧ 1 ≤ M ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
        n₀ ≤ Fintype.card V → Stage.Sparse S U W k b ρ →
        Stage.PreciseAt S (M*W) (k + k/100000)

end Lax998107.Extension
end
