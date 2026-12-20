import Lax998107.Stage

/-!
---
title: Short lists of possible images
type: lemma
---
There are fixed parameters for which the sparse case gives a family
$A\subseteq B_W$ of size at least $|B_W|^{0.99}$ and a set $E$ of
at least $n^{0.49}$ points. For every $y\in E$, the images $a(y)$
as $a$ runs over $A$ lie in a list of size at most $n^{10^{-180}}$.
The same family $A$ works simultaneously at every point of $E$.
-/

open Equiv
open scoped Classical
noncomputable section
namespace Lax998107.ShortLists

axiom lists :
    ∃ (b n₀ : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ (1 : ℝ)/1000 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
        n₀ ≤ Fintype.card V → Stage.Sparse S U W k b ρ →
        ∃ (A : Finset (Perm V)) (E : Finset V), A ⊆ Setup.ball S W ∧
          ((Setup.ball S W).card : ℝ) ^ ((99 : ℝ)/100) ≤ A.card ∧
          (Fintype.card V : ℝ) ^ ((49 : ℝ)/100) ≤ E.card ∧
          ∀ y ∈ E, ((A.image fun a => a y).card : ℝ) ≤
            (Fintype.card V : ℝ) ^ (1 / (10 : ℝ)^180)

end Lax998107.ShortLists
end
