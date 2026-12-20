import Lax998107Proofs.DiameterBatch011
import Lax998107Proofs.DiameterBatch012
import Lax998107Proofs.BootstrapMix

namespace Lax998107Proofs

-- SmallFinish.lean
section

/-! The small-support input from Proposition 3. -/
namespace Sixteen
open WordBall Finset
universe u

def SmallSupportBound (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W : ℕ, 1 ≤ W → ∀ a ∈ ball S W, a ≠ 1 →
      100 * (univ.filter (fun v => a v ≠ v)).card ≤ 51 * Fintype.card V →
      ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^M)

variable {n₀ M : ℕ} {H : ℝ}

end Sixteen

end

-- InitialLaw.lean
section

/-!
# From six points to the first accurate law

We use the one-point increase of Proposition 5 as an explicit input.
At every step the original exponent lower bound still applies. Finding a
small-support word early is an alternative to completing the iteration.
-/
namespace Sixteen
open WordBall Law LowDegree
universe u

/-- Proposition 5 in logarithmic notation. NoSmall S (2*W) tests B_(4W). -/
def OneMorePoint (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W k : ℕ, 1 ≤ W → 6 ≤ k → (k:ℝ) ≤ Real.log (Fintype.card V)^3 →
      (k:ℝ) + M*Real.log (Fintype.card V) ≤ exponent S W →
      Mix S W k → NoSmall S (2*W) →
      Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1)

variable {n₀ M : ℕ} {H : ℝ}
    {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {R : ℕ}

end Sixteen

end
