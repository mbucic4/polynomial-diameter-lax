import Lax998107Proofs.HexAfterRotation
import Lax998107Proofs.DiameterBatch056
import Lax998107Proofs.DiameterBatch060
import Lax998107Proofs.DiameterBatch059
import Lax998107Proofs.DiameterBatch045

namespace Lax998107Proofs

-- HexMatrixGoal.lean
section

/-! # From the matrix estimates to the initial expansion law -/
namespace Hexagon
open Law LowDegree Start Observe Real

def Matrices : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (σ ξ ν : Prob V) (E : Finset (Tuple V (r+3+2))) (δ : ℝ),
    Start.Cut σ ξ ν E (δ^10) → RawInput E δ σ ξ ν →
      ∃ (a b : ℝ) (G K : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V),
        MatrixInput ν (density E) a b G K H

theorem separation (hm : Matrices) : Separation ((10:ℝ)^66) constant := by
  intro V _ _ k n L hn hl hll hk hu
  obtain ⟨r,rfl⟩ : ∃ r, k = r+3+1 := ⟨k-4,by omega⟩
  intro σ ξ ν E cut
  obtain ⟨reg,S,t,h⟩ := Batch.make_set hn hl hll hk hu cut
  rw [tolerance_eq] at cut
  have D := raw_input hn hl hll hk hu rfl reg
  obtain ⟨a,b,G,K,H,hdata⟩ := hm σ ξ ν E _ cut D
  obtain ⟨_,hr,_,hr'⟩ := allowance hn hl hll hk hu
  have hl' : 100000000 ≤ log (Fintype.card V) := hl
  refine relation_atom S hdata D.degree (by linarith only [hl']) (by have := D.room; omega)
    cut.close cut.separate h.h₁ h.θ₀ h.scale h.h₂ h.size h.mean h.low h.high h.labels ?_
  change (((r+3+1:ℕ):ℝ)) ≤ 10^21*log (Fintype.card V) at hr'
  push_cast at hr'
  linarith only [hr',hl']

end Hexagon


end
