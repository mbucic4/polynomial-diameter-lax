import Lax998107Proofs.HexAfterRotation
import Lax998107Proofs.DiameterBatch056
import Lax998107Proofs.DiameterBatch060
import Lax998107Proofs.DiameterBatch059
import Lax998107Proofs.DiameterBatch045

namespace Lax998107Proofs

-- HexTwoEstimates.lean
section

/-! # Two sufficient estimates on tuples

All constants in the diameter assertion are existential. A growth
threshold is chosen once and then used throughout the induction. -/
namespace Hexagon
open Induct Start Real

theorem diameter_of_separation_and_prefix {A C c : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (s : Separation A C) (p : Prefix c) :
    GraphBound ∧ WordBound ∧ SymmetricGraphBound := by
  let H := max (exp (exp 100000)) (A+1)
  have hH : exp (exp 100000) ≤ H := le_max_left _ _
  have ha : A < H := lt_of_lt_of_le (by linarith : A < A+1) (le_max_right _ _)
  exact diameter_of_volume ((exp_pos _).trans_le hH)
    (volume_from_laws hH hc (le_trans (by norm_num) (cost_ge hC)) (initial s ha hC) p)

end Hexagon


end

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

theorem diameter_of_matrices {c : ℝ} (hc : 0 < c) (m : Matrices) (p : Induct.Prefix c) :
    GraphBound ∧ WordBound ∧ SymmetricGraphBound :=
  diameter_of_separation_and_prefix hc constant_ge (separation m) p

theorem diameter_from_section_four (m : Matrices) :
    GraphBound ∧ WordBound ∧ SymmetricGraphBound :=
  diameter_of_matrices HexPrefix.growth_pos m HexPrefix.verified

end Hexagon



end
