import Lax998107Proofs.HexProject
import Lax998107Proofs.HexConclusion

namespace Lax998107Proofs

-- HexSlice.lean
section

/-! # A geometric sufficient condition for the remaining rank drop -/
namespace Hexagon
open RotationWord Module Real

/-- It suffices to find a proper compression with small energy loss.
All bounds on words in the smaller law follow from the letter estimates. -/
def Slice : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P d : ℕ} {u h : ℝ} (A : Action J E) (w : J → ℝ),
    100000000 ≤ log n → P = n^100000000000 → u = (n:ℝ)^1000000000 →
    1 ≤ d → 1/log n ≤ h → (d:ℝ) ≤ 2/h → Stage A w n P d u h → Middle A n P →
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Cut A U B (1/(P:ℝ)^1200) ∧
        (∑ a, w a * ‖A.step a‖^2) ≤ (∑ a, w a * ‖B.step a‖^2) + h/10

theorem drop_of_slice (cut : Slice) : RankDrop := by
  intro J E _ _ _ _ n P d u h A w hL he hu h₁ hh hd s hm
  obtain ⟨U,ht,B,c,hv⟩ := cut A w hL he hu h₁ hh hd s hm
  have b := inner_budget ((by decide : 100 ≤ 100000000).trans (Five.n_of_log _ hL)) he hu
  exact ⟨U,ht,B,s.reduce b (by linarith only [hL]) hh hd ht c hv⟩

theorem diameter_of_slice {H A : ℝ} {E e d₁ d₂ : ℕ}
    (hp : 0 < H) (volume : Volume H A d₁)
    (cycles : HexOrder.CycleInput (2*H+2) E e d₂)
    (cut : Slice) : GraphBound ∧ WordBound ∧ SymmetricGraphBound :=
  conditional_diameter hp volume cycles (drop_of_slice cut)

end Hexagon


end

-- HexUnified.lean
section

/-! # One constant for the diameter and word bounds

The maximum of the three constants works simultaneously in all
degrees. The logarithmic factors are positive already at degree three.
-/
namespace Hexagon

lemma iterated_log_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (2 + Real.log (Real.log n)) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 < Real.log n :=
    (Real.lt_log_iff_exp_lt (by linarith only [hn'] : (0:ℝ) < n)).mpr
      (Real.exp_one_lt_three.trans_le hn')
  exact Real.log_pos (by linarith only [Real.log_pos hl])

/-- One absolute constant bounds the diameter for both groups, and
also bounds the length of words in a generating set of the alternating
group and its inverses. The three input estimates may use different
constants. -/
theorem unify
    (h :
      (∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 3 ≤ n →
        ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
          (SimpleGraph.mulCayley S).Connected ∧
          ((SimpleGraph.mulCayley S).diam : ℝ) ≤
            Real.exp (A * Real.log n * Real.log (2 + Real.log (Real.log n)))) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 3 ≤ n →
        ∀ S : Finset (Equiv.Perm (Fin n)),
          Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
        ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ Real.exp (B * Real.log n * Real.log (2 + Real.log (Real.log n))) ∧
          w.prod = g) ∧
      (∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 3 ≤ n →
        ∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
          (SimpleGraph.mulCayley S).Connected ∧
          ((SimpleGraph.mulCayley S).diam : ℝ) ≤
            Real.exp (D * Real.log n * Real.log (2 + Real.log (Real.log n))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n)))) ∧
      (∀ S : Finset (Equiv.Perm (Fin n)),
        Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
        ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))) ∧
          w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n)))) := by
  obtain ⟨⟨A,hA,hg⟩,⟨B,_,hw⟩,⟨D,_,hs⟩⟩ := h
  let C := max A (max B D)
  have h₁ : A ≤ C := le_max_left _ _
  have h₂ : B ≤ C := (le_max_left B D).trans (le_max_right _ _)
  have h₃ : D ≤ C := (le_max_right B D).trans (le_max_right _ _)
  refine ⟨C,hA.trans_le h₁,fun n hn => ?_⟩
  have hl : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have grow {c : ℝ} (hc : c ≤ C) :
      Real.exp (c * Real.log n * Real.log (2 + Real.log (Real.log n))) ≤
        Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl)
      (iterated_log_pos hn).le)
  refine ⟨?_,?_,?_⟩
  · intro S hS
    obtain ⟨hconn,hd⟩ := hg n hn S hS
    exact ⟨hconn,hd.trans (grow h₁)⟩
  · intro S hS g hg
    obtain ⟨w,hletters,hlen,hprod⟩ := hw n hn S hS g hg
    exact ⟨w,hletters,hlen.trans (grow h₂),hprod⟩
  · intro S hS
    obtain ⟨hconn,hd⟩ := hs n hn S hS
    exact ⟨hconn,hd.trans (grow h₃)⟩

end Hexagon

end
