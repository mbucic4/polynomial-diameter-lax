import Lax998107.FixedPoints
import Lax998107.ShortLists
import Lax998107.Comparison
import Lax998107.Extension
import Lax998107.LastRange
import Lax998107Proofs.DiameterBatch077
import Lax998107Proofs.DiameterBatch070
import Lax998107Proofs.PolyShortLists
import Lax998107Proofs.Interface

open Equiv Lax998107
open scoped Classical
namespace Lax998107Proofs.Endgame
noncomputable section

open Lax998107Proofs.Interface

section Translation

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {U W k b : ℕ} {ρ : ℝ}

private theorem start_iff : Stage.Start S U ↔ PolyDiam.Start S U := by
  constructor
  · rintro ⟨hf, hu, ht, hl⟩
    exact ⟨frame_iff.mp hf, hu, ht, ready_iff.mp hl⟩
  · intro h
    exact ⟨frame_iff.mpr h.frame, h.pos, h.volume, ready_iff.mpr h.law⟩

private theorem at_iff : Stage.PreciseAt S W k ↔ PolyDiam.ExactAt S W k := by
  constructor
  · rintro ⟨p, hp, hw, hk⟩
    let q : Law.Prob V := ⟨p, hp.1, hp.2⟩
    exact ⟨q, (supported_iff (p := q)).mp hw, (precise_iff (p := q)).mp hk⟩
  · rintro ⟨q, hw, hk⟩
    exact ⟨q.w, ⟨q.nonneg, q.total⟩, (supported_iff (p := q)).mpr hw,
      (precise_iff (p := q)).mpr hk⟩

private theorem sparse_iff :
    Stage.Sparse S U W k b ρ ↔ PolyDiam.Sparse S U W k b ρ := by
  constructor
  · rintro ⟨h, hb, hl, hu, ht, hp, hg, hf⟩
    exact ⟨start_iff.mp h, hb, hl, hu, ht, at_iff.mp hp, hg, hf⟩
  · intro h
    exact ⟨start_iff.mpr h.toStart, h.budget, h.lower, h.upper, h.smallT,
      at_iff.mpr h.precision, h.growth, h.few⟩

private theorem test_iff {q : Law.Prob V} {E : Finset V} {m : ℕ} {δ : ℝ} :
    Lax998107.Comparison.TestBound q.w E b m δ ↔
      PolyDiam.Deferred.TestBound q E b m δ :=
  Iff.rfl

end Translation

set_option exponentiation.threshold 1024 in
private theorem rho_bound : PolyDiam.Short.rho ≤ (1 : ℝ)/1000 := by
  norm_num [PolyDiam.Short.rho]

/--
---
conclusion: Lax998107.FixedPoints.finish
assumptions:
---
Use the word with many fixed points to choose a centre for the
weighted averages. The resulting block estimate improves the tuple
law when growth is slow. Iterating gives coverage at polynomial cost.
-/
theorem many_fixed_points :
    ∃ (C : ℝ) (n₀ : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V]
      (S : Finset (Perm V)) (U R : ℕ),
      n₀ ≤ Fintype.card V → Stage.Start S U → U ≤ R → Stage.Many S R →
      Setup.Covers S (Setup.radius (Fintype.card V) R C) := by
  obtain ⟨n₀, h⟩ := PolyDiam.ManyStep.verified
  obtain ⟨C, hf⟩ := PolyDiam.many_finish h
  refine ⟨C, n₀, ?_⟩
  intro V _ _ S U R hn hu hr hm
  exact hf S U R hn (start_iff.mp hu) hr hm

/--
---
conclusion: Lax998107.ShortLists.lists
assumptions:
---
Count products of two elements commuting with a fixed word and
one conjugate of a second word. The resulting inequality bounds
the number of possible images on a common set of points.
-/
theorem restrict_images :
    ∃ (b n₀ : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ (1 : ℝ)/1000 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
        n₀ ≤ Fintype.card V → Stage.Sparse S U W k b ρ →
        ∃ (A : Finset (Perm V)) (E : Finset V), A ⊆ Setup.ball S W ∧
          ((Setup.ball S W).card : ℝ) ^ ((99 : ℝ)/100) ≤ A.card ∧
          (Fintype.card V : ℝ) ^ ((49 : ℝ)/100) ≤ E.card ∧
          ∀ y ∈ E, ((A.image fun a => a y).card : ℝ) ≤
            (Fintype.card V : ℝ) ^ (1 / (10 : ℝ)^180) := by
  refine ⟨PolyDiam.Short.powerBudget, 0, PolyDiam.Short.rho,
    PolyDiam.Short.rho_pos, rho_bound, ?_⟩
  intro V _ _ S U W k hn h
  exact PolyDiam.Short.list_step S U W k hn (sparse_iff.mp h)

/--
---
conclusion: Lax998107.Comparison.compare
assumptions:
---
Reserve auxiliary labels outside the first image set. Each missed
label forces one of the other images into that set. Sum the resulting
nonnegative terms and apply the precision estimate to each test.
-/
theorem compare_observations :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (p : Perm V → ℝ) (k : ℕ) (E : Finset V),
      let n := Fintype.card V
      Setup.IsLaw p → n₀ ≤ n → 100000000 ≤ Real.log n →
      Setup.mark n ≤ k → (k : ℝ) ≤ (n : ℝ)^((1 : ℝ)/10000) →
      Setup.Precise p k → (n : ℝ)^((49 : ℝ)/100) ≤ E.card →
      Lax998107.Comparison.TestBound p E (k/4) (k - k/4 + 4*(k/100000)) ((n : ℝ)^(-(k : ℝ)/100)) := by
  refine ⟨0, ?_⟩
  intro V _ _ p k E n law hn hL hk hu hp he
  let q : Law.Prob V := ⟨p, law.1, law.2⟩
  exact (test_iff (q := q)).mpr
    (PolyDiam.Switch.verified q k E hn hL hk hu ((precise_iff (p := q)).mp hp) he)

/--
---
conclusion: Lax998107.Extension.extend
assumptions:
  - Lax998107.ShortLists.lists
  - Lax998107.Comparison.compare
---
The lists limit the number of possible images on the observed
coordinates. The comparison lets us replace the second permutation
by a uniform one when estimating the remaining moment. Apply the
partial injection estimate and amplify to obtain the longer law.
-/
theorem extend_precision :
    ∃ (b M n₀ : ℕ) (ρ : ℝ), 0 < ρ ∧ 1 ≤ M ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
        n₀ ≤ Fintype.card V → Stage.Sparse S U W k b ρ →
        Stage.PreciseAt S (M*W) (k + k/100000) := by
  obtain ⟨b, n₀, ρ, hρ, hsmall, lists⟩ := Lax998107.ShortLists.lists
  obtain ⟨n₁, compare⟩ := Lax998107.Comparison.compare
  have hl : PolyDiam.ListStep b n₀ ρ := by
    intro V _ _ S U W k hn h
    exact lists V S U W k hn (sparse_iff.mpr h)
  have hc : PolyDiam.Deferred.Comparison n₁ := by
    intro V _ _ q k E n hn hL hk hu hp he
    exact (test_iff (q := q)).mp
      (compare V q.w k E ⟨q.nonneg, q.total⟩ hn hL hk hu
        ((precise_iff (p := q)).mpr hp) he)
  obtain ⟨d, he⟩ := PolyDiam.sparse_step hsmall hl hc
  refine ⟨b, 2 * PolyDiam.Deferred.copies, d, ρ, hρ, ?_, ?_⟩
  · unfold PolyDiam.Deferred.copies
    decide
  · intro V _ _ S U W k hn h
    exact at_iff.mpr (he S U W k hn (sparse_iff.mp h))

/--
---
conclusion: Lax998107.LastRange.finish
assumptions:
  - Lax998107.FixedPoints.finish
  - Lax998107.Extension.extend
---
Keep track of the sum of the logarithms of the volume exponent
and the tuple length. A continuing step pays for its radius increase
by a gain in one of the two summands. Their sum stays below twice
the logarithm of the degree. The fixed point case ends the iteration.
-/
theorem iterate :
    ∃ (D : ℝ) (n₀ : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V]
      (S : Finset (Perm V)) (U : ℕ),
      n₀ ≤ Fintype.card V → Stage.Start S U →
      Setup.Covers S (Setup.radius (Fintype.card V) U D) := by
  obtain ⟨C, n₁, many⟩ := Lax998107.FixedPoints.finish
  obtain ⟨b, M, n₀, ρ, hρ, hm, longer⟩ := Lax998107.Extension.extend
  have hf : PolyDiam.ManyFinish C n₁ := by
    intro V _ _ S U R hn hu hr hx
    exact many V S U R hn (start_iff.mpr hu) hr hx
  have hs : PolyDiam.SparseStep b M n₀ ρ := by
    intro V _ _ S U W k hn h
    exact at_iff.mp (longer V S U W k hn (sparse_iff.mpr h))
  refine ⟨(b : ℝ) + 2 + (2 * PolyDiam.price ρ M + max (1 + C) PolyDiam.exitCost),
    max n₀ n₁, ?_⟩
  intro V _ _ S U hn hu
  exact PolyDiam.last_range hρ hm hs hf S U hn (start_iff.mp hu)

theorem from_last : ∃ (D : ℝ) (n₀ : ℕ), PolyDiam.LastRange D n₀ := by
  obtain ⟨D, n₀, finish⟩ := Lax998107.LastRange.finish
  refine ⟨D, n₀, ?_⟩
  intro V _ _ S U hn hu
  exact finish V S U hn (start_iff.mpr hu)

end
end Lax998107Proofs.Endgame
