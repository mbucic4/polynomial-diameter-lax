import Lax998107Proofs.PolySpecification
import Lax998107Proofs.PolyComplete

namespace Lax998107Proofs

/-!
# Verification against the statement and metric in the manuscript

The two specifications are defined using only Mathlib.
We also check that the connected graph condition agrees with coverage
by signed words at every radius, allowing arbitrary generating sets.
-/

theorem verified_polynomial_diameter : PolynomialSpecification.claim :=
  PolyDiam.polynomial_diameter

namespace PolyPaper
open SimpleGraph Real

section Metric

variable {G : Type*} [Group G] {S : Set G} {x y : G}

/-- Products of at most R factors from S and its inverses. -/
def wordBall (S : Set G) (R : ℕ) : Set G :=
  {g | ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ R ∧ w.prod = g}

/-- Read a walk as a list of signed generators, in order. -/
private theorem from_walk (p : (mulCayley S).Walk x y) :
    x⁻¹ * y ∈ wordBall S p.length := by
  induction p with
  | nil => exact ⟨[], by simp, le_rfl, by simp⟩
  | @cons x z y h p ih =>
    obtain ⟨w, hw, hl, hp⟩ := ih
    refine ⟨(x⁻¹ * z) :: w, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa only [mul_inv_rev, inv_inv] using ((mulCayley_adj S x z).mp h).2
      · exact hw a ha
    · rw [Walk.length_cons, List.length_cons]
      exact Nat.succ_le_succ hl
    · rw [List.prod_cons, hp, mul_assoc, mul_inv_cancel_left]

/-- A factor equal to the identity can be skipped. -/
private theorem from_word (w : List G) (hw : ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S)
    (hp : w.prod = x⁻¹ * y) :
    (mulCayley S).edist x y ≤ w.length := by
  induction w generalizing x with
  | nil =>
    have he : x = y := inv_mul_eq_one.mp hp.symm
    simp [he]
  | cons a w ih =>
    have step : (mulCayley S).edist x (x * a) ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      refine or_iff_not_imp_right.mpr fun h => (mulCayley_adj S _ _).mpr ⟨h, ?_⟩
      rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact hw a List.mem_cons_self
    have tail : w.prod = (x * a)⁻¹ * y := by
      rw [mul_inv_rev, mul_assoc, ← hp, List.prod_cons, inv_mul_cancel_left]
    refine (SimpleGraph.edist_triangle (v := x * a)).trans ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (w.length : ℕ∞)]
    exact add_le_add step (ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) tail)

/-- The graph bound and coverage by words agree at every integer radius.
Connectivity prevents a disconnected graph of natural diameter zero
from satisfying the bound vacuously. -/
theorem covers_iff [Finite G] (S : Set G) (R : ℕ) :
    wordBall S R = Set.univ ↔
      (mulCayley S).Connected ∧ (mulCayley S).diam ≤ R := by
  constructor
  · intro h
    have he : (mulCayley S).ediam ≤ R := by
      refine ediam_le_of_edist_le fun u v => ?_
      have hm : u⁻¹ * v ∈ wordBall S R := by rw [h]; exact Set.mem_univ _
      obtain ⟨w, hw, hl, hp⟩ := hm
      exact (from_word w hw hp).trans (Nat.cast_le.mpr hl)
    refine ⟨connected_of_ediam_ne_top (he.trans_lt (ENat.natCast_lt_top _)).ne, ?_⟩
    simpa only [SimpleGraph.diam, ENat.toNat_natCast] using ENat.toNat_le_toNat he (by simp)
  · rintro ⟨hc, hd⟩
    have he : (mulCayley S).ediam ≤ R := by
      rw [← ENat.natCast_toNat_eq_self.mpr (connected_iff_ediam_ne_top.mp hc)]
      exact Nat.cast_le.mpr hd
    apply Set.eq_univ_of_forall
    intro g
    have hs : (mulCayley S).edist 1 g ≤ R := edist_le_ediam.trans he
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (hs.trans_lt (ENat.natCast_lt_top _)).ne
    have hl : p.length ≤ R := Nat.cast_le.mp (hp.trans_le hs)
    obtain ⟨w, hw, hwlen, hx⟩ := from_walk p
    exact ⟨w, hw, hwlen.trans hl, by simpa only [inv_one, one_mul] using hx⟩

/-- The graph diameter is the least radius from the introduction. -/
theorem least_radius [Finite G] (S : Set G) (hc : (mulCayley S).Connected) :
    IsLeast {R : ℕ | wordBall S R = Set.univ} (mulCayley S).diam :=
  ⟨(covers_iff S _).mpr ⟨hc, le_rfl⟩, fun R hR => ((covers_iff S R).mp hR).2⟩

end Metric

/-- The least radius formulation on page 1, also for the symmetric group. -/
theorem theorem_one :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        ∃ D : ℕ, IsLeast {R : ℕ | wordBall S R = Set.univ} D ∧
          (D : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        ∃ D : ℕ, IsLeast {R : ℕ | wordBall S R = Set.univ} D ∧
          (D : ℝ) ≤ (n : ℝ) ^ C) := by
  obtain ⟨C, hC, h⟩ := verified_polynomial_diameter
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨ha, hs⟩ := h n hn
  constructor
  · intro S hS
    exact ⟨_, least_radius S (ha S hS).1, (ha S hS).2⟩
  · intro S hS
    exact ⟨_, least_radius S (hs S hS).1, (hs S hS).2⟩

private theorem round_up {G : Type*} [Group G] [Finite G] {S : Set G}
    {n : ℕ} {C : ℝ} (hn : 3 ≤ n) (h : (mulCayley S).Connected ∧
    ((mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) :
    ∀ g, ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      w.length ≤ n ^ ⌈C⌉₊ ∧ w.prod = g := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb := h.2.trans (Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil C))
  rw [Real.rpow_natCast] at hb
  have hD : (mulCayley S).diam ≤ n ^ ⌈C⌉₊ := by exact_mod_cast hb
  intro g
  change g ∈ wordBall S (n ^ ⌈C⌉₊)
  rw [(covers_iff S _).mpr ⟨h.1, hD⟩]
  exact Set.mem_univ _

private theorem to_graph {G : Type*} [Group G] [Finite G] {S : Set G}
    {n d : ℕ} (h : ∀ g, ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
    w.length ≤ n ^ d ∧ w.prod = g) :
    (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ (d : ℝ) := by
  have hall : wordBall S (n ^ d) = Set.univ := Set.eq_univ_of_forall h
  obtain ⟨hc, hd⟩ := (covers_iff S _).mp hall
  refine ⟨hc, ?_⟩
  rw [Real.rpow_natCast]
  exact_mod_cast hd

/-- Equivalence of the two specifications, independently of the diameter proof. -/
theorem specifications_agree :
    PolynomialSpecification.claim ↔ PolynomialSpecification.signedWords := by
  constructor
  · rintro ⟨C, hC, h⟩
    have hp : (0 : ℝ) < ⌈C⌉₊ := hC.trans_le (Nat.le_ceil C)
    refine ⟨⌈C⌉₊, by exact_mod_cast hp, fun n hn => ?_⟩
    obtain ⟨ha, hs⟩ := h n hn
    exact ⟨fun S hS => round_up hn (ha S hS), fun S hS => round_up hn (hs S hS)⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d, by exact_mod_cast hd, fun n hn => ?_⟩
    obtain ⟨ha, hs⟩ := h n hn
    exact ⟨fun S hS => to_graph (ha S hS), fun S hS => to_graph (hs S hS)⟩

end PolyPaper

theorem verified_signed_words : PolynomialSpecification.signedWords :=
  PolyPaper.specifications_agree.mp verified_polynomial_diameter
