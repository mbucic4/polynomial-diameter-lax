import Lax998107.InitialMixing
import Lax998107.SmallerDegree
import Lax998107.Volume
import Lax998107Proofs.PolyFramework
import Lax998107Proofs.Interface
import Lax998107Proofs.Endgame

namespace Lax998107Proofs.Growth
open Real Equiv Lax998107

/--
---
conclusion: Lax998107.InitialMixing.start
assumptions:
---
The separation estimate gives a spectral gap on short tuples. Unless
there is a word of small support, iterate the walk to obtain the initial
accuracy. Its cost depends only on the separation constant.
-/
theorem initial_mixing :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ H : ℝ, 10^66 < H →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
        let n := Fintype.card V
        Setup.Frame S → ∀ R : ℕ, 1 ≤ R → H * log n ≤ Setup.exponent S R →
          ∃ W : ℕ, R ≤ W ∧ log W ≤ log R + A * log n ∧
            (Setup.Small S W ∨ Setup.Ready S W (Setup.base n)) := by
  have hA := Hexagon.Start.cost_ge Hexagon.Start.constant_ge
  refine ⟨Hexagon.Start.cost Hexagon.Start.constant, le_trans (by norm_num) hA, ?_⟩
  intro H hH V _ _ S n h R hr ht
  obtain ⟨W, hw, hcost, hstop⟩ :=
    Hexagon.Start.initial Hexagon.lemma_two hH Hexagon.Start.constant_ge
      S (Interface.frame_iff.mp h) R hr ht
  refine ⟨W, hw, hcost, ?_⟩
  rcases hstop with hs | hm
  · exact Or.inl hs
  · exact Or.inr (Interface.ready_iff.mpr hm)

/--
---
conclusion: Lax998107.SmallerDegree.split
assumptions:
---
Count the possible images of a tuple. In the slow growth case many
conjugates of a word with a large fixed set coincide. Their quotients
commute with the word and give the smaller action on its fixed points.
Stop here, before making the inductive call.
-/
theorem smaller_degree :
    ∀ H : ℝ, 10^30 ≤ H →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
        let n := Fintype.card V
        Setup.Frame S → ∀ W : ℕ, 1 ≤ W → H * log n ≤ Setup.exponent S W →
          Setup.Ready S W (Setup.base n) →
          ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^28 * log n ∧
            (Setup.Small S R ∨ 4 * (Setup.mark n : ℝ) ≤ Setup.exponent S R ∨
              Setup.Child S R H (19 * log (log n))) := by
  intro H hH V _ _ S n h W hw ht hm
  exact Hexagon.Induct.first_range hH S (Interface.frame_iff.mp h)
    W hw ht (Interface.ready_iff.mp hm)

private theorem from_initial :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ H : ℝ, 10^66 < H → Hexagon.Induct.Initial H A := by
  obtain ⟨A, hA, init⟩ := InitialMixing.start
  refine ⟨A, hA, ?_⟩
  intro H hH V _ _ S n h R hr ht
  obtain ⟨W, hw, hcost, hstop⟩ := init H hH S (Interface.frame_iff.mpr h) R hr ht
  refine ⟨W, hw, hcost, ?_⟩
  rcases hstop with hs | hm
  · exact Or.inl hs
  · exact Or.inr (Interface.ready_iff.mp hm)

private theorem from_smaller {H : ℝ} (hH : 10^30 ≤ H) :
    Hexagon.Induct.First H (10^28) := by
  intro V _ _ S n h W hw ht hm
  exact SmallerDegree.split H hH S (Interface.frame_iff.mpr h)
    W hw ht (Interface.ready_iff.mpr hm)

section
open Diameter WordBall Sixteen Hexagon Hexagon.Induct PolyDiam

private theorem all_degrees {A H C D : ℝ} {n₀ : ℕ}
    (init : Initial H A) (first : First H (10^28)) (last : LastRange D n₀)
    (hH : exp (exp 100000) ≤ H) (hH' : 10^66 + (n₀ : ℝ) < H)
    (hC : 0 ≤ C) (hcost : A + 10^28 + 10^27 + max 400 D ≤ C / 1000) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Fintype.card V = n → (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ n → ∀ R : ℕ, 1 ≤ R →
        H * log n ≤ exponent S R → Covers S (PolyDiam.radius n R C) := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro V _ _ S he hs h9 hn R hr ht
  subst n
  have hu := exp_upper S R hn
  obtain ⟨hL, ha', hb, _, _⟩ := start_size _ H _ hn hH ht hu
  have hge : H ≤ (Fintype.card V : ℝ) :=
    (le_mul_of_one_le_right (by linarith only [hb]) (by linarith only [hL])).trans (ht.trans hu)
  have hbig : 10^16 ≤ Fintype.card V := by
    exact_mod_cast (show (10 : ℝ)^16 ≤ Fintype.card V by linarith only [hb, hge])
  have h₀ : n₀ ≤ Fintype.card V :=
    Nat.cast_le (α := ℝ) |>.mp (by linarith only [hH', hge])
  refine PolyDiam.induction_step (by norm_num) init first last hC hcost
    ⟨hs, h9, hbig, hL, ha'⟩ h₀ ?_ hr ht
  intro Y P hy hlt hP hy' ht'
  have hh := ih Y.card hlt P (Fintype.card_coe Y) hP hy' hy 1 le_rfl ht'
  simpa only [PolyDiam.radius, Nat.cast_one, one_mul] using hh

end

/--
---
conclusion: Lax998107.Volume.cover
assumptions:
  - Lax998107.InitialMixing.start
  - Lax998107.SmallerDegree.split
  - Lax998107.LastRange.finish
---
Use the initial tuple law to enter the growth argument. If it produces
a smaller action of degree $m$, apply induction once. Since
$\log m\le(999/1000)\log n$, this leaves a thousandth of the log
radius budget for all other steps. Counting the lifted words brings us
to the volume threshold for the last range.
-/
theorem volume :
    ∃ H A : ℝ, 0 < H ∧ 0 ≤ A ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
        let n := Fintype.card V
        Setup.Prepared S → ∀ R : ℕ, 1 ≤ R → H * log n ≤ Setup.exponent S R →
          Setup.Covers S (Setup.radius n R A) := by
  obtain ⟨A, hA, init⟩ := from_initial
  obtain ⟨D, n₀, last⟩ := Endgame.from_last
  let H := max (exp (exp 100000)) (10^66 + (n₀ : ℝ) + 1)
  let K := A + 10^28 + 10^27 + max 400 D
  have hK : 0 ≤ K := by unfold K; linarith only [hA, le_max_left (400 : ℝ) D]
  have hH : exp (exp 100000) ≤ H := le_max_left _ _
  have hH' : 10^66 + (n₀ : ℝ) < H := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h₁ : (10 : ℝ)^66 < H := by linarith only [hH', Nat.cast_nonneg (α := ℝ) n₀]
  have h₂ : (10 : ℝ)^30 ≤ H := by linarith only [h₁]
  have hC : 0 ≤ 1000 * K := by positivity
  refine ⟨H, 1000 * K, (exp_pos _).trans_le hH, hC, ?_⟩
  intro X _ _ S n h R hr ht
  have f := Interface.prepared_iff.mp h
  exact all_degrees (init H h₁) (from_smaller h₂) last hH hH' hC (by unfold K; linarith)
    n S rfl f.symm f.nine (le_trans (by decide) f.degree) R hr ht

theorem from_volume : ∃ H A : ℝ, 0 < H ∧ 0 ≤ A ∧ PolyDiam.Volume H A := by
  obtain ⟨H, A, hH, hA, cover⟩ := Lax998107.Volume.cover
  refine ⟨H, A, hH, hA, ?_⟩
  intro X _ _ S n h R hr ht
  exact cover S (Interface.prepared_iff.mpr h) R hr ht

end Lax998107Proofs.Growth
