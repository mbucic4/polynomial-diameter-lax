import Lax998107Proofs.PolyWeightedRows
import Lax998107Proofs.DiameterBatch025
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch056
import Lax998107Proofs.DiameterBatch029

namespace Lax998107Proofs

-- PolyMovingCentre.lean
section

-- PolyManyCentres
section

/-! # Inputs for the changing-centre argument -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct


variable {V : Type} [Fintype V] [DecidableEq V]

def Sources (S : Finset (Perm V)) (W : ℕ) :=
  ∃ B : Finset (Perm V), B ⊆ ball S (5*W) ∧
    (Fintype.card V:ℝ)^(exponent S W / 200000) ≤ (B.card:ℝ) ∧
    ∀ x ∈ B, (Fintype.card V:ℝ)^(1-tau) ≤ (fixed x:ℝ)

def Abundance (n₀ : ℕ) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
    n₀ ≤ Fintype.card V → Start S U → U ≤ W → Many S W →
    mark (Fintype.card V) ≤ k → (k:ℝ) ≤ PolyDiam.gate (Fintype.card V) →
    exponent S W ≤ PolyDiam.gate (Fintype.card V) → ExactAt S W k →
    ((ball S (30*W)).card:ℝ) ≤ ((ball S W).card:ℝ)^(1+(1:ℝ)/10^26) →
    ¬Small S (30*W) → Sources S W

def Limit (S : Finset (Perm V)) (W k : ℕ) :=
  ∀ (D : Finset (Perm V)) (a : ℝ), 0 < a → a ≤ tau →
    D ⊆ ball S (10*W) →
    (Fintype.card V:ℝ)^(exponent S W/250000) ≤ (D.card:ℝ) →
    (∀ x ∈ D, (Fintype.card V:ℝ)^(1-a) ≤ (fixed x:ℝ)) →
    (k:ℝ)/8 ≤ a*exponent S W

end
end PolyDiam.ManyStep


end

-- PolyManyProgress
section

/-! # Changing the agreement threshold

Increase r by one percent at each failed test. A nontrivial pair must
exist at any failed test, forcing the next saving to exceed 1/(2 log n).
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


def nextR (r : ℝ) := 101/100 * r
def reserve (r : ℝ) := 1/250000 + 100*charge r

lemma reprice {r : ℝ} (hr : 10^20 ≤ r) :
    r+1 ≤ nextR r ∧ beta r ≤ alpha (nextR r) ∧
    5/6 * beta r ≤ beta (nextR r) ∧
    reserve (nextR r) ≤ reserve r - charge r := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hr₁ : 1 ≤ r := by linarith only [hr]
  refine ⟨by unfold nextR; linarith only [hr],?_,?_,?_⟩
  · unfold nextR alpha beta
    field_simp
    linarith only [hr,pow_le_pow_right₀ hr₁ (by decide : 1 ≤ 4)]
  · unfold nextR beta
    field_simp
    norm_num
  · unfold reserve charge nextR
    field_simp
    ring_nf
    norm_num

lemma reserve_low (r : ℝ) :
    1/250000 ≤ reserve r := le_add_of_nonneg_right (by unfold charge; positivity)

lemma reserve_initial :
    reserve (10^20) ≤ 1/200000 ∧ alpha (10^20) = tau := by
  norm_num [reserve,alpha,charge,tau]

lemma threshold {n r : ℝ} (hn : 1 < n) (h : beta r*log n ≤ 3/5) :
    49*n/100 ≤ n^(1-beta r) := by
  have hn' := zero_lt_one.trans hn
  rw [Real.rpow_sub hn',Real.rpow_one,div_eq_mul_inv n,← Real.rpow_neg hn'.le,
    Real.rpow_def_of_pos hn']
  have h₁ : 7/10 ≤ exp (log n * -beta r/2) := le_trans
    (by linarith only [h]) (Real.add_one_le_exp _)
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  rw [← exp_nat_mul] at h₂
  push_cast at h₂
  rw [show 2 * (log n * -beta r/2) = log n * -beta r by ring] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ hn'.le]

lemma boundR {r L : ℝ} (hr : 10^20 ≤ r) (hs : 1/2 ≤ beta r * L) :
    r ≤ 2*L^((1:ℝ)/12) := by
  have hr₀ : 0 < r := by linarith only [hr]
  rw [beta,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hs
  have hL : 0 < L := by linarith only [hs,show 0 < r^12 by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hL.le]
  norm_num
  linarith only [hL,hs]

lemma start_save {n : ℕ} (hL : (10:ℝ)^240 ≤ log n) :
    1/2 ≤ beta (10^20)*log n := by
  unfold beta
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [hL]

lemma growth_save {r L k : ℝ} (hs : 1/2 ≤ beta r*L) (hL : 10^8 ≤ L)
    (hk : L^4 ≤ k) : 10^8 ≤ beta r*k := by
  have h₁ : (1:ℝ) ≤ L := by linarith only [hL]
  have h₂ : 0 ≤ beta r := by unfold beta; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk h₂)
  have h₃ := mul_le_mul_of_nonneg_right hs (show 0 ≤ L^3 by positivity)
  have h₄ : 2*10^8 ≤ L^3 := by
    have h₅ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^8) hL 3
    linarith only [h₅]
  linarith only [h₃,h₄]

end
end PolyDiam.ManyStep


end

-- PolyManyPool
section

/-! # Recentring in a fixed word ball -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {S B : Finset (Perm V)}
  {W : ℕ} {r : ℝ} {c : Perm V}

def translate (B : Finset (Perm V)) (c : Perm V) := B.image fun x => c⁻¹*x

lemma card_translate (B : Finset (Perm V)) (c : Perm V) :
    (translate B c).card = B.card :=
  card_image_of_injective _ (mul_right_injective _)

lemma thin_translate {q p : ℝ} (h : Thin B q p) (c : Perm V) :
    Thin (translate B c) q p := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have he : closePairs (translate B c) q (c⁻¹*x) = translate (closePairs B q x) c := by
    have h₁ (z : Perm V) : clash q (c⁻¹*x) (c⁻¹*z) ↔ clash q x z := by
      rw [clash,clash,show (c⁻¹*z)⁻¹ * (c⁻¹*x) = z⁻¹*x by group]
    ext a
    simp only [closePairs,translate,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,(h₁ z).mp ha⟩,rfl⟩
    rintro ⟨z,⟨hz,ha⟩,rfl⟩
    exact ⟨⟨z,hz,rfl⟩,(h₁ z).mpr ha⟩
  rw [he,card_translate,card_translate]
  exact h x hx

structure Pool (S B : Finset (Perm V)) (W : ℕ) (r : ℝ) (c : Perm V) : Prop where
  sub : B ⊆ ball S (5*W)
  center : c ∈ ball S (5*W)
  size : (Fintype.card V:ℝ)^(reserve r * exponent S W) ≤ (B.card:ℝ)
  fixed : ∀ x ∈ B, (Fintype.card V:ℝ)^(1-alpha r) ≤ (PolyDiam.fixed (c⁻¹*x):ℝ)
  rate : 10^20 ≤ r
  save : 1/2 ≤ beta r * log (Fintype.card V)

namespace Pool

variable (h : Pool S B W r c)
include h

lemma subball (hs : ∀ g ∈ S, g⁻¹ ∈ S) : translate B c ⊆ ball S (10*W) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [show 10*W = 2*(5*W) by omega]
  exact quotient_mem hs (h.sub hy) h.center

lemma fixed' (x : Perm V) (hx : x ∈ translate B c) :
    (Fintype.card V:ℝ)^(1-alpha r) ≤ (PolyDiam.fixed x:ℝ) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact h.fixed y hy

lemma enough (hn : 1 < (Fintype.card V:ℝ)) (hT : 0 ≤ exponent S W) :
    (Fintype.card V:ℝ)^(exponent S W/250000) ≤ ((translate B c).card:ℝ) := by
  rw [card_translate]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
    (by linarith only [mul_le_mul_of_nonneg_right (reserve_low r) hT])) h.size

lemma usable (hn : 1 < (Fintype.card V:ℝ)) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hthin : Thin B ((Fintype.card V:ℝ)^(1-beta r))
      ((Fintype.card V:ℝ)^(-charge r*exponent S W))) :
    Candidate S W (translate B c) r := by
  refine ⟨h.subball hs,?_,h.fixed',thin_translate hthin c⟩
  rw [← card_pos,card_translate]
  exact Nat.cast_pos (α := ℝ) |>.mp
    ((Real.rpow_pos_of_pos (zero_lt_one.trans hn) _).trans_le h.size)

lemma many (hn : 1 < (Fintype.card V:ℝ)) (hT : 0 ≤ exponent S W) :
    (1:ℝ) ≤ (Fintype.card V:ℝ)^(-charge r*exponent S W)*B.card := by
  have hn' := zero_lt_one.trans hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.size (by positivity))
  rw [← Real.rpow_add hn',← add_mul]
  have h₀ : 0 ≤ charge r := by unfold charge; positivity
  exact Real.one_le_rpow hn.le (mul_nonneg (by unfold reserve; linarith only [h₀]) hT)

end Pool
end
end PolyDiam.ManyStep


end

-- PolyManyRecenter
section

/-! # A new centre or an admissible family -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct


open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {S B : Finset (Perm V)}
  {W : ℕ} {r : ℝ} {c : Perm V}

lemma separated (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬Small S (30*W))
    (hn : 1 < (Fintype.card V:ℝ)) (hr : beta r * log (Fintype.card V) ≤ 3/5)
    (hB : B ⊆ ball S (5*W)) (x : Perm V) (hx : x ∈ B) :
    (closePairs B ((Fintype.card V:ℝ)^(1-beta r)) x).card ≤ 1 := by
  have hn' : NoSmall S (5*W) := by
    intro g hg hg'
    by_contra! h
    refine hsmall ⟨g,ball_mono (by omega) hg,hg',?_⟩
    have he : g.support = univ.filter (fun v => g v ≠ v) := by ext; simp
    rw [he]
    exact h
  refine le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
  intro y hy
  rw [mem_singleton]
  by_contra hne
  obtain ⟨hy',hb⟩ := mem_filter.mp hy
  have hf : 100 * (PolyDiam.fixed (y⁻¹*x):ℝ) < 49*Fintype.card V := by
    exact_mod_cast (show 100 * PolyDiam.fixed (y⁻¹*x) < 49*Fintype.card V from
      fixed_lt hs hn' ⟨x,hB hx⟩ ⟨y,hB hy'⟩
        (fun he => hne (congrArg Subtype.val he.symm)))
  change (Fintype.card V:ℝ)^(1-beta r) < (PolyDiam.fixed (y⁻¹*x):ℝ) at hb
  linarith only [threshold hn hr,hb,hf]

lemma Pool.next (h : Pool S B W r c)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬Small S (30*W))
    (hn : 1 < (Fintype.card V:ℝ)) (hT : 0 ≤ exponent S W)
    (hbad : ¬ Thin B ((Fintype.card V:ℝ)^(1-beta r))
      ((Fintype.card V:ℝ)^(-charge r*exponent S W))) :
    ∃ B' c', Pool S B' W (nextR r) c' := by
  unfold Thin at hbad
  push Not at hbad
  obtain ⟨x,hx,hbad⟩ := hbad
  have h' : 3/5 ≤ beta r * log (Fintype.card V) := by
    by_contra! hh
    have hc := separated hs hsmall hn hh.le h.sub x hx
    exact (lt_of_le_of_lt (h.many hn hT) hbad).not_ge (by exact_mod_cast hc)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := reprice h.rate
  let A := closePairs B ((Fintype.card V:ℝ)^(1-beta r)) x
  refine ⟨A,x,⟨Subset.trans (filter_subset _ _) h.sub,h.sub hx,?_,?_,
    by linarith only [h.rate,h₁],?_⟩⟩
  · have hn' := zero_lt_one.trans hn
    refine le_trans ?_ hbad.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.size (by positivity))
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn.le
      (by linarith only [mul_le_mul_of_nonneg_right h₄ hT])
  · intro y hy
    have ha : (Fintype.card V:ℝ)^(1-beta r) < (PolyDiam.fixed (y⁻¹*x):ℝ) := (mem_filter.mp hy).2
    have he : PolyDiam.fixed (x⁻¹*y) = PolyDiam.fixed (y⁻¹*x) := by
      unfold PolyDiam.fixed
      congr 1
      ext t
      have h₅ : x⁻¹ (y t) = t ↔ y t = x t := x.symm_apply_eq
      have h₆ : y⁻¹ (x t) = t ↔ x t = y t := y.symm_apply_eq
      rw [mem_filter,mem_filter,Perm.mul_apply,Perm.mul_apply,h₅,h₆]
      exact and_congr_right fun _ => eq_comm
    rw [he]
    exact (Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_sub_left h₂ 1)).trans ha.le
  · linarith only [h',mul_le_mul_of_nonneg_right h₃ (Real.log_nonneg hn.le)]

theorem choose (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬Small S (30*W))
    (hn : 1 < (Fintype.card V:ℝ)) (hT : 0 ≤ exponent S W)
    (hL : (10:ℝ)^240 ≤ log (Fintype.card V)) (hsrc : Sources S W) :
    ∃ r B c, Pool S B W r c ∧ Candidate S W (translate B c) r := by
  by_contra hneg
  have all (j : ℕ) : ∃ r B c, (j:ℝ) ≤ r ∧ Pool S B W r c := by
    induction j with
    | zero =>
      obtain ⟨B,hB,hb,hf⟩ := hsrc
      refine ⟨10^20,B,1,by norm_num,⟨hB,WordBall.one_mem _ _,?_,?_,le_rfl,start_save hL⟩⟩
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
          (by linarith only [mul_le_mul_of_nonneg_right reserve_initial.1 hT])) hb
      · intro x hx
        rw [reserve_initial.2,inv_one,one_mul]
        exact hf x hx
    | succ j ih =>
      obtain ⟨r,B,c,hj,h⟩ := ih
      have hbad := fun ht => hneg ⟨r,B,c,h,h.usable hn hs ht⟩
      obtain ⟨A,x,hA⟩ := h.next hs hsmall hn hT hbad
      exact ⟨_,A,x,by rw [Nat.cast_succ]; linarith only [hj,(reprice h.rate).1],hA⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (2*(log (Fintype.card V))^((1:ℝ)/12))
  obtain ⟨r,_,_,hr,h⟩ := all j
  exact hj.not_ge (hr.trans (boundR h.rate h.save))

end
end PolyDiam.ManyStep


end

-- PolyManyBridge
section

/-! # From abundance and a bound on large fixed sets to the slow step -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct


variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {W k : ℕ}

theorem slow (h : Frame S) (hL : (10:ℝ)^240 ≤ log (Fintype.card V))
    (hk : mark (Fintype.card V) ≤ k) (hk' : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (ht : exponent S W ≤ PolyDiam.gate (Fintype.card V)) (he : ExactAt S W k)
    (hsmall : ¬Small S (30*W)) (hsrc : Sources S W) (hlim : Limit S W k) :
    ManyGain S W k := by
  have hn : (12:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 12 ≤ Fintype.card V by have := h.degree; omega)
  have hn' : 1 < (Fintype.card V:ℝ) := by linarith only [hn]
  have hn₀ := zero_lt_one.trans hn'
  have hb : 1 ≤ ((ball S W).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (ball S W).card from card_pos.mpr ⟨1,WordBall.one_mem _ _⟩)
  have hT : 0 ≤ exponent S W := div_nonneg (Real.log_nonneg hb) (Real.log_nonneg hn'.le)
  obtain ⟨r,B,c,hp,hc⟩ := choose h.symm hsmall hn' hT hL hsrc
  have hr : 0 < r := by linarith only [hp.rate]
  have hα : alpha r ≤ tau := by
    rw [← reserve_initial.2,alpha,alpha,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < ((10:ℝ)^20)^8)
      (pow_le_pow_left₀ (by norm_num) hp.rate _)
  have h₁ := hlim _ _ (by unfold alpha; positivity) hα hc.sub (hp.enough hn' hT) hc.fixed
  have h₂ : log (Fintype.card V)^4 ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have h₃ : 1000 ≤ (k:ℝ) := by
    exact_mod_cast (show 1000 ≤ k by have := mark_large h; omega)
  have h₄ : (100:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/10) := by
    rw [Real.rpow_def_of_pos hn₀]
    exact le_trans (by linarith only [h.large]) (Real.add_one_le_exp _)
  exact gain h.symm he ⟨hn,h₄,h₃,hk',ht,hp.rate,h₁,hp.save,growth_save hp.save (by linarith only [h.large]) h₂⟩
    (boundR hp.rate hp.save) hc

end
end PolyDiam.ManyStep


end

-- PolyManyPlateau
section

/-! # Extending the model on a prefix to the range T ≥ 4(log n)^4 -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}


structure Plateau (S : Finset (Perm V)) (R : ℕ) (T : ℝ) : Prop where
  H : Frame S
  hT : T = exponent S R
  low : log (Fintype.card V)^4 ≤ T
  high : T ≤ PolyDiam.gate (Fintype.card V)
  small : ¬ Small S (12*R)
  hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*(1/10^13))
  law : Sixteen.Ready S R (mark (Fintype.card V))

namespace Plateau
variable (H : Plateau S R T)
include H

lemma hn : 1 < (Fintype.card V:ℝ) := by
  exact_mod_cast (show 1 < Fintype.card V from lt_of_lt_of_le (by decide) H.H.nine_le)

lemma ht : 10^24 ≤ T := by
  linarith only [H.low,pow_le_pow_left₀ (by norm_num) H.H.large 4]

lemma hp : 0 < T := by linarith only [H.ht]

lemma space (hi : (i:ℝ) ≤ T) :
    Fintype.card V + 12 ≤ 3*(Fintype.card V-i) ∧ i ≤ Fintype.card V := by
  have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
  have hcap : 2*i ≤ Fintype.card V := by
    exact_mod_cast le_trans (mul_le_mul_of_nonneg_left (hi.trans H.high)
      (by norm_num : (0:ℝ) ≤ 2)) (room_gate H.H.nine_le H.H.large)
  omega

theorem local_model (hi : (i:ℝ) ≤ (1-1/10^8)*T) : Anchor.law S R i := by
  have h := H.H
  have hr := H.law
  have hns := H.small
  let n := Fintype.card V
  let L := log n
  let D := mark n
  let s := width n
  let m := ⌊T-1⌋₊
  have hn : 1 < n := lt_of_lt_of_le (by decide) h.nine_le
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hbig := long_log hl h.logs
  have hs : (s:ℝ) ≤ 11*L :=
    (Nat.ceil_lt_add_one (show 0 ≤ 10*L by positivity)).le.trans (by linarith only [hL])
  have h3 : L^3 ≤ T := (pow_le_pow_right₀
      (by linarith only [hL] : 1 ≤ L) (by decide : 3 ≤ 4)).trans H.low
  have hlog : 6 ≤ log T := by
    have hl' := log_le_log hl (show L ≤ T by
      linarith only [h3,pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L) (by decide : 1 ≤ 3)])
    exact (by norm_num : (6:ℝ) ≤ 100000).trans (h.logs.trans hl')
  have hi' : (i:ℝ) ≤ (1-(log T/L)/100000000/4)*T := by
    have h₀ : log T / L ≤ 1 := (div_le_one hl).mpr
      (log_le_log H.hp (H.hT.le.trans (exp_upper S R h.nine_le)))
    linarith only [hi,mul_le_mul_of_nonneg_right h₀ H.hp.le,H.hp]
  obtain ⟨him,hmp,hgap⟩ := gap hbig h3 hlog (rfl : m = ⌊T-1⌋₊) hi'
  have hmt : (m:ℝ) ≤ T-1 := Nat.floor_le (by
    linarith only [h3,pow_le_pow_left₀ (by norm_num) hL 3])
  have hmn : m ≤ n := Nat.cast_le.mp
    ((hmt.trans (sub_le_self _ zero_le_one)).trans (H.hT.le.trans (exp_upper S R h.nine_le)))
  have hdn : D ≤ n := (mark_bounds h).2.2.1
  obtain ⟨hsd,hdec⟩ := decay hbig hs (show L^4 ≤ (D:ℝ) from Nat.le_ceil _) hmp hgap
  obtain ⟨hcost,hcost'⟩ := costs hp hbig hs (by positivity) hdec
  obtain ⟨σ,hσ,hinv,hmix⟩ := hr
  let μ := (kernel S R : Layer V m → Prob V)
  let A := matrix μ s
  have ha (d : ℕ) (e : Entry V m s) : |A d e| ≤ 1 := entry_le (μ e.1) d e.2.1 e.2.2
  obtain ⟨G,hG,he⟩ := concentration him hmn hsd hdn σ hinv hmix A ha (error n)
    (error n^2) (pow_pos (exp_pos _) _) hcost
  refine ⟨G,hG,fun P hP => ?_⟩
  let p := moved him hmn μ σ P
  let q := moved him hmn μ (Prob.unif V) P
  have hp1 : p.w 1 ≤ 1/2 := by
    rw [H.hT] at hmt
    refine (moved_one (S:=S) (R:=R) him hmn σ P hn).trans ?_
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1 ≤ (n:ℝ) := by linarith only [hn']
    have hx := rpow_le_rpow_of_exponent_le h₁ (show (m:ℝ)-exponent S R ≤ -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hx
    exact hx.trans (one_div_le_one_div_of_le (by norm_num) hn')
  refine pair P p q hp1 hn (by change s ≤ n; omega) ?_ ?_
    (moved_symm him hmn μ P) hns hcost' ?_
  · intro g hg
    have hx := moved_mem (R:=R) him hmn h.symm σ P g hg
    exact ⟨hx.1,hx.2 hσ⟩
  · exact fun g hg => (moved_mem (R:=R) him hmn h.symm (Prob.unif V) P g hg).1
  · intro d hd z t
    unfold p q
    rw [entry_moved,entry_moved]
    exact he P hP d hd z t

end Plateau
end Entropy
end
end PolyDiam.ManyStep


end

-- PolyManyLoss
section

/-! # A constant loss bound for a single random word -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven Five Complement
namespace Plateau
variable (H : Plateau S R T)
include H

theorem loss_bound {P : Tuple V i} (hi : (i:ℝ) ≤ (1-1/10^8)*T)
    (W : Witness S R P) (hX : Fintype.card V + 12 ≤ 3*(outside P).card) :
    meanLoss (ballLaw S R) P ≤ 2*(1/10^10)*log (Fintype.card V)*(outside P).card := by
  let α := (1:ℝ)/10^10
  let b : ℕ := 10^13
  have hn := H.hn
  have hT := H.hT
  have hv := H.hv
  have hs := H.H.symm
  have hL := H.H.large
  have hsmall := H.small
  have hp := H.hp
  have hbig := Anchor.long_log H.H.pos H.H.logs
  have hα : 0 < α := by unfold α; positivity
  have hal : 1000000 ≤ α*log (Fintype.card V) := by unfold α; linarith only [hbig]
  have hb : 100*(b:ℝ) ≤ log (Fintype.card V) := by
    unfold b; push_cast; linarith only [hbig]
  have hba : 1000 ≤ b*α := by norm_num [α,b]
  have hb' : 4*(b:ℝ)+8 ≤ T-i := by
    unfold b; push_cast; linarith only [hi,H.ht]
  have hg : 4*(b:ℝ)*growth*(1/10^13)*T ≤ T-i := by
    unfold b growth; push_cast; linarith only [hi,hp]
  have hN : 0 < ((outside P).card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hαN : 20 ≤ α*(outside P).card := by
    have hX' : (Fintype.card V:ℝ)+12 ≤ 3*(outside P).card := by exact_mod_cast hX
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans hn)
    linarith only [mul_le_mul_of_nonneg_left hX' hα.le,
      mul_le_mul_of_nonneg_left hl hα.le,hal,hα]
  by_contra! hbad
  obtain ⟨C,hc,hcl,u,hu⟩ := translate_weight hn hs hα hN hbad
  have hc' := lemma_eight W hu (zero_lt_one.trans hn) hL hX hαN hs hsmall hc hb hba
  have Hball (r : ℕ) : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S r⟩)
  have hC : 0 < (C.card:ℝ) := pos_of_mul_pos_right
    ((mul_pos hα (Hball R)).trans_le hcl) (Nat.cast_nonneg _)
  have hA : 0 < ((fixball S (8*R) P).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_fixball.mpr ⟨WordBall.one_mem _ _,fun _ => rfl⟩⟩)
  have he' : log (ball S R).card = T*log (Fintype.card V) := by
    rw [hT,exponent,div_mul_cancel₀ _ (log_pos hn).ne']
  have hI : log (imagesOf S R P).card ≤ i*log (Fintype.card V) :=
    sub_nonneg.mp (deficit_nn S R P)
  exact HexPrefix.contradiction hL hα hal hb' hg hA (Hball R) hC (Hball (9*R))
    (image_pos S R P) he' hI hv hcl (by exact_mod_cast hc')
    (by exact_mod_cast count_translate S R P)

variable (hi : (i:ℝ) ≤ (1-1/10^8)*T)

include hi in
theorem mean :
    av (fun P : Tuple V i => meanLoss (ballLaw S R) P) ≤
      3*(1/10^10)*log (Fintype.card V)*(Fintype.card V-i:ℕ) := by
  let N := ((Fintype.card V-i:ℕ):ℝ)
  let L := log (Fintype.card V)
  let c := (1:ℝ)/10^10
  let p := ballLaw S R
  obtain ⟨hX,hkn⟩ := H.space (i := i) (by linarith only [hi,H.hp])
  obtain ⟨G,hG,hgood⟩ := H.local_model hi
  have hc : 0 < c := by unfold c; positivity
  have hbig : 1000000 ≤ c*log (Fintype.card V) := by
    unfold c
    linarith only [Anchor.long_log H.H.pos H.H.logs]
  let B := univ \ G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hl : 0 < L := H.H.pos
  have hh (P : Tuple V i) :
      meanLoss p P ≤ 2*c*L*N + (if P ∈ B then L*N else 0) := by
    split
    · exact (loss_trivial H.hn p P).trans (le_add_of_nonneg_left (by positivity))
    · rename_i hp
      have hP : P ∈ G := by simpa [B] using hp
      obtain ⟨W⟩ := hgood P hP
      have he : (outside P).card = Fintype.card V-i := by
        rw [← Fintype.card_coe,Complement.card]
      rw [add_zero]
      unfold N
      rw [← he]
      exact H.loss_bound hi W (by rw [he]; exact hX)
  have hb : (B.card:ℝ) ≤ c*size V i := by
    have he := small_error (zero_lt_one.trans H.hn) H.H.large
    have he' : error (Fintype.card V) ≤ c := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans H.hn)
      linarith only [he,hbig,mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (zero_lt_one.trans H.hn)) hc.le,hc]
    exact hG.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  unfold av
  apply (inv_mul_le_iff₀ (size_pos hkn)).mpr
  refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  change size V i * (2*c*L*N) + (B.card:ℝ)*(L*N) ≤ size V i * (3*c*L*N)
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hl.le hn)]

theorem input {k : ℕ} (hk : k ≤ Fintype.card V) (j : Fin k)
    (hj : (j.val:ℝ) ≤ (1-1/10^8)*T) : Input (ballLaw S R) j ((1/10^9)) := by
  let p := ballLaw S R
  let f (P : Tuple V j.val) (x : V) :=
    p.E (fun g => loss (Fintype.card V) (row p (points P) g x))
  have hh := (av_next hk j f).trans_le (H.mean hj)
  have hn : 0 < ((Fintype.card V-j.val:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (j.isLt.trans_le hk))
  have hc : (0:ℝ) < 1/10^10 := by positivity
  have he : av (fun X => f (first X j) (X j)) ≤ (1/10^9) * log (Fintype.card V) := by
    apply le_of_mul_le_mul_left _ hn
    refine hh.trans ?_
    have hp := mul_pos (mul_pos hc H.H.pos) hn
    linarith only [hp]
  unfold av at he
  have h := (inv_mul_le_iff₀ (size_pos hk)).mp he
  simp only [f,points,first_set] at h
  exact h

end Plateau
end Entropy
end
end PolyDiam.ManyStep


end

-- PolyManyDeficit
section

/-! # The entropy loss telescopes along a uniformly sampled tuple -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven

lemma guess_row (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V)
    (hg : p.w g ≠ 0) (y : V) :
    guess p X j g y = row p (pre X j) g (X j) y := by
  have he (b : Perm V) : same (pre X j) g b ↔ agree X j.val g b := by
    refine ⟨fun h i hi => h _ (pre_mem X j i hi),?_⟩
    intro h z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact h i (mem_filter.mp hi).2
  have hf : part p (pre X j) g = mass p X j.val g := by
    simp only [part,he,mass,fiber,sum_filter]
  have hp := part_pos p (pre X j) g (lt_of_le_of_ne (p.nonneg g) hg.symm)
  simp only [row,fresh,hp,↓reduceIte]
  rw [guess,fiber,sum_filter,sum_div]
  simp only [hf,he]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp

lemma mean_score (hn : 1 < (Fintype.card V:ℝ)) (p : Prob V) (X : Tuple V k) (j : Fin k) :
    p.E (HexPrefix.score p X j) ≤ p.E (fun g => loss (Fintype.card V) (row p (pre X j) g (X j))) := by
  have hl := log_pos hn
  have hw := weight_identity p (first X j) (X j)
  simp only [points,first_set] at hw
  rw [← (eq_div_iff hl.ne').mp hw]
  change (Mean.law p).E _ ≤ (Mean.law p).E _ * _
  rw [← Mean.right]
  refine Mean.mono_on _ fun g hg => ?_
  rw [HexPrefix.score,guess_row p X j g hg,logWeight,div_mul_cancel₀ _ hl.ne',points,first_set]
  exact le_max_right _ _

namespace Plateau
variable (H : Plateau S R T)
include H

theorem deficit_total (hk : (k:ℝ) ≤ (1-1/10^8)*T) :
    ∑ X : Tuple V k, deficit S R X ≤ size V k * ((1/10^9)*k*log (Fintype.card V)) := by
  have hkn := (H.space (i := k) (by linarith only [hk,H.hp])).2
  refine (sum_le_sum (s := univ) fun X _ => deficit_score (zero_lt_one.trans H.hn)
    (uniform_ball S R).1 X).trans ?_
  rw [sum_comm]
  refine le_trans (b := ∑ _ : Fin k, size V k * ((1/10^9)*log (Fintype.card V))) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    exact (sum_le_sum (s := univ) fun X _ => mean_score H.hn (Five.ballLaw S R) X j).trans
      (H.input hkn j ((Nat.cast_le.mpr j.isLt.le).trans hk))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)

end Plateau
end Entropy
end
end PolyDiam.ManyStep


end

-- PolyManyPopular
section

/-! # At least half the prefixes have many images -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven

def threshold (n T : ℝ) := n^((1-1/10^7)*T)
def popular (S : Finset (Perm V)) (R j : ℕ) (T : ℝ) :=
  univ.filter fun X : Tuple V j => threshold (Fintype.card V) T ≤ ((imagesOf S R X).card:ℝ)

namespace Plateau
variable (H : Plateau S R T)
include H

theorem popularity (hk : (k:ℝ) ≤ (1-1/10^8)*T)
    (hk' : (1-1/10^8)*T < (k:ℝ)+1) :
    size V k ≤ 2*(popular S R k T).card := by
  let A := popular S R k T
  let B := univ \ A
  let n := (Fintype.card V:ℝ)
  let u := (1/10^8:ℝ)*T*log n
  have h₁ : 0 < n := zero_lt_one.trans H.hn
  have hL : 0 < log n := H.H.pos
  have hu : 0 < u := mul_pos (mul_pos (by norm_num) H.hp) hL
  have hbad (P : Tuple V k) (hP : P ∈ B) : u ≤ deficit S R P := by
    have hh : ((imagesOf S R P).card:ℝ) < threshold n T :=
      lt_of_not_ge (fun h => (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    have he := log_lt_log (image_pos S R P) hh
    rw [threshold,Real.log_rpow h₁] at he
    have h : (1/10^8)*T ≤ (k:ℝ)-(1-1/10^7)*T := by linarith only [hk',H.ht]
    change (1/10^8)*T*log n ≤ (k:ℝ)*log n - log (imagesOf S R P).card
    linarith only [he,mul_le_mul_of_nonneg_right h hL.le]
  have hs : (B.card:ℝ) * u ≤ size V k * (u/2) := by
    calc
      _ = ∑ _ ∈ B, u := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ P ∈ B, deficit S R P := sum_le_sum hbad
      _ ≤ ∑ P, deficit S R P := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun P _ _ => deficit_nn _ _ P
      _ ≤ _ := by
        refine (H.deficit_total hk).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        change 1/10^9*k*log n ≤ (1/10^8)*T*log n/2
        linarith only [mul_le_mul_of_nonneg_right hk hL.le,mul_pos H.hp hL]
  have he : (A.card:ℝ) + B.card = size V k := by
    unfold B
    rw [← Nat.cast_add,card_sdiff_of_subset (subset_univ _),card_univ,
      Nat.add_sub_of_le (card_le_univ _)]
  change size V k ≤ 2*(A.card:ℝ)
  have hb : (B.card:ℝ) ≤ size V k / 2 :=
    (mul_le_mul_iff_left₀ hu).mp (by linarith only [hs])
  linarith only [he,hb]

end Plateau
end Entropy
end
end PolyDiam.ManyStep


end

-- PolyManyIncidence
section

/-! # Large fixed sets meet many of the popular prefixes -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}


variable {σ : Prob V} {δ : ℝ}

def occupation (σ : Prob V) (w : Perm V) (P : Tuple V i) :=
  (Mean.law σ).E fun g => gate (regions w) (onTuple i g⁻¹ P)

lemma occupancy (h : Flat σ i δ) (hd : 0 ≤ δ)
    (G : Finset (Tuple V i)) (hG : size V i ≤ 2*G.card) (w : Perm V) :
    (G.card:ℝ)*(rho i (regions w) - 2*δ) ≤ ∑ P ∈ G, occupation σ w P := by
  let Z (P : Tuple V i) := rho i (regions w) - occupation σ w P
  have h₂ : (∑ P ∈ G, Z P ^ 2) ≤ 2*G.card * δ^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
    simp only [Z,sub_sq_comm (rho i (regions w))]
    exact (h (regions w)).trans (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
  have h₃ : (∑ P ∈ G, Z P) ≤ G.card * (2*δ) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sq_sum_le_card_mul_sum_sq (s := G) (f := Z)).trans ?_
    exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans
      (by linarith only [sq_nonneg ((G.card:ℝ)*δ)])
  rw [show (∑ P ∈ G, Z P) = G.card*rho i (regions w) - ∑ P ∈ G, occupation σ w P by
    simp only [Z,sum_sub_distrib,sum_const,nsmul_eq_mul]] at h₃
  linarith only [h₃]

namespace Plateau
variable (H : Plateau S R T)
include H

lemma power_cap {j : ℕ} (hj : (j:ℝ) ≤ PolyDiam.gate (Fintype.card V)) :
    j ≤ Fintype.card V ∧ 4*(j:ℝ)^2 ≤ Fintype.card V ∧
    (j:ℝ)+1 ≤ (Fintype.card V:ℝ)^((1:ℝ)/100) := by
  let n := (Fintype.card V:ℝ)
  have hn := H.hn
  have hn' := zero_lt_one.trans hn
  have h₀ : 4 ≤ PolyDiam.gate (Fintype.card V) := by linarith only [H.ht,H.high]
  have h₁ : n^((9:ℝ)/10) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn.le
      (by norm_num : (9:ℝ)/10 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨_,h₂,h₃⟩ := wide_number hn.le h₀ hj (Nat.cast_nonneg _) h₁
  refine ⟨Nat.cast_le.mp h₂,h₃,?_⟩
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn.le
    (by norm_num : (1:ℝ)/10000+1/10000 ≤ 1/100))
  rw [Real.rpow_add hn']
  unfold PolyDiam.gate at *
  nlinarith only [h₀,hj]

lemma lower (hσ : Precise σ k) (hk : 1000 ≤ k) (hk' : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (hi : (i:ℝ) ≤ T) (G : Finset (Tuple V i)) (hG : size V i ≤ 2*G.card)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ tau) (hc : a*T ≤ k/8)
    (w : Perm V) (hw : (Fintype.card V:ℝ)^(1-a) ≤ (fixed w:ℝ)) :
    (G.card:ℝ)*((Fintype.card V:ℝ)^(-a*T)/2) ≤ ∑ P ∈ G, occupation σ w P := by
  let n := (Fintype.card V:ℝ)
  have hn := H.hn
  have hn₀ := zero_lt_one.trans hn
  have hn' : 12 ≤ n := by
    unfold n
    exact_mod_cast (show 12 ≤ Fintype.card V by have := H.H.degree; omega)
  obtain ⟨hk₁,_,hk₃⟩ := H.power_cap hk'
  obtain ⟨hi₁,hi₂,hi₃⟩ := H.power_cap (hi.trans H.high)
  have h := (compare hσ hn' (by omega) hk₁ (by linarith only [hk₃]) hi₁ hi₂ hi₃).1
  refine le_trans ?_ (occupancy h (by positivity) G hG w)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₀ : 4 ≤ n^((1:ℝ)/10000) := by
    change 4 ≤ PolyDiam.gate (Fintype.card V)
    linarith only [H.high,H.ht]
  obtain ⟨hf,hf',hf''⟩ := wide_number hn.le h₀ (hi.trans H.high) (Nat.cast_nonneg _)
    ((Real.rpow_le_rpow_of_exponent_le hn.le
      (by unfold tau at ha'; linarith only [ha'] : (9:ℝ)/10 ≤ 1-a)).trans hw)
  have hρ : (3/4)*n^(-a*T) ≤ rho i (regions w) := by
    refine le_trans ?_ (rho_lo _ hf (Nat.cast_le.mp hf') hf'')
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have he : n^(-a) ≤ (fixed w:ℝ)/n := by
      rw [le_div_iff₀ hn₀,← Real.rpow_add_one hn₀.ne',neg_add_eq_sub]
      exact hw
    refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hn₀.le _) he i)
    rw [← Real.rpow_mul_natCast hn₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hn.le
      (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr ha.le))
  have he : 8*n^(-(k:ℝ)/5) ≤ n^(-a*T) := by
    apply slack hn.le (by linarith only [hn'])
    have hk₀ : (1000:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hc,hk₀]
  change n^(-a*T)/2 ≤ rho i (regions w)-2*n^(-(k:ℝ)/5)
  linarith only [hρ,he]

end Plateau
end Entropy
end
end PolyDiam.ManyStep


end

-- PolyManyPacking
section

/-! # Packing fixed-point incidences by conjugation -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven
variable {D : Finset (Perm V)} {σ : Prob V}

def hits (D : Finset (Perm V)) (g : Perm V) (P : Tuple V i) :=
  D.filter fun w => ∀ j, (onTuple i g⁻¹ P) j ∈ regions w

lemma packing (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hD : D ⊆ ball S (10*R))
    (g : Perm V) (hg : g ∈ ball S R) (P : Tuple V i) :
    (imagesOf S R P).card * (hits D g P).card ≤ (ball S (30*R)).card := by
  let Y := imagesOf S R P
  let A := hits D g P
  have hy (y : ↥Y) : ∃ u ∈ ball S R, onTuple i u P = y.val := mem_image.mp y.property
  choose u hu he using hy
  let f : ↥Y × ↥A → ↥(ball S (30*R)) :=
    fun p => ⟨u p.1 * g * p.2.val * g⁻¹,ball_mono (by omega : R+R+10*R+R ≤ 30*R)
      (WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem (hu p.1) hg)
        (hD (mem_filter.mp p.2.property).1)) (inv_mem hs hg))⟩
  have hf (p : ↥Y × ↥A) : onTuple i (f p).val P = p.1.val := by
    rw [← he]
    refine Function.Embedding.ext fun j => ?_
    have h₁ : p.2.val (g.symm (P j)) = g.symm (P j) :=
      (mem_filter.mp ((mem_filter.mp p.2.property).2 j)).2
    change u p.1 (g (p.2.val (g.symm (P j)))) = u p.1 (P j)
    rw [h₁,apply_symm_apply]
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hxy : x = y := Subtype.ext ((hf (x,a)).symm.trans
      ((congrArg (fun t => onTuple i t.val P) h).trans (hf (y,b))))
    subst y
    have hh : u x*g*a.val*g⁻¹ = u x*g*b.val*g⁻¹ := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_right_cancel hh)))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi

lemma upper (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hD : D ⊆ ball S (10*R))
    (hσ : σ.Supported S R) (P : Tuple V i) (hP : P ∈ popular S R i T) :
    threshold (Fintype.card V) T * (∑ w ∈ D, occupation σ w P) ≤ (ball S (30*R)).card := by
  have he (g : Perm V) :
      (∑ w ∈ D, gate (regions w) (onTuple i g⁻¹ P)) = ((hits D g P).card:ℝ) := by
    simp only [gate,← sum_filter,hits,sum_const,nsmul_eq_mul,mul_one]
  unfold occupation
  simp only [Mean.expectation]
  rw [← Four.Dist.e_sum σ D (fun w g => gate (regions w) (onTuple i g⁻¹ P))]
  simp only [he]
  change _ * (Mean.law σ).E _ ≤ _
  rw [← Mean.left,← (Mean.law σ).const (((ball S (30*R)).card:ℝ))]
  refine Mean.mono_on _ fun g hg => ?_
  exact le_trans (mul_le_mul_of_nonneg_right (mem_filter.mp hP).2 (Nat.cast_nonneg _))
    (by exact_mod_cast packing hs hD g (hσ g hg) P)

theorem Plateau.count (H : Plateau S R T) (hD : D ⊆ ball S (10*R))
    (hσ : Precise σ k) (hσ' : σ.Supported S R)
    (hk : 1000 ≤ k) (hk' : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ tau) (hc : a*T ≤ k/8)
    (hw : ∀ w ∈ D, (Fintype.card V:ℝ)^(1-a) ≤ (fixed w:ℝ)) :
    threshold (Fintype.card V) T * (D.card * ((Fintype.card V:ℝ)^(-a*T)/2)) ≤
    ((ball S (30*R)).card:ℝ) := by
  let i := ⌊(1-1/10^8)*T⌋₊
  let G := popular S R i T
  have hi : (i:ℝ) ≤ (1-1/10^8)*T := Nat.floor_le (by linarith only [H.hp])
  have hi' : (i:ℝ) ≤ T := by linarith only [hi,H.hp]
  have hG := H.popularity hi (Nat.lt_floor_add_one _)
  have hG₀ : 0 < (G.card:ℝ) := by
    have h₀ := HexPrefix.size_pos (H.space hi').2
    unfold G
    linarith only [hG,h₀]
  have hl := sum_le_sum (s := D) fun w h => H.lower hσ hk hk' hi' G hG ha ha' hc w (hw w h)
  have hu := sum_le_sum (s := G) fun P h => upper H.H.symm hD hσ' P h
  rw [sum_const,nsmul_eq_mul,sum_comm] at hl
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hu
  have ht : 0 ≤ threshold (Fintype.card V) T := by unfold threshold; positivity
  apply (mul_le_mul_iff_right₀ hG₀).mp
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hl ht).trans hu)

end Entropy
end
end PolyDiam.ManyStep


end

-- PolyManyLimit
section

/-! # A4. An upper bound on the family of very large fixed sets -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}


lemma volume_power (h : Frame S) (R : ℕ) :
    ((ball S R).card:ℝ) = (Fintype.card V:ℝ)^exponent S R := by
  have hp : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,WordBall.one_mem _ _⟩)
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  rw [exponent,Real.rpow_def_of_pos hn,mul_div_cancel₀ _ h.pos.ne',Real.exp_log hp]

theorem setup {U : ℕ} (h : Start S U) (hu : U ≤ R)
    (ht : exponent S R ≤ PolyDiam.gate (Fintype.card V))
    (hs : ¬Small S (30*R))
    (hg : ((ball S (30*R)).card:ℝ) ≤ ((ball S R).card:ℝ)^(1+(1:ℝ)/10^26)) :
    Plateau S R (exponent S R) := by
  have hh := h.volume.trans (exp_mono S h.frame.large hu)
  have hl : log (Fintype.card V)^4 ≤ (mark (Fintype.card V):ℝ) := Nat.le_ceil _
  have hp : (0:ℝ) < mark (Fintype.card V) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide) (mark_large h.frame))
  have hn : 1 < (Fintype.card V:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide) h.frame.nine_le : 1 < Fintype.card V)
  refine ⟨h.frame,rfl,by linarith only [hl,hh,hp],ht,?_,?_,h.law.mono hu le_rfl
    (mark_bounds h.frame).2.2.1⟩
  · rintro ⟨w,hw,hne,hcard⟩
    exact hs ⟨w,ball_mono (by omega) hw,hne,hcard⟩
  have hb : 1 < ((ball S R).card:ℝ) := by
    rw [volume_power h.frame]
    exact Real.one_lt_rpow hn (by linarith only [hh,hp])
  exact lt_of_le_of_lt ((Nat.cast_le.mpr (card_le_card (ball_mono (by omega)))).trans hg)
    (Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num [growth]))

private lemma no_count {n T a C : ℝ} (hn : 2 ≤ n) (ht : 10^24 ≤ T)
    (ha : a ≤ tau) (hc : n^(T/250000) ≤ C) :
    n^(T*(1+(1:ℝ)/10^26)) < threshold n T*(C*(n^(-a*T)/2)) := by
  have hn₀ : 0 < n := by linarith only [hn]
  have ht₀ : 0 < T := by linarith only [ht]
  have hn' : 1 < n := by linarith only [hn]
  unfold threshold
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ (by norm_num),
    ← Real.rpow_add hn₀,← Real.rpow_add hn₀]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (by positivity)) ?_
  rw [← Real.rpow_add_one hn₀.ne']
  apply Real.rpow_lt_rpow_of_exponent_lt hn'
  unfold tau at ha
  linarith only [ht,mul_le_mul_of_nonneg_right ha ht₀.le]

theorem limit {U : ℕ} (h : Start S U) (hu : U ≤ R)
    (hk : mark (Fintype.card V) ≤ k) (hk' : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (ht : exponent S R ≤ PolyDiam.gate (Fintype.card V)) (he : ExactAt S R k)
    (hs : ¬Small S (30*R))
    (hg : ((ball S (30*R)).card:ℝ) ≤ ((ball S R).card:ℝ)^(1+(1:ℝ)/10^26)) :
    Limit S R k := by
  have H := setup h hu ht hs hg
  obtain ⟨σ,hσ,hp⟩ := he
  intro D a ha ha' hd hD hf
  by_contra! hneg
  have hk₀ : 1000 ≤ k := by have := mark_large h.frame; omega
  have hn : 2 ≤ (Fintype.card V:ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card V from le_trans (by decide) h.frame.nine_le)
  have h₁ := (H.count hd hp hσ hk₀ hk' ha ha' hneg.le hf).trans hg
  rw [volume_power h.frame,← Real.rpow_mul (Nat.cast_nonneg _)] at h₁
  exact (no_count hn H.ht ha' hD).not_ge h₁

end Entropy
end
end PolyDiam.ManyStep


end

end

-- PolyFixedPoints.lean
section

-- PolyOrbitLaw
section

/-! # An almost uniform choice of a conjugate

For a local test of a conjugate, partition by all preimages of the
test set. In each summand the test on the conjugating permutation
then needs at most twice as many coordinates.
-/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Law LowDegree Hexagon Hexagon.Anchor Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

def conjugates (p : Prob V) (a : Perm V) : Prob V where
  w h := ∑ g, if g*a*g⁻¹ = h then p.w g else 0
  nonneg h := sum_nonneg fun g _ => by split; exact p.nonneg _; exact le_rfl
  total := by
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,↓reduceIte] using p.total

lemma conj_mean (p : Prob V) (a : Perm V) (f : Perm V → ℝ) :
    (conjugates p a).E f = p.E (fun g => f (g*a*g⁻¹)) := by
  simp only [Prob.E,conjugates,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]

lemma conj_support {p : Prob V} {a h : Perm V} (hh : (conjugates p a).w h ≠ 0) :
    ∃ g, p.w g ≠ 0 ∧ g*a*g⁻¹ = h := by
  obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero hh
  split at hg
  · exact ⟨g,hg,by assumption⟩
  exact (hg rfl).elim

lemma conj_invariant (a t h : Perm V) :
    (conjugates (Prob.unif V) a).w (t*h*t⁻¹) = (conjugates (Prob.unif V) a).w h := by
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
  change (if g*a*g⁻¹ = h then (Prob.unif V).w g else 0) =
    (if t*g*a*(t*g)⁻¹ = t*h*t⁻¹ then (Prob.unif V).w (t*g) else 0)
  simp only [show t*g*a*(t*g)⁻¹ = t*(g*a*g⁻¹)*t⁻¹ by rw [mul_inv_rev]; simp only [mul_assoc],
    mul_left_inj,mul_right_inj]
  rfl

def preimages (U : Finset V) (g : Perm V) (x : ↥U) := g⁻¹ x.val

def part (U : Finset V) (a : Perm V) (f : Perm V → ℝ) (z : ↥U → V) (g : Perm V) :=
  if preimages U g = z then f (g*a*g⁻¹) else 0

lemma partition (U : Finset V) (p : Prob V) (a : Perm V) (f : Perm V → ℝ) :
    (conjugates p a).E f = ∑ z, p.E (part U a f z) := by
  rw [conj_mean,← e_sum]
  simp only [part,sum_ite_eq,mem_univ,↓reduceIte]

omit [Fintype V] [DecidableEq V] in
lemma preimages_iff (U : Finset V) (g : Perm V) (z : ↥U → V) :
    preimages U g = z ↔ ∀ x, x.val = g (z x) := by
  rw [funext_iff]
  exact forall_congr' fun _ => g.symm_apply_eq

omit [Fintype V] in
lemma part_local {U : Finset V} {f : Perm V → ℝ} (hf : localOn U f)
    (a : Perm V) (z : ↥U → V) :
    LocalOn (univ.image z ∪ univ.image (a ∘ z)) (part U a f z) := by
  intro g h he
  have hz (x : ↥U) : g (z x) = h (z x) :=
    he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
  have heq : preimages U g = z ↔ preimages U h = z := by
    rw [preimages_iff,preimages_iff]
    simp_rw [hz]
  unfold part
  split
  · rename_i hg
    have hh := heq.mp hg
    rw [if_pos hh]
    refine hf _ _ fun x hx => ?_
    have hp : g⁻¹ x = z ⟨x,hx⟩ := congrFun hg ⟨x,hx⟩
    have hp' : h⁻¹ x = z ⟨x,hx⟩ := congrFun hh ⟨x,hx⟩
    simp only [Perm.mul_apply,hp,hp']
    exact he _ (mem_union_right _ (mem_image_of_mem (a ∘ z) (mem_univ (⟨x,hx⟩ : ↥U))))
  · rename_i hg
    exact (if_neg (mt heq.mpr hg)).symm

theorem local_conjugates {p : Prob V} (hp : Precise p k) (a : Perm V)
    (U : Finset V) (hs : 2*U.card ≤ k) (f : Perm V → ℝ)
    (hf : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
    |(conjugates p a).E f - (conjugates (Prob.unif V) a).E f| ≤
      (Fintype.card V:ℝ)^U.card * (Fintype.card V:ℝ)^(-100*(k:ℝ)) := by
  rw [partition U,partition U,← sum_sub_distrib]
  have h (z : ↥U → V) :
      |p.E (part U a f z) - (Prob.unif V).E (part U a f z)| ≤
        (Fintype.card V:ℝ)^(-100*(k:ℝ)) := by
    let T := univ.image z ∪ univ.image (a ∘ z)
    have ht : T.card ≤ k := by
      refine ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)).trans ?_
      rw [card_univ,Fintype.card_coe,← two_mul]
      exact hs
    refine local_transfer (err_of_close (hp _ ht)) le_rfl (card_le_univ _)
      _ (part_local hf a z) ?_
    intro g
    unfold part
    split
    · exact hb _
    simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _ => h z)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitWitness
section

/-! # Conjugating at the current precision supplies the orbit input -/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Real Law LowDegree Hexagon Hexagon.Anchor Hexagon.Induct WordBall
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {n k t W : ℕ}
  {S : Finset (Perm V)} {p : Prob V} {a : Perm V}

lemma mark_room (hl : 100000000 ≤ log n) :
    100 * log n ≤ (mark n:ℝ) ∧ (log n)^2 ≤ (mark n:ℝ) := by
  have h₁ : 100 ≤ log n := by linarith only [hl]
  have h : (log n)^2 ≤ (mark n:ℝ) :=
    (pow_le_pow_right₀ (by linarith only [h₁] : 1 ≤ log n) (by decide : 2 ≤ 4)).trans
      (Nat.le_ceil _)
  exact ⟨le_trans ((mul_le_mul_of_nonneg_right h₁ (by linarith only [h₁])).trans_eq
    (sq (log n)).symm) h,h⟩

lemma precision_price (hn : 0 < n) (hl : 100000000 ≤ log n)
    (ht : t ≤ width n) (hk : mark n ≤ k) :
    2*t ≤ k ∧ (n:ℝ)^t * (n:ℝ)^(-100*(k:ℝ)) ≤ Anchor.error n := by
  have ht' : (t:ℝ) ≤ 11*log n := by
    refine (Nat.cast_le.mpr ht).trans ?_
    unfold width
    linarith only [hl,Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ 10*log n)]
  have hk' := (mark_room hl).1.trans (Nat.cast_le.mpr hk)
  refine ⟨by exact_mod_cast (show 2*(t:ℝ) ≤ k by linarith only [ht',hk',hl]),?_⟩
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [← rpow_natCast,← rpow_add hp,rpow_def_of_pos hp,Anchor.error,exp_le_exp]
  have hb : (t:ℝ) + -100*k ≤ -1000*log n := by linarith only [ht',hk',hl]
  linarith only [mul_le_mul_of_nonneg_left hb (by linarith only [hl] : 0 ≤ log n)]

lemma conj_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W)
    {g : Perm V} (hg : g ∈ ball S W) :
    g*a*g⁻¹ ∈ ball S (3*W) :=
  ball_mono (by omega : W+W+W ≤ 3*W) (mul_mem (mul_mem hg ha) (inv_mem hs hg))

theorem model (h : Frame S) (ha : a ∈ ball S W) (hm : a ≠ 1)
    (hsm : ¬ Small S (30*W)) (hk : mark (Fintype.card V) ≤ k)
    (hp : Precise p k) (hs : p.Supported S W) (P : Tuple V 0) :
    ∃ w : Witness S W P, w.κ = conjugates p a := by
  have hf : 51*Fintype.card V < 100*a.support.card :=
    lt_of_not_ge fun ht => hsm ⟨a,ball_mono (by omega) ha,hm,ht⟩
  have h₁ (σ : Prob V) (g : Perm V) (hg : (conjugates σ a).w g ≠ 0) :
      fixes P g ∧ g.support.card = a.support.card := by
    obtain ⟨z,_,rfl⟩ := conj_support hg
    exact ⟨fun j => Fin.elim0 j,conjugate_size z a⟩
  have hs' : (conjugates p a).Supported S (4*W) := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := conj_support hg
    exact ball_mono (by omega) (conj_mem h.symm ha (hs z hz))
  have h₂ (U : Finset V) (hU : U.card ≤ width (Fintype.card V))
      (f : Perm V → ℝ) (hF : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
      |(conjugates p a).E f - (conjugates (Prob.unif V) a).E f| ≤
        Anchor.error (Fintype.card V) := by
    obtain ⟨ht,hc⟩ := precision_price ((by decide : 0 < 9).trans_le h.nine_le)
      h.large hU hk
    exact (local_conjugates hp a U ht f hF hb).trans hc
  exact ⟨⟨conjugates p a,conjugates (Prob.unif V) a,a.support.card,hf,hs',
    h₁ _,h₁ _,fun t _ g => conj_invariant a t g,h₂⟩,rfl⟩

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitBoard
section

/-! # Retaining the support information of the chosen board

For the later count all the selected letters must remain genuine
conjugates of the given element. Keep the positive probability assertion
from the selection step on short orbits.
-/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Real Law LowDegree WordBall Twelve Complement
open Hexagon Hexagon.Anchor Hexagon.Induct Hexagon.Route Hexagon.Route.Path
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n k W R i : ℕ}
  {S : Finset (Perm V)} {p : Prob V} {a : Perm V} {P : Tuple V i}

def Good (w : Witness S R P) :=
  ∃ k : ℕ, (k:ℝ) ≤ (log (Fintype.card V))^2 ∧
    ∃ H : List (Perm V), H.length = 100000 ∧
      (∀ g ∈ H, w.κ.w g ≠ 0) ∧
        ∃ (r : Fin k → V) (Y : Finset V), 99*(Fintype.card V-i) ≤ 100*Y.card ∧
          ∀ y ∈ Y, ∃ j, (orbits H).r (r j) y

theorem positive_board (w : Witness S R P) (a B : ℝ) (r : ℕ) (hb : 0 < B)
    (hsize : 4*((outside P).card:ℝ) ≤ Real.log (Fintype.card V)^2*B)
    (h : ∀ x ∈ outside P,
      ∑ b : Board V, wt w.κ b * Route.score B (row (outside P) a b r (start x)) ≤ 1/200) :
    Good w := by
  let p (b : Board V) x := row (outside P) a b r (start x)
  let F (b : Board V) := ∑ x ∈ outside P, Route.score B (p b x)
  let M := ((outside P).card:ℝ)/200
  have hu : ∑ b, wt w.κ b * F b ≤ M := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    unfold M
    ring
  obtain ⟨b,hb',hf⟩ := pick (wt w.κ) F M (wt_nn w.κ) (weight_one w.κ) hu
  obtain ⟨k,hk,t,Y,hy,hh⟩ := Route.extract (outside P) (orbits (letters b)) B _ hb hsize (p b)
    (fun x hx => reached (outside P) a b r (start x) hx) hf
  rw [← Fintype.card_coe,Complement.card] at hy
  refine ⟨k,hk,letters b,Path.length b,?_,t,Y,hy,hh⟩
  intro g hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
  exact fun he => hb'.ne' (prod_eq_zero (mem_univ j) he)

theorem cover (h : Frame S) (w : Witness S R P) : Good w := by
  have hbig := long_log h.pos h.logs
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hh := w.many
  have hd : (Fintype.card V:ℝ) ≤ 2*w.d := by
    exact_mod_cast (show Fintype.card V ≤ 2*w.d by omega)
  have hn' : (Fintype.card V:ℝ) ≤ 2*N P := by linarith only [hd,(speed w).2.1]
  obtain ⟨c⟩ := Route.costs hn hbig hn' (Nat.cast_le.mpr (card_le_univ (outside P)))
  exact positive_board w (factor w) c.bonus c.r c.start c.count (Path.expectation w c)

theorem short_conjugates (h : Frame S) (ha : a ∈ ball S W) (hm : a ≠ 1)
    (hsm : ¬ Small S (30*W)) (hk : mark (Fintype.card V) ≤ k)
    (hp : Precise p k) (hs : p.Supported S W) :
    ∃ b : ℕ, (b:ℝ) ≤ log (Fintype.card V)^2 ∧
      ∃ H : List (Perm V), H.length = 100000 ∧
        (∀ g ∈ H, ∃ t ∈ ball S W, t*a*t⁻¹ = g) ∧
          ∃ (r : Fin b → V) (Y : Finset V), 49*Fintype.card V ≤ 100*Y.card ∧
            ∀ y ∈ Y, ∃ j, (orbits H).r (r j) y := by
  let P : Tuple V 0 := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
  obtain ⟨w,hw⟩ := model h ha hm hsm hk hp hs P
  obtain ⟨b,hb,H,hH,hg,r,Y,hy,hc⟩ := cover h w
  refine ⟨b,hb,H,hH,?_,r,Y,by omega,hc⟩
  intro g h'
  obtain ⟨t,ht,ht'⟩ := conj_support (show (conjugates p a).w g ≠ 0 by rw [← hw]; exact hg g h')
  exact ⟨t,hs t ht,ht'⟩

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitCount
section

/-! # Counting conjugates by the orbit representatives

A single encoding remembers all the representative images and
all the conjugates simultaneously, without a pigeonhole step.
-/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Real Law LowDegree WordBall Twelve
open Hexagon Hexagon.Anchor Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {W b q : ℕ}
  {S : Finset (Perm V)} {a : Perm V}

lemma fixed_formula (a : Perm V) : fixed a = Fintype.card V - a.support.card := by
  have he : univ.filter (fun x => a x = x) = a.supportᶜ := by
    ext x; simp [Perm.mem_support]
  rw [fixed,he,card_compl]

lemma fixed_conjugate (g a : Perm V) : fixed (g*a*g⁻¹) = fixed a := by
  rw [fixed_formula,fixed_formula,conjugate_size]

def family (S : Finset (Perm V)) (W : ℕ) :=
  (ball S (5*W)).filter (fun g => (Fintype.card V:ℝ)^(1-tau) ≤ (fixed g:ℝ))

lemma family_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W)
    (hf : (Fintype.card V:ℝ)^(1-tau) ≤ (fixed a:ℝ))
    {g t : Perm V} (hg : g ∈ ball S W) (ht : t ∈ ball S W) :
    g*(t*a*t⁻¹)*g⁻¹ ∈ family S W := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact ball_mono (by omega : W+3*W+W ≤ 5*W)
      (mul_mem (mul_mem hg (conj_mem hs ha ht)) (inv_mem hs hg))
  rw [fixed_conjugate,fixed_conjugate]
  exact hf

theorem encoding_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsm : ¬ Small S (30*W))
    (ha : a ∈ ball S W) (hf : (Fintype.card V:ℝ)^(1-tau) ≤ (fixed a:ℝ))
    (H : List (Perm V)) (hH : ∀ g ∈ H, ∃ t ∈ ball S W, t*a*t⁻¹ = g)
    (r : Fin b → V) (Y : Finset V) (hy : 49*Fintype.card V ≤ 100*Y.card)
    (hc : ∀ y ∈ Y, ∃ j, (orbits H).r (r j) y) :
    (ball S W).card ≤ Fintype.card V ^ b * (family S W).card ^ H.length := by
  have hmem (g : ↥(ball S W)) (h : Perm V) (hh : h ∈ H) :
      g.val*h*g.val⁻¹ ∈ family S W := by
    obtain ⟨t,ht,rfl⟩ := hH h hh
    exact family_mem hs ha hf g.property ht
  let code : ↥(ball S W) → (Fin b → V) × (Fin H.length → ↥(family S W)) :=
    fun g => (fun i => g.val (r i),fun j =>
      ⟨g.val*(H.get j)*g.val⁻¹,hmem g _ (H.get_mem j)⟩)
  have hn : ¬ Small S (12*W) := by
    rintro ⟨z,hz,hz',he⟩
    exact hsm ⟨z,ball_mono (by omega) hz,hz',he⟩
  have hi : Function.Injective code := by
    intro g g' h
    refine Subtype.ext (Last.determined hs hn hy hc
      (ball_mono (by omega) g.property) (ball_mono (by omega) g'.property) ?_ ?_)
    · exact fun i => congrArg (fun t => t.1 i) h
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    exact congrArg (fun t => (t.2 i).val) h
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective code hi

theorem estimate (h : Frame S) (hB : 0 < (family S W).card)
    (hq : q = 100000) (hb : (b:ℝ) ≤ exponent S W / 2)
    (hc : (ball S W).card ≤ Fintype.card V ^ b * (family S W).card ^ q) :
    (Fintype.card V:ℝ)^(exponent S W / 200000) ≤ (family S W).card := by
  let n := Fintype.card V
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hl : 0 < log n := h.pos
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hB
  have ha : 0 < ((ball S W).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem S W⟩)
  have hh := log_le_log ha (Nat.cast_le.mpr hc)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_pow,log_pow,hq,Nat.cast_ofNat] at hh
  have he : log (ball S W).card = exponent S W * log n :=
    (div_mul_cancel₀ _ hl.ne').symm
  rw [he] at hh
  apply (log_le_log_iff (rpow_pos_of_pos hn _) hp).mp
  rw [Real.log_rpow hn]
  change exponent S W * log n ≤ (b:ℝ) * log n + _ at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hb hl.le]

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitAbundance
section

/-! # Page A3, many conjugates with many fixed points

Only the lower volume bound at the original radius and the current
precision are needed. The test excluding small support is unchanged.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real Law LowDegree WordBall Sixteen Hexagon Hexagon.Induct
open Orbit
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {U W k : ℕ}
  {S : Finset (Perm V)}

theorem sources (h : Start S U) (hw : U ≤ W) (hm : Many S W)
    (hk : mark (Fintype.card V) ≤ k) (he : ExactAt S W k)
    (hs : ¬ Small S (30*W)) : Sources S W := by
  obtain ⟨a,ha,hne,hf⟩ := hm
  obtain ⟨p,hp,hp'⟩ := he
  obtain ⟨b,hb,H,hH,hH',r,Y,hy,hc⟩ := short_conjugates h.frame ha hne hs hk hp' hp
  have hB : 0 < (family S W).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ball_mono (by omega) ha,hf⟩⟩
  have hl := h.volume.trans (exp_mono S h.frame.large hw)
  have hb' : (b:ℝ) ≤ exponent S W / 2 := by
    have hh := hb.trans (mark_room h.frame.large).2
    linarith only [hh,hl,Nat.cast_nonneg (α:=ℝ) b]
  have hh := encoding_count h.frame.symm hs ha hf H hH' r Y hy hc
  exact ⟨family S W,filter_subset _ _,estimate h.frame hB hH hb' hh,
    fun _ hx => (mem_filter.mp hx).2⟩

theorem abundance : ∃ n₀ : ℕ, Abundance n₀ := by
  refine ⟨0,?_⟩
  intro X _ _ S U W k _ h hw hm hk _ _ he _ hs
  exact sources h hw hm hk he hs

end
end PolyDiam.ManyStep

end

-- PolyManyVerified
section

/-! # A3–A11. The slow step in the presence of many fixed points -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct


/-- The small saving is retained even across an arbitrarily long gap
between the measured volume and the current precision degree. -/
theorem verified : ∃ n₀ : ℕ, ManySlow n₀ := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (Real.exp (10^240))
  refine ⟨n₀,?_⟩
  intro V _ _ S U W k hn h hu hm hk hk' ht he hg hs
  have hL : (10:ℝ)^240 ≤ log (Fintype.card V) := by
    rw [← Real.log_exp ((10:ℝ)^240)]
    exact Real.log_le_log (Real.exp_pos _) (hn₀.le.trans (Nat.cast_le.mpr hn))
  exact slow h.frame hL hk hk' ht he hs
    (sources h hu hm hk he hs) (Entropy.limit h hu hk hk' ht he hs hg)

end
end PolyDiam.ManyStep


end

end
