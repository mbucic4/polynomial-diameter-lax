import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch022
import Lax998107Proofs.DiameterBatch019
import Lax998107Proofs.DiameterBatch025
import Lax998107Proofs.DiameterBatch023
import Lax998107Proofs.DiameterBatch026
import Lax998107Proofs.DiameterBatch027
import Lax998107Proofs.SixMix
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lax998107Proofs

section
open Finset

/-- Compare sums by injecting the first index set into the second. -/
theorem sum_le_sum_of_injOn {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {t : Finset κ} {f : ι → ℝ} {g : κ → ℝ}
    (e : ι → κ) (hi : Set.InjOn e ↑s) (hs : s.image e ⊆ t)
    (hle : ∀ i ∈ s, f i ≤ g (e i)) (hn : ∀ j ∈ t, j ∉ s.image e → 0 ≤ g j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  calc
    _ ≤ ∑ i ∈ s, g (e i) := sum_le_sum hle
    _ = ∑ j ∈ s.image e, g j := (sum_image hi).symm
    _ ≤ ∑ j ∈ t, g j := sum_le_sum_of_subset_of_nonneg hs hn

end

-- HexLastMiddle.lean
section

/-! # The second range of Proposition 6

Only the original accuracy extension and centralizer bound are needed.
We retain a single word with many fixed points throughout this range.
-/
namespace Hexagon.Middle
open Equiv Real WordBall Sixteen BoundaryDecay
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {f : Perm V} {W D : ℕ} {H : ℝ}

noncomputable def target (n : ℕ) := exp (log n/log (log n))

theorem target_le {n : ℕ} (hp : 0 < (n:ℝ)) (hL : 0 < log n)
    (ha : 100000 ≤ log (log n)) :
    target n ≤ (n:ℝ)^((1:ℝ)/1000) := by
  rw [target,rpow_def_of_pos hp,exp_le_exp,← mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [ha])) hL.le

theorem fixed_gain (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ log (Fintype.card V)) (ha : 100000 ≤ log (log (Fintype.card V)))
    (hH : 10^30 ≤ H) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ target (Fintype.card V))
    (hf : f ∈ ball S W) (hlo : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ (fixed f).card)
    (hup : ((fixed f).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hr : Sixteen.Ready S (rad W (log (Fintype.card V)) 10) ⌊(1-eta)*exponent S W⌋₊) :
    let L := log (Fintype.card V)
    exponent S W*(1+1/10^10) ≤ exponent S (rad W L 13) ∨
      Child S (rad W L 12) H (2/5*L) := by
  intro L
  let T := exponent S W
  let n := Fintype.card V
  let k := ⌊(1-eta)*T⌋₊
  have hl : 100000000 ≤ L := hL
  have hp : 0 < L := by linarith only [hl]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le (two_le n hL))
  have hb : 10^30*L ≤ T := (mul_le_mul_of_nonneg_right hH hp.le).trans hT
  have ht₀ : 0 < T := by linarith only [hl,hb]
  have hfp := (rpow_pos_of_pos hn _).trans_le hlo
  have hlog : 49/100*L ≤ log (fixed f).card := by
    have hh := log_le_log (rpow_pos_of_pos hn _) hlo
    rwa [log_rpow hn] at hh
  have hk : (9999/10000:ℝ)*T ≤ k ∧ T-(k:ℝ) ≤ (1/10^11:ℝ)*k := by
    have hfl : (1-eta)*T < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold eta at hfl
    constructor <;> linarith only [hfl,hb,hl]
  have hk₁ : 1 ≤ k := by
    exact_mod_cast (show (1:ℝ) ≤ k by linarith only [hk.1,hb,hl])
  have hu : (k:ℝ) ≤ ((fixed f).card:ℝ)^((1:ℝ)/3) := by
    have hu' : (k:ℝ) ≤ T :=
      (Nat.floor_le (mul_nonneg (by norm_num [eta]) ht₀.le)).trans
        (mul_le_of_le_one_left ht₀.le (by norm_num [eta]))
    refine (hu'.trans (ht.trans (target_le hn hp ha))).trans ?_
    rw [← log_le_log_iff (rpow_pos_of_pos hn _) (rpow_pos_of_pos hfp _),
      log_rpow hn,log_rpow hfp]
    change 1/1000*L ≤ _
    linarith only [hlog,hp]
  have hcost : (T-k)*L ≤ (1/10^8:ℝ)*k*log (fixed f).card := by
    linarith only [mul_le_mul_of_nonneg_right hk.2 hp.le,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg k) hp.le]
  obtain ⟨σ,hσ,_,hacc⟩ := hr
  have h := many_fixed hs f (ball_mono (rad_base W 12 hL) hf)
    hL hH hT (by linarith only [hl] : 10 ≤ 2/5*L) (by linarith only [hlog,hp])
    hup hk.1 hu hcost (by
      intro a b
      obtain ⟨g,hg,he⟩ := reach_accurate hs hk₁ hσ hacc a b
      exact ⟨g,ball_mono (rad_factor W hL (by decide) (by decide)) hg,he⟩)
  refine h.imp_left fun hg => (le_div_iff₀ hp).mpr ?_
  refine le_trans ?_ (hg.trans (log_ball_mono S (rad_factor W hL (by decide) (by decide))))
  change T * _ * L ≤ T*L + _*T*(_*L)
  linarith only [mul_nonneg ht₀.le hp.le]

end Hexagon.Middle

end

-- HexLastMiddleStep.lean
section

/-! # A step increasing either volume or accuracy in the second range -/
namespace Hexagon.Middle
open Equiv Real WordBall Sixteen BoundaryDecay
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {f : Perm V} {W D : ℕ} {H : ℝ}

theorem step (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V)
    (hL : 100000000 ≤ log (Fintype.card V)) (ha : 100000 ≤ log (log (Fintype.card V)))
    (hH : 10^30 ≤ H) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ target (Fintype.card V))
    (hf : f ∈ ball S W) (hlo : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ (fixed f).card)
    (hup : ((fixed f).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hd : (100/alpha)*log (Fintype.card V) ≤ D) (hdn : D ≤ Fintype.card V)
    (hdt : (D:ℝ) ≤ target (Fintype.card V)) (hr : Sixteen.Ready S W D)
    (hns : ¬ Small S (2*W)) :
    let n := Fintype.card V
    let L := log n
    let R := rad W L 13
    Child S (rad W L 12) H (2/5*L) ∨
      ∃ e : ℕ, D ≤ e ∧ e ≤ n ∧ (e:ℝ) ≤ target n ∧ Sixteen.Ready S R e ∧
        log (exponent S W) + log D + 1/10^22 ≤ log (exponent S R) + log e := by
  intro n L R
  let T := exponent S W
  let J := ⌊(1-eta)*T⌋₊
  have hl : 0 < L := by unfold L n; linarith only [hL]
  have hp : 0 < T := (mul_pos (by linarith only [hH] : 0 < H) hl).trans_le hT
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 9).trans_le hn)
  have h : NoSmall S W := by
    intro g hg hne
    by_contra! hle
    apply hns
    refine ⟨g,hg,hne,?_⟩
    rwa [show g.support = Finset.univ.filter (fun x => g x ≠ x) by ext; simp]
  have hJ : (J:ℝ) ≤ (1-eta)*T := Nat.floor_le (mul_nonneg (by norm_num [eta]) hp.le)
  have hJT := hJ.trans (mul_le_of_le_one_left hp.le (by norm_num [eta]))
  have hcap := hJT.trans (ht.trans (target_le hn' hl ha))
  rcases extend_law hs h hL hd hdn hJ hcap hr with ⟨e,he,hej,hlog,hready⟩ | ⟨hfull,_⟩
  · have he' := (Nat.cast_le.mpr hej).trans hJT
    have hen : e ≤ n := Nat.cast_le.mp (he'.trans (exp_upper S W hn))
    refine Or.inr ⟨e,he.le,hen,he'.trans ht,
      hready.mono (rad_mono W hL (by decide : 10 ≤ 13)) le_rfl hen,?_⟩
    have hmono := log_le_log hp (exp_mono S hL (rad_base W 13 hL))
    rw [add_assoc]
    exact add_le_add hmono hlog
  rcases fixed_gain hs hL ha hH hT ht hf hlo hup hfull with hg | hc
  · refine Or.inr ⟨D,le_rfl,hdn,hdt,hr.mono (rad_base W 13 hL) le_rfl hdn,?_⟩
    have hh := log_le_log (mul_pos hp (by norm_num : (0:ℝ) < 1+1/10^10)) hg
    rw [log_mul hp.ne' (by norm_num)] at hh
    have hu : (1:ℝ)/10^22 ≤ log (1+1/10^10) :=
      le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
    change log T + log D + 1/10^22 ≤ log (exponent S (rad W (log (Fintype.card V)) 13)) + log D
    linarith only [hh,hu]
  exact Or.inl hc

end Hexagon.Middle

end

-- HexLastMoments.lean
section

/-! # Selecting one sample for the orbit bound

The two mass moments and the row collision sum enter linearly in the
mean of a single statistic. Markov's inequality is needed only over rows.
The three bounds are explicit sufficient forms of (25) for large n.
-/
namespace Hexagon.Last
open Finset
variable {I V : Type} [Fintype I] [Fintype V] {w : I → ℝ} {A : ℝ}

theorem expected_row (hA : 0 ≤ A) (hw : ∑ i, w i = 1) (p : I → V → ℝ)
    (h₁ : 1-1/10000 ≤ ∑ i, w i * (∑ y, p i y))
    (h₂ : (∑ i, w i * (∑ y, p i y)^2) ≤ 1+1/5000)
    (h₃ : (Fintype.card V:ℝ)*(∑ i, w i * (∑ y, (p i y)^2)) ≤ A/1000) :
    (∑ i, w i * rowCost A (p i)) ≤ A/400 := by
  have he (i : I) : w i * rowCost A (p i) =
      A*(w i - 2*(w i * (∑ y, p i y)) + w i * (∑ y, p i y)^2) +
      (Fintype.card V:ℝ)*(w i * (∑ y, (p i y)^2)) := by
    unfold rowCost
    ring
  simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,hw]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hA,
    mul_le_mul_of_nonneg_left h₂ hA,hA]

theorem choose_rows (hA : 0 ≤ A) (hw : ∑ i, w i = 1) (hw₀ : ∀ i, 0 ≤ w i)
    (X : Finset V) (p : I → V → V → ℝ)
    (h₁ : ∀ x ∈ X, 1-1/10000 ≤ ∑ i, w i * (∑ y, p i x y))
    (h₂ : ∀ x ∈ X, (∑ i, w i * (∑ y, p i x y)^2) ≤ 1+1/5000)
    (h₃ : ∀ x ∈ X, (Fintype.card V:ℝ)*(∑ i, w i * (∑ y, (p i x y)^2)) ≤ A/1000) :
    ∃ i, 0 < w i ∧ (∑ x ∈ X, rowCost A (p i x)) ≤ (X.card:ℝ)*A/400 := by
  have h := sum_le_sum (s := X)
    (fun x hx => expected_row hA hw (fun i => p i x) (h₁ x hx) (h₂ x hx) (h₃ x hx))
  rw [sum_comm,sum_const,nsmul_eq_mul,← mul_div_assoc] at h
  simp only [← mul_sum] at h
  let B := (X.card:ℝ)*A/400
  by_contra! he
  have hle (i : I) : w i * B ≤ w i * (∑ x ∈ X, rowCost A (p i x)) := by
    rcases (hw₀ i).eq_or_lt with h₀ | h₀
    · rw [← h₀,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (he i h₀).le h₀.le
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! hn
    have hu := sum_nonpos (s := univ) (fun i _ => hn i)
    linarith only [hw,hu]
  have hu := sum_lt_sum (s := univ) (fun i _ => hle i)
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (he i hi) hi⟩
  rw [← sum_mul,hw,one_mul] at hu
  exact hu.not_ge h

end Hexagon.Last

end

-- HexLastOrbits.lean
section

/-! # The centralizer injection of Lemma 11

We use the orbit equivalence of `Twelve.orbits`. Its equivalence with
orbits of the generated subgroup is `Thirteen.orbit_iff_generated`.
-/
namespace Hexagon.Last
open Equiv WordBall Finset LowDegree Twelve
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R b q k : ℕ}

/-- The orbit input needed in Lemma 11. Coverage of 49 percent of all points
already suffices, with no condition on the remaining orbits. -/
def OrbitCover (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) (q b : ℕ) : Prop :=
  ∃ H : List (Perm V), H.length = q ∧
    (∀ h ∈ H, h ∈ ball S (4*R) ∧ ∀ i, h (P i) = P i) ∧
    ∃ (r : Fin b → V) (Y : Finset V), 49*Fintype.card V ≤ 100*Y.card ∧
      ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y

theorem determined (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : ¬ Small S (12*R))
    {H : List (Perm V)} {r : Fin b → V} {Y : Finset V}
    (hy : 49*Fintype.card V ≤ 100*Y.card)
    (hcover : ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y)
    {a d : Perm V} (ha : a ∈ ball S (6*R)) (hd : d ∈ ball S (6*R))
    (hr : ∀ i, a (r i) = d (r i))
    (he : ∀ h ∈ H, a*h*a⁻¹ = d*h*d⁻¹) : a = d := by
  let v := d⁻¹*a
  have hv : v ∈ ball S (12*R) :=
    ball_mono (by omega : 2*(6*R) ≤ 12*R) (quotient_mem hs ha hd)
  have hc (h : Perm V) (hh : h ∈ H) : v*h = h*v := by
    have hh' := congrArg (fun g : Perm V => d⁻¹*g*a) (he h hh)
    simpa only [v,mul_assoc,inv_mul_cancel,inv_mul_cancel_left,
      mul_one] using hh'
  let P (z : V) := v z = z
  have hstep (h : Perm V) (hh : h ∈ H) (z : V) : P z ↔ P (h z) := by
    have hcomm : v (h z) = h (v z) := congrArg (fun g : Perm V => g z) (hc h hh)
    unfold P
    rw [hcomm,h.injective.eq_iff]
  have hfix (y : V) (h : y ∈ Y) : v y = y := by
    obtain ⟨i,hi⟩ := hcover y h
    apply (hi P hstep).mp
    change d.symm (a (r i)) = r i
    rw [hr,d.symm_apply_apply]
  by_contra hne
  apply hn
  refine ⟨v,hv,fun h => hne (inv_mul_eq_one.mp h).symm,?_⟩
  have hu : v.support ⊆ univ \ Y := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (Perm.mem_support.mp hz) (hfix z h)⟩
  have hb := card_le_card hu
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hb
  omega

end Hexagon.Last

end

-- HexLastRadius.lean
section

/-! # Word-length cost in the last range

We charge the `19`-fold increases, the last search up to radius `12 W`,
and the previously verified small-support bound `n^400` separately.
-/
namespace Hexagon.Last
open Real

noncomputable def cost (c : ℝ) : ℝ := 822 + 18*((2+c)/c)

variable {c δ : ℝ} {j n : ℕ}

theorem cost_pos (hc : 0 < c) : 0 < cost c := by
  unfold cost
  positivity

theorem radius (W : ℕ) (hL : 1 ≤ log n)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hj : (j:ℝ) ≤ ((2+c)/c)*log n*log (1/δ)) :
    12*(19^j*W)*n^400 ≤ ⌊(W:ℝ)*exp (cost c*log n*log (1/δ))⌋₊ := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hL
    norm_num at hL
  have hl : 0 < log n := zero_lt_one.trans_le hL
  have hδ : 1/2 ≤ log (1/δ) := by
    rw [one_div δ,log_inv]
    linarith only [hd',log_le_sub_one_of_pos hd]
  have h₁ : (12:ℝ)*19^j*(n:ℝ)^400 ≤ exp (cost c*log n*log (1/δ)) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 19))
      (Nat.cast_nonneg j)
    have h₃ := mul_le_mul_of_nonneg_left hδ hl.le
    have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)
    unfold cost
    linarith only [h₄,h₂,h₃,hL,hj]
  apply Nat.le_floor
  push_cast
  exact (show (12:ℝ)*(19^j*W)*(n:ℝ)^400 = W*(12*19^j*(n:ℝ)^400) by ring).trans_le
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))

end Hexagon.Last


end

-- HexLastRun.lean
section

/-! # Running the second range from a retained accurate law -/
namespace Hexagon.Middle
open Real WordBall Equiv Sixteen BoundaryDecay
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {f : Perm V} {W D : ℕ} {H : ℝ}

theorem run (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V)
    (hL : 100000000 ≤ log (Fintype.card V)) (ha : 100000 ≤ log (log (Fintype.card V)))
    (hH : 10^30 ≤ H) (hw : 1 ≤ W) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (hf : f ∈ ball S W) (hlo : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ (fixed f).card)
    (hup : ((fixed f).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hd : (100/alpha)*log (Fintype.card V) ≤ D) (hdn : D ≤ Fintype.card V)
    (hdt : (D:ℝ) ≤ target (Fintype.card V)) (hr : Sixteen.Ready S W D) :
    let n := Fintype.card V
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^26*log n ∧
      (Small S R ∨ Child S R H (2/5*log n) ∨ target n ≤ exponent S R) := by
  intro n
  let L := log n
  let Good (R d : ℕ) := D ≤ d ∧ d ≤ n ∧ (d:ℝ) ≤ target n ∧ Sixteen.Ready S R d
  let Done (R : ℕ) := Small S R ∨ Child S R H (2/5*L) ∨ target n ≤ exponent S R
  have ht (R : ℕ) (h : W ≤ R) := hT.trans (exp_mono S hL h)
  refine loop (exponent S) Good Done hL hw
    (show Good W D from ⟨le_rfl,hdn,hdt,hr⟩) ?_ (fun _ _ h => Or.inr (Or.inr h)) ?_
  · intro R d h hg
    have ht' : 1 ≤ H*log (Fintype.card V) := by
      have h₁ := mul_le_mul hH hL (by norm_num) (by linarith only [hH])
      linarith only [h₁]
    have hd' : 1 ≤ D := by
      norm_num [alpha,eta] at hd
      exact_mod_cast (show (1:ℝ) ≤ D by linarith only [hd,hL])
    exact ⟨ht'.trans (ht R h),hd'.trans hg.1,hg.2.2.1⟩
  intro R d h hg hrt
  obtain ⟨hdd,hdn',hdt',hr'⟩ := hg
  have hR := hw.trans h
  have hd' := hd.trans (Nat.cast_le.mpr hdd)
  have h₂ : 2*R ≤ rad R L 13 := by
    simpa only [rad,pow_zero,mul_one] using
      rad_factor R hL (by decide : 2 ≤ 100000000) (by decide : 0 < 13)
  have hc := rad_cost R 13 L hR (by decide) hL
  by_cases hns : Small S (2*R)
  · have hp : 0 < ((2*R:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    exact Or.inl ⟨2*R,by omega,(log_le_log hp (Nat.cast_le.mpr h₂)).trans hc,Or.inl hns⟩
  rcases step hs hn hL ha hH (ht R h) hrt (ball_mono h hf) hlo hup hd' hdn' hdt' hr' hns with
    hchild | ⟨e,he,hen,het,he',hgain⟩
  · exact Or.inl ⟨rad R L 12,rad_base R 12 hL,rad_cost R 12 L hR (by decide) hL,
      Or.inr (Or.inl hchild)⟩
  · exact Or.inr ⟨rad R L 13,e,by omega,hc,⟨hdd.trans he,hen,het,he'⟩,hgain⟩

end Hexagon.Middle

end

-- HexLastScale.lean
section

/-! # Uniform numerical estimates for the prefix length in Proposition 5

For the large degree range the bound below absorbs a loss of `L²` in the
base-`n` logarithm, so in particular any fixed multiple of `L` once `L`
exceeds that multiple.
-/
namespace Hexagon.Last
open Real
variable {L T x : ℝ} {k : ℕ}

theorem threshold (hL : 100000000 ≤ L) (hT : exp (L/log L) ≤ T) :
    6 ≤ log T ∧ L^4 ≤ T := by
  have hl : 0 < L := by linarith only [hL]
  have ht := (exp_pos _).trans_le hT
  have ha : 2 ≤ log L := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^4)
      (by linarith only [hL] : (2:ℝ)^4 ≤ L)
    rw [log_pow] at h
    push_cast at h
    linarith only [h,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := log_le_sub_one_of_pos (show 0 < √(√L) by positivity)
  rw [log_sqrt (sqrt_nonneg L),log_sqrt hl.le] at h₁
  have h₂ : (log L)^2 ≤ 16*√L := by
    have hb := pow_le_pow_left₀ (by linarith only [ha] : 0 ≤ log L)
      (by linarith only [h₁] : log L ≤ 4*√(√L)) 2
    rw [mul_pow,sq_sqrt (sqrt_nonneg L)] at hb
    linarith only [hb]
  have h₃ : 64 ≤ √L := by
    nlinarith only [hL,sqrt_nonneg L,sq_sqrt hl.le]
  have h₄ : 4*log L ≤ L/log L := by
    apply (le_div_iff₀ (by linarith only [ha])).mpr
    nlinarith only [h₂,h₃,sq_sqrt hl.le]
  have hu := h₄.trans ((le_log_iff_exp_le ht).mpr hT)
  refine ⟨by linarith only [ha,hu],(log_le_log_iff (by positivity) ht).mp ?_⟩
  rw [log_pow]
  norm_num
  exact hu

/-- Rounding the prefix length loses at most another `η T`.
This includes both the cost of discarding orbit representatives and the
final passage from the gain on the prefix to the gain on the whole ball. -/
theorem prefix_bounds (hL : 100000000 ≤ L) (hT : exp (L/log L) ≤ T)
    (hu : T ≤ exp L) (hx : x*L = log T)
    (hk : k = ⌊(1-x/100000000)*T⌋₊) :
    6 ≤ log T ∧ T/2 ≤ k ∧ (k:ℝ) ≤ T ∧ L^2 ≤ x*k/6 ∧
      T*(1+x/400000) ≤ (1-x/100000000)*k + x*k/300000 := by
  obtain ⟨hlog,hpow⟩ := threshold hL hT
  have ht := (exp_pos _).trans_le hT
  have hl : 0 < L := by linarith only [hL]
  have hx' : 0 < x := pos_of_mul_pos_left (by linarith only [hx,hlog] : 0 < x*L) hl.le
  have hx₁ : x ≤ 1 := (mul_le_mul_iff_left₀ hl).mp
    (by linarith only [hx,(log_le_iff_le_exp ht).mpr hu])
  have hsize : 12*L^2 ≤ x*T := by
    calc
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)
      _ ≤ (x*L)*L^3 := by
        have he := mul_le_mul_of_nonneg_right
          (by linarith only [hlog,hx] : 1 ≤ x*L) (by positivity : 0 ≤ L^3)
        linarith only [he]
      _ = x*L^4 := by ring
      _ ≤ x*T := mul_le_mul_of_nonneg_left hpow hx'.le
  have hbig : 100000000 ≤ x*T := by nlinarith only [hsize,hL]
  have hfloor : (1-x/100000000)*T < (k:ℝ)+1 := hk ▸ Nat.lt_floor_add_one _
  have hi : (k:ℝ) ≤ (1-x/100000000)*T := by
    rw [hk]
    exact Nat.floor_le (mul_nonneg (by linarith only [hx₁]) ht.le)
  have hj : (k:ℝ) ≤ T := by linarith only [hi,hbig]
  have hlow : T/2 ≤ k := by
    linarith only [hfloor,hbig,mul_le_of_le_one_left ht.le hx₁]
  refine ⟨hlog,hlow,hj,?_,?_⟩
  · linarith only [hsize,mul_le_mul_of_nonneg_left hlow hx'.le]
  · have hdiff := mul_le_of_le_one_left (sub_nonneg.mpr hj) hx₁
    linarith only [hfloor,hbig,hdiff]

end Hexagon.Last

end

-- HexMain.lean
section

/-! # Reducing the new diameter bound to three estimates

Put all polynomial losses into a single constant, chosen before the
degree or the generators. Thus only one tuple length and one ball are
needed in the large-order case.
-/

namespace Hexagon
open Real Diameter WordBall Equiv Sixteen Seventeen
open scoped Pointwise

set_option exponentiation.threshold 512 in
theorem one_scale {H A C : ℝ} {b j d : ℕ}
    (hp : 0 < H) (hv : Volume H A d) (ho : LargeOrder (2*H+2) j d)
    (hb : BoundedOrder H b d)
    (c₁ : ((b*40:ℕ):ℝ) ≤ C) (c₂ : (b:ℝ)+A ≤ C)
    (c₃ : ((b+j+400:ℕ):ℝ) ≤ C) (c₄ : ((b+j:ℕ):ℝ)+A ≤ C)
    {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (h : Ready S) (hd : d ≤ Fintype.card V)
    (hx : 2*H+3 ≤ log (Fintype.card V)) :
    Covers S ⌊budget (Fintype.card V) C⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ n := (by decide : 1 ≤ 10^16).trans h.degree
  have hL : 100000000 ≤ log n := h.large
  have hr : 1 ≤ n^b := one_le_pow₀ hn
  by_cases cover : Covers S ((n^b)^40)
  · rw [← pow_mul] at cover
    exact cover.mono (power_cost hL c₁)
  by_cases bound : ∀ g ∈ ball S (n^b), orderOf g ≤ n^2
  · have hm : H * log n ≤ exponent S (n^b) := by
      apply (le_div_iff₀ (show 0 < log n by linarith only [hL])).mpr
      rw [mul_assoc,← sq]
      exact hb S hd h cover bound
    exact (hv S hd h _ hr hm).mono (mixed_cost hL c₂)
  push Not at bound
  obtain ⟨g,hg,hl⟩ := bound
  have result : Small S (n^b*n^j) ∨ Routes S ⌈(2*H+2)*log n⌉₊ (n^b*n^j) :=
    ho S hd h _ hr g hg hl
  rw [← pow_add] at result
  have hR : 1 ≤ n^(b+j) := one_le_pow₀ hn
  rcases result with small|routes
  · have hh : Covers S (n^(b+j)*n^400) := small_covers h hR small
    rw [← pow_add] at hh
    exact hh.mono (power_cost hL c₃)
  · have hm := routes_give_volume rfl h hp hx routes
    exact (hv S hd h _ hR hm).mono (mixed_cost hL c₄)

def AlternatingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      Covers (S ∪ S⁻¹) ⌊budget (Fintype.card V) C⌋₊

theorem diameter_of_inputs {H A : ℝ} {b j d₁ d₂ d₃ : ℕ}
    (hp : 0 < H) (hv : Volume H A d₁) (ho : LargeOrder (2*H+2) j d₂)
    (hb : BoundedOrder H b d₃) : AlternatingBound := by
  let d := max d₁ (max d₂ d₃)
  let N := max (max d (10^16)) ⌈exp (max 100000000 (2*H+3))⌉₊
  let C := max (2*(N.factorial:ℝ))
    (max ((b*40:ℕ):ℝ) (max ((b:ℝ)+A) (max ((b+j+400:ℕ):ℝ) (((b+j:ℕ):ℝ)+A))))
  have hC : 2*(N.factorial:ℝ) ≤ C := le_max_left _ _
  have hC' : 0 < C :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos N))) hC
  refine ⟨C,hC',?_⟩
  intro V _ _ hn S hS
  by_cases hn' : N ≤ Fintype.card V
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn'
    obtain ⟨hd,hbig⟩ := max_le_iff.mp h₁
    have hr := (le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < Fintype.card V) :
      (0:ℝ) < Fintype.card V)).mpr (Nat.ceil_le.mp h₂)
    obtain ⟨hL,hx⟩ := max_le_iff.mp hr
    obtain ⟨T,hT,hs,hfew,hgen,h9⟩ := generate (by omega) hS
    have h : Ready T := ⟨hs,hgen,hfew,h9,hbig,hL⟩
    have hcost : max ((b*40:ℕ):ℝ) (max ((b:ℝ)+A)
        (max ((b+j+400:ℕ):ℝ) (((b+j:ℕ):ℝ)+A))) ≤ C := le_max_right _ _
    obtain ⟨c₁,c₂,c₃,c₄⟩ : ((b*40:ℕ):ℝ) ≤ C ∧ (b:ℝ)+A ≤ C ∧
        ((b+j+400:ℕ):ℝ) ≤ C ∧ ((b+j:ℕ):ℝ)+A ≤ C := by
      simpa only [max_le_iff] using hcost
    apply Covers.subset (S := T) _ hT
    refine one_scale (d:=d) hp ?_ ?_ ?_ c₁ c₂ c₃ c₄ h hd hx
    · intro X _ _ P n hdn
      exact hv P ((le_max_left _ _).trans hdn)
    · intro X _ _ P n hdn
      exact ho P (((le_max_left _ _).trans (le_max_right _ _)).trans hdn)
    · intro X _ _ P n hdn
      exact hb P (((le_max_right _ _).trans (le_max_right _ _)).trans hdn)
  · intro g hg
    exact ball_mono (finite_cost hn (le_of_not_ge hn') hC) (factorial_bound hS hg)

end Hexagon


end

-- HexMultiplicity.lean
section

/-! # Fitting the number of rotation classes into the small-ball estimate -/
namespace Hexagon
open RotationWord Real
variable {n D d p : ℕ} {u h : ℝ}

theorem labels_cost (b : Budget n D u)
    (hp : (d:ℝ)^2 ≤ 128000 * (p:ℝ) * log n) :
    ((128^(d^2):ℕ):ℝ) ≤ u^p := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1 ≤ 100) b.degree)
  have ht : Real.log 128 ≤ 128 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hu := b.pos
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_pow]
  linarith only [hp,mul_le_mul_of_nonneg_left ht (sq_nonneg (d:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (log_nonneg hn),
    mul_le_mul_of_nonneg_left b.log (Nat.cast_nonneg (α:=ℝ) p)]

theorem multiplicity (b : Budget n D u) (hl : 0 < log n)
    (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h) :
    ((128^(d^2):ℕ):ℝ) ≤ u ∨
    ∃ p : ℕ, 1 ≤ p ∧ 100*(p:ℝ) ≤ u ∧
      4000*(p:ℝ)*(4*log n*h^2) ≤ d*(h/2) ∧ ((128^(d^2):ℕ):ℝ) ≤ u^p := by
  have hh' : 0 < h := lt_of_lt_of_le (one_div_pos.mpr hl) hh
  have hd' := (le_div_iff₀ hh').mp hd
  have hnn := Nat.cast_nonneg (α:=ℝ) d
  have hdL : (d:ℝ) ≤ 2*log n := by
    apply le_of_mul_le_mul_right _ hh'
    linarith only [(div_le_iff₀ hl).mp hh,hd']
  let p := ⌊(d:ℝ)^2 / (64000 * log n)⌋₊
  have hc : (p:ℝ)*(64000*log n) ≤ (d:ℝ)^2 :=
    (le_div_iff₀ (by positivity : 0 < 64000 * log n)).mp (Nat.floor_le (by positivity))
  have hf : (d:ℝ)^2 < ((p:ℝ)+1)*(64000*log n) :=
    (div_lt_iff₀ (by positivity : 0 < 64000 * log n)).mp (Nat.lt_floor_add_one _)
  by_cases h0 : p = 0
  · rw [h0,Nat.cast_zero] at hf
    left
    rw [← pow_one u]
    apply labels_cost b
    rw [Nat.cast_one]
    linarith only [hf,hl]
  have hp : 1 ≤ p := by omega
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  right
  refine ⟨p,hp,?_,?_,labels_cost b ?_⟩
  · have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 100).trans_le b.degree)
    have ha : 200*(p:ℝ) ≤ (d:ℝ) := by
      apply le_of_mul_le_mul_right _ hl
      linarith only [hc,mul_le_mul_of_nonneg_left hdL hnn,mul_nonneg hnn hl.le]
    linarith only [ha,hdL,b.lower,log_le_sub_one_of_pos hn]
  · have ha : 32000*(p:ℝ)*log n*h ≤ d := by
      linarith only [mul_le_mul_of_nonneg_right hc hh'.le,
        mul_le_mul_of_nonneg_left hd' hnn]
    linarith only [mul_le_mul_of_nonneg_right ha hh'.le]
  · linarith only [hf,mul_le_mul_of_nonneg_right hp' hl.le]

end Hexagon


end

-- HexObserveDecode.lean
section

/-! # Decoding a point from approximate real-valued predictions

Choose any point whose profile lies within the specified distance of
the given profile. Pair separation gives uniqueness. This avoids taking
a second sample from a conditional permutation law.
-/
namespace Hexagon.Observe
open Finset Five Law Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s C : ℕ} {ν : Prob V} {r : ℝ}

def loss (p q : Fin s → ℝ) := ∑ i, (p i - q i)^2

lemma loss_nn (p q : Fin s → ℝ) : 0 ≤ loss p q :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma loss_triangle (p q u : Fin s → ℝ) :
    loss p q ≤ 2*loss p u + 2*loss q u := by
  unfold loss
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (p i + q i - 2*u i)]

theorem decode (P : Fin m → V) (F : V → Fin s → ℝ)
    (A : (Fin m → V) → V → Fin s → ℝ) (U : Finset V) (hr : 0 < r)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 4*r ≤ loss (F x) (F y)) :
    ∃ d : (Fin m → V) → V → V, ∀ g : Perm V,
      r * (mistakes g (d (g ∘ P)):ℝ) ≤
        r*(Uᶜ.card:ℝ) + ∑ x, loss (F x) (A (g ∘ P) (g x)) := by
  classical
  let D (y : V) (q : Fin s → ℝ) :=
    if h : ∃ x ∈ U, loss (F x) q < r then h.choose else y
  have hd (y x : V) (q : Fin s → ℝ) (hx : x ∈ U) (hq : loss (F x) q < r) :
      D y q = x := by
    have h : ∃ z ∈ U, loss (F z) q < r := ⟨x,hx,hq⟩
    unfold D
    rw [dif_pos h]
    by_contra hn
    linarith only [hsep _ h.choose_spec.1 _ hx hn,hq,h.choose_spec.2,
      loss_triangle (F h.choose) (F x) q]
  refine ⟨fun Q y => D y (A Q y),?_⟩
  intro g
  let e x := loss (F x) (A (g ∘ P) (g x))
  let B := univ.filter fun x => r ≤ e x
  have he : mistakes g (fun y => D y (A (g ∘ P) y)) ≤ Uᶜ.card + B.card := by
    unfold mistakes
    refine le_trans ?_ (card_union_le Uᶜ B)
    refine card_le_card_of_injOn g.symm ?_ g.symm.injective.injOn
    intro y hy
    apply mem_union.mpr
    by_cases hx : g.symm y ∈ U
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun h => ?_⟩)
      unfold e at h
      rw [g.apply_symm_apply] at h
      exact (mem_filter.mp hy).2 (hd y _ _ hx h)
    exact Or.inl (mem_compl.mpr hx)
  have hb : r * (B.card:ℝ) ≤ ∑ x, e x := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => loss_nn _ _)
  have hc := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr he) hr.le
  rw [Nat.cast_add,mul_add] at hc
  exact hc.trans (add_le_add le_rfl hb)

theorem atom (hn : 2 ≤ Fintype.card V) (hs : Separated ν) (hr : 0 < r)
    (P : Fin m → V) (F : V → Fin s → ℝ)
    (A : (Fin m → V) → V → Fin s → ℝ) (U : Finset V)
    (hm : (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hu : 100*(Uᶜ.card:ℝ) ≤ 8*Fintype.card V)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 4*r ≤ loss (F x) (F y))
    (he : ν.E (fun g => ∑ x, loss (F x) (A (g ∘ P) (g x))) ≤ r*Fintype.card V/100) :
    ∃ g, Real.exp (-(C:ℝ)*(Real.log (Fintype.card V))^2) ≤ ν.w g := by
  obtain ⟨d,hd⟩ := decode P F A U hr hsep
  have hh := sum_le_sum (s := univ) fun g _ => mul_le_mul_of_nonneg_left (hd g) (ν.nonneg g)
  change ν.E _ ≤ ν.E _ at hh
  rw [ν.E_mul] at hh
  have hsum (c : ℝ) (f : Perm V → ℝ) :
      ν.E (fun g => c + f g) = c + ν.E f := by
    unfold Prob.E
    simp_rw [mul_add]
    rw [sum_add_distrib,← sum_mul,ν.total,one_mul]
  rw [hsum] at hh
  have he' : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh,he,mul_le_mul_of_nonneg_left hu hr.le,
      mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  obtain ⟨g,hg⟩ := Five.large_atom hn hm hs P d he'
  refine ⟨g,le_trans ?_ hg⟩
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)),sq]
  exact le_of_eq (congrArg Real.exp (by ring))

end
end Hexagon.Observe

end

-- HexObserveExchange.lean
section

/-! # Fourth moments via a transposition

For a sum F over the sample write D for the corresponding sum of
squares. Bound the drift of F⁴ + 100 D² under exchange of a sampled
and an unsampled point. No equality patterns of four indices enter.
-/
namespace Hexagon.Observe
open Finset Equiv
noncomputable section

def potential (F D : ℝ) := F^4 + 100*D^2

lemma exchange_step (F D u v : ℝ) (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    potential (F+(v-u)) (D+(v^2-u^2)) - potential F D ≤
      4*F^3*(v-u) + 200*D*(v^2-u^2) + (16*F^2+896)*(u^2+v^2) := by
  have hu' : u^2 ≤ 4 := by nlinarith only [abs_le.mp hu]
  have hv' : v^2 ≤ 4 := by nlinarith only [abs_le.mp hv]
  have hd : (v-u)^2 ≤ 2*(u^2+v^2) := by linarith only [sq_nonneg (v+u)]
  have hL : 0 ≤ u^2+v^2 := by positivity
  have hd' : (v-u)^4 ≤ 32*(u^2+v^2) := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hd 2,
      mul_le_mul_of_nonneg_right (add_le_add hu' hv') hL]
  have he : (v^2-u^2)^2 ≤ 8*(u^2+v^2) := by
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hu' hv') hL,
      mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  unfold potential
  linarith only [he,hd',mul_le_mul_of_nonneg_left hd (sq_nonneg F),
    sq_nonneg (F*(v-u)-(v-u)^2)]

lemma absorb_drift (F D Z : ℝ) (hz : 1/10^12 ≤ Z) :
    -4*F^3*F + 200*D*(20*Z-D) + (16*F^2+896)*(D+20*Z) ≤ 10^35*Z^2-F^4 := by

  have hh : 1 ≤ 10^24 * Z^2 := by linarith only [pow_le_pow_left₀ (by norm_num) hz 2]
  linarith only [sq_nonneg (F^2-8*D),sq_nonneg (F^2-160*Z),
    sq_nonneg (10*D-200*Z),sq_nonneg (D-448),sq_nonneg (Z-8960),
    sq_nonneg (F^2),sq_nonneg D,hh,sq_nonneg Z]

variable {V : Type} [Fintype V] [DecidableEq V]

lemma swap_sum (U : Finset V) (f : V → ℝ) {i j : V} (hi : i ∈ U) (hj : j ∈ Uᶜ) :
    ∑ k ∈ U, f (swap i j k) = (∑ k ∈ U, f k) + (f j - f i) := by
  have h : ∑ k ∈ U.erase i, f (swap i j k) = ∑ k ∈ U.erase i, f k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
    rw [swap_apply_of_ne_of_ne h₁ (fun he : k = j => mem_compl.mp hj (he ▸ h₂))]
  rw [← add_sum_erase U _ hi,swap_apply_left,h,← add_sum_erase U f hi]
  ring

lemma across_diff (U : Finset V) (f : V → ℝ) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (f j - f i) =
      U.card*(∑ j, f j) - (Fintype.card V:ℝ)*(∑ i ∈ U, f i) := by
  have he : (U.card:ℝ) + ((Uᶜ).card:ℝ) = Fintype.card V := by
    exact_mod_cast (show U.card+(Uᶜ).card = Fintype.card V by
      rw [card_compl]; have := card_le_univ U; omega)
  simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  rw [← sum_add_sum_compl U f,← he]
  ring

lemma across_add (U : Finset V) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (f i + f j) ≤
      (Fintype.card V:ℝ)*(∑ i ∈ U, f i) + U.card*(∑ j, f j) := by
  simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (sum_nonneg fun i _ => hf i)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i

end
end Hexagon.Observe

end

-- HexObserveExponential.lean
section

/-! # Direct exponential estimate for separation

The second and fourth moments control the Laplace transform of the
square. Multiplying this bound over independent tests gives separation
in squared distance without counting successful coordinates.
-/
namespace Hexagon.Observe
open Finset Real
noncomputable section
variable {J : Type} [Fintype J] {Z : ℝ}

def gap : ℝ := 1/10^64

lemma gap_pos : 0 < gap := by unfold gap; positivity
lemma gap_le : gap ≤ 1 := by unfold gap; norm_num

lemma negative_exp (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2 := by
  rw [exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity : 0 < x+1) (add_one_le_exp x)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_nonneg hx 3]

lemma fourth_diff (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x-y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x+y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (x^2-y^2)]

theorem laplace (w f g : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hz : 0 < Z)
    (hd : Z/100 ≤ ∑ j, w j * (f j - g j)^2)
    (hf : ∑ j, w j * f j ^ 4 ≤ 10^50 * Z^2)
    (hg : ∑ j, w j * g j ^ 4 ≤ 10^50 * Z^2) :
    (∑ j, w j * exp (gap - (f j - g j)^2 / (10^60*Z))) ≤ 1-gap := by
  let a := 10^60*Z
  have ha : 0 < a := by unfold a; positivity
  let u (j : J) := (f j - g j)^2 / a
  have hu (j : J) : 0 ≤ u j := by unfold u; positivity
  have hl : 100*gap ≤ ∑ j, w j * u j := by
    unfold u
    simp_rw [← mul_div_assoc]
    rw [← sum_div,le_div_iff₀ ha]
    unfold a gap
    linarith only [hd]
  have hh : ∑ j, w j * u j ^ 2 ≤ gap := by
    have h := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (fourth_diff (f j) (g j)) (hw j)
    simp_rw [← mul_assoc,mul_comm _ (8:ℝ),mul_assoc,mul_add] at h
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h
    unfold u
    simp_rw [div_pow,← pow_mul,← mul_div_assoc]
    rw [← sum_div,div_le_iff₀ (by positivity)]
    unfold a gap
    linarith only [h,hf,hg,sq_nonneg Z]
  have hu' : (∑ j, w j * exp (-u j)) ≤ 1 - 2*gap := by
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (negative_exp _ (hu j)) (hw j)).trans ?_
    simp_rw [mul_add,mul_sub,mul_one]
    rw [sum_add_distrib,sum_sub_distrib,ht]
    linarith only [hl,hh,gap_pos]
  have h₁ : 1-2*gap ≤ exp (-gap)*(1-gap) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-gap)) (sub_nonneg.mpr gap_le)
    linarith only [h,sq_nonneg gap]
  apply le_of_mul_le_mul_left _ (exp_pos (-gap))
  rw [mul_sum]
  refine le_trans ?_ (hu'.trans h₁)
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [mul_left_comm,← exp_add]
  unfold u a
  ring_nf

end
end Hexagon.Observe

end

-- HexObserveSecond.lean
section

/-! # The sampled second moment for arbitrary coefficients

Rescale by the Euclidean norm before using the almost uniform sampling
estimate. This gives a relative bound even for very small discrepancies.
-/
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ξ : Prob V}

/-- Equation (10), tested on a vector of sum zero. -/
theorem second (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (f : V → ℝ) (hf : ∑ z, f z = 0) :
    ξ.E (fun g => (∑ z ∈ U, f (g z))^2) ≤
      (2*U.card/(Fintype.card V:ℝ))*(∑ z, f z^2) := by
  let n := (Fintype.card V:ℝ)
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hp := zero_lt_one.trans_le hn'
  have hclose : Five.Close ξ 6 (n^(-50:ℝ)) := fun x y =>
    (hξ 6 le_rfl x y).trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
  let d := √(∑ z, f z^2)
  have hd : d^2 = ∑ z, f z^2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hd' : 0 ≤ d := sqrt_nonneg _
  have hle (z : V) : |f z| ≤ d := by
    apply le_of_sq_le_sq _ hd'
    rw [sq_abs,hd]
    exact single_le_sum (f := fun z => f z^2) (fun _ _ => sq_nonneg _) (mem_univ z)
  by_cases h₀ : U = ∅
  · simp [h₀,Prob.E_const]
  by_cases h : d = 0
  · have hzero (z : V) : f z = 0 := abs_nonpos_iff.mp ((hle z).trans_eq h)
    simp [hzero,Prob.E_const]
  have hpos := hd'.lt_of_ne (Ne.symm h)
  let a z := f z / d
  have ha (z : V) : |a z| ≤ 1 := by
    unfold a
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,one_mul]
    exact hle z
  have h₁ := sample_transfer hn hclose U a ha (r := 2) le_rfl
  have he (p : Prob V) : p.E (fun g => (∑ z ∈ U, f (g z))^2) =
      d^2*p.E (fun g => (∑ z ∈ U, a (g z))^2) := by
    rw [← p.E_mul]
    refine congrArg p.E (funext fun g => ?_)
    unfold a
    rw [← sum_div,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 h)]
  have h₂ := sample_variance U f 0 (by rw [hf,mul_zero])
  simp only [mul_zero,sub_zero] at h₂
  have hs : (1:ℝ) ≤ U.card := by
    exact_mod_cast (show 1 ≤ U.card from card_pos.mpr (nonempty_iff_ne_empty.mpr h₀))
  have h₃ : 1/n^2 ≤ U.card/n := by
    rw [div_le_div_iff₀ (by positivity) hp,sq,one_mul,← mul_assoc]
    exact le_mul_of_one_le_left hp.le (one_le_mul_of_one_le_of_one_le hs hn')
  have hu := mul_le_mul_of_nonneg_left ((abs_le.mp h₁).2.trans h₃) (sq_nonneg d)
  rw [mul_sub,← he,← he] at hu
  rw [← hd] at h₂ ⊢
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [h₂,hu]

end
end Hexagon.Observe

end

-- HexObserveSignal.lean
section

/-! # Labels, real-valued profiles, and mean prediction error -/
namespace Hexagon.Observe
open Finset Equiv Law Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s : ℕ}

abbrev Test (V : Type) := Fin 3 → V
abbrev Predictor (V : Type) (m : ℕ) := (Fin m → V) → V → Test V → ℝ
abbrev Profile (V : Type) := V → Test V → ℝ

def uniform (V : Type) [Fintype V] (_ : Test V) := (Fintype.card (Test V):ℝ)⁻¹

omit [DecidableEq V] in
lemma uniform_nn (b : Test V) : 0 ≤ uniform V b := by unfold uniform; positivity

omit [DecidableEq V] in
lemma uniform_total (hn : 0 < Fintype.card V) : ∑ b, uniform V b = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

def error (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) (b : Test V) :=
  ν.E fun g => ∑ x, (F x b - A (g ∘ P) (g x) (g ∘ b))^2

lemma error_nn (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) (b : Test V) :
    0 ≤ error ν P A F b :=
  sum_nonneg fun g _ => mul_nonneg (ν.nonneg g) (sum_nonneg fun _ _ => sq_nonneg _)

def price (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) :=
  ∑ b, uniform V b * error ν P A F b

lemma price_nn (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) :
    0 ≤ price ν P A F :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b) (error_nn _ _ _ _ _)

abbrev Label (m s : ℕ) := Fin m ⊕ (Fin s × Fin 3)

def list (P : Fin m → V) (q : Fin s → Test V) :
    Fin (Fintype.card (Label m s)) → V :=
  (Sum.elim P (fun a : Fin s × Fin 3 => q a.1 a.2)) ∘
    (Fintype.equivFin (Label m s)).symm

def recover (A : Predictor V m)
    (Q : Fin (Fintype.card (Label m s)) → V) (x : V) (i : Fin s) : ℝ :=
  let L := Q ∘ Fintype.equivFin (Label m s)
  A (fun j => L (.inl j)) x (fun k => L (.inr (i,k)))

omit [Fintype V] [DecidableEq V] in
lemma recover_image (A : Predictor V m) (P : Fin m → V) (q : Fin s → Test V)
    (g : Perm V) (x : V) (i : Fin s) :
    recover (s := s) A (g ∘ list P q) x i = A (g ∘ P) x (g ∘ q i) := by
  simp [recover,list,Function.comp_def]

lemma joint_error (ν : Prob V) (P : Fin m → V) (A : Predictor V m)
    (F : Profile V) (q : Fin s → Test V) :
    ν.E (fun g => ∑ x, loss (F x ∘ q) (recover (s := s) A (g ∘ list P q) (g x))) =
      ∑ i, error ν P A F (q i) := by
  unfold loss error Prob.E
  simp_rw [recover_image,Function.comp_apply]
  rw [sum_comm (s := univ) (t := univ) (f := fun i g =>
    ν.w g * ∑ x, (F x (q i) - A (g ∘ P) (g x) (g ∘ q i))^2)]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum,sum_comm]

def signal (U : Finset V) (c : V → Test V → V → ℝ) (h : Perm V) : Profile V :=
  fun x b => ∑ z ∈ U, c x b (h z)

/-- Pairwise mean-square separation on a subset of density at least 0.95. -/
def Spread (Z : ℝ) (F : Profile V) : Prop :=
  ∃ D : Finset V, 95*Fintype.card V ≤ 100*D.card ∧
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      Z/100 ≤ ∑ b, uniform V b * (F x b - F y b)^2

def moment (F : Profile V) (x : V) := ∑ b, uniform V b * F x b ^ 4

omit [DecidableEq V] in
lemma moment_nn (F : Profile V) (x : V) : 0 ≤ moment F x :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b) (by positivity)

end
end Hexagon.Observe

end

-- HexObserveTrials.lean
section

/-! # A logarithmic list of triples suffices for all pairs

The weight attached to a bad pair is bounded by a product. Hence the
sum of its weights over lists is a power of a one-test average.
-/
namespace Hexagon.Observe
open Finset Real Five
open scoped Classical
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] {s : ℕ} {Z : ℝ}

def distinguish (U : Finset V) (F : V → J → ℝ) (Z : ℝ) (q : Fin s → J) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (s:ℝ)*Z/10^4 ≤ loss (F x ∘ q) (F y ∘ q)

lemma weight_power (w a : J → ℝ) :
    ∑ q : Fin s → J, trials w q * exp (∑ i, a (q i)) =
      (∑ j, w j * exp (a j))^s := by
  let b (j : J) := w j * exp (a j)
  have h : (∑ j, w j * exp (a j))^s = ∏ _i : Fin s, ∑ j, b j := by
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [h,Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => b)]
  refine sum_congr rfl fun q _ => ?_
  unfold trials b
  rw [exp_sum,prod_mul_distrib]

omit [Fintype J] in
lemma small_loss (f g : J → ℝ) (q : Fin s → J) (hz : 0 < Z)
    (h : loss (f ∘ q) (g ∘ q) < (s:ℝ)*Z/10^4) :
    1 ≤ exp (∑ i, (gap - (f (q i) - g (q i))^2/(10^60*Z))) := by
  rw [one_le_exp_iff,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_div,sub_nonneg,div_le_iff₀ (by positivity)]
  simp only [loss,Function.comp_apply] at h
  unfold gap
  linarith only [h]

theorem select_tests (U : Finset V) (w : J → ℝ) (F : V → J → ℝ) (cost : J → ℝ)
    {B : ℝ} (hb : 0 < B) (hc : ∀ j, 0 ≤ cost j)
    (hn : 2 ≤ Fintype.card V) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hz : 0 < Z) (hs : 4*log (Fintype.card V) ≤ gap*(s:ℝ))
    (hfour : ∀ x ∈ U, ∑ j, w j * (F x j)^4 ≤ 10^50*Z^2)
    (hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Z/100 ≤ ∑ j, w j * (F x j - F y j)^2)
    (he : (s:ℝ) * ∑ j, w j * cost j ≤ B/3) :
    ∃ q : Fin s → J, distinguish U F Z q ∧ ∑ i, cost (q i) ≤ B := by
  let a (z : V × V) (j : J) := gap - (F z.1 j - F z.2 j)^2/(10^60*Z)
  let c (z : V × V) (q : Fin s → J) : ℝ :=
    if z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2 then
      trials w q * exp (∑ i, a z (q i)) else 0
  have hc' (z : V × V) (q : Fin s → J) : 0 ≤ c z q := by
    unfold c
    split
    · exact mul_nonneg (trials_nn w hw _) (exp_pos _).le
    exact le_rfl
  have hm (z : V × V) : ∑ q, c z q ≤ (1-gap)^s := by
    by_cases h : z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2
    · simp only [c,if_pos h]
      rw [weight_power]
      exact pow_le_pow_left₀ (sum_nonneg fun j _ => mul_nonneg (hw j) (exp_pos _).le)
        (laplace w _ _ hw ht hz (hpair _ h.1 _ h.2.1 h.2.2)
          (hfour _ h.1) (hfour _ h.2.1)) _
    · simp only [c,h,↓reduceIte,sum_const_zero]
      exact pow_nonneg (sub_nonneg.mpr gap_le) _
  have hq (q : Fin s → J) :
      trials w q ≤ (if distinguish U F Z q then trials w q else 0) + ∑ z, c z q := by
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun z _ => hc' z q)
    rename_i h
    unfold distinguish at h
    push Not at h
    obtain ⟨x,hx,y,hy,hxy,h⟩ := h
    rw [zero_add]
    refine le_trans ?_ (single_le_sum (f := fun z => c z q) (fun z _ => hc' z q)
      (mem_univ (x,y)))
    unfold c
    rw [if_pos (show x ∈ U ∧ y ∈ U ∧ x ≠ y from ⟨hx,hy,hxy⟩)]
    exact le_mul_of_one_le_right (trials_nn w hw q) (small_loss _ _ q hz h)
  have h := sum_le_sum (s := univ) fun q _ => hq q
  rw [trials_total w ht,sum_add_distrib,← sum_filter,sum_comm (f := fun q z => c z q)] at h
  have hu := sum_le_sum (s := univ) fun z _ => hm z
  rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← sq] at hu
  have half : 1/2 ≤ ∑ q ∈ (univ : Finset (Fin s → J)).filter (distinguish U F Z), trials w q := by
    linarith only [h,hu,logarithmic_trials hn gap_le hs]
  obtain ⟨q,h₁,h₂⟩ := Four.choose_trial (trials w) (fun q => ∑ i, cost (q i)) _ hb
    (trials_nn w hw) (fun q => sum_nonneg fun _ _ => hc _) half
    ((Four.trials_cost w cost ht).trans_le he)
  exact ⟨q,(mem_filter.mp h₁).2,h₂⟩

end
end Hexagon.Observe

end

-- HexOrderDisplace.lean
section

/-! # Sharp displacement inside a pointwise stabilizer

Retain the exact incidence ratio in Lemma 14. The integer hypothesis
allows a forbidden set of size zero and avoids logarithmic rounding. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {W k : ℕ}

lemma degree_ratio (hm : ∀ x ∉ F, ∀ y ∉ F,
      ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hU : ∀ x ∈ U, x ∉ F)
    (hh : ∀ g ∈ ball A ((k+1)*W), (∀ z ∈ F, g z = z) → ∃ x ∈ U, g x ∈ V)
    (hi : ∃ x ∉ F, (Fintype.card X - F.card)^k ≤
      (U.card*V.card)^k * degree U (configs A U F (k*W)) x) :
    ∃ y ∉ F, (Fintype.card X - F.card)^(k+1) ≤
      (U.card*V.card)^(k+1)*degree U (configs A U F ((k+1)*W)) y := by
  obtain ⟨x,hx,hhx⟩ := hi
  let M := configs A U F ((k+1)*W)
  let b := degree U (configs A U F (k*W)) x
  have hd (z : X) (hz : z ∈ Fᶜ) : b ≤ degree U M z := by
    obtain ⟨g,hg,hf,hxz⟩ := hm x hx z (mem_compl.mp hz)
    unfold M
    rw [show (k+1)*W = W + k*W by ring]
    exact degree_step U _ hg hf hxz
  have h₁ := degree_lower U M Fᶜ hd
  rw [card_compl] at h₁
  have hv : (V \ F).Nonempty := by
    obtain ⟨a,ha,hv⟩ := hh 1 (one_mem _ _) (fun _ _ => rfl)
    exact ⟨a,mem_sdiff.mpr ⟨hv,hU a ha⟩⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image _ (degree U M) hv
  have h₂ := degree_upper U M _ (config_hits hU hh) hmax
  refine ⟨y,(mem_sdiff.mp hy).2,?_⟩
  calc
    _ = (Fintype.card X - F.card)^k * (Fintype.card X - F.card) := pow_succ _ _
    _ ≤ ((U.card*V.card)^k*b)*(Fintype.card X - F.card) :=
      Nat.mul_le_mul_right _ hhx
    _ = (U.card*V.card)^k*((Fintype.card X - F.card)*b) := by ring
    _ ≤ (U.card*V.card)^k*(U.card * M.card) := Nat.mul_le_mul_left _ h₁
    _ ≤ (U.card*V.card)^k*(U.card*(V.card * degree U M y)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h₂.trans
        (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))))
    _ = _ := by rw [pow_succ]; ring

theorem displacement (hm : ∀ x ∉ F, ∀ y ∉ F,
      ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hU : ∀ x ∈ U, x ∉ F)
    (hk : (U.card*V.card)^k * (Fintype.card X)^U.card < (Fintype.card X - F.card)^k) :
    ∃ g ∈ ball A (k*W), (∀ z ∈ F, g z = z) ∧ ∀ x ∈ U, g x ∉ V := by
  by_cases hu : 0 < U.card
  swap
  · exact ⟨1,one_mem _ _,fun _ _ => rfl,by simp [card_eq_zero.mp (by omega : U.card = 0)]⟩
  by_contra! hf
  have hd (i : ℕ) (hi : i ≤ k) :
      ∃ x ∉ F, (Fintype.card X - F.card)^i ≤
        (U.card*V.card)^i * degree U (configs A U F (i*W)) x := by
    induction i with
    | zero =>
      simp only [pow_zero,one_mul,zero_mul]
      exact degree_start A hu hU
    | succ i ih =>
      refine degree_ratio hm hU ?_ (ih (by omega))
      exact fun g hg => hf g (ball_mono (Nat.mul_le_mul_right _ hi) hg)
  obtain ⟨x,_,hx⟩ := hd k le_rfl
  apply hk.not_ge
  refine hx.trans (Nat.mul_le_mul_left _ (le_trans (card_le_univ _) ?_))
  rw [Fintype.card_fun,Fintype.card_coe]

end HexOrder

end

-- HexOrderPosition.lean
section

/-! # A tuple step with a constant number of shorter tuple moves

Pin k-3 of the k points along with the two endpoints. One spare slot
suffices for a transitive action on the complement. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R d : ℕ} {x y x₀ y₀ : X}

theorem position (h : Routes A k W) (hk : 3 ≤ k)
    (h₀ : k ≤ Fintype.card X)
    (hs : (3*V.card)^d * (Fintype.card X)^3 < (Fintype.card X - k)^d) (hu : k ≤ U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hf : F.card = k) (hx : x ∉ F) (hy : y ∉ F) (hxy : x ≠ y) :
    ∃ g ∈ ball A (((1+d)*W)), g x = x₀ ∧ g y = y₀ ∧
      Disjoint (F.map g.toEmbedding) V ∧ (F.map g.toEmbedding \ U).card ≤ 3 := by
  obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq (by omega : k-3 ≤ F.card)
  obtain ⟨p,hpx,hpy,hp⟩ := pair_map (fun h => hx (ht h)) (fun h => hy (ht h))
    hxy (fun h => disjoint_left.mp hd h hx₀) (fun h => disjoint_left.mp hd h hy₀)
    hne (by omega)
  let P := insert x (insert y T)
  have hc : P.card < k := by
    have h₁ := card_insert_le x (insert y T)
    have h₂ := card_insert_le y T
    unfold P
    omega
  have hk' : k ≤ Fintype.card X := by omega
  obtain ⟨a,ha,hh⟩ := h.realize hk' hc.le p
  let H := P.map a.toEmbedding
  let B := (F \ T).map a.toEmbedding
  have hH : H.card < k := by simpa only [H,card_map] using hc
  have hb : B.card ≤ 3 := by
    unfold B
    rw [card_map,card_sdiff_of_subset ht]
    omega
  have hB (z : X) (hz : z ∈ B) : z ∉ H := by
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨hu,hut⟩ := mem_sdiff.mp hu
    change a.toEmbedding u ∉ P.map a.toEmbedding
    rw [mem_map']
    simp only [P,mem_insert]
    rintro (he|he|he)
    · exact hx (he ▸ hu)
    · exact hy (he ▸ hu)
    · exact hut he
  obtain ⟨b,hb',hfix,havoid⟩ :=
    displacement (V := V) (k := d) (h.pin hk' hH) hB
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right V.card hb) _)
        (Nat.pow_le_pow_right (by omega) hb)) (hs.trans_le
          (Nat.pow_le_pow_left (Nat.sub_le_sub_left hH.le _) _)))
  have he (z : X) (hz : z ∈ P) : (b*a) z = p z :=
    (hfix (a z) (mem_map.mpr ⟨z,hz,rfl⟩)).trans (hh z hz)
  have hg : b*a ∈ ball A (((1+d)*W)) := by
    rw [Nat.add_mul,one_mul,Nat.add_comm]
    exact mul_mem hb' ha
  have htU (z : X) (hz : z ∈ T) : (b*a) z ∈ U := by
    rw [he z (by simp [P,hz])]
    exact hp z hz
  refine ⟨b*a,hg,(he x (by simp [P])).trans hpx,(he y (by simp [P])).trans hpy,?_,?_⟩
  · refine disjoint_left.mpr fun z hz => ?_
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    by_cases hv' : v ∈ T
    · exact disjoint_left.mp hd (htU v hv')
    · exact havoid (a v) (mem_map.mpr ⟨v,mem_sdiff.mpr ⟨hv,hv'⟩,rfl⟩)
  · have hsub : F.map (b*a).toEmbedding \ U ⊆ (F \ T).map (b*a).toEmbedding := by
      intro z hz
      obtain ⟨hz,hu'⟩ := mem_sdiff.mp hz
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨v,mem_sdiff.mpr ⟨hv,fun h => hu' (htU v h)⟩,rfl⟩
    refine (card_le_card hsub).trans ?_
    simpa only [B,card_map] using hb

/-- The remaining input is a short move on the distinguished pair
fixing any set that avoids V and has at most three points outside U. -/
theorem succ_of_move (h : Routes A k W) (ha : ∀ g ∈ A, g⁻¹ ∈ A) (hk : 3 ≤ k)
    (h₀ : k ≤ Fintype.card X)
    (hs : (3*V.card)^d * (Fintype.card X)^3 < (Fintype.card X - k)^d) (hu : k ≤ U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hmove : ∀ T : Finset X, T.card = k → Disjoint T V → (T \ U).card ≤ 3 →
      ∃ b ∈ ball A R, b x₀ = y₀ ∧ ∀ z ∈ T, b z = z) :
    Routes A (k+1) (W + (2*((1+d)*W) + R)) := by
  apply h.succ
  intro F hf x hx y hy hxy
  obtain ⟨g,hg,hx',hy',hv,hc⟩ := position h hk h₀ hs hu hd hx₀ hy₀ hne hf hx hy hxy
  obtain ⟨b,hb,hb',hfix⟩ := hmove (F.map g.toEmbedding) (by rwa [card_map]) hv hc
  refine ⟨g⁻¹*b*g,?_,?_,?_⟩
  · rw [show 2*((1+d)*W) + R =
      ((1+d)*W) + R + ((1+d)*W) by omega]
    exact mul_mem (mul_mem (inv_mem ha hg) hb) hg
  · intro z hz
    change g.symm (b (g z)) = z
    rw [hfix (g z) (mem_map.mpr ⟨z,hz,rfl⟩),g.symm_apply_apply]
  · change g.symm (b (g x)) = y
    rw [hx',hb',← hy',g.symm_apply_apply]

end HexOrder

end

-- HexOrderSampling.lean
section

/-! # A short family with two prescribed images

Scale the restricted law by n(n−1). All entries, including its total
mass, then have the same relative error. No normalizing denominator
enters the subsequent choice of a word.
-/
namespace HexOrder
open WordBall LowDegree Law Sixteen Equiv Finset Real
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
  {u v x y i j z t : X}

def rest (x y : X) := ({x,y} : Finset X)ᶜ

@[simp] lemma in_rest : z ∈ rest x y ↔ z ≠ x ∧ z ≠ y := by simp [rest]

lemma rest_card (h : x ≠ y) : (rest x y).card = Fintype.card X - 2 := by
  simp [rest,card_compl,h]
  omega

structure Sample (U Y : Finset X) (ε : ℝ) (w : Perm X → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ w g
  total : |(∑ g, w g)-1| ≤ ε
  maps : ∀ g, w g ≠ 0 → ∀ i ∈ U, g i ∈ Y
  one : ∀ i ∈ U, ∀ z ∈ Y, |(Y.card:ℝ)*(∑ g : Perm X, if g i = z then w g else 0)-1| ≤ ε
  two : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ z ∈ Y, ∀ t ∈ Y, z ≠ t →
    |(Y.card:ℝ)*((Y.card:ℝ)-1)*(∑ g : Perm X, if g i = z ∧ g j = t then w g else 0)-1| ≤ ε

theorem precise (h : Hexagon.Ready S) :
    ∃ p : Prob X, p.Supported S ((Fintype.card X)^40) ∧
      ∀ k ≤ 4, Five.Close p k (1/(Fintype.card X:ℝ)) := by
  let n := Fintype.card X
  have hn : 9 ≤ n := le_trans (by decide) h.degree
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 100000000 ≤ log n := h.large
  have hk : ((6:ℕ):ℝ) ≤ log n ^ 3 := by
    exact le_trans (by norm_num; linarith only [hl] : ((6:ℕ):ℝ) ≤ log n)
      (le_self_pow₀ (by linarith only [hl]) (by decide))
  obtain ⟨p,hp,hq⟩ := Five.amplify_five h.symm h.large hk (by omega : 6 ≤ n)
    (six_mix h.symm hn h.nine)
  refine ⟨p,fun g hg => ball_mono ?_ (hp g hg),fun k hk x y => (hq k (by omega) x y).trans ?_⟩
  · have hu : log n ≤ (n:ℝ) := (log_le_sub_one_of_pos (zero_lt_one.trans_le hn')).trans
      (sub_le_self _ zero_le_one)
    refine Nat.floor_le_of_le ?_
    rw [Nat.cast_pow,Nat.cast_pow,show (40:ℕ) = 30+10 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hl]) hu 10) (by positivity)
  · rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

private def two (a b : X) (h : a ≠ b) : Tuple X 2 where
  toFun j := if j = 0 then a else b
  inj' := by intro i j he; fin_cases i <;> fin_cases j <;> simp_all

private def three (a b c : X) (h : a ≠ b) (hc : c ∈ rest a b) : Tuple X 3 where
  toFun j := if j = 0 then a else if j = 1 then b else c
  inj' := by
    obtain ⟨h₁,h₂⟩ := in_rest.mp hc
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

private def four (a b c d : X) (h : a ≠ b) (hc : c ∈ rest a b)
    (hd : d ∈ rest a b) (hcd : c ≠ d) : Tuple X 4 where
  toFun j := if j = 0 then a else if j = 1 then b else if j = 2 then c else d
  inj' := by
    obtain ⟨h₁,h₂⟩ := in_rest.mp hc
    obtain ⟨h₃,h₄⟩ := in_rest.mp hd
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

def restrict (u v x y : X) (p : Prob X) (g : Perm X) : ℝ :=
  if g u = x ∧ g v = y then (Fintype.card (Tuple X 2):ℝ)*p.w g else 0

lemma restrict_valid {p : Prob X} {g : Perm X} (h : restrict u v x y p g ≠ 0) :
    g u = x ∧ g v = y ∧ p.w g ≠ 0 := by
  unfold restrict at h
  split at h
  · rename_i he
    exact ⟨he.1,he.2,right_ne_zero_of_mul h⟩
  · exact (h rfl).elim

lemma restrict_total (p : Prob X) (hu : u ≠ v) (hx : x ≠ y) :
    ∑ g, restrict u v x y p g =
      (Fintype.card (Tuple X 2):ℝ)*p.imageMass (two u v hu) (two x y hx) := by
  have eqn (g : Perm X) : onTuple 2 g (two u v hu) = two x y hx ↔ g u = x ∧ g v = y := by
    constructor
    · intro he
      exact ⟨congrArg (fun z : Tuple X 2 => z 0) he,congrArg (fun z : Tuple X 2 => z 1) he⟩
    · intro he
      refine Function.Embedding.ext fun j => ?_
      fin_cases j
      · exact he.1
      · exact he.2
  simp only [Prob.imageMass,eqn,mul_sum,mul_ite,mul_zero,restrict]

lemma restrict_one (p : Prob X) (hu : u ≠ v) (hx : x ≠ y)
    (hi : i ∈ rest u v) (hz : z ∈ rest x y) :
    (↑(rest x y).card:ℝ)*(∑ g : Perm X, if g i = z then restrict u v x y p g else 0) =
      (Fintype.card (Tuple X 3):ℝ)*p.imageMass (three u v i hu hi) (three x y z hx hz) := by
  have eqn (g : Perm X) :
      onTuple 3 g (three u v i hu hi) = three x y z hx hz ↔ (g u = x ∧ g v = y) ∧ g i = z := by
    constructor
    · intro he
      exact ⟨⟨congrArg (fun t : Tuple X 3 => t 0) he,congrArg (fun t : Tuple X 3 => t 1) he⟩,
        congrArg (fun t : Tuple X 3 => t 2) he⟩
    · intro he
      refine Function.Embedding.ext fun j => ?_
      fin_cases j
      · exact he.1.1
      · exact he.1.2
      · exact he.2
  have hcard : (Fintype.card (Tuple X 3):ℝ) =
      (↑(rest x y).card:ℝ)*Fintype.card (Tuple X 2) := by
    rw [rest_card hx,label_card,label_card,Nat.descFactorial_succ,Nat.cast_mul]
  rw [hcard,Prob.imageMass,mul_assoc]
  simp only [eqn,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases h₁ : g u = x ∧ g v = y <;> by_cases h₂ : g i = z <;> simp [h₁,h₂,restrict]

lemma restrict_two (p : Prob X) (hu : u ≠ v) (hx : x ≠ y)
    (hi : i ∈ rest u v) (hj : j ∈ rest u v) (hij : i ≠ j)
    (hz : z ∈ rest x y) (ht : t ∈ rest x y) (hzt : z ≠ t)
    (hn : 3 ≤ Fintype.card X) :
    (↑(rest x y).card:ℝ)*((↑(rest x y).card:ℝ)-1)*
      (∑ g : Perm X, if g i = z ∧ g j = t then restrict u v x y p g else 0) =
      (Fintype.card (Tuple X 4):ℝ)*
        p.imageMass (four u v i j hu hi hj hij) (four x y z t hx hz ht hzt) := by
  have eqn (g : Perm X) :
      onTuple 4 g (four u v i j hu hi hj hij) = four x y z t hx hz ht hzt ↔
        (g u = x ∧ g v = y) ∧ (g i = z ∧ g j = t) := by
    constructor
    · intro he
      exact ⟨⟨congrArg (fun r : Tuple X 4 => r 0) he,congrArg (fun r : Tuple X 4 => r 1) he⟩,
        congrArg (fun r : Tuple X 4 => r 2) he,congrArg (fun r : Tuple X 4 => r 3) he⟩
    · intro he
      refine Function.Embedding.ext fun l => ?_
      fin_cases l
      · exact he.1.1
      · exact he.1.2
      · exact he.2.1
      · exact he.2.2
  have hcard : (Fintype.card (Tuple X 4):ℝ) =
      (↑(rest x y).card:ℝ)*((↑(rest x y).card:ℝ)-1)*Fintype.card (Tuple X 2) := by
    rw [rest_card hx,label_card,label_card,Nat.descFactorial_succ,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcard,Prob.imageMass,mul_assoc (_*(_-1))]
  simp only [eqn,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases h₁ : g u = x ∧ g v = y <;> by_cases h₂ : g i = z ∧ g j = t <;>
    simp [h₁,h₂,restrict]

theorem sample (s : Hexagon.Ready S) (hu : u ≠ v) (hx : x ≠ y) :
    ∃ w : Perm X → ℝ, Sample (rest u v) (rest x y) (1/(Fintype.card X:ℝ)) w ∧
      ∀ g, w g ≠ 0 → g ∈ ball S ((Fintype.card X)^40) ∧ g u = x ∧ g v = y := by
  obtain ⟨p,hp,h⟩ := precise s
  have hn : 3 ≤ Fintype.card X := le_trans (by decide) s.degree
  refine ⟨restrict u v x y p,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro g
    unfold restrict
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (p.nonneg g)
    · exact le_rfl
  · rw [restrict_total p hu hx]
    exact h _ (by decide) _ _
  · intro g hg i hi
    obtain ⟨rfl,rfl,_⟩ := restrict_valid hg
    simp only [in_rest] at hi ⊢
    exact ⟨g.injective.ne hi.1,g.injective.ne hi.2⟩
  · intro i hi z hz
    rw [restrict_one p hu hx hi hz]
    exact h _ (by decide) _ _
  · intro i hi j hj hij z hz t ht hzt
    rw [restrict_two p hu hx hi hj hij hz ht hzt hn]
    exact h _ (by decide) _ _
  · intro g hg
    obtain ⟨h₁,h₂,h₃⟩ := restrict_valid hg
    exact ⟨hp g h₃,h₁,h₂⟩

end
end HexOrder

end

-- HexOrderSieve.lean
section
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open Chebyshev

/-! # Counting a divisor-closed set from its reciprocal mass

For each m write log m as the sum of von Mangoldt weights on its divisors.
Sum first over the complementary divisor and apply Chebyshev's bound. -/
namespace HexOrder.Sieve
noncomputable section

def H (A : Finset ℕ) : ℝ := ∑ m ∈ A, (m:ℝ)⁻¹

def Down (A : Finset ℕ) : Prop :=
  ∀ m ∈ A, ∀ d, d ∣ m → d ∈ A

variable {A : Finset ℕ} {X : ℕ}

lemma harmonic_real (n : ℕ) : H (Icc 1 n) = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp [H]

theorem log_sum (ha : A ⊆ Icc 1 X) (hd : Down A) :
    (∑ m ∈ A, log m) ≤ (log 4+4)*X*H A := by
  let P := A.sigma fun m => m.divisors
  let Q := A.sigma fun a => Icc 0 ⌊(X:ℝ)/a⌋₊
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1/p.2,p.2⟩
  have hmul (v : Σ _ : ℕ, ℕ) (hv : v ∈ P) : (f v).1 * (f v).2 = v.1 :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2)
  have hi : Set.InjOn f ↑P := by
    intro u hu v hv he
    have he₁ : u.1 = v.1 := by rw [← hmul u hu,← hmul v hv,he]
    have he₂ : u.2 = v.2 := congrArg Sigma.snd he
    exact Sigma.ext he₁ (heq_of_eq he₂)
  have hs : P.image f ⊆ Q := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have h₁ := (mem_sigma.mp hv).1
    have h₂ : (f v).1 ∈ A := hd _ h₁ _
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_sigma.mp hv).2))
    have h₃ : (0:ℝ) < (f v).1 := Nat.cast_pos.mpr (mem_Icc.mp (ha h₂)).1
    refine mem_sigma.mpr ⟨h₂,mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor ?_⟩⟩
    rw [le_div_iff₀ h₃,mul_comm]
    exact_mod_cast (hmul v hv).le.trans (mem_Icc.mp (ha h₁)).2
  calc
    _ = ∑ p ∈ P, Λ p.2 := by
      unfold P
      rw [sum_sigma]
      simp only [vonMangoldt_sum]
    _ ≤ ∑ p ∈ Q, Λ p.2 :=
      sum_le_sum_of_injOn f hi hs (fun _ _ => le_rfl) (fun _ _ _ => vonMangoldt_nonneg)
    _ = ∑ a ∈ A, ψ ((X:ℝ)/a) := by
      unfold Q
      rw [sum_sigma]
      simp only [psi_eq_sum_Icc]
    _ ≤ ∑ a ∈ A, (log 4+4)*X*(a:ℝ)⁻¹ := by
      refine sum_le_sum fun a _ => ?_
      rw [mul_assoc,← div_eq_mul_inv]
      exact psi_le_const_mul_self (by positivity)
    _ = _ := (mul_sum _ _ _).symm

theorem count (ha : A ⊆ Icc 1 X) (hd : Down A) (hx : 0 < X) :
    (A.card:ℝ)*log X ≤ (log 4+5)*X*H A := by
  have hb (a : ℕ) (hh : a ∈ A) : log X ≤ log a + (X:ℝ)*(a:ℝ)⁻¹ := by
    have hp : (0:ℝ) < a := Nat.cast_pos.mpr (mem_Icc.mp (ha hh)).1
    have hh' := Real.log_le_sub_one_of_pos (by positivity : 0 < (X:ℝ)/a)
    rw [log_div (by positivity) hp.ne',div_eq_mul_inv] at hh'
    linarith only [hh']
  calc
    _ = ∑ _a ∈ A, log X := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ A, (log a + (X:ℝ)*(a:ℝ)⁻¹) := sum_le_sum hb
    _ = (∑ a ∈ A, log a) + X*H A := by rw [sum_add_distrib,H,mul_sum]
    _ ≤ (log 4+4)*X*H A + X*H A := add_le_add_left (log_sum ha hd) _
    _ = _ := by ring

end
end HexOrder.Sieve

end

-- HexOrderSievePrime.lean
section

/-! # Weighting prime divisors by the logarithm of a factorial -/
namespace HexOrder.Sieve
open Nat hiding log
open Finset Real

lemma log_factors {a : ℕ} (ha : 0 < a) :
    log a = ∑ p ∈ a.primeFactors, (a.factorization p:ℝ) * log p := by
  have he := congrArg (fun z : ℕ => (z:ℝ)) (Nat.prod_primeFactors_pow_factorization ha.ne')
  simp only [Nat.cast_prod,Nat.cast_pow] at he
  calc
    _ = log (∏ p ∈ a.primeFactors, (p:ℝ)^a.factorization p) := congrArg Real.log he
    _ = _ := by
      rw [log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)

lemma log_extended {a z : ℕ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ z) :
    log a = ∑ p ∈ z.primesLE, (a.factorization p:ℝ)*log p := by
  rw [log_factors ha]
  refine sum_subset ?_ ?_
  · intro p hp
    obtain ⟨hp,hpa,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_primesLE.mpr ⟨h p hp hpa,hp⟩
  · intro p hp ht
    have hpa : ¬p ∣ a :=
      fun h' => ht (mem_primeFactors.mpr ⟨(mem_primesLE.mp hp).2,h',ha.ne'⟩)
    rw [factorization_eq_zero_of_not_dvd hpa,Nat.cast_zero,zero_mul]

theorem factorial_weight {z p : ℕ} (hp : p.Prime) (h : p ≤ z) :
    (z:ℝ) ≤ 4*((p:ℝ)-1)*(z !).factorization p := by
  have hp' := hp.two_le
  have hp₁ := hp.pos
  let q := z/p
  have ht : p*q ≤ z := Nat.mul_div_le _ _
  have hq : 1 ≤ q := Nat.div_pos h hp₁
  have hc : (p*q)!.factorization p ≤ (z !).factorization p :=
    (factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
      (factorial_dvd_factorial ht) p
  rw [factorization_factorial_mul hp] at hc
  have hx : z ≤ 4*(p-1)*(z !).factorization p := by
    have hres : z < p*q + p := by
      have he : p*q + z%p = z := Nat.div_add_mod z p
      have := Nat.mod_lt z hp₁
      omega
    have hpp : p ≤ p*q := le_mul_of_one_le_right (Nat.zero_le _) hq
    calc
      _ ≤ (2*p)*q := by rw [Nat.mul_assoc]; omega
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hp.one_lt.le]
  exact_mod_cast hx

theorem factorial_logs (z : ℕ) :
    (∑ p ∈ z.primesLE, ((z !).factorization p:ℝ)*log p) ≤ (z:ℝ)*log z := by
  have he : ∑ p ∈ z.primesLE, ((z !).factorization p:ℝ)*log p =
      ∑ p ∈ (z !).primeFactors, ((z !).factorization p:ℝ)*log p := by
    refine sum_subset ?_ ?_
    · intro p hp
      obtain ⟨h,hp⟩ := mem_primesLE.mp hp
      exact mem_primeFactors.mpr ⟨hp,dvd_factorial hp.pos h,factorial_ne_zero _⟩
    · intro p hp hz
      have ht : z < p := lt_of_not_ge fun h =>
        hz (mem_primesLE.mpr ⟨h,(mem_primeFactors.mp hp).1⟩)
      rw [factorization_factorial_eq_zero_of_lt ht,Nat.cast_zero,zero_mul]
  rw [he,← log_factors (factorial_pos _),← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.factorial_le_pow z

end HexOrder.Sieve

end

-- HexOrderSieveSmooth.lean
section

/-! # Reciprocal mass of the smooth part without Euler products

The size-biased mean of log m under weights 1/m is at most 4 log z.
Indeed, deleting a prime p maps the multiples of p injectively back
into the set, which bounds the mean p-adic valuation by 1/(p-1). -/
namespace HexOrder.Sieve
open Finset Real
noncomputable section

variable {U : Finset ℕ} {z p : ℕ}

def cost (U : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ m ∈ U, (m.factorization p:ℝ) * (m:ℝ)⁻¹

theorem H_nonneg (U : Finset ℕ) : 0 ≤ H U := sum_nonneg fun _ _ => by positivity

theorem cost_nonneg (U : Finset ℕ) (p : ℕ) : 0 ≤ cost U p :=
  sum_nonneg fun _ _ => by positivity

theorem cost_le (hp : p.Prime) (hu : ∀ m ∈ U, 0 < m) (hd : Down U) :
    ((p:ℝ)-1) * cost U p ≤ H U := by
  let T := U.filter (p ∣ ·)
  have hi : Set.InjOn (fun v => v / p) ↑T := by
    intro a ha b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  have ht : T.image (·/p) ⊆ U := by
    intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    exact hd m h _ (Nat.div_dvd_of_dvd h')
  have hterm (m : ℕ) (hm : m ∈ T) :
      (p:ℝ) * ((m.factorization p:ℝ)*(m:ℝ)⁻¹) ≤
        (↑(m/p:ℕ):ℝ)⁻¹ + ((m/p).factorization p:ℝ)*(↑(m/p:ℕ):ℝ)⁻¹ := by
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    have hm := hu m h
    have h₁ : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm h') hp.pos
    have hm' : p*(m/p) = m := Nat.mul_div_cancel' h'
    have hc : m.factorization p = 1 + (m/p).factorization p := by
      calc
        _ = (p*(m/p)).factorization p := congrArg (fun x : ℕ => x.factorization p) hm'.symm
        _ = _ := by
          rw [Nat.factorization_mul hp.ne_zero h₁.ne',Finsupp.coe_add,Pi.add_apply,
            hp.factorization_self]
    have h₂ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have he : (m:ℝ) = (p:ℝ) * (↑(m/p:ℕ):ℝ) := by exact_mod_cast hm'.symm
    rw [hc,Nat.cast_add,Nat.cast_one,he,mul_inv]
    field_simp
    exact le_of_eq (by ring)
  have h : (p:ℝ)*cost U p ≤ H U + cost U p := by
    calc
      _ = ∑ m ∈ T, (p:ℝ) * ((m.factorization p:ℝ)*(m:ℝ)⁻¹) := by
        rw [cost,mul_sum]
        symm
        refine sum_subset (filter_subset _ _) fun m hm ht => ?_
        have hn : ¬ p ∣ m := fun h => ht (mem_filter.mpr ⟨hm,h⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hn]
      _ ≤ ∑ k ∈ U, ((k:ℝ)⁻¹ + (k.factorization p:ℝ)*(k:ℝ)⁻¹) :=
        sum_le_sum_of_injOn (·/p) hi ht hterm (fun _ _ _ => by positivity)
      _ = _ := sum_add_distrib
  linarith only [h]

theorem smooth_log (hz : 2 ≤ z) (hu : ∀ m ∈ U, 0 < m)
    (hd : Down U) (hs : ∀ m ∈ U, ∀ p : ℕ, p.Prime → p ∣ m → p ≤ z) :
    (∑ m ∈ U, log m*(m:ℝ)⁻¹) ≤ 4*H U*log z := by
  have wz (p : ℕ) (hp : p ∈ z.primesLE) :
      (z:ℝ)*cost U p ≤ 4*H U*(z.factorial.factorization p:ℝ) := by
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    calc
      _ ≤ 4*((p:ℝ)-1)*(z.factorial.factorization p:ℝ)*cost U p :=
        mul_le_mul_of_nonneg_right (factorial_weight hp hle) (cost_nonneg _ _)
      _ = 4*(((p:ℝ)-1)*cost U p)*(z.factorial.factorization p:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_le hp hu hd)
        (by norm_num)) (by positivity)
  have hz' : (0:ℝ) < z := Nat.cast_pos.mpr (by omega)
  have he : (∑ m ∈ U, log m*(m:ℝ)⁻¹) = ∑ p ∈ z.primesLE, cost U p * log p := by
    calc
      _ = ∑ m ∈ U, ∑ p ∈ z.primesLE, (m.factorization p:ℝ)*(m:ℝ)⁻¹*log p := by
        refine sum_congr rfl fun m hm => ?_
        rw [log_extended (hu m hm) (hs m hm),sum_mul]
        exact sum_congr rfl fun p _ => by ring
      _ = _ := by rw [sum_comm]; simp only [cost,sum_mul]
  rw [he]
  apply le_of_mul_le_mul_left _ hz'
  calc
    _ = ∑ p ∈ z.primesLE, (z:ℝ)*cost U p * log p := by rw [mul_sum]; simp only [mul_assoc]
    _ ≤ ∑ p ∈ z.primesLE, 4*H U*(z.factorial.factorization p:ℝ)*log p := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (wz p hp) (log_nonneg ?_)
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
    _ = 4*H U * (∑ p ∈ z.primesLE, (z.factorial.factorization p:ℝ)*log p) := by
      rw [mul_sum]
      simp only [mul_assoc]
    _ ≤ 4*H U * (z*log z) :=
      mul_le_mul_of_nonneg_left (factorial_logs z) (mul_nonneg (by norm_num) (H_nonneg _))
    _ = _ := by ring

end
end HexOrder.Sieve

end
