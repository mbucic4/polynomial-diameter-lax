import Lax998107Proofs.DiameterBatch010
import Lax998107Proofs.DiameterBatch006
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Lax998107Proofs.DiameterBatch009

namespace Lax998107Proofs

-- FirstNums.lean
section

/-!
# The first range and the step following a support reduction

We compare both rounded tuple lengths with the same fraction of T.
The loss in the first range comes from deleting 10000 log F positions.
After a support reduction it comes from rounding down (1-eta)T.
-/

namespace Sixteen
open WordBall Real

private lemma base_pos {n : ℕ} (hL : 100000000 ≤ log n) : 0 < (n:ℝ) := by
  by_contra! h
  linarith only [hL,log_nonpos (Nat.cast_nonneg n) (h.trans zero_le_one)]

theorem threshold (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    4*(⌈Real.log n^4⌉₊:ℝ) ≤ 5*Real.log n^4 ∧
    5*Real.log n^4 ≤ (n:ℝ)^((1:ℝ)/10000) ∧
    19*Real.log (Real.log n) ≤ (9/10:ℝ)*Real.log n := by
  have hn := base_pos hL
  let L := log n
  change 100000000 ≤ L at hL
  have hL0 : 0 < L := by linarith only [hL]
  refine ⟨?_,?_,?_⟩
  · change 4*(⌈L^4⌉₊:ℝ) ≤ 5*L^4
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ L^4 by positivity),
      pow_le_pow_left₀ (by norm_num) hL 4]
  · rw [rpow_def_of_pos hn]
    change 5*L^4 ≤ exp (L*(1/10000))
    have hs : 5*(120000:ℝ)^12 ≤ L^8 :=
      (by norm_num : 5*(120000:ℝ)^12 ≤ (100000000:ℝ)^8).trans
        (pow_le_pow_left₀ (by norm_num) hL 8)
    calc
      _ = (5*(120000:ℝ)^12)*L^4 / (120000:ℝ)^12 := by ring
      _ ≤ L^8*L^4 / (120000:ℝ)^12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
          (by norm_num)
      _ = (L/120000)^12 := by ring
      _ ≤ exp (L/120000)^12 :=
        pow_le_pow_left₀ (by positivity)
          (by linarith only [add_one_le_exp (L/120000)]) 12
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  · change 19*log L ≤ 9/10*L
    have hh := log_le_sub_one_of_pos (show 0 < L/100 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hh
    linarith only [hL,hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]


theorem reduced_sizes (n : ℕ) (T F : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10^30 * Real.log n ≤ T) (ht : T ≤ (n:ℝ)^((1:ℝ)/10000))
    (hF : (n:ℝ)^((98:ℝ)/100) ≤ F) :
    let L := Real.log n
    let k := ⌊(1-eta)*T⌋₊
    (9/10:ℝ)*L ≤ (9999/10000:ℝ)*Real.log F ∧
    (9999/10000:ℝ)*T ≤ k ∧ (k:ℝ) ≤ F^((1:ℝ)/3) ∧
    (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*Real.log F := by
  have hn := base_pos hL
  have hF0 : 0 < F := (rpow_pos_of_pos hn _).trans_le hF
  rw [rpow_def_of_pos hn] at hF ht
  intro L k
  change 100000000 ≤ L at hL
  change 10^30 * L ≤ T at hT
  change T ≤ exp (L*(1/10000)) at ht
  have hlog : L*(98/100) ≤ log F := (le_log_iff_exp_le hF0).mpr hF
  have hL0 : 0 < L := by linarith only [hL]
  have hT0 : 0 < T := by linarith only [hT,hL]
  have hlow : (1-eta)*T < (k:ℝ)+1 := Nat.lt_floor_add_one _
  unfold eta at hlow
  have hk : (9999/10000:ℝ)*T ≤ k := by linarith only [hlow,hL,hT]
  have hkT : (k:ℝ) ≤ T := by
    have he : 0 < eta := by norm_num [eta]
    have he' : 0 < 1-eta := by norm_num [eta]
    exact (Nat.floor_le (mul_pos he' hT0).le).trans
      (mul_le_of_le_one_left hT0.le (by linarith only [he]))
  refine ⟨by linarith only [hlog,hL],hk,hkT.trans (ht.trans ?_),?_⟩
  · rw [rpow_def_of_pos hF0,exp_le_exp]
    linarith only [hlog,hL]
  · have hgap : T-(k:ℝ) ≤ (1/10^9:ℝ)*k := by linarith only [hlow,hT,hL]
    have hh := mul_le_mul_of_nonneg_right hgap hL0.le
    have hl := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    linarith only [hh,hl,mul_nonneg (Nat.cast_nonneg k) hL0.le]


private lemma first_round (L T F : ℝ) (hL : 100000000 ≤ L) (hT : 10^30 * L ≤ T)
    (hlo : 1 ≤ log F) (hhi : log F ≤ L) :
    let k := ⌊T-1⌋₊ - ⌈10000*log F⌉₊
    (9999/10000:ℝ)*T ≤ k ∧ (k:ℝ) ≤ T ∧
      (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*log F := by
  intro k
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10000*log F by linarith only [hlo])
  have hnat : ⌊T-1⌋₊ ≤ k + ⌈10000*log F⌉₊ := by unfold k; omega
  have hreal : (⌊T-1⌋₊:ℝ) ≤ (k:ℝ) + ⌈10000*log F⌉₊ := by exact_mod_cast hnat
  have hgap : T-(k:ℝ) ≤ 10003*log F := by
    linarith only [hceil,hreal,hlo,Nat.lt_floor_add_one (T-1)]
  have hk : (9999/10000:ℝ)*T ≤ k := by linarith only [hgap,hhi,hL,hT]
  refine ⟨hk,?_,?_⟩
  · have hle : k ≤ ⌊T-1⌋₊ := Nat.sub_le _ _
    exact (Nat.cast_le.mpr hle).trans
      ((Nat.floor_le (by linarith only [hL,hT])).trans (by linarith))
  · have hfactor : 10003*L ≤ (1/10^8:ℝ)*k := by linarith only [hk,hL,hT]
    have hl := mul_le_mul_of_nonneg_right hgap (show 0 ≤ L by linarith only [hL])
    have hr := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ log F by linarith only [hlo])
    linarith only [hl,hr]

private lemma first_gain (L T : ℝ) (k j : ℕ) (hL : 100000000 ≤ L)
    (hll : 1 ≤ log L) (hT : 10^30 * L ≤ T) (hk : (9999/10000:ℝ)*T ≤ k)
    (hj : (j:ℝ)+2 = k)
    (hloss : (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*log (L^20)) :
    T*L+(1/10^8:ℝ)*T*log L ≤ (j:ℝ)*L+(1/1000:ℝ)*j*log j := by
  rw [log_pow,Nat.cast_ofNat] at hloss
  have hlj : 1000000*L ≤ j := by linarith only [hk,hT,hj,hL]
  have hkj : (k:ℝ) ≤ 2*j := by linarith only [hlj,hL,hj]
  have htj : T ≤ 2*(j:ℝ) := by linarith only [hk,hT,hj,hL]
  have hp : 0 < L := by linarith only [hL]
  have hp' : 0 ≤ log L := by linarith only [hll]
  have hlog : log L ≤ log j :=
    log_le_log hp (by linarith only [hlj,hL])
  have he := congrArg (fun x : ℝ => x*L) hj
  change ((j:ℝ)+2)*L = (k:ℝ)*L at he
  have h₁ := mul_le_mul_of_nonneg_right hkj hp'
  have h₂ := mul_le_mul_of_nonneg_right htj hp'
  have h₃ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
  have h₄ := mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg j)
  linarith only [hloss,he,h₁,h₂,h₃,h₄,hlj,hL]


theorem first_sizes (n : ℕ) (T F : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10^30 * Real.log n ≤ T) (ht : T ≤ 5 * Real.log n^4)
    (hF : Real.log n^20 ≤ F) (hf : F ≤ (n:ℝ)^((999:ℝ)/1000)) :
    let L := Real.log n
    let k := ⌊T-1⌋₊ - ⌈10000*Real.log F⌉₊
    let j := k-2
    19*Real.log L ≤ (9999/10000:ℝ)*Real.log F ∧
      (9999/10000:ℝ)*T ≤ k ∧ (k:ℝ) ≤ F^((1:ℝ)/3) ∧
      (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*Real.log F ∧
      j+2 ≤ k ∧ L ≤ j ∧ (j:ℝ) ≤ (n:ℝ)^((999:ℝ)/1000)+1 ∧
      (F=L^20 → T*L+(1/10^8:ℝ)*T*Real.log L ≤ (j:ℝ)*L+(1/1000:ℝ)*j*Real.log j) := by
  have hn := base_pos hL
  intro L k j
  change 100000000 ≤ L at hL
  change 10^30 * L ≤ T at hT
  change T ≤ 5*L^4 at ht
  change L^20 ≤ F at hF
  have hL0 : 0 < L := by linarith only [hL]
  have hll : 1 ≤ log L :=
    (le_log_iff_exp_le hL0).mpr (by linarith only [hL,exp_one_lt_three])
  have hF1 : 1 ≤ F := (one_le_pow₀ (by linarith only [hL] : 1 ≤ L)).trans hF
  have hF0 : 0 < F := lt_of_lt_of_le zero_lt_one hF1
  have hlog := log_le_log (by positivity : 0 < L^20) hF
  rw [log_pow,Nat.cast_ofNat] at hlog
  have hhi : log F ≤ L := by
    have hu := log_le_log hF0 hf
    rw [rpow_def_of_pos hn,log_exp] at hu
    change log F ≤ L*(999/1000) at hu
    linarith only [hu,hL]
  obtain ⟨hk,hkt,hloss⟩ := first_round L T F hL hT (by linarith only [hlog,hll]) hhi
  change (9999/10000:ℝ)*T ≤ k at hk
  have hroot : (k:ℝ) ≤ F^((1:ℝ)/3) := by
    refine hkt.trans (ht.trans ?_)
    calc
      _ ≤ L*L^4 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = L^5 := by ring
      _ = exp (5*log L) := by
        rw [show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hL0]
      _ ≤ _ := by rw [rpow_def_of_pos hF0,exp_le_exp]; linarith only [hll,hlog]
  have hlk : L+2 ≤ (k:ℝ) := by linarith only [hL,hT,hk]
  have hk2 : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith only [hlk,hL])
  have hj : j+2 = k := Nat.sub_add_cancel hk2
  have hj' : (j:ℝ)+2 = k := by exact_mod_cast hj
  refine ⟨by linarith only [hlog,hll],hk,hroot,hloss,hj.le,by linarith only [hj',hlk],?_,?_⟩
  · have hroot' : F^((1:ℝ)/3) ≤ F :=
      (rpow_le_rpow_of_exponent_le hF1 (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (rpow_one _)
    linarith only [hj',hroot,hroot',hf]
  · intro he
    refine first_gain L T k j hL hll hT hk hj' ?_
    rw [← he]
    exact hloss


end Sixteen




end

-- ExtendLaw.lean
section

/-!
# Extending an accurate law

One use of Proposition 9 increases the logarithm of the tuple length
by a fixed amount unless the target length is already within reach.
In that case the original law still suffices up to half the target length.
-/

open Finset WordBall Law Law.Prob
namespace Sixteen

def Ready {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W D : ℕ) : Prop :=
  ∃ σ : Prob V, σ.Supported S W ∧ (∀ g, σ.w g⁻¹ = σ.w g) ∧ Accuracy.Accurate D σ.w

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W D R J : ℕ}

theorem Ready.mono (h : Ready S W D) (hW : W ≤ R) (hJ : J ≤ D)
    (hd : D ≤ Fintype.card V) : Ready S R J := by
  obtain ⟨σ,hσ,hinv,hmix⟩ := h
  refine ⟨σ,fun g hg => ball_mono hW (hσ g hg),hinv,(accurate_iff σ J).mpr ?_⟩
  have he := ((accurate_iff σ D).mp hmix).mono hJ hd
  intro x f hf
  refine (he x f hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Real.exp_le_exp]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hJ]

private lemma radius_upgrade (W : ℕ) {L : ℝ} (hL : 100000000 ≤ L) :
    10^30 * (W : ℝ) * L^2 ≤ ((W * ⌈L⌉₊^10 : ℕ) : ℝ) := by
  have hp : 0 ≤ L := by linarith only [hL]
  have h8 : (10 : ℝ)^30 ≤ L^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 8)
  push_cast
  calc
    _ ≤ L^8 * W * L^2 := by gcongr
    _ = (W : ℝ) * L^10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (Nat.le_ceil _) 10)
      (Nat.cast_nonneg _)

private lemma log_increment (D : ℕ) (hD : (10 : ℝ)^27 ≤ D) :
    let d := ⌊(1 + alpha/1000) * D⌋₊
    D < d ∧ Real.log D + 1/10^22 ≤ Real.log d := by
  intro d
  have hfloor : (1 + alpha/1000) * D < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  norm_num [alpha,eta] at hfloor
  have hlt : (D : ℝ) < d := by linarith only [hfloor,hD]
  have hp : 0 < (D : ℝ) := by linarith only [hD]
  have hp' := hp.trans hlt
  have hratio : (D : ℝ) / d ≤ 1 - 1/10^22 :=
    (div_le_iff₀ hp').mpr (by linarith only [hfloor,hD])
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hp')
  rw [Real.log_div hp.ne' hp'.ne'] at hlog
  exact ⟨Nat.cast_lt.mp hlt,by linarith only [hlog,hratio]⟩

theorem extend_law (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hD : (100/alpha)*Real.log (Fintype.card V) ≤ D)
    (hd : D ≤ Fintype.card V) (hJ : (J : ℝ) ≤ (1-eta)*exponent S W)
    (hcap : (J : ℝ) ≤ (Fintype.card V : ℝ)^((1 : ℝ)/1000)) (hr : Ready S W D) :
    let L := Real.log (Fintype.card V)
    let R := W * ⌈L⌉₊^10
    (∃ d : ℕ, D < d ∧ d ≤ J ∧ Real.log D + 1/10^22 ≤ Real.log d ∧ Ready S R d) ∨
      (Ready S R J ∧ (∀ m : ℕ, 2*m ≤ J → Ready S W m)) := by
  intro L R
  have hbig : (10 : ℝ)^27 ≤ D := by
    have hd' := hD
    norm_num [alpha,eta] at hd'
    linarith only [hd',hL]
  have hn : 9 ≤ Fintype.card V :=
    le_trans (show 9 ≤ D by exact_mod_cast (show (9 : ℝ) ≤ D by linarith only [hbig])) hd
  have hW : W ≤ R := by
    have hc : 0 < ⌈L⌉₊ := Nat.ceil_pos.mpr (by unfold L; linarith only [hL])
    exact Nat.le_mul_of_pos_right W (pow_pos hc 10)
  have grow (k : ℕ) (hk : k ≤ J) (hu : (k : ℝ) ≤ (1+alpha/1000)*D) :
      Ready S R k := by
    rcases le_or_gt k D with hkD | hkD
    · exact hr.mono hW hkD hd
    obtain ⟨σ,hσ,hinv,hmix⟩ := hr
    have hk' : (k : ℝ) ≤ J := Nat.cast_le.mpr hk
    obtain ⟨T,ρ,hT,hρ,hi,ha⟩ := proposition_nine hs h hn hD hkD hu
      (hk'.trans hJ) (hk'.trans hcap) hσ hinv hmix
    have hTR : T ≤ R := Nat.cast_le.mp (hT.trans (radius_upgrade W hL))
    exact ⟨ρ,fun g hg => ball_mono hTR (hρ g hg),hi,ha⟩
  by_cases hu : (J : ℝ) ≤ (1+alpha/1000)*D
  · right
    refine ⟨grow J le_rfl hu,fun m hm => hr.mono le_rfl ?_ hd⟩
    have hm' : 2 * (m : ℝ) ≤ J := by exact_mod_cast hm
    norm_num [alpha,eta] at hu
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hm',hu,hbig])
  · left
    let d := ⌊(1+alpha/1000)*D⌋₊
    have hfloor : (d : ℝ) ≤ (1+alpha/1000)*D :=
      Nat.floor_le (by norm_num [alpha,eta])
    have hdJ : d ≤ J := Nat.cast_le.mp (hfloor.trans (le_of_not_ge hu))
    obtain ⟨hinc,hlog⟩ := log_increment D hbig
    exact ⟨d,hinc,hdJ,hlog,grow d hdJ hfloor⟩

end Sixteen


end

-- SelectLaw.lean
section

/-!
# Choosing a tuple length for the three ranges

Cap T at the threshold n^(1/10000) before applying the extension.
Below the threshold this gives the desired degree. Above it there
is still room for two blocks of length ⌈(log n)^4⌉.
-/

open Finset WordBall
namespace Sixteen

private lemma base_one {n : ℕ} (hL : 100000000 ≤ Real.log n) : 1 ≤ (n : ℝ) := by
  by_contra! hn
  linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) hn.le]

private lemma capped_degree (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 0 ≤ T) (ht : T ≤ (n : ℝ)^((1 : ℝ)/10000)) :
    (⌊(1-eta)*T⌋₊ : ℝ) ≤ (n : ℝ)^((1 : ℝ)/1000) ∧ ⌊(1-eta)*T⌋₊ ≤ n := by
  have hn := base_one hL
  have he : 0 ≤ 1 - eta := by norm_num [eta]
  have hf := Nat.floor_le (mul_nonneg he hT)
  have hcap : (⌊(1-eta)*T⌋₊ : ℝ) ≤ (n : ℝ)^((1 : ℝ)/1000) := calc
    _ ≤ (1-eta)*T := hf
    _ ≤ T := mul_le_of_le_one_left hT (by norm_num [eta])
    _ ≤ _ := ht.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  refine ⟨hcap,Nat.cast_le (α := ℝ) |>.mp (hcap.trans ?_)⟩
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ)/1000 ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem target_degree (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10^30 * Real.log n ≤ T) (ht : T ≤ (n : ℝ)^((1 : ℝ)/10000)) :
    Real.log n ≤ (⌊(1-eta)*T⌋₊ : ℝ) ∧ ⌊(1-eta)*T⌋₊ ≤ n := by
  have hT0 : 0 ≤ T := by linarith only [hL,hT]
  refine ⟨?_,(capped_degree n T hL hT0 ht).2⟩
  have hf := Nat.lt_floor_add_one ((1-eta)*T)
  unfold eta at hf ⊢
  linarith only [hL,hT,hf]

theorem select_law {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W D : ℕ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 10^30 * Real.log (Fintype.card V) ≤ exponent S W)
    (hD : (100/alpha)*Real.log (Fintype.card V) ≤ D)
    (hd : D ≤ Fintype.card V) (hr : Ready S W D) :
    let n := Fintype.card V
    let L := Real.log n
    let R := W * ⌈L⌉₊^10
    let T := exponent S W
    (∃ d : ℕ, D < d ∧ d ≤ n ∧ Real.log D + 1/10^22 ≤ Real.log d ∧ Ready S R d) ∨
      ((T ≤ (n : ℝ)^((1 : ℝ)/10000) → Ready S R ⌊(1-eta)*T⌋₊) ∧
       (4*(⌈L^4⌉₊ : ℝ) ≤ T → Ready S W ⌈L^4⌉₊)) := by
  intro n L R T
  let C := min T ((n : ℝ)^((1 : ℝ)/10000))
  let J := ⌊(1-eta)*C⌋₊
  have hT0 : 0 ≤ T := by unfold T; linarith only [hL,hT]
  have hC : 0 ≤ C := le_min hT0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have heta : 0 ≤ 1-eta := by norm_num [eta]
  have hJ : (J : ℝ) ≤ (1-eta)*exponent S W :=
    (Nat.floor_le (mul_nonneg heta hC)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) heta)
  obtain ⟨hcap,hJn⟩ := capped_degree n C hL hC (min_le_right _ _)
  rcases extend_law hs h hL hD hd hJ hcap hr with hstep | ⟨hfull,hhalf⟩
  · obtain ⟨d,hinc,hdJ,hlog,hready⟩ := hstep
    exact Or.inl ⟨d,hinc,hdJ.trans hJn,hlog,hready⟩
  · right
    constructor
    · intro ht
      have he : C = T := min_eq_left ht
      change Ready S R ⌊(1-eta)*C⌋₊ at hfull
      rwa [he] at hfull
    · intro ht
      have hmin : 4*(⌈L^4⌉₊ : ℝ) ≤ C := by
        obtain ⟨h₁,h₂,_⟩ := threshold n hL
        exact le_min ht (h₁.trans h₂)
      apply hhalf
      apply Nat.le_floor
      rw [Nat.cast_mul, Nat.cast_ofNat]
      unfold eta
      linarith only [hmin,hC]

end Sixteen


end

-- GlobalBounds.lean
section

/-! # Bounds on the initial scale and the cost of increasing the word radius -/

namespace Sixteen
open WordBall Finset

/-- A word ball has at most as many elements as the set of all maps V → V. -/
theorem exp_upper {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W : ℕ) (hn : 9 ≤ Fintype.card V) :
    exponent S W ≤ (Fintype.card V : ℝ) := by
  have hn' : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast (show 1 < Fintype.card V by omega)
  have hcard : (ball S W).card ≤ Fintype.card V ^ Fintype.card V := by
    refine (card_le_univ _).trans ?_
    have he := Fintype.card_le_of_injective (fun g : Equiv.Perm V => (g : V → V))
      (fun _ _ h => Equiv.ext (congrFun h))
    rwa [Fintype.card_fun] at he
  have hreal : ((ball S W).card : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
    exact_mod_cast hcard
  have hpos : 0 < ((ball S W).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem S W⟩)
  rw [exponent, div_le_iff₀ (Real.log_pos hn')]
  simpa only [Real.log_pow] using Real.log_le_log hpos hreal

theorem start_size (n : ℕ) (H T : ℝ) (hn : 9 ≤ n)
    (hH : Real.exp (Real.exp 100000) ≤ H) (ht : H * Real.log n ≤ T) (hu : T ≤ n) :
    100000000 ≤ Real.log n ∧ 100000 ≤ Real.log (Real.log n) ∧
      10^30 ≤ H ∧ 1 ≤ Real.log T ∧ 0 < T := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith only [hn'])).mpr
      (by linarith only [Real.exp_one_lt_three,hn'])
  have hHp := (Real.exp_pos _).trans_le hH
  have hHT := (le_mul_of_one_le_right hHp.le hlog).trans ht
  have hTp := hHp.trans_le hHT
  have hlogT : Real.exp 100000 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hTp).mpr (hH.trans hHT)
  have hlogn := hlogT.trans (Real.log_le_log hTp hu)
  have hbig : (10 : ℝ)^30 ≤ Real.exp 100000 := calc
    _ = (1000 : ℝ)^10 := by norm_num
    _ ≤ Real.exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp 10000)) 10
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  exact ⟨by linarith only [hbig,hlogn],
    (Real.le_log_iff_exp_le (by linarith only [hlog])).mpr hlogn,
    by linarith only [hbig,Real.add_one_le_exp (Real.exp 100000),hH],
    by linarith only [hbig,hlogT],hTp⟩

theorem rad_cost (W a : ℕ) (L : ℝ) (hW : 1 ≤ W) (ha : a ≤ 100)
    (hL : 100000000 ≤ L) :
    Real.log (rad W L a) ≤ Real.log W + 200 * Real.log L := by
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have ha' : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  have hc : (1 : ℝ) ≤ ⌈L⌉₊ := le_trans (by linarith only [hL]) (Nat.le_ceil L)
  have hc' : 0 < (⌈L⌉₊ : ℝ) := zero_lt_one.trans_le hc
  have hceil : (⌈L⌉₊ : ℝ) ≤ L^2 := by
    have hf := Nat.ceil_lt_add_one (show 0 ≤ L by linarith only [hL])
    nlinarith only [hf,hL]
  have hlog := Real.log_le_log hc' hceil
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [rad, Nat.cast_mul, Nat.cast_pow, Real.log_mul hw.ne' (pow_pos hc' a).ne',
    Real.log_pow]
  have hmul := mul_le_mul ha' hlog (Real.log_nonneg hc) (by norm_num)
  linarith only [hmul]

theorem constant_cost (W : ℕ) (hW : 1 ≤ W) :
    Real.log (4000000*W : ℕ) ≤ Real.log W + 100 := by
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hb : (4000000 : ℝ) ≤ Real.exp 100 := calc
    _ ≤ (11 : ℝ)^10 := by norm_num
    _ ≤ Real.exp 10 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp 10)) 10
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4000000)).mpr hb
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hw.ne', add_comm]
  exact add_le_add le_rfl h

end Sixteen


end

-- ThirdNums.lean
section

/-!
# The third range of Proposition 16

The rounding loss and the two suffixes together cost at most twice T
after multiplication by log n. The factorial in the centralizer count
provides the gain that absorbs this loss.
-/

namespace Sixteen
open Real

private lemma log_two_le_one : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma quadratic_room {L T : ℝ} (hL : 100000000 ≤ L)
    (hT : exp (L*(1/10000)) ≤ T) : 10*L^2 ≤ T := by
  have hs : 10*(60000:ℝ)^6 ≤ L^4 :=
    (by norm_num : 10*(60000:ℝ)^6 ≤ (100000000:ℝ)^4).trans
      (pow_le_pow_left₀ (by norm_num) hL 4)
  calc
    _ = (10*(60000:ℝ)^6)*L^2 / (60000:ℝ)^6 := by ring
    _ ≤ L^4*L^2 / (60000:ℝ)^6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (by norm_num)
    _ = (L/60000)^6 := by ring
    _ ≤ exp (L/60000)^6 :=
      pow_le_pow_left₀ (by linarith only [hL])
        (by linarith only [add_one_le_exp (L/60000)]) 6
    _ = exp (L*(1/10000)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ T := hT

private lemma rounded_loss (L T : ℝ) (hL : 100000000 ≤ L)
    (hT : 10*L^2 ≤ T) :
    let r := ⌈L⌉₊
    let K := ⌊T-1⌋₊ - ⌈T/L⌉₊
    let j := K - 2*r
    (T-(j:ℝ))*L ≤ 2*T := by
  intro r K j
  have hL0 : 0 < L := by linarith only [hL]
  have hT0 : 0 ≤ T := (by positivity : 0 ≤ 10*L^2).trans hT
  have hr : (r:ℝ) < L+1 := Nat.ceil_lt_add_one hL0.le
  have hu : (⌈T/L⌉₊:ℝ) < T/L+1 := Nat.ceil_lt_add_one (div_nonneg hT0 hL0.le)
  have hfloor := Nat.lt_floor_add_one (T-1)
  have hj : ⌊T-1⌋₊ ≤ j + ⌈T/L⌉₊ + 2*r := by unfold j K; omega
  have hj' : (⌊T-1⌋₊:ℝ) ≤ (j:ℝ) + ⌈T/L⌉₊ + 2*r := by exact_mod_cast hj
  have hb : T-(j:ℝ) ≤ T/L + 10*L := by linarith only [hr,hu,hfloor,hj',hL]
  have hh := mul_le_mul_of_nonneg_right hb hL0.le
  rw [add_mul,div_mul_cancel₀ _ hL0.ne'] at hh
  linarith only [hh,hT]


theorem third_sizes (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : (n:ℝ)^((1:ℝ)/10000) ≤ T) :
    let L := Real.log n
    let r := ⌈L⌉₊
    let K := ⌊T-1⌋₊ - ⌈T/L⌉₊
    let j := K - 2*r
    1 ≤ r ∧ j + 2*r ≤ K ∧ 100000000 ≤ j ∧ T/2 ≤ (j:ℝ) ∧
      (T-(j:ℝ))*L ≤ 2*T ∧ L/20000 ≤ Real.log j := by
  intro L r K j
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    linarith only [hL,log_nonpos (Nat.cast_nonneg n) (h.trans zero_le_one)]
  change 100000000 ≤ L at hL
  rw [rpow_def_of_pos hn] at hT
  change exp (L*(1/10000)) ≤ T at hT
  have hL0 : 0 < L := by linarith only [hL]
  have hT0 : 0 < T := (exp_pos _).trans_le hT
  have hsq := quadratic_room hL hT
  have hloss : (T-(j:ℝ))*L ≤ 2*T := rounded_loss L T hL hsq
  have hhalf : T/2 ≤ (j:ℝ) := by
    apply (mul_le_mul_iff_left₀ hL0).mp
    have hh := mul_le_mul_of_nonneg_left (show 4 ≤ L by linarith only [hL]) hT0.le
    linarith only [hh,hloss]
  have hj : 100000000 ≤ j := by
    have h := pow_le_pow_left₀ (by norm_num) hL 2
    exact_mod_cast (show (100000000:ℝ) ≤ j by linarith only [hsq,h,hhalf])
  have hr : 1 ≤ r := by
    have h : L ≤ (r:ℝ) := Nat.le_ceil _
    exact_mod_cast (show (1:ℝ) ≤ r by linarith only [hL,h])
  refine ⟨hr,?_,hj,hhalf,hloss,?_⟩
  · unfold j at hj ⊢
    omega
  · have hj0 : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
    have hle := log_le_log hT0 (show T ≤ 2*(j:ℝ) by linarith only [hhalf])
    rw [log_mul (by norm_num) hj0.ne'] at hle
    linarith only [hle,(le_log_iff_exp_le hT0).mpr hT,hL,log_two_le_one]


/-- The last half of the factors in j! suffice for this estimate. -/
private lemma log_factorial (j : ℕ) (hj : 100000000 ≤ j) :
    (j:ℝ)*log j ≤ 8*log j.factorial := by
  let u := j/2
  have hu : 4 ≤ u := by unfold u; omega
  have hju : j ≤ 4*u := by unfold u; omega
  have hu' : (4:ℝ) ≤ u := by exact_mod_cast hu
  have hju' : (j:ℝ) ≤ 4*u := by exact_mod_cast hju
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hsq : (j:ℝ) ≤ (u:ℝ)^2 := by nlinarith only [hu',hju']
  have hl := log_le_log (by linarith only [hj'] : 0 < (j:ℝ)) hsq
  rw [log_pow,Nat.cast_ofNat] at hl
  have hu2 : 2*u ≤ j := by unfold u; omega
  have hpow : u^u ≤ j.factorial := calc
    _ ≤ (j+1-u)^u := Nat.pow_le_pow_left (by omega) _
    _ ≤ j.descFactorial u := Nat.pow_sub_le_descFactorial j u
    _ ≤ (j-u).factorial * j.descFactorial u :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ = _ := Nat.factorial_mul_descFactorial (by omega)
  have hlog : log ((u:ℝ)^u) ≤ log j.factorial :=
    log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [log_pow] at hlog
  have hh := mul_le_mul hju' hl (log_nonneg hj') (by positivity)
  linarith only [hh,hlog]

private lemma log_falling (n j : ℕ) (hj : 100000000 ≤ j) (hcap : 100*j ≤ 49*n) :
    (j:ℝ)*(log n - 1) ≤ log (n.descFactorial j) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < ((n-j:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (n:ℝ) ≤ 2*((n-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-j) by omega)
  have hl := log_le_log hn he
  rw [log_mul (by norm_num) hd.ne'] at hl
  have hdiff : log n - 1 ≤ log ((n-j:ℕ):ℝ) := by linarith only [hl,log_two_le_one]
  have hpow : (n-j)^j ≤ n.descFactorial j :=
    (Nat.pow_le_pow_left (show n-j ≤ n+1-j by omega) _).trans
      (Nat.pow_sub_le_descFactorial n j)
  have hh : log (((n-j:ℕ):ℝ)^j) ≤ log (n.descFactorial j) :=
    log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [log_pow] at hh
  exact (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)).trans hh


theorem third_gain (n j C B : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hj : 100000000 ≤ j) (hcap : 100*j ≤ 49*n) (hhalf : T/2 ≤ (j:ℝ))
    (hloss : (T-(j:ℝ))*Real.log n ≤ 2*T) (hlog : Real.log n/20000 ≤ Real.log j)
    (hc : 1 ≤ C) (h1 : j.factorial ≤ n * C^4) (h2 : n.descFactorial j * C ≤ 2*B) :
    T*(1+1/10000000)*Real.log n ≤ Real.log B := by
  have hn : 0 < n := by omega
  have hc' : 0 < C := hc
  have hd : 0 < n.descFactorial j := Nat.descFactorial_pos.mpr (by omega)
  have hb : 0 < B := by
    have hs := (Nat.mul_pos hd hc').trans_le h2
    omega
  have hfact : log j.factorial ≤ log ((n:ℝ)*(C:ℝ)^4) := by
    have hp := Nat.factorial_pos j
    exact log_le_log (by positivity) (by exact_mod_cast h1)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at hfact
  have hcnt : log ((n.descFactorial j:ℝ)*C) ≤ log (2*(B:ℝ)) :=
    log_le_log (by positivity) (by exact_mod_cast h2)
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at hcnt
  have hjL := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
  have hg : (j:ℝ)*log n ≤ 160000*log n + 640000*log C := by
    linarith only [log_factorial j hj,hjL,hfact]
  have hbase : (j:ℝ)*(log n - 1) + log C ≤ 1 + log B := by
    linarith only [log_falling n j hj hcap,hcnt,log_two_le_one]
  have hj' : (100000000:ℝ) ≤ j := by exact_mod_cast hj
  have hL0 : 0 ≤ log n := by linarith only [hL]
  have h₁ := mul_le_mul_of_nonneg_right hhalf hL0
  have h₂ := mul_le_mul_of_nonneg_right hj' hL0
  have h₃ := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg j)
  linarith only [hg,hbase,hhalf,hloss,h₁,h₂,h₃,hj']

end Sixteen



end

-- MiddleNums.lean
section

/-!
# The middle range with few fixed points

After saving two positions for the stabilizer, the loss in the principal
term is at most twice T. A lower bound on log log n absorbs this loss
in the gain from j log j.
-/

namespace Sixteen
open Real

private lemma middle_round (L T : ℝ) (hL : 100000000 ≤ L) (hT : 5*L ≤ T) :
    let K := ⌊T-1⌋₊ - ⌈T/L⌉₊
    let j := K-2
    j+2 ≤ K ∧ L ≤ (j:ℝ) ∧ (j:ℝ) ≤ T ∧ T/2 ≤ (j:ℝ) ∧ (T-(j:ℝ))*L ≤ 2*T := by
  intro K j
  have hL0 : 0 < L := by linarith only [hL]
  have hT0 : 0 < T := by linarith only [hT,hL]
  have hceil : (⌈T/L⌉₊:ℝ) < T/L + 1 := Nat.ceil_lt_add_one (div_nonneg hT0.le hL0.le)
  have hnat : ⌊T-1⌋₊ ≤ j + 2 + ⌈T/L⌉₊ := by unfold j K; omega
  have hreal : (⌊T-1⌋₊:ℝ) ≤ (j:ℝ) + 2 + ⌈T/L⌉₊ := by exact_mod_cast hnat
  have hloss : (T-(j:ℝ))*L ≤ 2*T := by
    have hh : T-(j:ℝ) ≤ T/L + 5 := by
      linarith only [hceil,hreal,Nat.lt_floor_add_one (T-1)]
    have hm := mul_le_mul_of_nonneg_right hh hL0.le
    rw [add_mul,div_mul_cancel₀ _ hL0.ne'] at hm
    linarith only [hm,hT]
  have hhalf : T/2 ≤ (j:ℝ) := by
    apply (mul_le_mul_iff_left₀ hL0).mp
    have hh := mul_le_mul_of_nonneg_left (show 4 ≤ L by linarith only [hL]) hT0.le
    linarith only [hh,hloss]
  have hj : L ≤ (j:ℝ) := by linarith only [hhalf,hT,hL]
  refine ⟨?_,hj,?_,hhalf,hloss⟩
  · have hj0 : 0 < j := Nat.cast_pos.mp (hL0.trans_le hj)
    unfold j at hj0 ⊢
    omega
  · have hjf : j ≤ ⌊T-1⌋₊ := by unfold j K; omega
    refine (Nat.cast_le.mpr hjf).trans ((Nat.floor_le ?_).trans ?_)
    · linarith only [hL,hT]
    · linarith


theorem middle_sizes (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) (hT : 4 * (⌈Real.log n ^ 4⌉₊:ℝ) ≤ T)
    (ht : T ≤ (n:ℝ)^((1:ℝ)/10000)) :
    let L := Real.log n
    let K := ⌊T-1⌋₊ - ⌈T/L⌉₊
    let j := K-2
    j+2 ≤ K ∧ L ≤ (j:ℝ) ∧ (j:ℝ) ≤ (n:ℝ)^((999:ℝ)/1000)+1 ∧
      T*L + (1/10000:ℝ)*T*Real.log T ≤ (j:ℝ)*L + (1/1000:ℝ)*j*Real.log j := by
  intro L K j
  change 100000000 ≤ L at hL
  change 4 * (⌈L^4⌉₊:ℝ) ≤ T at hT
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hL0 : 0 < L := by linarith only [hL]
  have h5 : 5*L ≤ T := by
    have h2 := pow_le_pow_right₀ hL1 (by decide : 2 ≤ 4)
    have hm := mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith only [hL]) hL0.le
    linarith only [h2,hm,hT,Nat.le_ceil (L^4),hL]
  obtain ⟨hK,hj,hjT,hhalf,hloss⟩ := middle_round L T hL h5
  refine ⟨hK,hj,?_,?_⟩
  · have hn : (1:ℝ) ≤ n := by
      by_contra! hh
      have hu : L ≤ 0 := log_nonpos (Nat.cast_nonneg _) hh.le
      linarith only [hL,hu]
    refine hjT.trans (ht.trans ?_)
    exact (rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/10000 ≤ 999/1000)).trans
      (le_add_of_nonneg_right zero_le_one)
  · have hT0 : 0 < T := by linarith only [hL,h5]
    have hj0 : 0 < (j:ℝ) := hL0.trans_le hj
    have hlog : 100000 ≤ log j := hll.trans (log_le_log hL0 hj)
    have hTj : T ≤ 2*(j:ℝ) := by linarith only [hhalf]
    have hupper : log T ≤ 1 + log j := by
      have he := log_le_log hT0 hTj
      rw [log_mul (by norm_num) hj0.ne'] at he
      linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := mul_le_mul hTj hupper
      (log_nonneg (show 1 ≤ T by linarith only [hL,h5])) (by positivity)
    have hlarge := mul_le_mul_of_nonneg_left hlog hj0.le
    change (T-(j:ℝ))*L ≤ 2*T at hloss
    linarith only [hloss,hh,hlarge,hTj,hj0]


theorem middle_radius (W : ℕ) (L : ℝ) (hL : 100000000 ≤ L) :
    2*W ≤ ⌊(400000:ℝ)*W*L^12⌋₊ ∧
      ⌊(400000:ℝ)*W*L^12⌋₊ ≤ W * ⌈L⌉₊^20 := by
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hL0 : 0 ≤ L := by linarith only [hL]
  constructor
  · apply Nat.le_floor
    push_cast
    calc
      _ ≤ 400000*(W:ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg W)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
  · have h8 : 400000 ≤ L^8 := by
      have h := pow_le_pow_right₀ hL1 (by decide : 1 ≤ 8)
      rw [pow_one] at h
      linarith only [h,hL]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow]
    refine (Nat.floor_le (by positivity)).trans ?_
    calc
      _ = (W:ℝ)*(400000*L^12) := by ring
      _ ≤ (W:ℝ)*(L^8*L^12) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h8 (by positivity)) (Nat.cast_nonneg W)
      _ = (W:ℝ)*L^20 := by rw [← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 (Nat.le_ceil _) _)
        (Nat.cast_nonneg W)

end Sixteen



end

-- FourCount.lean
section

/-!
# The count with four generators in the third range of Proposition 16

The four generators fix every entry of the tuple. Conjugating each by
a word permuting the entries again gives an element of the pointwise
stabilizer, at radius 6U. One further word realizes the tuple image.
-/

namespace Sixteen
open Finset WordBall BoundaryDecay LowDegree Complement
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {U j : ℕ}

private def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (6*U)).filter (fun g => onTuple j g x = x)

private theorem translate_count (x : Tuple V j) :
    (Eleven.imagesOf S U x).card * (stab S U x).card ≤ (ball S (7*U)).card := by
  let Y := Eleven.imagesOf S U x
  have hy (y : ↥Y) : ∃ g ∈ ball S U, onTuple j g x = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S U x) → ↥(ball S (7*U)) :=
    fun a => ⟨g a.1 * a.2.val, ball_mono (by omega : U + 6*U ≤ 7*U)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥(stab S U x)) : onTuple j (f a).val x = a.1.val := by
    change onTuple j (g a.1 * a.2.val) x = _
    rw [onTuple_mul, (mem_filter.mp a.2.property).2, he]
  have hinj : Function.Injective f := by
    rintro ⟨y,a⟩ ⟨z,b⟩ h
    have hyz : y = z := Subtype.ext ((hf (y,a)).symm.trans
      ((congrArg (fun t => onTuple j t.val x) h).trans (hf (z,b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hcard
  exact hcard

private theorem conjugate_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (σ : Equiv.Perm (Fin j)) (v g : Equiv.Perm V)
    (hv : v ∈ ball S (2*U)) (hσ : ∀ i, v (x i) = x (σ i))
    (hg : g ∈ ball S (2*U)) (hfix : ∀ i, g (x i) = x i) :
    v⁻¹ * (g*v) ∈ stab S U x := by
  refine mem_filter.mpr ⟨ball_mono (by omega : 2*U + (2*U + 2*U) ≤ 6*U)
    (WordBall.mul_mem (inv_mem hs hv) (WordBall.mul_mem hg hv)),?_⟩
  apply Function.Embedding.ext
  intro i
  change v.symm (g (v (x i))) = x i
  rw [hσ,hfix,← hσ,v.symm_apply_apply]

omit [Fintype V] [DecidableEq V] in
private theorem commute {a b g : Equiv.Perm V} (he : a⁻¹ * (g*a) = b⁻¹ * (g*b)) :
    (b*a⁻¹)*g = g*(b*a⁻¹) := by
  suffices ((b*a⁻¹)*g)*a = (g*(b*a⁻¹))*a from mul_right_cancel this
  simp only [mul_assoc,inv_mul_cancel,mul_one]
  rw [he,mul_inv_cancel_left]

/-- A quotient that centralizes all four generators and fixes one point
of the complement must fix the whole complement. Its support then lies
in the j entries of the tuple. -/
private theorem quotient_eq_one (hj : 100*j ≤ 49*Fintype.card V)
    (h : NoSmall S (2*U)) (x : Tuple V j) (H : List (Equiv.Perm V))
    (hc : Twelve.Connected x H) (t : ↥(outside x)) (d : Equiv.Perm V)
    (hd : d ∈ ball S (2*(2*U))) (ht : d t.val = t.val)
    (hcomm : ∀ g ∈ H, d*g = g*d) : d = 1 := by
  let P (a : ↥(outside x)) := d a.val = a.val
  have step : ∀ g ∈ H, ∀ a b : ↥(outside x), g a.val = b.val → (P a ↔ P b) := by
    intro g hg a b hab
    have he : d (g a.val) = g (d a.val) := congrArg (fun u : Equiv.Perm V => u a.val) (hcomm g hg)
    unfold P
    rw [← hab, he, g.injective.eq_iff]
  have hsub : univ.filter (fun a => d a ≠ a) ⊆ (outside x)ᶜ := by
    intro a ha
    exact mem_compl.mpr fun hx => (mem_filter.mp ha).2 ((hc P step t ⟨a,hx⟩).mp ht)
  have hle := card_le_card hsub
  rw [card_compl,← Fintype.card_coe (outside x),Complement.card] at hle
  by_contra hne
  have hm := h d hd hne
  omega

/-- The code records the inverse image of one complement point and the
four conjugates of the generators. Equality of codes forces equality of
the permutations of the j positions. -/
theorem four_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hj : 100*j ≤ 49*Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (h : NoSmall S (2*U)) (hf : FourOnComplement S U j) :
    ∃ C : ℕ, 1 ≤ C ∧ j.factorial ≤ Fintype.card V * C^4 ∧
      (Fintype.card V).descFactorial j * C ≤ 2*(ball S (7*U)).card := by
  obtain ⟨x,hx,H,hlen,hH,hc,_⟩ := hf
  refine ⟨(stab S U x).card, ?_, ?_, ?_⟩
  · exact card_pos.mpr ⟨1,mem_filter.mpr ⟨one_mem _ _,onTuple_one _ _⟩⟩
  · obtain ⟨t⟩ : Nonempty ↥(outside x) :=
      Fintype.card_pos_iff.mp (by rw [Complement.card]; omega)
    choose v hv hσ using Twelve.full_action hs x hx
    let code (a : Equiv.Perm (Fin j)) : V × (Fin H.length → ↥(stab S U x)) :=
      ((v a)⁻¹ t.val, fun i => ⟨(v a)⁻¹ * (H.get i * v a),
        conjugate_mem hs x a _ _ (hv a) (hσ a)
          (hH _ (H.get_mem i)).1 (hH _ (H.get_mem i)).2⟩)
    have hinj : Function.Injective code := by
      intro a b he
      have ht : (v a)⁻¹ t.val = (v b)⁻¹ t.val := congrArg Prod.fst he
      have hbase : (v b * (v a)⁻¹) t.val = t.val := by
        change v b ((v a)⁻¹ t.val) = t.val
        rw [ht]
        exact (v b).apply_symm_apply _
      have heq (g) (hg : g ∈ H) : (v b * (v a)⁻¹)*g = g*(v b * (v a)⁻¹) := by
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
        apply commute
        exact congrArg Subtype.val (congrFun (congrArg Prod.snd he) i)
      have hball : v b * (v a)⁻¹ ∈ ball S (2*(2*U)) := by
        rw [two_mul]
        exact WordBall.mul_mem (hv b) (inv_mem hs (hv a))
      have hone := quotient_eq_one hj h x H hc t _ hball hbase heq
      have hab : v a = v b := (mul_inv_eq_one.mp hone).symm
      apply Equiv.ext
      intro i
      apply x.injective
      rw [← hσ,← hσ,hab]
    have hcard := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,hlen,Fintype.card_coe] at hcard
    exact hcard
  · rw [WordBall.label_card] at hx
    refine (Nat.mul_le_mul_right _ hx.le).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (translate_count x)

end
end Sixteen


end

-- InductionLift.lean
section

/-!
# Lifting words in an induced action

A letter on Y has a representative of length at most 2U on the
ambient set. Distinct permutations of Y have distinct lifts, so a
ball containing the alternating group gives a factorial lower bound.
-/

namespace Sixteen
open Finset WordBall Fourteen

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U : ℕ} {h : Equiv.Perm V} {X Y : Finset V}

private theorem central_inverse (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {g : Equiv.Perm V} (hg : g ∈ central S U h X) : g⁻¹ ∈ central S U h X := by
  obtain ⟨hb,hc,hx⟩ := mem_central.mp hg
  refine mem_central.mpr ⟨inv_mem hs hb,?_,?_⟩
  · suffices g * (g⁻¹ * h) = g * (h * g⁻¹) from mul_left_cancel this
    rw [mul_inv_cancel_left,← mul_assoc,hc,mul_assoc,mul_inv_cancel,mul_one]
  · exact fun z hz => g.symm_apply_eq.mpr (hx z hz).symm

private theorem lift_list {P : Finset (Equiv.Perm ↥Y)}
    (hP : ∀ s, s ∈ P ↔ ∃ g ∈ central S U h X, ∀ y : ↥Y, (s y).val = g y.val)
    (l : List (Equiv.Perm ↥Y)) (hl : ∀ s ∈ l, s ∈ P) :
    ∃ g ∈ ball S (2*U*l.length), ∀ y : ↥Y, (l.prod y).val = g y.val := by
  induction l with
  | nil => exact ⟨1,one_mem _ _,fun _ => rfl⟩
  | cons s l ih =>
    obtain ⟨g,hg,he⟩ := (hP s).mp (hl s List.mem_cons_self)
    obtain ⟨v,hv,hf⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem s ha))
    refine ⟨g*v,?_,?_⟩
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      exact WordBall.mul_mem (mem_central.mp hg).1 hv
    · intro y
      change (s (l.prod y)).val = g (v y.val)
      rw [he,hf]

theorem lift_large (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (X Y : Finset V)
    (P : Finset (Equiv.Perm ↥Y))
    (hP : ∀ s, s ∈ P ↔ ∃ g ∈ central S U h X, ∀ y : ↥Y, (s y).val = g y.val) :
    (∀ s ∈ P, s⁻¹ ∈ P) ∧ ∀ R : ℕ, 2 ≤ Y.card →
      (∀ a ∈ alternatingGroup ↥Y, a ∈ ball P R) →
      Y.card.factorial ≤ 2*(ball S (2*U*R)).card := by
  constructor
  · intro s hs'
    obtain ⟨g,hg,he⟩ := (hP s).mp hs'
    refine (hP _).mpr ⟨g⁻¹,central_inverse hs hg,?_⟩
    intro y
    change (s.symm y).val = g.symm y.val
    apply g.injective
    rw [← he, s.apply_symm_apply, g.apply_symm_apply]
  intro R hY hall
  have hex (a : alternatingGroup ↥Y) : ∃ g ∈ ball S (2*U*R),
      ∀ y : ↥Y, (a.val y).val = g y.val := by
    obtain ⟨l,hl,hR,he⟩ := mem_ball.mp (hall a.val a.property)
    obtain ⟨g,hg,hf⟩ := lift_list hP l hl
    rw [he] at hf
    exact ⟨g,ball_mono (Nat.mul_le_mul_left _ hR) hg,hf⟩
  choose v hv he using hex
  let code (a : alternatingGroup ↥Y) : ↥(ball S (2*U*R)) := ⟨v a,hv a⟩
  have hinj : Function.Injective code := by
    intro a b hab
    have hval : v a = v b := congrArg Subtype.val hab
    apply Subtype.ext
    apply Equiv.ext
    intro y
    apply Subtype.ext
    rw [he,he,hval]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe] at hc
  let : Nontrivial ↥Y := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    exact hY)
  have hcard := Nat.mul_le_mul_left 2 hc
  rw [two_mul_card_alternatingGroup,Fintype.card_perm,Fintype.card_coe] at hcard
  exact hcard

end Sixteen


end

-- ManyFixed.lean
section

/-!
# A word with many fixed points

If growth already accounts for the rounding loss, the first alternative
holds. Otherwise Lemma 14 gives an induced action of smaller degree.
The image size in that lemma keeps the same lower bound on the exponent
relative to the logarithm of the new degree.
-/

namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay Fourteen
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def Nine (S : Finset (Equiv.Perm V)) : Prop :=
  ∀ p q : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Equiv.Perm V)),
    ∀ i, g (p i) = q i

def Child (S : Finset (Equiv.Perm V)) (U : ℕ) (H lo : ℝ) : Prop :=
  ∃ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)),
    9 ≤ Y.card ∧ Y.card < Fintype.card V ∧ lo ≤ Real.log Y.card ∧
    Real.log Y.card ≤ (999/1000 : ℝ)*Real.log (Fintype.card V) ∧
    (∀ g ∈ P, g⁻¹ ∈ P) ∧ Nine P ∧ H * Real.log Y.card ≤ exponent P 1 ∧
    ∀ R : ℕ, (∀ g ∈ alternatingGroup ↥Y, g ∈ ball P R) →
      Y.card.factorial ≤ 2*(ball S (2*U*R)).card

private theorem generator_exponent (P : Finset (Equiv.Perm V)) (a : ℝ)
    (hN : 0 < (Fintype.card V : ℝ)) (hL : 0 < Real.log (Fintype.card V))
    (ha : (Fintype.card V : ℝ)^a ≤ P.card) : a ≤ exponent P 1 := by
  have hp : P ⊆ ball P 1 := by
    intro g hg
    exact mem_ball.mpr ⟨[g],by simp [hg]⟩
  have hc := Real.log_le_log (Real.rpow_pos_of_pos hN a)
    (ha.trans (Nat.cast_le.mpr (card_le_card hp)))
  rw [Real.log_rpow hN] at hc
  exact (le_div_iff₀ hL).mpr hc

private theorem absorb_loss {T L k F lo : ℝ} (ht : 0 ≤ T) (hF : 0 ≤ F)
    (hlo : lo ≤ (9999/10000 : ℝ)*F) (hk : (9999/10000 : ℝ)*T ≤ k)
    (hloss : (T-k)*L ≤ (1/10^8 : ℝ)*k*F) :
    T*L + (1/10^8 : ℝ)*T*lo ≤ k*L + (1/10000000 : ℝ)*k*F := by
  have ha := mul_le_mul_of_nonneg_left hlo ht
  have hb := mul_le_mul_of_nonneg_right hk hF
  linarith only [ha,hb,hloss,mul_nonneg ht hF]

theorem many_fixed {S : Finset (Equiv.Perm V)} {U k : ℕ} {H T lo : ℝ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hH : 10^30 ≤ H)
    (hT : H*Real.log (Fintype.card V) ≤ T) (hl : 10 ≤ lo)
    (hlo : lo ≤ (9999/10000 : ℝ)*Real.log (fixed h).card)
    (hf : ((fixed h).card : ℝ) ≤ (Fintype.card V : ℝ)^((999 : ℝ)/1000))
    (hk : (9999/10000 : ℝ)*T ≤ k) (hu : (k : ℝ) ≤ ((fixed h).card : ℝ)^((1 : ℝ)/3))
    (hloss : (T-(k : ℝ))*Real.log (Fintype.card V) ≤ (1/10^8 : ℝ)*k*Real.log (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S U, ∀ i, g (p i) = q i) :
    T*Real.log (Fintype.card V) + (1/10^8 : ℝ)*T*lo ≤ Real.log (ball S (4*U)).card ∨
      Child S U H lo := by
  have hL₀ : 0 ≤ Real.log (Fintype.card V) := by linarith only [hL]
  have hH₀ : 0 ≤ H := by linarith only [hH]
  have hT₀ := (mul_nonneg hH₀ hL₀).trans hT
  have hF₀ : 0 ≤ Real.log (fixed h).card := by linarith only [hl,hlo]
  have hlarge : 100000000 * Real.log (Fintype.card V) ≤ (k : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hH hL₀,hT,hk,hL]
  have hk' : 100000000 ≤ k := by
    exact_mod_cast (show (100000000 : ℝ) ≤ k by linarith only [hlarge,hL])
  have hcube := Fourteen.cube_bound _ _ hu
  have hfp : 0 < (fixed h).card := (pow_pos (by omega : 0 < k) 3).trans_le hcube
  have hfn := card_le_univ (fixed h)
  have hnp : 0 < Fintype.card V := hfp.trans_le hfn
  have hfk : 100000000 * Real.log (fixed h).card ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hfp) (Nat.cast_le.mpr hfn))
      (by norm_num : (0 : ℝ) ≤ 100000000)).trans hlarge
  by_cases hb : T*Real.log (Fintype.card V) + (1/10^8 : ℝ)*T*lo ≤ Real.log (ball S (4*U)).card
  · exact Or.inl hb
  right
  have hlog := (le_of_not_ge hb).trans (absorb_loss hT₀ hF₀ hlo hk hloss)
  obtain ⟨X,Y,_,hy,_,_,hbig,hky,_,_,P,hP,hcard,htrans⟩ :=
    lemma_fourteen_of_bounds hs h hh hk' hfk hcube ht hlog
  have hyp : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hylo : lo ≤ Real.log Y.card := by
    have he := Real.log_le_log (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hfp) _) hbig
    rw [Real.log_rpow (Nat.cast_pos.mpr hfp)] at he
    exact hlo.trans he
  have hyhi : Real.log Y.card ≤ (999/1000 : ℝ)*Real.log (Fintype.card V) := by
    have hyf : Y.card ≤ (fixed h).card := card_le_card (hy.trans sdiff_subset)
    have he := Real.log_le_log hyp ((Nat.cast_le.mpr hyf).trans hf)
    rw [Real.log_rpow (Nat.cast_pos.mpr hnp)] at he
    exact he
  have hylt : Y.card < Fintype.card V := by
    by_contra! hge
    have he := Real.log_le_log (Nat.cast_pos.mpr hnp) (Nat.cast_le.mpr hge)
    linarith only [hL,hyhi,he]
  obtain ⟨hsym,hlift⟩ := lift_large hs h X Y P hP
  refine ⟨Y,P,by omega,hylt,hylo,hyhi,hsym,htrans,?_,fun R => hlift R (by omega)⟩
  have hstart : H * Real.log Y.card ≤ (9998/10000 : ℝ)*k := by
    linarith only [mul_le_mul_of_nonneg_left hyhi hH₀,hT,hk,hT₀]
  refine hstart.trans (generator_exponent P _ ?_ ?_ ?_)
  · rw [Fintype.card_coe]; exact hyp
  · rw [Fintype.card_coe]; linarith only [hl,hylo]
  · rw [Fintype.card_coe]; exact hcard

end
end Sixteen


end

-- FirstGrowth.lean
section

/-! Use the original ball for collisions and a larger ball for the accurate law.
We test for exceptionally many fixed points at a single radius that also covers
the later application of Lemma 12. -/
namespace Sixteen
open Finset WordBall BoundaryDecay LowDegree
noncomputable section

lemma first_radius {W R b : ℕ} {L c : ℝ} (hL : 100000000 ≤ L)
    (hc' : c ≤ 10^7) (hb : b ≤ 6)
    (hr : (R:ℝ) ≤ c * ((W:ℝ)+rad W L 10) * L^b) : R ≤ rad W L 20 := by
  have hW : (W:ℝ) ≤ rad W L 10 := Nat.cast_le.mpr (rad_base W _ hL)
  have hp : 1 ≤ L := by linarith only [hL]
  have hh : c*((W:ℝ)+rad W L 10) ≤ 20000000*rad W L 10 := by
    have hu := mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ (W:ℝ)+rad W L 10 by positivity)
    linarith only [hu,hW]
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine hr.trans ((mul_le_mul hh (pow_le_pow_right₀ hp hb)
    (pow_nonneg (zero_le_one.trans hp) _) (by positivity)).trans ?_)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (rad_real W 10 6 hL) (by norm_num : (0:ℝ) ≤ 20000000)).trans ?_
  exact_mod_cast rad_factor W hL (by decide : 20000000 ≤ 100000000) (by decide : 10+6 < 20)

lemma floor_cap (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    Real.log n^20 ≤ (n:ℝ)^((999:ℝ)/1000) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := two_le n hL; omega)
  have hl := (threshold n hL).2.1
  calc
    _ = (Real.log n ^ 4)^5 := by rw [← pow_mul]
    _ ≤ ((n:ℝ)^((1:ℝ)/10000))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hl,show 0 ≤ Real.log n ^ 4 by positivity]) _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W : ℕ} {H : ℝ}

def Capped (S : Finset (Equiv.Perm V)) (R : ℕ) : Prop :=
  ∀ g ∈ ball S R, g ≠ 1 → ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)

lemma choose_cap (S : Finset (Equiv.Perm V)) (W : ℕ)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hf : Capped S (2*W)) :
    let L := Real.log (Fintype.card V)
    ∃ F : ℝ, L^20 ≤ F ∧ F ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) ∧
      (∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F) ∧
      (F = L^20 ∨ ∃ g ∈ ball S (2*W), F = (fixed g).card) := by
  classical
  intro L
  by_cases hc : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ L^20
  · exact ⟨_,le_rfl,floor_cap _ hL,hc,Or.inl rfl⟩
  push Not at hc
  obtain ⟨g,hg,hne,hgt⟩ := hc
  let B := (ball S (2*W)).erase 1
  have hgb : g ∈ B := mem_erase.mpr ⟨hne,hg⟩
  obtain ⟨w,hw,hmax⟩ := B.exists_max_image (fun x => ((fixed x).card:ℝ)) ⟨g,hgb⟩
  obtain ⟨hne',hw'⟩ := mem_erase.mp hw
  exact ⟨_,hgt.le.trans (hmax g hgb),hf w hw' hne',
    fun x hx he => hmax x (mem_erase.mpr ⟨he,hx⟩), Or.inr ⟨w,hw',rfl⟩⟩


theorem first_growth (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hll : 100000 ≤ Real.log (Real.log (Fintype.card V)))
    (hH : 10^30 ≤ H) (hT : H*Real.log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ 5*Real.log (Fintype.card V)^4)
    (h : NoSmall S W)
    (hr : Ready S (rad W (Real.log (Fintype.card V)) 10) ⌊(1-eta)*exponent S W⌋₊)
    (hc : Capped S (rad W (Real.log (Fintype.card V)) 32)) :
    let L := Real.log (Fintype.card V)
    let T := exponent S W
    T*L + 1/10^8*T*Real.log L ≤ Real.log (ball S (rad W L 100)).card ∨
      Child S (rad W L 40) H (19*Real.log L) := by
  intro L T
  have hl : 0 ≤ L := by unfold L; linarith only [hL]
  have hb : 10^30*L ≤ T := (mul_le_mul_of_nonneg_right hH hl).trans hT
  have hlow : 100000*L ≤ T := by linarith only [hb,hl]
  have hpos : 0 ≤ T := by linarith only [hb,hl]
  have h2 (a : ℕ) (ha : 0 < a) : 2*W ≤ rad W L a := by
    simpa only [rad,pow_zero,mul_one] using
      rad_factor W hL (by decide : 2 ≤ 100000000) ha
  obtain ⟨F,hF,hf,hfix,hchoice⟩ := choose_cap S W hL
    (fun g hg => hc g (ball_mono (h2 32 (by decide)) hg))
  obtain ⟨hlo,hk,hu,hloss,hj,hjl,hju,hnum⟩ := first_sizes _ T F hL hb ht hF hf
  obtain ⟨σ,hσ,hi,ha⟩ := hr
  rcases hchoice with hbase | ⟨w,hw,he⟩
  · left
    obtain ⟨R,hR,hm⟩ := first_stabilizer hs h hL hlow ht rfl hF hf hfix hσ hi ha _ hj
    have hR' := first_radius hL le_rfl le_rfl hR
    have hm' := stab_mono hm hR'
    have hg := lemma_twelve_from_eleven hs hL hjl hju le_rfl hm'
      (fun g hg => hc g (ball_mono (rad_floor W 20 hL) hg))
    exact ((hnum hbase).trans hg).trans
      (log_ball_mono S (rad_factor W hL (by decide) (by decide)))
  · subst F
    obtain ⟨R,u,hR,hus,hmin⟩ := lemma_ten_one hs h hL hlow ht rfl hF hf hfix hσ hi ha
    have hR' := first_radius hL (by norm_num : (1010:ℝ) ≤ 10^7) (by decide : 5 ≤ 6) hR
    have htup := reach_mass hus hmin
    have hml : 10 ≤ 19*Real.log L := by unfold L; linarith only [hll]
    have hm := many_fixed hs w (ball_mono (h2 40 (by decide)) hw)
      hL hH hT hml hlo hf hk hu hloss (by
        intro p q
        obtain ⟨g,hg,hpq⟩ := htup p q
        exact ⟨g,ball_mono (hR'.trans (rad_mono W hL (by decide))) hg,hpq⟩)
    refine hm.imp_left fun hgain => le_trans ?_ (hgain.trans
      (log_ball_mono S (rad_factor W hL (by decide) (by decide))))
    have hl' : 0 ≤ Real.log L := by linarith only [hml]
    linarith only [mul_nonneg hpos hl']

end
end Sixteen

end

-- HighGrowth.lean
section

/-! A single use of Lemma 15 covers exceptionally many fixed points in
both of the first two ranges. -/
namespace Sixteen
open WordBall BoundaryDecay Finset LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W : ℕ} {H : ℝ}

theorem high_growth (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hH : 10^30 ≤ H) (hT : H*Real.log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ (Fintype.card V:ℝ)^((1:ℝ)/10000))
    (h : NoSmall S (rad W (Real.log (Fintype.card V)) 100))
    (hr : Ready S (rad W (Real.log (Fintype.card V)) 10) ⌊(1-eta)*exponent S W⌋₊)
    (hc : ¬ Capped S (rad W (Real.log (Fintype.card V)) 32)) :
    let L := Real.log (Fintype.card V)
    exponent S W*(1+1/10^10) ≤ exponent S (rad W L 100) ∨
      Child S (rad W L 40) H (9/10*L) := by
  intro L
  let T := exponent S W
  let D := ⌊(1-eta)*T⌋₊
  have hL' : 100000000 ≤ L := hL
  have hl : 0 < L := by linarith only [hL']
  have hb : 10^30*L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  obtain ⟨hd,hdn⟩ := target_degree _ _ hL hb ht
  have hd1 : 1 ≤ D := by
    exact_mod_cast (show (1:ℝ) ≤ D from le_trans (by linarith only [hL'] : (1:ℝ) ≤ L) hd)
  obtain ⟨p,hp,_,ha⟩ := hr
  unfold Capped at hc
  push Not at hc
  obtain ⟨g,hg,hne,hf⟩ := hc
  have hrs := rad_mono W hL (by decide : 32 ≤ 100)
  have hmov := h g (ball_mono (hrs.trans (by omega)) hg) hne
  obtain ⟨w,hw,hlo,hup⟩ := lemma_fifteen_of_accurate hs hL p hp
    (rad_mono W hL (by decide : 10 ≤ 32)) hd hdn ha g hg hf hmov
  obtain ⟨hlog,hk,hu,hloss⟩ := reduced_sizes _ T _ hL hb ht hlo
  have hm := many_fixed hs w (ball_mono (rad_product W hL) hw)
    hL hH hT (by linarith only [hL'] : 10 ≤ (9/10:ℝ)*L) hlog hup hk hu hloss (by
      intro x y
      obtain ⟨a,hg',hxy⟩ := reach_accurate hs hd1 hp ha x y
      exact ⟨a,ball_mono (rad_factor W hL (by decide) (by decide)) hg',hxy⟩)
  refine hm.imp_left fun hgain => (le_div_iff₀ hl).mpr ?_
  have hpos : 0 ≤ T := by linarith only [hb,hl]
  refine le_trans ?_ (hgain.trans (log_ball_mono S (rad_factor W hL (by decide) (by decide))))
  change T * _ * L ≤ T*L + _*T*(_*L)
  linarith only [mul_nonneg hpos hl.le]

end Sixteen

end

-- LateGrowth.lean
section

/-!
# The middle and final ranges of Proposition 16

The middle range uses pair mixing in a tuple stabilizer. The last range
keeps enough spare positions to obtain four generators on the complement.
-/

namespace Sixteen
open WordBall BoundaryDecay Finset Law

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W : ℕ} {σ : Prob V}

private lemma third_radius (W R : ℕ) (L : ℝ) (hL : 100000000 ≤ L)
    (hR : ((2*R : ℕ) : ℝ) ≤ 4004 * W * L^2) :
    7*R ≤ rad W L 100 := by
  have hw : (W : ℝ) * L^2 ≤ (rad W L 2 : ℝ) := by
    simpa only [rad,pow_zero,mul_one,Nat.zero_add] using rad_real W 0 2 hL
  have hb : R ≤ 4004 * rad W L 2 := by
    push_cast at hR
    have hh : (R : ℝ) ≤ 4004 * (rad W L 2 : ℝ) := by
      linarith only [hR,hw,Nat.cast_nonneg (α := ℝ) R]
    exact_mod_cast hh
  refine (Nat.mul_le_mul_left 7 hb).trans ?_
  rw [← Nat.mul_assoc]
  exact rad_factor W hL (by decide) (by decide)

theorem third_growth (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (h : NoSmall S (rad W (Real.log (Fintype.card V)) 100))
    (hT : (Fintype.card V : ℝ)^((1 : ℝ)/10000) ≤ exponent S W)
    (ht : 2 ≤ exponent S W) (hub : σ.Supported S W) (hi : ∀ g, σ.w g⁻¹ = σ.w g)
    (ha : Accuracy.Accurate ⌈Real.log (Fintype.card V)^4⌉₊ σ.w) :
    exponent S W * (1+1/10000000) ≤ exponent S (rad W (Real.log (Fintype.card V)) 100) := by
  let L := Real.log (Fintype.card V)
  let T := exponent S W
  let m := ⌊T-1⌋₊
  let j := m - ⌈T/L⌉₊ - 2*⌈L⌉₊
  have hn := two_le _ hL
  have hW := narrow h (rad_base W 100 hL)
  obtain ⟨_,hroom,hj,hhalf,hloss,hlog⟩ := third_sizes _ _ hL hT
  obtain ⟨R,hR,hfour⟩ :=
    lemma_thirteen_from_ten_three (j := j) hs hW hL hT rfl hub le_rfl hi ha hroom
  have hrad := third_radius W R L hL hR
  have hm := (Ten.sizes hs hW hn ht m rfl).2.1
  have hcap : 100*j ≤ 49*Fintype.card V := by
    have hjm : j ≤ m := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    have hh : 100*(j : ℝ) ≤ 49*Fintype.card V := by
      linarith only [hm,(Nat.cast_le.mpr hjm : (j : ℝ) ≤ m)]
    exact_mod_cast hh
  have hsmall : NoSmall S (2*R) := narrow h (le_trans (by omega : 2*R ≤ 7*R) hrad)
  obtain ⟨C,hc,h₁,h₂⟩ := four_count hs hcap hn hsmall hfour
  have hg := third_gain _ j C _ T hL hj hcap hhalf hloss hlog hc h₁ h₂
  exact (le_div_iff₀ (by linarith only [hL] : 0 < Real.log (Fintype.card V))).mpr
    (hg.trans (log_ball_mono S hrad))

theorem middle_growth (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hll : 100000 ≤ Real.log (Real.log (Fintype.card V))) (h : NoSmall S W)
    (hT : 4 * (⌈Real.log (Fintype.card V)^4⌉₊ : ℝ) ≤ exponent S W)
    (ht : exponent S W ≤ (Fintype.card V : ℝ)^((1 : ℝ)/10000))
    (hub : σ.Supported S W) (hi : ∀ g, σ.w g⁻¹ = σ.w g)
    (ha : Accuracy.Accurate ⌈Real.log (Fintype.card V)^4⌉₊ σ.w)
    (hf : ∀ g ∈ ball S (rad W (Real.log (Fintype.card V)) 20), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (Fintype.card V : ℝ)^((999 : ℝ)/1000)) :
    let T := exponent S W
    T*Real.log (Fintype.card V) + (1/10000 : ℝ)*T*Real.log T ≤
      Real.log (ball S (4000000*W)).card := by
  intro T
  let L := Real.log (Fintype.card V)
  let j := ⌊T-1⌋₊ - ⌈T/L⌉₊ - 2
  obtain ⟨hroom,hj,hcap,hgain⟩ := middle_sizes _ _ hL hll hT ht
  obtain ⟨hlo,hup⟩ := middle_radius W L hL
  have hfix : ∀ g ∈ ball S (2*W), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (Fintype.card V : ℝ)^((999 : ℝ)/1000) :=
    fun g hg => hf g (ball_mono (hlo.trans hup) hg)
  have hmix := stabilizer_from_ten_two (j := j) hs h hL hT rfl hfix hub le_rfl hi ha hroom
  have hcount := lemma_twelve_from_eleven hs hL hj hcap le_rfl hmix (by
    intro g hg
    push_cast at hg
    exact hf g (ball_mono hup hg))
  rw [show 10*(400000*W) = 4000000*W by ring] at hcount
  exact hgain.trans hcount

end Sixteen


end

-- GrowthStep.lean
section

/-! Proposition 16, one step. This statement does not assume a diameter
bound in smaller degrees. It exhibits the smaller action when needed. -/
namespace Sixteen
open WordBall Finset BoundaryDecay
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W D : ℕ} {H : ℝ}

theorem growth_step (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hll : 100000 ≤ Real.log (Real.log (Fintype.card V)))
    (hH : 10^30 ≤ H) (hT : H*Real.log (Fintype.card V) ≤ exponent S W)
    (h : NoSmall S (rad W (Real.log (Fintype.card V)) 100))
    (hD : (100/alpha)*Real.log (Fintype.card V) ≤ D)
    (hd : D ≤ Fintype.card V) (hr : Ready S W D) :
    let n := Fintype.card V
    let L := Real.log n
    let T := exponent S W
    let U := exponent S (rad W L 100)
    (∃ d : ℕ, D < d ∧ d ≤ n ∧ Real.log D + 1/10^22 ≤ Real.log d ∧
      Ready S (rad W L 100) d) ∨
    T*(1+1/10^10) ≤ U ∨
    (T ≤ 5*L^4 ∧ T*L+1/10^8*T*Real.log L ≤ U*L) ∨
    T*L+1/10000*T*Real.log T ≤ exponent S (4000000*W)*L ∨
    (T < (n:ℝ)^((1:ℝ)/10000) ∧ ∃ lo : ℝ, 19*Real.log L ≤ lo ∧
      (4*(⌈L^4⌉₊:ℝ) ≤ T → 9/10*L ≤ lo) ∧ Child S (rad W L 40) H lo) := by
  intro n L T U
  have hL' : 100000000 ≤ L := hL
  have hl : 0 < L := by linarith only [hL']
  have hb : 10^30*L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  have ht2 : 2 ≤ T := by linarith only [hb,hL']
  have hW := narrow h (rad_base W 100 hL)
  rcases select_law hs hW hL hb hD hd hr with ⟨d,he,hne,hlog,hsup⟩ | ⟨he,hlate⟩
  · exact Or.inl ⟨d,he,hne,hlog,hsup.mono (rad_mono W hL (by decide : 10 ≤ 100)) le_rfl hne⟩
  right
  obtain ⟨h0,h1,hlo⟩ := threshold n hL
  by_cases ht : T < (n:ℝ)^((1:ℝ)/10000)
  · by_cases hc : Capped S (rad W L 32)
    · right
      by_cases hm : 4*(⌈L^4⌉₊:ℝ) ≤ T
      · obtain ⟨p,hp,hi,ha⟩ := hlate hm
        have hg := middle_growth hs hL hll hW hm ht.le hp hi ha
          (fun g hg => hc g (ball_mono (rad_mono W hL (by decide : 20 ≤ 32)) hg))
        right
        left
        unfold exponent
        rw [div_mul_cancel₀ _ hl.ne']
        exact hg
      · have hle := (le_of_not_ge hm).trans h0
        rcases first_growth hs hL hll hH hT hle hW (he ht.le) hc with hg | hy
        · left
          refine ⟨hle,?_⟩
          unfold U exponent
          rw [div_mul_cancel₀ _ hl.ne']
          exact hg
        · exact Or.inr (Or.inr ⟨ht,_,le_rfl,fun ht' => (hm ht').elim,hy⟩)
    · rcases high_growth hs hL hH hT ht.le h (he ht.le) hc with hg | hy
      · exact Or.inl hg
      · exact Or.inr (Or.inr (Or.inr ⟨ht,_,hlo,fun _ => le_rfl,hy⟩))
  · have ht' := le_of_not_gt ht
    obtain ⟨p,hp,hi,ha⟩ := hlate (h0.trans (h1.trans ht'))
    have hg := third_growth hs hL h ht' ht2 hp hi ha
    left
    exact (mul_le_mul_of_nonneg_left (by norm_num : (1:ℝ)+1/10^10 ≤ 1+1/10000000)
      (by linarith only [ht2] : 0 ≤ T)).trans hg

end Sixteen

end

-- Potential.lean
section

/-!
# A bounded potential for the growth steps

Each of the four summands is nondecreasing. In the first range the
second one pays for the step, up to the cutoff at 5 log L. In the
middle range we apply the logarithmic estimate twice.
-/

namespace Sixteen
open Real

noncomputable def fuel (L T d : ℝ) : ℝ :=
  10^30 * (Real.log L * Real.log d + L * min (Real.log T) (5*Real.log L) +
    L * Real.log (Real.log T) + Real.log L * Real.log T)

theorem fuel_bounds (n : ℕ) (T d : ℝ) (hL : 100000000 ≤ Real.log n)
    (ht : 1 ≤ Real.log T) (hpos : 0 < T) (hu : T ≤ n)
    (hd : 1 ≤ d) (he : d ≤ n) :
    0 ≤ fuel (Real.log n) T d ∧
      fuel (Real.log n) T d ≤ 10^32 * Real.log n * Real.log (Real.log n) := by
  let L := log n
  change 100000000 ≤ L at hL
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hll : 0 ≤ log L := log_nonneg (by linarith only [hL])
  have hT0 : 0 < log T := by linarith only [ht]
  have hT : log T ≤ L := log_le_log hpos hu
  have hD : log d ≤ L := log_le_log (by linarith only [hd]) he
  have hclip : 0 ≤ min (log T) (5*log L) := le_min hT0.le (by positivity)
  change 0 ≤ fuel L T d ∧ fuel L T d ≤ 10^32*L*log L
  unfold fuel
  constructor
  · have hdn := log_nonneg hd
    have htn := log_nonneg ht
    positivity
  · have h₁ := mul_le_mul_of_nonneg_left hD hll
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (log T) (5*log L)) hL0
    have h₃ := mul_le_mul_of_nonneg_left (log_le_log hT0 hT) hL0
    have h₄ := mul_le_mul_of_nonneg_left hT hll
    linarith only [h₁,h₂,h₃,h₄,mul_nonneg hL0 hll]

/-- The loss in replacing a relative increment by the increment in
the logarithm is at most a factor of two for increments up to one. -/
private lemma scaled_log {x y a B : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hb : 0 < B) (ha : a ≤ B) (h : x*B+x*a ≤ y*B) :
    a ≤ 2*B*(log y-log x) := by
  have hy := hx.trans_le hxy
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hl
  have hh : (y-x)/y ≤ log y-log x := by
    rw [sub_div,div_self hy.ne']
    linarith only [hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*B))
  rw [← mul_div_assoc,le_div_iff₀ hy]
  linarith only [h,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hxy)]


private lemma clipped_gain {L T U : ℝ} (hL : 100000000 ≤ L)
    (ht : 0 < T) (hu : T ≤ U) (hcap : T ≤ 5*L^4)
    (h : T*L + 1/10^8*T*log L ≤ U*L) :
    (1/10^8:ℝ)*log L ≤
      2*L*(min (log U) (5*log L) - min (log T) (5*log L)) := by
  have hp : 0 < L := by linarith only [hL]
  have hll : (1/10^8:ℝ)*log L ≤ L := by
    linarith only [log_le_sub_one_of_pos hp,hL]
  have hlog : log (5:ℝ) + 1 ≤ log L := by
    have hh : 5 * exp 1 ≤ L := by linarith only [hL,exp_one_lt_three]
    have he := log_le_log (by positivity : 0 < 5*exp 1) hh
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
    exact he
  have hroom : 1 ≤ 5*log L - log T := by
    have he := log_le_log ht hcap
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at he
    linarith only [he,hlog]
  rw [min_eq_left (show log T ≤ 5*log L by linarith only [hroom])]
  rcases min_choice (log U) (5*log L) with hm | hm
  · rw [hm]
    exact scaled_log ht hu hp hll (by linarith only [h])
  · rw [hm]
    linarith only [hll,hL,mul_le_mul_of_nonneg_left hroom hp.le]

private lemma iterated_gain {L T U : ℝ} (hL : 100000000 ≤ L)
    (ht : 1 ≤ log T) (hp : 0 < T) (hu : T ≤ U) (hl : log T ≤ L)
    (h : T*L + 1/10000*T*log T ≤ U*L) :
    (1/40000:ℝ) ≤ L*(log (log U)-log (log T)) := by
  have hL0 : 0 < L := by linarith only [hL]
  have h₁ := scaled_log hp hu hL0
    (show 1/10000*log T ≤ L by linarith only [hL,hl]) (by linarith only [h])
  have h₂ := scaled_log (show 0 < log T by linarith only [ht])
    (log_le_log hp hu) hL0 (show 1/20000 ≤ L by linarith only [hL])
    (by linarith only [h₁])
  linarith only [h₂]


theorem fuel_gains (n : ℕ) (T U d e : ℝ) (hL : 100000000 ≤ Real.log n)
    (ht : 1 ≤ Real.log T) (hpos : 0 < T) (hu : T ≤ U) (hn : U ≤ n)
    (hd : 1 ≤ d) (he : d ≤ e) :
    let L := Real.log n
    let G := fuel L U e - fuel L T d
    0 ≤ G ∧
      (Real.log d + 1/10^22 ≤ Real.log e → 300*Real.log L ≤ G) ∧
      (T*(1+1/10^10) ≤ U → 300*Real.log L ≤ G) ∧
      (T ≤ 5*L^4 → T*L+1/10^8*T*Real.log L ≤ U*L → 300*Real.log L ≤ G) ∧
      (T*L+1/10000*T*Real.log T ≤ U*L → 100 ≤ G) := by
  intro L G
  change 100000000 ≤ L at hL
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hll : 0 ≤ log L := log_nonneg (by linarith only [hL])
  have hTU := log_le_log hpos hu
  have hde := log_le_log (by linarith only [hd] : 0 < d) he
  have hA := mul_le_mul_of_nonneg_left hde hll
  have hB := mul_le_mul_of_nonneg_left (min_le_min hTU (le_refl (5*log L))) hL0
  have hC := mul_le_mul_of_nonneg_left
    (log_le_log (by linarith only [ht] : 0 < log T) hTU) hL0
  have hD := mul_le_mul_of_nonneg_left hTU hll
  unfold G fuel
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hA,hB,hC,hD]
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hll
    linarith only [hB,hC,hD,hh,hll]
  · intro h
    have hh := scaled_log hpos hu zero_lt_one
      (by norm_num : (1/10^10:ℝ) ≤ 1) (by linarith only [h])
    have hgain := mul_le_mul_of_nonneg_left hh hll
    linarith only [hA,hB,hC,hgain,hll]
  · intro hcap h
    have hh := clipped_gain hL hpos hu hcap h
    linarith only [hA,hC,hD,hh,hll]
  · intro h
    have hle : log T ≤ L := log_le_log hpos (hu.trans hn)
    have hh := iterated_gain hL ht hpos hu hle h
    linarith only [hA,hB,hD,hh]


end Sixteen



end

-- Jump.lean
section

/-!
# Growth after lifting the alternating group

The factorial lower bound need only supply log B ≥ N/4. The two
thresholds on log N then give the required lower bounds on logₙ B.
-/

namespace Sixteen
open Real

private theorem factorial_gain (N B : ℕ) (hn : 9 ≤ N) (hc : N.factorial ≤ 2*B) :
    (N : ℝ)/4 ≤ log B := by
  have hpow : 2^(N-1) ≤ N.factorial := calc
    _ ≤ (N+1-(N-1))^(N-1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ N.descFactorial (N-1) := Nat.pow_sub_le_descFactorial N (N-1)
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_div (Nat.sub_le _ _)]
      exact Nat.div_le_self _ _
  have hb : 0 < B := by
    have hh := (Nat.factorial_pos N).trans_le hc
    omega
  have he : log ((2 : ℝ)^(N-1)) ≤ log (2*(B : ℝ)) :=
    log_le_log (by positivity) (by exact_mod_cast hpow.trans hc)
  rw [log_pow,log_mul (by norm_num) (by positivity),Nat.cast_sub (by omega),Nat.cast_one] at he
  have hn' : (9 : ℝ) ≤ N := by exact_mod_cast hn
  have htwo : 1/2 ≤ log 2 := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at hl
    linarith only [hl]
  linarith only [hn',he,mul_le_mul_of_nonneg_left htwo (show 0 ≤ (N : ℝ)-2 by linarith)]

private theorem exp_room {L : ℝ} (hL : 100000000 ≤ L) :
    4*L ≤ exp (L*(1/10000)) := by
  have hs : 4*(30000 : ℝ)^3 ≤ L^2 :=
    (by norm_num : 4*(30000 : ℝ)^3 ≤ (100000000 : ℝ)^2).trans
      (pow_le_pow_left₀ (by norm_num) hL 2)
  calc
    _ = 4*(30000 : ℝ)^3*L/(30000 : ℝ)^3 := by ring
    _ ≤ L^2*L/(30000 : ℝ)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by linarith)) (by norm_num)
    _ = (L/30000)^3 := by ring
    _ ≤ exp (L/30000)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (L/30000)]) 3
    _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring

theorem jump (n N B : ℕ) (hL : 100000000 ≤ Real.log n) (hn : 9 ≤ N)
    (hN : 19*Real.log (Real.log n) ≤ Real.log N) (hc : N.factorial ≤ 2*B) :
    let L := Real.log n
    4*(⌈L^4⌉₊ : ℝ) ≤ Real.log B / L ∧
      ((2/10000 : ℝ)*L ≤ Real.log N → (n : ℝ)^((1 : ℝ)/10000) ≤ Real.log B / L) := by
  intro L
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < (N : ℝ) := by positivity
  have hg := factorial_gain N B hn hc
  constructor
  · have hpow : L^19 ≤ (N : ℝ) := by
      apply (Real.log_le_log_iff (by positivity) hp).mp
      rw [log_pow,Nat.cast_ofNat]
      exact hN
    have h₄ : 1 ≤ L^4 := one_le_pow₀ (by linarith only [hL])
    have hceil : (⌈L^4⌉₊ : ℝ) ≤ 2*L^4 :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h₄])
    have h₅ : 32*L^5 ≤ L^6 := by
      rw [pow_succ L 5,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hL]) (by positivity)
    have h₆ : L^6 ≤ L^19 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
    apply (le_div_iff₀ hl).mpr
    linarith only [mul_le_mul_of_nonneg_right hceil hl.le,h₅,h₆,hpow,hg]
  · intro hlarge
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro hz; unfold L at hL; norm_num [hz] at hL)
    have hsq : exp (L*(1/10000)) * exp (L*(1/10000)) ≤ N := by
      rw [← exp_add,show L*(1/10000) + L*(1/10000) = (2/10000)*L by ring]
      exact (le_log_iff_exp_le hp).mp hlarge
    rw [rpow_def_of_pos (by positivity),le_div_iff₀ hl]
    change exp (L*(1/10000)) * L ≤ log B
    linarith only [hsq,hg,mul_le_mul_of_nonneg_left (exp_room hL) (exp_pos (L*(1/10000))).le]

theorem child_cost (n N : ℕ) (hL : 100000000 ≤ Real.log n) (hn : 9 ≤ N)
    (hcap : Real.log N ≤ 999/1000 * Real.log n) :
    let L := Real.log n
    let l := Real.log N
    l*Real.log l ≤ (999/1000)*L*Real.log L ∧
      (l ≤ 2/10000 * L → l*Real.log l ≤ (2/10000)*L*Real.log L) := by
  intro L l
  have hp : 0 < l := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hh : l ≤ L := by unfold l L; linarith only [hcap,hL]
  have hlog : 0 ≤ log L := log_nonneg (by unfold L; linarith only [hL])
  have hstep (a : ℝ) (ha : l ≤ a*L) : l*log l ≤ a*L*log L :=
    (mul_le_mul_of_nonneg_left (log_le_log hp hh) hp.le).trans
      (mul_le_mul_of_nonneg_right ha hlog)
  exact ⟨hstep _ hcap,hstep _⟩

end Sixteen


end
