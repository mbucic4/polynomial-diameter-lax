import Lax998107Proofs.DiameterBatch024
import Lax998107Proofs.DiameterBatch025
import Lax998107Proofs.DiameterBatch019
import Mathlib.Logic.Equiv.Fintype

namespace Lax998107Proofs

-- DistSample.lean
section

/-! # An upper variance bound for a sum sampled without replacement

Subtracting the population mean makes all off-diagonal terms
nonpositive by exchangeability and the vanishing of the total. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}

theorem one_sample (f : V → ℝ) (z : V) :
    (unif V).E (fun g => f (g z)) = (Fintype.card V:ℝ)⁻¹ * ∑ v, f v := by
  have hz : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he (w : V) : (unif V).E (fun g => f (g w)) = (unif V).E (fun g => f (g z)) := by
    rw [← e_right (swap z w) (fun g => f (g z))]
    simp only [Perm.mul_apply,swap_apply_left]
  have h : (Fintype.card V:ℝ) * (unif V).E (fun g => f (g z)) = ∑ v, f v := by
    calc
      _ = ∑ w, (unif V).E (fun g => f (g w)) := by
        simp_rw [he]
        rw [sum_const,card_univ,nsmul_eq_mul]
      _ = (unif V).E (fun g => ∑ w, f (g w)) := (e_sum _ _ (fun w g => f (g w))).symm
      _ = _ := by simp only [Equiv.sum_comp _ f,E_const]
  rw [← h,inv_mul_cancel_left₀ hz.ne']

theorem sample_mean (U : Finset V) (f : V → ℝ) :
    (unif V).E (fun g => ∑ z ∈ U, f (g z)) =
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v) := by
  rw [e_sum _ U (fun z g => f (g z))]
  simp only [one_sample f,sum_const,nsmul_eq_mul]

private theorem offdiag (f : V → ℝ) (hf : ∑ z, f z = 0) {z w : V} (hzw : z ≠ w) :
    (unif V).E (fun g => f (g z)*f (g w)) ≤ 0 := by
  let c (v : V) := (unif V).E (fun g => f (g z)*f (g v))
  have he : ∑ v, c v = 0 := by
    unfold c
    rw [← e_sum _ univ (fun v g => f (g z)*f (g v))]
    simp only [← mul_sum,Equiv.sum_comp _ f,hf,mul_zero,E_const]
  by_contra! hp
  change 0 < c w at hp
  have hc (v : V) : 0 ≤ c v := by
    by_cases hv : v = z
    · subst v
      exact e_nn _ fun _ => mul_self_nonneg _
    · have hh : swap w v z = z := swap_apply_of_ne_of_ne hzw (Ne.symm hv)
      have h : c v = c w := by
        unfold c
        rw [← e_right (swap w v) (fun g => f (g z)*f (g w))]
        simp only [Perm.mul_apply,hh,swap_apply_left]
      exact h.symm ▸ hp.le
  exact hp.not_ge ((single_le_sum (fun v _ => hc v) (mem_univ w)).trans_eq he)

private lemma sample_sq_zero (U : Finset V) (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (unif V).E (fun g => (∑ z ∈ U, f (g z))^2) ≤
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2) := by
  have he (z : V) (hz : z ∈ U) :
      (∑ w ∈ U, (unif V).E (fun g => f (g z)*f (g w))) ≤
        (Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2 := by
    refine le_trans (b := ∑ w ∈ U, if z = w then
      (unif V).E (fun g => f (g z)^2) else 0) ?_ ?_
    · refine sum_le_sum fun w _ => ?_
      split
      · rename_i h
        subst w
        simp only [sq,le_refl]
      · rename_i h
        exact offdiag f hf h
    · rw [sum_ite_eq_of_mem U z (fun _ => (unif V).E (fun g => f (g z)^2)) hz,
        one_sample (fun v => f v^2) z]
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul] at hh
  refine le_trans ?_ hh
  have hrow (z : V) : (∑ w ∈ U, (unif V).E (fun g => f (g z)*f (g w))) =
      (unif V).E (fun g => ∑ w ∈ U, f (g z)*f (g w)) :=
    (e_sum _ U (fun w g => f (g z)*f (g w))).symm
  simp_rw [hrow]
  rw [← e_sum _ U (fun z g => ∑ w ∈ U, f (g z) * f (g w))]
  exact le_of_eq (congrArg (unif V).E (funext fun g => by rw [sq,sum_mul]; simp only [mul_sum]))

theorem sample_variance (U : Finset V) (f : V → ℝ) (m : ℝ)
    (hm : (Fintype.card V:ℝ)*m = ∑ v, f v) :
    (unif V).E (fun g => ((∑ z ∈ U, f (g z)) - U.card*m)^2) ≤
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2) := by
  let F := fun z => f z - m
  have hF : ∑ z, F z = 0 := by
    unfold F
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hm,sub_self]
  have hs : ∑ z, F z ^ 2 ≤ ∑ z, f z ^ 2 := by
    simp only [F,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,nsmul_eq_mul,card_univ,← hm]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (sq_nonneg m)]
  have he := sample_sq_zero U F hF
  simp only [F,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity)) (Nat.cast_nonneg _))

end
end Four.Dist

end

-- DistSampleError.lean
section

/-! # Sampling bounds under an almost uniform law -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}

theorem sample_transfer (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) {r : ℕ} (hr : r ≤ 2) :
    |σ.E (fun g => (∑ z ∈ U, f (g z))^r) -
      (unif V).E (fun g => (∑ z ∈ U, f (g z))^r)| ≤ 1/(Fintype.card V:ℝ)^2 := by
  let X := fun z (g : Perm V) => f (g z)
  have hl (z : V) : LocalOn (insert z ∅) (X z) :=
    fun g h he => congrArg f (he z (mem_insert_self _ _))
  have ht := transfer_power (err_of_close hσ) (by omega) U X
    (fun z g => hf (g z)) r (S := ∅) (by rw [card_empty]; omega) hl
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hp : (0:ℝ) < Fintype.card V := zero_lt_one.trans_le hn'
  refine ht.trans ?_
  calc
    _ ≤ (Fintype.card V:ℝ)^r * (Fintype.card V:ℝ)^(-50:ℝ) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) _) (by positivity)
    _ ≤ (Fintype.card V:ℝ)^(-(2:ℝ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn'
      linarith only [show (r:ℝ) ≤ 2 by exact_mod_cast hr]
    _ = _ := by rw [Real.rpow_neg hp.le,Real.rpow_two,one_div]

theorem samples (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    let m := (Fintype.card V:ℝ)⁻¹ * ∑ v, f v
    let v := (Fintype.card V:ℝ)⁻¹ * ∑ v, f v ^ 2
    let a := (U.card:ℝ)*m
    let X := fun g : Perm V => ∑ z ∈ U, f (g z)
    let e := 1/(Fintype.card V:ℝ)^2
    a - e ≤ σ.E X ∧ σ.E (fun g => X g^2) ≤ a^2 + U.card*v + e ∧
      σ.E (fun g => (X g - a)^2) ≤ U.card*v + e := by
  intro m v a X e
  have hn' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hm : (Fintype.card V:ℝ)*m = ∑ z, f z := mul_inv_cancel_left₀ hn'.ne' _
  have hb : 0 ≤ m := mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
  have hb' : m ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hn').mp
    rw [hm,mul_one]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) (fun z _ => hf' z))
  have hvar : (unif V).E (fun g => (X g - a)^2) ≤ U.card*v := sample_variance U f m hm
  have hmean : (unif V).E X = a := sample_mean U f
  have hsquare : (unif V).E (fun g => X g^2) ≤ a^2 + U.card*v := by
    have he : (unif V).E (fun g => (X g - a)^2) =
        (unif V).E (fun g => X g^2) - a^2 := by
      have h (g : Perm V) : (X g - a)^2 = X g^2 - (2*a*X g - a^2) := by ring
      simp only [h,E_sub,E_mul,E_const,hmean]
      ring
    linarith only [he,hvar]
  have hunit (z : V) : |f z| ≤ 1 := (abs_of_nonneg (hf _)).trans_le (hf' z)
  have ht₁ := sample_transfer hn hσ U f hunit (r := 1) (by decide)
  simp only [pow_one] at ht₁
  have ht₂ := sample_transfer hn hσ U f hunit (r := 2) le_rfl
  have ht₃ := sample_transfer hn hσ U (fun z => f z - m)
    (fun z => abs_le.mpr (by constructor <;> linarith only [hf z,hf' z,hb,hb'])) (r := 2) le_rfl
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht₃
  change |σ.E X - (unif V).E X| ≤ e at ht₁
  change |σ.E (fun g => X g^2) - (unif V).E (fun g => X g^2)| ≤ e at ht₂
  change |σ.E (fun g => (X g - a)^2) - (unif V).E (fun g => (X g - a)^2)| ≤ e at ht₃
  exact ⟨by linarith only [(abs_le.mp ht₁).1,hmean],
    by linarith only [(abs_le.mp ht₂).2,hsquare],
    by linarith only [(abs_le.mp ht₃).2,hvar]⟩

end
end Four.Dist

end

-- GrowColumn.lean
section

/-! # Occupancy after one expansion

For a given endpoint take half the sum of the two incidence indicators.
The inequality 1_{j>0} ≥ (3j-j²)/2 for natural j only needs two moments.
The diagonal part of the second moment counts common edges. -/
namespace Four.Grow
open Finset Law Law.Prob LowDegree Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
  {A B : Finset (V × V)} {D : ℝ}

def column (A B : Finset (V × V)) (x z : V) : ℝ :=
  (bit A (z,x) + bit B (z,x))/2

def col (A : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z,x)

def common (A B : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z,x)*bit B (z,x)

omit [Fintype V] in
lemma col_unit (A B : Finset (V × V)) (x z : V) :
    0 ≤ column A B x z ∧ column A B x z ≤ 1 := by
  unfold column bit
  split_ifs <;> norm_num

private lemma col_sum (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z = (col A x + col B x)/2 := by
  simp only [column,col,← sum_div,sum_add_distrib]

private lemma col_square (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z ^ 2 = (col A x + col B x + 2*common A B x)/4 := by
  have he (z : V) : column A B x z ^ 2 =
      (bit A (z,x) + bit B (z,x) + 2*(bit A (z,x)*bit B (z,x)))/4 := by
    unfold column bit
    split_ifs <;> norm_num
  simp only [he,col,common,← sum_div,sum_add_distrib,← mul_sum]

omit [Fintype V] in
lemma incoming_map (A : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    (incoming A (S.map g.toEmbedding) 1 x:ℝ) = ∑ z ∈ S, bit A (g z,x) := by
  simp only [incoming,sum_map,Perm.one_apply,Equiv.toEmbedding_apply,bit,Nat.cast_sum]
  exact sum_congr rfl fun z _ => by by_cases hz : (g z,x) ∈ A <;> simp [hz]

private lemma occupied (A B : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    let X := ∑ z ∈ S, column A B x (g z)
    3 * X - 2 * X^2 ≤ bit (expandSet (S.map g.toEmbedding) A B) x := by
  intro X
  let J := incoming A (S.map g.toEmbedding) 1 x + incoming B (S.map g.toEmbedding) 1 x
  have he : (J:ℝ) = 2*X := by
    unfold J X column
    rw [Nat.cast_add,incoming_map,incoming_map,← sum_div,sum_add_distrib]
    ring
  unfold bit
  split
  · rename_i h
    have hp : 0 < J := (mem_expandSet _ _ _ _).mp h
    by_cases h1 : J = 1
    · rw [h1,Nat.cast_one] at he
      rw [show X = 1/2 by linarith only [he]]
      norm_num
    · have hx : 1 ≤ X := by
        linarith only [he,show (2:ℝ) ≤ J by exact_mod_cast (show 2 ≤ J by omega)]
      nlinarith only [hx]
  · rename_i h
    have hz : J = 0 := Nat.eq_zero_of_not_pos (fun hJ => h ((mem_expandSet _ _ _ _).mpr hJ))
    rw [hz,Nat.cast_zero] at he
    rw [show X = 0 by linarith only [he]]
    norm_num

theorem one_column (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Finset V) (x : V) (ha : col A x ≤ D) (hb : col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card:ℝ)/n
    r*(col A x + col B x) - r*common A B x - (2*(r*D)^2 + 5*(1/n^2)) ≤
      σ.E (fun g => bit (expandSet (S.map g.toEmbedding) A B) x) := by
  intro n r
  let X (g : Perm V) := ∑ z ∈ S, column A B x (g z)
  let m := (S.card:ℝ) * (n⁻¹ * ∑ z, column A B x z)
  have hr : 0 ≤ r := by unfold r n; positivity
  have he : m = r*((col A x + col B x)/2) := by unfold m r; rw [col_sum,div_eq_mul_inv (S.card:ℝ) n,mul_assoc]
  have hp : 0 ≤ m := by
    unfold m n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun z _ => (col_unit A B x z).1))
  have hu : m^2 ≤ (r*D)^2 := by
    apply pow_le_pow_left₀ hp
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) hr
  have hh : (S.card:ℝ) * (n⁻¹ * ∑ z, column A B x z ^ 2) =
      r*((col A x + col B x + 2*common A B x)/4) := by
    unfold r
    rw [col_square,div_eq_mul_inv (S.card:ℝ) n,mul_assoc]
  obtain ⟨h₁,h₂,_⟩ := Dist.samples hn hσ S (column A B x)
    (fun z => (col_unit A B x z).1) (fun z => (col_unit A B x z).2)
  change m - 1/n^2 ≤ σ.E X at h₁
  change σ.E (fun g => X g ^ 2) ≤ m^2 + (S.card:ℝ) *
    (n⁻¹ * ∑ z, column A B x z ^ 2) + 1/n^2 at h₂
  rw [hh] at h₂
  refine le_trans (b := σ.E (fun g => 3*X g - 2*X g^2)) ?_
    (Dist.e_mono _ fun g => occupied A B S g x)
  rw [E_sub,E_mul,E_mul]
  linarith only [he,hu,h₁,h₂]

end
end Four.Grow

end

-- GrowAverage.lean
section

/-! # Overlap and edge counts for two independent graph labels -/
namespace Four.Grow
open Finset Law Law.Prob LowDegree Five
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d a ε : ℝ}

def mean (f : I → ℝ) := (Fintype.card I:ℝ)⁻¹ * ∑ i, f i

lemma all_edges (G : Finset (V × V)) : (∑ x, ∑ z, bit G (z,x)) = (G.card:ℝ) := by
  have h : (∑ z, bit G z) = (G.card:ℝ) := by
    unfold bit
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type_right] at h
  exact h

def overlap (G H : Finset (V × V)) := ∑ x, ∑ z, bit G (z,x)*bit H (z,x)

end
end Four.Grow

end

-- GrowFixed.lean
section

/-! # A fixed set and two fixed graphs -/
namespace Four.Grow
open Finset Law Law.Prob Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
  {A B : Finset (V × V)} {D d t : ℝ} {S U : Finset V}

lemma bit_card (U : Finset V) : (∑ x, bit U x) = (U.card:ℝ) := by
  unfold bit
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem expected_size (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Finset V) (ha : ∀ x, col A x ≤ D) (hb : ∀ x, col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card:ℝ)/n
    r*((A.card:ℝ) + B.card) - r*overlap A B - n*(2*(r*D)^2 + 5*(1/n^2)) ≤
      σ.E (fun g => ((expandSet (S.map g.toEmbedding) A B).card:ℝ)) := by
  intro n r
  have h := sum_le_sum (s := univ) fun x _ => one_column hn hσ S x (ha x) (hb x)
  rw [← Dist.e_sum σ univ
    (fun x g => bit (expandSet (S.map g.toEmbedding) A B) x)] at h
  simp only [bit_card,sum_sub_distrib,← mul_sum,sum_add_distrib,
    col,all_edges,sum_const,card_univ,nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold r n common overlap
  ring

end
end Four.Grow

end

-- DisplaceCount.lean
section

/-!
# Incidences for the displacement lemma

A configuration is the restriction of a word to U. We count ordered
images instead of subsets. This gives a simple upper bound by the number
of all functions on U and the same degree doubling as for subsets.

The word may be required to fix a prescribed set F throughout. This
allows direct use inside a pointwise stabilizer.
-/
namespace Seventeen
open Finset Equiv WordBall
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def configs (A : Finset (Perm X)) (U F : Finset X) (R : ℕ) : Finset (↥U → X) :=
  ((ball A R).filter fun g => ∀ z ∈ F, g z = z).image fun g u => g u

def degree (U : Finset X) (M : Finset (↥U → X)) (x : X) :=
  (M.filter fun f => x ∈ univ.image f).card

variable {A : Finset (Perm X)} {U F V : Finset X} {R W : ℕ}

lemma mem_configs {f : ↥U → X} :
    f ∈ configs A U F R ↔ ∃ g ∈ ball A R, (∀ z ∈ F, g z = z) ∧ (fun u : ↥U => g u) = f := by
  simp only [configs,mem_image,mem_filter,and_assoc]

omit [Fintype X] in
lemma incidence (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X) :
    (∑ x ∈ Z, degree U M x) = ∑ f ∈ M, (Z ∩ univ.image f).card := by
  calc
    _ = ∑ x ∈ Z, ∑ f ∈ M, if x ∈ univ.image f then 1 else 0 := by
      simp [degree]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,sum_const]
      simp

omit [Fintype X] in
lemma degree_lower (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X)
    {d : ℕ} (hd : ∀ x ∈ Z, d ≤ degree U M x) :
    Z.card * d ≤ U.card * M.card := by
  calc
    _ = ∑ _x ∈ Z, d := by simp
    _ ≤ ∑ x ∈ Z, degree U M x := sum_le_sum hd
    _ ≤ ∑ _f ∈ M, U.card := by
      rw [incidence]
      refine sum_le_sum fun f _ => ?_
      exact (card_le_card inter_subset_right).trans
        (card_image_le.trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype X] in
lemma degree_upper (U : Finset X) (M : Finset (↥U → X)) (Z : Finset X)
    (hhit : ∀ f ∈ M, (Z ∩ univ.image f).Nonempty)
    {d : ℕ} (hd : ∀ x ∈ Z, degree U M x ≤ d) :
    M.card ≤ Z.card * d := by
  calc
    _ = ∑ _f ∈ M, 1 := by simp
    _ ≤ ∑ x ∈ Z, degree U M x := by
      rw [incidence]
      exact sum_le_sum fun f hf => card_pos.mpr (hhit f hf)
    _ ≤ ∑ _x ∈ Z, d := sum_le_sum hd
    _ = _ := by simp

lemma degree_step (U : Finset X) (R : ℕ) {x y : X}
    {a : Perm X} (ha : a ∈ ball A W) (hfix : ∀ z ∈ F, a z = z) (hxy : a x = y) :
    degree U (configs A U F R) x ≤ degree U (configs A U F (W+R)) y := by
  unfold degree
  refine card_le_card_of_injOn (fun f : ↥U → X => a ∘ f) ?_ ?_
  · intro f hf
    obtain ⟨hf,hx⟩ := mem_filter.mp hf
    obtain ⟨g,hg,hg',rfl⟩ := mem_configs.mp hf
    refine mem_filter.mpr ⟨mem_configs.mpr ⟨a*g,mul_mem ha hg,?_,rfl⟩,?_⟩
    · intro z hz
      rw [Perm.mul_apply,hg' z hz,hfix z hz]
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u,hu,(congrArg a hu').trans hxy⟩
  · exact fun _ _ _ _ he => funext fun u => a.injective (congrFun he u)

omit [Fintype X] [DecidableEq X] in
lemma avoids_fixed {g : Perm X} (hfix : ∀ z ∈ F, g z = z) {x : X}
    (hx : x ∉ F) : g x ∉ F := by
  intro h
  exact hx ((g.injective (hfix (g x) h)) ▸ h)

lemma config_hits (hU : ∀ x ∈ U, x ∉ F)
    (hh : ∀ g ∈ ball A R, (∀ z ∈ F, g z = z) → ∃ x ∈ U, g x ∈ V) :
    ∀ f ∈ configs A U F R, ((V \ F) ∩ univ.image f).Nonempty := by
  intro f hf
  obtain ⟨g,hg,hg',rfl⟩ := mem_configs.mp hf
  obtain ⟨x,hx,hv⟩ := hh g hg hg'
  exact ⟨g x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv,avoids_fixed hg' (hU x hx)⟩,
    mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩⟩

end
end Seventeen

end

-- DisplaceGrowth.lean
section

/-! # Doubling the degree at each step until the forbidden set is missed -/
namespace Seventeen
open Finset Equiv WordBall
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {W k : ℕ}

lemma degree_start (A : Finset (Perm X)) (hu : 0 < U.card) (hU : ∀ x ∈ U, x ∉ F) :
    ∃ x ∉ F, 1 ≤ degree U (configs A U F 0) x := by
  obtain ⟨x,hx⟩ := card_pos.mp hu
  refine ⟨x,hU x hx,card_pos.mpr ?_⟩
  refine ⟨(fun u : ↥U => (u.val:X)),mem_filter.mpr ⟨?_,?_⟩⟩
  · exact mem_configs.mpr ⟨1,one_mem A _,fun _ _ => rfl,rfl⟩
  · exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩

end Seventeen

end

-- DisplaceRadius.lean
section

/-! # Logarithmic radius for displacing a set -/
namespace Seventeen
open Real

noncomputable def steps (u n : ℕ) := 1 + ⌈(u:ℝ)*log n/log 2⌉₊

end Seventeen

end

-- DisplaceTuple.lean
section

/-! # Word bounds on tuples and pointwise stabilizers

The tuple bound realizes any given permutation on at most k points.
Conversely, the step from k to k+1 requires one more point to be moved
inside a pointwise stabilizer.
-/
namespace Seventeen
open Finset Equiv WordBall LowDegree
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R : ℕ}

def Routes (A : Finset (Perm X)) (k W : ℕ) : Prop :=
  ∀ x y : Tuple X k, ∃ g ∈ ball A W, onTuple k g x = y

theorem Routes.realize (h : Routes A k W) (hk : k ≤ Fintype.card X) (hF : F.card ≤ k)
    (g : Perm X) : ∃ a ∈ ball A W, ∀ z ∈ F, a z = g z := by
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ F) hF
    (by rwa [card_univ] : k ≤ (univ : Finset X).card)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
  let x : Tuple X k := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨a,ha,he⟩ := h x (onTuple k g x)
  refine ⟨a,ha,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hT hz⟩
  have hu : a (e i).val = g (e i).val := DFunLike.congr_fun he i
  rwa [hi] at hu

theorem Routes.pin (h : Routes A k W) (hk : k ≤ Fintype.card X) (hF : F.card < k) :
    ∀ x ∉ F, ∀ y ∉ F, ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y := by
  intro x hx y hy
  obtain ⟨g,hg,he⟩ := h.realize hk
    ((card_insert_le x F).trans hF) (swap x y)
  refine ⟨g,hg,fun z hz => ?_,(he x (mem_insert_self _ _)).trans (swap_apply_left _ _)⟩
  exact (he z (mem_insert_of_mem hz)).trans
    (swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz)))

theorem Routes.succ (h : Routes A k W)
    (hm : ∀ F : Finset X, F.card = k → ∀ x ∉ F, ∀ y ∉ F, x ≠ y →
      ∃ g ∈ ball A R, (∀ z ∈ F, g z = z) ∧ g x = y) :
    Routes A (k+1) (W+R) := by
  intro x y
  let p := (Fin.succEmb k).trans x
  let q := (Fin.succEmb k).trans y
  obtain ⟨a,ha,he⟩ := h p q
  have hu (i : Fin k) : a (x i.succ) = y i.succ := DFunLike.congr_fun he i
  let F := univ.image q
  have hc : F.card = k := by unfold F; rw [card_image_of_injective _ q.injective,card_univ,Fintype.card_fin]
  have hx : a (x 0) ∉ F := by
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    exact Fin.succ_ne_zero i (x.injective (a.injective ((hu i).trans hi)))
  have hy : y 0 ∉ F := by
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    exact Fin.succ_ne_zero i (y.injective hi)
  have hb : ∃ b ∈ ball A R, (∀ z ∈ F, b z = z) ∧ b (a (x 0)) = y 0 := by
    by_cases hf : a (x 0) = y 0
    · exact ⟨1,one_mem _ _,fun _ _ => rfl,hf⟩
    · exact hm F hc _ hx _ hy hf
  obtain ⟨b,hb,hfix,h₀⟩ := hb
  rw [Nat.add_comm]
  refine ⟨b*a,mul_mem hb ha,Function.Embedding.ext ?_⟩
  intro i
  change b (a (x i)) = y i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i =>
    rw [hu i]
    exact hfix _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

omit [Fintype X] in
theorem pair_map {x y u v : X}
    (hx : x ∉ F) (hy : y ∉ F) (hxy : x ≠ y) (hu : u ∉ U) (hv : v ∉ U)
    (huv : u ≠ v) (hsize : F.card ≤ U.card) :
    ∃ p : Perm X, p x = u ∧ p y = v ∧ ∀ z ∈ F, p z ∈ U := by
  classical
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hsize
  obtain ⟨p,hp⟩ := Perm.exists_map_finset_eq F T he.symm
  have hz (z : X) (h : z ∈ F) : p z ∈ U := ht (hp ▸ mem_map.mpr ⟨z,h,rfl⟩)
  let q := swap (p x) u * p
  have hq : q x = u := swap_apply_left _ _
  have hqz (z : X) (h : z ∈ F) : q z ∈ U := by
    change swap (p x) u (p z) ∈ U
    rw [swap_apply_of_ne_of_ne (fun h' : p z = p x => hx (p.injective h' ▸ h))
      (fun h' : p z = u => hu (h' ▸ hz z h))]
    exact hz z h
  refine ⟨swap (q y) v * q,?_,swap_apply_left _ _,?_⟩
  · change swap (q y) v (q x) = u
    rw [swap_apply_of_ne_of_ne (fun h => hxy (q.injective h)) (fun h => huv (hq.symm.trans h)),hq]
  · intro z h
    change swap (q y) v (q z) ∈ U
    rw [swap_apply_of_ne_of_ne (fun h' : q z = q y => hy (q.injective h' ▸ h))
      (fun h' : q z = v => hv (h' ▸ hqz z h))]
    exact hqz z h

end Seventeen

end

-- DisplacePosition.lean
section

/-!
# Positioning the fixed points for Proposition 17

The three unprescribed points are moved away from the exceptional
cycles inside the stabilizer of the prescribed images. A simultaneous
move sending the two chosen points to one another now suffices for
the tuple induction.
-/
namespace Seventeen
open Finset Equiv WordBall
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {k W R : ℕ} {x y x₀ y₀ : X}

noncomputable def positionLength (n W : ℕ) : ℕ := (1+⌊8*Real.log n⌋₊)*W

end Seventeen

end

-- DisplaceIteration.lean
section

/-! # Iterating the tuple step in Proposition 17 -/
namespace Seventeen
open Finset WordBall LowDegree Sixteen Equiv Real

noncomputable def factor (n : ℕ) : ℕ := 4 + 2*⌊8*log n⌋₊

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U V : Finset X} {k K W R : ℕ} {x₀ y₀ : X}

lemma Routes.mono (h : Routes A k W) (hr : W ≤ R) : Routes A k R := by
  intro x y
  obtain ⟨g,hg,he⟩ := h x y
  exact ⟨g,ball_mono hr hg,he⟩

end Seventeen

end
