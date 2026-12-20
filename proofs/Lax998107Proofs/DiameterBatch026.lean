import Lax998107Proofs.DiameterBatch024
import Lax998107Proofs.DiameterBatch025
import Lax998107Proofs.DiameterBatch019
import Mathlib.Logic.Equiv.Fintype

namespace Lax998107Proofs

-- TrimAverages.lean
section

/-! # Size and boundary estimates after averaging the labels -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {E F : Finset (Tuple V 7)}
  {a ε : ℝ}

private lemma transpose_mean {I : Type*} [Fintype I] (p : Prob V)
    (f : I → Equiv.Perm V → ℝ) (G : Equiv.Perm V → ℝ)
    (h : ∀ g, (∑ i, f i g) = G g) : (∑ i, p.E (f i)) = p.E G := by
  unfold Prob.E
  rw [sum_comm]
  simp only [← mul_sum,h]

theorem graph_mean_change (E : Finset (Tuple V 7)) (p : Prob V) :
    (∑ z, rowMean (graphs E) p z) =
      (Fintype.card (Tuple V 5):ℝ)⁻¹ * boundary p E := by
  rw [rowMean_total]
  congr 1
  refine transpose_mean p _ (changeSum E) ?_
  intro g
  have hg := graphs_change E g
  simp only [Fintype.sum_prod_type] at hg
  exact hg

theorem completion_mean_change (E : Finset (Tuple V 7)) (p : Prob V) :
    (∑ W, p.E (fun g => setChange (completions E W) (completions E (onTuple 6 g W)) g)) =
      boundary p E :=
  transpose_mean p _ (changeSum E) (completions_change E)

theorem family_change (hn : 6 ≤ Fintype.card V) (he : 0 ≤ ε) {p : Prob V}
    (hb : boundary p F ≤ ε*E.card) :
    FamilyChange (graphs F) (completions F) p (completionScale E) ε := by
  constructor
  · rw [graph_mean_change]
    refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
    rw [mul_left_comm,scale_graphs hn,← mul_assoc]
    have hd : 0 ≤ completionScale E := by unfold completionScale; positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) he) hd
  · rw [completion_mean_change]
    refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
    rw [mul_left_comm,completionScale,div_eq_inv_mul]

theorem mean_edge_lower (hn : 6 ≤ Fintype.card V)
    (hf : (1-ε)*(E.card:ℝ) ≤ F.card) :
    (1-ε)*((Fintype.card V:ℝ)-5)*completionScale E ≤
      (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, ((graphs F Z).card:ℝ) := by
  rw [← Nat.cast_sum,graphs_card,mul_assoc,← scale_graphs hn,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

theorem mean_size_lower (hf : (1-ε)*(E.card:ℝ) ≤ F.card) :
    (1-ε)*completionScale E ≤
      (Fintype.card (Tuple V 6):ℝ)⁻¹ * ∑ W, ((completions F W).card:ℝ) := by
  rw [← Nat.cast_sum,completions_card,completionScale,div_eq_inv_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

omit [DecidableEq V] in
theorem averaged_cap (hn : 6 ≤ Fintype.card V) (ha : 0 ≤ a) :
    (Fintype.card (Tuple V 5):ℝ)⁻¹ * ((1+a)*E.card / Fintype.card V) ≤
      (1+a)*completionScale E := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_div_assoc,mul_left_comm,scale_graphs hn]
  apply (div_le_iff₀ hp).mpr
  have hd : 0 ≤ completionScale E := by unfold completionScale; positivity
  calc
    _ = (1+a)*completionScale E*((Fintype.card V:ℝ)-5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity)

end
end Four

end

-- TrimConclusion.lean
section

/-! # From a seven-point relation to the two random families -/
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V] {E F : Finset (Tuple V 7)}
    {σ ν : Prob V} {a ε : ℝ}

private lemma pair_mean (hn : 6 ≤ Fintype.card V) (ha : 0 ≤ a)
    (h : ∀ (i : Fin 2 ↪ Fin 7) (x : Tuple V 2),
      ((F.filter (fun z => i.trans z = x)).card:ℝ) ≤
        (1+a)*E.card / Fintype.card (Tuple V 2)) (x y : V) :
    (Fintype.card (Tuple V 5):ℝ)⁻¹ * (∑ Z, bit (graphs F Z) (x,y)) ≤
      (1+a)*completionScale E / ((Fintype.card V:ℝ)-1) := by
  have hn' : (6:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have ht := pair_fibre_cap F ((1+a)*E.card) (by positivity) h x y
  refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  rw [two_by_one (by omega)]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (averaged_cap (E := E) hn ha)
    (by linarith only [hn'] : 0 ≤ (Fintype.card V:ℝ)-1))
  simp only [div_eq_mul_inv,mul_inv]
  ring

omit [Fintype V] in
private lemma cap_ge_one (hne : 0 < F.card) {D : ℝ} (hc : SixCap F D) :
    1 ≤ D := by
  obtain ⟨x,hx⟩ := card_pos.mp hne
  have hp : 1 ≤ (F.filter (fun z => pre6.trans z = pre6.trans x)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  exact le_trans (by exact_mod_cast hp) (hc pre6 (pre6.trans x))

theorem regular_family (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hd : RelationData E σ ν) :
    let L := Real.log (Fintype.card V)
    ∃ E₀ ⊆ E, RegularFamily (graphs E₀) (completions E₀) σ ν
      (completionScale E) (L^(-10:ℝ)) (L^(-35:ℝ)) := by
  intro L
  let a := L^(-10:ℝ)
  let ε := L^(-35:ℝ)
  let d := completionScale E
  obtain ⟨F,hsub,hf,hs,hν,hc⟩ := trim_relation hL hd
  obtain ⟨ha,ha',he,he'⟩ := small_powers hL
  change 0 < a at ha
  change a ≤ 1/100 at ha'
  change 0 < ε at he
  change ε ≤ 1/100 at he'
  change (1-ε)*(E.card:ℝ) ≤ F.card at hf
  have hn : 7 ≤ Fintype.card V := by have := Five.n_of_log _ hL; omega
  have hn₆ : 6 ≤ Fintype.card V := by omega
  have hn' : (7:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have h₀ : 0 < F.card := Nat.cast_pos.mp ((mul_pos
    (by linarith only [he'] : 0 < 1-ε) (Nat.cast_pos.mpr hd.1)).trans_le hf)
  have hcap : SixCap F ((1+a)*d) := by
    intro i x
    unfold d completionScale
    rw [← mul_div_assoc]
    exact hc 6 le_rfl i x
  have hu := cap_ge_one h₀ hcap
  have hd' : 0 ≤ d := by unfold d completionScale; positivity
  have hdu := scale_ub hn hd.2.1
  change d ≤ _ at hdu
  have hx (i : Fin 7) (x : V) :=
    point_fibre_cap F ((1+a)*E.card) (hc 1 (by decide)) i x
  refine ⟨F,hsub,?_,?_,hu,scale_cap_ub hn hd.2.1 ha',graphs_loopless F,
    outdegree_le (zero_le_one.trans hu) hcap,indegree_le (zero_le_one.trans hu) hcap,
    column_le (zero_le_one.trans hu) hcap,completion_cap hcap,?_,?_,
    pair_mean hn₆ ha.le (hc 2 (by decide)),?_,mean_edge_lower hn₆ hf,mean_size_lower hf,
    family_change hn₆ he.le hs,family_change hn₆ he.le hν⟩
  · linarith only [hu,mul_le_mul_of_nonneg_right ha' hd']
  · linarith only [hdu,hn']
  · intro x
    rw [graph_rows]
    exact (mul_le_mul_of_nonneg_left (hx 5 x) (by positivity)).trans (averaged_cap hn₆ ha.le)
  · intro x
    rw [graph_columns]
    exact (mul_le_mul_of_nonneg_left (hx 6 x) (by positivity)).trans (averaged_cap hn₆ ha.le)
  · intro x
    rw [completion_points]
    refine le_trans (mul_le_mul_of_nonneg_left (hx 6 x) (by positivity)) ?_
    unfold completionScale
    change _ ≤ (1+a)*_ / _
    exact le_of_eq (by ring)

end Four

end

-- MeetScalar.lean
section

/-! # Numerical estimates for intersection with a random completion set

Use a subset of U of size min(|U|, ⌈t⌉). The rounding changes only an
upper bound, and the shortfall from t stays exactly the same.
-/
namespace Four.Meet
open Finset Law
variable {V : Type*} [Fintype V] [DecidableEq V] {n d t a ε r s : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem truncate (U : Finset V) (ht : 1 ≤ t) :
    ∃ S ⊆ U, (S.card:ℝ) ≤ 2*t ∧
      max (t - S.card) 0 = max (t - U.card) 0 := by
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (min_le_left U.card ⌈t⌉₊)
  refine ⟨S,hs,?_,?_⟩
  · have h : (S.card:ℝ) ≤ ⌈t⌉₊ := Nat.cast_le.mpr (he.trans_le (min_le_right _ _))
    linarith only [h,ht,Nat.ceil_lt_add_one (by linarith only [ht] : 0 ≤ t)]
  · rw [he]
    rcases le_total U.card ⌈t⌉₊ with hu|hu
    · rw [min_eq_left hu]
    · rw [min_eq_right hu,max_eq_right (sub_nonpos.mpr (Nat.le_ceil t)),
        max_eq_right (sub_nonpos.mpr ((Nat.le_ceil t).trans (Nat.cast_le.mpr hu)))]

theorem deviation (σ : Prob V) (X : Equiv.Perm V → ℝ) (μ : ℝ)
    (hr : 1 ≤ r) (h : σ.E (fun g => (X g - μ)^2) ≤ 5*r) :
    σ.E (fun g => |X g - μ|) ≤ 3*Real.sqrt r := by
  have hp : 0 < r := by linarith only [hr]
  have hR := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  have h₁ (g : Equiv.Perm V) :
      (2*Real.sqrt r)*|X g-μ| ≤ (X g-μ)^2 + r := by
    have hu := sq_nonneg (|X g-μ| - Real.sqrt r)
    rw [sub_sq,sq_abs,hsq] at hu
    linarith only [hu]
  have h₂ := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (h₁ g) (σ.nonneg g)
  simp only [mul_add,sum_add_distrib,← sum_mul,σ.total,one_mul] at h₂
  have h₃ := σ.E_mul (2*Real.sqrt r) (fun g => |X g - μ|)
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.sqrt r by positivity)
  unfold Prob.E at h h₃ ⊢
  linarith only [h,h₂,h₃,hsq]

theorem variance_budget (hn : 1 ≤ n) (hd : 0 ≤ d)
    (hr : 1 ≤ t*d/n) (ha : a ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 2*t)
    {c : ℝ} (hc : c ≤ (1+a)*d) :
    s*(n⁻¹*c) + 1/n^2 ≤ 5*(t*d/n) := by
  have hp : 0 < n := by linarith only [hn]
  have hc' : c ≤ 2*d := by linarith only [hc,mul_le_mul_of_nonneg_right ha hd]
  have hb : s*c ≤ 4*(t*d) := by
    linarith only [mul_le_mul_of_nonneg_left hc' hs,mul_le_mul_of_nonneg_right hs' hd]
  have h : 1/n^2 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hn)
  rw [← div_eq_inv_mul,← mul_div_assoc]
  linarith only [div_le_div_of_nonneg_right hb hp.le,h,hr,
    show 4*(t*d)/n = 4*(t*d/n) by ring]

theorem deficit (hn : 0 < n) (hd : 0 ≤ d) (ha : 0 ≤ a) (hs : 0 ≤ s)
    {x y c : ℝ} (hc : c ≤ (1+a)*d) (hxy : x ≤ y) :
    max (t*d/n - y) 0 ≤
      d/n*max (t-s) 0 + s/n*((1+a)*d-c) + |x - s*(n⁻¹*c)| := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (t-s) 0) (div_nonneg hd hn.le)
  have h₂ := mul_le_mul_of_nonneg_left
    (show d-c ≤ (1+a)*d-c by linarith only [mul_nonneg ha hd]) (div_nonneg hs hn.le)
  have h₃ := neg_le_abs (x-s*(n⁻¹*c))
  refine max_le ?_ (add_nonneg (add_nonneg
    (mul_nonneg (div_nonneg hd hn.le) (le_max_right _ _))
    (mul_nonneg (div_nonneg hs hn.le) (sub_nonneg.mpr hc))) (abs_nonneg _))
  have he : t*d/n = d/n*(t-s) + s/n*(d-c) + s*(n⁻¹*c) := by ring
  linarith only [h₁,h₂,h₃,hxy,he]

theorem final_budget (hn : 0 < n) (hd : 0 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (he : ε ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 2*t) (hr : 1 ≤ t*d/n) :
    s/n*((1+a)*d-(1-ε)*d) + 3*Real.sqrt (t*d/n) ≤
      (8*a+3/Real.sqrt (t*d/n))*(t*d/n) := by
  have h : s*((1+a)*d-(1-ε)*d) ≤ 8*a*(t*d) := by
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hd) hs
    have h₂ := mul_le_mul_of_nonneg_right hs' (mul_nonneg ha hd)
    have h₃ := mul_nonneg (mul_nonneg ha hd) (by linarith only [ht] : 0 ≤ t)
    linarith only [h₁,h₂,h₃]
  rw [add_mul (8*a)]
  refine add_le_add ?_ ?_
  · rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hn.le
  · apply le_of_eq
    have hp : 0 < t*d/n := by linarith only [hr]
    have hR := Real.sqrt_pos.mpr hp
    rw [div_mul_eq_mul_div,eq_div_iff hR.ne',mul_assoc,← sq,Real.sq_sqrt hp.le]

end Four.Meet

end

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

-- MeetPoint.lean
section

/-! # A single intersection with a fixed completion set -/
namespace Four.Meet
open Finset Law Five Equiv
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {d t a : ℝ}

omit [Fintype V] in
theorem intersection_sum (S D : Finset V) (g : Perm V) :
    (∑ z ∈ S, bit D (g z)) = (((S.map g.toEmbedding) ∩ D).card:ℝ) := by
  calc
    _ = ∑ y ∈ S.map g.toEmbedding, bit D y := (sum_map S g.toEmbedding (bit D)).symm
    _ = _ := by
      unfold bit
      rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype V] in
theorem sample_le {S U : Finset V} (hs : S ⊆ U) (D : Finset V) (g : Perm V) :
    (∑ z ∈ S, bit D (g z)) ≤ (((U.map g.toEmbedding) ∩ D).card:ℝ) := by
  rw [← intersection_sum]
  refine sum_le_sum_of_subset_of_nonneg hs fun z _ _ => ?_
  unfold bit
  split <;> norm_num

theorem sample_deviation (hn : 100 ≤ Fintype.card V)
    (hσ : Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hd : 0 ≤ d) (ha : a ≤ 1)
    (hr : 1 ≤ t*d/Fintype.card V) (S D : Finset V) (hs' : (S.card:ℝ) ≤ 2*t)
    (hc : (D.card:ℝ) ≤ (1+a)*d) :
    σ.E (fun g => |(∑ z ∈ S, bit D (g z)) -
      (S.card:ℝ)*((Fintype.card V:ℝ)⁻¹*D.card)|) ≤
      3*Real.sqrt (t*d/Fintype.card V) := by
  have hbit (x : V) : 0 ≤ bit D x ∧ bit D x ≤ 1 ∧ bit D x ^ 2 = bit D x := by
    unfold bit
    split <;> norm_num
  have h := (Dist.samples hn hσ S (bit D) (fun v => (hbit v).1)
    (fun v => (hbit v).2.1)).2.2
  simp only [fun v => (hbit v).2.2,Four.bit_sum] at h
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  exact deviation σ _ _ hr (h.trans (variance_budget hn' hd hr ha
    (Nat.cast_nonneg _) hs' hc))

theorem deficit_one (hn : 100 ≤ Fintype.card V)
    (hσ : Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hd : 0 ≤ d) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : 1 ≤ t*d/Fintype.card V) (S U D : Finset V) (hs : S ⊆ U)
    (hs' : (S.card:ℝ) ≤ 2*t) (hc : (D.card:ℝ) ≤ (1+a)*d) :
    let n := (Fintype.card V:ℝ)
    σ.E (fun g => max (t*d/n - (((U.map g.toEmbedding) ∩ D).card:ℝ)) 0) ≤
      d/n*max (t-S.card) 0 + S.card/n*((1+a)*d-D.card) + 3*Real.sqrt (t*d/n) := by
  intro n
  have hp : 0 < n := Nat.cast_pos.mpr (by omega)
  have hu := sample_deviation hn hσ hd ha' hr S D hs' hc
  have hx := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left
      (deficit (t := t) hp hd ha (Nat.cast_nonneg S.card) hc (sample_le hs D g)) (σ.nonneg g)
  rw [show (∑ g, σ.w g * (d / n * max (t - S.card) 0 + S.card / n * ((1+a)*d-D.card) +
      |(∑ z ∈ S, bit D (g z)) - S.card*(n⁻¹*D.card)|)) =
      d / n * max (t - S.card) 0 + S.card / n * ((1+a)*d-D.card) +
      σ.E (fun g => |(∑ z ∈ S, bit D (g z)) - S.card*(n⁻¹*D.card)|) by
    simp only [Prob.E,mul_add,sum_add_distrib,← sum_mul,σ.total,one_mul]] at hx
  exact hx.trans (add_le_add_right hu _)

end Four.Meet

end

-- MeetAverage.lean
section

/-! # Interchanging expectations and averaging the affine bound -/
namespace Four.Meet
open Finset Law
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

theorem mean_exchange (σ : Prob V) (f : I → Equiv.Perm V → ℝ) :
    σ.E (fun g => (Fintype.card I:ℝ)⁻¹ * ∑ i, f i g) =
      (Fintype.card I:ℝ)⁻¹ * ∑ i, σ.E (f i) := by
  rw [Prob.E_mul]
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]

theorem affine_mean (hn : 0 < Fintype.card I) {x b r y m : ℝ}
    (f c : I → ℝ) (hb : 0 ≤ b) (hm : m ≤ (Fintype.card I:ℝ)⁻¹ * ∑ i, c i)
    (hu : ∀ i, f i ≤ x + b * (r - c i) + y) :
    (Fintype.card I:ℝ)⁻¹ * (∑ i, f i) ≤ x + b * (r-m) + y := by
  have hp : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr hn
  have h := sum_le_sum (s := univ) fun i _ => hu i
  refine le_trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)) ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hh : (Fintype.card I:ℝ) * m ≤ ∑ i, c i := (le_inv_mul_iff₀ hp).mp hm
  apply (inv_mul_le_iff₀ hp).mpr
  linarith only [mul_le_mul_of_nonneg_left hh hb]

end Four.Meet

end

-- MeetIntersection.lean
section

/-! # The deficit estimate for an intersection

Taking an average over completion labels only needs a lower bound on
the expected size of a completion set, since all sizes have a common cap.
-/
namespace Four.Meet
open Finset Law LowDegree Five
variable {V : Type*} [Fintype V] [DecidableEq V] {σ ν : Prob V}
    {A : Family V} {D : Tuple V 6 → Finset V} {d t a ε : ℝ}

theorem intersection_aux (hn : 100 ≤ Fintype.card V)
    (hf : RegularFamily A D σ ν d a ε)
    (hσ : Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : ε ≤ a)
    (ht : 1 ≤ t) (hr : 1 ≤ t*d/Fintype.card V) (U : Finset V) :
    let n := (Fintype.card V:ℝ)
    let r := t*d/n
    σ.E (fun h => (Fintype.card (Tuple V 6):ℝ)⁻¹ * ∑ Z,
      max (r - (((U.map h.toEmbedding) ∩ D Z).card:ℝ)) 0) ≤
      d/n * max (t - U.card) 0 + (8*a + 3/Real.sqrt r)*r := by
  intro n r
  let H (Z : Tuple V 6) (h : Equiv.Perm V) :=
    max (r - (((U.map h.toEmbedding) ∩ D Z).card:ℝ)) 0
  obtain ⟨S,hs,hs',hmax⟩ := truncate U ht
  have hp : 0 < n := Nat.cast_pos.mpr (by omega)
  have hd : 0 ≤ d := by linarith only [hf.lower]
  have h₆ : 0 < Fintype.card (Tuple V 6) := Four.tuple_card_pos (by omega)
  have h (Z : Tuple V 6) : σ.E (H Z) ≤
      d/n * max (t - S.card) 0 + S.card/n*((1+a)*d - (D Z).card) + 3*Real.sqrt r :=
    deficit_one hn hσ hd ha ha' hr S U (D Z) hs hs' (hf.size Z)
  rw [mean_exchange σ H]
  refine le_trans (affine_mean h₆ (fun Z => σ.E (H Z)) (fun Z => ((D Z).card:ℝ))
    (div_nonneg (Nat.cast_nonneg _) hp.le) hf.points h) ?_
  rw [add_assoc,hmax]
  exact add_le_add_right (final_budget hp hd ht ha he (Nat.cast_nonneg _) hs' hr) _

/-- Inequality (5) before paying the cost of moving the existing labels. -/
theorem intersection_deficit (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d ((Real.log (Fintype.card V))^(-10:ℝ))
      ((Real.log (Fintype.card V))^(-35:ℝ)))
    (hσ : Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (ht : 1 ≤ t) (hr : 1 ≤ t*d/Fintype.card V) (U : Finset V) :
    let n := (Fintype.card V:ℝ)
    let r := t*d/n
    σ.E (fun h => (Fintype.card (Tuple V 6):ℝ)⁻¹ * ∑ Z,
      max (r - (((U.map h.toEmbedding) ∩ D Z).card:ℝ)) 0) ≤
      d/n * max (t - U.card) 0 + (8*(Real.log n)^(-10:ℝ) + 3/Real.sqrt r)*r := by
  have hn : 100 ≤ Fintype.card V := by have := Five.n_of_log _ hL; omega
  have ha := small_powers hL
  exact intersection_aux hn hf hσ ha.1.le (ha.2.1.trans (by norm_num))
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL]) (by norm_num)) ht hr U

end Four.Meet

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

lemma mean_const (hn : 0 < Fintype.card I) (c : ℝ) : mean (fun _ : I => c) = c := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀
    (Nat.cast_pos.mpr hn : (0:ℝ) < Fintype.card I).ne']

lemma mean_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

lemma mean_sub (f g : I → ℝ) : mean (fun i => f i - g i) = mean f - mean g := by
  simp only [mean,sum_sub_distrib,mul_sub]

lemma mean_add (f g : I → ℝ) : mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean,sum_add_distrib,mul_add]

lemma mean_mul (c : ℝ) (f : I → ℝ) : mean (fun i => c*f i) = c*mean f := by
  rw [mean,mean,← mul_sum,mul_left_comm]

lemma mean_pair (f : I → I → ℝ) : mean (fun i => mean (f i)) =
    ((Fintype.card I:ℝ)⁻¹)^2 * ∑ i, ∑ j, f i j := by
  simp only [mean,← mul_sum,sq,mul_assoc]

lemma all_edges (G : Finset (V × V)) : (∑ x, ∑ z, bit G (z,x)) = (G.card:ℝ) := by
  have h : (∑ z, bit G z) = (G.card:ℝ) := by
    unfold bit
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type_right] at h
  exact h

def overlap (G H : Finset (V × V)) := ∑ x, ∑ z, bit G (z,x)*bit H (z,x)

private lemma one_overlap (hf : RegularFamily A D σ ν d a ε) (G : Finset (V × V)) :
    mean (fun Y => overlap G (A Y)) ≤
      ((1+a)*d / ((Fintype.card V:ℝ)-1))*G.card := by
  let m := (1+a)*d / ((Fintype.card V:ℝ)-1)
  have h (x z : V) : mean (fun Y => bit G (z,x)*bit (A Y) (z,x)) ≤ m*bit G (z,x) := by
    rw [mean_mul,mul_comm m]
    exact mul_le_mul_of_nonneg_left (hf.pair z x) (by unfold bit; split <;> norm_num)
  have ht := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun z _ => h x z
  simp only [← mul_sum,all_edges] at ht
  refine le_trans ?_ ht
  unfold mean overlap
  simp only [← mul_sum]
  rw [sum_comm (f := fun i x => ∑ z, bit G (z,x)*bit (A i) (z,x))]
  exact le_of_eq (congrArg ((Fintype.card (Tuple V 5):ℝ)⁻¹ * ·)
    (sum_congr rfl fun x _ => by rw [sum_comm]; simp only [← mul_sum]))

lemma mean_overlap (hf : RegularFamily A D σ ν d a ε)
    (hn : 100 ≤ Fintype.card V) (hk : 0 < Fintype.card (Tuple V 5)) :
    mean (fun Z => mean (fun Y => overlap (A Z) (A Y))) ≤
      ((1+a)*d / ((Fintype.card V:ℝ)-1))*((Fintype.card V:ℝ)*((1+a)*d)) := by
  let b := (1+a)*d / ((Fintype.card V:ℝ)-1)
  have hn' : (100:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hb : 0 ≤ b := div_nonneg (zero_le_one.trans hf.cap_pos) (by linarith only [hn'])
  refine le_trans (b := mean (fun _ : Tuple V 5 => b*((Fintype.card V:ℝ)*((1+a)*d)))) ?_
    (mean_const hk _).le
  refine mean_mono fun Z => (one_overlap hf _).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [← all_edges]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun x _ => hf.column Z x

theorem mean_estimate (hf : RegularFamily A D σ ν d a ε)
    (hn : 100 ≤ Fintype.card V) (hk : 0 < Fintype.card (Tuple V 5))
    {r M Δ : ℝ} (hr : 0 ≤ r) (f : Tuple V 5 → Tuple V 5 → ℝ)
    (h : ∀ Z Y, f Z Y ≤ M - (r*(((A Z).card:ℝ) + (A Y).card) -
      r*overlap (A Z) (A Y) - Δ)) :
    mean (fun Z => mean (f Z)) ≤ M -
      (r*(2*((1-ε)*((Fintype.card V:ℝ)-5)*d)) -
      r*((1+a)*d / ((Fintype.card V:ℝ)-1)*((Fintype.card V:ℝ)*((1+a)*d))) - Δ) := by
  have he := mean_mono fun Z => mean_mono fun Y => h Z Y
  simp only [mean_sub,mean_mul,mean_add,mean_const hk] at he
  have hc : (1-ε)*((Fintype.card V:ℝ)-5)*d ≤ mean (fun Z => ((A Z).card:ℝ)) := hf.edges
  linarith only [he,mul_le_mul_of_nonneg_left hc hr,
    mul_le_mul_of_nonneg_left (mean_overlap hf hn hk) hr]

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

private lemma total (S : Finset V) (hA : rowBound A D) (g : Perm V) :
    (∑ x, (incoming A (S.map g.toEmbedding) 1 x:ℝ)) ≤ S.card*D := by
  simp_rw [incoming_map]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => D) ?_) (by rw [sum_const,nsmul_eq_mul])
  intro z _
  unfold bit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact hA _

theorem fixed_cap (hA : rowBound A D) (hB : rowBound B D)
    (S : Finset V) (g : Perm V) :
    ((expandSet (S.map g.toEmbedding) A B).card:ℝ) ≤ 2*S.card*D := by
  rw [← bit_card]
  refine (sum_le_sum fun x _ => expand_occupied x _ _ _).trans ?_
  rw [sum_add_distrib]
  linarith only [total S hA g,total S hB g]

theorem monotone (hS : S ⊆ U) (g : Perm V) :
    expandSet (S.map g.toEmbedding) A B ⊆ expandSet (U.map g.toEmbedding) A B := by
  intro x hx
  have h (G : Finset (V × V)) :
      incoming G (S.map g.toEmbedding) 1 x ≤ incoming G (U.map g.toEmbedding) 1 x := by
    unfold incoming
    rw [sum_map,sum_map]
    exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)
  exact (mem_expandSet _ _ _ _).mpr
    (((mem_expandSet _ _ _ _).mp hx).trans_le (Nat.add_le_add (h A) (h B)))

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

theorem fixed_deficit (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (ha : ∀ x, col A x ≤ D) (hb : ∀ x, col B x ≤ D)
    (hA : rowBound A D) (hB : rowBound B D)
    (hS : S ⊆ U) (hd : 0 ≤ d) (hD : d ≤ D)
    (hs : t ≤ max (t - (U.card:ℝ)) 0 + S.card) :
    let n : ℝ := Fintype.card V
    let r := (S.card:ℝ)/n
    σ.E (fun g => max (2*d*t - ((expandSet (U.map g.toEmbedding) A B).card:ℝ)) 0) ≤
      2*d*max (t - (U.card:ℝ)) 0 + 2*S.card*D -
      (r*((A.card:ℝ) + B.card) - r*overlap A B - n*(2*(r*D)^2 + 5*(1/n^2))) := by
  intro n r
  let M := 2*d*max (t - (U.card:ℝ)) 0 + 2*S.card*D
  have hM : 2*d*t ≤ M := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hs hd,
      mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) S.card)]
  have hM' : 2*(S.card:ℝ)*D ≤ M :=
    le_add_of_nonneg_left (mul_nonneg (by positivity) (le_max_right _ _))
  refine le_trans (b := σ.E (fun g => M - ((expandSet (S.map g.toEmbedding) A B).card:ℝ))) ?_ ?_
  · refine Dist.e_mono σ fun g => max_le (sub_le_sub hM ?_)
      (sub_nonneg.mpr ((fixed_cap hA hB S g).trans hM'))
    exact Nat.cast_le.mpr (card_le_card (monotone hS g))
  · rw [E_sub,E_const]
    exact sub_le_sub_left (expected_size hn hσ S ha hb) _

omit [Fintype V] [DecidableEq V] in
theorem truncate (ht : 1 ≤ t) (U : Finset V) :
    ∃ S ⊆ U, (S.card:ℝ) ≤ 2*t ∧ t ≤ max (t-(U.card:ℝ)) 0 + S.card := by
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (min_le_left U.card ⌈t⌉₊)
  have hsmall : (S.card:ℝ) ≤ 2*t :=
    (Nat.cast_le.mpr (hc.le.trans (min_le_right _ _))).trans
      (by linarith only [ht,Nat.ceil_lt_add_one (show 0 ≤ t by linarith only [ht])])
  refine ⟨S,hS,hsmall,?_⟩
  by_cases h : U.card ≤ ⌈t⌉₊
  · rw [hc,min_eq_left h]
    linarith only [le_max_left (t-(U.card:ℝ)) 0]
  · rw [hc,min_eq_right (le_of_not_ge h)]
    exact (Nat.le_ceil t).trans (le_add_of_nonneg_left (le_max_right _ _))

end
end Four.Grow

end

-- GrowNumbers.lean
section

/-! # Error budget for expansion by two graphs -/
namespace Four.Grow
open Real

theorem expansion_error {n t d s a ε : ℝ} (hn : 100 ≤ n) (ht : 1 ≤ t)
    (hd : 16/9 ≤ 2*d) (hs : 0 ≤ s) (hs' : s ≤ 2*t)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ a) :
    let D := (1+a)*d
    let r := s/n
    2*s*D - (r*(2*((1-ε)*(n-5)*d)) - r*(D/(n-1)*(n*D)) -
      n*(2*(r*D)^2 + 5*(1/n^2))) ≤ (8*a + 20*(2*d*t)/n)*(2*d*t) := by
  intro D r
  have hn' : 0 < n := by linarith only [hn]
  have hn₁ : 0 < n-1 := by linarith only [hn]
  have ht' : 0 < t := by linarith only [ht]
  have hd' : 0 < d := by linarith only [hd]
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : D ≤ 2*d := by unfold D; linarith only [mul_le_mul_of_nonneg_right ha' hd'.le]
  have htd : 8/9 ≤ t*d := by linarith only [hd,mul_le_mul_of_nonneg_right ht hd'.le]
  have hsD : s*D ≤ 4*t*d := by
    linarith only [mul_le_mul hs' hD' hD (by positivity)]
  have h₁ : 2*s*D - r*(2*((1-ε)*(n-5)*d)) ≤ 8*a*t*d + 23*(t*d)^2/n := by
    have hmain : s*(a+ε) ≤ 4*t*a := by
      linarith only [mul_le_mul hs' (show a+ε ≤ 2*a by linarith only [he'])
        (by positivity) (by positivity)]
    have hsmall : 10*s*d ≤ 23*(t*d)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hs' hd'.le,
        mul_le_mul_of_nonneg_right htd (show 0 ≤ t*d by positivity),htd]
    unfold D r
    apply (mul_le_mul_iff_right₀ hn').mp
    field_simp
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith only [mul_le_mul_of_nonneg_right hmain (show 0 ≤ n*d by positivity),
      hsmall,show 0 ≤ s*ε*d by positivity]
  have h₂ : r*(D/(n-1)*(n*D)) ≤ 16*(t*d)^2/n := by
    have h : s*D*D ≤ 8*(t*d)^2 := by
      linarith only [mul_le_mul hsD hD' hD (by positivity),
        mul_le_mul_of_nonneg_right ht (show 0 ≤ t*d^2 by positivity)]
    unfold r
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h hn'.le,
      mul_le_mul_of_nonneg_right (show 2 ≤ n by linarith only [hn]) (sq_nonneg (t*d))]
  have h₃ : n*(2*(r*D)^2 + 5*(1/n^2)) ≤ 40*(t*d)^2/n := by
    have h : 5 ≤ 8*(t*d)^2 := by nlinarith only [htd]
    unfold r
    field_simp
    linarith only [pow_le_pow_left₀ (by positivity) hsD 2,h]
  have h₄ : 0 ≤ (t*d)^2/n := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ a*t*d by positivity]

theorem parameters {L : ℝ} (hL : 100000000 ≤ L) :
    0 ≤ L^(-10:ℝ) ∧ L^(-10:ℝ) ≤ 1 ∧ 0 ≤ L^(-35:ℝ) ∧ L^(-35:ℝ) ≤ L^(-10:ℝ) := by
  have h : 1 ≤ L := by linarith only [hL]
  have h' : 0 < L := zero_lt_one.trans_le h
  exact ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num),
    by positivity,Real.rpow_le_rpow_of_exponent_le h (by norm_num)⟩

end Four.Grow

end

-- GrowDeficit.lean
section

/-! # Expected deficit of a two-graph expansion

Truncate the starting set, take a nearly uniform image, then use the
linear bound on each pair of graphs before averaging their labels. -/
namespace Four.Grow
open Finset Law Law.Prob LowDegree Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Family V} {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d t : ℝ}

private lemma exchange {I : Type*} [Fintype I] (p : Prob V) (F : I → I → Perm V → ℝ) :
    p.E (fun g => ((Fintype.card I:ℝ)⁻¹)^2 * ∑ i, ∑ j, F i j g) =
      mean (fun i => mean (fun j => p.E (F i j))) := by
  rw [mean_pair (fun i j => p.E (F i j)),E_mul,
    Dist.e_sum p univ (fun i g => ∑ j, F i j g)]
  exact congrArg (((Fintype.card I:ℝ)⁻¹)^2 * ·)
    (sum_congr rfl fun i _ => Dist.e_sum p _ (F i))

theorem expansion_deficit (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (Real.log (Fintype.card V)^(-10:ℝ))
      (Real.log (Fintype.card V)^(-35:ℝ)))
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ))) (ht : 1 ≤ t) (U : Finset V) :
    σ.E (fun g => ((Fintype.card (Tuple V 5):ℝ)⁻¹)^2 * ∑ Z, ∑ Y,
      max (2*d*t - ((expandSet (U.map g.toEmbedding) (A Z) (A Y)).card:ℝ)) 0) ≤
      2*d*max (t-U.card) 0 +
        (8*Real.log (Fintype.card V)^(-10:ℝ) + 20*(2*d*t)/(Fintype.card V:ℝ))*(2*d*t) := by
  let n : ℝ := Fintype.card V
  let a := Real.log n ^ (-10:ℝ)
  let b := (1+a)*d
  obtain ⟨ha,ha',he,he'⟩ := parameters hL
  have hn : 100 ≤ Fintype.card V := le_trans (by decide) (n_of_log _ hL)
  have hn' : 100 ≤ n := by unfold n; exact_mod_cast hn
  have hk : 0 < Fintype.card (Tuple V 5) := by
    rw [WordBall.label_card,Nat.descFactorial_pos]
    omega
  have hd : 0 ≤ d := by linarith only [hf.lower]
  have hb : d ≤ b := by
    change d ≤ (1+Real.log (Fintype.card V)^(-10:ℝ))*d
    linarith only [mul_nonneg ha hd]
  obtain ⟨S,hS,hs,htS⟩ := truncate ht U
  let r := (S.card:ℝ)/n
  let f := fun (Z Y : Tuple V 5) (g : Perm V) =>
    max (2*d*t - ((expandSet (U.map g.toEmbedding) (A Z) (A Y)).card:ℝ)) 0
  let M := 2*d*max (t-U.card) 0 + 2*S.card*b
  let Δ := n*(2*(r*b)^2 + 5*(1/n^2))
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (by linarith only [hn'])
  have hw : ∀ Z Y, σ.E (f Z Y) ≤ M - (r*(((A Z).card:ℝ) + (A Y).card) -
      r*overlap (A Z) (A Y) - Δ) :=
    fun Z Y => fixed_deficit hn hσ (hf.column Z) (hf.column Y) (hf.row Z) (hf.row Y)
      hS hd hb htS
  rw [exchange σ f]
  refine (mean_estimate hf hn hk hr (fun Z Y => σ.E (f Z Y)) hw).trans ?_
  unfold M
  rw [add_sub_assoc]
  exact add_le_add le_rfl (expansion_error hn' ht hf.lower
    (Nat.cast_nonneg S.card) hs ha ha' he he')

end
end Four.Grow

end

-- LemmaFour.lean
section

/-! # Lemma 4. Separating points by means of a relation on seven points -/
namespace Four
open Law LowDegree Five
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {E : Finset (Tuple V 7)} {σ ν : Prob V}

/-- Explicit lower bound on the largest atom of the separated law. -/
theorem lemma_four (hL : 100000000 ≤ Real.log (Fintype.card V))
    (h : RelationData E σ ν) :
    ∃ g, (Fintype.card V:ℝ)^(-((10^98:ℕ):ℝ)*Real.log (Fintype.card V)) ≤ ν.w g := by
  obtain ⟨F,_,hf⟩ := regular_family hL h
  have hσ : Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)) := h.2.2.1
  obtain ⟨S,t,ht⟩ := make_target hL hf
    (fun _ hr U => Grow.expansion_deficit hL hf hσ hr U)
    (fun _ hr hs U => Meet.intersection_deficit hL hf hσ hr hs U)
  exact seven_point_of_set hL h hf ht

theorem seven_point_bound : SevenPointBound.{u} ⌈Real.exp 100000000⌉₊ (10^98) := by
  intro X _ _ hn E σ ν h
  have he := Nat.ceil_le.mp hn
  have hp := (Real.exp_pos _).trans_le he
  exact lemma_four ((Real.le_log_iff_exp_le hp).mpr he) h

end Four

end

-- ProofOfFive.lean
section

/-! # One more point and the growth of word balls

All constants in Proposition 5 are fixed here. Proposition 16 now has
only its stated group action and word-ball size hypotheses.
-/
namespace WordBall
open Sixteen Four LowDegree Finset
universe u

theorem one_more_point :
    OneMorePoint.{u} (max (2*⌈Real.exp 100000000⌉₊) ⌈Real.exp 100000000⌉₊) (10^98+1) :=
  one_more_of_four seven_point_bound

set_option exponentiation.threshold 512 in
theorem proposition_five {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k : ℕ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : 2*⌈Real.exp 100000000⌉₊ ≤ Fintype.card V)
    (hk : 6 ≤ k) (hu : (k:ℝ) ≤ Real.log (Fintype.card V)^3)
    (hm : Mix S W k)
    (hsize : (Fintype.card V:ℝ)^((k:ℝ)+((10^98+1:ℕ):ℝ)*Real.log (Fintype.card V)) ≤
      (ball S W).card) :
    (∃ a ∈ ball S (4*W), a ≠ 1 ∧ 100*a.support.card ≤ 51*Fintype.card V) ∨
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1) := by
  exact proposition_five_of_four seven_point_bound hs (max_le hn (by omega)) hk hu hm hsize

theorem proposition_sixteen :
    ∃ H A : ℝ, 0 < H ∧ 0 < A ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
        (R : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ R →
        H*Real.log (Fintype.card V) ≤ exponent S R →
        ∀ g ∈ alternatingGroup V,
          g ∈ ball S ⌊(R:ℝ)*Real.exp
            (A*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)))⌋₊ := by
  exact proposition_sixteen_of_four seven_point_bound

end WordBall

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

lemma degree_double (hm : ∀ x ∉ F, ∀ y ∉ F,
      ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hu : 0 < U.card) (hU : ∀ x ∈ U, x ∉ F)
    (hs : 2 * U.card * V.card ≤ Fintype.card X - F.card)
    (hh : ∀ g ∈ ball A ((k+1)*W), (∀ z ∈ F, g z = z) → ∃ x ∈ U, g x ∈ V)
    (hi : ∃ x ∉ F, 2^k ≤ degree U (configs A U F (k*W)) x) :
    ∃ y ∉ F, 2^(k+1) ≤ degree U (configs A U F ((k+1)*W)) y := by
  obtain ⟨x,hx,hhx⟩ := hi
  let M := configs A U F ((k+1)*W)
  have hd (z : X) (hz : z ∈ Fᶜ) : 2^k ≤ degree U M z := by
    obtain ⟨g,hg,hf,hxz⟩ := hm x hx z (mem_compl.mp hz)
    unfold M
    rw [show (k+1)*W = W + k*W by ring]
    exact hhx.trans (degree_step U _ hg hf hxz)
  have h₁ := degree_lower U M Fᶜ hd
  rw [card_compl] at h₁
  have hv : (V \ F).Nonempty := by
    obtain ⟨a,ha,hv⟩ := hh 1 (one_mem _ _) (fun _ _ => rfl)
    exact ⟨a,mem_sdiff.mpr ⟨hv,hU a ha⟩⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image _ (degree U M) hv
  have h₂ := degree_upper U M _ (config_hits hU hh) hmax
  refine ⟨y,(mem_sdiff.mp hy).2,?_⟩
  change 2^(k+1) ≤ degree U M y
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hu (card_pos.mpr hv))
  calc
    _ = (2*U.card*(V \ F).card)*2^k := by rw [pow_succ]; ring
    _ ≤ (Fintype.card X - F.card)*2^k := by
      refine Nat.mul_le_mul_right _ (le_trans ?_ hs)
      exact Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
    _ ≤ U.card * M.card := h₁
    _ ≤ U.card * ((V \ F).card * degree U M y) := Nat.mul_le_mul_left _ h₂
    _ = _ := (Nat.mul_assoc _ _ _).symm

theorem displacement_of_power (hm : ∀ x ∉ F, ∀ y ∉ F,
      ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hu : 0 < U.card) (hU : ∀ x ∈ U, x ∉ F)
    (hs : 2 * U.card * V.card ≤ Fintype.card X - F.card)
    (hk : (Fintype.card X)^U.card < 2^k) :
    ∃ g ∈ ball A (k*W), (∀ z ∈ F, g z = z) ∧ ∀ x ∈ U, g x ∉ V := by
  by_contra! hf
  have hd (i : ℕ) (hi : i ≤ k) :
      ∃ x ∉ F, 2^i ≤ degree U (configs A U F (i*W)) x := by
    induction i with
    | zero =>
      rw [pow_zero,zero_mul]
      exact degree_start A hu hU
    | succ i ih =>
      refine degree_double hm hu hU hs ?_ (ih (by omega))
      exact fun g hg => hf g (ball_mono (Nat.mul_le_mul_right _ hi) hg)
  obtain ⟨x,_,hx⟩ := hd k le_rfl
  apply hk.not_ge
  refine hx.trans (le_trans (card_le_univ _) ?_)
  rw [Fintype.card_fun,Fintype.card_coe]

end Seventeen

end

-- DisplaceRadius.lean
section

/-! # Logarithmic radius for displacing a set -/
namespace Seventeen
open Real

noncomputable def steps (u n : ℕ) := 1 + ⌈(u:ℝ)*log n/log 2⌉₊

theorem steps_power (u n : ℕ) (hn : 2 ≤ n) : n^u < 2^(steps u n) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h : (u:ℝ)*log n/log 2 < (steps u n:ℝ) := by
    unfold steps
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.le_ceil ((u:ℝ)*log n/log 2)]
  have hh := (div_lt_iff₀ h₂).mp h
  by_contra! he
  have hj := log_le_log (by positivity : (0:ℝ) < 2^steps u n)
    (by exact_mod_cast he : (2:ℝ)^steps u n ≤ (n:ℝ)^u)
  rw [log_pow,log_pow] at hj
  exact hh.not_ge hj

theorem steps_three {n u : ℕ} (hL : 1 ≤ log n) (hu : u ≤ 3) :
    (steps u n:ℝ) ≤ 8*log n := by
  have hhalf : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    norm_num at h
    linarith only [h]
  have hl : 0 ≤ log n := zero_le_one.trans hL
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hu' : (u:ℝ) ≤ 3 := by exact_mod_cast hu
  have h : (u:ℝ)*log n/log 2 ≤ 6*log n := (div_le_iff₀ h₂).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu' hl,mul_le_mul_of_nonneg_left hhalf hl])
  unfold steps
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hL,h,Nat.ceil_lt_add_one (by positivity : 0 ≤ (u:ℝ)*log n/log 2)]

end Seventeen

end

-- DisplaceLemma.lean
section

/-! # Lemma 18 and its use inside a pointwise stabilizer -/

namespace WordBall
open Seventeen Finset Equiv
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U F V : Finset X} {W : ℕ}

/-- The stronger version with prescribed fixed points, without restricting
permutations to a new ambient type. -/
theorem displace_fixing (hn : 2 ≤ Fintype.card X)
    (hm : ∀ x ∉ F, ∀ y ∉ F, ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hu : 1 ≤ U.card) (hU : ∀ x ∈ U, x ∉ F)
    (hs : 2 * U.card * V.card ≤ Fintype.card X - F.card) :
    ∃ g ∈ ball A (steps U.card (Fintype.card X)*W),
      (∀ z ∈ F, g z = z) ∧ ∀ x ∈ U, g x ∉ V :=
  displacement_of_power hm hu hU hs (steps_power _ _ hn)

/-- Lemma 18. Words have length *at most* the stated radius, so one may
drop the assumption that the identity lies in A. -/
theorem lemma_eighteen (hn : 2 ≤ Fintype.card X)
    (ht : ∀ x y : X, ∃ a ∈ A, a x = y)
    (hu : 1 ≤ U.card) (hs : 2 * U.card * V.card ≤ Fintype.card X) :
    ∃ g ∈ ball A (1 + ⌈(U.card:ℝ) * Real.log (Fintype.card X) / Real.log 2⌉₊),
      Disjoint (U.map g.toEmbedding) V := by
  have hm : ∀ x ∉ (∅ : Finset X), ∀ y ∉ (∅ : Finset X),
      ∃ g ∈ ball A 1, (∀ z ∈ (∅ : Finset X), g z = z) ∧ g x = y := by
    intro x _ y _
    obtain ⟨g,hg,h⟩ := ht x y
    exact ⟨g,mem_ball.mpr ⟨[g],by simp [hg]⟩,by simp,h⟩
  obtain ⟨g,hg,_,ha⟩ := displace_fixing hn hm hu (by simp) (V := V) (by simpa using hs)
  rw [mul_one] at hg
  refine ⟨g,hg,disjoint_left.mpr ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact ha y hy

/-- In Proposition 17 at most three additional points must be moved
off the exceptional cycles. -/
theorem displace_three (hn : 2 ≤ Fintype.card X) (hL : 1 ≤ Real.log (Fintype.card X))
    (hm : ∀ x ∉ F, ∀ y ∉ F, ∃ g ∈ ball A W, (∀ z ∈ F, g z = z) ∧ g x = y)
    (hu : U.card ≤ 3) (hU : ∀ x ∈ U, x ∉ F)
    (hs : 6 * V.card ≤ Fintype.card X - F.card) :
    ∃ g ∈ ball A (⌊8*Real.log (Fintype.card X)⌋₊*W),
      (∀ z ∈ F, g z = z) ∧ ∀ x ∈ U, g x ∉ V := by
  by_cases h : U.Nonempty
  · have hs' : 2*U.card*V.card ≤ Fintype.card X - F.card :=
      (Nat.mul_le_mul_right V.card (by omega : 2*U.card ≤ 6)).trans hs
    obtain ⟨g,hg,hfix,ha⟩ := displace_fixing hn hm (card_pos.mpr h) hU hs'
    exact ⟨g,ball_mono (Nat.mul_le_mul_right W (Nat.le_floor (steps_three hL hu))) hg,hfix,ha⟩
  · exact ⟨1,one_mem _ _,fun _ _ => rfl,by simp [not_nonempty_iff_eq_empty.mp h]⟩

end WordBall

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

theorem Routes.position (h : Routes A k W) (hk : 3 ≤ k)
    (hL : 1 ≤ Real.log (Fintype.card X))
    (hs : 6*V.card + k ≤ Fintype.card X) (hu : k ≤ U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hf : F.card = k) (hx : x ∉ F) (hy : y ∉ F) (hxy : x ≠ y) :
    ∃ g ∈ ball A (positionLength (Fintype.card X) W), g x = x₀ ∧ g y = y₀ ∧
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
    displace_three (by omega) hL (h.pin hk' hH) hb hB
      (V := V) (by omega)
  have he (z : X) (hz : z ∈ P) : (b*a) z = p z :=
    (hfix (a z) (mem_map.mpr ⟨z,hz,rfl⟩)).trans (hh z hz)
  have hg : b*a ∈ ball A (positionLength (Fintype.card X) W) := by
    rw [positionLength,Nat.add_mul,one_mul,Nat.add_comm]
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
theorem Routes.succ_of_move (h : Routes A k W) (ha : ∀ g ∈ A, g⁻¹ ∈ A) (hk : 3 ≤ k)
    (hL : 1 ≤ Real.log (Fintype.card X))
    (hs : 6*V.card + k ≤ Fintype.card X) (hu : k ≤ U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hmove : ∀ T : Finset X, T.card = k → Disjoint T V → (T \ U).card ≤ 3 →
      ∃ b ∈ ball A R, b x₀ = y₀ ∧ ∀ z ∈ T, b z = z) :
    Routes A (k+1) (W + (2*positionLength (Fintype.card X) W + R)) := by
  apply h.succ
  intro F hf x hx y hy hxy
  obtain ⟨g,hg,hx',hy',hv,hc⟩ := h.position hk hL hs hu hd hx₀ hy₀ hne hf hx hy hxy
  obtain ⟨b,hb,hb',hfix⟩ := hmove (F.map g.toEmbedding) (by rwa [card_map]) hv hc
  refine ⟨g⁻¹*b*g,?_,?_,?_⟩
  · rw [show 2*positionLength (Fintype.card X) W + R =
      positionLength (Fintype.card X) W + R + positionLength (Fintype.card X) W by omega]
    exact mul_mem (mul_mem (inv_mem ha hg) hb) hg
  · intro z hz
    change g.symm (b (g z)) = z
    rw [hfix (g z) (mem_map.mpr ⟨z,hz,rfl⟩),g.symm_apply_apply]
  · change g.symm (b (g x)) = y
    rw [hx',hb',← hy',g.symm_apply_apply]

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

private lemma initial (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hk : k ≤ 3) (hr : 1 ≤ R) :
    Routes A k (R * (Fintype.card X)^5) := by
  intro x y
  obtain ⟨g,hg,he⟩ := nine_reach ha hn h9 (by omega : k ≤ 9) x y
  refine ⟨g,ball_mono ?_ hg,he⟩
  have hc := Fintype.card_le_of_injective (fun u : Tuple X k => (u : Fin k → X))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun,Fintype.card_fin] at hc
  exact hc.trans ((pow_le_pow_right₀ (by omega : 1 ≤ Fintype.card X) (by omega : k ≤ 5)).trans
    (le_mul_of_one_le_left (Nat.zero_le _) hr))

private lemma recurrence {n b : ℕ} :
    b * factor n ^ k + (2*positionLength n (b*factor n^k) + b) ≤
      b * factor n ^ (k+1) := by
  have h : b ≤ b * factor n^k :=
    le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by unfold factor; omega))
  rw [pow_succ]
  calc
    _ ≤ b * factor n ^ k + (2*positionLength n (b*factor n^k) + b*factor n^k) := by omega
    _ = _ := by unfold factor positionLength; ring

theorem iterate_moves (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hr : 1 ≤ R)
    (hL : 1 ≤ log (Fintype.card X))
    (hs : 6*V.card + K ≤ Fintype.card X) (hu : K ≤ U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hmove : ∀ T : Finset X, T.card < K → Disjoint T V → (T \ U).card ≤ 3 →
      ∃ b ∈ ball A (R*(Fintype.card X)^5), b x₀ = y₀ ∧ ∀ z ∈ T, b z = z) :
    Routes A K (R*(Fintype.card X)^5 * factor (Fintype.card X)^K) := by
  have init (j : ℕ) (hj : j ≤ 3) :
      Routes A j (R*(Fintype.card X)^5 * factor (Fintype.card X)^j) :=
    (initial ha h9 hn hj hr).mono
      (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by unfold factor; omega)))
  have aux (j : ℕ) (hj : j ≤ K) :
      Routes A j (R*(Fintype.card X)^5 * factor (Fintype.card X)^j) := by
    induction j with
    | zero => exact init 0 (by omega)
    | succ j ih =>
      by_cases h : j < 3
      · exact init _ (by omega)
      · have hnext := (ih (by omega)).succ_of_move ha (by omega) hL (by omega)
          (show j ≤ U.card by omega) hd hx₀ hy₀ hne (R := R*(Fintype.card X)^5)
          (fun T hT => hmove T (by omega))
        exact hnext.mono recurrence
  exact aux K le_rfl

end Seventeen

end
