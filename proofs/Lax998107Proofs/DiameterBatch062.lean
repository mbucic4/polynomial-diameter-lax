import Lax998107Proofs.DiameterBatch059
import Lax998107Proofs.DiameterBatch040
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch046
import Lax998107Proofs.DiameterBatch050

namespace Lax998107Proofs

-- HexObserveRawBad.lean
section

/-! # Rows containing an invalid pair

A bad row of the graph is zero. Centering introduces only its row
mean, and if the first point occurs in the prefix even that mean
vanishes.
-/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

omit [Fintype V] in
lemma forbidden {F : Finset (Tuple V (r+3+2))} {Y : Fin r → V} {x z : V}
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) (p : Test V) :
    array F Y x p z = 0 := by
  have hh : packed Y p x z ∉ lists F := fun he => h (packed_valid he).2
  exact if_neg hh

lemma invalid_row {Y : Fin r → V} {x : V} (hx : x ∈ Set.range Y) (p : Test V) (z : V) :
    raw E a Y x p z = 0 := by
  have h (z : V) : array (edges E a) Y x p z = 0 :=
    forbidden (fun hh => hh.2.1 hx) p
  simp only [raw,center,mean,h,sum_const_zero,mul_zero,sub_zero]

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

lemma invalid_cost (Y : Fin r → V) (x z : V)
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) :
    (∑ p, (raw E a Y x p z)^2) ≤ (Fintype.card V:ℝ)^3*(2*density E) := by
  have h₁ (p : Test V) : raw E a Y x p z ^ 2 ≤ 2*density E := by
    let m := mean (array (edges E a) Y x p)
    have h₀ : 0 ≤ m := mul_nonneg (inv_nonneg.mpr D.npos.le) (row_positive _ _ _ _)
    have hm : m ≤ 1 := (D.mean_le Y p x).trans (by norm_num)
    have hu : m ≤ 2*density E := by
      unfold m mean
      rw [inv_mul_le_iff₀ D.npos]
      exact ((D.row_le Y p x).trans D.cap_le).trans_eq (by ring)
    unfold raw center
    rw [forbidden h p,zero_sub,neg_sq]
    rw [sq]
    exact (mul_le_of_le_one_right h₀ hm).trans hu
  exact (sum_le_sum (s := univ) fun p _ => h₁ p).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul,
      show Fintype.card (Test V) = (Fintype.card V)^3 by simp [Test],Nat.cast_pow])

lemma bad_row (Y : Fin r → V) (x : V) :
    (∑ z, if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z)^2) ≤
      a*Fintype.card V*((Fintype.card V:ℝ)^3*(2*density E)) := by
  let B := insert x (univ.image Y)
  let c := (Fintype.card V:ℝ)^3*(2*density E)
  have hc : 0 ≤ c := by have := D.density_pos; unfold c; positivity
  have hb : (B.card:ℝ) ≤ a*Fintype.card V := by
    have h : (univ.image Y).card ≤ r := card_image_le.trans (by simp)
    have h' := card_insert_le x (univ.image Y)
    have h₀ : B.card ≤ r+3+1 := by unfold B; omega
    refine (Nat.cast_le.mpr h₀).trans (le_trans ?_ D.square)
    exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ r+3+1)) (by decide)
  have h (z : V) : (if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z)^2) ≤ if z ∈ B then c else 0 := by
    by_cases hz : z ∈ B
    · rw [if_pos hz]
      split
      · exact hc
      rename_i he
      exact D.invalid_cost Y x z he
    rw [if_neg hz]
    by_cases hx : x ∈ Set.range Y
    · simp [hx,invalid_row hx]
    have hgood : x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
      refine ⟨fun e => hz (mem_insert.mpr (Or.inl e.symm)),hx,?_⟩
      rintro ⟨i,rfl⟩
      exact hz (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    rw [if_pos hgood]
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb hc

theorem bad :
    (∑ X : Tuple V r, prefixWeight X * ∑ x, ∑ z,
      if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0
      else ∑ p, (raw E a X x p z)^2) ≤ (Fintype.card V:ℝ)^5*density E/10^60 := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun x _ => D.bad_row X x)
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul,prefix_total D.fits,one_mul,sum_const,nsmul_eq_mul,card_univ]
  have h := mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le
  linarith only [h,mul_le_mul_of_nonneg_right D.small h]

end RawInput
end
end Hexagon.Observe

end

-- HexVarianceMean.lean
section

/-! # Numerical estimate after averaging over all prefixes -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section

lemma total {I : Type} [Fintype I] (w E D C M B : I → ℝ)
    {n θ : ℝ} (hn : 0 < n) (ht : 0 ≤ θ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, E i ≤ 200*D i + 100/n*C i + M i/10^55 + 4*B i)
    (hd : ∑ i, w i * D i ≤ 1600*(n^5*θ/10^60))
    (hc : ∑ i, w i * C i ≤ n^6*θ/10^60)
    (hm : ∑ i, w i * M i ≤ 2*n^5*θ)
    (hb : ∑ i, w i * B i ≤ n^5*θ/10^60) :
    ∑ i, w i * E i ≤ n^5*θ/10^27 := by
  have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have he (a : ℝ) (F : I → ℝ) :
      (∑ i, w i * (a*F i)) = a*∑ i, w i * F i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at hh
  rw [he 200 D,he (100/n) C,he 4 B] at hh
  have hy := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 100/n)
  rw [show 100/n*(n^6*θ/10^60) = 100*(n^5*θ/10^60) by field_simp] at hy
  linarith only [hh,hd,hy,hm,hb,mul_nonneg (pow_nonneg hn.le 5) ht]

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
  {E : Finset (Tuple V (r+3+2))} {δ : ℝ} {σ ξ ν : Law.Prob V}

lemma room (D : RawInput E δ σ ξ ν) : (r:ℝ)+3 ≤ Fintype.card V/10^60 := by
  have he := D.square
  push_cast at he
  linarith only [he,mul_le_mul_of_nonneg_right D.small D.npos.le,
    sq_nonneg (r:ℝ),Nat.cast_nonneg (α:=ℝ) r,D.npos]

end
end Hexagon.Variance


end

-- HexObserveEstimates.lean
section

/-! # The graph estimates reduce the matrix input to one approximation -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {δ a b : ℝ} {σ ξ ν : Prob V}

theorem RawInput.of_approximation (D : RawInput E δ σ ξ ν)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V:ℝ)^5*density E/10^27) :
    MatrixInput ν (density E) a b (raw E δ)
      (fun Y => center (Factor.candidate (raw E δ Y) a b))
      (fun X => Factor.root (raw E δ X)) := by
  have hd := D.density_pos
  obtain ⟨hl,hu⟩ := coefficient_bound (raw E δ) (fun X => Factor.root (raw E δ X))
    D.degree D.fits hd.le (fun X => Factor.root_rep _) D.mass_lower D.mass_upper he
  refine Factor.matrix_input _ hd.le (entries E δ) D.squares
    (fun Y => sum_center (array (edges E δ) Y)) ?_ hl hu he
  refine (D.moved ν (Or.inr (Or.inr rfl))).trans ?_
  linarith only [mul_nonneg (pow_nonneg D.npos.le 5) hd.le]

end
end Hexagon.Observe

end

-- HexVarianceComplete.lean
section

/-! # Approximation by the identity and reversal on ordered pairs

We take the positive square root on the entire space of ordered pairs.
Only the loss on invalid input pairs needs to be paid. No deletion of
eigenvectors, choice of irreducible summands or exceptional prefixes
enters the construction.
-/
namespace Hexagon.Variance
open Finset LowDegree Observe Law Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
  {E : Finset (Tuple V (r+3+2))} {δ : ℝ} {σ ξ ν : Prob V}

theorem approximation (D : RawInput E δ σ ξ ν) (hs : Expands σ (r+3+1)) :
    ∃ a b : ℝ, (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V:ℝ)^5*density E/10^27 := by
  let G := raw E δ
  let H := fun X : Tuple V r => Factor.root (G X)
  have hi := symm_invariant H
  obtain ⟨a,b,hd⟩ := hi.diagonals
  refine ⟨a,b,total prefixWeight (fun X : Tuple V r => defect (H X) a b)
    (fun X => dist (H X) (symm H X)) (fun X => lines (G X))
    (fun X => kernelMass (G X)) (fun X => bad X (G X))
    D.npos D.density_pos.le (fun _ => by unfold prefixWeight; positivity) ?_ ?_
    D.columns D.mass_upper D.bad⟩
  · intro X
    exact per_prefix hi hd X D.degree (room D) (Factor.root_rep _)
      (sum_center (array (edges E δ) X))
  · exact (variance D.room hs G).trans
      (mul_le_mul_of_nonneg_left (D.moved σ (Or.inl rfl)) (by norm_num))

end
end Hexagon.Variance


end
