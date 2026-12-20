import Lax998107Proofs.DiameterBatch036
import Lax998107Proofs.DiameterBatch035
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch037

namespace Lax998107Proofs

-- HexObserveCenter.lean
section

/-! # Reducing the sampling error to Frobenius errors -/
namespace Hexagon.Observe
open Finset Equiv Four.Dist Law LowDegree
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ : ℝ} {ν : Prob V}

omit [DecidableEq V] in
lemma frob_pull (G H : Kernel V) (g : Perm V) : frob (pull G g) (pull H g) = frob G H := by
  let e : Test V ≃ Test V := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  refine Fintype.sum_equiv e _ _ fun _ => ?_
  refine Fintype.sum_equiv g _ _ fun _ => ?_
  exact Fintype.sum_equiv g _ _ fun _ => rfl

omit [DecidableEq V] in
lemma frob_triangle (G H K : Kernel V) : frob G K ≤ 2*frob G H + 2*frob H K := by
  unfold frob
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (G x b z + K x b z - 2*H x b z)]

omit [DecidableEq V] in
lemma center_discrepancy (G H K : Kernel V) (g : Perm V) (hk : Centered K) :
    discrepancy (center G) K g ≤
      ((Fintype.card V:ℝ)^3)⁻¹ * (2*frob G (pull H g) + 2*frob H K) := by
  unfold discrepancy
  simp_rw [uniform_cube]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h (b : Test V) (x : V) : ∑ z, K (g x) (g ∘ b) (g z) = 0 :=
    (Equiv.sum_comp g (K (g x) (g ∘ b))).trans (hk _ _)
  refine (sum_le_sum fun b _ => sum_le_sum fun x _ =>
    center_contraction G x b _ (h b x)).trans ?_
  exact (frob_triangle G (pull H g) (pull K g)).trans_eq (by rw [frob_pull])


variable {r : ℕ} {a b : ℝ} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

theorem MatrixInput.mean_discrepancy (D : MatrixInput ν θ a b G K H)
    (hn : 0 < Fintype.card V) (hθ : 0 ≤ θ) :
    (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => discrepancy (center (G X)) (K (g ∘ X)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25 := by
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  let d (g : Perm V) (X : Tuple V r) := frob (G X) (pull (G (g ∘ X)) g)
  let e (Y : Fin r → V) := frob (G Y) (K Y)
  have hx (g : Perm V) : (∑ X : Tuple V r, prefixWeight X * e (g ∘ X)) =
      ∑ X : Tuple V r, prefixWeight X * e X :=
    Fintype.sum_equiv (onTuple r g) _ _ (fun _ => rfl)
  have h (g : Perm V) :
      (∑ X : Tuple V r, prefixWeight X * discrepancy (center (G X)) (K (g ∘ X)) g) ≤
      (n^3)⁻¹ * (2*(∑ X, prefixWeight X * d g X) +
        2*(∑ X : Tuple V r, prefixWeight X * e X)) := by
    rw [← hx g]
    refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => mul_le_mul_of_nonneg_left
      (center_discrepancy (G X) (G (g ∘ X)) (K (g ∘ X)) g (D.centered _))
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans_eq ?_
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    unfold d e n
    ring
  rw [← avg_weights ν prefixWeight (fun (X : Tuple V r) g =>
    discrepancy (center (G X)) (K (g ∘ X)) g)]
  refine (e_mono ν h).trans ?_
  rw [ν.E_mul,avg_add,ν.E_mul,ν.E_const,avg_weights ν prefixWeight (fun X g => d g X)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left D.moved (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left D.clip (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ (n^3)⁻¹)).trans ?_
  change (n^3)⁻¹ * (2*(n^5*θ/10^27)+2*(n^5*θ/10^27)) ≤ n^2*θ/10^25
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (pow_nonneg hn'.le 5) hθ]

end
end Hexagon.Observe

end

-- HexObserveCoefficients.lean
section

/-! # The coefficients of the two-term approximation

Comparison of Hilbert–Schmidt norms supplies both bounds on the
coefficients. No positivity of the coefficients is needed.
-/
namespace Hexagon.Observe
open Finset Equiv LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {a b θ : ℝ}

lemma coefficient_numbers {n M E : ℝ} (hn : 100 ≤ n) (hθ : 0 ≤ θ)
    (h₁ : 4*M ≤ 5*(n^2*(a^2+b^2)+n*(2*a*b)) + 20*E)
    (h₂ : n^2*(a^2+b^2)+n*(2*a*b) ≤ 2*M + 2*E)
    (hl : 2/5*n^5*θ ≤ M) (hu : M ≤ 2*n^5*θ) (he : E ≤ n^5*θ/10^27) :
    n^3*θ/4 ≤ a^2+b^2 ∧ a^2+b^2 ≤ 8*n^3*θ := by
  have hn' : 0 < n := by linarith only [hn]
  have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ n*(a^2+b^2))
  have hp := mul_nonneg (pow_nonneg hn'.le 5) hθ
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
    linarith only [h,h₁,hl,he,hp,mul_nonneg hn'.le (sq_nonneg (a-b))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  linarith only [h,h₂,hu,he,hp,mul_nonneg hn'.le (sq_nonneg (a+b))]

private lemma average_bounds {J : Type} [Fintype J] (w f e : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (A : ℝ)
    (h : ∀ j, 4*f j ≤ 5*A + 20*e j ∧ A ≤ 2*f j + 2*e j) :
    4*(∑ j, w j*f j) ≤ 5*A + 20*(∑ j, w j*e j) ∧
    A ≤ 2*(∑ j, w j*f j) + 2*(∑ j, w j*e j) := by
  have h₁ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hw j)
  have h₂ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hw j)
  have mul (b : ℝ) (v : J → ℝ) : (∑ j, w j*(b*v j)) = b*∑ j, w j*v j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [mul_add,sum_add_distrib] at h₁ h₂
  rw [mul 4 f,mul 20 e,← sum_mul,ht,one_mul] at h₁
  rw [mul 2 f,mul 2 e,← sum_mul,ht,one_mul] at h₂
  exact ⟨h₁,h₂⟩

theorem coefficient_bound (G : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V)
    (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V) (hθ : 0 ≤ θ)
    (hrep : ∀ X : Tuple V r, Represents (G X) (H X))
    (hl : 2/5*(Fintype.card V:ℝ)^5*θ ≤ ∑ X : Tuple V r, prefixWeight X * kernelMass (G X))
    (hu : (∑ X : Tuple V r, prefixWeight X * kernelMass (G X)) ≤ 2*(Fintype.card V:ℝ)^5*θ)
    (he : (∑ X, prefixWeight X * defect (H X) a b) ≤ (Fintype.card V:ℝ)^5*θ/10^27) :
    (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2 ∧ a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ := by
  have hh := average_bounds prefixWeight (fun X : Tuple V r => kernelMass (G X))
    (fun X => defect (H X) a b) (fun _ => by unfold prefixWeight; positivity)
    (prefix_total hr) _ (fun X => mass_compare _ _ a b (hrep X))
  rw [model_mass] at hh
  exact coefficient_numbers (by exact_mod_cast hn) hθ hh.1 hh.2 hl hu he

end
end Hexagon.Observe

end

-- HexObserveKernel.lean
section

/-! # Lemma 2 after the matrix estimates

The lists of the set scheme are sampled independently of the prefix
index. The clipped kernels need to have small average discrepancy and
a bounded operator norm. These assumptions now imply the prediction
estimate, with no predictor supplied.
-/
namespace Hexagon.Observe
open Finset Equiv Four Law Real
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ t : ℝ} {ξ ν : Prob V}

theorem kernel_atom (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hξ : Five.Strong ξ 6) (hν : Five.Separated ν)
    (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (ht : 1 ≤ t) (hθ : 0 ≤ θ) (hz : 1/10^12 ≤ t*θ)
    (hlen : (Fintype.card S.K:ℝ) + Fintype.card R ≤ 10^30*log (Fintype.card V))
    (hc : ∀ j, Centered (c j))
    (hb : ∀ j x b z, |c j x b z| ≤ 2)
    (hsq : ∀ j x b, ∑ z, c j x b z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ)
    (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t)
    (hmove : S.transport ξ + S.transport ν ≤ t/10^25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25)
    (hspread : ∃ H : Finset ((J × S.I) × Perm V),
      9/10 ≤ ∑ p ∈ H, pairWeight S w p.1 * ξ.w p.2 ∧
      ∀ p ∈ H, ((S.U p.1.2).card:ℝ) ≤ 2*t ∧
        Spread (t*θ) (signal (S.U p.1.2) (c p.1.1) p.2)) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  have D : Input ξ ν t θ (pairWeight S w)
      (fun p => S.U p.2) (fun p => c p.1)
      (fun p => pack S (X p.1) p.2) (predict S K) := by
    refine ⟨by omega,hl,hξ,hν,fun p => mul_nonneg (hw p.1) (S.nn p.2),
      pair_total S w htot,ht,hz,?_,fun p => hc p.1,fun p => hb p.1,
      fun p => hsq p.1,hspread,?_⟩
    · simpa only [Slots,Fintype.card_sum,Nat.cast_add] using hlen
    · exact price_total S w X c K hn hξ (zero_le_one.trans ht) hθ hw htot
        hc hk hK hsize hmove hmat
  exact D.atom

end Hexagon.Observe

end

-- HexObserveSpread.lean
section

/-! # Simultaneous point separation on a set of large mass -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Four Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {t θ a b : ℝ} {ξ ν : Prob V}
    {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

theorem spread_rows {G : Kernel V} {H : PairOp V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 < θ)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hG : Represents G H) (hab : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (he : ∑ x, row H a b (vec U g) x ≤ (Fintype.card V:ℝ)^4*θ*t/10^6) :
    Spread (t*θ) (signal U (center G) g) := by
  let n := (Fintype.card V:ℝ)
  let B := univ.filter fun x => n^3*(t*θ)/1000 < row H a b (vec U g) x
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hb : 100*B.card ≤ Fintype.card V := by
    have hs : B.card*(n^3*(t*θ)/1000) ≤ n^4*θ*t/10^6 := by
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans ?_ he
      exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => row_nn _ _ _ _ _)
    have h : 100*(B.card:ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < n^3*(t*θ))
      linarith only [hs,mul_nonneg (Nat.cast_nonneg B.card)
        (by positivity : 0 ≤ n^3*(t*θ))]
    unfold n at h
    exact_mod_cast h
  have hu' : 100*U.card ≤ Fintype.card V := by
    exact_mod_cast (show 100*(U.card:ℝ) ≤ Fintype.card V by
      linarith only [hu,ht',Nat.cast_nonneg (α:=ℝ) (Fintype.card V)])
  let D := (B ∪ U.map g.toEmbedding)ᶜ
  have hd {x : V} (hx : x ∈ D) : x ∉ U.map g.toEmbedding ∧
      row H a b (vec U g) x ≤ n^3*(t*θ)/1000 := by
    have h := mem_compl.mp hx
    exact ⟨fun h' => h (mem_union_right _ h'),le_of_not_gt fun h' =>
      h (mem_union_left _ (mem_filter.mpr ⟨mem_univ x,h'⟩))⟩
  refine ⟨D,?_,?_⟩
  · have h := card_union_le B (U.map g.toEmbedding)
    rw [card_map] at h
    unfold D
    rw [card_compl]
    omega
  exact fun _ hx _ hy hxy => separated_rows hn ht hθ.le hl hu ht' hG hab hxy
    (hd hx).1 (hd hy).1 (hd hx).2 (hd hy).2

def rowCost (S : Scheme V) (H : Tuple V r → PairOp V) (a b : ℝ) (p : Trial S r) :=
  ∑ x, row (H p.1.1) a b (vec (S.U p.1.2) p.2) x

theorem MatrixInput.mean_cost (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 1 ≤ t) (hθ : 0 < θ) (hu : ∀ i, ((S.U i).card:ℝ) ≤ t) :
    (∑ p, weight S ξ p * rowCost S H a b p) ≤ (Fintype.card V:ℝ)^4*θ*t/10^20 := by
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr (by omega)
  have h (X : Tuple V r) : (∑ i, S.w i * ξ.E (fun h => rowCost S H a b ((X,i),h))) ≤
      2*t/n*defect (H X) a b := by
    have h₀ : 0 ≤ defect (H X) a b := by
      unfold defect
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h₁ (i : S.I) := (row_mean hn hξ (S.U i) (H X) a b).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu i) (by norm_num : (0:ℝ) ≤ 2)) hn'.le) h₀)
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)).trans_eq
      (by rw [← sum_mul,S.total,one_mul])
  rw [by_prefix]
  refine (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X)
    (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  have he : (∑ X, prefixWeight X * (2*t/n*defect (H X) a b)) =
      2*t/n * ∑ X, prefixWeight X * defect (H X) a b := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left D.approximation (by positivity : 0 ≤ 2*t/n)).trans ?_
  change 2*t/n*(n^5*θ/10^27) ≤ n^4*θ*t/10^20
  rw [div_mul_eq_mul_div,div_le_iff₀ hn']
  linarith only [mul_nonneg (mul_nonneg (pow_nonneg hn'.le 5) hθ.le) (zero_le_one.trans ht)]

theorem MatrixInput.spread (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V)
    (hξ : Five.Strong ξ 6) (ht : 1 ≤ t) (hθ : 0 < θ)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hu : ∀ i, ((S.U i).card:ℝ) ≤ t)
    (hmean : t - (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ t/10^6) :
    ∃ A : Finset (Trial S r), 9/10 ≤ ∑ p ∈ A, weight S ξ p ∧
      ∀ p ∈ A, ((S.U p.1.2).card:ℝ) ≤ 2*t ∧
        Spread (t*θ) (signal (S.U p.1.2) (center (G p.1.1)) p.2) := by
  have hn' : 0 < Fintype.card V := by omega
  have he := D.mean_cost S hn hξ ht hθ hu
  obtain ⟨A,hA,ha⟩ := accepted (weight S ξ) (fun p => ((S.U p.1.2).card:ℝ))
    (rowCost S H a b) (show 0 < (Fintype.card V:ℝ)^4*θ by positivity)
    (zero_lt_one.trans_le ht) (weight_nn S ξ) (weight_total S ξ hr)
    (fun p => hu p.1.2) (fun _ => sum_nonneg fun _ _ => row_nn _ _ _ _ _)
    (by rw [weight_size S ξ hr]; exact hmean) he
  refine ⟨A,hA,?_⟩
  intro p hp
  obtain ⟨hsize,hcost⟩ := ha p hp
  exact ⟨(hu p.1.2).trans (by linarith only [ht]),spread_rows hn' ht hθ hsize
    (hu p.1.2) ht' (D.represents _) D.lower hcost⟩

end
end Hexagon.Observe

end

-- HexOrderCombined.lean
section

/-! # The polynomial large-order theorem from a scalar cycle average

The estimate is needed only in the intermediate order range. All uses
of powers, orbit lengths, displacement, and tuple iteration are internal. -/
namespace HexOrder
open Hexagon Finset WordBall Seventeen Equiv Real

def CycleInput (C : ℝ) (E e n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → C+1 ≤ log n → ∀ R : ℕ, 1 ≤ R →
      ∀ h ∈ ball S R, n^(E+100) < orderOf h →
        (∀ r : ℕ, n ≤ r^e → orderOf h ≤ n^(6*r)) → ¬ Small S (R*n^E) →
        ∃ Q : ℕ, 0 < Q ∧ Q ≤ n^E ∧ Averaged S (h^Q) ⌈C*log n⌉₊ e (R*n^E)

theorem large_order_of_cycles {C : ℝ} {E e n₀ : ℕ}
    (hc : 0 < C) (pick : CycleInput C E e n₀) :
    LargeOrder C (exponent C (E+3) (e*4)) (max n₀ ⌈exp (C+1)⌉₊) := by
  intro X _ _ S n h₀ h R hr g hg ho
  have hn : 9 ≤ n := le_trans (by decide : 9 ≤ 10^16) h.degree
  have hn' : 0 < n := by omega
  have hl : 1 ≤ log n := le_trans (by norm_num : (1:ℝ) ≤ 100000000) h.large
  have ht : C+1 ≤ log n := (le_log_iff_exp_le (by positivity)).mpr
    (Nat.ceil_le.mp (le_trans (le_max_right _ _) h₀))
  have ha : R*n^(E+100) ≤ R*n^(exponent C (E+3) (e*4)) :=
    Nat.mul_le_mul_left R (Nat.pow_le_pow_right hn' (by unfold exponent; omega))
  by_cases hu : orderOf g ≤ n^(E+100)
  · obtain ⟨m,hm,hm',hm''⟩ := small_support_power g 2 (by change 9 ≤ Fintype.card X at hn; omega) ho
    exact Or.inl ⟨g^m,ball_mono ((Nat.mul_le_mul_left R (hm.trans hu)).trans ha)
      (word_power hg m),hm',by omega⟩
  by_cases hv : Small S (R*n^E)
  · obtain ⟨a,ha',ha₀,hc⟩ := hv
    exact Or.inl ⟨a,ball_mono ((Nat.mul_le_mul_left R
      (Nat.pow_le_pow_right hn' (by omega : E ≤ E+100))).trans ha) ha',ha₀,hc⟩
  by_cases hx : ∀ r : ℕ, n ≤ r^e → orderOf g ≤ n^(6*r)
  swap
  · push Not at hx
    obtain ⟨r,hr₀,hr₁⟩ := hx
    exact Or.inr ((extreme_order h.symm h.nine h.large hc ht hr hg hr₀ hr₁).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' (by unfold exponent; omega))))
  obtain ⟨Q,hq,hq',hp⟩ :=
    pick S (le_trans (le_max_left _ _) h₀) h ht R hr g hg (lt_of_not_ge hu) hx hv
  have hm : g^Q ∈ ball S (R*n^E*n^3) :=
    ball_mono (le_trans (Nat.mul_le_mul_left _ hq')
      (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hn'))) (word_power hg Q)
  have hk : 1 ≤ ⌈C*log n⌉₊ := Nat.ceil_pos.mpr (mul_pos hc (zero_lt_one.trans_le hl))
  have hu' : n^100 < orderOf (g^Q) := order_after_power hq hq' (lt_of_not_ge hu)
  have hw : 1 ≤ R*n^E*n^3 := Nat.mul_pos (Nat.mul_pos hr (pow_pos hn' _)) (pow_pos hn' _)
  have hk' : 2*⌈C*log n⌉₊ ≤ n :=
    (Nat.mul_le_mul_left 2 (show ⌈C*log n⌉₊ ≤ ⌈C*log n⌉₊^2 by nlinarith)).trans
      (tuple_room h.large hc ht)
  refine Or.inr ((routes h.symm h.nine hn hw hk hm hu'
    (hp.prepared (show 2 ≤ n by omega) hk')).mono ?_)
  change R*n^E*n^3*n^100*(4+2*(e*4))^⌈C*log n⌉₊ ≤ R*n^(exponent C (E+3) (e*4))
  rw [exponent,pow_add,pow_add,pow_add,← Nat.mul_assoc R,← Nat.mul_assoc R,← Nat.mul_assoc R]
  exact Nat.mul_le_mul_left _ (polynomial hl hc (e*4))

end HexOrder

end

-- HexOrderFinish.lean
section

/-! # The averaged avoidance law for every exceptional support -/
namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {T : ℝ} {a : Perm X}

lemma centered (Y V : Finset X) (hp : 0 < (Y.card:ℝ))
    (h : ((Y ∩ V).card:ℝ)/Y.card ≤ 1) :
    let p := ((Y ∩ V).card:ℝ)/Y.card
    let f := fun z => mark V z - p
    (∑ z ∈ Y, f z) = 0 ∧ energy Y f ≤ Fintype.card X := by
  intro p f
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp₁ : p ≤ 1 := h
  constructor
  · unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold p
    rw [mul_div_cancel₀ _ hp.ne']
    simp only [mark,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,sub_self]
  · calc
      _ ≤ ∑ _z ∈ Y, (1:ℝ) := by
        refine sum_le_sum fun z _ => ?_
        unfold f mark
        split
        · nlinarith only [hp₀,hp₁]
        · nlinarith only [hp₀,hp₁]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact Nat.cast_le.mpr (card_le_univ _)

theorem Frame.averaged (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hl : 210^2080 ≤ Fintype.card X) : Averaged S a K 2080 W := by
  intro m hm hsmall
  obtain ⟨x,hx⟩ : ∃ x, (a^m) x ≠ x := by
    by_contra! he
    exact hm (Equiv.ext he)
  let y := (a^m) x
  let V := (a^m).support
  let Y := rest x y
  let p := ((Y ∩ V).card:ℝ)/Y.card
  let f := fun z => mark V z - p
  have hn := H.degree
  have hy := rest_card hx.symm
  have hp : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (by unfold Y y; omega)
  have hp' : p ≤ 1/50 := by
    refine (div_le_iff₀ hp).mpr ?_
    have hcap : (Y ∩ V).card ≤ (a^m).support.card := card_le_card inter_subset_right
    have hnat : (Y ∩ V).card*50 ≤ 1*Y.card := by
      rw [show Y.card = Fintype.card X - 2 from hy]
      omega
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    exact_mod_cast hnat
  obtain ⟨hf,he⟩ := centered Y V hp (hp'.trans (by norm_num))
  have hsub : a.supportᶜ ⊆ rest x y := by
    intro z hz
    have hz' := pow_at (Perm.notMem_support.mp (mem_compl.mp hz)) m
    rw [in_rest]
    exact ⟨fun e => hx (e ▸ hz'),fun e => hx ((a^m).injective (show (a^m) y = y from e ▸ hz'))⟩
  obtain ⟨C,hc,hK,F,hF,hb⟩ := H.run s ha hx.symm V p a.supportᶜ f hsub (Subset.refl _)
    hf (first_law _ _ _ _ _ _ _) (Or.inl ⟨rfl,he⟩)
  obtain ⟨b,hb',hcost⟩ := round_energy (by omega) hl (energy_nn _ _) hb
  obtain ⟨I,i,w,q,hw,ht,hq,heq⟩ := hF
  refine ⟨x,C,letters S W x y C,b,p,I,i,w,q,hx,hK,
    fun z hz => Perm.notMem_support.mp (mem_compl.mp (hc hz)),letters_inv s.symm,
    fun _ h => mem_filter.mp h,hw,ht,hq,hp',?_,hcost⟩
  change energy Y (fun z => load w q V z - p) ≤ (b:ℝ)/32
  rw [← funext heq]
  exact hb'

end HexOrder

end
