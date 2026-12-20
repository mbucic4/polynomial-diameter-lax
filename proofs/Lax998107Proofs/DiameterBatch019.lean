import Lax998107Proofs.DiameterBatch018
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Lax998107Proofs

-- AmplifyFive.lean
section

/-! Increase the precision of a mixing law before taking conditional
probabilities. The same decay estimate also controls the later walk. -/
namespace Five
open WordBall Law LowDegree Sixteen Finset
open private two_steps from Lax998107Proofs.BootstrapMix

lemma inverse_decay (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k:ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n^k) :
    Real.exp (-(Real.log n)^5/2) * K ≤ (n:ℝ)^(-100:ℝ) := by
  let L := Real.log n
  change 100000000 ≤ L at hL
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    unfold L at hL
    rw [hz,Real.log_zero] at hL
    norm_num at hL
  have hp : 1 ≤ L := by linarith only [hL]
  have h₄ : L ≤ L^4 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 4)
  have h₅ : 100000000*L^4 ≤ L^5 := by
    rw [show L^5 = L*L^4 by ring]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have hlg := Real.log_le_log (Nat.cast_pos.mpr hK) (Nat.cast_le (α:=ℝ) |>.mpr hK')
  rw [Nat.cast_pow,Real.log_pow] at hlg
  have hkl : Real.log K ≤ (L^3+1)*L := hlg.trans (mul_le_mul_of_nonneg_right hk (by linarith only [hp]))
  rw [Real.rpow_def_of_pos hn, ← Real.exp_log (Nat.cast_pos (α:=ℝ) |>.mpr hK),
    ← Real.exp_add,Real.exp_le_exp]
  change -L^5/2 + Real.log K ≤ L * -100
  linarith only [hkl,h₄,h₅,hp]

lemma tuple_bound (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V)^k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin] at hu

private lemma amp_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    2 * ⌈L^5⌉₊ * (W+W) ≤ ⌊(W:ℝ)*L^10⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : 8 ≤ L^5 :=
    le_trans (by linarith only [hL] : 8 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have hc : (⌈L^5⌉₊ : ℝ) ≤ 2*L^5 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^5)).le.trans (by linarith only [hu])
  apply Nat.le_floor
  push_cast
  calc
    _ = (W:ℝ)*(4*⌈L^5⌉₊) := by ring
    _ ≤ (W:ℝ)*(L^5*L^5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by linarith only [hc] : 4*(⌈L^5⌉₊:ℝ) ≤ 8*L^5).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = _ := by rw [← pow_add]

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k : ℕ}

theorem amplify_five (hs : ∀ g∈S, g⁻¹∈S) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k:ℝ) ≤ Real.log (Fintype.card V)^3) (hkn : k ≤ Fintype.card V)
    (h : Mix S W k) :
    ∃ p : Prob V, p.Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊ ∧ Strong p k := by
  let n := Fintype.card V
  let L := Real.log n
  let t := ⌈L^5⌉₊
  have hL' : 100000000 ≤ L := hL
  have ht : L^5 ≤ (t:ℝ) := Nat.le_ceil _
  have ht' : 1 ≤ t := by
    exact_mod_cast ((one_le_pow₀ (by linarith only [hL'] : 1 ≤ L) (n:=5)).trans ht)
  obtain ⟨p,hp,hm⟩ := h
  obtain ⟨u,hu,hsupp,_⟩ := Prob.amplify hs (two_steps p hkn hm)
    (by norm_num) (hp.thenP hp) t ht'
  refine ⟨u,fun g hg => ball_mono (amp_radius L hL W) (hsupp g hg), fun j hj x y => ?_⟩
  let K := Fintype.card (Tuple V j)
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨x⟩
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hj' : (j:ℝ) ≤ L^3+1 :=
    (Nat.cast_le.mpr hj).trans (le_trans hk (by change L^3 ≤ _; linarith))
  have he : (1/2:ℝ)^t/2 ≤ Real.exp (-L^5/2) := by
    calc
      _ ≤ (1/2:ℝ)^t := by linarith only [show 0 ≤ (1/2:ℝ)^t by positivity]
      _ ≤ Real.exp (-1/2)^t :=
        pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        linarith only [ht]
  have herr := (hu.mono hj hkn).event x {y}
  simp only [mem_singleton,card_singleton,Nat.cast_one] at herr
  change |u.imageMass x y - 1/(K:ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_left (herr.trans he) hK'.le).trans
    (by rw [mul_comm]; exact inverse_decay n K j hL hj' hK (tuple_bound V j) :
      (K:ℝ)*Real.exp (-L^5/2) ≤ (n:ℝ)^(-100:ℝ))
  rw [← abs_of_pos hK', ← abs_mul,mul_sub,mul_one_div,abs_of_pos hK',div_self hK'.ne'] at hb
  exact hb

end Five


end

-- Gap.lean
section

/-!
# The finite expansion estimate for the lazy walk

Peeling off the smallest positive level gives the finite layer-cake
identity. Young's inequality then bounds the Dirichlet energy from
below. Laziness turns this into contraction without a spectral theorem
or a symmetry assumption on the step law.
-/

namespace Five
open Finset LowDegree Law
noncomputable section

private lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2*(univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2*(univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2*(U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w,hw,hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w,mem_filter.mpr ⟨hw,by simp [he]⟩⟩
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image f hA
    refine ⟨f v,(mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2*B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2*(U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _,hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

private def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|

private def energy (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, (f x - f (onTuple k g x))^2

private lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t*u)-(b-t*v)| + t*|u-v| := by
  rcases hu with ⟨rfl,rfl⟩ | ⟨ha',rfl⟩ <;> rcases hv with ⟨rfl,rfl⟩ | ⟨hb',rfl⟩
  · simp
  · simp [abs_of_nonneg hb,abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t*1)-(b-t*1) = a-b by ring]
    simp

private theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ*(∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w,hw,hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx,by simp [bit,hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (hf x),by simp [bit,hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he,hb'⟩ | ⟨hle,hb'⟩
      · simp [he,hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r,bit,hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card:ℝ) := by
      simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum,hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec,mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩) (hf x)
    simp [hzero,variation,Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt

private lemma young_square (φ a b : ℝ) :
    φ * |a^2-b^2| ≤ 2*(a-b)^2 + (φ^2/4)*(a^2+b^2) := by
  rcases le_total 0 (a^2-b^2) with h | h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (4*(a-b)-φ*(a+b)),sq_nonneg (φ*(a-b))]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (4*(a-b)+φ*(a+b)),sq_nonneg (φ*(a-b))]

private lemma weighted (p : Prob V) {a b : Equiv.Perm V → ℝ} (h : ∀ g, a g ≤ b g) :
    p.E a ≤ p.E b :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)

private lemma linear (p : Prob V) (a b : Equiv.Perm V → ℝ) :
    p.E (fun g => a g + b g) = p.E a + p.E b := by
  simp only [Prob.E,mul_add,sum_add_distrib]

private lemma supported_gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ^2*(∑ x, (f x)^2) ≤ 4 * energy p f := by
  have hs' : univ.filter (fun x => 0 < (f x)^2) = univ.filter (fun x => 0 < f x) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => lt_of_le_of_ne (hf x) (fun he => by rw [← he] at h; norm_num at h),
      fun h => pow_pos h _⟩
  have h := coarea p φ hb (fun x => (f x)^2) (fun x => sq_nonneg _) (by rwa [hs'])
  have hstep (g : Equiv.Perm V) :
      φ*(∑ x, |(f x)^2-(f (onTuple k g x))^2|) ≤
        2*(∑ x, (f x-f (onTuple k g x))^2) + φ^2/2*(∑ x, (f x)^2) := by
    have hu := sum_le_sum (s:=univ) fun x _ => young_square φ (f x) (f (onTuple k g x))
    have he : (∑ x, (f (onTuple k g x))^2) = ∑ x, (f x)^2 :=
      Equiv.sum_comp (onTuple k g) (fun x => (f x)^2)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,he] at hu
    linarith only [hu]
  have hupper := weighted p hstep
  rw [Prob.E_mul,linear,Prob.E_mul,Prob.E_const] at hupper
  unfold variation at h
  unfold energy
  linarith only [hupper,mul_le_mul_of_nonneg_left h hφ.le]

private lemma split_energy (a b m : ℝ) :
    (max (a-m) 0-max (b-m) 0)^2 + (max (m-a) 0-max (m-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb),
      max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hb),
      max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb),
      max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb)]
    exact le_of_eq (by ring)

private theorem poincare (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    φ^2*(∑ x, (f x)^2) ≤ 4 * energy p f := by
  obtain ⟨m,hu,hv⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu' := supported_gap p φ hφ hb u (fun _ => le_max_right _ _)
    (by simpa [u,lt_max_iff] using hu)
  have hv' := supported_gap p φ hφ hb v (fun _ => le_max_right _ _)
    (by simpa [v,lt_max_iff] using hv)
  have hm : (∑ x, (f x)^2) ≤ (∑ x, (u x)^2) + (∑ x, (v x)^2) := by
    have he (x : Tuple V k) : (u x)^2 + (v x)^2 = (f x)^2-2*m*f x+m^2 := by
      unfold u v
      rcases le_total (f x) m with h | h
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
        ring
    rw [← sum_add_distrib]
    simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hf,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have he : energy p u + energy p v ≤ energy p f := by
    unfold energy
    rw [← linear]
    apply weighted
    intro g
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => split_energy (f x) (f (onTuple k g x)) m
  linarith only [hu',hv',he,mul_le_mul_of_nonneg_left hm (sq_nonneg φ)]

private lemma lazy_entry (p : Prob V) (a : ℝ) (G : Equiv.Perm V → ℝ) :
    4*((a+p.E G)/2)^2 + p.E (fun g => (a-G g)^2) ≤
      2*a^2+2*p.E (fun g => (G g)^2) := by
  let m := p.E G
  have h (g : Equiv.Perm V) :
      4*((a+m)/2)^2 + (a-G g)^2 + 2*(a+m)*(G g-m) ≤
      2*a^2+2*(G g)^2 := by
    linarith only [sq_nonneg (G g-m)]
  have hu := weighted p h
  rw [linear,linear,Prob.E_const,Prob.E_mul,Prob.E_sub,Prob.E_const,
    linear,Prob.E_const,Prob.E_mul] at hu
  unfold m at hu
  rwa [sub_self,mul_zero,add_zero] at hu

private lemma sum_expected {X : Type*} [Fintype X] (p : Prob V)
    (f : X → Equiv.Perm V → ℝ) :
    (∑ x, p.E (fun g => f x g)) = p.E (fun g => ∑ x, f x g) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]

/-- A lazy step contracts the squared norm of a mean-zero function.
The boundary counts both directions of a crossing. -/
theorem gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤
      (1-φ^2/100)*(∑ x, (f x)^2) := by
  have h := sum_le_sum (s:=univ) fun x _ =>
    lazy_entry p (f x) (fun g => f (onTuple k g x))
  have hi (g : Equiv.Perm V) :
      (∑ x, (f (onTuple k g x))^2) = ∑ x, (f x)^2 :=
    Equiv.sum_comp (onTuple k g) (fun x => (f x)^2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_expected,sum_expected] at h
  simp only [hi,Prob.E_const] at h
  have he := poincare p φ hφ hb f hf
  unfold energy at he
  have hp : 0 ≤ φ^2 * (∑ x, (f x)^2) :=
    mul_nonneg (sq_nonneg φ) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h,he,hp]

end
end Five


end

-- WalkMix.lean
section

/-! A lazy walk built from any law with an energy contraction.
The iteration acts on mean-zero functions. Testing on a centred
singleton gives the required pointwise lower bound. -/
namespace Five
open Finset LowDegree WordBall Law Sixteen
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W R k : ℕ} {p : Prob V}

private def pause (p : Prob V) : Prob V where
  w g := (p.w g + (StepBridge.ident V).w g)/2
  nonneg g := div_nonneg (add_nonneg (p.nonneg g) ((StepBridge.ident V).nonneg g))
    (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,(StepBridge.ident V).total]; norm_num

private lemma pause_support (hp : p.Supported S R) : (pause p).Supported S R := by
  intro g hg
  by_cases he : g = 1
  · rw [he]
    exact WordBall.one_mem S R
  apply hp g
  intro hw
  exact hg (by simp [pause,StepBridge.ident,he,hw])

private lemma pause_mean (p : Prob V) (f : Equiv.Perm V → ℝ) :
    (pause p).E f = (f 1 + p.E f)/2 := by
  simp only [Prob.E,pause,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib]
  simp [StepBridge.ident,ite_mul,add_comm]

private def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
  p.E (fun g => f (onTuple k g x))

private lemma move_sum (p : Prob V) (f : Tuple V k → ℝ) :
    ∑ x, move p f x = ∑ x, f x := by
  unfold move Prob.E
  rw [sum_comm]
  calc
    _ = ∑ g, p.w g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum,Equiv.sum_comp (onTuple k g) f]
    _ = _ := by rw [← sum_mul,p.total,one_mul]

private lemma iterate_walk (p : Prob V) (hp : p.Supported S R)
    (c : ℝ) (hc : 0 ≤ c)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤ c * ∑ x, (f x)^2)
    (t : ℕ) : ∃ u : Prob V, u.Supported S (t*R) ∧
      ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
        (∑ x, (move u f x)^2) ≤ c^t * ∑ x, (f x)^2 := by
  induction t with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have he : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    · intro f _
      simp [move,Prob.E,StepBridge.ident,ite_mul,onTuple_one]
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨(pause p).thenP u,(pause_support hp).thenP hu,?_⟩
    intro f hf
    have he' (x : Tuple V k) : move ((pause p).thenP u) f x =
        (move u f x + p.E (fun g => move u f (onTuple k g x)))/2 := by
      simp only [move,Prob.E_thenP,pause_mean,onTuple_mul,onTuple_one]
    simp only [he']
    rw [pow_succ',mul_assoc]
    exact (hgap (move u f) ((move_sum u f).trans hf)).trans
      (mul_le_mul_of_nonneg_left (he f hf) hc)

private lemma test_singleton (p : Prob V) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x)^2) ≤ r * ∑ x, (f x)^2)
    (x y : Tuple V k)
    (hr' : r ≤ (1/(2*(Fintype.card (Tuple V k):ℝ)))^2) :
    1/(2*(Fintype.card (Tuple V k):ℝ)) ≤ p.imageMass x y := by
  let K : ℝ := Fintype.card (Tuple V k)
  have hK : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  let b : Tuple V k → ℝ := fun z => if z = y then 1 else 0
  let f : Tuple V k → ℝ := fun z => b z - 1/K
  have hb : ∑ z, b z = 1 := by simp [b]
  have hb' : ∑ z, b z ^ 2 = 1 := by simp [b,ite_pow]
  have hf : ∑ z, f z = 0 := by
    unfold f
    rw [sum_sub_distrib,hb,sum_const,card_univ,nsmul_eq_mul]
    change 1 - K * (1/K) = 0
    field_simp
    ring
  have hsq : (∑ z, f z ^ 2) ≤ 1 := by
    simp only [f,sub_sq,sum_add_distrib,sum_sub_distrib,hb',← sum_mul,← mul_sum,hb,
      sum_const,card_univ,nsmul_eq_mul]
    change 1-2*1*(1/K)+K*(1/K)^2 ≤ 1
    field_simp
    linarith
  have hu := (single_le_sum (s:=univ) (f:=fun z => (move p f z)^2)
    (fun z _ => sq_nonneg _) (mem_univ x)).trans
      ((he f hf).trans ((mul_le_of_le_one_right hr hsq).trans hr'))
  have hp : move p f x = p.imageMass x y - 1/K := by
    unfold move f b
    rw [Prob.E_sub,Prob.E_const,Ten.image_indicator]
  rw [hp] at hu
  change 1/(2*K) ≤ p.imageMass x y
  change (p.imageMass x y-1/K)^2 ≤ (1/(2*K))^2 at hu
  have hv := (sq_le_sq.mp hu).trans_eq (abs_of_pos (by positivity : 0 < 1/(2*K)))
  have hl := (abs_le.mp hv).1
  rw [show 1/(2*K) = (1/K)/2 by ring] at hl ⊢
  linarith only [hl]

private lemma rate (L : ℝ) (hL : 100000000 ≤ L) :
    let c := 1-(L^120)⁻¹ ^ 2 /100
    0 ≤ c ∧ c^⌈L^250⌉₊ ≤ Real.exp (-L^5/2)^2 := by
  intro c
  have hp : 1 ≤ L := by linarith only [hL]
  have hpos : 0 < L := by linarith only [hp]
  have he : c = 1 - 1/(100*L^240) := by
    unfold c
    rw [inv_pow,← pow_mul]
    ring
  rw [he]
  have hbig : 1 ≤ 100*L^240 := by
    linarith only [one_le_pow₀ hp (n:=240)]
  have hc : 0 ≤ 1-1/(100*L^240) := by
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbig)
  refine ⟨hc,?_⟩
  have h₁ : 100 ≤ L^5 :=
    le_trans (by linarith only [hL] : 100 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have h₂ : L^5*(100*L^240) ≤ (⌈L^250⌉₊:ℝ) := by
    calc
      _ ≤ L^5*(L^5*L^240) := by gcongr
      _ = L^250 := by ring
      _ ≤ _ := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(1/(100*L^240)))^⌈L^250⌉₊ := by
      apply pow_le_pow_left₀ hc
      linarith only [Real.add_one_le_exp (-(1/(100*L^240)))]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat,mul_neg,mul_one_div]
      linarith only [(le_div_iff₀ (by positivity : 0 < 100*L^240)).mpr h₂]

private lemma final_error (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k:ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n^k) :
    Real.exp (-(Real.log n)^5/2)^2 ≤ (1/(2*(K:ℝ)))^2 := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg n),Real.log_zero] at hL
    norm_num at hL
  have hsmall : (n:ℝ)^(-100:ℝ) ≤ 1/2 := by
    rw [Real.rpow_def_of_pos hn]
    have h : 2 ≤ Real.exp (Real.log n * 100) := by
      linarith only [Real.add_one_le_exp (Real.log n * 100),hL]
    rw [mul_neg,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have hK₀ : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ (by positivity)]
  linarith only [(inverse_decay n K k hL hk hK hK').trans hsmall]

set_option exponentiation.threshold 512 in
private lemma walk_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    ⌈L^250⌉₊ * ⌊(W:ℝ)*L^10⌋₊ ≤ ⌊(W:ℝ)*L^300⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : (⌈L^250⌉₊:ℝ) ≤ 2*L^250 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^250)).le.trans
      (by linarith only [one_le_pow₀ hp (n:=250)])
  have h₂ : 2 ≤ L^40 :=
    le_trans (by linarith only [hL] : 2 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 40))
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*L^250)*((W:ℝ)*L^10) :=
      mul_le_mul hu (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (L^40*L^250)*((W:ℝ)*L^10) := by gcongr
    _ = _ := by ring

set_option exponentiation.threshold 512 in
theorem walk_mix (p : Prob V) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k:ℝ) ≤ Real.log (Fintype.card V)^3 + 1)
    (hp : p.Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤
        (1-((Real.log (Fintype.card V))^120)⁻¹ ^ 2 /100) * (∑ x, (f x)^2)) :
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ k := by
  let L := Real.log (Fintype.card V)
  obtain ⟨hc,he⟩ := rate L hL
  obtain ⟨u,hu,hstep⟩ := iterate_walk p hp _ hc hgap ⌈L^250⌉₊
  refine ⟨u,fun g hg => ball_mono (walk_radius L hL W) (hu g hg),fun x y => ?_⟩
  exact test_singleton u _ (pow_nonneg hc _) hstep x y
    (he.trans (final_error _ _ _ hL hk (Fintype.card_pos_iff.mpr ⟨x⟩) (tuple_bound V k)))

end
end Five


end

-- SevenFromCut.lean
section

/-!
# From a small boundary to a relation on seven points

The statement producing the two laws is independent of Lemma 4. The
second law has a pointwise upper bound, uniform over all permutations.
-/
namespace Five
open Finset WordBall LowDegree Law Complement
noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {j W N₀ C : ℕ}
  {S : Finset (Equiv.Perm V)}

/-- Exactly the hypotheses on the relation and laws in Lemma 4.
Boundary counts the symmetric difference, including both directions. -/
def RelationData (E : Finset (Tuple V 7)) (σ ν : Prob V) : Prop :=
  let N := Fintype.card V
  0 < E.card ∧ 100*E.card ≤ 51*Fintype.card (Tuple V 7) ∧
    Close σ 6 ((N:ℝ)^(-50:ℝ)) ∧
    boundary σ E ≤ (Real.log N)^(-50:ℝ)*E.card ∧
    boundary ν E ≤ (Real.log N)^(-50:ℝ)*E.card ∧ Separated ν

/-- The seven-point separation statement (Lemma 4). -/
def SevenPointBound (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν →
      ∃ h, (Fintype.card X:ℝ)^(-(C:ℝ)*Real.log (Fintype.card X)) ≤ ν.w h

lemma n_of_log (n : ℕ) (hL : 100000000 ≤ Real.log n) : 100000000 ≤ n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (Sixteen.two_le n hL))
  exact_mod_cast (show (100000000:ℝ) ≤ n by linarith only [hL,Real.log_le_sub_one_of_pos hn])

theorem seven_from_cut (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hns : NoSmall S (2*W))
    (hN : max (2*N₀) ⌈Real.exp 100000000⌉₊ ≤ Fintype.card V)
    (hk : ((j+6:ℕ):ℝ) ≤ Real.log (Fintype.card V)^3)
    (p : Prob V) (hp : Strong p (j+6)) (E : Finset (Tuple V (j+7)))
    (he : 0 < E.card) (hd : 2*E.card ≤ Fintype.card (Tuple V (j+7)))
    (hb : boundary (blend p (ballLaw S W)) E ≤
      (Real.log (Fintype.card V)^120)⁻¹ * E.card) :
    ∃ (x : Tuple V j) (σ ν : Prob ↥(outside x)), N₀ ≤ Fintype.card ↥(outside x) ∧
      RelationData (sectionAt E x) σ ν ∧
      ∀ b, ν.w b * (ball S W).card ≤ 4*(Fintype.card (Tuple V j):ℝ) := by
  let n := Fintype.card V
  let r := (Real.log n^120)⁻¹
  obtain ⟨hL,hj,hjn,hn₀,hε,hr,hu,hsize⟩ := sizes n j N₀ hN hk
  have hn := n_of_log n hL
  obtain ⟨x,hx,hfrac,hp',hq'⟩ := choose_section p (ballLaw S W) E hjn he hd
    hr hu hε (hp j (by omega)) hb
  have hb' : 0 < 10*r*((sectionAt E x).card:ℝ) :=
    mul_pos (mul_pos (by norm_num) hr) (Nat.cast_pos.mpr hx)
  obtain ⟨a,σ,_,_,ha,hσ⟩ := return_fibre E x p hb' hp'
  obtain ⟨b,ν,hbmem,hmb,hbν,hν⟩ := return_fibre E x (ballLaw S W) hb' hq'
  have hbb : b ∈ ball S W := by
    by_contra hh
    exact hbmem (by simp [ballLaw,hh])
  obtain ⟨hsep,hatom⟩ := anchor_ball hs hj (by unfold n at hn; omega) hns hbb hbν hmb
  have hcost : 4*(10*r*((sectionAt E x).card:ℝ)) ≤
      (Real.log (Fintype.card ↥(outside x)))^(-50:ℝ)*(sectionAt E x).card := by
    rw [Complement.card,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    change 100*r ≤ (Real.log (n-j : ℕ))^(-50:ℝ) at hsize
    change 0 < r at hr
    exact le_trans (by linarith only [hr] : 4*(10*r) ≤ 100*r) hsize
  refine ⟨x,σ,ν,?_,⟨hx,hfrac,anchor_close hp hn ha,hσ.trans hcost,hν.trans hcost,hsep⟩,hatom⟩
  rw [Complement.card]
  exact hn₀

theorem expansion (h4 : SevenPointBound.{u} N₀ C)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hns : NoSmall S (2*W))
    (hN : max (2*N₀) ⌈Real.exp 100000000⌉₊ ≤ Fintype.card V)
    (hk : ((j+6:ℕ):ℝ) ≤ Real.log (Fintype.card V)^3)
    (ht : ((j+6:ℕ):ℝ)+((C+1:ℕ):ℝ)*Real.log (Fintype.card V) ≤ exponent S W)
    (p : Prob V) (hp : Strong p (j+6)) (E : Finset (Tuple V (j+7)))
    (hd : 2*E.card ≤ Fintype.card (Tuple V (j+7))) :
    (Real.log (Fintype.card V)^120)⁻¹ * E.card ≤ boundary (blend p (ballLaw S W)) E := by
  by_contra! hb
  have he : 0 < E.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hb
    exact hb.not_ge (boundary_nonneg _ _)
  obtain ⟨x,σ,ν,hn,hd',hu⟩ := seven_from_cut hs hns hN hk p hp E he hd hb.le
  obtain ⟨b,ha⟩ := h4 hn _ _ _ hd'
  obtain ⟨hL,hj,_⟩ := sizes _ _ _ hN hk
  exact size_contradiction S W j C x hL hj ht _ ha (hu b)

end
end Five


end

-- Extension.lean
section

/-! # The one-point extension

Failure to mix yields an explicit counterexample to the seven-point
bound on the complement of a prefix. The reduction does not assume
transitivity of the original generating set. -/
namespace Five
open WordBall Sixteen Law Finset LowDegree Complement
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {W k j N₀ C : ℕ}
  {S : Finset (Equiv.Perm V)}

set_option exponentiation.threshold 512 in
theorem mix_from_boundary (p : Prob V)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k:ℝ) ≤ Real.log (Fintype.card V)^3)
    (hp : p.Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊)
    (hb : ∀ E : Finset (Tuple V (k+1)), 2*E.card ≤ Fintype.card (Tuple V (k+1)) →
      (Real.log (Fintype.card V)^120)⁻¹ * E.card ≤ boundary (blend p (ballLaw S W)) E) :
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1) := by
  have h1 : 1 ≤ Real.log (Fintype.card V) := by linarith only [hL]
  have hW : W ≤ ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg W) (one_le_pow₀ h1))
  have hq : (ballLaw S W).Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊ := by
    intro g hg
    apply ball_mono hW
    by_contra he
    exact hg (by simp [ballLaw,he])
  have hpos : 0 < Real.log (Fintype.card V) := zero_lt_one.trans_le h1
  exact walk_mix _ hL (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add_left hk _)
    (blend_support hp hq) (gap _ _ (by positivity) hb)

set_option exponentiation.threshold 512 in
theorem failure_to_seven (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hns : NoSmall S (2*W))
    (hn : max (2*N₀) ⌈Real.exp 100000000⌉₊ ≤ Fintype.card V)
    (hk : ((j+6:ℕ):ℝ) ≤ Real.log (Fintype.card V)^3)
    (ht : ((j+6:ℕ):ℝ)+((C+1:ℕ):ℝ)*Real.log (Fintype.card V) ≤ exponent S W)
    (hm : Mix S W (j+6))
    (hfail : ¬ Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (j+7)) :
    ∃ (x : Tuple V j) (E : Finset (Tuple ↥(outside x) 7)) (σ ν : Prob ↥(outside x)),
      N₀ ≤ Fintype.card ↥(outside x) ∧ RelationData E σ ν ∧
      ∀ h, ν.w h < (Fintype.card ↥(outside x):ℝ)^(-(C:ℝ)*Real.log (Fintype.card ↥(outside x))) := by
  obtain ⟨hL,hj,hroom,_⟩ := sizes _ _ _ hn hk
  obtain ⟨p,hp,ha⟩ := amplify_five hs hL hk (by omega) hm
  have hcut := mt (mix_from_boundary p hL hk hp) hfail
  push Not at hcut
  obtain ⟨E,hd,hb⟩ := hcut
  have he : 0 < E.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hb
    exact hb.not_ge (boundary_nonneg _ _)
  obtain ⟨x,σ,ν,hn',hd',hu⟩ := seven_from_cut hs hns hn hk p ha E he hd hb.le
  refine ⟨x,_,σ,ν,hn',hd',fun h => lt_of_not_ge ?_⟩
  exact fun hge => size_contradiction S W j C x hL hj ht _ hge (hu h)

end Five

end

-- PropositionFive.lean
section

/-!
# Proposition 5. Extend a mixing law by one point

We use the seven-point bound of Lemma 4 as an explicit hypothesis.
The extension itself does not require the group to be 9-transitive.
-/
namespace WordBall
open Five Sixteen Finset LowDegree
universe u
variable {N₀ C W k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)}

set_option exponentiation.threshold 512 in
theorem extend_mixing_of_four (h4 : SevenPointBound.{u} N₀ C)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : max (2*N₀) ⌈Real.exp 100000000⌉₊ ≤ Fintype.card V)
    (hk : 6 ≤ k) (hu : (k:ℝ) ≤ Real.log (Fintype.card V)^3)
    (ht : (k:ℝ)+((C+1:ℕ):ℝ)*Real.log (Fintype.card V) ≤ exponent S W)
    (hm : Mix S W k) (hns : NoSmall S (2*W)) :
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+6 := ⟨k-6,by omega⟩
  by_contra hfail
  obtain ⟨x,E,σ,ν,hx,hrel,hlow⟩ := failure_to_seven hs hns hn hu ht hm hfail
  obtain ⟨h,hh⟩ := h4 hx E σ ν hrel
  exact (hlow h).not_ge hh

theorem one_more_of_four (h4 : SevenPointBound.{u} N₀ C) :
    OneMorePoint.{u} (max (2*N₀) ⌈Real.exp 100000000⌉₊) (C+1) := by
  intro X _ _ P hs _ _ hn R l _ hl hu ht hm hns
  exact extend_mixing_of_four h4 hs hn hl hu ht hm hns

/-- The cardinality assumption in the manuscript, written before taking logs. -/
theorem exponent_from_size (hn : 2 ≤ Fintype.card V) {t : ℝ}
    (h : (Fintype.card V:ℝ)^t ≤ (ball S W).card) : t ≤ exponent S W := by
  have hp : (1:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  have hn' : 0 < (Fintype.card V:ℝ) := zero_lt_one.trans hp
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hn' t) h
  rw [Real.log_rpow hn'] at hl
  exact (le_div_iff₀ (Real.log_pos hp)).mpr hl

set_option exponentiation.threshold 512 in
theorem proposition_five_of_four (h4 : SevenPointBound.{u} N₀ C)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : max (2*N₀) ⌈Real.exp 100000000⌉₊ ≤ Fintype.card V)
    (hk : 6 ≤ k) (hu : (k:ℝ) ≤ Real.log (Fintype.card V)^3)
    (hm : Mix S W k)
    (hsize : (Fintype.card V:ℝ)^((k:ℝ)+((C+1:ℕ):ℝ)*Real.log (Fintype.card V)) ≤
      (ball S W).card) :
    (∃ a ∈ ball S (4*W), a ≠ 1 ∧ 100*a.support.card ≤ 51*Fintype.card V) ∨
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1) := by
  by_cases hns : NoSmall S (2*W)
  · have hn' : 2 ≤ Fintype.card V := by
      have he := Nat.ceil_le.mp (max_le_iff.mp hn).2
      exact_mod_cast (show (2:ℝ) ≤ Fintype.card V by
        linarith only [he,Real.add_one_le_exp 100000000])
    exact Or.inr (extend_mixing_of_four h4 hs hn hk hu (exponent_from_size hn' hsize) hm hns)
  · left
    unfold NoSmall at hns
    push Not at hns
    obtain ⟨a,ha,hne,hc⟩ := hns
    rw [show 4*W = 2*(2*W) by omega]
    refine ⟨a,ha,hne,?_⟩
    rwa [show a.support = univ.filter (fun x => a x ≠ x) by ext; simp]

end WordBall

end

-- DirectNums.lean
section

/-!
# The numerical one-point estimate for long prefixes

In the range k ≥ 32000 log n the contraction from averaging over a
larger set of labels already gives a negligible exceptional mass.
The support hypothesis alone allows us to take F = ⌊n/2⌋.
-/
namespace Five
open Real WordBall

private lemma direct_rate {n m i F : ℕ} {T : ℝ}
    (hn : (1000:ℝ) ≤ n) (hi : 100*(i:ℝ) ≤ n)
    (hF : 2*(F:ℝ) ≤ n) (hm : (m:ℝ) ≤ T-1) :
    (((F-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1) + (n:ℝ)^((m:ℝ)-T) + 1/10 ≤ (9/10:ℝ)^2 := by
  have hin : i ≤ n := Nat.cast_le.mp (show (i:ℝ) ≤ n by linarith only [hn,hi])
  have hfrac : (((F-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1) ≤ 3/5 := by
    rw [Nat.cast_sub hin]
    apply (div_le_iff₀ (by linarith only [hn,hi] : 0 < (n:ℝ)-i-1)).mpr
    have hle : ((F-i:ℕ):ℝ) ≤ F := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [hle,hF,hi,hn]
  have hpow : (n:ℝ)^((m:ℝ)-T) ≤ 1/100 := by
    calc
      _ ≤ (n:ℝ)^(-1:ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith only [hn]) (by linarith only [hm])
      _ ≤ 1/100 := by
        rw [rpow_neg_one,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn])
  linarith only [hfrac,hpow]

private lemma direct_variance {n m i k F : ℕ} {T : ℝ}
    (hn : (1000:ℝ) ≤ n) (hL : 100000000 ≤ log n)
    (hk : 32000*log n ≤ k) (hF : 2*(F:ℝ) ≤ n)
    (hm : (m:ℝ) ≤ T-1) (hmp : 0 < m) (hd : m ≤ 4*(k-2*1+1))
    (hgap : 32000*log n ≤ ((m-i:ℕ):ℝ)) :
    (max (2*exp (-10*(k:ℝ))) (LayerNorm.beta m i (k-2)))^2 *
      ((F:ℝ)+(n:ℝ)^((1:ℝ)+m-T)) ≤ exp (-3*log n)*(1/10)^2 := by
  have hn' : 0 < n := Nat.cast_pos.mp (show (0:ℝ) < n by linarith only [hn])
  have hpow : (n:ℝ)^((1:ℝ)+m-T) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le (by linarith only [hn] : (1:ℝ) ≤ n)
      (show 1+(m:ℝ)-T ≤ 0 by linarith only [hm])).trans_eq (rpow_zero _)
  have he := BallBounds.error_sq n m i k 1 (log n) hn' (by linarith only [hL])
    (by linarith only [hk,hL]) hmp hd hgap (by push_cast; linarith only [hL])
  rw [pow_one] at he
  refine (mul_le_mul_of_nonneg_left
    (show (F:ℝ)+(n:ℝ)^((1:ℝ)+m-T) ≤ n by linarith only [hpow,hF,hn]) (sq_nonneg _)).trans
    (he.trans ?_)
  have hb : 100 ≤ exp (1997*log n) := by
    linarith only [hL,add_one_le_exp (1997*log n)]
  have h := mul_le_mul_of_nonneg_right hb (exp_pos (-1000*log n + -1000*log n)).le
  rw [← exp_add,show 1997*log n+(-1000*log n + -1000*log n) = -3*log n by ring] at h
  rw [sq,← exp_add]
  linarith only [h]

private lemma direct_tail {n k q : ℕ} (hn : (1000:ℝ) ≤ n) (hk : (k:ℝ) ≤ n)
    (hq : (q:ℝ) ≤ n) (hq' : 100*log n ≤ (q:ℝ)) :
    (k:ℝ)*((q:ℝ)*exp (-3*log n) + (9/10:ℝ)^q*sqrt n) ≤ 1/16 := by
  have hn' : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn]
  have hs : sqrt n ≤ (n:ℝ) := sqrt_le_iff.mpr ⟨hn0.le,by nlinarith only [hn']⟩
  have hpow : (9/10:ℝ)^q ≤ exp (-3*log n) := by
    calc
      _ ≤ exp (-1/10)^q := pow_le_pow_left₀ (by norm_num)
        (by linarith only [add_one_le_exp (-1/10)]) _
      _ ≤ _ := by
        rw [← exp_nat_mul, exp_le_exp]
        linarith only [hq',log_nonneg hn']
  calc
    _ ≤ (n:ℝ)*((n:ℝ)*exp (-3*log n) + exp (-3*log n)*n) := by gcongr
    _ = 2*exp (log n + log n + -3*log n) := by
      rw [exp_add,exp_add,exp_log hn0]
      ring
    _ ≤ 1/16 := by
      rw [show log n + log n + -3*log n = -log n by ring,exp_neg,exp_log hn0,
        ← div_eq_mul_inv,div_le_iff₀ hn0]
      linarith only [hn]

theorem direct_nums (n k i : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hk : 32000*Real.log n ≤ k) (hk' : (k:ℝ) ≤ Real.log n ^ 3)
    (hT : (k:ℝ) + 33000*Real.log n ≤ T) (hi : i < k+1) :
    let L := Real.log n
    let m := k + ⌈32000*L⌉₊
    let F := n/2
    let q := ⌈100*L⌉₊
    (m:ℝ) ≤ 49/100*(n:ℝ) ∧
      ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
        (((F-i : ℕ) : ℝ) + 1) / (((n - i : ℕ) : ℝ) - 1) + (n : ℝ)^((m : ℝ) - T) +
          δ ≤ r^2 ∧
        (max (2*Real.exp (-10*(k:ℝ))) (LayerNorm.beta m i (k-2)))^2 *
          ((F:ℝ)+(n:ℝ)^((1:ℝ)+m-T)) ≤ p*δ^2 ∧
        ((k+1:ℕ):ℝ)*((q:ℝ)*p + r^q*Real.sqrt n) ≤ 1/16 := by
  intro L m F q
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; norm_num at hL)
  have hn : (1000:ℝ) ≤ n := by
    linarith only [hL,log_le_sub_one_of_pos (Nat.cast_pos.mpr hn0 : (0:ℝ) < n)]
  have hn' : (1:ℝ) ≤ n := by linarith only [hn]
  have h₀ : 0 < L := by unfold L; linarith only [hL]
  have hl : 5*L^4 ≤ (n:ℝ) :=
    (Sixteen.threshold n hL).2.1.trans
      ((rpow_le_rpow_of_exponent_le hn' (by norm_num : (1:ℝ)/10000 ≤ 1)).trans_eq
        (rpow_one _))
  have hk₁ : 100*(k:ℝ) ≤ n := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hL] : 20 ≤ log n)
      (pow_pos h₀ 3).le
    unfold L at h hl
    linarith only [hk',h,hl]
  have hi₁ : 100*(i:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : i ≤ k)) (by norm_num : (0:ℝ) ≤ 100)).trans hk₁
  have hk₀ : 2 ≤ k := Nat.ofNat_le_cast.mp (show (2:ℝ) ≤ k by linarith only [hL,hk])
  have hF : 2*(F:ℝ) ≤ n := by exact_mod_cast (show 2*F ≤ n by unfold F; omega)
  have hmk : m ≤ k+k := Nat.add_le_add_left (Nat.ceil_le.mpr hk) _
  have hm : (m:ℝ) ≤ T-1 := by
    unfold m L
    rw [Nat.cast_add]
    linarith only [hT,hL,Nat.ceil_lt_add_one (show 0 ≤ 32000*log n by linarith only [hL])]
  have hgap : 32000*log n ≤ ((m-i:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold m L; omega))
  have hmk' : (m:ℝ) ≤ k+(k:ℝ) := by exact_mod_cast hmk
  refine ⟨by linarith only [hmk',hk₁,hn],exp (-3*log n),1/10,9/10,by norm_num,by norm_num,
    direct_rate hn hi₁ hF hm,direct_variance hn hL hk hF hm ?_ ?_ hgap,?_⟩
  · unfold m
    omega
  · omega
  · apply direct_tail hn _ _ (Nat.le_ceil _)
    · push_cast
      linarith only [hk₁,hn]
    · linarith only [hk₁,hk,hL,Nat.ceil_lt_add_one
        (show 0 ≤ 100*log n by linarith only [hL])]

end Five


end

-- DirectStep.lean
section

/-! A direct extension for long prefixes using the one-point estimate.
The original mixing law supplies the symmetric accurate law. The only
fixed-point bound needed here follows from the small-support hypothesis. -/
namespace Five
open Finset WordBall LowDegree Law Law.Prob BoundaryDecay StepBridge Sixteen

set_option exponentiation.threshold 512 in
private lemma direct_radius (W k : ℕ) (L : ℝ) (hL : 100000000 ≤ L)
    (hk : (k:ℝ) ≤ L^3) :
    2*((k+1)*(⌈100*L⌉₊*(W+100*k*W))) ≤ ⌊(W:ℝ)*L^8⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hl : 0 < L := zero_lt_one.trans_le hp
  have hq : (⌈100*L⌉₊:ℝ) ≤ 101*L :=
    (Nat.ceil_lt_add_one (show 0 ≤ 100*L by positivity)).le.trans (by linarith only [hp])
  have h₃ := one_le_pow₀ hp (n:=3)
  have hk' : (k:ℝ)+1 ≤ 2*L^3 := by linarith only [hk,h₃]
  have hw : (W:ℝ)+100*(k:ℝ)*W ≤ 101*L^3*W := by
    rw [show (W:ℝ)+100*(k:ℝ)*W = (1+100*(k:ℝ))*W by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk,h₃]) (Nat.cast_nonneg W)
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 2*((2*L^3)*((101*L)*(101*L^3*(W:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hk'
        (mul_le_mul hq hw (by positivity) (by positivity))
        (by positivity) (by positivity)) (by norm_num)
    _ = (W:ℝ)*(40804*L^7) := by ring
    _ ≤ (W:ℝ)*(L*L^7) := by
      have h : 40804 ≤ L := by linarith only [hL]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity))
        (Nat.cast_nonneg W)
    _ = (W:ℝ)*L^8 := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W k : ℕ}

private lemma half_cap (hns : NoSmall S (2*W)) :
    ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ Fintype.card V / 2 := by
  intro g hg hne
  have hm := hns g (ball_mono (by omega : 2*W ≤ 2*(2*W)) hg) hne
  have he := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => g x = x)
  rw [card_univ] at he
  change 51 * Fintype.card V < 100 * (univ.filter (fun x => ¬ g x = x)).card at hm
  unfold fixed
  omega

set_option exponentiation.threshold 512 in
theorem direct_step (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : 32000*Real.log (Fintype.card V) ≤ k)
    (hk' : (k:ℝ) ≤ Real.log (Fintype.card V)^3)
    (hT : (k:ℝ)+33000*Real.log (Fintype.card V) ≤ exponent S W)
    (h : Mix S W k) (hns : NoSmall S (2*W)) :
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^8⌋₊ (k+1) := by
  let L := Real.log (Fintype.card V)
  let m := k + ⌈32000*L⌉₊
  let q := ⌈100*L⌉₊
  have hk₆ : 6 ≤ k := by
    exact_mod_cast (show (6:ℝ) ≤ k by linarith only [hL,hk])
  have hkm : k+1 ≤ m := by
    have hu : 1 ≤ ⌈32000*L⌉₊ := by
      exact_mod_cast (show (1:ℝ) ≤ 32000*L by unfold L; linarith only [hL]).trans
        (Nat.le_ceil (32000*L))
    unfold m
    omega
  have hm : (m:ℝ) ≤ 49/100*(Fintype.card V:ℝ) :=
    (direct_nums _ k k _ hL hk hk' hT (Nat.lt_succ_self _)).1
  have hmn : m ≤ Fintype.card V :=
    Nat.cast_le.mp (show (m:ℝ) ≤ Fintype.card V by
      linarith only [hm,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)])
  have hkn : k ≤ Fintype.card V := (Nat.le_succ k).trans (hkm.trans hmn)
  obtain ⟨σ,hσ,hinv,ha⟩ := bootstrap_mix hs hL hk₆ hkn h
  have hg : Ten.Good (chunk S W σ q) (k+1) (1/16) := by
    refine Ten.budget hs (half_cap hns) hkm hm (by omega) hkn hinv ha ?_
    intro i hi
    exact (direct_nums _ k i _ hL hk hk' hT hi).2
  obtain ⟨p,hp,herr⟩ := hg.every (hkm.trans hmn) (by norm_num) (Ten.length_bound hσ W q)
  have he : p.Err (k+1) (1/8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u,hu,hmix⟩ := Ten.mixing hs hp he
  exact ⟨u,fun g hg' => ball_mono (direct_radius W k L hL hk') (hu g hg'),hmix⟩

end Five

end

-- UseFive.lean
section

/-! # Applying the one-point extension to word-ball growth

There are two independent reductions. Lemma 4 suffices for all k.
Alternatively, one only needs to prove the extension for k < 32000 log n.
-/
universe u

namespace Sixteen
open WordBall LowDegree

def ShortExtension (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W k : ℕ, 1 ≤ W → 6 ≤ k → (k:ℝ) ≤ Real.log (Fintype.card V)^3 →
      (k:ℝ) < 32000*Real.log (Fintype.card V) →
      (k:ℝ) + M*Real.log (Fintype.card V) ≤ exponent S W →
      Mix S W k → NoSmall S (2*W) →
      Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1)

end Sixteen

namespace WordBall
open Sixteen Five

set_option exponentiation.threshold 512 in
theorem one_more_of_short {n₀ M : ℕ} (h : ShortExtension.{u} n₀ M) :
    OneMorePoint.{u} (max n₀ ⌈Real.exp 100000000⌉₊) (max M 33000) := by
  intro V _ _ S hs h9 hn hn' W k hw hk hku hT hm hns
  obtain ⟨hn₀,he⟩ := max_le_iff.mp hn'
  have hp : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ Real.log (Fintype.card V) :=
    (Real.le_log_iff_exp_le hp).mpr (Nat.ceil_le.mp he)
  have hl : 0 ≤ Real.log (Fintype.card V) := by linarith only [hL]
  by_cases hshort : (k:ℝ) < 32000*Real.log (Fintype.card V)
  · have hu : (M:ℝ) ≤ (max M 33000 : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
    exact h S hs h9 hn hn₀ W k hw hk hku hshort
      ((add_le_add_right (mul_le_mul_of_nonneg_right hu hl) _).trans hT) hm hns
  · have hu : (33000:ℝ) ≤ (max M 33000 : ℕ) := by
      exact_mod_cast (le_max_right M 33000)
    obtain ⟨p,hsupp,hmix⟩ := direct_step hs hL (le_of_not_gt hshort) hku
      ((add_le_add_right (mul_le_mul_of_nonneg_right hu hl) _).trans hT) hm hns
    have hr : ⌊(W:ℝ)*Real.log (Fintype.card V)^8⌋₊ ≤
        ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hL]) (by decide : 8 ≤ 300)) (Nat.cast_nonneg W))
    exact ⟨p,fun g hg => ball_mono hr (hsupp g hg),hmix⟩

theorem proposition_sixteen_of_short {n₀ M : ℕ} (h : ShortExtension.{u} n₀ M) :
    ∃ H A : ℝ, 0 < H ∧ 0 < A ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
        (R : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ R →
        H*Real.log (Fintype.card V) ≤ exponent S R →
        ∀ g ∈ alternatingGroup V,
          g ∈ ball S ⌊(R:ℝ)*Real.exp
            (A*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)))⌋₊ := by
  exact proposition_sixteen_of_five (one_more_of_short h)

theorem proposition_sixteen_of_four {N₀ C : ℕ} (h4 : SevenPointBound.{u} N₀ C) :
    ∃ H A : ℝ, 0 < H ∧ 0 < A ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
        (R : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ R →
        H*Real.log (Fintype.card V) ≤ exponent S R →
        ∀ g ∈ alternatingGroup V,
          g ∈ ball S ⌊(R:ℝ)*Real.exp
            (A*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)))⌋₊ := by
  exact proposition_sixteen_of_five (one_more_of_four h4)

end WordBall

end

-- LongFive.lean
section

/-! # Symmetric difference and the sharper long-prefix conclusion -/
open Finset LowDegree Law
open scoped symmDiff
namespace Five
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem changeSum_eq_card (E : Finset (Tuple V k)) (g : Equiv.Perm V) :
    changeSum E g = ((E ∆ E.map (onTuple k g).toEmbedding).card : ℝ) := by
  let f := onTuple k g
  let D := E ∆ E.map f.toEmbedding
  have hl (x : Tuple V k) : |bit E x - bit E (f x)| =
      (if f x ∈ D then (1:ℝ) else 0) := by
    have hx : f x ∈ E.map f.toEmbedding ↔ x ∈ E := by
      change f.toEmbedding x ∈ E.map f.toEmbedding ↔ x ∈ E
      simp
    unfold D bit
    simp only [mem_symmDiff,hx]
    by_cases h : x ∈ E <;> by_cases h' : f x ∈ E <;> simp [h,h']
  change (∑ x, |bit E x - bit E (f x)|) = (D.card:ℝ)
  simp_rw [hl]
  rw [Equiv.sum_comp f (fun x => if x ∈ D then (1:ℝ) else 0)]
  simp

theorem boundary_eq (p : Prob V) (E : Finset (Tuple V k)) :
    boundary p E = p.E (fun g => ((E ∆ E.map (onTuple k g).toEmbedding).card : ℝ)) :=
  congrArg p.E (funext (changeSum_eq_card E))

end Five

namespace WordBall
open Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {W k : ℕ} {S : Finset (Equiv.Perm V)}

/-- In this range the proof needs no seven-point separation theorem. -/
theorem proposition_five_long (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : 32000*Real.log (Fintype.card V) ≤ k)
    (hu : (k:ℝ) ≤ Real.log (Fintype.card V)^3) (hm : Mix S W k)
    (hsize : (Fintype.card V:ℝ)^((k:ℝ)+33000*Real.log (Fintype.card V)) ≤
      (ball S W).card) :
    (∃ a ∈ ball S (4*W), a ≠ 1 ∧ 100*a.support.card ≤ 51*Fintype.card V) ∨
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^8⌋₊ (k+1) := by
  by_cases hns : NoSmall S (2*W)
  · exact Or.inr (Five.direct_step hs hL hk hu
      (exponent_from_size (two_le _ hL) hsize) hm hns)
  · left
    unfold NoSmall at hns
    push Not at hns
    obtain ⟨a,ha,hne,hc⟩ := hns
    rw [show 4*W = 2*(2*W) by omega]
    refine ⟨a,ha,hne,?_⟩
    rwa [show a.support = univ.filter (fun x => a x ≠ x) by ext; simp]

end WordBall

end

-- Decode.lean
section

namespace Five
open Finset WordBall LowDegree Law

variable {V : Type*} [Fintype V] [DecidableEq V]

def mistakes (g : Equiv.Perm V) (d : V → V) : ℕ :=
  (univ.filter (fun y => d y ≠ g⁻¹ y)).card

/-- Decode the inverse permutation from the predicted labels. Each mistake
comes from an exceptional point or an incorrect prediction. -/
theorem decode_counts {m : ℕ} {Z : Type*} [DecidableEq Z]
    (P : Fin m → V) (F : V → Z) (A : (Fin m → V) → V → Z) (U : Finset V)
    (hinj : Set.InjOn F {x | x ∉ U}) :
    ∃ d : (Fin m → V) → V → V, ∀ g : Equiv.Perm V,
      mistakes g (d (g ∘ P)) ≤
        U.card + (univ.filter (fun x => F x ≠ A (g ∘ P) (g x))).card := by
  classical
  let decode (y : V) (z : Z) : V :=
    if h : ∃ x, x ∉ U ∧ F x = z then h.choose else y
  have hdecode (y x : V) (hx : x ∉ U) : decode y (F x) = x := by
    have h : ∃ t, t ∉ U ∧ F t = F x := ⟨x, hx, rfl⟩
    unfold decode
    rw [dif_pos h]
    exact hinj h.choose_spec.1 hx h.choose_spec.2
  refine ⟨fun Q y => decode y (A Q y), ?_⟩
  intro g
  unfold mistakes
  refine le_trans ?_ (card_union_le U (univ.filter (fun x => F x ≠ A (g ∘ P) (g x))))
  refine card_le_card_of_injOn g.symm ?_ g.symm.injective.injOn
  intro y hy
  apply mem_union.mpr
  by_cases hx : g.symm y ∈ U
  · exact Or.inl hx
  refine Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  intro h
  rw [g.apply_symm_apply] at h
  apply (mem_filter.mp hy).2
  change decode y (A (g ∘ P) y) = g.symm y
  rw [← h]
  exact hdecode y (g.symm y) hx

end Five


end

-- CountLabels.lean
section

/-! # Counting permutations from approximate recovery on points

If knowing the images of m labels lets us predict the inverse permutation
with expected Hamming error at most N/10, then at least half the mass is
carried by at most N^m permutations. This uses only separation.
-/
namespace Five
open Finset Law
variable {V : Type*} [Fintype V] [DecidableEq V] {ν : Prob V} {m : ℕ}

theorem unique_recovery (hs : Separated ν) {g h : Equiv.Perm V}
    (hg : ν.w g ≠ 0) (hh : ν.w h ≠ 0) (d : V → V)
    (hg' : 5 * mistakes g d ≤ Fintype.card V)
    (hh' : 5 * mistakes h d ≤ Fintype.card V) : g = h := by
  by_contra hne
  have ha := hs g h hg hh hne
  have hc : (univ.filter (fun x => ¬ g x = h x)).card ≤ mistakes g d + mistakes h d := by
    unfold mistakes
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn g ?_ g.injective.injOn
    intro x hx
    apply mem_union.mpr
    by_cases hx' : d (g x) = g⁻¹ (g x)
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro hd
      have he : h.symm (g x) = x := hd.symm.trans (hx'.trans (g.symm_apply_apply x))
      exact (mem_filter.mp hx).2 ((h.apply_symm_apply (g x)).symm.trans (congrArg h he))
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hx'⟩)
  have hu := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => g x = h x)
  rw [card_univ] at hu
  omega

private theorem half_recovered (hn : 0 < Fintype.card V) (e : Equiv.Perm V → ℕ)
    (he : ν.E (fun g => (e g:ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    1/2 ≤ ∑ g ∈ univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V), ν.w g := by
  let n := Fintype.card V
  have h (g : Equiv.Perm V) :
      ν.w g * (n:ℝ) ≤ (if ν.w g ≠ 0 ∧ 5 * e g ≤ n then ν.w g else 0) * (n:ℝ) +
        5 * (ν.w g * (e g:ℝ)) := by
    split
    · exact le_add_of_nonneg_right (by have := ν.nonneg g; positivity)
    · rename_i h
      by_cases hz : ν.w g = 0
      · simp [hz]
      have hb : (n:ℝ) ≤ 5 * (e g:ℝ) := by
        exact_mod_cast (le_of_not_ge (fun h' => h ⟨hz,h'⟩))
      linarith only [mul_le_mul_of_nonneg_left hb (ν.nonneg g)]
  have hu := sum_le_sum (s := univ) fun g _ => h g
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,ν.total,one_mul,← sum_filter] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < Fintype.card V)
  unfold Prob.E at he
  unfold n at hu
  linarith only [hu,he]

theorem count_labels (hn : 0 < Fintype.card V) (hs : Separated ν) (P : Fin m → V)
    (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    ∃ g, 1/2 ≤ (Fintype.card V:ℝ)^m * ν.w g := by
  let e := fun g : Equiv.Perm V => mistakes g (d (g ∘ P))
  let G := univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V)
  have hc : G.card ≤ (univ : Finset (Fin m → V)).card := by
    refine card_le_card_of_injOn (fun g : Equiv.Perm V => g ∘ P) (fun _ _ => mem_univ _) ?_
    intro g hg h hh hEq
    obtain ⟨hg₀,hg'⟩ := (mem_filter.mp hg).2
    obtain ⟨hh₀,hh'⟩ := (mem_filter.mp hh).2
    apply unique_recovery hs hg₀ hh₀ (d (g ∘ P)) hg'
    change g ∘ P = h ∘ P at hEq
    rw [hEq]
    exact hh'
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hc
  obtain ⟨g,_,hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm V)) ν.w univ_nonempty
  refine ⟨g,(half_recovered hn e he).trans ?_⟩
  calc
    (∑ h ∈ G, ν.w h) ≤ ∑ _h ∈ G, ν.w g := sum_le_sum fun h _ => hmax h (mem_univ h)
    _ = G.card * ν.w g := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (ν.nonneg g)

theorem large_atom {C : ℕ} (hn : 2 ≤ Fintype.card V)
    (hm : (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hs : Separated ν) (P : Fin m → V) (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    ∃ g, (Fintype.card V:ℝ)^(-(C:ℝ)*Real.log (Fintype.card V)) ≤ ν.w g := by
  obtain ⟨g,hg⟩ := count_labels (by omega) hs P d he
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : (0:ℝ) < Fintype.card V := by linarith only [hn']
  refine ⟨g,le_of_mul_le_mul_left (le_trans ?_ hg) (pow_pos hp m)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_add hp]
  calc
    _ ≤ (Fintype.card V:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hn']) (by linarith only [hm])
    _ ≤ _ := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn'

end Five

end

-- PredictLabels.lean
section

/-! # The last averaging step in the seven-point argument

Use a single choice of labels and count vectors. Only the expected number
of incorrect vectors matters, with no independence required between points.
-/
namespace Five
open Finset WordBall LowDegree Law
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {ν : Prob V} {m s C : ℕ}

def errors (ν : Prob V) (P : Fin m → V) (F : V → Fin s → ℕ)
    (A : (Fin m → V) → V → Fin s → ℕ) : ℝ :=
  ν.E fun g => ((univ.filter (fun x => F x ≠ A (g ∘ P) (g x))).card:ℝ)

/-- The remaining combinatorial construction in the proof of Lemma 4.
The values of F and A can be vectors of arbitrary nonnegative counts. -/
def Predictable (ν : Prob V) (C : ℕ) : Prop :=
  ∃ (m s : ℕ) (P : Fin m → V) (U : Finset V) (F : V → Fin s → ℕ)
      (A : (Fin m → V) → V → Fin s → ℕ),
    (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V) ∧
    Set.InjOn F {x | x ∉ U} ∧
    (U.card:ℝ) + errors ν P F A ≤ (Fintype.card V:ℝ)/10

/-- A mass of at least one half of useful trials and small mean prediction
error are sufficient. The trial weights can be unnormalized above this mass. -/
theorem predictable_of_average {I : Type*} [Fintype I] (w : I → ℝ)
    (P : I → Fin m → V) (U : I → Finset V) (F : I → V → Fin s → ℕ)
    (A : I → (Fin m → V) → V → Fin s → ℕ) (H : Finset I)
    (hn : 0 < Fintype.card V)
    (hm : (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hw : ∀ i, 0 ≤ w i) (hh : 1/2 ≤ ∑ i ∈ H, w i)
    (hs : ∀ i ∈ H, 20*(U i).card ≤ Fintype.card V)
    (hi : ∀ i ∈ H, Set.InjOn (F i) {x | x ∉ U i})
    (he : (∑ i, w i * errors ν (P i) (F i) (A i)) ≤ (Fintype.card V:ℝ)/50) :
    Predictable ν C := by
  let n : ℝ := Fintype.card V
  have hp : 0 < n := Nat.cast_pos.mpr hn
  obtain ⟨i,hix,he'⟩ : ∃ i ∈ H, errors ν (P i) (F i) (A i) ≤ n/20 := by
    by_contra! h
    have hb : 1/2 * (n/20) ≤ ∑ i, w i * errors ν (P i) (F i) (A i) := by
      refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ n/20)).trans ?_
      rw [sum_mul]
      refine (sum_le_sum fun i hix => mul_le_mul_of_nonneg_left (h i hix).le (hw i)).trans ?_
      apply sum_le_sum_of_subset_of_nonneg (subset_univ H)
      intro i _ _
      exact mul_nonneg (hw i) (sum_nonneg fun g _ => mul_nonneg (ν.nonneg g) (Nat.cast_nonneg _))
    change _ ≤ n/50 at he
    linarith only [hp,hb,he]
  have hu : 20*((U i).card:ℝ) ≤ n := by unfold n; exact_mod_cast hs i hix
  refine ⟨m,s,P i,U i,F i,A i,hm,hi i hix,?_⟩
  change _ ≤ n/10
  linarith only [hu,he']

theorem atom_of_predictable (hn : 2 ≤ Fintype.card V)
    (hs : Separated ν) (h : Predictable ν C) :
    ∃ g, (Fintype.card V:ℝ)^(-(C:ℝ)*Real.log (Fintype.card V)) ≤ ν.w g := by
  obtain ⟨m,s,P,U,F,A,hm,hi,he⟩ := h
  obtain ⟨d,hd⟩ := decode_counts P F A U hi
  refine large_atom hn hm hs P d (le_trans ?_ he)
  unfold errors
  conv_rhs => lhs; rw [← ν.E_const (U.card:ℝ)]
  unfold Prob.E
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (ν.nonneg g)
  have hle := (Nat.cast_le (α := ℝ)).mpr (hd g)
  rw [Nat.cast_add] at hle
  exact hle

/-- A sufficient hypothesis for the remaining part of Lemma 4. -/
def LabelConstruction (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν → Predictable ν C

theorem seven_of_labels {N₀ C : ℕ} (h : LabelConstruction.{u} N₀ C) :
    SevenPointBound.{u} (max 2 N₀) C := by
  intro X _ _ hn E σ ν hd
  have hs : Separated ν := hd.2.2.2.2.2
  exact atom_of_predictable (max_le_iff.mp hn).1 hs (h (max_le_iff.mp hn).2 E σ ν hd)

end Five

namespace WordBall
open Five
universe u
theorem one_more_of_labels {N₀ C : ℕ} (h : LabelConstruction.{u} N₀ C) :
    Sixteen.OneMorePoint.{u} (max (2*max 2 N₀) ⌈Real.exp 100000000⌉₊) (C+1) :=
  one_more_of_four (seven_of_labels h)

end WordBall

end

-- LabelTrials.lean
section

/-! # Separating points with independent random tests

The set U is fixed here. A single test may use arbitrary auxiliary
randomness. The same list of tests has to distinguish all pairs.
-/
namespace Five
open Finset Law
open scoped Classical
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] {s m C : ℕ}

def trials (w : J → ℝ) (a : Fin s → J) := ∏ i, w (a i)

omit [Fintype J] in
lemma trials_nn (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (a : Fin s → J) : 0 ≤ trials w a :=
  prod_nonneg fun _ _ => hw _

lemma trials_total (w : J → ℝ) (ht : ∑ j, w j = 1) :
    ∑ a : Fin s → J, trials w a = 1 := by
  unfold trials
  rw [← Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => w)]
  simp only [ht,prod_const_one]

omit [Fintype V] [DecidableEq V] in
lemma trials_agree (w : J → ℝ) (f : J → V → ℕ) (x y : V) :
    (∑ a : Fin s → J, if ∀ i, f (a i) x = f (a i) y then trials w a else 0) =
      (∑ j, if f j x = f j y then w j else 0)^s := by
  let b (j : J) := if f j x = f j y then w j else 0
  have hb : (∑ j, if f j x = f j y then w j else 0)^s =
      ∏ _i : Fin s, ∑ j, b j := by
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [hb,Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => b)]
  refine sum_congr rfl fun a _ => ?_
  unfold trials b
  rw [Fintype.prod_ite_zero]
  by_cases ha : ∀ i, f (a i) x = f (a i) y <;> simp only [ha,↓reduceIte]

def separates (U : Finset V) (f : J → V → ℕ) (a : Fin s → J) : Prop :=
  Set.InjOn (fun x i => f (a i) x) {x | x ∉ U}

theorem trials_distinguish (U : Finset V) (w : J → ℝ) (f : J → V → ℕ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (b : ℝ) (hb : 0 ≤ b)
    (hpair : ∀ x ∉ U, ∀ y ∉ U, x ≠ y →
      (∑ j, if f j x = f j y then w j else 0) ≤ b) :
    1 - (Fintype.card V:ℝ)^2 * b^s ≤
      ∑ a ∈ (univ : Finset (Fin s → J)).filter (separates U f), trials w a := by
  let cost (z : V × V) (a : Fin s → J) : ℝ :=
    if z.1 ∉ U ∧ z.2 ∉ U ∧ z.1 ≠ z.2 then
      if ∀ i, f (a i) z.1 = f (a i) z.2 then trials w a else 0
    else 0
  have hc (z : V × V) (a : Fin s → J) : 0 ≤ cost z a := by
    unfold cost
    split_ifs <;> first | exact trials_nn w hw a | exact le_rfl
  have hm (z : V × V) : (∑ a, cost z a) ≤ b^s := by
    by_cases hz : z.1 ∉ U ∧ z.2 ∉ U ∧ z.1 ≠ z.2
    · simp only [cost,if_pos hz]
      rw [trials_agree]
      apply pow_le_pow_left₀ _ (hpair z.1 hz.1 z.2 hz.2.1 hz.2.2)
      exact sum_nonneg fun j _ => by split <;> first | exact hw _ | exact le_rfl
    · simp only [cost,hz,↓reduceIte,sum_const_zero]
      exact pow_nonneg hb _
  have ha (a : Fin s → J) :
      trials w a ≤ (if separates U f a then trials w a else 0) + ∑ z, cost z a := by
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun z _ => hc z a)
    · rename_i h
      unfold separates Set.InjOn at h
      push Not at h
      obtain ⟨x,hx,y,hy,he,hne⟩ := h
      have hxy : x ∉ U ∧ y ∉ U ∧ x ≠ y := ⟨hx,hy,hne⟩
      have he' : ∀ i, f (a i) x = f (a i) y := fun i => congrFun he i
      rw [zero_add]
      refine le_trans ?_ (single_le_sum (f := fun z => cost z a) (fun z _ => hc z a)
        (mem_univ (x,y)))
      unfold cost
      rw [if_pos hxy,if_pos he']
  have h := sum_le_sum (s := univ) fun a _ => ha a
  rw [trials_total w ht,sum_add_distrib,← sum_filter,sum_comm (f := fun a z => cost z a)] at h
  have hsum := sum_le_sum (s := univ) fun z _ => hm z
  rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← sq] at hsum
  linarith only [h,hsum]

theorem logarithmic_trials {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hk : κ ≤ 1)
    (hs : 4*Real.log n ≤ κ*(s:ℝ)) : (n:ℝ)^2*(1-κ)^s ≤ 1/2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have h : (1-κ)^s ≤ Real.exp (-(4*Real.log n)) := by
    refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hk)
      (by linarith only [Real.add_one_le_exp (-κ)] : 1-κ ≤ Real.exp (-κ)) s) ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [hs]
  refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
  rw [Real.exp_neg,show (4:ℝ)*Real.log n = (4:ℕ)*Real.log n by norm_num,
    Real.exp_nat_mul,Real.exp_log hp,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ (n:ℝ)^2 by nlinarith only [hn']) (sq_nonneg (n:ℝ))]

theorem predictable_of_tests {ν : Prob V} (U : Finset V) (w : J → ℝ) (f : J → V → ℕ)
    (P : (Fin s → J) → Fin m → V)
    (A : (Fin s → J) → (Fin m → V) → V → Fin s → ℕ)
    (hn : 2 ≤ Fintype.card V) (hu : 20*U.card ≤ Fintype.card V)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hm : (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (κ : ℝ) (hk : κ ≤ 1) (hs : 4*Real.log (Fintype.card V) ≤ κ*(s:ℝ))
    (hpair : ∀ x ∉ U, ∀ y ∉ U, x ≠ y → (∑ j, if f j x = f j y then w j else 0) ≤ 1-κ)
    (he : (∑ a, trials w a * errors ν (P a) (fun x i => f (a i) x) (A a)) ≤
      (Fintype.card V:ℝ)/50) :
    Predictable ν C := by
  refine predictable_of_average (trials w) P (fun _ => U) (fun a x i => f (a i) x) A
    (univ.filter (separates U f)) (by omega) hm (trials_nn w hw) ?_
      (fun _ _ => hu) (fun _ h => (mem_filter.mp h).2) he
  exact le_trans (by linarith only [logarithmic_trials hn hk hs])
    (trials_distinguish U w f hw ht (1-κ) (sub_nonneg.mpr hk) hpair)

end
end Five

end

-- TrialsToGrowth.lean
section

/-! # From a single random test and count errors to word-ball growth -/
namespace Five
open Finset Law LowDegree
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {m s C : ℕ}

private lemma one_le_difference {a b : ℕ} (h : a ≠ b) : 1 ≤ |(a:ℝ) - b| := by
  rcases lt_or_gt_of_ne h with hl|hl
  · have hh : (a:ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt hl)
    exact le_trans (by linarith only [hh]) (neg_le_abs _)
  · have hh : (b:ℝ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt hl)
    exact le_trans (by linarith only [hh]) (le_abs_self _)

def countError (ν : Prob V) (P : Fin m → V) (F : V → Fin s → ℕ)
    (A : (Fin m → V) → V → Fin s → ℕ) : ℝ :=
  ν.E fun g => ∑ x, ∑ i, |(F x i:ℝ) - A (g ∘ P) (g x) i|

theorem errors_le_countError (ν : Prob V) (P : Fin m → V) (F : V → Fin s → ℕ)
    (A : (Fin m → V) → V → Fin s → ℕ) :
    errors ν P F A ≤ countError ν P F A := by
  unfold errors countError Prob.E
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg g)
  let T := univ.filter (fun x => F x ≠ A (g ∘ P) (g x))
  let c (x : V) (i : Fin s) := |(F x i:ℝ) - A (g ∘ P) (g x) i|
  have hc (x : V) (i : Fin s) : 0 ≤ c x i := abs_nonneg _
  calc
    (T.card:ℝ) = ∑ _x ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ T, ∑ i, c x i := by
      refine sum_le_sum fun x hx => ?_
      have he : ∃ i, F x i ≠ A (g ∘ P) (g x) i := by
        by_contra! h
        exact (mem_filter.mp hx).2 (funext h)
      obtain ⟨i,hi⟩ := he
      exact (one_le_difference hi).trans
        (single_le_sum (f := c x) (fun j _ => hc x j) (mem_univ i))
    _ ≤ ∑ x, ∑ i, c x i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => sum_nonneg fun i _ => hc x i)

/-- For fixed U, one random test f must separate each pair outside U.
On independent trials the counts can be estimated in total absolute error
using the images of m labels. Their indices may repeat. -/
def HasTests (ν : Prob V) (C : ℕ) : Prop :=
  ∃ (t s m : ℕ) (U : Finset V) (w : Fin t → ℝ) (f : Fin t → V → ℕ)
      (P : (Fin s → Fin t) → Fin m → V)
      (A : (Fin s → Fin t) → (Fin m → V) → V → Fin s → ℕ) (κ : ℝ),
    20*U.card ≤ Fintype.card V ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V) ∧
    κ ≤ 1 ∧ 4*Real.log (Fintype.card V) ≤ κ*(s:ℝ) ∧
    (∀ x ∉ U, ∀ y ∉ U, x ≠ y → (∑ j, if f j x = f j y then w j else 0) ≤ 1-κ) ∧
    (∑ a, trials w a * countError ν (P a) (fun x i => f (a i) x) (A a)) ≤
      (Fintype.card V:ℝ)/50

theorem predictable_of_count_tests {ν : Prob V} (hn : 2 ≤ Fintype.card V)
    (h : HasTests ν C) : Predictable ν C := by
  obtain ⟨t,s,m,U,w,f,P,A,κ,hu,hw,ht,hm,hk,hs,hpair,he⟩ := h
  refine predictable_of_tests U w f P A hn hu hw ht hm κ hk hs hpair (le_trans ?_ he)
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (errors_le_countError _ _ _ _)
    (trials_nn w hw a)

def TestConstruction (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν → HasTests ν C

theorem seven_of_tests {N₀ C : ℕ} (h : TestConstruction.{u} N₀ C) :
    SevenPointBound.{u} (max 2 N₀) C := by
  intro X _ _ hn E σ ν hd
  obtain ⟨hn',hn₀⟩ := max_le_iff.mp hn
  exact atom_of_predictable hn' hd.2.2.2.2.2
    (predictable_of_count_tests hn' (h hn₀ E σ ν hd))

end Five

namespace WordBall
open Five Sixteen
universe u
theorem proposition_sixteen_of_tests {N₀ C : ℕ} (h : TestConstruction.{u} N₀ C) :
    ∃ H A : ℝ, 0 < H ∧ 0 < A ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
        (R : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ R →
        H*Real.log (Fintype.card V) ≤ exponent S R →
        ∀ g ∈ alternatingGroup V,
          g ∈ ball S ⌊(R:ℝ)*Real.exp
            (A*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)))⌋₊ := by
  exact proposition_sixteen_of_four (seven_of_tests h)

end WordBall


end

-- DiameterStatements.lean
section

/-! # The claims in terms of Mathlib alone

These two propositions are elaborated independently of any project file.
`CheckedStatements` supplies the proof terms after importing the development.
The graph formulation uses generators in the subgroup. The list formulation
allows generators in the full symmetric group and specifies their closure.
-/

namespace DiameterSpecification

def graph : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).Connected ∧
      ((SimpleGraph.mulCayley S).diam : ℝ) ≤
        Real.exp (C * Real.log n * Real.log (Real.log n))

def words : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Finset (Equiv.Perm (Fin n)),
      Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
    ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
      (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      (w.length : ℝ) ≤ Real.exp (C * Real.log n * Real.log (Real.log n)) ∧
      w.prod = g

end DiameterSpecification



end

-- SmallBallWords.lean
section

/-! # Independent words and predictable rotations -/
namespace Twenty
open Finset Five
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ}

def extend (q : Fin j → A) (a : A) : Fin (j+1) → A :=
  Fin.snoc (α := fun _ => A) q a

def Predictable (Y : A → E) (X : ∀ j : ℕ, (Fin j → A) → E) (m : ℕ) : Prop :=
  ∀ j, j < m → ∀ q : Fin j → A,
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ a, X (j+1) (extend q a) = X j q + O (Y a)

omit [Fintype A] in
theorem weight_extend (w : A → ℝ) (q : Fin j → A) (a : A) :
    trials w (extend q a) = trials w q * w a := by
  unfold trials extend
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

theorem condition_last (w : A → ℝ) (f : (Fin (j+1) → A) → ℝ) :
    (∑ q, trials w q * f q) =
      ∑ q : Fin j → A, trials w q * ∑ a, w a * f (extend q a) := by
  let e := Fin.snocEquiv (fun _ : Fin (j+1) => A)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change trials w (extend q a) * f (extend q a) = _
  rw [weight_extend,mul_assoc]

end Twenty

end
