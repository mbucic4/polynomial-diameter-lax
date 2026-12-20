import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch037
import Lax998107Proofs.DiameterBatch023
import Lax998107Proofs.DiameterBatch036
import Mathlib.Data.Nat.Choose.Bounds
import Lax998107Proofs.DiameterBatch019
import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch024

namespace Lax998107Proofs

-- HexPrefixScore.lean
section

/-! # A single scalar inequality for the product estimate

A path from the input to y via x has mass p x times R x y.
Charge its own contribution to the product of the two logarithmic
losses, and charge all other paths to off-diagonal coincidences.
No truncation of the matrix or of the input is needed.
-/
namespace HexPrefix
open Real Finset
noncomputable section

def excess (n t : ℝ) := max 0 (log (n*t))
def phi (n t : ℝ) := t * excess n t
def loss {X : Type*} [Fintype X] (n : ℝ) (p : X → ℝ) := ∑ x, phi n (p x)

variable {n p r t u : ℝ}

lemma excess_nonneg (n t : ℝ) : 0 ≤ excess n t := le_max_left _ _

lemma excess_le (hn : 1 < n) (ht : 0 ≤ t) (hu : t ≤ 1) : excess n t ≤ log n := by
  apply max_le (log_pos hn).le
  rcases ht.eq_or_lt with he|he
  · rw [← he,mul_zero,log_zero]; exact (log_pos hn).le
  exact log_le_log (by have := zero_lt_one.trans hn; positivity)
    (mul_le_of_le_one_right (zero_lt_one.trans hn).le hu)

theorem excess_mul (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    excess n (p*r) ≤ excess n p * excess n r / log n := by
  have hL := log_pos hn
  have h₀ := zero_lt_one.trans hn
  have hnn := div_nonneg (mul_nonneg (excess_nonneg n p) (excess_nonneg n r)) hL.le
  apply max_le hnn
  rcases (mul_nonneg hp hr).eq_or_lt with he|he
  · rwa [← he,mul_zero,log_zero]
  have ha := pos_of_mul_pos_left he hr
  have hb := pos_of_mul_pos_right he hp
  have h₁ : log (n*r) ≤ excess n r := le_max_right _ _
  have h₂ : log (n*p) ≤ excess n p := le_max_right _ _
  have h₃ := mul_nonneg (sub_nonneg.mpr (excess_le hn hp hp'))
    (sub_nonneg.mpr (excess_le hn hr hr'))
  rw [log_mul h₀.ne' he.ne',log_mul ha.ne' hb.ne',le_div_iff₀ hL]
  rw [log_mul h₀.ne' hb.ne'] at h₁
  rw [log_mul h₀.ne' ha.ne'] at h₂
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hL.le,mul_le_mul_of_nonneg_left h₂ hL.le]

lemma excess_sum (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    excess n (t+u) ≤ excess n t + n*u := by
  let a := max 1 (n*t)
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ := zero_lt_one.trans_le ha
  have he : log a ≤ excess n t := by
    rcases le_total 1 (n*t) with h|h
    · rw [show a = n*t from max_eq_right h]; exact le_max_right _ _
    · rw [show a = 1 from max_eq_left h,log_one]; exact excess_nonneg _ _
  have hnu := mul_nonneg hn.le hu
  apply max_le (add_nonneg (excess_nonneg _ _) hnu)
  rcases (add_nonneg ht hu).eq_or_lt with h|h
  · rw [← h,mul_zero,log_zero]; exact add_nonneg (excess_nonneg _ _) hnu
  have h₁ : n*(t+u) ≤ a + n*u := by
    rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl
  refine (log_le_log (mul_pos hn h) h₁).trans ?_
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < (a+n*u)/a)
  rw [log_div (by positivity) ha₀.ne',add_div,div_self ha₀.ne'] at h₂
  linarith only [h₂,he,div_le_self hnu ha]

lemma charge (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : 0 ≤ u) :
    p*r*excess n (p*r+u) ≤ phi n p * phi n r / log n + n*(p*r)*u := by
  have h := (excess_sum (zero_lt_one.trans hn) (mul_nonneg hp hr) hu).trans
    (add_le_add (excess_mul hn hp hp' hr hr') le_rfl)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hp hr)).trans_eq (by unfold phi; ring)

lemma score_le (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    t * log (n*u) ≤ phi n t + u := by
  rcases ht.eq_or_lt with he|he
  · simpa [phi,← he] using hu
  rcases hu.eq_or_lt with hf|hf
  · rw [← hf,mul_zero,log_zero,mul_zero,add_zero]
    exact mul_nonneg ht (excess_nonneg _ _)
  have h := log_le_sub_one_of_pos (by positivity : 0 < u/t)
  rw [log_div hf.ne' he.ne'] at h
  have ha : log (n*t) ≤ excess n t := le_max_right _ _
  rw [log_mul hn.ne' he.ne'] at ha
  rw [log_mul hn.ne' hf.ne',phi]
  have hb := mul_le_mul_of_nonneg_left h ht
  rw [mul_sub t (u/t),mul_div_cancel₀ _ he.ne'] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left ha ht,ht]

end
end HexPrefix

end

-- HexRotationImpossibility.lean
section

/-! # The small-dimensional obstruction at the parameters of the walk -/
namespace HexRotation
open RotationWord

theorem small_impossible {J E : Type*} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n D d : ℕ} {u h : ℝ}
    (A : RotationWord.Action J E) (w : J → ℝ) (b : RotationWord.Budget n D u)
    (hd : Module.finrank ℝ E ≤ d) (hc : ((128^(d^2):ℕ):ℝ) ≤ u)
    (hx : 1 ≤ (d:ℝ)*h*u) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hj : ∀ a, ‖A.step a‖ ≤ u) (hm : ‖∑ a, w a • A.step a‖ ≤ 1/(D:ℝ)^8)
    (hv : 2/5*((d:ℝ)*h) ≤ ∑ a, w a * ‖A.step a‖^2)
    (h41 : HexRotation.Relations A D (RotationWord.error D)) : False := by
  have he : error D ≤ 1/100 := by
    have h₁ := mul_le_mul_of_nonneg_right b.large (error_nonneg D)
    linarith only [h₁,b.error_small,error_nonneg D]
  have hc' : ((41^(d^2) : ℕ) : ℝ) ≤ u :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_left (by decide : 41 ≤ 128) _)).trans hc
  have hb (v : List J) (hv : v.length ≤ D) : ‖A.shift v‖ ≤ u^3 := by
    refine (short_displacement A hd h41 he b.pos.le hj v hv).trans ?_
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4)
      (error_nonneg D))).trans (b.label_radius hc')
  exact (b.escape hx).not_ge (A.bounded_moment w hw ht hm hv D hb)

end HexRotation

end

-- HexRotationInvariant.lean
section

/-! # A common almost fixed space and almost invariance

Use the subspace obtained by rounding the product over a selected
list. At the stopping point it is nearly fixed by each average up
to the next length. Conjugation then controls the image of the
subspace under each letter. -/
namespace HexRotation
open RotationWord Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : I → End ℝ E} {d : ℕ} {ε δ : ℝ}

lemma chain_fixes (h : ∀ i, Shrinks (F i)) (x : E) (L : List I)
    (hx : ∀ i ∈ L, ‖F i x - x‖ ≤ δ) :
    ‖chain F L x - x‖ ≤ L.length*δ := by
  induction L with
  | nil => simp [chain]
  | cons i L ih =>
    have hb := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    change ‖F i (chain F L x) - x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F i x) _).trans
      (add_le_add ?_ (hx _ List.mem_cons_self))
    rw [← map_sub]
    exact (h i _).trans hb

variable [FiniteDimensional ℝ E]

theorem selected (h : ∀ i, Shrinks (F i)) (he : 0 ≤ ε) (he' : ε ≤ 1/4)
    (depth : I → ℕ) (i₀ : I) (hzero : depth i₀ = 0)
    (hP : ∀ L : List I, ∃ P : Submodule ℝ E, L.length ≤ d+1 →
      ∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε*‖x‖)
    (hfirst : ∀ P : Submodule ℝ E, (∀ x, ‖F i₀ x - P.starProjection x‖ ≤ ε*‖x‖) →
      finrank ℝ P < d) :
    ∃ (L : List I) (P : Submodule ℝ E), L.length ≤ d ∧ finrank ℝ P < d ∧
      (∀ i ∈ L, depth i < L.length) ∧
      (∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε*‖x‖) ∧
      ∀ i, depth i ≤ L.length → ∀ x ∈ P, ‖F i x - x‖ ≤ 8*ε*‖x‖ := by
  choose Q hQ using hP
  have h₀ := hfirst (Q [i₀]) (by
    simpa [chain] using hQ [i₀] (by simp))
  obtain ⟨L,hl,hr,ht,hmin⟩ := pick_list (fun L => finrank ℝ (Q L)) depth i₀ hzero h₀
  have hb := hQ L (by omega)
  refine ⟨L,Q L,hl,hr,ht,hb,?_⟩
  intro i hi x hx
  have hc (y : E) : ‖F i ((Q L).starProjection y) - (Q (i::L)).starProjection y‖ ≤
      2*ε*‖y‖ := by
    have hu := hQ (i::L) (by simp [hl]) y
    change ‖F i (chain F L y) - _‖ ≤ _ at hu
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F i (chain F L y)) _).trans ?_
    rw [← map_sub]
    have hv := h i ((Q L).starProjection y - chain F L y)
    rw [norm_sub_rev ((Q L).starProjection y)] at hv
    linarith only [hv,hu,hb y]
  have hf := fixed_of_rank (by positivity) (by linarith only [he']) hc (hmin i hi) hx
  exact hf.trans_eq (by ring)

theorem chain_invariant {P : Submodule ℝ E} (h : ∀ i, Shrinks (F i)) (V : Rot E)
    (L : List I) (hc : ∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε*‖x‖)
    (hv : ∀ i ∈ L, ∀ x ∈ P, ‖F i (V x) - V x‖ ≤ 8*ε*‖x‖)
    {x : E} (hx : x ∈ P) :
    ‖V x - P.starProjection (V x)‖ ≤ (1+8*(L.length:ℝ))*ε*‖x‖ := by
  have ha := chain_fixes h (V x) L (fun i hi => hv i hi x hx)
  have hb := hc (V x)
  rw [V.norm_map] at hb
  rw [norm_sub_rev] at ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ (chain F L (V x)) _).trans
    (by linarith only [ha,hb])

lemma off_diagonal {P : Submodule ℝ E} (V : Rot E) (he : 0 ≤ ε)
    (h : ∀ y ∈ P, ‖V⁻¹ y - P.starProjection (V⁻¹ y)‖ ≤ ε*‖y‖)
    (x : E) (hx : P.starProjection x = 0) :
    ‖P.starProjection (V x)‖ ≤ ε*‖x‖ := by
  let y := P.starProjection (V x)
  have hy : y ∈ P := by simp [y]
  have ident : ‖y‖^2 = ⟪V⁻¹ y - P.starProjection (V⁻¹ y),x⟫ := by
    rw [inner_sub_left,P.inner_starProjection_left_eq_right,hx,inner_zero_right,sub_zero,
      ← V.inner_map_map,← rot_mul,mul_inv_cancel,rot_one]
    have hxy := P.inner_starProjection_left_eq_right y (V x)
    rw [P.starProjection_eq_self_iff.mpr hy] at hxy
    exact (real_inner_self_eq_norm_sq y).symm.trans hxy.symm
  change ‖y‖ ≤ _
  by_cases hpos : 0 < ‖y‖
  · apply le_of_mul_le_mul_right _ hpos
    rw [← sq,ident,mul_right_comm ε]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)))
  exact (not_lt.mp hpos).trans (mul_nonneg he (norm_nonneg _))

theorem projection_commutator {P : Submodule ℝ E} (V : Rot E) (he : 0 ≤ ε)
    (h : ∀ y ∈ P, ‖V y - P.starProjection (V y)‖ ≤ ε*‖y‖)
    (hi : ∀ y ∈ P, ‖V⁻¹ y - P.starProjection (V⁻¹ y)‖ ≤ ε*‖y‖)
    (x : E) :
    ‖P.starProjection (V x) - V (P.starProjection x)‖ ≤ 3*ε*‖x‖ := by
  have hu := off_diagonal V he hi (x-P.starProjection x) (by
    rw [map_sub,P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),sub_self])
  have hv := P.norm_starProjection_apply_le x
  have hw := h (P.starProjection x) (by simp)
  rw [map_sub,map_sub] at hu
  rw [norm_sub_rev] at hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.starProjection (V (P.starProjection x))) _).trans
    (by linarith only [hu,hw,mul_le_mul_of_nonneg_left hv he,
      mul_le_mul_of_nonneg_left (norm_sub_le x (P.starProjection x)) he])

end HexRotation

end

-- HexRotationMargins.lean
section

/-! # Total error for the center and the selected subspace -/
namespace HexRotation.Scale
noncomputable section
variable {P l : ℕ}

/-- The error when moving an average past all factors, then
comparing its translation to its projection. -/
def cost (P : ℕ) : ℝ :=
  P*(tau P 700 + tau P 1600*(P:ℝ)^6) + (tau P 700 + 10*tau P 1600*(P:ℝ)^5)

lemma cost_nonneg (hp : 100 ≤ P) : 0 ≤ cost P := by
  unfold cost
  have h₁ := positive hp 700
  have h₂ := positive hp 1600
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg P)
    (add_nonneg h₁.le (mul_nonneg h₂.le (by positivity))))
    (add_nonneg h₁.le (mul_nonneg (mul_nonneg (by norm_num) h₂.le) (by positivity)))

lemma cost_bound (hp : 100 ≤ P) :
    cost P ≤ (P:ℝ)^2 * tau P 700 := by
  have h₁ : tau P 1600 * (P:ℝ)^6 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have h₂ : tau P 1600 * (P:ℝ)^5 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have he : 2*(P:ℝ)+11 ≤ (P:ℝ)^2 := by nlinarith only [large hp]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg P),h₂,
    mul_le_mul_of_nonneg_right he (positive hp 700).le]

lemma center_cost (hp : 100 ≤ P) (hl : l ≤ P) :
    (l:ℝ)*(tau P 700 + tau P 1600*(P:ℝ)^6) + (tau P 700 + 10*tau P 1600*(P:ℝ)^5) ≤
      cost P := by
  unfold cost
  have h₁ := positive hp 700
  have h₂ := positive hp 1600
  have he : 0 ≤ tau P 700 + tau P 1600*(P:ℝ)^6 :=
    add_nonneg h₁.le (mul_nonneg h₂.le (by positivity))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) he) le_rfl

lemma image_bound (hp : 100 ≤ P) :
    (P:ℝ) + (P:ℝ)^6 ≤ (P:ℝ)^7 := by
  have h := le_self_pow₀ (one hp) (by decide : 6 ≠ 0)
  rw [pow_succ (P:ℝ) 6]
  linarith only [h,mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤ (P:ℝ)^6),
    show 0 ≤ (P:ℝ)^6 by positivity]

lemma final_center (hp : 100 ≤ P) (hl : l ≤ P) :
    (l:ℝ)*(tau P 700 + cost P) + tau P 1600*(P:ℝ)^7 ≤ tau P 16 := by
  have h₁ : tau P 1600 * (P:ℝ)^7 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have h₂ : (l:ℝ) ≤ (P:ℝ) := by exact_mod_cast hl
  have h₃ : (l:ℝ)*(tau P 700 + cost P) ≤
      (P:ℝ)*(tau P 700 + (P:ℝ)^2*tau P 700) :=
    mul_le_mul h₂ (add_le_add le_rfl (cost_bound hp))
      (add_nonneg (positive hp _).le (cost_nonneg hp)) (Nat.cast_nonneg _)
  have h₄ : (P:ℝ) + (P:ℝ)^3 + 1 ≤ (P:ℝ)^4 := by
    have h := le_self_pow₀ (one hp) (by decide : 3 ≠ 0)
    rw [pow_succ (P:ℝ) 3]
    linarith only [h,large hp,mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤ (P:ℝ)^3)]
  apply le_trans _ (spare hp (r := 4) (k := 700) (j := 16) (by decide))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₄ (positive hp 700).le]

lemma final_commutator (hp : 100 ≤ P) (hl : l ≤ P) :
    3*((1+8*(l:ℝ))*tau P 1600) ≤ tau P 1202 := by
  have hl' : (l:ℝ) ≤ (P:ℝ) := by exact_mod_cast hl
  have he : 3*(1+8*(l:ℝ)) ≤ (P:ℝ)^2 := by nlinarith only [large hp,hl']
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (positive hp _).le).trans (spare hp (by decide))

end
end HexRotation.Scale

end

-- HexRotationOrigin.lean
section

/-! # A product of affine contractions

The image of zero and the linear part suffice to control the entire
product. Move one more factor past each successive letter, charging
the commutation error on a common ball containing all suffixes.
-/
namespace HexRotation
open Module
noncomputable section
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def origin (F : I → End ℝ E) (b : I → E) : List I → E
  | [] => 0
  | i::L => b i + F i (origin F b L)

variable {F : I → End ℝ E} {b : I → E} {δ η M N : ℝ}

lemma origin_norm (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (L : List I) : ‖origin F b L‖ ≤ L.length*M := by
  induction L with
  | nil => simp [origin]
  | cons i L ih =>
    rw [origin,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((L.length:ℝ)*M)]
    exact (norm_add_le _ _).trans (add_le_add (hb i) ((hf i _).trans ih))

theorem affine_fixes (hf : ∀ i, Shrinks (F i)) (L : List I) (x : E)
    (hx : ∀ i ∈ L, ‖b i + F i x - x‖ ≤ η) :
    ‖origin F b L + chain F L x - x‖ ≤ L.length*η := by
  induction L with
  | nil => simp [origin,chain]
  | cons i L ih =>
    have hb := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    change ‖b i + F i (origin F b L) + F i (chain F L x) - x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b i + F i x) _).trans
      (add_le_add ?_ (hx i List.mem_cons_self))
    rw [add_assoc,add_sub_add_left_eq_sub,← map_add,← map_sub]
    exact (hf i _).trans hb

lemma affine_swap (i j : I) (h : Swaps (F i) (F j) δ)
    (hs : ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η) (x : E) :
    ‖b i + F i (b j + F j x) - (b j + F j (b i + F i x))‖ ≤ η + δ*‖x‖ := by
  rw [map_add,map_add,← add_assoc,← add_assoc (b j),add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hs (h x))

theorem origin_swap (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (hm : 0 ≤ M) (hd : 0 ≤ δ) (i : I)
    (hc : ∀ j, Swaps (F i) (F j) δ)
    (hs : ∀ j, ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η)
    (L : List I) (hl : (L.length:ℝ)*M ≤ N) :
    ‖b i + F i (origin F b L) - (origin F b L + chain F L (b i))‖ ≤
      L.length*(η + δ*N) := by
  induction L with
  | nil => simp [origin,chain]
  | cons j L ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hl ⊢
    have hu : (L.length:ℝ)*M ≤ N := by linarith only [hl,hm]
    have hx := (origin_norm hf hb L).trans hu
    rw [add_comm ((L.length:ℝ)*_)]
    change ‖b i + F i (b j + F j (origin F b L)) -
      (b j + F j (origin F b L) + F j (chain F L (b i)))‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (b j + F j (b i + F i (origin F b L))) _).trans (add_le_add ?_ ?_)
    · exact (affine_swap i j (hc j) (hs j) _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hd))
    rw [add_assoc (b j) (F j (origin F b L)),add_sub_add_left_eq_sub,← map_add,← map_sub]
    exact (hf j _).trans (ih hu)

end
end HexRotation

end

-- HexRotationSource.lean
section

/-! # Conjugate averages at one period

Each conjugate is a genuine word, so the power test applies to its
whole period. The selected period need only work for the rotations.
-/
namespace HexRotation
open RotationWord Module Scale
noncomputable section

abbrev Index (J : Type*) (P : ℕ) := {s : List J // s.length ≤ P}

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Source (A : Action J E) (w : List J) (n P m : ℕ) : Prop where
  large : 100 ≤ P
  degree : 2 ≤ n
  size : n ≤ P
  jump : ∀ a, ‖A.step a‖ ≤ (P:ℝ)
  powers : A.PowerBound ((P^4)^10) n (error (P^4))
  commute : ∀ u v : List J, u.length ≤ 4*P → v.length ≤ 4*P →
    gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
    gap (A.rot u*A.rot v) (A.rot v*A.rot u) ≤ tau P 1700
  short : w.length ≤ 2*P
  low : cutoff n ≤ gap (A.rot w) 1
  high : gap (A.rot w) 1 ≤ 1/10
  pos : 1 ≤ m
  period : m ≤ n^2
  rotation : gap (A.rot w ^ m) 1 ≤ tau P 1700

variable (A : Action J E) (w : List J) {n P m : ℕ}

def spun (i : Index J P) := conjugated A w i.val
def rotor (i : Index J P) := A.rot (spun A w i)
def average (m : ℕ) (i : Index J P) := cycle (rotor A w i) m
def translate (m : ℕ) (i : Index J P) := center A (spun A w i) m

namespace Source
variable {A w} (s : Source A w n P m)
include s

lemma len (i : Index J P) : (spun A w i).length ≤ 4*P := by
  rw [spun,conjugated_length]
  have hi := i.property
  have hw := s.short
  omega

lemma valid (i : Index J P) :
    2*((spun A w i).length*m+1) ≤ (P^4)^10 ∧
    (spun A w i).length ≤ 2*(P^4)^3 ∧
    ((spun A w i).length:ℝ)*m*P ≤ (P:ℝ)^5 :=
  permitted s.large s.size (s.len i) s.period

lemma near (i : Index J P) : gap (rotor A w i) 1 ≤ 1/10 := by
  have h := conjugated_gap A w i.val 1
  rw [pow_one,pow_one] at h
  exact h.trans_le s.high

lemma near_power (i : Index J P) : gap ((rotor A w i)^m) 1 ≤ tau P 1650 :=
  (conjugated_gap A w i.val m).trans_le (s.rotation.trans (mono s.large (by decide)))

lemma swap_power (i j : Index J P) {a b : ℕ} (ha : a < m) (hb : b < m) :
    gap ((rotor A w i)^a * (rotor A w j)^b)
      ((rotor A w j)^b * (rotor A w i)^a) ≤ tau P 1650 := by
  refine (commute_powers _ _ a b).trans ?_
  have h := s.commute _ _ (s.len i) (s.len j) (s.near i) (s.near j)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a:ℝ)*b)).trans
    (Scale.commute s.large s.size (ha.le.trans s.period) (hb.le.trans s.period))

lemma contracts (i : Index J P) : Shrinks (average A w m i) := cycle_shrinks _ s.pos

lemma stable (i : Index J P) : Stable (average A w m i) (tau P 1600) :=
  cycle_stable _ s.pos ((s.near_power i).trans (mono s.large (by decide)))

lemma swaps (i j : Index J P) : Swaps (average A w m i) (average A w m j) (tau P 1600) :=
  cycle_swaps _ _ s.pos s.pos (fun _ ha _ hb =>
    (s.swap_power i j ha hb).trans (mono s.large (by decide)))

lemma centers (i : Index J P) : ‖translate A w m i‖ ≤ (P:ℝ)^5 :=
  (center_bound A _ s.pos (Nat.cast_nonneg _) s.jump).trans (s.valid i).2.2

lemma averaged_translation (i : Index J P) :
    ‖average A w m i (translate A w m i)‖ ≤ tau P 700 := by
  have hl : (repeatWord (spun A w i) m).length ≤ (P^4)^10 := by
    rw [repeat_length]
    have ha := (s.valid i).1
    omega
  have hx : gap (A.rot (repeatWord (spun A w i) m)) 1 < cutoff n := by
    rw [show A.rot (repeatWord (spun A w i) m) = (rotor A w i)^m from
      repeat_eval A.letter _ _]
    have he := positive s.large 1600
    linarith only [s.near_power i,separation s.large s.degree s.size,he]
  have h := (A.equation_twenty_eight s.powers hl hx).2
  apply center_small A (spun A w i) s.pos
  linarith only [h,drift s.large,error_nonneg (P^4)]

lemma centers_swap (i j : Index J P) :
    ‖translate A w m i + average A w m i (translate A w m j) -
      (translate A w m j + average A w m j (translate A w m i))‖ ≤ tau P 700 := by
  have hP := s.size.trans (le_self_pow₀ ((by decide : 1 ≤ 100).trans s.large) (by decide : 4 ≠ 0))
  exact (centers_swaps A s.degree hP s.powers _ _ (s.valid i).2.1 (s.valid j).2.1
    (s.near i) (s.near j) s.pos s.period s.pos s.period).trans (drift s.large)

end Source
end
end HexRotation

end

-- HexSparseAbsorb.lean
section

/-! # Absorbing the error of the model on inadmissible columns -/
namespace Hexagon.Sparse

theorem absorb {n r a b E M D B C : ℝ} (hn : 100 ≤ n) (_hr : 0 ≤ r)
    (hu : r+3 ≤ n/10^60) (hm : 0 ≤ M) (hd : 0 ≤ D) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ha : n^2*(a^2+b^2)+n*(2*a*b) ≤ 2*M+2*E)
    (he : E ≤ 61*D + 30/n*C + 60*(r+3)/n*M + 2*B + 20*(r+3)*n*(a^2+b^2)) :
    E ≤ 200*D + 100/n*C + M/10^55 + 4*B := by
  have hn' : 0 < n := by linarith only [hn]
  have hs : 0 ≤ n*(a^2+b^2) := by positivity
  have hl : n^2*(a^2+b^2) ≤ 4*(M+E) := by
    linarith only [ha,mul_nonneg hn'.le (sq_nonneg (a+b)),
      mul_le_mul_of_nonneg_right hn hs,hs]
  have hq : (r+3)*n*(a^2+b^2) ≤ 4*(M+E)/10^60 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu hs]
  have hx : 60*(r+3)/n ≤ 60/10^60 := by
    rw [div_le_iff₀ hn']
    linarith only [hu]
  have ht : 0 ≤ C/n := div_nonneg hc hn'.le
  rw [div_mul_eq_mul_div, mul_div_assoc] at he
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [he,hq,mul_le_mul_of_nonneg_right hx hm,ht,hm,hd,hb]

end Hexagon.Sparse

end

-- HexSparseBad.lean
section

/-! # The model on inadmissible columns

A column has at most two nonzero entries. Charge an inadmissible
column to its repeated coordinate or to an occurrence of a prefix
label in either coordinate. -/
namespace Hexagon.Sparse
open Finset Equiv Law LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

lemma column (x z : V) (a b : ℝ) :
    ∑ i, ∑ j, model a b i j x z ^ 2 ≤ 2*(a^2+b^2) := by
  have he (i j : V) : model a b i j x z = model a b x z i j := by
    simp only [model,eq_comm (a:=i),eq_comm (a:=j),and_comm]
  have hx := act_model a b (model a b x z) x z
  simp only [he,sq]
  rw [← act,hx]
  by_cases h : x = z
  · subst z
    simp [model]
    linarith only [sq_nonneg (a-b)]
  simp [model,h]
  linarith only [sq_nonneg a,sq_nonneg b]

lemma bad_model {r : ℕ} (X : Tuple V r) (a b : ℝ) :
    (∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ)
      else ∑ i, ∑ j, Observe.model a b i j x z ^ 2) ≤
      10*((r:ℝ)+3)*Fintype.card V*(a^2+b^2) := by
  let C := 2*(a^2+b^2)
  have hp : 0 ≤ C := by unfold C; positivity
  let f (x : V) := if x ∈ univ.map X then C else 0
  have hf (x) : 0 ≤ f x := by unfold f; split <;> first | exact hp | exact le_rfl
  have ht : ∑ x, f x = r*C := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_map,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hx (x) (h : x ∈ Set.range X) : f x = C := by
    obtain ⟨i,rfl⟩ := h
    exact if_pos (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  refine le_trans (b := ∑ x, ∑ z, (f x + f z + if z = x then C else 0)) ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
    split
    · split <;> linarith only [hp,hf x,hf z]
    rename_i hh
    refine (column x z a b).trans ?_
    change C ≤ _
    by_cases hz : z = x
    · rw [if_pos hz]
      linarith only [hf x,hf z]
    rw [if_neg hz,add_zero]
    by_cases hy : x ∈ Set.range X
    · rw [hx x hy]
      exact le_add_of_nonneg_right (hf z)
    have hy' : z ∈ Set.range X := by
      by_contra hn
      exact hh ⟨Ne.symm hz,hy,hn⟩
    rw [hx z hy']
    exact le_add_of_nonneg_left (hf x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,ht]
  unfold C
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
      (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (add_nonneg (sq_nonneg a) (sq_nonneg b)))]

end
end Hexagon.Sparse

end

-- HexStartPrice.lean
section

/-! # The total cost of successive spectral steps

A step with k old entries costs a constant times (1 + L/k)^80.
The product is bounded using a single binomial coefficient to
the power 80, even with the integer roundings. -/
namespace Hexagon.Start
open Real
noncomputable section

def rounds (q : ℝ) := ⌈32000*q^2⌉₊

lemma rounds_pos {q : ℝ} (hq : 1 ≤ q) : 1 ≤ rounds q :=
  Nat.ceil_pos.mpr (by
    have : 0 < q := by linarith
    positivity)

lemma rounds_rate {q : ℝ} (hq : 1 ≤ q) :
    let c := 1-(1/(4*q))^2/100
    0 ≤ c ∧ c^(rounds q) ≤ 1/16 := by
  intro c
  have hq0 : 0 < q := by linarith
  have he : c = 1 - 1/(1600*q^2) := by unfold c; ring
  rw [he]
  have hd : 1 ≤ 1600*q^2 := by nlinarith
  have h : 0 ≤ 1-1/(1600*q^2) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd)
  refine ⟨h,?_⟩
  calc
    _ ≤ exp (-(1/(1600*q^2)))^rounds q := by
      apply pow_le_pow_left₀ h
      linarith only [Real.add_one_le_exp (-(1/(1600*q^2)))]
    _ ≤ exp (-20) := by
      rw [← exp_nat_mul,exp_le_exp,mul_neg,mul_one_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
      exact le_trans (by ring_nf; exact le_rfl) (Nat.le_ceil (32000*q^2))
    _ ≤ _ := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 20])

def scale (L : ℝ) (k : ℕ) : ℝ := 1+L/k
def price (C L : ℝ) (k : ℕ) : ℝ := C*(scale L k)^40
def bin (D k : ℕ) : ℝ := Nat.choose (2*D+k) k
def tariff (C : ℝ) (D k : ℕ) : ℝ := k*log (64000*C^2)+80*log (bin D k)

lemma price_ge {C L : ℝ} (hc : 1 ≤ C) (hl : 0 ≤ L) (k : ℕ) : 1 ≤ price C L k := by
  have hm : 1 ≤ scale L k := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hm)

lemma bin_ge (D k : ℕ) : 1 ≤ bin D k := by
  unfold bin
  exact_mod_cast Nat.choose_pos (show k ≤ 2*D+k by omega)

lemma tariff_nonneg {C : ℝ} (hc : 1 ≤ C) (D k : ℕ) : 0 ≤ tariff C D k :=
  add_nonneg (mul_nonneg (by positivity) (log_nonneg (by nlinarith)))
    (mul_nonneg (by norm_num) (log_nonneg (bin_ge D k)))

lemma tariff_step {C L : ℝ} {D k : ℕ} (hc : 1 ≤ C) (hl : 0 ≤ L)
    (hd : L ≤ D) (hk : 1 ≤ k) :
    tariff C D k + log (rounds (price C L k)) ≤ tariff C D (k+1) := by
  let q := price C L k
  have hq : 1 ≤ q := price_ge hc hl _
  have hcp : 0 < C := by linarith
  have hb : 0 < bin D k := zero_lt_one.trans_le (bin_ge _ _)
  have hm : 0 < scale L k := by unfold scale; positivity
  have ht : 0 < (rounds q:ℝ) := Nat.cast_pos.mpr (rounds_pos hq)
  have h₁ : log (rounds q) ≤ log (64000*C^2)+80*log (scale L k) := by
    have hr : (rounds q:ℝ) ≤ 64000*C^2*(scale L k)^80 := by
      refine le_trans (Nat.ceil_lt_add_one (show 0 ≤ 32000*q^2 by positivity)).le ?_
      rw [show 64000*C^2*(scale L k)^80 = 64000*q^2 by unfold q price; ring]
      nlinarith
    have hh := log_le_log ht hr
    rw [log_mul (by positivity) (by positivity),log_pow] at hh
    norm_num at hh
    exact hh
  have h₂ : log (scale L k)+log (bin D k) ≤ log (bin D (k+1)) := by
    rw [← log_mul hm.ne' hb.ne']
    apply log_le_log (by positivity)
    have he : ((2:ℝ)*D+k+1)*bin D k = bin D (k+1)*(k+1:ℝ) := by
      unfold bin
      rw [← Nat.add_assoc]
      exact_mod_cast Nat.add_one_mul_choose_eq (2*D+k) k
    have hkp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (k:ℝ)+1)).mp
    rw [← he,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hb.le
    unfold scale
    have hk0 : 0 < (k:ℝ) := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd hk0.le, mul_le_mul_of_nonneg_left hkp hl]
  unfold tariff
  push_cast
  change (k:ℝ)*_+_+log (rounds q) ≤ _
  linarith only [h₁,h₂]

lemma tariff_end (C : ℝ) (D : ℕ) :
    tariff C D D ≤ (log (64000*C^2)+240)*D := by
  have hl : log (bin D D) ≤ log ((2:ℝ)^(2*D+D)) :=
    log_le_log (zero_lt_one.trans_le (bin_ge _ _))
      (by unfold bin; exact_mod_cast Nat.choose_le_two_pow (2*D+D) D)
  rw [log_pow] at hl
  push_cast at hl
  have hb : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold tariff
  linarith only [hl,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) D)]

end
end Hexagon.Start



end

-- HexStartWalk.lean
section

/-! # A fixed expansion constant on ordered tuples

We keep a lower bound for the boundary of each small set. Iteration
of the lazy walk restores this constant after each increase in degree.
The walk may be asymmetric. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}

def Expands (p : Prob V) (k : ℕ) : Prop :=
  ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
    1/4 * E.card ≤ boundary p E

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

def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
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

theorem iterate_walk (p : Prob V) (hp : p.Supported S R)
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


lemma exit_lower (p : Prob V) (E : Finset (Tuple V k)) :
    (∑ x ∈ E, (1 - move p (bit E) x)) ≤ boundary p E := by
  have he (x : Tuple V k) : 1 - move p (bit E) x =
      ∑ g, p.w g * (1 - bit E (onTuple k g x)) := by
    simp only [move,Prob.E,mul_sub,mul_one,sum_sub_distrib,p.total]
  simp only [he]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (f:=fun x => |bit E x - bit E (onTuple k g x)|) fun _ _ _ => abs_nonneg _)
  exact sum_le_sum fun x hx => by rw [show bit E x = 1 by simp [bit,hx]]; exact le_abs_self _

lemma seed_expands (p : Prob V)
    (hm : ∀ x y : Tuple V k, 1/(2*(Fintype.card (Tuple V k):ℝ)) ≤ p.imageMass x y) :
    Expands p k := by
  intro E hd
  refine le_trans ?_ (exit_lower p E)
  rw [show (1:ℝ)/4 * E.card = ∑ _x ∈ E, (1:ℝ)/4 by simp [mul_comm]]
  refine sum_le_sum fun x _ => ?_
  let K : ℝ := Fintype.card (Tuple V k)
  have hk : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hd' : 2*(E.card:ℝ) ≤ K := by unfold K; exact_mod_cast hd
  let f (y : Tuple V k) := 1 - bit E y
  have hf : ∑ y, f y = K - E.card := by
    simp [f,K,bit,sum_sub_distrib]
  have hl := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_right
    (hm x y) (show 0 ≤ f y by unfold f bit; split <;> norm_num)
  rw [← mul_sum,hf,← p.E_image x f] at hl
  unfold f at hl
  rw [p.E_sub,p.E_const] at hl
  refine le_trans ?_ hl
  change 1/4 ≤ 1/(2*K)*(K-E.card)
  field_simp
  linarith only [hd']

theorem expands_of_contract (p : Prob V)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x)^2) ≤ 1/16 * ∑ x, (f x)^2) :
    Expands p k := by
  intro E hd
  by_cases h : E.Nonempty
  · let K : ℝ := Fintype.card (Tuple V k)
    have hK : 0 < K := Nat.cast_pos.mpr (lt_of_lt_of_le (card_pos.mpr h) (card_le_univ E))
    have hd' : 2*(E.card:ℝ) ≤ K := by unfold K; exact_mod_cast hd
    let a := E.card/K
    have ha : K*a = E.card := by unfold a; field_simp
    have ha' : a ≤ 1/2 := by unfold a; field_simp; linarith only [hd']
    have ha₀ : 0 ≤ a := by unfold a; positivity
    let f (x : Tuple V k) := bit E x - a
    have hb : ∑ x, bit E x = (E.card:ℝ) := by simp [bit]
    have hb' : ∑ x, bit E x ^ 2 = (E.card:ℝ) := by simp [bit,ite_pow]
    have hf : ∑ x, f x = 0 := by
      simp only [f,sum_sub_distrib,hb,sum_const,card_univ,nsmul_eq_mul]
      exact sub_eq_zero.mpr ha.symm
    have hs : (∑ x, f x ^ 2) ≤ (E.card:ℝ) := by
      simp only [f,sub_sq,sum_add_distrib,sum_sub_distrib,hb',← sum_mul,← mul_sum,hb,
        sum_const,card_univ,nsmul_eq_mul]
      change E.card - 2*(E.card:ℝ)*a+K*a^2 ≤ (E.card:ℝ)
      linarith only [congrArg (· * a) ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) ha₀]
    have hl : (∑ x ∈ E, (move p f x)^2) ≤ 1/16 * E.card :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)).trans
        ((he f hf).trans (by gcongr))
    have hu := sum_le_sum (s:=E) fun x _ =>
      (show 3/8 - 2*(move p f x)^2 ≤ 1 - move p (bit E) x by
        have eq : move p f x = move p (bit E) x - a := by
          unfold f move; rw [Prob.E_sub,Prob.E_const]
        linarith only [eq,ha',sq_nonneg (4*move p f x-1)])
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
    exact le_trans (by linarith only [hl,hu]) (exit_lower p E)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa using boundary_nonneg p (∅ : Finset (Tuple V k))

end
end Hexagon.Start



end

-- HexVarianceOrbit.lean
section

/-! # Expansion bounds the variance on every orbit involving k labels

Pull a function on the orbit back once to the k-tuple space. Repeated
indices and shorter tuples then need no separate cases. -/
namespace Hexagon.Variance
open Law LowDegree Finset Five Start Four.Scale Block Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {σ : Prob V}

lemma poincare (h : Expands σ k) (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, f x ^ 2 ≤ 800*σ.E (fun g => ∑ x, (f x-f (onTuple k g x))^2) := by
  have ht := Five.gap σ (1/4) (by norm_num) h f hf
  have hs := sum_le_sum (s:=univ) fun x _ =>
    (show f x*move σ f x ≤ ((f x + move σ f x)/2)^2 by
      linarith only [sq_nonneg (f x-move σ f x)])
  have hx := hs.trans ht
  have he (g : Perm V) :
      (∑ x, (f x-f (onTuple k g x))^2) =
      (2*∑ x, f x^2) - 2*∑ x, f x*f (onTuple k g x) := by
    have hu := Equiv.sum_comp (onTuple k g) (fun x => f x^2)
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,hu,mul_assoc,← mul_sum]
    ring
  have hh : ∑ x, f x*move σ f x = σ.E (fun g => ∑ x, f x*f (onTuple k g x)) :=
    mean_E f σ (fun x g => f (onTuple k g x))
  simp_rw [he]
  rw [Prob.E_sub,Prob.E_const,Prob.E_mul,← hh]
  linarith only [hx]

lemma centered (h : Expands σ k) (f : Tuple V k → ℝ) (hk : Nonempty (Tuple V k)) :
    avg (fun x => (f x-avg f)^2) ≤
      800*avg (fun x => σ.E (fun g => (f x-f (onTuple k g x))^2)) := by
  have hf : (∑ x, (f x - avg f)) = 0 := by
    have hp : (Fintype.card (Tuple V k):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hk).ne'
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg,← mul_assoc,mul_inv_cancel₀ hp,one_mul,sub_self]
  have hp := poincare h _ hf
  simp only [sub_sub_sub_cancel_right] at hp
  conv_lhs => rw [avg]
  conv_rhs => rw [avg]
  rw [mul_left_comm (800:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := mean_E (fun _ : Tuple V k => 1) σ
    (fun x g => (f x-f (onTuple k g x))^2)
  simp only [one_mul] at he
  rwa [he]

lemma lift (h : Expands σ k) (x : Tuple V k) (F : Perm V → ℝ)
    (hf : ∀ g u, onTuple k g x = onTuple k u x → F g = F u) :
    (Prob.unif V).E (fun g => (F g-(Prob.unif V).E F)^2) ≤
      800*(Prob.unif V).E (fun g => σ.E fun u => (F g - F (u*g))^2) := by
  let f := Function.extend (fun g => onTuple k g x) F (fun _ => 0)
  have ht : Function.FactorsThrough F (fun g => onTuple k g x) := fun _ _ he => hf _ _ he
  have he (g : Perm V) : f (onTuple k g x) = F g := ht.extend_apply _ _
  have hm (v : Tuple V k → ℝ) : avg v = (Prob.unif V).E (fun g => v (onTuple k g x)) := by
    rw [Prob.E_unif,avg,mul_sum]
  have hc := centered h f ⟨x⟩
  rw [hm,hm f,hm] at hc
  simp only [← onTuple_mul,he] at hc
  exact hc

lemma uniform_change (g : Perm V) (F : Perm V → ℝ) :
    (Prob.unif V).E (fun u => F (u*g)) = (Prob.unif V).E F := by
  exact Equiv.sum_comp (Equiv.mulRight g) (fun u => (Prob.unif V).w u * F u)

variable {X : Type} [Fintype X]

lemma orbit (h : Expands σ k) (act : Perm V → Perm X)
    (hm : ∀ g u x, act (g*u) x = act g (act u x))
    (hs : ∀ x, ∃ y : Tuple V k, ∀ g u, onTuple k g y = onTuple k u y → act g x = act u x)
    (f : X → ℝ) :
    let m := fun x => (Prob.unif V).E (fun g => f (act g x))
    ∑ x, (f x-m x)^2 ≤ 800*σ.E (fun g => ∑ x, (f x - f (act g x))^2) := by
  intro m
  have he (x : X) (g : Perm V) : m (act g x) = m x := by
    have hh := uniform_change g (fun u => f (act u x))
    simp only [hm] at hh
    exact hh
  have hu (x : X) :
      (Prob.unif V).E (fun g => (f (act g x)-m (act g x))^2) ≤
        800*(Prob.unif V).E (fun g => σ.E fun u => (f (act g x)-f (act u (act g x)))^2) := by
    obtain ⟨y,hy⟩ := hs x
    have hh := lift h y (fun g => f (act g x)) (fun g u hgu => congrArg f (hy g u hgu))
    simp only [hm] at hh
    simp only [he]
    exact hh
  have aux (p : Prob V) (G : X → Perm V → ℝ) :
      (∑ x, p.E (G x)) = p.E fun g => ∑ x, G x g := by
    simpa only [one_mul] using mean_E (fun _ : X => 1) p G
  have hi := sum_le_sum (s:=univ) fun x _ => hu x
  rw [← mul_sum,aux (Prob.unif V) (fun x g => (f (act g x)-m (act g x))^2),
    aux (Prob.unif V) (fun x g => σ.E (fun u => (f (act g x)-f (act u (act g x)))^2))] at hi
  have h₁ (g : Perm V) := Equiv.sum_comp (act g) (fun x => (f x-m x)^2)
  have h₂ (g : Perm V) := Equiv.sum_comp (act g) (fun x => σ.E fun u => (f x-f (act u x))^2)
  simp only [h₁,h₂,Prob.E_const] at hi
  rw [← aux σ (fun x g => (f x-f (act g x))^2)]
  exact hi

end
end Hexagon.Variance


end

-- HexVarianceOutside.lean
section

/-! # Summing the one-variable estimate over the three fixed labels -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def fresh (X : Tuple V r) (H : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2

def flip (H : PairOp V) : PairOp V := fun i j x z => H i j z x

def sums (H : PairOp V) := ∑ i, ∑ j, ∑ x, (∑ z, H i j x z)^2

omit [Fintype V] in
lemma fringe_card (X : Tuple V r) (i j x : V) : (fringe X i j x).card ≤ r+3 := by
  unfold fringe
  have h₁ := card_insert_le x (insert i (insert j (univ.map X)))
  have h₂ := card_insert_le i (insert j (univ.map X))
  have h₃ := card_insert_le j (univ.map X)
  have h₄ : (univ.map X).card = r := by simp
  omega

lemma fresh_le (X : Tuple V r) (H F : PairOp V)
    (hf : ∀ i j x, ∃ c, ∀ z ∉ fringe X i j x, F i j x z = c)
    (hu : 2*(r+3) ≤ Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    fresh X H ≤ 30*dist H F + 30/n*sums H + 30*((r:ℝ)+3)/n*pairMass H := by
  intro n
  have he (i j x : V) :
      (∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2) ≤
        30*(∑ z, (H i j x z - F i j x z)^2) + 30/n*(∑ z,H i j x z)^2 +
          30*((r:ℝ)+3)/n*(∑ z,H i j x z ^ 2) := by
    have ha := fringe_card X i j x
    refine (Sparse.outside _ _ _ (hf i j x) (by omega) (by omega)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by norm_num)) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun x _ => he i j x
  simp only [sum_add_distrib,← mul_sum] at h
  exact h

omit [DecidableEq V] in
lemma flip_back (H F : PairOp V) : dist (flip H) (flip F) = dist H F ∧
    pairMass (flip H) = pairMass H := by
  constructor <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma fresh_flip (X : Tuple V r) (H : PairOp V) :
    fresh X (flip H) = ∑ i, ∑ j, ∑ x, ∑ z, if x ∈ fringe X i j z then 0 else H i j x z ^ 2 :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

end
end Hexagon.Variance


end

-- HexBlockSchedule.lean
section

/-! # Choosing how many graphs to use at each step

The target is multiplied by qD. If no admissible step reaches the
desired scale, then every q up to 2^ℓ is admissible. Thus full-size
steps alone would overshoot the ceiling. -/
namespace Hexagon.Block
open Real Start
noncomputable section

lemma possible {D n t : ℝ} {Q : ℕ} (hd : 1 ≤ D) (hq : 2 ≤ Q)
    (ht : 1 ≤ t) (hs : t*D < n/10^10) :
    (t*(Q*D) ≤ n/10^9) ∨
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t*(q*D) ≤ n/10^9 ∧ n/10^10 ≤ t*(q*D)*D := by
  by_cases he : ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t*(q*D) ≤ n/10^9 ∧ n/10^10 ≤ t*(q*D)*D
  · exact Or.inr he
  left
  have hp : 0 ≤ t*D := by nlinarith
  have h (q : ℕ) (h₂ : 2 ≤ q) (hu : q ≤ Q) : t*(q*D) ≤ n/10^9 := by
    induction q, h₂ using Nat.le_induction with
    | base =>
      push_cast
      linarith only [hs,hp]
    | succ q hq ih =>
      have hf := lt_of_not_ge fun h => he ⟨q,hq,by omega,ih (by omega),h⟩
      have hp' : 0 ≤ t*((q:ℝ)*D) := by
        have ht₀ : 0 < t := by linarith
        have hd₀ : 0 < D := by linarith
        positivity
      have hle := le_mul_of_one_le_right hp' hd
      push_cast
      linarith only [hs,hp,hf,hle]
  exact h Q hq le_rfl

lemma run_length (n : ℕ) (hn : 10^16 ≤ n) (ℓ : ℕ) (hl : 1 ≤ ℓ) :
    ∃ N : ℕ, (N:ℝ) ≤ 5*scale (log n) (ℓ+1) ∧ (n:ℝ) ≤ ((2^ℓ:ℕ):ℝ)^N := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hl' : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (ℓ:ℝ) := zero_lt_one.trans_le hl'
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith only [h]
  let N := ⌈2*log n/ℓ⌉₊
  refine ⟨N,?_,?_⟩
  · have hq : 2*log n/(ℓ:ℝ) ≤ 4*log n/(ℓ+1:ℝ) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hl' hL]
    unfold scale
    push_cast
    refine le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*log n/ℓ)).le ?_
    rw [mul_div_assoc 4] at hq
    linarith only [hq,div_nonneg hL (show 0 ≤ (ℓ:ℝ)+1 by positivity)]
  · have hN : 2*log n ≤ (N:ℝ)*ℓ := (div_le_iff₀ hl₀).mp (Nat.le_ceil _)
    push_cast
    apply (log_le_log_iff hp (by positivity)).mp
    rw [log_pow,log_pow]
    linarith only [hN,mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ N*ℓ by positivity)]

theorem schedule {n ℓ : ℕ} {D : ℝ} (hn : 10^16 ≤ n) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (P : ℕ → ℝ → Prop) (h₀ : P 0 1)
    (step : ∀ (i : ℕ) (t : ℝ), (i:ℝ)+1 ≤ 5*scale (log n) (ℓ+1) → 1 ≤ t → P i t →
      ∀ q : ℕ, 2 ≤ q → q ≤ 2^ℓ → t*(q*D) ≤ (n:ℝ)/10^9 → P (i+1) (t*(q*D))) :
    ∃ (i : ℕ) (t : ℝ), (i:ℝ) ≤ 5*scale (log n) (ℓ+1) ∧ 1 ≤ t ∧ t ≤ (n:ℝ)/10^9 ∧
      (n:ℝ)/10^10 ≤ t*D ∧ P i t := by
  obtain ⟨N,hN,hu⟩ := run_length n hn ℓ hl
  let Q : ℕ := 2^ℓ
  have hQ : 2 ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 2 by decide) hl
  have hQ' : 2 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  by_contra he
  have aux (i : ℕ) (hi : i ≤ N) :
      ∃ t : ℝ, (Q:ℝ)^i ≤ t ∧ t ≤ (n:ℝ)/10^9 ∧ P i t := by
    induction i with
    | zero => exact ⟨1,by simp,by linarith only [hn'],h₀⟩
    | succ i ih =>
      obtain ⟨t,h₁,h₂,h₃⟩ := ih (by omega)
      have ht : 1 ≤ t := (one_le_pow₀ (by linarith only [hQ'] : 1 ≤ (Q:ℝ))).trans h₁
      have hb := (Nat.cast_le (α:=ℝ) |>.mpr hi).trans hN
      have hb' : (i:ℝ)+1 ≤ 5*scale (log n) (ℓ+1) := by simpa using hb
      have hs : t*D < (n:ℝ)/10^10 :=
        lt_of_not_ge fun hh => he ⟨i,t,by linarith only [hb'],ht,h₂,hh,h₃⟩
      rcases possible hd hQ ht hs with hfull|⟨q,hq,hq',hcost,hend⟩
      · refine ⟨_,?_,hfull,step i t hb' ht h₃ Q hQ le_rfl hfull⟩
        rw [pow_succ]
        exact mul_le_mul h₁ (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)
          (Nat.cast_nonneg _) (by linarith)
      · have hq₂ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        exact (he ⟨i+1,_,hb,one_le_mul_of_one_le_of_one_le ht
          (one_le_mul_of_one_le_of_one_le hq₂ hd),hcost,hend,
          step i t hb' ht h₃ q hq hq' hcost⟩).elim
  obtain ⟨t,ht,ht',_⟩ := aux N le_rfl
  have hf : (n:ℝ) ≤ t := hu.trans ht
  linarith only [hf,ht',hn']

end
end Hexagon.Block


end
