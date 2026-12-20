import Lax998107Proofs.DiameterBatch019
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Lax998107Proofs

-- SmallBallProduct.lean
section

/-! # Multiplicative walks giving predictable rotations -/
namespace Twenty
open Finset Five Equiv
variable {A G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordered product of the values of the letters, from left to right. -/
def endpoint (f : A → G) : ∀ j : ℕ, (Fin j → A) → G
  | 0, _ => 1
  | j+1, q => endpoint f j (fun i => q i.castSucc) * f (q (Fin.last j))

end Twenty

end

-- GenerateSmall.lean
section

/-! # Small symmetric generating sets

Visit the generators in any order. Whenever a new generator is outside
the current subgroup, keeping it at least doubles the subgroup size.
-/
namespace Diameter
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

private def members (H : Subgroup G) : Finset G := by
  classical
  exact univ.filter (· ∈ H)

omit [DecidableEq G] in
private lemma mem_members {H : Subgroup G} {g : G} : g ∈ members H ↔ g ∈ H := by
  classical
  simp [members]

private lemma doubles {H K : Subgroup G} {g : G} (h : H ≤ K)
    (hin : g ∈ K) (hout : g ∉ H) : 2*(members H).card ≤ (members K).card := by
  let P := (members H).image (fun x => g*x)
  have hd : Disjoint (members H) P := by
    refine disjoint_left.mpr fun y hy hp => hout ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (mul_inv_cancel_right g x) ▸ H.mul_mem (mem_members.mp hy)
      (H.inv_mem (mem_members.mp hx))
  have hp : P.card = (members H).card := card_image_of_injective _ (mul_right_injective g)
  rw [two_mul,← show (members H).card + P.card = (members H).card + (members H).card by rw [hp],
    ← card_union_of_disjoint hd]
  apply card_le_card
  intro y hy
  apply mem_members.mpr
  rcases mem_union.mp hy with hy|hy
  · exact h (mem_members.mp hy)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact K.mul_mem hin (h (mem_members.mp hx))

private theorem prune (S : Finset G) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = Subgroup.closure (S : Set G) ∧
      2^T.card ≤ (members (Subgroup.closure (S : Set G))).card := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅,subset_rfl,rfl,?_⟩
    rw [card_empty,pow_zero]
    exact card_pos.mpr ⟨1,mem_members.mpr (Subgroup.one_mem _)⟩
  | @insert g S hg ih =>
    obtain ⟨T,ht,he,hc⟩ := ih
    have hle : Subgroup.closure (S : Set G) ≤ Subgroup.closure (↑(insert g S) : Set G) :=
      Subgroup.closure_mono (by exact_mod_cast (subset_insert g S))
    have hmem : g ∈ Subgroup.closure (↑(insert g S) : Set G) :=
      Subgroup.subset_closure (mem_insert_self _ _ : g ∈ insert g S)
    by_cases h : g ∈ Subgroup.closure (S : Set G)
    · have heq : Subgroup.closure (↑(insert g S) : Set G) = Subgroup.closure (S : Set G) := by
        refine le_antisymm ((Subgroup.closure_le _).mpr ?_) hle
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact h
        · exact Subgroup.subset_closure hx
      refine ⟨T,ht.trans (subset_insert _ _),he.trans heq.symm,?_⟩
      rwa [heq]
    · refine ⟨insert g T,insert_subset_insert g ht,?_,?_⟩
      · rw [coe_insert,coe_insert,Set.insert_eq,Set.insert_eq,
          Subgroup.closure_union,Subgroup.closure_union,he]
      · rw [card_insert_of_notMem (fun hgt => hg (ht hgt)),pow_succ']
        exact (Nat.mul_le_mul_left 2 hc).trans (doubles hle hmem h)

theorem small_generators (S : Finset G) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = Subgroup.closure (S : Set G) ∧
      2^T.card ≤ Fintype.card G := by
  obtain ⟨T,ht,he,hc⟩ := prune S
  exact ⟨T,ht,he,hc.trans (card_le_univ _)⟩

omit [Fintype G] in
theorem symmetric (S : Finset G) : ∀ g ∈ S ∪ S⁻¹, g⁻¹ ∈ S ∪ S⁻¹ := by
  intro g hg
  rcases mem_union.mp hg with hg|hg
  · exact mem_union_right _ (inv_mem_inv hg)
  · exact mem_union_left _ (mem_inv'.mp hg)

omit [Fintype G] in
theorem closure_symmetric (S : Finset G) :
    Subgroup.closure (↑(S ∪ S⁻¹) : Set G) = Subgroup.closure (S : Set G) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)
  · intro g hg
    rcases mem_union.mp hg with hg|hg
    · exact Subgroup.subset_closure hg
    · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (mem_inv'.mp hg))
  · exact fun _ h => mem_union_left _ h

end
end Diameter

end

-- GenerateFinal.lean
section

/-! # Generation and transitivity in the last section

A full tuple identifies a permutation, giving the factorial bound even
in small degrees. For degree at least eleven two unused points let us
correct the sign of any extension of a bijection between nine-tuples.
-/
namespace Diameter
open Finset Equiv WordBall LowDegree Sixteen
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset (Perm V)} {W : ℕ} {g : Perm V}

theorem ball_subset (h : T ⊆ S) : ball T W ⊆ ball S W := by
  intro a ha
  obtain ⟨l,hl,hk,he⟩ := mem_ball.mp ha
  exact mem_ball.mpr ⟨l,fun x hx => h (hl x hx),hk,he⟩

theorem factorial_bound (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hg : g ∈ alternatingGroup V) :
    g ∈ ball (S ∪ S⁻¹) (Fintype.card V).factorial := by
  let e := (Fintype.equivFin V).symm
  have hm : g ∈ Subgroup.closure (↑(S ∪ S⁻¹) : Set (Perm V)) := by
    rwa [closure_symmetric,hS]
  obtain ⟨a,ha,he⟩ := short_path (symmetric S) e.toEmbedding g hm
  have heq : a = g := by
    ext x
    obtain ⟨i,rfl⟩ := e.surjective x
    exact DFunLike.congr_fun he i
  rwa [heq,WordBall.label_card,Nat.descFactorial_self] at ha

theorem nine_of_closure (hn : 11 ≤ Fintype.card V)
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) : Nine S := by
  intro p q
  rw [hS]
  obtain ⟨a,ha⟩ := ExtendTuples.extend p q
  rcases Int.units_eq_one_or (Perm.sign a) with he|he
  · exact ⟨a,Perm.mem_alternatingGroup.mpr he,ha⟩
  let U : Finset V := (univ.image q)ᶜ
  have hcard : 1 < U.card := by
    unfold U
    rw [card_compl,card_image_of_injective _ q.injective,
      card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hcard
  have hne' (z : V) (hz : z ∈ U) (i : Fin 9) : q i ≠ z := fun h =>
    (mem_compl.mp hz) (mem_image.mpr ⟨i,mem_univ _,h⟩)
  refine ⟨swap x y * a,Perm.mem_alternatingGroup.mpr ?_,fun i => ?_⟩
  · rw [map_mul,Perm.sign_swap hne,he,neg_mul_neg,one_mul]
  · rw [Perm.mul_apply,ha,swap_apply_of_ne_of_ne (hne' x hx i) (hne' y hy i)]

private lemma generator_count (hn : 2 ≤ Fintype.card V)
    (hT : 2^T.card ≤ Fintype.card (Perm V)) :
    (T ∪ T⁻¹).card ≤ (Fintype.card V)^3 := by
  let n := Fintype.card V
  have hb : 2^T.card ≤ 2^(n*n) := by
    rw [Fintype.card_perm] at hT
    exact hT.trans (n.factorial_le_pow.trans
      ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le n).trans_eq (pow_mul _ _ _).symm))
  have hc : T.card ≤ n*n := by
    by_contra! hf
    exact hb.not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hf)
  calc
    _ ≤ T.card + (T⁻¹).card := card_union_le _ _
    _ = 2*T.card := by rw [card_inv,two_mul]
    _ ≤ n*(n*n) := Nat.mul_le_mul hn hc
    _ = _ := by unfold n; ring

theorem generate (hn : 11 ≤ Fintype.card V)
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) :
    ∃ T ⊆ S ∪ S⁻¹, (∀ a ∈ T, a⁻¹ ∈ T) ∧ T.card ≤ (Fintype.card V)^3 ∧
      Subgroup.closure (T : Set (Perm V)) = alternatingGroup V ∧ Nine T := by
  obtain ⟨U,hu,he,hc⟩ := small_generators S
  have hg := (closure_symmetric U).trans (he.trans hS)
  exact ⟨U ∪ U⁻¹,union_subset_union hu (inv_subset_inv hu),symmetric _,
    generator_count (by omega) hc,hg,nine_of_closure hn hg⟩

end Diameter

end

-- WalkWord.lean
section

/-! # A bound on letters controls any word -/
namespace Walk
open Equiv WordBall Finset
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {r : ℕ}

theorem word_bound (d : Perm V → ℝ) {B : ℝ} (hB : 0 ≤ B) (h1 : d 1 = 0)
    (hm : ∀ x y, d (x*y) ≤ d x + d y) (hd : ∀ x ∈ S, d x ≤ B)
    {g : Perm V} (hg : g ∈ ball S r) : d g ≤ r * B := by
  obtain ⟨l,hl,hk,rfl⟩ := mem_ball.mp hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hB)
  clear hk hg
  induction l with
  | nil => simp [h1]
  | cons x l ih =>
    have hx := hd x (hl x List.mem_cons_self)
    have hi := ih fun a ha => hl a (List.mem_cons_of_mem x ha)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ]
    exact (hm x l.prod).trans ((add_le_add hx hi).trans_eq (by ring))

theorem in_group (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {x : Perm V} (hx : x ∈ ball S r) : x ∈ alternatingGroup V := by
  obtain ⟨l,hl,_,rfl⟩ := mem_ball.mp hx
  rw [← hg]
  exact Subgroup.list_prod_mem _ (fun g h => Subgroup.subset_closure (hl g h))

theorem short (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {x : Perm V} (hx : x ∈ alternatingGroup V) : x ∈ ball S (Fintype.card V).factorial := by
  refine Diameter.ball_subset ?_ (Diameter.factorial_bound hg hx)
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact h
  · obtain ⟨g,hg,rfl⟩ := mem_inv.mp h
    exact hs g hg

end Walk

end

-- WalkModel.lean
section

/-! # The data required of a walk

The step law need not be lazy. In the construction, laziness will be
used only to find a vector with small drift.
-/
namespace Walk
open Finset Equiv WordBall Twenty Five Real
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ}

structure Model (S : Finset (Perm V)) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : ℕ) where
  w : S → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  ρ : Perm V → E ≃ₗᵢ[ℝ] E
  mul : ∀ g h v, ρ (g*h) v = ρ g (ρ h v)
  b : Perm V → E
  zero : b 1 = 0
  add : ∀ g h, b (g*h) = b g + ρ g (b h)
  bound : ∀ a : S, ‖b a.val‖ ≤ 2*(Fintype.card V:ℝ)^2
  second : ∑ a : S, w a * ‖b a.val‖^2 = 2
  drift : ‖∑ a : S, w a • b a.val‖^2 * (T:ℝ)^39 ≤ 1

def value (j : ℕ) (q : Fin j → S) := endpoint (fun g : S => g.val) j q

namespace Model
variable (M : Model S E T)

def eps := ‖∑ a : S, M.w a • M.b a.val‖
def block (t : ℕ) (q : Fin t → S) := (√(t:ℝ))⁻¹ • M.b (value t q)

end Model
end
end Walk

end

-- WalkWeights.lean
section

/-! # Triangular weights for the two walk lengths -/
namespace Walk
open Finset
noncomputable section

def weight (t j : ℕ) : ℝ := (1 - j/(2*(t:ℝ))) / (2*(t:ℝ))

end
end Walk

end

-- WalkAvg.lean
section

/-! # Averaging scalar functions over independent words -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def avg (j : ℕ) (f : Perm V → ℝ) := ∑ q : Fin j → S, trials M.w q * f (value j q)

end
end Walk.Model

end

-- WalkMean.lean
section

/-! # The drift of a block of independent steps -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def mean (j : ℕ) : E := ∑ q : Fin j → S, trials M.w q • M.b (value j q)

lemma mean_bound_aux {A : Type*} [Fintype A] (w : A → ℝ) (f : A → E)
    (hw : ∀ a, 0 ≤ w a) {C : ℝ} (ht : ∑ a, w a = 1) (hf : ∀ a, ‖f a‖ ≤ C) :
    ‖∑ a, w a • f a‖ ≤ C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, w a * C := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw _)]
      exact mul_le_mul_of_nonneg_left (hf a) (hw a)
    _ = C := by rw [← sum_mul,ht,one_mul]

lemma eps_nn : 0 ≤ M.eps := norm_nonneg _

lemma small_eps {t : ℕ} (ht : t ≤ T) (hp : 0 < T) :
    √(t:ℝ) * M.eps ≤ ((T:ℝ)^19)⁻¹ := by
  have hn : (0:ℝ) < T := by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr ht)) M.eps_nn).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hn.le,inv_pow,← one_div,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) M.drift
  unfold eps
  ring

end
end Walk.Model

end

-- WalkCross.lean
section

/-! # The covariance of a projected displacement

Scalar tests avoid choosing coordinates. For φ(x) = ‖Qx‖², K j φ is
the projected second moment of the next rotated step after j letters.
-/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def K (j : ℕ) (φ : E → ℝ) :=
  M.avg j (fun g => ∑ a : S, M.w a * φ (M.ρ g (M.b a.val)))

def variance (j : ℕ) (φ : E → ℝ) := M.avg j (fun g => φ (M.b g))

def sqTest (Q : E →ₗ[ℝ] F) (x : E) := ‖Q x‖^2

end
end Walk.Model

end

-- WalkH.lean
section

/-! # Averaged covariance on scalar tests

For the quadratic test x ↦ ‖P x‖² this is tr(P H_t).
-/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def H (t : ℕ) (φ : E → ℝ) := ∑ j ∈ range t, weight t j * M.K j φ

end
end Walk.Model

end

-- WalkFamily.lean
section

/-! # A finite weighted family representing the triangular average -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

abbrev Index (S : Finset (Perm V)) (t : ℕ) :=
  Σ i : Fin t, (Fin i.val → S) × ↥S

def weights (t : ℕ) (u : Index S t) : ℝ :=
  weight t u.1.val * trials M.w u.2.1 * M.w u.2.2

def sample (t : ℕ) (u : Index S t) : E :=
  M.ρ (value u.1.val u.2.1) (M.b u.2.2.val)

end
end Walk.Model

end

-- GapNorm.lean
section

/-! # The operator norm is at most the square root of the sum of squares
of lengths of images of the elements of an orthonormal basis. -/
namespace Gap
open Finset
open scoped RealInnerProductSpace
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma op_norm_sq (e : OrthonormalBasis J ℝ E) (B : E →L[ℝ] E) :
    ‖B‖^2 ≤ ∑ j, ‖B (e j)‖^2 := by
  have ht : 0 ≤ ∑ j, ‖B (e j)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) ht).mp
  refine B.opNorm_le_bound (by positivity) fun x => ?_
  have h (y : E) : ∑ j, ⟪e j,y⟫ • B (e j) = B y := by
    simpa only [map_sum,map_smul] using congrArg B (e.sum_repr' y)
  have hh := norm_sum_le (univ : Finset J) fun j => ⟪e j,x⟫ • B (e j)
  rw [h] at hh
  simp only [norm_smul,Real.norm_eq_abs] at hh
  refine hh.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  rw [mul_pow,Real.sq_sqrt ht,mul_comm]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => |⟪e j,x⟫|) (fun j => ‖B (e j)‖)
  simpa only [sq_abs,e.sum_sq_inner_right] using hc

end Gap

end

-- GapSlice.lean
section

/-! # Projection onto a subset of an orthonormal basis -/
namespace Gap
open Finset Module Submodule
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis J ℝ E) (S : Finset J)

def slice : Submodule ℝ E := span ℝ (Set.range fun j : ↥S => e j.val)

lemma slice_rank : finrank ℝ (slice e S) = S.card := by
  have h : LinearIndependent ℝ (fun j : ↥S => e j.val) :=
    e.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [slice,finrank_span_eq_card h,Fintype.card_coe]

variable [FiniteDimensional ℝ E]

lemma slice_fixed {j : J} (hj : j ∈ S) : (slice e S).starProjection (e j) = e j := by
  apply starProjection_eq_self_iff.mpr
  exact subset_span ⟨⟨j,hj⟩,rfl⟩

lemma slice_zero {j : J} (hj : j ∉ S) : (slice e S).starProjection (e j) = 0 := by
  have hle : slice e S ≤ (ℝ ∙ e j)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr
      (e.inner_eq_zero (by rintro rfl; exact hj k.property))
  have ho : e j ∈ (slice e S)ᗮ := by
    rw [mem_orthogonal']
    exact fun _ hx => mem_orthogonal_singleton_iff_inner_right.mp (hle hx)
  rw [starProjection_apply,orthogonalProjectionOnto_apply_of_mem_orthogonal ho,Submodule.coe_zero]

lemma slice_norm (x : E) :
    ‖(slice e S).starProjection x‖^2 = ∑ j ∈ S, ⟪e j,x⟫^2 := by
  rw [← e.sum_sq_inner_right]
  simp_rw [← inner_starProjection_left_eq_right]
  have hm (j) (hj : j ∉ S) : ⟪(slice e S).starProjection (e j),x⟫^2 = 0 := by
    rw [slice_zero e S hj,inner_zero_left]; norm_num
  rw [← sum_subset (subset_univ S) (fun j _ hj => hm j hj)]
  exact sum_congr rfl fun j hj => by rw [slice_fixed e S hj]

lemma slice_trace (V : E ≃ₗᵢ[ℝ] E) :
    ∑ j, ‖(slice e S).starProjection (V (e j))‖^2 = (S.card:ℝ) := by
  simp_rw [slice_norm]
  rw [sum_comm]
  have h (k : J) : ∑ j, ⟪e k,V (e j)⟫^2 = 1 := by
    have he (j) : ⟪e k,V (e j)⟫ = ⟪V.symm (e k),e j⟫ := by
      rw [V.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]
    simp_rw [he,e.sum_sq_inner_left,V.symm.norm_map,e.norm_eq_one,one_pow]
  simp_rw [h]
  simp

end
end Gap

end

-- GapBand.lean
section

/-! # An empty interval between eigenvalues

Starting at half the top eigenvalue, lay down one more interval than
there are eigenvalues in the top half. The trace bound ensures that all
the intervals fit. This avoids rounding the upper bound on their count. -/
namespace Gap
open Finset
variable {J : Type*} [Fintype J] {θ : J → ℝ} {h : ℝ}

lemma trace_count (hθ : ∀ j, 0 ≤ θ j) (ht : ∑ j, θ j ≤ 1) (hh : 0 < h)
    (S : Finset J) (hl : ∀ j ∈ S, h/2 ≤ θ j) :
    (S.card:ℝ) ≤ 2/h := by
  have hs := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul] at hs
  have hu := sum_le_univ_sum_of_nonneg (s := S) (f := θ) fun j => hθ j
  rw [le_div_iff₀ hh]
  linarith only [hs,hu,ht]

theorem band (hθ : ∀ j, 0 ≤ θ j) (ht : ∑ j, θ j ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (he : ∃ j, θ j = h) :
    ∃ (S : Finset J) (a : ℝ), 1 ≤ S.card ∧ (S.card:ℝ) ≤ 2/h ∧ h/2 ≤ a ∧
      (∀ j ∈ S, a + h^2/6 ≤ θ j) ∧ (∀ j ∉ S, θ j ≤ a) := by
  classical
  let T := univ.filter (fun j => h/2 ≤ θ j)
  have ht' : (T.card:ℝ)*h ≤ 2 := (le_div_iff₀ hh).mp
    (trace_count hθ ht hh T fun _ hj => (mem_filter.mp hj).2)
  let a (i : Fin (T.card+1)) : ℝ := h/2 + (i.val:ℝ)*(h^2/6)
  have hlo (i) : h/2 ≤ a i := le_add_of_nonneg_right (by positivity)
  have hhi (i : Fin (T.card+1)) : a i + h^2/6 ≤ h := by
    have hi : (i.val:ℝ) ≤ T.card := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hp := mul_le_mul_of_nonneg_right hi (sq_nonneg h)
    unfold a
    linarith only [hp,mul_le_mul_of_nonneg_right ht' hh.le,mul_le_mul_of_nonneg_left hh' hh.le]
  have hn : ∃ i, ∀ j, a i < θ j → a i + h^2/6 ≤ θ j := by
    by_contra! hf
    choose p hp hq using hf
    have hpT (i) : p i ∈ T := mem_filter.mpr ⟨mem_univ _,(hlo i).trans (hp i).le⟩
    let q (i) : ↥T := ⟨p i,hpT i⟩
    have hstrict : StrictMono (θ ∘ Subtype.val ∘ q) := by
      intro i j hij
      change θ (p i) < θ (p j)
      refine (hq i).trans_le (le_trans ?_ (hp j).le)
      have hij' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
      unfold a
      linarith only [mul_le_mul_of_nonneg_right hij' (sq_nonneg h)]
    have hcard := Fintype.card_le_of_injective q
      (fun i j hij => hstrict.injective (congrArg (θ ∘ Subtype.val) hij))
    rw [Fintype.card_fin,Fintype.card_coe] at hcard
    omega
  obtain ⟨i,hi⟩ := hn
  let S := univ.filter (fun j => a i < θ j)
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj]; linarith only [hhi i,sq_pos_of_pos hh]⟩⟩
  have hm (j) (hj : j ∈ S) : a i < θ j := (mem_filter.mp hj).2
  refine ⟨S,a i,card_pos.mpr hs,trace_count hθ ht hh S (fun j hj =>
    (hlo i).trans (hm j hj).le),hlo i,fun j hj => hi j (hm j hj),?_⟩
  intro j hj
  exact le_of_not_gt fun hgt => hj (mem_filter.mpr ⟨mem_univ _,hgt⟩)

end Gap

end

-- GapComparison.lean
section

/-! # The gain from the spectral gap

Subtract the midpoint of the empty interval from each eigenvalue.
The subtracted terms cancel on summing, and the remaining inequality
holds separately on each basis vector. -/
namespace Gap
open Finset Module
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (e : OrthonormalBasis J ℝ E) (S : Finset J)
  (V : E ≃ₗᵢ[ℝ] E) {θ : J → ℝ} {a h : ℝ}

def defect (U : Submodule ℝ E) (V : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
    V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection

lemma defect_apply (U : Submodule ℝ E) (x : E) :
    defect U V x = U.starProjection (V x) - V (U.starProjection x) := rfl

lemma gain (hin : ∀ j ∈ S, a + h^2/6 ≤ θ j) (hout : ∀ j ∉ S, θ j ≤ a) (j : J) :
    θ j * ‖(slice e S).starProjection (V (e j))‖^2 +
      h^2/12 * ‖defect (slice e S) V (e j)‖^2 ≤
    θ j * ‖(slice e S).starProjection (e j)‖^2 +
      (a+h^2/12) * (‖(slice e S).starProjection (V (e j))‖^2 -
        ‖(slice e S).starProjection (e j)‖^2) := by
  rw [defect_apply]
  by_cases hj : j ∈ S
  · rw [slice_fixed e S hj,e.norm_eq_one,norm_sub_rev]
    have he := (slice e S).norm_sq_eq_add_norm_sq_starProjection (V (e j))
    rw [Submodule.starProjection_orthogonal_val,V.norm_map,e.norm_eq_one,one_pow] at he
    have hs := sq_nonneg ‖V (e j) - (slice e S).starProjection (V (e j))‖
    rw [show ‖V (e j) - (slice e S).starProjection (V (e j))‖^2 =
      1 - ‖(slice e S).starProjection (V (e j))‖^2 by linarith only [he]] at hs ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr (hin j hj)) hs]
  · rw [slice_zero e S hj,map_zero,sub_zero,norm_zero]
    linarith only [mul_nonneg (sub_nonneg.mpr (hout j hj))
      (sq_nonneg ‖(slice e S).starProjection (V (e j))‖)]

lemma slice_mass : ∑ j, ‖(slice e S).starProjection (e j)‖^2 = (S.card:ℝ) :=
  slice_trace e S (LinearIsometryEquiv.refl ℝ E)

theorem comparison (hin : ∀ j ∈ S, a + h^2/6 ≤ θ j) (hout : ∀ j ∉ S, θ j ≤ a) :
    (∑ j, θ j * ‖(slice e S).starProjection (V (e j))‖^2) +
      h^2/12 * ‖defect (slice e S) V‖^2 ≤
    ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 := by
  have ht := sum_le_sum (s := univ) fun j _ => gain e S V hin hout j
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
    slice_trace,slice_mass,sub_self,mul_zero,add_zero] at ht
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (op_norm_sq e _) (by positivity))).trans ht

theorem slice_lower (hin : ∀ j ∈ S, a + h^2/6 ≤ θ j) (ha : h/2 ≤ a) :
    (S.card:ℝ)*h/2 ≤ ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 := by
  have hh (j : J) : (h/2)*‖(slice e S).starProjection (e j)‖^2 ≤
      θ j * ‖(slice e S).starProjection (e j)‖^2 := by
    by_cases hj : j ∈ S
    · exact mul_le_mul_of_nonneg_right (by linarith only [hin j hj,ha,sq_nonneg h]) (sq_nonneg _)
    · simp [slice_zero e S hj]
  have ht := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [← mul_sum,slice_mass] at ht
  linarith only [ht]

end
end Gap

end

-- GapMoments.lean
section

/-! # Diagonalizing a weighted second moment

The weights need not sum to one. A zero-dimensional ambient space is
allowed. In that case the maximum directional variance is taken as zero. -/
namespace Gap
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {I E J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

def moment (f : I → E) (w : I → ℝ) : E →ₗ[ℝ] E where
  toFun x := ∑ i, (w i * ⟪x,f i⟫) • f i
  map_add' x y := by simp only [inner_add_left,mul_add,add_smul,sum_add_distrib]
  map_smul' c x := by
    simp only [real_inner_smul_left,RingHom.id_apply,smul_sum,smul_smul]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm]

lemma symmetric (f : I → E) (w : I → ℝ) : (moment f w).IsSymmetric := by
  intro x y
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm y (f i)]; ring

lemma quadratic (f : I → E) (w : I → ℝ) (x : E) :
    ∑ i, w i * ⟪x,f i⟫^2 = ⟪x,moment f w x⟫ := by
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,inner_sum,real_inner_smul_right,sq,mul_assoc]

structure Diagonal (f : I → E) (w : I → ℝ) (e : OrthonormalBasis J ℝ E) (θ : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ θ j
  trace : ∑ j, θ j ≤ 1
  eval : ∀ x : E, ∑ i, w i * ⟪x,f i⟫^2 = ∑ j, θ j * ⟪x,e j⟫^2
  coord : ∀ j, ∑ i, w i * ⟪e j,f i⟫^2 = θ j

theorem diagonal [FiniteDimensional ℝ E] (f : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i * ‖f i‖^2 ≤ 1) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (θ : Fin (finrank ℝ E) → ℝ),
      Diagonal f w e θ := by
  let s := symmetric f w
  let e := s.eigenvectorBasis rfl
  let θ := s.eigenvalues rfl
  have eig (j) : moment f w (e j) = θ j • e j := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using s.apply_eigenvectorBasis rfl j
  have coord (j) : ∑ i, w i * ⟪e j,f i⟫^2 = θ j := by
    rw [quadratic,eig,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one]
    ring
  refine ⟨e,θ,?_,?_,?_,coord⟩
  · intro j
    rw [← coord]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  · simp_rw [← coord]
    rw [sum_comm]
    simp_rw [← mul_sum,e.sum_sq_inner_right]
    exact hm
  · intro x
    rw [quadratic,← e.sum_inner_mul_inner x (moment f w x)]
    refine sum_congr rfl fun j _ => ?_
    rw [← s (e j) x,eig,real_inner_smul_left,real_inner_comm x (e j)]
    ring

theorem Diagonal.top {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧
      (∀ x : E, ∑ i, w i * ⟪x,f i⟫^2 ≤ h * ‖x‖^2) ∧ (0 < h → ∃ j, θ j = h) := by
  classical
  let S := insert 0 (univ.image θ)
  have hs : (0:ℝ) ∈ S := mem_insert_self _ _
  let h := S.max' ⟨0,hs⟩
  have hm : h ∈ S := max'_mem S _
  have he (hp : 0 < h) : ∃ j, θ j = h := by
    obtain ⟨j,_,hj⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hp.ne')
    exact ⟨j,hj⟩
  refine ⟨h,le_max' _ _ hs,?_,?_,he⟩
  · by_cases hp : 0 < h
    · obtain ⟨j,hj⟩ := he hp
      rw [← hj]
      exact (single_le_sum (f := θ) (fun i _ => H.nonneg i) (mem_univ j)).trans H.trace
    · linarith only [hp]
  · intro x
    rw [H.eval,← e.sum_sq_inner_left x,mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))

end
end Gap

end

-- GapProjection.lean
section

/-! # Projection onto the large eigenvalues of a weighted second moment -/
namespace Gap
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {I E J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Diagonal.rotated {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) (S : Finset J) (V : E ≃ₗᵢ[ℝ] E) :
    ∑ i, w i * ‖(slice e S).starProjection (V (f i))‖^2 =
      ∑ j, θ j * ‖(slice e S).starProjection (V (e j))‖^2 := by
  have he (k) (x : E) : ⟪e k,V x⟫ = ⟪V.symm (e k),x⟫ := by
    rw [V.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]
  simp_rw [slice_norm,he,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => H.eval _

lemma Diagonal.projected {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) (S : Finset J) :
    ∑ i, w i * ‖(slice e S).starProjection (f i)‖^2 =
      ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 :=
  H.rotated S (LinearIsometryEquiv.refl ℝ E)

def Good (f : I → E) (w : I → ℝ) (h : ℝ) (U : Submodule ℝ E) : Prop :=
  1 ≤ finrank ℝ U ∧ (finrank ℝ U:ℝ) ≤ 2/h ∧
  (finrank ℝ U:ℝ)*h/2 ≤ ∑ i, w i * ‖U.starProjection (f i)‖^2 ∧
  ∀ V : E ≃ₗᵢ[ℝ] E, (∑ i, w i * ‖U.starProjection (V (f i))‖^2) +
    h^2/12 * ‖defect U V‖^2 ≤ ∑ i, w i * ‖U.starProjection (f i)‖^2

theorem attained (f : I → E) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i * ‖f i‖^2 ≤ 1) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ (∀ x : E, ∑ i, w i * ⟪x,f i⟫^2 ≤ h * ‖x‖^2) ∧
      (0 < h → (∃ x : E, ‖x‖ = 1 ∧ ∑ i, w i * ⟪x,f i⟫^2 = h) ∧
        ∃ U : Submodule ℝ E, Good f w h U) := by
  obtain ⟨e,θ,H⟩ := diagonal f w hw hm
  obtain ⟨h,hl,hu,hx,he⟩ := H.top
  refine ⟨h,hl,hu,hx,?_⟩
  intro hp
  obtain ⟨j,hj⟩ := he hp
  obtain ⟨S,a,hs,ht,ha,hin,hout⟩ := band H.nonneg H.trace hp hu (he hp)
  refine ⟨⟨e j,e.norm_eq_one j,(H.coord j).trans hj⟩,slice e S,?_⟩
  unfold Good
  rw [slice_rank]
  refine ⟨hs,ht,?_,?_⟩
  · rw [H.projected]
    exact slice_lower e S hin ha
  · intro V
    rw [H.rotated,H.projected]
    exact comparison e S V hin hout

end
end Gap

end

-- WalkSpectral.lean
section

/-! # The spectral profile of the triangular averages -/
namespace Walk.Model
open Module
open scoped RealInnerProductSpace
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Equiv.Perm V)} {T : ℕ} (M : Model S E T) [FiniteDimensional ℝ E]

/-- A subspace selected immediately above a gap in the spectrum at time t. -/
structure Peak (t : ℕ) (h : ℝ) (U : Submodule ℝ E) : Prop where
  pos : 1 ≤ finrank ℝ U
  rank : (finrank ℝ U : ℝ) ≤ 2/h
  mass : (finrank ℝ U : ℝ)*h/2 ≤ M.H t (fun x => ‖U.starProjection x‖^2)
  gap : ∀ V : E ≃ₗᵢ[ℝ] E,
    M.H t (fun x => ‖U.starProjection (V x)‖^2) + h^2/12 * ‖Gap.defect U V‖^2 ≤
      M.H t (fun x => ‖U.starProjection x‖^2)

/-- A single profile works at all positive times, including times of zero variance. -/
structure Profile (a : ℕ → ℝ) : Prop where
  upper : ∀ t, 0 < t → a t ≤ 1
  bound : ∀ t, 0 < t → ∀ x : E, M.H t (fun y => ⟪x,y⟫^2) ≤ a t * ‖x‖^2
  peak : ∀ t, 0 < t → 0 < a t → ∃ U, M.Peak t (a t) U

end Walk.Model

end

-- WalkTimes.lean
section

/-! # Two walk lengths with comparable top variances

Take ceil(6 log L) successive integer divisions. It suffices to keep
the last length above D. All later numerical estimates use this lower
bound and the separation by a factor of at least D^2000.
-/
namespace Walk
open Real
noncomputable section

def rounds (L : ℝ) := ⌈6*log L⌉₊

end
end Walk

end

-- WalkSchedule.lean
section

/-! # Numerical margins of the shorter walk -/
namespace Walk
open Real
noncomputable section

structure Schedule (n D T s t : ℕ) (h : ℝ) : Prop where
  large : 100000000 ≤ log n
  size : D = n^1000000000000
  lower : D ≤ s
  spacing : D^2000*s ≤ t
  upper : t ≤ T
  top : 1/log n ≤ h

namespace Schedule

variable {n D T s t : ℕ} {h : ℝ} (B : Schedule n D T s t h)
include B

lemma log_pos : 0 < log n := by linarith only [B.large]

end Schedule
end
end Walk

end

-- WalkDirectional.lean
section

/-! # The two second-moment estimates in (21) -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

def direction (x : E) : E →ₗ[ℝ] ℝ where
  toFun y := ⟪x,y⟫
  map_add' := inner_add_right x
  map_smul' r y := by simp [real_inner_smul_right]

end
end Walk.Model

end

-- WalkSize.lean
section

/-! # Numerical cost of the crude factorial bound on the regular walk -/
namespace Walk
open Real
variable {n T r : ℕ}

theorem factorial_budget (hn : 2 ≤ n) (ht : n^10 ≤ T) (hr : r ≤ n^3) :
    (n.factorial:ℝ)^4 * 2 * r * (2*exp (-(T:ℝ)/2)) < 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  have hr' : (r:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hr
  have h4 : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hpow : (n.factorial:ℝ)^4 * 2 * r * 2 ≤ (n:ℝ)^(n*4+5) := by
    calc
      _ = (n.factorial:ℝ)^4 * r * 4 := by ring
      _ ≤ ((n:ℝ)^n)^4 * n^3 * n^2 :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hf 4) hr'
          (by positivity) (by positivity)) h4 (by norm_num) (by positivity)
      _ = _ := by rw [pow_add,pow_mul]; ring
  have htime : (n:ℝ)^2 * 2^8 ≤ T := by
    calc
      _ ≤ (n:ℝ)^2 * n^8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn' 8) (by positivity)
      _ = (n:ℝ)^10 := by ring
      _ ≤ T := by exact_mod_cast ht
  have he : (n:ℝ)^(n*4+5) < exp ((T:ℝ)/2) := by
    rw [← log_lt_iff_lt_exp (by positivity),log_pow,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_ofNat]
    have hlog := log_le_sub_one_of_pos hn0
    nlinarith only [htime,hn',mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ (n:ℝ)*4+5)]
  rw [neg_div,exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  exact hpow.trans_lt he

end Walk

end
