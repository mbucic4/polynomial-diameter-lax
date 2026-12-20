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

theorem endpoint_extend (f : A → G) {j : ℕ} (q : Fin j → A) (a : A) :
    endpoint f (j+1) (extend q a) = endpoint f j q * f a := by
  rw [endpoint]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last]

theorem cocycle_predictable (m : ℕ) (Y : A → E) (f : A → G) (b : G → E)
    (ρ : G → E ≃ₗᵢ[ℝ] E) (hb : ∀ g a, b (g*f a) = b g + ρ g (Y a)) :
    Twenty.Predictable Y (fun j q => b (endpoint f j q)) m := by
  intro j _ q
  refine ⟨ρ (endpoint f j q),fun a => ?_⟩
  simp only [endpoint_extend,hb]

theorem endpoint_ball {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}
    {f : A → Perm V} {w : A → ℝ} (hf : ∀ a, w a ≠ 0 → f a ∈ WordBall.ball S W)
    (j : ℕ) (q : Fin j → A) (hq : trials w q ≠ 0) :
    endpoint f j q ∈ WordBall.ball S (j*W) := by
  induction j with
  | zero => exact WordBall.one_mem _ _
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => A)).surjective q
    change trials w (extend q a) ≠ 0 at hq
    rw [weight_extend] at hq
    change endpoint f (j+1) (extend q a) ∈ _
    rw [endpoint_extend,Nat.succ_mul]
    exact WordBall.mul_mem (ih q (left_ne_zero_of_mul hq)) (hf _ (right_ne_zero_of_mul hq))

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

omit [Fintype V] [DecidableEq V] in
lemma value_extend {j : ℕ} (q : Fin j → S) (a : S) :
    value (j+1) (extend q a) = value j q * a.val := endpoint_extend _ _ _

lemma in_ball (j : ℕ) (q : Fin j → S) : value j q ∈ ball S j := by
  have ha (g : S) (_ : (1:ℝ) ≠ 0) : g.val ∈ ball S 1 := mem_ball.mpr ⟨[g.val],by simp⟩
  simpa only [mul_one,value] using endpoint_ball (w := fun _ : S => 1)
    (f := fun g : S => g.val) ha j q (by simp [trials])

namespace Model
variable (M : Model S E T)

def eps := ‖∑ a : S, M.w a • M.b a.val‖
def block (t : ℕ) (q : Fin t → S) := (√(t:ℝ))⁻¹ • M.b (value t q)

omit [DecidableEq V] in
lemma subadd (x y : Perm V) : ‖M.b (x*y)‖ ≤ ‖M.b x‖ + ‖M.b y‖ := by
  rw [M.add]
  exact (norm_add_le _ _).trans_eq (by rw [(M.ρ x).norm_map])

lemma linear_bound (t : ℕ) (q : Fin t → S) :
    ‖M.b (value t q)‖ ≤ t * (2*(Fintype.card V:ℝ)^2) :=
  word_bound (fun g => ‖M.b g‖) (by positivity) (by rw [M.zero,norm_zero]) M.subadd
    (fun g hg => M.bound ⟨g,hg⟩) (in_ball t q)

lemma block_bound {t : ℕ} (ht : 0 < t) (q : Fin t → S) :
    ‖M.block t q‖ ≤ 2*(Fintype.card V:ℝ)^2 * √(t:ℝ) := by
  rw [block,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (M.linear_bound t q).trans_eq ?_
  rw [mul_left_comm (√(t:ℝ)),← sq,sq_sqrt (by positivity),mul_comm]

omit [DecidableEq V] in
theorem predictable (m : ℕ) : Predictable (fun a : S => M.b a.val)
    (fun j q => M.b (value j q)) m :=
  cocycle_predictable m _ (fun a : S => a.val) _ M.ρ (fun g a => M.add g a.val)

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

lemma weight_lower {t : ℕ} (ht : 0 < t) {j : ℕ} (hj : j < t) :
    1/(4*(t:ℝ)) ≤ weight t j := by
  have hh : (j:ℝ) < (t:ℝ) := Nat.cast_lt.mpr hj
  unfold weight
  field_simp
  linarith

lemma weight_nn {t j : ℕ} (hj : j < t) : 0 ≤ weight t j :=
  le_trans (by positivity) (weight_lower (by omega) hj)

lemma weight_upper (t j : ℕ) : weight t j ≤ 1/(2*(t:ℝ)) :=
  div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

lemma weight_shift (t s j : ℕ) :
    weight t (s+j) ≤ (1 - s/(2*(t:ℝ))) * weight t j := by
  unfold weight
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_add,add_div]
  linarith only [show 0 ≤ ((s:ℝ)/(2*t)) * (j/(2*(t:ℝ))) by positivity]

theorem compare_weights {t s : ℕ} (ht : 0 < t) (hs : s ≤ t) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) :
    (∑ j ∈ range t, weight t j * f j) ≤ (∑ j ∈ range s, f j) / (2*(t:ℝ)) +
      (1 - s/(2*(t:ℝ))) * ∑ j ∈ range t, weight t j * f (s+j) := by
  have hs' : (s:ℝ) ≤ t := Nat.cast_le.mpr hs
  have hc : 0 ≤ 1 - s/(2*(t:ℝ)) := sub_nonneg.mpr ((div_le_iff₀
    (by positivity : (0:ℝ) < 2*t)).mpr (by linarith only [hs',show (0:ℝ) ≤ t by positivity]))
  have he := sum_range_add (fun j => weight t j * f j) s (t-s)
  rw [Nat.add_sub_of_le hs] at he
  rw [he]
  apply add_le_add
  · rw [sum_div]
    refine sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_right (weight_upper t j) (hf j)).trans_eq (by ring)
  · rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le t s))
      (fun j hj _ => mul_nonneg hc (mul_nonneg (weight_nn (mem_range.mp hj)) (hf _))))
    exact sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_right (weight_shift t s j) (hf _)).trans_eq (mul_assoc _ _ _)

lemma mass_weight {t : ℕ} (ht : 0 < t) :
    (∑ j ∈ range t, weight t j * 2) ≤ 1 := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  calc
    _ ≤ ∑ _j ∈ range t, 1/(2*(t:ℝ))*2 :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (weight_upper t j) (by norm_num)
    _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp

theorem weight_average {t : ℕ} (ht : 0 < t) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ range t, f i)/(t:ℝ) ≤ 4 * ∑ i ∈ range t, weight t i * f i := by
  rw [sum_div,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h := mul_le_mul_of_nonneg_right (weight_lower ht (mem_range.mp hj)) (hf j)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  ring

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

theorem avg_zero (f : Perm V → ℝ) : M.avg 0 f = f 1 := by
  simp [avg,value,endpoint,trials]

theorem avg_const (j : ℕ) (r : ℝ) : M.avg j (fun _ => r) = r := by
  rw [avg,← sum_mul,trials_total _ M.total,one_mul]

theorem avg_le (j : ℕ) {f g : Perm V → ℝ} (h : ∀ x, f x ≤ g x) :
    M.avg j f ≤ M.avg j g :=
  sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h _) (trials_nn _ M.nn q)

theorem avg_nonneg (j : ℕ) {f : Perm V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ M.avg j f :=
  (M.avg_const j 0).symm.le.trans (M.avg_le _ h)

theorem avg_add (j : ℕ) (f g : Perm V → ℝ) :
    M.avg j (fun x => f x + g x) = M.avg j f + M.avg j g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (j : ℕ) (f g : Perm V → ℝ) :
    M.avg j (fun x => f x - g x) = M.avg j f - M.avg j g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (j : ℕ) (r : ℝ) (f : Perm V → ℝ) :
    M.avg j (fun x => r*f x) = r*M.avg j f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum {I : Type*} (j : ℕ) (s : Finset I) (f : I → Perm V → ℝ) :
    M.avg j (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, M.avg j (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem abs_avg (j : ℕ) (f : Perm V → ℝ) :
    |M.avg j f| ≤ M.avg j (fun x => |f x|) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun q _ => ?_
  rw [abs_mul,abs_of_nonneg (trials_nn _ M.nn _)]

theorem avg_succ (j : ℕ) (f : Perm V → ℝ) :
    M.avg (j+1) f = M.avg j (fun x => ∑ a : S, M.w a * f (x*a.val)) := by
  unfold avg
  rw [condition_last M.w (fun q => f (value (j+1) q))]
  simp only [value_extend]

theorem avg_split (i j : ℕ) (f : Perm V → ℝ) :
    M.avg (i+j) f = M.avg i (fun x => M.avg j (fun y => f (x*y))) := by
  induction j generalizing f with
  | zero => simp only [add_zero,M.avg_zero,mul_one]
  | succ j ih =>
    rw [← add_assoc,M.avg_succ,ih]
    simp only [M.avg_succ j,mul_assoc]

theorem avg_sq (j : ℕ) (f : Perm V → ℝ) :
    (M.avg j f)^2 ≤ M.avg j (fun x => (f x)^2) := by
  let r := M.avg j f
  have hh := M.avg_le j (f := fun x => (2*r) * f x - r^2)
    (g := fun x => (f x)^2) (fun x => by nlinarith only [sq_nonneg (f x - r)])
  rw [M.avg_sub,M.avg_mul,M.avg_const] at hh
  unfold r at hh
  linarith only [hh]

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

lemma mean_succ (j : ℕ) :
    M.mean (j+1) = M.mean j + ∑ q : Fin j → S, trials M.w q •
      M.ρ (value j q) (∑ a : S, M.w a • M.b a.val) := by
  let e := Fin.snocEquiv (fun _ : Fin (j+1) => ↥S)
  unfold mean
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type_right,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [map_sum,smul_sum]
  have he : trials M.w q • M.b (value j q) =
      ∑ a : S, M.w a • (trials M.w q • M.b (value j q)) := by
    rw [← sum_smul,M.total,one_smul]
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  change trials M.w (extend q a) • M.b (value (j+1) (extend q a)) = _
  rw [weight_extend,value_extend,M.add,smul_add,map_smul,smul_comm (M.w a) (trials M.w q),← smul_smul,← smul_smul]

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

theorem mean_norm (j : ℕ) : ‖M.mean j‖ ≤ j * M.eps := by
  induction j with
  | zero => simp [mean,value,endpoint,M.zero]
  | succ j ih =>
    rw [M.mean_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    exact mean_bound_aux _ _ (trials_nn _ M.nn) (trials_total _ M.total)
      (fun q => le_of_eq ((M.ρ (value j q)).norm_map _))

lemma block_mean (t : ℕ) (ht : 0 < t) :
    ‖∑ q : Fin t → S, trials M.w q • M.block t q‖ ≤ √(t:ℝ) * M.eps := by
  have h : ∑ q : Fin t → S, trials M.w q • M.block t q = (√(t:ℝ))⁻¹ • M.mean t := by
    rw [mean,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),← mul_assoc,← sq,sq_sqrt (by positivity)]
  exact M.mean_norm t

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

lemma K_nonneg (j : ℕ) {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ M.K j φ :=
  M.avg_nonneg _ fun _ => sum_nonneg fun a _ => mul_nonneg (M.nn a) (hφ _)

lemma K_le (j : ℕ) {φ ψ : E → ℝ} (h : ∀ x, φ x ≤ ψ x) : M.K j φ ≤ M.K j ψ :=
  M.avg_le _ fun _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (M.nn a)

theorem K_norm (j : ℕ) : M.K j (fun x => ‖x‖^2) = 2 := by
  unfold K
  simp only [LinearIsometryEquiv.norm_map,M.second,M.avg_const]

theorem K_shift (s j : ℕ) (φ : E → ℝ) :
    M.avg s (fun g => M.K j (fun x => φ (M.ρ g x))) = M.K (s+j) φ := by
  unfold K
  rw [M.avg_split]
  simp only [M.mul]

def sqTest (Q : E →ₗ[ℝ] F) (x : E) := ‖Q x‖^2

lemma cross (Q : E →ₗ[ℝ] F) (g : Perm V) :
    (∑ a : S, M.w a * sqTest Q (M.b (g*a.val))) - sqTest Q (M.b g) -
      (∑ a : S, M.w a * sqTest Q (M.ρ g (M.b a.val))) =
      2*⟪Q (M.b g), Q (M.ρ g (∑ a : S, M.w a • M.b a.val))⟫ := by
  have he : sqTest Q (M.b g) = ∑ a : S, M.w a * sqTest Q (M.b g) := by
    rw [← sum_mul,M.total,one_mul]
  rw [he,← sum_sub_distrib,← sum_sub_distrib,map_sum,map_sum,inner_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [M.add,sqTest,map_add,norm_add_sq_real,sqTest,sqTest,map_smul,map_smul,
    real_inner_smul_right]
  ring

theorem discrepancy (Q : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ x, ‖Q x‖ ≤ c * ‖x‖) (j : ℕ) :
    |M.variance (j+1) (sqTest Q) - M.variance j (sqTest Q) - M.K j (sqTest Q)| ≤
      2*c^2*M.eps * M.avg j (fun g => ‖M.b g‖) := by
  unfold variance K
  rw [M.avg_succ,← M.avg_sub,← M.avg_sub,← M.avg_mul]
  refine (M.abs_avg _ _).trans (M.avg_le _ ?_)
  intro g
  rw [M.cross,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  let v := ∑ a : S, M.w a • M.b a.val
  have h : ‖Q (M.ρ g v)‖ ≤ c*M.eps := (hQ _).trans_eq (by rw [(M.ρ g).norm_map]; rfl)
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hh := mul_le_mul (hQ (M.b g)) h (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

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

theorem H_nonneg {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) (t : ℕ) : 0 ≤ M.H t φ :=
  sum_nonneg fun _ hj => mul_nonneg (weight_nn (mem_range.mp hj)) (M.K_nonneg _ hφ)

theorem H_norm {t : ℕ} (ht : 0 < t) : M.H t (fun x => ‖x‖^2) ≤ 1 := by
  unfold H
  simp only [M.K_norm]
  exact mass_weight ht

theorem H_shift (s t : ℕ) (φ : E → ℝ) :
    M.avg s (fun g => M.H t (fun x => φ (M.ρ g x))) =
      ∑ j ∈ range t, weight t j * M.K (s+j) φ := by
  unfold H
  rw [M.avg_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [M.avg_mul,M.K_shift]

theorem H_compare {s t : ℕ} (ht : 0 < t) (hs : s ≤ t)
    {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    M.H t φ ≤ (∑ i ∈ range s, M.K i φ) / (2*(t:ℝ)) +
      (1 - s/(2*(t:ℝ))) * M.avg s (fun g => M.H t (fun x => φ (M.ρ g x))) := by
  rw [M.H_shift]
  exact compare_weights ht hs (fun i => M.K i φ) (fun i => M.K_nonneg i hφ)

theorem H_upper {t : ℕ} (ht : 0 < t) {φ : E → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    (∑ i ∈ range t, M.K i φ)/t ≤ 4*M.H t φ :=
  weight_average ht (fun i => M.K i φ) (fun i => M.K_nonneg i hφ)

theorem H_restrict {s t : ℕ} (hp : 0 < s) (hs : s ≤ t) {φ : E → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hu : ∀ x, φ x ≤ ‖x‖^2)
    (hmax : ∀ g, M.H t (fun x => φ (M.ρ g x)) ≤ M.H t φ) :
    M.H t φ ≤ (∑ i ∈ range s, M.K i φ)/s ∧
    M.H t φ - M.avg s (fun g => M.H t (fun x => φ (M.ρ g x))) ≤ s/(t:ℝ) := by
  let z := M.avg s (fun g => M.H t (fun x => φ (M.ρ g x)))
  have ht : 0 < t := hp.trans_le hs
  have hz : 0 ≤ z := M.avg_nonneg _ fun g => M.H_nonneg (fun x => hφ _) t
  have hzm : z ≤ M.H t φ :=
    (M.avg_le s (g := fun _ => M.H t φ) hmax).trans_eq (M.avg_const _ _)
  have hc := M.H_compare ht hs hφ
  have hc' : M.H t φ ≤ (∑ i ∈ range s, M.K i φ)/(2*(t:ℝ)) +
      (1 - s/(2*(t:ℝ))) * z := hc
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hs' : (s:ℝ) ≤ t := by exact_mod_cast hs
  have hv : (∑ i ∈ range s, M.K i φ) ≤ s * (2:ℝ) := by
    have he := sum_le_sum (s := range s) fun i _ => (M.K_le i hu).trans_eq (M.K_norm i)
    simpa only [sum_const,card_range,nsmul_eq_mul] using he
  field_simp at hc'
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hc',mul_le_mul_of_nonneg_left hzm
      (show 0 ≤ 2*(t:ℝ)-s by linarith)]
  · rw [le_div_iff₀ ht']
    change (M.H t φ - z) * t ≤ _
    linarith only [hc',hv,mul_nonneg (Nat.cast_nonneg s) hz]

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

theorem weights_nn (t : ℕ) (u : Index S t) : 0 ≤ M.weights t u :=
  mul_nonneg (mul_nonneg (weight_nn u.1.isLt) (trials_nn _ M.nn _)) (M.nn _)

theorem represent (t : ℕ) (φ : E → ℝ) :
    (∑ u, M.weights t u * φ (M.sample t u)) = M.H t φ := by
  rw [Fintype.sum_sigma,H,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,K,avg,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun a _ => by simp only [weights,sample,mul_assoc]

theorem family_bound {t : ℕ} (ht : 0 < t) :
    (∑ u, M.weights t u * ‖M.sample t u‖^2) ≤ 1 :=
  (M.represent t (fun x => ‖x‖^2)).le.trans (M.H_norm ht)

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

/-- The spectral gap estimate of Section 14 for an arbitrary finite collection
of weighted vectors. No positive dimension or total mass is required. -/
theorem spectral (f : I → E) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i * ‖f i‖^2 ≤ 1) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ (∀ x : E, ∑ i, w i * ⟪x,f i⟫^2 ≤ h * ‖x‖^2) ∧
      (0 < h → ∃ U : Submodule ℝ E, 1 ≤ finrank ℝ U ∧ (finrank ℝ U:ℝ) ≤ 2/h ∧
      (finrank ℝ U:ℝ)*h/2 ≤ ∑ i, w i * ‖U.starProjection (f i)‖^2 ∧
      ∀ V : E ≃ₗᵢ[ℝ] E, (∑ i, w i * ‖U.starProjection (V (f i))‖^2) +
        h^2/12 * ‖U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
          V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection‖^2 ≤
            ∑ i, w i * ‖U.starProjection (f i)‖^2) := by
  obtain ⟨h,hl,hu,hx,he⟩ := attained f w hw hm
  exact ⟨h,hl,hu,hx,fun hp => (he hp).2⟩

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

private lemma at_time (t : ℕ) :
    ∃ h : ℝ, 0 < t → h ≤ 1 ∧ (∀ x : E, M.H t (fun y => ⟪x,y⟫^2) ≤ h * ‖x‖^2) ∧
        (0 < h → ∃ U, M.Peak t h U) := by
  by_cases ht : 0 < t
  · obtain ⟨h,_,hu,hb,hp⟩ := Gap.attained (M.sample t) (M.weights t)
      (M.weights_nn t) (M.family_bound ht)
    refine ⟨h,fun _ => ⟨hu,?_,?_⟩⟩
    · intro x
      rw [← M.represent]
      exact hb x
    · intro hh
      obtain ⟨U,hd,hr,hm,hg⟩ := (hp hh).2
      refine ⟨U,hd,hr,?_,?_⟩
      · rw [← M.represent]
        exact hm
      · intro V
        rw [← M.represent,← M.represent]
        exact hg V
  · exact ⟨0,fun hp => (ht hp).elim⟩

theorem has_profile : ∃ a, M.Profile a := by
  choose a ha using M.at_time
  exact ⟨a,fun t ht => (ha t ht).1,fun t ht => (ha t ht).2.1,fun t ht => (ha t ht).2.2⟩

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

theorem rounds_large {L : ℝ} (hL : 1 < L) :
    L < (3/2:ℝ)^(rounds L) := by
  have hp : 0 < L := zero_lt_one.trans hL
  have hll : 0 < log L := log_pos hL
  have he : (1:ℝ)/3 ≤ log (3/2) := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < ((3:ℝ)/2)⁻¹)
    rw [log_inv] at h
    linarith only [h]
  rw [← log_lt_log_iff hp (by positivity),log_pow]
  have h := mul_le_mul (Nat.le_ceil (6*log L)) he (by norm_num) (Nat.cast_nonneg _)
  unfold rounds
  linarith only [h,hll]

theorem rounds_budget {n D : ℕ} {R : ℝ} (hn : 2 ≤ n) (hl : 1 ≤ log (log n))
    (hR : 10^20*log n*log (log n) ≤ R) (hD : D = n^1000000000000) :
    (D^2000)^(rounds (log n)+1) ≤ ⌊exp R⌋₊ := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl' := log_pos hn'
  have hr : (↑(rounds (log n)+1 : ℕ):ℝ) ≤ 8 * log (log n) := by
    unfold rounds
    rw [Nat.cast_succ]
    linarith only [hl,Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ 6*log (log n))]
  apply Nat.le_floor
  rw [hD,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← log_le_iff_le_exp (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [hR,mul_le_mul_of_nonneg_right hr hl'.le,
    mul_nonneg hl'.le (zero_le_one.trans hl)]

theorem select_pair {L : ℝ} (hL : 1 < L) (a : ℕ → ℝ)
    (ha : 1/L ≤ a 0) (hu : ∀ i, i ≤ rounds L → a i ≤ 1) :
    ∃ i, i < rounds L ∧ 1/L ≤ a i ∧ a (i+1) ≤ 3/2 * a i := by
  have hp : 0 < L := zero_lt_one.trans hL
  by_contra! hf
  have hg (i : ℕ) (hi : i ≤ rounds L) : (3/2:ℝ)^i / L ≤ a i := by
    induction i with
    | zero => simpa only [pow_zero] using ha
    | succ i ih =>
      have h := ih (by omega)
      have h1 : 1/L ≤ a i := (div_le_div_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2)) hp.le).trans h
      rw [pow_succ',mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (hf i hi h1).le
  exact (rounds_large hL).not_ge ((div_le_one hp).mp ((hg _ le_rfl).trans (hu _ le_rfl)))

theorem two_times {L : ℝ} {T D : ℕ} (hL : 1 < L) (hD : 1 ≤ D)
    (hT : (D^2000)^(rounds L+1) ≤ T)
    (h : ℕ → ℝ) (ha : 1/L ≤ h T) (hu : ∀ t, 0 < t → h t ≤ 1) :
    ∃ t s : ℕ, D ≤ s ∧ D^2000*s ≤ t ∧ t ≤ T ∧ 1/L ≤ h t ∧ h s ≤ 3/2*h t := by
  let r := D^2000
  have hr : 1 ≤ r := one_le_pow₀ hD
  let f := fun i : ℕ => T / r^i
  have hl (i : ℕ) (hi : i ≤ rounds L) : D ≤ f i := by
    unfold f
    apply (Nat.le_div_iff_mul_le (pow_pos hr _)).mpr
    have hh : D ≤ r := le_self_pow₀ hD (by decide : 2000 ≠ 0)
    exact (Nat.mul_le_mul_right _ hh).trans ((pow_succ' r i).symm.le.trans
      ((Nat.pow_le_pow_right hr (Nat.succ_le_succ hi)).trans hT))
  obtain ⟨i,hi,hi',hj⟩ := select_pair hL (fun i => h (f i))
    (by simpa only [f,pow_zero,Nat.div_one] using ha) (fun i h' => hu _ (hD.trans (hl i h')))
  refine ⟨f i,f (i+1),hl _ hi,?_,Nat.div_le_self _ _,hi',hj⟩
  change r * (T / r^(i+1)) ≤ T / r^i
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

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

private lemma power_lower (n D a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (h : D = n^a) : n^2 ≤ D := h.symm ▸ Nat.pow_le_pow_right hn ha

private lemma shorten (D s t T a : ℕ) (hD : 0 < D) (ha : 10 ≤ a)
    (h : D^a*s ≤ t) (ht : t ≤ T) : D^10*s ≤ T :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD ha)).trans (h.trans ht)

variable {n D T s t : ℕ} {h : ℝ} (B : Schedule n D T s t h)
include B

lemma degree : 100000000 ≤ n := Five.n_of_log _ B.large
lemma log_pos : 0 < log n := by linarith only [B.large]

lemma growth : n^2 ≤ D := by
  have hn : 0 < n := (by decide : 0 < 100000000).trans_le B.degree
  exact power_lower n D 1000000000000 hn (by decide) B.size

lemma n_le : n ≤ D :=
  (Nat.le_mul_of_pos_right n (show 0 < n by have := B.degree; omega)).trans
    ((sq n).symm.le.trans B.growth)

lemma horizon : 10^12 ≤ D := by
  have h := Nat.pow_le_pow_left B.degree 2
  exact le_trans (by norm_num : 10^12 ≤ (100000000:ℕ)^2) (h.trans B.growth)

lemma big : 100 ≤ D := (by decide : 100 ≤ 10^12).trans B.horizon
lemma Dpos : 0 < D := (by decide : 0 < 100).trans_le B.big
lemma spos : 0 < s := B.Dpos.trans_le B.lower

lemma order_length : D^10*s ≤ T := by
  exact shorten D s t T 2000 B.Dpos (by decide) B.spacing B.upper

lemma earlier : s ≤ t := by
  have hD : 1 ≤ D^2000 := one_le_pow₀ B.Dpos
  exact (Nat.le_mul_of_pos_left s hD).trans B.spacing

lemma s_le : s ≤ T := B.earlier.trans B.upper
lemma Tbig : 2 ≤ T := ((by decide : 2 ≤ 100).trans B.big).trans (B.lower.trans B.s_le)

lemma hpos : 0 < h := lt_of_lt_of_le (one_div_pos.mpr B.log_pos) B.top

lemma hmul : 1 ≤ h*(n:ℝ) := by
  have hh := (div_le_iff₀ B.log_pos).mp B.top
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 100000000).trans_le B.degree)
  exact hh.trans (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hn).trans
    (sub_le_self _ zero_le_one)) B.hpos.le)

lemma log_rank : 2/h ≤ 2*log n := by
  rw [div_le_iff₀ B.hpos]
  linarith only [(div_le_iff₀ B.log_pos).mp B.top]

theorem loss : 12 ≤ (D:ℝ)*h^2 := by
  have hn : (12:ℝ) ≤ n := by exact_mod_cast ((by decide : 12 ≤ 100000000).trans B.degree)
  have hc : (n:ℝ)^3 ≤ D := by
    rw [B.size,Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith only [hn]) (by decide)
  have hs := pow_le_pow_left₀ zero_le_one B.hmul 2
  calc
    _ ≤ 12 * (h*n)^2 := by linarith only [hs]
    _ ≤ n * (h*n)^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = (n:ℝ)^3 * h^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem ratio : (s:ℝ)/t ≤ h^2/12 * (1/(D:ℝ)^1999) := by
  have hp : (0:ℝ) < D := by exact_mod_cast B.Dpos
  have ht : (0:ℝ) < t := by exact_mod_cast B.spos.trans_le B.earlier
  have hs : (D:ℝ)^2000*s ≤ t := by exact_mod_cast B.spacing
  calc
    _ ≤ 1/(D:ℝ)^2000 := by
      rw [div_le_div_iff₀ ht (by positivity),one_mul,mul_comm]
      exact hs
    _ ≤ _ := by
      rw [show (D:ℝ)^2000 = D^1999*(D:ℝ) by rw [pow_succ]]
      field_simp
      linarith only [B.loss]

end Schedule
end
end Walk

end

-- WalkDefect.lean
section

/-! # The shorter walk almost preserves the chosen subspace

The triangular comparison gives both a lower bound on the projected
step covariance and an upper bound on the expected squared defect.
-/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

open Module
variable [FiniteDimensional ℝ E] {n D s t : ℕ} {h : ℝ} {U : Submodule ℝ E}

theorem peak_compare (P : M.Peak t h U) (hp : 0 < s) (hs : s ≤ t) :
    (finrank ℝ U:ℝ)*h/2 ≤ (∑ i ∈ range s, M.K i (fun x => ‖U.starProjection x‖^2))/s ∧
    h^2/12 * M.avg s (fun g => ‖Gap.defect U (M.ρ g)‖^2) ≤ (s:ℝ)/t := by
  let φ := fun x => ‖U.starProjection x‖^2
  have hu (x : E) : φ x ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _)
    (U.norm_starProjection_apply_le x) _
  have hm (g : Perm V) : M.H t (fun x => φ (M.ρ g x)) ≤ M.H t φ :=
    (le_add_of_nonneg_right (by positivity : 0 ≤
      h^2/12 * ‖Gap.defect U (M.ρ g)‖^2)).trans (P.gap (M.ρ g))
  obtain ⟨hl,hr⟩ := M.H_restrict hp hs (fun _ => sq_nonneg _) hu hm
  refine ⟨P.mass.trans hl,le_trans ?_ hr⟩
  have hh := M.avg_le s (f := fun g => M.H t (fun x => φ (M.ρ g x)) +
    h^2/12 * ‖Gap.defect U (M.ρ g)‖^2) (g := fun _ => M.H t φ)
    (fun g => P.gap (M.ρ g))
  rw [M.avg_add,M.avg_mul,M.avg_const,add_comm] at hh
  exact le_sub_iff_add_le.mpr hh

theorem defect_bound (B : Schedule n D T s t h) (P : M.Peak t h U) :
    (∑ q : Fin s → S, trials M.w q * ‖Gap.defect U (M.ρ (value s q))‖^2) ≤
      1/(D:ℝ)^1999 := by
  have hh := ((M.peak_compare P B.spos B.earlier).2).trans B.ratio
  exact le_of_mul_le_mul_left hh (by have := B.hpos; positivity)

end
end Walk.Model

end

-- WalkVariance.lean
section

/-! # Summing the one-step errors for a fixed test -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma eps_bound (ht : 2 ≤ T) : 3*√(T:ℝ)*M.eps ≤ 1/4 := by
  have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
  have hp : 12 ≤ (T:ℝ)^19 :=
    le_trans (by norm_num : (12:ℝ) ≤ 2^19) (pow_le_pow_left₀ (by norm_num) ht' 19)
  have hs := M.small_eps le_rfl (by omega)
  rw [← one_div] at hs
  have hu : (1:ℝ)/(T:ℝ)^19 ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) hp
  linarith only [hu,hs]

lemma expected_norm (j : ℕ)
    (h : M.variance j (fun x => ‖x‖^2) ≤ (9/4)*j) :
    M.avg j (fun g => ‖M.b g‖) ≤ (3/2)*√(j:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact (M.avg_sq _ _).trans (h.trans_eq (by ring))

theorem length_bound (ht : 2 ≤ T) (j : ℕ) (hj : j ≤ T) :
    M.variance j (fun x => ‖x‖^2) ≤ (9/4)*j := by
  induction j with
  | zero => simp [variance,M.avg_zero,M.zero]
  | succ j ih =>
    have hj' := le_trans (Nat.le_succ j) hj
    have h := M.discrepancy (LinearMap.id : E →ₗ[ℝ] E) zero_le_one
      (fun x => by simp) j
    unfold sqTest at h
    simp only [LinearMap.id_apply,M.K_norm,one_pow,mul_one] at h
    have he := (M.expected_norm j (ih hj')).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hj')) (by norm_num))
    have hu := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left he
      (mul_nonneg (by norm_num) M.eps_nn)))
    rw [Nat.cast_succ]
    linarith only [hu,ih hj',M.eps_bound ht]

theorem error_total (Q : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ x, ‖Q x‖ ≤ c * ‖x‖) (ht : 2 ≤ T)
    (t : ℕ) (ht' : t ≤ T) (j : ℕ) (hj : j ≤ t) :
    |M.variance j (sqTest Q) - ∑ i ∈ range j, M.K i (sqTest Q)| ≤
      j * (3 * √(t:ℝ) * M.eps * c^2) := by
  induction j with
  | zero => simp [variance,M.avg_zero,M.zero,sqTest]
  | succ j ih =>
    have hj' := le_trans (Nat.le_succ j) hj
    have he := (M.expected_norm j (M.length_bound ht j (hj'.trans ht'))).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hj')) (by norm_num))
    have hh := (M.discrepancy Q hc hQ j).trans (mul_le_mul_of_nonneg_left he
      (mul_nonneg (by positivity) M.eps_nn))
    rw [sum_range_succ,Nat.cast_succ,abs_le]
    obtain ⟨u₁,u₂⟩ := abs_le.mp (ih hj')
    obtain ⟨v₁,v₂⟩ := abs_le.mp hh
    constructor <;> linarith only [u₁,u₂,v₁,v₂]

theorem projection_error (Q : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ x, ‖Q x‖ ≤ c * ‖x‖) (ht : 2 ≤ T)
    {t : ℕ} (hp : 0 < t) (ht' : t ≤ T) :
    |(∑ q : Fin t → S, trials M.w q * ‖Q (M.block t q)‖^2) -
      (∑ i ∈ range t, M.K i (sqTest Q)) / t| ≤ 3 * √(t:ℝ) * M.eps * c^2 := by
  have h : (∑ q : Fin t → S, trials M.w q * ‖Q (M.block t q)‖^2) =
      M.variance t (sqTest Q) / t := by
    unfold variance avg sqTest
    rw [sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [block,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
      sq_sqrt (by positivity),div_eq_mul_inv]
    ring
  rw [h,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ t by positivity),div_le_iff₀ (by positivity)]
  exact (M.error_total Q hc hQ ht t ht' t le_rfl).trans_eq (mul_comm _ _)

end
end Walk.Model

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

theorem directional_bound (ht : 2 ≤ T) {t : ℕ} (hp : 0 < t) (ht' : t ≤ T)
    {h : ℝ} (hu : ∀ x : E, M.H t (fun y => ⟪x,y⟫^2) ≤ h * ‖x‖^2) (x : E) :
    (∑ q : Fin t → S, trials M.w q * ⟪x,M.block t q⟫^2) ≤
      (4*h + 3*√(t:ℝ)*M.eps) * ‖x‖^2 := by
  have hQ (y : E) : ‖direction x y‖ ≤ ‖x‖ * ‖y‖ := by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hd := M.projection_error _ (norm_nonneg x) hQ ht hp ht'
  have he (y : E) : ‖direction x y‖^2 = ⟪x,y⟫^2 := by
    rw [Real.norm_eq_abs,sq_abs]
    rfl
  unfold sqTest at hd
  simp only [he] at hd
  have ha := M.H_upper (φ := fun y => ⟪x,y⟫^2) hp (fun _ => sq_nonneg _)
  linarith only [(le_abs_self _).trans hd,ha,hu x]

theorem variance_lower (ht : 2 ≤ T) {t : ℕ} (hp : 0 < t) (ht' : t ≤ T) :
    2 - 3*√(t:ℝ)*M.eps ≤ ∑ q : Fin t → S, trials M.w q * ‖M.block t q‖^2 := by
  have hd := M.projection_error (LinearMap.id : E →ₗ[ℝ] E) zero_le_one
    (fun x => by simp) ht hp ht'
  have ht₀ : (0:ℝ) < t := by exact_mod_cast hp
  have hi : (t:ℝ)*2 / t = 2 := by field_simp
  unfold sqTest at hd
  simp only [LinearMap.id_apply,M.K_norm,sum_const,card_range,nsmul_eq_mul,hi,
    one_pow,mul_one] at hd
  linarith only [(neg_le_abs _).trans hd]

end
end Walk.Model

end

-- WalkProjected.lean
section

/-! # Projected variance and directional control for shorter blocks -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

open Module
variable {n D s t : ℕ} {h : ℝ}

theorem short_direction {a : ℕ → ℝ} [FiniteDimensional ℝ E]
    (B : Schedule n D T s t h) (A : M.Profile a) (hs : a s ≤ 3/2*h) (x : E) :
    (∑ q : Fin s → S, trials M.w q * ⟪x,M.block s q⟫^2) ≤
      (6*h + 3*√(s:ℝ)*M.eps) * ‖x‖^2 := by
  refine (M.directional_bound B.Tbig B.spos B.s_le (A.bound s B.spos) x).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg _)

theorem projected_block [FiniteDimensional ℝ E] {U : Submodule ℝ E}
    (B : Schedule n D T s t h) (P : M.Peak t h U) :
    (finrank ℝ U:ℝ)*h/2 - 3*√(s:ℝ)*M.eps ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2 := by
  have hQ (x : E) : ‖U.starProjection.toLinearMap x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact U.norm_starProjection_apply_le x
  have hu := M.projection_error _ zero_le_one hQ B.Tbig B.spos B.s_le
  unfold sqTest at hu
  simp only [ContinuousLinearMap.coe_coe,one_pow,mul_one] at hu
  have hl := (M.peak_compare P B.spos B.earlier).1
  linarith only [hl,(neg_le_abs _).trans hu]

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

theorem time_large {R : ℝ} (hn : 100000000 ≤ log n)
    (hr : 10^20 * log n * log (log n) ≤ R) :
    n^10 ≤ ⌊exp R⌋₊ := by
  have hl : 0 < log n := by linarith
  have ht : 1 ≤ log (log n) := by
    rw [le_log_iff_exp_le hl]
    linarith only [hn,Real.exp_one_lt_d9]
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 100000000).trans_le (Five.n_of_log _ hn))
  apply Nat.le_floor
  rw [Nat.cast_pow,← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hr,hl,mul_le_mul_of_nonneg_left ht hl.le]

end Walk

end

-- WalkChoice.lean
section

/-! # Either the full block is diffuse or there is a shorter block

The parameter n controls the number of generators and the order
cutoff. The argument choosing the two times is independent of the
degree of the group action.
-/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

variable [FiniteDimensional ℝ E]

theorem dichotomy {n : ℕ} {R : ℝ} (hL : 100000000 ≤ log n)
    (hR : 10^20 * log n * log (log n) ≤ R) (hT : T = ⌊exp R⌋₊) :
    (∀ x : E, M.H T (fun y => ⟪x,y⟫^2) ≤ 1/log n * ‖x‖^2) ∨
    ∃ (D s t : ℕ) (h : ℝ) (U : Submodule ℝ E),
      Schedule n D T s t h ∧ M.Peak t h U ∧
      ∀ x : E, (∑ q : Fin s → S, trials M.w q * ⟪x,M.block s q⟫^2) ≤
        (6*h + 3*√(s:ℝ)*M.eps)*‖x‖^2 := by
  have hn : 2 ≤ n := (by decide : 2 ≤ 100000000).trans (n_of_log _ hL)
  have hl : 1 < log n := by linarith only [hL]
  have ht : 0 < T := lt_of_lt_of_le (pow_pos (by omega : 0 < n) 10)
    ((time_large hL hR).trans_eq hT.symm)
  obtain ⟨a,A⟩ := M.has_profile
  by_cases h : a T ≤ 1/log n
  · exact Or.inl fun x => (A.bound T ht x).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  let D := n^1000000000000
  have hd : 1 ≤ D := one_le_pow₀ (by omega : 1 ≤ n)
  have hll : 1 ≤ log (log n) := by
    rw [le_log_iff_exp_le (by linarith only [hl])]
    linarith only [hL,Real.exp_one_lt_d9]
  have hb := (rounds_budget (D := D) hn hll hR rfl).trans_eq hT.symm
  obtain ⟨t,s,h₁,h₂,h₃,h₄,h₅⟩ := two_times hl hd hb a (le_of_not_ge h) A.upper
  have B : Schedule n D T s t (a t) := ⟨hL,rfl,h₁,h₂,h₃,h₄⟩
  obtain ⟨U,P⟩ := A.peak t (B.spos.trans_le B.earlier) B.hpos
  exact Or.inr ⟨D,s,t,a t,U,B,P,M.short_direction B A h₅⟩

end
end Walk.Model

end
