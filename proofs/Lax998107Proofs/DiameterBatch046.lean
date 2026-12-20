import Lax998107Proofs.DiameterBatch045
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch042
import Lax998107Proofs.SixMix
import Lax998107Proofs.BootstrapMix
import Lax998107Proofs.DiameterBatch037
import Lax998107Proofs.DiameterBatch035
import Lax998107Proofs.DiameterBatch044

namespace Lax998107Proofs

-- HexPrefixModel.lean
section

/-! # The one- and two-point orbits of the model law -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.Lax998107Proofs.Complement Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

lemma maps_out {g : Perm V} (h : fixes P g) {x : V} (hx : x ∈ outside P) :
    g x ∈ outside P := by
  refine mem_outside.mpr fun j he => mem_outside.mp hx j ?_
  exact g.injective (he.trans (h j).symm)

def point (p : Prob V) (x y : V) := p.E (fun g => if g x = y then 1 else 0)

def joint (p : Prob V) (a x t v : V) :=
  p.E (fun g => if g a = t ∧ g x = v then 1 else 0)

def moved (p : Prob V) (a : V) := p.E (fun g => if g a ≠ a then 1 else 0)

variable (p : Prob V)

lemma point_nn (x y : V) : 0 ≤ point p x y := by
  refine sum_nonneg fun g _ => mul_nonneg (p.nonneg g) ?_
  change (0:ℝ) ≤ if g x = y then 1 else 0
  split <;> norm_num

lemma joint_nn (a x t v : V) : 0 ≤ joint p a x t v := by
  refine sum_nonneg fun g _ => mul_nonneg (p.nonneg g) ?_
  change (0:ℝ) ≤ if g a = t ∧ g x = v then 1 else 0
  split <;> norm_num

lemma point_sum (x : V) (f : V → ℝ) :
    (∑ t, point p x t * f t) = p.E (fun g => f (g x)) := by
  simp only [point,Prob.E,sum_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]

lemma point_one (x : V) : ∑ t, point p x t = 1 := by
  simpa only [mul_one,Prob.E_const] using point_sum p x (fun _ => 1)

lemma joint_sum (a x t : V) (U : Finset V) (f : V → ℝ) :
    (∑ v ∈ U, joint p a x t v * f v) =
    p.E (fun g => if g a = t then (if g x ∈ U then f (g x) else 0) else 0) := by
  simp only [joint,Prob.E,sum_mul,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : g a = t
  · simp [h]
  · simp [h]

lemma joint_mass (a x t : V) (U : Finset V) :
    ∑ v ∈ U, joint p a x t v ≤ point p a t := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun v _ _ => joint_nn p a x t v)).trans_eq ?_
  simpa only [point,mem_univ,↓reduceIte,mul_one] using joint_sum p a x t univ (fun _ => 1)

variable (W : Witness S R P)

lemma conjugate_point (b : Perm V) (hb : fixes P b) (f : Perm V → ℝ) :
    W.ρ.E f = W.ρ.E (fun g => f (b*g*b⁻¹)) := by
  unfold Prob.E
  let e := (Equiv.mulLeft b).trans (Equiv.mulRight b⁻¹)
  refine (Equiv.sum_comp e (fun g => W.ρ.w g * f g)).symm.trans ?_
  exact sum_congr rfl fun g _ => congrArg (· * f (e g)) (W.symm b hb g)

lemma fix_swap {a b : V} (ha : a ∈ outside P) (hb : b ∈ outside P) :
    fixes P (swap a b) :=
  fun j => swap_apply_of_ne_of_ne (mem_outside.mp ha j).symm (mem_outside.mp hb j).symm

omit [Fintype V] [DecidableEq V] in
lemma swap_event {b : Perm V} {a x y z : V} (ha : b a = x) (hy : b y = z) (g : Perm V) :
    (b*g*b⁻¹) x = z ↔ g a = y := by
  rw [← ha,← hy,Perm.mul_apply,show b⁻¹ (b a) = a from b.symm_apply_apply a,Perm.mul_apply]
  exact b.injective.eq_iff

lemma moved_same {a b : V} (ha : a ∈ outside P) (hb : b ∈ outside P) :
    moved W.ρ a = moved W.ρ b := by
  rw [moved,moved,conjugate_point W (swap a b) (fix_swap ha hb)]
  have he : swap a b b = a := swap_apply_right _ _
  simp only [ne_eq,swap_event he he]

lemma point_same {a v r : V} (hv : v ∈ (outside P).erase a) (hr : r ∈ (outside P).erase a) :
    point W.ρ a v = point W.ρ a r := by
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  obtain ⟨hr',hr⟩ := mem_erase.mp hr
  rw [point,point,conjugate_point W (swap v r) (fix_swap hv hr)]
  have he : swap v r r = v := swap_apply_right _ _
  have ha : swap v r a = a := swap_apply_of_ne_of_ne hv'.symm hr'.symm
  simp only [swap_event ha he]

def away (X : Finset V) (a x t : V) := ((X.erase a).erase x).erase t

lemma joint_same {a x t v r : V} (hv : v ∈ away (outside P) a x t)
    (hr : r ∈ away (outside P) a x t) :
    joint W.ρ a x t v = joint W.ρ a x t r := by
  simp only [away,mem_erase] at hv hr
  rw [joint,joint,conjugate_point W (swap v r) (fix_swap hv.2.2.2 hr.2.2.2)]
  have he : swap v r r = v := swap_apply_right _ _
  have ha : swap v r a = a := swap_apply_of_ne_of_ne hv.2.2.1.symm hr.2.2.1.symm
  have hx : swap v r x = x := swap_apply_of_ne_of_ne hv.2.1.symm hr.2.1.symm
  have ht : swap v r t = t := swap_apply_of_ne_of_ne hv.1.symm hr.1.symm
  simp only [swap_event ha ht,swap_event hx he]

lemma rho_congr (f h : Perm V → ℝ) (he : ∀ g, fixes P g → g.support.card = W.d → f g = h g) :
    W.ρ.E f = W.ρ.E h := by
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : W.ρ.w g = 0
  · simp only [hg,zero_mul]
  rw [he g (W.model g hg).1 (W.model g hg).2]

theorem movement {a : V} (ha : a ∈ outside P) :
    ((outside P).card:ℝ) * moved W.ρ a = W.d := by
  calc
    _ = ∑ b ∈ outside P, moved W.ρ b := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun b hb => moved_same W ha hb
    _ = W.ρ.E (fun g => ∑ b ∈ outside P, if g b ≠ b then (1:ℝ) else 0) := by
      simp only [moved,Prob.E,mul_sum]
      rw [sum_comm]
    _ = W.ρ.E (fun _ => W.d) := by
      refine rho_congr W _ _ fun g hg hd => ?_
      have hs : (outside P).filter (fun b => g b ≠ b) = g.support := by
        ext b
        rw [mem_filter,Perm.mem_support]
        refine ⟨And.right,fun h => ⟨mem_outside.mpr ?_,h⟩⟩
        rintro j rfl
        exact h (hg j)
      rw [← sum_filter,hs,sum_const,hd,nsmul_eq_mul,mul_one]
    _ = _ := Prob.E_const _ _

lemma moved_sum {a : V} (ha : a ∈ outside P) :
    (∑ v ∈ (outside P).erase a, point W.ρ a v) = moved W.ρ a := by
  refine Eq.trans (b := W.ρ.E (fun g =>
    if g a ∈ (outside P).erase a then 1 else 0)) ?_ ?_
  · simp only [point,Prob.E,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => by rw [sum_ite_eq]
  · exact rho_congr W _ _ fun g hg _ => by simp only [mem_erase,maps_out hg ha,and_true]

lemma moved_rate {a v : V} (ha : a ∈ outside P) (hv : v ∈ (outside P).erase a) :
    (((outside P).erase a).card:ℝ) * point W.ρ a v = moved W.ρ a := by
  rw [← moved_sum W ha,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hr => point_same W hv hr

lemma point_upper {a v : V} (hv : v ∈ (outside P).erase a) :
    (((outside P).erase a).card:ℝ) * point W.ρ a v ≤ 1 := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_congr rfl (fun _ hr => point_same W hv hr)).le.trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => point_nn _ _ _)).trans_eq (point_one _ _)

lemma joint_upper {a x t v : V} (hv : v ∈ away (outside P) a x t) :
    ((away (outside P) a x t).card:ℝ) * joint W.ρ a x t v ≤ point W.ρ a t := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl (fun _ hr => joint_same W hv hr)).le.trans (joint_mass _ _ _ _ _)

lemma model_true {a : V} (ha : a ∈ outside P) (f : V → ℝ) :
    W.ρ.E (fun g => if g a = a then 0 else f (g a)) =
      ∑ v ∈ (outside P).erase a, point W.ρ a v * f v := by
  calc
    _ = W.ρ.E (fun g => if g a ∈ (outside P).erase a then f (g a) else 0) := by
      refine rho_congr W _ _ fun g hg _ => ?_
      simp only [mem_erase,maps_out hg ha,and_true,ite_not]
    _ = _ := by
      rw [← point_sum W.ρ a (fun v => if v ∈ (outside P).erase a then f v else 0)]
      simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]

lemma model_false {a x : V} (f : V → V → ℝ) :
    W.ρ.E (fun g => if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0) =
      ∑ t, ∑ v ∈ away (outside P) a x t, joint W.ρ a x t v * f t v := by
  simp_rw [joint_sum]
  unfold Prob.E
  rw [sum_comm (s := univ) (t := univ) (f := fun t g =>
    W.ρ.w g * (if g a = t then (if g x ∈ away (outside P) a x t then f t (g x) else 0) else 0))]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]

lemma model_upper {a x : V} {f : V → V → ℝ} (hn : 0 < (Fintype.card V:ℝ))
    (hX : Fintype.card V + 12 ≤ 3*(outside P).card)
    (hf : ∀ t v, 0 ≤ f t v)
    (hs : ∀ t, ∑ v ∈ outside P, f t v ≤ 2*Fintype.card V) :
    W.ρ.E (fun g => if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0) ≤ 6 := by
  rw [model_false]
  have hh (t : V) : (∑ v ∈ away (outside P) a x t, joint W.ρ a x t v * f t v) ≤
      point W.ρ a t * 6 := by
    let U := away (outside P) a x t
    have hu : Fintype.card V ≤ 3*U.card := by
      have he (Y : Finset V) (z : V) : Y.card ≤ (Y.erase z).card + 1 := by
        by_cases h : z ∈ Y
        · rw [card_erase_of_mem h]; omega
        rw [erase_eq_of_notMem h]; omega
      have h₁ := he (outside P) a
      have h₂ := he ((outside P).erase a) x
      have h₃ := he (((outside P).erase a).erase x) t
      unfold U away
      omega
    have hp := point_nn W.ρ a t
    have he (v : V) (hv : v ∈ U) :
        (Fintype.card V:ℝ) * (joint W.ρ a x t v * f t v) ≤ (3 * point W.ρ a t) * f t v := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hf t v)
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (Fintype.card V:ℝ) ≤ 3*U.card)
        (joint_nn _ _ _ _ _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (joint_upper W hv) (by norm_num)
    have hb : (∑ v ∈ U, f t v) ≤ 2*Fintype.card V :=
      (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans
        ((erase_subset _ _).trans (erase_subset _ _))) (fun _ _ _ => hf _ _)).trans (hs t)
    have hg := sum_le_sum he
    rw [← mul_sum,← mul_sum] at hg
    apply le_of_mul_le_mul_left _ hn
    exact hg.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
  exact (sum_le_sum (s := univ) (fun t _ => hh t)).trans_eq
    (by rw [← sum_mul,point_one,one_mul])

end
end HexPrefix

/-! # Transferring the decoding test from the invariant law -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.Lax998107Proofs.Complement Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S C : Finset (Perm V)} {R i : ℕ} {P : Tuple V i} {α : ℝ} {u : V → V → ℝ}

structure Weights (P : Tuple V i) (C : Finset (Perm V)) (u : V → V → ℝ) (α : ℝ) : Prop where
  nn : ∀ r y, 0 ≤ u r y
  le : ∀ r y, u r y ≤ 1
  exp : ∀ r, ∑ y ∈ outside P, Real.exp (log (Fintype.card V)*u r y) ≤ 2*Fintype.card V
  mean : ∀ c ∈ C, α*(outside P).card ≤ ∑ v ∈ outside P, u (c⁻¹ v) v

variable (W : Witness S R P) (w : Weights P C u α)
    (hn : 0 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (hX : Fintype.card V + 12 ≤ 3*(outside P).card)
    (hα : 20 ≤ α*(outside P).card)

omit [DecidableEq V] in
include hn hL in
lemma small_error : (Fintype.card V:ℝ) * error (Fintype.card V) ≤ 1 := by
  rw [error,← exp_log hn,log_exp,← exp_add,exp_le_one_iff]
  nlinarith only [hL]

omit [DecidableEq V] in
include hL in
lemma width_two : 2 ≤ width (Fintype.card V) := by
  exact_mod_cast (show (2:ℝ) ≤ (width (Fintype.card V):ℝ) from
    le_trans (by linarith only [hL]) (Nat.le_ceil _))

include w in
lemma sample_range (a x : V) (c g : Perm V) :
    0 ≤ sample u a x c g ∧ sample u a x c g ≤ 1 := by
  unfold sample stat
  split
  · norm_num
  exact ⟨w.nn _ _,w.le _ _⟩

include w in
lemma true_lower {a : V} (ha : a ∈ outside P) {c : Perm V} (hc : c ∈ C) :
    α*(outside P).card - 1 ≤ 2*(outside P).card * W.ρ.E (sample u a a c) := by
  let f (v : V) := u (c⁻¹ v) v
  let X := outside P
  have hXn : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,ha⟩)
  have hmv : 1/2 ≤ moved W.ρ a := by
    apply le_of_mul_le_mul_left _ hXn
    rw [movement W ha]
    have hm : 51*(Fintype.card V:ℝ) < 100*W.d := by exact_mod_cast W.many
    linarith only [hm,Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X),hXn]
  have hs : α*X.card - 1 ≤ ∑ v ∈ X.erase a, f v := by
    have he := add_sum_erase X f ha
    have hu : f a ≤ 1 := w.le _ _
    have hv : α*X.card ≤ ∑ v ∈ X, f v := w.mean c hc
    linarith only [he,hu,hv]
  change α*X.card - 1 ≤ 2*X.card * W.ρ.E (fun g => if g a = a then 0 else f (g a))
  rw [model_true W ha]
  have hb (v : V) (hv : v ∈ X.erase a) :
      f v ≤ 2*X.card*(point W.ρ a v * f v) := by
    have hu := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (erase_subset a X))) (point_nn W.ρ a v)
    have he := moved_rate W ha hv
    have h : 1 ≤ 2*X.card*point W.ρ a v := by
      unfold X at *
      linarith only [hmv,hu,he]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (w.nn _ _) h
  rw [mul_sum]
  exact hs.trans (sum_le_sum hb)

include w hn hL hα in
lemma true_expect {a : V} (ha : a ∈ outside P) {c : Perm V} (hc : c ∈ C) :
    W.κ.E (fun g => exp (-sample u a a c g)) ≤ exp (-α/10) := by
  have h := W.approx {a} (by rw [card_singleton]; exact le_trans (by decide) (width_two hL))
    (sample u a a c) (fun g h e => by unfold sample stat; rw [e a (mem_singleton_self _)])
    (fun g => by
      obtain ⟨hn,hu⟩ := sample_range w a a c g
      rw [abs_of_nonneg hn]
      exact hu)
  have ht := true_lower W w ha hc
  have hu := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h)
    (Nat.cast_nonneg (α:=ℝ) (outside P).card)
  have he := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (outside P)))
    (show 0 ≤ error (Fintype.card V) from (exp_pos _).le)).trans (small_error hn hL)
  apply true_score (fun g => (sample_range w a a c g).1) (fun g => (sample_range w a a c g).2)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ⟨a,ha⟩))
  linarith only [hu,he,ht,hα]

include w hn hL hX in
lemma false_model {a x : V} (ha : a ∈ outside P) (hx : x ∈ outside P) (hne : x ≠ a)
    (c : Perm V) :
    W.ρ.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ 10 := by
  let n := (Fintype.card V:ℝ)
  let f (t v : V) := exp (log n * u (c⁻¹ t) v)
  let F (g : Perm V) := exp (log n * sample u a x c g)
  let H (g : Perm V) := if g x ∈ away (outside P) a x (g a) then f (g a) (g x) else 0
  have hH (g : Perm V) : 0 ≤ H g := by unfold H; split; exact (exp_pos _).le; exact le_rfl
  have hF (g : Perm V) : F g ≤ n := by
    refine (exp_le_exp.mpr (mul_le_of_le_one_right
      (by unfold n; linarith only [hL] : 0 ≤ log n) (sample_range w a x c g).2)).trans_eq ?_
    exact exp_log hn
  have he (g : Perm V) (hg : fixes P g) :
      F g ≤ 1 + n*(if g x = a then 1 else 0) + H g := by
    by_cases ht : g x = a
    · simp only [ht,↓reduceIte,mul_one]
      linarith only [hF g,hH g]
    simp only [ht,↓reduceIte,mul_zero,add_zero]
    by_cases hv : g x = x
    · have : F g = 1 := by simp [F,sample,stat,hv]
      rw [this]
      exact le_add_of_nonneg_right (hH g)
    have hu : g x ∈ away (outside P) a x (g a) :=
      mem_erase.mpr ⟨g.injective.ne hne,
        mem_erase.mpr ⟨hv,mem_erase.mpr ⟨ht,maps_out hg hx⟩⟩⟩
    have : H g = F g := by simp [H,hu,F,sample,stat,hv,f]
    rw [this]
    exact le_add_of_nonneg_left zero_le_one
  have hr := model_upper W (a:=a) (x:=x) (f:=f) hn hX
    (fun _ _ => (exp_pos _).le) (fun t => w.exp (c⁻¹ t))
  have hp := point_upper W (a:=x) (v:=a) (mem_erase.mpr ⟨hne.symm,ha⟩)
  have hs : n ≤ 3*(((outside P).erase x).card:ℝ) := by
    unfold n
    exact_mod_cast (show Fintype.card V ≤ 3*((outside P).erase x).card by
      rw [card_erase_of_mem hx]; omega)
  have hg := mul_le_mul_of_nonneg_right hs (point_nn W.ρ x a)
  change W.ρ.E F ≤ 10
  calc
    _ ≤ W.ρ.E (fun g => 1 + n*(if g x = a then 1 else 0) + H g) := by
      refine sum_le_sum fun g _ => ?_
      by_cases hb : W.ρ.w g = 0
      · simp [hb]
      exact mul_le_mul_of_nonneg_left (he g (W.model g hb).1) (W.ρ.nonneg g)
    _ = 1 + n*point W.ρ x a + W.ρ.E H := by
      rw [point,← Prob.E_mul]
      simp only [Prob.E,mul_add,sum_add_distrib,mul_one,W.ρ.total]
    _ ≤ 10 := by
      change W.ρ.E H ≤ 6 at hr
      linarith only [hr,hp,hg]

include w hn hL hX in
lemma false_expect {a x : V} (ha : a ∈ outside P) (hx : x ∈ outside P) (hne : x ≠ a)
    (c : Perm V) :
    W.κ.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ exp 100 := by
  let n := (Fintype.card V:ℝ)
  let F (g : Perm V) := exp (log n * sample u a x c g)
  have he (g : Perm V) : F g ≤ n :=
    (exp_le_exp.mpr (mul_le_of_le_one_right
      (by unfold n; linarith only [hL] : 0 ≤ log n) (sample_range w a x c g).2)).trans_eq
      (exp_log hn)
  have hj : ({a,x} : Finset V).card ≤ width (Fintype.card V) := by
    apply le_trans _ (width_two hL)
    rw [card_insert_of_notMem (by simp [hne.symm]),card_singleton]
  have hh := W.approx {a,x} hj (fun g => n⁻¹*F g) (by
    intro g h e
    simp only [F,sample,stat,e a (by simp),e x (by simp)]) (by
      intro g
      have hpos : 0 < n := hn
      have hfg : 0 ≤ F g := (exp_pos _).le
      rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ hpos,mul_one]
      exact he g)
  rw [Prob.E_mul,Prob.E_mul,← mul_sub] at hh
  have hu := (inv_mul_le_iff₀ hn).mp (le_of_abs_le hh)
  change W.κ.E F ≤ exp 100
  have hl : W.ρ.E F ≤ 10 := false_model W w hn hL hX ha hx hne c
  linarith only [hl,hu,small_error hn hL, Real.add_one_le_exp 100]

open WordBall Hexagon BoundaryDecay

def fixball (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) :=
  (ball S R).filter (fun g => onTuple i g P = P)

lemma mem_fixball {c : Perm V} :
    c ∈ fixball S R P ↔ c ∈ ball S R ∧ fixes P c := by
  rw [fixball,mem_filter]
  exact and_congr_right fun _ => ⟨fun h j => congrArg (fun X : Tuple V i => X j) h,
    fun h => Function.Embedding.ext h⟩

lemma apart_word (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12*R))
    (hc : C ⊆ fixball S (2*R) P) : apart (outside P) C := by
  intro a ha c hcc hac
  obtain ⟨ha,haf⟩ := mem_fixball.mp (hc ha)
  obtain ⟨hcc,hcf⟩ := mem_fixball.mp (hc hcc)
  have hq : a⁻¹ * c ∈ ball S (12*R) :=
    ball_mono (by omega : 2*(2*R) ≤ 12*R) (quotient_mem hs hcc ha)
  have hn : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
  have hd : 51 * Fintype.card V < 100 * (a⁻¹ * c).support.card :=
    lt_of_not_ge fun h => hsmall ⟨_,hq,hn,h⟩
  have he : (a⁻¹ * c).support = (outside P).filter (fun y => c y ≠ a y) := by
    ext y
    have ht : (a⁻¹ * c) y = y ↔ c y = a y := a.symm_apply_eq
    rw [Perm.mem_support,mem_filter,ne_eq,ht]
    refine ⟨fun h => ⟨mem_outside.mpr ?_,h⟩,And.right⟩
    rintro j rfl
    exact h ((hcf j).trans (haf j).symm)
  rw [← he]
  have h : 51 * (Fintype.card V:ℝ) < 100 * (a⁻¹ * c).support.card := by exact_mod_cast hd
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

include W w hn hL hX hα in
theorem lemma_eight (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12*R))
    (hc : C ⊆ fixball S (2*R) P) {b : ℕ} (hb : 100*(b:ℝ) ≤ log (Fintype.card V))
    (ha : 1000 ≤ b*α) :
    C.card^(b+1) ≤ 2*(fixball S (8*R) P).card^b := by
  have ht : Tests (outside P) W.κ C u α :=
    ⟨fun c h _ => maps_out (mem_fixball.mp (hc h)).2,
      fun _ h _ h' => true_expect W w hn hL hα h h',
      fun _ h _ h' hne c _ => false_expect W w hn hL hX h h' hne c⟩
  refine code_bound ht hn (by linarith only [hL]) hb ha (apart_word hs hsmall hc) _ ?_
  intro c h d hd g hg
  obtain ⟨h,hcf⟩ := mem_fixball.mp (hc h)
  obtain ⟨hd,hdf⟩ := mem_fixball.mp (hc hd)
  refine mem_fixball.mpr ⟨ball_mono (by omega : 2*R+(4*R+2*R) ≤ 8*R)
    (WordBall.mul_mem (WordBall.inv_mem hs h) (WordBall.mul_mem (W.supported g hg) hd)),?_⟩
  intro j
  change c.symm (g (d (P j))) = P j
  rw [hdf,(W.fixed g hg).1,c.symm_apply_eq]
  exact (hcf j).symm

end
end HexPrefix

end

-- HexPrefixResample.lean
section

/-! # Resampling a word after revealing its restriction to a set -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (p : Prob V) (q : Finset V) (g : Perm V)

def same (q : Finset V) (a b : Perm V) := ∀ x ∈ q, a x = b x

instance (q : Finset V) (a b : Perm V) : Decidable (same q a b) := by
  unfold same
  infer_instance

def part := ∑ b, if same q g b then p.w b else 0

lemma part_pos (hg : 0 < p.w g) : 0 < part p q g := by
  have H (b : Perm V) (_ : b ∈ (univ : Finset (Perm V))) :
      (0:ℝ) ≤ if same q g b then p.w b else 0 := by split; exact p.nonneg b; exact le_rfl
  have he : same q g g := fun _ _ => rfl
  exact lt_of_lt_of_le (by simpa only [he,↓reduceIte] using hg)
    (single_le_sum H (mem_univ g))

def fresh : Prob V where
  w b := if 0 < part p q g then
      (if same q g b then p.w b else 0) / part p q g
    else if b = g then 1 else 0
  nonneg b := by
    split
    · rename_i hp
      apply div_nonneg _ hp.le
      split; exact p.nonneg b; exact le_rfl
    · split <;> norm_num
  total := by
    by_cases h : 0 < part p q g
    · simp only [h,↓reduceIte,← sum_div]
      exact div_self h.ne'
    · simp [h]

lemma fresh_same (b : Perm V) (hb : (fresh p q g).w b ≠ 0) : same q g b := by
  by_contra h
  have hn : b ≠ g := fun e => h (by subst b; exact fun _ _ => rfl)
  simp [fresh,h,hn] at hb

theorem fresh_balance (b : Perm V) :
    p.w g * (fresh p q g).w b = p.w b * (fresh p q b).w g := by
  have hr : same q b g ↔ same q g b :=
    ⟨fun a x hx => (a x hx).symm,fun a x hx => (a x hx).symm⟩
  by_cases h : same q g b
  · have he : part p q g = part p q b := by
      have hi (u : Perm V) : same q g u ↔ same q b u :=
        ⟨fun a x hx => (h x hx).symm.trans (a x hx),fun a x hx => (h x hx).trans (a x hx)⟩
      simp only [part,hi]
    by_cases ht : 0 < part p q b
    · simp only [fresh,he,ht,h,hr,↓reduceIte]
      ring
    have hg := (p.nonneg g).eq_or_lt.resolve_right (fun e => ht (he ▸ part_pos p q g e))
    have hb := (p.nonneg b).eq_or_lt.resolve_right (fun e => ht (part_pos p q b e))
    simp [← hg,← hb]
  have h₁ : (fresh p q g).w b = 0 := by
    by_contra e; exact h (fresh_same p q g b e)
  have h₂ : (fresh p q b).w g = 0 := by
    by_contra e; exact h (hr.mp (fresh_same p q b g e))
  rw [h₁,h₂,mul_zero,mul_zero]

theorem resample (f : Perm V → ℝ) :
    p.E f = p.E (fun a => (fresh p q a).E f) := by
  unfold Prob.E
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm (f := fun a b => p.w a * (fresh p q a).w b * f b)]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ a, p.w b * (fresh p q b).w a * f b := by
      rw [← sum_mul,← mul_sum,Prob.total,mul_one]
    _ = _ := sum_congr rfl fun a _ => by rw [fresh_balance p q b a]

def row (x y : V) := ∑ b, if b x = y then (fresh p q g).w b else 0

lemma row_nn (x y : V) : 0 ≤ row p q g x y :=
  sum_nonneg fun b _ => by split; exact (fresh p q g).nonneg b; exact le_rfl

lemma row_one (x : V) : ∑ y, row p q g x y = 1 := by
  unfold row
  rw [sum_comm]
  simpa only [sum_ite_eq,mem_univ,↓reduceIte] using (fresh p q g).total

lemma row_le (x y : V) : row p q g x y ≤ 1 :=
  (single_le_sum (fun z _ => row_nn p q g x z) (mem_univ y)).trans_eq (row_one p q g x)

theorem row_sum (x : V) (f : V → ℝ) :
    (∑ y, row p q g x y * f y) = (fresh p q g).E (fun b => f (b x)) := by
  simp only [row,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  rfl

theorem row_outside {x y : V} (hx : x ∉ q) (hy : 0 < row p q g x y) :
    y ∉ q.image g := by
  rintro he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  have h : row p q g x (g u) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    split
    · rename_i hb
      by_contra hne
      exact hx ((b.injective (hb.trans (fresh_same p q g b hne u hu))) ▸ hu)
    · rfl
  exact hy.ne' h

end
end HexPrefix

end

-- HexPrefixSplit.lean
section

/-! # Factor the law of ahb at a revealed prefix

Only the image set under hb needs to be contained in the set on
which the restriction of a is sampled. There is no uniformity
assumption on the choice of this larger set.
-/
namespace HexPrefix
open Finset Equiv Law LowDegree
noncomputable section

structure Extend (V : Type) [Fintype V] [DecidableEq V] where
  d : Finset V → Finset V → ℝ
  nn : ∀ y q, 0 ≤ d y q
  one : ∀ y, ∑ q, d y q = 1
  sub : ∀ y q, d y q ≠ 0 → y ⊆ q

abbrev Trial (V : Type) := Perm V × Finset V × Perm V
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (μ σ : Prob V) (D : Extend V)

lemma swap_E (f : Perm V → Perm V → ℝ) :
    μ.E (fun a => σ.E (f a)) = σ.E (fun b => μ.E (fun a => f a b)) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma congr_E (f g : Perm V → ℝ) (he : ∀ u, μ.w u ≠ 0 → f u = g u) :
    μ.E f = μ.E g := by
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : μ.w u = 0
  · simp only [hu,zero_mul]
  rw [he u hu]

def pre (X : Tuple V k) (j : Fin k) :=
  (univ.filter fun i : Fin k => i.val < j.val).image X

omit [Fintype V] in
lemma pre_mem (X : Tuple V k) (j i : Fin k) (h : i.val < j.val) : X i ∈ pre X j :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

omit [Fintype V] in
lemma pre_next (X : Tuple V k) (j : Fin k) : X j ∉ pre X j := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  obtain rfl := X.injective he
  exact lt_irrefl _ (mem_filter.mp hi).2

def draw (Y : Finset V) (t : Trial V) :=
  σ.w t.1 * (D.d (Y.image t.1) t.2.1 * μ.w t.2.2)

def trans (t : Trial V) (x y : V) := row μ t.2.1 t.2.2 (t.1 x) y

def output (b : Perm V) (t : Trial V) := t.2.2 * (t.1 * b)

lemma draw_sum (Y : Finset V) (f : Trial V → ℝ) :
    (∑ t, draw μ σ D Y t * f t) =
      σ.E (fun h => ∑ q, D.d (Y.image h) q * μ.E (fun a => f (h,q,a))) := by
  simp only [draw,Prob.E,Fintype.sum_prod_type,mul_sum,mul_assoc]

lemma draw_one (Y : Finset V) : ∑ t, draw μ σ D Y t = 1 := by
  simpa only [mul_one,Prob.E_const,D.one] using draw_sum μ σ D Y (fun _ => 1)

lemma mix_E (q s : Finset V) (a h b : Perm V) (x : V) (f : V → ℝ) :
    (∑ y, mix (row μ s b x) (trans μ (h,q,a)) y * f y) =
      (fresh μ s b).E (fun v => (fresh μ q a).E (fun u => f (u (h (v x))))) := by
  simp only [mix,trans,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,row_sum]

variable (X : Tuple V k) (j : Fin k) (F : Perm V → V → ℝ)
    (hf : ∀ a b, agree X j.val a b → F a = F b)

def term (X : Tuple V k) (j : Fin k) (F : Perm V → V → ℝ)
    (b : Perm V) (t : Trial V) :=
  ∑ y, mix (row μ (pre X j) b (X j)) (trans μ t) y * F (output b t) y

include hf in
lemma fixed_draw (b h : Perm V) (q : Finset V)
    (hq : ((pre X j).image b).image h ⊆ q) :
    μ.E (fun a => term μ X j F b (h,q,a)) =
    (fresh μ (pre X j) b).E
      (fun v => μ.E (fun u => F (u*(h*v)) ((u*(h*v)) (X j)))) := by
  let M := fresh μ (pre X j) b
  let A (v u : Perm V) := F (u*(h*v)) ((u*(h*v)) (X j))
  have he (a : Perm V) : term μ X j F b (h,q,a) =
      M.E (fun v => (fresh μ q a).E (A v)) := by
    unfold term
    rw [mix_E]
    apply congr_E
    intro v hv
    apply congr_E
    intro u hu
    have hg : agree X j.val (output b (h,q,a)) (u*(h*v)) := by
      intro i hi
      have hs := pre_mem X j i hi
      change a (h (b (X i))) = u (h (v (X i)))
      rw [← fresh_same μ (pre X j) b v hv (X i) hs]
      exact fresh_same μ q a u hu _ (hq (mem_image_of_mem h (mem_image_of_mem b hs)))
    rw [hf _ _ hg]
    rfl
  simp_rw [he]
  rw [swap_E μ M]
  exact congr_E M _ _ fun v _ => (resample μ q (A v)).symm

include hf in
theorem factor (b : Perm V) :
    (∑ t, draw μ σ D ((pre X j).image b) t * term μ X j F b t) =
    (fresh μ (pre X j) b).E
      (fun v => σ.E (fun h => μ.E (fun u => F (u*(h*v)) ((u*(h*v)) (X j))))) := by
  rw [draw_sum,swap_E (fresh μ (pre X j) b) σ]
  apply congr_E
  intro h _
  let Y := ((pre X j).image b).image h
  let r := (fresh μ (pre X j) b).E
    (fun v => μ.E (fun u => F (u*(h*v)) ((u*(h*v)) (X j))))
  refine Eq.trans (b := ∑ q, D.d Y q * r) (sum_congr rfl fun q _ => ?_) ?_
  · by_cases e : D.d Y q = 0
    · change D.d Y q * _ = _
      rw [e,zero_mul,zero_mul]
    exact congrArg (D.d Y q * ·) (fixed_draw μ X j F hf b h q (D.sub Y q e))
  · rw [← sum_mul,D.one,one_mul]

include hf in
theorem split_product :
    ((μ.thenP σ).thenP μ).E (fun u => F u (u (X j))) =
      μ.E (fun b => ∑ t, draw μ σ D ((pre X j).image b) t * term μ X j F b t) := by
  rw [Prob.E_thenP,Prob.E_thenP,resample μ (pre X j)]
  exact congr_E μ _ _ fun b _ => (factor μ σ D X j F hf b).symm

end
end HexPrefix

end

-- HexPrefixSum.lean
section

/-! # Summing the squared loss across the prefix

Use the difference of two consecutive reciprocals. The price is linear
in η even when the final prefix reaches (1−η)T.
-/
namespace HexPrefix
open Real Finset
noncomputable section
variable {η T L : ℝ} {k : ℕ}

def rate (η T : ℝ) (i : ℕ) := η*T / (100*(T-i))

lemma gap_length (hp : 0 < η) (ht : 0 < T) (hk : (k:ℝ) ≤ (1-η)*T) :
    0 < η*T ∧ η*T ≤ T-k :=
  ⟨mul_pos hp ht,by linarith only [hk]⟩

lemma rate_nn (hp : 0 < η) (ht : 0 < T) (hk : (k:ℝ) ≤ (1-η)*T) (i : Fin k) :
    0 ≤ rate η T i.val := by
  have hg := gap_length hp ht hk
  have hi : (i.val:ℝ) < k := by exact_mod_cast i.isLt
  have hh : 0 < T-i.val := by linarith only [hg.1,hg.2,hi]
  unfold rate
  positivity

private lemma reciprocal (x : ℝ) (hx : 1 < x) :
    1/x^2 ≤ 1/(x-1) - 1/x := by
  have hp : 0 < x := zero_lt_one.trans hx
  have hm : 0 < x-1 := by linarith only [hx]
  field_simp
  linarith only [hx]

theorem sum_rate (hp : 0 < η) (ht : 0 < T) (hk : (k:ℝ) ≤ (1-η)*T) :
    (∑ i : Fin k, rate η T i.val ^ 2) ≤ η*T/10000 := by
  let F (i : ℕ) := 1/(T-i)
  have hg := gap_length hp ht hk
  have hs (i : Fin k) :
      rate η T i.val ^ 2 ≤ ((η*T)^2/10000) * (F (i.val+1) - F i.val) := by
    have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast (show i.val+1 ≤ k from i.isLt)
    have hh : 1 < T-i.val := by linarith only [hg.1,hg.2,hi]
    unfold F
    rw [Nat.cast_succ,← sub_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal _ hh) (by positivity))
    unfold rate
    have hx := zero_lt_one.trans hh
    exact le_of_eq (by field_simp; norm_num)
  refine (sum_le_sum (s := univ) fun i _ => hs i).trans ?_
  rw [← mul_sum,telescope F]
  have h0 : 0 ≤ F 0 := by simp [F,ht.le]
  have hh : F k - F 0 ≤ 1/(η*T) :=
    (sub_le_self _ h0).trans (one_div_le_one_div_of_le hg.1 hg.2)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (η*T)^2/10000)).trans_eq
    (by field_simp)

theorem sum_cost (hp : 0 < η) (ht : 0 < T) (hl : 0 < L) (hL : 100 ≤ η*L)
    (hk : (k:ℝ) ≤ (1-η)*T) (hk' : T/2 ≤ k) :
    (∑ i : Fin k, (6 + L * rate η T i.val ^ 2)) ≤ η*k*L/3 := by
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (sum_rate hp ht hk) hl.le,
    mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hk' (mul_pos hp hl).le,Nat.cast_nonneg (α:=ℝ) k]

theorem log_threshold (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) : 10000000000 ≤ log T := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < log L := by linarith only [ha]
  have h₁ := log_le_sub_one_of_pos (by positivity : 0 < L/(10:ℝ)^12)
  rw [log_div hl.ne' (by norm_num),log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  refine le_trans ?_ ((le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht)
  apply (le_div_iff₀ hp).mpr
  linarith only [ha,h₁,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem parameters (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (hu : T ≤ exp L) (he : η = (log T/L)/100000000)
    (hk : k = ⌊(1-η)*T⌋₊) :
    0 < T ∧ 0 < η ∧ 100 ≤ η*L ∧ T/2 ≤ k ∧ (k:ℝ) ≤ (1-η)*T := by
  have hl : 0 < L := by linarith only [hL]
  have hp := (exp_pos _).trans_le ht
  have hlog := log_threshold hL ha ht
  have hlog' := (log_le_iff_le_exp hp).mpr hu
  have hη : 0 < η := by
    rw [he]
    have h : 0 < log T := by linarith only [hlog]
    positivity
  have hx : log T/L * L = log T := div_mul_cancel₀ _ hl.ne'
  have hx' := (div_le_one hl).mpr hlog'
  have hb := Hexagon.Last.prefix_bounds hL ht hu hx (hk.trans (by rw [he]))
  refine ⟨hp,hη,?_,hb.2.1,?_⟩
  · rw [he]; linarith only [hx,hlog]
  rw [hk]
  exact Nat.floor_le (mul_nonneg (by linarith only [he,hx']) hp.le)

end
end HexPrefix

end

-- HexPrefixView.lean
section

/-! # Conditioning the predictor on the two stages of a word

The observation i determines the law of the first image. A finer
observation t determines the transition and the output prefix.
Exceptional observations may be priced separately through e.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section
variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] {k : ℕ}

abbrev size (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  (Fintype.card (Tuple V k):ℝ)

omit [DecidableEq V] in
lemma loss_le {n : ℝ} {p : V → ℝ} (hn : 1 < n) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) : loss n p ≤ log n := by
  have hu (x : V) : p x ≤ 1 := (single_le_sum (fun z _ => hp z) (mem_univ x)).trans_eq ht
  refine (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (excess_le hn (hp x) (hu x)) (hp x)).trans_eq ?_
  rw [← sum_mul,ht,one_mul]

structure View (ν : Prob V) (j : Fin k) (a : ℝ)
    (I J : Type) [Fintype I] [Fintype J] where
  X : I → Tuple V k
  w : I → ℝ
  p : I → V → ℝ
  h : I → J → ℝ
  B : I → J → V → V → ℝ
  g : I → J → Perm V
  e : I → ℝ
  wn : ∀ i, 0 ≤ w i
  wt : ∑ i, w i = size V k
  pn : ∀ i x, 0 ≤ p i x
  pt : ∀ i, ∑ x, p i x = 1
  hn : ∀ i t, 0 ≤ h i t
  ht : ∀ i, ∑ t, h i t = 1
  bn : ∀ i t x y, 0 ≤ B i t x y
  bu : ∀ i t x y, B i t x y ≤ 1
  en : ∀ i, 0 ≤ e i
  et : ∑ i, w i * (e i * (log (Fintype.card V) + 1)) ≤ size V k
  input : ∑ i, w i * loss (Fintype.card V) (p i) ≤ size V k * (a*log (Fintype.card V))
  rows : ∀ i x, 0 < p i x →
    ∑ t, h i t * loss (Fintype.card V) (B i t x) ≤ (a + e i) * log (Fintype.card V)
  pair : ∀ i x z, x ≠ z → 0 < p i x → 0 < p i z →
    ∑ t, h i t * collision (Fintype.card V) (B i t x) (B i t z) ≤ 4 + e i
  split : ∀ f : Tuple V k → Perm V → V → ℝ,
    (∀ X u v, agree X j.val u v → f X u = f X v) →
    (∑ Y, ν.E (fun u => f Y u (u (Y j)))) =
      ∑ i, w i * ∑ t, h i t * ∑ y, mix (p i) (B i t) y * f (X i) (g i t) y

variable {ν : Prob V} {j : Fin k} {a : ℝ} (v : View ν j a I J)
    (hn : 1 < (Fintype.card V:ℝ))

include hn in
lemma predict (X : Tuple V k) (g : Perm V) {p : V → ℝ} (hp : ∀ y, 0 ≤ p y) :
    (∑ y, p y * log ((Fintype.card V:ℝ) * guess ν X j g y)) ≤
      loss (Fintype.card V) p + 1 := by
  refine (sum_le_sum (s := univ) fun y _ => score_le (zero_lt_one.trans hn)
    (hp y) (guess_nn ν X j g y)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (guess_total ν X j g)

include hn in
lemma conditional (i : I) :
    (∑ t, v.h i t * ∑ y, mix (v.p i) (v.B i t) y *
      log ((Fintype.card V:ℝ) * guess ν (v.X i) j (v.g i t) y)) ≤
    loss (Fintype.card V) (v.p i) * a + 5 + v.e i * (log (Fintype.card V)+1) := by
  have h (t : J) (y : V) : 0 ≤ mix (v.p i) (v.B i t) y :=
    sum_nonneg fun x _ => mul_nonneg (v.pn i x) (v.bn i t x y)
  refine (sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left
    (predict (ν:=ν) (j:=j) hn (v.X i) (v.g i t) (h t)) (v.hn i t)).trans ?_
  simp only [mul_add,mul_one,sum_add_distrib,v.ht]
  have hp := mean_product hn (v.pn i) (v.pt i) (v.hn i) (v.bn i) (v.bu i)
    (add_nonneg (by norm_num) (v.en i)) (v.rows i) (v.pair i)
  linarith only [hp,mul_le_mul_of_nonneg_right (loss_le hn (v.pn i) (v.pt i)) (v.en i)]

include hn v in
theorem view_score (ha : 0 ≤ a) :
    (∑ X, ν.E (score ν X j)) ≤ size V k * (6 + log (Fintype.card V)*a^2) := by
  let f (X : Tuple V k) (g : Perm V) (y : V) :=
    log ((Fintype.card V:ℝ) * guess ν X j g y)
  have hf (X : Tuple V k) (u b : Perm V) (h : agree X j.val u b) :
      f X u = f X b := by unfold f; rw [guess_agree ν X j u h]
  unfold score
  rw [v.split f hf]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (conditional v hn i) (v.wn i)).trans ?_
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,v.wt]
  have he := v.et
  simp only [← mul_assoc,← sum_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_right v.input ha]

end
end HexPrefix

end

-- HexRotationDrift.lean
section

/-! # The product center is approximately fixed

To estimate the projection of a translation, test against its
projection and use the bilinear estimate for the same average.
This eliminates the separate family of spectral projections.
-/
namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {F : I → End ℝ E} {b : I → E}
    {ε η δ M N : ℝ}

theorem projected_translation (T : End ℝ E) (z : E)
    (he : 0 ≤ ε) (hz : ‖z‖ ≤ M) (hT : Shrinks T)
    (hs : Stable T ε) (ht : ‖T z‖ ≤ η)
    (hf : ∀ x ∈ Q, ‖T x - x‖ ≤ 8*ε*‖x‖) :
    ‖Q.starProjection z‖ ≤ η + 9*ε*M := by
  let y := Q.starProjection z
  have hy : y ∈ Q := Q.starProjection_apply_mem _
  have hM := (norm_nonneg _).trans hz
  have hη := (norm_nonneg _).trans ht
  by_cases hp : 0 < ‖y‖
  · change ‖y‖ ≤ _
    apply le_of_mul_le_mul_right _ hp
    have hid : ‖y‖^2 = ⟪z,y⟫ := by
      have ha := Q.inner_starProjection_left_eq_right z y
      rw [Q.starProjection_eq_self_iff.mpr hy] at ha
      exact (real_inner_self_eq_norm_sq y).symm.trans ha
    have h₁ := (abs_real_inner_le_norm z (T y-y)).trans
      (mul_le_mul hz (hf y hy) (norm_nonneg _) hM)
    rw [inner_sub_right] at h₁
    have h₂ := (abs_real_inner_le_norm (T z) (T y)).trans
      (mul_le_mul ht (hT y) (norm_nonneg _) hη)
    have h₃ := (hs z y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz he) (norm_nonneg _))
    rw [← sq,hid]
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1]
  exact (not_lt.mp hp).trans (by positivity)

theorem fixes_origin (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (hm : 0 ≤ M) (he : 0 ≤ ε) (i : I) (hs : Stable (F i) ε) (ht : ‖F i (b i)‖ ≤ η)
    (hc : ∀ j, Swaps (F i) (F j) ε)
    (ha : ∀ j, ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η)
    (L : List I) (hl : (L.length:ℝ)*M ≤ N)
    (hQ : ∀ x, ‖chain F L x - Q.starProjection x‖ ≤ ε*‖x‖)
    (hx : ∀ x ∈ Q, ‖F i x - x‖ ≤ 8*ε*‖x‖) :
    ‖b i + F i (origin F b L) - origin F b L‖ ≤
      L.length*(η + ε*N) + (η + 10*ε*M) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (origin F b L + chain F L (b i)) _).trans
    (add_le_add (origin_swap hf hb hm he i hc ha L hl) ?_)
  rw [add_sub_cancel_left]
  have hp := projected_translation _ _ he (hb i) (hf i) hs ht hx
  have h₁ := (hQ (b i)).trans (mul_le_mul_of_nonneg_left (hb i) he)
  exact (norm_le_norm_sub_add _ (Q.starProjection (b i))).trans
    (by linarith only [hp,h₁])

theorem from_fixed_point (T : End ℝ E) (x c : E)
    (h : ‖c + T x - x‖ ≤ η) (hc : ‖T x - Q.starProjection x‖ ≤ δ) :
    ‖(x-c) - Q.starProjection (x-c)‖ ≤ η + δ := by
  calc
    _ ≤ ‖x-c - Q.starProjection x‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le (show BddBelow (Set.range (fun y : Q => ‖x-c-y.val‖)) from
        ⟨0,by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩) (Q.orthogonalProjectionOnto x)
    _ = ‖x - (c + T x) + (T x - Q.starProjection x)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le h) hc)

end HexRotation

end

-- HexRotationSlice.lean
section

/-! # Picking a proper subspace invariant up to small error

Conjugating by one inverse letter increases the depth by at most
one. That is exactly the spare depth built into the selection.
-/
namespace HexRotation
open RotationWord Module Scale
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

structure Selected (A : Action J E) (w : List J) (m : ℕ) {P : ℕ}
    (L : List (Index J P)) (Q : Submodule ℝ E) : Prop where
  size : L.length ≤ P
  rank : finrank ℝ Q < finrank ℝ E
  shallow : ∀ i ∈ L, i.val.length < L.length
  close : ∀ x, ‖chain (average A w m) L x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖
  fixed : ∀ i : Index J P, i.val.length ≤ L.length →
    ∀ x ∈ Q, ‖average A w m i x - x‖ ≤ 8*tau P 1600 * ‖x‖

namespace Source
variable {A : Action J E} {w : List J} {n P m : ℕ} (s : Source A w n P m)
include s

lemma rounded (L : List (Index J P)) :
    ∃ Q : Submodule ℝ E, L.length ≤ P+1 →
      ∀ x, ‖chain (average A w m) L x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖ := by
  have he := (Scale.positive s.large 1650).le
  obtain ⟨Q,hQ⟩ := cycles_projection (rotor A w) (fun _ => m) (fun _ => s.pos) he he
    s.near_power (fun i j _ hi _ hj => s.swap_power i j hi hj) L
  exact ⟨Q,fun hl x => (hQ x).trans (mul_le_mul_of_nonneg_right (rounding s.large hl)
    (norm_nonneg x))⟩

theorem select (hr : finrank ℝ E ≤ P) :
    ∃ (L : List (Index J P)) (Q : Submodule ℝ E), Selected A w m L Q := by
  let z : Index J P := ⟨[],Nat.zero_le _⟩
  have he := (Scale.positive s.large 1600).le
  have hfirst (Q : Submodule ℝ E)
      (h : ∀ x, ‖average A w m z x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖) :
      finrank ℝ Q < finrank ℝ E := by
    have hgap : gap (rotor A w z) 1 = gap (A.rot w) 1 := by
      simpa only [rotor,spun,pow_one] using conjugated_gap A w z.val 1
    exact first_drop (rotor A w z) s.pos (s.near_power z)
      ((separation s.large s.degree s.size).trans_le (s.low.trans_eq hgap.symm)) he Q h
  have hh (L : List (Index J P)) :
      ∃ Q : Submodule ℝ E, L.length ≤ finrank ℝ E+1 →
        ∀ x, ‖chain (average A w m) L x - Q.starProjection x‖ ≤ tau P 1600 * ‖x‖ := by
    obtain ⟨Q,hQ⟩ := s.rounded L
    exact ⟨Q,fun hl => hQ (by omega)⟩
  obtain ⟨L,Q,hl,hQ,hsh,hc,hf⟩ := selected s.contracts he (quarter s.large)
    (fun i : Index J P => i.val.length) z rfl hh hfirst
  exact ⟨L,Q,hl.trans hr,hQ,hsh,hc,hf⟩

variable {L : List (Index J P)} {Q : Submodule ℝ E}
    (q : Selected A w m L Q)
include q

theorem moves_in (a : J) (x : E) (hx : x ∈ Q) :
    ‖A.letter a x - Q.starProjection (A.letter a x)‖ ≤
      (1+8*(L.length:ℝ))*tau P 1600*‖x‖ := by
  refine chain_invariant s.contracts (A.letter a) L q.close ?_ hx
  intro i hi y hy
  have hd : (A.rev a :: i.val).length ≤ L.length := q.shallow i hi
  let j : Index J P := ⟨A.rev a :: i.val,hd.trans q.size⟩
  have he : average A w m i (A.letter a y) = A.letter a (average A w m j y) :=
    cycle_transport A _ _ a (conjugated_swap A w i.val a) m y
  rw [he,norm_difference]
  exact q.fixed j hd y hy

theorem almost_commutes (a : J) (x : E) :
    ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
      tau P 1202 * ‖x‖ := by
  have hh := s.moves_in q (A.rev a)
  rw [A.undo] at hh
  have ht := Scale.positive s.large 1600
  have he : 0 ≤ (1+8*(L.length:ℝ))*tau P 1600 := mul_nonneg (by positivity) ht.le
  exact (projection_commutator _ he (s.moves_in q a) hh x).trans
    (mul_le_mul_of_nonneg_right (final_commutator s.large q.size) (norm_nonneg _))

end Source
end
end HexRotation

end

-- HexStartBase.lean
section

/-! # Only the first and last degrees need pointwise mixing -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}


lemma enlarge_radius {n t : ℕ} (hn : 1 ≤ n) (W : ℕ) :
    ⌊(W:ℝ)*log n^t⌋₊ ≤ W*n^t := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hu : log n ≤ n := (log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  exact (Nat.floor_le (by positivity)).trans (by gcongr)

lemma seed (h : Frame S) (hr : 1 ≤ R) :
    let W := R * (Fintype.card V)^40
    ∃ σ ξ : Prob V, σ.Supported S W ∧ ξ.Supported S W ∧ Expands σ 6 ∧ Strong ξ 6 := by
  intro W
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have h₁ : 1 ≤ n := by omega
  have hm : Mix S (n^30) 6 := six_mix h.symm h.nine_le h.nine
  obtain ⟨h6D,_,hd,_⟩ := start_degree n h.large h.logs
  obtain ⟨ξ,hξ,hξ'⟩ := amplify_five h.symm h.large
    ((Nat.cast_le.mpr h6D).trans hd) (le_trans (by decide : 6 ≤ 9) hn) hm
  obtain ⟨σ,hσ,hσ'⟩ := hm
  have hx : n^40 ≤ W := Nat.le_mul_of_pos_left _ hr
  have hu : n^30 ≤ W := (Nat.pow_le_pow_right h₁ (by decide : 30 ≤ 40)).trans hx
  have hv : ⌊((n^30:ℕ):ℝ)*log n^10⌋₊ ≤ W := by
    refine (enlarge_radius h₁ (n^30)).trans ?_
    rw [← pow_add]
    exact hx
  exact ⟨σ,ξ,fun g hg => ball_mono hu (hσ g hg),fun g hg => ball_mono hv (hξ g hg),
    seed_expands σ hσ',hξ'⟩

set_option exponentiation.threshold 512 in
lemma end_mix (h : Frame S) (hp : p.Supported S W) (he : Expands p k)
    (hk : (k:ℝ) ≤ log (Fintype.card V)^3) : Mix S (W*(Fintype.card V)^300) k := by
  let n := Fintype.card V
  let L := log n
  have hL : 4 ≤ L := le_trans (by norm_num) h.large
  have h1 : 1 ≤ L := by linarith
  have hl : 0 < L := by linarith
  have hW : W ≤ ⌊(W:ℝ)*L^10⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg W) (one_le_pow₀ h1))
  have h₁ : (L^120)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact hL.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 120))
  have hb (E : Finset (Tuple V k)) (hd : 2*E.card ≤ Fintype.card (Tuple V k)) :
      (L^120)⁻¹ * E.card ≤ boundary p E :=
    le_trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) (he E hd)
  obtain ⟨u,hu,hm⟩ := walk_mix (W:=W) (k:=k) p h.large (by linarith only [hk])
    (fun g hg => ball_mono hW (hp g hg)) (Five.gap p _ (by positivity) hb)
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  exact ⟨u,fun g hg => ball_mono (enlarge_radius hn W) (hu g hg),hm⟩

set_option exponentiation.threshold 512 in
lemma end_cost {n D W : ℕ} (hn : 100 ≤ n) (hd : 6 ≤ D) (hd' : D ≤ n) (hw : 1 ≤ W) :
    W ≤ 100*D*(W*n^300) ∧ log (100*D*(W*n^300):ℕ) ≤ log W + 302*log n := by
  have hn' : 1 ≤ n := by omega
  have h₁ : W ≤ W*n^300 := Nat.le_mul_of_pos_right _ (one_le_pow₀ hn')
  refine ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
  have hp : 0 < D := by omega
  have h₀ : log 100 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have h₂ : log D ≤ log n := log_le_log (by positivity) (by exact_mod_cast hd')
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [h₀,h₂]

end
end Hexagon.Start


end

-- HexStartCut.lean
section

/-! # From separation to expansion

The choice of a large atom is the only information needed from the
separation argument. The third law is uniform on the original ball.
-/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}


/-- Errors are measured against the same relation, with unnormalised
counting measure on ordered tuples. -/
structure Cut (σ ξ ν : Prob V) (E : Finset (Tuple V (k+1))) (ε : ℝ) : Prop where
  pos : 0 < E.card
  half : 2 * E.card ≤ Fintype.card (Tuple V (k+1))
  expands : Expands σ k
  close : Strong ξ 6
  separate : Separated ν
  drift : boundary σ E ≤ ε * E.card
  low : boundary ξ E ≤ ε * E.card
  high : boundary ν E ≤ ε * E.card

def Separation (A C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {j : ℕ},
    let n := Fintype.card X
    let L := log n
    10^16 ≤ n → 100000000 ≤ L → 100000 ≤ log L → 6 ≤ j → j < base n →
    ∀ (σ ξ ν : Prob X) (E : Finset (Tuple X (j+1))),
      Cut σ ξ ν E (1/price C L j) → ∃ g, exp (-A*L^2) ≤ ν.w g

lemma ball_support (S : Finset (Equiv.Perm V)) (R : ℕ) : (ballLaw S R).Supported S R := by
  intro g hg
  by_contra hn
  exact hg (by simp [ballLaw,hn])

lemma ball_separated (h : Frame S) (hns : ¬Small S (2*R)) :
    Separated (ballLaw S R) := by
  have hn : NoSmall S R := by
    intro a ha he
    by_contra! ht
    exact hns ⟨a,ha,he,by simpa [Equiv.Perm.support] using ht⟩
  intro a b ha hb he
  have hf := agreements_lt h.symm hn ⟨a,ball_support S R a ha⟩ ⟨b,ball_support S R b hb⟩
    (fun h' => he (congrArg Subtype.val h'))
  change 100*(univ.filter fun x => a x = b x).card < 49*Fintype.card V at hf
  omega

theorem atom_lt {A H : ℝ} (h : Frame S) (ha : A < H)
    (hb : H*log (Fintype.card V) ≤ exponent S R) (g : Equiv.Perm V) :
    (ballLaw S R).w g < exp (-A*log (Fintype.card V)^2) := by
  have hl : 0 < log (Fintype.card V) := by linarith only [h.large]
  have hp : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S R⟩)
  unfold exponent at hb
  have ht := (le_div_iff₀ hl).mp hb
  simp only [ballLaw]
  split
  · rw [← exp_log hp,← exp_neg,exp_lt_exp]
    linarith only [ht,mul_lt_mul_of_pos_right ha (pow_pos hl 2)]
  · exact exp_pos _

theorem combine {A H C : ℝ} (hs : Separation A C) (ha : A < H)
    (h : Frame S) (hb : H*log (Fintype.card V) ≤ exponent S R)
    (hns : ¬Small S (2*R)) (hk : 6 ≤ k) (hk' : k < base (Fintype.card V))
    {σ ξ : Prob V} (hσ : Expands σ k) (hξ : Strong ξ 6) :
    ∀ E : Finset (Tuple V (k+1)), 2*E.card ≤ Fintype.card (Tuple V (k+1)) →
      1/(4*price C (log (Fintype.card V)) k)*E.card ≤
        boundary (blend σ (blend ξ (ballLaw S R))) E := by
  intro E hd
  let ν := ballLaw S R
  by_contra! hf
  have he : 0 < E.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hf
    exact hf.not_ge (boundary_nonneg _ _)
  have h₁ := blend_boundary σ (blend ξ ν) E
  have h₂ := blend_boundary ξ ν E
  have h₃ := boundary_nonneg σ E
  have h₄ := boundary_nonneg ξ E
  have h₅ := boundary_nonneg ν E
  rw [show ∀ q : ℝ, 1/(4*q) = (1/q)/4 by intro q; ring] at hf
  have hc : Cut σ ξ ν E (1/price C (log (Fintype.card V)) k) :=
    ⟨he,hd,hσ,hξ,ball_separated h hns,by linarith only [h₁,h₂,h₃,h₄,h₅,hf],
      by linarith only [h₁,h₂,h₃,h₄,h₅,hf],by linarith only [h₁,h₂,h₃,h₄,h₅,hf]⟩
  obtain ⟨g,hg⟩ := hs h.degree h.large h.logs hk hk' σ ξ ν E hc
  exact (atom_lt h ha hb g).not_ge hg

theorem amplify {q : ℝ} (hq : 1 ≤ q) (hp : p.Supported S W)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      1/(4*q)*E.card ≤ boundary p E) :
    ∃ u : Prob V, u.Supported S (rounds q * W) ∧ Expands u k := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hc,hc'⟩ := rounds_rate hq
  obtain ⟨u,hu,he⟩ := iterate_walk p hp _ hc (gap p _ (by positivity) hb) (rounds q)
  exact ⟨u,hu,expands_of_contract u fun f hf => (he f hf).trans
    (mul_le_mul_of_nonneg_right hc' (sum_nonneg fun _ _ => sq_nonneg _))⟩

end
end Hexagon.Start


end

-- HexStartGrow.lean
section

/-! # The polynomial-radius initial range

The first ball is kept fixed throughout the induction. Each extension
uses its uniform law, the original six-point law and a third law on
the current tuple length. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}


variable {A H C : ℝ}

theorem grow (hs : Separation A C) (ha : A < H) (hc : 1 ≤ C)
    (h : Frame S) (hr : 1 ≤ R) (hb : H*log (Fintype.card V) ≤ exponent S R)
    (hns : ¬Small S (2*R)) :
    let n := Fintype.card V
    let L := log n
    let D := base n
    ∀ k, 6 ≤ k → k ≤ D →
      ∃ W : ℕ, R ≤ W ∧ log W ≤ log R+40*L+tariff C D k ∧
        ∃ p : Prob V, p.Supported S W ∧ Expands p k := by
  intro n L D
  let T := R*n^40
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  have hL : 0 < L := h.pos
  have hD : L ≤ D := by
    have h₀ : (100/alpha)*L ≤ (D:ℝ) := Nat.le_ceil _
    exact le_trans (le_mul_of_one_le_left hL.le (by norm_num [alpha,eta])) h₀
  obtain ⟨σ,ξ,hσ,hξ,hσ',hξ'⟩ := seed h hr
  have hT : R ≤ T := Nat.le_mul_of_pos_right R (one_le_pow₀ hn)
  have hT' : log T = log R+40*L := by
    unfold T L
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num
  suffices ∀ k, 6 ≤ k → k ≤ D →
      ∃ W : ℕ, T ≤ W ∧ log W ≤ log R+40*L+tariff C D k ∧
        ∃ p : Prob V, p.Supported S W ∧ Expands p k by
    intro k hk hd
    obtain ⟨W,hw,hcost,he⟩ := this k hk hd
    exact ⟨W,hT.trans hw,hcost,he⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    exact ⟨T,le_rfl,hT'.le.trans (le_add_of_nonneg_right (tariff_nonneg hc _ _)),σ,hσ,hσ'⟩
  | succ k hk ih =>
    intro hkd
    obtain ⟨W,hw,hcost,p,hp,he⟩ := ih (by omega)
    let q := price C L k
    have hq : 1 ≤ q := price_ge hc hL.le _
    have hξw : ξ.Supported S W := fun g hg => ball_mono hw (hξ g hg)
    have hνw : (ballLaw S R).Supported S W :=
      fun g hg => ball_mono (hT.trans hw) (ball_support S R g hg)
    obtain ⟨u,hu,heu⟩ := amplify hq (blend_support hp (blend_support hξw hνw))
      (combine hs ha h hb hns hk hkd he hξ')
    have ht := rounds_pos hq
    refine ⟨rounds q * W,hw.trans (Nat.le_mul_of_pos_left W ht),?_,u,hu,heu⟩
    have hpw : 1 ≤ W := hr.trans (hT.trans hw)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    have hstep := tariff_step hc hL.le hD (show 1 ≤ k by omega)
    unfold q
    linarith only [hstep,hcost]

def cost (C : ℝ) : ℝ := 400+(log (64000*C^2)+240)*10^21

lemma cost_ge (hc : 1 ≤ C) : 400 ≤ cost C := by
  have hl : 0 ≤ log (64000*C^2) := log_nonneg (by nlinarith)
  unfold cost
  linarith

set_option exponentiation.threshold 512 in
theorem initial (hs : Separation A C) (ha : A < H) (hc : 1 ≤ C) :
    Initial H (cost C) := by
  intro V _ _ S n h R hr hb
  let D := base n
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hn : 100 ≤ n := le_trans (by decide) h.degree
  by_cases hsm : Small S (2*R)
  · refine ⟨2*R,by omega,?_,Or.inl hsm⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    change log 2 + log R ≤ log R + cost C * L
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),hL,
      mul_le_mul_of_nonneg_right (cost_ge hc) hl.le]
  obtain ⟨hd,hDn,hD3,hD⟩ := start_degree n h.large h.logs
  change 6 ≤ D at hd
  change D ≤ n at hDn
  change (D:ℝ) ≤ 10^21*L at hD
  obtain ⟨W,hw,hw',p,hp,he⟩ := grow hs ha hc h hr hb hsm D hd le_rfl
  obtain ⟨hw₁,hw₂⟩ := end_cost hn hd hDn (hr.trans hw)
  refine ⟨_,hw.trans hw₁,?_,Or.inr (bootstrap_mix h.symm h.large hd hDn
    (end_mix h hp he hD3))⟩
  have hb' : 0 ≤ log (64000*C^2)+240 := add_nonneg (log_nonneg (by nlinarith)) (by norm_num)
  change log W ≤ log R+40*L+tariff C D D at hw'
  change log _ ≤ log W + 302*L at hw₂
  change log _ ≤ log R + cost C*L
  unfold cost
  linarith only [hw₂,hw',hl,tariff_end C D,mul_le_mul_of_nonneg_left hD hb']

end
end Hexagon.Start


end

-- HexVarianceAct.lean
section

/-! # Controlling repeated labels by tuple expansion -/
namespace Hexagon.Variance
open Law LowDegree Observe Finset Equiv Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {σ : Prob V}

abbrev Index (V : Type) (r : ℕ) := Tuple V r × (V × V) × (V × V)
def relabel (g : Perm V) : Perm (Index V r) :=
  (onTuple r g).prodCongr ((g.prodCongr g).prodCongr (g.prodCongr g))

omit [Fintype V] [DecidableEq V] in
lemma relabel_mul (g u : Perm V) (x : Index V r) :
    relabel (g*u) x = relabel g (relabel u x) := rfl

lemma support (hn : r+3+1 ≤ Fintype.card V) (y : Index V r) :
    ∃ t : Tuple V (r+3+1), ∀ g u, onTuple _ g t = onTuple _ u t → relabel g y = relabel u y := by
  obtain ⟨X,⟨i,j⟩,x,z⟩ := y
  let A := insert z (fringe X i j x)
  have ha : A.card ≤ r+3+1 := by
    unfold A fringe
    have h := card_insert_le z (insert x (insert i (insert j (univ.map X))))
    have h₁ := card_insert_le x (insert i (insert j (univ.map X)))
    have h₂ := card_insert_le i (insert j (univ.map X))
    have h₃ := card_insert_le j (univ.map X)
    have h₄ : (univ.map X).card = r := by simp
    omega
  obtain ⟨B,hb,hc⟩ := exists_superset_card_eq ha hn
  let e : ↥B ≃ Fin (r+3+1) := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)
  let t : Tuple V (r+3+1) := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨t,fun g u he => ?_⟩
  have hu (v : V) (hv : v ∈ A) : g v = u v := by
    let w : ↥B := ⟨v,hb hv⟩
    have ht : t (e w) = v := by
      change (e.symm (e w)).val = v
      rw [e.symm_apply_apply]
    have h := congrArg (fun p : Tuple V (r+3+1) => p (e w)) he
    change g (t (e w)) = u (t (e w)) at h
    rwa [ht] at h
  refine Prod.ext (Function.Embedding.ext fun l => hu (X l) ?_)
    (Prod.ext (Prod.ext (hu i ?_) (hu j ?_)) (Prod.ext (hu x ?_) (hu z ?_)))
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_map.mpr ⟨l,mem_univ l,rfl⟩))))
  all_goals simp [A,fringe]

lemma symm_invariant (H : Tuple V r → PairOp V) : invariant (symm H) := by
  intro g X i j x z
  exact uniform_change g (fun u => H (onTuple r u X) (u i) (u j) (u x) (u z))

def translate (H : PairOp V) (g : Perm V) : PairOp V :=
  fun i j x z => H (g i) (g j) (g x) (g z)

theorem orbit_pairs (hn : r+3+1 ≤ Fintype.card V) (h : Expands σ (r+3+1))
    (H : Tuple V r → PairOp V) :
    ∑ X, dist (H X) (symm H X) ≤
      800*σ.E (fun g => ∑ X, dist (H X) (translate (H (onTuple _ g X)) g)) := by
  have hh := orbit h relabel relabel_mul (support hn)
    (fun t => H t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
  simp only [Fintype.sum_prod_type] at hh
  exact hh

end
end Hexagon.Variance


end

-- HexVarianceBound.lean
section

/-! # Symmetrizing after taking square roots

The uniform average is invariant at every pattern of coincidences.
Only k-tuple expansion for the original law enters its squared error.
-/
namespace Hexagon.Variance
open Finset Equiv Law LowDegree Four.Scale Observe Factor Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {σ : Prob V}

omit [DecidableEq V] in
lemma moved (A B : Kernel V) (g : Perm V) :
    dist (root A) (translate (root B) g) ≤ 2*frob A (pull B g) := by
  let p : Perm (Test V) := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  have h := after_rename (column A) (column B) (g.prodCongr g) p
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s t =>
    (column A s t - column B ((g.prodCongr g) s) (p t))^2)] at h
  simp only [Fintype.sum_prod_type] at h
  exact h

theorem variance (hn : r+3+1 ≤ Fintype.card V) (h : Expands σ (r+3+1))
    (G : (Fin r → V) → Kernel V) :
    let H := fun X : Tuple V r => root (G X)
    ∑ X, prefixWeight X * dist (H X) (symm H X) ≤
      1600*∑ X : Tuple V r, prefixWeight X * σ.E (fun g => frob (G X) (pull (G (g ∘ X)) g)) := by
  intro H
  have hu := orbit_pairs hn h H
  have he : σ.E (fun g => ∑ X, dist (H X) (translate (H (onTuple _ g X)) g)) ≤
      σ.E (fun g => 2*∑ X : Tuple V r, frob (G X) (pull (G (g ∘ X)) g)) := by
    refine E_mono σ fun g => ?_
    rw [mul_sum]
    exact sum_le_sum fun X _ => moved _ _ _
  rw [Prob.E_mul] at he
  have hh : (∑ X : Tuple V r, σ.E (fun g => frob (G X) (pull (G (g ∘ X)) g))) =
      σ.E (fun g => ∑ X : Tuple V r, frob (G X) (pull (G (g ∘ X)) g)) := by
    simpa only [one_mul] using mean_E (fun _ : Tuple V r => 1) σ
      (fun X g => frob (G X) (pull (G (g ∘ X)) g))
  simp only [prefixWeight,← mul_sum]
  rw [mul_left_comm (1600:ℝ),hh]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,he]) (by positivity)

end
end Hexagon.Variance


end

-- HexVarianceDefect.lean
section

/-! # The Frobenius error of the two coefficients

The exceptional set is needed only on the input side. If a pair is
admissible and neither equal to the output nor its reversal, one of
its coordinates is fresh relative to the output and all other labels.
-/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Kernel V} {H : PairOp V} {f : Tuple V r → PairOp V} {a b : ℝ}

lemma entry_sum (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r) (H : PairOp V) :
    defect H a b ≤ dist H (f X) + fresh X H + fresh X (flip H) +
      2 * invalid X H + 2 * invalid X (model a b) := by
  have ht := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun z _ =>
      entries_le hd X H i j x z
  simp only [sum_add_distrib,← mul_sum] at ht
  rw [fresh_flip]
  exact ht

lemma defect_aux (hi : invariant f)
    (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r)
    (hu : 2*(r+3) ≤ Fintype.card V) (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    let n := (Fintype.card V:ℝ)
    defect H a b ≤ 61*dist H (f X) + 30/n*lines G +
      60*((r:ℝ)+3)/n*kernelMass G + 2*bad X G + 2*invalid X (model a b) := by
  intro n
  have hr : sums H = 0 := right_sums h hz
  have hl : sums (flip H) = lines G := left_sums h
  have h₁ := fresh_le X H (f X) (hi.fringe_right X) hu
  have h₂ := fresh_le X (flip H) (flip (f X)) (hi.fringe_left X) hu
  have h₃ := entry_sum hd X H
  dsimp only at h₁ h₂
  rw [hr,mul_zero,add_zero,h.mass] at h₁
  rw [(flip_back H (f X)).1,(flip_back H (f X)).2,hl,h.mass] at h₂
  rw [invalid_root X h] at h₃
  unfold n
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃]

end
end Hexagon.Variance


end

-- HexCodeSwap.lean
section

/-! # Exposing one fresh label

All labels are indexed by the product of positions and the alphabet.
Swapping a single label with an extra uniform point resamples this
entry of one list and leaves the other list fixed. -/
namespace Hexagon.Code
open Finset Function
noncomputable section

abbrev Labels (V : Type) (k : ℕ) := Fin k × Letter → V

variable {V : Type} {k : ℕ}

def read (P : Labels V k) (x : Word k) : Fin k → V := fun i => P (i,x i)

def exchange {I : Type} [DecidableEq I] (i : I) :
    Equiv.Perm ((I → V) × V) where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype V]

lemma resample {I : Type} [DecidableEq I] [Fintype I] (j : I) (f : (I → V) → ℝ) :
    (Fintype.card V:ℝ)*∑ P, f P = ∑ P, ∑ v, f (update P j v) := by
  have h := Equiv.sum_comp (exchange (V:=V) j) (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [exchange,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact h.symm

omit [Fintype V] in
lemma read_fresh (P : Labels V k) {x y : Word k} {i : Fin k}
    (h : x i ≠ y i) (v : V) :
    read (update P (i,y i) v) x = read P x := by
  funext j
  have hn : (j,x j) ≠ (i,y i) := by
    intro he
    obtain ⟨rfl,h'⟩ := Prod.mk.inj he
    exact h h'
  exact update_of_ne hn _ _

omit [Fintype V] in
lemma read_here (P : Labels V k) (y : Word k) (i : Fin k) (v : V) :
    read (update P (i,y i) v) y = update (read P y) i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp [read]
  · have hn : (j,y j) ≠ (i,y i) := fun he => h (Prod.mk.inj he).1
    simp only [read,update_of_ne h,update_of_ne hn]

lemma joint_one (x y : Word k) (i : Fin k) (hi : x i ≠ y i)
    (a b : (Fin k → V) → ℝ) (D : ℝ) (ha : ∀ u, 0 ≤ a u)
    (hb : ∀ u, (∑ v, b (update u i v)) ≤ D) :
    (Fintype.card V:ℝ) * (∑ P : Labels V k, a (read P x)*b (read P y)) ≤
      D * ∑ P : Labels V k, a (read P x) := by
  rw [resample (i,y i),mul_sum]
  refine sum_le_sum fun P _ => ?_
  simp only [read_fresh P hi,read_here,← mul_sum]
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb _) (ha _)

theorem joint (x y : Word k) (hxy : k < 2*(diff x y).card)
    (a : (Fin k → V) → ℝ) (b : Fin k → (Fin k → V) → ℝ) (D : ℝ)
    (hd : 0 ≤ D) (ha : ∀ u, 0 ≤ a u)
    (hb : ∀ i u, (∑ v, b i (update u i v)) ≤ D)
    (hgood : ∀ u, k*a u ≤ 4*∑ i ∈ diff x y, b i u) :
    (Fintype.card V:ℝ) * (∑ P : Labels V k, a (read P x)*a (read P y)) ≤
      4*D * ∑ P : Labels V k, a (read P x) := by
  have hk : 0 < (k:ℝ) := by
    have hm := card_le_univ (diff x y)
    rw [Fintype.card_fin] at hm
    exact Nat.cast_pos.mpr (by omega)
  let U := diff x y
  let B := ∑ P : Labels V k, a (read P x)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => ha _
  have hu : (U.card:ℝ) ≤ k := by exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin k)
  have h₁ := sum_le_sum (s:=U) fun i hi => joint_one x y i (mem_filter.mp hi).2
    a (b i) D ha (hb i)
  rw [← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at h₁
  have h₂ : (k:ℝ)*(∑ P, a (read P x)*a (read P y)) ≤
      4*(∑ P, ∑ i ∈ U, a (read P x)*b i (read P y)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun P _ => ?_
    rw [← mul_sum,mul_left_comm (k:ℝ),mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (hgood (read P y)) (ha (read P x))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg hd hB)
  apply (mul_le_mul_iff_right₀ hk).mp
  unfold B at h₄
  linarith only [h₁,h₃,h₄]

end
end Hexagon.Code


end
