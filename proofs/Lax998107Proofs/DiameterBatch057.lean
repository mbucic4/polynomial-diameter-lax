import Lax998107Proofs.DiameterBatch046
import Lax998107Proofs.DiameterBatch052
import Lax998107Proofs.DiameterBatch047

namespace Lax998107Proofs

-- HexPrefixNine.lean
section

/-! # Lemma 9 from a two-point witness and the actual word ball -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.Lax998107Proofs.Complement WordBall Eleven Five Hexagon Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α η T : ℝ}

lemma out_image {c : Perm V} (hf : fixes P c) :
    (outside P).image c = outside P :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => maps_out hf h)
    (card_image_of_injective _ c.injective).symm.le

lemma translate_weight (hn : 1 < (Fintype.card V:ℝ)) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hα : 0 < α) (hN : 0 < ((outside P).card:ℝ))
    (H : 2*α*log (Fintype.card V)*(outside P).card < meanLoss (ballLaw S R) P) :
    ∃ C : Finset (Perm V), C ⊆ fixball S (2*R) P ∧
      α*(ball S R).card ≤ (imagesOf S R P).card * (C.card:ℝ) ∧
      ∃ u : V → V → ℝ, Weights P C u α := by
  let p := ballLaw S R
  let A := (ball S R).filter (fun g => α*(outside P).card ≤ grade p P g)
  obtain ⟨b,hb,F,hF,hP,hM⟩ := class_pick A (filter_subset _ _)
    (large_grade hn hα.le hN H) P hα
  have hb' := (mem_filter.mp hb).1
  have hbp : p.w b ≠ 0 := by
    have hf : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b,hb'⟩)
    simp only [p,ballLaw,hb',↓reduceIte]
    exact inv_ne_zero hf.ne'
  let C := F.image (fun g => b⁻¹ * g)
  let u (x y : V) := logWeight p P b x (b y)
  have agreeF (g : Perm V) (hg : g ∈ F) : same (points P) b g := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact congrArg (fun X : Tuple V i => X j) (hP g hg).symm
  have hC : C ⊆ fixball S (2*R) P := by
    intro c hc
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    refine mem_fixball.mpr ⟨quotient_mem hs (mem_filter.mp (hF hg)).1 hb',fun j => ?_⟩
    change b.symm (g (P j)) = P j
    rw [← agreeF g hg (P j) (mem_image_of_mem _ (mem_univ _)),b.symm_apply_apply]
  refine ⟨C,hC,?_,u,fun x y => (weight_range hn p P b x (b y)).1,
    fun x y => (weight_range hn p P b x (b y)).2,?_,?_⟩
  · unfold C
    rw [card_image_of_injective _ (mul_right_injective b⁻¹)]
    exact hM
  · intro x
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (exp_pos _).le)).trans ?_
    exact (Equiv.sum_comp b (fun y => exp (log (Fintype.card V) *
      logWeight p P b x y))).trans_le (weight_sum hn p P b x)
  · intro c hc
    have hf := (mem_fixball.mp (hC hc)).2
    have hem : (∑ v ∈ outside P, u (c⁻¹ v) v) =
        ∑ x ∈ outside P, u (c⁻¹ (c x)) (c x) := by
      refine Eq.trans (b := ∑ v ∈ (outside P).image c, u (c⁻¹ v) v) (by rw [out_image hf]) ?_
      rw [sum_image (fun _ _ _ _ h => c.injective h)]
    rw [hem]
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    have hw : logWeight p P b = logWeight p P g := by
      funext x y
      unfold logWeight row
      rw [fresh_eq hbp (agreeF g hg)]
    refine (mem_filter.mp (hF hg)).2.trans_eq ?_
    refine sum_congr rfl fun x _ => ?_
    change logWeight p P g x (g x) = logWeight p P b ((b⁻¹*g)⁻¹ ((b⁻¹*g) x)) (b ((b⁻¹*g) x))
    rw [hw,show (b⁻¹*g)⁻¹ ((b⁻¹*g) x) = x from (b⁻¹*g).symm_apply_apply x,
      ← Perm.mul_apply,mul_inv_cancel_left]

theorem count_translate (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) :
    (imagesOf S R P).card * (fixball S (8*R) P).card ≤ (ball S (9*R)).card := by
  let Y := imagesOf S R P
  let B := fixball S (8*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S R, onTuple i g P = y.val := mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥B → ↥(ball S (9*R)) :=
    fun a => ⟨g a.1 * a.2.val,ball_mono (by omega : R+8*R ≤ 9*R)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥B) : onTuple i (f a).val P = a.1.val := by
    change onTuple i (g a.1 * a.2.val) P = _
    rw [onTuple_mul,(mem_filter.mp a.2.property).2,he]
  have hinj : Function.Injective f := by
    rintro ⟨y,a⟩ ⟨z,b⟩ e
    have hyz : y = z := Subtype.ext ((hf (y,a)).symm.trans
      ((congrArg (fun t => onTuple i t.val P) e).trans (hf (z,b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val e
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

theorem lemma_nine (W : Witness S R P)
    (hn : 1 < (Fintype.card V:ℝ))
    (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 100000 ≤ log (log (Fintype.card V)))
    (ht : Middle.target (Fintype.card V) ≤ T) (he : η = (log T/log (Fintype.card V))/100000000)
    (hT : T = exponent S R)
    (hi : (i:ℝ) ≤ (1-η/4)*T) (hX : Fintype.card V + 12 ≤ 3*(outside P).card)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12*R))
    (hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)) :
    meanLoss (ballLaw S R) P ≤
      2*price η T i*log (Fintype.card V)*(outside P).card := by
  let α := price η T i
  let b := rounds α
  have hN : 0 < ((outside P).card:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hα,_,hal,hb,hba,hb',hg⟩ := trials_scale hL ha ht he hi (show α = _ from rfl)
    (show b = _ from rfl)
  have hαN : 20 ≤ α*(outside P).card := by
    have hX' : (Fintype.card V:ℝ)+12 ≤ 3*(outside P).card := by exact_mod_cast hX
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans hn)
    linarith only [mul_le_mul_of_nonneg_left hX' hα.le,
      mul_le_mul_of_nonneg_left hl hα.le,hal,hα]
  by_contra! H
  obtain ⟨C,hc,hcl,u,hu⟩ := translate_weight hn hs hα hN H
  have hc' := lemma_eight W hu (zero_lt_one.trans hn) hL hX hαN hs hsmall hc hb hba
  have Hball (r : ℕ) : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S r⟩)
  have hC : 0 < (C.card:ℝ) := pos_of_mul_pos_right
    ((mul_pos hα (Hball R)).trans_le hcl) (Nat.cast_nonneg _)
  have hA : 0 < ((fixball S (8*R) P).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_fixball.mpr ⟨WordBall.one_mem _ _,fun _ => rfl⟩⟩)
  have he' : log (ball S R).card = T*log (Fintype.card V) := by
    rw [hT,exponent,div_mul_cancel₀ _ (log_pos hn).ne']
  have hI : log (imagesOf S R P).card ≤ i*log (Fintype.card V) :=
    sub_nonneg.mp (deficit_nn S R P)
  exact contradiction hL hα hal hb' hg hA (Hball R) hC (Hball (9*R))
    (image_pos S R P) he' hI hv hcl (by exact_mod_cast hc')
    (by exact_mod_cast count_translate S R P)

end
end HexPrefix

namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.Lax998107Proofs.Complement WordBall Eleven Five Hexagon Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α η T : ℝ}

open Induct

structure Scene (S : Finset (Perm V)) (R : ℕ) (η T : ℝ) : Prop where
  H : Frame S
  hR : 1 ≤ R
  ht : Middle.target (Fintype.card V) ≤ T
  he : η = (log T/log (Fintype.card V))/100000000
  hT : T = exponent S R
  small : ¬ Small S (12*R)
  hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)
  law : ∀ i : ℕ, (i:ℝ) ≤ (1-η/4)*T → Anchor.law S R i

variable (H : Scene S R η T) (hi : (i:ℝ) ≤ (1-η/4)*T)

include H in
lemma Scene.hn : 1 < (Fintype.card V:ℝ) := by
  exact_mod_cast (show 1 < Fintype.card V from lt_of_lt_of_le (by decide) H.H.nine_le)

include H in
lemma Scene.hη : 0 < η := by
  have h := large_scale H.H.large H.H.logs H.ht H.he
  exact pos_of_mul_pos_left (by linarith only [h] :
    0 < η * log (Fintype.card V)) H.H.pos.le

include H hi in
lemma Scene.space : Fintype.card V + 12 ≤ 3*(Fintype.card V-i) ∧
    i ≤ Fintype.card V ∧ Fintype.card V + 3 ≤ 3*(Fintype.card V-i-1) := by
  have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
  have ht : 0 < T := (exp_pos _).trans_le H.ht
  have hh : (i:ℝ) ≤ T := by linarith only [hi,mul_pos H.hη ht]
  rw [H.hT] at hh
  have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
  omega

lemma loss_trivial (hn : 1 < (Fintype.card V:ℝ)) (p : Prob V) (Y : Tuple V i) :
    meanLoss p Y ≤ log (Fintype.card V)*(Fintype.card V-i:ℕ) := by
  have h (x : V) (_ : x ∈ outside Y) :
      p.E (fun g => loss (Fintype.card V) (row p (points Y) g x)) ≤ log (Fintype.card V) :=
    (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      (loss_le hn (row_nn p (points Y) g x) (row_one p (points Y) g x)) (p.nonneg g)).trans_eq
      (p.E_const _)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← Fintype.card_coe,Complement.card,mul_comm]

include H hi in
theorem Scene.mean :
    av (fun P : Tuple V i => meanLoss (ballLaw S R) P) ≤
      3*price η T i*log (Fintype.card V)*(Fintype.card V-i:ℕ) := by
  let N := ((Fintype.card V-i:ℕ):ℝ)
  let L := log (Fintype.card V)
  let c := price η T i
  let p := ballLaw S R
  obtain ⟨hX,hkn,_⟩ := H.space hi
  obtain ⟨G,hG,hgood⟩ := H.law i hi
  obtain ⟨hc,_,hbig,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he hi (show c = _ from rfl)
    (show rounds c = _ from rfl)
  let B := univ \ G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hl : 0 < L := H.H.pos
  have hh (P : Tuple V i) :
      meanLoss p P ≤ 2*c*L*N + (if P ∈ B then L*N else 0) := by
    split
    · exact (loss_trivial H.hn p P).trans (le_add_of_nonneg_left (by positivity))
    · rename_i hp
      have hP : P ∈ G := by simpa [B] using hp
      obtain ⟨W⟩ := hgood P hP
      have he : (outside P).card = Fintype.card V-i := by
        rw [← Fintype.card_coe,Complement.card]
      rw [add_zero]
      unfold N
      rw [← he]
      exact lemma_nine W H.hn H.H.large H.H.logs H.ht H.he H.hT hi
        (by rw [he]; exact hX) H.H.symm H.small H.hv
  have hb : (B.card:ℝ) ≤ c*size V i := by
    have he := small_error (zero_lt_one.trans H.hn) H.H.large
    have he' : error (Fintype.card V) ≤ c := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans H.hn)
      linarith only [he,hbig,mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (zero_lt_one.trans H.hn)) hc.le,hc]
    exact hG.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  unfold av
  apply (inv_mul_le_iff₀ (size_pos hkn)).mpr
  refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  change size V i * (2*c*L*N) + (B.card:ℝ)*(L*N) ≤ size V i * (3*c*L*N)
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hl.le hn)]

include H in
theorem Scene.input {k : ℕ} (hk : k ≤ Fintype.card V) (j : Fin k)
    (hj : (j.val:ℝ) ≤ (1-η/4)*T) : Input (ballLaw S R) j (rate η T j.val) := by
  let p := ballLaw S R
  let f (P : Tuple V j.val) (x : V) :=
    p.E (fun g => loss (Fintype.card V) (row p (points P) g x))
  have hh := (av_next hk j f).trans_le (H.mean hj)
  have hn : 0 < ((Fintype.card V-j.val:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (j.isLt.trans_le hk))
  obtain ⟨hc,_,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he hj
    (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
  have he : av (fun X => f (first X j) (X j)) ≤ rate η T j.val * log (Fintype.card V) := by
    apply le_of_mul_le_mul_left _ hn
    refine hh.trans ?_
    have hp := mul_pos (mul_pos hc H.H.pos) hn
    unfold price at *
    linarith only [hp]
  unfold av at he
  have h := (inv_mul_le_iff₀ (size_pos hk)).mp he
  simp only [f,points,first_set] at h
  exact h

end
end HexPrefix

end

-- HexPrefixUniform.lean
section

/-! # The two entries after uniform relabelling -/
namespace HexPrefix
open Real Equiv LowDegree Finset Law _root_.Lax998107Proofs.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ}
    {Y : Finset V} (D : Extend V) (μ : Prob V)

omit [Fintype V] in
lemma swap_fixed {a b : V} (ha : a ∉ Y) (hb : b ∉ Y) : Y.image (swap a b) = Y := by
  refine Eq.trans (b := Y.image id) (image_congr fun y hy => ?_) image_id
  exact swap_apply_of_ne_of_ne (fun h => ha (h ▸ hy)) (fun h => hb (h ▸ hy))

lemma avgG_nn (Y : Finset V) (x z : V) : 0 ≤ avgRel D (Prob.unif V) (G μ) Y x z :=
  sum_nonneg fun h _ => mul_nonneg ((Prob.unif V).nonneg h)
    (sum_nonneg fun _ _ => mul_nonneg (D.nn _ _) (G_nn _ _ _ _))

lemma avgG_row (Y : Finset V) (x : V) : ∑ z, avgRel D (Prob.unif V) (G μ) Y x z = 1 := by
  simp only [avgRel,Prob.E,mul_sum]
  rw [sum_comm]
  refine Eq.trans (b := ∑ h, (Prob.unif V).w h * 1) ?_ (Prob.E_const _ _)
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  have he (q : Finset V) : (∑ z, G μ q (h x) (h z)) = 1 :=
    (Equiv.sum_comp h (G μ q (h x))).trans (G_one _ _ _)
  simp only [← mul_sum,he,mul_one,D.one]

theorem uniform_G (hY : Y.card = i)
    (hn : Fintype.card V ≤ 3*(Fintype.card V-i-1)) {x z : V} (hne : x ≠ z)
    (hx : x ∉ Y) (hz : z ∉ Y) :
    (Fintype.card V:ℝ) * avgRel D (Prob.unif V) (G μ) Y x z ≤ 3 := by
  let f := avgRel D (Prob.unif V) (G μ) Y x
  let U := Yᶜ.erase x
  have he (r : V) (hr : r ∈ U) : f r = f z := by
    have hh := avg_swap D (G μ) (x:=x) (z:=z) (swap z r)
      (swap_fixed hz (mem_compl.mp (mem_erase.mp hr).2))
    rw [swap_apply_left,swap_apply_of_ne_of_ne hne (mem_erase.mp hr).1.symm] at hh
    exact hh
  have hu : (U.card:ℝ) * f z ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_congr rfl fun r hr => (he r hr).symm).le.trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun y _ _ => avgG_nn D μ Y x y)).trans_eq (avgG_row D μ Y x)
  have hc : U.card = Fintype.card V-i-1 := by
    unfold U
    rw [card_erase_of_mem (mem_compl.mpr hx),card_compl,hY]
  have h₁ : (Fintype.card V:ℝ) ≤ 3*U.card := by rw [hc]; exact_mod_cast hn
  have h₂ : 0 ≤ f z := avgG_nn _ _ _ _ _
  change _ * f z ≤ 3
  linarith only [hu,mul_le_mul_of_nonneg_right h₁ h₂]

variable (hi : i ≤ m) (hm : m ≤ Fintype.card V)

omit [Fintype V] in
lemma any_points (q : Finset V) (hq : q.card = m) :
    ∃ P : Tuple V m, points P = q := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥q = m by rwa [Fintype.card_coe])).symm
  let P : Tuple V m := ⟨fun x => (e x).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨P,?_⟩
  ext x
  rw [points,mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (e u).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

lemma average_set (q : Finset V) (hq : q.card = m) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => f (q.image g)) =
      av (fun P : Tuple V m => f (points P)) := by
  obtain ⟨P,rfl⟩ := any_points q hq
  rw [← av_unif P]
  apply congr_E
  intro g _
  rw [points,image_image]
  rfl

lemma fill_average (hY : Y.card = i) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => ∑ q, (fill V hi hm).d (Y.image g) q * f q) =
      av (fun P : Tuple V m => f (points P)) := by
  simp_rw [fill_samples hi hm Y _ f]
  let A := av (fun P : Tuple V m => f (points P))
  let D := fill V hi hm
  calc
    _ = ∑ q, D.d Y q * (Prob.unif V).E (fun g => f (q.image g)) := by
      simp only [Prob.E,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun g _ => mul_left_comm _ _ _
    _ = ∑ q, D.d Y q * A := by
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : D.d Y q = 0
      · rw [hq,zero_mul,zero_mul]
      exact congrArg (D.d Y q * ·) (average_set q (fill_card hi hm hY hq) f)
    _ = _ := by rw [← sum_mul,D.one,one_mul]

def traceLoss (μ : Prob V) (q : Finset V) :=
  ∑ x ∈ qᶜ, μ.E (fun g => loss (Fintype.card V) (row μ q g x))

lemma sumJ (hn : 1 < (Fintype.card V:ℝ)) (hY : Y.card = i)
    {q : Finset V} (h : Perm V) (hq : (fill V hi hm).d (Y.image h) q ≠ 0) :
    (∑ x ∈ Yᶜ, J μ q (h x) (h x)) * log (Fintype.card V) ≤
      traceLoss μ q + ((m-i:ℕ):ℝ) * log (Fintype.card V) := by
  have ht : (Y.image h).card = i := by rw [card_image_of_injective _ h.injective,hY]
  have hs := (fill V hi hm).sub _ _ hq
  have hc : (q \ Y.image h).card = m-i := by
    rw [card_sdiff_of_subset hs,ht,fill_card hi hm ht hq]
  have he : (Yᶜ.image h) = qᶜ ∪ (q \ Y.image h) := by
    ext z
    obtain ⟨x,rfl⟩ := h.surjective z
    have hx : h x ∈ Y.image h ↔ x ∈ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u,hu,e⟩ => h.injective e ▸ hu,fun u => ⟨x,u,rfl⟩⟩
    have ht' : h x ∈ Yᶜ.image h ↔ x ∉ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u,hu,e⟩ => h.injective e ▸ mem_compl.mp hu,
        fun u => ⟨x,mem_compl.mpr u,rfl⟩⟩
    have hh : x ∈ Y → h x ∈ q := fun u => hs (hx.mpr u)
    rw [ht',mem_union,mem_compl,mem_sdiff,hx]
    tauto
  have hd : Disjoint qᶜ (q \ Y.image h) :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (mem_sdiff.mp hy).1
  have hid : (∑ x ∈ Yᶜ, J μ q (h x) (h x)) =
      ∑ x ∈ qᶜ ∪ (q \ Y.image h), J μ q x x := by
    rw [← he,sum_image]
    exact fun _ _ _ _ e => h.injective e
  rw [hid,sum_union hd,add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [J,Prob.E,← mul_div_assoc,← sum_div,div_mul_cancel₀ _ (log_pos hn).ne',traceLoss]
  · apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    exact (sum_le_sum (s := q \ Y.image h) fun x _ => J_le μ hn q x x).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one,hc])

theorem uniform_J (hn : 1 < (Fintype.card V:ℝ)) (hY : Y.card = i) {x : V} (hx : x ∉ Y) :
    ((Fintype.card V-i:ℕ):ℝ) * avgRel (fill V hi hm) (Prob.unif V) (J μ) Y x x *
      log (Fintype.card V) ≤ av (fun P : Tuple V m => meanLoss μ P) +
      ((m-i:ℕ):ℝ) * log (Fintype.card V) := by
  let d := fill V hi hm
  let p := Prob.unif V
  let L := log (Fintype.card V)
  let A := traceLoss μ
  let b := ((m-i:ℕ):ℝ)*L
  have he : (Yᶜ.card:ℝ) * avgRel d p (J μ) Y x x =
      ∑ z ∈ Yᶜ, avgRel d p (J μ) Y z z := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have hu := avg_swap d (J μ) (x:=x) (z:=x) (swap x z) (swap_fixed hx (mem_compl.mp hz))
    rw [swap_apply_left] at hu
    exact hu.symm
  rw [card_compl,hY] at he
  rw [he]
  have hf : av (fun P : Tuple V m => meanLoss μ P) = p.E
      (fun h => ∑ q, d.d (Y.image h) q * A q) := (fill_average hi hm hY A).symm
  rw [hf]
  calc
    _ = p.E (fun h => ∑ q, d.d (Y.image h) q * ((∑ z ∈ Yᶜ, J μ q (h z) (h z))*L)) := by
      simp only [avgRel,Prob.E,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun z _ => by unfold L; ring
    _ ≤ p.E (fun h => ∑ q, d.d (Y.image h) q * (A q+b)) := by
      refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (p.nonneg h)
      by_cases hq : d.d (Y.image h) q = 0
      · simp [hq]
      exact mul_le_mul_of_nonneg_left (sumJ μ hi hm hn hY h hq) (d.nn _ _)
    _ = _ := by
      simp only [Prob.E,mul_add,sum_add_distrib,← sum_mul,d.one,one_mul,p.total]
      rfl

end
end HexPrefix

end
