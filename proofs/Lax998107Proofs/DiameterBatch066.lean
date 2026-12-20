import Lax998107Proofs.PolyWalkEstimates
import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch023
import Lax998107Proofs.DiameterBatch035
import Lax998107Proofs.DiameterBatch042
import Lax998107Proofs.DiameterBatch021
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.PolyFramework

namespace Lax998107Proofs

-- PolyBoundedOrder.lean
section

-- PolyWalkDiffuse
section

/-! # The diffuse case has too many labels -/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section
variable {r n t p : ℕ} {c h : ℝ}

lemma code_margin (ht : 16 ≤ (t:ℝ)) (hc : c ≤ 1) :
    2/√(t:ℝ)*c + 2*((t^10:ℕ):ℝ)*(t*(1/(t:ℝ)^30)) ≤ 1 := by
  have hu : 4 ≤ √(t:ℝ) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₁ : 2/√(t:ℝ)*c ≤ 1/2 :=
    (mul_le_of_le_one_right (by positivity) hc).trans
      ((div_le_iff₀ (by positivity)).mpr (by linarith only [hu]))
  have h₂ : 2*((t^10:ℕ):ℝ)*(t*(1/(t:ℝ)^30)) ≤ 1/2 := by
    have h₀ : (1:ℝ) ≤ t := by linarith
    rw [Nat.cast_pow,← mul_div_assoc,mul_one,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 11,pow_le_pow_right₀ h₀ (by decide : 12 ≤ 30),
      mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 11)]
  linarith only [h₁,h₂]

lemma Scale.block_prices (s : Scale r n) (ht : t = spanTime n) :
    let B := 2*(n:ℝ)^2*√(t:ℝ)
    1 ≤ B ∧ 10*√(t:ℝ) ≤ B ∧ offset B (power r) ≤ (t:ℝ)^4 := by
  intro B
  have hn : (100000000:ℝ) ≤ n := by exact_mod_cast s.degree
  have ht' : (100000000:ℝ) ≤ t := by exact_mod_cast s.span.trans_eq ht.symm
  have hr : (r:ℝ)+1 ≤ n := by exact_mod_cast (below_size _).trans_eq s.eq.symm
  have h₁ : 1000000000000000*(power r:ℝ) ≤ r := by exact_mod_cast s.p_bound.1
  have h₀ : 200*(power r:ℝ) ≤ n := by
    linarith only [hr,h₁,Nat.cast_nonneg (α:=ℝ) (power r)]
  have h₂ : (n:ℝ)^6 ≤ t := by
    rw [ht,spanTime,Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith only [hn]) (by decide)
  obtain ⟨hB,_,hu⟩ := Twenty.block_bound s.lower
    (by linarith only [ht'] : 10 ≤ (t:ℝ)) h₂ s.p_lower h₀ (show B = _ from rfl)
  exact ⟨hB,mul_le_mul_of_nonneg_right (by nlinarith only [hn]) (sqrt_nonneg _),hu⟩

variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Action J E} {f : I → List J} {w : I → ℝ}

theorem Brief.diffuse (b : Brief A n w f c) (s : Scale r n)
    (hl : Labelled A r n) (ht : t = spanTime n)
    (hd : ∀ x : E, (∑ i, law w t i * ⟪x,mixture A w f c t i⟫^2) ≤ 8*h*‖x‖^2)
    (hh : h ≤ 1000000000000/r) : False := by
  let B := 2*(n:ℝ)^2*√(t:ℝ)
  have ht' : (100000000:ℝ) ≤ t := by exact_mod_cast s.span.trans_eq ht.symm
  have h₀ : 1 ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by push_cast; linarith only [ht'])
  obtain ⟨hB,hB',hu⟩ := s.block_prices ht
  obtain ⟨hb,he,he'⟩ := b.center s.lower
  have hm := centered_zero w b.total (blockStep A f c)
  have hY : Hyp (law w t) (mixture A w f c t) (t^10) (power r) B := by
    refine ⟨law_nn _ b.nn _,law_total _ b.total h₀,s.p_lower,hB,?_,?_,?_,?_⟩
    · exact fun i _ => (sample_bound _ _ hb h₀ i).trans hB'
    · rw [mixture,sample_mean _ _ _ b.total hm,norm_zero,mul_zero]
      norm_num
    · exact le_trans (by norm_num : (3:ℝ)/2 ≤ 3)
        (sample_energy _ _ _ b.total hm h₀ he he').1
    · intro x
      refine (hd x).trans ((mul_le_mul_of_nonneg_right (s.direction hh) (sq_nonneg _)).trans_eq ?_)
      ring
  have hs : n^2*t*t^10 ≤ horizon n := by rw [ht]; exact s.time_cost
  have hc : 0 ≤ 2/√(t:ℝ)*c := mul_nonneg (by positivity) b.pos
  have hx := lift_labels A (mixedWord f t) hl (mixed_size f b.short) hs
    (b.mixed_error ht (by linarith only [ht'])) hc
    (code_margin (by linarith only [ht']) b.unit) hY
  have hy : (t:ℝ)^2 ≤ (offset B (power r) + ((t^10:ℕ):ℝ)/2)/(offset B (power r) + 1) :=
    Twenty.ratio_lower (by linarith only [ht']) hu (offset_pos hB s.p_lower).le
  have hz := (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t)
    ((le_self_pow₀ (by linarith only [ht']) (by decide : (2:ℕ) ≠ 0)).trans hy)
      (power r)).trans hx
  apply s.label_cost.not_ge
  rw [← ht]
  exact_mod_cast hz

end
end PolyWalk

end

-- PolyWalkTrim
section

/-! # Conditioning the bounded steps

The stopping rule already bounds every displacement, so the only
exceptional letters have large commutator with the spectral projection.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty Module
open scoped RealInnerProductSpace
noncomputable section

variable {r n D : ℕ} {h c x : ℝ}

lemma Scale.defect_large (s : Scale r n) : 100 ≤ (defectScale n:ℝ) := by
  have hn := s.degree
  exact_mod_cast (show 100 ≤ defectScale n from
    (le_trans (by omega : 100 ≤ n) (le_self_pow₀ (by omega) (by decide))))

lemma Scale.defect_prices (s : Scale r n) (hh : 1000000000000/r < h)
    (hx : h^2*x ≤ 12/(spanTime n:ℝ)) :
    x ≤ (defectScale n:ℝ)^(-1999:ℝ) := by
  let D := (defectScale n:ℝ)
  have hd : 100 ≤ D := s.defect_large
  have h₀ : 0 < D := by linarith
  obtain ⟨hp,_,hm⟩ := s.peak hh
  have he : (spanTime n:ℝ) = D^10000 := by
    rw [spanTime,Nat.cast_pow]
    unfold D defectScale
    rw [Nat.cast_pow,← pow_mul]
  change x ≤ D^(-1999:ℝ)
  rw [Real.rpow_neg h₀.le,show (1999:ℝ) = ↑(1999:ℕ) by norm_num,rpow_natCast,← one_div]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [he] at hx
  refine hx.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1/D) hm 2)
      (by positivity : 0 ≤ 1/D^1999))))
  change 12/D^10000 ≤ (1/D)^2 * (1/D^1999)
  rw [div_pow,one_pow,div_mul_div_comm,one_mul,← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (show 12 ≤ D by linarith)
    (show 0 ≤ D^(2+1999) by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma Scale.mean_price (s : Scale r n) :
    1/(spanTime n:ℝ)^30 ≤ (defectScale n:ℝ)^(-10:ℝ) := by
  have hd := s.defect_large
  have ht : (defectScale n:ℝ) ≤ spanTime n := by
    rw [defectScale,spanTime,Nat.cast_pow,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by have := s.lower; omega))
      (by decide)
  rw [Real.rpow_neg (by linarith : 0 ≤ (defectScale n:ℝ)),
    show (10:ℝ) = ↑(10:ℕ) by norm_num,rpow_natCast,← one_div]
  exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
    ((pow_le_pow_left₀ (by linarith) ht 10).trans (pow_le_pow_right₀ (by linarith) (by decide)))

variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Action J E} {f : I → List J} {w : I → ℝ}

structure Retained (A : Action J E) (n : ℕ) (Q : Submodule ℝ E) [FiniteDimensional ℝ E]
    (f : I → List J) (c h : ℝ) (w : I → ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  short : ∀ a, (f a).length ≤ n^2
  unit : 0 ≤ c ∧ c ≤ 1
  jumps : ∀ a, ‖blockStep A f c a‖ ≤ 4
  defect : ∀ a, ‖Gap.defect Q (blockRot A f a)‖ ≤ 1/(defectScale n:ℝ)^400
  mean : ‖∑ a, w a • Q.starProjection (blockStep A f c a)‖ ≤ 1/(defectScale n:ℝ)^8
  variance : 2/5*((finrank ℝ Q:ℝ)*h) ≤ ∑ a, w a * ‖Q.starProjection (blockStep A f c a)‖^2

variable [FiniteDimensional ℝ E]

lemma Brief.projected_upper (b : Brief A n w f c) (Q : Submodule ℝ E) (x : E) :
    (∑ i, w i * ⟪x,Q.starProjection (blockStep A f c i)⟫^2) ≤ 2*‖x‖^2 := by
  rw [← b.second,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,mul_comm (‖blockStep A f c i‖^2),← mul_pow]
  have hb := (abs_real_inner_le_norm x (Q.starProjection (blockStep A f c i))).trans
    (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le _) (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (b.nn _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem Brief.retain (b : Brief A n w f c) (s : Scale r n) (hl : Labelled A r n) :
    ∃ (h : ℝ) (Q : Submodule ℝ E) (H : Finset I) (v : H → ℝ),
      1000000000000/r < h ∧ 1 ≤ finrank ℝ Q ∧ (finrank ℝ Q:ℝ) ≤ 2/h ∧
      Retained A n Q (fun i : H => f i.val) c h v := by
  obtain ⟨h,_,hh,hd,hP⟩ := b.profile s.lower
  have hx : 1000000000000/r < h := lt_of_not_ge (b.diffuse s hl rfl hd)
  obtain ⟨hp,_,hm⟩ := s.peak hx
  obtain ⟨Q,hQ,hQ',hmass,hdiff⟩ := hP hp
  let D := (defectScale n:ℝ)
  let C := fun i => ‖Gap.defect Q (blockRot A f i)‖
  let Y := blockStep A f c
  have hD : 100 ≤ D := s.defect_large
  have h₀ : 0 < D := by linarith
  have hk : 1 ≤ h*D := (div_le_iff₀ h₀).mp hm
  have hu : (∑ i, if 4 < ‖Y i‖ then w i * (1+‖Y i‖^2) else 0) ≤ D^(-10:ℝ) := by
    simp only [Y,not_lt.mpr (b.jumps _),↓reduceIte,sum_const_zero]
    positivity
  have ht := Twenty.Tail.joint w C Y (by linarith : 2 ≤ D) (by norm_num)
    (by linarith : (4:ℝ) ≤ D) b.nn (s.defect_prices hx hdiff) hu
  have hv : (finrank ℝ Q:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖Q.starProjection (Y i)‖^2 :=
    le_trans (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) hp.le,
      show 0 ≤ D^(-10:ℝ) by positivity]) hmass
  have hh' (x : E) : (∑ i, w i * ⟪x,Q.starProjection (Y i)⟫^2) ≤
      (6*1+3*D^(-10:ℝ))*‖x‖^2 :=
    (b.projected_upper Q x).trans (mul_le_mul_of_nonneg_right (by
      linarith only [show 0 ≤ D^(-10:ℝ) by positivity]) (sq_nonneg _))
  obtain ⟨H,v,hv₁,hv₂,hj,he,hb,hv',_⟩ :=
    Twenty.Tail.Wide.condition w C Y Q.starProjection hQ hD hk hh b.nn b.total
      Q.norm_starProjection_apply_le ht (b.drift.trans s.mean_price) hv hh'
  rw [Real.rpow_neg h₀.le,show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,← one_div] at hb
  refine ⟨h,Q,H,v,hx,hQ,hQ',hv₁,hv₂,fun a => b.short _,⟨b.pos,b.unit⟩,hj,?_,hb,hv'⟩
  intro a
  have ha := he a
  rw [Real.rpow_neg h₀.le,show (400:ℝ) = ↑(400:ℕ) by norm_num,rpow_natCast,← one_div] at ha
  exact ha

end
end PolyWalk

end

-- PolyWalkSigned
section

/-! # Expanding signed blocks

Use the original reversed word for a formal inverse. The rotation
is exactly the inverse, and the period estimate for a word times
its reverse gives the needed bound on its displacement.
-/
namespace PolyWalk
open RotationWord Real Finset Module
noncomputable section

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n r m : ℕ} {c h : ℝ}

def letters (A : Action J E) (f : I → List J) : I ⊕ I → List J :=
  Sum.elim f (fun i => A.invert (f i))

def withInverse (A : Action J E) (f : I → List J) (c : ℝ) : Action (I ⊕ I) E where
  letter a := A.rot (letters A f a)
  step a := c • A.shift (letters A f a)
  rev := Sum.swap
  undo a := by cases a <;> simp [letters,A.rot_invert]

variable (A : Action J E) (f : I → List J)

lemma withInverse_rot (v : List (I ⊕ I)) :
    (withInverse A f c).rot v = A.rot (v.flatMap (letters A f)) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.flatMap_cons,A.rot_append,← ih]
    rfl

lemma withInverse_shift (v : List (I ⊕ I)) :
    (withInverse A f c).shift v = c • A.shift (v.flatMap (letters A f)) := by
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [List.flatMap_cons,A.shift_append,Action.shift,ih,smul_add,map_smul]
    rfl

lemma flat_repeat (v : List I) (m : ℕ) :
    (repeatWord v m).flatMap f = repeatWord (v.flatMap f) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatWord,List.flatMap_append,ih,repeatWord]

variable {A f} {w : I → ℝ} {Q : Submodule ℝ E}

private lemma signed_cost {n : ℕ} (hn : 0 < n) {a b : ℕ} (h : a ≤ b) :
    n^a ≤ n^b := Nat.pow_le_pow_right hn h

private lemma signed_expansion {n a b : ℕ} (hn : 0 < n) (h : 2 + a*(10*10) ≤ b) :
    n^2*((n^a)^10)^10 ≤ n^b := by
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hn h

lemma Scale.expansion_cost (s : Scale r n) :
    n^2*(observation n^10)^10 ≤ horizon n := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) s.lower
  unfold observation horizon
  exact signed_expansion hn (by decide)

lemma Scale.reverse_cost (s : Scale r n) :
    n^2 + n^2 ≤ horizon n ∧ 2*(1/(horizon n:ℝ)) ≤ 1 := by
  have hn := s.lower
  have hn₀ : 0 < n := lt_of_lt_of_le (by decide) hn
  have hp := horizon_pos hn₀
  constructor
  · rw [← two_mul]
    exact (Nat.mul_le_mul_right _ hn).trans
      ((pow_succ' n 2).symm.le.trans (signed_cost hn₀ (a:=2+1) (b:=1000000000000000000) (by decide)))
  · rw [← mul_div_assoc,mul_one,div_le_one hp]
    exact_mod_cast hn.trans (show n ≤ horizon n from le_self_pow₀ hn₀ (by decide))

variable [Fintype I] [FiniteDimensional ℝ E]

lemma Retained.signed_periods (l : Retained A n Q f c h w) (s : Scale r n)
    (hp : A.PowerBound (horizon n) n (1/(horizon n:ℝ))) :
    (withInverse A f c).PowerBound ((observation n^10)^10) n (1/(horizon n:ℝ)) := by
  have hlen (a : I ⊕ I) : (letters A f a).length ≤ n^2 := by
    cases a with
    | inl a => exact l.short a
    | inr a => simpa only [letters,Sum.elim_inr,A.invert_length] using l.short a
  intro v hv
  obtain ⟨m,hm,hm',hg,ht⟩ := hp (v.flatMap (letters A f))
    ((flat_size _ hlen _).trans ((Nat.mul_le_mul_left _ hv).trans s.expansion_cost))
  rw [withInverse_rot]
  refine ⟨m,hm,hm',hg,?_⟩
  rw [withInverse_shift,flat_repeat,norm_smul,Real.norm_eq_abs,abs_of_nonneg l.unit.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) l.unit.2).trans ht

lemma Retained.signed_jumps (l : Retained A n Q f c h w) (s : Scale r n)
    (hp : A.PowerBound (horizon n) n (1/(horizon n:ℝ))) (a : I ⊕ I) :
    ‖(withInverse A f c).step a‖ ≤ 5 := by
  cases a with
  | inl i => exact (l.jumps i).trans (by norm_num)
  | inr i =>
    obtain ⟨ha,hb⟩ := s.reverse_cost
    have hlen : (A.invert (f i) ++ f i).length ≤ horizon n := by
      rw [List.length_append,A.invert_length]
      exact (Nat.add_le_add (l.short _) (l.short _)).trans ha
    have ht := (A.equation_twenty_eight hp hlen (by
      rw [A.rot_append,A.rot_invert,inv_mul_cancel,gap_self]
      exact cutoff_pos (by have := s.lower; omega))).2.trans hb
    have hd := (mul_le_of_le_one_left (norm_nonneg _) l.unit.2).trans ht
    rw [← abs_of_nonneg l.unit.1,← Real.norm_eq_abs,← norm_smul,
      A.shift_append,smul_add,← map_smul] at hd
    change ‖c • A.shift (A.invert (f i))‖ ≤ 5
    have hb' := l.jumps i
    unfold blockStep at hb'
    have hr := norm_sub_le
      (c • A.shift (A.invert (f i)) + A.rot (A.invert (f i)) (c • A.shift (f i)))
      (A.rot (A.invert (f i)) (c • A.shift (f i)))
    rw [add_sub_cancel_right,LinearIsometryEquiv.norm_map] at hr
    linarith only [hr,hd,hb']

lemma Retained.signed_error (l : Retained A n Q f c h w) (a : I ⊕ I) (x : E) :
    ‖Q.starProjection ((withInverse A f c).letter a x) -
      (withInverse A f c).letter a (Q.starProjection x)‖ ≤
      1/(defectScale n:ℝ)^400 * ‖x‖ := by
  have he (i : I) (z : E) :
      ‖Q.starProjection (A.rot (f i) z) - A.rot (f i) (Q.starProjection z)‖ ≤
        1/(defectScale n:ℝ)^400 * ‖z‖ :=
    ((Gap.defect Q (blockRot A f i)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (l.defect i) (norm_nonneg _))
  cases a with
  | inl i => exact he i x
  | inr i =>
    change ‖Q.starProjection (A.rot (A.invert (f i)) x) -
      A.rot (A.invert (f i)) (Q.starProjection x)‖ ≤ _
    rw [A.rot_invert,← norm_difference (A.rot (f i)),← rot_mul,mul_inv_cancel,rot_one,norm_sub_rev]
    have h' := he i ((A.rot (f i))⁻¹ x)
    rw [← rot_mul,mul_inv_cancel,rot_one,LinearIsometryEquiv.norm_map] at h'
    exact h'

end
end PolyWalk

end

-- PolyWalkCompress
section

/-! # Projecting the law onto the spectral subspace

One additional factor of two in the error allowance suffices for
the first polar compression. The projected part of the energy is
then used for the whole rotation descent.
-/
namespace PolyWalk
open RotationWord Real Finset Module Hexagon
noncomputable section
variable {r n P d : ℕ} {h u : ℝ}

lemma Scale.budget (s : Scale r n) :
    Budget n (observation n) ((n:ℝ)^1000000000) :=
  inner_budget ((by decide : 100 ≤ 100000000).trans s.degree) rfl rfl

lemma Scale.margin (s : Scale r n) (he : P = observation n) (hh : 1000000000000/r < h)
    (hd : (d:ℝ) ≤ 2/h) : (2:ℝ)^(d+1) ≤ (P:ℝ)^2 := by
  have hl : 0 < log n := by linarith only [s.large]
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.lower
  have ho : 1 ≤ (n:ℝ) := by linarith
  have hr := rank_factor (by linarith : (0:ℝ) < n) (s.peak hh).2.1 hl hd
  rw [pow_succ]
  refine (mul_le_mul hr hn (by norm_num) (sq_nonneg _)).trans ?_
  rw [← pow_succ,he,observation,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ ho (by decide)

lemma Scale.reserved (s : Scale r n) (he : P = observation n)
    (hr : (2:ℝ)^d ≤ (P:ℝ)^2) {k : ℕ} (hk : k ≤ 1850) :
    1/(horizon n:ℝ) ≤ room P k d := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.lower
  have hp : (2:ℝ) ≤ P := hn.trans (Nat.cast_le.mpr (he.symm ▸ s.budget.hD))
  have h₀ : 0 < (P:ℝ) := by linarith
  refine le_trans ?_ (reserve (i:=200) hp hr (by omega : k+2 ≤ 10*200))
  rw [Nat.cast_pow,← pow_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [he,observation,Nat.cast_pow,horizon,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma Scale.small_defect (s : Scale r n) (he : P = observation n) :
    1/(defectScale n:ℝ)^400 ≤ 1/(P:ℝ)^1202 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.lower
  rw [he,observation,defectScale,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {A : Action J E}

lemma compressed_periods (s : Scale r n) (he : P = observation n)
    (b : Budget n P u) (hr : (2:ℝ)^(finrank ℝ Q+1) ≤ (P:ℝ)^2)
    (hj : ∀ a, ‖A.step a‖ ≤ u)
    (hb : A.PowerBound ((P^10)^10) n (1/(horizon n:ℝ)))
    {B : Action J Q} (c : Cut A Q B (1/(P:ℝ)^1200))
    (v : List J) (hv : v.length ≤ (P^10)^10) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
      gap (B.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ Q) ∧
      ‖B.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ Q) := by
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  obtain ⟨m,hm,hm',hg,hy⟩ := hb v hv
  have hlen : (repeatWord v m).length ≤ P^102 := by
    rw [repeat_length]
    exact repeat_cost b.hD hm' hv
  obtain ⟨hg',hy'⟩ := word_errors hp hr b.to_time hlen
  have ht := Nat.lt_succ_self (finrank ℝ Q)
  rw [show A.rot v ^ m = A.rot (repeatWord v m) from (repeat_eval A.letter v m).symm] at hg
  refine ⟨m,hm,hm',?_,?_⟩
  · rw [show B.rot v ^ m = B.rot (repeatWord v m) from (repeat_eval B.letter v m).symm]
    exact (c.rotation_bound _ hg).trans
      ((add_le_add hg' (s.reserved he hr le_rfl)).trans (double_room hp ht))
  · have hh := (c.shifted_word b.pos.le hj (repeatWord v m)).trans hy'
    have hh' := (Q.norm_orthogonalProjectionOnto_apply_le _).trans hy
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add hh (hh'.trans (s.reserved he hr (by decide)))).trans (double_room hp ht))

variable [Fintype I] {w : I → ℝ} {f : I → List J} {c : ℝ}

theorem Retained.compress (l : Retained A n Q f c h w) (s : Scale r n)
    (hh : 1000000000000/r < h) (hd : (finrank ℝ Q:ℝ) ≤ 2/h)
    (hb : A.PowerBound (horizon n) n (1/(horizon n:ℝ))) :
    ∃ B : Action (I ⊕ I) Q, Phase B (signedWeight w) n (observation n)
      (finrank ℝ Q) ((n:ℝ)^1000000000) h := by
  let P := observation n
  let U := (n:ℝ)^1000000000
  let D := withInverse A f c
  have b : Budget n P U := s.budget
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  have hP := b.time_pos
  have hr : (2:ℝ)^(finrank ℝ Q+1) ≤ (P:ℝ)^2 := s.margin rfl hh hd
  have hr' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_succ (finrank ℝ Q))).trans hr
  have hu : 5 ≤ U := by linarith only [b.large]
  have hj (a) : ‖D.step a‖ ≤ 5 := l.signed_jumps s hb a
  obtain ⟨hε,hδ,_⟩ := polar_prices b.time_large
  obtain ⟨B,C⟩ := Polar.make_cut D Q (by positivity) hε hδ
    (fun a x => (l.signed_error a x).trans
      (mul_le_mul_of_nonneg_right (s.small_defect rfl) (norm_nonneg _)))
  have hj' (a) : ‖B.step a‖ ≤ 5 := by
    rw [C.step]
    exact (Q.norm_orthogonalProjectionOnto_apply_le _).trans (hj a)
  refine ⟨B,le_rfl,?_,?_,fun a => (hj' a).trans hu,?_,?_,hj',?_⟩
  · intro a
    cases a with
    | inl a => exact l.nn a
    | inr _ => exact le_rfl
  · simpa [Fintype.sum_sum_type,signedWeight] using l.total
  · have hm := l.mean
    have hD : defectScale n = P^10 := by unfold defectScale P observation; rw [← pow_mul]
    rw [hD] at hm
    have hm' := hm.trans (reserve (k:=20) hp hr' (by decide))
    simp only [C.step,Fintype.sum_sum_type,signedWeight,Sum.elim_inl,Sum.elim_inr,zero_smul,
      sum_const_zero,add_zero,← map_smul,← map_sum]
    simp only [← map_smul,← map_sum] at hm'
    exact hm'
  · refine le_trans ?_ (show 2/5*((finrank ℝ Q:ℝ)*h) ≤
        ∑ a, signedWeight w a * ‖B.step a‖^2 from ?_)
    · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) (s.peak hh).1.le]
    · simp only [C.step,Fintype.sum_sum_type,signedWeight,Sum.elim_inl,Sum.elim_inr,zero_mul,
        sum_const_zero,add_zero]
      exact l.variance
  · exact compressed_periods s rfl b hr (fun a => (hj a).trans hu) (l.signed_periods s hb) C

end
end PolyWalk

end

-- PolyWalkRenew
section

/-! # Returning to a shorter time

At the end of the rotation descent, rotation codes suffice as labels.
Cayley–Hamilton gives a period bounded exponentially in the reduced
rank, and there is room to normalize the energy back to two.
-/
namespace PolyWalk
open RotationWord HexRotation Hexagon Real Module
noncomputable section

variable {r n d P y : ℕ} {c h z : ℝ}

lemma afford {e : ℕ} (hy : 100 ≤ y) (hp : horizon y * y^2 ≤ P)
    (he : 1 ≤ e) (hc : c ≤ (y:ℝ)) :
    c * (1/(P:ℝ)^e) ≤ 1/(horizon y:ℝ) := by
  have ht := horizon_pos (by omega : 1 ≤ y)
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hm : horizon y * y ≤ P :=
    (Nat.mul_le_mul_left _ (le_self_pow₀ (by omega : 1 ≤ y) (by decide))).trans hp
  have h₀ : 0 < (P:ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (Nat.mul_pos (Nat.cast_pos.mp ht) (by omega)) hm)
  have h₁ : 1 ≤ (P:ℝ) := by exact_mod_cast (Nat.cast_pos.mp h₀ : 1 ≤ P)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) ht,one_mul,mul_comm c]
  refine (mul_le_mul_of_nonneg_left hc ht.le).trans (le_trans ?_ (le_self_pow₀ h₁ (Nat.ne_of_gt he)))
  exact_mod_cast hm

lemma normalize_price (hy : 100 ≤ (y:ℝ)) (hh : 0 < h) (hb : 10/h ≤ y)
    (hz : h/5 ≤ z) : 2 ≤ ((y:ℝ)/5)^2*z := by
  have ht := (div_le_iff₀ hh).mp hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (sq_nonneg ((y:ℝ)/5)))
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) y),hy]

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scaleBy (A : Action J E) (c : ℝ) : Action J E where
  letter := A.letter
  step a := c • A.step a
  rev := A.rev
  undo := A.undo

lemma scaleBy_shift (A : Action J E) (v : List J) :
    (scaleBy A c).shift v = c • A.shift v := by
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [Action.shift,Action.shift,ih,smul_add,map_smul]
    rfl

variable [FiniteDimensional ℝ E] {A : Action J E}

lemma fresh_periods (hy : 100 ≤ y) (hp : horizon y * y^2 ≤ P)
    (hr : 41^finrank ℝ E ≤ y) (hc : 0 ≤ c) (hc' : c ≤ (y:ℝ))
    (ha : Relations A P (error P)) :
    (scaleBy A c).PowerBound (horizon y) y (1/(horizon y:ℝ)) := by
  intro v hv
  obtain ⟨m,hm,hm',hg⟩ := HexRotation.short_power (A.rot v)
  have hb := hm'.trans (hr.trans (show y ≤ y^2 from le_self_pow₀ (by omega) (by decide)))
  have hl : (repeatWord v m).length ≤ 2*P := by
    rw [repeat_length]
    exact ((Nat.mul_le_mul hv hb).trans hp).trans (Nat.le_mul_of_pos_left _ (by decide))
  have he : A.rot (repeatWord v m) = A.rot v ^ m := repeat_eval A.letter v m
  have ht := ha (repeatWord v m) hl (by rw [he]; exact hg.le.trans (by norm_num))
  rw [he] at ht
  have h₁ : error P ≤ 1/(horizon y:ℝ) := by
    simpa only [one_mul,error] using afford (e:=200) hy hp (by decide)
      (by exact_mod_cast (show 1 ≤ y by omega) : (1:ℝ) ≤ y)
  refine ⟨m,hm,hb,((le_add_of_nonneg_right (norm_nonneg _)).trans ht).trans h₁,?_⟩
  rw [scaleBy_shift,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  have h₂ := (le_add_of_nonneg_left (gap_nonneg _ _)).trans ht
  exact (mul_le_mul_of_nonneg_left h₂ hc).trans (afford hy hp (by decide) hc')

lemma fresh_labels (hy : 100 ≤ y) (hp : horizon y * y^2 ≤ P)
    (hr : finrank ℝ E ≤ d) (hc : 0 ≤ c) (hc' : c ≤ (y:ℝ))
    (ha : Relations A P (error P)) :
    Labelled (scaleBy A c) d y := by
  obtain ⟨f,hf⟩ := HexRotation.classes A hr ha
  have h₀ : 1 ≤ horizon y := Nat.cast_pos.mp (horizon_pos (by omega))
  have hl := (Nat.le_mul_of_pos_right (horizon y) (pow_pos (by omega : 0 < y) 2)).trans hp
  let inc (v : {v : List J // v.length ≤ horizon y}) :
      {v : List J // v.length ≤ P} := ⟨v.val,v.property.trans hl⟩
  refine ⟨fun v => f (inc v),fun u v huv => ?_⟩
  rw [scaleBy_shift,scaleBy_shift,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (hf (inc u) (inc v) huv).2 hc).trans ?_
  rw [mul_left_comm]
  have hx := afford (e:=200) hy hp (by decide) hc'
  refine (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have ht : 2 ≤ horizon y :=
    le_trans (by omega : 2 ≤ y) (le_self_pow₀ (by omega) (by decide))
  rw [← mul_div_assoc,mul_one,div_le_one (Nat.cast_pos.mpr h₀)]
  exact_mod_cast ht

variable [Fintype J] {w : J → ℝ}

theorem Phase.renew (p : Phase A w n (observation n) d ((n:ℝ)^1000000000) h)
    (s : Scale r n) (hh : 1000000000000/r < h) (hd : (d:ℝ) ≤ 2/h) (hd' : 1 ≤ d)
    (ha : Relations A (observation n) (error (observation n))) :
    ∃ c : ℝ, Packet (scaleBy A c) w (child r) (size (child r)) := by
  let y := size (child r)
  let z := ∑ i, w i * ‖A.step i‖^2
  have hh' := (s.peak hh).1
  have hy : (100:ℝ) ≤ y := by exact_mod_cast s.next_size
  have hz : h/5 ≤ z := by
    have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
    refine le_trans ?_ p.variance
    linarith only [mul_le_mul_of_nonneg_right h₁ hh'.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)) hh'.le]
  obtain ⟨c,hc,hc',he⟩ := renormalize (by positivity) (lt_of_lt_of_le (by positivity) hz)
    (normalize_price hy hh' (s.next_factor hh) hz)
  have hc'' : c ≤ (y:ℝ) := by linarith only [hc',hy]
  have hr := p.rank.trans (s.rank hh hd)
  refine ⟨c,p.nn,p.total,?_,?_,?_,fresh_periods s.next_size s.next_cost
    (Scale.next_rank hr) hc hc'' ha,fresh_labels s.next_size s.next_cost hr hc hc'' ha⟩
  · intro a
    change ‖c • A.step a‖ ≤ (y:ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (p.bounded a) hc).trans (by linarith only [hc'])
  · change ‖∑ i, w i • c • A.step i‖ ≤ _
    rw [scaled_mean _ _ hc]
    have hp : (2:ℝ) ≤ observation n := by linarith only [s.budget.time_large]
    have hm := p.mean.trans (room_le hp (le_rfl : 20 ≤ 20))
    exact (mul_le_mul_of_nonneg_left hm hc).trans (afford s.next_size s.next_cost (by decide) hc'')
  · exact (scaled_second w A.step c).trans he

theorem Phase.finish (p : Phase A w n (observation n) d ((n:ℝ)^1000000000) h)
    (s : Scale r n) (hh : 1000000000000/r < h) (hd : (d:ℝ) ≤ 2/h) (hd' : 1 ≤ d)
    (ha : Relations A (observation n) (error (observation n)))
    (hs : d < 2000000000000000) : False := by
  have hp : (2:ℝ) ≤ observation n := by linarith only [s.budget.time_large]
  have hl : 0 < log n := by linarith only [s.large]
  obtain ⟨h₀,h₁,_⟩ := s.peak hh
  exact HexRotation.small_impossible A w s.budget p.rank (s.small_cost (s.rank hh hd) hs)
    (trace_floor s.budget hl h₁ hd') p.nn p.total p.jump (p.mean.trans (room_le hp (by decide)))
    ((le_add_of_nonneg_right (by positivity)).trans p.variance) ha

end
end PolyWalk

end

-- PolyWalkDescent
section

/-! # Descent on the label budget

The inductive parameter bounds the logarithm of the number of labels
by a constant times its square. There is no dimension restriction on
the ambient space or bound on the size of the alphabet.
-/
namespace PolyWalk
open RotationWord HexRotation Real Module

def Obstruction (r : ℕ) : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ} {n : ℕ},
      Scale r n → Packet A w r n → False

theorem impossible (r : ℕ) : Obstruction r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro J E _ _ _ _ A w n s l
    obtain ⟨c,b⟩ := l.brief s.lower
    obtain ⟨h,Q,H,v,hh,hQ,hd,hv⟩ := b.retain s l.labels
    obtain ⟨B,p⟩ := hv.compress s hh hd l.periods
    have hl : 0 < log n := by linarith only [s.large]
    refine p.terminal s.budget hl (s.peak hh).2.1 hd False ?_
    intro F _ _ _ C q ha
    by_cases hs : finrank ℝ Q < 2000000000000000
    · exact q.finish s hh hd hQ ha hs
    have hy : Scale (child r) (size (child r)) := ⟨(le_of_not_gt hs).trans (s.rank hh hd),rfl⟩
    obtain ⟨a,hc⟩ := q.renew s hh hd hQ ha
    exact ih (child r) s.child_bounds.2.2 hy hc

end PolyWalk

end

-- PolyWalkRoot
section

/-! # Applying the obstruction to a word ball

Use the endpoint of each word as its label. Bounded orders give exact
periods on the initial scale. Only the subsequent compressed laws
need the error terms in the abstract obstruction.
-/
namespace PolyWalk
open RotationWord Walk Hexagon WordBall Diameter Equiv Real
noncomputable section

variable {X E : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm X)} {r n T : ℕ}

def rootAction (M : Model S E T) (hs : ∀ g ∈ S, g⁻¹ ∈ S) : Action S E where
  letter a := walkHom M a.val
  step a := M.b a.val
  rev a := ⟨a.val⁻¹,hs _ a.property⟩
  undo a := map_inv (walkHom M) a.val

variable (M : Model S E T) (hs : ∀ g ∈ S, g⁻¹ ∈ S)

lemma root_rot (v : List S) :
    (rootAction M hs).rot v = walkHom M (v.map Subtype.val).prod := by
  induction v with
  | nil => simp [Action.rot]
  | cons a v ih =>
    rw [List.map_cons,List.prod_cons,map_mul,← ih]
    rfl

lemma root_shift (v : List S) :
    (rootAction M hs).shift v = M.b (v.map Subtype.val).prod := by
  induction v with
  | nil => simp [Action.shift,M.zero]
  | cons a v ih =>
    rw [List.map_cons,List.prod_cons,M.add,Action.shift,ih]
    rfl

lemma root_mean (hn : 1 ≤ n) (ht : horizon n ≤ T) :
    ‖∑ i, M.w i • (rootAction M hs).step i‖ ≤ 1/(horizon n:ℝ) := by
  have ht' := horizon_pos hn
  have h₁ : 1 ≤ T := (Nat.cast_pos.mp ht').trans_le ht
  have hm := M.small_eps h₁ h₁
  rw [Nat.cast_one,sqrt_one,one_mul,← one_div] at hm
  refine hm.trans (one_div_le_one_div_of_le ht' ?_)
  exact (Nat.cast_le.mpr ht).trans
    (le_self_pow₀ (by exact_mod_cast h₁) (by decide))

variable [DecidableEq X]

lemma root_mem (v : List S) (hv : v.length ≤ T) : (v.map Subtype.val).prod ∈ ball S T := by
  refine mem_ball.mpr ⟨v.map Subtype.val,?_,?_,rfl⟩
  · intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    exact a.property
  · rwa [List.length_map]

lemma root_periods (hn : Fintype.card X ≤ n) (ht : horizon n ≤ T)
    (ho : ∀ g ∈ ball S T, orderOf g ≤ (Fintype.card X)^2) :
    (rootAction M hs).PowerBound (horizon n) n (1/(horizon n:ℝ)) := by
  refine (rootAction M hs).powerBound_of_relations Subtype.val (fun v hv =>
    (ho _ (root_mem v (hv.trans ht))).trans (Nat.pow_le_pow_left hn _)) ?_
  intro v _ he
  rw [root_rot,root_shift,he,map_one,M.zero,gap_self,norm_zero,zero_add]
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

lemma root_labels (ht : horizon n ≤ T) (hb : (ball S T).card ≤ 128^(r^2)) :
    Labelled (rootAction M hs) r n := by
  let f : (ball S T) ↪ Fin (128^(r^2)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (ball S T))).toEmbedding.trans (Fin.castLEEmb hb)
  let val (v : {v : List S // v.length ≤ horizon n}) : (ball S T) :=
    ⟨(v.val.map Subtype.val).prod,root_mem _ (v.property.trans ht)⟩
  refine ⟨fun v => f (val v),fun u v huv => ?_⟩
  have he : (u.val.map Subtype.val).prod = (v.val.map Subtype.val).prod :=
    congrArg Subtype.val (f.injective huv)
  rw [root_shift,root_shift,he,sub_self,norm_zero]
  exact zero_le_one

theorem ball_growth (a : Ready S) (s : Scale r n)
    (hn : 2*(Fintype.card X)^2 ≤ n) (ht : horizon n ≤ T)
    (ht' : (Fintype.card X)^10 ≤ T)
    (hm : ¬ Covers S (T^40)) (ho : ∀ g ∈ ball S T, orderOf g ≤ (Fintype.card X)^2) :
    128^(r^2) < (ball S T).card := by
  have h₀ := (by decide : 2 ≤ 10^16).trans a.degree
  have hx : Fintype.card X ≤ n :=
    (le_self_pow₀ (by omega : 1 ≤ Fintype.card X) (by decide : 2 ≠ 0)).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans hn)
  unfold Covers at hm
  push Not at hm
  obtain ⟨y,hy,hy'⟩ := hm
  obtain ⟨M⟩ := exists_model a.symm h₀ ht' a.few a.gen y hy hy'
  apply lt_of_not_ge
  intro hb
  refine impossible r (A:=rootAction M a.symm) (w:=M.w) s
    ⟨M.nn,M.total,?_,root_mean M a.symm (by omega) ht,M.second,
      root_periods M a.symm hx ht ho,root_labels M a.symm ht hb⟩
  intro i
  exact (M.bound i).trans (by exact_mod_cast hn)

end
end PolyWalk

end

-- PolyWalkBounded
section

/-! # A polynomial radius for the bounded-order alternative

For K at least one and at least H, choose r = K ceil(log m),
where m is the degree. The time spent on the first scale is at
most m^(200 K 10^18). Each subsequent scale fits inside that time.
-/
namespace PolyWalk
open Real Hexagon WordBall
noncomputable section

def cost (K : ℕ) := 200*K*1000000000000000000
def start := ⌈exp (2000000000000000:ℝ)⌉₊

variable {m n r K : ℕ} {H : ℝ}

lemma cost_large (hk : 1 ≤ K) : 10 ≤ cost K := by
  unfold cost
  omega

lemma start_log (hm : start ≤ m) : 2000000000000000 ≤ log m := by
  have h : exp (2000000000000000:ℝ) ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  simpa only [log_exp] using log_le_log (exp_pos _) h

lemma start_scale (hm : start ≤ m) (hk : 1 ≤ K)
    (hr : r = K*⌈log m⌉₊) : Scale r (size r) := by
  have hh := (start_log hm).trans (Nat.le_ceil (log m))
  refine ⟨?_,rfl⟩
  rw [hr]
  exact le_trans (by exact_mod_cast hh : 2000000000000000 ≤ ⌈log m⌉₊)
    (Nat.le_mul_of_pos_left _ hk)

lemma start_room (hm : 2 ≤ m) (hl : 1 ≤ log m) (hk : 1 ≤ K)
    (hr : r = K*⌈log m⌉₊) (s : Scale r n) : 2*m^2 ≤ n := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) s.lower
  have hh : log m ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr (hr.symm ▸
    Nat.le_mul_of_pos_left _ hk))
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hh,s.exponent,hl,log_two_lt_d9]

lemma start_time (hm : 2 ≤ m) (hl : 1 ≤ log m)
    (hr : r = K*⌈log m⌉₊) (s : Scale r n) :
    horizon n ≤ m^(cost K) := by
  have hn := horizon_pos (show 1 ≤ n by have := s.lower; omega)
  have hm' : 0 < (m:ℝ) := by positivity
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  apply (log_le_log_iff hn (pow_pos hm' _)).mp
  rw [horizon,Nat.cast_pow,log_pow,log_pow,cost,s.eq,size,Nat.cast_pow,log_pow]
  push_cast
  have hu : (r:ℝ) ≤ K * (2*log m) := by
    rw [hr,Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ log m)).le.trans (by linarith)
  have ht := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [hu,ht,Nat.cast_nonneg (α:=ℝ) r]

lemma start_count (hl : 1 ≤ log m) (hk : 1 ≤ K) (hh : H ≤ K)
    (hr : r = K*⌈log m⌉₊) :
    H * (log m)^2 ≤ log ((128^(r^2):ℕ):ℝ) := by
  rw [Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat]
  have h₁ : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : 1 ≤ log 128 := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 2^2) (by norm_num : (2:ℝ)^2 ≤ 128)
    rw [log_pow,Nat.cast_ofNat] at ht
    linarith only [ht,log_two_gt_d9]
  have hb : (K:ℝ)*log m ≤ r := by
    rw [hr,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) h₂)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀ h₁ (by decide))) (sq_nonneg _)

theorem bounded_order_at (hk : 1 ≤ K) (hh : H ≤ K) :
    BoundedOrder H (cost K) start := by
  intro X _ _ S m hm a hno ho
  have hm' : 2 ≤ m := (by decide : 2 ≤ 10^16).trans a.degree
  have hl : 1 ≤ log m := by linarith only [start_log hm]
  let r := K*⌈log m⌉₊
  have s : Scale r (size r) := start_scale hm hk rfl
  have hb := ball_growth a s (start_room hm' hl hk rfl s) (start_time hm' hl rfl s)
    (Nat.pow_le_pow_right (by omega : 0 < m) (cost_large hk)) hno ho
  exact (start_count hl hk hh rfl).trans
    (log_le_log (Nat.cast_pos.mpr (pow_pos (by decide) _)) (Nat.cast_le.mpr hb.le))

theorem bounded_order (H : ℝ) (hp : 0 < H) :
    ∃ b n₀ : ℕ, 1 ≤ b ∧ Hexagon.BoundedOrder H b n₀ := by
  have hk : 1 ≤ ⌈H⌉₊ := Nat.ceil_pos.mpr hp
  exact ⟨cost ⌈H⌉₊,start,(by decide : 1 ≤ 10).trans (cost_large hk),
    bounded_order_at hk (Nat.le_ceil _)⟩

end
end PolyWalk

end

end

-- PolyTupleNorms.lean
section

-- PolyManyProbe
section

/-! # Testing a tuple walk against two vectors in counting norm -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def form (i s : ℕ) (p : Prob V) (v u : Tuple V i → (Fin s → V) → ℝ) : ℝ :=
  p.E fun g => ∑ P, ∑ z, v P z * u (onTuple i g P) (postperm (Fin s) g z)

def PrefixBound (i : ℕ) (p : Prob V) (δ : ℝ) : Prop :=
  ∀ x y : Tuple V i → ℝ, (∑ P, x P ^ 2) ≤ 1 → (∑ P, y P ^ 2) ≤ 1 →
    |p.E (fun g => ∑ P, x P * y (onTuple i g P)) -
      (Prob.unif V).E (fun g => ∑ P, x P * y (onTuple i g P))| ≤ δ

def RowBound (i s : ℕ) (p : Prob V) (ε : ℝ) : Prop :=
  ∀ v u : Tuple V i → (Fin s → V) → ℝ,
    (∀ P, harmonic prefixRow P (v P)) →
    (∑ P, ∑ z, v P z ^ 2) ≤ 1 → (∑ P, ∑ z, u P z ^ 2) ≤ 1 →
    |form i s p v u| ≤ ε

variable {i s : ℕ} {p : Prob V}

lemma form_sum (x y u : Tuple V i → (Fin s → V) → ℝ) :
    form i s p (x+y) u = form i s p x u + form i s p y u := by
  simp only [form,Prob.E,Pi.add_apply,add_mul,sum_add_distrib,mul_add]

lemma form_sum_right (v x y : Tuple V i → (Fin s → V) → ℝ) :
    form i s p v (x+y) = form i s p v x + form i s p v y := by
  simp only [form,Prob.E,Pi.add_apply,mul_add,sum_add_distrib]

omit [DecidableEq V] in
lemma move_squares (u : Tuple V i → (Fin s → V) → ℝ) (g : Perm V) :
    (∑ P, ∑ z, u (onTuple i g P) (postperm (Fin s) g z)^2) =
      ∑ P, ∑ z, u P z ^ 2 := by
  exact Fintype.sum_equiv (onTuple i g) _ _ fun P =>
    Fintype.sum_equiv (postperm (Fin s) g) _ _ fun z => rfl

end
end PolyDiam.ManyStep


end

-- PolySingular
section

/-! # Singular values of tuple walks
Taking the transpose merely reverses the relabelling. We use the left singular
vector, so that a harmonicity hypothesis is only needed on the first test. -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {j : ℕ} {p : Prob V} {δ : ℝ}

abbrev Vec (V : Type) (j : ℕ) [Fintype V] [DecidableEq V] := Rows (Tuple V j)

def diff (p : Prob V) (g : Perm V) := p.w g - (Prob.unif V).w g

def op (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (onTuple j)

def tr (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (fun g => onTuple j g⁻¹)

def sqOp (j : ℕ) (p : Prob V) := (op j p).comp (tr j p)

theorem tr_pair (x y : Vec V j) :
    inner ℝ (tr j p x) y = inner ℝ x (op j p y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tr, op, Real.inner_apply, walk_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Tuple V j)))]
  apply sum_congr rfl
  intro g _
  apply Fintype.sum_equiv (onTuple j g⁻¹)
  intro z
  have he : onTuple j g (onTuple j g⁻¹ z) = z := by
    ext a
    exact g.apply_symm_apply (z a)
  rw [he]
  ring

theorem sqSym (j : ℕ) (p : Prob V) : (sqOp j p).IsSymmetric := by
  intro x y
  change inner ℝ (op j p (tr j p x)) y = inner ℝ x (op j p (tr j p y))
  rw [real_inner_comm, ← tr_pair, real_inner_comm, tr_pair]

theorem tr_pair_eq (x y : Vec V j) :
    inner ℝ (tr j p x) y =
      p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
      (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) := by
  rw [tr_pair, PiLp.inner_apply]
  simp only [op, Real.inner_apply, walk_apply, mul_sum]
  rw [sum_comm, Prob.E, Prob.E, ← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rw [← sub_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by unfold diff; ring

theorem vec_sq {X : Type} [Fintype X] (x : Rows X) :
    ∑ z, x z ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem dot_zero_bound {X : Type} [Fintype X] (x : Rows X) (hd : 0 ≤ δ)
    (h : ∀ y : Rows X, ‖y‖ ≤ 1 → |inner ℝ x y| ≤ δ) : ‖x‖ ≤ δ := by
  by_cases hx : x = 0
  · simpa only [hx, norm_zero] using hd
  have hn := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne',
    abs_of_pos hn] at hh
  exact hh

theorem bound_scale {X : Type} [Fintype X] {T : Rows X →ₗ[ℝ] Rows X} (x : Rows X)
    (h : ∀ c : ℝ, ‖c • x‖ ≤ 1 → ‖T (c • x)‖ ≤ δ) :
    ‖T x‖ ≤ δ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have he : ‖(‖x‖⁻¹ : ℝ)‖ = ‖x‖⁻¹ := (Real.norm_eq_abs _).trans (abs_of_pos (inv_pos.mpr hn))
  have hh := h ‖x‖⁻¹ (by rw [norm_smul, he, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, norm_smul, he, inv_mul_le_iff₀ hn, mul_comm] at hh
  exact hh

theorem PrefixBound.tr_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖tr j p x‖ ≤ δ * ‖x‖ := by
  apply bound_scale
  intro c hc
  apply dot_zero_bound _ hd
  intro y hy
  rw [tr_pair_eq]
  exact h (c • x).ofLp y.ofLp
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hc)
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hy)

theorem prefix_of_tr (hd : 0 ≤ δ) (h : ∀ x : Vec V j, ‖tr j p x‖ ≤ δ * ‖x‖) :
    PrefixBound j p δ := by
  intro x y hx hy
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  have ha : ‖a‖ ≤ 1 := by
    have hh : ‖a‖ ^ 2 ≤ 1 := (vec_sq a).symm.trans_le hx
    nlinarith
  have hb : ‖b‖ ≤ 1 := by
    have hh : ‖b‖ ^ 2 ≤ 1 := (vec_sq b).symm.trans_le hy
    nlinarith
  rw [← tr_pair_eq a b]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
      ((h a).trans (mul_le_of_le_one_right hd ha)))

theorem PrefixBound.op_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖op j p x‖ ≤ δ * ‖x‖ := by
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [real_inner_comm, ← tr_pair]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((h.tr_contract hd y).trans (mul_le_of_le_one_right hd hy)) (norm_nonneg _))

theorem PrefixBound.sq_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖sqOp j p x‖ ≤ δ^2 * ‖x‖ := by
  rw [sq, mul_assoc]
  exact (h.op_contract hd _).trans (mul_le_mul_of_nonneg_left (h.tr_contract hd _) hd)

end
end PolyDiam.ManyStep


end

-- PolyDelete
section

/-! # Deleting one coordinate of a singular vector -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

def full (f : Vec V j) (x : Fin j → V) : ℝ :=
  if h : Function.Injective x then f ⟨x,h⟩ else 0

lemma full_inj (f : Vec V j) (x : Tuple V j) : full f x = f x := dif_pos x.injective

lemma full_nz (f : Vec V j) (x : Fin j → V) (hx : full f x ≠ 0) : Function.Injective x :=
  by_contra fun h => hx (dif_neg h)

lemma full_walk (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V j) (x : Fin j → V) :
    full (walk w (fun g => onTuple j (a g)) f) x =
    ∑ g, w g * full f (a g ∘ x) := by
  by_cases hx : Function.Injective x
  · rw [full,dif_pos hx,walk_apply]
    exact sum_congr rfl fun g _ => congrArg (w g * ·)
      (full_inj f (onTuple j (a g) ⟨x,hx⟩)).symm
  · rw [full,dif_neg hx]
    symm
    apply sum_eq_zero
    intro g _
    have hb : ¬Function.Injective (a g ∘ x) :=
      fun h => hx fun _ _ e => h (congrArg (a g) e)
    rw [full,dif_neg hb,mul_zero]

def ins (r : Fin (j+1)) (z : Fin j → V) (y : V) : Fin (j+1) → V :=
  r.insertNth (α := fun _ => V) y z

omit [DecidableEq V] [Fintype V] in
lemma ins_relabel (r : Fin (j+1)) (z : Fin j → V) (g : Perm V) (y : V) :
    g ∘ ins r z y = ins r (g ∘ z) (g y) := by
  symm
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp [ins]
  · funext a
    simp [ins,Fin.removeNth]

def delete (r : Fin (j+1)) : Vec V (j+1) →ₗ[ℝ] Vec V j where
  toFun f := WithLp.toLp 2 fun x => ∑ y, full f (ins r x y)
  map_add' f g := by
    ext x
    change ∑ y, full (f+g) (ins r x y) =
      (∑ y, full f (ins r x y)) + ∑ y, full g (ins r x y)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp
  map_smul' c f := by
    ext x
    change ∑ y, full (c • f) (ins r x y) = c * ∑ y, full f (ins r x y)
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp

lemma delete_walk (r : Fin (j+1)) (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V (j+1)) :
    walk w (fun g => onTuple j (a g)) (delete r f) =
    delete r (walk w (fun g => onTuple (j+1) (a g)) f) := by
  ext x
  change (∑ g, w g * ∑ y, full f (ins r (a g ∘ x) y)) =
    ∑ y, full (walk w (fun g => onTuple (j+1) (a g)) f) (ins r x y)
  simp_rw [full_walk,ins_relabel,mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun g _ => (Equiv.sum_comp (a g) (fun y => w g * full f (ins r (a g ∘ x) y))).symm

lemma delete_sq (r : Fin (j+1)) (f : Vec V (j+1)) :
    sqOp j p (delete r f) = delete r (sqOp (j+1) p f) := by
  change op j p (tr j p (delete r f)) = delete r (op (j+1) p (tr (j+1) p f))
  rw [tr, delete_walk r _ (fun g => g⁻¹)]
  exact delete_walk r _ id _

theorem high_harmonic (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    {a : ℝ} {f : Vec V (j+1)} (he : sqOp (j+1) p f = a • f)
    (ha : δ^2 < |a|) : HarmonicFill.Harmonic (full f) := by
  intro r z
  have heq (y : V) : Function.update z r y = ins r (z ∘ r.succAbove) y := by
    symm
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨by simp,
      (Function.update_comp_eq_of_forall_ne z y r.succAbove_ne).symm⟩
  simp_rw [heq]
  by_cases hn : Function.Injective (z ∘ r.succAbove)
  · have hh := kernel_of_large_eigen (delete r) (delete_sq r) (h.sq_contract hd) he ha
    exact congrArg (fun t : Vec V j => t ⟨_,hn⟩) hh
  · apply sum_eq_zero
    intro y _
    apply dif_neg
    intro hin
    apply hn
    have hh := hin.comp (Fin.succAbove_right_injective (p:=r))
    simpa only [ins,Function.comp_def,Fin.insertNth_apply_succAbove] using hh

end
end PolyDiam.ManyStep


end

-- PolySlice
section

/-! # Passing to prefix and suffix rows -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}


def slice (i s : ℕ) (f : Vec V (i+s)) (P : Tuple V i) : (Fin s → V) → ℝ :=
  HarmonicFill.row finSumFinEquiv (full f) P

lemma slice_harmonic {f : Vec V (i+s)} (hf : HarmonicFill.Harmonic (full f))
    (P : Tuple V i) : harmonic prefixRow P (slice i s f P) := by
  refine ⟨?_, fun z a => row_harmonic hf finSumFinEquiv P a z⟩
  intro z hz
  by_contra he
  have hs := row_supported (full_nz f) finSumFinEquiv P z he
  exact hz ⟨hs.1, fun a b hab => hs.2 a (mem_image.mpr ⟨b,mem_univ _,hab.symm⟩)⟩

lemma sum_slices (i s : ℕ) (f : (Fin (i+s) → V) → ℝ)
    (hf : ∀ x, ¬Function.Injective x → f x = 0) :
    (∑ P : Tuple V i, ∑ z : Fin s → V, HarmonicFill.row finSumFinEquiv f P z) =
    ∑ x : Tuple V (i+s), f x := by
  rw [← inj_sum f _ (fun _ => rfl) hf, ← (splitTuple finSumFinEquiv V).symm.sum_comp f,
      Fintype.sum_prod_type]
  symm
  apply inj_sum _ _ (fun _ => rfl)
  intro y hy
  apply sum_eq_zero
  intro z _
  apply hf
  intro he
  apply hy
  intro a b hab
  have eq : finSumFinEquiv (Sum.inl a : Fin i ⊕ Fin s) =
      finSumFinEquiv (Sum.inl b) := he (by simp [splitTuple, hab])
  exact Sum.inl.inj (finSumFinEquiv.injective eq)

lemma slice_sq (i s : ℕ) (f : Vec V (i+s)) :
    ∑ P, ∑ z, slice i s f P z ^ 2 = ‖f‖ ^ 2 := by
  have h := sum_slices i s (fun x => full f x ^ 2) (by
    intro x hx; simp only [full,dif_neg hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow])
  simp only [full_inj] at h
  exact h.trans (vec_sq f)

omit [Fintype V] [DecidableEq V] in
lemma combined_move (g : Perm V) (P : Fin i → V) (z : Fin s → V) :
    g ∘ ((splitTuple finSumFinEquiv V).symm (P,z)) =
    (splitTuple finSumFinEquiv V).symm (g ∘ P, g ∘ z) := by
  funext j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
  cases a <;> simp [splitTuple]

lemma slice_form (i s : ℕ) (f u : Vec V (i+s)) (p : Prob V) :
    form i s p (slice i s f) (slice i s u) =
    p.E (fun g => ∑ x, f x * u (onTuple (i+s) g x)) := by
  apply congrArg p.E
  funext g
  have h := sum_slices i s (fun x => full f x * full u (g ∘ x)) (by
    intro x hx; rw [full,dif_neg hx,zero_mul])
  simp only [HarmonicFill.row,combined_move,full_inj] at h
  simp_rw [show ∀ x : Tuple V (i+s), full u (g ∘ x) = u (onTuple (i+s) g x)
    from fun x => full_inj u (onTuple (i+s) g x)] at h
  exact h

theorem harmonic_zero_sum {f : Vec V j} (hj : 1 ≤ j)
    (h : HarmonicFill.Harmonic (full f)) : ∑ x, f x = 0 := by
  classical
  let i : Fin j := ⟨0,hj⟩
  let e := Equiv.funSplitAt i V
  rw [← inj_sum (full f) _ (full_inj f) (fun _ hx => dif_neg hx),
    ← e.symm.sum_comp (full f), Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro y _
  cases isEmpty_or_nonempty V with
  | inl hm => exact sum_of_isEmpty _
  | inr hn =>
    obtain ⟨b⟩ := hn
    have aux (a : V) : Function.update (e.symm (b, y)) i a = e.symm (a, y) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [e, Equiv.funSplitAt]
      · simp [e, Equiv.funSplitAt, hl]
    simpa only [aux] using h i (e.symm (b, y))

lemma uniform_zero_dot {f u : Tuple V j → ℝ} (h : ∑ x, f x = 0) :
    (Prob.unif V).E (fun g => ∑ x, f x * u (onTuple j g x)) = 0 := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  have hh (x : Tuple V j) :
      ∑ g, (Prob.unif V).w g * (f x * u (onTuple j g x)) =
      f x * ∑ y, (Fintype.card (Tuple V j) : ℝ)⁻¹ * u y := by
    rw [← Prob.E_unif x u, Prob.E, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [hh]
  rw [← sum_mul,h,zero_mul]

theorem row_contract (hr : RowBound i s p δ) (hd : 0 ≤ δ) (hs : 1 ≤ s)
    {f : Vec V (i+s)} (hf : HarmonicFill.Harmonic (full f)) :
    ‖tr (i+s) p f‖ ≤ δ * ‖f‖ := by
  apply bound_scale
  intro c hc
  have hcf : HarmonicFill.Harmonic (full (c • f)) := by
    have eq : ∀ x, full (c • f) x = c * full f x := fun x => by
      unfold full; split <;> simp
    intro a z
    simp_rw [eq,← mul_sum,hf a z,mul_zero]
  apply dot_zero_bound _ hd
  intro u hu
  rw [tr_pair_eq,uniform_zero_dot (harmonic_zero_sum (by omega) hcf),sub_zero,← slice_form]
  exact hr _ _ (slice_harmonic hcf) ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hc))
    ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hu))

end
end PolyDiam.ManyStep


end

-- PolyLift
section

/-! # The lifting argument of page A2 -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

theorem extend_one (hd : 0 ≤ δ) (h : PrefixBound j p δ)
    (hr : ∃ i s, i+s = j+1 ∧ 1 ≤ s ∧ RowBound i s p δ) :
    PrefixBound (j+1) p δ := by
  have hs : ((tr (j+1) p).comp (op (j+1) p)).IsSymmetric := by
    intro x y
    change inner ℝ (tr (j+1) p (op (j+1) p x)) y =
      inner ℝ x (tr (j+1) p (op (j+1) p y))
    rw [tr_pair,real_inner_comm (tr (j+1) p (op (j+1) p y)),tr_pair,real_inner_comm]
  apply prefix_of_tr hd
  apply bound_of_eigen (sqSym (j+1) p) hs _ (fun _ => rfl) hd
  intro a x he
  rcases le_or_gt |a| (δ^2) with ha|ha
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq,tr_pair]
    change inner ℝ x (sqOp (j+1) p x) ≤ _
    rw [he,real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_abs_self a).trans ha) (sq_nonneg _)
  · have hh := high_harmonic h hd he ha
    obtain ⟨i,s,eq,hs',hr⟩ := hr
    have key : ∀ (l : ℕ), i+s = l → ∀ f : Vec V l, HarmonicFill.Harmonic (full f) →
        ‖tr l p f‖ ≤ δ * ‖f‖ := by
      rintro _ rfl f hf
      exact row_contract hr hd hs' hf
    exact key _ eq x hh

/-- At each degree one may choose the number of deferred coordinates separately. -/
theorem extend_general {m : ℕ} (hd : 0 ≤ δ) (h : PrefixBound k p δ)
    (hr : ∀ j, k < j → j ≤ m → ∃ i s, i+s = j ∧ 1 ≤ s ∧ RowBound i s p δ)
    (hkm : k ≤ m) : PrefixBound m p δ := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ l hkl ih =>
    exact extend_one hd (ih (fun j hj hjl => hr j hj (Nat.le_succ_of_le hjl)))
      (hr _ (Nat.lt_succ_of_le hkl) le_rfl)

theorem extend (hd : 0 ≤ δ) (h : PrefixBound i p δ)
    (hr : ∀ t, 1 ≤ t → t ≤ s → RowBound i t p δ) :
    PrefixBound (i+s) p δ := by
  apply extend_general hd h _ (by omega)
  intro l hl hl'
  exact ⟨i,l-i,by omega,by omega,hr _ (by omega) (by omega)⟩

end
end PolyDiam.ManyStep


end

-- PolyOperator
section

/-! # From relative errors to operator bounds and back -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

theorem op_value (x : Tuple V j) (y : Vec V j) :
    op j p y x = p.E (fun g => y (onTuple j g x)) -
    (Prob.unif V).E (fun g => y (onTuple j g x)) := by
  simp only [op, walk_apply, diff, Prob.E, sub_mul, sum_sub_distrib]

theorem dot_kernel (x y : Tuple V j → ℝ) :
    p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
    (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) =
    ∑ z, ∑ w, (p.imageMass z w - (Fintype.card (Tuple V j):ℝ)⁻¹) * (x z * y w) := by
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  rw [← tr_pair_eq a b,tr_pair,PiLp.inner_apply]
  apply sum_congr rfl
  intro z _
  rw [Real.inner_apply, op_value, Prob.E_diff, mul_sum]
  exact sum_congr rfl fun w _ => by change x z * (_ * y w) = _; ring

theorem prefix_of_close (hd : 0 ≤ δ) (hp : Five.Close p j δ) : PrefixBound j p δ := by
  intro x y hx hy
  rw [dot_kernel]
  let N := (Fintype.card (Tuple V j):ℝ)
  cases isEmpty_or_nonempty (Tuple V j) with
  | inl h => simpa only [sum_of_isEmpty,abs_zero] using hd
  | inr h =>
    have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hl (z w : Tuple V j) : |p.imageMass z w - N⁻¹| ≤ δ / N := by
      rw [le_div_iff₀ hn, mul_comm]
      have h' := hp z w
      have e : |N * (p.imageMass z w - N⁻¹)| ≤ δ := by
        rw [mul_sub,mul_inv_cancel₀ hn.ne']; exact h'
      rwa [abs_mul,abs_of_pos hn] at e
    calc
      _ ≤ ∑ z, ∑ w, δ / N * ((x z)^2 + (y w)^2) / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_))
        rw [abs_mul,mul_div_assoc]
        apply mul_le_mul (hl z w) _ (abs_nonneg _) (by positivity)
        rw [abs_mul]
        nlinarith [sq_nonneg (|x z| - |y w|), sq_abs (x z), sq_abs (y w)]
      _ = (δ / N * (N * (∑ z, x z ^ 2) + N * (∑ w, y w ^ 2))) / 2 := by
        simp only [← sum_div,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,N]
      _ ≤ (δ / N * (N * 1 + N * 1)) / 2 := by gcongr
      _ = δ := by field_simp; ring

theorem precise_prefix (h : Precise p j) :
    PrefixBound j p ((Fintype.card V:ℝ)^(-100*(j:ℝ))) :=
  prefix_of_close (by positivity) (h j le_rfl)

theorem PrefixBound.close (h : PrefixBound j p δ) :
    Five.Close p j (δ * (Fintype.card V:ℝ)^j) := by
  intro z w
  let a (x y : Tuple V j) : ℝ := if y = x then 1 else 0
  have ha (x : Tuple V j) : ∑ y, (a x y)^2 ≤ 1 := by
    simp [a,ite_pow]
  have hh := h _ _ (ha z) (ha w)
  rw [dot_kernel] at hh
  simp only [a,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte] at hh
  let N := (Fintype.card (Tuple V j):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he : N * p.imageMass z w - 1 = (p.imageMass z w - N⁻¹) * N := by
    rw [sub_mul,inv_mul_cancel₀ hn.ne',mul_comm]
  rw [he,abs_mul,abs_of_pos hn]
  exact mul_le_mul hh (by unfold N; exact_mod_cast Five.tuple_bound V j)
    hn.le ((abs_nonneg _).trans hh)

theorem PrefixBound.weaken {ε : ℝ} (h : PrefixBound j p δ) (he : δ ≤ ε) : PrefixBound j p ε :=
  fun x y hx hy => (h x y hx hy).trans he

end
end PolyDiam.ManyStep


end

-- PolyCopies
section

/-! # Taking independent copies in operator norm -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

variable {q : Prob V} {ε : ℝ} {W : ℕ} {S : Finset (Perm V)}

theorem op_product (p q : Prob V) (y : Vec V j) :
    op j (p.thenP q) y = op j p (op j q y) := by
  ext x
  rw [op_value, op_value]
  simp_rw [op_value, Prob.E_unif _ (fun t => y t)]
  rw [Prob.E_sub,Prob.E_sub,Prob.E_const,Prob.E_const,sub_sub_sub_cancel_right]
  rw [← Prob.E_unif x y.ofLp, ← Prob.unif_thenP q,Prob.E_thenP,Prob.E_thenP]
  simp only [onTuple_mul,Prob.unif_thenP]

theorem PrefixBound.product (h : PrefixBound j p δ) (hh : PrefixBound j q ε)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) : PrefixBound j (p.thenP q) (δ*ε) := by
  apply prefix_of_tr (mul_nonneg hd he)
  intro x
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [tr_pair,op_product]
  have hl : ‖op j q y‖ ≤ ε := (hh.op_contract he y).trans (mul_le_of_le_one_right he hy)
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [mul_comm (‖x‖)]
    exact mul_le_mul_of_nonneg_right ((h.op_contract hd _).trans
      (mul_le_mul_of_nonneg_left hl hd)) (norm_nonneg _))

theorem PrefixBound.copies (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Supported S (l*W) ∧ PrefixBound j q (δ^l) := by
  induction l, hl using Nat.le_induction with
  | base => rw [one_mul,pow_one]; exact ⟨p,hw,h⟩
  | succ l _ ih =>
    obtain ⟨q,hq,hq'⟩ := ih
    rw [pow_succ,Nat.succ_mul]
    exact ⟨_,hq.thenP hw,hq'.product h (by positivity) hd⟩

theorem PrefixBound.precise (h : PrefixBound j p δ) (hj : j ≤ Fintype.card V)
    (hc : δ * (Fintype.card V:ℝ)^j ≤ (Fintype.card V:ℝ)^(-100*(j:ℝ))) :
    Precise p j := fun _ hi => Eleven.relative_mono hi hj fun x y => (h.close x y).trans hc

theorem PrefixBound.power (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (hj : j ≤ Fintype.card V) (l : ℕ) (hl : 1 ≤ l)
    (hc : δ^l * (Fintype.card V:ℝ)^j ≤ (Fintype.card V:ℝ)^(-100*(j:ℝ))) :
    ExactAt S (l*W) j := by
  obtain ⟨q,hq,hq'⟩ := h.copies hd hw l hl
  exact ⟨q,hq,hq'.precise hj hc⟩

end
end PolyDiam.ManyStep


end

end
