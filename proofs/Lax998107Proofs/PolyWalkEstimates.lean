import Lax998107Proofs.DiameterBatch063

namespace Lax998107Proofs

-- PolyWalkStage
section

/-! # Rotation removal with only a total variance lower bound

We retain the estimates of the earlier rotation descent, tracking
the jump bound on the entire alphabet separately. No directional
bound is needed in this part of the argument.
-/
namespace PolyWalk
open RotationWord Hexagon Module Real Finset HexRotation
noncomputable section

structure Phase {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Action J E) (w : J → ℝ) (n P d : ℕ) (u h : ℝ) : Prop where
  rank : finrank ℝ E ≤ d
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ room P 20 (finrank ℝ E)
  variance : 2/5*((d:ℝ)*(h/2)) + (finrank ℝ E:ℝ)*h/10 ≤ ∑ a, w a * ‖A.step a‖^2
  bounded : ∀ a, ‖A.step a‖ ≤ 5
  powers : ∀ v : List J, v.length ≤ (P^10)^10 →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
      gap (A.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ E) ∧
      ‖A.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ E)


variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ}
    {U : Submodule ℝ E} {B : Action J U} {n P d : ℕ} {u h : ℝ}

theorem Phase.affine_periods (s : Phase A w n P d u h) (hp : 100 ≤ P) :
    A.PowerBound ((P^4)^10) n (error (P^4)) := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P^4)^10 ≤ (P^10)^10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  have he : error (P^4) = 1/(P:ℝ)^800 := by rw [error,Nat.cast_pow,← pow_mul]
  intro v hv
  obtain ⟨m,hm,hm',hg,ht⟩ := s.powers v (hv.trans hlen)
  rw [he]
  exact ⟨m,hm,hm',hg.trans (room_le hp' (by decide)),ht.trans (room_le hp' (by decide))⟩

theorem Phase.linear_periods (s : Phase A w n P d u h) (hp : 100 ≤ P) :
    (rotations A).PowerBound ((P^9)^10) n (error (P^9)) := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P^9)^10 ≤ (P^10)^10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  intro v hv
  obtain ⟨m,hm,hm',hg,_⟩ := s.powers v (hv.trans hlen)
  refine ⟨m,hm,hm',?_,by rw [rotations_zero,norm_zero]; exact error_nonneg _⟩
  rw [error,Nat.cast_pow,← pow_mul]
  exact hg.trans (room_le hp' (by decide))

theorem Phase.commuting (s : Phase A w n P d u h) (hp : 100 ≤ P)
    (hn : 2 ≤ n) (hnp : n ≤ P) (v z : List J) (hv : v.length ≤ 4*P) (hz : z.length ≤ 4*P)
    (hx : gap (A.rot v) 1 ≤ 1/10) (hy : gap (A.rot z) 1 ≤ 1/10) :
    gap (A.rot v*A.rot z) (A.rot z*A.rot v) ≤ 1/(P:ℝ)^1700 := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have h₁ : (1:ℝ) ≤ P := by linarith only [hp']
  have hp₁ : 1 ≤ P := by omega
  have hb : n ≤ P^9 := hnp.trans (le_self_pow₀ hp₁ (by decide))
  have hlen : 4*P ≤ 2*(P^9)^3 := by
    have h₂ := Nat.mul_le_mul_right P (show 4 ≤ P by omega)
    rw [← pow_mul]
    exact h₂.trans ((sq P).symm.le.trans ((Nat.pow_le_pow_right hp₁ (by decide)).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hc := (rotations A).approximate_commute hn hb (s.linear_periods hp) v z
    (hv.trans hlen) (hz.trans hlen) hx hy
  rw [comm_gap,Nat.cast_pow,← pow_mul] at hc
  refine hc.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (P:ℝ)^1700)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h₁ (by decide)

theorem Phase.space (s : Phase A w n P d u h) (geo : Geometry) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h) (hm : Middle A n P) :
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
        1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16 := by
  have hp := b.degree.trans b.hD
  have hn := (by decide : 2 ≤ 100).trans b.degree
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast hn.trans b.hD
  have hd' : d ≤ P := by
    have hh' := (one_div_pos.mpr hl).trans_le hh
    apply Nat.cast_le (α:=ℝ) |>.mp
    have ht : 2 ≤ h*u := by
      have hf := trace_floor (d:=1) b hl hh le_rfl
      rw [Nat.cast_one,one_mul] at hf
      linarith only [hf]
    exact hd.trans ((div_le_iff₀ hh').mpr (by
      linarith only [ht,mul_le_mul_of_nonneg_left b.to_time hh'.le]))
  obtain ⟨v,hv,hlo,hhi⟩ := hm
  have hl' : 2*P ≤ (P^10)^10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (hn.trans b.hD)).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨m,hm,hm',hg,_⟩ := s.powers v (hv.trans hl')
  exact geo A hp hn b.hD (s.rank.trans hd') (fun a => (s.jump a).trans b.to_time)
    (s.affine_periods hp) (s.commuting hp hn b.hD) v hv hlo hhi hm hm'
    (hg.trans (room_le hp' (by decide)))


theorem Phase.reduce (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h)
    (ht : finrank ℝ U < finrank ℝ E) (c : Cut A U B (1/(P:ℝ)^1200))
    (hv : (∑ a, w a * ‖A.step a‖^2) ≤ (∑ a, w a * ‖B.step a‖^2) + h/10) :
    Phase B w n P d u h := by
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  have h₀ := (one_div_pos.mpr hl).trans_le hh
  have hr : (2:ℝ)^(finrank ℝ E) ≤ (P:ℝ)^2 := by
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 100).trans_le b.degree)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) s.rank).trans
      ((rank_factor hn hh hl hd).trans (pow_le_pow_left₀ hn.le (Nat.cast_le.mpr b.hD) _))
  refine ⟨ht.le.trans s.rank,s.nn,s.total,?_,?_,?_,?_,?_⟩
  · intro a
    rw [c.step]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans (s.jump _)
  · have hm := (U.norm_orthogonalProjectionOnto_apply_le
        (∑ a, w a • A.step a)).trans s.mean
    simp only [c.step,← map_smul,← map_sum]
    exact hm.trans ((le_add_of_nonneg_right (by unfold room; positivity)).trans
      (double_room hp ht))
  · have ha : (finrank ℝ U:ℝ)+1 ≤ (finrank ℝ E:ℝ) := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right ha h₀.le,s.variance,hv]
  · intro a
    rw [c.step]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans (s.bounded _)
  · intro v hlen
    obtain ⟨m,hm,hm',hg,hy⟩ := s.powers v hlen
    have hlen' : (repeatWord v m).length ≤ P^102 := by
      rw [repeat_length]
      exact repeat_cost b.hD hm' hlen
    obtain ⟨hg',hy'⟩ := word_errors hp hr b.to_time hlen'
    have he (C : Action J E) : C.rot (repeatWord v m) = C.rot v ^ m := repeat_eval C.letter v m
    rw [← he] at hg
    refine ⟨m,hm,hm',?_,?_⟩
    · rw [show B.rot v ^ m = B.rot (repeatWord v m) from (repeat_eval B.letter v m).symm]
      exact (c.rotation_bound _ hg).trans
        ((add_le_add hg' le_rfl).trans (double_room hp ht))
    · have hh' := (c.shifted_word b.pos.le s.jump (repeatWord v m)).trans hy'
      have hh'' := (U.norm_orthogonalProjectionOnto_apply_le _).trans hy
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh' hh'').trans (double_room hp ht))


theorem Phase.relations (s : Phase A w n P d u h)
    (hp : (2:ℝ) ≤ P) (hno : ¬ Middle A n P) : Relations A P (error P) := by
  have h₁ : 1 ≤ P := by exact_mod_cast (le_trans (by norm_num : (1:ℝ) ≤ 2) hp)
  have h₂ : 2 ≤ P := by exact_mod_cast hp
  have hlen : 2*P ≤ (P^10)^10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ h₂).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right h₁ (by decide)))
  have hb : A.PowerBound ((P^10)^10) n (1/(P:ℝ)^800) := by
    intro v hv
    obtain ⟨m,hm,hm',hg,ht⟩ := s.powers v hv
    exact ⟨m,hm,hm',hg.trans (room_le hp (by decide)),ht.trans (room_le hp (by decide))⟩
  intro v hv hg
  have hc : gap (A.rot v) 1 < cutoff n := lt_of_not_ge fun hx => hno ⟨v,hv,hx,hg⟩
  obtain ⟨ha,ht⟩ := A.equation_twenty_eight hb (hv.trans hlen) hc
  refine (add_le_add ha ht).trans ?_
  rw [← add_mul,error,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h4 : 2+2 ≤ (P:ℝ)^2 := (by norm_num : (2:ℝ)+2 ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) hp _)
  refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (P:ℝ)^200)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hp]) (by decide)


theorem Phase.lower (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h) (hm : Middle A n P) :
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Phase B w n P d u h := by
  have geo : Geometry := HexRotation.verified_geometry
  obtain ⟨Q,c,hr,hc,hp,hc'⟩ := s.space geo b hl hh hd hm
  have hp' := b.time_large
  have hP := b.time_pos
  obtain ⟨hε,hδ,hγ⟩ := polar_prices hp'
  obtain ⟨B,C⟩ := Polar.make_cut A Q (by positivity) hε hδ hp
  refine ⟨Q,hr,B,s.reduce b hl hh hd hr C ?_⟩
  have h₀ : 1/(P:ℝ) ≤ h := by
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.degree)
    refine (one_div_le_one_div_of_le hl ?_).trans hh
    exact (log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr b.hD))
  have hβ := s.mean.trans (room_le (by linarith only [hp']) (by decide : 16 ≤ 20))
  have ha (a : J) : ‖remainder Q (A.step a) - remainder Q c‖ ≤
      ‖remainder Q c‖ + (1/(P:ℝ)^16+1/(P:ℝ)^16) := by
    have hv := (hp a c).trans ((mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ 1/(P:ℝ)^1202)).trans hγ)
    exact affine_remainder Q c (A.step a) (A.letter a) hv (hc' a)
  have hvar := mean_energy Q c A.step w (by positivity) hc s.nn s.total hβ ha
  simp only [C.step]
  exact hvar.trans (add_le_add le_rfl (energy_price hp' h₀))


theorem Phase.terminal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h)
    (Z : Prop)
    (finish : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (B : Action J F), Phase B w n P d u h →
      Relations B P (error P) → Z) : Z := by
  by_cases hm : Middle A n P
  · obtain ⟨U,hr,B,s'⟩ := s.lower b hl hh hd hm
    exact Phase.terminal s' b hl hh hd Z finish
  exact finish A s (s.relations (by linarith only [b.time_large]) hm)
termination_by finrank ℝ E
decreasing_by exact hr

end
end PolyWalk

end

-- PolyWalkStop
section

/-! # Stopping on first exit

An increment law may have a few very large jumps. Stopping at distance N
or after N² letters gives a displacement bounded by 2N with mean square
at least N²/2. This only uses a finite averaging recursion.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) (N : ℕ)

def advance (u : List J) (a : J) : List J :=
  if ‖A.shift u‖ < N then u ++ [a] else u

def stop : ∀ j : ℕ, (Fin j → J) → List J
  | 0, _ => []
  | j+1, q => advance A N (stop j (fun i => q i.castSucc)) (q (Fin.last j))

lemma stop_extend {j : ℕ} (q : Fin j → J) (a : J) :
    stop A N (j+1) (extend q a) = advance A N (stop A N j q) a := by
  rw [stop]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last]

lemma advance_shift (u : List J) (a : J) :
    A.shift (advance A N u a) =
      A.shift u + if ‖A.shift u‖ < N then A.rot u (A.step a) else 0 := by
  unfold advance
  split
  · rw [Action.shift_append,Action.shift,Action.shift,map_zero,add_zero]
  · rw [add_zero]

lemma stop_size (hb : ∀ a, ‖A.step a‖ ≤ N) (j : ℕ) (q : Fin j → J) :
    (stop A N j q).length ≤ j ∧ ‖A.shift (stop A N j q)‖ ≤ 2*N := by
  induction j with
  | zero => simp [stop,Action.shift]
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => J)).surjective q
    change (stop A N (j+1) (extend q a)).length ≤ _ ∧
      ‖A.shift (stop A N (j+1) (extend q a))‖ ≤ _
    rw [stop_extend,advance_shift]
    obtain ⟨hl,hu⟩ := ih q
    unfold advance
    split
    · rename_i h
      refine ⟨by simp [hl],(norm_add_le _ _).trans ?_⟩
      rw [LinearIsometryEquiv.norm_map]
      linarith only [hb a,h]
    · exact ⟨by omega,by rwa [add_zero]⟩

variable [Fintype J] (w : J → ℝ) {ε : ℝ}

theorem average_extend {j : ℕ} (f : (Fin (j+1) → J) → E) :
    (∑ q, trials w q • f q) =
      ∑ q : Fin j → J, trials w q • ∑ a, w a • f (extend q a) := by
  let e := Fin.snocEquiv (fun _ : Fin (j+1) => J)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun a _ => ?_
  change trials w (extend q a) • f (extend q a) = _
  rw [weight_extend,smul_smul]

theorem stop_mean (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (j : ℕ) :
    ‖∑ q, trials w q • A.shift (stop A N j q)‖ ≤ j*ε := by
  induction j with
  | zero => simp [stop,Action.shift]
  | succ j ih =>
    rw [average_extend w (fun q => A.shift (stop A N (j+1) q)),Nat.cast_succ,add_mul,one_mul]
    simp_rw [stop_extend,advance_shift,smul_add,sum_add_distrib]
    simp only [← sum_smul,ht,one_smul,smul_add,sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    refine Walk.Model.mean_bound_aux _ _ (trials_nn w hw) (trials_total w ht) ?_
    intro q
    by_cases h : ‖A.shift (stop A N j q)‖ < N
    · simp only [h,↓reduceIte,← map_smul,← map_sum,LinearIsometryEquiv.norm_map]
      exact hm
    · simp only [h,↓reduceIte,smul_zero,sum_const_zero,norm_zero]
      exact (norm_nonneg _).trans hm

theorem advance_second (hn : 1 ≤ N) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (he : 2*(N:ℝ)*ε ≤ 1)
    (hv : (∑ a, w a * ‖A.step a‖^2) = 2) (u : List J) :
    ‖A.shift u‖^2 + 1 - ‖A.shift u‖^2 / (N:ℝ)^2 ≤
      ∑ a, w a * ‖A.shift (advance A N u a)‖^2 := by
  by_cases h : ‖A.shift u‖ < N
  · let x := (A.rot u).symm (A.shift u)
    have hx : ‖x‖ ≤ N := (LinearIsometryEquiv.norm_map _ _).le.trans h.le
    have hi : -((N:ℝ)*ε) ≤ ⟪x,∑ a, w a • A.step a⟫ :=
      (neg_le_neg (mul_le_mul hx hm (norm_nonneg _) (Nat.cast_nonneg _))).trans
        (abs_le.mp (abs_real_inner_le_norm _ _)).1
    have ha (a : J) : w a * ‖A.shift (advance A N u a)‖^2 =
        w a * ‖A.shift u‖^2 + 2*⟪x,w a • A.step a⟫ + w a * ‖A.step a‖^2 := by
      have hj : ⟪x,A.step a⟫ = ⟪A.shift u,A.rot u (A.step a)⟫ := by
        rw [← (A.rot u).inner_map_map]
        simp only [x,LinearIsometryEquiv.apply_symm_apply]
      rw [advance_shift,if_pos h,norm_add_sq_real,LinearIsometryEquiv.norm_map,
        real_inner_smul_right,hj]
      ring
    simp only [ha,sum_add_distrib,← sum_mul,← mul_sum,← inner_sum,ht,hv]
    linarith only [he,hi,show 0 ≤ ‖A.shift u‖^2 / (N:ℝ)^2 by positivity]
  · simp only [advance,h,↓reduceIte,← sum_mul,ht,one_mul]
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) (le_of_not_gt h) 2
    have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hn)
    have hd := (one_le_div (by positivity : 0 < (N:ℝ)^2)).mpr hl
    linarith only [hd]

theorem stop_second (hn : 1 ≤ N) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (he : 2*(N:ℝ)*ε ≤ 1)
    (hv : (∑ a, w a * ‖A.step a‖^2) = 2) (j : ℕ) (hj : j ≤ N^2) :
    (j:ℝ)/2 ≤ ∑ q, trials w q * ‖A.shift (stop A N j q)‖^2 := by
  induction j with
  | zero => simp [stop,Action.shift]
  | succ j ih =>
    let f := fun q => ‖A.shift (stop A N j q)‖^2
    rw [condition_last w (fun q => ‖A.shift (stop A N (j+1) q)‖^2)]
    simp only [stop_extend]
    refine le_trans ?_ (sum_le_sum (s:=univ) fun q _ =>
      mul_le_mul_of_nonneg_left (advance_second A N w hn ht hm he hv (stop A N j q))
        (trials_nn w hw q))
    let e := ∑ q, trials w q * f q
    simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,← mul_div_assoc,
      ← sum_div,trials_total w ht,Nat.cast_succ]
    change ((j:ℝ)+1)/2 ≤ e+1-e/(N:ℝ)^2
    have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
    have h₂ : (j:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (show j ≤ N^2 by omega)
    have hi : (j:ℝ)/2 ≤ e := ih (by omega)
    apply le_sub_iff_add_le.mpr
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)]
    linarith only [mul_nonneg (sub_nonneg.mpr hi)
      (sub_nonneg.mpr (one_le_pow₀ h₁ (n:=2))),h₂]

end
end PolyWalk

end

-- PolyWalkLaw
section

/-! # The finite affine laws used in the induction

The parameter r controls the number of labels, not necessarily the
dimension. The scale n may change after the induction step.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

def size (r : ℕ) : ℕ := 2^(100*r)
def child (r : ℕ) := 2*r/1000000000000
def power (r : ℕ) := r/1000000000000000
def horizon (n : ℕ) := n^1000000000000000000
def spanTime (n : ℕ) := n^10000000000000000
def observation (n : ℕ) := n^100000000000
def defectScale (n : ℕ) := n^1000000000000

structure Scale (r n : ℕ) : Prop where
  high : 2000000000000000 ≤ r
  eq : n = size r

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r n : ℕ}

def Labelled (A : Action J E) (r n : ℕ) : Prop :=
  ∃ c : {v : List J // v.length ≤ horizon n} → Fin (128^(r^2)), ∀ u v,
    c u = c v → ‖A.shift u.val - A.shift v.val‖ ≤ 1

structure Packet [Fintype J] (A : Action J E) (w : J → ℝ) (r n : ℕ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jumps : ∀ a, ‖A.step a‖ ≤ n
  drift : ‖∑ a, w a • A.step a‖ ≤ 1/(horizon n:ℝ)
  second : (∑ a, w a * ‖A.step a‖^2) = 2
  periods : A.PowerBound (horizon n) n (1/(horizon n:ℝ))
  labels : Labelled A r n

def blockStep (A : Action J E) (f : I → List J) (c : ℝ) (a : I) := c • A.shift (f a)
def blockRot (A : Action J E) (f : I → List J) (a : I) := A.rot (f a)

structure Brief [Fintype I] (A : Action J E) (n : ℕ) (w : I → ℝ) (f : I → List J)
    (c : ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  pos : 0 ≤ c
  unit : c ≤ 1
  short : ∀ i, (f i).length ≤ n^2
  jumps : ∀ i, ‖blockStep A f c i‖ ≤ 4
  drift : ‖∑ i, w i • blockStep A f c i‖ ≤ 1/(spanTime n:ℝ)^30
  second : (∑ i, w i * ‖blockStep A f c i‖^2) = 2

lemma renormalize {b z : ℝ} (hb : 0 ≤ b) (hz : 0 < z) (h : 2 ≤ b^2*z) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ b ∧ c^2*z = 2 := by
  refine ⟨√(2/z),by positivity,?_,?_⟩
  · exact (sqrt_le_iff.mpr ⟨hb,(div_le_iff₀ hz).mpr h⟩)
  · rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hz.ne']

lemma scaled_second [Fintype I] (w : I → ℝ) (b : I → E) (c : ℝ) :
    (∑ i, w i * ‖c • b i‖^2) = c^2*(∑ i, w i * ‖b i‖^2) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma scaled_mean [Fintype I] (w : I → ℝ) (b : I → E) {c : ℝ} (hc : 0 ≤ c) :
    ‖∑ i, w i • c • b i‖ = c*‖∑ i, w i • b i‖ := by
  rw [show (∑ i, w i • c • b i) = c • (∑ i, w i • b i) from by
    rw [smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]

lemma span_pos (hn : 1 ≤ n) : 0 < (spanTime n:ℝ) := by
  unfold spanTime
  positivity

lemma horizon_pos (hn : 1 ≤ n) : 0 < (horizon n:ℝ) := by
  unfold horizon
  positivity

lemma stop_prices (hn : 2 ≤ n) :
    2*(n:ℝ)*(1/(horizon n:ℝ)) ≤ 1 ∧
    ((n:ℝ)^2)*(1/(horizon n:ℝ)) ≤ 1/(spanTime n:ℝ)^30 := by
  have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have hh := horizon_pos (by omega : 1 ≤ n)
  have ht := span_pos (by omega : 1 ≤ n)
  constructor
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ hh,one_mul,horizon,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hn₀ (Nat.cast_nonneg _)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ hn₁ (by decide)))
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hh (pow_pos ht 30),one_mul]
    rw [horizon,spanTime,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hn₁ (by decide)

variable [Fintype J] {A : Action J E} {w : J → ℝ}

theorem Packet.brief (l : Packet A w r n) (hn : 2 ≤ n) :
    ∃ c, Brief A n (trials w) (stop A n (n^2)) c := by
  have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 ≤ n := by omega
  let z := ∑ q, trials w q * ‖A.shift (stop A n (n^2) q)‖^2
  obtain ⟨h₁,h₂⟩ := stop_prices hn
  have hl : (n:ℝ)^2/2 ≤ z := by
    simpa only [Nat.cast_pow] using
      (stop_second A n w hn' l.nn l.total l.drift h₁ l.second (n^2) le_rfl)
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  have hm : 2 ≤ (2/(n:ℝ))^2*z := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hl]
  obtain ⟨c,hc,hc',he⟩ := renormalize (by positivity) hz hm
  have hu := hc'.trans ((div_le_one (by positivity : 0 < (n:ℝ))).mpr hn₀)
  have hb := stop_size A n l.jumps (n^2)
  refine ⟨c,trials_nn _ l.nn,trials_total _ l.total,hc,hu,fun i => (hb i).1,?_,?_,?_⟩
  · intro i
    rw [blockStep,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    refine (mul_le_mul hc' (hb i).2 (norm_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith
  · unfold blockStep
    rw [scaled_mean _ _ hc]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      ((stop_mean A n w l.nn l.total l.drift (n^2)).trans ?_)
    rw [Nat.cast_pow]
    exact h₂
  · unfold blockStep
    rw [scaled_second]
    exact he

end
end PolyWalk

end

-- PolyWalkSamples
section

/-! # Moments of a centred walk

Prepend each fresh letter. In this order the covariance recursion is
an exact sum of positive terms and no auxiliary operator on matrices
is needed.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def draw (U : I → Rot E) (Y : I → E) : ∀ j : ℕ, (Fin j → I) → E
  := Nat.rec (motive := fun j => (Fin j → I) → E) (fun _ => 0) fun j prev q =>
    Y (q (Fin.last j)) + U (q (Fin.last j)) (prev (fun i => q i.castSucc))

variable (U : I → Rot E) (Y : I → E)

lemma draw_extend {j : ℕ} (q : Fin j → I) (a : I) :
    draw U Y (j+1) (extend q a) = Y a + U a (draw U Y j q) := by
  change Y ((extend q a) (Fin.last j)) + U ((extend q a) (Fin.last j))
    (draw U Y j (fun i => extend q a i.castSucc)) = _
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last]

lemma draw_bound {B : ℝ} (hb : ∀ i, ‖Y i‖ ≤ B) (j : ℕ) (q : Fin j → I) :
    ‖draw U Y j q‖ ≤ j*B := by
  induction j with
  | zero => simp [draw]
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => I)).surjective q
    change ‖draw U Y (j+1) (extend q a)‖ ≤ _
    rw [draw_extend,Nat.cast_succ,add_mul,one_mul,add_comm ((j:ℝ)*B)]
    refine (norm_add_le _ _).trans (add_le_add (hb _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact ih _

variable [Fintype I] (w : I → ℝ)

def centered (w : I → ℝ) (f : I → E) (a : I) := f a - ∑ b, w b • f b

lemma centered_zero (ht : ∑ i, w i = 1) (f : I → E) :
    ∑ i, w i • centered w f i = 0 := by
  simp only [centered,smul_sub,sum_sub_distrib,← sum_smul,ht,one_smul,sub_self]

lemma centered_energy (ht : ∑ i, w i = 1) (f : I → E) (Q : E →ₗ[ℝ] E) :
    (∑ i, w i * ‖Q (centered w f i)‖^2) =
      (∑ i, w i * ‖Q (f i)‖^2) - ‖Q (∑ i, w i • f i)‖^2 := by
  let b := ∑ i, w i • f i
  have he (i : I) : w i * ‖Q (centered w f i)‖^2 =
      w i * ‖Q (f i)‖^2 + w i * ‖Q b‖^2 - 2*⟪Q (w i • f i),Q b⟫ := by
    unfold centered
    rw [map_sub,norm_sub_sq_real,map_smul,real_inner_smul_left]
    unfold b
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← sum_mul,ht,one_mul,
    ← mul_sum,← sum_inner,← map_sum]
  unfold b
  rw [real_inner_self_eq_norm_sq]
  ring

lemma draw_mean (_ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (j : ℕ) :
    (∑ q, trials w q • draw U Y j q) = 0 := by
  induction j with
  | zero => simp [draw]
  | succ j ih =>
    rw [average_extend w (draw U Y (j+1))]
    simp only [draw_extend,smul_add,sum_add_distrib,hm,
      zero_add,smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    simp_rw [smul_comm _ (w a),← map_smul]
    rw [← map_sum,← smul_sum,ih,smul_zero,map_zero]

def V (j : ℕ) (Q : E →ₗ[ℝ] E) := ∑ q, trials w q * ‖Q (draw U Y j q)‖^2

def K (Q : E →ₗ[ℝ] E) := ∑ a, w a * ‖Q (Y a)‖^2
def after (Q : E →ₗ[ℝ] E) (a : I) := Q.comp (U a).toLinearEquiv.toLinearMap

lemma V_zero (Q : E →ₗ[ℝ] E) : V U Y w 0 Q = 0 := by simp [V,draw]

lemma V_succ (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0)
    (j : ℕ) (Q : E →ₗ[ℝ] E) :
    V U Y w (j+1) Q = K Y w Q + ∑ a, w a * V U Y w j (after U Q a) := by
  have he (q : Fin j → I) (a : I) :
      trials w q * ‖Q (draw U Y (j+1) (extend q a))‖^2 =
        trials w q * ‖Q (Y a)‖^2 + trials w q * ‖after U Q a (draw U Y j q)‖^2 +
        2*⟪Q (Y a),after U Q a (trials w q • draw U Y j q)⟫ := by
    rw [draw_extend,map_add,norm_add_sq_real,map_smul,real_inner_smul_right]
    change _ = trials w q * ‖Q (Y a)‖^2 + trials w q * ‖Q (U a (draw U Y j q))‖^2 +
        2*(trials w q * ⟪Q (Y a),Q (U a (draw U Y j q))⟫)
    ring
  rw [V,condition_last w (fun q => ‖Q (draw U Y (j+1) q)‖^2)]
  simp_rw [mul_sum]
  rw [sum_comm,K,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_left_comm _ (w a),he]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← inner_sum,← map_sum,
    draw_mean U Y w ht hm,map_zero,inner_zero_right,mul_zero,add_zero,← sum_mul,
    trials_total _ ht,one_mul,mul_add]
  rfl

lemma V_mono (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (Q : E →ₗ[ℝ] E) : Monotone (fun j => V U Y w j Q) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j generalizing Q with
  | zero =>
    rw [V_zero]
    exact sum_nonneg fun q _ => mul_nonneg (trials_nn w hw q) (sq_nonneg _)
  | succ j ih =>
    rw [V_succ U Y w ht hm (j+1),V_succ U Y w ht hm j Q]
    exact add_le_add le_rfl (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ih _) (hw a))

lemma V_norm (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (j : ℕ) :
    V U Y w j LinearMap.id = j * ∑ i, w i * ‖Y i‖^2 := by
  induction j with
  | zero => simp [V_zero]
  | succ j ih =>
    have he (a : I) : V U Y w j (after U LinearMap.id a) =
        V U Y w j LinearMap.id := by
      simp [V,after]
    rw [V_succ U Y w ht hm]
    simp only [he,← sum_mul,ht,one_mul,ih,K,LinearMap.id_apply,Nat.cast_succ]
    ring

end
end PolyWalk

end

-- PolyWalkMoment
section

/-! # Uniformly mixing positive block lengths

For S the sum of the covariance tests at lengths 1 through t, the
identity S = tK + TS − TV_t gives both the retained energy and a
bound for the defect. Only monotonicity of the individual tests is
used to compare TV_t with TS/t.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : I → Rot E) (Y : I → E) (w : I → ℝ)
  {t : ℕ} {h : ℝ}

def momentSum (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  ∑ i ∈ range t, V U Y w (i+1) Q

def moment (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  momentSum U Y w t Q / (2*(t:ℝ)^2)

lemma momentSum_trace (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (t : ℕ) :
    momentSum U Y w t LinearMap.id = (t:ℝ)*(t+1)/2 * ∑ i, w i * ‖Y i‖^2 := by
  unfold momentSum
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,V_norm U Y w ht hm,Nat.cast_succ]
    ring

lemma momentSum_shift (Q : E →ₗ[ℝ] E) (t : ℕ) :
    ∑ j ∈ range t, V U Y w j Q = momentSum U Y w t Q - V U Y w t Q := by
  apply eq_sub_iff_add_eq.mpr
  rw [← sum_range_succ,sum_range_succ',V_zero,add_zero]
  rfl

lemma momentSum_eq (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0)
    (Q : E →ₗ[ℝ] E) (t : ℕ) :
    momentSum U Y w t Q = (t:ℝ) * K Y w Q +
      (∑ a, w a * momentSum U Y w t (after U Q a)) -
      ∑ a, w a * V U Y w t (after U Q a) := by
  unfold momentSum
  simp_rw [V_succ U Y w ht hm]
  conv_lhs =>
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    arg 2
    rw [sum_comm]
  rw [add_sub_assoc]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,momentSum_shift,mul_sub]
  simp only [momentSum,V_succ U Y w ht hm]

lemma momentSum_end (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (Q : E →ₗ[ℝ] E) (t : ℕ) :
    momentSum U Y w t Q ≤ (t:ℝ) * V U Y w t Q := by
  refine (sum_le_sum (s:=range t) (fun i hi =>
    V_mono U Y w hw ht hm Q (show i+1 ≤ t from mem_range.mp hi))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

lemma weighted_after (t : ℕ) (Q : E →ₗ[ℝ] E) :
    (∑ a, w a * moment U Y w t (after U Q a)) =
    (∑ a, w a * momentSum U Y w t (after U Q a)) / (2*(t:ℝ)^2) := by
  simp only [moment,← mul_div_assoc,← sum_div]

lemma moment_test (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t)
    (Q : E →ₗ[ℝ] E)
    (hx : (∑ a, w a * moment U Y w t (after U Q a)) ≤ moment U Y w t Q) :
    2*moment U Y w t Q ≤ K Y w Q ∧
    2*t*(moment U Y w t Q - ∑ a, w a * moment U Y w t (after U Q a)) ≤ K Y w Q := by
  have hp₀ : (1:ℝ) ≤ t := by exact_mod_cast hp
  have hp' := zero_lt_one.trans_le hp₀
  let s := momentSum U Y w t Q
  let a := ∑ i, w i * momentSum U Y w t (after U Q i)
  let b := ∑ i, w i * V U Y w t (after U Q i)
  have h₁ : a ≤ s := by
    rw [weighted_after,moment,div_le_div_iff_of_pos_right (by positivity)] at hx
    exact hx
  have h₂ : s = t*K Y w Q + a - b := momentSum_eq U Y w ht hm Q t
  have h₃ : a ≤ t*b := by
    unfold b
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (momentSum_end U Y w hw ht hm _ t) (hw i)
  have hb : 0 ≤ b := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sum_nonneg fun q _ => mul_nonneg (trials_nn w hw q) (sq_nonneg _))
  rw [weighted_after,moment]
  change 2*(s/(2*(t:ℝ)^2)) ≤ _ ∧
    2*t*(s/(2*(t:ℝ)^2)-a/(2*(t:ℝ)^2)) ≤ _
  constructor
  · field_simp
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr hp₀) (sub_nonneg.mpr h₁),
      congrArg (fun z => (t:ℝ)*z) h₂]
  · field_simp
    linarith only [h₂,hb]

end
end PolyWalk

end

-- PolyWalkMix
section

/-! # The probability law used in both alternatives -/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

abbrev Mixed (I : Type) (t : ℕ) := Σ j : Fin t, Fin (j.val+1) → I

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : I → Rot E) (Y : I → E) (w : I → ℝ) {t : ℕ}

def law (w : I → ℝ) (t : ℕ) (i : Mixed I t) := trials w i.2 / t
def sample (t : ℕ) (i : Mixed I t) := ((2:ℝ)/√t) • draw U Y (i.1.val+1) i.2

omit [Fintype I] in
lemma law_nn (hw : ∀ a, 0 ≤ w a) (t : ℕ) (i : Mixed I t) :
    0 ≤ law w t i := div_nonneg (trials_nn _ hw _) (Nat.cast_nonneg _)

lemma law_total (ht : ∑ i, w i = 1) (hp : 1 ≤ t) :
    ∑ i, law w t i = 1 := by
  simp only [law,Fintype.sum_sigma,← sum_div,trials_total w ht,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

omit [Fintype I] in
lemma sample_bound (hy : ∀ i, ‖Y i‖ ≤ 5) (hp : 1 ≤ t) (i : Mixed I t) :
    ‖sample U Y t i‖ ≤ 10*√t := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
  rw [sample,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := (draw_bound U Y hy (i.1.val+1) i.2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show i.1.val+1 ≤ t from i.1.isLt))
      (by norm_num))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)/√t)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← sq,sq_sqrt ht.le]
  linarith

lemma sample_mean (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (t : ℕ) :
    (∑ i, law w t i • sample U Y t i) = 0 := by
  rw [Fintype.sum_sigma]
  refine sum_eq_zero fun j _ => ?_
  have h (q : Fin (j.val+1) → I) :
      law w t ⟨j,q⟩ • sample U Y t ⟨j,q⟩ =
      ((2:ℝ)/√t/t) • (trials w q • draw U Y (j.val+1) q) := by
    rw [sample,law,smul_smul,smul_smul]
    congr 1
    ring
  simp only [h,← smul_sum,draw_mean U Y w ht hm,smul_zero]

lemma sample_test (hp : 1 ≤ t) (Q : E →ₗ[ℝ] E) :
    (∑ i, (law w t i / 8) * ‖Q (sample U Y t i)‖^2) = moment U Y w t Q := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
  have he (j : Fin t) (q : Fin (j.val+1) → I) :
      (law w t ⟨j,q⟩ / 8) * ‖Q (sample U Y t ⟨j,q⟩)‖^2 =
      trials w q * ‖Q (draw U Y (j.val+1) q)‖^2 / (2*(t:ℝ)^2) := by
    rw [sample,law,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt ht.le]
    ring
  rw [Fintype.sum_sigma,moment,momentSum,← Fin.sum_univ_eq_sum_range]
  simp only [he,V,← sum_div]

lemma sample_energy (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t)
    (he : 3/2 ≤ ∑ i, w i * ‖Y i‖^2) (hu : (∑ i, w i * ‖Y i‖^2) ≤ 2) :
    3 ≤ (∑ i, law w t i * ‖sample U Y t i‖^2) ∧
    (∑ i, law w t i * ‖sample U Y t i‖^2) ≤ 8 := by
  have hx := sample_test U Y w hp LinearMap.id
  simp only [LinearMap.id_apply,div_mul_eq_mul_div,← sum_div,moment,
    momentSum_trace U Y w ht hm] at hx
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast hp
  have h₀ := zero_lt_one.trans_le h₁
  field_simp at hx
  constructor
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hx,he,mul_le_mul_of_nonneg_left he h₀.le]
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hx,h₁,hu,mul_le_mul_of_nonneg_left hu h₀.le]

end
end PolyWalk

end

-- PolyWalkGap
section

/-! # A one-letter estimate from a mixture of blocks

The spectral projection of the mixture retains energy on the
original step distribution. Its commutator is small on average.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty Module
open scoped RealInnerProductSpace
noncomputable section
variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : I → Rot E) (Y : I → E) (w : I → ℝ) {t : ℕ} {h : ℝ}

theorem peak_test [FiniteDimensional ℝ E] (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t) (he : (∑ i, w i * ‖Y i‖^2) ≤ 2)
    (Q : Submodule ℝ E)
    (hg : Gap.Good (sample U Y t) (fun i => law w t i/8) h Q) :
    (finrank ℝ Q:ℝ)*h ≤ ∑ i, w i * ‖Q.starProjection (Y i)‖^2 ∧
    h^2*(∑ i, w i * ‖Gap.defect Q (U i)‖^2) ≤ 12/t := by
  let R := Q.starProjection.toLinearMap
  have h₁ : (finrank ℝ Q:ℝ)*h/2 ≤ moment U Y w t R :=
    hg.2.2.1.trans_eq (sample_test U Y w hp R)
  have h₂ (i : I) : moment U Y w t (after U R i) +
      h^2/12 * ‖Gap.defect Q (U i)‖^2 ≤ moment U Y w t R := by
    rw [← sample_test U Y w hp,← sample_test U Y w hp]
    exact hg.2.2.2 (U i)
  let z := ∑ i, w i * moment U Y w t (after U R i)
  let y := ∑ i, w i * ‖Gap.defect Q (U i)‖^2
  have h₃ : z + h^2/12*y ≤ moment U Y w t R := by
    unfold z y
    rw [mul_sum,← sum_add_distrib]
    refine le_trans (b:=∑ i, w i * moment U Y w t R) ?_ (by rw [← sum_mul,ht,one_mul])
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (h^2/12),← mul_add]
    exact mul_le_mul_of_nonneg_left (h₂ i) (hw i)
  have hy : 0 ≤ y := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hz : z ≤ moment U Y w t R :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hy)).trans h₃
  obtain ⟨hu,hv⟩ := moment_test U Y w hw ht hm hp R hz
  have hr : K Y w R ≤ 2 := by
    refine le_trans ?_ he
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le _) 2) (hw i)
  constructor
  · change _ ≤ K Y w R
    linarith only [hu,h₁]
  · have htp : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
    change h^2*y ≤ _
    rw [le_div_iff₀ htp]
    change 2*t*(moment U Y w t R - z) ≤ _ at hv
    linarith only [mul_le_mul_of_nonneg_left h₃ htp.le,hv,hr]

variable {w} {A : Action J E} {f : I → List J} {c : ℝ} {n : ℕ}

theorem Brief.center (b : Brief A n w f c) (hn : 2 ≤ n) :
    let Z := centered w (blockStep A f c)
    (∀ i, ‖Z i‖ ≤ 5) ∧ 3/2 ≤ (∑ i, w i * ‖Z i‖^2) ∧
      (∑ i, w i * ‖Z i‖^2) ≤ 2 := by
  intro Z
  have ht : (2:ℝ) ≤ spanTime n := by
    exact_mod_cast (hn.trans (le_self_pow₀ (by omega) (by decide : 10000000000000000 ≠ 0)))
  let m := ∑ i, w i • blockStep A f c i
  have hm : ‖m‖ ≤ 1/2 :=
    b.drift.trans (one_div_le_one_div_of_le (by norm_num)
      (ht.trans (le_self_pow₀ (by linarith only [ht]) (by decide))))
  have he : (∑ i, w i * ‖Z i‖^2) = 2 - ‖m‖^2 := by
    simpa only [LinearMap.id_apply,b.second] using
      centered_energy w b.total (blockStep A f c) LinearMap.id
  refine ⟨?_,by linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hm 2],
    by linarith only [he,sq_nonneg ‖m‖]⟩
  intro i
  exact (norm_sub_le (blockStep A f c i) m).trans (by linarith only [b.jumps i,hm])

def mixture (A : Action J E) (w : I → ℝ) (f : I → List J) (c : ℝ) (t : ℕ) :=
  sample (blockRot A f) (centered w (blockStep A f c)) t

theorem Brief.profile [FiniteDimensional ℝ E] (b : Brief A n w f c) (hn : 2 ≤ n) :
    let t := spanTime n
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧
      (∀ x : E, (∑ i, law w t i * ⟪x,mixture A w f c t i⟫^2) ≤ 8*h*‖x‖^2) ∧
      (0 < h → ∃ Q : Submodule ℝ E,
        1 ≤ finrank ℝ Q ∧ (finrank ℝ Q:ℝ) ≤ 2/h ∧
        (finrank ℝ Q:ℝ)*h ≤ ∑ i, w i * ‖Q.starProjection (blockStep A f c i)‖^2 ∧
        h^2*(∑ i, w i * ‖Gap.defect Q (blockRot A f i)‖^2) ≤ 12/t) := by
  intro t
  let U := blockRot A f
  let Y := centered w (blockStep A f c)
  obtain ⟨_,he,hu⟩ := b.center hn
  have hm : ∑ i, w i • Y i = 0 := centered_zero w b.total _
  have hp : 1 ≤ t := Nat.cast_pos.mp (span_pos (by omega : 1 ≤ n))
  have ht := (sample_energy U Y w b.total hm hp he hu).2
  have ht' : (∑ i, (law w t i/8)*‖sample U Y t i‖^2) ≤ 1 := by
    simp only [div_mul_eq_mul_div,← sum_div]
    linarith only [ht]
  obtain ⟨h,h₁,h₂,hx,hg⟩ := Gap.attained (sample U Y t) _ (fun i =>
    div_nonneg (law_nn w b.nn t i) (by norm_num)) ht'
  refine ⟨h,h₁,h₂,?_,?_⟩
  · intro x
    have ha := hx x
    simp only [div_mul_eq_mul_div,← sum_div] at ha
    change (∑ i, law w t i * ⟪x,sample U Y t i⟫^2) ≤ _
    linarith only [ha]
  · intro hpos
    obtain ⟨Q,hQ⟩ := (hg hpos).2
    obtain ⟨hv,hd⟩ := peak_test U Y w b.nn b.total hm hp hu Q hQ
    refine ⟨Q,hQ.1,hQ.2.1,hv.trans ?_,hd⟩
    exact (centered_energy w b.total (blockStep A f c) Q.starProjection.toLinearMap).le.trans
      (sub_le_self _ (sq_nonneg _))

end
end PolyWalk

end

-- PolyWalkScale
section

/-! # Integral scales for the dimension induction

The child has a rank bound of floor(2r/10¹²). The exponential scale
2^(100r) is chosen so that all comparisons of labels and periods are
integer inequalities.
-/
namespace PolyWalk
open Real
noncomputable section
variable {r n d : ℕ} {h : ℝ}

lemma below_binary (r : ℕ) : r+1 ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

lemma below_size (r : ℕ) : r+1 ≤ size r :=
  (below_binary r).trans (Nat.pow_le_pow_right (by decide) (by omega : r ≤ 100*r))

namespace Scale
variable (s : Scale r n)
include s

lemma degree : 100000000 ≤ n := by
  have h := (below_size r).trans_eq s.eq.symm
  have hl := s.high
  omega

lemma lower : 2 ≤ n := le_trans (by decide) s.degree

lemma rpos : 0 < r := lt_of_lt_of_le (by decide) s.high

lemma exponent : 50*(r:ℝ) ≤ log n := by
  rw [s.eq,size,Nat.cast_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]

lemma large : 100000000 ≤ log n := by
  have h : (2000000000000000:ℝ) ≤ r := by exact_mod_cast s.high
  linarith only [s.exponent,h]

lemma span : 100000000 ≤ spanTime n :=
  s.degree.trans (le_self_pow₀ (by have := s.lower; omega) (by decide))

lemma span_upper : n ≤ spanTime n :=
  le_self_pow₀ (by have := s.lower; omega) (by decide)

lemma p_lower : 1 ≤ power r := by
  have hl := s.high
  unfold power
  omega

lemma p_bound : 1000000000000000 * power r ≤ r ∧ r ≤ 2000000000000000 * power r := by
  have hl := s.high
  unfold power
  omega

omit s in
private lemma scale_products {x a b : ℕ} (hx : 0 < x) (h : (2+a)+a*10 ≤ b) :
    x^2 * x^a * (x^a)^10 ≤ x^b := by
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hx h

lemma time_cost : n^2 * spanTime n * (spanTime n)^10 ≤ horizon n := by
  unfold spanTime horizon
  exact scale_products (lt_of_lt_of_le (by decide) s.lower) (by decide)

lemma label_cost : 128^(r^2) < (spanTime n)^power r := by
  have h := s.p_bound.2
  rw [show (128:ℕ) = 2^7 by decide,← pow_mul,spanTime,s.eq,size,← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right r h,show 0 < r^2 by have := s.rpos; positivity]

lemma direction (hh : h ≤ 1000000000000/r) :
    8*h ≤ 1/(50*(power r:ℝ)) := by
  have hp : 0 < (power r:ℝ) := Nat.cast_pos.mpr s.p_lower
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hh' : (1000000000000000:ℝ) * power r ≤ r := by exact_mod_cast s.p_bound.1
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  field_simp
  linarith only [hh',hp]

lemma peak (hh : 1000000000000/r < h) :
    0 < h ∧ 1/log n ≤ h ∧ 1/(defectScale n:ℝ) ≤ h := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hl : 0 < log n := by linarith only [s.large]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) s.lower)
  have hd : n ≤ defectScale n := le_self_pow₀ (by have := s.lower; omega) (by decide)
  have ht : 1/log n ≤ h := by
    refine le_trans ?_ hh.le
    field_simp
    linarith only [s.exponent,hr]
  refine ⟨(one_div_pos.mpr hl).trans_le ht,ht,(one_div_le_one_div_of_le hl ?_).trans ht⟩
  exact (log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hd))

lemma child_bounds : r ≤ 1000000000000 * child r ∧
    1000000000000 * child r ≤ 2*r ∧ child r < r := by
  have hl := s.high
  unfold child
  omega

lemma rank (hh : 1000000000000/r < h) (hd : (d:ℝ) ≤ 2/h) : d ≤ child r := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hu := (le_div_iff₀ (s.peak hh).1).mp hd
  have hb : (d:ℝ)*1000000000000 ≤ 2*r := by
    linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hr).mp hh).le
      (Nat.cast_nonneg (α:=ℝ) d),mul_le_mul_of_nonneg_right hu hr.le]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000000000000)).mpr (by exact_mod_cast hb)

lemma small_cost (hd : d ≤ child r) (hd' : d < 2000000000000000) :
    ((128^(d^2):ℕ):ℝ) ≤ (n:ℝ)^1000000000 := by
  have h := s.child_bounds.2.1
  have hb : 1000000000000*d ≤ 2*r := by omega
  have hh : d^2 ≤ 4000*r := by nlinarith only [hb,Nat.mul_le_mul_right d hd'.le]
  refine (Nat.cast_le (α:=ℝ) |>.mpr (show 128^(d^2) ≤ n^1000000000 from ?_)).trans_eq ?_
  · rw [show (128:ℕ) = 2^7 by decide,← pow_mul,s.eq,size,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.cast_pow]

lemma next_cost : horizon (size (child r)) * size (child r)^2 ≤ observation n := by
  have h := s.child_bounds.2.1
  rw [horizon,← pow_add,observation,s.eq,size,size,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma next_size : 100 ≤ size (child r) := by
  have hl := s.high
  have h := s.child_bounds.1
  exact le_trans (by omega) (below_size _)

omit s in
lemma next_rank (hd : d ≤ child r) : 41^d ≤ size (child r) := by
  refine (Nat.pow_le_pow_left (by decide : 41 ≤ 2^6) d).trans ?_
  rw [← pow_mul,size]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma next_factor (hh : 1000000000000/r < h) :
    10/h ≤ size (child r) := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hn : (r:ℝ) ≤ 1000000000000 * child r := by exact_mod_cast s.child_bounds.1
  have hb : 100 * (child r:ℝ) + 1 ≤ size (child r) := by exact_mod_cast below_binary (100*child r)
  rw [div_le_iff₀ (s.peak hh).1]
  have h₁ := (div_lt_iff₀ hr).mp hh
  have hh' := (s.peak hh).1
  linarith only [mul_le_mul_of_nonneg_left hn hh'.le,
    mul_le_mul_of_nonneg_left hb hh'.le,h₁,hh']

end Scale
end
end PolyWalk

end

-- PolyWalkLift
section

/-! # Lifting a sequence of mixed blocks to an ordinary word

Subtracting the drift changes the displacement by at most the number
of letters times the drift. This is enough for the small-ball bound
with arbitrary endpoint labels.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n r t : ℕ} {c ε : ℝ}

lemma flat_size (f : I → List J) {k : ℕ} (hf : ∀ a, (f a).length ≤ k) (v : List I) :
    (v.flatMap f).length ≤ k*v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,add_comm (k*_)]
    exact Nat.add_le_add (hf _) ih

def path (A : Action J E) (f : I → List J) (Y : I → E) : List I → E :=
  List.rec (motive := fun _ => E) 0 (fun a _ z => Y a + A.rot (f a) z)

variable (A : Action J E) (f : I → List J) (Y : I → E)

lemma path_cons (a : I) (v : List I) :
    path A f Y (a::v) = Y a + A.rot (f a) (path A f Y v) := rfl

lemma path_append (v : List I) (a : I) :
    path A f Y (v ++ [a]) = path A f Y v + A.rot (v.flatMap f) (Y a) := by
  induction v with
  | nil =>
    change Y a + A.rot (f a) 0 = 0 + A.rot [] (Y a)
    simp [Action.rot,rot_one]
  | cons b v ih =>
    rw [List.cons_append,path_cons,ih,map_add,path_cons,List.flatMap_cons,Action.rot_append,
      rot_mul,add_assoc]

lemma path_predictable (m : ℕ) :
    Predictable Y (fun j q => path A f Y (readWord j q)) m := by
  intro j _ q
  refine ⟨A.rot ((readWord j q).flatMap f),fun a => ?_⟩
  dsimp only
  rw [read_extend,path_append]

lemma path_error (h : ∀ i, ‖Y i - c • A.shift (f i)‖ ≤ ε) (v : List I) :
    ‖path A f Y v - c • A.shift (v.flatMap f)‖ ≤ v.length*ε := by
  induction v with
  | nil => simp [path,Action.shift]
  | cons i v ih =>
    rw [path_cons,List.flatMap_cons,Action.shift_append,smul_add,add_sub_add_comm,
      ← map_smul,← map_sub,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*ε)]
    refine (norm_add_le _ _).trans (add_le_add (h i) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact ih

lemma draw_path (j : ℕ) (q : Fin j → I) :
    draw (blockRot A f) Y j q = path A f Y (readWord j q).reverse := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => I)).surjective q
    change draw _ _ _ (extend q a) = path _ _ _ (readWord _ (extend q a)).reverse
    rw [draw_extend,ih,read_extend,List.reverse_append]
    rfl

def mixedWord (f : I → List J) (t : ℕ) (a : Mixed I t) :=
  (readWord (a.1.val+1) a.2).reverse.flatMap f

lemma mixed_size (hf : ∀ i, (f i).length ≤ n^2) (a : Mixed I t) :
    (mixedWord f t a).length ≤ n^2*t := by
  refine (flat_size f hf _).trans (Nat.mul_le_mul_left _ ?_)
  rw [List.length_reverse,read_length]
  exact a.1.isLt

variable [Fintype I] {A f} {w : I → ℝ}

lemma Brief.mixed_error (b : Brief A n w f c) (ht : t = spanTime n) (hp : 4 ≤ (t:ℝ))
    (a : Mixed I t) :
    ‖mixture A w f c t a - ((2:ℝ)/√t*c) • A.shift (mixedWord f t a)‖ ≤
        t*(1/(t:ℝ)^30) := by
  have hm (i : I) : ‖centered w (blockStep A f c) i - c • A.shift (f i)‖ ≤
      1/(t:ℝ)^30 := by
    change ‖blockStep A f c i - _ - blockStep A f c i‖ ≤ _
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,ht]
    exact b.drift
  have h₁ : 2/√(t:ℝ) ≤ 1 := by
    have h₂ : 2 ≤ √(t:ℝ) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    exact (div_le_one (by linarith)).mpr h₂
  rw [mixture,sample,draw_path,mixedWord,← smul_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
    ((path_error A f _ hm _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [List.length_reverse,read_length]
  exact Nat.cast_le.mpr a.1.isLt

variable {Y}

theorem lift_labels (A : Action J E) (f : I → List J) {B : ℝ} {p k : ℕ}
    (h : Labelled A r n) (hf : ∀ a, (f a).length ≤ k) (hs : k*m ≤ horizon n)
    (he : ∀ i, ‖Y i - c • A.shift (f i)‖ ≤ ε) (hc : 0 ≤ c)
    (hε : c + 2*m*ε ≤ 1) (hb : Hyp w Y m p B) :
    ((offset B p+(m:ℝ)/2)/(offset B p+1))^p ≤ ((128^(r^2):ℕ):ℝ) := by
  obtain ⟨g,hg⟩ := h
  let u (q : Fin m → I) : {v : List J // v.length ≤ horizon n} :=
    ⟨(readWord m q).flatMap f,(flat_size f hf _).trans (by rwa [read_length])⟩
  let X := fun (j : ℕ) (q : Fin j → I) => path A f Y (readWord j q)
  have hD (q : Fin m → I) : ‖X m q - c • A.shift (u q).val‖ ≤ m*ε :=
    (path_error A f Y he _).trans_eq (by rw [read_length])
  have hd (q s : Fin m → I) (heq : g (u q) = g (u s)) : ‖X m q - X m s‖ ≤ 1 := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (X m q) (c • A.shift (u q).val) (X m s)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (c • A.shift (u q).val)
      (c • A.shift (u s).val) (X m s)
    have h₃ : ‖c • A.shift (u q).val - c • A.shift (u s).val‖ ≤ c := by
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (hg _ _ heq)
    rw [norm_sub_rev (c • A.shift (u s).val)] at h₂
    linarith only [h₁,h₂,h₃,hD q,hD s,hε]
  have hu := encoding_card hb (fun _ => rfl) (path_predictable A f Y m)
    univ (fun q => g (u q)) (fun _ _ => mem_univ _) (fun q s _ _ => hd q s)
  simpa only [card_univ,Fintype.card_fin] using hu

end
end PolyWalk

end
