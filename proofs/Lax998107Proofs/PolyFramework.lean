import Lax998107Proofs.DiameterBatch063

namespace Lax998107Proofs

-- PolyScope
section

/-! # Hypotheses used in the polynomial iteration -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def tau : ℝ := 1 / 10^160

def radius (n W : ℕ) (C : ℝ) : ℕ := ⌊(W : ℝ) * exp (C * log n)⌋₊

def fixed (g : Perm V) : ℕ := (Finset.univ.filter fun x => g x = x).card

def Many (S : Finset (Perm V)) (R : ℕ) : Prop :=
  ∃ g ∈ ball S R, g ≠ 1 ∧ (Fintype.card V : ℝ) ^ (1 - tau) ≤ (fixed g : ℝ)

def Precise (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Five.Close p j ((Fintype.card V : ℝ) ^ (-100 * (k : ℝ)))

def ExactAt (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ Precise p k

structure Start (S : Finset (Perm V)) (U : ℕ) : Prop where
  frame : Frame S
  pos : 1 ≤ U
  volume : 4 * (mark (Fintype.card V) : ℝ) ≤ exponent S U
  law : Sixteen.Ready S U (mark (Fintype.card V))

/-- A1, used after the first range in Section 12. -/
def LastRange (C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U : ℕ),
    n₀ ≤ Fintype.card X → Start S U → Covers S (radius (Fintype.card X) U C)

/-- A3–A11. The retained law at U is kept independently of the later radius. -/
def ManyFinish (C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U R : ℕ),
    n₀ ≤ Fintype.card X → Start S U → U ≤ R → Many S R →
    Covers S (radius (Fintype.card X) R C)

/-- A slow step without a large fixed set, before the stopping rule. -/
structure Sparse (S : Finset (Perm V)) (U W k b : ℕ) (ρ : ℝ) : Prop extends Start S U where
  budget : U * (Fintype.card V)^b ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ)/10000)
  smallT : exponent S W ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ)/10000)
  precision : ExactAt S W k
  growth : ((ball S (30*W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ)
  few : ¬ Many S (30 * W)

/-- A12–A26. Only a fixed multiplicative increase is used. -/
def SparseStep (b M n₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k b ρ →
    ExactAt S (M * W) (k + k / 100000)

end
end PolyDiam


end

-- PolyAmplify
section

/-! # Precision from accuracy, page A2 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

lemma ExactAt.mono (h : ExactAt S U k) (hw : U ≤ W) : ExactAt S W k := by
  obtain ⟨q,hq,he⟩ := h
  exact ⟨q,fun g hg => ball_mono hw (hq g hg),he⟩

lemma precise_of_err (he : p.Err k δ) (hd : 0 ≤ δ)
    (hk : k ≤ Fintype.card V)
    (hb : δ * (Fintype.card V:ℝ)^k ≤ (Fintype.card V:ℝ)^(-100*(k:ℝ))) :
    Precise p k := by
  intro j hj
  apply Eleven.relative_mono hj hk
  intro x y
  let N := (Fintype.card (Tuple V k):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hh := he.event x {y}
  simp only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one,one_div] at hh
  change |p.imageMass x y - N⁻¹| ≤ δ/2 at hh
  have eq : N * p.imageMass x y - 1 = (p.imageMass x y - N⁻¹)*N := by
    rw [sub_mul,inv_mul_cancel₀ hn.ne',mul_comm]
  rw [eq,abs_mul,abs_of_pos hn]
  exact (mul_le_mul (hh.trans (by linarith only [hd]))
    (show N ≤ (Fintype.card V:ℝ)^k by unfold N; exact_mod_cast Five.tuple_bound V k)
    hn.le hd).trans hb

lemma accurate_power (hn : 0 < (n:ℝ)) (hL : 1 ≤ log n) (hk : 1 ≤ k) :
    (2 * exp (-10 * (k:ℝ)))^⌈20 * log n⌉₊ * (n:ℝ)^k ≤ (n:ℝ)^(-100*(k:ℝ)) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 2 * exp (-10 * (k:ℝ)) ≤ exp (-9*k) := by
    rw [show -9*(k:ℝ) = k + -10*k by ring,exp_add]
    exact mul_le_mul_of_nonneg_right ((by linarith only [hkr] : (2:ℝ) ≤ k+1).trans
      (add_one_le_exp k)) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _)
    (by positivity : 0 ≤ (n:ℝ)^k)).trans ?_
  rw [← exp_nat_mul, ← Real.rpow_natCast, rpow_def_of_pos hn, rpow_def_of_pos hn,
    ← exp_add, exp_le_exp]
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (20*log n)) (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hc, mul_nonneg (show 0 ≤ log n by linarith only [hL]) (Nat.cast_nonneg (α:=ℝ) k)]

theorem amplify (h : Frame S) (ha : Sixteen.Ready S U k)
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ExactAt S (⌈20*log (Fintype.card V)⌉₊ * U) k := by
  let n := Fintype.card V
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hL : 1 ≤ log n := by linarith only [show 100000000 ≤ log n from h.large]
  let l := ⌈20 * log n⌉₊
  have hl : 1 ≤ l := Nat.ceil_pos.mpr (by linarith only [hL])
  obtain ⟨q,hq,_,ha⟩ := ha
  have hh := Prob.copies ((Prob.accurate_iff q k).mp ha) (by positivity) hq (l-1)
  rw [Nat.sub_add_cancel hl] at hh
  obtain ⟨r,he,hr⟩ := hh
  exact ⟨r,hr,precise_of_err he (by positivity) hkn (accurate_power hn hL hk)⟩

theorem amplify_start (h : Start S U) :
    ExactAt S (⌈20*log (Fintype.card V)⌉₊ * U) (mark (Fintype.card V)) := by
  have h' := h.frame
  obtain ⟨ha,hb,hm,_⟩ := mark_bounds h'
  have hk : 1 ≤ mark (Fintype.card V) := by
    have hh := ha.trans (Nat.cast_le.mpr hb)
    exact_mod_cast (show (1:ℝ) ≤ mark (Fintype.card V) by linarith only [h'.large,hh])
  exact amplify h' h.law hk hm

end
end PolyDiam


end

-- PolyStop
section

/-! # Stopping at a fixed exponent -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

def stop (n : ℕ) := (n:ℝ)^((1:ℝ)/20000)
def gate (n : ℕ) := (n:ℝ)^((1:ℝ)/10000)

lemma gate_eq (hn : 0 < n) : gate n = stop n * stop n := by
  rw [gate,stop,← rpow_add (Nat.cast_pos.mpr hn)]
  norm_num

lemma stop_large (hL : 100000000 ≤ log n) (hn : 0 < n) : 1000 ≤ stop n := by
  rw [stop,rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  exact le_trans (by linarith only [hL]) (add_one_le_exp _)

lemma room_gate (hn : 9 ≤ n) (hL : 100000000 ≤ log n) : 2 * gate n ≤ n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [gate,rpow_def_of_pos hp]
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_mul (by norm_num) (by positivity),log_exp]
  linarith only [hL,log_two_lt_d9]

lemma mark_large (h : Frame S) : 100000000 ≤ mark (Fintype.card V) := by
  obtain ⟨ha,hb,_⟩ := mark_bounds h
  exact_mod_cast (h.large.trans (ha.trans (Nat.cast_le.mpr hb)))

lemma ExactAt.routes (he : ExactAt S W k) (hk : 1 ≤ k) (hn : 1 < Fintype.card V)
    {j : ℕ} (hj : j ≤ k) : Routes S j W := by
  obtain ⟨p,hp,hc⟩ := he
  have he' : (Fintype.card V:ℝ)^(-100 * (k:ℝ)) < 1 := by
    have hn' : 1 < (Fintype.card V:ℝ) := by exact_mod_cast hn
    exact rpow_lt_one_of_one_lt_of_neg hn' (mul_neg_of_neg_of_pos (by norm_num)
      (Nat.cast_pos.mpr hk))
  intro x y
  by_contra! h
  have hz : p.imageMass x y = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    split
    · rename_i hg
      exact by_contra fun hne => h g (hp g hne) hg
    · rfl
  have hh := (hc j hj x y).trans_lt he'
  rw [hz,mul_zero,zero_sub,abs_neg,abs_one] at hh
  exact lt_irrefl _ hh

theorem ExactAt.volume (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    {j : ℕ} (hj : j ≤ k) (hcap : 2*j ≤ Fintype.card V) :
    (1-1/100000000)*(j:ℝ) ≤ exponent S W := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hx := he.routes hk (by omega) hj
  have h₀ : 0 < (n-j)^j := Nat.pow_pos (by omega)
  have h₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < ((n-j:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (n:ℝ) ≤ 2*((n-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-j) by omega)
  have hlog := log_le_log h₁ hsub
  rw [log_mul (by norm_num) h₂.ne'] at hlog
  apply (le_div_iff₀ h.pos).mpr
  refine le_trans ?_ (log_le_log (Nat.cast_pos.mpr h₀) (Nat.cast_le.mpr (hx.card_lower (by omega))))
  rw [Nat.cast_pow,log_pow,mul_right_comm]
  have hh : (1-1/100000000)*log n ≤ log (n-j:ℕ) := by linarith only [hl,hlog,log_two_lt_d9]
  rw [mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem ExactAt.small (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k:ℝ) ≤ gate (Fintype.card V) := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hp : 0 < n := by omega
  have hstop := stop_large hl hp
  let j := ⌈2*stop n⌉₊
  have hj : (j:ℝ) ≤ gate n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*stop n by linarith only [hstop])
    rw [gate_eq hp]
    change (⌈2*stop n⌉₊:ℝ) ≤ _
    nlinarith only [hstop,hh]
  by_contra! hbig
  have hjk : j ≤ k := by exact_mod_cast (hj.trans hbig.le)
  have hcap : 2*j ≤ n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)).trans (room_gate hn hl)
  have hh := (he.volume h hk hjk hcap).trans_lt ht
  have hh' : 2*stop n ≤ (j:ℝ) := Nat.le_ceil _
  change (1-1/100000000)*(j:ℝ) < stop n at hh
  linarith only [hh,hh',hstop]

def exitCost : ℝ := Last.cost (Last.coefficient HexPrefix.growth) * log (1/((1:ℝ)/20000))

theorem finish_mark (h : Start S U) (hw : U ≤ W) (ht : stop (Fintype.card V) ≤ exponent S W) :
    Covers S (radius (Fintype.card V) W exitCost) := by
  have hf := h.frame
  have hl := hf.logs
  have hd : 1/log (log (Fintype.card V)) ≤ 1/20000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
  have hm := (mark_bounds hf).2.2.1
  have hh := HexPrefix.proposition_five hf (h.pos.trans hw)
    (h.law.mono hw le_rfl hm) hd (by norm_num) ht
  unfold radius exitCost
  rwa [mul_right_comm]

end
end PolyDiam


end

-- PolyIterate
section

/-! # A common iteration for the last two ranges -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}


lemma radius_cost {A B C : ℝ} (h : Frame S) (hw : 1 ≤ W) (hr : 1 ≤ R)
    (hl : log R ≤ log W + A*log (Fintype.card V)) (hc : A+B ≤ C) :
    radius (Fintype.card V) R B ≤ radius (Fintype.card V) W C := by
  apply Nat.floor_mono
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (exp_pos _).ne',log_mul hq.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith only [hl,mul_le_mul_of_nonneg_right hc h.pos.le]

lemma radius_mono {A B : ℝ} (h : Frame S) (hab : A ≤ B) :
    radius (Fintype.card V) W A ≤ radius (Fintype.card V) W B := by
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab h.pos.le)) (Nat.cast_nonneg _))

def score (S : Finset (Perm V)) (W k : ℕ) := log (exponent S W) + log k

/-- The original accurate law stays at U. Later states only change W and k. -/
structure Phase (S : Finset (Perm V)) (R W k : ℕ) : Prop where
  reach : R ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : k ≤ Fintype.card V
  law : ExactAt S W k

variable {C D d : ℝ}

lemma Start.mass (h : Start S U) (hu : U ≤ W) : 1 ≤ exponent S W := by
  have hm : (100000000:ℝ) ≤ mark (Fintype.card V) := by exact_mod_cast mark_large h.frame
  exact (le_trans (by linarith only [hm]) h.volume).trans (exp_mono S h.frame.large hu)

lemma Phase.k_large (hw : Phase S R W k) (h : Frame S) : 100000000 ≤ k :=
  (mark_large h).trans hw.lower

lemma Phase.bounds (hw : Phase S R W k) (h : Start S U) (hu : U ≤ R) :
    0 ≤ score S W k ∧ score S W k ≤ 2*log (Fintype.card V) := by
  have ht := h.mass (hu.trans hw.reach)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (hw.k_large h.frame))
  unfold score
  rw [two_mul]
  exact ⟨add_nonneg (log_nonneg ht) (log_nonneg hk),
    add_le_add (log_le_log (zero_lt_one.trans_le ht) (exp_upper S W h.frame.nine_le))
      (log_le_log (zero_lt_one.trans_le hk) (Nat.cast_le.mpr hw.upper))⟩

def Advance (S : Finset (Perm V)) (R W k : ℕ) (d C : ℝ) : Prop :=
  ∃ W' k', Phase S R W' k' ∧ score S W k + d ≤ score S W' k' ∧
    log W' ≤ log W + C*(score S W' k' - score S W k)

/-- A radius charge proportional to the gain suffices. -/
theorem iteration (h : Start S U) (hu : U ≤ R) (he : ExactAt S R (mark (Fintype.card V)))
    (hd : 0 < d) (hc : 0 ≤ C)
    (step : ∀ W k : ℕ, Phase S R W k → exponent S W < stop (Fintype.card V) →
      Covers S (radius (Fintype.card V) W D) ∨ Advance S R W k d C) :
    Covers S (radius (Fintype.card V) R (2*C+max D exitCost)) := by
  let n := Fintype.card V
  let L := log n
  have hr := h.pos.trans hu
  have h₀ : Phase S R R (mark n) := ⟨le_rfl,le_rfl,(mark_bounds h.frame).2.2.1,he⟩
  by_contra hn
  have loop (m : ℕ) : ∃ W k : ℕ, Phase S R W k ∧ m*d ≤ score S W k ∧
      log W ≤ log R + C*score S W k := by
    induction m with
    | zero =>
      have hp := (h₀.bounds h hu).1
      exact ⟨R,mark n,h₀,by simpa using hp,le_add_of_nonneg_right (mul_nonneg hc hp)⟩
    | succ m ih =>
      obtain ⟨W,k,hw,hm,hl⟩ := ih
      have hh : log W ≤ log R + 2*C*L := hl.trans (by
        rw [show 2*C*L = C*(2*L) by ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hw.bounds h hu).2 hc) _)
      have hno {B : ℝ} (hb : B ≤ max D exitCost) (hp : Covers S (radius n W B)) : False :=
        hn (hp.mono (radius_cost h.frame hr (hr.trans hw.reach) hh (add_le_add_right hb _)))
      rcases le_or_gt (stop n) (exponent S W) with ht|ht
      · exact (hno (le_max_right _ _) (finish_mark h (hu.trans hw.reach) ht)).elim
      rcases step W k hw ht with hcov|⟨W',k',hw',hs,hc'⟩
      · exact (hno (le_max_left _ _) hcov).elim
      refine ⟨W',k',hw',?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add_left hm d).trans hs
      · linarith only [hl,hc']
  obtain ⟨m,hm⟩ := exists_nat_gt (2*L/d)
  obtain ⟨W,k,hw,hm',_⟩ := loop m
  exact ((div_lt_iff₀ hd).mp hm).not_ge (hm'.trans (hw.bounds h hu).2)

end
end PolyDiam


end

-- PolyMoves
section

/-! # Paying for one multiplicative increase -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}


variable {m j : ℕ} {d a C ρ : ℝ}

lemma volume_gain (h : Frame S) (hg : ((ball S W).card:ℝ) ^ (1+ρ) ≤ (ball S R).card) :
    (1+ρ)*exponent S W ≤ exponent S R := by
  have hp : 0 < ((ball S W).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_mem S W⟩)
  rw [rpow_def_of_pos hp] at hg
  have hl := log_le_log (exp_pos _) hg
  rw [log_exp] at hl
  unfold exponent
  rw [← mul_div_assoc,mul_comm (1+ρ)]
  exact div_le_div_of_nonneg_right hl h.pos.le

lemma advance_cost (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hj : k ≤ j) (hjn : j ≤ Fintype.card V) (hp : ExactAt S (m*W) j)
    (hs : score S W k+a ≤ score S (m*W) j) :
    Advance S R W k d C := by
  refine ⟨m*W,j,⟨hw.reach.trans (Nat.le_mul_of_pos_left _ hm),hw.lower.trans hj,hjn,hp⟩,
    (add_le_add_right ha _).trans hs,?_⟩
  have hW : 0 < (W:ℝ) := Nat.cast_pos.mpr ((h.pos.trans hu).trans hw.reach)
  have hd : a ≤ score S (m*W) j - score S W k := by linarith only [hs]
  rw [Nat.cast_mul,log_mul (by positivity) hW.ne',add_comm]
  exact add_le_add_right (he.trans (mul_le_mul_of_nonneg_left hd hc)) _

lemma advance_mass (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hg : exp a * exponent S W ≤ exponent S (m*W)) :
    Advance S R W k d C := by
  have ht := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hl := log_le_log (mul_pos (exp_pos a) ht) hg
  rw [log_mul (exp_pos _).ne' ht.ne',log_exp] at hl
  apply advance_cost h hu hw hm hc he ha le_rfl hw.upper (hw.law.mono (Nat.le_mul_of_pos_left _ hm))
  unfold score
  linarith only [hl]

lemma advance_law (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hj : k ≤ j) (hjn : j ≤ Fintype.card V) (hp : ExactAt S (m*W) j)
    (hbound : exp a * k ≤ (j:ℝ)) : Advance S R W k d C := by
  have hk := hw.k_large h.frame
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := log_le_log (mul_pos (exp_pos a) hkr) hbound
  rw [log_mul (exp_pos _).ne' hkr.ne',log_exp] at hl
  have ht := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hg := log_le_log ht (exp_mono S h.frame.large (Nat.le_mul_of_pos_left W hm))
  apply advance_cost h hu hw hm hc he ha hj hjn hp
  unfold score
  linarith only [hg,hl]

theorem rad_small (h : Frame S) (hw : 1 ≤ W) (hs : Small S W) :
    Covers S (radius (Fintype.card V) W 400) := by
  obtain ⟨g,hg,he,hf⟩ := hs
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  apply Covers.mono (proposition_three h.symm h.nine h.degree W hw g hg he hf)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow]
  have heq := Real.exp_nat_mul (log (Fintype.card V)) 400
  rw [exp_log hp] at heq
  norm_num at heq
  rw [heq]

end
end PolyDiam


end

-- PolyCharge
section

/-! # Uniform charges for the two iterations -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {b M : ℕ} {ρ : ℝ} {D : ℝ}

def fee (ρ : ℝ) := min (log (1+ρ)) (log (1+1/200000))
def price (ρ : ℝ) (M : ℕ) := (log 30 + log M)/fee ρ + 200

lemma fee_pos (hp : 0 < ρ) : 0 < fee ρ :=
  lt_min (log_pos (by linarith)) (log_pos (by norm_num))

lemma price_bound (hp : 0 < ρ) (hm : 1 ≤ M) :
    200 ≤ price ρ M ∧ log 30 ≤ price ρ M * fee ρ ∧ log M ≤ price ρ M * fee ρ := by
  have h := fee_pos hp
  have h₁ : 0 ≤ log 30 := log_nonneg (by norm_num)
  have h₂ := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hm)
  unfold price
  rw [add_mul,div_mul_cancel₀ _ h.ne']
  exact ⟨le_add_of_nonneg_left (by positivity),by linarith,by linarith⟩

lemma price_nn (hp : 0 < ρ) (hm : 1 ≤ M) : 0 ≤ price ρ M :=
  le_trans (by norm_num) (price_bound hp hm).1

lemma fast (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hp : 0 < ρ) (hm : 1 ≤ M)
    (hg : ((ball S W).card:ℝ) ^ (1+ρ) ≤ (ball S (30*W)).card) :
    Advance S R W k (fee ρ) (price ρ M) := by
  have hc := (price_bound hp hm).2.1
  have hc' : log (↑(30:ℕ):ℝ) ≤ price ρ M * fee ρ := by simpa using hc
  apply advance_mass h hu hw (by decide) (price_nn hp hm) hc' le_rfl
  refine le_trans ?_ (volume_gain h.frame hg)
  have hf : exp (fee ρ) ≤ 1+ρ := (exp_le_exp.mpr (min_le_left _ _)).trans_eq
    (exp_log (by positivity))
  exact mul_le_mul_of_nonneg_right hf (zero_le_one.trans (h.mass (hu.trans hw.reach)))

lemma slow_small (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k:ℝ) ≤ gate (Fintype.card V) ∧ exponent S W ≤ gate (Fintype.card V) := by
  have hh : 0 < Fintype.card V := le_trans (by decide) h.frame.nine_le
  have hk := hw.k_large h.frame
  refine ⟨hw.law.small h.frame (by omega) ht,?_⟩
  rw [gate_eq hh]
  have hp := (h.mass (hu.trans hw.reach)).trans ht.le
  exact ht.le.trans (le_mul_of_one_le_left (zero_le_one.trans hp) hp)

lemma factor_thirty (h : Frame S) (hw : 1 ≤ W) :
    radius (Fintype.card V) (30*W) D ≤ radius (Fintype.card V) W (1+D) := by
  apply radius_cost h hw (by omega) _ le_rfl
  have hn := h.degree
  have hp : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hp.ne',one_mul,add_comm]
  exact add_le_add_right (log_le_log (by norm_num) (by exact_mod_cast
    (by omega : 30 ≤ Fintype.card V))) _

theorem prepare_phase (h : Start S U) (hu : U ≤ R) (b : ℕ) :
    let n := Fintype.card V
    let Y := R * n^(b+2)
    R ≤ Y ∧ log Y ≤ log R + ((b:ℝ)+2)*log n ∧ ExactAt S Y (mark n) := by
  intro n Y
  have hn : 10^16 ≤ n := h.frame.degree
  have hn' : 1 ≤ n := by omega
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (h.pos.trans hu)
  refine ⟨Nat.le_mul_of_pos_right _ (one_le_pow₀ hn'),?_,(amplify_start h).mono ?_⟩
  · unfold Y
    rw [Nat.cast_mul,Nat.cast_pow,log_mul hr.ne' (by positivity),log_pow]
    push_cast
    exact le_rfl
  · have hc : ⌈20*log n⌉₊ ≤ n^(b+2) := by
      refine le_trans (b := n^2) (Nat.ceil_le.mpr ?_) (Nat.pow_le_pow_right hn' (by omega))
      rw [Nat.cast_pow]
      have hm : (20:ℝ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
      nlinarith only [log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_right hm hp.le]
    rw [mul_comm]
    exact Nat.mul_le_mul hu hc

end
end PolyDiam


end

-- PolyA27
section

/-! # The final iteration, page A27 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {b M n₀ n₁ : ℕ} {ρ D : ℝ}

theorem slow_law (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hp : 0 < ρ) (hm : 1 ≤ M) (hk : (k:ℝ) ≤ gate (Fintype.card V))
    (he : ExactAt S (M*W) (k+k/100000)) :
    Advance S R W k (fee ρ) (price ρ M) := by
  have hcap := (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans
    (room_gate h.frame.nine_le h.frame.large)
  have h₁ : 2*k ≤ Fintype.card V := by exact_mod_cast hcap
  have h₂ := hw.k_large h.frame
  refine advance_law h hu hw hm (price_nn hp hm) (price_bound hp hm).2.2 le_rfl
    (by omega) (by omega) he ?_
  have hf : exp (fee ρ) ≤ 1+1/200000 := (exp_le_exp.mpr (min_le_right _ _)).trans_eq
    (exp_log (by norm_num))
  have hj : 200001 * (k:ℝ) ≤ 200000*((k+k/100000:ℕ):ℝ) := by
    exact_mod_cast (show 200001*k ≤ 200000*(k+k/100000) by omega)
  exact (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans (by linarith only [hj])

theorem last_range (hp : 0 < ρ) (hm : 1 ≤ M) (hs : SparseStep b M n₀ ρ)
    (hf : ManyFinish D n₁) :
    LastRange ((b:ℝ)+2+(2*price ρ M+max (1+D) exitCost)) (max n₀ n₁) := by
  intro X _ _ S U hn h
  let n := Fintype.card X
  obtain ⟨hu,hlog,he⟩ := prepare_phase h le_rfl b
  have hr := h.pos.trans hu
  apply Covers.mono _ (radius_cost h.frame h.pos hr hlog le_rfl)
  apply iteration h hu he (fee_pos hp) (price_nn hp hm)
  intro W k hw ht
  have hW := hr.trans hw.reach
  have hW' := hu.trans hw.reach
  by_cases hg : ((ball S (30*W)).card : ℝ) ≤ ((ball S W).card : ℝ)^(1+ρ)
  · by_cases many : Many S (30*W)
    · exact Or.inl ((hf S U (30*W) (max_le_iff.mp hn).2 h (by omega) many).mono
        (factor_thirty h.frame hW))
    obtain ⟨hk,ht'⟩ := slow_small h hu hw ht
    have hb : U*n^b ≤ W := by
      have h₁ : 1 ≤ n := le_trans (by decide) h.frame.nine_le
      exact (Nat.mul_le_mul_left U (Nat.pow_le_pow_right h₁ (by omega : b ≤ b+2))).trans hw.reach
    exact Or.inr (slow_law h hu hw hp hm hk (hs S U W k (max_le_iff.mp hn).1
      ⟨h,hb,hw.lower,hk,ht',hw.law,hg,many⟩))
  exact Or.inr (fast h hu hw hp hm (le_of_not_ge hg))

end
end PolyDiam


end

-- PolyChild
section

/-! # A single smaller-degree call in Section 12 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {A H B C D : ℝ} {n₀ : ℕ}

def Recur (V : Type) [Fintype V] [DecidableEq V] (H C : ℝ) : Prop :=
  ∀ (Y : Finset V) (P : Finset (Perm ↥Y)), 9 ≤ Y.card → Y.card < Fintype.card V →
    (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → H*log Y.card ≤ exponent P 1 →
    Covers P ⌊exp (C*log Y.card)⌋₊

theorem child (h : Frame S) (hw : 1 ≤ W) (hC : 0 ≤ C)
    (hc : Child S W H (19*log (log (Fintype.card V)))) (ih : Recur V H C) :
    let n := Fintype.card V
    ∃ U : ℕ, W ≤ U ∧ 4*(mark n:ℝ) ≤ exponent S U ∧
      log U ≤ log W + (1 + (999/1000)*C)*log n := by
  intro n
  obtain ⟨Y,P,hY,hsm,hlo,hcap,hs,hn,he,hcount⟩ := hc
  let N := Y.card
  let R := ⌊exp (C*log N)⌋₊
  have hcov : Covers P R := ih Y P hY hsm hs hn he
  have ha : 100000 ≤ log (log n) := h.logs
  change 19*log (log n) ≤ log N at hlo
  have hN : 1 < log N := by linarith only [hlo,ha]
  have hR : 1 ≤ R := by
    apply Nat.le_floor
    rw [Nat.cast_one,one_le_exp_iff]
    exact mul_nonneg hC (zero_lt_one.trans hN).le
  have hRp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hj := jump n N _ h.large hY hlo (hcount R hcov)
  refine ⟨2*W*R,(by omega : W ≤ 2*W).trans (Nat.le_mul_of_pos_right _ hR),hj.1,?_⟩
  have hh : log R ≤ C*log N := (log_le_iff_le_exp hRp).mpr (Nat.floor_le (exp_pos _).le)
  have hw' : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) hRp.ne',
    log_mul (by norm_num) hw'.ne']
  have h₂ : log 2 ≤ log n := by
    linarith only [show 100000000 ≤ log n from h.large,log_two_lt_d9]
  change log N ≤ 999/1000*log n at hcap
  linarith only [hh,h₂,mul_le_mul_of_nonneg_left hcap hC]

theorem induction_step (hb : 0 ≤ B)
    (init : Initial H A) (first : First H B) (last : LastRange D n₀)
    (hC : 0 ≤ C) (hcost : A+B+10^27+max 400 D ≤ C/1000)
    (h : Frame S) (hn : n₀ ≤ Fintype.card V)
    (ih : Recur V H C) (hr : 1 ≤ R) (ht : H*log (Fintype.card V) ≤ exponent S R) :
    Covers S (radius (Fintype.card V) R C) := by
  let n := Fintype.card V
  have hl : 0 < log n := h.pos
  have hd : 400 ≤ max 400 D := le_max_left _ _
  obtain ⟨W,hw,h₁,hs⟩ := init S h R hr ht
  have hW := hr.trans hw
  rcases hs with hs|hs
  · exact (rad_small h hW hs).mono (radius_cost h hr hW h₁ (by linarith only [hcost,hd,hC,hb]))
  obtain ⟨U,hU,h₂,hstop⟩ := first S h W hW (ht.trans (exp_mono S h.large hw)) hs
  have hu := hW.trans hU
  have h₃ : log U ≤ log R + (A+B)*log n := by linarith only [h₁,h₂]
  rcases hstop with hstop|hstop
  · exact (rad_small h hu hstop).mono (radius_cost h hr hu h₃ (by linarith only [hcost,hd,hC]))
  have ht' : ∃ Y : ℕ, U ≤ Y ∧ 4*(mark n:ℝ) ≤ exponent S Y ∧
      log Y ≤ log U + (1+999/1000*C)*log n := by
    rcases hstop with hstop|hstop
    · exact ⟨U,le_rfl,hstop,le_add_of_nonneg_right (by positivity)⟩
    exact child h hu hC hstop ih
  obtain ⟨Y,hy,hT,h₄⟩ := ht'
  have hY := hu.trans hy
  have hbase := (start_degree n h.large h.logs).2.1
  obtain ⟨Z,hz,h₅,he⟩ := up_to_mark h hY hT (hs.mono (hU.trans hy) le_rfl hbase)
  have hZ := hY.trans hz
  have hc : log Z ≤ log R + (A+B+1+999/1000*C+10^26)*log n := by
    linarith only [h₃,h₄,h₅]
  rcases he with small|mix
  · exact (rad_small h hZ small).mono (radius_cost h hr hZ hc (by linarith only [hcost,hd]))
  exact (last S Z hn ⟨h,hZ,hT.trans (exp_mono S h.large hz),mix⟩).mono
    (radius_cost h hr hZ hc (by linarith only [hcost,le_max_right (400:ℝ) D]))

end
end PolyDiam


end

-- PolyVolume
section

/-! # Polynomial volume-to-diameter induction -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {H C D : ℝ} {n₀ : ℕ}

def Volume (H C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    Hexagon.Ready S → ∀ R : ℕ, 1 ≤ R → H*log n ≤ exponent S R →
      Covers S (radius n R C)

theorem all_degrees (last : LastRange D n₀)
    (hH : exp (exp 100000) ≤ H) (hH' : 10^66+(n₀:ℝ) < H)
    (hC : 0 ≤ C)
    (hcost : Hexagon.Start.cost Hexagon.Start.constant+10^28+10^27+max 400 D ≤ C/1000) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Fintype.card V = n → (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ n → ∀ R : ℕ, 1 ≤ R →
        H*log n ≤ exponent S R → Covers S (radius n R C) := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro V _ _ S he hs h9 hn R hr ht
  subst n
  have hu := exp_upper S R hn
  obtain ⟨hL,ha',hb,_,_⟩ := start_size _ H _ hn hH ht hu
  have hge : H ≤ (Fintype.card V:ℝ) :=
    (le_mul_of_one_le_right (by linarith only [hb]) (by linarith only [hL])).trans (ht.trans hu)
  have hbig : 10^16 ≤ Fintype.card V := by
    exact_mod_cast (show (10:ℝ)^16 ≤ Fintype.card V by linarith only [hb,hge])
  have h₀ : n₀ ≤ Fintype.card V :=
    Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hH',hge])
  have hA : (10:ℝ)^66 < H := by linarith only [hH',Nat.cast_nonneg (α:=ℝ) n₀]
  have init : Initial H (Hexagon.Start.cost Hexagon.Start.constant) := Hexagon.Start.initial Hexagon.lemma_two hA Hexagon.Start.constant_ge
  refine induction_step (by norm_num) init (first_range hb) last hC hcost
    ⟨hs,h9,hbig,hL,ha'⟩ h₀ ?_ hr ht
  intro Y P hy hlt hP hy' ht'
  have hh := ih Y.card hlt P (Fintype.card_coe Y) hP hy' hy 1 le_rfl ht'
  simpa only [radius,Nat.cast_one,one_mul] using hh

theorem volume (last : LastRange D n₀) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ Volume H C := by
  let H := max (exp (exp 100000)) (10^66 + (n₀:ℝ) + 1)
  let K := Hexagon.Start.cost Hexagon.Start.constant+10^28+10^27+max 400 D
  have hA := Hexagon.Start.cost_ge Hexagon.Start.constant_ge
  have hK : 0 ≤ K := by unfold K; linarith only [hA,le_max_left (400:ℝ) D]
  have hH : exp (exp 100000) ≤ H := le_max_left _ _
  have hH' : 10^66+(n₀:ℝ) < H := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hC : 0 ≤ 1000*K := by positivity
  refine ⟨H,1000*K,(exp_pos _).trans_le hH,hC,?_⟩
  intro X _ _ S n h R hr ht
  exact all_degrees last hH hH' hC (by unfold K; linarith) n S rfl h.symm h.nine
    (le_trans (by decide) h.degree) R hr ht

end
end PolyDiam


end

-- PolyScale
section

/-! # The initial word ball and bounded degrees -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

open scoped Pointwise

variable {b N : ℕ} {C A : ℝ}

theorem finite_cost (hn : 3 ≤ n) (h : n ≤ N) (hc : 2 * (N.factorial:ℝ) ≤ C) :
    n.factorial ≤ ⌊(n:ℝ)^C⌋₊ := by
  have hl := (positive_logs hn).1
  have hp : 0 ≤ C := by linarith only [hc,Nat.cast_nonneg (α:=ℝ) N.factorial]
  have h₃ : (n.factorial:ℝ) ≤ N.factorial := Nat.cast_le.mpr (Nat.factorial_le h)
  apply Nat.le_floor
  rw [rpow_def_of_pos (show (0:ℝ) < n from Nat.cast_pos.mpr (by omega))]
  linarith only [hc,h₃,hp,le_mul_of_one_le_left hp hl.le,add_one_le_exp (log n*C)]

theorem power_cost (hn : 1 ≤ n) (hc : (b:ℝ) ≤ C) : n^b ≤ ⌊(n:ℝ)^C⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hc

theorem mixed_cost (hn : 1 ≤ n) (hc : (b:ℝ)+A ≤ C) :
    radius n (n^b) A ≤ ⌊(n:ℝ)^C⌋₊ := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply Nat.floor_mono
  rw [Nat.cast_pow, ← Real.rpow_natCast, mul_comm A, ← rpow_def_of_pos hp, ← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hc

set_option exponentiation.threshold 512 in
theorem one_scale {H A C : ℝ} {b j d : ℕ}
    (hshort : ∀ {X : Type} [Fintype X] [DecidableEq X] {T : Finset (Perm X)},
      Hexagon.Ready T → ∀ {R : ℕ}, 1 ≤ R → Hexagon.Small T R →
        Diameter.Covers T (R*(Fintype.card X)^400))
    (hp : 0 < H) (hv : Volume H A) (ho : LargeOrder (2*H+2) j d)
    (hb : BoundedOrder H b d)
    (c₁ : ((b*40:ℕ):ℝ) ≤ C) (c₂ : (b:ℝ)+A ≤ C)
    (c₃ : ((b+j+400:ℕ):ℝ) ≤ C) (c₄ : ((b+j:ℕ):ℝ)+A ≤ C)
    {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (h : Hexagon.Ready S) (hd : d ≤ Fintype.card V)
    (hx : 2*H+3 ≤ log (Fintype.card V)) :
    Covers S ⌊(Fintype.card V:ℝ)^C⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ n := (by decide : 1 ≤ 10^16).trans h.degree
  have hr : 1 ≤ n^b := one_le_pow₀ hn
  by_cases cover : Covers S ((n^b)^40)
  · rw [← pow_mul] at cover
    exact cover.mono (power_cost hn c₁)
  by_cases bound : ∀ g ∈ ball S (n^b), orderOf g ≤ n^2
  · have hm : H * log n ≤ exponent S (n^b) := by
      apply (le_div_iff₀ (show 0 < log n by linarith only [show 100000000 ≤ log n from h.large])).mpr
      rw [mul_assoc,← sq]
      exact hb S hd h cover bound
    exact (hv S h _ hr hm).mono (mixed_cost hn c₂)
  push Not at bound
  obtain ⟨g,hg,hl⟩ := bound
  have result : Small S (n^b*n^j) ∨ Routes S ⌈(2*H+2)*log n⌉₊ (n^b*n^j) :=
    ho S hd h _ hr g hg hl
  rw [← pow_add] at result
  have hR : 1 ≤ n^(b+j) := one_le_pow₀ hn
  rcases result with small|routes
  · have hh : Covers S (n^(b+j)*n^400) := hshort h hR small
    rw [← pow_add] at hh
    exact hh.mono (power_cost hn c₃)
  · have hm := routes_give_volume rfl h hp hx routes
    exact (hv S h _ hR hm).mono (mixed_cost hn c₄)

def AltBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      Covers (S ∪ S⁻¹) ⌊(Fintype.card V:ℝ)^C⌋₊

theorem diameter_of_inputs {H A : ℝ} {b j d₂ d₃ : ℕ}
    (hshort : ∀ {X : Type} [Fintype X] [DecidableEq X] {T : Finset (Perm X)},
      Hexagon.Ready T → ∀ {R : ℕ}, 1 ≤ R → Hexagon.Small T R →
        Diameter.Covers T (R*(Fintype.card X)^400))
    (hp : 0 < H) (hv : Volume H A) (ho : LargeOrder (2*H+2) j d₂)
    (hb : BoundedOrder H b d₃) : AltBound := by
  let d := max d₂ d₃
  let N := max (max d (10^16)) ⌈exp (max 100000000 (2*H+3))⌉₊
  let C := max (2*(N.factorial:ℝ))
    (max ((b*40:ℕ):ℝ) (max ((b:ℝ)+A) (max ((b+j+400:ℕ):ℝ) (((b+j:ℕ):ℝ)+A))))
  have hC : 2*(N.factorial:ℝ) ≤ C := le_max_left _ _
  have hC' : 0 < C :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos N))) hC
  refine ⟨C,hC',?_⟩
  intro V _ _ hn S hS
  by_cases hn' : N ≤ Fintype.card V
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn'
    obtain ⟨hd,hbig⟩ := max_le_iff.mp h₁
    have hr := (le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < Fintype.card V) :
      (0:ℝ) < Fintype.card V)).mpr (Nat.ceil_le.mp h₂)
    obtain ⟨hL,hx⟩ := max_le_iff.mp hr
    obtain ⟨T,hT,hs,hfew,hgen,h9⟩ := generate (by omega) hS
    have h : Hexagon.Ready T := ⟨hs,hgen,hfew,h9,hbig,hL⟩
    have hcost : max ((b*40:ℕ):ℝ) (max ((b:ℝ)+A)
        (max ((b+j+400:ℕ):ℝ) (((b+j:ℕ):ℝ)+A))) ≤ C := le_max_right _ _
    obtain ⟨c₁,c₂,c₃,c₄⟩ : ((b*40:ℕ):ℝ) ≤ C ∧ (b:ℝ)+A ≤ C ∧
        ((b+j+400:ℕ):ℝ) ≤ C ∧ ((b+j:ℕ):ℝ)+A ≤ C := by
      simpa only [max_le_iff] using hcost
    apply Covers.subset (S := T) _ hT
    refine one_scale (d:=d) hshort hp hv ?_ ?_ c₁ c₂ c₃ c₄ h hd hx
    · intro X _ _ P n hdn
      exact ho P ((le_max_left _ _).trans hdn)
    · intro X _ _ P n hdn
      exact hb P ((le_max_right _ _).trans hdn)
  · intro g hg
    exact ball_mono (finite_cost hn (le_of_not_ge hn') hC) (factorial_bound hS hg)


def InitialBalls : Prop :=
  ∀ H : ℝ, 0 < H → ∃ b d : ℕ, 1 ≤ b ∧ BoundedOrder H b d

theorem alternating {n₀ : ℕ} {D : ℝ} (hb : InitialBalls) (hl : LastRange D n₀) : AltBound := by
  obtain ⟨H,A,hH,_,hv⟩ := volume hl
  obtain ⟨b,d,_,hb⟩ := hb H hH
  obtain ⟨j,d',ho⟩ := HexOrder.large_order (by linarith only [hH] : 0 < 2*H+2)
  exact diameter_of_inputs (by
    intro X _ _ T h R hr hs
    exact Hexagon.small_covers h hr hs) hH hv ho hb

end
end PolyDiam


end

-- PolyAuxRadius
section

/-! # Choosing an auxiliary radius by summing the increments -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r a : ℝ}

lemma ball_increment (h : Frame S)
    (hg : ((ball S R).card:ℝ) * (Fintype.card V:ℝ)^a ≤ ((ball S W).card:ℝ)) :
    exponent S R + a ≤ exponent S W := by
  have h₁ : 0 < ((ball S R).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_mem S R⟩)
  have h₂ : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  have hh := log_le_log (mul_pos h₁ (rpow_pos_of_pos h₂ a)) hg
  rw [log_mul h₁.ne' (by positivity),log_rpow h₂] at hh
  unfold exponent
  rw [le_div_iff₀ h.pos,add_mul,div_mul_cancel₀ _ h.pos.ne']
  exact hh

lemma radii_aux (hr : (10:ℝ)^20 ≤ r) :
    1 + ⌈r^10⌉₊*11 ≤ ⌊r^20⌋₊ ∧ r*(4*r^8) ≤ (⌈r^10⌉₊:ℝ) ∧
    ⌊r^20⌋₊ ≤ ⌈r^40⌉₊ := by
  have hr' : 1 ≤ r := by linarith only [hr]
  have h₁ : r ≤ r^10 := by simpa using pow_le_pow_right₀ hr' (by decide : 1 ≤ 10)
  refine ⟨Nat.le_floor ?_,le_trans ?_ (Nat.le_ceil (r^10)),?_⟩
  · push_cast
    rw [show r^20 = (r^10)^2 by ring]
    nlinarith only [hr,h₁,Nat.ceil_lt_add_one (by positivity : 0 ≤ r^10)]
  · rw [show r*(4*r^8) = 4*r^9 by ring, pow_succ r 9]
    rw [mul_comm (r^9)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity)
  · exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ r^20)).trans
      ((pow_le_pow_right₀ hr' (by decide : 20 ≤ 40)).trans (Nat.le_ceil _)))

theorem select_radius (h : Frame S) (hp : 0 ≤ exponent S W) (hr : (10:ℝ)^20 ≤ r) :
    r * exponent S W ≤ exponent S (⌈r^40⌉₊ * W) ∨
    ∃ R, W ≤ R ∧ (R:ℝ) ≤ r^20*W ∧
      ((ball S (R+11*W)).card:ℝ) ≤
        ((ball S R).card:ℝ) * (Fintype.card V:ℝ)^(exponent S W / (4*r^8)) := by
  apply or_iff_not_imp_right.mpr
  intro he
  push Not at he
  have hr' : 0 < r := by linarith only [hr]
  obtain ⟨h₁,h₂,h₃⟩ := radii_aux hr
  let a := exponent S W / (4*r^8)
  let B (l : ℕ) := (1+l*11)*W
  have hl (l : ℕ) (hm : l ≤ ⌈r^10⌉₊) : B l ≤ ⌊r^20⌋₊ * W :=
    Nat.mul_le_mul_right _ (le_trans (by omega) h₁)
  have hh (l : ℕ) (hm : l ≤ ⌈r^10⌉₊) :
      exponent S W + l*a ≤ exponent S (B l) := by
    induction l with
    | zero => simp [B]
    | succ l ih =>
      have hm' := Nat.le_of_succ_le hm
      have hR : (B l:ℝ) ≤ r^20*W := by
        have hh := Nat.cast_le (α:=ℝ) |>.mpr (hl l hm')
        rw [Nat.cast_mul ⌊r^20⌋₊ W] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ r^20)) (Nat.cast_nonneg (α:=ℝ) W))
      have hW : W ≤ B l := Nat.le_mul_of_pos_left _ (by omega)
      have hl' := ball_increment h (he _ hW hR).le
      change exponent S (B l) + a ≤ exponent S (B l + 11*W) at hl'
      rw [show B (l+1) = B l + 11*W by unfold B; ring,Nat.cast_succ]
      linarith only [ih hm',hl']
  have hz := (hh _ le_rfl).trans (exp_mono S h.large
    ((hl _ le_rfl).trans (Nat.mul_le_mul_right W h₃)))
  refine le_trans ?_ hz
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a by unfold a; positivity)
  rw [show r*(4*r^8)*a = r * exponent S W by unfold a; field_simp] at h₄
  exact h₄.trans (le_add_of_nonneg_left hp)

end
end PolyDiam


end
