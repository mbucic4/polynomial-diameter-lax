import Lax998107Proofs.DiameterBatch011

namespace Lax998107Proofs

-- Bonus.lean
section

/-!
# Paying for a recursive call by passing a threshold

The two jumps are disjoint increments of one bounded function. A small
child needs only the first increment. A larger child takes the parent
past the second threshold, even if it began in the middle range.
-/

namespace Sixteen
open Real

noncomputable def bonus (n : ℕ) (A T : ℝ) : ℝ :=
  let L := Real.log n
  (if T < 4*(⌈L^4⌉₊:ℝ) then 0 else
    if T < (n:ℝ)^((1:ℝ)/10000) then 25/100000 else 9996/10000) * A * L * Real.log L

private lemma rates (a b T U : ℝ) (hu : T ≤ U) :
    let r := fun z : ℝ => if z < a then (0:ℝ) else if z < b then 25/100000 else 9996/10000
    0 ≤ r T ∧ r T ≤ 9996/10000 ∧ r T ≤ r U := by
  dsimp only
  split_ifs <;> norm_num <;> linarith

theorem bonus_bounds (n : ℕ) (A T U : ℝ) (hL : 100000000 ≤ Real.log n)
    (ha : 10^40 ≤ A) (hu : T ≤ U) :
    let L := Real.log n
    0 ≤ bonus n A T ∧ bonus n A T ≤ (9996/10000)*A*L*Real.log L ∧
      bonus n A T ≤ bonus n A U := by
  intro L
  change 100000000 ≤ L at hL
  have ha0 : 0 ≤ A := by linarith only [ha]
  have hl : 0 ≤ L := by linarith only [hL]
  have hll : 0 ≤ log L := log_nonneg (by linarith only [hL])
  have mono {x y : ℝ} (h : x ≤ y) : x*A*L*log L ≤ y*A*L*log L :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha0) hl) hll
  obtain ⟨hr,hr',hr''⟩ := rates (4*(⌈L^4⌉₊:ℝ)) ((n:ℝ)^((1:ℝ)/10000)) T U hu
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hr ha0) hl) hll,mono hr',mono hr''⟩


theorem bonus_jump (n N B : ℕ) (A T : ℝ) (hL : 100000000 ≤ Real.log n)
    (ha : 10^40 ≤ A) (ht : T < (n:ℝ)^((1:ℝ)/10000)) (hn : 9 ≤ N)
    (hN : 19*Real.log (Real.log n) ≤ Real.log N)
    (hcap : Real.log N ≤ 999/1000 * Real.log n)
    (hm : 4*(⌈Real.log n^4⌉₊:ℝ) ≤ T → (9/10:ℝ)*Real.log n ≤ Real.log N)
    (hc : N.factorial ≤ 2*B) :
    let L := Real.log n
    let U := Real.log B / L
    T < U ∧ A * Real.log N * Real.log (Real.log N) + 300*Real.log L ≤
      bonus n A U - bonus n A T := by
  intro L U
  obtain ⟨hfirst,hjump⟩ := jump n N B hL hn hN hc
  obtain ⟨hbig,hsmall⟩ := child_cost n N hL hn hcap
  change 4*(⌈L^4⌉₊:ℝ) ≤ U at hfirst
  change (2/10000:ℝ)*L ≤ log N → (n:ℝ)^((1:ℝ)/10000) ≤ U at hjump
  change log N * log (log N) ≤ (999/1000)*L*log L at hbig
  change log N ≤ 2/10000 * L → log N * log (log N) ≤ 2/10000 * L*log L at hsmall
  change 4*(⌈L^4⌉₊:ℝ) ≤ T → (9/10:ℝ)*L ≤ log N at hm
  change 100000000 ≤ L at hL
  have ha0 : 0 ≤ A := by linarith only [ha]
  have hl : 0 ≤ L := by linarith only [hL]
  have hll : 0 ≤ log L := log_nonneg (by linarith only [hL])
  have hcost : 300*log L ≤ (1/100000:ℝ)*A*L*log L := by
    apply mul_le_mul_of_nonneg_right _ hll
    have h := mul_le_mul ha hL (by norm_num) ha0
    linarith only [h]
  have hnn : 0 ≤ A*L*log L := mul_nonneg (mul_nonneg ha0 hl) hll
  have hbonus (t : ℝ) : bonus n A t =
      (if t < 4*(⌈L^4⌉₊:ℝ) then 0 else
        if t < (n:ℝ)^((1:ℝ)/10000) then 25/100000 else 9996/10000) * A * L * log L := rfl
  by_cases hU : U < (n:ℝ)^((1:ℝ)/10000)
  · have hN' : log N < (2/10000:ℝ)*L := lt_of_not_ge fun h => (hjump h).not_gt hU
    have hT : T < 4*(⌈L^4⌉₊:ℝ) := by
      by_contra! h
      linarith only [hm h,hL,hN']
    have h₁ : bonus n A T = 0 := by
      rw [hbonus,if_pos hT,zero_mul,zero_mul,zero_mul]
    have h₂ : bonus n A U = 25/100000*A*L*log L := by
      rw [hbonus,if_neg hfirst.not_gt,if_pos hU]
    refine ⟨hT.trans_le hfirst,?_⟩
    rw [h₁,h₂]
    linarith only [mul_le_mul_of_nonneg_left (hsmall hN'.le) ha0,hcost,hnn]
  · have h₁ : bonus n A T ≤ 25/100000*A*L*log L := by
      by_cases h : T < 4*(⌈L^4⌉₊:ℝ)
      · rw [hbonus,if_pos h,zero_mul,zero_mul,zero_mul]
        positivity
      · rw [hbonus,if_neg h,if_pos ht]
    have h₂ : bonus n A U = 9996/10000*A*L*log L := by
      rw [hbonus,if_neg hfirst.not_gt,if_neg hU]
    refine ⟨ht.trans_le (le_of_not_gt hU),?_⟩
    rw [h₂]
    linarith only [mul_le_mul_of_nonneg_left hbig ha0,hcost,hnn,h₁]

end Sixteen



end

-- Budget.lean
section

/-! # The logarithmic budget for a recursive call -/

namespace Sixteen

noncomputable def allowance (n : ℕ) (A C T d : ℝ) : ℝ :=
  let L := Real.log n
  C*L*Real.log L + fuel L T d + bonus n A T

/-- Even at the largest value of the bonus, the budget leaves room for
the final radius increase and a second copy of the initial cost. -/
theorem allowance_bounds (n : ℕ) (A C T d : ℝ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) (ha : 10^40 ≤ A) (hc : 0 ≤ C)
    (hac : 10000*C ≤ A) (ht : 1 ≤ Real.log T) (hpos : 0 < T) (hu : T ≤ n)
    (hd : 1 ≤ d) (he : d ≤ n) :
    let L := Real.log n
    C*L*Real.log L ≤ allowance n A C T d ∧
      allowance n A C T d + 200*Real.log L + C*L*Real.log L ≤ A*L*Real.log L := by
  intro L
  obtain ⟨hf₀,hf⟩ := fuel_bounds n T d hL ht hpos hu hd he
  obtain ⟨hb₀,hb,_⟩ := bonus_bounds n A T T hL ha le_rfl
  change 100000000 ≤ L at hL
  change 100000 ≤ Real.log L at hll
  have hl₀ : 0 ≤ L := by linarith only [hL]
  have hll₀ : 0 ≤ Real.log L := by linarith only [hll]
  have hrate : 3*C + 10^32 + 9996/10000*A + 200 ≤ A := by linarith only [ha,hac]
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hl₀) hll₀
  have hcost : 200*Real.log L ≤ 200*L*Real.log L :=
    mul_le_mul_of_nonneg_right (by linarith only [hL]) hll₀
  have hc₀ : 0 ≤ C*L*Real.log L := mul_nonneg (mul_nonneg hc hl₀) hll₀
  change 0 ≤ fuel L T d at hf₀
  change fuel L T d ≤ 10^32*L*Real.log L at hf
  change bonus n A T ≤ 9996/10000*A*L*Real.log L at hb
  change C*L*Real.log L ≤ C*L*Real.log L + fuel L T d + bonus n A T ∧
    C*L*Real.log L + fuel L T d + bonus n A T + 200*Real.log L + C*L*Real.log L ≤ _
  exact ⟨(le_add_of_nonneg_right hf₀).trans (le_add_of_nonneg_right hb₀),
    by linarith only [hmain,hcost,hc₀,hf,hb]⟩

/-- Convert the logarithmic estimate back to an integral word radius. -/
theorem log_radius (n X R : ℕ) (A : ℝ) (hx : 1 ≤ X) (hr : 1 ≤ R)
    (h : Real.log X ≤ Real.log R + A * Real.log n * Real.log (Real.log n)) :
    X ≤ ⌊(R : ℝ) * Real.exp (A * Real.log n * Real.log (Real.log n))⌋₊ := by
  have hp : 0 < (X : ℝ) := Nat.cast_pos.mpr hx
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hb := Real.exp_le_exp.mpr h
  rw [Real.exp_log hp, Real.exp_add, Real.exp_log hR] at hb
  exact Nat.le_floor hb

end Sixteen


end

-- ChildStep.lean
section

/-! # Lifting a diameter bound from a smaller permutation action -/

namespace Sixteen
open WordBall Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def Target (S : Finset (Equiv.Perm V)) (R : ℕ) (A : ℝ) : Prop :=
  ∃ X : ℕ, 1 ≤ X ∧
    Real.log X ≤ Real.log R + A * Real.log (Fintype.card V) * Real.log (Real.log (Fintype.card V)) ∧
    ∀ g ∈ alternatingGroup V, g ∈ ball S X

theorem child_step {S : Finset (Equiv.Perm V)} {W : ℕ} {A H lo : ℝ}
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hA : 10^40 ≤ A) (hW : 1 ≤ W)
    (ht : exponent S W < (Fintype.card V : ℝ)^((1 : ℝ)/10000))
    (hl : 19*Real.log (Real.log (Fintype.card V)) ≤ lo)
    (hm : 4*(⌈Real.log (Fintype.card V)^4⌉₊ : ℝ) ≤ exponent S W →
      9/10 * Real.log (Fintype.card V) ≤ lo)
    (hc : Child S (rad W (Real.log (Fintype.card V)) 40) H lo)
    (ih : ∀ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)),
      9 ≤ Y.card → Y.card < Fintype.card V → (∀ g ∈ P, g⁻¹ ∈ P) → Nine P →
      H * Real.log Y.card ≤ exponent P 1 → Target P 1 A) :
    ∃ X : ℕ, W < X ∧ Real.log X ≤ Real.log W +
      (bonus (Fintype.card V) A (exponent S X) - bonus (Fintype.card V) A (exponent S W)) := by
  obtain ⟨Y,P,hY,hsm,hlo,hcap,hs,hn,he,hcount⟩ := hc
  obtain ⟨R,hR,hcost,hcover⟩ := ih Y P hY hsm hs hn he
  rw [Nat.cast_one, Real.log_one, zero_add, Fintype.card_coe] at hcost
  let L := Real.log (Fintype.card V)
  let U := rad W L 40
  have hU : 1 ≤ U := hW.trans (rad_base W 40 hL)
  obtain ⟨hjump,hpay⟩ := bonus_jump _ Y.card _ A _ hL hA ht hY (hl.trans hlo) hcap
    (fun h => (hm h).trans hlo) (hcount R hcover)
  refine ⟨2*U*R,lt_of_not_ge fun h => hjump.not_ge (exp_mono S hL h),?_⟩
  refine le_trans ?_ (add_le_add le_rfl hpay)
  have hU' : 0 < (U : ℝ) := Nat.cast_pos.mpr hU
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hrad : Real.log U ≤ Real.log W + 200 * Real.log L := rad_cost W 40 L hW (by decide) hL
  have htwo : Real.log 2 ≤ Real.log L :=
    Real.log_le_log (by norm_num) (by change 100000000 ≤ L at hL; linarith only [hL])
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) hR'.ne',
    Real.log_mul (by norm_num) hU'.ne']
  linarith only [hcost,hrad,htwo,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end Sixteen


end

-- PaidStep.lean
section

/-! Replacing the step count by a bound on the logarithm of the radius. -/
namespace Sixteen
open WordBall Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W D : ℕ} {H A C : ℝ}

theorem paid_step (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : 9 ≤ Fintype.card V)
    (hH : Real.exp (Real.exp 100000) ≤ H) (hA : 10^40 ≤ A)
    (hW : 1 ≤ W) (hT : H*Real.log (Fintype.card V) ≤ exponent S W)
    (h : NoSmall S (rad W (Real.log (Fintype.card V)) 100))
    (hd1 : 1 ≤ D) (hD : (100/alpha)*Real.log (Fintype.card V) ≤ D)
    (hd : D ≤ Fintype.card V) (hr : Ready S W D)
    (ih : ∀ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)), 9 ≤ Y.card →
      Y.card < Fintype.card V → (∀ g ∈ P, g⁻¹ ∈ P) → Nine P →
      H * Real.log Y.card ≤ exponent P 1 → Target P 1 A) :
    let n := Fintype.card V
    ∃ X e : ℕ, W < X ∧ D ≤ e ∧ e ≤ n ∧ Ready S X e ∧
      Real.log X ≤ Real.log W + (allowance n A C (exponent S X) e -
        allowance n A C (exponent S W) D) := by
  intro n
  let L := Real.log n
  let T := exponent S W
  let R := rad W L 100
  obtain ⟨hL,hll,hH',ht,hpos⟩ := start_size n H T hn hH hT (exp_upper S W hn)
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast hd1
  have hR : W < R := by
    have hw : 2*W ≤ R := by
      simpa only [R,L,rad,pow_zero,mul_one] using
        rad_factor W hL (by decide : 2 ≤ 100000000) (by decide : 0 < 100)
    omega
  have hcost : Real.log R ≤ Real.log W + 300*Real.log L := by
    have hl : 100000 ≤ Real.log L := hll
    have hr' : Real.log R ≤ Real.log W + 200*Real.log L :=
      rad_cost W 100 L hW le_rfl hL
    linarith only [hl,hr']
  have pay {X e : ℕ} (hx : W < X) (_he : D ≤ e)
      (hc : Real.log X ≤ Real.log W + (fuel L (exponent S X) e - fuel L T D)) :
      Real.log X ≤ Real.log W + (allowance n A C (exponent S X) e - allowance n A C T D) := by
    have hm := (bonus_bounds n A T (exponent S X) hL hA (exp_mono S hL hx.le)).2.2
    unfold allowance
    dsimp only
    unfold L at hc
    linarith only [hc,hm]
  have hu := exp_mono S hL hR.le
  obtain ⟨_,_,gain,slow,_⟩ := fuel_gains n T _ D D hL ht hpos hu (exp_upper S R hn) hd' le_rfl
  have hready := hr.mono hR.le le_rfl hd
  rcases growth_step hs hL hll hH' hT h hD hd hr with
    ⟨e,he,hen,helog,heR⟩ | hfast | ⟨ht',hslow⟩ | hmid | ⟨ht',lo,hlo,hm,hc⟩
  · have hg := (fuel_gains n T _ D e hL ht hpos hu (exp_upper S R hn) hd'
      (Nat.cast_le.mpr he.le)).2.1 helog
    exact ⟨R,e,hR,he.le,hen,heR,pay hR he.le (hcost.trans (add_le_add_right hg _))⟩
  · exact ⟨R,D,hR,le_rfl,hd,hready,pay hR le_rfl
      (hcost.trans (add_le_add_right (gain hfast) _))⟩
  · exact ⟨R,D,hR,le_rfl,hd,hready,pay hR le_rfl
      (hcost.trans (add_le_add_right (slow ht' hslow) _))⟩
  · have hx : W < 4000000*W := by omega
    have hg := (fuel_gains n T _ D D hL ht hpos (exp_mono S hL hx.le)
      (exp_upper S _ hn) hd' le_rfl).2.2.2.2 hmid
    exact ⟨_,D,hx,le_rfl,hd,hr.mono hx.le le_rfl hd,pay hx le_rfl
      ((constant_cost W hW).trans (add_le_add_right hg _))⟩
  · obtain ⟨X,hx,hc'⟩ := child_step hL hA hW ht' hlo hm hc ih
    have hg := (fuel_gains n T _ D D hL ht hpos (exp_mono S hL hx.le)
      (exp_upper S X hn) hd' le_rfl).1
    refine ⟨X,D,hx,le_rfl,hd,hr.mono hx.le le_rfl hd,?_⟩
    unfold allowance
    dsimp only
    unfold T n at hg
    unfold n
    linarith only [hc',hg]

end Sixteen

end

-- GrowthIteration.lean
section

/-!
# Iteration by a maximal admissible radius

The invariant bounds the logarithm of the radius in terms of the *current*
ball and the tuple length of the law retained there. The bound is uniform
even if several applications of Proposition 9 intervene between growth steps.
-/
namespace Sixteen
open WordBall Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The initial law needed before the growth argument can start. -/
def Start (S : Finset (Equiv.Perm V)) (R : ℕ) (C : ℝ) : Prop :=
  let L := Real.log (Fintype.card V)
  ∃ W D : ℕ, R ≤ W ∧ Real.log W ≤ Real.log R + C*L*Real.log L ∧
    1 ≤ D ∧ (100/alpha)*L ≤ D ∧ D ≤ Fintype.card V ∧ Ready S W D

def Admissible (S : Finset (Equiv.Perm V)) (R : ℕ) (A C : ℝ) (W : ℕ) : Prop :=
  let n := Fintype.card V
  R ≤ W ∧ ∃ D : ℕ, 1 ≤ D ∧ (100/alpha)*Real.log n ≤ D ∧ D ≤ n ∧ Ready S W D ∧
    Real.log W ≤ Real.log R + allowance n A C (exponent S W) D

variable {S : Finset (Equiv.Perm V)} {R : ℕ} {A C H : ℝ}

/-- A bounded predicate on natural numbers has a last witness. -/
private theorem last_witness (P : ℕ → Prop) (B : ℕ)
    (h : ∃ x, P x) (hub : ∀ x, P x → x ≤ B) :
    ∃ x, P x ∧ ∀ y, P y → y ≤ x := by
  classical
  let s := (range (B+1)).filter P
  have hm (x : ℕ) (hx : P x) : x ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hub x hx)),hx⟩
  obtain ⟨w,hw⟩ := h
  obtain ⟨x,hx,hmax⟩ := s.exists_max_image id ⟨w,hm w hw⟩
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => hmax y (hm y hy)⟩

/-- With the initial law and the induction hypothesis, growth forces a
nonidentity element moving at most 51 percent of the points. There is still
room for the final increase of the radius. -/
theorem small_after_growth (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : 9 ≤ Fintype.card V) (hr : 1 ≤ R)
    (hH : Real.exp (Real.exp 100000) ≤ H) (hA : 10^40 ≤ A)
    (hc : 0 ≤ C) (hac : 10000*C ≤ A)
    (hT : H*Real.log (Fintype.card V) ≤ exponent S R)
    (hstart : Start S R C)
    (ih : ∀ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)), 9 ≤ Y.card →
      Y.card < Fintype.card V → (∀ g ∈ P, g⁻¹ ∈ P) → Nine P →
      H * Real.log Y.card ≤ exponent P 1 → Target P 1 A) :
    let L := Real.log (Fintype.card V)
    ∃ X : ℕ, 1 ≤ X ∧ Real.log X + C*L*Real.log L ≤ Real.log R + A*L*Real.log L ∧
      ¬ NoSmall S X := by
  intro L
  let n := Fintype.card V
  obtain ⟨hL,hll,_,_,_⟩ := start_size n H _ hn hH hT (exp_upper S R hn)
  have ht (W : ℕ) (hw : R ≤ W) : H * Real.log n ≤ exponent S W :=
    hT.trans (exp_mono S hL hw)
  have bounds (W D : ℕ) (hw : R ≤ W) (hd1 : 1 ≤ D) (hd : D ≤ n) :
      C*L*Real.log L ≤ allowance n A C (exponent S W) D ∧
      allowance n A C (exponent S W) D + 200*Real.log L + C*L*Real.log L ≤ A*L*Real.log L := by
    have hu := exp_upper S W hn
    obtain ⟨_,_,_,hlog,hpos⟩ := start_size n H _ hn hH (ht W hw) hu
    exact allowance_bounds n A C _ D hL hll hA hc hac hlog hpos hu
      (by exact_mod_cast hd1) (Nat.cast_le.mpr hd)
  have hinit : ∃ w, Admissible S R A C w := by
    obtain ⟨w,d,hw,hcost,h1,h2,h3,h4⟩ := hstart
    exact ⟨w,hw,d,h1,h2,h3,h4,hcost.trans (add_le_add_right (bounds w d hw h1 h3).1 _)⟩
  have hub (w : ℕ) (hw : Admissible S R A C w) :
      w ≤ ⌊(R:ℝ)*Real.exp (A*L*Real.log L)⌋₊ := by
    obtain ⟨hw,d,h1,_,h3,_,hcost⟩ := hw
    have hp := (bounds w d hw h1 h3).2
    have h₁ : 0 ≤ L := by change 100000000 ≤ L at hL; linarith only [hL]
    have h₂ : 0 ≤ Real.log L := by change 100000 ≤ Real.log L at hll; linarith only [hll]
    apply log_radius n w R A (hr.trans hw) hr
    change Real.log w ≤ Real.log R + allowance n A C (exponent S w) d at hcost
    change Real.log w ≤ Real.log R + A*L*Real.log L
    linarith only [hp,hcost,h₂,mul_nonneg (mul_nonneg hc h₁) h₂]
  obtain ⟨W,⟨hw,D,h1,h2,h3,h4,hcost⟩,hmax⟩ := last_witness _ _ hinit hub
  have hW := hr.trans hw
  refine ⟨rad W L 100,hW.trans (rad_base W 100 hL),?_,?_⟩
  · have hp := (bounds W D hw h1 h3).2
    have hrad := rad_cost W 100 L hW le_rfl hL
    change Real.log W ≤ Real.log R + allowance n A C (exponent S W) D at hcost
    linarith only [hp,hcost,hrad]
  · intro h
    obtain ⟨X,e,hx,he,hen,heR,hpay⟩ :=
      paid_step (C:=C) hs hn hH hA hW (ht W hw) h h1 h2 h3 h4 ih
    refine hx.not_ge (hmax X ⟨hw.trans hx.le,e,h1.trans he,h2.trans (Nat.cast_le.mpr he),
      hen,heR,?_⟩)
    linarith only [hpay,hcost]

end
end Sixteen

end

-- DegreeInduction.lean
section

/-! Strong induction on the degree, allowing the initial mixing argument
itself to end by producing a small-support word. -/
namespace Sixteen
open Finset WordBall
universe u

def Entry {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
    (R : ℕ) (C : ℝ) : Prop :=
  Start S R C ∨ ∃ W : ℕ, 1 ≤ W ∧
    Real.log W ≤ Real.log R + C*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)) ∧
    ¬ NoSmall S W

/-- The induction uses the same two inputs for the original action and
all smaller actions returned by Lemma 14. -/
theorem induction_on_degree {H A C : ℝ}
    (hH : Real.exp (Real.exp 100000) ≤ H) (hA : 10^40 ≤ A)
    (hc : 0 ≤ C) (hac : 10000*C ≤ A)
    (entry : ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
      (R : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ R →
        H * Real.log (Fintype.card V) ≤ exponent S R → Entry S R C)
    (finish : ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
      (R W : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ W →
        H * Real.log (Fintype.card V) ≤ exponent S R → ¬ NoSmall S W → Target S W C)
    {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)) (R : ℕ)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 9 ≤ Fintype.card V) (hr : 1 ≤ R)
    (ht : H * Real.log (Fintype.card V) ≤ exponent S R) : Target S R A := by
  suffices aux : ∀ n : ℕ, ∀ {E : Type u} [Fintype E] [DecidableEq E]
      (P : Finset (Equiv.Perm E)) (r : ℕ), Fintype.card E = n →
      (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → 9 ≤ Fintype.card E → 1 ≤ r →
      H * Real.log (Fintype.card E) ≤ exponent P r → Target P r A from
    aux _ S R rfl hs h9 hn hr ht
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro E _ _ P r he hp htrans hn' hr' ht'
  subst n
  let L := Real.log (Fintype.card E)
  have child (Y : Finset E) (Q : Finset (Equiv.Perm ↥Y))
      (hy : 9 ≤ Y.card) (hlt : Y.card < Fintype.card E)
      (hq : ∀ g ∈ Q, g⁻¹ ∈ Q) (hq9 : Nine Q)
      (htq : H * Real.log Y.card ≤ exponent Q 1) : Target Q 1 A := by
    apply ih Y.card hlt Q 1 (Fintype.card_coe Y) hq hq9 _ le_rfl
    · simpa only [Fintype.card_coe] using htq
    · simpa only [Fintype.card_coe] using hy
  have small : ∃ W : ℕ, 1 ≤ W ∧ Real.log W + C*L*Real.log L ≤
      Real.log r + A*L*Real.log L ∧ ¬ NoSmall P W := by
    rcases entry P r hp htrans hn' hr' ht' with hstart | ⟨W,hw,hcost,hm⟩
    · exact small_after_growth hp hn' hr' hH hA hc hac ht' hstart child
    · refine ⟨W,hw,?_,hm⟩
      obtain ⟨hl,hll,_,_,_⟩ := start_size _ H _ hn' hH ht' (exp_upper P r hn')
      have hl' : 0 ≤ L := by unfold L; linarith only [hl]
      have hll' : 0 ≤ Real.log L := by unfold L; linarith only [hll]
      have hcap := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hc,hac] : 2*C ≤ A) hl') hll'
      change Real.log W ≤ Real.log r + C*L*Real.log L at hcost
      linarith only [hcost,hcap]
  obtain ⟨W,hw,hcost,hm⟩ := small
  obtain ⟨X,hx,hlog,hfull⟩ := finish P r W hp htrans hn' hw ht' hm
  exact ⟨X,hx,hlog.trans hcost,hfull⟩

end Sixteen

end

-- BootstrapNums.lean
section

/-! # The size and cost of the initial mixing step -/

namespace Sixteen
open WordBall Real

theorem start_degree (n : ℕ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) :
    let L := Real.log n
    let D := ⌈(100/alpha)*L⌉₊
    6 ≤ D ∧ D ≤ n ∧ (D:ℝ) ≤ L^3 ∧ (D:ℝ) ≤ 10^21*L := by
  intro L D
  change 100000000 ≤ L at hL
  change 100000 ≤ log L at hll
  have hn : 0 < (n:ℝ) := by
    have hl : 0 < log n := by change 0 < L; linarith only [hL]
    by_contra! hh
    exact hl.not_ge (log_nonpos (Nat.cast_nonneg n) (hh.trans zero_le_one))
  have hL0 : 0 < L := by linarith only [hL]
  have hbig : (10:ℝ)^21 ≤ L := calc
    _ ≤ (1000:ℝ)^10 := by norm_num
    _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
    _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL0).mp hll
  have ha : (100/alpha:ℝ) = 10^19 := by norm_num [alpha,eta]
  have hl : (100/alpha)*L ≤ (D:ℝ) := Nat.le_ceil _
  have hu : (D:ℝ) < (100/alpha)*L+1 := Nat.ceil_lt_add_one (by rw [ha]; positivity)
  rw [ha] at hl hu
  have hD : (D:ℝ) ≤ 10^21*L := by linarith only [hu,hL]
  have hD3 : (D:ℝ) ≤ L^3 := calc
    _ ≤ 10^21*L := hD
    _ ≤ L*L := mul_le_mul_of_nonneg_right hbig hL0.le
    _ = L^2 := (sq _).symm
    _ ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  refine ⟨?_,?_,hD3,hD⟩
  · exact_mod_cast (show (6:ℝ) ≤ D by linarith only [hl,hL])
  · have hlog := log_le_sub_one_of_pos (show 0 < L/4 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hlog
    apply (Nat.cast_le (α := ℝ)).mp
    refine hD3.trans ((log_le_log_iff (by positivity) hn).mp ?_)
    rw [log_pow,Nat.cast_ofNat]
    change 3*log L ≤ L
    linarith only [hlog,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]


theorem start_cost (n R W k : ℕ) (M : ℝ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) (hr : 1 ≤ R) (hw : R ≤ W)
    (hm : 0 ≤ M) (hk : 6 ≤ k) (hk' : k ≤ n) (hu : (k:ℝ) ≤ 10^21*Real.log n)
    (hcost : Real.log W ≤ Real.log R + M*Real.log n + 600*(k:ℝ)*Real.log (Real.log n)) :
    let L := Real.log n
    Real.log (100*k*W:ℕ) ≤ Real.log R + (M+10^25)*L*Real.log L := by
  intro L
  change 100000000 ≤ L at hL
  change 100000 ≤ log L at hll
  change (k:ℝ) ≤ 10^21*L at hu
  change log W ≤ log R + M*L + 600*(k:ℝ)*log L at hcost
  have hW : 0 < (W:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hkL : log k ≤ L := log_le_log hk0 (Nat.cast_le.mpr hk')
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hll1 : 1 ≤ log L := by linarith only [hll]
  have h₁ := le_mul_of_one_le_right (mul_nonneg hm hL0) hll1
  have h₂ := le_mul_of_one_le_right hL0 hll1
  have h₃ := mul_le_mul_of_nonneg_right hu (zero_le_one.trans hll1)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) hW.ne',
    log_mul (by norm_num) hk0.ne']
  linarith only [hcost,hkL,hL,h₁,h₂,h₃,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem start_next (n W : ℕ) (hL : 100000000 ≤ Real.log n) (hw : 1 ≤ W) :
    W ≤ ⌊(W:ℝ)*Real.log n^300⌋₊ ∧
      Real.log ⌊(W:ℝ)*Real.log n^300⌋₊ ≤ Real.log W + 600*Real.log (Real.log n) := by
  have hl : 1 ≤ log n := by linarith only [hL]
  have hp := zero_lt_one.trans_le hl
  have hW : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  have hstep : W ≤ ⌊(W:ℝ)*log n^300⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right hW.le (one_le_pow₀ hl))
  refine ⟨hstep,?_⟩
  have hi : 0 < (⌊(W:ℝ)*log n^300⌋₊:ℝ) := Nat.cast_pos.mpr (hw.trans hstep)
  have hu := log_le_log hi (Nat.floor_le (by positivity))
  rw [log_mul hW.ne' (pow_pos hp 300).ne',log_pow,Nat.cast_ofNat] at hu
  linarith only [hu,log_nonneg hl]

end Sixteen



end
