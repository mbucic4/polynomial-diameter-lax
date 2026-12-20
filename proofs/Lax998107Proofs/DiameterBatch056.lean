import Lax998107Proofs.DiameterBatch052
import Lax998107Proofs.DiameterBatch044
import Lax998107Proofs.DiameterBatch047
import Lax998107Proofs.DiameterBatch036
import Lax998107Proofs.DiameterBatch054
import Mathlib.Logic.Equiv.Fin.Basic
import Lax998107Proofs.DiameterBatch039

namespace Lax998107Proofs

-- HexLastFast.lean
section

/-! # The first range with polynomial radius cost

Two steps give enough images of a tuple for counting. In particular
one can keep the number of steps independent of both the degree and
the exponent of the ball. -/
namespace Hexagon.Early
open Real Induct Equiv WordBall Sixteen BoundaryDecay Law StepBridge

theorem fast : Fast := by
  intro V _ _ S W D L T h _ hb ht hdn hd hr hno hf
  let n := Fintype.card V
  let F := cap L
  let j := cutoff T L
  let m := ⌊T-1⌋₊
  have hL : 100000000 ≤ L := h.large
  have ha : 100000 ≤ log L := h.logs
  have hn : (1000:ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1000 ≤ 10^16) h.degree)
  have hnp : 0 < (n:ℝ) := by linarith only [hn]
  obtain ⟨hF,hg,hfee⟩ := cap_size n hnp hL ha
  have hfp : 0 < F := exp_pos _
  have hd' := (retained_lower hL ha hb hd).1
  have hjm : j ≤ m := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hmt : (m:ℝ) ≤ T-1 := Nat.floor_le (by linarith only [hb,hL])
  obtain ⟨hm,hhalf,_,_⟩ := Ten.sizes h.symm hno (two_le n hL)
    (show 2 ≤ T by linarith only [hb,hL]) m rfl
  have h2 : 2*m ≤ n := by
    change (m:ℝ) ≤ 49/100*(n:ℝ) at hhalf
    exact_mod_cast (show 2*(m:ℝ) ≤ n by linarith only [hhalf,hn])
  have hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hmem he => Nat.le_floor (hf g (ball_mono (two_rad W hL (by decide : 0 < 32)) hmem) he)
  obtain ⟨σ,hσ,hi,hmix⟩ := hr
  let u := chunk S W σ 2
  have hstep (i : ℕ) (hij : i < j) :
      Ten.meanTV u (i+1) ≤ Ten.meanTV u i + 6/F := by
    have him := hij.le.trans hjm
    have h₀ := layer hL ha hb hd (rfl : m = ⌊T-1⌋₊) hij
    obtain ⟨h₁,h₂,h₃⟩ := numeric hn hF hg him hhalf hmt h₀
    have hni : 2 ≤ Fintype.card V - i := by change 2 ≤ n-i; omega
    exact (Pairing.one_point h.symm hfix him hm hni hd' hdn σ hi hmix (1/F) (1/F^5)
      (1/F^2) (by positivity) h₁ h₂ (n/F^2) (by positivity)).trans (add_le_add le_rfl h₃)
  have hu : u.Supported S (4*W) := by
    rw [show 4*W = 2*(W+W) by omega]
    exact Ten.length_bound hσ W 2
  refine growth h hb ht hf u hu ?_
  have hprefix (k : ℕ) (hk : k ≤ j) : Ten.meanTV u k ≤ k*(6/F) := by
    induction k with
    | zero =>
      simp only [Ten.meanTV,Ten.av,Ten.dist_zero,Finset.sum_const_zero,mul_zero,
        Nat.cast_zero,zero_mul,le_refl]
    | succ i ih =>
      refine (hstep i hk).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (ih (by omega)) le_rfl
  have hj : (j:ℝ) ≤ 5*L^4 :=
    (Nat.cast_le.mpr hjm).trans (hmt.trans ((sub_le_self T zero_le_one).trans ht))
  exact ((hprefix j le_rfl).trans (mul_le_mul_of_nonneg_right hj (by positivity))).trans hfee

end Hexagon.Early

namespace Hexagon.Induct
open Real

theorem first_range {H : ℝ} (hH : 10^30 ≤ H) : First H (10^28) :=
  Early.first hH Early.fast

theorem volume_from_laws {H c A : ℝ} (hH : exp (exp 100000) ≤ H) (hc : 0 < c) (ha : 0 ≤ A)
    (init : Initial H A) (p : Prefix c) :
    Volume H (10000*(A+10^28+10^28+finalCost c)) 0 := by
  have hbig : (10 : ℝ)^30 ≤ exp 100000 := calc
    _ = (1000 : ℝ)^10 := by norm_num
    _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have hf : First H (10^28) :=
    first_range (by linarith only [hbig,add_one_le_exp (exp 100000),hH])
  intro V _ _ S n hn h R hr ht
  exact volume (B:=10^28) hH hc ha (by norm_num) init hf p S hn h R hr ht

end Hexagon.Induct

end

-- HexLastMany.lean
section

/-! # Most outside points lie in few orbits

The same calculation controls mass lost to repeated vertices and the
second moment of the endpoint distribution. The number of permutations
used in all the paths together is independent of the degree.
-/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

theorem expectation (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (x : V) (hx : x ∈ outside P) :
    ∑ b : Board V, wt w.κ b *
      score c.bonus (row (outside P) (factor w) b c.r (start x)) ≤ 1/200 := by
  let F (b : Board V) (y : V) := travel (outside P) (factor w) b (reward c y) c.r (start x)
  have hp := room_start hx c
  let K := c.a c.r + c.b c.r
  have hk : 0 ≤ K := add_nonneg (zero_le_one.trans (c.pos _).1) (c.pos _).2.1
  have hbase (A : Path V) (ha : active c A) :
      game w (start x) A 0 F ≤ K*(mass w.κ (start x) A + c.toll c.r) := by
    have ht := second w ha ha.mem hp le_rfl
    have he : mass w.κ A (start x) = mass w.κ (start x) A :=
      sum_congr rfl fun b _ => dens_swap _ _ _ _
    rw [he] at ht
    rw [game]
    unfold F reward
    rw [both]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (mass_nn _ _ _) (c.toll_nn _)))
    split
    · exact le_rfl
    exact add_le_add le_rfl (c.pos _).2.1
  have h₂ := first_upper w hx hp le_rfl F hk hbase
  have h₁ := first_lower w hx hp le_rfl
  rw [mass_start,←two_mul] at h₁ h₂
  have hu := h₂.trans c.combined.1
  have hl := c.combined.2.trans h₁
  have he :
      (∑ b : Board V, wt w.κ b *
        score c.bonus (row (outside P) (factor w) b c.r (start x))) =
      game w (start x) (start x) c.r F -
        2 * game w (start x) (start x) c.r (fun _ _ => 1) + 1 := by
    unfold game F reward
    rw [paired,run,mul_sum,← sum_sub_distrib]
    conv_rhs => arg 2; rw [← weight_one w.κ]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [score,row_sum,wt_start,total]
    ring
  rw [he]
  linarith only [hu,hl]

theorem orbit_cover (h : Induct.Frame S) (w : Witness S R P) :
    Last.ShortOrbits S R P := by
  have hbig := long_log h.pos h.logs
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hh := w.many
  have hd : (Fintype.card V:ℝ) ≤ 2*w.d := by
    exact_mod_cast (show Fintype.card V ≤ 2*w.d by omega)
  have hn' : (Fintype.card V:ℝ) ≤ 2*N P := by linarith only [hd,(speed w).2.1]
  obtain ⟨c⟩ := Route.costs hn hbig hn' (Nat.cast_le.mpr (card_le_univ (outside P)))
  exact choose w (factor w) c.bonus c.r c.start c.count (expectation w c)

theorem orbits :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Induct.Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2*(Fintype.card V-k) →
        ∀ P : Tuple V k, Witness S R P → Last.ShortOrbits S R P := by
  intro V _ _ S h R _ k _ P w
  exact orbit_cover h w

end
end Hexagon.Route.Path

end

-- HexObserveRaw.lean
section

/-! # Centered matrices of the trimmed graph -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Four Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

def density (E : Finset (Tuple V (r+3+2))) :=
  meanDegree E (r+3+1)/(Fintype.card V:ℝ)

def array (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) : Kernel V :=
  fun x p z => graph F (Fin.append Y p) z x

def raw (E : Finset (Tuple V (r+3+2))) (a : ℝ) (Y : Fin r → V) : Kernel V :=
  center (array (edges E a) Y)

structure RawInput (E : Finset (Tuple V (r+3+2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  regular : Regular E a σ ξ ν
  positive : 0 < a
  small : a ≤ 1/10^100
  degree : 100 ≤ Fintype.card V
  room : r+3+1 ≤ Fintype.card V
  square : ((r+3+1:ℕ):ℝ)^2 ≤ a*Fintype.card V

theorem raw_input (hn : 10^16 ≤ Fintype.card V) (hl : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V))) (hk : 6 ≤ r+3+1)
    (hk' : r+3+1 < Induct.base (Fintype.card V))
    (ha : a = tolerance (scale (log (Fintype.card V)) (r+3+1)))
    (h : Regular E a σ ξ ν) : RawInput E a σ ξ ν := by
  subst a
  obtain ⟨h₁,h₂,h₃,_⟩ := allowance hn hl hll hk hk'
  exact ⟨h,tolerance_pos h₁,(tiny h₁).trans (by norm_num),by omega,h₂,h₃⟩

omit [Fintype V] in
lemma binary (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (x z : V) (p : Test V) :
    array F Y x p z = 0 ∨ array F Y x p z = 1 := by
  unfold array graph Five.bit
  split <;> simp

lemma entries (E : Finset (Tuple V (r+3+2))) (a : ℝ)
    (Y : Fin r → V) (x : V) (p : Test V) (z : V) : |raw E a Y x p z| ≤ 1 := by
  let f := array (edges E a) Y x p
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h (v : V) : 0 ≤ f v ∧ f v ≤ 1 := by
    unfold f
    rcases binary (edges E a) Y x v p with he|he <;> rw [he] <;> norm_num
  have hl : 0 ≤ mean f := mul_nonneg (by positivity) (sum_nonneg fun v _ => (h v).1)
  have hu : mean f ≤ 1 := by
    unfold mean
    rw [inv_mul_le_iff₀ hn,mul_one]
    exact (sum_le_sum fun v _ => (h v).2).trans_eq (by simp)
  change |f z - mean f| ≤ 1
  exact abs_le.mpr (by constructor <;> linarith only [hl,hu,(h z).1,(h z).2])

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

lemma npos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) D.degree)

lemma cap_eq : cap E a = (1+a)*Fintype.card V*density E := by
  unfold cap density
  have h := D.npos
  field_simp

lemma cap_upper : cap E a ≤ 51/100*Fintype.card V := by
  have h : 0 ≤ meanDegree E (r+3+1) := by unfold meanDegree; positivity
  unfold cap
  linarith only [D.regular.frac,mul_le_mul_of_nonneg_right D.small h,h]

lemma density_pos : 0 < density E := by
  by_contra! hh
  have h := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (1+a)*Fintype.card V by have := D.positive; positivity) hh
  rw [← D.cap_eq] at h
  exact (not_le_of_gt (zero_lt_one.trans_le D.regular.enough)) h

lemma cap_le : cap E a ≤ 2*Fintype.card V*density E := by
  rw [D.cap_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [D.small]) (Nat.cast_nonneg _))
    D.density_pos.le

lemma squares (Y : Fin r → V) (x : V) (p : Test V) :
    ∑ z, raw E a Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*density E := by
  refine (center_squares (array (edges E a) Y) x p).trans ?_
  have he (z : V) : array (edges E a) Y x p z ^ 2 = array (edges E a) Y x p z := by
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  simp_rw [he]
  refine ((graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1).trans ?_
  change cap E a ≤ _
  linarith only [D.cap_le,mul_pos D.npos D.density_pos]

end RawInput
end
end Hexagon.Observe

end

-- HexObserveRawLists.lean
section

/-! # Counting graph entries by concatenating lists

Extend the trimmed relation by zero to all lists. A nonzero entry
forces the prefix to be injective, so restricting the first average to
injective prefixes loses no mass.
-/
namespace Hexagon.Observe
open Finset Equiv LowDegree Start Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def packed (Y : Fin r → V) (p : Test V) (x z : V) :=
  Start.pack (Fin.append Y p) z x

def consLast (V : Type) (k : ℕ) : ((Fin k → V) × V) ≃ (Fin (k+1) → V) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => V))

omit [DecidableEq V] in
lemma sum_packed (f : (Fin (r+3+2) → V) → ℝ) :
    (∑ Y : Fin r → V, ∑ p : Test V, ∑ x, ∑ z, f (packed Y p x z)) = ∑ L, f L := by
  let e := ((Fin.appendEquiv (α := V) r 3).prodCongr (Equiv.refl V)).trans
    (consLast V (r+3))
  let d := (e.prodCongr (Equiv.refl V)).trans (consLast V (r+3+1))
  have h := Equiv.sum_comp d f
  simp only [Fintype.sum_prod_type] at h
  exact h

omit [Fintype V] [DecidableEq V] in
lemma packed_image (Y : Fin r → V) (p : Test V) (x z : V) (g : Perm V) :
    packed (g ∘ Y) (g ∘ p) (g x) (g z) = g ∘ packed Y p x z := by
  have h : g ∘ Fin.append Y p = Fin.append (g ∘ Y) (g ∘ p) := by
    funext i
    cases i using Fin.addCases <;> simp
  unfold packed Start.pack
  rw [Fin.comp_cons,Fin.comp_cons,h]

omit [Fintype V] in
lemma packed_valid {F : Finset (Tuple V (r+3+2))} {Y : Fin r → V}
    {p : Test V} {x z : V} (h : packed Y p x z ∈ lists F) :
    Function.Injective Y ∧ x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
  obtain ⟨t,_,he⟩ := mem_image.mp h
  have hi : Function.Injective (packed Y p x z) := by rw [← he]; exact t.injective
  unfold packed Start.pack at hi
  obtain ⟨hz,hh⟩ := Fin.cons_injective_iff.mp hi
  obtain ⟨hx,ht⟩ := Fin.cons_injective_iff.mp hh
  refine ⟨(Fin.append_injective_iff.mp ht).1,fun e => hz ⟨0,by simp [e]⟩,?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact hx ⟨Fin.castAdd 3 i,by simp⟩
  · rintro ⟨i,rfl⟩
    exact hz ⟨(Fin.castAdd 3 i).succ,by simp⟩

omit [DecidableEq V] in
lemma sum_restricted (f : (Fin r → V) → ℝ) (hf : ∀ Y, ¬ Function.Injective Y → f Y = 0) :
    (∑ X : Tuple V r, f X) = ∑ Y, f Y := by
  let e : Tuple V r ↪ (Fin r → V) := ⟨fun x => x,fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  have h : ∑ Y ∈ univ.map e, f Y = ∑ Y, f Y := by
    refine sum_subset (subset_univ _) fun Y _ hY => hf Y ?_
    exact fun h => hY (mem_map.mpr ⟨⟨Y,h⟩,mem_univ _,rfl⟩)
  rw [sum_map] at h
  exact h

lemma count_graph (F : Finset (Tuple V (r+3+2))) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z, array F X x p z) = F.card := by
  have hh (Y : Fin r → V) (hy : ¬ Function.Injective Y) :
      ∑ p, ∑ x, ∑ z, array F Y x p z = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have hh : packed Y p x z ∉ lists F := fun h => hy (packed_valid h).1
    exact if_neg hh
  rw [sum_restricted _ hh]
  exact (sum_packed (bit (lists F))).trans (sum_lists F)

lemma count_changed (F : Finset (Tuple V (r+3+2))) (g : Perm V) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z,
      |array F X x p z - array F (g ∘ X) (g x) (g ∘ p) (g z)|) = changeSum F g := by
  let f (L : Fin (r+3+2) → V) := |bit (lists F) L - bit (lists F) (g ∘ L)|
  let d (Y : Fin r → V) := ∑ p, ∑ x, ∑ z, f (packed Y p x z)
  have h (Y : Fin r → V) (hy : ¬ Function.Injective Y) : d Y = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have h₁ : packed Y p x z ∉ lists F := fun h' => hy (packed_valid h').1
    have h₂ : packed (g ∘ Y) (g ∘ p) (g x) (g z) ∉ lists F :=
      fun h' => hy (fun _ _ he => (packed_valid h').1 (congrArg g he))
    rw [packed_image] at h₂
    simp only [f,bit,h₁,h₂,↓reduceIte,sub_self,abs_zero]
  have he : (∑ X : Tuple V r, d X) = changeSum F g :=
    (sum_restricted _ h).trans ((sum_packed f).trans (change_lists F g))
  refine Eq.trans ?_ he
  refine sum_congr rfl fun X _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  change |bit (lists F) (packed X p x z) -
    bit (lists F) (packed (g ∘ X) (g ∘ p) (g x) (g z))| = _
  rw [packed_image]

end
end Hexagon.Observe

end

-- HexObserveRawNums.lean
section

/-! # Normalizing graph counts at the injective prefix -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

lemma fits : r ≤ Fintype.card V := le_trans (by omega) D.room

lemma tuple_pos : 0 < (Fintype.card (Tuple V r):ℝ) := by
  rw [label_card]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr D.fits)

lemma tuple_lower : (Fintype.card V:ℝ)^r/2 ≤ Fintype.card (Tuple V r) := by
  have h : (r:ℝ)^2 ≤ a*Fintype.card V :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (by omega : r ≤ r+3+1)) 2).trans D.square
  rw [label_card]
  have h' := tuple_mass (Nat.cast_pos.mp D.npos) D.fits h
  linarith only [h',mul_le_mul_of_nonneg_right D.small
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r]

lemma affine : (1-10*a)*(Fintype.card V:ℝ)^4*cap E a ≤
    (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := D.npos
  have hu : (Fintype.card (Tuple V r):ℝ) ≤ n^r := by
    rw [label_card]
    unfold n
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) r
  rw [le_inv_mul_iff₀ D.tuple_pos]
  have hpos : 0 ≤ (1-10*a)*n^4*cap E a :=
    mul_nonneg (mul_nonneg (by linarith only [D.small]) (by positivity))
      (zero_le_one.trans D.regular.enough)
  refine (mul_le_mul_of_nonneg_right hu hpos).trans ?_
  have hf := (le_div_iff₀ (pow_pos hn (r+3))).mp D.regular.full
  rw [pow_add] at hf
  exact le_trans (le_of_eq (by unfold n; ring)) hf

lemma many : 9/10*(Fintype.card V:ℝ)^5*density E ≤
    (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card := by
  refine le_trans ?_ D.affine
  rw [D.cap_eq]
  have h : 9/10 ≤ (1-10*a)*(1+a) :=
    (show (9:ℝ)/10 ≤ 1-10*a by linarith only [D.small]).trans
      (le_mul_of_one_le_right (by linarith only [D.small]) (by linarith only [D.positive]))
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le)]

lemma little_move (ρ : Prob V) (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (Fintype.card (Tuple V r):ℝ)⁻¹ * boundary ρ (edges E a) ≤
      (Fintype.card V:ℝ)^5*density E/10^60 := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := D.npos
  have hd := D.density_pos
  have ha := D.positive
  have h₁ : a^9 ≤ 1/10^100 :=
    (pow_le_pow_of_le_one ha.le (by linarith only [D.small]) (by decide : 1 ≤ 9) |>.trans
      (by linarith only [D.small] : a^1 ≤ 1/10^100))
  have h := (div_le_iff₀ (pow_pos hn (r+3))).mp (D.regular.bound ρ hρ)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le)).trans ?_
  rw [inv_mul_le_iff₀ D.tuple_pos]
  have h₂ : 1000*a^9*n*cap E a ≤ 1000*(1/10^100)*n*(2*n*density E) := by
    have hc := D.cap_le
    have hd' : 0 ≤ cap E a := zero_le_one.trans D.regular.enough
    change cap E a ≤ 2*n*density E at hc
    gcongr
  refine (mul_le_mul_of_nonneg_right h₂ (pow_pos hn _).le).trans ?_
  change _ ≤ (Fintype.card (Tuple V r):ℝ)*(n^5*density E/10^60)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.tuple_lower (by positivity))
  rw [pow_add]
  unfold n
  linarith only [mul_nonneg
    (mul_nonneg (pow_nonneg D.npos.le r) (pow_nonneg D.npos.le 5)) hd.le]

end RawInput
end
end Hexagon.Observe

end

-- HexObserveRawPoint.lean
section

/-! # Slice estimates for the centered graph

Binary rows of weight q have centered squared norm q(1−q/n).
The sum of the squared column discrepancies is bounded by the degree
cap times the number of missing edges relative to this cap.
-/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

def rowCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (x : V) :=
  ∑ z, array F Y x p z

def colCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (z : V) :=
  ∑ x, array F Y x p z

def edgeCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) :=
  ∑ p, ∑ x, rowCount F Y p x

omit [DecidableEq V] in
lemma shift_sq (f : V → ℝ) (m : ℝ) :
    (∑ z, (f z - m)^2) = (∑ z, f z ^ 2) - 2*m*(∑ z, f z) + Fintype.card V*m^2 := by
  have h (z : V) : (f z - m)^2 = f z ^ 2 - 2*m*f z + m^2 := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]

omit [DecidableEq V] in
lemma least_sq (hn : 0 < (Fintype.card V:ℝ)) (f : V → ℝ) (D : ℝ) :
    (∑ z, (f z - mean f)^2) ≤ ∑ z, (f z - D)^2 := by
  have h : (Fintype.card V:ℝ)*mean f = ∑ z, f z := mul_inv_cancel_left₀ hn.ne' _
  rw [shift_sq,shift_sq,← h]
  linarith only [mul_nonneg hn.le (sq_nonneg (D-mean f))]

lemma row_positive (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (x : V) :
    0 ≤ rowCount F Y p x := sum_nonneg fun _ _ => graph_pos _ _ _ _

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

lemma row_le (Y : Fin r → V) (p : Test V) (x : V) :
    rowCount (edges E a) Y p x ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1

lemma col_le (Y : Fin r → V) (p : Test V) (z : V) :
    colCount (edges E a) Y p z ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) z).2

lemma mean_le (Y : Fin r → V) (p : Test V) (x : V) :
    mean (array (edges E a) Y x p) ≤ 51/100 := by
  rw [mean,inv_mul_le_iff₀ D.npos,mul_comm]
  exact (D.row_le Y p x).trans D.cap_upper

lemma row_mass (Y : Fin r → V) (p : Test V) (x : V) :
    49/100*rowCount (edges E a) Y p x ≤ ∑ z, raw E a Y x p z ^ 2 := by
  let f := array (edges E a) Y x p
  have hq : (Fintype.card V:ℝ)*mean f = ∑ z, f z := mul_inv_cancel_left₀ D.npos.ne' _
  have he (z : V) : f z ^ 2 = f z := by
    rcases binary (edges E a) Y x z p with h|h <;> unfold f <;> rw [h] <;> norm_num
  have hm : mean f ≤ 51/100 := D.mean_le _ _ _
  have hp : 0 ≤ ∑ z, f z := row_positive _ _ _ _
  change 49/100*(∑ z, f z) ≤ ∑ z, (f z - mean f)^2
  rw [shift_sq]
  simp_rw [he]
  linarith only [mul_le_mul_of_nonneg_right hm hp,congrArg (fun a => mean f * a) hq]

lemma low (Y : Fin r → V) :
    49/100*edgeCount (edges E a) Y ≤ kernelMass (raw E a Y) := by
  unfold edgeCount kernelMass
  simp only [mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.row_mass _ _ _

lemma high (Y : Fin r → V) :
    kernelMass (raw E a Y) ≤ (Fintype.card V:ℝ)^4 * cap E a := by
  have h (x : V) (p : Test V) : (∑ z, raw E a Y x p z ^ 2) ≤ cap E a := by
    refine (center_squares (array (edges E a) Y) x p).trans ?_
    refine le_trans ?_ (D.row_le Y p x)
    refine sum_le_sum fun z _ => ?_
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  refine (sum_le_sum (s := univ) fun p _ => sum_le_sum (s := univ)
    fun x _ => h x p).trans_eq ?_
  simp [Test]
  ring

lemma column_slice (Y : Fin r → V) (p : Test V) :
    (∑ z, (∑ x, raw E a Y x p z)^2) ≤
      cap E a*(Fintype.card V * cap E a - ∑ x, rowCount (edges E a) Y p x) := by
  let f := colCount (edges E a) Y p
  have h (z : V) : (∑ x, raw E a Y x p z) = f z - mean f := by
    unfold raw center f colCount mean
    rw [sum_sub_distrib,← mul_sum]
    congr 2
    rw [sum_comm]
  have h₁ (z : V) : (f z-cap E a)^2 ≤ cap E a*(cap E a-f z) := by
    have hl : 0 ≤ f z := sum_nonneg fun _ _ => graph_pos _ _ _ _
    have hu : f z ≤ cap E a := D.col_le _ _ _
    linarith only [mul_nonneg hl (sub_nonneg.mpr hu)]
  simp_rw [h]
  refine ((least_sq D.npos f _).trans (sum_le_sum fun z _ => h₁ z)).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  unfold f colCount rowCount
  rw [sum_comm]

lemma column_mass (Y : Fin r → V) :
    (∑ p, ∑ z, (∑ x, raw E a Y x p z)^2) ≤
      cap E a*((Fintype.card V:ℝ)^4 * cap E a - edgeCount (edges E a) Y) := by
  refine (sum_le_sum fun p _ => D.column_slice Y p).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  unfold edgeCount
  rw [show Fintype.card (Test V) = (Fintype.card V)^3 by simp [Test],Nat.cast_pow]
  ring

end RawInput
end
end Hexagon.Observe

end
