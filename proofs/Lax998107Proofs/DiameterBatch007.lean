import Lax998107Proofs.DiameterBatch006

namespace Lax998107Proofs

-- LargeNums.lean
section

/-!
# Numerical estimates for Lemma 10, parts (2) and (3)

We use exp (−1000 L²) for both the norm threshold and the exceptional
fraction. This allows the same estimate in the two ranges. Only the
choice of the contraction rate and the walk length will differ.
-/

open LayerNorm
namespace Ten
noncomputable section

private def threshold (L : ℝ) := Real.exp (-1000 * L^2)

end
end Ten


end

-- Overlap.lean
section

/-!
# From a uniform error bound to a pointwise lower bound

After a sample from p, apply the inverse of an independent sample.
The probability of taking x to y is then the inner product of the two
image distributions. Their pointwise minimum has mass at least 3/4,
so Cauchy--Schwarz gives the required lower bound.
-/

namespace Ten
open Finset LowDegree Law

theorem overlap {X : Type*} [Fintype X] [Nonempty X] (a b : X → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hea : ∑ z, |a z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8)
    (heb : ∑ z, |b z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8) :
    1 / (2 * (Fintype.card X : ℝ)) ≤ ∑ z, a z * b z := by
  let c := (Fintype.card X : ℝ)⁻¹
  let d (z : X) := min (a z) (b z)
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : 3/4 ≤ ∑ z, d z := calc
    _ ≤ ∑ z, (c - |a z - c| - |b z - c|) := by
      unfold c
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hn.ne']
      linarith only [hea,heb]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => le_min ?_ ?_
      · linarith only [neg_le_abs (a z - c), abs_nonneg (b z - c)]
      · linarith only [neg_le_abs (b z - c), abs_nonneg (a z - c)]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hprod : (∑ z, d z ^ 2) ≤ ∑ z, a z * b z := by
    refine sum_le_sum fun z _ => ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (ha z) (hb z)) (ha z)
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hmass 2, hcs,
    mul_le_mul_of_nonneg_left hprod hn.le]

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem image_nonneg (p : Prob V) (x y : Tuple V k) : 0 ≤ p.imageMass x y := by
  refine sum_nonneg fun g _ => ?_
  split
  · exact p.nonneg _
  · exact le_rfl

theorem image_indicator (p : Prob V) (x y : Tuple V k) :
    p.imageMass x y = p.E (fun g => if onTuple k g x = y then (1 : ℝ) else 0) := by
  simp only [Prob.imageMass, Prob.E, mul_ite, mul_one, mul_zero]

theorem reverse_image (p : Prob V) (x y : Tuple V k) :
    p.reverse.imageMass x y = p.imageMass y x := by
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple k g x = y then p.w g⁻¹ else 0) =
    (if onTuple k g⁻¹ y = x then p.w g⁻¹ else 0)
  have he : onTuple k g x = y ↔ onTuple k g⁻¹ y = x := by
    constructor
    · intro h
      rw [← h, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro h
      rw [← h, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he]

theorem collision (p : Prob V) (x y : Tuple V k) :
    (p.thenP p.reverse).imageMass x y = ∑ z, p.imageMass x z * p.imageMass y z := by
  have h (z : Tuple V k) :
      p.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = p.imageMass y z :=
    (image_indicator p.reverse z y).symm.trans (reverse_image p z y)
  rw [image_indicator, Prob.E_thenP]
  simp only [onTuple_mul, h]
  exact p.E_image x (p.imageMass y)

theorem mixing {S : Finset (Equiv.Perm V)} {k R : ℕ} {p : Prob V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S R) (he : p.Err k (1/8)) :
    ∃ u : Prob V, u.Supported S (2*R) ∧ ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ u.imageMass x y := by
  refine ⟨p.thenP p.reverse, ?_, ?_⟩
  · rw [two_mul]
    exact hp.thenP (hp.reverse hs)
  · intro x y
    let : Nonempty (Tuple V k) := ⟨x⟩
    rw [collision]
    have herr := (Prob.err_iff p k _).mp he
    exact overlap _ _ (image_nonneg p x) (image_nonneg p y) (herr x) (herr y)

end Ten


end

-- PointBudget.lean
section

/-!
# The one-point error for all prefixes below k

Only the exceptional set and its bound may vary with i. The permutation
law, including the number q of independent steps, stays fixed.
-/
namespace Ten
open Finset LowDegree WordBall BoundaryDecay StepBridge Law Law.Prob
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U F k q D m : ℕ} {σ : Prob V} {b : ℝ}

def Good (w : Prob V) (k : ℕ) (b : ℝ) : Prop :=
  ∀ i < k, ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ b / k ∧ Envelope w i a

theorem budget (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hk : k ≤ m) (hm : (m:ℝ) ≤ 49/100 * (Fintype.card V:ℝ))
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (hnum : ∀ i < k, ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      singleRate S W m i F + δ ≤ r^2 ∧
      (max (2*Real.exp (-10*D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F:ℝ)+(Fintype.card V:ℝ)^((1:ℝ)+m-exponent S W)) ≤ p*δ^2 ∧
      (k:ℝ)*((q:ℝ)*p + r^q*Real.sqrt (Fintype.card V)) ≤ b) :
    Good (chunk S W σ q) k b := by
  have hhalf : 2*m ≤ Fintype.card V := by
    have h : 2*(m:ℝ) ≤ Fintype.card V := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
    exact_mod_cast h
  intro i hi
  obtain ⟨p,δ,r,hδ,hr,hrate,hnum',hfinal⟩ := hnum i hi
  obtain ⟨a,ha,hav,hpoint⟩ := one_point_envelope hs hF (hi.le.trans hk)
    (by omega : m ≤ Fintype.card V) (by omega) hd hD σ hinv hmix p δ r hδ hr hrate hnum' q
  refine ⟨a,ha,hav.trans ?_,hpoint⟩
  rw [le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast Nat.zero_lt_of_lt hi),mul_comm]
  exact hfinal

theorem length_bound (hσ : σ.Supported S U) (W q : ℕ) :
    (chunk S W σ q).Supported S (q*(W+U)) := by
  induction q with
  | zero =>
    intro g hg
    have he : g = 1 := by by_contra h; simp [chunk,ident,h] at hg
    rw [he]
    exact one_mem _ _
  | succ q ih =>
    rw [chunk,show (q+1)*(W+U) = U+W+q*(W+U) by ring]
    exact (hσ.thenP (onBall_support S W)).thenP ih

theorem small_radius {L : ℝ} (hL : 100000000 ≤ L) (hk : (k:ℝ) ≤ 5*L^4)
    (hq : q = ⌈100*L⌉₊) (W U : ℕ) :
    ((2*(k*(q*(W+U))) : ℕ) : ℝ) ≤ 1010 * ((W:ℝ)+U) * L^5 := by
  have h : 0 ≤ L := by linarith
  have hc : (q:ℝ) ≤ 101*L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100*L by positivity)).le.trans (by linarith)
  push_cast
  calc
    _ ≤ 2*(5*L^4*(101*L*((W:ℝ)+U))) := by gcongr
    _ = _ := by ring

end
end Ten


end

-- PointIteration.lean
section

/-!
# Average and worst-case error from (S)

The average estimate uses one copy of the law for every position.
The worst-case estimate applies an independent copy after each new point.
-/
open Finset LowDegree Law Law.Prob StepBridge TupleSplit
namespace Ten
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {w : Prob V} {i k R : ℕ} {e b : ℝ} {a : Tuple V i → ℝ}

def meanTV (w : Prob V) (i : ℕ) := av (fun y : Tuple V i => Ten.dist w y)

lemma av_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

lemma av_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  rw [av,sum_add_distrib,mul_add]
  rfl

/-- B can be expectation under any joint law of the prefix and last point.
Truncation at one lets us use just the prefix error, once. -/
theorem Single.transfer (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (B : (Tuple V (i+1) → ℝ) → ℝ) (hB : Monotone B)
    (hpre : ∀ g, unitTest g → B (fun y => g (left y)) ≤ av g + e)
    {f : Tuple V (i+1) → ℝ} (hf : unitTest f) :
    B (fun y => evalRow w y f) ≤ av f + (e + av a) := by
  let g := fun x => min (evalRow w x (bar f) + a x) 1
  have hg : unitTest g := fun x => ⟨le_min
    (add_nonneg (unit_eval w (unit_bar hi hf) x).1 (ha x)) zero_le_one,min_le_right _ _⟩
  have h1 (y : Tuple V (i+1)) : evalRow w y f ≤ g (left y) := by
    refine le_min ?_ (unit_eval w hf y).2
    linarith only [(abs_le.mp (hw f hf y)).2]
  have h2 : av g ≤ av (fun x => evalRow w x (bar f) + a x) :=
    av_mono fun _ => min_le_left _ _
  rw [av_add,av_eval,av_bar] at h2
  exact (hB h1).trans ((hpre g hg).trans (by linarith only [h2]))

theorem Single.independent (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (p : Prob V) (y : Tuple V (i+1)) :
    Ten.dist (p.thenP w) y ≤ Ten.dist p (left y) + av a := by
  apply dist_le
  intro f hf
  rw [eval_then]
  refine hw.transfer hi ha (evalRow p y) ?_ ?_ hf
  · intro g h hgh
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hgh _) (p.nonneg u)
  · intro g hg
    exact eval_le p (left y) hg

lemma total_le (k : ℕ) (hb : 0 ≤ b) : (k:ℝ) * (b / k) ≤ b := by
  by_cases hk : k = 0
  · simpa [hk] using hb
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

/-- Successive independent copies yield the bound for each starting tuple. -/
theorem Good.every (hw : Good w k b) (hk : k ≤ Fintype.card V) (hb : 0 ≤ b)
    (hR : w.Supported S R) :
    ∃ p : Prob V, p.Supported S (k*R) ∧ ∀ y : Tuple V k, Ten.dist p y ≤ b := by
  have aux (j : ℕ) (hj : j ≤ k) :
      ∃ p : Prob V, p.Supported S (j*R) ∧ ∀ y : Tuple V j, Ten.dist p y ≤ (j:ℝ)*(b/k) := by
    induction j with
    | zero =>
      refine ⟨ident V,?_,fun y => by rw [dist_zero,Nat.cast_zero,zero_mul]⟩
      intro g hg
      have he : g = 1 := by by_contra h; simp [ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    | succ j ih =>
      obtain ⟨p,hp,hp'⟩ := ih (by omega)
      obtain ⟨a,ha,havg,henv⟩ := hw j hj
      have hi : j < Fintype.card V := by omega
      rw [Nat.succ_mul]
      refine ⟨p.thenP w,hp.thenP hR,fun y => ?_⟩
      refine ((single hi henv).independent hi ha p y).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (hp' _) havg
  obtain ⟨p,hp,hp'⟩ := aux k le_rfl
  exact ⟨p,hp,fun y => (hp' y).trans (total_le k hb)⟩

end
end Ten


end

-- LemmaTen.lean
section

/-!
# Lemma 10. The image of one additional point

The letter U below is the radius called V in the manuscript. V is the
type of points. All logarithms are natural.
-/

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten

namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U D : ℕ} {σ : Prob V}

private lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log (n:ℝ)) : 2 ≤ n := by
  by_contra! h
  have h1 : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) h1]

/-- Lemma 10 (1). The mixing law gives a lower bound on each transition
probability, for every pair of ordered injective k-tuples. -/
theorem lemma_ten_one (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V)^4)
    (hD : D = ⌊(1-eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V)^20 ≤ F)
    (hF' : F ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hσ : σ.Supported S U) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    ∃ (R : ℕ) (u : Prob V), (R:ℝ) ≤ 1010 * ((W:ℝ)+U) * Real.log (Fintype.card V)^5 ∧
      u.Supported S R ∧ ∀ x y : Tuple V k,
        1 / (2 * (Fintype.card (Tuple V k):ℝ)) ≤ u.imageMass x y := by
  intro m k
  have hn := two_le _ hL
  have ht : 2 ≤ exponent S W := by linarith only [hL,hT]
  obtain ⟨hm,hhalf,hmt,htn⟩ := sizes hs h hn ht m rfl
  have hcap : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hd : 2 ≤ D := by
    rw [hD]
    apply Nat.le_floor
    norm_num [eta]
    linarith only [hT,hL]
  have hd' : D ≤ Fintype.card V := by
    rw [hD]
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
    · norm_num [eta]
      linarith only [ht]
    · unfold eta
      linarith only [htn,ht]
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈100 * Real.log (Fintype.card V)⌉₊
  have hg : Good (chunk S W σ q) k (1/16) := by
    refine budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p,hp,herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1/8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u,hu,hmix'⟩ := Ten.mixing hs hp he
  have hk : (k:ℝ) ≤ 5 * Real.log (Fintype.card V)^4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  exact ⟨_,u,small_radius (q:=q) hL hk rfl W U,hu,hmix'⟩


end
end WordBall


end

-- StabBasic.lean
section

/-! # Averaging, support, and relative errors for Lemma 11 -/

open Finset LowDegree WordBall Law Law.Prob _root_.Lax998107Proofs.Complement
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j s U : ℕ} {p : Prob V}

lemma suffix_card (x : Tuple V j) (s : ℕ) :
    Fintype.card (Tuple ↥(outside x) s) = (Fintype.card V-j).descFactorial s := by
  rw [label_card,Complement.card]

lemma full_card (V : Type*) [Fintype V] (j s : ℕ) :
    Fintype.card (Tuple V (j+s)) =
      Fintype.card (Tuple V j) * (Fintype.card V-j).descFactorial s := by
  rw [label_card,label_card,Nat.mul_comm]
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.descFactorial_mul_descFactorial (n:=Fintype.card V) (Nat.le_add_right j s)).symm

/-- All images of a prefix under the ball, regardless of their probability. -/
def imagesOf (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S U).image (fun g => onTuple j g x)

lemma many_images (hp : p.Supported S U) (x : Tuple V j) (hd : Ten.dist p x < 1/2) :
    Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card := by
  let A := imagesOf S U x
  let f (y : Tuple V j) := if y ∈ A then (1:ℝ) else 0
  have he : Ten.evalRow p x f = 1 := by
    rw [Ten.evalRow,E,← p.total]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : p.w g = 0
    · simp [hg]
    · have hA : onTuple j g x ∈ A := mem_image.mpr ⟨g,hp g hg,rfl⟩
      simp [f,hA]
  have hu : Ten.av f = (A.card:ℝ) / Fintype.card (Tuple V j) := by
    simp only [Ten.av,f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one,div_eq_inv_mul]
  have ht := Ten.eval_le p x (f:=f) (by intro y; unfold f; split <;> norm_num)
  rw [he,hu] at ht
  have ha : 0 < (Fintype.card (Tuple V j):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h : (1:ℝ)/2 < (A.card:ℝ) / Fintype.card (Tuple V j) := by linarith only [hd,ht]
  rw [lt_div_iff₀ ha] at h
  have h' : (Fintype.card (Tuple V j):ℝ) < 2*A.card := by linarith only [h]
  exact_mod_cast h'

end
end Eleven


end

-- Completions.lean
section

/-!
# Completing a prefix by an ordered tuple in its complement

Splitting a full tuple gives a prefix and a completion. The complement
depends on the prefix, so the inner sum is taken in its own tuple space.
-/

namespace Eleven
open LowDegree Finset Law Law.Prob _root_.Lax998107Proofs.Complement InvariantEntries TupleSplit

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

/-- Append all entries of the completion in order. -/
def complete (x : Tuple V j) (z : Tuple ↥(outside x) s) : Tuple V (j+s) :=
  TupleSplit.join x (lift x z)
    ⟨(lift x z).injective,fun a => mem_outside.mp (z a).property⟩

lemma left_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    left (complete x z) = x := left_join _ _ _

lemma right_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    right (complete x z) = (lift x z : Fin s → V) := right_join _ _ _

private lemma lift_injective (x : Tuple V j) :
    Function.Injective (lift (s := s) x) := by
  intro z t h
  apply Function.Embedding.ext
  intro a
  exact Subtype.ext (congrArg (fun u : Tuple V s => u a) h)

omit [Fintype V] [DecidableEq V] in
private lemma split_ext {u v : Tuple V (j+s)}
    (hl : left u = left v) (hr : right u = right v) : u = v := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl b => exact congrArg (fun x : Tuple V j => x b) hl
  | inr b => exact congrFun hr b


theorem move_outside (x y : Tuple V j) (h : Equiv.Perm V)
    (hh : onTuple j h x = y) (v : Tuple ↥(outside x) s) :
    ∃ t : Tuple ↥(outside y) s, lift y t = onTuple s h (lift x v) := by
  subst y
  have ho (a : Fin s) : h (v a).val ∈ outside (onTuple j h x) := by
    apply mem_outside.mpr
    intro b he
    exact mem_outside.mp (v a).property b (h.injective he)
  refine ⟨⟨fun a => ⟨h (v a).val,ho a⟩,?_⟩,rfl⟩
  intro a b he
  exact v.injective (Subtype.ext (h.injective (congrArg Subtype.val he)))

lemma move_complete (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) (g : Equiv.Perm V) :
    onTuple (j+s) g (complete x z) = complete y v ↔
      onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v := by
  constructor
  · intro he
    have hl := congrArg (left (i := j) (r := s)) he
    have hr := congrArg (right (i := j) (r := s)) he
    rw [left_act,left_complete,left_complete] at hl
    rw [right_act,right_complete,right_complete] at hr
    exact ⟨hl,Function.Embedding.ext (congrFun hr)⟩
  · rintro ⟨hl,hr⟩
    apply split_ext
    · rw [left_act,left_complete,left_complete,hl]
    · rw [right_act,right_complete,right_complete]
      exact congrArg (fun t : Tuple V s => (t : Fin s → V)) hr

theorem mass_complete (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) :
    p.imageMass (complete x z) (complete y v) =
      ∑ g, if onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v then p.w g else 0 := by
  simp only [imageMass, move_complete]

theorem marginal (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s) :
    (∑ v : Tuple ↥(outside y) s, p.imageMass (complete x z) (complete y v)) =
      p.imageMass x y := by
  simp only [mass_complete]
  rw [sum_comm,imageMass]
  apply sum_congr rfl
  intro g _
  by_cases hg : onTuple j g x = y
  · obtain ⟨t,ht⟩ := move_outside x y g hg z
    rw [if_pos hg, sum_eq_single t]
    · exact if_pos ⟨hg,ht.symm⟩
    · intro v _ hvt
      exact if_neg (fun h => hvt (lift_injective y (h.2.symm.trans ht.symm)))
    · simp
  · simp [hg]


end Eleven


end

-- SelectPrefix.lean
section

/-!
# The two averages in Lemma 11

First minimize the sum of row distances over all completions of the
input prefix. Then choose one output prefix using all pairs of
completions at once. Neither choice depends on a particular suffix.
-/

open Finset LowDegree Law Law.Prob WordBall _root_.Lax998107Proofs.Complement
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ} {ε : ℝ}

abbrev Rest (x : Tuple V j) (s : ℕ) := Tuple ↥(outside x) s

def count (V : Type*) [Fintype V] (j : ℕ) : ℝ := Fintype.card (Tuple V j)
def width (V : Type*) [Fintype V] (j s : ℕ) : ℝ := (Fintype.card V-j).descFactorial s

omit [DecidableEq V] in
lemma width_pos (hs : j+s ≤ Fintype.card V) : 0 < width V j s := by
  unfold width
  rw [Nat.cast_pos,Nat.descFactorial_pos]
  omega

lemma full_size (V : Type*) [Fintype V] (j s : ℕ) :
    (Fintype.card (Tuple V (j+s)) : ℝ) = count V j * width V j s := by
  rw [full_card,Nat.cast_mul]
  rfl

lemma rest_size (x : Tuple V j) (s : ℕ) :
    (Fintype.card (Rest x s) : ℝ) = width V j s := by
  rw [suffix_card]
  rfl

lemma rest_exists (x : Tuple V j) (hs : j+s ≤ Fintype.card V) :
    Nonempty (Rest x s) := by
  apply Fintype.card_pos_iff.mp
  rw [suffix_card,Nat.descFactorial_pos]
  omega

def cost (p : Prob V) (s : ℕ) (x y : Tuple V j) : ℝ :=
  ∑ z : Rest x s, ∑ v : Rest y s,
    |p.imageMass (complete x z) (complete y v) - (count V j * width V j s)⁻¹|


lemma mass_error (p : Prob V) (x y : Tuple V j) (z : Rest x s)
    {γ : ℝ} (hb : 0 < width V j s)
    (hentry : ∀ v : Rest y s, |count V j * width V j s *
      p.imageMass (complete x z) (complete y v) - 1| ≤ γ) :
    |count V j * p.imageMass x y - 1| ≤ γ := by
  have ha := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun v _ => hentry v)
  rw [sum_sub_distrib,← mul_sum,marginal,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,rest_size,mul_one,mul_comm (count V j),mul_assoc,← mul_sub_one,abs_mul,
    abs_of_pos hb] at ha
  exact (mul_le_mul_iff_right₀ hb).mp ha

end
end Eleven


end

-- StabProjection.lean
section

/-!
# Projection to shorter ordered tuples

A uniformly chosen prefix has the same number of completions for every
value. This preserves the mean bound upon projection. For a relative
bound on individual masses it suffices to fix one input completion and
sum over all output completions.
-/

namespace Eleven
open Finset LowDegree Law Law.Prob

variable {V : Type*} [Fintype V] [DecidableEq V] {i k : ℕ}

/-- The same relative error holds for every pair of shorter tuples. -/
theorem relative_mono {p : Prob V} {δ : ℝ} (hi : i ≤ k) (hk : k ≤ Fintype.card V)
    (h : ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ δ) :
    ∀ x y : Tuple V i, |(Fintype.card (Tuple V i):ℝ)*p.imageMass x y - 1| ≤ δ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
  intro x y
  obtain ⟨z⟩ := rest_exists x hk
  apply mass_error p x y z (width_pos hk)
  intro v
  rw [← full_size]
  exact h (complete x z) (complete y v)

end Eleven


end

-- StabMixing.lean
section

/-!
# The mixing law on the remaining points

The same law on the complement works for all lengths up to 2r.
Every permutation with positive weight comes from the stated word ball.
-/
open Finset LowDegree Law Law.Prob Eleven _root_.Lax998107Proofs.Complement InvariantEntries
namespace WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U j k r : ℕ} {p : Prob V}

/-- Both laws are included so one can use word lengths in the original
group and tuple probabilities directly in the smaller symmetric group. -/
def StabilizerMixing (S : Finset (Equiv.Perm V)) (U j r : ℕ) : Prop :=
  ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card ∧
    ∃ u : Prob V, u.Supported S (2*U) ∧ (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
      ∃ w : Prob ↥(outside x),
        (∀ h, w.w h ≠ 0 → ∃ g : Equiv.Perm V, u.w g ≠ 0 ∧
          ∀ a : ↥(outside x), (h a).val = g a.val) ∧
        ∀ s ≤ 2*r, ∀ z v : Tuple ↥(outside x) s,
          w.imageMass z v = u.imageMass (lift x z) (lift x v) ∧
          |(Fintype.card (Tuple ↥(outside x) s):ℝ) * w.imageMass z v - 1| ≤
            ((Fintype.card V-j:ℕ):ℝ)^(-5:ℝ) ∧
          1 / (2 * (Fintype.card (Tuple ↥(outside x) s):ℝ)) ≤ w.imageMass z v

end WordBall


end
