import Lax998107Proofs.DiameterBatch042
import Lax998107Proofs.DiameterBatch025
import Lax998107Proofs.DiameterBatch037
import Lax998107Proofs.DiameterBatch029
import Lax998107Proofs.DiameterBatch039

namespace Lax998107Proofs

-- HexCodeWords.lean
section

/-! # Many lists from a linear number of labels

Using 16 letters per position gives 2^k words of length k at
distance greater than k/2. We prove this by weighting each
coincidence by 16. Summing over words then factors by position,
so no estimate of a binomial tail is needed. -/
namespace Hexagon.Code
open Finset

abbrev Letter := Fin 16
abbrev Word (k : ℕ) := Fin k → Letter

variable {k q : ℕ}

def diff (x y : Word k) : Finset (Fin k) := univ.filter fun i => x i ≠ y i

lemma diff_comm (x y : Word k) : diff x y = diff y x := by
  ext
  simp [diff,ne_comm]

def weight (x y : Word k) : ℕ := ∏ i, if x i = y i then 16 else 1

lemma total (x : Word k) : ∑ y, weight x y = 31^k := by
  have hc (a : Letter) : (∑ b : Letter, if a = b then (16:ℕ) else 1) = 31 := by
    have hh (b : Letter) : (if a = b then 16 else 1 : ℕ) = 1 + (if a = b then 15 else 0) := by
      split <;> decide
    simp [hh,sum_add_distrib,Letter]
  unfold weight
  rw [← Fintype.prod_sum (κ:= fun _ : Fin k => Letter) (fun i b => if x i = b then (16:ℕ) else 1)]
  simp [hc]

lemma near (x y : Word k) (h : 2*(diff x y).card ≤ k) : 4^k ≤ weight x y := by
  let A := univ.filter fun i => x i = y i
  have ha : A.card+(diff x y).card = k := by
    simpa only [card_univ,Fintype.card_fin,A,diff,ne_eq] using
      card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
  have he : weight x y = 4^(2*A.card) := by
    unfold weight
    rw [← prod_filter,prod_const,pow_mul]
    exact congrArg (fun a : ℕ => a^A.card) (by decide : 16 = 4^2)
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma fresh (hq : q < 2^k) (f : Fin q → Word k) :
    ∃ y : Word k, ∀ a, k < 2*(diff (f a) y).card := by
  by_contra! h
  have he (y : Word k) : 4^k ≤ ∑ a, weight (f a) y := by
    obtain ⟨a,ha⟩ := h y
    exact (near _ _ ha).trans (single_le_sum (f:=fun i => weight (f i) y)
      (fun _ _ => Nat.zero_le _) (mem_univ a))
  have hu := sum_le_sum (s:=univ) fun y _ => he y
  rw [sum_comm] at hu
  simp only [total,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,
    Word,Letter] at hu
  have hh : q*31^k < 16^k*4^k := calc
    _ < 2^k*31^k := Nat.mul_lt_mul_of_pos_right hq (by positivity)
    _ ≤ _ := by rw [← mul_pow,← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  exact hh.not_ge hu

def Far (f : Fin q → Word k) : Prop := ∀ a b, a ≠ b → k < 2*(diff (f a) (f b)).card

theorem family (hq : q ≤ 2^k) : ∃ f : Fin q → Word k, Far f := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun a => a.elim0⟩
  | succ q ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    obtain ⟨y,hy⟩ := fresh (show q < 2^k from hq) f
    refine ⟨Fin.cons y f,?_⟩
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hab rfl).elim
    · rename_i b
      simpa only [Fin.cons_zero,Fin.cons_succ,diff_comm y] using hy b
    · rename_i a
      simpa only [Fin.cons_zero,Fin.cons_succ] using hy a
    · rename_i a b
      simpa only [Fin.cons_succ] using hf a b (fun h => hab (congrArg Fin.succ h))

end Hexagon.Code


end

-- HexCutLevels.lean
section

/-! # An absolute deviation estimate for the expansion invariant

The finite level-set and median arguments below specialize the proofs
from Gap to counting measure. We need first powers here, so no
Cauchy–Schwarz loss is necessary. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

private lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2*(univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2*(univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2*(U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w,hw,hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w,mem_filter.mpr ⟨hw,by simp [he]⟩⟩
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image f hA
    refine ⟨f v,(mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2*B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2*(U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _,hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|

private lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t*u)-(b-t*v)| + t*|u-v| := by
  rcases hu with ⟨rfl,rfl⟩ | ⟨ha',rfl⟩ <;> rcases hv with ⟨rfl,rfl⟩ | ⟨hb',rfl⟩
  · simp
  · simp [abs_of_nonneg hb,abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t*1)-(b-t*1) = a-b by ring]
    simp

private theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ*(∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w,hw,hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx,by simp [bit,hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (hf x),by simp [bit,hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he,hb'⟩ | ⟨hle,hb'⟩
      · simp [he,hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r,bit,hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card:ℝ) := by
      simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum,hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec,mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩) (hf x)
    simp [hzero,variation,Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt


lemma split_abs (a b m : ℝ) :
    |max (a-m) 0-max (b-m) 0|+|max (m-a) 0-max (m-b) 0| = |a-b| := by
  rcases le_total a m with ha|ha <;> rcases le_total b m with hb|hb
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_right (by linarith : b-m ≤ 0),
      max_eq_left (by linarith : 0 ≤ m-a),max_eq_left (by linarith : 0 ≤ m-b),
      show (m-a)-(m-b) = b-a by ring, abs_sub_comm b]
    simp
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_left (by linarith : 0 ≤ m-a),max_eq_right (by linarith : m-b ≤ 0),
      abs_of_nonpos (by linarith : 0-(b-m) ≤ 0), abs_of_nonneg (by linarith : 0 ≤ m-a-0),
      abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m),max_eq_right (by linarith : b-m ≤ 0),
      max_eq_right (by linarith : m-a ≤ 0),max_eq_left (by linarith : 0 ≤ m-b),
      abs_of_nonneg (by linarith : 0 ≤ a-m-0),abs_of_nonpos (by linarith : 0-(m-b) ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m),max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_right (by linarith : m-a ≤ 0),max_eq_right (by linarith : m-b ≤ 0),
      show (a-m)-(b-m) = a-b by ring]
    simp

lemma median_bound {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) :
    ∃ m : ℝ, (∑ x, |f x-m|) ≤ 4*variation p f := by
  obtain ⟨m,ha,hb⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu := coarea p (1/4) h u (fun _ => le_max_right _ _)
    (by simpa [u,sub_pos] using ha)
  have hv := coarea p (1/4) h v (fun _ => le_max_right _ _)
    (by simpa [v,sub_pos] using hb)
  have he : variation p u + variation p v = variation p f := by
    unfold variation Prob.E
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_add,← sum_add_distrib]
    exact congrArg (p.w g * ·) (sum_congr rfl fun x _ => split_abs _ _ _)
  have hsum : ∑ x, |f x-m| = ∑ x, u x + ∑ x, v x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases le_total (f x) m with h₁|h₁
    · simp [u,v,max_eq_left (sub_nonneg.mpr h₁),max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr h₁)]
    · simp [u,v,max_eq_left (sub_nonneg.mpr h₁),max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact ⟨m,by linarith only [hu,hv,he,hsum]⟩

lemma deviation {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) (d : ℝ)
    (hd : ∑ x, f x = (Fintype.card (Tuple V k):ℝ)*d) :
    (∑ x, |f x-d|) ≤ 8*variation p f := by
  obtain ⟨m,hm⟩ := median_bound h f
  have hu := abs_sum_le_sum_abs (s:=univ) (f:=fun x => f x-m)
  rw [sum_sub_distrib,hd,sum_const,card_univ,nsmul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm d m] at hu
  have hl := sum_le_sum (s:=univ) fun x _ => abs_sub_le (f x) m d
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hl
  linarith only [hu,hm,hl]

end
end Hexagon.Start



end

-- HexCutMarginal.lean
section

/-! # Counting completions on any prescribed positions

Sum the errors over each fibre before taking absolute values. This costs
no factor depending on the length of the tuple or the size of a fibre. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}

variable {r : ℕ}

def completions (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) : ℝ :=
  (E.filter fun z => i.trans z = x).card

lemma completion_sum (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    ∑ x, completions E i x = E.card := by
  unfold completions
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter E univ (fun z => i.trans z)]
  simp

lemma completion_fiber (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) :
    completions E i x = ∑ z, if i.trans z = x then bit E z else 0 := by
  unfold completions
  rw [← sum_filter]
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext z
  simp [and_comm]

lemma completion_move (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k)
    (g : Equiv.Perm V) :
    completions E i (onTuple k g x) =
      ∑ z, if i.trans z = x then bit E (onTuple r g z) else 0 := by
  rw [completion_fiber,← Equiv.sum_comp (onTuple r g)]
  refine sum_congr rfl fun z _ => ?_
  have h : i.trans (onTuple r g z) = onTuple k g (i.trans z) :=
    Function.Embedding.ext fun _ => rfl
  simp only [h,Equiv.apply_eq_iff_eq]

lemma completion_variation (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    variation σ (completions E i) ≤ boundary σ E := by
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  have hh (P : Prop) [Decidable P] (a b : ℝ) :
      |(if P then a else 0)-(if P then b else 0)| = if P then |a-b| else 0 := by
    split <;> simp
  simp only [completion_move]
  simp only [completion_fiber,← sum_sub_distrib]
  refine (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  simp [hh,changeSum]

def meanDegree (E : Finset (Tuple V r)) (k : ℕ) : ℝ :=
  E.card/(Fintype.card (Tuple V k):ℝ)

theorem marginal (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (h : Expands σ k) :
    (∑ x, |completions E i x - meanDegree E k|) ≤ 8*boundary σ E := by
  refine le_trans (deviation h _ _ ?_) (mul_le_mul_of_nonneg_left
    (completion_variation E i) (by norm_num))
  rw [completion_sum]
  by_cases hp : E.Nonempty
  · obtain ⟨x,_⟩ := hp
    have hk : 0 < (Fintype.card (Tuple V k):ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i.trans x⟩)
    unfold meanDegree
    field_simp
  · simp [meanDegree,not_nonempty_iff_eq_empty.mp hp]

theorem omitted_bound (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r)
    (h : Expands σ k) {a : ℝ} (ha : 0 ≤ a) :
    a*(discard E a i).card ≤ (1+a)*(8*boundary σ E) := by
  let H := heavy E a i
  have hdis : (discard E a i).card = ∑ x ∈ H, (E.filter fun z => i.trans z = x).card := by
    rw [sum_card_fiberwise_eq_card_filter E H (fun z => i.trans z)]
    rfl
  rw [hdis,Nat.cast_sum,mul_sum]
  have hb := (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (f:=fun x => |completions E i x - meanDegree E k|) (fun _ _ _ => abs_nonneg _)).trans
    (marginal E i h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hc := (mem_filter.mp hx).2
  rw [mul_div_assoc] at hc
  change (1+a)*meanDegree E k < completions E i x at hc
  change a*completions E i x ≤ _
  linarith only [hc,mul_le_mul_of_nonneg_left (le_abs_self (completions E i x - meanDegree E k))
    (show 0 ≤ 1+a by linarith)]

end
end Hexagon.Start



end

-- HexImpossible.lean
section

/-! # Excluding a law after removal of small rotations

At most 128^(d²) labels are needed in dimension ≤ d. When the
number of labels is small, delete repeated prefixes. Otherwise
take the small-ball exponent p = floor(d²/(64000 log n)).
-/
namespace Hexagon
open RotationWord HexRotation Finset Twenty Module Real
open scoped RealInnerProductSpace
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ}
    {n D d p : ℕ} {h u t : ℝ}

theorem label_lower (b : Budget n D u) (hd : finrank ℝ E ≤ d)
    (h41 : Relations A D (error D)) (hu : ‖t‖ ≤ u)
    (hh : Hyp w (fun a => t • A.step a) D p (u^2)) :
    ((offset (u^2) p+(D:ℝ)/2)/(offset (u^2) p+1))^p ≤ ((128^(d^2):ℕ):ℝ) := by
  obtain ⟨c,hc⟩ := HexRotation.classes A hd h41
  let f (q : Fin D → J) : {v : List J // v.length ≤ D} := ⟨readWord D q, by simp⟩
  have aux (q s : Fin D → J) (he : c (f q) = c (f s)) :
      ‖t • A.shift (readWord D q) - t • A.shift (readWord D s)‖ ≤ 1 := by
    rw [← smul_sub,norm_smul]
    refine (mul_le_mul hu (hc _ _ he).2 (norm_nonneg _) b.pos.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by norm_num : (2:ℝ) ≤ 4) (error_nonneg _)) b.pos.le).trans b.error_small
  have h := encoding_card hh (fun _ => by simp [readWord,Action.shift])
    (A.predictable t D) univ (fun q => c (f q)) (fun _ _ => mem_univ _)
    (fun q s _ _ => aux q s)
  simpa only [card_univ,Fintype.card_fin] using h

theorem spread_impossible (b : Budget n D u) (hl : 0 < log n)
    (h₀ : 1/log n ≤ h) (hr : (d:ℝ) ≤ 2/h)
    (hd : finrank ℝ E ≤ d) (hx : 1 ≤ (d:ℝ)*(h/2)*u)
    (m : Spread A w D d u (h/2) (4*log n*h^2)) (h41 : Relations A D (error D)) :
    False := by
  rcases multiplicity b hl h₀ hr with hc|⟨p,hp,hu,hp',hc⟩
  · exact small_impossible A w b hd hc hx m.nn m.total m.jump m.mean m.variance h41
  obtain ⟨t,ht,he⟩ := rescale b.large hx
  have ha := label_lower b hd h41 ht (m.normalized b hp hp' ht he)
  exact (pow_lt_pow_left₀ (b.high_ratio hu) b.pos.le (by omega : p ≠ 0)).not_ge (ha.trans hc)

end Hexagon


end

-- HexLastApprox.lean
section

/-! # Reaching an accurate law once the fixed-point maximum drops

The same tuple law used to reach all images also gives full accuracy
at negligible extra cost in the first range. -/
open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten WordBall Sixteen
namespace Hexagon.Early
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W U D : ℕ} {σ : Prob V}

private theorem amplified {k q : ℕ} {L : ℝ} (hL : 100000000 ≤ L)
    (hk : (k : ℝ) ≤ 5 * L^4) (hq : q = ⌈100 * L⌉₊) (W : ℕ) :
    2*(20*k+1)*(k*(q*(W+rad W L 10))) ≤ rad W L 100 := by
  have h : 0 ≤ L := by linarith only [hL]
  have hc : (q : ℝ) ≤ 101*L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100*L by positivity)).le.trans (by linarith only [hL])
  have hk' : 20*(k : ℝ)+1 ≤ 101 * L^4 := by
    linarith only [hk,one_le_pow₀ (by linarith only [hL] : 1 ≤ L) (n := 4)]
  have hw : (W:ℝ) ≤ rad W L 10 := Nat.cast_le.mpr (rad_base W _ hL)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  calc
    _ ≤ 2*(101*L^4)*(5*L^4*(101*L*((rad W L 10:ℝ)+rad W L 10))) := by gcongr
    _ = 204020 * ((rad W L 10:ℝ)*L^9) := by ring
    _ ≤ 204020 * (rad W L (10+9):ℝ) :=
      mul_le_mul_of_nonneg_left (rad_real W 10 9 hL) (by norm_num)
    _ ≤ _ := by
      exact_mod_cast rad_factor W hL (by decide : 204020 ≤ 100000000) (by decide : 10+9 < 100)

theorem approximate (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V)^4)
    (hD : D = ⌊(1-eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V)^20 ≤ F)
    (hF' : F ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hσ : σ.Supported S (rad W (Real.log (Fintype.card V)) 10)) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    Sixteen.Ready S (rad W (Real.log (Fintype.card V)) 100) k := by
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
    refine Ten.budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p,hp,herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1/8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u,he',hu,hi⟩ := Law.Prob.amplify hs he (by norm_num) hp (20*k+1) (by omega)
  have hk : (k : ℝ) ≤ 5 * Real.log (Fintype.card V)^4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  refine ⟨u,fun g hg => ball_mono (amplified (q:=q) hL hk rfl W) (hu g hg),hi,
    (accurate_iff u k).mpr ?_⟩
  have hpow : (1/8:ℝ)^(20*k+1) ≤ 2 * Real.exp (-10*k) := calc
    _ ≤ Real.exp (-1/2)^(20*k+1) := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
    _ ≤ Real.exp (-10*k) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      linarith only
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  intro x f hf
  exact (he' x f hf).trans hpow

end
end Hexagon.Early

end

-- HexLastConcentration.lean
section

/-! # Simultaneous control of all movement classes

The sum of the squared discrepancies over all matrices dominates
every entry discrepancy at the same prefix. This avoids a separate
exceptional set for each pattern of prescribed images.
-/
namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall MatrixTransfer
open LayerNorm SupersetMap PrefixMixing
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i s D : ℕ}

omit [DecidableEq V] in
theorem rows_bound (hm : m ≤ Fintype.card V)
    (M : Rows (Entry V m s)) (hb : ∀ e, |M e| ≤ 1) :
    meanSq M ≤ ((Fintype.card V:ℝ)^s)^2 := by
  unfold meanSq
  rw [div_le_iff₀ (count_pos hm),← real_inner_self_eq_norm_sq,
    PiLp.inner_apply]
  calc
    _ ≤ ∑ _e : Entry V m s, (1:ℝ) := by
      refine sum_le_sum fun e _ => ?_
      simpa only [Real.inner_apply] using
        (show M e * M e ≤ 1 by nlinarith only [sq_abs (M e),hb e,abs_nonneg (M e)])
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_prod,
        Nat.cast_mul,Nat.cast_mul,card_layer,mul_comm (count V m),← pow_two]
      have hh : (Fintype.card (Tuple V s):ℝ) ≤ (Fintype.card V:ℝ)^s := by
        rw [label_card]
        exact_mod_cast Nat.descFactorial_le_pow _ _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
        (count_nonneg V m)

theorem frob_entry (E : Rows (Entry V i s)) (x : Tuple V i) (z t : Tuple V s) :
    E (index x,z,t)^2 ≤ frobSq (block E (index x)) := by
  have h : block E (index x) z t = E (index x,z,t) := by
    simp [block,z.injective,t.injective]
  rw [← h]
  unfold frobSq
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mem_univ (z : Fin s → V)))
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (t : Fin s → V))

theorem concentration (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hd : D ≤ Fintype.card V) (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w)
    (A : ℕ → Rows (Entry V m s)) (hA : ∀ d e, |A d e| ≤ 1)
    (p δ : ℝ) (hδ : 0 < δ)
    (hnum : (Fintype.card V+1:ℝ) *
        ((max (2*exp (-10*D)) (beta m i (D-2*s)))^2 * ((Fintype.card V:ℝ)^s)^2) ≤ p*δ^2) :
    ∃ G : Finset (Tuple V i), ((univ \ G).card:ℝ) ≤ p*Fintype.card (Tuple V i) ∧
      ∀ x ∈ G, ∀ d ≤ Fintype.card V, ∀ z t : Tuple V s,
        |relabel i σ.w (A d) (index x,z,t) -
          relabel i (uniformWeight _) (A d) (index x,z,t)| ≤ δ := by
  let n := Fintype.card V
  let K := (max (2*exp (-10*D)) (beta m i (D-2*s)))^2 * ((Fintype.card V:ℝ)^s)^2
  let c := (Fintype.card (Tuple V i):ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : 0 < Fintype.card (Tuple V i) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, c) = 1 := by
    unfold c
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  let E (d : ℕ) := relabel i (centeredWeight σ.w) (A d)
  let Z (x : Tuple V i) := ∑ d ∈ range (n+1), frobSq (block (E d) (index x))
  have hz (x : Tuple V i) (d : ℕ) : 0 ≤ frobSq (block (E d) (index x)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hZ (x : Tuple V i) : 0 ≤ Z x := sum_nonneg fun d _ => hz x d
  have hsum : c * ∑ x, Z x ≤ p*δ^2 := by
    unfold Z
    rw [sum_comm,mul_sum]
    refine le_trans ?_ hnum
    calc
      _ ≤ ∑ _d ∈ range (n+1), K := by
        refine sum_le_sum fun d _ => ?_
        rw [mean_block (E d) c hc1]
        exact (lemma_six hi hm hs hd σ.w σ.nonneg σ.total hinv (by positivity : 0 ≤ 2*exp (-10*D))
          (Accuracy.spectral σ.w hinv hmix) (A d)).trans
            (mul_le_mul_of_nonneg_left (rows_bound hm _ (hA d)) (sq_nonneg _))
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  let G := univ.filter fun x => Z x ≤ δ^2
  refine ⟨G,?_,?_⟩
  · have he := exceptional hc hδ Z hZ hsum
    have heq : univ \ G = univ.filter (fun x => δ^2 < Z x) := by ext; simp [G]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← heq] at he
    unfold c at he
    rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at he
    exact he
  intro x hx d hd' z t
  rw [← centered_entry]
  have h := (frob_entry (E d) x z t).trans ((single_le_sum
    (fun j _ => hz x j) (mem_range.mpr (Nat.lt_succ_of_le hd'))).trans (mem_filter.mp hx).2)
  change |E d (index x,z,t)| ≤ δ
  nlinarith only [h,sq_abs (E d (index x,z,t)),hδ,abs_nonneg (E d (index x,z,t))]

end
end Hexagon.Anchor

end

-- HexLastCover.lean
section

/-! # Covering the vertices on which a path distribution spreads

A vertex whose orbit is too small must cost at least one half in
the combined first and second moment test. One representative per
remaining orbit gives a short list.
-/
namespace Hexagon.Route
open Finset Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def score (b : ℝ) (p : V → ℝ) : ℝ :=
  (∑ y, p y)^2 + b*(∑ y, (p y)^2) - 2*(∑ y, p y) + 1

omit [DecidableEq V] in
theorem score_nn (b : ℝ) (hb : 0 < b) (p : V → ℝ) : 0 ≤ score b p := by
  unfold score
  linarith only [sq_nonneg ((∑ y, p y)-1),
    mul_nonneg hb.le (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))]

omit [DecidableEq V] in
theorem large_support (b : ℝ) (_hb : 0 < b) (p : V → ℝ) (T : Finset V)
    (h : score b p < 1/2) (hp : ∀ y, p y ≠ 0 → y ∈ T) : b ≤ 4*(T.card:ℝ) := by
  by_contra! hh
  have hs : (∑ y, p y)^2 ≤ T.card * ∑ y, (p y)^2 := by
    have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) p
    have ht : ∑ y ∈ T, p y = ∑ y, p y :=
      sum_subset (subset_univ _) fun y _ hn => Classical.byContradiction fun he => hn (hp y he)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have ht := mul_le_mul_of_nonneg_right hh.le
    (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))
  unfold score at h
  linarith only [h,hs,ht,sq_nonneg ((∑ y,p y)-1/2),sq_nonneg (∑ y,p y)]

theorem representatives (X Y : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4*(X.card:ℝ) ≤ D*b) (h : ∀ x ∈ Y, b ≤ 4*((X ∩ cls E x).card:ℝ)) :
    ∃ k : ℕ, (k:ℝ) ≤ D ∧ ∃ r : Fin k → V, ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  classical
  let T (x : V) := X ∩ cls E x
  let U := Y.image T
  have hd : (U : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb' hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb'
    have hx := (mem_cls _ _ _).mp (mem_inter.mp hz).2
    have hy := (mem_cls _ _ _).mp (mem_inter.mp hz').2
    have he := E.trans hx (E.symm hy)
    apply hne
    have heq : cls E x = cls E y := by
      ext a
      rw [mem_cls,mem_cls]
      exact ⟨E.trans (E.symm he),E.trans he⟩
    unfold T
    rw [heq]
  have hu : (U.biUnion id).card ≤ X.card := by
    apply card_le_card
    intro z hz
    obtain ⟨A,hA,hz⟩ := mem_biUnion.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    exact (mem_inter.mp hz).1
  rw [card_biUnion hd] at hu
  have hcost : (U.card:ℝ) ≤ D := by
    apply (mul_le_mul_iff_left₀ hb).mp
    have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
    rw [Nat.cast_sum] at hu'
    simp only [id_eq] at hu'
    have he : ∑ _A ∈ U, b ≤ ∑ A ∈ U, 4*(A.card:ℝ) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      exact h x hx
    rw [sum_const,nsmul_eq_mul,← mul_sum] at he
    linarith only [he,hu',hsize]
  have hex (A : ↥U) : ∃ y, T y = A.val := by
    obtain ⟨y,_,hy⟩ := mem_image.mp A.property
    exact ⟨y,hy⟩
  choose g hg using hex
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  refine ⟨U.card,hcost,g ∘ e,fun y hy => ?_⟩
  let A : ↥U := ⟨T y,mem_image_of_mem T hy⟩
  obtain ⟨j,hj⟩ := e.surjective A
  have hh : T (g A) = T y := hg A
  have hy' : b ≤ 4*((T y).card:ℝ) := h y hy
  have ht : 0 < (T y).card := Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hy',hb])
  obtain ⟨z,hz⟩ := card_pos.mp ht
  have hz' : z ∈ T (g A) := hh.symm ▸ hz
  refine ⟨j,?_⟩
  rw [Function.comp_apply,hj]
  exact E.trans ((mem_cls _ _ _).mp (mem_inter.mp hz').2)
    (E.symm ((mem_cls _ _ _).mp (mem_inter.mp hz).2))

theorem extract (X : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4*(X.card:ℝ) ≤ D*b) (p : V → V → ℝ)
    (hp : ∀ x ∈ X, ∀ y, p x y ≠ 0 → y ∈ X ∧ E.r x y)
    (hs : ∑ x ∈ X, score b (p x) ≤ (X.card:ℝ)/200) :
    ∃ k : ℕ, (k:ℝ) ≤ D ∧ ∃ (r : Fin k → V) (Y : Finset V),
      99*X.card ≤ 100*Y.card ∧ ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  let Y := X.filter fun x => score b (p x) < 1/2
  have h (x) (hx : x ∈ Y) : b ≤ 4*((X ∩ cls E x).card:ℝ) := by
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact large_support b hb _ _ hl fun y hy =>
      mem_inter.mpr ⟨(hp x hx y hy).1,(mem_cls _ _ _).mpr (hp x hx y hy).2⟩
  obtain ⟨k,hk,r,hr⟩ := representatives X Y E b D hb hsize h
  refine ⟨k,hk,r,Y,?_,hr⟩
  have hY : Y ⊆ X := filter_subset _ _
  have hy (x) (hx : x ∈ X \ Y) : 1/2 ≤ score b (p x) :=
    le_of_not_gt fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
  have hc := ((sum_le_sum hy).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun x _ _ => score_nn b hb (p x)))).trans hs
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hY,Nat.cast_sub (card_le_card hY)] at hc
  exact_mod_cast (show 99*(X.card:ℝ) ≤ 100*(Y.card:ℝ) by linarith only [hc])

end
end Hexagon.Route

end

-- HexLastEarly.lean
section

/-! # Paying for the first range

Charge each step against the two logarithms, allowing the charge on a
constant-radius step to be smaller by a factor of log log n.
-/
namespace Hexagon.Early
open Real Finset

theorem log_gap {L T U a : ℝ} (hl : 0 < L) (hp : 0 < T)
    (ha : 0 ≤ a) (hu : a ≤ L) (hg : T*L + (1/10^10)*T*a ≤ U*L) :
    (1/10^22)*a ≤ (log U - log T)*L := by
  let z := (1/10^10)*a/L
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_one hl).mpr (by linarith only [ha,hu])
  have hlog : z/2 ≤ log (1+z) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hz)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hz,hz']
  have he : T*(1+z) ≤ U := by
    rw [← mul_le_mul_iff_left₀ hl]
    unfold z
    field_simp
    linarith only [hg]
  have hm := log_le_log (by positivity) he
  rw [log_mul hp.ne' (by positivity)] at hm
  have ht := mul_le_mul_of_nonneg_right (show z/2 ≤ log U - log T by linarith only [hlog,hm]) hl.le
  unfold z at ht
  rw [div_right_comm,div_mul_cancel₀ _ hl.ne'] at ht
  linarith only [ht,ha]

theorem poly_log {L T : ℝ} (hL : 100000000 ≤ L) (ht : 0 < T) (hu : T ≤ 5*L^4) :
    log T ≤ 5*log L := by
  have h1 : 0 < L := by linarith only [hL]
  have h := log_le_log ht (hu.trans (show 5*L^4 ≤ L^5 by
    rw [pow_succ L 4,mul_comm (L^4) L]
    exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)))
  simpa only [log_pow,Nat.cast_ofNat] using h

theorem loop {L : ℝ} {W D : ℕ} (T : ℕ → ℝ) (Good : ℕ → ℕ → Prop) (Done : ℕ → Prop)
    (hL : 100000000 ≤ L) (hW : 1 ≤ W) (hinit : Good W D)
    (bounds : ∀ R d, W ≤ R → Good R d → ¬ Done R →
      1 ≤ T R ∧ 1 ≤ d ∧ log (T R)+log d ≤ 10*log L)
    (next : ∀ R d, W ≤ R → Good R d → ¬ Done R →
      (∃ U : ℕ, R ≤ U ∧ log U ≤ log R + 200*log L ∧ Done U) ∨
      ∃ (U e : ℕ) (b : ℝ), R < U ∧ b ≤ log L ∧ log U ≤ log R + 200*b ∧ Good U e ∧
        (1/10^22)*(b*log L) ≤ (log (T U)+log e-(log (T R)+log d))*L) :
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^27*L ∧ Done R := by
  classical
  have hl : 0 < L := by linarith only [hL]
  have ha : 0 < log L := log_pos (by linarith only [hL])
  let B := log W + 10^27*L
  let fee (R d : ℕ) := 10^25*(log (T R)+log d)*L
  let P (R : ℕ) := W ≤ R ∧ ∃ d, Good R d ∧ log R * log L ≤ log W * log L + fee R d
  by_contra! he
  have base : P W := by
    obtain ⟨ht,hd,_⟩ := bounds W D le_rfl hinit (he W le_rfl (by linarith only [hL]))
    have ht' := log_nonneg ht
    have hd' := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ D)
    exact ⟨le_rfl,D,hinit,le_add_of_nonneg_right (by unfold fee; positivity)⟩
  let F := (range (⌊exp B⌋₊+1)).filter P
  have mem (R : ℕ) (h : P R) (hb : log R ≤ B) : R ∈ F := by
    have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans h.1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))),h⟩
  obtain ⟨R,hR,hmax⟩ := F.exists_max_image id
    ⟨W,mem W base (by unfold B; linarith only [hL])⟩
  obtain ⟨hr,d,hd,hcost⟩ := (mem_filter.mp hR).2
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans hr)
  have hb : log R ≤ B := by
    have hm : R ≤ ⌊exp B⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
    exact (log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
  have hnd := he R hr hb
  obtain ⟨_,_,hdu⟩ := bounds R d hr hd hnd
  have hroom : log R + 200*log L ≤ B := by
    have hx := mul_le_mul_of_nonneg_right hdu hl.le
    have hy := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hl) ha.le
    unfold fee at hcost
    unfold B
    apply (mul_le_mul_iff_left₀ ha).mp
    linarith only [hx,hy,hcost,ha,mul_pos hl ha]
  rcases next R d hr hd hnd with ⟨U,hu,hlog,hs⟩ | ⟨U,e,b,hu,hb',hlog,hg,hinc⟩
  · exact he U (hr.trans hu) (hlog.trans hroom) hs
  have hpaid : log U * log L ≤ log W * log L + fee U e := by
    have h := mul_le_mul_of_nonneg_right hlog ha.le
    have hh : 0 ≤ b := by
      have hm := log_le_log hp (Nat.cast_le.mpr hu.le)
      linarith only [hlog,hm]
    unfold fee at hcost ⊢
    linarith only [h,hinc,hcost,mul_nonneg hh ha.le]
  have hub : log U ≤ B := by linarith only [hroom,hlog,hb']
  exact hu.not_ge (hmax U (mem U ⟨hr.trans hu.le,e,hg,hpaid⟩ hub))

end Hexagon.Early

end

-- HexLastField.lean
section

/-! # The two-step conditional estimate on a single point

The restriction-class contraction controls the second factor, except
on a small set of prefixes. The first factor is handled by the trace
at the initial prefix, uniformly over all initial prefixes.
-/

open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open Law Law.Prob WordBall BoundaryDecay StepBridge

open Ten TupleSplit
namespace Hexagon.Pairing
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i m D : ℕ}
    {G C : Type} [Fintype G] [Fintype C]


theorem field_bound (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m 1))
    (W : Walk G (Tuple V i) (Fin 1 → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin 1) (w g) z)
    (hmat : ∀ x (z t : Tuple V 1), J.matrix (fun g => postperm (Fin 1) (w g)) x z t =
        relabel i σ M (index x,z,t))

    (p δ lam r l B : ℝ) (hδ : 0 < δ) (hl : 0 < l)
    (hrate : lam + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2)))^2 * meanSq M ≤ p * δ^2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin 1 → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (htr : ∀ Q : Layer V m, (∑ z : V, M (Q,WordBall.single z,WordBall.single z)) ≤ B)
    (hi' : i < Fintype.card V) :
    ∃ a : Tuple V i → (Fin 1 → V) → ℝ,
      av (fun y : Tuple V (i+1) => a (left y) (right y)) ≤
        p + (l * B / ((Fintype.card V-i:ℕ):ℝ) + (r*Real.sqrt (Fintype.card V))^2/l) ∧
      ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
        (∀ x z, |f x z| ≤ 1) → ∀ x z, |(W.step^[2] f) x z| ≤ a x z := by
  let c := (Fintype.card (Tuple V i):ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : (∑ _x : Tuple V i, c) = 1 := by
    have hp : 0 < Fintype.card (Tuple V i) := by
      rw [label_card,Nat.descFactorial_pos]
      exact hi'.le
    unfold c
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  let R₁ := J.matrix (fun g => postperm (Fin 1) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  have hE : c * ∑ x, frobSq (R₁ x - Z x) ≤ p * δ^2 := by
    change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm (by omega : 2*1 ≤ D) hn σ hσ hone hinv hξ hmix M).trans hnum
  have hz : ∀ x v, harmonic prefixRow x v → form (Z x) v ≤ lam * PrefixMixing.sq v := by
    intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z,R₁,Pi.sub_apply,hmat,block,z.injective,t.injective,↓reduceDIte,
      E,centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x,z,t)) (relabel i (uniformWeight _) M (index x,z,t))
  let u := fun g => postperm (Fin 1) (w g)
  let E := fun x => frobSq (J.matrix u x - Z x)
  let bad := fun x => δ^2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ^2 < E x))
  have h0 (x : Tuple V i) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : Tuple V i) (hx : ¬ bad x) (v : (Fin 1 → V) → ℝ) (hv : harmonic prefixRow x v) :
      ∑ t, J.wt x t * PrefixMixing.sq (J.action u x v t) ≤ r^2 * PrefixMixing.sq v := by
    change J.energy u x v ≤ _
    rw [J.energy_eq_form]
    have hb := form_bound (J.matrix u x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ PrefixMixing.sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hz x v hv]
  have hstep := harmonic_step W prefixRow w hpref hsuf
  have hcontract (F : Tuple V i → (Fin 1 → V) → ℝ) (A : ℝ)
      (hF : Walk.GoodTest (harmonic prefixRow) F)
      (hA : ∀ y, PrefixMixing.sq (F y) ≤ A^2) (x : Tuple V i) (hx : ¬ bad x) :
      PrefixMixing.sq (W.step F x) ≤ (r*A)^2 := by
    apply row_bound (J.wt x) (J.action u x (W.step F x)) (fun t => F (J.Y x t))
      _ r A (J.wt_nonneg x) (J.wt_one x)
    · simpa only [PrefixMixing.sq,pow_two] using J.pairing u hsuf x F (W.step F x)
    · exact hsmall x hx _ (hstep F hF x)
    · exact fun _ => hA _

  let d (x : Tuple V i) (z : Fin 1 → V) := J.matrix u x z z
  let b (x : Tuple V i) : ℝ := if bad x then 1 else 0
  let R := (r*Real.sqrt (Fintype.card V))^2
  refine ⟨fun x z => W.avg b x + (l*d x z + R/l),?_,?_⟩
  · have htrace (x : Tuple V i) : (∑ z : V, d x (fun _ => z)) ≤ B := by
      refine le_trans ?_ (relabel_trace hi hm ⟨σ,hσ,hone⟩ M htr x)
      exact le_of_eq (sum_congr rfl fun z _ => hmat x (WordBall.single z) (WordBall.single z))
    rw [av_add,av_left hi']
    refine add_le_add ?_ (average hi' d hl.le (fun x z => diag_nonneg J u x z) htrace)
    rw [av,W.sum_avg]
    exact exceptional hc hδ E h0 hE
  · intro f hf hf1 x z
    refine two J u hsuf hl hf1 bad (sq_nonneg _) ?_ x z
    refine hcontract f (Real.sqrt (Fintype.card V)) hf ?_
    intro y
    rw [Real.sq_sqrt (by positivity)]
    simpa only [pow_one] using ConditionalMixing.bounded_sq (hf1 y)

variable {S : Finset (Equiv.Perm V)} {W F : ℕ}

theorem one_point (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (p δ r : ℝ) (hδ : 0 < δ)
    (hrate : singleRate S W m i F + δ ≤ r^2)
    (hnum : (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ^2)
    (l : ℝ) (hl : 0 < l) :
    let n := Fintype.card V
    let B := (F:ℝ)+(n:ℝ)^((1:ℝ)+m-exponent S W)
    meanTV (chunk S W σ 2) (i+1) ≤ meanTV (chunk S W σ 2) i +
      (p + (l*B/((n-i:ℕ):ℝ)+(r*Real.sqrt n)^2/l)) := by
  intro n B
  let u := BallMixing.weights (images S W m) (uniformWeight _)
  have hu (P : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u P l b := by
    unfold u BallMixing.weights uniformWeight
    split <;> positivity
  have h1 (P : Layer V m) (b : ↥(ball S W)) :
      ∑ l, u P l b = uniformWeight _ b := by simp [u,BallMixing.weights]
  have hag (P : Layer V m) (l : Tuple V m) (b c : ↥(ball S W))
      (hb : u P l b ≠ 0) (hc : u P l c ≠ 0) :
      ∀ v ∈ P.val, element S W b v = element S W c v := by
    have he (d : ↥(ball S W)) (hd' : u P l d ≠ 0) : images S W m P d = l := by
      by_contra hh
      simp [u,BallMixing.weights,hh] at hd'
    exact agree S W m P b c ((he b hb).trans (he c hc).symm)
  let J := ClassWalk.cells i m 1 hi hm (element S W) σ.w (uniformWeight _) σ.nonneg σ.total
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum u hu h1 hag
  have he := (mul_le_mul_of_nonneg_left (single_bound hs (by omega) hm hF)
      (sq_nonneg _)).trans hnum

  have hi' : i < Fintype.card V := by omega
  obtain ⟨a,hav,hpoint⟩ := field_bound hi hm hd hD σ.w σ.nonneg σ.total hinv
    (by positivity : 0 ≤ 2 * Real.exp (-10 * D)) (Accuracy.spectral σ.w hinv hmix)
    (M S W m 1) _ J (ClassWalk.move (element S W)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq (element S W) σ.w u J rfl) p δ _ r l B
    hδ hl hrate he (single_form hs hF hi hm hn) (fun Q => trace_le Q hs (by omega) hF) hi'
  have ha : Strong (chunk S W σ 2) i a := by
    intro f hf hf1 x z
    rw [chunk_E]
    exact hpoint f hf hf1 x z
  exact (ha.mean hi').trans (add_le_add le_rfl hav)

end
end Hexagon.Pairing

end

-- HexLastFirstChild.lean
section

/-! # Induction in the first range

The large child already crosses the final threshold, leaving no
further induction. A smaller child can pay for another application.
-/
namespace Hexagon.Induct
open Real Equiv WordBall Diameter Sixteen Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {H C : ℝ}

theorem first_child (h : Frame S) (hw : 1 ≤ W) (hC : 0 ≤ C)
    (hc : Child S W H (19*log (log (Fintype.card V)))) (ih : Recurse V H C) :
    let n := Fintype.card V
    ∃ U : ℕ, W ≤ U ∧ 4*(mark n:ℝ) ≤ exponent S U ∧
      ((log U ≤ log W + log n + (2/10000)*C*log n*gain n) ∨
       (log U ≤ log W + log n + (999/1000)*C*log n*gain n ∧
         Middle.target n ≤ exponent S U)) := by
  intro n
  obtain ⟨Y,P,hY,hsm,hlo,hcap,hs,hn,he,hcount⟩ := hc
  let N := Y.card
  let R := ⌊budget N C⌋₊
  have hcov : Covers P R := ih Y P hY hsm hs hn he
  have hl : 0 < log n := h.pos
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 9).trans (hY.trans_lt hsm))
  have ha : 100000 ≤ log (log n) := h.logs
  change 19*log (log n) ≤ log N at hlo
  have hN : 1 < log N := by linarith only [hlo,ha]
  have hupper : log N ≤ log n :=
    log_le_log (Nat.cast_pos.mpr ((by decide : 0 < 9).trans_le hY)) (Nat.cast_le.mpr hsm.le)
  have hg : gain N ≤ gain n :=
    log_le_log (by have := log_pos hN; positivity : 0 < 2+log (log N))
      (add_le_add_right (log_le_log (zero_lt_one.trans hN) hupper) _)
  have hg₀ : 0 < gain N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (gain_lower (le_trans (by decide) hY))
  have hR : 1 ≤ R := by
    apply Nat.le_floor
    rw [Nat.cast_one,budget,one_le_exp_iff]
    exact mul_nonneg (mul_nonneg hC (zero_lt_one.trans hN).le) hg₀.le
  have hRp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hlog (a : ℝ) (hb : log N ≤ a*log n) :
      log (2*W*R:ℕ) ≤ log W + log n + a*C*log n*gain n := by
    have hh : log R ≤ C*log N*gain N :=
      (log_le_iff_le_exp hRp).mpr (Nat.floor_le (exp_pos _).le)
    have hu : log R ≤ a*C*log n*gain n := by
      refine hh.trans ?_
      rw [show a*C*log n = C*(a*log n) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb hC) hg hg₀.le
        (mul_nonneg hC ((zero_lt_one.trans hN).le.trans hb))
    have hw' : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) hRp.ne',
      log_mul (by norm_num) hw'.ne']
    have h₂ : log 2 ≤ log n := by
      linarith only [show 100000000 ≤ log n from h.large,log_two_lt_d9]
    linarith only [hu,h₂]
  have hj := jump n N _ h.large hY hlo (hcount R hcov)
  refine ⟨2*W*R,(by omega : W ≤ 2*W).trans (Nat.le_mul_of_pos_right _ hR),hj.1,?_⟩
  rcases le_total (log N) (2/10000*log n) with hb|hb
  · exact Or.inl (hlog _ hb)
  right
  refine ⟨hlog _ hcap,le_trans ?_ (hj.2 hb)⟩
  rw [Middle.target,rpow_def_of_pos hp,exp_le_exp,← mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [ha])) hl.le

end Hexagon.Induct

end

-- HexLastFresh.lean
section

/-! # A finite exposure of arrows

An exposure remembers its endpoints. Its likelihood is unchanged
under every relabelling fixing the endpoints. Intersecting two
exposures just multiplies their indicators.
-/
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

structure Trace (V : Type) [Fintype V] [DecidableEq V] where
  seen : Finset V
  test : Perm V → ℝ
  nn : ∀ g, 0 ≤ test g
  le : ∀ g, test g ≤ 1
  loc : localOn seen test
  inv : ∀ t : Perm V, (∀ x ∈ seen, t x = x) → ∀ g, test (t*g*t⁻¹) = test g

namespace Trace

def nil (V : Type) [Fintype V] [DecidableEq V] : Trace V where
  seen := ∅
  test _ := 1
  nn _ := zero_le_one
  le _ := le_rfl
  loc _ _ _ := rfl
  inv _ _ _ := rfl

def both (A B : Trace V) : Trace V where
  seen := A.seen ∪ B.seen
  test g := A.test g * B.test g
  nn g := mul_nonneg (A.nn g) (B.nn g)
  le g := (mul_le_of_le_one_right (A.nn g) (B.le g)).trans (A.le g)
  loc g h he := by
    dsimp only
    rw [A.loc g h (fun x hx => he x (mem_union_left _ hx)),
      B.loc g h (fun x hx => he x (mem_union_right _ hx))]
  inv t ht g := by
    rw [A.inv t (fun x hx => ht x (mem_union_left _ hx)),
      B.inv t (fun x hx => ht x (mem_union_right _ hx))]

def push (A : Trace V) (x y : V) : Trace V where
  seen := insert x (insert y A.seen)
  test g := if g x = y then A.test g else 0
  nn g := by split; exact A.nn g; exact le_rfl
  le g := by split; exact A.le g; exact zero_le_one
  loc g h he := by
    dsimp only
    rw [he _ (mem_insert_self _ _),A.loc g h
      (fun z hz => he z (mem_insert_of_mem (mem_insert_of_mem hz)))]
  inv t ht g := by
    have hx : t⁻¹ x = x := by
      have h := ht _ (mem_insert_self _ _)
      exact (show t⁻¹ x = t⁻¹ (t x) by rw [h]).trans (t.symm_apply_apply x)
    have hy := ht _ (mem_insert_of_mem (mem_insert_self y _))
    have he : (t*g*t⁻¹) x = y ↔ g x = y := by
      rw [Perm.mul_apply,Perm.mul_apply,hx]
      exact (show t (g x) = y ↔ t (g x) = t y by rw [hy]).trans t.injective.eq_iff
    rw [A.inv t (fun z hz => ht z (mem_insert_of_mem (mem_insert_of_mem hz)))]
    exact if_congr he rfl rfl

def val (A : Trace V) (p : Prob V) := p.E A.test

theorem pos (A : Trace V) (p : Prob V) : 0 ≤ A.val p :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (A.nn g)

theorem bound (A : Trace V) (p : Prob V) : A.val p ≤ 1 :=
  le_trans (sum_le_sum (fun g _ => mul_le_of_le_one_right (p.nonneg g) (A.le g))) p.total.le

theorem close (A : Trace V) (w : Witness S R P) (hs : A.seen.card ≤ width (Fintype.card V)) :
    |A.val w.κ - A.val w.ρ| ≤ error (Fintype.card V) :=
  w.approx A.seen hs A.test A.loc (fun g => by rw [abs_of_nonneg (A.nn g)]; exact A.le _)

theorem sum_out (A : Trace V) (p : Prob V) (x : V) :
    ∑ y, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by simp [push]

theorem sum_in (A : Trace V) (p : Prob V) (y : V) :
    ∑ x, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  change (∑ x, p.w g * (if g x = y then A.test g else 0)) = _
  rw [Equiv.sum_comp g (fun x => p.w g * (if x = y then A.test g else 0))]
  simp

theorem transport (A : Trace V) (w : Witness S R P) (t : Perm V)
    (ht : fixes P t) (ha : ∀ v ∈ A.seen, t v = v) (x y : V) :
    (A.push (t x) (t y)).val w.ρ = (A.push x y).val w.ρ := by
  unfold val Prob.E
  rw [← (MulAut.conj t).toEquiv.sum_comp
    (fun g => w.ρ.w g * (A.push (t x) (t y)).test g)]
  refine sum_congr rfl fun g _ => ?_
  change w.ρ.w (t*g*t⁻¹) * (if (t*g*t⁻¹) (t x) = t y then A.test (t*g*t⁻¹) else 0) =
    w.ρ.w g * (if g x = y then A.test g else 0)
  rw [w.symm t ht g,A.inv t ha g]
  simp

theorem outside_sum (A : Trace V) (p : Prob V) (hp : ∀ g, p.w g ≠ 0 → fixes P g)
    {x : V} (hx : x ∈ outside P) : ∑ y ∈ outside P, (A.push x y).val p = A.val p := by
  refine (sum_subset (subset_univ _) ?_).trans (A.sum_out p x)
  intro y _ hy
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : p.w g = 0
  · simp [hg]
  have he : g x ≠ y := by
    rintro rfl
    apply hy
    rw [mem_outside] at hx ⊢
    intro j
    rw [← hp g hg j]
    exact fun h => hx j (g.injective h)
  simp [push,he]

theorem swap_fixed {x y : V} (hx : x ∈ outside P) (hy : y ∈ outside P) :
    fixes P (swap x y) := by
  intro j
  exact swap_apply_of_ne_of_ne (fun h => mem_outside.mp hx j h.symm)
    (fun h => mem_outside.mp hy j h.symm)

theorem diag_eq (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hy : y ∈ outside P) (hx' : x ∉ A.seen) (hy' : y ∉ A.seen) :
    (A.push y y).val w.ρ = (A.push x x).val w.ρ := by
  have h := A.transport w _ (swap_fixed hx hy)
    (fun z hz => swap_apply_of_ne_of_ne (fun he => hx' (he ▸ hz)) (fun he => hy' (he ▸ hz))) x x
  simpa only [swap_apply_left] using h

theorem edge (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hne : x ≠ y) :
    ((outside P).card-(A.seen.card:ℝ)-1)*(A.push x y).val w.ρ ≤ A.val w.ρ := by
  let T := outside P \ insert y A.seen
  have hcard : (outside P).card ≤ T.card + (A.seen.card+1) := by
    have hc := card_le_card (show outside P ⊆ T ∪ insert y A.seen by
      intro v hv
      by_cases h : v ∈ insert y A.seen
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
    exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
  have he (z) (hz : z ∈ T) : (A.push z y).val w.ρ = (A.push x y).val w.ρ := by
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have hne' : y ≠ z := fun he => hz' (he ▸ mem_insert_self _ _)
    have h := A.transport w _ (swap_fixed hx hz)
      (fun u hu => swap_apply_of_ne_of_ne (fun hu' => hx' (hu' ▸ hu))
        (fun hu' => hz' (mem_insert_of_mem (hu' ▸ hu)))) x y
    rwa [swap_apply_left,swap_apply_of_ne_of_ne hne.symm hne'] at h
  have hh := sum_congr rfl he
  rw [sum_const,nsmul_eq_mul] at hh
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => (A.push _ y).pos w.ρ)).trans_eq (A.sum_in w.ρ y))
  rw [hh]
  apply mul_le_mul_of_nonneg_right _ ((A.push x y).pos w.ρ)
  have hc : ((outside P).card:ℝ) ≤ (T.card:ℝ)+(A.seen.card+1) := by exact_mod_cast hcard
  linarith only [hc]

end Trace
end
end Hexagon.Route

end

-- HexLastGeneral.lean
section

/-! # Last-range counting for the induced nine-transitive actions

No assumption on the group closure or the size of the alphabet
is made here. -/
namespace Hexagon.Induct
open Equiv Real WordBall Diameter LowDegree Eleven Twelve Last
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

theorem counts_of_input (h : Frame S) (hd : 1/log (log (Fintype.card V)) ≤ δ)
    (hp : PrefixInput S W δ c₀) : Counts S W δ c₀ := by
  intro R hw ht hs T η k hf
  let n := Fintype.card V
  obtain ⟨P,hm,b,hb,H,hlen,hh,r,Y,hy,hcov⟩ := hp R hw ht hs hf
  have hn : 100 ≤ n := le_trans (by decide) h.degree
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n/log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hn',exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have hu : T ≤ exp (log n) := by
    rw [exp_log hn']
    exact Sixteen.exp_upper S R (by omega)
  have hkt : (k:ℝ) ≤ T :=
    (prefix_bounds hL hT hu (div_mul_cancel₀ _ hl.ne') rfl).2.2.1
  have hk : k ≤ (49*n+99)/100 := Nat.cast_le.mp
    (hkt.trans (cap h.symm (by omega) hs))
  have hc : OrbitCover S R P 100000 b := by
    refine ⟨H,hlen,hh,r,Y,?_,hcov⟩
    change 99*(n-k) ≤ 100*Y.card at hy
    change 49*n ≤ 100*Y.card
    omega
  refine ⟨_,b,hb,hm,?_⟩
  simpa only [Nat.cast_ofNat] using lemma_eleven h.symm hs (by omega) (by decide) hc

theorem gain_from_counts (h : Frame S) (hd : 1/log (log (Fintype.card V)) ≤ δ)
    (hcnt : Counts S W δ c₀) : GainExp S W δ (coefficient c₀) := by
  intro R hw ht
  by_cases hs : Small S (12*R)
  · exact Or.inl hs
  right
  let n := Fintype.card V
  let T := exponent S R
  let x := log T/log n
  have hn : 9 ≤ n := le_trans (by decide) h.degree
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n/log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hp,exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have htp := (exp_pos _).trans_le hT
  have hlog := (threshold hL hT).1
  have hx : 0 < x := div_pos (by linarith only [hlog]) hl
  have hco (r : ℝ) (hr : coefficient c₀ ≤ r) :
      T*(1+coefficient c₀*x) ≤ T*(1+r*x) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hr hx.le) _) htp.le
  by_cases hf : ((ball S R).card:ℝ)^(1+c₀*(x/100000000)) ≤ (ball S (9*R)).card
  · refine (hco _ (min_le_left _ _)).trans ?_
    apply le_trans _ (Sixteen.exp_mono S h.large (show 9*R ≤ 19*R by omega))
    have hb : (0:ℝ) < (ball S R).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_mem S R⟩)
    have hg := log_le_log (rpow_pos_of_pos hb _) hf
    rw [log_rpow hb] at hg
    rw [show c₀/100000000*x = c₀*(x/100000000) by ring]
    conv_lhs => rw [mul_comm,show T = exponent S R from rfl,exponent,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hg hl.le
  · obtain ⟨M,b,hb,hm,hg⟩ := hcnt R hw ht hs (lt_of_not_ge hf)
    refine (hco _ (min_le_right _ _)).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact centralizer_gain (by omega : 0 < n) hL hT (Sixteen.exp_upper S R hn)
      (show x*log n = log T from div_mul_cancel₀ _ hl.ne') rfl hb hm hg

theorem finish (h : Frame S) (hw : 1 ≤ W) (hc : 0 < c₀)
    (hT : Middle.target (Fintype.card V) ≤ exponent S W) (hr : Sixteen.Ready S W (mark (Fintype.card V)))
    (p : Prefix c₀) : Covers S (reach (Fintype.card V) W (cost (coefficient c₀))) := by
  let n := Fintype.card V
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.degree)
  have hL : 100000000 ≤ log n := h.large
  have ha : 2 ≤ log (log n) := by linarith only [show 100000 ≤ log (log n) from h.logs]
  have ht : (n:ℝ)^(1/log (log n)) ≤ exponent S W := by
    rw [rpow_def_of_pos hn,mul_one_div]
    exact hT
  have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ha
  have hg := gain_from_counts h le_rfl (counts_of_input h le_rfl (p S h W hw hT hr))
  have hu := of_gain_exp h.symm h.nine h.degree hw (coefficient_pos hc)
    (by positivity : 0 < (1:ℝ)/log (log n)) hd ht hg
  rw [one_div_one_div] at hu
  refine hu.mono (Nat.floor_mono ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (cost_pos (coefficient_pos hc)).le h.pos.le)
  exact log_le_log (by linarith only [ha]) (le_add_of_nonneg_left (by norm_num))

end Hexagon.Induct

end

-- HexLastKernel.lean
section

/-! # Two independent representatives of a restriction class

The quotient law below is taken before any relabelling. Its identity
mass is exactly the diagonal term in the collision calculation.
-/
namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
  {S : Finset (Perm V)} {R : ℕ}

def prob {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) : Prob V where
  w g := ∑ i, if f i = g then w i else 0
  nonneg _ := sum_nonneg fun i _ => by split; exact hn i; exact le_rfl
  total := by
    rw [sum_comm]
    simpa using ht

theorem prob_E {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (F : Perm V → ℝ) :
    (prob w f hn ht).E F = ∑ i, w i * F (f i) := by
  unfold Prob.E prob
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem prob_mem {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (g : Perm V) (hg : (prob w f hn ht).w g ≠ 0) :
    ∃ i, w i ≠ 0 ∧ f i = g := by
  by_contra! h
  apply hg
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · simp [h i hi]

abbrev Draw (S : Finset (Perm V)) (R m : ℕ) := Tuple V m × ↥(ball S R) × ↥(ball S R)

def qmass (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) : ℝ :=
  let u := RestrictionCount.weight S R Q
  u x.1 x.2.1 * u x.1 x.2.2 / (∑ k, u x.1 k)

def quotient (x : Draw S R m) : Perm V := x.2.2.val⁻¹*x.2.1.val

private theorem qmass_nn (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) :
    0 ≤ qmass S R Q x := by
  have h (b) : 0 ≤ RestrictionCount.weight S R Q x.1 b := by
    rw [RestrictionCount.weight_eq]
    split <;> positivity
  exact div_nonneg (mul_nonneg (h _) (h _)) (sum_nonneg fun _ _ => h _)

private theorem qmass_total (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    ∑ x, qmass S R Q x = 1 := by
  simp only [Fintype.sum_prod_type,qmass,ClassField.class_mass]
  rw [sum_comm]
  simp only [RestrictionCount.weight,BallMixing.weights,sum_ite_eq,mem_univ,↓reduceIte,uniformWeight_sum]

def kernel (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) : Prob V :=
  prob (qmass S R Q) quotient (qmass_nn S R Q) (qmass_total S R Q)

theorem kernel_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (Q : Layer V m) (g : Perm V)
    (hg : (kernel S R Q).w g ≠ 0) :
    g ∈ ball S (2*R) ∧ ∀ v ∈ Q.val, g v = v := by
  obtain ⟨⟨l,b,c⟩,hp,rfl⟩ := prob_mem _ _ (qmass_nn S R Q) (qmass_total S R Q) g hg
  have hb : images S R m Q b = l := by
    by_contra h
    simp [qmass,RestrictionCount.weight,BallMixing.weights,h] at hp
  have hc : images S R m Q c = l := by
    by_contra h
    simp [qmass,RestrictionCount.weight,BallMixing.weights,h] at hp
  refine ⟨quotient_mem hs b.property c.property,fun v hv => ?_⟩
  have he : b.val v = c.val v := agree S R m Q b c (hb.trans hc.symm) v hv
  change c.val⁻¹ (b.val v) = v
  rw [he]
  exact c.val.symm_apply_apply v

theorem kernel_one (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    (kernel S R Q).w 1 = RestrictionCount.diag S R Q := by
  change (∑ x : Draw S R m, if quotient x = 1 then qmass S R Q x else 0) = _
  simp only [Fintype.sum_prod_type,quotient,inv_mul_eq_one,Subtype.val_inj,
    sum_ite_eq',mem_univ,↓reduceIte]
  rfl

open MatrixTransfer
variable {i : ℕ}

def moved (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) : Prob V where
  w g := ∑ h : Perm V, ∑ Q : Layer V m, ClassWalk.coeff i m σ.w P h Q * (μ Q).w (h*g*h⁻¹)
  nonneg g := sum_nonneg fun h _ => sum_nonneg fun Q _ =>
    mul_nonneg (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q) ((μ Q).nonneg _)
  total := by
    rw [sum_comm]
    refine Eq.trans ?_ σ.total
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm,← ClassWalk.coeff_sum hi hm σ.w P h]
    refine sum_congr rfl fun Q _ => ?_
    rw [← mul_sum]
    have ht : (∑ g, (μ Q).w (h*g*h⁻¹)) = 1 :=
      ((MulAut.conj h).toEquiv.sum_comp (μ Q).w).trans (μ Q).total
    rw [ht,mul_one]

theorem moved_E (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) (f : Perm V → ℝ) :
    (moved hi hm μ σ P).E f = ∑ h : Perm V, ∑ Q : Layer V m,
      ClassWalk.coeff i m σ.w P h Q * (μ Q).E (fun g => f (h⁻¹*g*h)) := by
  unfold Prob.E moved
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← (MulAut.conj h).toEquiv.sum_comp (fun g => (μ Q).w g * f (h⁻¹*g*h)),mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change _ = _ * ((μ Q).w (h*g*h⁻¹) * f (h⁻¹*(h*g*h⁻¹)*h))
  simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]

theorem moved_symm (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (P : Tuple V i) (t : Perm V) (ht : fixes P t) (g : Perm V) :
    (moved hi hm μ (Prob.unif V) P).w (t*g*t⁻¹) =
      (moved hi hm μ (Prob.unif V) P).w g := by
  let c := ClassWalk.coeff i m (Prob.unif V).w P
  have ht' (h : Perm V) : onLayer i (h*t) (index P) = onLayer i h (index P) := by
    apply Subtype.ext
    change (index P).val.map (h*t).toEmbedding = (index P).val.map h.toEmbedding
    rw [index_val]
    ext v
    simp only [mem_map,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,he⟩
      exact ⟨P j,⟨j,rfl⟩,show h (P j) = v by rw [← ht j]; exact he⟩
    · rintro ⟨_,⟨j,rfl⟩,he⟩
      exact ⟨P j,⟨j,rfl⟩,show h (t (P j)) = v by rw [ht j]; exact he⟩
  change _ = ∑ h, ∑ Q, c h Q * (μ Q).w (h*g*h⁻¹)
  rw [← Equiv.sum_comp (Equiv.mulRight t) (fun h => ∑ Q, c h Q * (μ Q).w (h*g*h⁻¹))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun Q _ => ?_
  change c h Q * (μ Q).w (h*(t*g*t⁻¹)*h⁻¹) = c (h*t) Q * (μ Q).w (h*t*g*(h*t)⁻¹)
  simp only [c,ClassWalk.coeff,ht',mul_inv_rev,mul_assoc,Prob.unif,uniformWeight]

theorem moved_mem (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (σ : Prob V) (P : Tuple V i)
    (g : Perm V) (hg : (moved hi hm (kernel S R) σ P).w g ≠ 0) :
    fixes P g ∧ (σ.Supported S R → g ∈ ball S (4*R)) := by
  obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨Q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨hc,hg'⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨ha,hfix⟩ := kernel_mem hs Q _ hg'
  have hσ : σ.w h ≠ 0 := by
    intro he
    simp [ClassWalk.coeff,he] at hc
  have hsub : (onLayer i h (index P)).val ⊆ Q.val := by
    by_contra he
    simp [ClassWalk.coeff,he] at hc
  constructor
  · intro j
    have hj : P j ∈ (index P).val := by rw [index_val]; exact mem_image_of_mem P (mem_univ j)
    have hx : h (P j) ∈ Q.val := hsub (mem_map.mpr ⟨P j,hj,rfl⟩)
    have he := hfix _ hx
    simpa using he
  · intro hp
    have hmem := hp h hσ
    have hx := WordBall.mul_mem (inv_mem hs hmem) (WordBall.mul_mem ha hmem)
    rw [show 4*R = R+(2*R+R) by omega]
    simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using hx

theorem moved_one (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Prob V) (P : Tuple V i) (hn : 1 < Fintype.card V) :
    (moved hi hm (kernel S R) σ P).w 1 ≤ (Fintype.card V:ℝ)^((m:ℝ)-exponent S R) := by
  let b := (Fintype.card V:ℝ)^((m:ℝ)-exponent S R)
  refine le_trans ?_ (σ.E_const b).le
  refine sum_le_sum fun h _ => ?_
  rw [← ClassWalk.coeff_sum hi hm σ.w P h,sum_mul]
  refine sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_
    (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q)
  rw [mul_one,mul_inv_cancel,kernel_one]
  exact RestrictionCount.power_bound S R Q hn

end
end Hexagon.Anchor

end

-- HexLastMimicBound.lean
section

/-! # Choosing the auxiliary set for all prefix lengths

We can take m to be the integer part of T−1. Zero movement will
be removed by conditioning, so even a constant bound below one
on its mass would suffice. -/
namespace Hexagon.Anchor
open Real Induct LayerNorm
noncomputable section
variable {L T : ℝ} {i m s D n : ℕ}

theorem long_log (hl : 0 < L) (ha : 100000 ≤ log L) : 10^16 ≤ L := calc
  _ ≤ (1000:ℝ)^6 := by norm_num
  _ ≤ exp 10000 ^ 6 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
  _ ≤ _ := by
    rw [← exp_nat_mul,← le_log_iff_exp_le hl,Nat.cast_ofNat]
    linarith only [ha]

theorem gap (hL : 10^16 ≤ L) (hT : L^3 ≤ T) (ht : 6 ≤ log T)
    (hm : m = ⌊T-1⌋₊) (hi : (i:ℝ) ≤ (1-(log T/L)/100000000/4)*T) :
    i ≤ m ∧ 0 < (m:ℝ) ∧ (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hb : 10^11*L ≤ T := by
    have hh : 10^11 ≤ L^2 := by nlinarith only [hL]
    linarith only [mul_le_mul_of_nonneg_right hh hl.le,hT]
  have hp : 0 < T := by linarith only [hb,hl]
  have h₁ : (m:ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hb,hL])
  have h₂ : T-1 < (m:ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have h₃ := mul_le_mul_of_nonneg_right hi hl.le
  have h₄ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').le hp.le
  have h₅ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').ge hp.le
  have he : (m:ℝ) ≤ 10^9*L*((m:ℝ)-i) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂.le hl.le,h₃,h₄,h₅,
      mul_le_mul_of_nonneg_right ht hp.le,hb,hl]
  have hm' : 0 < (m:ℝ) := by linarith only [h₂,hb,hL]
  have hi' : i ≤ m := Nat.cast_le.mp (sub_nonneg.mp
    (pos_of_mul_pos_right (hm'.trans_le he) (by positivity)).le)
  exact ⟨hi',hm',by rwa [Nat.cast_sub hi']⟩

theorem decay (hL : 10^16 ≤ L) (hs : (s:ℝ) ≤ 11*L) (hD : L^4 ≤ D)
    (hm : 0 < (m:ℝ)) (hi : (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ)) :
    2*s ≤ D ∧ (max (2*exp (-10*D)) (beta m i (D-2*s)))^2 ≤ exp (-10000*L^2) := by
  have hl : 0 < L := by linarith only [hL]
  have h1 : L^2 ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L) (by decide)
  have h2 : 10^16*L^3 ≤ D := by
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L^3),hD]
  have h3 : L ≤ L^2 := by nlinarith only [hL]
  have hd : 2*s ≤ D := by
    exact_mod_cast (show 2*(s:ℝ) ≤ D by linarith only [hs,h2,h1,h3,hl])
  refine ⟨hd,?_⟩
  rcases max_choice (2*exp (-10*D)) (beta m i (D-2*s)) with he|he
  · rw [he]
    calc
      _ ≤ (exp 1 * exp (-10*D))^2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)) _
      _ ≤ _ := by
        rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
        linarith only [h2,h1,h3,hL]
  rw [he,beta_sq]
  let a := ((D-2*s+1:ℕ):ℝ)
  have ha : 10000*10^9*L^3 ≤ a := by
    unfold a
    rw [Nat.cast_add,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [h2,h1,h3,hs,hl]
  have hstep : max (1-a/m) 0 ≤ exp (-(a/m)) :=
    max_le (by linarith only [add_one_le_exp (-(a/m))]) (exp_pos _).le
  refine (pow_le_pow_left₀ (le_max_right _ _) hstep _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_mul,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg L),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (m-i))]

theorem costs (hn : 0 < (n:ℝ)) (hL : 10^16 ≤ log n) (hs : (s:ℝ) ≤ 11*log n)
    {a : ℝ} (hnn : 0 ≤ a) (ha : a ≤ exp (-10000*(log n)^2)) :
    ((n:ℝ)+1)*(a*((n:ℝ)^s)^2) ≤ error n*(error n^2)^2 ∧
    4*n*((n:ℝ)^s*error n^2) ≤ error n ∧ error n < 1 := by
  let L := log n
  change 10^16 ≤ L at hL
  change (s:ℝ) ≤ 11*L at hs
  change a ≤ exp (-10000*L^2) at ha
  have hl : 0 < L := by linarith only [hL]
  have h₂ : L ≤ L^2 := by nlinarith only [hL]
  have hb : (n:ℝ) = exp L := (exp_log hn).symm
  have hc : (n:ℝ)^s ≤ exp (11*L^2) := by
    rw [hb,← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs hl.le]
  have h4 : 4*(n:ℝ) ≤ exp (2*L) := by
    rw [two_mul,exp_add,hb]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp L,hL]) (exp_pos _).le
  have hplus : (n:ℝ)+1 ≤ exp (2*L) := by linarith only [h4,hb,add_one_le_exp L,hL]
  change ((n:ℝ)+1)*(a*((n:ℝ)^s)^2) ≤ exp (-1000*L^2)*(exp (-1000*L^2)^2)^2 ∧
    4*n*((n:ℝ)^s*exp (-1000*L^2)^2) ≤ exp (-1000*L^2) ∧ exp (-1000*L^2) < 1
  refine ⟨?_,?_,exp_lt_one_iff.mpr (by nlinarith only [hl])⟩
  · have hh := mul_le_mul ha (pow_le_pow_left₀ (by positivity) hc 2) (by positivity) (exp_pos _).le
    refine le_trans (mul_le_mul hplus hh (by positivity) (exp_pos _).le) ?_
    simp only [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₂,hl]
  · refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (exp_pos _).le).trans ?_
    simp only [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₂,hl]

end
end Hexagon.Anchor

end
