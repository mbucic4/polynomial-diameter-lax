import Lax998107Proofs.DiameterBatch022
import Mathlib.Data.Set.Finite.List
import Lax998107Proofs.DiameterBatch021
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.DiameterBatch019

namespace Lax998107Proofs

-- RotationWordConclusion.lean
section

/-! # Lemma 21. Counting the rotations of short words

The first two results provide labels and bound the number of classes
under a power hypothesis. The last result uses the order hypothesis
and the error bound (27) directly.
-/
namespace RotationWord
noncomputable section

variable {J E : Type*} [Finite J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) {n D d : ℕ}

abbrev Short (J : Type*) (D : ℕ) := {w : List J // w.length ≤ D^3}

omit [Finite J] in
def classes (hn : 2 ≤ n) (hD : n ≤ D) (hP : A.PowerBound (D^10) n (error D)) :
    Setoid (Short J D) where
  r := fun u v => A.close n u v
  iseqv := A.short_equivalence hn hD hP

end
end RotationWord

end

-- RotationWordMoments.lean
section

/-! # Rescaling the projected increments in (25)

In large dimension use the common factor √(8/(dh)). The estimates
are expressed as quadratic forms, so no choice of basis is involved.
-/
namespace RotationWord
open Finset Real Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Action J E} {w : J → ℝ} {n D d p : ℕ} {h u : ℝ}

/-- The letter law is restricted to its support. -/
structure Moments (A : Action J E) (w : J → ℝ) (D d : ℕ) (u h : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ 1/(D:ℝ)^8
  variance : 2/5*((d:ℝ)*h) ≤ ∑ a, w a * ‖A.step a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x,A.step a⟫^2) ≤ 7*h*‖x‖^2

end
end RotationWord

end

-- RotationWordEscape.lean
section

/-! # Forcing a displacement by choosing letters

For the small-dimensional case it is enough to choose at each step
a letter attaining at least the mean increase in squared norm.
This avoids introducing a measure on all the words.
-/
namespace RotationWord.Action
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) (w : J → ℝ) {K μ σ : ℝ}

omit [Fintype J] in
private lemma append_one (u : List J) (a : J) :
    A.shift (u ++ [a]) = A.shift u + A.rot u (A.step a) := by
  rw [shift_append,shift,shift,map_zero,add_zero]

lemma increasing_letter (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ μ)
    (hv : σ ≤ ∑ a, w a * ‖A.step a‖^2)
    (u : List J) (hu : ‖A.shift u‖ ≤ K) :
    ∃ a, ‖A.shift u‖^2 + σ - 2*K*μ ≤ ‖A.shift (u ++ [a])‖^2 := by
  let x := (A.rot u).symm (A.shift u)
  have hx : ‖x‖ ≤ K := by simpa only [x,LinearIsometryEquiv.norm_map] using hu
  have hi : -(K*μ) ≤ ⟪x,∑ a, w a • A.step a⟫ := by
    exact (neg_le_neg (mul_le_mul hx hm (norm_nonneg _) ((norm_nonneg _).trans hx))).trans
      (abs_le.mp (abs_real_inner_le_norm _ _)).1
  have he (a : J) : w a * ‖A.shift (u ++ [a])‖^2 =
      w a * ‖A.shift u‖^2 + 2*⟪x,w a • A.step a⟫ + w a * ‖A.step a‖^2 := by
    have he' : ⟪x,A.step a⟫ = ⟪A.shift u,A.rot u (A.step a)⟫ := by
      rw [← (A.rot u).inner_map_map]
      simp only [x,LinearIsometryEquiv.apply_symm_apply]
    rw [append_one,norm_add_sq_real,LinearIsometryEquiv.norm_map,real_inner_smul_right,he']
    ring
  have ha : ‖A.shift u‖^2 + σ - 2*K*μ ≤ ∑ a, w a * ‖A.shift (u ++ [a])‖^2 := by
    simp only [he,sum_add_distrib,← sum_mul,← mul_sum,← inner_sum,ht]
    linarith only [hi,hv]
  have hn : (univ : Finset J).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨a,_,ham⟩ := exists_max_image univ (fun a => ‖A.shift (u ++ [a])‖^2) hn
  refine ⟨a,ha.trans ?_⟩
  have h := sum_le_sum (s := univ) fun b hb =>
    mul_le_mul_of_nonneg_left (ham b hb) (hw b)
  rwa [← sum_mul,ht,one_mul] at h

theorem bounded_moment (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ μ)
    (hv : σ ≤ ∑ a, w a * ‖A.step a‖^2)
    (m : ℕ) (hK : ∀ u : List J, u.length ≤ m → ‖A.shift u‖ ≤ K) :
    (m:ℝ)*(σ - 2*K*μ) ≤ K^2 := by
  have h (j : ℕ) (hj : j ≤ m) :
      ∃ u : List J, u.length = j ∧ (j:ℝ)*(σ - 2*K*μ) ≤ ‖A.shift u‖^2 := by
    induction j with
    | zero => exact ⟨[],rfl,by simp [shift]⟩
    | succ j ih =>
      obtain ⟨u,hu,hu'⟩ := ih (by omega)
      obtain ⟨a,ha⟩ := A.increasing_letter w hw ht hm hv u (hK u (by omega))
      refine ⟨u ++ [a],by simp [hu],?_⟩
      rw [Nat.cast_succ]
      linarith only [hu',ha]
  obtain ⟨u,hu,he⟩ := h m le_rfl
  exact he.trans (pow_le_pow_left₀ (norm_nonneg _) (hK u hu.le) 2)

end
end RotationWord.Action

end

-- RotationWordShort.lean
section

/-! # Short class representatives in the small-dimensional case

Delete a segment when the two prefixes at its ends have the same
label. Right multiplication by the remaining suffix preserves the
operator distance.
-/
namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {w : List J} {r M n H : ℕ} {q δ : ℝ}

theorem shorten_once (c : {w : List J // w.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (hw : w.length ≤ r) (hl : M ≤ w.length) :
    ∃ v : List J, v.length < w.length ∧ A.close n v w := by
  let pre (i : Fin (w.length+1)) : {v : List J // v.length ≤ r} :=
    ⟨w.take i.val,by rw [List.length_take]; omega⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (pre i))
    (by rw [Fintype.card_fin,Fintype.card_fin]; omega)
  have ordered : ∃ i j : Fin (w.length+1), i.val < j.val ∧ c (pre i) = c (pre j) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := ordered
  refine ⟨w.take i.val ++ w.drop j.val,?_,?_⟩
  · rw [List.length_append,List.length_take,List.length_drop]
    omega
  · have h := hc _ _ he
    have hx : A.rot w = A.rot (w.take j.val) * A.rot (w.drop j.val) := by
      rw [← rot_append,List.take_append_drop]
    rw [close,rot_append,hx,gap_right]
    exact h

theorem short_representative (c : {w : List J // w.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (he : Equivalence (fun u v : {w : List J // w.length ≤ r} => A.close n u v))
    (hw : w.length ≤ r) : ∃ v : List J, v.length < M ∧ v.length ≤ r ∧ A.close n v w := by
  let good (i : ℕ) := ∃ u : List J, u.length = i ∧ u.length ≤ r ∧ A.close n u w
  have h : ∃ i, good i := ⟨_,w,rfl,hw,he.refl ⟨w,hw⟩⟩
  classical
  obtain ⟨u,hk,hu,huw⟩ := Nat.find_spec h
  refine ⟨u,?_,hu,huw⟩
  by_contra! hl
  obtain ⟨v,hv,hvu⟩ := A.shorten_once c hc hu hl
  have hvr := hv.le.trans hu
  have hvw : A.close n v w :=
    he.trans (x := ⟨v,hvr⟩) (y := ⟨u,hu⟩) (z := ⟨w,hw⟩) hvu huw
  exact Nat.find_min h (hv.trans_eq hk) ⟨v,rfl,hvr,hvw⟩

theorem shift_bound (hq : ∀ a, ‖A.step a‖ ≤ q) (u : List J) :
    ‖A.shift u‖ ≤ (u.length:ℝ)*q := by
  induction u with
  | nil => simp [shift]
  | cons a u ih =>
    rw [shift,List.length_cons,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith only [hq a,ih]

end
end RotationWord.Action

end

-- RotationWordEncoding.lean
section

/-! # Applying Lemma 20 to the labels in Lemma 21

A code for the rotations is also a code for the displacements, since
the latter vary by at most 4δ inside each fibre. Allow rescaling by
a real scalar before applying the small-ball estimate.
-/
namespace RotationWord
open Finset Twenty
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def readWord : ∀ j : ℕ, (Fin j → J) → List J
  | 0, _ => []
  | j+1, q => readWord j (fun i => q i.castSucc) ++ [q (Fin.last j)]

@[simp] lemma read_length (j : ℕ) (q : Fin j → J) : (readWord j q).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [readWord,ih]

lemma read_extend {j : ℕ} (q : Fin j → J) (a : J) :
    readWord (j+1) (extend q a) = readWord j q ++ [a] := by
  rw [readWord]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last]

namespace Action
variable (A : Action J E)

variable [Fintype J] {t B δ : ℝ} {n m p r M H : ℕ} {w : J → ℝ}

end Action
end
end RotationWord

end

-- RotationWordBranch.lean
section

/-! # Large orders from the projected block estimates

The projection P need only be contractive with a norm-preserving lift.
No symmetry assumption is needed on the projected law. We adjoin
formal inverses at zero probability.
-/
namespace RotationWord
open WordBall Finset
open scoped RealInnerProductSpace
noncomputable section

variable {J E F V : Type*} [Fintype J] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T d : ℕ} {h u : ℝ}

def signedWeight (w : J → ℝ) : J ⊕ J → ℝ := Sum.elim w (fun _ => 0)

end
end RotationWord

end

-- RotationWordWalk.lean
section

/-! # The large-order theorem for the projected walk

An index can label an entire block of steps. The projection and all
moment estimates are expressed in the ambient space.
-/
namespace RotationWord
open WordBall Walk Finset Real Module
open scoped RealInnerProductSpace
noncomputable section

variable {J F V : Type*} [Fintype J] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T d : ℕ} {h u : ℝ}

def walkHom (M : Walk.Model S F T) : Equiv.Perm V →* Rot F :=
  MonoidHom.mk' M.ρ (by
    intro g k
    ext x
    exact M.mul g k x)

end
end RotationWord

end

-- RotationWordProjected.lean
section

/-! # Applying polar compression to a conditioned block law -/
namespace RotationWord
open Walk WordBall Finset Real Module Five
open scoped RealInnerProductSpace
noncomputable section
variable {F V : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T : ℕ} {u h : ℝ}

def defectNorm (U : Submodule ℝ F) (V : Rot F) : ℝ :=
  ‖U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
    V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection‖

end
end RotationWord

end

-- SmallBallTailTrim.lean
section

/-! # Losses in the unnormalised moments on discarding a set of letters -/
namespace Twenty.Tail
open Finset
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {w : I → ℝ} {ε δ : ℝ}

theorem split_sum {F : Type*} [AddCommMonoid F] (g : I → Prop) [DecidablePred g] (f : I → F) :
    (∑ i ∈ univ.filter g, f i) + (∑ i, if g i then 0 else f i) = ∑ i, f i := by
  rw [sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : g i <;> simp [h]

theorem retained_mass (g : I → Prop) [DecidablePred g]
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (b : I → ℝ) (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ δ) :
    1 ≤ (∑ i ∈ univ.filter g, w i) + δ ∧ (∑ i ∈ univ.filter g, w i) ≤ 1 := by
  have he := (split_sum g w).trans ht
  refine ⟨he.symm.trans_le (add_le_add_right (le_trans (sum_le_sum ?_) htail) _),?_⟩
  · intro i _
    split
    · exact le_rfl
    · exact le_mul_of_one_le_right (hw i) (le_add_of_nonneg_right (sq_nonneg _))
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans_eq ht

theorem retained_mean [NormedSpace ℝ E] (g : I → Prop) [DecidablePred g] (b : I → ℝ) (Y : I → E)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, ‖Y i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ δ)
    (hm : ‖∑ i, w i • Y i‖ ≤ ε) :
    ‖∑ i ∈ univ.filter g, w i • Y i‖ ≤ ε + δ := by
  have he := split_sum g (fun i => w i • Y i)
  have hv : ‖∑ i, if g i then (0:E) else w i • Y i‖ ≤ δ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans htail)
    intro i _
    split
    · rw [norm_zero]
    · rw [norm_smul,Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [hp i,sq_nonneg (b i-1),sq_nonneg (b i)]) (hw i)
  rw [eq_sub_of_add_eq he]
  exact (norm_sub_le _ _).trans (add_le_add hm hv)

theorem retained_second (g : I → Prop) [DecidablePred g] (b : I → ℝ) (Y : I → E)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, ‖Y i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ δ) :
    (∑ i, w i * ‖Y i‖^2) ≤ (∑ i ∈ univ.filter g, w i * ‖Y i‖^2) + δ := by
  refine (split_sum g (fun i => w i * ‖Y i‖^2)).symm.trans_le
    (add_le_add_right (le_trans (sum_le_sum ?_) htail) _)
  intro i _
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hp i) 2).trans
      (le_add_of_nonneg_left zero_le_one)) (hw i)

end Twenty.Tail

end

-- SmallBallTailLoss.lean
section

/-! # Numerical effect of conditioning on the moments -/
namespace Twenty.Tail
open Real
variable {D h m : ℝ} {d : ℕ}

theorem loss (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D)
    (hm : 1 ≤ m + D^(-9:ℝ)) :
    0 < m ∧
    D^(-10:ℝ) + D^(-9:ℝ) ≤ m * D^(-8:ℝ) ∧
    2/5*((d:ℝ)*h) + D^(-9:ℝ) ≤ (d:ℝ)*h/2 - 3*D^(-10:ℝ) ∧
    6*h + 3*D^(-10:ℝ) ≤ m*(7*h) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hD' : 1 ≤ D := by linarith only [hD]
  have hD₀ : 0 < D := zero_lt_one.trans_le hD'
  have hp : 0 ≤ D^(-9:ℝ) := by positivity
  have he : D^(-10:ℝ) ≤ D^(-9:ℝ) := rpow_le_rpow_of_exponent_le hD' (by norm_num)
  have ha : D*(D^(-9:ℝ)) = D^(-8:ℝ) := by
    rw [show (-8:ℝ) = 1 + (-9:ℝ) by norm_num,rpow_add hD₀,rpow_one]
  have hb : D^2*D^(-9:ℝ) ≤ 1 := by
    rw [← rpow_natCast,← rpow_add hD₀]
    exact rpow_le_one_of_one_le_of_nonpos hD' (by norm_num)
  have hc : 100*D^(-9:ℝ) ≤ D^(-8:ℝ) :=
    (mul_le_mul_of_nonneg_right hD hp).trans_eq ha
  have he₁ : D^(-8:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hD' (by norm_num)
  have he₂ : D^(-8:ℝ) ≤ h := by
    rw [← ha]
    apply le_of_mul_le_mul_right _ hD₀
    linarith only [hb,hh]
  have hm' : 99/100 ≤ m := by linarith only [hc,he₁,hm]
  have hh' : 0 ≤ h := (show 0 ≤ D^(-8:ℝ) by positivity).trans he₂
  refine ⟨by linarith only [hm'],?_,?_,?_⟩
  · linarith only [he,hc,hp,mul_le_mul_of_nonneg_right hm'
      (show 0 ≤ D^(-8:ℝ) by positivity)]
  · linarith only [he,hc,hp,he₂,mul_le_mul_of_nonneg_right hd' hh']
  · linarith only [he,hc,hp,he₂,mul_le_mul_of_nonneg_right hm' hh']

end Twenty.Tail

end

-- TestAverage.lean
section

/-! # Mean error for a family of independent tests -/
namespace Four
open Finset Law Five
noncomputable section
variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq V] {s : ℕ}

theorem trial_marginal (w H : J → ℝ) (ht : ∑ j, w j = 1) (b : Fin s) :
    (∑ a : Fin s → J, trials w a * H (a b)) = ∑ j, w j * H j := by
  let f := fun (i : Fin s) (j : J) => w j * (if i = b then H j else 1)
  have h : (∏ i, ∑ j, f i j) = ∑ j, w j * H j := by
    rw [prod_eq_single b]
    · simp [f]
    · intro i _ hi
      simp [f,hi,ht]
    · simp
  rw [← h,Fintype.prod_sum (κ := fun _ : Fin s => J) f]
  refine sum_congr rfl fun a _ => ?_
  unfold f trials
  rw [prod_mul_distrib]
  simp

theorem trials_cost (w H : J → ℝ) (ht : ∑ j, w j = 1) :
    (∑ a : Fin s → J, trials w a * ∑ i, H (a i)) = (s:ℝ) * ∑ j, w j * H j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have he := trial_marginal (s := s) w H ht
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

def testError (ν : Prob V) (f : V → ℕ) (a : Equiv.Perm V → V → ℕ) : ℝ :=
  ν.E fun g => ∑ x, |(f x:ℝ) - a g (g x)|

end
end Four

end

-- OneTest.lean
section

/-! # A single test suffices

The starting labels have arbitrary finite index set I. All trials share
them, and trial i uses five more points. The predictor only sees the
images of these points and the point at which it is evaluated.
-/
namespace Four
open Finset Five Law
noncomputable section

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] {s C : ℕ}

abbrev LabelSet (I : Type*) (s : ℕ) := I ⊕ (Fin s × Fin 5)

def labels (P : I → V) (Z : J → Fin 5 → V) (q : Fin s → J) :
    Fin (Fintype.card (LabelSet I s)) → V :=
  (Sum.elim P (fun a : Fin s × Fin 5 => Z (q a.1) a.2)) ∘
    (Fintype.equivFin (LabelSet I s)).symm

def predict (A : (I → V) → (Fin 5 → V) → V → ℕ)
    (Q : Fin (Fintype.card (LabelSet I s)) → V) (x : V) (i : Fin s) : ℕ :=
  let L := Q ∘ Fintype.equivFin (LabelSet I s)
  A (fun j => L (.inl j)) (fun k => L (.inr (i,k))) x

end
end Four

end

-- CountChange.lean
section

/-! # Perturbing counts of in-neighbors

An error in the starting set costs at most D edges. Graph errors are
counted only on rows that start in U. The estimate is deterministic.
-/
namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def incoming (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z,h x) ∈ A then 1 else 0

def rowChange (A B : Finset (V × V)) (h : Perm V) (z : V) : ℝ :=
  ∑ x, |bit A (z,x) - bit B (h z,h x)|

def setChange (U W : Finset V) (g : Perm V) : ℝ :=
  ∑ z, |bit U z - bit W (g z)|

def rowBound (A : Finset (V × V)) (D : ℝ) : Prop :=
  ∀ z, ((univ.filter (fun x => (z,x) ∈ A)).card:ℝ) ≤ D

theorem incoming_eq (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) :
    (incoming A U h x:ℝ) = ∑ z, bit U z * bit A (h z,h x) := by
  unfold incoming bit
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
  conv_rhs => rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem row_total {C : Finset (V × V)} {D : ℝ} (hc : rowBound C D)
    (g : Perm V) (z : V) : ∑ x, bit C (g z,g x) ≤ D := by
  rw [Equiv.sum_comp g (fun y => bit C (g z,y))]
  unfold bit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact hc _

private lemma entry_change (a b c u v : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    |u*b-v*c| ≤ u*(|a-b|+|a-c|) + |u-v| * c := by
  calc
    _ = |u*(b-c)+(u-v)*c| := by ring_nf
    _ ≤ |u*(b-c)| + |(u-v)*c| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hc]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hu) le_rfl
      rw [abs_sub_comm a b]
      exact abs_sub_le _ _ _

theorem change_counts (A B C : Finset (V × V)) (U W : Finset V) (h g : Perm V)
    {D : ℝ} (hc : rowBound C D) :
    (∑ x, |(incoming B U h x:ℝ) - incoming C W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange A B h z) + (∑ z ∈ U, rowChange A C g z) + D*setChange U W g := by
  let cost (z x : V) :=
    bit U z * (|bit A (z,x) - bit B (h z,h x)| + |bit A (z,x) - bit C (g z,g x)|) +
      |bit U z - bit W (g z)| * bit C (g z,g x)
  have hx (x : V) : |(incoming B U h x:ℝ) - incoming C W 1 (g x)| ≤ ∑ z, cost z x := by
    rw [incoming_eq,incoming_eq]
    simp only [Perm.one_apply]
    rw [← Equiv.sum_comp g (fun y => bit W y * bit C (y,g x)),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    unfold cost
    apply entry_change <;> unfold bit <;> split <;> norm_num
  have hz (z : V) : (∑ x, cost z x) ≤
      (if z ∈ U then rowChange A B h z + rowChange A C g z else 0) +
        D * |bit U z - bit W (g z)| := by
    unfold cost rowChange
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
    have ht := mul_le_mul_of_nonneg_left (row_total hc g z) (abs_nonneg (bit U z - bit W (g z)))
    rw [mul_comm _ D] at ht
    refine add_le_add ?_ ht
    by_cases hu : z ∈ U <;> simp [bit,hu]
  refine (sum_le_sum (s := univ) fun x _ => hx x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun z _ => hz z).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,← mul_sum]
  rfl

end
end Four

end

-- DrawGraph.lean
section

/-! # Independent graph labels and permutations

The random graph used for testing is indexed by hZ, where Z is a
uniform tuple and h has law σ. Reindexing Z preserves independence.
-/
namespace Four
open Finset Equiv LowDegree Law Five
noncomputable section

abbrev Family (V : Type*) := Tuple V 5 → Finset (V × V)
abbrev Draw (V : Type*) := Tuple V 5 × Perm V
variable {V : Type*} [Fintype V] [DecidableEq V]

def graphWeight (p : Prob V) (a : Draw V) : ℝ :=
  (Fintype.card (Tuple V 5):ℝ)⁻¹ * p.w a.2

def edgeCost (A : Family V) (a : Draw V) (z : V) : ℝ :=
  rowChange (A a.1) (A (onTuple 5 a.2 a.1)) a.2 z

def rowMean (A : Family V) (p : Prob V) (z : V) : ℝ :=
  ∑ a, graphWeight p a * edgeCost A a z

end
end Four

end

-- TestCost.lean
section

/-! # Mean cost of transporting a test

For a fixed U there are three contributions. Two are sums of row
means over U and the third is the mean transport error of U itself.
-/
namespace Four
open Finset Equiv LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def graphTest (A : Family V) (U : Finset V) (a : Draw V) (x : V) : ℕ :=
  incoming (A (onTuple 5 a.2 a.1)) U a.2 x

def prediction (A : Family V) (W : Perm V → Finset V) (a : Draw V) (g : Perm V) (y : V) : ℕ :=
  incoming (A (onTuple 5 g a.1)) (W g) 1 y

def predictionCost (A : Family V) (σ ν : Prob V) (U : Finset V)
    (W : Perm V → Finset V) : ℝ :=
  ∑ a, graphWeight σ a * testError ν (graphTest A U a) (prediction A W a)

end
end Four

end

-- EncodeGraph.lean
section

/-! # Recovering the test values from the images of labels -/
namespace Four
open Finset Law Equiv Five LowDegree
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {C s : ℕ}

def testLabels (a : Draw V) : Fin 5 → V := a.1

def lookupGraph (A : Family V) (Z : Fin 5 → V) : Finset (V × V) :=
  if h : Function.Injective Z then A ⟨Z,h⟩ else ∅

omit [Fintype V] in
lemma lookup_image (A : Family V) (Z : Tuple V 5) (g : Perm V) :
    lookupGraph A (g ∘ Z) = A (onTuple 5 g Z) := by
  unfold lookupGraph
  rw [dif_pos (g.injective.comp Z.injective)]
  rfl

def graphDecoder (A : Family V) (R : (I → V) → Finset V)
    (Y : I → V) (Z : Fin 5 → V) : V → ℕ :=
  incoming (lookupGraph A Z) (R Y) 1

def pairFailure (A : Family V) (σ : Prob V) (U : Finset V) (x y : V) : ℝ :=
  (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, σ.E (fun h =>
    if incoming (A Z) U h x = incoming (A Z) U h y then (1:ℝ) else 0)

end
end Four

end

-- AverageCost.lean
section

/-! # Estimating the prediction error by averaging over the initial labels -/
namespace Four
open Finset LowDegree Law Five Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Choose the starting labels before revealing any of the tests. -/
theorem choose_trial (w c : I → ℝ) (H : Finset I) {b : ℝ} (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hh : 1/2 ≤ ∑ i ∈ H, w i)
    (he : ∑ i, w i * c i ≤ b/3) :
    ∃ i ∈ H, c i ≤ b := by
  by_contra! h
  have h' : 1/2 * b ≤ ∑ i, w i * c i := by
    refine (mul_le_mul_of_nonneg_right hh hb.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hw i)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hw i) (hc i))
  linarith only [h',hb,he]

end
end Four

end
