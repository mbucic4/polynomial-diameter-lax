import Lax998107Proofs.DiameterBatch021
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.DiameterBatch019
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Lax998107Proofs.DiameterBatch003
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace Lax998107Proofs

-- RotationWordNumbers.lean
section

/-! # Choosing the commutator depth

We choose the least positive depth with 2^k ≥ n². This avoids
logarithms and gives a word-length bound 12 D³ n².
-/
namespace RotationWord
noncomputable section
variable {n D : ℕ}

lemma depth (hn : 2 ≤ n) (hD : n ≤ D) :
    ∃ j : ℕ, n^2 ≤ 2^(j+1) ∧ 6*D^3*2^(j+1) ≤ D^10 := by
  have h : ∃ j : ℕ, n^2 ≤ 2^(j+1) := by
    refine ⟨n^2,?_⟩
    rw [pow_succ 2 (n^2)]
    have := Nat.lt_two_pow_self (n := n^2)
    omega
  let j := Nat.find h
  refine ⟨j,Nat.find_spec h,?_⟩
  have hu : 2^(j+1) ≤ 2*n^2 := by
    cases he : j with
    | zero =>
      have := Nat.pow_le_pow_left hn 2
      norm_num
      omega
    | succ i =>
      have hi : i < Nat.find h := by change i < j; omega
      have := Nat.find_min h hi
      rw [pow_succ _ (i+1)]
      omega
  have ha : 2 ≤ D := hn.trans hD
  have hb : 12 ≤ D^5 := (by decide : 12 ≤ 2^5).trans (Nat.pow_le_pow_left ha 5)
  calc
    6*D^3*2^(j+1) ≤ 6*D^3*(2*D^2) := Nat.mul_le_mul_left _ (hu.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)))
    _ = 12*D^5 := by ring
    _ ≤ D^5*D^5 := Nat.mul_le_mul_right _ hb
    _ = D^10 := by ring

lemma size_bound (hD : 2 ≤ D) : 2*D^3 ≤ D^10 := by
  have h : 2 ≤ D^7 := (by decide : 2 ≤ 2^7).trans (Nat.pow_le_pow_left hD 7)
  exact (Nat.mul_le_mul_right (D^3) h).trans_eq (by ring)

def error (D : ℕ) : ℝ := 1/(D:ℝ)^200

lemma error_nonneg (D : ℕ) : 0 ≤ error D := by unfold error; positivity

lemma error_bound (hn : 2 ≤ n) (hD : n ≤ D) : (n:ℝ)^4 * error D ≤ 1/4 := by
  have hn' : (2:ℝ) ≤ D := by exact_mod_cast hn.trans hD
  have hd : (n:ℝ) ≤ D := by exact_mod_cast hD
  have hu : (4:ℝ) ≤ (D:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hn' 2)
  have hp : 0 < (D:ℝ) := by linarith only [hn']
  rw [error,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ (D:ℝ)^4 * D^2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4)
      hu (by norm_num) (by positivity)
    _ = (D:ℝ)^6 := by ring
    _ ≤ (D:ℝ)^200 := pow_le_pow_right₀ (by linarith only [hn']) (by decide)

lemma error_separation (hn : 2 ≤ n) (hD : n ≤ D) : 4*error D < 1/(n:ℝ)^2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (4:ℝ) ≤ (n:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) h 2)
  apply (lt_div_iff₀ (by linarith only [h'] : 0 < (n:ℝ)^2)).mpr
  have ha := mul_le_mul_of_nonneg_right h' (mul_nonneg (error_nonneg D) (sq_nonneg (n:ℝ)))
  linarith only [error_bound hn hD,ha]

end
end RotationWord

end

-- RotationWordBudget.lean
section

/-! # Comparing label counts with both dimension regimes

Write u for a jump bound. In the manuscript u = n^(10^9) and
D = n^(10^12). Keeping u explicit avoids fractional powers.
-/
namespace RotationWord
open Real Twenty
noncomputable section

structure Budget (n D : ℕ) (u : ℝ) : Prop where
  degree : 100 ≤ n
  lower : (n:ℝ) ≤ u
  time : u^16 ≤ (D:ℝ)
  log : 1000000000 * Real.log n ≤ Real.log u

namespace Budget
variable {n D d p : ℕ} {u : ℝ}

variable (h : Budget n D u)
include h

lemma large : 100 ≤ u := (show (100:ℝ) ≤ n by exact_mod_cast h.degree).trans h.lower

lemma one : 1 ≤ u := by linarith only [h.large]

lemma pos : 0 < u := by linarith only [h.large]

lemma to_time : u ≤ (D:ℝ) := (le_self_pow₀ h.one (by decide : 16 ≠ 0)).trans h.time

lemma hD : n ≤ D := by exact_mod_cast h.lower.trans h.to_time

lemma time_large : (100:ℝ) ≤ D := h.large.trans h.to_time

lemma time_one : (1:ℝ) ≤ D := h.one.trans h.to_time

lemma time_pos : (0:ℝ) < D := h.pos.trans_le h.to_time

lemma error_small : u * (4*error D) ≤ 1 := by
  have hd := h.time_pos
  rw [error,← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ (D:ℝ)*(D:ℝ) := mul_le_mul h.to_time (by linarith only [h.time_large])
      (by norm_num) hd.le
    _ ≤ (D:ℝ)^200 := by rw [← sq]; exact pow_le_pow_right₀ h.time_one (by decide)

lemma label_radius {M : ℕ} (hc : (M:ℝ) ≤ u) : (M:ℝ)*u + 4*error D ≤ u^3 := by
  have he : 4*error D ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) (error_nonneg D)) h.one).trans h.error_small
  linarith only [he,mul_le_mul_of_nonneg_right hc h.pos.le,one_le_pow₀ h.one (n := 2),
    mul_le_mul_of_nonneg_right h.large (sq_nonneg u)]

lemma drift : (D:ℝ)*u^2*(u*(1/(D:ℝ)^8)) ≤ 1/10 := by
  have hd := h.time_pos
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ = u^3*(D:ℝ)*10 := by ring
    _ ≤ (D:ℝ)^3*D*D := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le h.to_time _) hd.le)
      (by linarith only [h.time_large]) (by norm_num) (by positivity)
    _ = (D:ℝ)^5 := by ring
    _ ≤ (D:ℝ)^8 := pow_le_pow_right₀ h.time_one (by decide)

theorem escape {x : ℝ} (hx : 1 ≤ x*u) :
    (u^3)^2 < (D:ℝ)*(2/5*x - 2*u^3*(1/(D:ℝ)^8)) := by
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left (by linarith only [hx] : 0 ≤ x*u) h.pos
  have hu : u^8 ≤ (D:ℝ) := (pow_le_pow_right₀ h.one (by decide : 8 ≤ 16)).trans h.time
  linarith only [mul_le_mul_of_nonneg_right hu hx',
    mul_le_mul_of_nonneg_right hx (pow_nonneg h.pos.le 7),
    mul_le_mul_of_nonneg_right h.large (pow_nonneg h.pos.le 6),
    one_le_pow₀ h.one (n := 6),h.drift]

end Budget
end
end RotationWord

end

-- PolarSingular.lean
section

/-! # Orthonormal coordinates for an almost isometry

Only the injective case of the singular value decomposition is needed.
The lower bound on lengths makes normalization of every column valid. -/
namespace Polar
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

theorem singular (A : E →ₗ[ℝ] E) (he : ε < 1)
    (hl : ∀ x, (1-ε)*‖x‖ ≤ ‖A x‖) (hu : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ (e f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s : Fin (finrank ℝ E) → ℝ),
      (∀ j, 1-ε ≤ s j ∧ s j ≤ 1) ∧ ∀ j x, ⟪f j,A x⟫ = s j * ⟪e j,x⟫ := by
  let H := A.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖A (e j)‖
  have bounds (j) : 1-ε ≤ s j ∧ s j ≤ 1 := by
    have ha := hl (e j)
    have hb := hu (e j)
    rw [e.norm_eq_one,mul_one] at ha
    rw [e.norm_eq_one] at hb
    exact ⟨ha,hb⟩
  have pos (j) : 0 < s j := lt_of_lt_of_le (sub_pos.mpr he) (bounds j).1
  have eig (j) : A.adjoint (A (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪A (e j),A x⟫ = θ j * ⟪e j,x⟫ := by
    rw [← A.adjoint_inner_left,eig,real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have hh := gram j (e j)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at hh
    exact hh.symm
  let v (j) := (s j)⁻¹ • A (e j)
  have hv : Orthonormal ℝ v := by
    constructor
    · intro j
      rw [show v j = (s j)⁻¹ • A (e j) from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pos j))]
      exact inv_mul_cancel₀ (pos j).ne'
    · intro i j hij
      unfold v
      rw [real_inner_smul_left,real_inner_smul_right,gram,e.inner_eq_zero hij]
      ring
  have span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv.linearIndependent,Fintype.card_fin]
  let f := OrthonormalBasis.mk hv span
  refine ⟨e,f,s,bounds,?_⟩
  intro j x
  unfold f
  rw [OrthonormalBasis.coe_mk]
  unfold v
  rw [real_inner_smul_left,gram,sqval,← mul_assoc,sq,← mul_assoc,
    inv_mul_cancel₀ (pos j).ne',one_mul]

end
end Polar

end

-- MatrixEnergy.lean
section

/-! # The commutator inequality in Frobenius norm

The entrywise proof in RotationBound gives the estimate for families
indexed by finite ordinals. Here we express it for ordinary matrices
with the Frobenius norm, and prove the projection identities used below.
-/
namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def frob (X Y : Mat d) : ℝ := ∑ a, ∑ b, X a b * Y a b

def frame (A : Fin k → Mat d) : Prop :=
  ∀ i j, frob (A i) (A j) = if i=j then 1 else 0

def bracket (X Y : Mat d) : Mat d := X * Yᵀ - Yᵀ * X

end
end Rotation

end

-- MatrixEnergyOperator.lean
section

/-! # Comparing Frobenius and Euclidean operator norms

All unmarked norms of matrices are Frobenius norms. We use the operator
norm of the corresponding map on Euclidean space as a separate function.
-/
namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d : ℕ}

def op (X : Mat d) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖

def orthogonal (X : Mat d) : Prop := Xᵀ * X = 1 ∧ X * Xᵀ = 1

end
end Rotation

end

-- MatrixEnergyBasis.lean
section

/-! # Representing a rotation on a real inner product space by a matrix -/
namespace Rotation
open RotationWord Matrix Module
noncomputable section
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def inBasis (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) : Rot (Space d) :=
  (e.symm.trans X).trans e

def matrixOf (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) : Mat d :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (RotationWord.op (inBasis e X))

end
end Rotation

end

-- PolarCompression.lean
section

/-! # Replacing the compression of a rotation by an isometry -/
namespace Polar
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

/-- Coordinates for the real matrix estimates, including dimension zero. -/
def coordinates (U : Submodule ℝ E) : U ≃ₗᵢ[ℝ] Rotation.Space (finrank ℝ U) :=
  (stdOrthonormalBasis ℝ U).repr

end
end Polar

end

-- RotationWordPower.lean
section

/-! # Recovering a displacement from a nearly trivial power

The sum of the first m powers moves any vector by at most the sum of
the operator gaps from identity times its norm. For an error less than
m/2 the sum is bounded below, which is all the inversion we need.
-/
namespace RotationWord
open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Rot E} {m : ℕ} {δ : ℝ}

def orbitSum (X : Rot E) (m : ℕ) (v : E) : E := ∑ j ∈ range m, (X^j) v

theorem telescope (X : Rot E) (m : ℕ) (x : E) :
    orbitSum X m (X x - x) = (X^m) x - x := by
  induction m with
  | zero => simp [orbitSum,rot_one]
  | succ m ih =>
    unfold orbitSum at ih ⊢
    rw [sum_range_succ,ih,map_sub,pow_succ,rot_mul]
    abel

theorem orbit_inverse (hm : 1 ≤ m)
    (hs : (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)/2) (v : E) :
    ‖v‖ ≤ 2 * ‖orbitSum X m v‖ := by
  have he : ‖(∑ _j ∈ range m, v) - orbitSum X m v‖ ≤ (m:ℝ)/2 * ‖v‖ := by
    unfold orbitSum
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs (norm_nonneg v)))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_sub_rev]
    exact apply_gap _ 1 v
  have h₀ : ‖∑ _j ∈ range m, v‖ = (m:ℝ)*‖v‖ := by
    rw [sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
  have h := norm_add_le ((∑ _j ∈ range m, v) - orbitSum X m v) (orbitSum X m v)
  rw [sub_add_cancel,h₀] at h
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [h,he,mul_le_mul_of_nonneg_right hu (norm_nonneg v)]

theorem orbit_rotation (hm : 1 ≤ m)
    (hs : (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)/2)
    (hp : gap (X^m) 1 ≤ δ) : gap X 1 ≤ 2*δ := by
  have hδ := (gap_nonneg _ _).trans hp
  refine gap_le (by positivity) fun x => ?_
  have h := orbit_inverse hm hs (X x - x)
  rw [telescope] at h
  rw [rot_one,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((apply_gap (X^m) 1 x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg x))) (by norm_num))

lemma power_sum_gap (X : Rot E) (m : ℕ) :
    (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)*((m:ℝ)-1)/2 * gap X 1 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,power_gap X j]

lemma small_sum_gap (h : (m:ℝ)*gap X 1 ≤ 1) :
    (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)/2 := by
  refine (power_sum_gap X m).trans ?_
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left h hm,mul_nonneg hm (gap_nonneg X 1)]

end
end RotationWord

end

-- RotationWordModel.lean
section

/-! # Rotations and displacements of words

The inverse-letter rule is imposed only on rotations. Displacements
follow the forward affine composition law.
-/
namespace RotationWord
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Action (J E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  letter : J → Rot E
  step : J → E
  rev : J → J
  undo : ∀ a, letter (rev a) = (letter a)⁻¹

def repeatWord (w : List J) : ℕ → List J
  | 0 => []
  | m+1 => repeatWord w m ++ w

lemma repeat_length (w : List J) (m : ℕ) :
    (repeatWord w m).length = w.length * m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [repeatWord,List.length_append,ih,Nat.mul_succ]

lemma repeat_eval {G : Type*} [Group G] (p : J → G) (w : List J) (m : ℕ) :
    ((repeatWord w m).map p).prod = (w.map p).prod^m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [repeatWord,List.map_append,List.prod_append,ih,pow_succ]

def cutoff (n : ℕ) : ℝ := 1/(n:ℝ)^2

lemma cutoff_pos {n : ℕ} (hn : 0 < n) : 0 < cutoff n := by unfold cutoff; positivity

namespace Action
variable (A : Action J E) {u v w : List J} {m H n : ℕ} {δ : ℝ}

def rot (w : List J) : Rot E := (w.map A.letter).prod

def shift : List J → E
  | [] => 0
  | a :: w => A.step a + A.letter a (shift w)

def invert (w : List J) : List J := w.reverse.map A.rev

lemma rot_append (u v : List J) : A.rot (u ++ v) = A.rot u * A.rot v := by
  simp only [rot,List.map_append,List.prod_append]

lemma shift_append (u v : List J) :
    A.shift (u ++ v) = A.shift u + A.rot u (A.shift v) := by
  induction u with
  | nil => simp [shift,rot,rot_one]
  | cons a u ih =>
    rw [List.cons_append,shift,shift,ih,map_add]
    change A.step a + (_ + _) = _ + A.letter a (A.rot u (A.shift v))
    rw [add_assoc]

@[simp] lemma invert_length (u : List J) : (A.invert u).length = u.length := by
  simp [invert]

lemma rot_invert (u : List J) : A.rot (A.invert u) = (A.rot u)⁻¹ := by
  induction u with
  | nil => simp [rot,invert]
  | cons a u ih =>
    rw [show A.invert (a :: u) = A.invert u ++ [A.rev a] by simp [invert],rot_append,ih]
    simp only [rot,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      mul_inv_rev,A.undo]

theorem shift_repeat (w : List J) (m : ℕ) :
    A.shift (repeatWord w m) = orbitSum (A.rot w) m (A.shift w) := by
  induction m with
  | zero => simp [repeatWord,shift,orbitSum]
  | succ m ih =>
    rw [repeatWord,shift_append,ih,show A.rot (repeatWord w m) = A.rot w ^ m from
      repeat_eval A.letter w m]
    unfold orbitSum
    rw [Finset.sum_range_succ]

def PowerBound (H n : ℕ) (δ : ℝ) : Prop :=
  ∀ w : List J, w.length ≤ H → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
    gap (A.rot w ^ m) 1 ≤ δ ∧ ‖A.shift (repeatWord w m)‖ ≤ δ

/-- Pass from the error for short relations in (27) and the order
bound to the hypothesis on powers used in Lemma 21. -/
theorem powerBound_of_relations {G : Type*} [Group G] [Finite G] (p : J → G)
    (ho : ∀ w : List J, w.length ≤ H → orderOf (w.map p).prod ≤ n^2)
    (he : ∀ w : List J, w.length ≤ H * n^2 → (w.map p).prod = 1 →
      gap (A.rot w) 1 + ‖A.shift w‖ ≤ δ) : A.PowerBound H n δ := by
  intro w hw
  let m := orderOf (w.map p).prod
  have hm : m ≤ n^2 := ho w hw
  have h := he (repeatWord w m) (by rw [repeat_length]; exact Nat.mul_le_mul hw hm)
    (by rw [repeat_eval]; exact pow_orderOf_eq_one _)
  rw [show A.rot (repeatWord w m) = A.rot w ^ m from repeat_eval A.letter w m] at h
  exact ⟨m,orderOf_pos _,hm,(le_add_of_nonneg_right (norm_nonneg _)).trans h,
    (le_add_of_nonneg_left (gap_nonneg _ _)).trans h⟩

def close (n : ℕ) (u v : List J) : Prop := gap (A.rot u) (A.rot v) < cutoff n

theorem equation_twenty_eight (h : A.PowerBound H n δ) (hw : w.length ≤ H)
    (hc : gap (A.rot w) 1 < cutoff n) :
    gap (A.rot w) 1 ≤ 2*δ ∧ ‖A.shift w‖ ≤ 2*δ := by
  obtain ⟨m,hm,hu,hp,hb⟩ := h w hw
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hu; omega)
  have hcap : (m:ℝ)*gap (A.rot w) 1 ≤ 1 := by
    have hm' : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hu
    have hh := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp hc
    linarith only [hh,mul_le_mul_of_nonneg_right hm' (gap_nonneg (A.rot w) 1)]
  have hs := small_sum_gap hcap
  rw [shift_repeat] at hb
  exact ⟨orbit_rotation hm hs hp,
    (orbit_inverse hm hs (A.shift w)).trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

theorem close_estimates (h : A.PowerBound H n δ)
    (hu : u.length + u.length ≤ H) (hv : u.length + v.length ≤ H)
    (hc : A.close n u v) :
    gap (A.rot u) (A.rot v) ≤ 2*δ ∧ ‖A.shift u - A.shift v‖ ≤ 4*δ := by
  have hq (x : List J) :
      gap (A.rot (A.invert u ++ x)) 1 = gap (A.rot u) (A.rot x) := by
    rw [rot_append,rot_invert,← gap_left (A.rot u),mul_inv_cancel_left,mul_one,gap_symm]
  have ha := A.equation_twenty_eight h
    (show (A.invert u ++ v).length ≤ H by simpa using hv) (by rwa [hq])
  rw [hq] at ha
  have hp : 0 < cutoff n := (gap_nonneg _ _).trans_lt hc
  have hb := A.equation_twenty_eight h
    (show (A.invert u ++ u).length ≤ H by simpa using hu) (by rwa [hq,gap_self])
  have hd := norm_sub_le (A.shift (A.invert u ++ u)) (A.shift (A.invert u ++ v))
  have he : A.shift (A.invert u ++ u) - A.shift (A.invert u ++ v) =
      A.rot (A.invert u) (A.shift u) - A.rot (A.invert u) (A.shift v) := by
    rw [shift_append,shift_append,add_sub_add_left_eq_sub]
  rw [he,norm_difference] at hd
  exact ⟨ha.1,by linarith only [ha.2,hb.2,hd]⟩

theorem close_equivalence (h : A.PowerBound H n δ) {r : ℕ} (hr : 2*r ≤ H)
    (hn : 0 < n) (hδ : 4*δ < cutoff n) :
    Equivalence (fun u v : {w : List J // w.length ≤ r} => A.close n u v) := by
  constructor
  · intro u
    unfold close
    rw [gap_self]
    exact cutoff_pos hn
  · intro u v hu
    unfold close at *
    rwa [gap_symm]
  · intro u v w huv hvw
    have hi := u.property
    have hj := v.property
    have hk := w.property
    have ha := A.close_estimates h (by omega) (by omega) huv
    have hb := A.close_estimates h (by omega) (by omega) hvw
    unfold close
    exact (gap_triangle _ (A.rot v.val) _).trans_lt (by linarith only [ha.1,hb.1,hδ])

end Action
end
end RotationWord

end

-- RotationWordSigned.lean
section

/-! # Adjoining formal inverse letters

Polar factors may be chosen independently for the original letters.
Give each letter a formal inverse of weight zero, using the inverse
rotation and the projection of the inverse group displacement.
-/
namespace RotationWord
noncomputable section
variable {J E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
    (p : J → G) (ρ : G →* Rot F) (B : G → F) (P : F →L[ℝ] E) (R : J → Rot E)

def signed (p : J → G) : J ⊕ J → G := Sum.elim p (fun a => (p a)⁻¹)

def paired : Action (J ⊕ J) E where
  letter := signed R
  step a := P (B (signed p a))
  rev := Sum.swap
  undo a := by cases a <;> simp [signed]

open WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {s : ℕ}

end
end RotationWord

end

-- RotationWordBackward.lean
section

/-!
# Recovering a commutator from the next commutator

Put C = [X,Y]. If [X,C] is tiny, then X^j Y is close to C^j Y X^j.
Since Y is near the identity, this keeps C^j near the identity for
every j through the order bound. We may therefore apply the same
orbit-sum estimate as in (28), directly to C.
-/
namespace RotationWord
open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Rot E} {m : ℕ} {δ : ℝ}

lemma conjugate_bound (X Y : Rot E) : gap (X*Y) (Y*X) ≤ 2*gap Y 1 := by
  have h₁ : gap (X*Y) X = gap Y 1 := by simpa only [mul_one] using gap_left X Y 1
  have h₂ : gap X (Y*X) = gap Y 1 := by
    rw [gap_symm]
    simpa only [one_mul] using gap_right Y 1 X
  have h := gap_triangle (X*Y) X (Y*X)
  rwa [h₁,h₂,← two_mul] at h

lemma commute_power (X C : Rot E) (j : ℕ) :
    gap (X^j*C) (C*X^j) ≤ (j:ℝ)*gap (comm X C) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := gap_triangle (X^(j+1)*C) (X*(C*X^j)) (C*X^(j+1))
    have h₁ : gap (X^(j+1)*C) (X*(C*X^j)) = gap (X^j*C) (C*X^j) := by
      rw [pow_succ',mul_assoc,gap_left]
    have h₂ : gap (X*(C*X^j)) (C*X^(j+1)) = gap (comm X C) 1 := by
      rw [pow_succ',← mul_assoc,← mul_assoc C X,gap_right,comm_gap]
    rw [h₁,h₂] at h
    rw [Nat.cast_succ]
    linarith only [h,ih]

theorem conjugate_power (hδ : 0 ≤ δ) (hc : gap (comm X (comm X Y)) 1 ≤ 2*δ) (j : ℕ) :
    gap (X^j*Y) ((comm X Y)^j*Y*X^j) ≤ (j:ℝ)^2*δ := by
  let C := comm X Y
  have hxy : X*Y = C*(Y*X) := by
    simp only [C,comm,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  change gap (X^j*Y) (C^j*Y*X^j) ≤ (j:ℝ)^2*δ
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := gap_triangle (X^(j+1)*Y) ((C*X^j)*(Y*X)) (C^(j+1)*Y*X^(j+1))
    have h₁ : gap (X^(j+1)*Y) ((C*X^j)*(Y*X)) = gap (X^j*C) (C*X^j) := by
      rw [pow_succ,mul_assoc,hxy,← mul_assoc,gap_right]
    have h₂ : gap ((C*X^j)*(Y*X)) (C^(j+1)*Y*X^(j+1)) =
        gap (X^j*Y) (C^j*Y*X^j) := by
      rw [← gap_left C (X^j*Y) (C^j*Y*X^j),← gap_right (C*(X^j*Y)) (C*(C^j*Y*X^j)) X]
      simp only [pow_succ' C,pow_succ X,mul_assoc]
    rw [h₁,h₂] at hh
    have hu := (commute_power X C j).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    rw [Nat.cast_succ]
    linarith only [hh,hu,ih,hδ]

theorem comm_power_gap (hδ : 0 ≤ δ) (hc : gap (comm X (comm X Y)) 1 ≤ 2*δ) (j : ℕ) :
    gap ((comm X Y)^j) 1 ≤ (j:ℝ)^2*δ + 2*gap Y 1 := by
  rw [← gap_right ((comm X Y)^j) 1 (Y*X^j),one_mul,← mul_assoc]
  refine (gap_triangle _ (X^j*Y) _).trans (add_le_add ?_ (conjugate_bound _ _))
  rw [gap_symm]
  exact conjugate_power hδ hc j

theorem recover_comm (hm : 1 ≤ m) (hδ : 0 ≤ δ) (hs : (m:ℝ)^2*δ ≤ 1/4)
    (hy : gap Y 1 ≤ 1/10) (hp : gap ((comm X Y)^m) 1 ≤ δ)
    (hc : gap (comm X (comm X Y)) 1 ≤ 2*δ) :
    gap (comm X Y) 1 ≤ 2*δ := by
  refine orbit_rotation hm ?_ hp
  calc
    _ ≤ ∑ _j ∈ range m, (1:ℝ)/2 := by
      refine sum_le_sum fun j hj => ?_
      have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (mem_range.mp hj).le : (j:ℝ) ≤ m) 2) hδ
      linarith only [comm_power_gap hδ hc j,hy,hs,hu]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end
end RotationWord

end

-- RotationWordNest.lean
section

/-! # Nested commutators of short rotations

The easy decay estimate is used at the deepest commutator. The
power estimate then propagates a small error back to the first one.
-/
namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {u v : List J} {r H n : ℕ} {δ : ℝ}

def bracket (u v : List J) : List J := u ++ v ++ A.invert u ++ A.invert v

def nest (u v : List J) : ℕ → List J
  | 0 => v
  | j+1 => A.bracket u (nest u v j)

lemma rot_nest_succ (u v : List J) (j : ℕ) :
    A.rot (A.nest u v (j+1)) = comm (A.rot u) (A.rot (A.nest u v j)) := by
  simp only [nest,bracket,rot_append,rot_invert,comm]

lemma nest_length (hu : u.length ≤ 2*r) (hv : v.length ≤ 2*r) (j : ℕ) :
    (A.nest u v j).length + 4*r ≤ 6*r*2^j := by
  induction j with
  | zero => simp only [nest,pow_zero,mul_one]; omega
  | succ j ih =>
    simp only [nest,bracket,List.length_append,invert_length,pow_succ,← mul_assoc]
    omega

lemma decay (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) : (2:ℝ)^j * gap (A.rot (A.nest u v j)) 1 ≤ 1/10 := by
  induction j with
  | zero => simpa only [nest,pow_zero,one_mul] using hy
  | succ j ih =>
    rw [rot_nest_succ,pow_succ]
    refine le_trans ?_ ih
    let Y := A.rot (A.nest u v j)
    have hc : gap (comm (A.rot u) Y) 1 ≤ 1/2 * gap Y 1 :=
      (comm_bound _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hx]) (gap_nonneg _ _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity)

lemma nest_gap (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) : gap (A.rot (A.nest u v j)) 1 ≤ 1/10 := by
  refine le_trans ?_ (A.decay hx hy j)
  exact le_mul_of_one_le_left (gap_nonneg _ _) (one_le_pow₀ (by norm_num))

lemma back_one (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ) (hs : (n:ℝ)^4 * δ ≤ 1/4)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) (hlen : (A.nest u v (j+1)).length ≤ H)
    (hc : gap (A.rot (A.nest u v (j+2))) 1 ≤ 2*δ) :
    gap (A.rot (A.nest u v (j+1))) 1 ≤ 2*δ := by
  obtain ⟨m,hm,hu,hp,_⟩ := hP _ hlen
  have hcap : (m:ℝ)^2 * δ ≤ 1/4 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ) hs
    have hm' : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hu
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2).trans_eq (by ring)
  rw [rot_nest_succ] at hp ⊢
  rw [rot_nest_succ,rot_nest_succ] at hc
  exact recover_comm hm hδ hcap (A.nest_gap hx hy j) hp hc

theorem back_to_first (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ)
    (hs : (n:ℝ)^4 * δ ≤ 1/4) (hu : u.length ≤ 2*r) (hv : v.length ≤ 2*r)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) (hb : 6*r*2^(j+1) ≤ H)
    (hc : gap (A.rot (A.nest u v (j+1))) 1 ≤ 2*δ) :
    gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 2*δ := by
  induction j with
  | zero =>
    rw [rot_nest_succ,comm_gap] at hc
    exact hc
  | succ j ih =>
    have hb' : 6*r*2^(j+1) ≤ H := by
      rw [pow_succ _ (j+1),← mul_assoc] at hb
      omega
    have hl := A.nest_length hu hv (j+1)
    exact ih hb' (A.back_one hP hδ hs hx hy j (by omega) hc)

theorem commute_of_depth (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ)
    (hs : (n:ℝ)^4 * δ ≤ 1/4) (hu : u.length ≤ 2*r) (hv : v.length ≤ 2*r)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) (hn : 0 < n) (hd : n^2 ≤ 2^(j+1)) (hb : 6*r*2^(j+1) ≤ H) :
    gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 2*δ := by
  have hl := A.nest_length hu hv (j+1)
  apply A.back_to_first hP hδ hs hu hv hx hy j hb
  apply (A.equation_twenty_eight hP (w := A.nest u v (j+1)) (by omega) ?_).1
  apply (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  rw [mul_comm]
  have ht : (n:ℝ)^2 ≤ 2^(j+1) := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_right ht (gap_nonneg _ _)).trans_lt ?_
  exact (A.decay hx hy (j+1)).trans_lt (by norm_num)

end
end RotationWord.Action

end

-- RotationWordCore.lean
section

/-! # Lemma 21 up to the count of classes -/
namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {n D : ℕ}

theorem approximate_commute (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D))
    (u v : List J) (hu : u.length ≤ 2*D^3) (hv : v.length ≤ 2*D^3)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10) :
    gap (comm (A.rot u) (A.rot v)) 1 ≤ 2/(D:ℝ)^200 := by
  obtain ⟨j,hd,hb⟩ := depth hn hD
  rw [comm_gap]
  refine (A.commute_of_depth hP (error_nonneg D) (error_bound hn hD) hu hv hx hy j
    (by omega) hd hb).trans_eq ?_
  rw [error,← mul_div_assoc,mul_one]

theorem short_equivalence (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D)) :
    Equivalence (fun u v : {w : List J // w.length ≤ D^3} => A.close n u v) :=
  A.close_equivalence hP (size_bound (hn.trans hD)) (by omega) (error_separation hn hD)

end
end RotationWord.Action

end

-- MatrixEnergyPacking.lean
section

/-! # Bounding the number of separated centers

Open balls of radius 1/40 at the centers are disjoint and lie in a ball
of radius 41/40. Haar measure gives a factor of 41 per real dimension.
-/
namespace Rotation
open Finset MeasureTheory Metric Module
open scoped ENNReal
noncomputable section

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pack_centers (S : Finset I) (f : I → E) (hs : ∀ i ∈ S, ‖f i‖ ≤ 1)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/20 ≤ ‖f i - f j‖) :
    S.card ≤ 41 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r : ℝ := 1/40
  have hr : 0 < r := by norm_num
  have hd : Set.PairwiseDisjoint (↑S : Set I) (fun i => ball (f i) r) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_eq_norm,show r+r = 1/20 by unfold r; norm_num]
    exact h i hi j hj hij
  have hsub : (⋃ i ∈ S, ball (f i) r) ⊆ ball (0:E) (41*r) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    unfold r
    linarith only [hs i hi]
  have hvol : (S.card:ℝ≥0∞) * μ (ball 0 r) ≤
      ENNReal.ofReal ((41:ℝ)^finrank ℝ E) * μ (ball 0 r) := by
    rw [← μ.addHaar_ball_mul_of_pos (0:E) (by norm_num : (0:ℝ)<41) r]
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
    have he (i : I) : μ (ball (f i) r) = μ (ball 0 r) := μ.addHaar_ball_center _ _
    simp only [he,sum_const,nsmul_eq_mul,le_refl]
  have hcancel := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ (0:E) hr).ne' measure_ball_lt_top.ne).mp hvol
  have hn := ENNReal.toReal_le_of_le_ofReal (by positivity) hcancel
  have hreal : (S.card:ℝ) ≤ (41:ℝ)^finrank ℝ E := by simpa using hn
  exact_mod_cast hreal

end
end Rotation

end

-- MatrixEnergyProjection.lean
section

/-! # Greedy orthogonal projection for the Frobenius norm -/
namespace Rotation
open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {A : Fin k → Mat d} {X : Mat d}

def project (A : Fin k → Mat d) (X : Mat d) := ∑ i, frob X (A i) • A i
def remnant (A : Fin k → Mat d) (X : Mat d) := X - project A X
def unit (A : Fin k → Mat d) (X : Mat d) := (‖remnant A X‖:ℝ)⁻¹ • remnant A X

end
end Rotation

end

-- MatrixEnergyGreedy.lean
section

/-! # A uniform bound on all linear images of the greedy frame

Instead of recording the coefficients of a residual in terms of the
original matrices, we bound every linear map on it. The bound doubles
after each choice of a farthest matrix. -/
namespace Rotation
open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {S : Finset (Mat d)} {A : Fin k → Mat d} {e : ℝ}

structure Controlled (S : Finset (Mat d)) (e : ℝ) (A : Fin k → Mat d) : Prop where
  ortho : frame A
  rest : ∀ (F : Mat d →ₗ[ℝ] Mat d) (b : ℝ), 0 ≤ b → (∀ X ∈ S, ‖F X‖ ≤ b) →
    ∀ X ∈ S, ‖F (remnant A X)‖ ≤ (2:ℝ)^k*b
  vectors : ∀ (F : Mat d →ₗ[ℝ] Mat d) (b : ℝ), 0 ≤ b → (∀ X ∈ S, ‖F X‖ ≤ b) →
    ∀ i, e*‖F (A i)‖ ≤ (2:ℝ)^k*b

end
end Rotation

end

-- MatrixEnergyDimension.lean
section

/-! # A simultaneous low-dimensional approximation for nearly commuting rotations -/
namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {S : Finset (Mat d)} {A : Fin k → Mat d} {e b : ℝ}

private def firstSlot (Y : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun X := bracket X Y
  map_add' X Z := by simp only [bracket,add_mul,mul_add]; abel
  map_smul' c X := by
    simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

private def secondSlot (X : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun Y := bracket X Y
  map_add' Y Z := by simp only [bracket,transpose_add,add_mul,mul_add]; abel
  map_smul' c Y := by
    simp only [bracket,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

end
end Rotation

end
