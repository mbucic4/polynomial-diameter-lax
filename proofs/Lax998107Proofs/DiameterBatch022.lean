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

lemma relation_bound (hn : 2 ≤ n) (hD : n ≤ D) : D^10*n^2 ≤ D^30 := by
  have hd : 1 ≤ D := by omega
  calc
    _ ≤ D^10*D^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)
    _ = D^12 := by ring
    _ ≤ D^30 := Nat.pow_le_pow_right hd (by decide)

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

theorem of_power (hn : 100 ≤ n) (hD : D = n^1000000000000) :
    Budget n D ((n:ℝ)^1000000000) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨hn,le_self_pow₀ h (by decide),?_,?_⟩
  · rw [hD,Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ h (by decide)
  · rw [Real.log_pow]
    norm_num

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

theorem count (hd : (d:ℝ) ≤ 2*Real.log n) (hp : d ≤ 8000*p) :
    ((128^(d^2)*n^(4*d):ℕ):ℝ) ≤ u^p := by
  have hn : (1:ℝ) ≤ n := by
    have := h.degree
    exact_mod_cast (show 1 ≤ n by omega)
  have hn' : (0:ℝ) < n := by linarith only [hn]
  have hp' : (d:ℝ) ≤ 8000*p := by exact_mod_cast hp
  have ht : Real.log 128 ≤ 128 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hl := Real.log_nonneg hn
  have hu := h.pos
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hp' hl,mul_nonneg (Nat.cast_nonneg p) hl,
    mul_le_mul_of_nonneg_left h.log (Nat.cast_nonneg p)]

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

theorem high_ratio (hp : 100*(p:ℝ) ≤ u) :
    u < (offset (u^2) p + (D:ℝ)/2)/(offset (u^2) p + 1) := by
  have hu := h.pos
  have h₁ : offset (u^2) p ≤ u^12 := by
    unfold offset
    rw [show 100*u^2*p = 100*(p:ℝ)*u^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) 4).trans_eq
      (by ring)
  have h₀ : 0 ≤ offset (u^2) p := by unfold offset; positivity
  apply (lt_div_iff₀ (by positivity : 0 < offset (u^2) p + 1)).mpr
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ hu.le,
    mul_le_mul_of_nonneg_right h.large (pow_nonneg hu.le 13),
    le_self_pow₀ h.one (by decide : 13 ≠ 0),hu,
    pow_le_pow_right₀ h.one (by decide : 14 ≤ 16),h.time]

end Budget
end
end RotationWord

end

-- RotationWordTruncate.lean
section

/-! # Cutting off long displacements and large commutators

The walk drift suffices for the tail lemma. We also record the stronger
bound on the scaled block mean that is needed after conditioning.
-/
namespace RotationWord
open Finset Walk Real Five
noncomputable section

variable {F V : Type*} [Fintype V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Finset (Equiv.Perm V)} {D s T : ℕ}

lemma block_prices (M : Walk.Model S F T) (hD : 1 ≤ D)
    (hs : D ≤ s) (ht : D^10*s ≤ T) :
    √(s:ℝ)*M.eps ≤ (D:ℝ)^(-10:ℝ) ∧ M.eps ≤ 1/s := by
  have hs' : 1 ≤ s := hD.trans hs
  have hst : s ≤ T :=
    (Nat.le_mul_of_pos_left _ (pow_pos hD 10)).trans ht
  have htp : 0 < T := hs'.trans hst
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs'
  have h₀ : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h₁ : (1:ℝ) ≤ T := by exact_mod_cast htp
  have h₂ := M.small_eps hst htp
  have hd : (D:ℝ) ≤ T := by exact_mod_cast hs.trans hst
  constructor
  · rw [Real.rpow_neg (by positivity),show (10:ℝ) = ↑(10:ℕ) by norm_num,Real.rpow_natCast]
    refine h₂.trans (inv_anti₀ (by positivity) ?_)
    exact (pow_le_pow_left₀ (by positivity) hd 10).trans (pow_le_pow_right₀ h₁ (by decide))
  · have hle : 1 ≤ √(s:ℝ) := by
      rw [le_sqrt (by norm_num) (by positivity),one_pow]
      exact h
    rw [one_div]
    refine (le_mul_of_one_le_left M.eps_nn hle).trans (h₂.trans (inv_anti₀ (by positivity) ?_))
    exact (Nat.cast_le.mpr hst).trans (le_self_pow₀ h₁ (by decide))

lemma Budget.horizon {n : ℕ} {u : ℝ} (b : Budget n D u) (hn : 100000000 ≤ n)
    (hs : D ≤ s) : 10^12 ≤ s := by
  have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have h : (10:ℝ)^12 ≤ (s:ℝ) := calc
    _ ≤ (100000000:ℝ)^2 := by norm_num
    _ ≤ u^2 := pow_le_pow_left₀ (by norm_num) (hn'.trans b.lower) _
    _ ≤ u^16 := pow_le_pow_right₀ b.one (by decide)
    _ ≤ (D:ℝ) := b.time
    _ ≤ (s:ℝ) := by exact_mod_cast hs
  exact_mod_cast h

theorem truncate (M : Walk.Model S F T) (C : (Fin s → S) → ℝ)
    (hL : 100000000 ≤ log (Fintype.card V))
    (hD : D = (Fintype.card V)^1000000000000) (hs : D ≤ s) (ht : D^10*s ≤ T)
    (hc : (∑ q : Fin s → S, trials M.w q * C q^2) ≤ (D:ℝ)^(-1999:ℝ)) :
    (∑ q : Fin s → S, if C q ≤ (D:ℝ)^(-400:ℝ) ∧
      ‖M.block s q‖ ≤ (Fintype.card V:ℝ)^1000000000
      then 0 else trials M.w q * (1 + ‖M.block s q‖^2)) ≤ (D:ℝ)^(-9:ℝ) := by
  have hn := Five.n_of_log _ hL
  have hn' : 100 ≤ Fintype.card V := by omega
  have b := Budget.of_power hn' hD
  have hs' := b.horizon hn hs
  have hp := (block_prices M (by have := b.hD; omega) hs ht).2
  refine Twenty.Tail.joint (trials M.w) C (M.block s)
    (by linarith only [b.time_large]) b.pos.le b.to_time (trials_nn M.w M.nn) hc ?_
  refine Twenty.Tail.scaled hL (by rw [hD,Nat.cast_pow]; rfl) rfl hs'
    M.nn M.total (fun a _ => M.bound a) hp ?_ (M.predictable s) (M.block s) ?_
  · intro r
    exact M.zero
  · intro r
    rw [Walk.Model.block,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_eq_mul_inv,mul_comm]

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

lemma frob_trace (X Y : Mat d) : frob X Y = Matrix.trace (Xᵀ * Y) := by
  simp only [frob,Matrix.trace,diag_apply,mul_apply,transpose_apply]
  rw [sum_comm]

lemma frob_square (X : Mat d) : ‖X‖^2 = ∑ a, ∑ b, X a b ^ 2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]

lemma frob_self (X : Mat d) : frob X X = ‖X‖^2 := by
  rw [frob_square]
  simp only [frob,sq]

lemma frob_symm (X Y : Mat d) : frob X Y = frob Y X := by
  simp only [frob,mul_comm]

lemma frob_sub (X Y Z : Mat d) : frob (X - Y) Z = frob X Z - frob Y Z := by
  simp only [frob,Matrix.sub_apply,sub_mul,sum_sub_distrib]

lemma frob_scale (r : ℝ) (X Y : Mat d) : frob (r • X) Y = r*frob X Y := by
  simp only [frob,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

lemma frob_sum {I : Type*} [Fintype I] (B : I → Mat d) (X : Mat d) :
    frob (∑ i, B i) X = ∑ i, frob (B i) X := by
  simp only [frob_trace,Matrix.transpose_sum,Finset.sum_mul,Matrix.trace_sum]

lemma frob_bound (X Y : Mat d) : |frob X Y| ≤ ‖X‖ * ‖Y‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,frob_square,frob_square]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d × Fin d))
    (fun p => X p.1 p.2) (fun p => Y p.1 p.2)
  simpa only [frob,Fintype.sum_prod_type] using h

/-- Inequality (*) in Section 15, with the Frobenius norm on matrices. -/
theorem commutator_lower {A : Fin k → Mat d} (h : frame A) :
    2*(k:ℝ)*((k:ℝ)-d) ≤ (d:ℝ)*(∑ i, ∑ j, ‖bracket (A i) (A j)‖^2) := by
  let a : RotationBound.Family k d := fun i x y => A i x y
  have hh : RotationBound.Orthonormal a := h
  have he : (∑ i, ∑ j, ‖bracket (A i) (A j)‖^2) = RotationBound.energy a := by
    simp only [frob_square,bracket,Matrix.sub_apply,Matrix.mul_apply,transpose_apply]
    rfl
  rw [he]
  exact RotationBound.commutator_lower hh

/-- Uniformly small commutators prevent an orthonormal family of d+1 matrices. -/
theorem frame_obstruction {A : Fin (d+1) → Mat d} (h : frame A)
    {b : ℝ} (hb : ∀ i j, ‖bracket (A i) (A j)‖ ≤ b)
    (hs : ((d:ℝ)+1)*b ≤ 1) : False := by
  have hz : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have hu : (∑ i, ∑ j, ‖bracket (A i) (A j)‖^2) ≤ 1 := by
    refine le_trans (b := ∑ _i : Fin (d+1), ∑ _j : Fin (d+1), b^2)
      (sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hb i j) 2) ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith only [pow_le_pow_left₀ (by positivity) hs 2]
  have hl := commutator_lower h
  push_cast at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) d),Nat.cast_nonneg (α:=ℝ) d]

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

private lemma action_sq (X : Mat d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X v‖^2 =
      ∑ i, (∑ j, X i j * v j)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem op_le_frob (X : Mat d) : op X ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [action_sq,mul_pow,frob_square,EuclideanSpace.norm_sq_eq,sum_mul]
  simp only [Real.norm_eq_abs,sq_abs]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (X i) (fun j => v j)

theorem frob_le_op_sq (X : Mat d) : ‖X‖^2 ≤ (d:ℝ) * (op X)^2 := by
  rw [frob_square,sum_comm]
  refine le_trans (b := ∑ _j : Fin d, (op X)^2) ?_
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  refine sum_le_sum fun j _ => ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1:ℝ))
  have hv : ‖v‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v,Pi.single_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((Matrix.toEuclideanCLM (𝕜 := ℝ) X).le_opNorm v) 2
  rw [action_sq,mul_pow,hv,mul_one] at h
  have he (i : Fin d) : ∑ k, X i k * v k = X i j := by
    simp [v,Pi.single_apply]
  simp_rw [he] at h
  exact h

theorem frob_le_op (X : Mat d) : ‖X‖ ≤ Real.sqrt d * op X := by
  have hX : 0 ≤ op X := norm_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact frob_le_op_sq X

theorem orthogonal.length {Q : Mat d} (hq : orthogonal Q) : ‖Q‖^2 = (d:ℝ) := by
  rw [← frob_self,frob_trace,hq.1]
  simp

theorem orthogonal.t {Q : Mat d} (hq : orthogonal Q) : orthogonal Qᵀ :=
  by simpa only [orthogonal,transpose_transpose] using And.intro hq.2 hq.1

theorem orthogonal.left {Q : Mat d} (hq : orthogonal Q) (X : Mat d) :
    ‖Q * X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← frob_self,← frob_self,frob_trace,frob_trace,transpose_mul,
    mul_assoc,← mul_assoc Qᵀ,hq.1,one_mul]

theorem orthogonal.right {Q : Mat d} (hq : orthogonal Q) (X : Mat d) :
    ‖X * Q‖ = ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose (X * Q),transpose_mul,hq.t.left,
    Matrix.frobenius_norm_transpose]

theorem orthogonal.bracket_eq {Q : Mat d} (hq : orthogonal Q) (X : Mat d) :
    ‖bracket X Q‖ = ‖X*Q - Q*X‖ := by
  have he : Qᵀ * (X*Q - Q*X) * Qᵀ = -(bracket X Q) := by
    rw [mul_sub,sub_mul,← mul_assoc Qᵀ Q,hq.1,one_mul,
      mul_assoc,mul_assoc X Q,hq.2,mul_one,bracket,neg_sub]
  rw [← norm_neg,← he,hq.t.right,hq.t.left]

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

theorem realize (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixOf e X) = RotationWord.op (inBasis e X) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _

lemma inBasis_apply (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) (v : Space d) :
    inBasis e X v = e (X (e.symm v)) := rfl

private lemma coord_inj : Function.Injective
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective

lemma matrix_mul (e : E ≃ₗᵢ[ℝ] Space d) (X Y : Rot E) :
    matrixOf e (X*Y) = matrixOf e X * matrixOf e Y := by
  apply coord_inj
  rw [map_mul,realize,realize,realize]
  apply ContinuousLinearMap.ext
  intro v
  change inBasis e (X*Y) v = inBasis e X (inBasis e Y v)
  rw [inBasis_apply,inBasis_apply,inBasis_apply,e.symm_apply_apply,rot_mul]

lemma matrix_one (e : E ≃ₗᵢ[ℝ] Space d) : matrixOf e 1 = 1 := by
  apply coord_inj
  rw [realize,map_one]
  apply ContinuousLinearMap.ext
  intro v
  change inBasis e 1 v = v
  rw [inBasis_apply,rot_one,e.apply_symm_apply]

lemma matrix_inverse (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) :
    (matrixOf e X)ᵀ = matrixOf e X⁻¹ := by
  apply coord_inj
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose,
    map_star,realize,realize,ContinuousLinearMap.star_eq_adjoint]
  exact (inBasis e X).adjoint_eq_symm

theorem matrix_orthogonal (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) : orthogonal (matrixOf e X) := by
  unfold orthogonal
  rw [matrix_inverse,← matrix_mul,← matrix_mul,inv_mul_cancel,mul_inv_cancel,matrix_one]
  exact ⟨rfl,rfl⟩

theorem matrix_gap (e : E ≃ₗᵢ[ℝ] Space d) (X Y : Rot E) :
    Rotation.op (matrixOf e X - matrixOf e Y) = gap X Y := by
  rw [Rotation.op,map_sub,realize,realize]
  change gap (inBasis e X) (inBasis e Y) = gap X Y
  refine le_antisymm (gap_le (gap_nonneg _ _) fun v => ?_) (gap_le (gap_nonneg _ _) fun v => ?_)
  · rw [inBasis_apply,inBasis_apply,← e.map_sub,e.norm_map]
    simpa only [e.symm.norm_map] using apply_gap X Y (e.symm v)
  · simpa only [inBasis_apply,e.symm_apply_apply,← e.map_sub,e.norm_map] using
      apply_gap (inBasis e X) (inBasis e Y) (e v)

theorem matrix_norm (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) :
    Rotation.op (matrixOf e X) ≤ 1 := by
  rw [Rotation.op,realize]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖inBasis e X v‖ ≤ 1 * ‖v‖
  rw [(inBasis e X).norm_map,one_mul]

theorem operator_dimension (d : ℕ) :
    finrank ℝ (Space d →L[ℝ] Space d) = d^2 := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  change finrank ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = d^2
  rw [← e.toAlgEquiv.toLinearEquiv.finrank_eq,Module.finrank_matrix]
  simp [sq]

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

/-- A contraction which shortens each vector by a fraction of at most ε
is within ε in operator norm of a linear isometric equivalence. -/
theorem near_isometry (A : E →ₗ[ℝ] E) (he : 0 ≤ ε) (he' : ε < 1)
    (hl : ∀ x, (1-ε)*‖x‖ ≤ ‖A x‖) (hu : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, ∀ x, ‖R x - A x‖ ≤ ε * ‖x‖ := by
  obtain ⟨e,f,s,hs,h⟩ := singular A he' hl hu
  let R := e.equiv f (Equiv.refl _)
  have hv (j) : R (e j) = f j := e.equiv_apply_basis f (Equiv.refl _) j
  refine ⟨R,?_⟩
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
  rw [← f.sum_sq_inner_right,mul_pow,← e.sum_sq_inner_right,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hc : 1-s j ≤ ε := by linarith only [(hs j).1]
  rw [inner_sub_right,h,← hv,R.inner_map_map,
    show ⟪e j,x⟫ - s j * ⟪e j,x⟫ = (1-s j) * ⟪e j,x⟫ by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hs j).2) hc _) (sq_nonneg _)

theorem polar (U : Submodule ℝ E) (V : E ≃ₗᵢ[ℝ] E) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (hc : ∀ x, ‖U.starProjection (V x) - V (U.starProjection x)‖ ≤ ε * ‖x‖) :
    ∃ R : U ≃ₗᵢ[ℝ] U, ∀ x : E,
      ‖R (U.orthogonalProjectionOnto x) - U.orthogonalProjectionOnto (V x)‖ ≤ 2*ε*‖x‖ := by
  let P := U.orthogonalProjectionOnto
  let A : U →ₗ[ℝ] U := P.toLinearMap.comp (V.toLinearEquiv.toLinearMap.comp U.subtype)
  have hu (x : U) : ‖A x‖ ≤ ‖x‖ := by
    change ‖U.starProjection (V x.val)‖ ≤ ‖x.val‖
    exact (U.norm_starProjection_apply_le _).trans_eq (V.norm_map _)
  have hl (x : U) : (1-ε)*‖x‖ ≤ ‖A x‖ := by
    have hs := hc x.val
    rw [U.starProjection_eq_self_iff.mpr x.property,norm_sub_rev] at hs
    have ht := norm_sub_norm_le (V x.val) (U.starProjection (V x.val))
    rw [V.norm_map] at ht
    change (1-ε)*‖x.val‖ ≤ ‖U.starProjection (V x.val)‖
    linarith only [ht,hs]
  obtain ⟨R,hr⟩ := near_isometry A he he' hl hu
  refine ⟨R,?_⟩
  intro x
  have hfirst : ‖R (P x) - A (P x)‖ ≤ ε * ‖x‖ :=
    (hr _).trans (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le _) he)
  have hsecond : ‖A (P x) - P (V x)‖ ≤ ε * ‖x‖ := by
    have ht := U.norm_starProjection_apply_le (U.starProjection (V x) - V (U.starProjection x))
    rw [map_sub,U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _),norm_sub_rev] at ht
    exact ht.trans (hc x)
  have h := dist_triangle (R (P x)) (A (P x)) (P (V x))
  simp only [dist_eq_norm] at h
  exact h.trans ((add_le_add hfirst hsecond).trans_eq (by ring))

/-- The operator-norm version used on each retained letter. -/
theorem orthogonal_compression (U : Submodule ℝ E) (V : E ≃ₗᵢ[ℝ] E)
    (he : 0 ≤ ε) (hh : ε ≤ 1/2)
    (hc : ‖U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
      V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection‖ ≤ ε) :
    ∃ R : U ≃ₗᵢ[ℝ] U, ∀ x : E,
      ‖R (U.orthogonalProjectionOnto x) - U.orthogonalProjectionOnto (V x)‖ ≤ 2*ε*‖x‖ := by
  let W := V.toLinearIsometry.toContinuousLinearMap
  refine polar U V he (by linarith only [hh]) fun x => ?_
  exact ((U.starProjection.comp W - W.comp U.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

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

-- RotationWordTelescoping.lean
section

/-! # Telescoping the letter errors in (26)

Use B for the original cocycle after division by √s. The range space
of P carries the new rotations and receives all the displacements.
No exact inverse law for the new affine maps is required.
-/
namespace RotationWord.Action
noncomputable section

variable {J E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
    (A : Action J E) (p : J → G) (ρ : G →* Rot F)
    (B : G → F) (P : F →L[ℝ] E) {ε q : ℝ}

omit [NormedSpace ℝ E] in
private lemma short_triangle (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma cocycle_zero (hc : ∀ g h, B (g*h) = B g + ρ g (B h)) : B 1 = 0 := by
  have h := hc 1 1
  rw [one_mul,map_one,rot_one] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

lemma cocycle_norm (hc : ∀ g h, B (g*h) = B g + ρ g (B h))
    (hq : ∀ a, ‖B (p a)‖ ≤ q) (w : List J) :
    ‖B (w.map p).prod‖ ≤ (w.length:ℝ)*q := by
  induction w with
  | nil => simp [cocycle_zero ρ B hc]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,hc,List.length_cons,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith only [hq a,ih]

theorem rotation_error
    (hl : ∀ a x, ‖A.letter a (P x) - P (ρ (p a) x)‖ ≤ ε * ‖x‖)
    (w : List J) (x : F) :
    ‖A.rot w (P x) - P (ρ (w.map p).prod x)‖ ≤ (w.length:ℝ)*ε*‖x‖ := by
  induction w with
  | nil => simp [rot,rot_one]
  | cons a w ih =>
    rw [show A.rot (a :: w) = A.letter a * A.rot w by simp [rot],rot_mul,
      List.map_cons,List.prod_cons,map_mul,rot_mul,List.length_cons,Nat.cast_succ]
    refine (short_triangle _ (A.letter a (P (ρ (w.map p).prod x))) _).trans ?_
    rw [norm_difference]
    have h := hl a (ρ (w.map p).prod x)
    rw [LinearIsometryEquiv.norm_map] at h
    linarith only [ih,h]

theorem displacement_error
    (hc : ∀ g h, B (g*h) = B g + ρ g (B h))
    (hb : ∀ a, A.step a = P (B (p a)))
    (hl : ∀ a x, ‖A.letter a (P x) - P (ρ (p a) x)‖ ≤ ε * ‖x‖)
    (hq : ∀ a, ‖B (p a)‖ ≤ q) (hε : 0 ≤ ε) (h₀ : 0 ≤ q)
    (w : List J) :
    ‖A.shift w - P (B (w.map p).prod)‖ ≤ (w.length:ℝ)^2*ε*q := by
  induction w with
  | nil => simp [shift,cocycle_zero ρ B hc]
  | cons a w ih =>
    rw [shift,hb,List.map_cons,List.prod_cons,hc,map_add,add_sub_add_left_eq_sub,
      List.length_cons,Nat.cast_succ]
    refine (short_triangle _
      (A.letter a (P (B (w.map p).prod))) _).trans ?_
    rw [norm_difference]
    have h := (hl a (B (w.map p).prod)).trans
      (mul_le_mul_of_nonneg_left (cocycle_norm p ρ B hc hq w) hε)
    have hh : 0 ≤ (w.length:ℝ)*ε*q := by positivity
    linarith only [ih,h,hh,mul_nonneg hε h₀]

theorem relation_error
    (hc : ∀ g h, B (g*h) = B g + ρ g (B h))
    (hb : ∀ a, A.step a = P (B (p a)))
    (hl : ∀ a x, ‖A.letter a (P x) - P (ρ (p a) x)‖ ≤ ε * ‖x‖)
    (hq : ∀ a, ‖B (p a)‖ ≤ q) (hε : 0 ≤ ε) (h₀ : 0 ≤ q)
    (hp : ∀ y, ∃ x, P x = y ∧ ‖x‖ = ‖y‖)
    (w : List J) (hw : (w.map p).prod = 1) :
    gap (A.rot w) 1 + ‖A.shift w‖ ≤ (w.length:ℝ)*ε + (w.length:ℝ)^2*ε*q := by
  apply add_le_add
  · refine gap_le (by positivity) fun y => ?_
    obtain ⟨x,rfl,hx⟩ := hp y
    have h := A.rotation_error p ρ P hl w x
    rwa [hw,map_one,rot_one,hx] at h
  · have h := A.displacement_error p ρ B P hc hb hl hq hε h₀ w
    rwa [hw,cocycle_zero ρ B hc,map_zero,sub_zero] at h

end
end RotationWord.Action

end

-- RotationWordRelation.lean
section

/-! # Deriving (27) and the bound on orders

The estimate in (27) needs only a jump bound of D after rescaling.
For the order estimate every letter can be any element of the s-ball.
-/
namespace RotationWord
noncomputable section

variable {D n : ℕ} {J E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]

lemma relation_numbers (hD : 2 ≤ D) {k : ℕ} (hk : k ≤ D^30) :
    (k:ℝ)*(2/(D:ℝ)^400) + (k:ℝ)^2*(2/(D:ℝ)^400)*D ≤ error D := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have ho : (1:ℝ) ≤ D := by linarith only [hd]
  have hp : (0:ℝ) < D := by linarith only [hd]
  have hu : (k:ℝ) ≤ (D:ℝ)^30 := by exact_mod_cast hk
  have h₁ : (k:ℝ) ≤ (D:ℝ)^61 := hu.trans (pow_le_pow_right₀ ho (by decide))
  have h₂ : (k:ℝ)^2 * D ≤ (D:ℝ)^61 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) hp.le).trans_eq
    ring
  have h₃ : (4:ℝ) ≤ (D:ℝ)^139 := by
    refine le_trans ?_ (pow_le_pow_right₀ ho (by decide : 2 ≤ 139))
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hd _)
  have hn : (k:ℝ)*2 + (k:ℝ)^2*2*D ≤ (D:ℝ)^200 := by
    refine le_trans (b := 4*(D:ℝ)^61) (by linarith only [h₁,h₂]) ?_
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity : (0:ℝ) ≤ (D:ℝ)^61)).trans_eq (by ring)
  calc
    _ = ((k:ℝ)*2+(k:ℝ)^2*2*D)/(D:ℝ)^400 := by ring
    _ ≤ (D:ℝ)^200/(D:ℝ)^400 := div_le_div_of_nonneg_right hn (by positivity)
    _ = error D := by
      rw [error, div_eq_div_iff (by positivity) (by positivity)]
      ring

theorem Action.equation_twenty_seven (A : Action J E) (p : J → G) (ρ : G →* Rot F)
    (B : G → F) (P : F →L[ℝ] E) (hD : 2 ≤ D)
    (hc : ∀ g h, B (g*h) = B g + ρ g (B h))
    (hb : ∀ a, A.step a = P (B (p a)))
    (hl : ∀ a x, ‖A.letter a (P x) - P (ρ (p a) x)‖ ≤ 2/(D:ℝ)^400 * ‖x‖)
    (hq : ∀ a, ‖B (p a)‖ ≤ (D:ℝ))
    (hp : ∀ y, ∃ x, P x = y ∧ ‖x‖ = ‖y‖)
    (w : List J) (hlen : w.length ≤ D^30) (hw : (w.map p).prod = 1) :
    gap (A.rot w) 1 + ‖A.shift w‖ ≤ error D :=
  (A.relation_error p ρ B P hc hb hl hq (by positivity) (by positivity) hp w hw).trans
    (relation_numbers hD hlen)

open WordBall
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {s T : ℕ}

lemma word_mem (p : J → Equiv.Perm V) (hp : ∀ a, p a ∈ ball S s)
    (w : List J) : (w.map p).prod ∈ ball S (w.length*s) := by
  induction w with
  | nil => exact one_mem _ _
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact mul_mem (hp a) ih

theorem word_order (p : J → Equiv.Perm V) (hp : ∀ a, p a ∈ ball S s)
    (ht : D^10*s ≤ T) (ho : ∀ g ∈ ball S T, orderOf g ≤ n^2)
    (w : List J) (hlen : w.length ≤ D^10) :
    orderOf (w.map p).prod ≤ n^2 :=
  ho _ (ball_mono ((Nat.mul_le_mul_right s hlen).trans ht) (word_mem p hp w))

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

lemma inverse_norm (hc : ∀ g h, B (g*h) = B g + ρ g (B h)) (g : G) :
    ‖B g⁻¹‖ = ‖B g‖ := by
  have h := hc g g⁻¹
  rw [mul_inv_cancel,Action.cocycle_zero ρ B hc] at h
  have he : ρ g (B g⁻¹) = -B g := by
    rw [eq_neg_iff_add_eq_zero,add_comm]
    exact h.symm
  rw [← (ρ g).norm_map (B g⁻¹),he,norm_neg]

lemma signed_norm {u : ℝ} (hc : ∀ g h, B (g*h) = B g + ρ g (B h))
    (hq : ∀ a, ‖B (p a)‖ ≤ u) (a : J ⊕ J) :
    ‖B (signed p a)‖ ≤ u := by
  cases a with
  | inl a => exact hq a
  | inr a => exact (inverse_norm ρ B hc (p a)).trans_le (hq a)

lemma signed_error {ε : ℝ}
    (hl : ∀ a x, ‖R a (P x) - P (ρ (p a) x)‖ ≤ ε * ‖x‖)
    (a : J ⊕ J) (x : F) :
    ‖signed R a (P x) - P (ρ (signed p a) x)‖ ≤ ε * ‖x‖ := by
  cases a with
  | inl a => exact hl a x
  | inr a =>
    change ‖(R a)⁻¹ (P x) - P (ρ (p a)⁻¹ x)‖ ≤ ε * ‖x‖
    rw [map_inv,← norm_difference (R a),← rot_mul,mul_inv_cancel,rot_one,norm_sub_rev]
    have h := hl a ((ρ (p a))⁻¹ x)
    rw [← rot_mul,mul_inv_cancel,rot_one,LinearIsometryEquiv.norm_map] at h
    exact h

open WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {s : ℕ}

theorem signed_mem (f : J → Equiv.Perm V) (hs : ∀ x ∈ S, x⁻¹ ∈ S)
    (hf : ∀ a, f a ∈ ball S s) (a : J ⊕ J) : signed f a ∈ ball S s := by
  cases a with
  | inl a => exact hf a
  | inr a => exact inv_mem hs (hf a)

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

theorem powerBound_of_twenty_seven {G : Type*} [Group G] [Finite G] (p : J → G)
    (hn : 2 ≤ n) (hD : n ≤ D)
    (ho : ∀ w : List J, w.length ≤ D^10 → orderOf (w.map p).prod ≤ n^2)
    (he : ∀ w : List J, w.length ≤ D^30 → (w.map p).prod = 1 →
      gap (A.rot w) 1 + ‖A.shift w‖ ≤ error D) :
    A.PowerBound (D^10) n (error D) :=
  A.powerBound_of_relations p ho (fun w hw => he w (hw.trans (relation_bound hn hD)))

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

theorem short_displacement (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D)) {u v : List J}
    (hu : u.length ≤ D^3) (hv : v.length ≤ D^3) (hc : A.close n u v) :
    ‖A.shift u - A.shift v‖ ≤ 4*error D := by
  have := size_bound (hn.trans hD)
  exact (A.close_estimates hP (by omega) (by omega) hc).2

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

theorem centers (S : Finset I) (f : I → E) (hs : ∀ i ∈ S, ‖f i‖ ≤ 1) :
    ∃ C ⊆ S, C.card ≤ 41 ^ finrank ℝ E ∧ ∀ i ∈ S, ∃ j ∈ C, ‖f i - f j‖ < 1/20 := by
  classical
  let sep (U : Finset I) := ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 1/20 ≤ ‖f i - f j‖
  let T := S.powerset.filter sep
  have hem : ∅ ∈ T := by simp [T,sep]
  obtain ⟨C,hc,hm⟩ := exists_max_image T Finset.card ⟨_,hem⟩
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hc
  have hcs := mem_powerset.mp hsub
  refine ⟨C,hcs,pack_centers C f (fun i hi => hs i (hcs hi)) hsep,?_⟩
  intro i hi
  by_contra! h
  have hne : i ∉ C := by
    intro hi'
    have hh := h i hi'
    norm_num at hh
  have hnew : insert i C ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hcs),?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with hxi|hxc
    · subst x
      exact h y ((mem_insert.mp hy).resolve_left (Ne.symm hxy))
    rcases mem_insert.mp hy with hyi|hyc
    · subst y
      rw [norm_sub_rev]
      exact h x hxc
    · exact hsep x hxc y hyc hxy
  have hh := hm _ hnew
  rw [card_insert_of_notMem hne] at hh
  omega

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

lemma frame.length (h : frame A) (i : Fin k) : ‖A i‖ = 1 := by
  have h₁ := h i i
  rw [frob_self,if_pos rfl] at h₁
  nlinarith only [h₁,norm_nonneg (A i)]

lemma remnant_orthogonal (h : frame A) (X : Mat d) (i : Fin k) :
    frob (remnant A X) (A i) = 0 := by
  simp only [remnant,project,frob_sub,frob_sum,frob_scale,h _ i,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte,sub_self]

lemma unit_orthogonal (h : frame A) (X : Mat d) (i : Fin k) : frob (unit A X) (A i) = 0 := by
  rw [unit,frob_scale,remnant_orthogonal h,mul_zero]

lemma unit_length (hp : 0 < ‖remnant A X‖) : ‖unit A X‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

lemma extend_frame (h : frame A) (hp : 0 < ‖remnant A X‖) :
    frame (Fin.cons (unit A X) A) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [frob_self,unit_length hp]
  · simp [unit_orthogonal h]
    exact Ne.symm (Fin.succ_ne_zero _)
  · rw [frob_symm]
    simp [unit_orthogonal h]
  · simp [h _ _]

lemma coefficient (h : frame A) (hp : 0 < ‖remnant A X‖) (Y : Mat d) :
    |frob Y (unit A X)| ≤ ‖remnant A Y‖ := by
  have hv : frob (project A Y) (unit A X) = 0 := by
    rw [project,frob_sum]
    exact sum_eq_zero fun i _ => by rw [frob_scale,frob_symm (A i) (unit A X),unit_orthogonal h,mul_zero]
  have hb := frob_bound (remnant A Y) (unit A X)
  rw [unit_length hp,mul_one] at hb
  conv_lhs at hb => arg 1; rw [remnant,frob_sub,hv,sub_zero]
  exact hb

lemma remnant_next (A : Fin k → Mat d) (X Y : Mat d) :
    remnant (Fin.cons (unit A X) A) Y = remnant A Y - frob Y (unit A X) • unit A X := by
  simp only [remnant,project,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  abel

lemma sum_coordinates (h : frame A) (c : Fin k → ℝ) :
    ‖∑ i, c i • A i‖^2 = ∑ i, c i ^ 2 := by
  let B := ∑ i, c i • A i
  have hb (i : Fin k) : frob B (A i) = c i := by
    simp only [B,frob_sum,frob_scale,h _ i,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  rw [← frob_self,frob_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [frob_scale,frob_symm,hb,sq]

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

private theorem initial (S : Finset (Mat d)) (e : ℝ) :
    Controlled S e (Fin.elim0 : Fin 0 → Mat d) := by
  constructor
  · exact fun i => Fin.elim0 i
  · intro F b _ hf Y hY
    simpa [remnant,project] using hf Y hY
  · intro _ _ _ _ i
    exact Fin.elim0 i

private theorem advance (hc : Controlled S e A) (he : 0 < e) {X : Mat d} (hX : X ∈ S)
    (hp : e < ‖remnant A X‖)
    (hm : ∀ Y ∈ S, ‖remnant A Y‖ ≤ ‖remnant A X‖) :
    Controlled S e (Fin.cons (unit A X) A) := by
  have hpos := he.trans hp
  have hv (F : Mat d →ₗ[ℝ] Mat d) : ‖remnant A X‖ * ‖F (unit A X)‖ = ‖F (remnant A X)‖ := by
    rw [unit,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      mul_inv_cancel_left₀ hpos.ne']
  constructor
  · exact extend_frame hc.ortho hpos
  · intro F b hb hf Y hY
    rw [remnant_next,map_sub,map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have hu := mul_le_mul_of_nonneg_right
      ((coefficient hc.ortho hpos Y).trans (hm Y hY)) (norm_nonneg (F (unit A X)))
    rw [hv] at hu
    rw [pow_succ]
    linarith only [hu,hc.rest F b hb hf X hX,hc.rest F b hb hf Y hY]
  · intro F b hb hf i
    have hg : (2:ℝ)^k*b ≤ 2^(k+1)*b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hb
    refine le_trans ?_ hg
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact (mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)).trans
        ((hv F).trans_le (hc.rest F b hb hf X hX))
    | succ i =>
      rw [Fin.cons_succ]
      exact hc.vectors F b hb hf i

/-- At every stopping depth either there is already a uniformly
approximating frame, or there is a controlled frame of the given size. -/
theorem greedy (S : Finset (Mat d)) (he : 0 < e) (k : ℕ) :
    (∃ j < k, ∃ A : Fin j → Mat d, frame A ∧ ∀ X ∈ S, ‖remnant A X‖ ≤ e) ∨
      ∃ A : Fin k → Mat d, Controlled S e A := by
  induction k with
  | zero => exact Or.inr ⟨_,initial S e⟩
  | succ k ih =>
    rcases ih with ⟨j,hj,A,hA,ha⟩ | ⟨A,hA⟩
    · exact Or.inl ⟨j,by omega,A,hA,ha⟩
    by_cases h : ∀ X ∈ S, ‖remnant A X‖ ≤ e
    · exact Or.inl ⟨k,by omega,A,hA.ortho,h⟩
    push Not at h
    obtain ⟨Y,hY,hp⟩ := h
    obtain ⟨X,hX,hm⟩ := exists_max_image S (fun Z => ‖remnant A Z‖) ⟨Y,hY⟩
    exact Or.inr ⟨_,advance hA he hX (hp.trans_le (hm Y hY)) hm⟩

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

lemma Controlled.bracket_bound (hc : Controlled S e A) (he : 0 < e)
    (hb : 0 ≤ b) (hh : ∀ X ∈ S, ∀ Y ∈ S, ‖bracket X Y‖ ≤ b) (i j : Fin k) :
    ‖bracket (A i) (A j)‖ ≤ (2^k:ℝ)^2*b/e^2 := by
  have h₁ (X : Mat d) (hx : X ∈ S) : ‖bracket X (A j)‖ ≤ 2^k*b/e := by
    rw [le_div_iff₀ he,mul_comm]
    exact hc.vectors (secondSlot X) b hb (hh X hx) j
  have h₂ : e*‖bracket (A i) (A j)‖ ≤ 2^k*(2^k*b/e) :=
    hc.vectors (firstSlot (A j)) _ (by positivity) h₁ i
  rw [le_div_iff₀ (by positivity : 0 < e^2)]
  have h := mul_le_mul_of_nonneg_right h₂ he.le
  rw [mul_assoc (2^k:ℝ),div_mul_cancel₀ _ he.ne'] at h
  linarith only [h]

/-- The quantitative dimension bound in terms of a Frobenius commutator budget. -/
theorem dimension_frob (S : Finset (Mat d)) (he : 0 < e) (hb : 0 ≤ b)
    (hh : ∀ X ∈ S, ∀ Y ∈ S, ‖bracket X Y‖ ≤ b)
    (hsmall : ((d:ℝ)+1) * (2^(d+1):ℝ)^2 * b ≤ e^2) :
    ∃ k ≤ d, ∃ A : Fin k → Mat d, frame A ∧ ∀ X ∈ S, ‖remnant A X‖ ≤ e := by
  rcases greedy S he (d+1) with ⟨k,hk,A,hA,hu⟩|⟨A,hA⟩
  · exact ⟨k,by omega,A,hA,hu⟩
  · exfalso
    apply frame_obstruction hA.ortho (hA.bracket_bound he hb hh)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < e^2),one_mul,← mul_assoc]
    exact hsmall

/-- For orthogonal matrices a bound on the usual commutator in operator norm
suffices for a common approximation to Frobenius error e. -/
theorem dimension (S : Finset (Mat d)) (he : 0 < e) (hb : 0 ≤ b)
    (ho : ∀ X ∈ S, orthogonal X) (hh : ∀ X ∈ S, ∀ Y ∈ S, op (X*Y - Y*X) ≤ b)
    (hsmall : ((d:ℝ)+1)*(2^(d+1):ℝ)^2*(Real.sqrt d*b) ≤ e^2) :
    ∃ k ≤ d, ∃ A : Fin k → Mat d, frame A ∧ ∀ X ∈ S, ‖remnant A X‖ ≤ e := by
  refine dimension_frob S he (mul_nonneg (Real.sqrt_nonneg _) hb) ?_ hsmall
  intro X hx Y hy
  rw [(ho Y hy).bracket_eq]
  exact (frob_le_op _).trans (mul_le_mul_of_nonneg_left (hh X hx Y hy) (Real.sqrt_nonneg _))

end
end Rotation

end
