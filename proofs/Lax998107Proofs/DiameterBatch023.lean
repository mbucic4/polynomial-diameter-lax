import Lax998107Proofs.DiameterBatch022
import Mathlib.Data.Set.Finite.List
import Lax998107Proofs.DiameterBatch021
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.DiameterBatch019

namespace Lax998107Proofs

-- MatrixEnergyNumbers.lean
section

/-! # Numerical estimates for dimensions at most twice the logarithm -/
namespace Rotation
open Real
variable {n d : ℕ} {D : ℝ}

lemma dimension_bounds (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*log n) :
    (d:ℝ)+1 ≤ (n:ℝ)^2 ∧ sqrt d ≤ (n:ℝ)/4 ∧ (2:ℝ)^(d+1) ≤ (n:ℝ)^3 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have h : (d:ℝ) ≤ 2*((n:ℝ)-1) := by linarith only [hd,log_le_sub_one_of_pos hp]
  refine ⟨by nlinarith only [hn',h],sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hn',h]⟩,?_⟩
  have h₂ : (2:ℝ)^d ≤ (n:ℝ)^2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow]
    have he : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    linarith only [hd,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) d)]
  rw [pow_succ,show (n:ℝ)^3 = (n:ℝ)^2*n by ring]
  exact mul_le_mul h₂ (by linarith only [hn']) (by norm_num) (by positivity)

theorem numerical_budget (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*log n) (hD : (n:ℝ) ≤ D) :
    ((d:ℝ)+1)*(2^(d+1):ℝ)^2*(sqrt d*(2/D^200)) ≤ (1/(n:ℝ)^3)^2 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1:ℝ) ≤ n := by linarith only [hn']
  have hn₀ := zero_lt_one.trans_le hp
  have hD₀ := hn₀.trans_le hD
  obtain ⟨h₁,h₂,h₃⟩ := dimension_bounds hn hd
  calc
    _ ≤ (n:ℝ)^2*((n:ℝ)^3)^2*(((n:ℝ)/4)*(2/D^200)) := by gcongr
    _ ≤ (n:ℝ)^9/D^200 := by
      field_simp
      norm_num
    _ ≤ _ := by
      rw [div_pow,one_pow]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul,← pow_mul,← pow_add]
      exact (pow_le_pow_right₀ hp (by decide : 9+3*2 ≤ 200)).trans (pow_le_pow_left₀ hn₀.le hD _)

lemma rounding_range (hn : 100 ≤ n) {x : ℝ} (hx : |x| ≤ (n:ℝ)/4) :
    0 ≤ (n:ℝ)^3*(x+(n:ℝ)/2) ∧ (n:ℝ)^3*(x+(n:ℝ)/2) < (n:ℝ)^4 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  constructor
  · exact mul_nonneg (by positivity) (by linarith only [hp,(abs_le.mp hx).1])
  · rw [show (n:ℝ)^4 = (n:ℝ)^3*n by ring]
    exact mul_lt_mul_of_pos_left (by linarith only [hp,(abs_le.mp hx).2]) (by positivity)

lemma round_near (hn : 100 ≤ n) {x y : ℝ} (hx : |x| ≤ (n:ℝ)/4) (hy : |y| ≤ (n:ℝ)/4)
    (he : ⌊(n:ℝ)^3*(x+(n:ℝ)/2)⌋₊ = ⌊(n:ℝ)^3*(y+(n:ℝ)/2)⌋₊) :
    |x-y| ≤ 1/(n:ℝ)^3 := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h₁ := Nat.floor_le (rounding_range hn hx).1
  have h₂ := Nat.floor_le (rounding_range hn hy).1
  have h₃ := Nat.lt_floor_add_one ((n:ℝ)^3*(x+(n:ℝ)/2))
  have h₄ := Nat.lt_floor_add_one ((n:ℝ)^3*(y+(n:ℝ)/2))
  rw [he] at h₁ h₃
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^3),← abs_of_pos (pow_pos hp 3),← abs_mul]
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄])

end Rotation

end

-- MatrixEnergyRounding.lean
section

/-! # Rounding the projected coordinates

We encode the projected matrix by k integers less than n^4, using
the same shift and mesh in each coordinate. -/
namespace Rotation
open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k n : ℕ} {A : Fin k → Mat d} {X Y : Mat d} {D : ℝ}

private lemma coefficient_range (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*Real.log n)
    (hA : frame A) (hX : orthogonal X) (i : Fin k) :
    |frob X (A i)| ≤ (n:ℝ)/4 := by
  refine (frob_bound _ _).trans ?_
  rw [hA.length,mul_one,← Real.sqrt_sq (norm_nonneg X),hX.length]
  exact (dimension_bounds hn hd).2.1

theorem difference (hA : frame A) {e : ℝ} (he : 0 ≤ e)
    (hx : ‖remnant A X‖ ≤ e) (hy : ‖remnant A Y‖ ≤ e)
    (hc : ∀ i, |frob X (A i) - frob Y (A i)| ≤ e) :
    ‖X-Y‖ ≤ (2 + Real.sqrt k)*e := by
  let c := fun i => frob X (A i) - frob Y (A i)
  have hid : project A X - project A Y = ∑ i, c i • A i := by
    simp only [project,c,sub_smul,sum_sub_distrib]
  have hp : ‖project A X - project A Y‖ ≤ Real.sqrt k * e := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hid,sum_coordinates hA,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    refine le_trans (b := ∑ _i : Fin k, e^2) ?_
      (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
    exact sum_le_sum fun i _ => (sq_abs (c i)).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2)
  have hXY : X - Y = remnant A X - remnant A Y + (project A X - project A Y) := by
    unfold remnant
    abel
  rw [hXY]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add hx hy)) hp).trans_eq (by ring))

private lemma diameter (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*Real.log n) (hk : k ≤ d) :
    (2+Real.sqrt k)*(1/(n:ℝ)^3) < 1/(n:ℝ)^2 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have h : Real.sqrt k ≤ (n:ℝ)/4 :=
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hk)).trans (dimension_bounds hn hd).2.1
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  linarith only [mul_lt_mul_of_pos_right
    (show 2+Real.sqrt k < (n:ℝ) by linarith only [hn',h]) (pow_pos hp 2)]

theorem approximation (S : Finset (Mat d)) (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*Real.log n)
    (hD : (n:ℝ) ≤ D) (ho : ∀ X ∈ S, orthogonal X)
    (hh : ∀ X ∈ S, ∀ Y ∈ S, op (X*Y - Y*X) ≤ 2/D^200) :
    ∃ k ≤ d, ∃ A : Fin k → Mat d, frame A ∧ ∀ X ∈ S, ‖remnant A X‖ ≤ 1/(n:ℝ)^3 := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact dimension S (by positivity) (by positivity) ho hh (numerical_budget hn hd hD)

theorem rotation_codes (S : Finset (Mat d)) (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*Real.log n)
    (hD : (n:ℝ) ≤ D) (ho : ∀ X ∈ S, orthogonal X)
    (hh : ∀ X ∈ S, ∀ Y ∈ S, op (X*Y - Y*X) ≤ 2/D^200) :
    ∃ code : ↥S → Fin (n^(4*d)), ∀ X Y : ↥S, code X = code Y →
      op (X.val-Y.val) < 1/(n:ℝ)^2 := by
  obtain ⟨k,hk,A,hA,he⟩ := approximation S hn hd hD ho hh
  have hcoord (X : ↥S) := coefficient_range hn hd hA (ho X.val X.property)
  let R (X : ↥S) (i : Fin k) := (n:ℝ)^3*(frob X.val (A i)+(n:ℝ)/2)
  have hlt (X : ↥S) (i : Fin k) : ⌊R X i⌋₊ < n^4 := by
    have ha := rounding_range hn (hcoord X i)
    exact_mod_cast (show (⌊R X i⌋₊:ℝ) < (n:ℝ)^4 from (Nat.floor_le ha.1).trans_lt ha.2)
  let C (X : ↥S) (i : Fin k) : Fin (n^4) := ⟨⌊R X i⌋₊,hlt X i⟩
  obtain ⟨ι⟩ : Nonempty ((Fin k → Fin (n^4)) ↪ Fin (n^(4*d))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 4 hk)
  refine ⟨fun X => ι (C X),?_⟩
  intro X Y h
  have hEq : C X = C Y := ι.injective h
  have hc (i : Fin k) : |frob X.val (A i) - frob Y.val (A i)| ≤ 1/(n:ℝ)^3 :=
    round_near hn (hcoord X i) (hcoord Y i) (congrArg Fin.val (congrFun hEq i))
  exact (op_le_frob _).trans_lt ((difference hA (by positivity)
    (he X.val X.property) (he Y.val Y.property) hc).trans_lt (diameter hn hd hk))

end
end Rotation

end

-- MatrixEnergyCenters.lean
section

/-! # Coding rotations by a center and rounded coordinates

The index type can contain repeated rotations. Within each cluster, left
translate by the inverse of the center and use approximate commutation
only on those translated rotations. -/
namespace Rotation
open Finset RotationWord
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d n : ℕ} {D : ℝ}

lemma local_codes (e : E ≃ₗᵢ[ℝ] Space d) (S : Finset I) (W : I → Rot E)
    (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*Real.log n) (hD : (n:ℝ) ≤ D)
    (hh : ∀ i ∈ S, ∀ j ∈ S, gap (W i * W j) (W j * W i) ≤ 2/D^200) :
    ∃ c : I → Fin (n^(4*d)), ∀ i ∈ S, ∀ j ∈ S, c i = c j → gap (W i) (W j) < 1/(n:ℝ)^2 := by
  classical
  let f := fun i => matrixOf e (W i)
  have ho : ∀ X ∈ S.image f, orthogonal X := by
    intro X hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact matrix_orthogonal _ _
  have h : ∀ X ∈ S.image f, ∀ Y ∈ S.image f, Rotation.op (X*Y-Y*X) ≤ 2/D^200 := by
    intro X hx Y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    unfold f
    rw [← matrix_mul,← matrix_mul,matrix_gap]
    exact hh i hi j hj
  obtain ⟨c,hc⟩ := rotation_codes (S.image f) hn hd hD ho h
  let up (i : I) (hi : i ∈ S) : ↥(S.image f) := ⟨f i,mem_image_of_mem _ hi⟩
  let zero : Fin (n^(4*d)) := ⟨0,pow_pos (by omega : 0 < n) _⟩
  refine ⟨(fun i => if hi : i ∈ S then c (up i hi) else zero),?_⟩
  intro i hi j hj he
  simp only [dif_pos hi,dif_pos hj] at he
  rw [← matrix_gap e]
  exact hc (up i hi) (up j hj) he

theorem find_centers [Fintype I] (e : E ≃ₗᵢ[ℝ] Space d) (W : I → Rot E) :
    ∃ C : Finset I, C.card ≤ 41^(d^2) ∧ ∀ i, ∃ j : ↥C, gap (W i) (W j.val) < 1/20 := by
  let f := fun i => Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixOf e (W i))
  obtain ⟨C,_,hc,h⟩ := centers univ f (fun i _ => matrix_norm e (W i))
  rw [operator_dimension] at hc
  refine ⟨C,hc,?_⟩
  intro i
  obtain ⟨j,hj,he⟩ := h i (mem_univ _)
  refine ⟨⟨j,hj⟩,?_⟩
  change gap (W i) (W j) < _
  rw [← matrix_gap e, Rotation.op, map_sub]
  exact he

theorem centered_codes [Fintype I] (e : E ≃ₗᵢ[ℝ] Space d) (W : I → Rot E)
    (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*Real.log n) (hD : (n:ℝ) ≤ D)
    (hh : ∀ t i j : I, gap (W i) (W t) < 1/20 → gap (W j) (W t) < 1/20 →
      gap (((W t)⁻¹*W i)*((W t)⁻¹*W j)) (((W t)⁻¹*W j)*((W t)⁻¹*W i)) ≤ 2/D^200) :
    ∃ c : I → Fin (41^(d^2)*n^(4*d)), ∀ i j, c i = c j → gap (W i) (W j) < 1/(n:ℝ)^2 := by
  classical
  obtain ⟨C,hc,h⟩ := find_centers e W
  choose α hα using h
  let F := fun t : ↥C => univ.filter (fun i => α i = t)
  have hh' (t : ↥C) (i : I) (hi : i ∈ F t) : gap (W i) (W t.val) < 1/20 := by
    rw [← (mem_filter.mp hi).2]
    exact hα i
  have codes (t : ↥C) := local_codes e (F t) (fun i => (W t.val)⁻¹ * W i) hn hd hD
    (fun i hi j hj => hh _ _ _ (hh' t i hi) (hh' t j hj))
  choose β hβ using codes
  obtain ⟨ι⟩ : Nonempty ((↥C × Fin (n^(4*d))) ↪ Fin (41^(d^2)*n^(4*d))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hc
  refine ⟨(fun i => ι (α i,β (α i) i)),?_⟩
  intro i j he
  obtain ⟨ha,hb⟩ := Prod.mk.inj (ι.injective he)
  rw [ha] at hb
  have hsame := hβ (α j) i (mem_filter.mpr ⟨mem_univ _,ha⟩)
    j (mem_filter.mpr ⟨mem_univ _,rfl⟩) hb
  rw [gap_left] at hsame
  exact hsame

end
end Rotation

end

-- MatrixEnergyWords.lean
section

/-! # Applying the center argument to the rotations of short words -/
namespace Rotation
open RotationWord
noncomputable section
variable {J E : Type*} [Finite J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d n r : ℕ} {D : ℝ}

/-- Only the commutators of rotations close to the identity are needed. -/
theorem word_codes (e : E ≃ₗᵢ[ℝ] Space d) (A : Action J E)
    (hn : 100 ≤ n) (hd : (d:ℝ) ≤ 2*Real.log n) (hD : (n:ℝ) ≤ D)
    (hh : ∀ u v : List J, u.length ≤ 2*r → v.length ≤ 2*r →
      gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
      gap (comm (A.rot u) (A.rot v)) 1 ≤ 2/D^200) :
    ∃ c : {w : List J // w.length ≤ r} → Fin (128^(d^2)*n^(4*d)),
      ∀ u v, c u = c v → A.close n u v := by
  classical
  let I := {w : List J // w.length ≤ r}
  let _ : Fintype I := (List.finite_length_le J r).fintype
  let W (i : I) := A.rot i.val
  let step (t i : I) := A.invert t.val ++ i.val
  have hlen (t i : I) : (step t i).length ≤ 2*r := by
    unfold step
    rw [List.length_append,A.invert_length]
    have ht := t.property
    have hi := i.property
    omega
  have he (t i : I) : A.rot (step t i) = (W t)⁻¹ * W i := by
    unfold step W
    rw [A.rot_append,A.rot_invert]
  have hgap (t i : I) (hi : gap (W i) (W t) < 1/20) : gap (A.rot (step t i)) 1 ≤ 1/10 := by
    rw [he,← gap_left (W t),mul_inv_cancel_left,mul_one]
    linarith only [hi]
  have h (t i j : I) (hi : gap (W i) (W t) < 1/20) (hj : gap (W j) (W t) < 1/20) :
      gap (((W t)⁻¹*W i)*((W t)⁻¹*W j)) (((W t)⁻¹*W j)*((W t)⁻¹*W i)) ≤ 2/D^200 := by
    rw [← he,← he,← comm_gap]
    exact hh _ _ (hlen t i) (hlen t j) (hgap t i hi) (hgap t j hj)
  obtain ⟨c,hc⟩ := centered_codes e W hn hd hD h
  have hle : 41^(d^2)*n^(4*d) ≤ 128^(d^2)*n^(4*d) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  refine ⟨fun i => Fin.castLE hle (c i),?_⟩
  intro u v huv
  have hv := congrArg Fin.val huv
  exact hc u v (Fin.ext hv)

/-- A code that respects equality bounds the number of classes. -/
theorem code_bound {I : Type*} {N : ℕ} (s : Setoid I) (c : I → Fin N)
    (hc : ∀ i j, c i = c j → s.r i j) :
    Nat.card (Quotient s) ≤ N := by
  let f : Quotient s → Fin N := fun q => c q.out
  have hi : Function.Injective f := by
    intro i j he
    have h := Quotient.sound (s := s) (hc i.out j.out he)
    rwa [Quotient.out_eq,Quotient.out_eq] at h
  simpa using Nat.card_le_card_of_injective f hi

end
end Rotation

end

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

theorem labels (e : E ≃ₗᵢ[ℝ] Rotation.Space d)
    (hn : 100 ≤ n) (hD : n ≤ D) (hd : (d:ℝ) ≤ 2*Real.log n)
    (hP : A.PowerBound (D^10) n (error D)) :
    ∃ c : Short J D → Fin (128^(d^2)*n^(4*d)),
      ∀ u v, c u = c v → A.close n u v :=
  Rotation.word_codes e A hn hd (D := (D:ℝ)) (by exact_mod_cast hD)
    (A.approximate_commute (by omega) hD hP)

theorem class_count (e : E ≃ₗᵢ[ℝ] Rotation.Space d)
    (hn : 100 ≤ n) (hD : n ≤ D) (hd : (d:ℝ) ≤ 2*Real.log n)
    (hP : A.PowerBound (D^10) n (error D)) :
    Nat.card (Quotient (classes A (by omega : 2 ≤ n) hD hP)) ≤ 128^(d^2)*n^(4*d) := by
  obtain ⟨c,hc⟩ := labels A e hn hD hd hP
  exact Rotation.code_bound _ c hc

theorem lemma_twenty_one {G : Type*} [Group G] [Finite G] (p : J → G)
    (e : E ≃ₗᵢ[ℝ] Rotation.Space d)
    (hn : 100 ≤ n) (hD : n ≤ D) (hd : (d:ℝ) ≤ 2*Real.log n)
    (ho : ∀ w : List J, w.length ≤ D^10 → orderOf (w.map p).prod ≤ n^2)
    (he : ∀ w : List J, w.length ≤ D^30 → (w.map p).prod = 1 →
      gap (A.rot w) 1 + ‖A.shift w‖ ≤ error D) :
    ∃ s : Setoid (Short J D),
      (∀ u v, s.r u v ↔ A.close n u v) ∧
      Nat.card (Quotient s) ≤ 128^(d^2)*n^(4*d) ∧
      ∀ u v, s.r u v → ‖A.shift u - A.shift v‖ ≤ 4*error D := by
  have hn' : 2 ≤ n := by omega
  have hP := A.powerBound_of_twenty_seven p hn' hD ho he
  exact ⟨classes A hn' hD hP,fun _ _ => Iff.rfl,class_count A e hn hD hd hP,
    fun u v => A.short_displacement hn' hD hP u.property v.property⟩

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

lemma rescale (hu : 100 ≤ u) (hh : 1 ≤ (d:ℝ)*h*u) :
    ∃ t : ℝ, ‖t‖ ≤ u ∧ t^2*((d:ℝ)*h) = 8 := by
  have hu' : 0 < u := by linarith only [hu]
  have hx : 0 < (d:ℝ)*h :=
    pos_of_mul_pos_left (by linarith only [hh] : 0 < (d:ℝ)*h*u) hu'.le
  refine ⟨√(8/((d:ℝ)*h)),?_,?_⟩
  · rw [Real.norm_of_nonneg (sqrt_nonneg _),Real.sqrt_le_iff]
    refine ⟨hu'.le,(div_le_iff₀ hx).mpr ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hh hu'.le,hu]
  · rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hx.ne']

theorem Moments.normalized (m : Moments A w D d u h)
    (b : Budget n D u) (hh : 0 ≤ h) (hp : 1 ≤ p) (hd : 4000*p ≤ d)
    {t : ℝ} (hu : ‖t‖ ≤ u) (ht : t^2*((d:ℝ)*h) = 8) :
    Hyp w (fun a => t • A.step a) D p (u^2) := by
  have h₀ := b.pos
  refine ⟨m.nn,m.total,hp,one_le_pow₀ b.one,?_,?_,?_,?_⟩
  · intro a _
    rw [norm_smul,sq]
    exact mul_le_mul hu (m.jump a) (norm_nonneg _) h₀.le
  · have he : (∑ a, w a • t • A.step a) = t • ∑ a, w a • A.step a := by
      rw [smul_sum]
      exact sum_congr rfl fun a _ => smul_comm _ _ _
    rw [he,norm_smul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hu m.mean (norm_nonneg _) h₀.le)
      (by positivity)).trans b.drift
  · have he (a : J) : w a * ‖t • A.step a‖^2 = t^2*(w a * ‖A.step a‖^2) := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      ring
    simp only [he,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left m.variance (sq_nonneg t),ht]
  · intro x
    have he (a : J) : w a * ⟪x,t • A.step a⟫^2 = t^2*(w a * ⟪x,A.step a⟫^2) := by
      rw [real_inner_smul_right]
      ring
    simp only [he,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (m.direction x) (sq_nonneg t)).trans ?_
    have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
    have hd' : 4000*(p:ℝ) ≤ d := by exact_mod_cast hd
    apply (le_div_iff₀ (by positivity : 0 < 50*(p:ℝ))).mpr
    linarith only [mul_le_mul_of_nonneg_right hd' (show 0 ≤ t^2*h*‖x‖^2 by positivity),
      congrArg (fun z => z*‖x‖^2) ht,sq_nonneg ‖x‖]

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

theorem uniform_shift (c : {w : List J // w.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (hP : A.PowerBound H n δ) (hr : 2*r ≤ H) (hn : 0 < n)
    (hδ : 4*δ < cutoff n) (hq : ∀ a, ‖A.step a‖ ≤ q) (h₀ : 0 ≤ q)
    (hw : w.length ≤ r) :
    ‖A.shift w‖ ≤ (M:ℝ)*q + 4*δ := by
  obtain ⟨v,hv,hvr,hvw⟩ :=
    A.short_representative c hc (A.close_equivalence hP hr hn hδ) hw
  have hd := (A.close_estimates hP (by omega) (by omega) hvw).2
  have hu := (A.shift_bound hq v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) h₀)
  have hh := norm_sub_le (A.shift v) (A.shift v - A.shift w)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add hu hd)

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

theorem predictable (t : ℝ) (m : ℕ) :
    Twenty.Predictable (fun a => t • A.step a)
      (fun j q => t • A.shift (readWord j q)) m := by
  intro j _ q
  refine ⟨A.rot (readWord j q),fun a => ?_⟩
  dsimp only
  rw [read_extend,shift_append,shift,shift,map_zero,add_zero,smul_add,map_smul]

variable [Fintype J] {t B δ : ℝ} {n m p r M H : ℕ} {w : J → ℝ}

theorem encoding_lower (c : {u : List J // u.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (hP : A.PowerBound H n δ) (hr : 2*r ≤ H) (hm : m ≤ r)
    (hδ : ‖t‖*(4*δ) ≤ 1)
    (hh : Hyp w (fun a => t • A.step a) m p B) :
    ((offset B p+(m:ℝ)/2)/(offset B p+1))^p ≤ (M:ℝ) := by
  let u (q : Fin m → J) : {v : List J // v.length ≤ r} := ⟨readWord m q, by simpa using hm⟩
  have hd (q s : Fin m → J) (he : c (u q) = c (u s)) :
      ‖t • A.shift (readWord m q) - t • A.shift (readWord m s)‖ ≤ 1 := by
    have hq := (u q).property
    have hs := (u s).property
    have h := (A.close_estimates hP (by omega) (by omega) (hc _ _ he)).2
    rw [← smul_sub,norm_smul]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg t)).trans hδ
  have h := encoding_card hh (fun _ => by simp [readWord,shift])
    (A.predictable t m) univ (fun q => c (u q)) (fun _ _ => mem_univ _)
    (fun q s _ _ => hd q s)
  simpa only [card_univ,Fintype.card_fin] using h

end Action
end
end RotationWord

end

-- RotationWordContradiction.lean
section

/-! # Completing the large-operator case from (25) and the power bound

If the dimension is small, every class has a short representative,
yet some word has a large displacement. In larger dimension the
small-ball bound forces more labels than Lemma 21 permits.
-/
namespace RotationWord
open Real
noncomputable section

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Action J E} {w : J → ℝ} {n D d : ℕ} {h u : ℝ}

theorem impossible (b : Budget n D u) (hd : (d:ℝ) ≤ 2*Real.log n)
    (e : E ≃ₗᵢ[ℝ] Rotation.Space d) (h₁ : 1 ≤ d) (hh : 1 ≤ h*u)
    (m : Moments A w D d u h) (hP : A.PowerBound (D^10) n (error D)) : False := by
  have hn := b.degree
  have hn' : 2 ≤ n := by omega
  have hD := b.hD
  have hs := size_bound (hn'.trans hD)
  have hr : D ≤ D^3 := le_self_pow₀ (by omega) (by decide)
  have h₁' : (1:ℝ) ≤ d := by exact_mod_cast h₁
  have h₀ : 0 ≤ h := nonneg_of_mul_nonneg_left (by linarith only [hh] : 0 ≤ h*u) b.pos
  have hx : 1 ≤ (d:ℝ)*h*u := by
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h₁' hh
  obtain ⟨c,hc⟩ := labels A e hn hD hd hP
  by_cases hsmall : d < 4000
  · have hc' := b.count hd (p := 1) (by omega)
    rw [pow_one] at hc'
    have hb (v : List J) (hv : v.length ≤ D) : ‖A.shift v‖ ≤ u^3 :=
      (A.uniform_shift c hc hP hs (by omega) (error_separation hn' hD) m.jump b.pos.le
        (hv.trans hr)).trans (b.label_radius hc')
    exact (b.escape hx).not_ge (A.bounded_moment w m.nn m.total m.mean m.variance D hb)
  · let p := d / 4000
    have hp : 1 ≤ p := by unfold p; omega
    have hl : 4000*p ≤ d := by unfold p; omega
    have hu : 100*(p:ℝ) ≤ u := by
      have hl' : 4000*(p:ℝ) ≤ d := by exact_mod_cast hl
      have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
      linarith only [hl',hd,Real.log_le_sub_one_of_pos hn₀,b.lower,Nat.cast_nonneg (α := ℝ) p]
    obtain ⟨t,ht,he⟩ := rescale b.large hx
    have he' : ‖t‖*(4*error D) ≤ 1 :=
      (mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num) (error_nonneg D))).trans b.error_small
    have hbound := A.encoding_lower c hc hP hs hr he' (m.normalized b h₀ hp hl ht he)
    have hcount := b.count hd (p := p) (by unfold p; omega)
    exact (pow_lt_pow_left₀ (b.high_ratio hu) b.pos.le (by omega : p ≠ 0)).not_ge
      (hbound.trans hcount)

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

/-- Under (25) and approximate intertwining of the projected letters,
some element of the T-ball must have order greater than n². -/
theorem large_order (b : Budget n D u) (hd : (d:ℝ) ≤ 2*Real.log n)
    (e : E ≃ₗᵢ[ℝ] Rotation.Space d) (h₁ : 1 ≤ d) (hh : 1 ≤ h*u)
    (p : J → Equiv.Perm V) (hs : ∀ x ∈ S, x⁻¹ ∈ S) (hp : ∀ a, p a ∈ ball S s)
    (ht : D^10*s ≤ T) (ρ : Equiv.Perm V →* Rot F) (B : Equiv.Perm V → F)
    (hc : ∀ g k, B (g*k) = B g + ρ g (B k)) (hq : ∀ a, ‖B (p a)‖ ≤ u)
    (P : F →L[ℝ] E) (hnorm : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hlift : ∀ y, ∃ x, P x = y ∧ ‖x‖ = ‖y‖)
    (R : J → Rot E)
    (hl : ∀ a x, ‖R a (P x) - P (ρ (p a) x)‖ ≤ 2/(D:ℝ)^400 * ‖x‖)
    (w : J → ℝ) (hw : ∀ a, 0 ≤ w a) (htot : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • P (B (p a))‖ ≤ 1/(D:ℝ)^8)
    (hv : 2/5*((d:ℝ)*h) ≤ ∑ a, w a * ‖P (B (p a))‖^2)
    (hu : ∀ x : E, (∑ a, w a * ⟪x,P (B (p a))⟫^2) ≤ 7*h*‖x‖^2) :
    ∃ g ∈ ball S T, n^2 < orderOf g := by
  by_contra! ho
  have hn : 2 ≤ n := (by decide : 2 ≤ 100).trans b.degree
  have hD := hn.trans b.hD
  let A := paired p B P R
  have hP : A.PowerBound (D^10) n (error D) := by
    refine A.powerBound_of_twenty_seven (signed p) hn b.hD
      (word_order _ (signed_mem p hs hp) ht ho) ?_
    refine A.equation_twenty_seven (signed p) ρ B P hD hc (fun _ => rfl)
      (signed_error p ρ P R hl) ?_ hlift
    exact fun a => (signed_norm p ρ B hc hq a).trans b.to_time
  have m : Moments A (signedWeight w) D d u h := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a
      cases a with
      | inl a => exact hw a
      | inr _ => exact le_rfl
    · simpa [Fintype.sum_sum_type,signedWeight] using htot
    · exact fun a => (hnorm _).trans (signed_norm p ρ B hc hq a)
    · simpa [Fintype.sum_sum_type,A,paired,signedWeight,signed] using hm
    · simpa [Fintype.sum_sum_type,A,paired,signedWeight,signed] using hv
    · intro x
      simpa [Fintype.sum_sum_type,A,paired,signedWeight,signed] using hu x
  exact impossible b hd e h₁ hh m hP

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

omit [DecidableEq V] [FiniteDimensional ℝ F] in
lemma block_cocycle (M : Walk.Model S F T) (s : ℕ) (g k : Equiv.Perm V) :
    (√(s:ℝ))⁻¹ • M.b (g*k) =
      (√(s:ℝ))⁻¹ • M.b g + walkHom M g ((√(s:ℝ))⁻¹ • M.b k) := by
  rw [M.add,smul_add,map_smul]
  rfl

omit [DecidableEq V] in
lemma mean_onto (M : Walk.Model S F T) (U : Submodule ℝ F)
    (q : J → Fin s → S) (w : J → ℝ) :
    ‖∑ a, w a • U.orthogonalProjectionOnto (M.block s (q a))‖ =
      ‖∑ a, w a • U.starProjection (M.block s (q a))‖ := by
  change ‖U.subtypeL (∑ a, w a • U.orthogonalProjectionOnto (M.block s (q a)))‖ = _
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem walk_large_order (M : Walk.Model S F T) (U : Submodule ℝ F)
    (b : Budget n D u) (he : d = finrank ℝ U) (hd : (d:ℝ) ≤ 2*Real.log n)
    (h₁ : 1 ≤ d) (hh : 1 ≤ h*u)
    (hs : ∀ x ∈ S, x⁻¹ ∈ S) (q : J → Fin s → S) (ht : D^10*s ≤ T)
    (hq : ∀ a, ‖M.block s (q a)‖ ≤ u)
    (hl : ∀ a, ∃ R : Rot U, ∀ x : F,
      ‖R (U.orthogonalProjectionOnto x) -
          U.orthogonalProjectionOnto (M.ρ (Walk.value s (q a)) x)‖ ≤ 2/(D:ℝ)^400*‖x‖)
    (w : J → ℝ) (hw : ∀ a, 0 ≤ w a) (htot : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • U.starProjection (M.block s (q a))‖ ≤ 1/(D:ℝ)^8)
    (hv : 2/5*((d:ℝ)*h) ≤ ∑ a, w a * ‖U.starProjection (M.block s (q a))‖^2)
    (hu : ∀ x : F, (∑ a, w a * ⟪x,U.starProjection (M.block s (q a))⟫^2) ≤ 7*h*‖x‖^2) :
    ∃ g ∈ ball S T, n^2 < orderOf g := by
  subst d
  choose R hR using hl
  have hm' := (mean_onto M U q w).trans_le hm
  refine large_order b hd (stdOrthonormalBasis ℝ U).repr h₁ hh
    (fun a => Walk.value s (q a)) hs (fun a => Walk.in_ball s (q a)) ht (walkHom M)
    (fun g => (√(s:ℝ))⁻¹ • M.b g) (block_cocycle M s) hq
    U.orthogonalProjectionOnto U.norm_orthogonalProjectionOnto_apply_le ?_
    R hR w hw htot hm' hv ?_
  · exact fun y => ⟨y.val,U.orthogonalProjectionOnto_mem_subspace_eq_self y,rfl⟩
  · exact fun x => hu x.val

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

lemma compress (U : Submodule ℝ F) (V : Rot F)
    (hD : (100:ℝ) ≤ D) (hc : defectNorm U V ≤ (D:ℝ)^(-400:ℝ)) :
    ∃ R : Rot U, ∀ x : F,
      ‖R (U.orthogonalProjectionOnto x) - U.orthogonalProjectionOnto (V x)‖ ≤
        2/(D:ℝ)^400*‖x‖ := by
  have h₁ : (1:ℝ) ≤ D := by linarith only [hD]
  rw [Real.rpow_neg (by positivity),show (400:ℝ) = ↑(400:ℕ) by norm_num,Real.rpow_natCast,
    ← one_div] at hc
  have hl : (2:ℝ) ≤ (D:ℝ)^400 :=
    (by linarith only [hD] : (2:ℝ) ≤ D).trans (le_self_pow₀ h₁ (by decide))
  obtain ⟨R,hr⟩ := Polar.orthogonal_compression U V (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hl) hc
  refine ⟨R,fun x => (hr x).trans_eq ?_⟩
  rw [← mul_div_assoc,mul_one]

theorem projected_order (M : Walk.Model S F T) (U : Submodule ℝ F)
    (b : Budget n D u) (hd : (finrank ℝ U:ℝ) ≤ 2*Real.log n)
    (h₁ : 1 ≤ finrank ℝ U) (hh : 1 ≤ h*u)
    (hs : ∀ x ∈ S, x⁻¹ ∈ S) (ht : D^10*s ≤ T)
    (A : Finset (Fin s → S)) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (htot : ∑ a, w a = 1)
    (hq : ∀ a : A, ‖M.block s a.val‖ ≤ u)
    (hc : ∀ a : A, defectNorm U (M.ρ (Walk.value s a.val)) ≤ (D:ℝ)^(-400:ℝ))
    (hm : ‖∑ a, w a • U.starProjection (M.block s a.val)‖ ≤ (D:ℝ)^(-8:ℝ))
    (hv : 2/5*((finrank ℝ U:ℝ)*h) ≤ ∑ a, w a * ‖U.starProjection (M.block s a.val)‖^2)
    (hu : ∀ x : F, (∑ a, w a * ⟪x,U.starProjection (M.block s a.val)⟫^2) ≤ 7*h*‖x‖^2) :
    ∃ g ∈ ball S T, n^2 < orderOf g := by
  rw [Real.rpow_neg (by positivity),show (8:ℝ) = ↑(8:ℕ) by norm_num,Real.rpow_natCast,
    ← one_div] at hm
  exact walk_large_order M U b rfl hd h₁ hh hs (fun a : A => a.val) ht hq
    (fun a => compress _ _ b.time_large (hc a)) w hw htot hm hv hu

lemma projection_direction {I : Type*} [Fintype I] (U : Submodule ℝ F) (w : I → ℝ)
    (Y : I → F) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ x : F, (∑ i, w i * ⟪x,Y i⟫^2) ≤ c*‖x‖^2) (x : F) :
    (∑ i, w i * ⟪x,U.starProjection (Y i)⟫^2) ≤ c*‖x‖^2 := by
  simp_rw [← U.inner_starProjection_left_eq_right]
  exact (hu _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (U.norm_starProjection_apply_le x) _) hc)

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

-- SmallBallTailNormalize.lean
section

/-! # Conditional moments from an excluded second moment bound -/
namespace Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D h : ℝ} {d : ℕ}

theorem conditional (g : I → Prop) [DecidablePred g] (w b : I → ℝ) (Y Z : I → E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hY : ∀ i, ‖Y i‖ ≤ b i) (hZ : ∀ i, ‖Z i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ D^(-9:ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D^(-10:ℝ))
    (hv : (d:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖Z i‖^2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x,Y i⟫^2) ≤ (6*h+3*D^(-10:ℝ))*‖x‖^2) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        (∀ i, v i ≠ 0 → g i) ∧ ‖∑ i, v i • Y i‖ ≤ D^(-8:ℝ) ∧
        2/5*((d:ℝ)*h) ≤ ∑ i, v i * ‖Z i‖^2 ∧
        ∀ x : E, (∑ i, v i * ⟪x,Y i⟫^2) ≤ 7*h*‖x‖^2 := by
  let s := univ.filter g
  let m := ∑ i ∈ s, w i
  let v := fun i => if g i then m⁻¹*w i else 0
  obtain ⟨h₁,h₂⟩ := retained_mass g hw ht b htail
  obtain ⟨hm₀,hm',hv',hu'⟩ := loss hd hD hh (m := m) h₁
  have he (a : I → ℝ) : ∑ i, v i * a i = m⁻¹ * (∑ i ∈ s, w i * a i) := by
    unfold v s
    simp only [ite_mul,zero_mul,mul_assoc,← sum_filter,mul_sum]
  refine ⟨v,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold v
    split
    · exact mul_nonneg (inv_nonneg.mpr hm₀.le) (hw i)
    · exact le_rfl
  · change (∑ i, if g i then m⁻¹*w i else 0) = 1
    rw [← sum_filter,← mul_sum]
    exact inv_mul_cancel₀ hm₀.ne'
  · intro i hi
    exact Classical.byContradiction fun h => hi (if_neg h)
  · have hy : ∑ i, v i • Y i = m⁻¹ • (∑ i ∈ s, w i • Y i) := by
      unfold v s
      simp only [ite_smul,zero_smul,mul_smul,← sum_filter,smul_sum]
    rw [hy,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hm₀]
    exact (retained_mean g b Y hw hY htail hm).trans hm'
  · rw [he (fun i => ‖Z i‖^2),le_inv_mul_iff₀ hm₀]
    have hpos : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (by positivity)
    have hb : m * (2/5*((d:ℝ)*h)) ≤ 2/5*((d:ℝ)*h) := mul_le_of_le_one_left
      (by positivity) h₂
    refine hb.trans ?_
    exact le_of_add_le_add_right (hv'.trans (hv.trans (retained_second g b Z hw hZ htail)))
  · intro x
    rw [he (fun i => ⟪x,Y i⟫^2),inv_mul_le_iff₀ hm₀,← mul_assoc]
    refine le_trans ?_ ((hu x).trans (mul_le_mul_of_nonneg_right hu' (sq_nonneg _)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

end Twenty.Tail

end

-- SmallBallTailCondition.lean
section

/-! # Conditional moments on the subtype of allowed words -/
namespace Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D u h : ℝ} {d : ℕ}

private theorem restricted_sum {F : Type*} [AddCommMonoid F] (g : I → Prop)
    [DecidablePred g] (f : I → F) (hf : ∀ i, ¬g i → f i = 0) :
    ∑ i : univ.filter g, f i.val = ∑ i, f i := by
  rw [sum_coe_sort,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · rename_i h
    exact (hf i h).symm

theorem condition (w C : I → ℝ) (Y : I → E) (P : E →L[ℝ] E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    (htail : (∑ i, if C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ u then 0 else w i * (1+‖Y i‖^2)) ≤ D^(-9:ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D^(-10:ℝ))
    (hv : (d:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖P (Y i)‖^2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x,P (Y i)⟫^2) ≤ (6*h+3*D^(-10:ℝ))*‖x‖^2) :
    ∃ (s : Finset I) (v : s → ℝ), (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1 ∧
        (∀ a : s, ‖Y a.val‖ ≤ u) ∧ (∀ a : s, C a.val ≤ D^(-400:ℝ)) ∧
        ‖∑ a, v a • P (Y a.val)‖ ≤ D^(-8:ℝ) ∧
        2/5*((d:ℝ)*h) ≤ ∑ a, v a * ‖P (Y a.val)‖^2 ∧
        ∀ x : E, (∑ a, v a * ⟪x,P (Y a.val)⟫^2) ≤ 7*h*‖x‖^2 := by
  let g := fun i => C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ u
  have hm' : ‖∑ i, w i • P (Y i)‖ ≤ D^(-10:ℝ) := by
    simpa only [map_sum,map_smul] using (hp _).trans hm
  obtain ⟨v,hn,h₁,h₂,h₃,h₄,h₅⟩ := conditional g w (fun i => ‖Y i‖)
    (fun i => P (Y i)) (fun i => P (Y i)) hd hD hh hw ht
    (fun i => hp (Y i)) (fun i => hp (Y i)) htail hm' hv hu
  have hz (i) (hi : ¬g i) : v i = 0 := not_ne_iff.mp fun hv => hi (h₂ i hv)
  refine ⟨univ.filter g,fun a => v a.val,fun a => hn a.val,
    (restricted_sum g v hz).trans h₁,?_,?_,?_,?_,?_⟩
  · intro a
    exact (mem_filter.mp a.property).2.2
  · intro a
    exact (mem_filter.mp a.property).2.1
  · rw [restricted_sum g (fun i => v i • P (Y i)) (fun i hi => by rw [hz i hi,zero_smul])]
    exact h₃
  · rw [restricted_sum g (fun i => v i * ‖P (Y i)‖^2) (fun i hi => by rw [hz i hi,zero_mul])]
    exact h₄
  · intro x
    rw [restricted_sum g (fun i => v i * ⟪x,P (Y i)⟫^2) (fun i hi => by rw [hz i hi,zero_mul])]
    exact h₅ x

end Twenty.Tail

end

-- RotationWordExit.lean
section

/-! # The large-operator case of Proposition 19

Starting with the two block estimates (23) and (24), truncate and
condition, compress, count rotations and use the resulting displacement
bounds to force an element of large order.
-/
namespace RotationWord
open Walk WordBall Five Finset Real Module
open scoped RealInnerProductSpace
noncomputable section
variable {F V : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {D s t T : ℕ} {h : ℝ}

theorem large_operator_exit (M : Walk.Model S F T) (U : Submodule ℝ F)
    (B : Walk.Schedule (Fintype.card V) D T s t h) (hs : ∀ x ∈ S, x⁻¹ ∈ S)
    (h₁ : 1 ≤ finrank ℝ U) (hd : (finrank ℝ U:ℝ) ≤ 2/h)
    (hc : (∑ q : Fin s → S, trials M.w q *
      defectNorm U (M.ρ (Walk.value s q))^2) ≤ 1/(D:ℝ)^1999)
    (hv : (finrank ℝ U:ℝ)*h/2 - 3*√(s:ℝ)*M.eps ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2)
    (hu : ∀ x : F, (∑ q : Fin s → S, trials M.w q * ⟪x,M.block s q⟫^2) ≤
      (6*h + 3*√(s:ℝ)*M.eps)*‖x‖^2) :
    ∃ g ∈ ball S T, (Fintype.card V)^2 < orderOf g := by
  classical
  let C : (Fin s → S) → ℝ := fun q => defectNorm U (M.ρ (Walk.value s q))
  let u := (Fintype.card V:ℝ)^1000000000
  have b : Budget (Fintype.card V) D u :=
    Budget.of_power ((by decide : 100 ≤ 100000000).trans B.degree) B.size
  have hh := B.hmul.trans (mul_le_mul_of_nonneg_left b.lower B.hpos.le)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left b.to_time B.hpos.le)
  have hc' : (∑ q : Fin s → S, trials M.w q * C q^2) ≤ (D:ℝ)^(-1999:ℝ) := by
    rw [Real.rpow_neg (by positivity),show (1999:ℝ) = ↑(1999:ℕ) by norm_num,Real.rpow_natCast,
      ← one_div]
    exact hc
  have ht := truncate M C B.large B.size B.lower B.order_length hc'
  have hp := (block_prices M B.Dpos B.lower B.order_length).1
  have hm := (M.block_mean s B.spos).trans hp
  have hv' : (finrank ℝ U:ℝ)*h/2 - 3*(D:ℝ)^(-10:ℝ) ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2 := by
    linarith only [hv,hp]
  have hu' (x : F) : (∑ q : Fin s → S, trials M.w q *
      ⟪x,U.starProjection (M.block s q)⟫^2) ≤ (6*h + 3*(D:ℝ)^(-10:ℝ))*‖x‖^2 := by
    have h₀ := B.hpos
    refine projection_direction U (trials M.w) (M.block s) (by positivity) ?_ x
    intro y
    exact (hu y).trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) (sq_nonneg _))
  obtain ⟨A,w,hw,htot,hq,hC,hmean,hvar,hdir⟩ :=
    Twenty.Tail.condition (trials M.w) C (M.block s) U.starProjection
      h₁ b.time_large hh' (trials_nn M.w M.nn) (trials_total M.w M.total)
      U.norm_starProjection_apply_le ht hm hv' hu'
  exact projected_order M U b (hd.trans B.log_rank) h₁ hh hs B.order_length
    A w hw htot hq hC hmean hvar hdir

end
end RotationWord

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

lemma testError_nonneg (ν : Prob V) (f : V → ℕ) (a : Equiv.Perm V → V → ℕ) :
    0 ≤ testError ν f a :=
  sum_nonneg fun g _ => mul_nonneg (ν.nonneg g) (sum_nonneg fun _ _ => abs_nonneg _)

omit [Fintype J] in
theorem testError_sum (ν : Prob V) (f : J → V → ℕ) (a : J → Equiv.Perm V → V → ℕ)
    (q : Fin s → J) :
    (ν.E fun g => ∑ x, ∑ i, |(f (q i) x:ℝ) - a (q i) g (g x)|) =
    ∑ i, testError ν (f (q i)) (a (q i)) := by
  unfold testError Prob.E
  rw [sum_comm (f := fun i g => ν.w g * ∑ x, |(f (q i) x:ℝ) - a (q i) g (g x)|)]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum,sum_comm]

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

omit [Fintype J] [Fintype V] [DecidableEq V] in
lemma predict_image (A : (I → V) → (Fin 5 → V) → V → ℕ)
    (P : I → V) (Z : J → Fin 5 → V) (q : Fin s → J)
    (g : Equiv.Perm V) (x : V) (i : Fin s) :
    predict A (g ∘ labels P Z q) x i = A (g ∘ P) (g ∘ Z (q i)) x := by
  simp [predict,labels,Function.comp_def]

omit [Fintype J] in
lemma joint_cost (ν : Prob V) (A : (I → V) → (Fin 5 → V) → V → ℕ)
    (P : I → V) (Z : J → Fin 5 → V) (f : J → V → ℕ) (q : Fin s → J) :
    countError ν (labels P Z q) (fun x i => f (q i) x) (predict A) =
      ∑ i, testError ν (f (q i)) (fun g => A (g ∘ P) (g ∘ Z (q i))) := by
  unfold countError
  simp_rw [predict_image]
  exact testError_sum ν f (fun j g => A (g ∘ P) (g ∘ Z j)) q

theorem single_test (ν : Prob V) (U : Finset V) (P : I → V)
    (w : J → ℝ) (Z : J → Fin 5 → V) (f : J → V → ℕ)
    (A : (I → V) → (Fin 5 → V) → V → ℕ) (κ : ℝ)
    (hu : 20*U.card ≤ Fintype.card V)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hm : (Fintype.card I:ℝ)+s*5+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hk : κ ≤ 1) (hs : 4*Real.log (Fintype.card V) ≤ κ*(s:ℝ))
    (hpair : ∀ x ∉ U, ∀ y ∉ U, x ≠ y → (∑ j, if f j x = f j y then w j else 0) ≤ 1-κ)
    (he : (s:ℝ) * ∑ j, w j * testError ν (f j) (fun g => A (g ∘ P) (g ∘ Z j)) ≤
      (Fintype.card V:ℝ)/50) : HasTests ν C := by
  let e := (Fintype.equivFin J).symm
  let w' := w ∘ e
  have ht' : ∑ j, w' j = 1 := (Equiv.sum_comp e w).trans ht
  refine ⟨Fintype.card J,s,Fintype.card (LabelSet I s),U,w',f ∘ e,labels P (Z ∘ e),
    fun _ => predict A,κ,hu,fun j => hw _,ht',?_,hk,hs,?_,?_⟩
  · simpa [LabelSet,Fintype.card_sum,Fintype.card_prod] using hm
  · intro x hx y hy hxy
    exact le_trans (Equiv.sum_comp e (fun j => if f j x = f j y then w j else 0)).le
      (hpair x hx y hy hxy)
  · let H := fun j => testError ν (f j) (fun g => A (g ∘ P) (g ∘ Z j))
    have hq (q : Fin s → Fin (Fintype.card J)) :
        countError ν (labels P (Z ∘ e) q) (fun x i => (f ∘ e) (q i) x) (predict A) =
          ∑ i, (H ∘ e) (q i) := joint_cost ν A P (Z ∘ e) (f ∘ e) q
    simp_rw [hq]
    rw [trials_cost w' (H ∘ e) ht']
    exact le_trans (mul_le_mul_of_nonneg_left
      (Equiv.sum_comp e (fun j => w j * H j)).le (Nat.cast_nonneg _)) he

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

lemma graphWeight_nonneg (p : Prob V) (a : Draw V) : 0 ≤ graphWeight p a :=
  mul_nonneg (by positivity) (p.nonneg _)

theorem graph_sum (p : Prob V) (f : Draw V → ℝ) :
    (∑ a, graphWeight p a * f a) =
      (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, p.E (fun h => f (Z,h)) := by
  rw [Fintype.sum_prod_type]
  simp only [graphWeight,Prob.E,mul_assoc,← mul_sum]

theorem graph_total (p : Prob V) (hn : 0 < Fintype.card (Tuple V 5)) :
    ∑ a, graphWeight p a = 1 := by
  have h := graph_sum p (fun _ => 1)
  have hn' : (Fintype.card (Tuple V 5):ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simpa only [mul_one,Prob.E_const,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ hn'] using h

theorem graph_swap (σ ν : Prob V) (f : Draw V → ℝ) :
    (∑ a, graphWeight σ a * ν.E (fun g => f (a.1,g))) =
      ∑ a, graphWeight ν a * f a := by
  rw [graph_sum,graph_sum]
  simp only [Prob.E_const]

theorem graph_reindex (p : Prob V) (f : Draw V → ℝ) :
    (∑ a, graphWeight p a * f (onTuple 5 a.2 a.1,a.2)) =
      (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, p.E (fun h => f (Z,h)) := by
  rw [graph_sum]
  congr 1
  unfold Prob.E
  rw [sum_comm,sum_comm (f := fun Z h => p.w h * f (Z,h))]
  exact sum_congr rfl fun h _ =>
    Equiv.sum_comp (onTuple 5 h) (fun Z => p.w h * f (Z,h))

def edgeCost (A : Family V) (a : Draw V) (z : V) : ℝ :=
  rowChange (A a.1) (A (onTuple 5 a.2 a.1)) a.2 z

def rowMean (A : Family V) (p : Prob V) (z : V) : ℝ :=
  ∑ a, graphWeight p a * edgeCost A a z

lemma rowMean_nonneg (A : Family V) (p : Prob V) (z : V) : 0 ≤ rowMean A p z :=
  sum_nonneg fun a _ => mul_nonneg (graphWeight_nonneg p a) (sum_nonneg fun _ _ => abs_nonneg _)

lemma rowMean_sum (A : Family V) (p : Prob V) (U : Finset V) :
    (∑ z ∈ U, rowMean A p z) = ∑ a, graphWeight p a * ∑ z ∈ U, edgeCost A a z := by
  unfold rowMean
  rw [sum_comm]
  exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm

lemma rowMean_total (A : Family V) (p : Prob V) :
    (∑ z, rowMean A p z) =
      (Fintype.card (Tuple V 5):ℝ)⁻¹ *
        ∑ Z, p.E (fun g => ∑ z, rowChange (A Z) (A (onTuple 5 g Z)) g z) := by
  rw [rowMean_sum,graph_sum]
  rfl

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

lemma cost_nonneg (A : Family V) (σ ν : Prob V) (U : Finset V) (W : Perm V → Finset V) :
    0 ≤ predictionCost A σ ν U W :=
  sum_nonneg fun a _ => mul_nonneg (graphWeight_nonneg σ a) (testError_nonneg _ _ _)

private lemma joint_mean (σ ν : Prob V) (hn : 0 < Fintype.card (Tuple V 5))
    (f : Draw V → ℝ) (r : Perm V → ℝ) (D : ℝ) :
    (∑ a, graphWeight σ a * ν.E (fun g => f a + f (a.1,g) + D * r g)) =
      (∑ a, graphWeight σ a * f a) + (∑ a, graphWeight ν a * f a) + D * ν.E r := by
  have hadd (f₁ f₂ : Perm V → ℝ) :
      ν.E (fun g => f₁ g + f₂ g) = ν.E f₁ + ν.E f₂ := by
    simp only [Prob.E,mul_add,sum_add_distrib]
  have h (a : Draw V) :
      ν.E (fun g => f a + f (a.1,g) + D * r g) =
      f a + ν.E (fun g => f (a.1,g)) + D * ν.E r := by
    rw [hadd,hadd,Prob.E_const,Prob.E_mul]
  simp_rw [h]
  simp only [mul_add,sum_add_distrib]
  rw [graph_swap,← sum_mul,graph_total σ hn,one_mul]

theorem prediction_bound (A : Family V) (σ ν : Prob V)
    (U : Finset V) (W : Perm V → Finset V) {D : ℝ}
    (hn : 0 < Fintype.card (Tuple V 5)) (hd : ∀ Z, rowBound (A Z) D) :
    predictionCost A σ ν U W ≤
      (∑ z ∈ U, rowMean A σ z) + (∑ z ∈ U, rowMean A ν z) +
        D * ν.E (fun g => setChange U (W g) g) := by
  rw [rowMean_sum,rowMean_sum,← joint_mean σ ν hn]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (graphWeight_nonneg _ _)
  unfold testError Prob.E
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg g)
  exact change_counts (A a.1) (A (onTuple 5 a.2 a.1)) (A (onTuple 5 g a.1))
    U (W g) a.2 g (hd _)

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

omit [Fintype I] in
theorem decoder_cost (A : Family V) (σ ν : Prob V) (P : I → V)
    (U : Finset V) (R : (I → V) → Finset V) :
    (∑ a, graphWeight σ a * testError ν (graphTest A U a)
      (fun g => graphDecoder A R (g ∘ P) (g ∘ testLabels a))) =
      predictionCost A σ ν U (fun g => R (g ∘ P)) := by
  unfold predictionCost testLabels graphDecoder prediction
  simp_rw [lookup_image]

def pairFailure (A : Family V) (σ : Prob V) (U : Finset V) (x y : V) : ℝ :=
  (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, σ.E (fun h =>
    if incoming (A Z) U h x = incoming (A Z) U h y then (1:ℝ) else 0)

theorem pair_reindex (A : Family V) (σ : Prob V) (U : Finset V) (x y : V) :
    (∑ a, if graphTest A U a x = graphTest A U a y then graphWeight σ a else 0) =
      pairFailure A σ U x y := by
  let f (a : Draw V) : ℝ :=
    if incoming (A a.1) U a.2 x = incoming (A a.1) U a.2 y then 1 else 0
  exact (show _ = (∑ a, graphWeight σ a * f (onTuple 5 a.2 a.1,a.2)) from by
    simp only [graphTest,f,mul_ite,mul_one,mul_zero]
    rfl).trans (graph_reindex σ f)

theorem tests_from_graph (A : Family V) (σ ν : Prob V)
    (U : Finset V) (P : I → V) (R : (I → V) → Finset V) (κ : ℝ)
    (hn : 0 < Fintype.card (Tuple V 5))
    (hu : 20*U.card ≤ Fintype.card V)
    (hm : (Fintype.card I:ℝ)+s*5+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hk : κ ≤ 1) (hs : 4*Real.log (Fintype.card V) ≤ κ*(s:ℝ))
    (hpair : ∀ x ∉ U, ∀ y ∉ U, x ≠ y → pairFailure A σ U x y ≤ 1-κ)
    (he : (s:ℝ)*predictionCost A σ ν U (fun g => R (g ∘ P)) ≤
      (Fintype.card V:ℝ)/50) : HasTests ν C := by
  refine single_test ν U P (graphWeight σ) testLabels (graphTest A U)
    (graphDecoder A R) κ hu (graphWeight_nonneg σ) (graph_total σ hn) hm hk hs ?_ ?_
  · intro x hx y hy hxy
    rw [pair_reindex]
    exact hpair x hx y hy hxy
  · rwa [decoder_cost]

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

theorem weighted_rows (w : I → ℝ) (U : I → Finset V)
    {r : ℝ} (hu : ∀ z, (∑ i, w i * bit (U i) z) ≤ r)
    (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ i, w i * ∑ z ∈ U i, f z ≤ r * ∑ z, f z := by
  have h (i : I) : w i * (∑ z ∈ U i, f z) = ∑ z, w i * bit (U i) z * f z := by
    simp only [bit,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter,mul_sum]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hu z) (hf z)

theorem average_cost (A : Family V) (σ ν : Prob V) (w : I → ℝ) (U : I → Finset V)
    (W : I → Perm V → Finset V) {r D : ℝ}
    (hn : 0 < Fintype.card (Tuple V 5))
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ z, (∑ i, w i * bit (U i) z) ≤ r)
    (hd : ∀ Z, rowBound (A Z) D) :
    (∑ i, w i * predictionCost A σ ν (U i) (W i)) ≤
      r * (∑ z, rowMean A σ z) + r * (∑ z, rowMean A ν z) +
      D * ∑ i, w i * ν.E (fun g => setChange (U i) (W i g) g) := by
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (prediction_bound A σ ν (U i) (W i) hn hd) (hw i)).trans ?_
  simp only [mul_add,sum_add_distrib]
  refine add_le_add (add_le_add (weighted_rows w U hu _ (rowMean_nonneg A σ))
    (weighted_rows w U hu _ (rowMean_nonneg A ν))) ?_
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)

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
