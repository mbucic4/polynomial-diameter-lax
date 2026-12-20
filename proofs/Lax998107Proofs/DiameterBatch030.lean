import Lax998107Proofs.DiameterBatch029
import Mathlib.Tactic.Choose
import Lax998107Proofs.DiameterBatch022
import Lax998107Proofs.DiameterBatch021
import Lax998107Proofs.DiameterBatch020
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Lax998107Proofs

-- HexOrderSieveSplit.lean
section

/-! # Transferring a harmonic estimate by splitting off forbidden primes

Writing m = uv with u free of the forbidden primes and v supported on them,
the map (a,m) ↦ (av,u) is injective for every permitted a. -/
namespace HexOrder.Sieve
open Finset Real
noncomputable section
open scoped Classical

def Good (z y m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → z ≤ p → p ≤ y → ¬p ∣ m

def A (X z y : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (Good z y)

variable {X z y m : ℕ}

theorem subset : A X z y ⊆ Icc 1 X := filter_subset _ _

theorem down : Down (A X z y) := by
  intro a ha d hd
  obtain ⟨ha,hg⟩ := mem_filter.mp ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hl,
    (Nat.le_of_dvd hl hd).trans hu⟩,fun p hp hz hy h => hg p hp hz hy (h.trans hd)⟩

theorem split_good (z : ℕ) (hm : m ∈ Icc 1 y) :
    ∃ u v : ℕ, u ∈ A y z y ∧ u*v = m ∧ ∀ a, Good z y a → Nat.Coprime a v := by
  obtain ⟨hm,hmy⟩ := mem_Icc.mp hm
  let S := m.divisors.filter (Good z y)
  have hs : 1 ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
    fun _ hp _ _ => hp.not_dvd_one⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image S id ⟨1,hs⟩
  obtain ⟨hd,hg⟩ := mem_filter.mp hu
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hup : 0 < u := Nat.pos_of_dvd_of_pos hdiv hm
  refine ⟨u,m/u,mem_filter.mpr ⟨mem_Icc.mpr ⟨hup,(Nat.le_of_dvd hm hdiv).trans hmy⟩,hg⟩,
    Nat.mul_div_cancel' hdiv,fun a ha => Nat.coprime_of_dvd ?_⟩
  intro p hp hpa hpv
  have h₁ : u*p ∣ m := (Nat.mul_dvd_mul_left u hpv).trans
    (Nat.mul_div_cancel' hdiv).dvd
  have h₂ : Good z y (u*p) := by
    intro q hq hqz hqy hqu
    rcases hq.dvd_mul.mp hqu with h|h
    · exact hg q hq hqz hqy h
    · exact ha q hq hqz hqy (h.trans hpa)
  have h₃ : u*p ≤ u := hmax (u*p)
    (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₁,by omega⟩,h₂⟩)
  exact (lt_mul_of_one_lt_right hup hp.one_lt).not_ge h₃

lemma H_mul (U V : Finset ℕ) :
    H U*H V = ∑ i ∈ U ×ˢ V, ((i.1:ℝ)*(i.2:ℝ))⁻¹ := by
  rw [sum_product]
  simp only [H, Finset.sum_mul, Finset.mul_sum, mul_inv]
  rw [sum_comm]

theorem transfer (X z y : ℕ) :
    H (A X z y)*H (Icc 1 y) ≤ H (Icc 1 (X*y))*H (A y z y) := by
  choose! u v hu hv hc using (fun m (hm : m ∈ Icc 1 y) => split_good z hm)
  let f : ℕ × ℕ → ℕ × ℕ := fun r => (r.1 * v r.2, u r.2)
  have hi : Set.InjOn f ↑(A X z y ×ˢ Icc 1 y) := by
    rintro ⟨a,m⟩ ha ⟨b,n⟩ hb he
    obtain ⟨ha,hm⟩ := mem_product.mp ha
    obtain ⟨hb,hn⟩ := mem_product.mp hb
    change (a*v m,u m) = (b*v n,u n) at he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have hab : a ∣ b := (hc _ hn a (mem_filter.mp ha).2).dvd_of_dvd_mul_right
      ((dvd_mul_right a (v m)).trans he₁.dvd)
    have hba : b ∣ a := (hc _ hm b (mem_filter.mp hb).2).dvd_of_dvd_mul_right
      ((dvd_mul_right b (v n)).trans he₁.symm.dvd)
    obtain rfl := Nat.dvd_antisymm hab hba
    have he' := Nat.eq_of_mul_eq_mul_left (mem_Icc.mp (subset ha)).1 he₁
    have he : m = n := by rw [← hv m hm,← hv n hn,he₂,he']
    rw [he]
  rw [H_mul,H_mul]
  refine sum_le_sum_of_injOn f hi ?_ ?_ (fun _ _ _ => by positivity)
  · intro r hr
    obtain ⟨⟨a,m⟩,h,rfl⟩ := mem_image.mp hr
    obtain ⟨ha,hm⟩ := mem_product.mp h
    obtain ⟨hap,hax⟩ := mem_Icc.mp (subset ha)
    have hvm : v m ∣ m := (dvd_mul_left _ _).trans (hv _ hm).dvd
    have hmp := (mem_Icc.mp hm).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hap (Nat.pos_of_dvd_of_pos hvm hmp),
      Nat.mul_le_mul hax ((Nat.le_of_dvd hmp hvm).trans (mem_Icc.mp hm).2)⟩,hu _ hm⟩
  · rintro ⟨a,m⟩ h
    have hm : m ∈ Icc 1 y := (mem_product.mp h).2
    have he : a*m = a*v m*u m := by
      calc
        _ = a*(u m*v m) := congrArg (a*·) (hv _ hm).symm
        _ = _ := by ring
    simp only [f,← Nat.cast_mul,he,le_refl]

end
end HexOrder.Sieve

end

-- HexOrderTests.lean
section

/-! # Testing the short family on two coordinates -/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

def avg (w : Perm X → ℝ) (f : Perm X → ℝ) := ∑ g, w g * f g

theorem avg_sum {I : Type*} (w : Perm X → ℝ) (s : Finset I) (f : I → Perm X → ℝ) :
    avg w (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, avg w (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_mul (w : Perm X → ℝ) (c : ℝ) (f : Perm X → ℝ) :
    avg w (fun g => c*f g) = c*avg w f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_add (w : Perm X → ℝ) (f h : Perm X → ℝ) :
    avg w (fun g => f g + h g) = avg w f + avg w h := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (w : Perm X → ℝ) (f h : Perm X → ℝ) :
    avg w (fun g => f g - h g) = avg w f - avg w h := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_const (w : Perm X → ℝ) (c : ℝ) :
    avg w (fun _ => c) = (∑ g, w g)*c := by rw [avg,sum_mul]

variable {U Y : Finset X} {ε : ℝ} {w : Perm X → ℝ} {i j : X}

namespace Sample
variable (s : Sample U Y ε w)
include s

theorem single (hi : i ∈ U) (f : X → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (1-ε)*(∑ z ∈ Y, f z) ≤ (Y.card:ℝ)*avg w (fun g => f (g i)) ∧
    (Y.card:ℝ)*avg w (fun g => f (g i)) ≤ (1+ε)*(∑ z ∈ Y, f z) := by
  have he : avg w (fun g => f (g i)) =
      ∑ z ∈ Y, (∑ g : Perm X, if g i = z then w g else 0)*f z := by
    simp only [avg,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := Y)]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : w g = 0
    · simp [h]
    · simp [sum_ite_eq,s.maps g h _ hi]
  rw [he,mul_sum,mul_sum,mul_sum]
  simp only [← mul_assoc]
  constructor
  · exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (s.one i hi z hz)).1]) (hf z)
  · exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (s.one i hi z hz)).2]) (hf z)

theorem pair (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j)
    (f : X → X → ℝ) (hf : ∀ z t, 0 ≤ f z t) (hd : ∀ z, f z z = 0) :
    (1-ε)*(∑ z ∈ Y, ∑ t ∈ Y, f z t) ≤
      (Y.card:ℝ)*((Y.card:ℝ)-1)*avg w (fun g => f (g i) (g j)) ∧
    (Y.card:ℝ)*((Y.card:ℝ)-1)*avg w (fun g => f (g i) (g j)) ≤
      (1+ε)*(∑ z ∈ Y, ∑ t ∈ Y, f z t) := by
  have he : avg w (fun g => f (g i) (g j)) =
      ∑ z ∈ Y, ∑ t ∈ Y, (∑ g : Perm X, if g i = z ∧ g j = t then w g else 0)*f z t := by
    simp only [avg,sum_mul,ite_mul,zero_mul,ite_and]
    have sw (F : X → X → Perm X → ℝ) :
        (∑ z ∈ Y, ∑ t ∈ Y, ∑ g, F z t g) = ∑ g, ∑ z ∈ Y, ∑ t ∈ Y, F z t g := by
      exact (sum_congr rfl fun z _ => sum_comm (f := F z)).trans sum_comm
    rw [sw]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : w g = 0
    · simp [h]
    rw [sum_eq_single_of_mem (g i) (s.maps g h _ hi)]
    · simp [sum_ite_eq,s.maps g h _ hj]
    · intro z _ hne
      simp [Ne.symm hne]
  rw [he]
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun z hz => sum_le_sum fun t ht => ?_
    by_cases h : z = t
    · subst t; simp [hd]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (s.two i hi j hj hij z hz t ht h)).1]) (hf _ _)
  · refine sum_le_sum fun z hz => sum_le_sum fun t ht => ?_
    by_cases h : z = t
    · subst t; simp [hd]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (s.two i hi j hj hij z hz t ht h)).2]) (hf _ _)

end Sample
end
end HexOrder

end

-- HexPolar.lean
section

/-! # An inverse-compatible choice of polar factors

Suppose two maps are transposes of each other. For any two singular
vectors, compare the corresponding two matrix coefficients and add.
The factor to be cancelled is the sum of the singular values, so
neither simplicity of the spectrum nor a choice of ordering is needed.
-/
namespace Hexagon.Polar
open RotationWord Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

def Aligned (T : E →ₗ[ℝ] E) (R : Rot E) : Prop :=
  ∃ (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (s : Fin (finrank ℝ E) → ℝ), ∀ i, 0 < s i ∧
      T (e i) = s i • R (e i) ∧ ∀ y, ⟪R (e i),T y⟫ = s i * ⟪e i,y⟫

omit [FiniteDimensional ℝ E] in
lemma coordinates {I : Type*} [Fintype I] (f : OrthonormalBasis I ℝ E)
    {x y : E} (h : ∀ i, ⟪f i,x⟫ = ⟪f i,y⟫) : x = y :=
  calc
    _ = ∑ i, ⟪f i,x⟫ • f i := (f.sum_repr' x).symm
    _ = ∑ i, ⟪f i,y⟫ • f i := by simp only [h]
    _ = _ := f.sum_repr' y

theorem exists_factor (T : E →ₗ[ℝ] E) (he : 0 ≤ ε) (he' : ε < 1)
    (hl : ∀ x, (1-ε)*‖x‖ ≤ ‖T x‖) (hu : ∀ x, ‖T x‖ ≤ ‖x‖) :
    ∃ R : Rot E, Aligned T R ∧ ∀ x, ‖R x - T x‖ ≤ ε * ‖x‖ := by
  obtain ⟨e,f,s,hs,h⟩ := _root_.Lax998107Proofs.Polar.singular T he' hl hu
  let R := e.equiv f (Equiv.refl _)
  have hv (j) : R (e j) = f j := e.equiv_apply_basis f (Equiv.refl _) j
  refine ⟨R,⟨e,s,fun i => ⟨lt_of_lt_of_le (sub_pos.mpr he') (hs i).1,?_,?_⟩⟩,?_⟩
  · refine coordinates f fun j => ?_
    rw [h,real_inner_smul_right,hv]
    by_cases hij : j = i
    · subst j
      simp only [real_inner_self_eq_norm_sq,e.norm_eq_one,f.norm_eq_one]
    · rw [e.inner_eq_zero hij,f.inner_eq_zero hij,mul_zero,mul_zero]
  · intro y
    rw [hv,h]
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
    rw [← f.sum_sq_inner_right,mul_pow,← e.sum_sq_inner_right,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hc : 1-s j ≤ ε := by linarith only [(hs j).1]
    rw [inner_sub_right,h,← hv,R.inner_map_map,
      show ⟪e j,x⟫ - s j * ⟪e j,x⟫ = (1-s j) * ⟪e j,x⟫ by ring,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hs j).2) hc _) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem transpose {T U : E →ₗ[ℝ] E} {R S : Rot E}
    (h : ∀ x y, ⟪T x,y⟫ = ⟪x,U y⟫) (hR : Aligned T R) (hS : Aligned U S) :
    S = R⁻¹ := by
  obtain ⟨e,s,he⟩ := hR
  obtain ⟨f,t,hf⟩ := hS
  have ht (i j) : ⟪e i,S (f j)⟫ = ⟪R (e i),f j⟫ := by
    have ha := h (e i) (f j)
    rw [(he i).2.1,(hf j).2.1,real_inner_smul_left,real_inner_smul_right] at ha
    have hb := h (S (f j)) (R (e i))
    rw [real_inner_comm,(he i).2.2,(hf j).2.2,
      show ⟪f j,R (e i)⟫ = ⟪R (e i),f j⟫ from real_inner_comm _ _] at hb
    apply mul_left_cancel₀ (add_pos (he i).1 (hf j).1).ne'
    linarith only [ha,hb]
  have hj (j) : S (f j) = R⁻¹ (f j) := by
    refine coordinates e fun i => ?_
    rw [ht,← R.inner_map_map (e i) (R⁻¹ (f j)),← rot_mul,mul_inv_cancel,rot_one]
  ext x
  conv_lhs => rw [← f.sum_repr' x]
  conv_rhs => rw [← f.sum_repr' x]
  simp only [map_sum,map_smul,hj]

end
end Hexagon.Polar


end

-- HexRotationProjection.lean
section

/-! # Rounding a contraction to a projection in Lemma 16

A single bound on A* A − A suffices. Diagonalize A* A and retain
the right singular vectors with singular value at least 1/2. This
works for products as well as individual averages of rotations. -/
namespace HexRotation
open Finset Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ}

theorem round_projection (A : E →ₗ[ℝ] E) (he : 0 ≤ ε)
    (hc : ∀ x, ‖A x‖ ≤ ‖x‖)
    (ha : ∀ x, ‖A.adjoint (A x) - A x‖ ≤ ε * ‖x‖) :
    ∃ P : Submodule ℝ E, ∀ x, ‖A x - P.starProjection x‖ ≤ 5*ε*‖x‖ := by
  let H := A.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖A (e j)‖
  have eig (j) : A.adjoint (A (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪e j,A.adjoint (A x)⟫ = θ j * ⟪e j,x⟫ := by
    rw [A.adjoint_inner_right,← A.adjoint_inner_left,eig,real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have h := gram j (e j)
    rw [A.adjoint_inner_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      e.norm_eq_one,one_pow,mul_one] at h
    exact h.symm
  have hs (j) : 0 ≤ s j ∧ s j ≤ 1 ∧ s j - s j^2 ≤ ε := by
    refine ⟨norm_nonneg _,(hc _).trans_eq (e.norm_eq_one j),?_⟩
    have hh := ha (e j)
    rw [norm_sub_rev] at hh
    have h := (norm_sub_norm_le _ _).trans hh
    rw [eig,sqval,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      e.norm_eq_one,mul_one,mul_one] at h
    exact h
  let S := univ.filter fun j => 1/2 ≤ s j
  let P := Gap.slice e S
  have hbound (x : E) : ‖A.adjoint (A x) - P.starProjection x‖ ≤ 4*ε*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← e.sum_sq_inner_right,mul_pow,← e.sum_sq_inner_right,mul_sum]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨h₀,h₁,h₂⟩ := hs j
    rw [inner_sub_right,gram,sqval,← Submodule.inner_starProjection_left_eq_right]
    by_cases h : 1/2 ≤ s j
    · have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
      have hx : 1 - s j^2 ≤ 4*ε := by
        linarith only [h₂,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁),
          sq_nonneg (1-s j)]
      have ht : 0 ≤ 1 - s j^2 := sub_nonneg.mpr (by
        simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2)
      rw [show P.starProjection (e j) = e j from Gap.slice_fixed e S hj,
        show s j ^ 2 * ⟪e j,x⟫ - ⟪e j,x⟫ = -((1-s j^2)*⟪e j,x⟫) by ring,
        neg_sq,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hx _) (sq_nonneg _)
    · have hj : j ∉ S := fun hj => h (mem_filter.mp hj).2
      have hx : s j^2 ≤ 4*ε := by
        linarith only [h₂,mul_le_mul_of_nonneg_right (not_le.mp h).le h₀,he]
      rw [show P.starProjection (e j) = 0 from Gap.slice_zero e S hj,inner_zero_left,
        sub_zero,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hx _) (sq_nonneg _)
  refine ⟨P,fun x => ?_⟩
  have ha' := ha x
  rw [norm_sub_rev] at ha'
  exact (norm_sub_le_norm_sub_add_norm_sub (A x) (A.adjoint (A x)) (P.starProjection x)).trans
    (by linarith only [ha',hbound x])

end HexRotation

end

-- HexRotationSpan.lean
section

/-! # A subspace of operators containing all powers of one rotation

Cayley–Hamilton lets us replace every power by a polynomial of degree
strictly less than the dimension. We keep the ambient operator norm by
taking the range of the evaluation map in continuous endomorphisms. -/
namespace HexRotation
open Polynomial Module RotationWord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- This dimension bound works for every linear endomorphism. -/
theorem powers_subspace (A : E →ₗ[ℝ] E) :
    ∃ L : Submodule ℝ (E →L[ℝ] E), finrank ℝ L ≤ finrank ℝ E ∧
      ∀ k : ℕ, LinearMap.toContinuousLinearMap (A^k) ∈ L := by
  let d := finrank ℝ E
  let pol := degreeLTEquiv ℝ d
  let ev : (Fin d → ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((aeval A).toLinearMap.comp ((degreeLT ℝ d).subtype.comp pol.symm.toLinearMap))
  refine ⟨LinearMap.range ev,ev.finrank_range_le.trans_eq ?_,?_⟩
  · rw [Module.finrank_pi, Fintype.card_fin]
  · intro k
    have hm : (X^k %ₘ A.charpoly) ∈ degreeLT ℝ d := by
      rw [mem_degreeLT]
      have h := degree_modByMonic_lt (X^k) A.charpoly_monic
      rwa [degree_eq_natDegree A.charpoly_monic.ne_zero,A.charpoly_natDegree] at h
    let p : degreeLT ℝ d := ⟨X^k %ₘ A.charpoly,hm⟩
    refine ⟨pol p,?_⟩
    change LinearMap.toContinuousLinearMap (aeval A (pol.symm (pol p)).val) =
      LinearMap.toContinuousLinearMap (A^k)
    rw [pol.symm_apply_apply,A.pow_eq_aeval_mod_charpoly]

omit [FiniteDimensional ℝ E] in
private lemma apply_power (U : Rot E) (k : ℕ) (x : E) :
    (U.toLinearEquiv.toLinearMap ^ k) x = (U^k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,pow_succ,Module.End.mul_apply,rot_mul,ih]
    rfl

theorem rotation_subspace (U : Rot E) :
    ∃ L : Submodule ℝ (E →L[ℝ] E), finrank ℝ L ≤ finrank ℝ E ∧
      ∀ k : ℕ, op (U^k) ∈ L := by
  obtain ⟨L,hd,h⟩ := powers_subspace U.toLinearEquiv.toLinearMap
  refine ⟨L,hd,?_⟩
  intro k
  have he : LinearMap.toContinuousLinearMap (U.toLinearEquiv.toLinearMap ^ k) = op (U^k) :=
    ContinuousLinearMap.ext (apply_power U k)
  rw [← he]
  exact h k

end HexRotation

end
