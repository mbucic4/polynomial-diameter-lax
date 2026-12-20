import Lax998107Proofs.DiameterBatch046
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch042
import Lax998107Proofs.DiameterBatch032
import Lax998107Proofs.DiameterBatch047
import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch036

namespace Lax998107Proofs

-- HexRotationCenter.lean
section

/-! # Affine center for the selected conjugates

Set c equal to the image of zero under the selected product.
Each selected average nearly fixes F_a(c). The whole product
therefore moves F_a(c) by little. Replacing its linear part by
the rounded projection shows F_a(c)-c is close to the subspace.
-/
namespace HexRotation.Source
open RotationWord Module Scale
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : List J} {n P m : ℕ}
    {L : List (Index J P)} {Q : Submodule ℝ E}
    (s : Source A w n P m) (q : Selected A w m L Q)
include q

private lemma length_bound : (L.length:ℝ)*(P:ℝ)^5 ≤ (P:ℝ)^6 := by
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.size)
    (by positivity : 0 ≤ (P:ℝ)^5)).trans_eq (pow_succ' (P:ℝ) 5).symm

include s

theorem origin_bound :
    ‖origin (average A w m) (translate A w m) L‖ ≤ (P:ℝ)^6 :=
  (origin_norm s.contracts s.centers L).trans (length_bound q)

theorem fixes_center (i : Index J P) (hi : i.val.length ≤ L.length) :
    let c := origin (average A w m) (translate A w m) L
    ‖translate A w m i + average A w m i c - c‖ ≤ cost P := by
  exact (fixes_origin s.contracts s.centers (by positivity) (Scale.positive s.large 1600).le
    i (s.stable i) (s.averaged_translation i) (s.swaps i) (s.centers_swap i)
    L (length_bound q) q.close (q.fixed i hi)).trans (center_cost s.large q.size)

theorem fixes_image (a : J) (i : Index J P) (hi : i ∈ L) :
    let c := origin (average A w m) (translate A w m) L
    let y := A.step a + A.letter a c
    ‖translate A w m i + average A w m i y - y‖ ≤ tau P 700 + cost P := by
  let c := origin (average A w m) (translate A w m) L
  have hd : (A.rev a :: i.val).length ≤ L.length := q.shallow i hi
  let j : Index J P := ⟨A.rev a :: i.val,hd.trans q.size⟩
  have hn : 0 < n := (by decide : 0 < 2).trans_le s.degree
  have h := affine_transport A hn s.powers (spun A w i) (spun A w j) a
    (conjugated_swap A w i.val a) s.pos (s.valid i).1 (s.valid j).1 c
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (A.step a + A.letter a (translate A w m j + average A w m j c)) _).trans
    (add_le_add (h.trans (drift s.large)) ?_)
  rw [add_sub_add_left_eq_sub,norm_difference]
  exact s.fixes_center q j hd

theorem residual (a : J) :
    let c := origin (average A w m) (translate A w m) L
    ‖(A.step a + A.letter a c - c) - Q.starProjection (A.step a + A.letter a c - c)‖ ≤
      tau P 16 := by
  let c := origin (average A w m) (translate A w m) L
  let y := A.step a + A.letter a c
  have hb : ‖y‖ ≤ (P:ℝ)^7 := by
    refine (norm_add_le _ _).trans (le_trans ?_ (image_bound s.large))
    rw [LinearIsometryEquiv.norm_map]
    exact add_le_add (s.jump a) (s.origin_bound q)
  have hx := affine_fixes s.contracts L y (fun i hi => s.fixes_image q a i hi)
  have hc := (q.close y).trans (mul_le_mul_of_nonneg_left hb (Scale.positive s.large _).le)
  exact (from_fixed_point _ y c hx hc).trans (final_center s.large q.size)

end
end HexRotation.Source

end

-- HexRotationGeometry.lean
section

/-! # The rank reduction in Lemma 16

Average the powers of the conjugates themselves. Rounding the product
of these averages once gives both a proper subspace and an affine
center. The original shifts may fail to satisfy the inverse rule.
-/
namespace HexRotation
open RotationWord Module

theorem geometry {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P : ℕ}
    (A : Action J E) (hp : 100 ≤ P) (hn : 2 ≤ n) (hnp : n ≤ P)
    (hr : finrank ℝ E ≤ P) (hj : ∀ a, ‖A.step a‖ ≤ (P:ℝ))
    (hP : A.PowerBound ((P^4)^10) n (error (P^4)))
    (hR : ∀ u v : List J, u.length ≤ 4*P → v.length ≤ 4*P →
      gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
      gap (A.rot u*A.rot v) (A.rot v*A.rot u) ≤ 1/(P:ℝ)^1700)
    (w : List J) (hw : w.length ≤ 2*P) (hlo : cutoff n ≤ gap (A.rot w) 1)
    (hhi : gap (A.rot w) 1 ≤ 1/10) {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ n^2)
    (hpw : gap (A.rot w ^ m) 1 ≤ 1/(P:ℝ)^1700) :
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
          1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16 := by
  have s : Source A w n P m := ⟨hp,hn,hnp,hj,hP,hR,hw,hlo,hhi,hm,hm',hpw⟩
  obtain ⟨L,Q,q⟩ := s.select hr
  exact ⟨Q,origin (average A w m) (translate A w m) L,q.rank,
    (s.origin_bound q).trans (pow_le_pow_right₀ (Scale.one hp) (by decide)),
    s.almost_commutes q,s.residual q⟩

theorem verified_geometry : Hexagon.Geometry := @geometry

end HexRotation

end

-- HexVarianceAbsorb.lean
section

/-! # A bound for each prefix separately -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Kernel V} {H : PairOp V} {f : Tuple V r → PairOp V} {a b : ℝ}

theorem per_prefix (hi : invariant f)
    (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r)
    (hn : 100 ≤ Fintype.card V) (hu : (r:ℝ)+3 ≤ Fintype.card V/10^60)
    (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    defect H a b ≤ 200*dist H (f X) + 100/(Fintype.card V:ℝ)*lines G +
       kernelMass G/10^55 + 4*bad X G := by
  have hn' : (100:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hru : 2*(r+3) ≤ Fintype.card V := by
    exact_mod_cast (show 2*((r:ℝ)+3) ≤ Fintype.card V by linarith only [hu,hn'])
  have hx := defect_aux hi hd X hru h hz
  have hy := Sparse.bad_model X a b
  have hm := (mass_compare G H a b h).2
  rw [model_mass] at hm
  refine Sparse.absorb hn' (Nat.cast_nonneg _) hu ?_ ?_ ?_ ?_ hm ?_
  · unfold kernelMass
    positivity
  · unfold dist
    positivity
  · unfold bad
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> positivity
  · unfold lines
    positivity
  · rw [← invalid_eq] at hy
    linarith only [hx,hy]

end
end Hexagon.Variance


end

-- HexBlockTrace.lean
section

/-! # Accounting for the entire sequence of blocks

The probability of a wrong label-set image is controlled in expected
symmetric difference. Size loss is measured just by its expectation.
-/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V}

def err (i : ℕ) (a t : ℝ) := 1000*i*a^9*t
def loss (n : ℝ) (i : ℕ) (a t : ℝ) := 20*a*i*t + 22*t^2/n

lemma err_small {m : ℝ} {i : ℕ} (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m)
    (ht : 0 ≤ t) : err i (tolerance m) t ≤ 5*tolerance m*t := by
  let b := tolerance m
  have h : 0 < b := tolerance_pos hm
  have h' : b ≤ 1 := (tiny hm).trans (by norm_num)
  have he : b*m ≤ 1/10^200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4)) h.le
  have h₁ : (i:ℝ)*b ≤ 1/1000 := by
    linarith only [he,mul_le_mul_of_nonneg_right hi h.le]
  unfold err
  apply mul_le_mul_of_nonneg_right _ ht
  have hu : b^8 ≤ b := pow_le_of_le_one h.le h' (by decide)
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) i)
  change 1000*i*b^9 ≤ 5*b
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right (hv.trans h₁) h.le,h]

lemma loss_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 2 ≤ d)
    (hy : t-loss n i a t ≤ y) (he : e ≤ 5*a*t)
    (hz : y*d-bill n d t a ≤ z+2*d*e) :
    t*d-loss n (i+1) a (t*d) ≤ z := by
  have hd₀ : 0 ≤ d := by linarith
  have h₀ : 0 ≤ t^2/n := by positivity
  have hx : 2*d*(t^2/n) ≤ d^2*(t^2/n) := mul_le_mul_of_nonneg_right (by nlinarith) h₀
  unfold loss at hy ⊢
  unfold bill at hz
  simp only [div_eq_mul_inv] at hx hy hz ⊢
  push_cast
  linarith only [hz,mul_le_mul_of_nonneg_right hy hd₀,
    mul_le_mul_of_nonneg_left he hd₀,hx]

lemma err_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hy : y ≤ err i a t) (he : e ≤ 1000*a^9*n*d)
    (hz : z ≤ t/n*e+d*y) : z ≤ err (i+1) a (t*d) := by
  have h₁ := mul_le_mul_of_nonneg_left he (div_nonneg ht hn.le)
  rw [show t/n*(1000*a^9*n*d) = 1000*a^9*t*d by field_simp] at h₁
  unfold err at hy ⊢
  push_cast
  linarith only [hz,h₁,mul_le_mul_of_nonneg_left hy hd]

structure Built (S : Scheme V) (ξ ν : Prob V) (ℓ i : ℕ) (a t : ℝ) : Prop where
  labels : Fintype.card S.K = 1+i*(ℓ*16)
  size : ∀ j, ((S.U j).card:ℝ) ≤ t
  point : ∀ x, S.marginal x ≤ t/(Fintype.card V:ℝ)
  low : S.transport ξ ≤ err i a t
  high : S.transport ν ≤ err i a t
  mean : t-loss (Fintype.card V) i a t ≤ amount S

lemma start (ℓ : ℕ) (hn : 0 < Fintype.card V) : Built (Scheme.first hn) ξ ν ℓ 0 a 1 := by
  have am : amount (Scheme.first hn) = 1 := by
    have h (i : (Scheme.first hn).I) : (((Scheme.first hn).U i).card:ℝ) = 1 := by
      exact (congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) i)).trans Nat.cast_one
    simp only [amount,h,mul_one,Scheme.total]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card Unit = _
    simp
  · intro j
    exact ((congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) j)).trans Nat.cast_one).le
  · intro x
    rw [Scheme.first_marginal,one_div]
  · simp [Scheme.first_transport,err]
  · simp [Scheme.first_transport,err]
  · rw [am]
    simp [loss]
    positivity

end
end Hexagon.Block


end
