import Lax998107Proofs.DiameterBatch035
import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch027
import Lax998107Proofs.DiameterBatch022
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.DiameterBatch023
import Lax998107Proofs.DiameterBatch029
import Lax998107Proofs.DiameterBatch034

namespace Lax998107Proofs

-- HexOrderVariance.lean
section

/-! # A scalar variance criterion for the escape input

Only a single set V matters. A weighted family in the subgroup generated
by short stabilizer words suffices, with no bound on the sampled word lengths.
The criterion uses the value 1/5 as in the manuscript. -/
namespace HexOrder
open Finset Equiv WordBall
noncomputable section

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {A D : Finset (Perm X)} {C Z V : Finset X} {W m b d K : ℕ}
    {a : Perm X} {x : X} {w : I → ℝ} {g : I → Perm X} {p : ℝ}

def load (w : I → ℝ) (g : I → Perm X) (V : Finset X) (z : X) : ℝ :=
  ∑ i, if g i z ∈ V then w i else 0

omit [Fintype X] in
theorem three_avoid (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hz : Z.card ≤ 3) (hl : ∀ z ∈ Z, load w g V z ≤ 1/5) :
    ∃ i, ∀ z ∈ Z, g i z ∉ V := by
  by_contra! h
  have lower (i : I) : w i ≤ ∑ z ∈ Z, if g i z ∈ V then w i else 0 := by
    obtain ⟨z,hz,hg⟩ := h i
    have he := single_le_sum (s := Z) (f := fun y => if g i y ∈ V then w i else (0:ℝ))
      (fun y _ => by split <;> first | exact hw i | exact le_rfl) hz
    simpa [hg] using he
  have hu : (1:ℝ) ≤ Z.card * (1/5:ℝ) := by
    calc
      _ = ∑ i, w i := ht.symm
      _ ≤ ∑ i, ∑ z ∈ Z, if g i z ∈ V then w i else 0 := sum_le_sum fun i _ => lower i
      _ = ∑ z ∈ Z, load w g V z := sum_comm
      _ ≤ ∑ _z ∈ Z, (1/5:ℝ) := sum_le_sum hl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  linarith only [hu, show (Z.card:ℝ) ≤ 3 by exact_mod_cast hz]

def excess (w : I → ℝ) (g : I → Perm X) (V Y : Finset X) : Finset X :=
  Y.filter fun z => 1/5 < load w g V z

omit [Fintype X] in
theorem excess_bound {Y : Finset X} (hp : p ≤ 1/50)
    (hv : (∑ z ∈ Y, (load w g V z - p)^2) ≤ (b:ℝ)/32) :
    (excess w g V Y).card ≤ b := by
  have hd : (excess w g V Y).card * (1/32:ℝ) ≤ (b:ℝ)/32 := by
    calc
      _ = ∑ _z ∈ excess w g V Y, (1/32:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ excess w g V Y, (load w g V z - p)^2 := by
        refine sum_le_sum fun z hz => ?_
        have hl := (mem_filter.mp hz).2
        have h : 9/50 ≤ load w g V z - p := by linarith only [hp,hl]
        linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/50) h 2]
      _ ≤ ∑ z ∈ Y, (load w g V z - p)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := hv
  exact_mod_cast (show ((excess w g V Y).card:ℝ) ≤ b by linarith only [hd])

/-- A concentrated average on the complement of the two endpoints,
with all sampled words in the chosen short stabilizer subgroup. -/
theorem variance_escape {y : X} (hy : (a^m) x = y)
    (hn : 1 ≤ Fintype.card X)
    (hx : x ∉ C) (hy' : y ∉ C)
    (hs : ∀ u ∈ D, u⁻¹ ∈ D)
    (hD : ∀ u ∈ D, u ∈ ball A W ∧ ∀ z ∈ insert x (insert y C), u z = z)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hg : ∀ i, g i ∈ Subgroup.closure (D : Set (Perm X)))
    (hp : p ≤ 1/50)
    (hv : (∑ z ∈ ({x,y} : Finset X)ᶜ, (load w g (a^m).support z - p)^2) ≤ (b:ℝ)/32) :
    ∃ B : Finset X, B.card ≤ b+2 ∧ Disjoint C B ∧ x ∈ B ∧ y ∈ B ∧
      Escapes A a m x C B (W*(Fintype.card X)^3) := by
  let E := excess w g (a^m).support ({x,y} : Finset X)ᶜ
  let B := insert x (insert y (E \ C))
  have he : E.card ≤ b := excess_bound hp hv
  have hb : B.card ≤ b+2 := by
    have h₁ := card_insert_le x (insert y (E \ C))
    have h₂ := card_insert_le y (E \ C)
    have h₃ : (E \ C).card ≤ E.card := card_le_card sdiff_subset
    unfold B
    omega
  have hd : Disjoint C B := by
    refine disjoint_left.mpr fun z hz h => ?_
    simp only [B,mem_insert,mem_sdiff] at h
    rcases h with h|h|h
    · exact hx (h ▸ hz)
    · exact hy' (h ▸ hz)
    · exact h.2 hz
  refine ⟨B,hb,hd,by simp [B],by simp [B],?_⟩
  intro T hT hTB hTC
  have hl (z : X) (hz : z ∈ T) : load w g (a^m).support z ≤ 1/5 := by
    have h := disjoint_left.mp hTB hz
    by_contra! hu
    refine h (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨?_,disjoint_left.mp hTC hz⟩)))
    refine mem_filter.mpr ⟨?_,hu⟩
    have hnx : z ≠ x := fun e => h (e ▸ mem_insert_self _ _)
    have hny : z ≠ y := fun e => h (e ▸ mem_insert_of_mem (mem_insert_self _ _))
    simp [hnx,hny]
  obtain ⟨i,hi⟩ := three_avoid hw ht hT hl
  obtain ⟨v,hh,hf,hr⟩ := triple hs hD hn hT (hg i)
  refine ⟨v,hh,hf _ (mem_insert_self _ _),?_,?_,?_⟩
  · rw [hy]
    exact hf _ (mem_insert_of_mem (mem_insert_self _ _))
  · exact fun z hz => hf _ (mem_insert_of_mem (mem_insert_of_mem hz))
  · exact fun z hz => (hr z hz).symm ▸ hi z hz

end
end HexOrder

end

-- HexQuadratic.lean
section

/-! # Bounded orders at a single pair of times

The input concerns a short block on a subspace of rank d ≤ 2/h.
Its largest directional second moment is allowed to be of order L h².
All choices of times and the diffuse alternative are discharged here.
-/
namespace Hexagon
open WordBall Walk Real Equiv Five Module RotationWord Diameter
open scoped RealInnerProductSpace

def QuadraticExit : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset (Perm V)} {D s t T : ℕ} {h : ℝ}
    (M : Walk.Model S E T) (U : Submodule ℝ E),
    let n := Fintype.card V
    Schedule n D T s t h → (∀ x ∈ S, x⁻¹ ∈ S) →
    1 ≤ finrank ℝ U → (finrank ℝ U:ℝ) ≤ 2/h →
    (∑ q : Fin s → S, trials M.w q * defectNorm U (M.ρ (Walk.value s q))^2) ≤ 1/(D:ℝ)^1999 →
    (finrank ℝ U:ℝ)*h/2 - 3*√(s:ℝ)*M.eps ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2 →
    (∀ x : E, (∑ q : Fin s → S, trials M.w q * ⟪x,M.block s q⟫^2) ≤
      (6*(2*log n*h^2) + 3*√(s:ℝ)*M.eps)*‖x‖^2) →
    ∃ g ∈ ball S T, n^2 < orderOf g

end Hexagon


end

-- HexRotationAffine.lean
section

/-! # Affine commutation in Lemma 16

First interchange powers in the linear parts. Then apply the small
rotation test to the complete pair of words. This gives a uniform
translation error without accumulating one error per interchange. -/
namespace HexRotation
open RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {n D : ℕ}

lemma commute_power_left (X Y : Rot E) (i : ℕ) :
    gap (X^i * Y) (Y * X^i) ≤ i * gap (X*Y) (Y*X) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    have h := gap_triangle (X^i * X * Y) (X^i * Y * X) (Y * (X^i * X))
    have h₁ : gap (X^i * X * Y) (X^i * Y * X) = gap (X*Y) (Y*X) := by
      rw [mul_assoc,mul_assoc,gap_left]
    have h₂ : gap (X^i * Y * X) (Y * (X^i * X)) = gap (X^i * Y) (Y * X^i) := by
      rw [← mul_assoc Y,gap_right]
    rw [h₁,h₂] at h
    exact h.trans (by linarith only [ih])

lemma commute_powers (X Y : Rot E) (i j : ℕ) :
    gap (X^i * Y^j) (Y^j * X^i) ≤ (i:ℝ)*j*gap (X*Y) (Y*X) := by
  have h := commute_power_left Y X j
  rw [gap_symm,gap_symm (Y*X)] at h
  rw [mul_assoc]
  exact (commute_power_left X (Y^j) i).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i))

private lemma commute_range (hn : 2 ≤ n) (hD : n ≤ D) :
    8*D^5 ≤ D^10 ∧ (n:ℝ)^4*(2/(D:ℝ)^200) < cutoff n := by
  have hd : 2 ≤ D := hn.trans hD
  have h8 := (by decide : 8 ≤ 2^5).trans (Nat.pow_le_pow_left hd 5)
  refine ⟨(Nat.mul_le_mul_right (D^5) h8).trans_eq (by ring),?_⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (n:ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0:ℝ) < n := by linarith only [hn']
  have hp' := hp.trans_le hd'
  rw [cutoff,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = (n:ℝ)^6*2 := by ring
    _ < (n:ℝ)^6*n^2 := mul_lt_mul_of_pos_left
      (by nlinarith only [hn']) (by positivity)
    _ = (n:ℝ)^8 := by ring
    _ ≤ (D:ℝ)^8 := pow_le_pow_left₀ hp.le hd' _
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [hp',hd',hn']) (by decide)

theorem affine_powers (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D))
    (u v : List J) (hu : u.length ≤ 2*D^3) (hv : v.length ≤ 2*D^3)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    {i j : ℕ} (hi : i ≤ n^2) (hj : j ≤ n^2) :
    gap (A.rot (repeatWord u i ++ repeatWord v j))
      (A.rot (repeatWord v j ++ repeatWord u i)) ≤ 2*error D ∧
    ‖A.shift (repeatWord u i ++ repeatWord v j) -
      A.shift (repeatWord v j ++ repeatWord u i)‖ ≤ 4*error D := by
  obtain ⟨hl,hb⟩ := commute_range hn hD
  have hlen {w : List J} (hw : w.length ≤ 2*D^3) {k : ℕ} (hk : k ≤ n^2) :
      (repeatWord w k).length ≤ 2*D^5 := by
    rw [repeat_length]
    exact (Nat.mul_le_mul hw (hk.trans (Nat.pow_le_pow_left hD _))).trans_eq (by ring)
  have ha := hlen hu hi
  have hc := hlen hv hj
  apply A.close_estimates hP (by rw [List.length_append]; omega)
    (by rw [List.length_append,List.length_append]; omega)
  rw [Action.close,A.rot_append,A.rot_append,
    show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i,
    show A.rot (repeatWord v j) = A.rot v ^ j from repeat_eval A.letter v j]
  have h := A.approximate_commute hn hD hP u v hu hv hx hy
  rw [comm_gap] at h
  have hmul : (i:ℝ)*j ≤ (n:ℝ)^4 := by
    have h₁ : (i:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hi
    have h₂ : (j:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hj
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  exact (commute_powers _ _ i j).trans_lt
    ((mul_le_mul hmul h (gap_nonneg _ _) (by positivity)).trans_lt hb)

end HexRotation

end

-- HexRotationCodes.lean
section

/-! # An operator norm cover for an arbitrary family of rotations

A bound on the size of every finite separated set suffices to find
a maximal separated set, even for an infinite alphabet. -/
namespace HexRotation
open Module Finset RotationWord
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d k : ℕ}

theorem operator_dimension :
    finrank ℝ (E →L[ℝ] E) = (finrank ℝ E)^2 := by
  let e : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,Module.finrank_linearMap,sq]

theorem rotation_centers (W : I → Rot E) (hd : finrank ℝ E ≤ d) :
    ∃ C : Finset I, C.card ≤ 41^(d^2) ∧ ∀ i, ∃ j : ↥C, gap (W i) (W j.val) < 1/20 := by
  classical
  let sep (C : Finset I) := ∀ i ∈ C, ∀ j ∈ C, i ≠ j → 1/20 ≤ gap (W i) (W j)
  have bound (C : Finset I) (hc : sep C) : C.card ≤ 41^(d^2) := by
    have hb (i : I) (_ : i ∈ C) : ‖op (W i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖W i x‖ ≤ 1 * ‖x‖
      rw [LinearIsometryEquiv.norm_map,one_mul]
    have hs := Rotation.pack_centers C (fun i => op (W i)) hb hc
    rw [operator_dimension] at hs
    exact hs.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hd _))
  let P (n : ℕ) := ∃ C : Finset I, C.card = n ∧ sep C
  have h0 : P 0 := ⟨∅,card_empty,by simp [sep]⟩
  obtain ⟨C,hc,hs⟩ := Nat.findGreatest_spec (Nat.zero_le (41^(d^2))) h0
  refine ⟨C,bound C hs,?_⟩
  intro i
  by_contra! h
  have he (j : I) (hj : j ∈ C) : 1/20 ≤ gap (W i) (W j) := h ⟨j,hj⟩
  have hi : i ∉ C := by
    intro hi
    have hh := he i hi
    norm_num at hh
  have hn : sep (insert i C) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hxc
    · exact he y ((mem_insert.mp hy).resolve_left (Ne.symm hxy))
    rcases mem_insert.mp hy with rfl|hyc
    · rw [gap_symm]
      exact he x hxc
    · exact hs x hxc y hyc hxy
  have hle := Nat.le_findGreatest (bound _ hn) (show P (insert i C).card from ⟨_,rfl,hn⟩)
  rw [card_insert_of_notMem hi,← hc] at hle
  exact Nat.not_succ_le_self _ hle

theorem rotation_codes (W : I → Rot E) (hd : finrank ℝ E ≤ d) (hk : 41^(d^2) ≤ k) :
    ∃ c : I → Fin k, ∀ i j, c i = c j → gap (W i) (W j) < 1/10 := by
  obtain ⟨C,hc,h⟩ := rotation_centers W hd
  choose p hp using h
  obtain ⟨f⟩ : Nonempty (↥C ↪ Fin k) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]
    exact hc.trans hk
  refine ⟨fun i => f (p i),?_⟩
  intro i j he
  have hi := hp i
  rw [f.injective he] at hi
  have hj := hp j
  rw [gap_symm] at hj
  exact (gap_triangle _ (W (p j).val) _).trans_lt (by linarith only [hi,hj])

end HexRotation

end

-- HexRotationMean.lean
section

/-! # Cyclic averages of powers

All estimates use finite sums over a complete period. The endpoint
error bounds the displacement of the average under every partial
power, by telescoping. -/
namespace HexRotation
open Finset Module RotationWord
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {ε : ℝ}

def avg (m : ℕ) (f : ℕ → E) : E := (m:ℝ)⁻¹ • ∑ i ∈ range m, f i

lemma avg_constant (hm : 1 ≤ m) (x : E) : avg m (fun _ => x) = x := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [avg,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne']

lemma avg_sub (m : ℕ) (f g : ℕ → E) :
    avg m f - avg m g = avg m (fun i => f i - g i) := by
  rw [avg,avg,avg,← smul_sub,sum_sub_distrib]

lemma avg_add (m : ℕ) (f g : ℕ → E) :
    avg m f + avg m g = avg m (fun i => f i + g i) := by
  rw [avg,avg,avg,← smul_add,sum_add_distrib]

lemma avg_const_add (hm : 1 ≤ m) (x : E) (f : ℕ → E) :
    x + avg m f = avg m (fun i => x + f i) := by
  exact (congrArg (fun y => y + avg m f) (avg_constant hm x).symm).trans (avg_add _ _ _)

lemma avg_map (A : E →ₗ[ℝ] F) (m : ℕ) (f : ℕ → E) :
    A (avg m f) = avg m (fun i => A (f i)) := by
  rw [avg,map_smul,map_sum,avg]

lemma avg_swap (m n : ℕ) (f : ℕ → ℕ → E) :
    avg m (fun i => avg n (f i)) = avg n (fun j => avg m (fun i => f i j)) := by
  simp only [avg,← smul_sum]
  rw [smul_comm,sum_comm]

lemma norm_avg_le (hm : 1 ≤ m) (f : ℕ → E) (h : ∀ i < m, ‖f i‖ ≤ ε) :
    ‖avg m f‖ ≤ ε := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans ((sum_le_sum (s := range m)
    (fun i hi => h i (mem_range.mp hi))).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]))

lemma norm_orbit_le (U : Rot E) (m : ℕ) (x : E) : ‖orbitSum U m x‖ ≤ m*‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [LinearIsometryEquiv.norm_map,sum_const,card_range,nsmul_eq_mul,le_refl]

def cycle (U : Rot E) (m : ℕ) : End ℝ E where
  toFun x := avg m (fun i => (U^i) x)
  map_add' x y := by simp only [map_add,avg_add]
  map_smul' r x := by
    simp only [RingHom.id_apply,map_smul,avg,← smul_sum]
    rw [smul_comm]

lemma cycle_apply (U : Rot E) (m : ℕ) (x : E) :
    cycle U m x = avg m (fun i => (U^i) x) := rfl

lemma cycle_shrinks (U : Rot E) (hm : 1 ≤ m) (x : E) :
    ‖cycle U m x‖ ≤ ‖x‖ := by
  rw [cycle_apply]
  exact norm_avg_le hm _ fun _ _ => (LinearIsometryEquiv.norm_map _ _).le

lemma cycle_move (U : Rot E) (m : ℕ) (x : E) :
    U (cycle U m x) - cycle U m x = (m:ℝ)⁻¹ • ((U^m) x - x) := by
  have h (i : ℕ) : U ((U^i) x) = (U^i) (U x) := by
    rw [← rot_mul,← rot_mul,← pow_succ',← pow_succ]
  rw [cycle_apply,avg,map_smul,map_sum,← smul_sub,← telescope]
  simp only [h,orbitSum,map_sub,sum_sub_distrib]

lemma cycle_invariant (U : Rot E) (hm : 1 ≤ m) (h : gap (U^m) 1 ≤ ε)
    (x : E) {i : ℕ} (hi : i ≤ m) :
    ‖(U^i) (cycle U m x) - cycle U m x‖ ≤ ε*‖x‖ := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [← telescope]
  refine (norm_orbit_le _ _ _).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi) (norm_nonneg _)).trans ?_)
  rw [cycle_move,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']
  exact (apply_gap _ 1 x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end
end HexRotation

end

-- HexRotationProducts.lean
section

/-! # Ordered products of nearly commuting averages

The condition on the bilinear form measures A* A − A. Under
multiplication, commuting one factor through the tail costs twice
the commutation error. This avoids sorting a doubled list. -/
namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B T : End ℝ E} {ε δ η : ℝ}

def Shrinks (A : End ℝ E) : Prop := ∀ x, ‖A x‖ ≤ ‖x‖

def Stable (A : End ℝ E) (ε : ℝ) : Prop :=
  ∀ x y, |⟪A x,A y⟫ - ⟪x,A y⟫| ≤ ε*‖x‖*‖y‖

def Swaps (A B : End ℝ E) (δ : ℝ) : Prop :=
  ∀ x, ‖A (B x) - B (A x)‖ ≤ δ*‖x‖

lemma Stable.gram [FiniteDimensional ℝ E] (h : Stable A ε) (he : 0 ≤ ε) (x : E) :
    ‖A.adjoint (A x) - A x‖ ≤ ε*‖x‖ := by
  let y := A.adjoint (A x) - A x
  have hh := h y x
  rw [← A.adjoint_inner_right,← inner_sub_right] at hh
  change |⟪y,y⟫| ≤ ε*‖y‖*‖x‖ at hh
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,mul_right_comm] at hh
  change ‖y‖ ≤ _
  by_cases hy : 0 < ‖y‖
  · exact le_of_mul_le_mul_right hh hy
  exact (not_lt.mp hy).trans (mul_nonneg he (norm_nonneg x))

lemma Shrinks.mul (ha : Shrinks A) (hb : Shrinks B) : Shrinks (A*B) :=
  fun x => (ha _).trans (hb x)

lemma Swaps.mul (ha : Shrinks A) (hb : Shrinks B)
    (hu : Swaps T A ε) (hv : Swaps T B δ) (he : 0 ≤ ε) :
    Swaps T (A*B) (ε+δ) := by
  intro x
  rw [End.mul_apply,End.mul_apply,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A (T (B x))) _).trans (add_le_add ?_ ?_)
  · exact (hu _).trans (mul_le_mul_of_nonneg_left (hb _) he)
  rw [← map_sub]
  exact (ha _).trans (hv _)

lemma Stable.mul (ha : Shrinks A) (hb : Shrinks B)
    (hu : Stable A ε) (hv : Stable B η) (hc : Swaps A B δ)
    (he : 0 ≤ ε) (hh : 0 ≤ η) :
    Stable (A*B) (ε + η + 2*δ) := by
  intro x y
  have h₁ := (hu (B x) (B y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hb x) he) (hb y) (norm_nonneg _) (by positivity))
  have h₂ := (hv x (A y)).trans (mul_le_mul_of_nonneg_left (ha y) (by positivity))
  have h₃ := (abs_real_inner_le_norm (B x-x) (A (B y)-B (A y))).trans
    (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hb x) le_rfl)) (hc y)
      (norm_nonneg _) (by positivity))
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at h₃
  rw [End.mul_apply,End.mul_apply]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).1],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2]⟩

noncomputable def chain (F : I → End ℝ E) (L : List I) := (L.map F).prod

variable {F : I → End ℝ E}

lemma chain_shrinks (h : ∀ i, Shrinks (F i)) (L : List I) : Shrinks (chain F L) := by
  induction L with
  | nil => exact fun _ => le_rfl
  | cons i L ih =>
    rw [chain,List.map_cons,List.prod_cons]
    exact (h i).mul ih

lemma chain_swaps (h : ∀ i, Shrinks (F i)) (hc : ∀ i, Swaps T (F i) δ)
    (hd : 0 ≤ δ) (L : List I) : Swaps T (chain F L) (L.length*δ) := by
  induction L with
  | nil => intro x; simp [chain]
  | cons i L ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,chain,List.map_cons,List.prod_cons]
    exact (hc i).mul (h i) (chain_shrinks h L) ih hd

theorem chain_stable (h : ∀ i, Shrinks (F i)) (hs : ∀ i, Stable (F i) ε)
    (hc : ∀ i j, Swaps (F i) (F j) δ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (L : List I) :
    Stable (chain F L) (L.length*ε + (L.length:ℝ)^2*δ) := by
  induction L with
  | nil => intro x y; simp [chain]
  | cons i L ih =>
    have hx := (hs i).mul (h i) (chain_shrinks h L) ih (chain_swaps h (hc i) hd L) he
      (by positivity)
    intro x y
    rw [List.length_cons,Nat.cast_succ,chain,List.map_cons,List.prod_cons]
    refine (hx x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
    linarith only [hd]

end HexRotation

end

-- HexRotationRanks.lean
section

/-! # Detecting a rank decrease without sorting the factors

If Q is close to B P for projections P and Q, it is small on the
kernel of P. By duality the range of Q is close to that of P.
When the rank has not dropped, B nearly fixes the old range. -/
namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} {P Q : Submodule ℝ E} {B : End ℝ E}

lemma range_close (he : 0 ≤ ε)
    (h : ∀ x, ‖B (P.starProjection x) - Q.starProjection x‖ ≤ ε*‖x‖)
    {x : E} (hx : x ∈ Q) : ‖x - P.starProjection x‖ ≤ ε*‖x‖ := by
  let z := x - P.starProjection x
  have hz : P.starProjection z = 0 := by
    unfold z
    rw [map_sub,P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),sub_self]
  have hh := h z
  rw [hz,map_zero,zero_sub,norm_neg] at hh
  have ident : ‖z‖^2 = ⟪Q.starProjection z,x⟫ := by
    rw [Q.inner_starProjection_left_eq_right,Q.starProjection_eq_self_iff.mpr hx,
      ← real_inner_self_eq_norm_sq]
    calc
      ⟪z,z⟫ = ⟪z,x - P.starProjection x⟫ := rfl
      _ = _ := by rw [inner_sub_right,← P.inner_starProjection_left_eq_right,hz,
        inner_zero_left,sub_zero]
  change ‖z‖ ≤ _
  by_cases hc : 0 < ‖z‖
  · apply le_of_mul_le_mul_right _ hc
    rw [← sq,ident,mul_right_comm ε]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  exact (not_lt.mp hc).trans (mul_nonneg he (norm_nonneg _))

theorem fixed_of_rank (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (h : ∀ x, ‖B (P.starProjection x) - Q.starProjection x‖ ≤ ε*‖x‖)
    (hr : finrank ℝ P ≤ finrank ℝ Q) {y : E} (hy : y ∈ P) :
    ‖B y - y‖ ≤ 4*ε*‖y‖ := by
  let f : Q →ₗ[ℝ] P := P.orthogonalProjectionOnto.toLinearMap.comp Q.subtype
  have hf (x : Q) : (f x).val = P.starProjection x.val := rfl
  have hn (x : Q) : ‖x.val‖ ≤ 2*‖(f x).val‖ := by
    have hc := range_close he h x.property
    rw [hf]
    linarith only [hc,norm_sub_norm_le x.val (P.starProjection x.val),
      mul_le_mul_of_nonneg_right he' (norm_nonneg x.val)]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh := hn x
    rw [hx,Submodule.coe_zero,norm_zero,mul_zero] at hh
    exact Subtype.ext (norm_le_zero_iff.mp hh)
  have hsurj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj]
    exact (LinearMap.finrank_le_finrank_of_injective hinj).antisymm hr
  obtain ⟨x,hx⟩ := hsurj ⟨y,hy⟩
  have hp : P.starProjection x.val = y := (hf _).symm.trans (congrArg Subtype.val hx)
  have hu := hn x
  rw [hf,hp] at hu
  have hc := range_close he h x.property
  rw [hp] at hc
  have hb := h x.val
  rw [hp,Q.starProjection_eq_self_iff.mpr x.property] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ x.val _).trans
    (by linarith only [hc,hb,mul_le_mul_of_nonneg_left hu he])

end HexRotation

end

-- HexRotationShift.lean
section

/-! # Affine cyclic averages in Lemma 16

A single small-period relation bounds the drift of each average on
its own translation. On pairs, interchange whole powers and then
average the resulting translation error. -/
namespace HexRotation
open Finset Module RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {m k n D : ℕ} {ε M : ℝ}

noncomputable def center (w : List J) (m : ℕ) : E :=
  avg m (fun i => A.shift (repeatWord w i))

lemma center_bound (w : List J) (hm : 1 ≤ m) (hM : 0 ≤ M) (hs : ∀ a, ‖A.step a‖ ≤ M) :
    ‖center A w m‖ ≤ w.length*(m:ℝ)*M := by
  refine norm_avg_le hm _ fun i hi => (A.shift_bound hs _).trans ?_
  rw [repeat_length,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi.le) (Nat.cast_nonneg _)) hM

lemma cycle_orbit (U : Rot E) (m i : ℕ) (x : E) :
    cycle U m (orbitSum U i x) = orbitSum U i (cycle U m x) := by
  have hh (a b : ℕ) : (U^a) ((U^b) x) = (U^b) ((U^a) x) := by
    rw [← rot_mul,← rot_mul,← pow_add,← pow_add,add_comm]
  unfold orbitSum
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [cycle_apply,cycle_apply,avg,avg,map_smul,map_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => hh _ _)

theorem center_small (w : List J) (hm : 1 ≤ m) (h : ‖A.shift (repeatWord w m)‖ ≤ ε) :
    ‖cycle (A.rot w) m (center A w m)‖ ≤ ε := by
  unfold center
  rw [avg_map]
  refine norm_avg_le hm _ fun i hi => ?_
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [A.shift_repeat,cycle_orbit]
  refine (norm_orbit_le _ _ _).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le)
    (norm_nonneg _)).trans ?_)
  rw [cycle_apply,avg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']
  rwa [A.shift_repeat] at h

lemma centers_comp (u v : List J) (m : ℕ) (hk : 1 ≤ k) :
    center A u m + cycle (A.rot u) m (center A v k) =
      avg m (fun i => avg k (fun j => A.shift (repeatWord u i ++ repeatWord v j))) := by
  rw [center,center,cycle_apply,avg_add]
  congr 1
  funext i
  rw [show A.rot u ^ i = A.rot (repeatWord u i) from (repeat_eval A.letter u i).symm]
  simp only [A.shift_append,← avg_const_add hk]
  simp only [avg,map_smul,map_sum]

theorem centers_swaps (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D))
    (u v : List J) (hu : u.length ≤ 2*D^3) (hv : v.length ≤ 2*D^3)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (hm : 1 ≤ m) (hm' : m ≤ n^2) (hk : 1 ≤ k) (hk' : k ≤ n^2) :
    ‖(center A u m + cycle (A.rot u) m (center A v k)) -
      (center A v k + cycle (A.rot v) k (center A u m))‖ ≤ 4*error D := by
  rw [centers_comp A u v m hk,centers_comp A v u k hm,
    avg_swap k m (fun j i => A.shift (repeatWord v j ++ repeatWord u i)),avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  rw [avg_sub]
  exact norm_avg_le hk _ fun j hj => (affine_powers A hn hD hP u v hu hv hx hy
    (hi.le.trans hm') (hj.le.trans hk')).2

end HexRotation

end

-- HexRotationTransport.lean
section

/-! # Transport of averages across a letter

With formal inverse letters, the rotations satisfy the conjugation
identities exactly. Compare the translations of the two words with
the same rotation using the short relation estimate. Thus no inverse
identity for the translations is required.
-/
namespace HexRotation
open RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {m n H : ℕ} {δ : ℝ}

def conjugated (w s : List J) := s ++ w ++ A.invert s

lemma conjugated_length (w s : List J) :
    (conjugated A w s).length = s.length + w.length + s.length := by
  rw [conjugated,List.length_append,List.length_append,A.invert_length]

lemma conjugated_rot (w s : List J) :
    A.rot (conjugated A w s) = A.rot s * A.rot w * (A.rot s)⁻¹ := by
  rw [conjugated,A.rot_append,A.rot_append,A.rot_invert]

lemma conjugated_power (w s : List J) (i : ℕ) :
    A.rot (conjugated A w s)^i = A.rot s * (A.rot w)^i * (A.rot s)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,ih,conjugated_rot,pow_succ]
    simp only [mul_assoc,inv_mul_cancel_left]

lemma conjugated_gap (w s : List J) (i : ℕ) :
    gap (A.rot (conjugated A w s)^i) 1 = gap (A.rot w ^ i) 1 := by
  rw [conjugated_power,← gap_right _ _ (A.rot s),inv_mul_cancel_right,one_mul]
  simpa only [mul_one] using gap_left (A.rot s) (A.rot w ^ i) 1

lemma conjugated_swap (w s : List J) (a : J) (i : ℕ) :
    A.rot (conjugated A w s)^i * A.letter a =
      A.letter a * A.rot (conjugated A w (A.rev a::s))^i := by
  rw [conjugated_power,conjugated_power,
    show A.rot (A.rev a::s) = (A.letter a)⁻¹ * A.rot s by simp [Action.rot,A.undo],
    mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left]

lemma cycle_transport (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (m : ℕ) (x : E) :
    cycle (A.rot u) m (A.letter a x) = A.letter a (cycle (A.rot v) m x) := by
  rw [cycle_apply,cycle_apply,avg,avg,map_smul,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← rot_mul,h,rot_mul]

theorem center_transport (hn : 0 < n) (hP : A.PowerBound H n δ)
    (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (hm : 1 ≤ m)
    (hu : 2*(u.length*m+1) ≤ H) (hv : 2*(v.length*m+1) ≤ H) :
    ‖center A u m + cycle (A.rot u) m (A.step a) -
      (A.step a + A.letter a (center A v m))‖ ≤ 4*δ := by
  have he : A.letter a (center A v m) =
      avg m (fun i => A.letter a (A.shift (repeatWord v i))) := by
    rw [center,avg,map_smul,map_sum,avg]
  rw [he,center,cycle_apply,avg_add,avg_const_add hm,avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  let r := repeatWord u i ++ [a]
  let t := a :: repeatWord v i
  have hr : 2*r.length ≤ H := by
    simp only [r,List.length_append,repeat_length,List.length_cons,List.length_nil]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hu
  have ht : 2*t.length ≤ H := by
    simp only [t,List.length_cons,repeat_length]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hv
  have hc : A.close n r t := by
    have he' : A.rot r = A.rot t := by
      rw [show A.rot r = A.rot (repeatWord u i) * A.letter a by simp [r,Action.rot],
        show A.rot t = A.letter a * A.rot (repeatWord v i) by simp [t,Action.rot],
        show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i,
        show A.rot (repeatWord v i) = A.rot v ^ i from repeat_eval A.letter v i,h]
    rw [Action.close,he',gap_self]
    exact cutoff_pos hn
  have hh := (A.close_estimates hP (show r.length+r.length ≤ H by omega)
    (show r.length+t.length ≤ H by omega) hc).2
  unfold r t at hh
  rw [A.shift_append,Action.shift,Action.shift,Action.shift,map_zero,add_zero,
    show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i] at hh
  exact hh

theorem affine_transport (hn : 0 < n) (hP : A.PowerBound H n δ)
    (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (hm : 1 ≤ m)
    (hu : 2*(u.length*m+1) ≤ H) (hv : 2*(v.length*m+1) ≤ H)
    (x : E) :
    ‖center A u m + cycle (A.rot u) m (A.step a + A.letter a x) -
      (A.step a + A.letter a (center A v m + cycle (A.rot v) m x))‖ ≤ 4*δ := by
  rw [map_add,map_add,cycle_transport A u v a h,← add_assoc,← add_assoc (A.step a),
    add_sub_add_right_eq_sub]
  exact center_transport A hn hP u v a h hm hu hv

end HexRotation

end

-- HexLastPrefix.lean
section

/-! # Proposition 5 from a good prefix and its short orbits

The reduction below starts with the two conclusions on the same prefix
that precede the counting argument. There is no growth assumption at
radius `19R`. Everything after selecting the prefix and the orbits is
deduced from the actual word balls.
-/
namespace Hexagon.Last
open Equiv Real WordBall LowDegree Eleven Twelve Diameter
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

/-- The conclusion of Lemma 10 with an explicit allowance for the number
of representatives. The covered set need not exhaust the complement of P. -/
def ShortOrbits (S : Finset (Perm V)) (R : ℕ) {k : ℕ} (P : Tuple V k) : Prop :=
  let n := Fintype.card V
  ∃ b : ℕ, (b:ℝ) ≤ (log n)^2 ∧
    ∃ H : List (Perm V), H.length = 100000 ∧
      (∀ h ∈ H, h ∈ ball S (4*R) ∧ ∀ i, h (P i) = P i) ∧
      ∃ (r : Fin b → V) (Y : Finset V), 99*(n-k) ≤ 100*Y.card ∧
        ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y

/-- The tuple image lower bound and Lemma 10 are needed only if the
two earlier tests for small support and fast volume growth have failed. -/
def PrefixInput (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n:ℝ)^δ ≤ exponent S R → ¬ Small S (12*R) →
    let T := exponent S R
    let η := (log T/log n)/100000000
    let k := ⌊(1-η)*T⌋₊
    ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c₀*η) →
      ∃ P : Tuple V k, (n:ℝ)^((1-η)*k) ≤ (imagesOf S (3*R) P).card ∧ ShortOrbits S R P

end Hexagon.Last

end

-- HexObserveData.lean
section

/-! # Matrix hypotheses for the last part of Lemma 2

All row pairs are used, including repeated labels. Extend the matrices
by zero where needed. Squared Frobenius norms are unnormalized.
-/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

def frob (G H : Kernel V) := ∑ b, ∑ x, ∑ z, (G x b z - H x b z)^2

def pull (H : Kernel V) (g : Perm V) : Kernel V :=
  fun x b z => H (g x) (g ∘ b) (g z)

abbrev PairOp (V : Type) := V → V → V → V → ℝ

def act (H : PairOp V) (u : V → V → ℝ) (i j : V) :=
  ∑ x, ∑ z, H i j x z * u x z

def model (a b : ℝ) : PairOp V := fun i j x z =>
  (if i = x ∧ j = z then a else 0) + (if i = z ∧ j = x then b else 0)

def defect (H : PairOp V) (a b : ℝ) :=
  ∑ i, ∑ j, ∑ x, ∑ z, (H i j x z - model a b i j x z)^2

def prefixWeight (_ : Tuple V r) := (Fintype.card (Tuple V r):ℝ)⁻¹

def Represents (G : Kernel V) (H : PairOp V) : Prop :=
  ∀ u : V → V → ℝ, (∑ i, ∑ j, act H u i j ^ 2) =
    ∑ b, (∑ x, ∑ z, u x z * G x b z)^2

structure MatrixInput (ν : Prob V) (θ a b : ℝ) (G K : (Fin r → V) → Kernel V)
    (H : Tuple V r → PairOp V) : Prop where
  entries : ∀ Y x p z, |G Y x p z| ≤ 1
  squares : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ
  centered : ∀ Y x p, ∑ z, K Y x p z = 0
  bounded : ∀ Y, Operator (K Y) θ
  clip : (∑ X : Tuple V r, prefixWeight X * frob (G X) (K X)) ≤
    (Fintype.card V:ℝ)^5*θ/10^27
  moved : (∑ X : Tuple V r, prefixWeight X * ν.E (fun g => frob (G X) (pull (G (g ∘ X)) g))) ≤
    (Fintype.card V:ℝ)^5*θ/10^27
  represents : ∀ X : Tuple V r, Represents (G X) (H X)
  lower : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2
  approximation : (∑ X : Tuple V r, prefixWeight X * defect (H X) a b) ≤
    (Fintype.card V:ℝ)^5*θ/10^27

end
end Hexagon.Observe

end

-- HexObserveGeometry.lean
section

/-! # A test vector for a pair of rows

On the full ordered-pair space the inner product with the transpose
vanishes exactly when the centered indicator has equal coordinates.
-/
namespace Hexagon.Observe
open Finset Equiv Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V}

def delta (x y z : V) : ℝ := (if z = x then 1 else 0) - (if z = y then 1 else 0)

def pair (x y : V) (u : V → ℝ) (i j : V) := delta x y i * u j

lemma sum_delta (x y : V) (f : V → ℝ) : ∑ i, delta x y i * f i = f x - f y := by
  simp only [delta,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,↓reduceIte]

lemma sum_pair (x y : V) (u : V → ℝ) (B : V → V → ℝ) :
    ∑ i, ∑ j, pair x y u i j * B i j =
      (∑ j, u j * B x j) - ∑ j, u j * B y j := by
  simp only [pair,mul_assoc,← mul_sum]
  exact sum_delta x y (fun i => ∑ j, u j * B i j)

lemma pair_sq (hxy : x ≠ y) (u : V → ℝ) :
    ∑ i, ∑ j, pair x y u i j ^ 2 = 2 * ∑ i, u i ^ 2 := by
  have he : ∑ i, delta x y i ^ 2 = 2 := by
    simp only [sq,sum_delta]
    norm_num [delta,hxy,hxy.symm]
  simp only [pair,mul_pow,← mul_sum,← sum_mul,he]

lemma pair_cross (x y : V) (u : V → ℝ) (he : u x = u y) :
    ∑ i, ∑ j, pair x y u i j * pair x y u j i = 0 := by
  rw [sum_pair x y u (fun i j => pair x y u j i)]
  simp only [pair,he,sub_self]

lemma act_model (a b : ℝ) (f : V → V → ℝ) (i j : V) :
    act (model a b) f i j = a*f i j + b*f j i := by
  have h (a : ℝ) (i j : V) : (∑ x, ∑ z, (if i = x ∧ j = z then a else 0)*f x z) =
      a*f i j := by
    rw [sum_eq_single i]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  unfold act model
  simp only [add_mul,sum_add_distrib]
  rw [h]
  exact congrArg (_ + ·) (by simpa only [and_comm] using h b j i)

lemma model_size (a b : ℝ) (hxy : x ≠ y) (u : V → ℝ) (he : u x = u y) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) =
      (a^2+b^2)*(2*∑ i, u i^2) := by
  let p := pair x y u
  have h (i j : V) : act (model a b) p i j ^ 2 =
      a^2*(p i j)^2 + b^2*(p j i)^2 + (2*a*b)*(p i j*p j i) := by
    rw [act_model]
    ring
  change (∑ i, ∑ j, act (model a b) p i j ^ 2) = _
  simp only [h,sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun i j => p j i ^ 2)]
  unfold p
  rw [pair_cross _ _ _ he,pair_sq hxy]
  ring

def vec (U : Finset V) (g : Perm V) (z : V) :=
  bit (U.map g.toEmbedding) z - (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹

lemma vec_test (U : Finset V) (g : Perm V) (f : V → ℝ) :
    (∑ z, vec U g z * f z) = ∑ z ∈ U, (f (g z) - mean f) := by
  unfold vec mean
  rw [show (∑ z, (bit (U.map g.toEmbedding) z - (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹)* f z) =
      (∑ z ∈ U.map g.toEmbedding, f z) -
        (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹*(∑ z, f z) by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,bit,ite_mul,one_mul,zero_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter]]
  rw [sum_map,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_assoc]
  rfl
 
lemma vec_equal {U : Finset V} {g : Perm V}
    (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding) :
    vec U g x = vec U g y := by simp only [vec,bit,hx,hy,↓reduceIte]

lemma vec_size {t : ℝ} {U : Finset V} (g : Perm V) (hn : 0 < Fintype.card V)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht : t ≤ (Fintype.card V:ℝ)/10^9) :
    t/4 ≤ ∑ z, vec U g z ^ 2 := by
  have hd : (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith only [hu,ht,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have h (z : V) (hz : z ∈ U.map g.toEmbedding) : (1:ℝ)/2 ≤ vec U g z ^ 2 := by
    simp only [vec,bit,if_pos hz]
    nlinarith only [hd]
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,card_map] at hh
  exact (le_trans (by linarith only [hl]) hh).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)

end
end Hexagon.Observe

end

-- HexObserveMean.lean
section

/-! # Averaging the two contributions to the prediction error

The sampled set and the prefix are independent. The matrix error
therefore costs the mean set size divided by the degree. All constants
are uniform over the choices of the label spaces.
-/
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ t : ℝ} {ξ ν : Prob V}

lemma factor_sum (w f : J → ℝ) (a : ℝ) :
    (∑ j, w j * (a * f j)) = a * ∑ j, w j * f j := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq V] in
lemma discrepancy_nn (c K : Kernel V) (g : Perm V) : 0 ≤ discrepancy c K g :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem price_prefix (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6) (hθ : 0 ≤ θ)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t) :
    (∑ i, S.w i * ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h))) ≤
        (8*t/(Fintype.card V:ℝ)) * ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32*Fintype.card V*θ*(S.transport ξ + S.transport ν) := by
  let n := (Fintype.card V:ℝ)
  let B := ν.E fun g => discrepancy c (K (g ∘ X)) g
  have hb : 0 ≤ B := e_nn ν fun _ => discrepancy_nn _ _ _
  have h (i : S.I) : ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
        4/n*B*((S.U i).card:ℝ) + 32*n*θ*combined S ξ ν i := by
    refine (price_average S K c X i hn hξ hc hk hK).trans_eq ?_
    change (4*(S.U i).card/n)*B + 32*n*θ*combined S ξ ν i = _
    ring
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (S.nn i)).trans ?_
  simp_rw [mul_add (S.w _)]
  rw [sum_add_distrib,factor_sum,factor_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (combined_bound S ξ ν) (by positivity))
  change _ ≤ 8*t/n*B
  exact (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 4/n*B)).trans_eq (by ring)

def pairWeight (S : Scheme V) (w : J → ℝ) (p : J × S.I) := w p.1 * S.w p.2

omit [Fintype V] [DecidableEq V] in
lemma pair_total (S : Scheme V) (w : J → ℝ) (hw : ∑ j, w j = 1) :
    ∑ p, pairWeight S w p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,← mul_sum,S.total,mul_one,hw]

theorem price_total (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (hc : ∀ j, Centered (c j)) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t)
    (hmove : S.transport ξ + S.transport ν ≤ t/10^25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25) :
    (∑ p, pairWeight S w p * ξ.E (fun h =>
      price ν (pack S (X p.1) p.2 h) (predict S K) (signal (S.U p.2) (c p.1) h))) ≤
      Fintype.card V*(t*θ)/10^20 := by
  let n := (Fintype.card V:ℝ)
  have hpos : 0 < n := Nat.cast_pos.mpr (by omega)
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,mul_assoc (w _) (S.w _),← mul_sum]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (price_prefix (ν := ν) S K (c j) (X j) hn hξ hθ (hc j) hk hK hsize) (hw j)).trans ?_
  simp_rw [mul_add (w _)]
  rw [sum_add_distrib,factor_sum,← sum_mul,htot,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmat (by positivity))
    (mul_le_mul_of_nonneg_left hmove (by positivity))).trans ?_
  change 8*t/n*(n^2*θ/10^25) + 32*n*θ*(t/10^25) ≤ n*(t*θ)/10^20
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg n) ht) hθ,
    mul_nonneg (mul_nonneg hpos.le ht) hθ,mul_nonneg ht hθ]

end
end Hexagon.Observe

end

-- HexObserveProjection.lean
section

/-! # Centering a clipped matrix

The constant row and the centered row are orthogonal, so their two
squared contributions add in the Frobenius error.
-/
namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {θ a b : ℝ} {K : Kernel V}

/-- The squared Frobenius norm of the positive part. -/
def pairMass (H : PairOp V) := ∑ i, ∑ j, ∑ x, ∑ z, H i j x z ^ 2

def kernelMass (G : Kernel V) := ∑ p, ∑ x, ∑ z, G x p z ^ 2

lemma Represents.mass {G : Kernel V} {H : PairOp V} (h : Represents G H) :
    pairMass H = kernelMass G := by
  have pick (x z : V) (B : V → V → ℝ) :
      (∑ i, ∑ j, model 1 0 x z i j * B i j) = B x z := by
    simpa only [act,one_mul,zero_mul,add_zero] using act_model 1 0 B x z
  have he (x z i j : V) : act H (model 1 0 x z) i j = H i j x z := by
    unfold act
    simp_rw [mul_comm (H i j _ _) (model 1 0 x z _ _)]
    exact pick x z (H i j)
  have h₁ (x z : V) : (∑ i, ∑ j, H i j x z ^ 2) = ∑ p, G x p z ^ 2 := by
    have hp (p : Test V) := pick x z (fun i j => G i p j)
    have hx := h (model 1 0 x z)
    simp_rw [he,hp] at hx
    exact hx
  calc
    pairMass H = ∑ u : V × V, ∑ v : V × V, H u.1 u.2 v.1 v.2 ^ 2 := by
      simp only [pairMass,Fintype.sum_prod_type]
    _ = ∑ x, ∑ z, ∑ p, G x p z ^ 2 := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type,h₁]
    _ = kernelMass G := by
      unfold kernelMass
      rw [sum_comm (f := fun p x => ∑ z, G x p z ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm

lemma model_mass (V : Type) [Fintype V] [DecidableEq V] (a b : ℝ) :
    pairMass (model (V := V) a b) = (Fintype.card V:ℝ)^2*(a^2+b^2) +
      Fintype.card V*(2*a*b) := by
  have h (i j : V) : (∑ x, ∑ z, model a b i j x z ^ 2) =
      (a^2+b^2) + (if i = j then 2*a*b else 0) := by
    simp only [sq]
    rw [show (∑ x, ∑ z, model a b i j x z * model a b i j x z) =
      a*model a b i j i j + b*model a b i j j i from act_model a b (model a b i j) i j]
    by_cases he : i = j
    · subst j; simp [model]; ring
    simp [model,he,Ne.symm he]
  unfold pairMass
  simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,
    sum_const,card_univ,nsmul_eq_mul]
  ring

lemma mass_compare (G : Kernel V) (H : PairOp V) (a b : ℝ) (h : Represents G H) :
    4*kernelMass G ≤ 5*pairMass (model (V := V) a b) + 20*defect H a b ∧
    pairMass (model (V := V) a b) ≤ 2*kernelMass G + 2*defect H a b := by
  rw [← h.mass]
  unfold pairMass defect
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
      sum_le_sum fun z _ => ?_
    linarith only [sq_nonneg (4*H i j x z-5*model a b i j x z)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
    sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (2*H i j x z-model a b i j x z)]

end
end Hexagon.Observe

end

-- HexObserveRows.lean
section

/-! # Mean square separation from the approximation by aI + bJ

The term from the transpose vanishes for points outside the sampled
set. Test the remaining matrix discrepancy one row at a time.
-/
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V}
    {ξ : Prob V} {t θ a b : ℝ} {H : PairOp V}

def row (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :=
  ∑ i, ∑ j, (∑ z, u z * (H i j x z - model a b i j x z))^2

lemma row_nn (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :
    0 ≤ row H a b u x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma vector_second (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (f : V → ℝ) (x : V) :
    ξ.E (fun h => (∑ z, vec U h z * f z)^2) ≤
      (2*U.card/(Fintype.card V:ℝ))*(∑ z, f z^2) := by
  let G : Kernel V := fun _ _ => f
  let p : Test V := fun _ => x
  simp_rw [vec_test]
  exact (second hn hξ U _ (sum_center G x p)).trans
    (mul_le_mul_of_nonneg_left (center_squares G x p) (by positivity))

omit [DecidableEq V] in
lemma sum_reorder (f : V → V → V → ℝ) :
    (∑ x, ∑ i, ∑ j, f i j x) = ∑ i, ∑ j, ∑ x, f i j x := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem row_mean (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (H : PairOp V) (a b : ℝ) :
    ξ.E (fun h => ∑ x, row H a b (vec U h) x) ≤
      (2*U.card/(Fintype.card V:ℝ))*defect H a b := by
  let f (i j x z : V) := H i j x z - model a b i j x z
  let C := 2*U.card/(Fintype.card V:ℝ)
  have h (x : V) : ξ.E (fun h => row H a b (vec U h) x) ≤
      C*(∑ i, ∑ j, ∑ z, f i j x z ^ 2) := by
    let q (i j : V) (h : Perm V) := (∑ z, vec U h z * f i j x z)^2
    change ξ.E (fun h => ∑ i, ∑ j, q i j h) ≤ _
    rw [e_sum ξ univ (fun i h => ∑ j, q i j h),mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [e_sum ξ univ (q i),mul_sum]
    exact sum_le_sum fun j _ => vector_second hn hξ U (f i j x) x
  rw [e_sum ξ univ (fun x h => row H a b (vec U h) x)]
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← mul_sum]
  exact congrArg (C * ·) (sum_reorder (fun i j x => ∑ z, f i j x z ^ 2))

lemma pair_action (H : PairOp V) (x y : V) (u : V → ℝ) (i j : V) :
    act H (pair x y u) i j =
      (∑ z, u z * H i j x z) - ∑ z, u z * H i j y z := by
  unfold act
  simp_rw [mul_comm (H i j _ _) (pair x y u _ _)]
  exact sum_pair x y u (H i j)

lemma pair_error (H : PairOp V) (a b : ℝ) (x y : V) (u : V → ℝ) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) ≤
      2*(∑ i, ∑ j, act H (pair x y u) i j ^ 2) +
        4*row H a b u x + 4*row H a b u y := by
  unfold row
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let E r := ∑ z, u z * (H i j r z - model a b i j r z)
  have he : act (model a b) (pair x y u) i j =
      act H (pair x y u) i j - E x + E y := by
    unfold E
    simp only [pair_action,mul_sub,sum_sub_distrib]
    ring
  rw [he]
  change _ ≤ 2*(act H (pair x y u) i j)^2 + 4*(E x)^2 + 4*(E y)^2
  linarith only [sq_nonneg (act H (pair x y u) i j + E x - E y),sq_nonneg (E x + E y)]

theorem separated_rows {G : Kernel V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 ≤ θ)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hG : Represents G H) (hab : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (hxy : x ≠ y) (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding)
    (hex : row H a b (vec U g) x ≤ (Fintype.card V:ℝ)^3*(t*θ)/1000)
    (hey : row H a b (vec U g) y ≤ (Fintype.card V:ℝ)^3*(t*θ)/1000) :
    t*θ/100 ≤ ∑ p, uniform V p *
      (signal U (center G) g x p - signal U (center G) g y p)^2 := by
  let u := vec U g
  let n := (Fintype.card V:ℝ)
  let D (p : Test V) := signal U (center G) g x p - signal U (center G) g y p
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hl' : n^3*θ/4*(2*(t/4)) ≤ (a^2+b^2)*(2*∑ i, u i ^ 2) :=
    mul_le_mul hab (mul_le_mul_of_nonneg_left (vec_size g hn hl hu ht') (by norm_num))
      (by positivity) (by positivity)
  have he (p : Test V) : (∑ i, ∑ j, pair x y u i j * G i p j) = D p := by
    rw [sum_pair x y u (fun i j => G i p j)]
    unfold u D signal center
    rw [vec_test,vec_test]
  have hm := pair_error H a b x y u
  rw [model_size a b hxy u (vec_equal hx hy),hG (pair x y u)] at hm
  simp_rw [he] at hm
  simp_rw [uniform_cube]
  rw [← mul_sum,le_inv_mul_iff₀ (pow_pos hn' 3)]
  change n^3*(t*θ/100) ≤ ∑ p, D p^2
  change row H a b u x ≤ n^3*(t*θ)/1000 at hex
  change row H a b u y ≤ n^3*(t*θ)/1000 at hey
  linarith only [hl',hm,hex,hey,mul_nonneg (pow_nonneg hn'.le 3)
    (mul_nonneg (zero_le_one.trans ht) hθ)]

end
end Hexagon.Observe

end

-- HexOrderCycleBand.lean
section

/-! # Counting one group of cycle lengths

Take the prime interval [r, exp(log n/(8r))]. The cofactor multiplicity
2r is paid for by the factor 1/r from the lower endpoint. -/
namespace HexOrder
open Real Finset

theorem band_size {n r : ℕ} {U : Finset ℕ} {W : ℝ}
    (hL : 100 ≤ log n) (hw : exp (log n/2) ≤ W) (hr : 2 ≤ r)
    (hu : ∀ d ∈ U, 1 ≤ d ∧ (d:ℝ) ≤ W/r)
    (hc : Sieve.Cap U (2*r) (exp (log n/(8*r)))) :
    (U.card:ℝ)*log n ≤ 46080*W*log (4*r) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hwp : 0 < W := lt_of_lt_of_le (exp_pos _) hw
  have hl : 1/2 ≤ log (4*r) :=
    (show (1:ℝ)/2 ≤ log 2 by simpa using Sieve.half_log (by decide : 2 ≤ (2:ℕ))).trans
      (log_le_log (by norm_num) (by linarith))
  let y := exp (log n/(8*r))
  have he : log y = log n/(8*r) := log_exp _
  by_cases hy : 2 ≤ y
  · have hx : y*y ≤ W/r := by
      have h₂ : 1/2 ≤ log y :=
        (show (1:ℝ)/2 ≤ log 2 by simpa using Sieve.half_log (by decide : 2 ≤ (2:ℕ))).trans
          (log_le_log (by norm_num) hy)
      rw [he,le_div_iff₀ (by positivity)] at h₂
      have hr₁ : (r:ℝ) ≤ exp (log n/4) :=
        le_trans (by linarith only [h₂]) (add_one_le_exp _)
      have hr₂ : y*y ≤ exp (log n/4) := by
        unfold y
        rw [← exp_add,exp_le_exp,← two_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith only [hL,mul_le_mul_of_nonneg_left hr' (by linarith only [hL] : 0 ≤ log n)]
      rw [le_div_iff₀ hp]
      exact (mul_le_mul hr₂ hr₁ hp.le (exp_pos _).le).trans (by
        rw [← exp_add,show log n/4+log n/4 = log n/2 by ring]
        exact hw)
    have hs := Sieve.sieve_cap hy hr' hx hu hc
    rw [he,Nat.cast_mul,Nat.cast_ofNat] at hs
    have hh := log_le_log (by positivity : (0:ℝ) < 2*r) (by linarith : (2:ℝ)*r ≤ 4*r)
    have hh' := hs.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 640*(W/r))) _)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh'
    refine hh'.trans_eq ?_
    field_simp
    ring
  · have hb : log n ≤ 8*r := by
      have h := (log_le_log (by unfold y; positivity : 0 < y) (lt_of_not_ge hy).le).trans
        (log_le_sub_one_of_pos (by norm_num))
      rw [he,div_le_iff₀ (by positivity)] at h
      linarith only [h]
    have hsub : U ⊆ Icc 1 ⌊W/r⌋₊ := fun d hd =>
      mem_Icc.mpr ⟨(hu d hd).1,Nat.le_floor (hu d hd).2⟩
    have hcard : U.card ≤ ⌊W/r⌋₊ :=
      (card_le_card hsub).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])
    have h₁ : (U.card:ℝ) ≤ W/r := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    refine (mul_le_mul h₁ hb (by linarith only [hL]) (by positivity)).trans ?_
    rw [mul_comm (8:ℝ) (r:ℝ),← mul_assoc,div_mul_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_left hl hwp.le,hwp]

end HexOrder

end
