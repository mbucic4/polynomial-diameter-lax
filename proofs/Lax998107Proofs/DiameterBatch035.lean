import Lax998107Proofs.DiameterBatch032
import Lax998107Proofs.DiameterBatch030
import Lax998107Proofs.DiameterBatch022
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lax998107Proofs.DiameterBatch027
import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch034
import Lax998107Proofs.DiameterBatch029

namespace Lax998107Proofs

-- HexRadius.lean
section

/-! # Cost of the shorter schedule and its final ball -/
namespace Hexagon
open Real
noncomputable section
variable {n R : ℕ} {A B C : ℝ}

theorem schedule_cost (hL : 100000000 ≤ log n) (hB : 10^17 ≤ B) :
    ((n^1000000000000)^2000)^(stages (log n)+1) ≤ ⌊budget n B⌋₊ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr
    ((by decide : 0 < 100000000).trans_le (Five.n_of_log _ hL))
  have hl : 0 < log n := by linarith only [hL]
  have hg := gain_large hL
  have hs : ((stages (log n)+1:ℕ):ℝ) ≤ 6*gain n := by
    rw [Nat.cast_succ]
    change (⌈4*gain n⌉₊:ℝ) + 1 ≤ _
    linarith only [hg,Nat.ceil_lt_add_one (by linarith only [hg] : 0 ≤ 4*gain n)]
  apply Nat.le_floor
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,budget,← log_le_iff_le_exp (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  have hp : 0 ≤ gain n := zero_le_one.trans hg
  linarith only [mul_le_mul_of_nonneg_right hs hl.le,
    mul_le_mul_of_nonneg_right hB (mul_nonneg hl.le hp),mul_nonneg hl.le hp]

theorem at_cost (hL : 100000000 ≤ log n) (hR : R ≤ ⌊budget n B⌋₊)
    (hc : B ≤ C) : R ≤ ⌊budget n C⌋₊ := by
  apply hR.trans
  apply Nat.floor_mono
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by linarith only [hL]))
    (zero_le_one.trans (gain_large hL)))

theorem cost_mul {Q : ℕ} (hR : R ≤ ⌊budget n B⌋₊) (hQ : Q ≤ ⌊budget n A⌋₊) :
    R*Q ≤ ⌊budget n (B+A)⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul,budget,add_mul,add_mul,Real.exp_add]
  exact mul_le_mul ((Nat.cast_le.mpr hR).trans (Nat.floor_le (exp_pos _).le))
    ((Nat.cast_le.mpr hQ).trans (Nat.floor_le (exp_pos _).le))
    (Nat.cast_nonneg _) (exp_pos _).le

theorem cost_power (hR : R ≤ ⌊budget n B⌋₊) (k : ℕ) :
    R^k ≤ ⌊budget n (k*B)⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow,budget,mul_assoc,mul_assoc,Real.exp_nat_mul,← mul_assoc B]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr hR).trans (Nat.floor_le (exp_pos _).le)) _

theorem cost_reach (hR : R ≤ ⌊budget n B⌋₊) (A : ℝ) :
    reach n R A ≤ ⌊budget n (B+A)⌋₊ := by
  apply Nat.floor_mono
  rw [budget,budget,add_mul,add_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hR).trans (Nat.floor_le (exp_pos _).le)) (exp_pos _).le

theorem log_time {T : ℕ} {H : ℝ} (hL : 100000000 ≤ log n)
    (hB : (⌈2000*H⌉₊:ℝ) ≤ B) (hT : T = ⌊budget n B⌋₊) :
    2000*H*log n ≤ log T := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr
    ((by decide : 0 < 100000000).trans_le (Five.n_of_log _ hL))
  have ht := (power_cost hL hB).trans_eq hT.symm
  have hc : (n:ℝ)^⌈2000*H⌉₊ ≤ T := by exact_mod_cast ht
  have he := log_le_log (pow_pos hn _) hc
  rw [log_pow] at he
  exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith only [hL] : 0 ≤ log n)).trans he

end
end Hexagon


end

-- HexRotationPower.lean
section

/-! # A small positive power near the identity

The powers of an isometry have operator norm at most one. In the
subspace supplied by Cayley–Hamilton, at most 41^d such operators
can be pairwise separated by 1/20. -/
namespace HexRotation
open Module Finset RotationWord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma gap_sub (U : Rot E) {i j : ℕ} (hi : i ≤ j) :
    gap (U^j) (U^i) = gap (U^(j-i)) 1 := by
  rw [← gap_right (U^(j-i)) 1 (U^i),one_mul,← pow_add,Nat.sub_add_cancel hi]

variable [FiniteDimensional ℝ E]

theorem short_power (U : Rot E) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 41 ^ finrank ℝ E ∧ gap (U^m) 1 < 1/20 := by
  obtain ⟨L,hd,hp⟩ := rotation_subspace U
  let N := 41 ^ finrank ℝ E
  let f (i : ℕ) : L := ⟨op (U^i),hp i⟩
  have hb (i : ℕ) : ‖f i‖ ≤ 1 := by
    change ‖op (U^i)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(U^i) x‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
  by_contra! h
  have sep (i j : ℕ) (hj : j ∈ range (N+1)) (hij : i < j) :
      1/20 ≤ ‖f j - f i‖ := by
    change 1/20 ≤ gap (U^j) (U^i)
    rw [gap_sub U hij.le]
    have hj' := mem_range.mp hj
    exact h (j-i) (by omega) (show j-i ≤ N by omega)
  have hs (i : ℕ) (hi : i ∈ range (N+1)) (j : ℕ) (hj : j ∈ range (N+1))
      (hij : i ≠ j) : 1/20 ≤ ‖f i - f j‖ := by
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · change 1/20 ≤ gap (U^i) (U^j)
      rw [gap_symm]
      exact sep i j hj hlt
    · exact sep j i hi hlt
  have hc := Rotation.pack_centers (range (N+1)) f (fun i _ => hb i) hs
  rw [card_range] at hc
  exact (Nat.not_succ_le_self N) (hc.trans (Nat.pow_le_pow_right (by decide) hd))

/-- Formulation in terms of the usual operator norm, valid also in dimension zero. -/
theorem operator_power (U : E ≃ₗᵢ[ℝ] E) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 41 ^ finrank ℝ E ∧
      ‖(U^m).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < 1/20 := by
  obtain ⟨m,hm,hu,h⟩ := short_power U
  exact ⟨m,hm,hu,h⟩

end HexRotation

end

-- HexRotationWords.lean
section

/-! # Condition (41) implies (40) in the prescribed dimension

The same implication holds with any error bound. Only the rotation
of a repeated word is used, so no hypothesis on the translation law
or on the distribution of the letters is needed. -/
namespace HexRotation
open Real Module RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M δ : ℝ}

lemma power_budget {d : ℕ} (hM : 0 < M) (hd : (d : ℝ)*log 41 ≤ log M) :
    ((41^d : ℕ) : ℝ) ≤ M := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (log_le_log_iff (by positivity) hM).mp
  rw [log_pow]
  exact hd

theorem forty_of_forty_one (U : List J → Rot E) (β : List J → E)
    (hrep : ∀ (w : List J) (m : ℕ), U (repeatWord w m) = U w ^ m)
    (hM : 0 < M) (hd : (finrank ℝ E : ℝ)*log 41 ≤ log M)
    (h41 : ∀ w : List J, (w.length : ℝ) ≤ M^30000 → gap (U w) 1 ≤ 1/10 →
      gap (U w) 1 + ‖β w‖ ≤ δ)
    (w : List J) (hw : (w.length : ℝ) ≤ M^100) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ M ∧
      gap (U (repeatWord w m)) 1 + ‖β (repeatWord w m)‖ ≤ δ := by
  obtain ⟨m,hm,hk,hg⟩ := short_power (U w)
  have hu : (m : ℝ) ≤ M := (Nat.cast_le.mpr hk).trans (power_budget hM hd)
  have hv : 1 ≤ M := (show (1 : ℝ) ≤ m by exact_mod_cast hm).trans hu
  have hl : ((repeatWord w m).length : ℝ) ≤ M^101 := by
    rw [repeat_length,Nat.cast_mul,pow_succ M 100]
    exact mul_le_mul hw hu (Nat.cast_nonneg _) (pow_nonneg hM.le _)
  refine ⟨m,hm,hu,h41 _ (hl.trans (pow_le_pow_right₀ hv (by decide : 101 ≤ 30000))) ?_⟩
  rw [hrep]
  exact hg.le.trans (by norm_num)

/-- The version for the affine action of a symmetric alphabet.
The scale condition may use any dimension upper bound D. -/
theorem action_forty (A : Action J E) {D A₀ : ℝ}
    (hM : 0 < M) (hD : (finrank ℝ E : ℝ) ≤ D) (hA : 40 ≤ A₀) (hd : A₀*D ≤ log M)
    (h41 : ∀ w : List J, (w.length : ℝ) ≤ M^30000 → gap (A.rot w) 1 ≤ 1/10 →
      gap (A.rot w) 1 + ‖A.shift w‖ ≤ δ)
    (w : List J) (hw : (w.length : ℝ) ≤ M^100) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ M ∧
      gap (A.rot (repeatWord w m)) 1 + ‖A.shift (repeatWord w m)‖ ≤ δ := by
  have hc : log 41 ≤ A₀ := calc
    log 41 ≤ 41 - 1 := log_le_sub_one_of_pos (by norm_num)
    _ ≤ 40 := by norm_num
    _ ≤ A₀ := hA
  have hl : (finrank ℝ E : ℝ)*log 41 ≤ log M := calc
    _ = log 41 * finrank ℝ E := mul_comm _ _
    _ ≤ A₀ * D := mul_le_mul hc hD (Nat.cast_nonneg _) (by linarith only [hA])
    _ ≤ log M := hd
  exact forty_of_forty_one A.rot A.shift (repeat_eval A.letter) hM hl h41 w hw

end HexRotation

end

-- HexSymGraph.lean
section

/-! # Reducing the diameter of the symmetric group to the alternating group

Both Cayley graphs are undirected. The generating sets need not be
symmetric. The comparison of graph diameters is independent of the
growth rate used for the alternating group. -/
namespace HexSym
open SimpleGraph Equiv
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

private theorem symm_graph {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    mulCayley (↑(S ∪ S⁻¹) : Set G) = mulCayley (S : Set G) := by
  rw [Finset.coe_union,Finset.coe_inv,mulCayley_union,mulCayley_inv,sup_idem]

private theorem connected {G : Type*} [Group G] [Finite G] (A : Set G)
    (hA : Subgroup.closure A = ⊤) : (mulCayley A).Connected := by
  classical
  let _ := Fintype.ofFinite G
  have hg := (Diameter.closure_symmetric A.toFinset).trans
    (show Subgroup.closure (↑A.toFinset : Set G) = ⊤ by rwa [Set.coe_toFinset])
  have hc := GroupGrowth.cayley_connected (Diameter.symmetric A.toFinset) hg
  rwa [symm_graph,Set.coe_toFinset] at hc

/-- The new generators seen in the alternating subgroup. -/
def evenSet (S : Finset (Perm V)) : Set (alternatingGroup V) :=
  {a | a.val ∈ evenLetters S}

theorem evenSet_closure (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    Subgroup.closure (evenSet S) = ⊤ := by
  have he : (alternatingGroup V).subtype '' evenSet S = (evenLetters S : Set (Perm V)) := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hg
      exact ⟨⟨g,(mem_evenLetters.mp hg).2⟩,hg,rfl⟩
  apply top_unique
  rw [← Subgroup.map_subtype_le_map_subtype (G' := alternatingGroup V),
    ← MonoidHom.range_eq_map,Subgroup.range_subtype,MonoidHom.map_closure,he,generate hS]

/-- The final inequality of Section 16, with the two diameters in ℕ. -/
theorem diameter_reduction (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    (mulCayley (S : Set (Perm V))).diam ≤ 3*(mulCayley (evenSet S)).diam + 1 := by
  have ha : (WordBall.cayleyGraph (evenLetters S)).Connected :=
    connected _ (evenSet_closure hS)
  have hw := (WordBall.cayleyGraph_coverage_iff (generate hS)).mpr ⟨ha,le_rfl⟩
  have hc := reduce_words hS hw
  have hg := (Diameter.closure_symmetric S).trans hS
  rw [← symm_graph S,← GroupGrowth.diameter_eq_cayley_diam (Diameter.symmetric S) hg,
    GroupGrowth.diameter_le_iff (Diameter.symmetric S) hg]
  exact fun x => GroupGrowth.mem_words.mpr (WordBall.mem_ball.mp (hc x))

/-- Uniform reduction for any given real upper bound. -/
theorem reduce_graph_bound {S : Set (Perm V)} {B : ℝ} (hS : Subgroup.closure S = ⊤)
    (hA : ∀ A : Set (alternatingGroup V), Subgroup.closure A = ⊤ →
      ((mulCayley A).diam : ℝ) ≤ B) :
    (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤ 3*B+1 := by
  classical
  have hg : Subgroup.closure (↑S.toFinset : Set (Perm V)) = ⊤ := by rwa [Set.coe_toFinset]
  have hd := diameter_reduction hg
  have hb := hA _ (evenSet_closure hg)
  rw [Set.coe_toFinset] at hd
  refine ⟨connected _ hS,(Nat.cast_le (α := ℝ) |>.mpr hd).trans ?_⟩
  push_cast
  linarith only [hb]

theorem reduce_graph {S : Set (Perm V)} {B : ℝ} (hS : Subgroup.closure S = ⊤)
    (hA : ∀ A : Set (alternatingGroup V), Subgroup.closure A = ⊤ →
      (mulCayley A).Connected ∧ ((mulCayley A).diam : ℝ) ≤ B) :
    (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤ 3*B+1 :=
  reduce_graph_bound hS (fun A h => (hA A h).2)

end HexSym

end

-- HexFactorArray.lean
section

/-! # Arrays and their associated linear maps

The first index labels input coordinates. With this convention
the squared Hilbert–Schmidt norm is a sum over the first index
and then over the second. -/
namespace Hexagon.Factor
open Finset LowDegree
open scoped RealInnerProductSpace
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

abbrev unitVec (I : Type) [Fintype I] := EuclideanSpace.basisFun I ℝ
def asMap (A : I → J → ℝ) : Rows I →ₗ[ℝ] Rows J where
  toFun u := WithLp.toLp 2 (fun j => ∑ i, u i * A i j)
  map_add' u v := by
    ext j
    change (∑ i, (u i+v i)*A i j) = (∑ i, u i*A i j) + ∑ i, v i*A i j
    simp only [add_mul,sum_add_distrib]
  map_smul' c u := by
    ext j
    change (∑ i, c*u i*A i j) = c*∑ i, u i*A i j
    simp only [mul_assoc,mul_sum]

omit [Fintype J] in
lemma as_apply (A : I → J → ℝ) (u : Rows I) (j : J) :
    asMap A u j = ∑ i, u i*A i j := rfl

def entries (T : Rows I →ₗ[ℝ] Rows J) (i : I) (j : J) : ℝ := T (unitVec I i) j

omit [Fintype J] in
lemma entries_map (A : I → J → ℝ) : entries (asMap A) = A := by
  classical
  funext i j
  simp only [entries,as_apply,unitVec,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  simp [ite_mul]

omit [Fintype J] in
lemma map_entries (T : Rows I →ₗ[ℝ] Rows J) : asMap (entries T) = T := by
  apply (unitVec I).toBasis.ext
  intro i
  ext j
  exact congrFun (congrFun (entries_map (entries T)) i) j

lemma rows_sq (x : Rows I) : ‖x‖^2 = ∑ i, x i^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

lemma mass_eq (T : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) T =
    ∑ i, ∑ j, entries T i j^2 := by
  simp only [mass,rows_sq,entries]

lemma distance (T S : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) (T-S) =
    ∑ i, ∑ j, (entries T i j-entries S i j)^2 := by
  rw [mass_eq]
  rfl

lemma symm_cross {A : I → I → ℝ} (h : ∀ i j, A i j = A j i) (u : Rows I) (j : I) :
    asMap A u j = ∑ i, A j i*u i := by
  rw [as_apply]
  exact sum_congr rfl fun i _ => by rw [mul_comm,h i j]

end
end Hexagon.Factor



end

-- HexFactorLip.lean
section

/-! # Lipschitz estimate for the positive part

In a pair of singular bases, the two mixed entries of T − S control
one entry of |T| − |S|. The two contractions in the polar
factorizations let us sum this inequality directly. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {I : Type} [Fintype I] {T S : E →ₗ[ℝ] F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma cross (A : Data T) (B : Data S) (i j : Idx E) :
    ⟪A.e i,(A.H-B.H) (B.e j)⟫^2 ≤
      ⟪A.lift (A.e i),(T-S) (B.e j)⟫^2 + ⟪B.lift (B.e j),(T-S) (A.e i)⟫^2 := by
  have h₁ : ⟪A.e i,(A.H-B.H) (B.e j)⟫ =
      A.s i * ⟪A.e i,B.e j⟫ - B.s j * ⟪A.e i,B.e j⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,B.eigen,real_inner_smul_right,Data.H,diag_entry]
  have h₂ : ⟪A.lift (A.e i),(T-S) (B.e j)⟫ =
      A.s i * ⟪A.e i,B.e j⟫ - B.s j * ⟪A.lift (A.e i),B.lift (B.e j)⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,A.entry,B.factor,real_inner_smul_right]
  have h₃ : ⟪B.lift (B.e j),(T-S) (A.e i)⟫ =
      A.s i * ⟪A.lift (A.e i),B.lift (B.e j)⟫ - B.s j * ⟪A.e i,B.e j⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,B.entry,A.factor,real_inner_smul_right,
      real_inner_comm (A.lift (A.e i)),real_inner_comm (A.e i)]
  rw [h₁,h₂,h₃]
  exact scalar _ _ _ _ (A.pos _) (B.pos _)

theorem lipschitz (e : OrthonormalBasis I ℝ E) (A : Data T) (B : Data S) :
    mass e (A.H-B.H) ≤ 2*mass e (T-S) := by
  have h := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ => cross A B i j
  simp only [A.e.sum_sq_inner_right,sum_add_distrib] at h
  have h₁ := sum_le_sum (s:=univ) fun j _ =>
    frame_bound A.e A.contract ((T-S) (B.e j))
  have h₂ := sum_le_sum (s:=univ) fun i _ =>
    frame_bound B.e B.contract ((T-S) (A.e i))
  rw [sum_comm] at h₂
  rw [same_mass e B.e,two_mul]
  exact h.trans (add_le_add (h₁.trans_eq (same_mass B.e e _))
    (h₂.trans_eq (same_mass A.e e _)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem approximation (e : OrthonormalBasis I ℝ E) (A : Data T) (M : E →ₗ[ℝ] E) :
    mass e (T-A.lift.comp M) ≤ mass e (A.H-M) := by
  refine sum_le_sum fun i _ => ?_
  rw [LinearMap.sub_apply,LinearMap.comp_apply,← A.preimage,← map_sub,LinearMap.sub_apply]
  exact A.contract _

end
end Hexagon.Factor



end

-- HexFactorRename.lean
section

/-! # Equivariance of the positive square root

Conjugate a singular basis, then apply the Lipschitz estimate at
distance zero. Eigenvectors can be chosen independently. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {T S : E →ₗ[ℝ] F}

def Data.shift (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) : Data S where
  e := A.e.map e.symm
  s := A.s
  pos := A.pos
  gram i x := by
    rw [← f.inner_map_map,← he,← he,OrthonormalBasis.map_apply,e.apply_symm_apply,A.gram,
      ← e.inner_map_map (e.symm (A.e i)) x,e.apply_symm_apply]

lemma Data.shift_H (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) (x : E) :
    e ((A.shift e f he).H x) = A.H (e x) := by
  apply Polar.coordinates A.e
  intro i
  have hh (y : E) : ⟪A.e i,e y⟫ = ⟪(A.shift e f he).e i,y⟫ := by
    change _ = ⟪e.symm (A.e i),y⟫
    rw [← e.inner_map_map (e.symm (A.e i)) y,e.apply_symm_apply]
  rw [hh,Data.H,diag_entry,Data.H,diag_entry,hh]
  rfl

variable {I J : Type} [Fintype I] [Fintype J]

def rename (e : Equiv.Perm I) := (unitVec I).equiv (unitVec I) e

lemma rename_one (e : Equiv.Perm I) (i : I) : rename e (unitVec I i) = unitVec I (e i) :=
  (unitVec I).equiv_apply_basis (unitVec I) e i

lemma rename_get (e : Equiv.Perm I) (i : I) (x : LowDegree.Rows I) :
    rename e x (e i) = x i := by
  have h := (rename e).inner_map_map (unitVec I i) x
  rw [rename_one] at h
  simpa only [unitVec,EuclideanSpace.basisFun_inner] using h

lemma reindex (A : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) (x : LowDegree.Rows I) :
    asMap A (rename e x) =
      rename f (asMap (fun i j => A (e i) (f j)) x) := by
  ext j
  obtain ⟨b,rfl⟩ := f.surjective j
  rw [rename_get,as_apply,as_apply,← Equiv.sum_comp e (fun i => rename e x i*A i (f b))]
  exact sum_congr rfl fun i _ => by rw [rename_get]

theorem after_rename (A B : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) :
    ∑ i, ∑ j, (entries (make (asMap A)).H i j-entries (make (asMap B)).H (e i) (e j))^2 ≤
      2*∑ i, ∑ j, (A i j-B (e i) (f j))^2 := by
  let C := make (asMap B)
  let D := C.shift (rename e) (rename f) (reindex B e f)
  have he (i j : I) : entries D.H i j = entries C.H (e i) (e j) := by
    rw [entries,← rename_get e j]
    unfold D
    rw [Data.shift_H,rename_one]
    rfl
  have h := lipschitz (unitVec I) (make (asMap A)) D
  rw [distance,distance,entries_map,entries_map] at h
  simp only [he] at h
  exact h

end
end Hexagon.Factor



end

-- HexLast.lean
section

/-! # Proposition 5 after the single-step alternative

The general estimate needs only nine-transitivity for the final reduction
of support. Specialization to `δ = 1 / log (log n)` gives the last range
used in Proposition 6.
-/
namespace Hexagon.Last
open Real WordBall Equiv Diameter

variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {W : ℕ} {δ c : ℝ}

theorem of_gain_exp (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Sixteen.Nine S)
    (hn : 10^16 ≤ Fintype.card V) (hw : 1 ≤ W) (hc : 0 < c)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hT : (Fintype.card V:ℝ)^δ ≤ exponent S W) (hg : GainExp S W δ c) :
    Covers S ⌊(W:ℝ)*exp (cost c*log (Fintype.card V)*log (1/δ))⌋₊ := by
  have hn' : (9:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (by omega : 9 ≤ Fintype.card V)
  have hL : 1 ≤ log (Fintype.card V) :=
    (le_log_iff_exp_le (by linarith only [hn'])).mpr
      (by linarith only [hn',exp_one_lt_three])
  obtain ⟨j,hj,a,ha,hne,hsize⟩ :=
    find_small (by omega) hc hd (by linarith only [hd']) hT hg
  exact Covers.mono
    (proposition_three hs h9 hn (12*(19^j*W)) (show 0 < 12*(19^j*W) by positivity) a ha hne hsize)
    (radius W hL hd hd' hj)

/-- The input is the cardinality alternative in the text. Its numerical
iteration works throughout `0 < δ ≤ 1/2`. -/
theorem of_gain (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Sixteen.Nine S)
    (hn : 10^16 ≤ Fintype.card V) (hw : 1 ≤ W) (hc : 0 < c)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hT : (Fintype.card V:ℝ)^δ ≤ exponent S W) (hg : Gain S W δ c) :
    Covers S ⌊(W:ℝ)*exp (cost c*log (Fintype.card V)*log (1/δ))⌋₊ :=
  of_gain_exp hs h9 hn hw hc hd hd' hT (hg.toExp (by omega))

/-- The exact scale `T* = exp (L / log L)` used to end the second range. -/
theorem at_threshold (h : Ready S) (hw : 1 ≤ W) (hc : 0 < c)
    (hT : exp (log (Fintype.card V) / log (log (Fintype.card V))) ≤ exponent S W)
    (hg : GainExp S W (1/log (log (Fintype.card V))) c) :
    Covers S ⌊(W:ℝ)*exp (cost c*log (Fintype.card V)*log (log (log (Fintype.card V))))⌋₊ := by
  let n := Fintype.card V
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.degree)
  have hL : 100000000 ≤ log n := h.large
  have ha : 2 ≤ log (log n) := by
    apply (le_log_iff_exp_le (by linarith only [hL])).mpr
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _).trans
      (by linarith only [hL])
  have ht : (n:ℝ)^(1/log (log n)) ≤ exponent S W := by
    rw [rpow_def_of_pos hn,mul_one_div]
    exact hT
  have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ha
  have hu := of_gain_exp h.symm h.nine h.degree hw hc
    (by positivity : 0 < (1:ℝ)/log (log n)) hd ht hg
  rwa [one_div_one_div] at hu

/-- Compatibility with the radius used in the overall diameter estimate. -/
theorem reach_of_gain (h : Ready S) (hw : 1 ≤ W) (hc : 0 < c)
    (hT : exp (log (Fintype.card V) / log (log (Fintype.card V))) ≤ exponent S W)
    (hg : GainExp S W (1/log (log (Fintype.card V))) c) :
    Covers S (reach (Fintype.card V) W (cost c)) := by
  have hL := h.large
  have hl : 1 < log (Fintype.card V) := by linarith only [hL]
  refine (at_threshold h hw hc hT hg).mono (Nat.floor_mono ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (cost_pos hc).le (zero_lt_one.trans hl).le)
  exact log_le_log (log_pos hl) (le_add_of_nonneg_left (by norm_num))

end Hexagon.Last

end

-- HexLastStep.lean
section

/-! # Proposition 5 from the prefix and centralizer estimates

Only when both alternatives at radii `12R` and `9R` fail do we ask for
the tuple-image bound and the lower bound (26).
-/
namespace Hexagon.Last
open Real WordBall Equiv Diameter

variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

/-- A sufficient form of the combinatorial input. The orbit count may
have any cost up to `(log n)^2` in the base-`n` logarithm. -/
def Counts (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n:ℝ)^δ ≤ exponent S R → ¬ Small S (12*R) →
    let T := exponent S R
    let η := (log T/log n)/100000000
    let k := ⌊(1-η)*T⌋₊
    ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c₀*η) →
      ∃ (M : ℕ) (b : ℝ), b ≤ (log n)^2 ∧ (n:ℝ)^((1-η)*k) ≤ M ∧
        (M:ℝ)*(M/(n.choose k:ℝ)/(n:ℝ)^b)^((1:ℝ)/100000) ≤ (ball S (19*R)).card

noncomputable def coefficient (c₀ : ℝ) : ℝ := min (c₀/100000000) (1/400000)

theorem coefficient_pos (hc : 0 < c₀) : 0 < coefficient c₀ := by
  unfold coefficient
  positivity

theorem gain_of_counts (h : Ready S) (hd : 1/log (log (Fintype.card V)) ≤ δ)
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

/-- The `δ`-dependent estimate for all scales used in Proposition 5. -/
theorem of_counts (h : Ready S) (hw : 1 ≤ W) (hc : 0 < c₀)
    (hd : 1/log (log (Fintype.card V)) ≤ δ) (hd' : δ ≤ 1/2)
    (hT : (Fintype.card V:ℝ)^δ ≤ exponent S W) (hcnt : Counts S W δ c₀) :
    Covers S ⌊(W:ℝ)*exp (cost (coefficient c₀)*log (Fintype.card V)*log (1/δ))⌋₊ := by
  have h₁ : 1 < log (Fintype.card V) := by linarith only [h.large]
  have hp := (one_div_pos.mpr (log_pos h₁)).trans_le hd
  exact of_gain_exp h.symm h.nine h.degree hw (coefficient_pos hc) hp hd' hT
    (gain_of_counts h hd hcnt)

/-- Last-range input for Proposition 6. -/
theorem reach_of_counts (h : Ready S) (hw : 1 ≤ W) (hc : 0 < c₀)
    (hT : exp (log (Fintype.card V) / log (log (Fintype.card V))) ≤ exponent S W)
    (hcnt : Counts S W (1/log (log (Fintype.card V))) c₀) :
    Covers S (reach (Fintype.card V) W (cost (coefficient c₀))) :=
  reach_of_gain h hw (coefficient_pos hc) hT (gain_of_counts h le_rfl hcnt)

end Hexagon.Last

end

-- HexObserveFinal.lean
section

/-! # Largest atom of the separated law

This is the last part of Lemma 2. The exponent constant and the errors
in the hypotheses are independent of all the probability spaces.
-/
namespace Hexagon.Observe
open Finset Equiv Law Real Four.Dist

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ}
    {U : I → Finset V} {c : I → V → Test V → V → ℝ}
    {P : I → Perm V → Fin m → V} {A : Predictor V m}

theorem Input.moments (D : Input ξ ν t θ w U c P A) (i : I)
    (hu : ((U i).card:ℝ) ≤ 2*t) :
    ξ.E (fun h => ∑ x, moment (signal (U i) (c i) h) x) ≤
      10^36*Fintype.card V*(t*θ)^2 := by
  have h (x : V) : ξ.E (fun g => moment (signal (U i) (c i) g) x) ≤
      10^36*(t*θ)^2 := by
    unfold moment
    rw [e_sum ξ univ (fun b g => uniform V b * signal (U i) (c i) g x b ^ 4)]
    have hh := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
      (fourth D.degree D.strong D.scale D.lower _ hu _ (D.zero i x b)
        (D.bound i x b) (D.squares i x b)) (uniform_nn b)
    rw [← sum_mul,uniform_total (lt_of_lt_of_le (by decide) D.degree),one_mul] at hh
    simp_rw [Prob.E_mul]
    exact hh
  rw [e_sum ξ univ (fun x g => moment (signal (U i) (c i) g) x)]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A universal largest-atom estimate. Only a 10⁻²⁰ relative prediction
error is needed. The lower bound on the scale is 10⁻¹². -/
theorem Input.atom (D : Input ξ ν t θ w U c P A) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  obtain ⟨i,h,hs,hfour,hprice⟩ := D.choose D.moments
  exact recover_atom (le_trans (by decide) D.degree) D.large D.separated
    (lt_of_lt_of_le (by norm_num) D.lower) (P i h) A _ D.length hs hfour hprice

theorem largest_atom :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
        {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ}
        {U : I → Finset V} {c : I → V → Test V → V → ℝ}
        {P : I → Perm V → Fin m → V} {A : Predictor V m},
        Input ξ ν t θ w U c P A →
          ∃ g, exp (-B*(log (Fintype.card V))^2) ≤ ν.w g := by
  refine ⟨10^66,by norm_num,?_⟩
  intro V I _ _ _ ξ ν t θ m w U c P A D
  exact D.atom

end Hexagon.Observe

end

-- HexObserveMatrix.lean
section

/-! # From the matrix estimates to pointwise kernels

An array has one row for each ordered pair and one column for each
triple. Rows omitted in the restricted matrix are extended by zero.
-/
namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def Operator (K : Kernel V) (θ : ℝ) : Prop :=
  ∀ u : V → V → ℝ,
    (∑ b, (∑ x, ∑ z, u x z * K x b z)^2) ≤
      16*(Fintype.card V:ℝ)^3*θ*(∑ x, ∑ z, u x z ^ 2)

omit [DecidableEq V] in
lemma uniform_cube (b : Test V) : uniform V b = ((Fintype.card V:ℝ)^3)⁻¹ := by
  simp [uniform,Test]

theorem Operator.control {K : Kernel V} {θ : ℝ} (hk : Operator K θ)
    (hn : 0 < Fintype.card V) : Control K θ := by
  intro d
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have h (x : V) :
      (∑ b, (∑ z, d z * K x b z)^2) ≤ 16*n^3*θ*(∑ z, d z ^ 2) := by
    let u (y z : V) := if y = x then d z else 0
    have he (b : Test V) : (∑ y, ∑ z, u y z * K y b z) = ∑ z, d z * K x b z := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u,hy]
      · simp
    have hf : (∑ y, ∑ z, u y z ^ 2) = ∑ z, d z ^ 2 := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u,hy]
      · simp
    simpa only [he,hf] using hk u
  simp_rw [uniform_cube]
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => h x)
    (inv_nonneg.mpr (pow_nonneg hn'.le 3))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change (n^3)⁻¹ * (n * (16*n^3*θ*∑ z, d z^2)) = 16*n*θ*∑ z, d z^2
  field_simp

def mean (f : V → ℝ) := (Fintype.card V:ℝ)⁻¹ * ∑ z, f z

def center (G : Kernel V) : Kernel V :=
  fun x b z => G x b z - mean (G x b)

omit [DecidableEq V] in
lemma sum_center (G : Kernel V) (x : V) (b : Test V) : ∑ z, center G x b z = 0 := by
  have hp : (Fintype.card V:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)).ne'
  unfold center mean
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel_left₀ hp,sub_self]

omit [DecidableEq V] in
lemma center_bound {G : Kernel V} (hg : ∀ x b z, |G x b z| ≤ 1)
    (x : V) (b : Test V) (z : V) : |center G x b z| ≤ 2 := by
  have hp : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hm : |mean (G x b)| ≤ 1 := by
    unfold mean
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (s := univ) fun t _ => hg x b t).trans_eq (by simp)
  exact (abs_sub _ _).trans (by linarith only [hg x b z,hm])

omit [DecidableEq V] in
lemma center_contraction (G : Kernel V) (x : V) (b : Test V)
    (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (∑ z, (center G x b z - f z)^2) ≤ ∑ z, (G x b z - f z)^2 := by
  let a := mean (G x b)
  let d z := center G x b z - f z
  have hz : ∑ z, d z = 0 := by unfold d; rw [sum_sub_distrib,sum_center,hf,sub_zero]
  have he (z : V) : (G x b z - f z)^2 = d z^2 + 2*a*d z + a^2 := by
    unfold d center a
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,hz,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq V] in
lemma center_squares (G : Kernel V) (x : V) (b : Test V) :
    (∑ z, center G x b z ^ 2) ≤ ∑ z, G x b z ^ 2 := by
  simpa only [sub_zero] using center_contraction G x b (fun _ => 0) (by simp)

end
end Hexagon.Observe

end

-- HexObservePrediction.lean
section

/-! # The prediction estimate for a fixed prefix

The first error is a sample of a centered matrix discrepancy. The
second error is a change in the encoded set, so the operator estimate
applies. The prefix need not be random at this stage.
-/
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] {θ : ℝ}
    {ξ ν : Prob V}

def discrepancy (c K : Kernel V) (g : Perm V) :=
  ∑ b, uniform V b * ∑ x, ∑ z, (c x b z - K (g x) (g ∘ b) (g z))^2

def sampled (c K : Kernel V) (g : Perm V) (U : Finset V) (h : Perm V) :=
  ∑ b, uniform V b * ∑ x, (∑ z ∈ U, (c x b (h z) - K (g x) (g ∘ b) (g (h z))))^2

def Centered (c : Kernel V) : Prop := ∀ x b, ∑ z, c x b z = 0

theorem sampled_bound (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    {c K : Kernel V} (hc : Centered c) (hk : Centered K) (g : Perm V) (U : Finset V) :
    ξ.E (sampled c K g U) ≤ (2*U.card/(Fintype.card V:ℝ))*discrepancy c K g := by
  let d (b : Test V) (x z : V) := c x b z - K (g x) (g ∘ b) (g z)
  have hd (b : Test V) (x : V) : ∑ z, d b x z = 0 := by
    unfold d
    rw [sum_sub_distrib,Equiv.sum_comp g (K (g x) (g ∘ b)),hc,hk,sub_self]
  let a := 2*U.card/(Fintype.card V:ℝ)
  let f (b : Test V) (x : V) (h : Perm V) := (∑ z ∈ U, d b x (h z))^2
  change ξ.E (fun h => ∑ b, uniform V b * ∑ x, f b x h) ≤
    a * ∑ b, uniform V b * ∑ x, ∑ z, d b x z ^ 2
  rw [avg_weights _ _ (fun b h => ∑ x, f b x h),mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm a,e_sum ξ univ (f b)]
  apply mul_le_mul_of_nonneg_left _ (uniform_nn b)
  rw [mul_sum]
  exact sum_le_sum fun x _ => second hn hξ U (d b x) (hd b x)

lemma price_fixed (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I) (h : Perm V)
    (hk : ∀ Y, Control (K Y) θ) :
    price ν (pack S X i h) (predict S K) (signal (S.U i) c h) ≤
      2*ν.E (fun g => sampled c (K (g ∘ X)) g (S.U i) h) +
        32*Fintype.card V*θ*ν.E (fun g => setChange (S.U i) (S.W (move S h i) g) (g*h)) := by
  let U := S.U i
  let W (g : Perm V) := S.W (move S h i) g
  let err (g : Perm V) (x : V) (b : Test V) :=
    (signal U c h x b - predict S K (g ∘ pack S X i h) (g x) (g ∘ b))^2
  unfold price error
  rw [← avg_weights ν (uniform V) (fun b g => ∑ x, err g x b),
    ← ν.E_mul,← ν.E_mul,← avg_add]
  refine e_mono ν fun g => ?_
  let M := K (g ∘ X)
  let D (x : V) (b : Test V) :=
    ∑ z ∈ U, (c x b (h z) - M (g x) (g ∘ b) (g (h z)))
  let T (x : V) (b : Test V) :=
    (∑ z ∈ U, M (g x) (g ∘ b) ((g*h) z)) - ∑ z ∈ W g, M (g x) (g ∘ b) z
  have h₁ (x : V) (b : Test V) : err g x b ≤ 2*D x b ^ 2 + 2*T x b ^ 2 := by
    have he : err g x b = (D x b + T x b)^2 := by
      unfold err D T M U W signal
      rw [predict_image,sum_sub_distrib]
      simp only [Perm.mul_apply]
      ring
    rw [he]
    linarith only [sq_nonneg (D x b - T x b)]
  have h₂ : (∑ b, uniform V b * ∑ x, T x b ^ 2) ≤
      16*Fintype.card V*θ*setChange U (W g) (g*h) :=
    (hk (g ∘ X)).change g (g*h) U (W g)
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun x _ => h₁ x b) (uniform_nn b)).trans ?_
  simp_rw [sum_add_distrib,← mul_sum,mul_add]
  change _ ≤ 2 * (∑ b, uniform V b * ∑ x, D x b ^ 2) +
    32*Fintype.card V*θ*setChange U (W g) (g*h)
  have h₃ (f : V → Test V → ℝ) :
      ∑ b, uniform V b * (2 * ∑ x, f x b^2) = 2 * ∑ b, uniform V b * ∑ x, f x b^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sum_add_distrib,h₃ D,h₃ T]
  linarith only [h₂]

theorem price_average (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ) :
    ξ.E (fun h => price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
      (4*(S.U i).card/(Fintype.card V:ℝ)) *
          ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32*Fintype.card V*θ*combined S ξ ν i := by
  refine (e_mono ξ (fun h => price_fixed (ν := ν) S K c X i h hK)).trans ?_
  rw [avg_add,ξ.E_mul,ξ.E_mul,
    avg_swap ξ ν (fun h g => sampled c (K (g ∘ X)) g (S.U i) h)]
  refine add_le_add ?_ le_rfl
  have hx := e_mono ν (fun g => sampled_bound hn hξ hc (hk (g ∘ X)) g (S.U i))
  rw [ν.E_mul] at hx
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end Hexagon.Observe

end

-- HexOrderCorrelations.lean
section

/-! # Comparing two exponents in a short interval

Coincident images under distinct powers are fixed points of a
difference power. There is no need to average around complete cycles.
-/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {ε : ℝ} {w : Perm X → ℝ} {u v : X} {a : Perm X} {k m : ℕ}

omit [Fintype X] [DecidableEq X] in
lemma pow_at (h : a u = u) (j : ℕ) : (a^j) u = u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Perm.mul_apply,h,ih]

lemma pow_rest (hu : a u = u) (hv : a v = v) (j : ℕ) {z : X}
    (hz : z ∈ rest u v) : (a^j) z ∈ rest u v := by
  rw [in_rest] at hz ⊢
  exact ⟨fun h => hz.1 ((a^j).injective (h.trans (pow_at hu j).symm)),
    fun h => hz.2 ((a^j).injective (h.trans (pow_at hv j).symm))⟩

lemma agreements (a : Perm X) (U : Finset X)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*m)
    (r s : Fin (k+1)) (h : r ≠ s) :
    (U.filter fun x => (a^r.val) x = (a^s.val) x).card ≤ k*m := by
  have lower (i j : ℕ) (hi : i < j) (hj : j ≤ k) :
      (U.filter fun x => (a^i) x = (a^j) x).card ≤ k*m := by
    refine le_trans (card_le_card ?_) ((hb (j-i) (by omega)).trans
      (Nat.mul_le_mul_right _ (by omega)))
    intro x hx
    obtain ⟨_,he⟩ := mem_filter.mp hx
    refine mem_compl.mpr (Perm.notMem_support.mpr ((a^i).injective ?_))
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hi.le,he]
  rcases lt_or_gt_of_ne h with hh|hh
  · exact lower _ _ hh (by omega)
  · have he : (U.filter fun x => (a^r.val) x = (a^s.val) x) =
        (U.filter fun x => (a^s.val) x = (a^r.val) x) := by
      ext x
      rw [mem_filter,mem_filter]
      exact and_congr_right fun _ => eq_comm
    rw [he]
    exact lower _ _ hh (by omega)

theorem Sample.corr (s : Sample U Y ε w) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hn : 1 < (Y.card:ℝ)) (hcard : U.card = Y.card)
    (ha : ∀ j : ℕ, ∀ z ∈ U, (a^j) z ∈ U)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*m)
    (f : X → ℝ) (hf : ∑ z ∈ Y, f z = 0) (r t : Fin (k+1)) :
    avg w (fun g => ∑ z ∈ U, f (g ((a^r.val) z))*f (g ((a^t.val) z))) ≤
      ((if r = t then 1 else (k:ℝ)*m/Y.card) + 2*ε) * energy Y f := by
  let D := U.filter fun z => (a^r.val) z = (a^t.val) z
  have hp := zero_lt_one.trans hn
  have hd : (D.card:ℝ) ≤ Y.card*(if r = t then 1 else (k:ℝ)*m/Y.card) := by
    by_cases h : r = t
    · rw [if_pos h,mul_one]
      exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq hcard)
    rw [if_neg h,mul_div_cancel₀ _ hp.ne']
    exact_mod_cast agreements a U hb r t h
  have hc := sum_le_sum (s:=U) fun z hz =>
    s.cov hn he he' hf (ha r.val z hz) (ha t.val z hz)
  rw [← mul_sum,← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,hcard] at hc
  apply le_of_mul_le_mul_left _ hp
  rw [avg_sum]
  refine hc.trans ?_
  rw [← mul_assoc (Y.card:ℝ) _ (energy Y f),mul_add]
  exact mul_le_mul_of_nonneg_right (add_le_add hd le_rfl) (energy_nn _ _)

end
end HexOrder

end

-- HexOrderEscape.lean
section

/-! # From escape on triples to a polynomial ball

Use a power of a = h^Q itself for the exceptional set. Every point fixed
by a has period one, while a long power of a need only be simulated on
three other points and one distinguished endpoint. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen Sixteen

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {a h : Perm X} {C B : Finset X}
    {R K W d m Q E : ℕ} {x y : X}

/-- At most three points have to be moved simultaneously. -/
def Escapes (A : Finset (Perm X)) (a : Perm X) (m : ℕ) (x : X)
    (C B : Finset X) (W : ℕ) : Prop :=
  ∀ Z : Finset X, Z.card ≤ 3 → Disjoint Z B → Disjoint Z C →
    ∃ v ∈ ball A W, v x = x ∧ v ((a^m) x) = (a^m) x ∧
      (∀ z ∈ C, v z = z) ∧ ∀ z ∈ Z, v z ∉ (a^m).support

theorem adjust (hs : ∀ g ∈ A, g⁻¹ ∈ A) (ha : a ∈ ball A W)
    (hc : C.Nonempty) (hC : ∀ z ∈ C, a z = z)
    (he : Escapes A a m x C B W)
    (T : Finset X) (ht : Disjoint T B) (hu : (T \ C).card ≤ 3) :
    ∃ b ∈ ball A (W + W*(Fintype.card X)^5 + W), b x = (a^m) x ∧ ∀ z ∈ T, b z = z := by
  obtain ⟨v,hv,vx,vy,vf,ve⟩ :=
    he (T \ C) hu (ht.mono_left sdiff_subset) sdiff_disjoint
  have hp (z : X) (hz : z ∈ C) : orderOf (a.cycleOf z) = 1 := by
    rw [(a.cycleOf_eq_one_iff).mpr (hC z hz),orderOf_one]
  have hdis : Disjoint (T.map v.toEmbedding) (a^m).support := by
    refine disjoint_left.mpr fun z hz => ?_
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    change v u ∉ (a^m).support
    by_cases hc' : u ∈ C
    · rw [vf u hc',Perm.notMem_support,power_fixes,hp u hc']
      exact one_dvd _
    exact ve u (mem_sdiff.mpr ⟨hu,hc'⟩)
  have ht' : (T.map v.toEmbedding \ C).card ≤ 3 := by
    have sub : T.map v.toEmbedding \ C ⊆ (T \ C).map v.toEmbedding := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h => hz' ((vf u h).symm ▸ h)⟩,rfl⟩
    exact (card_le_card sub).trans (by rwa [card_map])
  obtain ⟨b,hb,bx,bf⟩ := short_move ha m x hc hp hdis ht'
  refine ⟨v⁻¹*b*v,mul_mem (mul_mem (inv_mem hs hv) hb) hv,?_,?_⟩
  · change v.symm (b (v x)) = _
    rw [vx,bx]
    exact v.symm_apply_eq.mpr vy.symm
  · intro z hz
    change v.symm (b (v z)) = _
    rw [bf (v z) (mem_map.mpr ⟨z,hz,rfl⟩),v.symm_apply_apply]

/-- The exact output of averaging needed for the tuple argument. The
forbidden set B includes both endpoints and may omit all points of C. -/
def Prepared (A : Finset (Perm X)) (a : Perm X) (K d W : ℕ) : Prop :=
  ∀ m : ℕ, a^m ≠ 1 → 100*(a^m).support.card < Fintype.card X →
    ∃ (x : X) (C B : Finset X), (a^m) x ≠ x ∧ K ≤ C.card ∧
      (∀ z ∈ C, a z = z) ∧ Disjoint C B ∧ x ∈ B ∧ (a^m) x ∈ B ∧
      (3*B.card)^d * (Fintype.card X)^3 < (Fintype.card X - K)^d ∧
      Escapes A a m x C B W

omit [DecidableEq X] in
theorem order_after_power (hq : 0 < Q) (hu : Q ≤ (Fintype.card X)^E)
    (ho : (Fintype.card X)^(E+100) < orderOf h) :
    (Fintype.card X)^100 < orderOf (h^Q) := by
  have hh : orderOf h ∣ Q * orderOf (h^Q) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul,pow_orderOf_eq_one])
  by_contra! he
  apply ho.not_ge
  rw [pow_add]
  exact (Nat.le_of_dvd (Nat.mul_pos hq (orderOf_pos _)) hh).trans (Nat.mul_le_mul hu he)

theorem routes (hs : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hr : 1 ≤ W) (hk : 1 ≤ K)
    (ha : a ∈ ball A W) (ho : (Fintype.card X)^100 < orderOf a)
    (hp : Prepared A a K d W) :
    Routes A K (W*(Fintype.card X)^100*(4+2*d)^K) := by
  obtain ⟨m,_,hm,hm'⟩ := small_support_power a 100 (by omega) ho
  obtain ⟨x,C,B,hx,hc,hC,hd,hb,hb',hsize,he⟩ := hp m hm hm'
  have hw : (Fintype.card X)^3 ≤ W*(Fintype.card X)^100 :=
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ (100:ℕ))).trans
      (le_mul_of_one_le_left (Nat.zero_le _) hr)
  refine HexOrder.iterate_moves hs h9 hn hw hsize hc hd hb hb' hx.symm ?_
  intro T _ ht hu
  obtain ⟨b,hb₀,h₁,h₂⟩ := adjust hs ha (card_pos.mp (hk.trans hc)) hC he T ht hu
  refine ⟨b,ball_mono ?_ hb₀,h₁,h₂⟩
  have hpow : 1 ≤ (Fintype.card X)^5 := one_le_pow₀ (by omega)
  have ht₀ := Nat.mul_le_mul_left ((Fintype.card X)^5) hn
  have hh : 1 + (Fintype.card X)^5 + 1 ≤ (Fintype.card X)^100 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ (100:ℕ)))
    rw [pow_succ _ 5]
    omega
  simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left W hh

end HexOrder

end

-- HexOrderExtreme.lean
section

/-! # The very large order range of Proposition 7

If the order exceeds n^(6r), with r^e ≥ n, the exceptionally small
support of a power is enough by itself. There is no averaging or sieve
assumption here. The exponent depends on C and e. -/
namespace HexOrder
open Finset WordBall Seventeen Equiv Real Sixteen

theorem ratio_of_sparsity {n K b r e : ℕ} (hn : 2 ≤ n) (hk : 2*K ≤ n)
    (hr : n ≤ r^e) (hb : 6*r*b < n) :
    (3*b)^(e*4)*n^3 < (n-K)^(e*4) := by
  have he : e ≠ 0 := by intro he; rw [he,pow_zero] at hr; omega
  have h₁ : n^3 ≤ r^(e*4) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ (4:ℕ))).trans
      (Nat.pow_le_pow_left hr 4)
  have h₂ : (3*b)*r < n-K := by
    rw [show 6*r*b = 2*(3*b*r) by ring] at hb
    omega
  calc
    _ ≤ (3*b)^(e*4)*r^(e*4) := Nat.mul_le_mul_left _ h₁
    _ = (3*b*r)^(e*4) := (mul_pow _ _ _).symm
    _ < _ := Nat.pow_lt_pow_left h₂ (by omega)

theorem extreme_order {X : Type*} [Fintype X] [DecidableEq X]
    {S : Finset (Perm X)} {g : Perm X} {R r e : ℕ} {C : ℝ}
    (hs : ∀ a ∈ S, a⁻¹ ∈ S) (h9 : Nine S)
    (hL : 100000000 ≤ log (Fintype.card X)) (hc : 0 < C)
    (hu : C+1 ≤ log (Fintype.card X)) (hR : 1 ≤ R) (hg : g ∈ ball S R)
    (hr : Fintype.card X ≤ r^e) (ho : (Fintype.card X)^(6*r) < orderOf g) :
    Routes S ⌈C*log (Fintype.card X)⌉₊
      (R*(Fintype.card X)^(5+(4+2*(e*4))*⌈C+1⌉₊)) := by
  let n := Fintype.card X
  let K := ⌈C*log n⌉₊
  have hn : 9 ≤ n := le_trans (by decide : 9 ≤ 100000000) (Five.n_of_log _ hL)
  have h₁ : 2*K^2 ≤ n := tuple_room hL hc hu
  have h₂ : K ≤ K^2 := by nlinarith
  have h₃ : r ≠ 0 := by
    intro hh
    cases e with
    | zero => rw [pow_zero] at hr; exact (by omega : n ≤ 1 → False) hr
    | succ e => rw [hh,zero_pow (by omega : e+1 ≠ 0)] at hr; exact (by omega : n ≤ 0 → False) hr
  obtain ⟨m,_,hm,hv⟩ := small_support_power g (6*r) (show 2 ≤ n by omega) ho
  have hsup : (g^m).support.card ≤ r*(g^m).support.card :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  have ht : K^2 < n - (g^m).support.card := by
    change 6*r*(g^m).support.card < n at hv
    rw [Nat.mul_assoc] at hv
    omega
  obtain ⟨c,_,_,_,U,hk,hU⟩ := equal_periods g m K ht
  obtain ⟨x,hx⟩ : ∃ x, (g^m) x ≠ x := by
    by_contra! he
    exact hm (Equiv.ext he)
  have hx' := Perm.mem_support.mpr hx
  have hy : (g^m) x ∈ (g^m).support :=
    Perm.mem_support.mpr (fun he => hx ((g^m).injective he))
  have hd : Disjoint U (g^m).support :=
    disjoint_left.mpr fun z hz => (hU z hz).1
  have hsize := ratio_of_sparsity (show 2 ≤ n by omega) (show 2*K ≤ n by omega) hr hv
  have hw : n^3 ≤ R*n^5 := (Nat.pow_le_pow_right (by omega)
    (by decide : 3 ≤ (5:ℕ))).trans (le_mul_of_one_le_left (Nat.zero_le _) hR)
  have hmove (T : Finset X) (_ : T.card < K) (hdis : Disjoint T (g^m).support)
      (hT : (T \ U).card ≤ 3) :=
    short_move hg m x (card_pos.mp (by omega : 0 < U.card)) (c := c)
      (fun z hz => (hU z hz).2) hdis hT
  refine (HexOrder.iterate_moves hs h9 hn hw hsize hk.le hd hx' hy hx.symm hmove).mono ?_
  rw [pow_add,← Nat.mul_assoc R]
  exact Nat.mul_le_mul_left _ (polynomial (by linarith only [hL] : 1 ≤ log (Fintype.card X))
    hc (e*4))

end HexOrder

end

-- HexOrderFrame.lean
section

/-! # Keeping prescribed fixed points while decreasing an auxiliary cost -/
namespace HexOrder
open Finset Equiv WordBall
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

structure Frame (a : Perm X) (K k : ℕ) (T : ℝ) : Prop where
  degree : 100000000 ≤ Fintype.card X
  positive : 1 ≤ K
  threshold : 10000 ≤ T
  enough : 10000*(K:ℝ)*Fintype.card X ≤ T^2
  upper : T^4 ≤ (Fintype.card X:ℝ)^3
  lower : T ≤ ((a.supportᶜ).card:ℝ)
  half : 2*(a.supportᶜ).card ≤ Fintype.card X
  multiples : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*(a.supportᶜ).card
  index : 1 ≤ k
  window : k^2*(a.supportᶜ).card ≤ Fintype.card X
  maximal : Fintype.card X < (k+1)^2*(a.supportᶜ).card

variable {a : Perm X} {K k : ℕ} {T : ℝ} {x y u v : X} {C : Finset X}

def pool (a : Perm X) (u v : X) := ((a.supportᶜ).erase u).erase v

lemma pool_sub (a : Perm X) (u v : X) : pool a u v ⊆ rest u v := by
  intro i hi
  obtain ⟨hv,ht⟩ := mem_erase.mp hi
  exact in_rest.mpr ⟨(mem_erase.mp ht).1,hv⟩

lemma pool_fix (a : Perm X) (u v : X) : pool a u v ⊆ a.supportᶜ :=
  (erase_subset _ _).trans (erase_subset _ _)

namespace Frame
variable (H : Frame a K k T)
include H

lemma fixed_pos : 2 ≤ (a.supportᶜ).card := by
  have h : (2:ℝ) ≤ (a.supportᶜ).card := by linarith only [H.threshold,H.lower]
  exact_mod_cast h

lemma endpoints (hx : x ≠ y) :
    (↑(rest x y).card:ℝ) = (Fintype.card X:ℝ)-2 ∧ 100000 ≤ (↑(rest x y).card:ℝ) := by
  have hn := H.degree
  rw [rest_card hx,Nat.cast_sub (by omega),Nat.cast_ofNat]
  have hn' : (100000000:ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  exact ⟨rfl,by linarith only [hn']⟩

lemma pool_lower (u v : X) : ((a.supportᶜ).card:ℝ) ≤ 2*(pool a u v).card := by
  have hc : 4 ≤ (a.supportᶜ).card := by
    have h : (4:ℝ) ≤ (a.supportᶜ).card := by linarith only [H.threshold,H.lower]
    exact_mod_cast h
  have hh : (a.supportᶜ).card-1 ≤ ((a.supportᶜ).erase u).card := pred_card_le_card_erase
  have hi : ((a.supportᶜ).erase u).card-1 ≤ (pool a u v).card := pred_card_le_card_erase
  exact_mod_cast (show (a.supportᶜ).card ≤ 2*(pool a u v).card by omega)

theorem choose (hx : x ≠ y) (s : Perm X → ℝ)
    (hs : Sample (rest u v) (rest x y) (1/(Fintype.card X:ℝ)) s)
    (hc : C ⊆ rest x y) (hsize : T ≤ (C.card:ℝ))
    (G : Perm X → ℝ) (B : ℝ) (hg : ∀ g, 0 ≤ G g) (hb : 0 ≤ B)
    (hG : avg s G ≤ 9/10*B) :
    ∃ g : Perm X, s g ≠ 0 ∧ G g ≤ B ∧
      ∃ D ⊆ kept (pool a u v) C g, D.card < C.card ∧ K ≤ D.card ∧
        ((a.supportᶜ).card:ℝ)*C.card ≤ 4*Fintype.card X*D.card := by
  let U := pool a u v
  let Y := rest x y
  let n := Fintype.card X
  let μ := (U.card:ℝ)*C.card/Y.card
  have hn : (100000000:ℝ) ≤ n := by exact_mod_cast H.degree
  have hn₀ : 0 < (n:ℝ) := by linarith only [hn]
  have hy : 100000 ≤ (Y.card:ℝ) := (H.endpoints hx).2
  have hy₀ : 0 < (Y.card:ℝ) := by linarith only [hy]
  have hyt : 1 < (Y.card:ℝ) := by linarith only [hy]
  have hmu : (Y.card:ℝ)*μ = U.card*(C.card:ℝ) := mul_div_cancel₀ _ hy₀.ne'
  have hp : 0 ≤ μ := by unfold μ; positivity
  have he : 1/(n:ℝ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hn])
  have ht : 0 < T := by linarith only [H.threshold]
  have hm : ((a.supportᶜ).card:ℝ)*C.card ≤ 2*n*μ := by
    have h₁ := mul_le_mul_of_nonneg_right (H.pool_lower u v) (Nat.cast_nonneg (α:=ℝ) C.card)
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Y)) hp
    change ((a.supportᶜ).card:ℝ)*C.card ≤ 2*(U.card:ℝ)*C.card at h₁
    change (Y.card:ℝ)*μ ≤ n*μ at h₂
    linarith only [h₁,hmu,h₂]
  have hk : 5000*(K:ℝ) ≤ μ := by
    apply le_of_mul_le_mul_left _ hn₀
    have hh : 10000*(K:ℝ)*n ≤ T^2 := H.enough
    have h := mul_le_mul H.lower hsize ht.le (Nat.cast_nonneg _)
    linarith only [h,hm,hh]
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast H.positive
  have ht' := pool_sub a u v
  obtain ⟨g,hw,hg',hg''⟩ := hs.select he hy (by linarith only [hk,hk'] : 1000 ≤ μ)
    (hits U C) G hg hb (hs.first ht' hc hy₀ hmu)
      (hs.second (by positivity) hyt ht' hc hmu) hG
  rw [← kept_card] at hg'
  have hle : μ ≤ C.card := by
    apply le_of_mul_le_mul_left _ hy₀
    rw [hmu]
    have hu : U.card ≤ Y.card := by
      rw [show Y = rest x y by rfl,rest_card hx]
      have ha := H.half
      unfold U
      have h₁ := card_le_card (pool_fix a u v)
      have h₂ := H.degree
      omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)
  obtain ⟨D,hd,hcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hg')
  have h₁ : μ/2 ≤ (D.card:ℝ) := by rw [hcard]; exact Nat.le_ceil _
  have h₂ : (D.card:ℝ) < μ/2 + 1 := by rw [hcard]; exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨g,hw,hg'',D,hd,?_,?_,?_⟩
  · exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [h₂,hle,hk,hk'])
  · exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only [h₁,hk,hk'])
  · change ((a.supportᶜ).card:ℝ)*C.card ≤ 4*(n:ℝ)*D.card
    linarith only [hm,mul_le_mul_of_nonneg_left h₁ hn₀.le]

end Frame
end
end HexOrder

end

-- HexOrderInvariant.lean
section

/-! # Comparing the remaining variance with the size of the fixed set

After the first step we maintain
    n (energy / n)^260 ≤ |C|.
The iteration stops when |C|⁴ ≤ n³. Clearing the rounding constants
then gives a fixed exponent in the displacement bound.
-/
namespace HexOrder
open Real
variable {n k b : ℕ} {C D E F m : ℝ}

theorem first_energy (hn : 0 < (n:ℝ))
    (hr : rate k ^ 130 * n ≤ m/8)
    (hd : m*m ≤ 4*n*D) (he : E ≤ n) (hf : 0 ≤ F) (hu : F ≤ rate k * E) :
    (F/n)^260*n ≤ D := by
  have hr' := rate_pos k
  have ha : F/n ≤ rate k :=
    (div_le_iff₀ hn).mpr (hu.trans (mul_le_mul_of_nonneg_left he hr'.le))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
  apply le_of_mul_le_mul_right _ hn
  have hh := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,← pow_mul] at hh
  change (rate k)^260*(n:ℝ)^2 ≤ (m/8)^2 at hh
  linarith only [hh,hd,sq_nonneg m]

theorem next_energy (hn : 0 < (n:ℝ)) (hc : 0 ≤ C) (hm : 0 ≤ m)
    (hr : rate k ^ 130 * n ≤ m/8)
    (hd : m*C ≤ 4*n*D) (he : (E/n)^260*n ≤ C) (hf : 0 ≤ F)
    (hu : F ≤ rate k * E) : (F/n)^260*n ≤ D := by
  have hr' := rate_pos k
  have ha : F/n ≤ rate k * (E/n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu hn.le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
  rw [mul_pow,mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  have hb : rate k ^ 260 ≤ rate k ^ 130 :=
    pow_le_pow_of_le_one hr'.le ((rate_le _).trans (by norm_num)) (by decide)
  refine (mul_le_mul_of_nonneg_right hb hc).trans ?_
  apply le_of_mul_le_mul_right _ hn
  linarith only [hd,mul_le_mul_of_nonneg_right hr hc,mul_nonneg hm hc]

theorem finish_energy (hn : 0 < (n:ℝ))
    (he : (E/n)^260*n ≤ C) (ht : C^4 ≤ (n:ℝ)^3) :
    E^1040*n ≤ (n:ℝ)^1040 := by
  have hx := (pow_le_pow_left₀ (by positivity) he 4).trans ht
  rw [mul_pow,← pow_mul] at hx
  have hs : (E/n)^1040*n ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hn 3)
    rw [mul_assoc,← pow_succ',one_mul]
    exact hx
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at hs
  exact hs

set_option exponentiation.threshold 2500 in
theorem round_energy (hn : 0 < n) (hl : 210^2080 ≤ n) (hp : 0 ≤ E)
    (he : E^1040*n ≤ (n:ℝ)^1040) :
    ∃ b : ℕ, E ≤ (b:ℝ)/32 ∧ (6*(b+2))^2080*n ≤ n^2080 := by
  let b := ⌈32*E⌉₊
  have h₁ : 32*E ≤ (b:ℝ) := Nat.le_ceil _
  have h₂ : (b:ℝ) < 32*E+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨b,by linarith only [h₁],?_⟩
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hL : (210:ℝ)^2080 ≤ n := by exact_mod_cast hl
  have h' : (1:ℝ)^1040*n ≤ (n:ℝ)^1040 := by
    rw [one_pow,one_mul]
    exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ n from hn)) (by decide)
  have ht : (max E 1)^1040*n ≤ (n:ℝ)^1040 := by
    rcases le_total E 1 with h|h
    · rw [max_eq_right h]; exact h'
    · rw [max_eq_left h]; exact he
  have h3 : 6*((b:ℝ)+2) ≤ 210*max E 1 := by
    linarith only [h₂,le_max_left E 1,le_max_right E 1]
  suffices hh : (6*((b:ℝ)+2))^2080*n ≤ (n:ℝ)^2080 by exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2080) hN.le).trans ?_
  rw [mul_pow]
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,← pow_mul,← pow_mul] at hs
  calc
    _ ≤ (n:ℝ) * (max E 1)^2080*n := by gcongr
    _ = (max E 1)^2080*(n:ℝ)^2 := by rw [sq]; ac_rfl
    _ ≤ _ := hs

end HexOrder

end

-- HexOrderSeven.lean
section

/-! # A sufficient input for Proposition 7

This isolates the choice of an initial power and the averaging over
its conjugates. All displacement and tuple costs are explicit. -/
namespace HexOrder
open Hexagon Finset WordBall Seventeen Equiv Real

def EscapeInput (C : ℝ) (E d n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R →
      ∀ h ∈ ball S R, n^(E+100) < orderOf h → ¬ Small S (R*n^E) →
        ∃ Q : ℕ, 0 < Q ∧ Q ≤ n^E ∧ Prepared S (h^Q) ⌈C*log n⌉₊ d (R*n^E)

noncomputable def exponent (C : ℝ) (E d : ℕ) : ℕ :=
  E+100+(4+2*d)*⌈C+1⌉₊

theorem proposition_seven {C : ℝ} {E d n₀ : ℕ}
    (hc : 0 < C) (pick : EscapeInput C E d n₀) :
    LargeOrder C (exponent C E d) n₀ := by
  intro X _ _ S n h₀ h R hr g hg ho
  have hn : 9 ≤ n := le_trans (by decide : 9 ≤ 10^16) h.degree
  have hn' : 0 < n := by omega
  have hl : 1 ≤ log n := le_trans (by norm_num : (1:ℝ) ≤ 100000000) h.large
  have ha : R*n^(E+100) ≤ R*n^(exponent C E d) :=
    Nat.mul_le_mul_left R (Nat.pow_le_pow_right hn' (by unfold exponent; omega))
  by_cases hu : orderOf g ≤ n^(E+100)
  · obtain ⟨m,hm,hm',hm''⟩ := small_support_power g 2 (by change 9 ≤ Fintype.card X at hn; omega) ho
    exact Or.inl ⟨g^m,ball_mono ((Nat.mul_le_mul_left R (hm.trans hu)).trans ha)
      (word_power hg m),hm',by omega⟩
  by_cases hv : Small S (R*n^E)
  · obtain ⟨a,ha',ha₀,hc⟩ := hv
    exact Or.inl ⟨a,ball_mono ((Nat.mul_le_mul_left R
      (Nat.pow_le_pow_right hn' (by omega : E ≤ E+100))).trans ha) ha',ha₀,hc⟩
  obtain ⟨Q,hq,hq',hp⟩ := pick S h₀ h R hr g hg (lt_of_not_ge hu) hv
  have hm : g^Q ∈ ball S (R*n^E) :=
    ball_mono (Nat.mul_le_mul_left _ hq') (word_power hg Q)
  have hk : 1 ≤ ⌈C*log n⌉₊ := Nat.ceil_pos.mpr (mul_pos hc (zero_lt_one.trans_le hl))
  have hu' : n^100 < orderOf (g^Q) := order_after_power hq hq' (lt_of_not_ge hu)
  have hw : 1 ≤ R*n^E := Nat.mul_pos hr (pow_pos hn' _)
  refine Or.inr ((routes h.symm h.nine hn hw hk hm hu' hp).mono ?_)
  change R*n^E*n^100*(4+2*d)^⌈C*log n⌉₊ ≤ R*n^(exponent C E d)
  rw [exponent,pow_add,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (polynomial hl hc d)

end HexOrder

end

-- HexOrderSieveCap.lean
section

/-! # A sieve bound with a cap on the multiplicity of each cofactor -/
namespace HexOrder.Sieve
open Finset Real
noncomputable section
open scoped Classical
variable {x y z : ℝ} {T : Finset ℕ} {r : ℕ}

theorem top_exists {d : ℕ} (hd : 1 ≤ d) (hx : (d:ℝ) ≤ x) (he : d ∉ free x y z) :
    ∃ a p : ℕ, 1 ≤ a ∧ d = a*p ∧ (d:ℝ) ≤ x ∧ z ≤ p ∧ (p:ℝ) ≤ y ∧
      ∀ q : ℕ, q.Prime → (p:ℝ) < q → (q:ℝ) ≤ y → ¬ q ∣ a := by
  let S := d.primeFactors.filter fun p : ℕ => z ≤ (p:ℝ) ∧ (p:ℝ) ≤ y
  have hs : S.Nonempty := by
    by_contra hn
    apply he
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,Nat.le_floor hx⟩,fun p hp hz hy hpd => ?_⟩
    exact hn ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,hz,hy⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image S id hs
  obtain ⟨hp,hz,hy⟩ := mem_filter.mp hp
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨d/p,p,Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos,(Nat.div_mul_cancel hpd).symm,
    hx,hz,hy,fun q hq hl hu hqa => ?_⟩
  have hqp : q ≤ p := hm q (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hq,hqa.trans (Nat.div_dvd_of_dvd hpd),by omega⟩,hz.trans hl.le,hu⟩)
  exact hl.not_ge (by exact_mod_cast hqp)

def Cap (T : Finset ℕ) (r : ℕ) (y : ℝ) : Prop :=
  ∀ U ⊆ T, ∀ (a : ℕ) (p : ℕ → ℕ), 1 ≤ a →
    (∀ d ∈ U, d = a * p d ∧ (p d:ℝ) ≤ y) → U.card ≤ r

theorem sieve_cap (hy : 2 ≤ y) (hz : 2 ≤ z) (hx : y*y ≤ x)
    (ha : ∀ d ∈ T, 1 ≤ d ∧ (d:ℝ) ≤ x)
    (hc : Cap T r y) :
    (T.card:ℝ)*log y ≤ 640*x*log (2*z) + 2560*r*(x/z)*log (4*z) := by
  let S := T \ free x y z
  have ex (d : ℕ) (hd : d ∈ S) := top_exists
    (ha _ (mem_sdiff.mp hd).1).1 (ha _ (mem_sdiff.mp hd).1).2 (mem_sdiff.mp hd).2
  choose! a p hap using ex
  have ht : ∀ d ∈ S, TopFactor x y z a p d := hap
  have hr (b : ℕ) : (S.filter fun d => a d = b).card ≤ r := by
    by_cases hb : 1 ≤ b
    · refine hc _ ((filter_subset _ S).trans sdiff_subset) b p hb ?_
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      obtain ⟨_,h,_,_,h',_⟩ := ht d hd
      exact ⟨by rw [← he]; exact h,h'⟩
    have he : S.filter (fun d => a d = b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      exact hb (he ▸ (ht d hd).1)
    rw [he,card_empty]
    omega
  have hf : T.card ≤ (free x y z).card + S.card := by
    have hsub : T ⊆ free x y z ∪ S := by
      intro d hd
      by_cases h : d ∈ free x y z
      · exact mem_union.mpr (Or.inl h)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hd,h⟩))
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hxy := (le_mul_of_one_le_right (by linarith : 0 ≤ y) (by linarith : 1 ≤ y)).trans hx
  refine le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hf : (T.card:ℝ) ≤ (free x y z).card + (S.card:ℝ))
    (log_nonneg (by linarith : 1 ≤ y))) ?_
  rw [add_mul]
  exact add_le_add (free_bound hxy hy hz) (top_bound hy hz hx ht hr)

end
end HexOrder.Sieve

end

-- HexOrderSmear.lean
section

/-! # The mean square after averaging over a short interval of powers -/
namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {w : Perm X → ℝ} {a : Perm X} {k m n : ℕ}

def smear (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X) (z : X) : ℝ :=
  (∑ r : Fin (k+1), f (g ((a^r.val) (g⁻¹ z)))) / ((k:ℝ)+1)

omit [Fintype X] [DecidableEq X] in
lemma smear_square (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X) (z : X) :
    (smear k a f g (g z))^2 * ((k:ℝ)+1)^2 =
      ∑ r : Fin (k+1), ∑ t : Fin (k+1),
        f (g ((a^r.val) z))*f (g ((a^t.val) z)) := by
  rw [← mul_pow]
  unfold smear
  rw [div_mul_cancel₀ _ (by positivity)]
  rw [show g⁻¹ (g z) = z from g.symm_apply_apply z,sq,sum_mul_sum]

omit [Fintype X] in
lemma smear_energy (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X)
    (hm : ∀ z ∈ U, g z ∈ Y) (hc : U.card = Y.card) :
    energy Y (smear k a f g) * ((k:ℝ)+1)^2 =
      ∑ r : Fin (k+1), ∑ t : Fin (k+1), ∑ z ∈ U,
        f (g ((a^r.val) z))*f (g ((a^t.val) z)) := by
  have h : U.image g = Y := eq_of_subset_of_card_le
    (image_subset_iff.mpr hm) (by rw [card_image_of_injective _ g.injective,hc])
  rw [energy,← h,sum_image g.injective.injOn,sum_mul]
  simp_rw [smear_square]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma collapse (k : ℕ) (x e E : ℝ) :
    (∑ r : Fin (k+1), ∑ t : Fin (k+1), ((if r = t then 1 else x) + 2*e)*E) =
      ((k:ℝ)+1)*(1+k*x+((k:ℝ)+1)*(2*e))*E := by
  have he (r t : Fin (k+1)) : (if r = t then (1:ℝ) else x) =
      (if r = t then 1-x else 0) + x := by
    split <;> ring
  simp only [he,← sum_mul,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem Sample.smear_bound (s : Sample U Y (1/(n:ℝ)) w) (hn : 100000000 ≤ n)
    (hN : (Y.card:ℝ) = (n:ℝ)-2) (hcard : U.card = Y.card)
    (ha : ∀ j : ℕ, ∀ z ∈ U, (a^j) z ∈ U)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*m)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (h₁ : k^2*m ≤ n) (h₂ : 2*m ≤ n)
    (f : X → ℝ) (hf : ∑ z ∈ Y, f z = 0) :
    avg w (fun g => energy Y (smear k a f g)) ≤ 9/10 * (rate k * energy Y f) := by
  have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 1 < (Y.card:ℝ) := by linarith only [hn',hN]
  have he : 1/(n:ℝ) ≤ 1 := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by linarith only [hn'] : (1:ℝ) ≤ n)).trans (by norm_num)
  have ha' := sum_le_sum (s:=univ) fun (r : Fin (k+1)) _ =>
    sum_le_sum (s:=univ) fun (t : Fin (k+1)) _ => s.corr (by positivity) he hu hcard ha hb f hf r t
  rw [collapse] at ha'
  have hmain : avg w (fun g => energy Y (smear k a f g)) * ((k:ℝ)+1)^2 =
      avg w (fun g => ∑ r : Fin (k+1), ∑ t : Fin (k+1), ∑ z ∈ U,
        f (g ((a^r.val) z))*f (g ((a^t.val) z))) := by
    rw [avg,avg,sum_mul]
    refine sum_congr rfl fun g _ => ?_
    by_cases hw : w g = 0
    · simp [hw]
    rw [mul_assoc,smear_energy k a f g (s.maps g hw) hcard]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((k:ℝ)+1)^2)
  rw [hmain]
  simp_rw [avg_sum w (univ : Finset (Fin (k+1)))]
  refine ha'.trans ?_
  have h := rate_bound hn hN hk hm h₁ h₂
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)+1)
  exact (mul_le_mul_of_nonneg_right h' (energy_nn Y f)).trans_eq (by ring)

end
end HexOrder

end

-- HexOrderStep.lean
section

/-! # One conjugate costs a controlled fraction of the common fixed set -/
namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {x y : X} {T : ℝ} {C : Finset X} {a : Perm X}

def ShortTurns (S : Finset (Perm X)) (W : ℕ) (a : Perm X) : Prop :=
  ∀ g ∈ ball S ((Fintype.card X)^40), g*a*g⁻¹ ∈ ball S W

theorem Frame.step (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hx : x ≠ y) (hc : C ⊆ rest x y) (ht : T ≤ (C.card:ℝ))
    (f : X → ℝ) (hf : ∑ z ∈ rest x y, f z = 0) :
    ∃ (g : Perm X) (D : Finset X), D ⊆ C ∧ D.card < C.card ∧ K ≤ D.card ∧
      ((a.supportᶜ).card:ℝ)*C.card ≤ 4*Fintype.card X*D.card ∧
      g*a*g⁻¹ ∈ ball S W ∧ (∀ z ∈ insert x (insert y D), (g*a*g⁻¹) z = z) ∧
      energy (rest x y) (smear k a f g) ≤ rate k * energy (rest x y) f := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp H.fixed_pos
  have hu' := Perm.notMem_support.mp (mem_compl.mp hu)
  have hv' := Perm.notMem_support.mp (mem_compl.mp hv)
  obtain ⟨w,hs,hw⟩ := sample s huv hx
  have hcard : (rest u v).card = (rest x y).card := by rw [rest_card huv,rest_card hx]
  have h := hs.smear_bound H.degree (H.endpoints hx).1 hcard
    (fun j z hz => pow_rest hu' hv' j hz) H.multiples H.index
    ((by decide : 1 ≤ 2).trans H.fixed_pos) H.window H.half f hf
  obtain ⟨g,hg,hg',D,hd,h₁,h₂,h₃⟩ := H.choose hx w hs hc ht
    (fun g => energy (rest x y) (smear k a f g)) _ (fun _ => energy_nn _ _)
      (mul_nonneg (rate_pos k).le (energy_nn _ _)) h
  obtain ⟨hm,hx',hy'⟩ := hw g hg
  have hfix (z : X) (hz : a z = z) : (g*a*g⁻¹) (g z) = g z := by
    rw [Perm.mul_apply,Perm.mul_apply,show g⁻¹ (g z) = z from g.symm_apply_apply z,hz]
  refine ⟨g,D,?_,h₁,h₂,h₃,ha g hm,?_,hg'⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hd hz)
    exact (mem_filter.mp ht).2
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [← hx']
      exact hfix _ hu'
    rcases mem_insert.mp hz with rfl | hz
    · rw [← hy']
      exact hfix _ hv'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hd hz)
    exact hfix _ (Perm.notMem_support.mp (mem_compl.mp (pool_fix a u v (mem_filter.mp ht).1)))

end HexOrder

end

-- HexOrderTriple.lean
section

/-! # Compress an arbitrary stabilizer element on three specified points

A shortest path on triples replaces reducing many exponents individually.
The length of the sampled word and the number of generators do not enter
the estimate. -/
namespace HexOrder
open Finset Equiv WordBall Seventeen Sixteen LowDegree
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A D : Finset (Perm X)} {C Z : Finset X} {W R : ℕ} {g : Perm X}

/-- Replacing each letter of a word preserves the fixed points. -/
theorem replace_letters (hD : ∀ a ∈ D, a ∈ ball A W ∧ ∀ z ∈ C, a z = z)
    (hg : g ∈ ball D R) :
    g ∈ ball A (W*R) ∧ ∀ z ∈ C, g z = z := by
  obtain ⟨l,hl,hw,rfl⟩ := mem_ball.mp hg
  have aux (w : List (Perm X)) (ha : ∀ f ∈ w, f ∈ D) :
      w.prod ∈ ball A (W*w.length) ∧ ∀ z ∈ C, w.prod z = z := by
    induction w with
    | nil => exact ⟨one_mem _ _,fun _ _ => rfl⟩
    | cons f w ih =>
      obtain ⟨hf,he⟩ := hD f (ha _ List.mem_cons_self)
      obtain ⟨hw,hfix⟩ := ih (fun a h => ha a (List.mem_cons_of_mem f h))
      rw [List.prod_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      refine ⟨mul_mem hf hw,fun z hz => ?_⟩
      rw [Perm.mul_apply,hfix z hz,he z hz]
  obtain ⟨hb,hc⟩ := aux l hl
  exact ⟨ball_mono (Nat.mul_le_mul_left _ hw) hb,hc⟩

theorem triple (hs : ∀ a ∈ D, a⁻¹ ∈ D)
    (hD : ∀ a ∈ D, a ∈ ball A W ∧ ∀ z ∈ C, a z = z)
    (hn : 1 ≤ Fintype.card X) (hz : Z.card ≤ 3)
    (hg : g ∈ Subgroup.closure (D : Set (Perm X))) :
    ∃ b ∈ ball A (W*(Fintype.card X)^3), (∀ z ∈ C, b z = z) ∧
      ∀ z ∈ Z, b z = g z := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let x : Tuple X Z.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b,hb,he⟩ := short_path hs x g hg
  have hN := Fintype.card_le_of_injective (fun u : Tuple X Z.card => (u : Fin Z.card → X))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun,Fintype.card_fin] at hN
  obtain ⟨hb',hf⟩ := replace_letters hD
    (ball_mono (hN.trans (Nat.pow_le_pow_right hn hz)) hb)
  refine ⟨b,hb',hf,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
  have hu : b (e i).val = g (e i).val := DFunLike.congr_fun he i
  rwa [hi] at hu

end HexOrder

end
