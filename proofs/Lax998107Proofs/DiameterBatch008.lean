import Lax998107Proofs.DiameterBatch007

namespace Lax998107Proofs

-- PartitionKernel.lean
section

/-!
# The averaging matrix of a partition

For each equivalence class of size m, the diagonal contributes m terms
of size 1/m. We use this trace as the number of classes. The predicate
definition of the orbit relation makes invariance under generators
sufficient for propagating a fixed point.
-/
open Finset
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X]

def cls (E : Setoid X) (x : X) : Finset X := by
  classical
  exact univ.filter (fun y => E.r x y)

lemma mem_cls (E : Setoid X) (x y : X) : y ∈ cls E x ↔ E.r x y := by
  simp [cls]

lemma cls_pos (E : Setoid X) (x : X) : 0 < (cls E x).card :=
  card_pos.mpr ⟨x,(mem_cls E x x).mpr (E.refl x)⟩

def weight (E : Setoid X) (x : X) : ℝ := ((cls E x).card:ℝ)⁻¹

def kernel (E : Setoid X) (x y : X) : ℝ := by
  classical
  exact if E.r x y then weight E x else 0

def blocks (E : Setoid X) : ℝ := ∑ x, weight E x

lemma weight_nn (E : Setoid X) (x : X) : 0 ≤ weight E x := by
  unfold weight
  positivity

lemma weight_le (E : Setoid X) (x : X) : weight E x ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast cls_pos E x)

lemma k_nn (E : Setoid X) (x y : X) : 0 ≤ kernel E x y := by
  unfold kernel
  split
  · exact weight_nn _ _
  · exact le_rfl

lemma k_zero {E : Setoid X} {x y : X} (h : ¬ E.r x y) : kernel E x y = 0 :=
  if_neg h

lemma k_same {E : Setoid X} {x y : X} (h : E.r x y) : kernel E x y = weight E x :=
  if_pos h

lemma k_diag (E : Setoid X) (x : X) : kernel E x x = weight E x := k_same (E.refl x)

lemma k_sum (E : Setoid X) (x : X) : ∑ y, kernel E x y = 1 := by
  classical
  unfold kernel
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (cls_pos E x).ne')

lemma k_symm (E : Setoid X) (x y : X) : kernel E x y = kernel E y x := by
  by_cases h : E.r x y
  · have hxy : cls E x = cls E y := by
      ext z
      rw [mem_cls,mem_cls]
      exact ⟨E.trans (E.symm h), E.trans h⟩
    rw [k_same h,k_same (E.symm h),weight,weight,hxy]
  · rw [k_zero h,k_zero (fun he => h (E.symm he))]

lemma k_cols {E : Setoid X} {x y : X} (h : E.r x y) (z : X) :
    kernel E z x = kernel E z y := by
  by_cases hz : E.r z x
  · rw [k_same hz,k_same (E.trans hz h)]
  · rw [k_zero hz,k_zero (fun he => hz (E.trans he (E.symm h)))]

lemma k_rows {E : Setoid X} {x y : X} (h : E.r x y) (z : X) :
    kernel E x z = kernel E y z := by rw [k_symm E x,k_cols h,k_symm E z]

lemma weight_ge (E : Setoid X) (x y : X) : kernel E x y ≤ weight E y := by
  rw [k_symm]
  by_cases h : E.r y x
  · exact (k_same h).le
  · rw [k_zero h]; exact weight_nn _ _

lemma blocks_pos (E : Setoid X) (x : X) : 1 ≤ blocks E := by
  rw [← k_sum E x]
  exact sum_le_sum fun y _ => weight_ge E x y

lemma blocks_le (E : Setoid X) : blocks E ≤ Fintype.card X := by
  refine (sum_le_sum (s:=univ) fun x _ => weight_le E x).trans_eq ?_
  simp

lemma transitive_of_lt {E : Setoid X} (h : blocks E < 2) (x y : X) : E.r x y := by
  by_contra hn
  have ht (z : X) : kernel E x z + kernel E y z ≤ weight E z := by
    by_cases hx : E.r x z
    · rw [k_zero (show ¬ E.r y z from fun hy => hn (E.trans hx (E.symm hy))),add_zero]
      exact weight_ge E x z
    · rw [k_zero hx,zero_add]
      exact weight_ge E y z
  have he := sum_le_sum (s:=univ) fun z _ => ht z
  rw [sum_add_distrib,k_sum,k_sum] at he
  unfold blocks at h
  linarith

/-- The orbit equivalence of the listed permutations. -/
def orbits (L : List (Equiv.Perm X)) : Setoid X where
  r x y := ∀ P : X → Prop, (∀ g ∈ L, ∀ z, P z ↔ P (g z)) → (P x ↔ P y)
  iseqv := ⟨fun _ _ _ => Iff.rfl,fun h P hP => (h P hP).symm,
    fun h k P hP => (h P hP).trans (k P hP)⟩

omit [Fintype X] in
lemma gen_rel {L : List (Equiv.Perm X)} {g : Equiv.Perm X} (hg : g ∈ L) (x : X) :
    (orbits L).r x (g x) := fun _ hP => hP _ hg x

omit [Fintype X] in
lemma cons_rel {L : List (Equiv.Perm X)} (g : Equiv.Perm X) {x y : X}
    (h : (orbits L).r x y) : (orbits (g::L)).r x y :=
  fun P hP => h P fun a ha => hP a (List.mem_cons_of_mem g ha)

end
end Twelve


end

-- OrbitBound.lean
section

/-!
# Merging the orbits after adjoining one permutation

Average over the old orbit and then over the inverse images of the old
orbits under g. The rows stay inside the enlarged orbit. Their sum of
squares is the intersection statistic of the paper.
-/
open Finset
namespace Twelve
noncomputable section
variable {X : Type*} [Fintype X]

def mix (E : Setoid X) (g : Equiv.Perm X) (x y : X) : ℝ :=
  ∑ z, kernel E x z * kernel E (g z) (g y)

lemma mix_one (E : Setoid X) (g : Equiv.Perm X) (x : X) :
    ∑ y, mix E g x y = 1 := by
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp,k_sum,mul_one]

lemma mix_rows {E : Setoid X} (g : Equiv.Perm X) {x y : X}
    (h : E.r x y) (z : X) : mix E g x z = mix E g y z := by
  unfold mix
  exact sum_congr rfl fun a _ => by rw [k_rows h]

lemma mix_cols {E : Setoid X} {g : Equiv.Perm X} {y z : X}
    (h : E.r (g y) (g z)) (x : X) : mix E g x y = mix E g x z := by
  unfold mix
  exact sum_congr rfl fun a _ => by rw [k_cols h]

lemma mix_norm (E : Setoid X) (g : Equiv.Perm X) (x : X) :
    ∑ y, (mix E g x y)^2 = ∑ z, kernel E x z * mix E g x z := by
  calc
    _ = ∑ y, ∑ z, kernel E x z * kernel E (g z) (g y) * mix E g x y := by
      apply sum_congr rfl
      intro y _
      rw [← sum_mul,pow_two]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      have he (y : X) :
          kernel E x z * kernel E (g z) (g y) * mix E g x y =
          kernel E x z * kernel E (g z) (g y) * mix E g x z := by
        by_cases h : E.r (g z) (g y)
        · rw [mix_cols h x]
        · rw [k_zero h,mul_zero,zero_mul,zero_mul]
      simp only [he,← sum_mul,← mul_sum,Equiv.sum_comp,k_sum,mul_one]

lemma mix_total (E : Setoid X) (g : Equiv.Perm X) :
    ∑ x, ∑ y, (mix E g x y)^2 =
    ∑ x, ∑ y, kernel E x y * kernel E (g x) (g y) := by
  simp only [mix_norm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have he (x : X) : kernel E x y * mix E g x y = kernel E y x * mix E g y y := by
    rw [k_symm]
    by_cases h : E.r y x
    · rw [mix_rows g h]
    · rw [k_zero h,zero_mul,zero_mul]
  simp only [he,← sum_mul,k_sum,one_mul]
  unfold mix
  exact sum_congr rfl fun z _ => by rw [k_symm E (g z)]


lemma mix_support (L : List (Equiv.Perm X)) (g : Equiv.Perm X)
    (x y : X) (h : ¬ (orbits (g::L)).r x y) : mix (orbits L) g x y = 0 := by
  refine sum_eq_zero fun z _ => ?_
  by_cases a : (orbits L).r x z
  · have b : ¬ (orbits L).r (g z) (g y) := by
      intro b
      let F := orbits (g::L)
      have hu (u : X) : F.r u (g u) := gen_rel List.mem_cons_self _
      exact h (F.trans (cons_rel g a) (F.trans (hu z) (F.trans (cons_rel g b) (F.symm (hu y)))))
    rw [k_zero b,mul_zero]
  · rw [k_zero a,zero_mul]

lemma norm_lower (F : Setoid X) (x : X) (a : X → ℝ) (ha : ∑ y, a y = 1)
    (hz : ∀ y, ¬ F.r x y → a y = 0) : weight F x ≤ ∑ y, (a y)^2 := by
  have hp (y : X) : 2 * weight F x * a y - weight F x * kernel F x y ≤ (a y)^2 := by
    by_cases h : F.r x y
    · rw [k_same h]
      nlinarith only [sq_nonneg (a y - weight F x)]
    · rw [k_zero h,hz y h]
      norm_num
  have he := sum_le_sum (s:=univ) fun y _ => hp y
  rw [sum_sub_distrib,← mul_sum,← mul_sum,ha,k_sum] at he
  linarith only [he]

theorem orbit_bound (L : List (Equiv.Perm X)) (g : Equiv.Perm X) :
    blocks (orbits (g::L)) ≤ ∑ x, ∑ y, kernel (orbits L) x y * kernel (orbits L) (g x) (g y) := by
  rw [← mix_total]
  exact sum_le_sum fun x _ =>
    norm_lower _ x _ (mix_one _ g x) (mix_support L g x)

end
end Twelve


end

-- OrbitMean.lean
section

/-!
# The expected score of a permutation

Separate the diagonal of K from the ordered pairs of distinct points.
On either set, a relative upper bound on every transition probability
controls the weighted sum by the same multiple of its uniform mean.
-/

open Finset Law Law.Prob LowDegree
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def score (K : X → X → ℝ) (g : Equiv.Perm X) : ℝ :=
  ∑ x, ∑ y, K x y * K (g x) (g y)

private def orderedPair (x y : X) (h : x ≠ y) : Tuple X 2 where
  toFun i := if i = 0 then x else y
  inj' := by
    intro i j he
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exact (h (by simpa only [hi, hj, ↓reduceIte] using he)).elim
    · exact (h (by simpa only [hi, hj, ↓reduceIte] using he.symm)).elim
    · omega

private theorem sum_pairs (F : X → X → ℝ) :
    (∑ x, ∑ y, F x y) = (∑ z : Tuple X 1, F (z 0) (z 0)) +
      ∑ z : Tuple X 2, F (z 0) (z 1) := by
  have hdiag : (∑ z : Tuple X 1, F (z 0) (z 0)) = ∑ x, F x x :=
    (Equiv.sum_comp (WordBall.singletonEquiv X) (fun z => F (z 0) (z 0))).symm
  have hoff : (∑ z : Tuple X 2, F (z 0) (z 1)) =
      ∑ p ∈ univ.filter (fun p : X × X => p.1 ≠ p.2), F p.1 p.2 := by
    refine sum_bij (fun z _ => (z 0,z 1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z _
      exact mem_filter.mpr ⟨mem_univ _, z.injective.ne (by decide : (0 : Fin 2) ≠ 1)⟩
    · intro z _ t _ h
      apply Function.Embedding.ext
      intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · rintro ⟨x,y⟩ hxy
      refine ⟨orderedPair x y (mem_filter.mp hxy).2,mem_univ _,?_⟩
      rfl
  rw [hdiag, hoff, sum_filter, Fintype.sum_prod_type]
  have split_pair (x y : X) : F x y =
      (if x = y then F x y else 0) + (if x ≠ y then F x y else 0) := by
    by_cases h : x = y <;> simp [h]
  calc
    _ = ∑ x, ∑ y, ((if x = y then F x y else 0) + (if x ≠ y then F x y else 0)) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => split_pair x y
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem moment_le (p : Prob X) {k : ℕ} {δ : ℝ}
    (hp : ∀ x y : Tuple X k, |(Fintype.card (Tuple X k) : ℝ) * p.imageMass x y - 1| ≤ δ)
    (f : Tuple X k → ℝ) (hf : ∀ x, 0 ≤ f x) :
    p.E (fun g => ∑ x, f x * f (onTuple k g x)) ≤
      (1 + δ) * ((∑ x, f x)^2 / (Fintype.card (Tuple X k) : ℝ)) := by
  let c := (1 + δ) / (Fintype.card (Tuple X k) : ℝ)
  have hentry (x y : Tuple X k) : p.imageMass x y ≤ c := by
    have hc : 0 < (Fintype.card (Tuple X k) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    linarith only [(abs_le.mp (hp x y)).2]
  calc
    _ = ∑ x, f x * ∑ y, p.imageMass x y * f y := by
      simp_rw [← E_image]
      simp only [E, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun g _ => mul_left_comm _ _ _
    _ ≤ ∑ x, f x * ∑ y, c * f y :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hentry x y) (hf y)) (hf x)
    _ = _ := by
      rw [← sum_mul, ← mul_sum]
      unfold c
      ring

private theorem choose_le (p : Prob X) (f : Equiv.Perm X → ℝ) {a : ℝ}
    (ha : p.E f ≤ a) : ∃ g, p.w g ≠ 0 ∧ f g ≤ a := by
  by_contra! h
  obtain ⟨g,hg⟩ : ∃ g, p.w g ≠ 0 := by
    by_contra! hz
    have h0 := p.total
    simp only [hz, sum_const_zero, zero_ne_one] at h0
  have hlt : p.E (fun _ => a) < p.E f := by
    refine sum_lt_sum (fun b _ => ?_) ⟨g,mem_univ _,?_⟩
    · by_cases hb : p.w b = 0
      · simp [hb]
      · exact mul_le_mul_of_nonneg_left (h b hb).le (p.nonneg b)
    · exact mul_lt_mul_of_pos_left (h g hg) (lt_of_le_of_ne (p.nonneg g) (Ne.symm hg))
  rw [E_const] at hlt
  exact (not_lt.mpr ha) hlt

/-- The two contributions to the uniform expectation, written in terms
of the trace alone. -/
private theorem trace_identity (N b : ℝ) (hN : 1 < N) :
    b^2 / N + (N - b)^2 / ((N - 1)*N) = 1 + (b - 1)^2 / (N - 1) := by
  have h₁ : 0 < N := lt_trans zero_lt_one hN
  have h₂ : 0 < N - 1 := sub_pos.mpr hN
  field_simp
  ring

theorem score_choice (p : Prob X) (hn : 2 ≤ Fintype.card X)
    (hp : ∀ x y : Tuple X 2, |(Fintype.card (Tuple X 2) : ℝ)*p.imageMass x y - 1| ≤
      (Fintype.card X : ℝ)^(-2 : ℝ))
    (K : X → X → ℝ) (hK : ∀ x y, 0 ≤ K x y) (h1 : ∀ x, ∑ y, K x y = 1) :
    let N : ℝ := Fintype.card X
    let b := ∑ x, K x x
    ∃ g, p.w g ≠ 0 ∧ score K g ≤ (1 + N^(-2 : ℝ)) * (1 + (b-1)^2 / (N-1)) := by
  intro N b
  let d (z : Tuple X 1) := K (z 0) (z 0)
  let a (z : Tuple X 2) := K (z 0) (z 1)
  have hN : 1 < N := by
    change (1 : ℝ) < Fintype.card X
    exact_mod_cast (show 1 < Fintype.card X from hn)
  have hd : ∑ z, d z = b := (Equiv.sum_comp (WordBall.singletonEquiv X) d).symm
  have ha : ∑ z, a z = N - b := by
    have ht : (∑ x, ∑ y, K x y) = N := by
      simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, N]
    rw [sum_pairs] at ht
    change (∑ z, d z) + (∑ z, a z) = N at ht
    rw [hd] at ht
    exact eq_sub_of_add_eq' ht
  have hcard₁ : (Fintype.card (Tuple X 1) : ℝ) = N := by
    rw [← Fintype.card_congr (WordBall.singletonEquiv X)]
  have hcard₂ : (Fintype.card (Tuple X 2) : ℝ) = (N-1)*N := by
    rw [WordBall.label_card, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one, Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hdiag := moment_le p (Eleven.relative_mono (by decide : 1 ≤ 2) hn hp) d
    (fun z => hK _ _)
  have hoff := moment_le p hp a (fun z => hK _ _)
  rw [hd, hcard₁] at hdiag
  rw [ha, hcard₂] at hoff
  apply choose_le p (score K)
  have he (g : Equiv.Perm X) : score K g =
      (∑ z, d z * d (onTuple 1 g z)) + ∑ z, a z * a (onTuple 2 g z) :=
    sum_pairs (fun x y => K x y * K (g x) (g y))
  conv_lhs => simp only [E, he, mul_add, sum_add_distrib]
  refine (add_le_add hdiag hoff).trans ?_
  rw [← mul_add, trace_identity N b hN]

end
end Twelve


end

-- CountNums.lean
section

/-!
# Numerical bounds for counting conjugates in a tuple stabilizer

We take t = ⌊log n / 2000⌋ and use the 2^t products of disjoint
transpositions. The logarithmic gain in the final count is explicit.
-/

namespace Twelve
noncomputable section

private def powerAt (i : ℕ) := min ((3/2 : ℝ)^i / 10000) 1

private lemma power_bounds (i : ℕ) :
    1/10000 ≤ powerAt i ∧ powerAt i ≤ 1 ∧ powerAt (i+1) ≤ 3 * powerAt i / 2 := by
  unfold powerAt
  have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3/2) (n := i)
  refine ⟨le_min (by linarith) (by norm_num),min_le_right _ _,?_⟩
  rw [pow_succ]
  rcases le_total ((3/2 : ℝ)^i / 10000) 1 with ha | ha
  · rw [min_eq_left ha]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right ha]
    exact (min_le_right _ _).trans (by norm_num)

/-- Squaring improves the exponent by a factor of 3/2 until it reaches
one. Truncating there also covers the possibility of early transitivity. -/
theorem orbit_iteration (N : ℕ) (hN : 2 ≤ N) (hL : 1000000 ≤ Real.log N)
    (f : ℕ → ℝ) (h0 : f 0 ≤ (N : ℝ)^(-(1 : ℝ)/10000))
    (hpos : ∀ i, 0 ≤ f i) (hrec : ∀ i < 23, f (i+1) ≤ f i ^ 2 + 2*(N : ℝ)^(-2 : ℝ)) :
    ((N : ℝ)-1)*f 23 < 1 := by
  let L := Real.log N
  have hl : 0 ≤ L := by unfold L; linarith only [hL]
  have hp : 0 < (N : ℝ) := by positivity
  have h (i : ℕ) (hi : i ≤ 23) : f i ≤ Real.exp (L * (-powerAt i)) := by
    induction i with
    | zero =>
      rw [Real.rpow_def_of_pos hp] at h0
      have hz : -powerAt 0 = -(1 : ℝ) / 10000 := by norm_num [powerAt]
      rw [hz]
      exact h0
    | succ i ih =>
      obtain ⟨ha,hb,hc⟩ := power_bounds i
      have hsq := pow_le_pow_left₀ (hpos i) (ih (by omega)) 2
      have herr : (N : ℝ)^(-2 : ℝ) ≤ Real.exp (L * (-powerAt i))^2 := by
        rw [Real.rpow_def_of_pos hp,sq,← Real.exp_add,Real.exp_le_exp]
        change L * (-2) ≤ _
        linarith only [mul_le_mul_of_nonneg_left hb hl]
      have ht : 2 ≤ L * powerAt i / 2 := by
        have hx := mul_le_mul_of_nonneg_left ha hl
        have hy : 1000000 ≤ L := hL
        linarith only [hx,hy]
      calc
        _ ≤ 3 * Real.exp (L * (-powerAt i))^2 := by
          linarith only [hrec i (by omega),hsq,herr]
        _ ≤ Real.exp 2 * Real.exp (L * (-powerAt i))^2 :=
          mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 2]) (sq_nonneg _)
        _ ≤ _ := by
          rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
          linarith only [ht,mul_le_mul_of_nonneg_left hc hl]
  have last := h 23 le_rfl
  rw [show powerAt 23 = 1 by norm_num [powerAt],mul_neg_one,Real.exp_neg] at last
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he : Real.exp L = N := Real.exp_log hp
  rw [he] at last
  calc
    _ ≤ ((N : ℝ)-1)*(N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left last (by linarith)
    _ < (N : ℝ)*(N : ℝ)⁻¹ := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = 1 := mul_inv_cancel₀ hp.ne'

private lemma log_two_bounds : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 5/6 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/3)
  have hv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)
  have he : Real.log (4/3) + Real.log (3/2) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  exact ⟨by linarith only [hl], by linarith only [hu,hv,he]⟩

/-- In this range the logarithm of the complement size differs from log n
by at most 1/1000. This controls the cost of sampling without replacement. -/
private lemma complement (n j : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hu : (j : ℝ) ≤ (n : ℝ)^((999 : ℝ)/1000)+1) :
    let N := n-j
    2 ≤ N ∧ (n : ℝ)^((999 : ℝ)/1000) < (N : ℝ) ∧
      (n : ℝ)/2 ≤ (N : ℝ)-1 ∧ Real.log n - 1/1000 ≤ Real.log N := by
  intro N
  have hn' : 0 < (n : ℝ) := by positivity
  have hbig : 100000000 ≤ (n : ℝ) := by
    have h := Real.add_one_le_exp (Real.log n)
    rw [Real.exp_log hn'] at h
    linarith only [hL,h]
  have hF : 100000 * (n : ℝ)^((999 : ℝ)/1000) ≤ n := by
    rw [Real.rpow_def_of_pos hn']
    calc
      _ ≤ Real.exp (Real.log n / 1000) * Real.exp (Real.log n * (999/1000)) :=
        mul_le_mul_of_nonneg_right
          (by linarith only [hL,Real.add_one_le_exp (Real.log n / 1000)]) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add,show Real.log n / 1000 + Real.log n * (999/1000) = Real.log n
          by ring,Real.exp_log hn']
  have hj : 10000 * (j : ℝ) ≤ n := by linarith only [hbig,hF,hu]
  have hjn : j ≤ n := by
    have hh : (j : ℝ) ≤ n := by linarith only [hj,hbig]
    exact_mod_cast hh
  have he : (N : ℝ) = n - (j : ℝ) := Nat.cast_sub hjn
  have hN : (2 : ℝ) ≤ N := by linarith only [he,hbig,hj]
  have hp : 0 < (N : ℝ) := by linarith only [hN]
  refine ⟨by exact_mod_cast hN, by linarith only [he,hbig,hj,hF],
    by linarith only [he,hbig,hj],?_⟩
  have hr : (n : ℝ)/N ≤ 1 + 1/1000 := by
    rw [div_le_iff₀ hp]
    linarith only [he,hbig,hj]
  have hl := Real.log_le_sub_one_of_pos (div_pos hn' hp)
  rw [Real.log_div hn'.ne' hp.ne'] at hl
  linarith only [hr,hl]

private lemma index_size (j : ℕ) (L : ℝ) (hL : 100000000 ≤ L) (hl : L ≤ j) :
    let t := ⌊L/2000⌋₊
    1000*t ≤ j ∧ 1 ≤ t ∧ (4*(t+1) : ℝ) ≤ L^12 ∧
      L/10000 + 3 ≤ (t : ℝ)*Real.log 2 ∧
      2*((t : ℝ)*Real.log 2) + L * (999/1000) ≤ L - L/10000 - 3 := by
  intro t
  have ht : (t : ℝ) ≤ L/2000 := Nat.floor_le (by linarith only [hL])
  have ht' : L/2000 < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have hlow := mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg t)
  have hupp := mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg t)
  have hp : L ≤ L^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ L by linarith only [hL])
      (show (1 : ℕ) ≤ 12 by decide)
  refine ⟨?_,?_,by linarith only [ht,hL,hp],
    by linarith only [hlow,ht',hL],by linarith only [hupp,ht,hL]⟩
  · have h : 1000*(t : ℝ) ≤ j := by linarith only [ht,hL,hl]
    exact_mod_cast h
  · have h : (1 : ℝ) ≤ t := by linarith only [ht',hL]
    exact_mod_cast h

/-- The number of products and the pairwise coincidence bound put the
initial orbit count within the range of orbit_iteration. -/
theorem sizes (n j : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hl : Real.log n ≤ (j : ℝ)) (hu : (j : ℝ) ≤ (n : ℝ)^((999 : ℝ)/1000)+1) :
    let L := Real.log n
    let N := n-j
    let t := ⌊L/2000⌋₊
    let M : ℕ := 2^t
    let F := (n : ℝ)^((999 : ℝ)/1000)
    2*t ≤ j ∧ 1 ≤ t ∧ 2 ≤ N ∧ F < (N : ℝ) ∧ 1000000 ≤ Real.log N ∧
      (4*(t+1) : ℝ) ≤ L^12 ∧
      (N : ℝ)/M + (M : ℝ)^2*F ≤ 1 + ((N : ℝ)-1)*(N : ℝ)^(-(1 : ℝ)/10000) := by
  intro L N t M F
  obtain ⟨hN,hF,hhalf,hlog⟩ := complement n j hn hL hu
  obtain ⟨hj,ht,ht',hlo,hhi⟩ := index_size j L hL hl
  change 1000*t ≤ j at hj
  refine ⟨by omega, ht, hN, hF, by linarith only [hlog,hL], ht', ?_⟩
  have hn' : 0 < (n : ℝ) := by positivity
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < n-j by omega)
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hM : (M : ℝ) = Real.exp ((t : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    unfold M
    push_cast
    rfl
  let E := Real.exp (L - L/10000 - 3)
  have he : Real.exp L = n := Real.exp_log hn'
  have h₁ : (N : ℝ)/M ≤ E := by
    rw [hM]
    refine (div_le_div_of_nonneg_right hNn (Real.exp_pos _).le).trans ?_
    rw [← he, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hlo])
  have h₂ : (M : ℝ)^2*F ≤ E := by
    have hf : F = Real.exp (L * (999/1000)) := Real.rpow_def_of_pos hn' _
    rw [hM,hf,sq,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hhi])
  have h₃ : 4*E ≤ (n : ℝ) * Real.exp (-L/10000) := calc
    _ ≤ Real.exp 3 * E := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    _ = _ := by
      unfold E
      rw [← he,← Real.exp_add,← Real.exp_add]; congr 1; ring
  have h₄ : Real.exp (-L/10000) ≤ (N : ℝ)^(-(1 : ℝ)/10000) := by
    rw [Real.rpow_def_of_pos hN',Real.exp_le_exp]
    unfold L
    linarith only [Real.log_le_log hN' hNn]
  refine (add_le_add h₁ h₂).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  refine le_trans ?_ (mul_le_mul hhalf h₄ (Real.exp_pos _).le
    (by linarith only [hhalf,hn']))
  linarith only [h₃]

/-- The last ⌊j/3⌋ factors of d! each exceed ⌊j/3⌋. This crude
factorial estimate suffices after division by the 25 commutators. -/
private lemma factorial_log (j d : ℕ) (hj : 100000000 ≤ j) (hd : 2*(j/3) ≤ d) :
    (j : ℝ) * Real.log j ≤ 8 * Real.log d.factorial := by
  let u := j/3
  have hu : 4 ≤ u := by unfold u; omega
  have hju : j ≤ 4*u := by unfold u; omega
  have hud : 2*u ≤ d := hd
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hju' : (j : ℝ) ≤ 4*u := by exact_mod_cast hju
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjsq : (j : ℝ) ≤ (u : ℝ)^2 := by nlinarith only [hu',hju']
  have hl := Real.log_le_log (by linarith only [hj'] : 0 < (j : ℝ)) hjsq
  rw [Real.log_pow] at hl
  push_cast at hl
  have hpow : u^u ≤ d.factorial := calc
    _ ≤ (d+1-u)^u := Nat.pow_le_pow_left (by omega) _
    _ ≤ d.descFactorial u := Nat.pow_sub_le_descFactorial d u
    _ ≤ (d-u).factorial * d.descFactorial u :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ = _ := Nat.factorial_mul_descFactorial (by omega)
  have hlog : Real.log ((u : ℝ)^u) ≤ Real.log d.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  have hh := mul_le_mul hju' hl (Real.log_nonneg hj') (by positivity)
  linarith only [hh,hlog]

private lemma log_j (j : ℕ) (hj : 100000000 ≤ j) : 16 ≤ Real.log j := by
  have hj' : (100000000 : ℝ) ≤ j := by exact_mod_cast hj
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (j : ℝ))).mpr
  calc
    _ = (Real.exp 1)^16 := by rw [Real.exp_one_pow]; norm_num
    _ ≤ (3 : ℝ)^16 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 16
    _ ≤ _ := by linarith only [hj']

/-- The two integer counts give (16) with b = 1/1000. -/
theorem conclusion (n j C B : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hl : Real.log n ≤ (j : ℝ)) (hu : (j : ℝ) ≤ (n : ℝ)^((999 : ℝ)/1000)+1)
    (hC : 1 ≤ C) (hc : (j - 2*⌊Real.log n/2000⌋₊).factorial ≤ n*C^25)
    (hB : n.descFactorial j * C ≤ 2*B) :
    (j : ℝ)*Real.log n + (1/1000 : ℝ)*j*Real.log j ≤ Real.log B := by
  obtain ⟨hN,_,_,hlog⟩ := complement n j hn hL hu
  have ht := (index_size j _ hL hl).1
  let d := j - 2*⌊Real.log n/2000⌋₊
  have hd : 2*(j/3) ≤ d := by unfold d; omega
  have hj : 100000000 ≤ j := by
    have hh : (100000000 : ℝ) ≤ j := hL.trans hl
    exact_mod_cast hh
  have hfac := factorial_log j d hj hd
  have hdesc : 0 < n.descFactorial j := Nat.descFactorial_pos.mpr (by omega)
  have hB' : 0 < B := by
    have hh := (Nat.mul_pos hdesc (show 0 < C from hC)).trans_le hB
    omega
  have hfact : Real.log d.factorial ≤ Real.log ((n : ℝ) * (C : ℝ)^25) := by
    have hp := Nat.factorial_pos d
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show d.factorial ≤ n*C^25 from hc)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hfact
  push_cast at hfact
  have hcnt : Real.log ((n.descFactorial j : ℝ) * C) ≤ Real.log (2 * (B : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hB)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num)
    (by positivity)] at hcnt
  have hfall : (j : ℝ) * (Real.log n - 1/1000) ≤ Real.log (n.descFactorial j) := by
    have hprev : (n-j)^j ≤ n.descFactorial j :=
      (Nat.pow_le_pow_left (show n-j ≤ n+1-j by omega) _).trans
        (Nat.pow_sub_le_descFactorial n j)
    have hh : Real.log (((n-j : ℕ) : ℝ)^j) ≤ Real.log (n.descFactorial j) := by
      have hp : 0 < n-j := by omega
      exact Real.log_le_log (by positivity) (by exact_mod_cast hprev)
    rw [Real.log_pow] at hh
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)).trans hh
  have hlarge := mul_le_mul_of_nonneg_left (log_j j hj) (Nat.cast_nonneg j)
  linarith only [hfac,hfact,hcnt,hfall,hlarge,hl,hL,log_two_bounds.2]

end
end Twelve


end

-- OrbitMerge.lean
section

/-! # From a relative mixing bound on pairs to transitivity -/
open Finset Law LowDegree
namespace Twelve
noncomputable section

lemma normal_step {N b c δ : ℝ} (hN : 2 ≤ N) (hb : 1 ≤ b) (hb' : b ≤ N)
    (hd : 0 ≤ δ) (hc : c ≤ (1+δ)*(1+(b-1)^2/(N-1))) :
    (c-1)/(N-1) ≤ ((b-1)/(N-1))^2 + 2*δ := by
  have hn : 0 < N-1 := by linarith
  have hu : (b-1)^2/(N-1) ≤ N-1 := by
    rw [div_le_iff₀ hn,← pow_two]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have ht : 1+(b-1)^2/(N-1) ≤ 2*(N-1) := by linarith
  rw [div_le_iff₀ hn,add_mul,div_pow,show (b-1)^2/(N-1)^2*(N-1) = (b-1)^2/(N-1) by
    field_simp]
  linarith only [hc,mul_le_mul_of_nonneg_left ht hd]

variable {X : Type*} [Fintype X] [DecidableEq X]

def PairMix (p : Prob X) : Prop :=
  ∀ x y : Tuple X 2, |(Fintype.card (Tuple X 2) : ℝ)*p.imageMass x y - 1| ≤
        (Fintype.card X : ℝ)^(-2 : ℝ)

def ratio (L : List (Equiv.Perm X)) : ℝ :=
  (blocks (orbits L) - 1) / ((Fintype.card X:ℝ) - 1)

theorem merge_one (p : Prob X) (hn : 2 ≤ Fintype.card X) (hp : PairMix p)
    (L : List (Equiv.Perm X)) :
    ∃ g, p.w g ≠ 0 ∧ ratio (g::L) ≤ ratio L ^ 2 + 2 * (Fintype.card X:ℝ)^(-2:ℝ) := by
  obtain ⟨g,hg,he⟩ := score_choice p hn hp (kernel (orbits L)) (k_nn _) (k_sum _)
  simp only [k_diag] at he
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  refine ⟨g,hg,?_⟩
  exact normal_step (by exact_mod_cast hn) (blocks_pos _ x) (blocks_le _)
    (by positivity) ((orbit_bound L g).trans he)


/-- A list of 23 supported permutations suffices. Repetitions are harmless. -/
theorem merge_orbits (p : Prob X) (hn : 2 ≤ Fintype.card X)
    (hL : 1000000 ≤ Real.log (Fintype.card X)) (hp : PairMix p)
    (L : List (Equiv.Perm X))
    (hinit : blocks (orbits L) ≤ 1 + ((Fintype.card X:ℝ)-1) *
      (Fintype.card X:ℝ)^(-(1:ℝ)/10000)) :
    ∃ H : List (Equiv.Perm X), H.length = 23 ∧ (∀ g ∈ H, p.w g ≠ 0) ∧
      ∀ x y, (orbits (H ++ L)).r x y := by
  choose pick hsup hstep using merge_one p hn hp
  let hist : ℕ → List (Equiv.Perm X) := Nat.rec [] (fun _ H => pick (H ++ L) :: H)
  have hhist (i : ℕ) : (hist i).length = i ∧ ∀ g ∈ hist i, p.w g ≠ 0 := by
    induction i with
    | zero => simp [hist]
    | succ i ih =>
      change (pick (hist i ++ L) :: hist i).length = i+1 ∧
        ∀ g ∈ pick (hist i ++ L) :: hist i, p.w g ≠ 0
      rw [List.length_cons,ih.1]
      exact ⟨rfl,fun g hg => (List.mem_cons.mp hg).elim
        (fun he => he.symm ▸ hsup _) (ih.2 g)⟩
  let f := fun i => ratio (hist i ++ L)
  have hn' : 0 < (Fintype.card X:ℝ)-1 := by
    linarith [show (2:ℝ) ≤ Fintype.card X by exact_mod_cast hn]
  have h0 : f 0 ≤ (Fintype.card X:ℝ)^(-(1:ℝ)/10000) := by
    change ratio L ≤ _
    rw [ratio,div_le_iff₀ hn']
    linarith only [hinit]
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  have hpos (i) : 0 ≤ f i :=
    div_nonneg (sub_nonneg.mpr (blocks_pos _ x)) hn'.le
  have he := orbit_iteration _ hn hL f h0 hpos (fun i _ => hstep (hist i ++ L))
  unfold f ratio at he
  rw [mul_div_cancel₀ _ hn'.ne'] at he
  exact ⟨hist 23,(hhist 23).1,(hhist 23).2,transitive_of_lt (by linarith only [he])⟩

end
end Twelve


end

-- BinaryWords.lean
section

/-!
# Distinct binary words in two permutations

Rotate a cycle of t pairs in both generators. One generator also
interchanges the two entries as they leave position zero. Starting at
zero reads the first letter, since the next t-1 steps never leave zero
again. Cancelling the first generator then recovers the rest of the word.
-/

namespace Twelve

section
variable (t d : ℕ) [NeZero t]

private def generator (b : Bool) : Equiv.Perm ((Fin t × Bool) ⊕ Fin d) :=
  let cycle : Equiv.Perm (Fin t × Bool) := {
    toFun := fun p => (p.1 + 1, if p.1 = 0 ∧ b = true then !p.2 else p.2)
    invFun := fun p => (p.1 - 1, if p.1 - 1 = 0 ∧ b = true then !p.2 else p.2)
    left_inv := by
      rintro ⟨i,c⟩
      by_cases h : i = 0 ∧ b = true <;> simp [h]
    right_inv := by
      rintro ⟨i,c⟩
      refine Prod.ext (sub_add_cancel _ _) ?_
      by_cases h : i - 1 = 0 ∧ b = true <;> simp [h]
  }
  Equiv.sumCongr cycle (Equiv.refl _)

private lemma generator_inl (b c : Bool) (i : Fin t) :
    generator t d b (.inl (i,c)) =
      .inl (i+1, if i = 0 ∧ b = true then !c else c) := rfl

private def readBit : ((Fin t × Bool) ⊕ Fin d) → Bool
  | .inl p => p.2
  | .inr _ => false

/-- The rightmost factor acts first. -/
private def run (l : List Bool) : Equiv.Perm ((Fin t × Bool) ⊕ Fin d) :=
  (l.reverse.map (generator t d)).prod

private lemma run_cons (b : Bool) (l : List Bool) :
    run t d (b :: l) = run t d l * generator t d b := by
  simp [run, List.prod_append]

private lemma tail_preserves (l : List Bool) (i : Fin t) (c : Bool)
    (hl : i.val + l.length + 1 ≤ t) :
    readBit t d (run t d l (.inl (i+1,c))) = c := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons] at hl
    have hv : (i+1).val = i.val + 1 :=
      Fin.val_add_one_of_lt' (i := i) (by omega)
    have hn : i+1 ≠ 0 := by
      intro he
      rw [he,Fin.val_zero] at hv
      omega
    rw [run_cons,Equiv.Perm.mul_apply,generator_inl,if_neg (fun h => hn h.1)]
    exact ih (i+1) (by omega)

private lemma read_head (b : Bool) (l : List Bool) (hl : (b::l).length ≤ t) :
    readBit t d (run t d (b::l) (.inl (0,false))) = b := by
  rw [run_cons,Equiv.Perm.mul_apply,generator_inl]
  have he : (if (0:Fin t) = 0 ∧ b = true then !false else false) = b := by
    cases b <;> simp
  rw [he]
  exact tail_preserves t d l 0 b (by simpa using hl)


private lemma run_inj (u v : List Bool) (he : u.length = v.length) (hu : u.length ≤ t)
    (h : run t d u = run t d v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at he
    | cons c v =>
      have hb : b = c := by
        rw [← read_head t d b u hu,h,read_head t d c v (he ▸ hu)]
      subst c
      rw [run_cons,run_cons] at h
      have hl : u.length = v.length := Nat.succ.inj he
      exact congrArg (List.cons b) (ih v hl (Nat.le_of_succ_le hu)
        (mul_right_cancel h))

end

theorem binary_words (t d : ℕ) (ht : 1 ≤ t) :
    ∃ h : Bool → Equiv.Perm ((Fin t × Bool) ⊕ Fin d),
      (∀ b v, h b (.inr v) = .inr v) ∧
      ∃ words : (Fin t → Bool) → List Bool, (∀ w, (words w).length ≤ t) ∧
        Function.Injective (fun w => ((words w).map h).prod) := by
  let : NeZero t := ⟨by omega⟩
  refine ⟨generator t d,fun _ _ => rfl,fun w => (List.ofFn w).reverse,
    fun w => by simp,?_⟩
  intro u v he
  apply List.ofFn_injective
  exact run_inj t d _ _ (by simp) (by simp) he

end Twelve



end

-- FullAction.lean
section

/-! # Realizing all permutations of the positions in a tuple -/

namespace Twelve
open Finset LowDegree WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {U j : ℕ}

/-- More than half of all tuples are images of x. The same holds after
reindexing their coordinates, so the two sets have a common tuple. -/
theorem full_action (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (τ : Equiv.Perm (Fin j)) :
    ∃ g ∈ WordBall.ball S (2*U), ∀ a, g (x a) = x (τ a) := by
  let A := Eleven.imagesOf S U x
  let reindex : Tuple V j → Tuple V j := fun y => τ.toEmbedding.trans y
  have hi : Function.Injective reindex := by
    intro y z he
    apply Function.Embedding.ext
    intro b
    obtain ⟨a,rfl⟩ := τ.surjective b
    exact congrArg (fun u : Tuple V j => u a) he
  have hpos : 0 < (A ∩ A.image reindex).card := by
    have he := card_union_add_card_inter A (A.image reindex)
    rw [card_image_of_injective _ hi] at he
    have hu := card_le_univ (A ∪ A.image reindex)
    change Fintype.card (Tuple V j) < 2*A.card at hx
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hpos
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  obtain ⟨a,haS,rfl⟩ := mem_image.mp ha
  obtain ⟨z,hz,he⟩ := mem_image.mp hb
  obtain ⟨b,hbS,rfl⟩ := mem_image.mp hz
  refine ⟨b⁻¹*a,quotient_mem hs haS hbS,?_⟩
  intro c
  have hc : b (x (τ c)) = a (x c) := congrArg (fun u : Tuple V j => u c) he
  change b.symm (a (x c)) = _
  rw [← hc,b.symm_apply_apply]

end Twelve



end

-- Seeds.lean
section

/-!
# Two letters and a family of permutations commuting on the prefix

The two letters use the first 2t positions, leaving the other positions
for a full symmetric group. We realize each permutation separately in
the ball. Only their restrictions to the prefix need to commute.
-/

namespace Twelve
open LowDegree Finset WordBall Complement

section
variable {α β : Type*}

private def onRight (α : Type*) (a : Equiv.Perm β) : Equiv.Perm (α ⊕ β) :=
  Equiv.sumCongr (Equiv.refl _) a

private lemma disjoint_actions (a : Equiv.Perm β) (h : Equiv.Perm (α ⊕ β))
    (hf : ∀ y, h (.inr y) = .inr y) (u : α ⊕ β) :
    onRight α a (h u) = h (onRight α a u) := by
  cases u with
  | inr y =>
    rw [hf]
    exact (hf (a y)).symm
  | inl x =>
    change onRight α a (h (.inl x)) = h (.inl x)
    cases he : h (.inl x) with
    | inl z => rfl
    | inr y => exact (Sum.inl_ne_inr (h.injective (he.trans (hf y).symm))).elim

private lemma word_action (e : α → β) (H : Bool → Equiv.Perm α)
    (h : Bool → Equiv.Perm β) (he : ∀ b u, h b (e u) = e (H b u))
    (l : List Bool) (u : α) :
    (l.map h).prod (e u) = e ((l.map H).prod u) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih,he]
    rfl

end

variable {V : Type*} [Fintype V] [DecidableEq V] {j U : ℕ}
  {S : Finset (Equiv.Perm V)}

private lemma preserves_outside (x : Tuple V j) (h : Equiv.Perm V)
    (τ : Equiv.Perm (Fin j)) (he : ∀ l, h (x l) = x (τ l)) (a : V) :
    a ∈ outside x ↔ h a ∈ outside x := by
  rw [mem_outside,mem_outside]
  constructor
  · intro ha k
    obtain ⟨l,rfl⟩ := τ.surjective k
    exact fun hh => ha l (h.injective (hh.trans (he l).symm))
  · intro ha l hh
    exact ha (τ l) ((congrArg h hh).trans (he l))


theorem seeds (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (t : ℕ) (ht : 1 ≤ t) (htj : 2*t ≤ j) :
    ∃ (h : Bool → Equiv.Perm V) (g : Bool → Equiv.Perm ↥(outside x))
      (v : Equiv.Perm (Fin (j-2*t)) → Equiv.Perm V) (words : (Fin t → Bool) → List Bool),
      (∀ b, h b ∈ ball S (2*U)) ∧
      (∀ b a, (g b a).val = h b a.val) ∧
      Function.Injective v ∧
      (∀ a, v a ∈ ball S (2*U)) ∧
      (∀ a b l, v a (h b (x l)) = h b (v a (x l))) ∧
      (∀ w, (words w).length ≤ t) ∧
      Function.Injective (fun w => ((words w).map h).prod) ∧
      (∀ a, ∃ τ : Equiv.Perm (Fin j), ∀ l, v a (x l) = x (τ l)) := by
  let A := (Fin t × Bool) ⊕ Fin (j-2*t)
  let e : A ≃ Fin j := Fintype.equivOfCardEq (by
    simp only [A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega)
  let act (σ : Equiv.Perm A) : Equiv.Perm (Fin j) := e.symm.trans (σ.trans e)
  let L (σ : Equiv.Perm A) := Classical.choose (full_action hs x hx (act σ))
  have hmem (σ : Equiv.Perm A) : L σ ∈ ball S (2*U) :=
    (Classical.choose_spec (full_action hs x hx (act σ))).1
  have hact (σ : Equiv.Perm A) (l : Fin j) : L σ (x l) = x (act σ l) :=
    (Classical.choose_spec (full_action hs x hx (act σ))).2 l
  have hL (σ : Equiv.Perm A) (u : A) : L σ (x (e u)) = x (e (σ u)) := by
    rw [hact]
    simp [act]
  have hLi : Function.Injective L := by
    intro σ τ he
    apply Equiv.ext
    intro u
    apply e.injective
    apply x.injective
    rw [← hL,← hL,he]
  obtain ⟨H,hfix,words,hlen,hinj⟩ := binary_words t (j-2*t) ht
  let g (b : Bool) : Equiv.Perm ↥(outside x) :=
    (L (H b)).subtypeEquiv (preserves_outside x _ (act (H b)) (hact (H b)))
  let R := onRight (Fin t × Bool) (β := Fin (j-2*t))
  refine ⟨fun b => L (H b),g,fun a => L (R a),words,fun _ => hmem _,
    fun _ _ => rfl,?_,fun _ => hmem _,?_,hlen,?_,fun a => ⟨act (R a),hact _⟩⟩
  · intro a b hab
    apply Equiv.ext
    intro y
    exact Sum.inr.inj (congrArg (fun f : Equiv.Perm A => f (.inr y)) (hLi hab))
  · intro a b l
    obtain ⟨u,rfl⟩ := e.surjective l
    rw [hL,hL,hL,hL]
    exact congrArg (fun y => x (e y)) (disjoint_actions a (H b) (hfix b) u)
  · intro w w' he
    apply hinj
    apply Equiv.ext
    intro u
    apply e.injective
    apply x.injective
    have hw := word_action (fun y : A => x (e y)) H (fun b => L (H b))
      (fun b => hL (H b)) (words w) u
    have hw' := word_action (fun y : A => x (e y)) H (fun b => L (H b))
      (fun b => hL (H b)) (words w') u
    exact hw.symm.trans ((congrArg (fun f : Equiv.Perm V => f (x (e u))) he).trans hw')

end Twelve



end

-- ConjugateCount.lean
section

/-!
# Counting commutators in a tuple stabilizer

The code of v records the inverse image of a chosen point off the
tuple and one commutator for each h in H. Equality of the codes forces
the quotient to fix all remaining points, hence to be the identity.
-/

open Finset LowDegree WordBall Complement BoundaryDecay
namespace Twelve
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {S : Finset (Equiv.Perm V)} {U j : ℕ}

def Connected (x : Tuple V j) (H : List (Equiv.Perm V)) : Prop :=
  ∀ P : ↥(outside x) → Prop,
    (∀ h ∈ H, ∀ a b : ↥(outside x), h a.val = b.val → (P a ↔ P b)) →
    ∀ a b, P a ↔ P b

private def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (8*U)).filter (fun g => onTuple j g x = x)

/-- Each tuple image has at least as many representatives as there
are short words fixing the original tuple. -/
private theorem product_count (x : Tuple V j) :
    (Eleven.imagesOf S U x).card * (stab S U x).card ≤ (ball S (10*U)).card := by
  let Y := Eleven.imagesOf S U x
  have hy (y : ↥Y) : ∃ g ∈ ball S U, onTuple j g x = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S U x) → ↥(ball S (10*U)) :=
    fun a => ⟨g a.1 * a.2.val, ball_mono (by omega : U + 8*U ≤ 10*U)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥(stab S U x)) : onTuple j (f a).val x = a.1.val := by
    change onTuple j (g a.1 * a.2.val) x = _
    rw [onTuple_mul, (mem_filter.mp a.2.property).2, he]
  have hinj : Function.Injective f := by
    rintro ⟨y,a⟩ ⟨z,b⟩ h
    have hyz : y = z := Subtype.ext ((hf (y,a)).symm.trans
      ((congrArg (fun t => onTuple j t.val x) h).trans (hf (z,b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

private def comm (v h : Equiv.Perm V) := (v*h)⁻¹ * (h*v)

private theorem comm_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (v h : Equiv.Perm V) (hv : v ∈ ball S (2*U)) (hh : h ∈ ball S (2*U))
    (he : ∀ t, v (h (x t)) = h (v (x t))) :
    comm v h ∈ stab S U x := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact ball_mono (by omega : 2*(2*U + 2*U) ≤ 8*U)
      (quotient_mem hs (WordBall.mul_mem hh hv) (WordBall.mul_mem hv hh))
  · have hfix : onTuple j (h*v) x = onTuple j (v*h) x :=
      Function.Embedding.ext fun t => (he t).symm
    rw [comm, onTuple_mul, hfix, ← onTuple_mul, inv_mul_cancel, onTuple_one]

omit [Fintype V] [DecidableEq V] in
private theorem commute {a b h : Equiv.Perm V} (he : comm a h = comm b h) :
    (b*a⁻¹)*h = h*(b*a⁻¹) := by
  simp only [comm, mul_inv_rev, mul_assoc] at he
  have he' : a⁻¹ * (h*a) = b⁻¹ * (h*b) := mul_left_cancel he
  suffices ((b*a⁻¹)*h)*a = (h*(b*a⁻¹))*a from mul_right_cancel this
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [he', mul_inv_cancel_left]

private theorem quotient_eq_one (x : Tuple V j) (H : List (Equiv.Perm V))
    (hc : Connected x H) (t : ↥(outside x)) (d : Equiv.Perm V)
    (hd : d ∈ ball S (4*U)) (ht : d t.val = t.val)
    (hcomm : ∀ h ∈ H, d*h = h*d)
    (hf : ∀ g ∈ ball S (4*U), g ≠ 1 → (fixed g).card < Fintype.card V-j) :
    d = 1 := by
  let P (a : ↥(outside x)) := d a.val = a.val
  have step : ∀ h ∈ H, ∀ a b : ↥(outside x), h a.val = b.val → (P a ↔ P b) := by
    intro h hh a b hab
    have he : d (h a.val) = h (d a.val) := congrArg (fun g : Equiv.Perm V => g a.val) (hcomm h hh)
    unfold P
    rw [← hab, he, h.injective.eq_iff]
  have hsubset : outside x ⊆ fixed d := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(hc P step t ⟨a,ha⟩).mp ht⟩
  by_contra hne
  have hle := card_le_card hsubset
  rw [← Fintype.card_coe, Complement.card] at hle
  exact (hf d hd hne).not_ge hle

theorem conjugate_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (hn : 0 < Fintype.card V-j)
    (hf : ∀ g ∈ ball S (4*U), g ≠ 1 → (fixed g).card < Fintype.card V-j)
    (H : List (Equiv.Perm V)) (hlen : H.length = 25)
    (hb : ∀ h ∈ H, h ∈ ball S (2*U)) (hc : Connected x H)
    (v : ι → Equiv.Perm V) (hv : Function.Injective v)
    (hvB : ∀ a, v a ∈ ball S (2*U))
    (hcomm : ∀ a, ∀ h ∈ H, ∀ t, v a (h (x t)) = h (v a (x t))) :
    ∃ C : ℕ, 1 ≤ C ∧ Fintype.card ι ≤ Fintype.card V * C^25 ∧
      (Fintype.card V).descFactorial j * C ≤ 2*(ball S (10*U)).card := by
  refine ⟨(stab S U x).card, ?_, ?_, ?_⟩
  · exact card_pos.mpr ⟨1,mem_filter.mpr ⟨one_mem _ _,onTuple_one _ _⟩⟩
  · obtain ⟨t⟩ : Nonempty ↥(outside x) :=
      Fintype.card_pos_iff.mp (by rw [Complement.card]; exact hn)
    let code (a : ι) : V × (Fin H.length → ↥(stab S U x)) :=
      ((v a)⁻¹ t.val, fun i => ⟨comm (v a) (H.get i),
        comm_mem hs x _ _ (hvB a) (hb _ (H.get_mem i)) (hcomm a _ (H.get_mem i))⟩)
    have hinj : Function.Injective code := by
      intro a b he
      have ht : (v a)⁻¹ t.val = (v b)⁻¹ t.val := congrArg Prod.fst he
      have hbase : (v b * (v a)⁻¹) t.val = t.val := by
        change v b ((v a)⁻¹ t.val) = t.val
        rw [ht]
        exact (v b).apply_symm_apply _
      have heq (h) (hh : h ∈ H) : (v b * (v a)⁻¹)*h = h*(v b * (v a)⁻¹) := by
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hh
        apply commute
        exact congrArg Subtype.val (congrFun (congrArg Prod.snd he) i)
      have hball : v b * (v a)⁻¹ ∈ ball S (4*U) :=
        ball_mono (by omega : 2*U + 2*U ≤ 4*U)
          (WordBall.mul_mem (hvB b) (inv_mem hs (hvB a)))
      have hone := quotient_eq_one x H hc t _ hball hbase heq hf
      exact hv (mul_inv_eq_one.mp hone).symm
    have hcard := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hlen, Fintype.card_coe] at hcard
    exact hcard
  · rw [WordBall.label_card] at hx
    refine (Nat.mul_le_mul_right _ hx.le).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (product_count x)

end
end Twelve


end

-- OrbitSeedCount.lean
section

/-!
# Counting the initial orbits

Where the images of x are distinct, its class has at least as many
elements as the index set. At any other x, one ordered pair of unequal
indices suffices to pay for its entire contribution to the class count.
-/

open Finset
namespace Twelve

theorem seed_count {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq X] [DecidableEq ι] (E : Setoid X) (f : ι → X → X)
    (hM : 0 < Fintype.card ι) (hrel : ∀ i x, E.r x (f i x))
    (F : ℝ) (hF : 0 ≤ F)
    (hfix : ∀ i j, i ≠ j → ((univ.filter (fun x => f i x = f j x)).card : ℝ) ≤ F) :
    blocks E ≤ (Fintype.card X : ℝ) / (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ)^2 * F := by
  let collision (p : ι × ι) (x : X) :=
    if p.1 ≠ p.2 ∧ f p.1 x = f p.2 x then (1 : ℝ) else 0
  have hpos (p : ι × ι) (x : X) : 0 ≤ collision p x := by
    unfold collision
    split <;> norm_num
  have hpair (p : ι × ι) : (∑ x, collision p x) ≤ F := by
    by_cases hp : p.1 = p.2
    · simpa [collision,hp] using hF
    · simp only [collision,ne_eq,hp,not_false_eq_true,true_and]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact hfix _ _ hp
  have hpoint (x : X) :
      weight E x ≤ (Fintype.card ι : ℝ)⁻¹ + ∑ p, collision p x := by
    by_cases h : Function.Injective (fun i => f i x)
    · let g : ι ↪ ↥(cls E x) :=
        ⟨fun i => ⟨f i x,(mem_cls _ _ _).mpr (hrel i x)⟩,
          fun _ _ he => h (congrArg Subtype.val he)⟩
      have hm : Fintype.card ι ≤ (cls E x).card := by
        simpa using Fintype.card_le_of_embedding g
      exact le_add_of_le_of_nonneg
        (inv_anti₀ (by exact_mod_cast hM) (by exact_mod_cast hm))
        (sum_nonneg (fun p _ => hpos p x))
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨i,j,he,hij⟩ := h
      have hone : collision (i,j) x = 1 := by simp [collision,hij,he]
      refine le_add_of_nonneg_of_le (by positivity) ((weight_le E x).trans ?_)
      rw [← hone]
      exact single_le_sum (fun p _ => hpos p x) (mem_univ (i,j))
  refine (sum_le_sum (s := univ) (fun x _ => hpoint x)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,sum_comm]
  apply add_le_add le_rfl
  refine (sum_le_sum (s := univ) (fun p _ => hpair p)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,sq]

end Twelve


end

-- FewOrbits.lean
section

/-!
# The two initial generators on the unused points

The longer binary products are used only to estimate the initial orbit
count. The subsequent tuple of commutators will use the generators themselves.
-/

open Finset LowDegree WordBall Complement BoundaryDecay
namespace Twelve
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {U t j : ℕ}

lemma word_length {h : Bool → Equiv.Perm V} (hb : ∀ b, h b ∈ ball S (2*U))
    (l : List Bool) : (l.map h).prod ∈ ball S (2*U*l.length) := by
  induction l with
  | nil => exact one_mem _ _
  | cons b l ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.map_cons,List.prod_cons]
    exact mul_mem (hb b) ih

lemma word_restrict (x : Tuple V j) (h : Bool → Equiv.Perm V)
    (g : Bool → Equiv.Perm ↥(outside x)) (hg : ∀ b a, (g b a).val = h b a.val)
    (l : List Bool) (a : ↥(outside x)) :
    ((l.map g).prod a).val = (l.map h).prod a.val := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,hg,ih]

omit [Fintype V] [DecidableEq V] in
lemma word_rel (g : Bool → Equiv.Perm V) (l : List Bool) (a : V) :
    (orbits [g false,g true]).r a ((l.map g).prod a) := by
  induction l with
  | nil => exact (orbits _).refl a
  | cons b l ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    exact (orbits _).trans ih (gen_rel (by cases b <;> simp) _)


theorem few_orbits (hs : ∀ a ∈ S, a⁻¹ ∈ S)
    (x : Tuple V j) (h : Bool → Equiv.Perm V) (g : Bool → Equiv.Perm ↥(outside x))
    (hb : ∀ b, h b ∈ ball S (2*U)) (hg : ∀ b a, (g b a).val = h b a.val)
    (words : (Fin t → Bool) → List Bool) (hw : ∀ w, (words w).length ≤ t)
    (hinj : Function.Injective (fun w => ((words w).map h).prod))
    (F : ℝ) (hF : 0 ≤ F)
    (hfix : ∀ a ∈ ball S (2*(2*U*t)), a ≠ 1 → ((fixed a).card:ℝ) ≤ F) :
    let M : ℕ := 2^t
    blocks (orbits [g false,g true]) ≤
      ((Fintype.card V-j:ℕ):ℝ) / M + (M:ℝ)^2 * F := by
  let f (w : Fin t → Bool) (a : ↥(outside x)) := ((words w).map g).prod a
  let P (w : Fin t → Bool) := ((words w).map h).prod
  have hmem (w) : P w ∈ ball S (2*U*t) :=
    ball_mono (Nat.mul_le_mul_left _ (hw w)) (word_length hb (words w))
  have hpair (u v : Fin t → Bool) (hne : u ≠ v) :
      ((univ.filter (fun a => f u a = f v a)).card:ℝ) ≤ F := by
    have hu : (P v)⁻¹ * P u ≠ 1 := fun he => hne (hinj (inv_mul_eq_one.mp he).symm)
    have hr := hfix _ (quotient_mem hs (hmem u) (hmem v)) hu
    refine le_trans ?_ hr
    rw [← agreements_eq]
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun a : ↥(outside x) => a.val) ?_ Subtype.val_injective.injOn
    intro a ha
    have e := congrArg Subtype.val (mem_filter.mp ha).2
    apply RestrictedQuotient.mem_agreements.mpr
    simpa only [f,word_restrict x h g hg] using e
  have hc := seed_count (orbits [g false,g true]) f Fintype.card_pos
    (fun w a => word_rel g (words w) a) F hF hpair
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Complement.card] using hc

end
end Twelve


end

-- TupleGenerators.lean
section

/-! # Lifting the orbit-merging choices to words in the original ball -/
open Finset LowDegree Law WordBall Complement
namespace Twelve
noncomputable section
variable {V ι : Type*} [Fintype V] [DecidableEq V]
    {j U : ℕ} {S : Finset (Equiv.Perm V)}

/-- A law on the complement together with a short lift of each supported permutation. -/
def ShortLifts (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j)
    (p : Prob ↥(outside x)) : Prop :=
  ∀ g, p.w g ≠ 0 → ∃ a ∈ ball S U, (∀ l, a (x l) = x l) ∧
    ∀ z : ↥(outside x), (g z).val = a z.val

theorem generators (x : Tuple V j) (p : Prob ↥(outside x)) (hlift : ShortLifts S (2*U) x p)
    (h : Bool → Equiv.Perm V) (g : Bool → Equiv.Perm ↥(outside x))
    (hb : ∀ b, h b ∈ ball S (2*U)) (hg : ∀ b a, (g b a).val = h b a.val)
    (v : ι → Equiv.Perm V)
    (hv : ∀ a, ∃ τ : Equiv.Perm (Fin j), ∀ l, v a (x l) = x (τ l))
    (hc : ∀ a b l, v a (h b (x l)) = h b (v a (x l)))
    (H : List (Equiv.Perm ↥(outside x))) (hlen : H.length = 23)
    (hsup : ∀ m ∈ H, p.w m ≠ 0)
    (ht : ∀ a b, (orbits (H ++ [g false,g true])).r a b) :
    ∃ L : List (Equiv.Perm V), L.length = 25 ∧ (∀ m ∈ L, m ∈ ball S (2*U)) ∧
      Connected x L ∧ ∀ a, ∀ m ∈ L, ∀ l, v a (m (x l)) = m (v a (x l)) := by
  have ha (m : Equiv.Perm ↥(outside x)) : ∃ u : Equiv.Perm V,
      m ∈ H → u ∈ ball S (2*U) ∧ (∀ l, u (x l) = x l) ∧
      ∀ z : ↥(outside x), (m z).val = u z.val := by
    by_cases hm : m ∈ H
    · obtain ⟨u,hu,hfix,he⟩ := hlift m (hsup m hm)
      exact ⟨u,fun _ => ⟨hu,hfix,he⟩⟩
    · exact ⟨1,fun h' => (hm h').elim⟩
  choose u hu using ha
  let L := H.map u ++ [h false,h true]
  refine ⟨L,by simp [L,hlen],?_,?_,?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact (hu a ha).1
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl <;> exact hb _
  · intro P hP a b
    apply ht a b P
    intro m hm z
    rcases List.mem_append.mp hm with hm|hm
    · exact hP (u m) (List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
        z (m z) ((hu m hm).2.2 z).symm
    · have hboth (c : Bool) : P z ↔ P (g c z) :=
        hP (h c) (by cases c <;> simp [L]) z _ (hg c z).symm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl <;> exact hboth _
  · intro a m hm l
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      obtain ⟨τ,hτ⟩ := hv a
      rw [(hu b hb).2.1,hτ,(hu b hb).2.1]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl <;> exact hc _ _ _

end
end Twelve


end

-- OrbitMeaning.lean
section

/-! # The orbit count and transitivity in terms of words in the generators -/
open Finset Law
namespace Twelve
noncomputable section
variable {X : Type*}

/-- Two points in one orbit can be joined by an actual word. -/
theorem word_of_rel {L : List (Equiv.Perm X)} {x y : X} (h : (orbits L).r x y) :
    ∃ W : List (Equiv.Perm X), (∀ g ∈ W, g ∈ L ∨ g⁻¹ ∈ L) ∧ W.prod x = y := by
  let P := fun z => ∃ W : List (Equiv.Perm X), (∀ g ∈ W, g ∈ L ∨ g⁻¹ ∈ L) ∧ W.prod x = z
  have extend (a : Equiv.Perm X) (ha : a ∈ L ∨ a⁻¹ ∈ L) (z : X) (hz : P z) : P (a z) := by
    obtain ⟨W,hW,rfl⟩ := hz
    refine ⟨a::W,?_,rfl⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact ha
    · exact hW b hm
  have hi (g) (hg : g ∈ L) (z : X) : P z ↔ P (g z) := by
    refine ⟨extend g (Or.inl hg) z,?_⟩
    intro hz
    simpa only [show g⁻¹ (g z) = z from g.symm_apply_apply z] using
      extend g⁻¹ (Or.inr (by rwa [inv_inv])) (g z) hz
  exact (h P hi).mp ⟨[],by simp,rfl⟩

variable [Fintype X]

theorem trace_count (E : Setoid X) : blocks E = (Nat.card (Quotient E):ℝ) := by
  classical
  let _ : Fintype (Quotient E) := Fintype.ofSurjective (Quotient.mk E) (by
    intro u
    induction u using Quotient.inductionOn with
    | _ x => exact ⟨x,rfl⟩)
  have h (u : Quotient E) :
      ∑ x, (if Quotient.mk E x = u then weight E x else 0) = 1 := by
    induction u using Quotient.inductionOn with
    | _ y =>
      have he : ∑ x, kernel E x y = 1 := by
        simp_rw [fun x => k_symm E x y]
        exact k_sum E y
      simpa only [kernel,Quotient.eq] using he
  have ht := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun u _ => h u)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  rw [← Nat.card_eq_fintype_card] at ht
  simpa only [blocks,sum_ite_eq,mem_univ,↓reduceIte] using ht

/-- Adding 23 permutations from the support gives transitivity on X. -/
theorem transitive_extension [DecidableEq X] (p : Prob X)
    (hn : 2 ≤ Fintype.card X) (hL : 1000000 ≤ Real.log (Fintype.card X)) (hp : PairMix p)
    (L : List (Equiv.Perm X))
    (hinit : (Nat.card (Quotient (orbits L)):ℝ) ≤ 1 + ((Fintype.card X:ℝ)-1) *
      (Fintype.card X:ℝ)^(-(1:ℝ)/10000)) :
    ∃ H : List (Equiv.Perm X), H.length = 23 ∧ (∀ g ∈ H, p.w g ≠ 0) ∧
      ∀ x y : X, ∃ W : List (Equiv.Perm X),
        (∀ g ∈ W, g ∈ H ++ L ∨ g⁻¹ ∈ H ++ L) ∧ W.prod x = y := by
  rw [← trace_count] at hinit
  obtain ⟨H,hl,hs,ht⟩ := merge_orbits p hn hL hp L hinit
  exact ⟨H,hl,hs,fun x y => word_of_rel (ht x y)⟩

end
end Twelve


end

-- LemmaTwelve.lean
section

/-!
# Lemma 12. Counting conjugates in a tuple stabilizer

The two initial generators act on pairs of marked positions in the
prefix. Their binary words are short enough for the fixed-point bound.
All further generators fix the entire prefix.
-/

open Finset LowDegree Law Law.Prob Complement BoundaryDecay InvariantEntries
open Twelve

namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j U : ℕ}

private lemma lengths {t U : ℕ} {L : ℝ} (h : (4*(t+1):ℝ) ≤ L^12) :
    4*U ≤ ⌊(U:ℝ)*L^12⌋₊ ∧ 2*(2*U*t) ≤ ⌊(U:ℝ)*L^12⌋₊ := by
  have hh : 4*U*(t+1) ≤ ⌊(U:ℝ)*L^12⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg U))
  rw [Nat.mul_add,Nat.mul_one] at hh
  rw [show 2*(2*U*t) = 4*U*t by ring]
  omega

/-- The two initial generators already have radius 2U. Thus the lifts
of the mixing permutations may have radius 2U as well. -/
theorem lemma_twelve_lifts (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hl : Real.log (Fintype.card V) ≤ (j:ℝ))
    (hu : (j:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)+1)
    (x : Tuple V j) (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (p : Prob ↥(outside x)) (hp : PairMix p) (hshort : ShortLifts S (2*U) x p)
    (hfix : ∀ g ∈ ball S ⌊(U:ℝ) * Real.log (Fintype.card V)^12⌋₊, g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)) :
    (j:ℝ) * Real.log (Fintype.card V) + (1/1000:ℝ)*j*Real.log j ≤
      Real.log (ball S (10*U)).card := by
  have hn : 2 ≤ Fintype.card V := by
    by_contra! h'
    have h1 : (Fintype.card V:ℝ) ≤ 1 := by exact_mod_cast (by omega : Fintype.card V ≤ 1)
    linarith only [hL,Real.log_nonpos (Nat.cast_nonneg _) h1]
  let t := ⌊Real.log (Fintype.card V)/2000⌋₊
  let F := (Fintype.card V:ℝ)^((999:ℝ)/1000)
  obtain ⟨htj,ht,hN,hF,hlog,hR,hnum⟩ := sizes _ j hn hL hl hu
  obtain ⟨h4,hword⟩ := lengths (U:=U) hR
  obtain ⟨h,g,v,words,hb,hg,hv,hvB,hc,hw,hi,hτ⟩ := seeds hs x hx t ht htj
  have hstart := few_orbits hs x h g hb hg words hw hi F (by unfold F; positivity)
    (fun a ha he => hfix a (ball_mono hword ha) he)
  have hno : 2 ≤ Fintype.card ↥(outside x) := by rw [Complement.card]; exact hN
  obtain ⟨H,hlen,hsup,htrans⟩ := merge_orbits p hno
    (by rw [Complement.card]; exact hlog) hp [g false,g true]
    (by rw [Complement.card]; exact hstart.trans hnum)
  obtain ⟨L,hsize,hball,hconn,hcomm⟩ :=
    generators x p hshort h g hb hg v hτ hc H hlen hsup htrans
  have hf (a) (ha : a ∈ ball S (4*U)) (he : a ≠ 1) :
      (fixed a).card < Fintype.card V-j :=
    Nat.cast_lt.mp ((hfix a (ball_mono h4 ha) he).trans_lt hF)
  obtain ⟨C,hC,hA,hB⟩ :=
    conjugate_count hs x hx (by omega) hf L hsize hball hconn v hv hvB hcomm
  rw [Fintype.card_perm,Fintype.card_fin] at hA
  exact conclusion _ j C _ hn hL hl hu hC hA hB


/-- Equation (16) from the tuple-image count and the word-supported pair law. -/
theorem lemma_twelve (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hl : Real.log (Fintype.card V) ≤ (j:ℝ))
    (hu : (j:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)+1)
    (x : Tuple V j) (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (u : Prob V) (hub : u.Supported S U) (huf : ∀ g, u.w g ≠ 0 → ∀ l, g (x l) = x l)
    (hpair : ∀ z v : Tuple ↥(outside x) 2,
      |(Fintype.card (Tuple ↥(outside x) 2):ℝ) * u.imageMass (lift x z) (lift x v) - 1| ≤
        ((Fintype.card V-j:ℕ):ℝ)^(-2:ℝ))
    (hfix : ∀ g ∈ ball S ⌊(U:ℝ) * Real.log (Fintype.card V)^12⌋₊, g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)) :
    (j:ℝ) * Real.log (Fintype.card V) + (1/1000:ℝ)*j*Real.log j ≤
      Real.log (ball S (10*U)).card := by
  obtain ⟨p,hp,he⟩ := Eleven.restrict_law x u huf
  refine lemma_twelve_lifts hs hL hl hu x hx p ?_ ?_ hfix
  · intro z v
    rw [he,Complement.card]
    exact hpair z v
  · intro g hg
    obtain ⟨a,ha,ha'⟩ := hp g hg
    exact ⟨a,ball_mono (by omega : U ≤ 2*U) (hub a ha),huf a ha,ha'⟩

/-- Apply Lemma 11 with its original image radius U and law radius 2U. -/
theorem lemma_twelve_from_eleven {r : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hl : Real.log (Fintype.card V) ≤ (j:ℝ))
    (hu : (j:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)+1)
    (hr : 1 ≤ r) (hmix : StabilizerMixing S U j r)
    (hfix : ∀ g ∈ ball S ⌊(U:ℝ) * Real.log (Fintype.card V)^12⌋₊, g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)) :
    (j:ℝ) * Real.log (Fintype.card V) + (1/1000:ℝ)*j*Real.log j ≤
      Real.log (ball S (10*U)).card := by
  obtain ⟨x,hx,u,hub,huf,p,hlift,he⟩ := hmix
  refine lemma_twelve_lifts hs hL hl hu x hx p ?_ ?_ hfix
  · intro z v
    obtain ⟨_,h₂,_⟩ := he 2 (by omega) z v
    have hn : (1:ℝ) ≤ ((Fintype.card V-j:ℕ):ℝ) := by
      have ht := Fintype.card_le_of_injective _ z.injective
      rw [Fintype.card_fin,Complement.card] at ht
      exact_mod_cast (by omega : 1 ≤ Fintype.card V-j)
    rw [Complement.card]
    exact h₂.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  · intro g hg
    obtain ⟨a,ha,ha'⟩ := hlift g hg
    exact ⟨a,hub a ha,huf a ha,ha'⟩

/-- Start directly with the mean total variation estimate used in Lemma 11. -/
theorem lemma_twelve_of_mean {k r : ℕ} {p : Prob V} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hl : Real.log (Fintype.card V) ≤ (j:ℝ))
    (hu : (j:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)+1)
    (hp : p.Supported S U) (hr : 1 ≤ r) (hroom : j + 2*r ≤ k) (hk : k ≤ Fintype.card V)
    (herr : Ten.meanTV p k ≤ (Fintype.card V:ℝ)^(-(40 * (r:ℝ))))
    (hfix : ∀ g ∈ ball S ⌊(U:ℝ) * Real.log (Fintype.card V)^12⌋₊, g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)) :
    (j:ℝ) * Real.log (Fintype.card V) + (1/1000:ℝ)*j*Real.log j ≤
      Real.log (ball S (10*U)).card :=
  lemma_twelve_from_eleven hs hL hl hu hr (stabilizer_mixing hs hp hr hroom hk herr) hfix

end WordBall


end

-- WordPaths.lean
section

/-!
# Paths of two words

Products act from right to left. A nonempty prefix in order of execution
is therefore stored as (i,w), where w is the path to the parent and i
is the last generator applied. A union of two paths counts the common
part once.
-/
open Finset
namespace Thirteen
noncomputable section

abbrev Letter := Fin 3
abbrev Path := List Letter
abbrev Edge := Letter × Path
abbrev Tree := Finset Edge

def visit : Path → Tree
  | [] => ∅
  | i::w => insert (i,w) (visit w)

def valid (T : Tree) : Path → Prop
  | [] => True
  | i::w => (i,w) ∈ T

def Closed (T : Tree) : Prop := ∀ e ∈ T, valid T e.2

lemma valid_mono {T U : Tree} (h : T ⊆ U) {w : Path} (hw : valid T w) : valid U w := by
  cases w with
  | nil => trivial
  | cons i w => exact h hw

lemma valid_visit (w : Path) : valid (visit w) w := by
  cases w <;> simp [valid,visit]

lemma size_visit (w : Path) : (visit w).card ≤ w.length := by
  induction w with
  | nil => simp [visit]
  | cons i w ih =>
    rw [visit,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

lemma closed_visit (w : Path) : Closed (visit w) := by
  induction w with
  | nil => simp [Closed,visit]
  | cons i w ih =>
    rw [visit]
    intro e he
    apply valid_mono (subset_insert (i,w) (visit w))
    rcases mem_insert.mp he with rfl|h
    · exact valid_visit _
    · exact ih _ h

lemma closed_union {T U : Tree} (ht : Closed T) (hu : Closed U) : Closed (T ∪ U) := by
  intro e he
  rcases mem_union.mp he with h|h
  · exact valid_mono subset_union_left (ht e h)
  · exact valid_mono subset_union_right (hu e h)

def fiber (T : Tree) (i : Letter) := T.filter (fun e => e.1 = i)

lemma fiber_size (T : Tree) (i : Letter) : (fiber T i).card ≤ T.card :=
  card_filter_le _ _

lemma total_edges (T : Tree) : ∑ i, (fiber T i).card = T.card := by
  unfold fiber
  simpa using sum_card_fiberwise_eq_card_filter T univ (fun a : Edge => a.1)

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree} {x : X}

abbrev Assignment (T : Tree) (x : X) := ↥T ↪ ↥(univ.erase x)

lemma assignment_card (T : Tree) (x : X) :
    Fintype.card (Assignment T x) = (Fintype.card X - 1).descFactorial T.card := by
  unfold Assignment
  rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe,
    card_erase_of_mem (mem_univ x),card_univ]

def atPath (a : Assignment T x) : Path → X
  | [] => x
  | i::w => if h : (i,w) ∈ T then (a ⟨(i,w),h⟩).val else x

lemma at_edge (a : Assignment T x) {i : Letter} {w : Path} (h : (i,w) ∈ T) :
    atPath a (i::w) = (a ⟨(i,w),h⟩).val := by simp [atPath,h]

lemma edge_ne (a : Assignment T x) {i : Letter} {w : Path} (h : (i,w) ∈ T) :
    atPath a (i::w) ≠ x := by
  rw [at_edge a h]
  exact (mem_erase.mp (a ⟨(i,w),h⟩).property).1

lemma path_injective (a : Assignment T x) {u v : Path} (hu : valid T u) (hv : valid T v)
    (he : atPath a u = atPath a v) : u = v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v => exact (edge_ne a hv he.symm).elim
  | cons i u =>
    cases v with
    | nil => exact (edge_ne a hu he).elim
    | cons j v =>
      rw [at_edge a hu,at_edge a hv] at he
      have h : (i,u) = (j,v) := congrArg Subtype.val (a.injective (Subtype.ext he))
      exact congrArg (fun e : Edge => e.1 :: e.2) h

def run (g : Letter → Equiv.Perm X) (w : Path) (x : X) := (w.map g).prod x

omit [Fintype X] [DecidableEq X] in
lemma run_cons (g : Letter → Equiv.Perm X) (i : Letter) (w : Path) (x : X) :
    run g (i::w) x = g i (run g w x) := by
  simp [run]

omit [Fintype X] [DecidableEq X] in
lemma run_orbit (g : Letter → Equiv.Perm X) (w : Path) (x : X) :
    (Twelve.orbits (List.ofFn g)).r x (run g w x) := by
  induction w with
  | nil => simp [run]
  | cons i w ih =>
    rw [run_cons]
    exact (Twelve.orbits _).trans ih (Twelve.gen_rel (List.mem_ofFn.mpr ⟨i,rfl⟩) _)

end
end Thirteen



end
