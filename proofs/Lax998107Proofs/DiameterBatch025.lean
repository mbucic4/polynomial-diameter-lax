import Lax998107Proofs.DiameterBatch019
import Lax998107Proofs.DiameterBatch024
import Lax998107Proofs.DiameterBatch023
import Mathlib.Tactic.FinCases

namespace Lax998107Proofs

-- DistLocal.lean
section

/-! # Transferring moments from the uniform law

A power of a sum of bounded functions, each depending on one new
coordinate, can be compared to its uniform expectation one term at a
time. The same expansion handles repeated indices. -/
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {e : ℝ}
  {k : ℕ}

def LocalOn (S : Finset V) (F : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ z ∈ S, g z = h z) → F g = F h

theorem err_of_close (hc : Five.Close σ k e) : σ.Err k e := by
  rw [err_iff]
  intro x
  let n := Fintype.card (Tuple V k)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => e) ?_) ?_
  · intro y _
    change (n:ℝ) * |σ.imageMass x y - (n:ℝ)⁻¹| ≤ e
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub,mul_inv_cancel₀ hn.ne']
    exact hc x y
  · rw [sum_const,card_univ,nsmul_eq_mul]

theorem local_transfer (hσ : σ.Err k e) {S : Finset V} (hs : S.card ≤ k)
    (hn : k ≤ Fintype.card V) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E F - (unif V).E F| ≤ e := by
  let a := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : Tuple V S.card := a.toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun y : Tuple V S.card => ExtendTuples.extend x y
  have eqn : (fun g : Perm V => F (p (onTuple S.card g x))) = F := by
    funext g
    refine hF _ _ fun z hz => ?_
    obtain ⟨i,hi⟩ := a.surjective ⟨z,hz⟩
    have hx : x i = z := congrArg Subtype.val hi
    rw [← hx]
    exact hp _ i
  have h := hσ.mono hs hn x (fun y => F (p y)) fun _ => hb _
  rwa [eqn] at h

theorem e_sum {I : Type*} (p : Prob V) (A : Finset I) (f : I → Perm V → ℝ) :
    p.E (fun g => ∑ i ∈ A, f i g) = ∑ i ∈ A, p.E (f i) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]

theorem e_mono (p : Prob V) {F G : Perm V → ℝ} (h : ∀ g, F g ≤ G g) :
    p.E F ≤ p.E G :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)

theorem e_nn (p : Prob V) {F : Perm V → ℝ} (h : ∀ g, 0 ≤ F g) : 0 ≤ p.E F :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (h g)

theorem e_right (p : Perm V) (F : Perm V → ℝ) :
    (unif V).E (fun g => F (g*p)) = (unif V).E F := by
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ fun g => rfl

theorem expand (p : Prob V) (U : Finset V) (F : Perm V → ℝ)
    (f : V → Perm V → ℝ) (r : ℕ) :
    p.E (fun g => F g * (∑ z ∈ U, f z g)^(r+1)) =
      ∑ z ∈ U, p.E (fun g => (F g * f z g) * (∑ w ∈ U, f w g)^r) := by
  rw [← e_sum p U (fun z g => (F g * f z g) * (∑ w ∈ U, f w g)^r)]
  refine congrArg p.E (funext fun g => ?_)
  rw [← sum_mul,← mul_sum,pow_succ']
  ring

omit [Fintype V] in
theorem local_product {S : Finset V} {F G : Perm V → ℝ} {z : V}
    (hF : LocalOn S F) (hG : LocalOn (insert z S) G) :
    LocalOn (insert z S) (fun g => F g * G g) := by
  intro g h hh
  change F g * G g = F h * G h
  rw [hF g h (fun a ha => hh a (mem_insert_of_mem ha)), hG g h hh]

theorem transfer (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E (fun g => F g * (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => F g * (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  induction r generalizing S F with
  | zero =>
    simpa only [pow_zero,mul_one,one_mul] using local_transfer hσ hsize hn F hF hb
  | succ r ih =>
    rw [expand,expand,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g := fun _ => (U.card:ℝ)^r * e) ?_) ?_
    · intro z _
      apply ih (S := insert z S) _ _ _ (local_product hF (hl z))
      · intro g
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hf z g)).trans (hb g)
      · have h := card_insert_le z S
        omega
      · intro w g h hh
        apply hl w g h
        intro i hi
        apply hh
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hi)
    · rw [sum_const,nsmul_eq_mul,pow_succ',mul_assoc]

theorem transfer_power (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) :
    |σ.E (fun g => (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  simpa only [one_mul] using transfer hσ hn U f hf r hsize hl
    (fun _ => 1) (fun _ _ _ => rfl) (by simp)

end
end Four.Dist

end

-- DistUpper.lean
section

/-! # Upper moment bound for sampling without replacement

Given a bounded product depending on a few images, the remaining source
points are exchangeable. The conditional mean of the next factor is at
most the total mass divided by the number of remaining points. -/
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {U S T : Finset V}
  {D B : ℝ} {F : Perm V → ℝ} {X : V → Perm V → ℝ}

def Covariant (T : Finset V) (X : V → Perm V → ℝ) : Prop :=
  ∀ (p : Perm V), (∀ v ∈ T, p v = v) → ∀ z g, X z (g*p) = X (p z) g

private lemma remaining (hn : 100 ≤ Fintype.card V)
    (hS : S.card ≤ 6) (hT : T ⊆ S)
    (hF : LocalOn S F) (hF₀ : ∀ g, 0 ≤ F g)
    (hc : Covariant T X) (hX : ∀ z g, 0 ≤ X z g)
    (hd : ∀ g, ∑ z, X z g ≤ D) (z : V) (hz : z ∉ S) :
    (unif V).E (fun g => F g * X z g) ≤ 2*D/Fintype.card V * (unif V).E F := by
  let A := (unif V).E (fun g => F g * X z g)
  have hA : 0 ≤ A := e_nn _ fun g => mul_nonneg (hF₀ g) (hX z g)
  have he (w : V) (hw : w ∈ Sᶜ) : (unif V).E (fun g => F g * X w g) = A := by
    have hfix (v : V) (hv : v ∈ S) : swap z w v = v := by
      apply swap_apply_of_ne_of_ne
      · exact fun h => hz (h ▸ hv)
      · exact fun h => (mem_compl.mp hw) (h ▸ hv)
    unfold A
    rw [← e_right (swap z w) (fun g => F g * X z g)]
    refine congrArg (unif V).E (funext fun g => ?_)
    have hfg : F (g * swap z w) = F g := hF _ _ (fun v hv => by
      rw [Perm.mul_apply,hfix v hv])
    rw [hc _ (fun v hv => hfix v (hT hv)),swap_apply_left,hfg]
  have hle : (Sᶜ.card:ℝ) * A ≤ D * (unif V).E F := by
    calc
      _ = ∑ w ∈ Sᶜ, A := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ w ∈ Sᶜ, (unif V).E (fun g => F g * X w g) :=
        sum_congr rfl fun w hw => (he w hw).symm
      _ ≤ _ := by
        rw [← e_sum (unif V) Sᶜ (fun w g => F g * X w g),← Prob.E_mul]
        refine e_mono _ fun g => ?_
        rw [← mul_sum,mul_comm D]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun v _ _ => hX v g)).trans (hd g)) (hF₀ g)
  have hn' : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  have hus : (Fintype.card V:ℝ) ≤ 2*(Sᶜ.card:ℝ) := by
    exact_mod_cast (show Fintype.card V ≤ 2*Sᶜ.card by rw [card_compl]; omega)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hn').mpr
  change A * (Fintype.card V:ℝ) ≤ _
  linarith only [hle,mul_le_mul_of_nonneg_right hus hA]

private lemma step (hn : 100 ≤ Fintype.card V)
    (hS : S.card ≤ 6) (hT : T ⊆ S)
    (hF : LocalOn S F) (hF₀ : ∀ g, 0 ≤ F g)
    (hc : Covariant T X) (hX : ∀ z g, 0 ≤ X z g) (hu : ∀ z g, X z g ≤ 1)
    (hD : 0 ≤ D) (hd : ∀ g, ∑ z, X z g ≤ D)
    (hB : U.card * D ≤ B * Fintype.card V) :
    (∑ z ∈ U, (unif V).E (fun g => F g * X z g)) ≤
      (6 + 2*B) * (unif V).E F := by
  have hm := e_nn (unif V) hF₀
  have hp : ∀ z, (unif V).E (fun g => F g * X z g) ≤
      (if z ∈ S then (unif V).E F else 0) + 2*D/Fintype.card V * (unif V).E F := by
    intro z
    split
    · exact le_add_of_le_of_nonneg
        (e_mono _ fun g => mul_le_of_le_one_right (hF₀ g) (hu z g)) (by positivity)
    · rename_i hz
      rw [zero_add]
      exact remaining hn hS hT hF hF₀ hc hX hd z hz
  refine (sum_le_sum (s := U) fun z _ => hp z).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    add_mul,← mul_assoc (U.card:ℝ)]
  have hn' : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  apply add_le_add
  · refine mul_le_mul_of_nonneg_right ?_ hm
    have h : (U.filter (fun z => z ∈ S)).card ≤ 6 :=
      (card_le_card (show U.filter (fun z => z ∈ S) ⊆ S from fun _ ha =>
        (mem_filter.mp ha).2)).trans hS
    exact_mod_cast h
  · refine mul_le_mul_of_nonneg_right ?_ hm
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hn').mpr (by linarith only [hB])

theorem moment_bound (hn : 100 ≤ Fintype.card V)
    (hc : Covariant T X) (hX : ∀ z g, 0 ≤ X z g) (hu : ∀ z g, X z g ≤ 1)
    (hD : 0 ≤ D) (hd : ∀ g, ∑ z, X z g ≤ D)
    (hB : U.card * D ≤ B * Fintype.card V) (hb : 0 ≤ B)
    (r : ℕ) (hsize : S.card + r ≤ 6) (hT : T ⊆ S)
    (hl : ∀ z, LocalOn (insert z S) (X z))
    (hF : LocalOn S F) (hF₀ : ∀ g, 0 ≤ F g) :
    (unif V).E (fun g => F g * (∑ z ∈ U, X z g)^r) ≤
      (6 + 2*B)^r * (unif V).E F := by
  induction r generalizing S F with
  | zero => simp
  | succ r ih =>
    rw [expand]
    refine le_trans (sum_le_sum (g := fun z => (6+2*B)^r *
      (unif V).E (fun g => F g * X z g)) ?_) ?_
    · intro z _
      refine ih (S := insert z S) ?_ ?_ ?_ (local_product hF (hl z))
        (fun g => mul_nonneg (hF₀ g) (hX z g))
      · have h := card_insert_le z S
        omega
      · exact fun _ ha => mem_insert_of_mem (hT ha)
      · intro w g h hh
        apply hl w g h
        intro i hi
        apply hh
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hi)
    · rw [← mul_sum,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (step hn (by omega) hT hF hF₀ hc hX hu hD hd hB)
        (by positivity)

end
end Four.Dist

end

-- DistLower.lean
section

/-! # A lower second moment for exchangeable signed summands

The off-diagonal moment may be negative. Nonnegativity of the second
moment on the whole population bounds its magnitude from below. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {U T : Finset V}
  {X : V → Perm V → ℝ} {a b z w : V}

omit [Fintype V] in
theorem move_two (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b)
    (hz : z ∉ T) (hw : w ∉ T) (hzw : z ≠ w) :
    ∃ p : Perm V, (∀ v ∈ T, p v = v) ∧ p a = z ∧ p b = w := by
  let p := swap a z
  have hfix (v : V) (hv : v ∈ T) : p v = v :=
    swap_apply_of_ne_of_ne (fun h => ha (h ▸ hv)) (fun h => hz (h ▸ hv))
  have hn : p b ∉ T := by
    intro he
    exact hb ((p.injective (hfix _ he)) ▸ he)
  refine ⟨swap (p b) w * p,?_,?_,?_⟩
  · intro v hv
    rw [Perm.mul_apply,hfix v hv]
    exact swap_apply_of_ne_of_ne (fun h => hn (h ▸ hv)) (fun h => hw (h ▸ hv))
  · have he : p a = z := swap_apply_left _ _
    have hne : z ≠ p b := he ▸ p.injective.ne hab
    rw [Perm.mul_apply,he,swap_apply_of_ne_of_ne hne hzw]
  · rw [Perm.mul_apply,swap_apply_left]

private def cross (X : V → Perm V → ℝ) (z w : V) :=
  (unif V).E (fun g => X z g * X w g)

private theorem cross_value (hc : Covariant T X)
    (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b)
    (hz : z ∉ T) (hw : w ∉ T) :
    cross X z w = if z = w then cross X a a else cross X a b := by
  split
  · rename_i he
    subst w
    have hfix (v : V) (hv : v ∈ T) : swap a z v = v :=
      swap_apply_of_ne_of_ne (fun h => ha (h ▸ hv)) (fun h => hz (h ▸ hv))
    unfold cross
    rw [← e_right (swap a z) (fun g => X a g * X a g)]
    simp only [hc _ hfix,swap_apply_left]
  · rename_i hne
    obtain ⟨p,hfix,h₁,h₂⟩ := move_two ha hb hab hz hw hne
    unfold cross
    rw [← e_right p (fun g => X a g * X b g)]
    simp only [hc _ hfix,h₁,h₂]

private theorem second_formula (hc : Covariant T X)
    (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) (hU : U ⊆ Tᶜ) :
    (unif V).E (fun g => (∑ z ∈ U, X z g)^2) =
      (U.card:ℝ) * (cross X a a + ((U.card:ℝ)-1)*cross X a b) := by
  have he (z : V) (hz : z ∈ U) :
      (∑ w ∈ U, cross X z w) = cross X a a + ((U.card:ℝ)-1)*cross X a b := by
    calc
      _ = ∑ w ∈ U, ((if z = w then cross X a a - cross X a b else 0) + cross X a b) := by
        refine sum_congr rfl fun w hw => ?_
        rw [cross_value hc ha hb hab (mem_compl.mp (hU hz)) (mem_compl.mp (hU hw))]
        split <;> ring
      _ = _ := by rw [sum_add_distrib,sum_ite_eq_of_mem U z (fun _ => cross X a a - cross X a b) hz,sum_const,nsmul_eq_mul]; ring
  have hs : (∑ z ∈ U, ∑ w ∈ U, cross X z w) =
      (U.card:ℝ) * (cross X a a + ((U.card:ℝ)-1)*cross X a b) := by
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rw [← hs]
  have h (z : V) :
      (∑ w ∈ U, cross X z w) = (unif V).E (fun g => ∑ w ∈ U, X z g * X w g) :=
    (e_sum _ U (fun w g => X z g * X w g)).symm
  simp_rw [h]
  rw [← e_sum (unif V) U (fun z g => ∑ w ∈ U, X z g * X w g)]
  refine congrArg (unif V).E (funext fun g => ?_)
  rw [sq,sum_mul]
  simp only [mul_sum]

theorem second_lower (hc : Covariant T X)
    (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b)
    (hU : U ⊆ Tᶜ) (hsize : 2*U.card ≤ Tᶜ.card) :
    (U.card:ℝ)/2 * (unif V).E (fun g => (X a g)^2) ≤
      (unif V).E (fun g => (∑ z ∈ U, X z g)^2) := by
  rcases eq_or_ne U ∅ with hu|hu
  · subst U
    simp [E_const]
  have hu' : (1:ℝ) ≤ U.card := by exact_mod_cast (show 1 ≤ U.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hu))
  have hm : 2*(U.card:ℝ) ≤ Tᶜ.card := by exact_mod_cast hsize
  have hm' : 1 < (Tᶜ.card:ℝ) := by linarith only [hm,hu']
  have h₀ := e_nn (unif V) (F := fun g => (∑ z ∈ Tᶜ, X z g)^2) (fun _ => sq_nonneg _)
  rw [second_formula hc ha hb hab (Subset.refl _)] at h₀
  have h₁ := nonneg_of_mul_nonneg_right h₀ (zero_lt_one.trans hm')
  have hd : 0 ≤ cross X a a := e_nn _ fun _ => mul_self_nonneg _
  have h₂ : cross X a a/2 ≤ cross X a a + ((U.card:ℝ)-1)*cross X a b := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hm')).mp
    have hh := mul_nonneg (sub_nonneg.mpr hu') h₁
    have ht := mul_nonneg (show 0 ≤ (Tᶜ.card:ℝ)-2*U.card+1 by linarith only [hm]) hd
    linarith only [hh,ht]
  rw [second_formula hc ha hb hab hU]
  have he : (unif V).E (fun g => (X a g)^2) = cross X a a := by simp only [cross,sq]
  rw [he,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)

end
end Four.Dist

end

-- DistGraph.lean
section

/-! # Distinguishing two points by the outgoing edges of one source

For a fixed source the number of pairs with unequal indicators is twice
the out-degree times the number of other non-neighbors. Averaging the
source and the pair under one uniform permutation gives a lower bound
in terms of the total number of edges. -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Finset (V × V)} {x y z : V} {D : ℝ}

def edge (A : Finset (V × V)) (v w : V) : ℝ := if (v,w) ∈ A then 1 else 0

def degree (A : Finset (V × V)) (v : V) : ℝ := ∑ w, edge A v w

def score (A : Finset (V × V)) (x y z : V) (g : Perm V) :=
  edge A (g z) (g x) - edge A (g z) (g y)

def count (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z,h x) ∈ A then 1 else 0

omit [Fintype V] in
lemma sum_score (A : Finset (V × V)) (x y : V) (U : Finset V) (g : Perm V) :
    (∑ z ∈ U, score A x y z g) = (count A U g x : ℝ) - count A U g y := by
  simp only [score, edge, count, sum_sub_distrib,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero]

lemma degree_eq (A : Finset (V × V)) (z : V) :
    degree A z = ((univ.filter fun w => (z,w) ∈ A).card:ℝ) := by
  simp only [degree,edge,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma degree_mean (A : Finset (V × V)) (z : V) :
    (Fintype.card V:ℝ)*(unif V).E (fun g => degree A (g z)) = A.card := by
  have h (w : V) : (unif V).E (fun g => degree A (g w)) =
      (unif V).E (fun g => degree A (g z)) := by
    rw [← e_right (swap z w) (fun g => degree A (g z))]
    simp only [Perm.mul_apply,swap_apply_left]
  have ht : ∑ v, degree A v = (A.card:ℝ) := by
    have he : (∑ p : V × V, if p ∈ A then (1:ℝ) else 0) = A.card := by
      rw [← sum_filter]; simp
    rw [Fintype.sum_prod_type] at he
    exact he
  calc
    _ = ∑ w, (unif V).E (fun g => degree A (g w)) := by
      simp_rw [h]
      rw [sum_const,card_univ,nsmul_eq_mul]
    _ = (unif V).E (fun g => ∑ w, degree A (g w)) :=
      (e_sum _ _ (fun w g => degree A (g w))).symm
    _ = _ := by
      have he (g : Perm V) : ∑ w, degree A (g w) = (A.card:ℝ) :=
        (Equiv.sum_comp g (degree A)).trans ht
      simp only [he, E_const]

omit [Fintype V] [DecidableEq V] in
private lemma pairs (S : Finset V) (F : V → ℝ) (hf : ∀ v, F v ^ 2 = F v) :
    (∑ a ∈ S, ∑ b ∈ S, (F a - F b)^2) =
      2 * (∑ v ∈ S, F v) * ((S.card:ℝ) - ∑ v ∈ S, F v) := by
  have he (a b : V) : (F a - F b)^2 = F a + F b - (2 * F a) * F b := by
    rw [sub_sq,hf,hf]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

private lemma row_bound (hn : 100 ≤ Fintype.card V)
    (hloop : ∀ v, (v,v) ∉ A)
    (hOut : ∀ v, ((univ.filter fun w => (v,w) ∈ A).card:ℝ) ≤ D)
    (hD : D ≤ 0.52*((Fintype.card V:ℝ)-1)) (z : V) (g : Perm V) :
    (Fintype.card V:ℝ)/2 * degree A (g z) ≤
      ∑ a ∈ ({z} : Finset V)ᶜ, ∑ b ∈ ({z} : Finset V)ᶜ, (score A a b z g)^2 := by
  let S := ({z} : Finset V)ᶜ
  let F := fun a => edge A (g z) (g a)
  have he (a : V) : F a ^ 2 = F a := by unfold F edge; split <;> norm_num
  have hs : ∑ v ∈ S, F v = degree A (g z) := by
    have hp : (∑ v ∈ ({z} : Finset V), F v) + ∑ v ∈ S, F v = ∑ v, F v :=
      sum_add_sum_compl _ _
    have hz : F z = 0 := by simp [F,edge,hloop]
    rw [sum_singleton,hz,zero_add] at hp
    exact hp.trans (Equiv.sum_comp g (edge A (g z)))
  have hc : (S.card:ℝ) = (Fintype.card V:ℝ) - 1 := by
    unfold S
    rw [card_compl,card_singleton,Nat.cast_sub (by omega : 1 ≤ Fintype.card V),Nat.cast_one]
  change _ ≤ ∑ a ∈ S, ∑ b ∈ S, (F a - F b)^2
  rw [pairs _ _ he,hs,hc,degree_eq]
  have ht : (100:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hle : (Fintype.card V:ℝ)/2 ≤
      2*((Fintype.card V:ℝ) - 1 - (univ.filter fun w => (g z,w) ∈ A).card) := by
    linarith only [ht,hOut (g z),hD]
  linarith only [mul_le_mul_of_nonneg_right hle
    (Nat.cast_nonneg (α:=ℝ) (univ.filter fun w => (g z,w) ∈ A).card)]

theorem diagonal (hn : 100 ≤ Fintype.card V)
    (hloop : ∀ v, (v,v) ∉ A)
    (hOut : ∀ v, ((univ.filter fun w => (v,w) ∈ A).card:ℝ) ≤ D)
    (hD : D ≤ 0.52*((Fintype.card V:ℝ)-1)) (hx : x ≠ z) (hy : y ≠ z) (hxy : x ≠ y) :
    (A.card:ℝ)/2 ≤ (Fintype.card V:ℝ)^2 *
      (unif V).E (fun g => (score A x y z g)^2) := by
  let S := ({z} : Finset V)ᶜ
  let d := (unif V).E (fun g => (score A x y z g)^2)
  have hd : 0 ≤ d := e_nn _ fun _ => sq_nonneg _
  have hpair (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) :
      (unif V).E (fun g => (score A a b z g)^2) ≤ d := by
    by_cases hab : a = b
    · subst b
      simpa only [score,sub_self,zero_pow (by decide : 2 ≠ 0), E_const] using hd
    · obtain ⟨p,hfix,h₁,h₂⟩ := move_two (T := {z}) (by simpa using hx) (by simpa using hy)
        hxy (mem_compl.mp ha) (mem_compl.mp hb) hab
      unfold d
      rw [← e_right p (fun g => (score A x y z g)^2)]
      simp only [score,Perm.mul_apply,hfix z (mem_singleton_self z),h₁,h₂,le_refl]
  have hc : (S.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  calc
    _ = (unif V).E (fun g => (Fintype.card V:ℝ)/2 * degree A (g z)) := by
      rw [E_mul,← degree_mean A z]
      ring
    _ ≤ (unif V).E (fun g => ∑ a ∈ S, ∑ b ∈ S, (score A a b z g)^2) :=
      e_mono _ (row_bound hn hloop hOut hD z)
    _ = ∑ a ∈ S, ∑ b ∈ S, (unif V).E (fun g => (score A a b z g)^2) := by
      rw [e_sum _ S (fun a g => ∑ b ∈ S, (score A a b z g)^2)]
      exact sum_congr rfl fun a _ => e_sum _ S (fun b g => (score A a b z g)^2)
    _ ≤ ∑ _a ∈ S, ∑ _b ∈ S, d := sum_le_sum fun a ha => sum_le_sum (hpair a ha)
    _ = (S.card:ℝ)^2 * d := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) hd

end
end Four.Dist

end

-- DistMoments.lean
section

/-! # Second and fourth moments of the difference of counts -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Finset (V × V)} {x y : V} {D B c : ℝ} {U : Finset V} {σ : Prob V}

omit [Fintype V] in
lemma unit_score (A : Finset (V × V)) (x y z : V) (g : Perm V) :
    |score A x y z g| ≤ 1 := by
  unfold score edge
  split_ifs <;> norm_num

omit [Fintype V] in
lemma local_score (A : Finset (V × V)) (x y z : V) :
    LocalOn (insert z {x,y}) (score A x y z) := by
  intro g h he
  unfold score
  rw [he x (by simp),he y (by simp),he z (by simp)]

omit [Fintype V] in
lemma cov_score (A : Finset (V × V)) (x y : V) :
    Covariant {x,y} (score A x y) := by
  intro p hp z g
  simp only [score,Perm.mul_apply,hp x (by simp),hp y (by simp)]

private theorem total_abs (hIn : ∀ v, ((univ.filter fun w => (w,v) ∈ A).card:ℝ) ≤ D)
    (x y : V) (g : Perm V) : (∑ z, |score A x y z g|) ≤ 2*D := by
  have hh (v : V) : ∑ z, edge A (g z) (g v) ≤ D := by
    rw [Equiv.sum_comp g (fun a => edge A a (g v))]
    simp only [edge,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact hIn _
  calc
    _ ≤ ∑ z, (edge A (g z) (g x) + edge A (g z) (g y)) := by
      refine sum_le_sum fun z _ => ?_
      unfold score edge
      split_ifs <;> norm_num
    _ ≤ _ := by rw [sum_add_distrib,two_mul]; exact add_le_add (hh x) (hh y)

private lemma small_error {n : ℕ} (hn : 100 ≤ n) :
    (n:ℝ)^4 * (n:ℝ)^(-50:ℝ) ≤ 1/8 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  rw [← Real.rpow_natCast,← Real.rpow_add hp]
  calc
    _ ≤ (n:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn']) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_neg_one,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn'])

theorem fourth_moment (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hIn : ∀ v, ((univ.filter fun w => (w,v) ∈ A).card:ℝ) ≤ D)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hB : U.card * D ≤ B * Fintype.card V) (x y : V) :
    σ.E (fun g => (∑ z ∈ U, score A x y z g)^4) ≤ (6+4*B)^4 + 1 := by
  let X (z : V) (g : Perm V) := |score A x y z g|
  let T : Finset V := {x,y}
  have hsize : T.card + 4 ≤ 6 := by
    have h := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at h
    unfold T
    omega
  have hc : Covariant T X := fun p hp z g => congrArg abs (cov_score A x y p hp z g)
  have hl : ∀ z, LocalOn (insert z T) (X z) :=
    fun z g h he => congrArg abs (local_score A x y z g h he)
  have hx : ∀ z g, 0 ≤ X z g := fun _ _ => abs_nonneg _
  have hu : (unif V).E (fun g => (∑ z ∈ U, X z g)^4) ≤ (6+4*B)^4 := by
    have h := moment_bound (D := 2*D) (B := 2*B) (U := U) hn hc hx (unit_score A x y)
      (by positivity) (total_abs hIn x y) (by linarith only [hB]) (by positivity)
      4 hsize (Subset.refl _) hl (F := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
    simpa only [one_mul,E_const,mul_one,show 2*(2*B) = 4*B by ring] using h
  have he := transfer_power (err_of_close hσ) (by omega) U X
    (fun z g => by rw [abs_of_nonneg (hx z g)]; exact unit_score _ _ _ _ _) 4 hsize hl
  have hsize' : (U.card:ℝ)^4*(Fintype.card V:ℝ)^(-50:ℝ) ≤ 1/8 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (card_le_univ U)) _) (by positivity)) (small_error hn)
  refine le_trans (b := σ.E (fun g => (∑ z ∈ U, X z g)^4)) ?_ ?_
  · refine e_mono _ fun g => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs (fun z => score A x y z g) U) 4
    rwa [Even.pow_abs (by decide : Even 4)] at h
  · linarith only [hu,(abs_le.mp he).2,hsize']

theorem second_moment (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hloop : ∀ v, (v,v) ∉ A)
    (hOut : ∀ v, ((univ.filter fun w => (v,w) ∈ A).card:ℝ) ≤ D)
    (hD : D ≤ 0.52*((Fintype.card V:ℝ)-1))
    (hc : c * (Fintype.card V:ℝ)^2 ≤ (U.card:ℝ) * A.card) (hpos : 0 < c)
    (hu : 20 * U.card ≤ Fintype.card V)
    (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) :
    c/8 ≤ σ.E (fun g => (∑ z ∈ U, score A x y z g)^2) := by
  let T : Finset V := {x,y}
  have ht : T.card ≤ 2 := by
    have h := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at h
    exact h
  have hm : 2*U.card ≤ Tᶜ.card := by rw [card_compl]; omega
  have hU : U ⊆ Tᶜ := by
    intro z hz
    exact mem_compl.mpr (by simp [T]; exact ⟨fun h => hx (h ▸ hz),fun h => hy (h ▸ hz)⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < Tᶜ.card by rw [card_compl]; omega)
  have ha' : a ∉ T := mem_compl.mp ha
  have hlow := second_lower (cov_score A x y) ha' (mem_compl.mp hb) hab hU hm
  have hxa : x ≠ a := by intro h; exact ha' (by simp [T,h])
  have hya : y ≠ a := by intro h; exact ha' (by simp [T,h])
  have hdiag := diagonal hn hloop hOut hD hxa hya hxy
  have he := transfer_power (err_of_close hσ) (by omega) U (score A x y)
    (unit_score A x y) 2 (S := T) (by omega) (local_score A x y)
  let n : ℝ := Fintype.card V
  have hp : 0 < n := Nat.cast_pos.mpr (by omega)
  have hpos' : 0 < (U.card:ℝ) * A.card := (mul_pos hpos (pow_pos hp 2)).trans_le hc
  have hmin : (1:ℝ) ≤ (U.card:ℝ) * A.card := by
    have ht' : 0 < U.card * A.card := by exact_mod_cast hpos'
    exact_mod_cast (show 1 ≤ U.card * A.card from ht')
  have hsmall : n^2 * ((U.card:ℝ)^2 * n^(-50:ℝ)) ≤ 1/8 := by
    rw [← mul_assoc]
    refine le_trans ?_ (small_error hn)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show n^4 = n^2 * n^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (card_le_univ U)) _) (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
  unfold n at hsmall hp ⊢
  linarith only [hmin,hc,hsmall,mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_left hlow (sq_nonneg (Fintype.card V:ℝ)),
    mul_le_mul_of_nonneg_left (abs_le.mp he).1 (sq_nonneg (Fintype.card V:ℝ))]

end
end Four.Dist

end

-- DistSep.lean
section

/-! # Pair separation for one graph and one random permutation -/
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Finset (V × V)} {x y : V} {D B c : ℝ} {U : Finset V} {σ : Prob V}

/-- A lower second moment and an upper fourth moment give a lower bound
on the probability of a nonzero value. -/
theorem nonzero_test (p : Prob V) (F : Perm V → ℝ)
    (P : Perm V → Prop) [DecidablePred P] (hP : ∀ g, P g → F g = 0)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hl : a ≤ p.E (fun g => (F g)^2)) (hu : p.E (fun g => (F g)^4) ≤ M) :
    (∑ g, if P g then p.w g else 0) ≤ 1 - a^2 / M := by
  let r := a/M
  have hr : 0 ≤ r := div_nonneg ha hM.le
  have h (g : Perm V) :
      (if P g then p.w g else 0) + (2*r)*(p.w g * F g^2) ≤
        p.w g + r^2 * (p.w g * F g^4) := by
    split
    · rename_i hg
      simp [hP _ hg]
    · have hh := mul_nonneg (p.nonneg g) (sq_nonneg (r*F g^2 - 1))
      linarith only [hh]
  have hh := sum_le_sum (s := univ) fun g _ => h g
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,p.total] at hh
  have hEq : 2*r*a - r^2*M = a^2 / M := by
    unfold r
    field_simp
    ring
  unfold Prob.E at hl hu
  linarith only [hh,hEq,mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*r by positivity),
    mul_le_mul_of_nonneg_left hu (sq_nonneg r)]

theorem pair_separation (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hloop : ∀ v, (v,v) ∉ A)
    (hOut : ∀ v, ((univ.filter fun w => (v,w) ∈ A).card:ℝ) ≤ D)
    (hIn : ∀ v, ((univ.filter fun w => (w,v) ∈ A).card:ℝ) ≤ D)
    (hD : D ≤ 0.52*((Fintype.card V:ℝ)-1))
    (hc : c * (Fintype.card V:ℝ)^2 ≤ (U.card:ℝ) * A.card) (hpos : 0 < c)
    (hB : U.card * D ≤ B * Fintype.card V) (hb : 0 ≤ B)
    (hu : 20 * U.card ≤ Fintype.card V)
    (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) :
    (∑ g, if count A U g x = count A U g y then σ.w g else 0) ≤
      1 - (c/8)^2 / ((6+4*B)^4 + 1) := by
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans (hOut x)
  refine nonzero_test σ (fun g => ∑ z ∈ U, score A x y z g)
    (fun g => count A U g x = count A U g y) ?_ (by positivity) (by positivity)
    (second_moment hn hσ hloop hOut hD hc hpos hu hx hy hxy)
    (fourth_moment hn hσ hIn hd hb hB x y)
  intro g hg
  rw [sum_score,hg,sub_self]

end
end Four.Dist

end

-- DistAverage.lean
section

/-! # Averaging the pair separation estimate over the choice of graph

A graph with at least nd/2 edges yields a uniform separation bound.
A linear estimate in its edge count handles the other graphs at once.
-/
namespace Four.Dist
open Finset Law Law.Prob LowDegree WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {A : Finset (V × V)} {x y : V} {D d : ℝ} {U : Finset V} {σ : Prob V}

private lemma weighted_failure (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hloop : ∀ v, (v,v) ∉ A)
    (hOut : ∀ v, ((univ.filter fun w => (v,w) ∈ A).card:ℝ) ≤ D)
    (hIn : ∀ v, ((univ.filter fun w => (w,v) ∈ A).card:ℝ) ≤ D)
    (hD : D ≤ 0.52*((Fintype.card V:ℝ)-1)) (hd : D ≤ 2*d) (hp : 0 < d)
    (hl : (Fintype.card V:ℝ)/(4*10^12) ≤ U.card*d)
    (hh : U.card*d ≤ 2*10^12*(Fintype.card V:ℝ))
    (hu : 20 * U.card ≤ Fintype.card V)
    (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) :
    ((Fintype.card V:ℝ)*d) * σ.E (fun g => if count A U g x = count A U g y then 1 else 0) +
      1/10^94 * A.card ≤ (1+1/10^94/2)*((Fintype.card V:ℝ)*d) := by
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := Nat.cast_pos.mpr (by omega)
  let P := σ.E (fun g => if count A U g x = count A U g y then 1 else 0)
  change (n*d)*P + 1/10^94*A.card ≤ (1+1/10^94/2)*(n*d)
  by_cases hm : n*d/2 ≤ A.card
  · have hcard : (A.card:ℝ) ≤ 2*(n*d) := by
      have h : (unif V).E (fun g => degree A (g x)) ≤ 2*d := by
        rw [← (unif V).E_const (2*d)]
        refine e_mono _ fun g => ?_
        rw [degree_eq]
        exact (hOut _).trans hd
      have h' := mul_le_mul_of_nonneg_left h hn'.le
      unfold n at h' ⊢
      rw [degree_mean] at h'
      linarith only [h']
    have hc : (1/(8*10^12))*n^2 ≤ (U.card:ℝ)*A.card := by
      change n/(4*10^12) ≤ U.card*d at hl
      linarith only [mul_le_mul_of_nonneg_left hl hn'.le,
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) U.card)]
    have hB : U.card*D ≤ 4*10^12*(Fintype.card V:ℝ) := by
      linarith only [hh,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) U.card)]
    have hp' : P ≤ 1 - 2/10^94 := by
      have he := pair_separation hn hσ hloop hOut hIn hD hc (by norm_num)
        hB (by norm_num) hu hx hy hxy
      unfold P Prob.E
      simp only [mul_ite,mul_one,mul_zero]
      exact he.trans (by norm_num)
    linarith only [hcard,mul_le_mul_of_nonneg_left hp' (mul_pos hn' hp).le,mul_pos hn' hp]
  · have hp' : P ≤ 1 := by
      unfold P
      conv_rhs => rw [← σ.E_const 1]
      exact e_mono _ fun g => by split <;> norm_num
    linarith only [lt_of_not_ge hm,mul_le_mul_of_nonneg_left hp' (mul_pos hn' hp).le]

theorem average_separation (A : Tuple V 5 → Finset (V × V))
    (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hloop : ∀ Z v, (v,v) ∉ A Z)
    (hOut : ∀ Z v, ((univ.filter fun w => (v,w) ∈ A Z).card:ℝ) ≤ D)
    (hIn : ∀ Z v, ((univ.filter fun w => (w,v) ∈ A Z).card:ℝ) ≤ D)
    (hD : D ≤ 0.52*((Fintype.card V:ℝ)-1)) (hd : D ≤ 2*d) (hp : 0 < d)
    (hmean : (9/10)*(Fintype.card V:ℝ)*d ≤
      (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, ((A Z).card:ℝ))
    (hl : (Fintype.card V:ℝ)/(4*10^12) ≤ U.card*d)
    (hh : U.card*d ≤ 2*10^12*(Fintype.card V:ℝ))
    (hu : 20 * U.card ≤ Fintype.card V)
    (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) :
    (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, σ.E
      (fun g => if count (A Z) U g x = count (A Z) U g y then 1 else 0) ≤ 1 - 1/10^95 := by
  have hN : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hK : (0:ℝ) < Fintype.card (Tuple V 5) := by
    rw [label_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have h := sum_le_sum (s := univ) fun Z _ =>
    weighted_failure hn hσ (hloop Z) (hOut Z) (hIn Z) hD hd hp hl hh hu hx hy hxy
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hK.le)
  rw [inv_mul_cancel_left₀ hK.ne'] at h'
  apply (mul_le_mul_iff_right₀ (mul_pos hN hp)).mp
  linarith only [hmean,h',mul_pos hN hp]

end
end Four.Dist

end

-- SetConclusion.lean
section

/-! # From a set of the target size to the seven-point estimate -/
namespace Four
open Finset Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ ν : Prob V}
    {A : Family V} {D : Tuple V 6 → Finset V} {d t : ℝ}

theorem RegularFamily.test_density
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V))) :
    (9/10)*(Fintype.card V:ℝ)*d ≤
      (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, ((A Z).card:ℝ) := by
  have hn : (100000000:ℝ) ≤ Fintype.card V := by exact_mod_cast n_of_log _ hL
  have hε := (slack_bounds hL).2.2.2
  have hd : 0 ≤ d := by linarith only [hf.lower]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd) hf.edges
  linarith only [hn,mul_le_mul_of_nonneg_right hε
    (by linarith only [hn] : (0:ℝ) ≤ Fintype.card V - 5)]

theorem tests_of_set (S : Scheme V)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hσ : Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : 1 ≤ t) (ht' : t ≤ (Fintype.card V:ℝ)/Scale.B)
    (hlo : (Fintype.card V:ℝ)/(2*10^12) ≤ t*d)
    (hu : t*d ≤ 10^12*(Fintype.card V:ℝ))
    (hl : (Fintype.card S.K:ℝ) ≤ 41*Real.log (Fintype.card V))
    (hm : ∀ x, S.marginal x ≤ (1001/1000)*t/(Fintype.card V:ℝ))
    (he : S.transport ν ≤ 8*Real.log (Fintype.card V)*eta (Fintype.card V)*t)
    (hb : S.deficit t ≤ t/1000) : HasTests ν (10^98) := by
  have hn : 100 ≤ Fintype.card V := (by decide : 100 ≤ 100000000).trans (n_of_log _ hL)
  have h₅ : 0 < Fintype.card (Tuple V 5) := by
    rw [WordBall.label_card,Nat.descFactorial_pos]
    omega
  have hd : 0 < d := by linarith only [hf.lower]
  have hcap : (1+slack (Fintype.card V))*d ≤ 2*d :=
    mul_le_mul_of_nonneg_right (by linarith only [(slack_bounds hL).2.1]) hd.le
  obtain ⟨i,hi,hj,hk⟩ := choose_starting_set S hL hf ht hu hm he hb
  obtain ⟨hsize,hs,hlg⟩ := Scale.good_size hd.le ht' hlo hu hi hj
  refine tests_from_graph A σ ν (S.U i) (S.P i) S.R (1/10^95) h₅ hsize
    (labels_bound hL hl) (by norm_num) (repetitions_range hL).1 ?_ ?_
  · intro x hx y hy hxy
    exact Dist.average_separation A hn hσ hf.loopless hf.row hf.indegree hf.cap_upper hcap hd
      (hf.test_density hL) hs hlg hsize hx hy hxy
  · have hr : (fun g : Equiv.Perm V => S.R (g ∘ S.P i)) = S.W i := funext fun g => (S.decode i g).symm
    rwa [hr]

/-- The required output from the construction of a random set. -/
structure TargetSet (S : Scheme V) (ν : Prob V) (d t : ℝ) : Prop where
  pos : 1 ≤ t
  small : t ≤ (Fintype.card V:ℝ)/Scale.B
  lower : (Fintype.card V:ℝ)/(2*10^12) ≤ t*d
  upper : t*d ≤ 10^12*(Fintype.card V:ℝ)
  labels : (Fintype.card S.K:ℝ) ≤ 41*Real.log (Fintype.card V)
  point : ∀ x, S.marginal x ≤ (1001/1000)*t/(Fintype.card V:ℝ)
  error : S.transport ν ≤ 8*Real.log (Fintype.card V)*eta (Fintype.card V)*t
  deficit : S.deficit t ≤ t/1000

theorem seven_point_of_set {E : Finset (Tuple V 7)} {S : Scheme V}
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (h : RelationData E σ ν)
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (ht : TargetSet S ν d t) :
    ∃ g, (Fintype.card V:ℝ)^(-((10^98:ℕ):ℝ)*Real.log (Fintype.card V)) ≤ ν.w g := by
  have hn := Sixteen.two_le _ hL
  exact atom_of_predictable hn h.2.2.2.2.2 (predictable_of_count_tests hn
    (tests_of_set S hL h.2.2.1 hf ht.pos ht.small ht.lower ht.upper ht.labels ht.point
      ht.error ht.deficit))

end
end Four

end

-- SetReach.lean
section

/-! # Realizing the size schedule by a list of labels -/
namespace Four
open Finset Law LowDegree Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ ν : Prob V}
    {A : Family V} {D : Tuple V 6 → Finset V} {d t b : ℝ} {i : ℕ}

private lemma rate_on_path
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (p : Scale.Reach (Fintype.card V) d (slack (Fintype.card V)) i t b) :
    1 ≤ t ∧ lossRate (Fintype.card V) i t ≤ slack (Fintype.card V)*t := by
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by have := n_of_log _ hL; omega)
  have hn' := Scale.big_n hn hL
  have ht := (p.bounds hn' hf.lower hf.upper).1
  refine ⟨ht,lossRate_small hL (p.packing hn' hf.lower hf.upper).1 ?_ (zero_le_one.trans ht)⟩
  have h : slack (Fintype.card V) = (Real.log (Fintype.card V)^10)⁻¹ := by
    unfold slack
    rw [show (-10:ℝ) = -((10:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by linarith only [hL] : 0 ≤ Real.log (Fintype.card V)),Real.rpow_natCast]
  rw [h] at p ⊢
  exact p.power hn' hf.lower hf.upper (by linarith only [hL])

theorem realize_path
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (hex : ∀ r, 1 ≤ r → ExpansionEstimate A σ d r)
    (hin : ∀ r, 1 ≤ r → 1 ≤ r*d/Fintype.card V → IntersectionEstimate D σ d r)
    (p : Scale.Reach (Fintype.card V) d (slack (Fintype.card V)) i t b) :
    ∃ S : Scheme V, Built S σ ν i t b := by
  have hn := n_of_log _ hL
  induction p with
  | start => exact ⟨_,built_start (by omega) σ ν⟩
  | expand p _ ih =>
    obtain ⟨S,h⟩ := ih
    obtain ⟨ht,hs⟩ := rate_on_path hL hf p
    have h₅ : 0 < Fintype.card (Tuple V 5) := by
      rw [WordBall.label_card,Nat.descFactorial_pos]
      omega
    exact ⟨_,h.expand hL h₅ hf ht hs (hex _ ht)⟩
  | intersect p hc ih =>
    obtain ⟨S,h⟩ := ih
    obtain ⟨ht,hs⟩ := rate_on_path hL hf p
    have h₆ : 0 < Fintype.card (Tuple V 6) := by
      rw [WordBall.label_card,Nat.descFactorial_pos]
      omega
    exact ⟨_,h.inter hL h₆ hf ht hs (hin _ ht ((by norm_num [Scale.B] : 1 ≤ Scale.B).trans hc.le))⟩

theorem make_target
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hf : RegularFamily A D σ ν d (slack (Fintype.card V)) (eta (Fintype.card V)))
    (hex : ∀ r, 1 ≤ r → ExpansionEstimate A σ d r)
    (hin : ∀ r, 1 ≤ r → 1 ≤ r*d/Fintype.card V → IntersectionEstimate D σ d r) :
    ∃ (S : Scheme V) (r : ℝ), TargetSet S ν d r := by
  obtain ⟨k,r,c,p,hk,hr,hr',hl,hu,hb,hp⟩ :=
    Scale.schedule_for_size hL hf.cap_pos hf.upper
  obtain ⟨S,hS⟩ := realize_path hL hf hex hin p
  have hr₀ := zero_le_one.trans hr
  refine ⟨S,r,hr,hr',hl,hu,?_,?_,hS.target.trans (lossRate_bound hL hk hp hr₀),?_⟩
  · have h : (Fintype.card S.K:ℝ) ≤ 1+10*(k:ℝ) := by exact_mod_cast hS.labels
    linarith only [h,hk,hL]
  · intro x
    exact (hS.point x).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp hr₀) (Nat.cast_nonneg _))
  · exact hS.deficit.trans ((mul_le_mul_of_nonneg_right hb hr₀).trans_eq (by ring))

end
end Four

end

-- TrimSections.lean
section

/-! # Slicing a finite relation by an injective encoding

The ambient product can contain invalid tuples. Both indicators vanish
off the range of the encoding, so their change still sums exactly.
-/
namespace Four
open Finset Five
noncomputable section

variable {X I Y : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y]

def slices (F : X ↪ I × Y) (E : Finset X) (i : I) : Finset Y :=
  univ.filter (fun y => (i,y) ∈ E.map F)

omit [Fintype X] [DecidableEq X] [Fintype I] in
theorem mem_slices {F : X ↪ I × Y} {E : Finset X} {i : I} {y : Y} :
    y ∈ slices F E i ↔ ∃ x ∈ E, F x = (i,y) := by
  simp [slices]

omit [Fintype X] [DecidableEq X] in
theorem sum_slices {R : Type*} [AddCommMonoid R] (F : X ↪ I × Y) (E : Finset X)
    (f : I × Y → R) : (∑ i, ∑ y ∈ slices F E i, f (i,y)) = ∑ x ∈ E, f (F x) := by
  unfold slices
  simp only [sum_filter]
  rw [← Fintype.sum_prod_type (fun z => if z ∈ E.map F then f z else 0),
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_map]

omit [Fintype X] [DecidableEq X] in
theorem card_slices (F : X ↪ I × Y) (E : Finset X) :
    (∑ i, (slices F E i).card) = E.card := by
  simpa using sum_slices F E (fun _ => (1:ℕ))

omit [Fintype X] [DecidableEq X] in
theorem count_slices (F : X ↪ I × Y) (E : Finset X)
    (P : I × Y → Prop) [DecidablePred P] :
    (∑ i, ((slices F E i).filter (fun y => P (i,y))).card) =
      (E.filter (fun x => P (F x))).card := by
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
    sum_slices F E (fun z => if P z then (1:ℕ) else 0)

private theorem mapped_change {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (F : A ↪ B) (E : Finset A)
    (g : Equiv.Perm A) (h : Equiv.Perm B) (he : ∀ x, h (F x) = F (g x)) :
    (∑ b, |bit (E.map F) b - bit (E.map F) (h b)|) = ∑ a, |bit E a - bit E (g a)| := by
  let f (b : B) := |bit (E.map F) b - bit (E.map F) (h b)|
  have hz (b) (_ : b ∈ univ) (hb : b ∉ univ.map F) : f b = 0 := by
    have hb' : b ∉ E.map F := by
      intro hc
      obtain ⟨a,_,ha⟩ := mem_map.mp hc
      exact hb (mem_map.mpr ⟨a,mem_univ _,ha⟩)
    have hh : h b ∉ E.map F := by
      intro hh'
      obtain ⟨a,_,ha⟩ := mem_map.mp hh'
      have he' : h (F (g.symm a)) = h b := by rw [he,g.apply_symm_apply,ha]
      exact hb (mem_map.mpr ⟨_,mem_univ _,h.injective he'⟩)
    simp only [f,bit,hb',hh,↓reduceIte,sub_zero,abs_zero]
  rw [← sum_subset (subset_univ (univ.map F)) hz,sum_map]
  exact sum_congr rfl fun a _ => by simp [f,bit,he]

theorem slices_change (F : X ↪ I × Y) (E : Finset X) (g : Equiv.Perm X)
    (u : Equiv.Perm I) (v : Equiv.Perm Y)
    (he : ∀ x, (u (F x).1,v (F x).2) = F (g x)) :
    (∑ i, ∑ y, |bit (slices F E i) y - bit (slices F E (u i)) (v y)|) =
      ∑ x, |bit E x - bit E (g x)| := by
  have h := mapped_change F E g (u.prodCongr v) he
  rw [Fintype.sum_prod_type] at h
  simpa only [bit,slices,mem_filter,mem_univ,true_and,Equiv.prodCongr_apply,Prod.map_apply] using h

end
end Four

end

-- TrimGraph.lean
section

/-! # Graphs and completions defined by a seven-tuple relation -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def pre5 : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)
def pre6 : Fin 6 ↪ Fin 7 := Fin.castLEEmb (by decide)
def pre6' : Fin 6 ↪ Fin 7 where
  toFun i := ⟨if i.val < 5 then i.val else 6,by split <;> omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change (if i.val < 5 then i.val else 6) = (if j.val < 5 then j.val else 6) at h
    apply Fin.ext
    split_ifs at h <;> omega

def graphMap : Tuple V 7 ↪ Tuple V 5 × (V × V) where
  toFun x := (pre5.trans x,x 5,x 6)
  inj' := by
    intro x y h
    change (pre5.trans x,x 5,x 6) = (pre5.trans y,y 5,y 6) at h
    obtain ⟨h₀,hxy⟩ := Prod.mk.inj h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 5)
    · exact DFunLike.congr_fun h₀ (1 : Fin 5)
    · exact DFunLike.congr_fun h₀ (2 : Fin 5)
    · exact DFunLike.congr_fun h₀ (3 : Fin 5)
    · exact DFunLike.congr_fun h₀ (4 : Fin 5)
    · exact h₁
    · exact h₂

def graphs (E : Finset (Tuple V 7)) : Tuple V 5 → Finset (V × V) := slices graphMap E

theorem graphs_card (E : Finset (Tuple V 7)) : ∑ Z, (graphs E Z).card = E.card :=
  card_slices graphMap E

def completionMap : Tuple V 7 ↪ Tuple V 6 × V where
  toFun x := (pre6.trans x,x 6)
  inj' := by
    intro x y h
    change (pre6.trans x,x 6) = (pre6.trans y,y 6) at h
    obtain ⟨h₀,hxy⟩ := Prod.mk.inj h
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun h₀ (0 : Fin 6)
    · exact DFunLike.congr_fun h₀ (1 : Fin 6)
    · exact DFunLike.congr_fun h₀ (2 : Fin 6)
    · exact DFunLike.congr_fun h₀ (3 : Fin 6)
    · exact DFunLike.congr_fun h₀ (4 : Fin 6)
    · exact DFunLike.congr_fun h₀ (5 : Fin 6)
    · exact hxy

def completions (E : Finset (Tuple V 7)) : Tuple V 6 → Finset V := slices completionMap E

theorem completions_card (E : Finset (Tuple V 7)) : ∑ Z, (completions E Z).card = E.card :=
  card_slices completionMap E

theorem graphs_loopless (E : Finset (Tuple V 7)) (Z : Tuple V 5) (x : V) :
    (x,x) ∉ graphs E Z := by
  intro h
  obtain ⟨z,_,hz⟩ := mem_slices.mp h
  have hu : (z 5,z 6) = (x,x) := congrArg Prod.snd hz
  obtain ⟨hx,hy⟩ := Prod.mk.inj hu
  exact (by decide : (5:Fin 7) ≠ 6) (z.injective (hx.trans hy.symm))

theorem graphs_change (E : Finset (Tuple V 7)) (g : Equiv.Perm V) :
    (∑ Z, ∑ p : V × V,
      |bit (graphs E Z) p - bit (graphs E (onTuple 5 g Z)) (g p.1,g p.2)|) = changeSum E g :=
  slices_change graphMap E (onTuple 7 g) (onTuple 5 g) (g.prodCongr g) (fun _ => rfl)

theorem completions_change (E : Finset (Tuple V 7)) (g : Equiv.Perm V) :
    (∑ W, ∑ x, |bit (completions E W) x - bit (completions E (onTuple 6 g W)) (g x)|) =
      changeSum E g :=
  slices_change completionMap E (onTuple 7 g) (onTuple 6 g) g (fun _ => rfl)

end
end Four

end

-- TrimDegrees.lean
section

/-! # Bounds on graphs obtained by fixing six coordinates -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Tuple V 7)} {D : ℝ}

def SixCap (E : Finset (Tuple V 7)) (D : ℝ) : Prop :=
  ∀ (i : Fin 6 ↪ Fin 7) (x : Tuple V 6),
    ((E.filter (fun z => i.trans z = x)).card:ℝ) ≤ D

omit [Fintype V] in
private lemma degree_of_cap (hD : 0 ≤ D) (h : SixCap E D) (i : Fin 6 ↪ Fin 7)
    (j : Fin 7) (H : Tuple V 7 → Prop)
    (hh : ∀ x y, H x → H y → i.trans x = i.trans y)
    (S : Finset V) (hs : ∀ y ∈ S, ∃ z ∈ E, H z ∧ z j = y) :
    (S.card:ℝ) ≤ D := by
  by_cases hne : S.Nonempty
  · obtain ⟨y,hy⟩ := hne
    obtain ⟨z,_,hz,_⟩ := hs y hy
    let T := E.filter (fun x => i.trans x = i.trans z)
    have hu : S ⊆ T.image (fun x => x j) := by
      intro w hw
      obtain ⟨x,hx,hx',hxw⟩ := hs w hw
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hh x z hx' hz⟩,hxw⟩
    exact (Nat.cast_le.mpr ((card_le_card hu).trans card_image_le)).trans (h i (i.trans z))
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    exact hD

theorem outdegree_le (hD : 0 ≤ D) (h : SixCap E D) (Z : Tuple V 5) (x : V) :
    ((univ.filter (fun y => (x,y) ∈ graphs E Z)).card:ℝ) ≤ D := by
  refine degree_of_cap hD h pre6 6 (fun z => pre5.trans z = Z ∧ z 5 = x) ?_ _ ?_
  · intro z w hz hw
    have he := hz.1.trans hw.1.symm
    have hx := hz.2.trans hw.2.symm
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun he (0 : Fin 5)
    · exact DFunLike.congr_fun he (1 : Fin 5)
    · exact DFunLike.congr_fun he (2 : Fin 5)
    · exact DFunLike.congr_fun he (3 : Fin 5)
    · exact DFunLike.congr_fun he (4 : Fin 5)
    · exact hx
  · intro y hy
    obtain ⟨z,hz,he⟩ := mem_slices.mp (mem_filter.mp hy).2
    change (pre5.trans z,z 5,z 6) = (Z,x,y) at he
    obtain ⟨hz',hp⟩ := Prod.mk.inj he
    obtain ⟨hx,hy'⟩ := Prod.mk.inj hp
    exact ⟨z,hz,⟨hz',hx⟩,hy'⟩

theorem indegree_le (hD : 0 ≤ D) (h : SixCap E D) (Z : Tuple V 5) (x : V) :
    ((univ.filter (fun y => (y,x) ∈ graphs E Z)).card:ℝ) ≤ D := by
  refine degree_of_cap hD h pre6' 5 (fun z => pre5.trans z = Z ∧ z 6 = x) ?_ _ ?_
  · intro z w hz hw
    have he := hz.1.trans hw.1.symm
    have hx := hz.2.trans hw.2.symm
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact DFunLike.congr_fun he (0 : Fin 5)
    · exact DFunLike.congr_fun he (1 : Fin 5)
    · exact DFunLike.congr_fun he (2 : Fin 5)
    · exact DFunLike.congr_fun he (3 : Fin 5)
    · exact DFunLike.congr_fun he (4 : Fin 5)
    · exact hx
  · intro y hy
    obtain ⟨z,hz,he⟩ := mem_slices.mp (mem_filter.mp hy).2
    change (pre5.trans z,z 5,z 6) = (Z,y,x) at he
    obtain ⟨hz',hp⟩ := Prod.mk.inj he
    obtain ⟨hy',hx⟩ := Prod.mk.inj hp
    exact ⟨z,hz,⟨hz',hx⟩,hy'⟩

theorem column_le (hD : 0 ≤ D) (h : SixCap E D) (Z : Tuple V 5) (x : V) :
    ∑ y, bit (graphs E Z) (y,x) ≤ D := by
  unfold bit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact indegree_le hD h Z x

theorem completion_cap (h : SixCap E D) (W : Tuple V 6) :
    ((completions E W).card:ℝ) ≤ D := by
  have hu : completions E W ⊆ (E.filter (fun z => pre6.trans z = W)).image (fun z => z 6) := by
    intro y hy
    obtain ⟨z,hz,he⟩ := mem_slices.mp hy
    change (pre6.trans z,z 6) = (W,y) at he
    obtain ⟨hz',hy'⟩ := Prod.mk.inj he
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hz'⟩,hy'⟩
  exact (Nat.cast_le.mpr ((card_le_card hu).trans card_image_le)).trans (h pre6 W)

end
end Four

end

-- TrimMarginals.lean
section

/-! # Expected degree at a specified point -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_on_slice {Y : Type*} [Fintype Y] [DecidableEq Y]
    (K : Finset Y) (f : Y → ℝ) : (∑ y ∈ K, f y) = ∑ y, bit K y * f y := by
  simp only [bit,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

private lemma degree_row (K : Finset (V × V)) (x : V) :
    (∑ p ∈ K, if p.1 = x then (1:ℝ) else 0) = ∑ y, bit K (x,y) := by
  rw [sum_on_slice,Fintype.sum_prod_type,sum_comm]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]

private lemma degree_column (K : Finset (V × V)) (x : V) :
    (∑ p ∈ K, if p.2 = x then (1:ℝ) else 0) = ∑ y, bit K (y,x) := by
  rw [sum_on_slice,Fintype.sum_prod_type]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]

theorem graph_rows (E : Finset (Tuple V 7)) (x : V) :
    (∑ Z, ∑ y, bit (graphs E Z) (x,y)) = ((E.filter (fun z => z 5 = x)).card : ℝ) := by
  have h := sum_slices graphMap E (fun p => if p.2.1 = x then (1:ℝ) else 0)
  simp only [degree_row] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem graph_columns (E : Finset (Tuple V 7)) (x : V) :
    (∑ Z, ∑ y, bit (graphs E Z) (y,x)) = ((E.filter (fun z => z 6 = x)).card : ℝ) := by
  have h := sum_slices graphMap E (fun p => if p.2.2 = x then (1:ℝ) else 0)
  simp only [degree_column] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem completion_points (E : Finset (Tuple V 7)) (x : V) :
    (∑ W, bit (completions E W) x) = ((E.filter (fun z => z 6 = x)).card : ℝ) := by
  have h := sum_slices completionMap E (fun p => if p.2 = x then (1:ℝ) else 0)
  have hbit (K : Finset V) : (∑ y ∈ K, if y = x then (1:ℝ) else 0) = bit K x := by
    rw [sum_ite_eq']
    rfl
  simp only [hbit] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

/-- A cap on one-coordinate projections is also a cap on the expected
degree at a fixed point, after dividing by the number of graph labels. -/
theorem point_fibre_cap (E : Finset (Tuple V 7)) (T : ℝ)
    (h : ∀ (i : Fin 1 ↪ Fin 7) (x : Tuple V 1),
      ((E.filter (fun z => i.trans z = x)).card:ℝ) ≤ T / Fintype.card (Tuple V 1))
    (i : Fin 7) (x : V) :
    ((E.filter (fun z => z i = x)).card:ℝ) ≤ T / Fintype.card V := by
  let j : Fin 1 ↪ Fin 7 := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  let u : Tuple V 1 := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  have he (z : Tuple V 7) : j.trans z = u ↔ z i = x :=
    ⟨fun he => DFunLike.congr_fun he (0 : Fin 1),fun he => Function.Embedding.ext fun _ => he⟩
  have hu := h j u
  simp only [he,WordBall.label_card,Nat.descFactorial_one] at hu
  exact hu

end
end Four

end

-- TrimPairs.lean
section

/-! # Probability of a prescribed edge in a random graph -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem graph_pair (E : Finset (Tuple V 7)) (x y : V) :
    (∑ Z, bit (graphs E Z) (x,y)) =
      ((E.filter (fun z => (z 5,z 6) = (x,y))).card:ℝ) := by
  have h := sum_slices graphMap E (fun z => if z.2 = (x,y) then (1:ℝ) else 0)
  have hbit (K : Finset (V × V)) :
      (∑ p ∈ K, if p = (x,y) then (1:ℝ) else 0) = bit K (x,y) := by
    rw [sum_ite_eq']
    rfl
  simp only [hbit] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

private def lastTwo : Fin 2 ↪ Fin 7 where
  toFun i := ⟨5+i.val,by omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    change 5+i.val = 5+j.val at h
    omega

private def orderedPair (x y : V) (h : x ≠ y) : Tuple V 2 where
  toFun j := if j = 0 then x else y
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem pair_fibre_cap (E : Finset (Tuple V 7)) (T : ℝ) (hT : 0 ≤ T)
    (h : ∀ (i : Fin 2 ↪ Fin 7) (x : Tuple V 2),
      ((E.filter (fun z => i.trans z = x)).card:ℝ) ≤ T / Fintype.card (Tuple V 2))
    (x y : V) :
    (∑ Z, bit (graphs E Z) (x,y)) ≤ T / Fintype.card (Tuple V 2) := by
  by_cases hxy : x = y
  · subst y
    have hz (Z) : bit (graphs E Z) (x,x) = 0 := by
      unfold bit
      rw [if_neg (graphs_loopless _ _ _)]
    simp only [hz,sum_const_zero]
    positivity
  · rw [graph_pair]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h lastTwo (orderedPair x y hxy))
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    refine mem_filter.mpr ⟨hz,Function.Embedding.ext ?_⟩
    intro i
    fin_cases i
    · exact hx
    · exact hy

omit [DecidableEq V] in
lemma two_by_one (hn : 1 ≤ Fintype.card V) :
    (Fintype.card (Tuple V 2):ℝ) = ((Fintype.card V:ℝ)-1)*Fintype.card V := by
  rw [WordBall.label_card,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
    Nat.cast_sub hn,Nat.cast_one]

end
end Four

end

-- TrimTransport.lean
section

/-!
# Transporting events on projections of a relation

A convenient way to bound the mass of the heavy fibres is to apply the
mixing estimate once to their union. This also handles every marginal
without any loss depending on the number of fibres.
-/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ} {σ : Prob V} {δ : ℝ}

theorem err_of_close (h : Close σ k δ) : σ.Err k δ := by
  rw [Prob.err_iff]
  intro x
  let n : ℝ := Fintype.card (Tuple V k)
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  change ∑ y, |σ.imageMass x y - n⁻¹| ≤ δ
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  calc
    _ ≤ ∑ _y : Tuple V k, δ := by
      refine sum_le_sum fun y _ => ?_
      rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub,mul_inv_cancel₀ hn.ne']
      exact h x y
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

private theorem trim_transport_one (E : Finset (Tuple V k)) (f : Tuple V k → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (g : Equiv.Perm V) :
    (∑ x ∈ E, f x) ≤ (∑ x ∈ E, f (onTuple k g x)) + changeSum E g := by
  have h (F : Tuple V k → ℝ) : (∑ x ∈ E, F x) = ∑ x, bit E x * F x := by
    simp only [bit,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [h,h (fun x => f (onTuple k g x)),← Equiv.sum_comp (onTuple k g) (fun x => bit E x * f x)]
  unfold changeSum
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  let y := onTuple k g x
  have hr := mul_le_mul_of_nonneg_right (neg_le_abs (bit E x - bit E y)) (hf y).1
  have hu := mul_le_of_le_one_right (abs_nonneg (bit E x - bit E y)) (hf y).2
  change bit E y * f y ≤ bit E x * f y + |bit E x - bit E y|
  linarith only [hr,hu]

theorem trim_transport (E : Finset (Tuple V k)) (hσ : σ.Err r δ)
    (i : Fin r ↪ Fin k) (H : Finset (Tuple V r)) :
    ((E.filter (fun x => i.trans x ∈ H)).card:ℝ) ≤
      E.card * ((H.card:ℝ) / Fintype.card (Tuple V r) + δ/2) + boundary σ E := by
  let f (x : Tuple V k) := bit H (i.trans x)
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by unfold f bit; split <;> norm_num
  have hcard : ((E.filter (fun x => i.trans x ∈ H)).card:ℝ) = ∑ x ∈ E, f x := by
    unfold f bit
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (trim_transport_one E f hf g) (σ.nonneg g)
  simp only [mul_add,sum_add_distrib,← sum_mul,σ.total,one_mul] at h
  rw [hcard]
  refine h.trans (add_le_add_left ?_ _)
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ E, ((H.card:ℝ) / Fintype.card (Tuple V r) + δ/2) := by
      refine sum_le_sum fun x _ => ?_
      have hh := (abs_le.mp (hσ.event (i.trans x) H)).2
      change (∑ g, σ.w g * bit H (onTuple r g (i.trans x))) ≤ _
      simp only [bit,mul_ite,mul_one,mul_zero]
      linarith only [hh]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end
end Four

end

-- TrimBoundary.lean
section

/-! # Boundary cost of discarding tuples -/
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem bit_sum {X : Type*} [Fintype X] [DecidableEq X] (E : Finset X) :
    (∑ x, bit E x) = E.card := by
  simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem trim_change {E F : Finset (Tuple V k)} (h : F ⊆ E) (g : Equiv.Perm V) :
    changeSum F g ≤ changeSum E g + 2 * ((E.card:ℝ) - F.card) := by
  let D (x : Tuple V k) := bit E x - bit F x
  have hp (x) : 0 ≤ D x := by
    by_cases hx : x ∈ F
    · simp [D,bit,hx,h hx]
    · unfold D bit
      simp only [hx,↓reduceIte,sub_zero]
      split <;> norm_num
  have hd : (∑ x, D x) = (E.card:ℝ) - F.card := by
    unfold D
    rw [sum_sub_distrib,bit_sum,bit_sum]
  have ha (x y) : |bit F x - bit F y| ≤ |bit E x - bit E y| + (D x + D y) := by
    have hh := abs_le.mp (le_refl |bit E x - bit E y|)
    have hx := hp x
    have hy := hp y
    unfold D at hx hy ⊢
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,hx,hy]
  have hu := sum_le_sum (s := univ) fun x _ => ha x (onTuple k g x)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (onTuple k g) D,hd,← two_mul] at hu
  exact hu

theorem trim_boundary {E F : Finset (Tuple V k)} (h : F ⊆ E) (ρ : Prob V) :
    boundary ρ F ≤ boundary ρ E + 2 * ((E.card:ℝ) - F.card) := by
  have hu := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (trim_change h g) (ρ.nonneg g)
  simp only [mul_add,sum_add_distrib,← sum_mul,ρ.total,one_mul] at hu
  exact hu

end Four

end

-- TrimHeavy.lean
section

/-! # Discarding all projections with too many completions -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ} {σ : Prob V} {δ a b : ℝ}

/-- Heavy fibres over a projection onto r coordinates. -/
def heavy (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) : Finset (Tuple V r) :=
  univ.filter fun x => (1+a)*E.card/Fintype.card (Tuple V r) <
    ((E.filter fun z => i.trans z = x).card:ℝ)

def discard (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) :=
  E.filter fun z => i.trans z ∈ heavy E a i

theorem discard_le (E : Finset (Tuple V k)) (hσ : σ.Err r δ)
    (ha : 0 ≤ a) (i : Fin r ↪ Fin k) :
    a * (discard E a i).card ≤ (1+a) * ((E.card:ℝ) * (δ/2) + boundary σ E) := by
  let H := heavy E a i
  let K : ℝ := Fintype.card (Tuple V r)
  have hh : (1+a)*E.card * ((H.card:ℝ)/K) ≤ ((discard E a i).card:ℝ) := by
    calc
      _ = ∑ _x ∈ H, (1+a)*E.card / K := by
        rw [sum_const,nsmul_eq_mul]
        ring
      _ ≤ ∑ x ∈ H, ((E.filter fun z => i.trans z = x).card:ℝ) :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ = _ := by
        rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter E H (fun z => i.trans z)]
        rfl
  have hl := trim_transport E hσ i H
  change ((discard E a i).card:ℝ) ≤ E.card * ((H.card:ℝ)/K + δ/2) + boundary σ E at hl
  linarith only [hh,mul_le_mul_of_nonneg_left hl (by linarith only [ha] : 0 ≤ 1+a)]

abbrev ProjSeven := Σ r : Fin 7, Fin r.val ↪ Fin 7

theorem small_projections : Fintype.card ProjSeven ≤ 1000000 := by
  rw [Fintype.card_sigma]
  have h (r : Fin 7) : Fintype.card (Fin r.val ↪ Fin 7) ≤ 7^6 := by
    have h₀ := Fintype.card_le_of_injective
      (fun x : Fin r.val ↪ Fin 7 => (x : Fin r.val → Fin 7))
      (fun _ _ he => Function.Embedding.ext (congrFun he))
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h₀
    exact h₀.trans (Nat.pow_le_pow_right (by decide) (show r.val ≤ 6 by omega))
  refine (sum_le_sum (s := univ) fun r _ => h r).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  decide

def trimOut (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) :=
  univ.biUnion (fun p : ProjSeven => discard E a p.2)

def trim (E : Finset (Tuple V 7)) (a : ℝ) : Finset (Tuple V 7) := E \ trimOut E a

theorem trim_subset (E : Finset (Tuple V 7)) (a : ℝ) : trim E a ⊆ E :=
  sdiff_subset

theorem trim_loss (E : Finset (Tuple V 7)) (hσ : σ.Err 6 δ)
    (hn : 6 ≤ Fintype.card V) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (he : (1+a) * ((E.card:ℝ) * (δ/2) + boundary σ E) ≤ a*b)
    (hp : 0 < a) :
    (E.card:ℝ) - (trim E a).card ≤ 1000000 * b := by
  have hu : trimOut E a ⊆ E := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  rw [trim,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu),sub_sub_cancel]
  calc
    _ ≤ ∑ p : ProjSeven, ((discard E a p.2).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _p : ProjSeven, b := by
      refine sum_le_sum fun p _ => le_of_mul_le_mul_left ?_ hp
      exact (discard_le E (hσ.mono (by omega : p.1.val ≤ 6) hn) ha p.2).trans he
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_projections) hb

theorem trim_bound (E : Finset (Tuple V 7)) (ha : 0 ≤ a) (hr : r ≤ 6)
    (i : Fin r ↪ Fin 7) (x : Tuple V r) :
    (((trim E a).filter fun z => i.trans z = x).card:ℝ) ≤
      (1+a)*E.card / Fintype.card (Tuple V r) := by
  by_cases hh : x ∈ heavy E a i
  · have hz : ((trim E a).filter fun z => i.trans z = x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz,hzx⟩ := mem_filter.mp hz
      obtain ⟨hzE,hzout⟩ := mem_sdiff.mp hz
      refine hzout (mem_biUnion.mpr ⟨⟨⟨r,by omega⟩,i⟩,mem_univ _,?_⟩)
      exact mem_filter.mpr ⟨hzE,hzx.symm ▸ hh⟩
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  · apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (trim_subset E a))))
    exact le_of_not_gt fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩)

end
end Four


end

-- TrimRegular.lean
section

/-!
# Regularization of the seven-point relation

All projections of size at most six can be treated simultaneously. Even
if the same coordinates are counted in all possible orders there are
fewer than a million conditions.
-/
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma trim_numbers (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    let L := Real.log n
    let a := L^(-10:ℝ)
    let b := L^(-40:ℝ)
    let c := L^(-50:ℝ)
    let ε := L^(-35:ℝ)
    0 < a ∧ a ≤ 1 ∧ 0 < b ∧ c = a*b ∧ (n:ℝ)^(-50:ℝ) ≤ c ∧
    c ≤ b ∧ 10000000*b ≤ ε := by
  intro L a b c ε
  have hl : 100000000 ≤ L := hL
  have hp : 0 < L := by linarith only [hl]
  have h₁ : 1 ≤ L := by linarith only [hl]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := Five.n_of_log n hL; omega)
  have hl' : L ≤ n := by unfold L; linarith only [Real.log_le_sub_one_of_pos hn]
  refine ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num),
    Real.rpow_pos_of_pos hp _,?_,Real.rpow_le_rpow_of_nonpos hp hl' (by norm_num),
    Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num),?_⟩
  · unfold c a b
    rw [← Real.rpow_add hp]
    norm_num
  · have hu : 10000000 ≤ L^(5:ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ) ≤ 5))
      rw [Real.rpow_one]
      linarith only [hl]
    refine le_trans (mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hp (-40)).le) ?_
    unfold ε
    rw [← Real.rpow_add hp]
    norm_num

theorem trim_relation {E : Finset (Tuple V 7)} {σ ν : Prob V}
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hd : RelationData E σ ν) :
    let L := Real.log (Fintype.card V)
    let a := L^(-10:ℝ)
    let ε := L^(-35:ℝ)
    ∃ E₀ ⊆ E, (1-ε)*(E.card:ℝ) ≤ E₀.card ∧
      boundary σ E₀ ≤ ε * E.card ∧ boundary ν E₀ ≤ ε * E.card ∧
      ∀ (r : ℕ), r ≤ 6 → ∀ (i : Fin r ↪ Fin 7) (x : Tuple V r),
        ((E₀.filter (fun z => i.trans z = x)).card:ℝ) ≤
          (1+a)*E.card / Fintype.card (Tuple V r) := by
  intro L a ε
  let b := L^(-40:ℝ)
  let c := L^(-50:ℝ)
  let δ := (Fintype.card V:ℝ)^(-50:ℝ)
  obtain ⟨ha,ha',hb,hc,hδ,hcb,hε⟩ := trim_numbers _ hL
  change 0 < a at ha
  change a ≤ 1 at ha'
  change 0 < b at hb
  change c = a*b at hc
  change δ ≤ c at hδ
  change c ≤ b at hcb
  change 10000000*b ≤ ε at hε
  obtain ⟨_,_,hσ,hs,hν,_⟩ := hd
  change boundary σ E ≤ c * E.card at hs
  change boundary ν E ≤ c * E.card at hν
  have hn : 6 ≤ Fintype.card V := by have := Five.n_of_log _ hL; omega
  have hn' := Nat.cast_nonneg (α:=ℝ) E.card
  have hpos : 0 < c := hc.symm ▸ mul_pos ha hb
  have hbudget : (1+a) * ((E.card:ℝ) * (δ/2) + boundary σ E) ≤
      a * (4*b*E.card) := by
    calc
      _ ≤ (1+a) * (2*c*E.card) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hs,mul_le_mul_of_nonneg_right hδ hn',mul_nonneg hpos.le hn']
      _ ≤ 2 * (2*c*E.card) := mul_le_mul_of_nonneg_right
        (by linarith only [ha']) (by positivity)
      _ = _ := by rw [hc]; ring
  have hloss := trim_loss E (err_of_close hσ) hn ha.le (by positivity) hbudget ha
  have he := mul_le_mul_of_nonneg_right hε hn'
  have hc' := mul_le_mul_of_nonneg_right hcb hn'
  have hb' := mul_nonneg hb.le hn'
  have hu := trim_subset E a
  refine ⟨trim E a,hu,?_,?_,?_,fun _ => trim_bound E ha.le⟩
  · linarith only [hloss,he,hb']
  · linarith only [trim_boundary hu σ,hs,hloss,he,hb',hc']
  · linarith only [trim_boundary hu ν,hν,hloss,he,hb',hc']

end Four

end

-- TrimScales.lean
section

/-! # The natural size of a one-point completion -/
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V]

def completionScale (E : Finset (Tuple V 7)) : ℝ := E.card / (Fintype.card (Tuple V 6):ℝ)

lemma tuple_card_pos {k : ℕ} (hn : k ≤ Fintype.card V) : 0 < Fintype.card (Tuple V k) := by
  rw [WordBall.label_card,Nat.descFactorial_pos]
  exact hn

lemma six_by_five (hn : 5 ≤ Fintype.card V) :
    (Fintype.card (Tuple V 6):ℝ) = ((Fintype.card V:ℝ)-5)*Fintype.card (Tuple V 5) := by
  rw [WordBall.label_card,WordBall.label_card,Nat.descFactorial_succ,Nat.cast_mul,
    Nat.cast_sub hn]
  norm_num

lemma seven_by_six (hn : 6 ≤ Fintype.card V) :
    (Fintype.card (Tuple V 7):ℝ) = ((Fintype.card V:ℝ)-6)*Fintype.card (Tuple V 6) := by
  rw [WordBall.label_card,WordBall.label_card,Nat.descFactorial_succ,Nat.cast_mul,
    Nat.cast_sub hn]
  norm_num

lemma scale_mul (hn : 6 ≤ Fintype.card V) (E : Finset (Tuple V 7)) :
    completionScale E * Fintype.card (Tuple V 6) = (E.card:ℝ) :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr (tuple_card_pos hn)).ne'

theorem scale_density (hn : 7 ≤ Fintype.card V) (E : Finset (Tuple V 7)) :
    completionScale E =
      ((Fintype.card V:ℝ)-6) * ((E.card:ℝ) / Fintype.card (Tuple V 7)) := by
  apply mul_right_cancel₀ (Nat.cast_pos.mpr (tuple_card_pos hn) :
    (0:ℝ) < Fintype.card (Tuple V 7)).ne'
  rw [mul_assoc _ (_ / _),div_mul_cancel₀ _ (Nat.cast_pos.mpr (tuple_card_pos hn)).ne',
    seven_by_six (by omega),mul_left_comm,scale_mul (by omega)]

theorem scale_graphs (hn : 6 ≤ Fintype.card V) (E : Finset (Tuple V 7)) :
    (Fintype.card (Tuple V 5):ℝ)⁻¹ * E.card =
      ((Fintype.card V:ℝ)-5) * completionScale E := by
  have hp : (0:ℝ) < Fintype.card (Tuple V 5) :=
    Nat.cast_pos.mpr (tuple_card_pos (by omega : 5 ≤ Fintype.card V))
  have h := scale_mul hn E
  rw [six_by_five (by omega)] at h
  rw [← h]
  field_simp

theorem scale_ub {E : Finset (Tuple V 7)} (hn : 7 ≤ Fintype.card V)
    (he : 100*E.card ≤ 51*Fintype.card (Tuple V 7)) :
    completionScale E ≤ 0.51*((Fintype.card V:ℝ)-6) := by
  have hu : (E.card:ℝ) / Fintype.card (Tuple V 7) ≤ 0.51 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (tuple_card_pos hn))]
    have h : 100*(E.card:ℝ) ≤ 51*Fintype.card (Tuple V 7) := by exact_mod_cast he
    linarith only [h]
  rw [scale_density hn,mul_comm (0.51:ℝ)]
  exact mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (by exact_mod_cast (by omega : 6 ≤ Fintype.card V)))

theorem scale_cap_ub {E : Finset (Tuple V 7)} (hn : 7 ≤ Fintype.card V)
    (he : 100*E.card ≤ 51*Fintype.card (Tuple V 7)) {a : ℝ} (ha : a ≤ 1/100) :
    (1+a)*completionScale E ≤ 0.52*((Fintype.card V:ℝ)-1) := by
  have h := scale_ub hn he
  have hd : 0 ≤ completionScale E := by unfold completionScale; positivity
  have hn' : (7:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right ha hd,h,hn']

theorem small_powers {L : ℝ} (hl : 100000000 ≤ L) :
    0 < L^(-10:ℝ) ∧ L^(-10:ℝ) ≤ 1/100 ∧ 0 < L^(-35:ℝ) ∧ L^(-35:ℝ) ≤ 1/100 := by
  have hp : 0 < L := by linarith only [hl]
  have h₁ : 1 ≤ L := by linarith only [hl]
  have h : L^(-1:ℝ) ≤ 1/100 := by
    rw [Real.rpow_neg_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
  exact ⟨Real.rpow_pos_of_pos hp _,
    (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)).trans h,Real.rpow_pos_of_pos hp _,
    (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)).trans h⟩

end
end Four

end
