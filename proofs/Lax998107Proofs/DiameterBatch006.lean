import Lax998107Proofs.DiameterBatch005

namespace Lax998107Proofs

-- Decompose.lean
section

/-!
# Decomposition into harmonic functions on subtuples

Work first on the set of labels outside the prefix. Average mixed
differences against auxiliary tuples, retaining only the differences
whose selected coordinates avoid the auxiliary tuple. A swap proves
the zero-sum identity. The remaining estimates are pointwise.
-/

namespace Decompose
open Finset LowDegree PrefixMixing MatrixTransfer HarmonicSwap

variable {r : ℕ}

noncomputable def order (S : Finset (Fin r)) : Fin S.card ≃ ↥S :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])

/-- The enumeration chosen here is fixed throughout the decomposition. -/
noncomputable def pick (S : Finset (Fin r)) : Fin S.card ↪ Fin r where
  toFun j := (order S j).val
  inj' _ _ h := (order S).injective (Subtype.ext h)

theorem pick_mem (S : Finset (Fin r)) (j : Fin S.card) : pick S j ∈ S :=
  (order S j).property

theorem pick_onto {S : Finset (Fin r)} {j : Fin r} (hj : j ∈ S) :
    ∃ k, pick S k = j := by
  obtain ⟨k,hk⟩ := (order S).surjective ⟨j,hj⟩
  exact ⟨k,congrArg Subtype.val hk⟩

section Difference
variable {α : Type*}

private def distinctOn (S : Finset (Fin r)) (z : Fin r → α) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S, z j = z k → j = k

private def admissible (S : Finset (Fin r)) (z y : Fin r → α) : Prop :=
  Function.Injective y ∧ distinctOn S z ∧ ∀ j ∈ S, ∀ k, z j ≠ y k

private noncomputable def term (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z y : Fin r → α) : ℝ := by
  classical
  exact if admissible S z y then diff S (fun R => F (mix z y R)) else 0

private lemma admissible_update {S : Finset (Fin r)} {j : Fin r} (hj : j ∈ S)
    (z y : Fin r → α) (a : α) :
    admissible S (Function.update z j a) y ↔ distinctOn (S.erase j) z ∧
      Allowed S j z (a,y) := by
  constructor
  · rintro ⟨hy,hd,ha⟩
    refine ⟨?_,hy,?_,ha⟩
    · intro k hk l hl he
      obtain ⟨hkj,hkS⟩ := mem_erase.mp hk
      obtain ⟨hlj,hlS⟩ := mem_erase.mp hl
      exact hd k hkS l hlS (by simpa [hkj,hlj] using he)
    · intro k hk hkj he
      exact hkj (hd k hk j hj (by simpa [hkj] using he.symm))
  · rintro ⟨hd,hy,ha,hxy⟩
    refine ⟨hy,?_,hxy⟩
    intro k hk l hl he
    by_cases hkj : k = j
    · subst k
      by_cases hlj : l = j
      · exact hlj.symm
      · exact (ha l hl hlj (by simpa [hlj] using he)).elim
    · by_cases hlj : l = j
      · subst l
        exact (ha k hk hkj (by simpa [hkj] using he.symm)).elim
      · exact hd k (mem_erase.mpr ⟨hkj,hk⟩) l (mem_erase.mpr ⟨hlj,hl⟩)
          (by simpa [hkj,hlj] using he)

private lemma term_congr (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z z' y : Fin r → α) (he : ∀ j ∈ S, z j = z' j) :
    term S F z y = term S F z' y := by
  classical
  have heq (u v : Fin r → α) (h : ∀ j ∈ S, u j = v j) :
      admissible S u y → admissible S v y := by
    rintro ⟨hy,hd,ha⟩
    refine ⟨hy,?_,?_⟩
    · intro j hj k hk h'
      exact hd j hj k hk ((h j hj).trans (h'.trans (h k hk).symm))
    · intro j hj k
      rw [← h j hj]
      exact ha j hj k
  have ha : admissible S z y ↔ admissible S z' y :=
    ⟨heq z z' he, heq z' z (fun j hj => (he j hj).symm)⟩
  have hmix (R : Finset (Fin r)) (hr : R ∈ S.powerset) : mix z y R = mix z' y R := by
    funext j
    by_cases hj : j ∈ R
    · simp [mix,hj,he j (mem_powerset.mp hr hj)]
    · simp [mix,hj]
  have hd : diff S (fun R => F (mix z y R)) = diff S (fun R => F (mix z' y R)) := by
    unfold diff
    exact sum_congr rfl fun R hr => by simp only [hmix R hr]
  unfold term
  simp only [ha, hd]

variable [Fintype α] [DecidableEq α]

private noncomputable def part (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z : Fin r → α) : ℝ :=
  (∑ y : Fin r ↪ α, term S F z y) / (Fintype.card (Fin r ↪ α) : ℝ)

omit [DecidableEq α] in
private lemma part_congr (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z z' : Fin r → α) (he : ∀ j ∈ S, z j = z' j) : part S F z = part S F z' := by
  unfold part
  exact congrArg (fun x : ℝ => x / (Fintype.card (Fin r ↪ α) : ℝ))
    (sum_congr rfl fun y _ => term_congr S F z z' y he)

/-- Summing a selected coordinate together with the auxiliary tuple
allows the involution exchanging the two entries in that coordinate. -/
private lemma part_zero {S : Finset (Fin r)} {j : Fin r} (hj : j ∈ S)
    (F : (Fin r → α) → ℝ) (z : Fin r → α) :
    (∑ a, part S F (Function.update z j a)) = 0 := by
  classical
  have he (a : α) : (∑ y : Fin r ↪ α, term S F (Function.update z j a) y) =
      ∑ y : Fin r → α, term S F (Function.update z j a) y := by
    symm
    apply inj_sum _ _ (fun _ => rfl)
    intro y hy
    have hn : ¬admissible S (Function.update z j a) y := fun h => hy h.1
    simp [term,hn]
  unfold part
  simp only [he, ← sum_div]
  suffices hz : (∑ p : α × (Fin r → α), term S F (Function.update z j p.1) p.2) = 0 by
    rw [Fintype.sum_prod_type] at hz
    rw [hz, zero_div]
  by_cases hd : distinctOn (S.erase j) z
  · refine Eq.trans ?_ (sum_swap_zero hj F z)
    unfold pairs
    rw [sum_filter]
    apply sum_congr rfl
    rintro ⟨a,y⟩ _
    simp only [term,admissible_update hj,hd,true_and]
  · apply sum_eq_zero
    rintro ⟨a,y⟩ _
    simp [term,admissible_update hj,hd]


omit [DecidableEq α] [Fintype α] in
private lemma term_bound (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (hf : ∀ z, |F z| ≤ 2) (z y : Fin r → α) :
    |term S F z y| ≤ (2 : ℝ)^(S.card+1) := by
  classical
  unfold term
  split
  · unfold diff
    calc
      _ ≤ ∑ R ∈ S.powerset, |(-1 : ℝ)^(S.card-R.card) * F (mix z y R)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _R ∈ S.powerset, (2 : ℝ) := by
        apply sum_le_sum
        intro R _
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact hf _
      _ = (2 : ℝ)^(S.card+1) := by
        rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  · rw [abs_zero]
    positivity

omit [DecidableEq α] in
private lemma part_bound (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (hf : ∀ z, |F z| ≤ 2) (z : Fin r → α) :
    |part S F z| ≤ (2 : ℝ)^(S.card+1) := by
  unfold part
  rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card (Fin r ↪ α) from Nat.cast_nonneg _)]
  by_cases h : Fintype.card (Fin r ↪ α) = 0
  · rw [h,Nat.cast_zero,div_zero]
    positivity
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
  calc
    _ ≤ ∑ y : Fin r ↪ α, |term S F z y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Fin r ↪ α, (2 : ℝ)^(S.card+1) :=
      sum_le_sum fun y _ => term_bound S F hf z y
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

private noncomputable def fill (S : Finset (Fin r)) (base : Fin r → α)
    (u : Fin S.card → α) : Fin r → α :=
  Function.extend (pick S) u base

omit [DecidableEq α] [Fintype α] in
private lemma fill_pick (S : Finset (Fin r)) (base : Fin r → α)
    (u : Fin S.card → α) (k : Fin S.card) : fill S base u (pick S k) = u k :=
  (pick S).injective.extend_apply _ _ _

private noncomputable def subpart (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base : Fin r → α) (u : Fin S.card → α) : ℝ :=
  part S F (fill S base u)

omit [DecidableEq α] in
private lemma subpart_eval (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base z : Fin r → α) :
    subpart S F base (fun j => z (pick S j)) = part S F z := by
  apply part_congr
  intro k hk
  obtain ⟨l, rfl⟩ := pick_onto hk
  exact fill_pick _ _ _ _

omit [DecidableEq α] in
private lemma subpart_support (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base : Fin r → α) (u : Fin S.card → α) (hu : ¬Function.Injective u) :
    subpart S F base u = 0 := by
  classical
  unfold subpart part
  suffices he : (∑ y : Fin r ↪ α, term S F (fill S base u) y) = 0 by rw [he,zero_div]
  apply sum_eq_zero
  intro y _
  have hn : ¬ admissible S (fill S base u) y := by
    intro ha
    apply hu
    intro j k hjk
    exact (pick S).injective (ha.2.1 _ (pick_mem S j) _ (pick_mem S k)
      (by rw [fill_pick, fill_pick, hjk]))
  simp [term,hn]

private lemma subpart_zero (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base : Fin r → α) (u : Fin S.card → α) (j : Fin S.card) :
    (∑ a, subpart S F base (Function.update u j a)) = 0 := by
  refine Eq.trans ?_ (part_zero (pick_mem S j) F (fill S base u))
  apply sum_congr rfl
  intro a _
  apply part_congr
  intro k hk
  obtain ⟨l,rfl⟩ := pick_onto hk
  rw [fill_pick]
  by_cases hj : l = j
  · subst l
    simp
  · have he : pick S l ≠ pick S j := fun h => hj ((pick S).injective h)
    simp [he,hj,fill_pick]


/-- For an injective argument the mask is precisely the set of positions
whose labels do not occur in the auxiliary tuple. -/
private lemma part_sum (F : (Fin r → α) → ℝ) (z : Fin r → α)
    (hz : Function.Injective z) :
    (∑ S : Finset (Fin r), part S F z) =
      (∑ y : Fin r ↪ α, F (mix z y (univ.filter (fun i => ∀ j, z i ≠ y j)))) /
        (Fintype.card (Fin r ↪ α) : ℝ) := by
  classical
  unfold part
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  let A := univ.filter (fun i => ∀ j, z i ≠ y j)
  refine Eq.trans ?_ (sum_masked A F z y)
  rw [powerset_univ]
  apply sum_congr rfl
  intro S _
  have ha : admissible S z y ↔ S ⊆ A := by
    constructor
    · exact fun h j hj => mem_filter.mpr ⟨mem_univ _, h.2.2 j hj⟩
    · intro hS
      exact ⟨y.injective,fun _ _ _ _ he => hz he,fun _ hj => (mem_filter.mp (hS hj)).2⟩
  simp only [term, ha]

end Difference

section Lifting
variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}

/-- Extend a function on the complement by zero on tuples hitting the prefix. -/
private noncomputable def extendZero (x : Tuple V i)
    (g : (Fin s → ↥(Complement.outside x)) → ℝ) (z : Fin s → V) : ℝ :=
  if hz : ∀ j, z j ∈ Complement.outside x then g (fun j => ⟨z j,hz j⟩) else 0

private lemma extendZero_val (x : Tuple V i) (g : (Fin s → ↥(Complement.outside x)) → ℝ)
    (w : Fin s → ↥(Complement.outside x)) :
    extendZero x g (fun j => (w j).val) = g w := by
  unfold extendZero
  rw [dif_pos (fun j => (w j).property)]

private lemma extendZero_bound (x : Tuple V i) (g : (Fin s → ↥(Complement.outside x)) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ w, |g w| ≤ M) (z : Fin s → V) :
    |extendZero x g z| ≤ M := by
  unfold extendZero
  split
  · exact hg _
  · rw [abs_zero]
    exact hM

private lemma extendZero_harmonic (x : Tuple V i)
    (g : (Fin s → ↥(Complement.outside x)) → ℝ)
    (hsupp : ∀ u, ¬Function.Injective u → g u = 0)
    (hsum : ∀ u j, ∑ a, g (Function.update u j a) = 0) :
    harmonic prefixRow x (extendZero x g) := by
  constructor
  · intro z hz
    unfold extendZero
    split
    · rename_i h
      apply hsupp
      intro hinj
      apply hz
      refine ⟨?_,fun j => Complement.mem_outside.mp (h j)⟩
      intro j k he
      exact hinj (Subtype.ext he)
    · rfl
  · intro z j
    by_cases he : ∃ a : V, ∀ k, Function.update z j a k ∈ Complement.outside x
    · obtain ⟨a,ha⟩ := he
      let w : Fin s → ↥(Complement.outside x) := fun k => ⟨Function.update z j a k,ha k⟩
      calc
        _ = ∑ b ∈ Complement.outside x, extendZero x g (Function.update z j b) := by
          symm
          apply sum_subset (subset_univ _)
          intro b _ hb
          have hn : ¬∀ k, Function.update z j b k ∈ Complement.outside x :=
            fun h => hb (by simpa using h j)
          exact dif_neg hn
        _ = ∑ b, g (Function.update w j b) := by
          refine sum_bij' (fun b hb => ⟨b,hb⟩) (fun b _ => b.val)
            (fun _ _ => mem_univ _) (fun b _ => b.property) (fun _ _ => rfl)
            (fun _ _ => rfl) ?_
          intro b hb
          have heq : Function.update z j b =
              fun k => (Function.update w j (⟨b,hb⟩ : ↥(Complement.outside x)) k).val := by
            funext k
            by_cases hk : k = j <;> simp [hk,w]
          rw [heq, extendZero_val]
        _ = 0 := hsum w j
    · apply sum_eq_zero
      intro a _
      exact dif_neg (show ¬∀ k, Function.update z j a k ∈ Complement.outside x
        from fun h => he ⟨a,h⟩)

end Lifting


variable {V : Type*} [Fintype V] [DecidableEq V] {i : ℕ}

/-- Each summand is harmonic on its selected positions and has norm
at most 2^(|S|+1). The identity is asserted on every valid suffix. -/
theorem exists_parts (x : Tuple V i) (hsize : 4*r^2 ≤ Fintype.card V-i)
    (f : (Fin r → V) → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    ∃ g : ∀ S : Finset (Fin r), (Fin S.card → V) → ℝ,
      (∀ S z, |g S z| ≤ (2:ℝ)^(S.card+1)) ∧
      (∀ S, harmonic prefixRow x (g S)) ∧
      ∀ z, valid (prefixRow x) z → f z = ∑ S, g S (fun j => z (pick S j)) := by
  have hs : 4*r^2 ≤ Fintype.card ↥(Complement.outside x) := by
    rw [Complement.card]
    exact hsize
  let test := fun w : Fin r → ↥(Complement.outside x) => f (fun j => (w j).val)
  obtain ⟨F,hbound,hF⟩ := MaskedInverse.invert hs test (fun _ => hf _)
  have hr : Fintype.card (Fin r) ≤ Fintype.card ↥(Complement.outside x) := by
    rw [Fintype.card_fin]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) r
    omega
  obtain ⟨base⟩ := Function.Embedding.nonempty_of_card_le hr
  refine ⟨fun S => extendZero x (subpart S F base),?_,?_,?_⟩
  · intro S z
    exact extendZero_bound x (subpart S F base) (by positivity)
      (fun u => part_bound S F hbound (fill S base u)) z
  · intro S
    exact extendZero_harmonic x _ (subpart_support S F base) (subpart_zero S F base)
  · intro z hz
    let w : Fin r → ↥(Complement.outside x) :=
      fun j => ⟨z j,Complement.mem_outside.mpr (hz.2 j)⟩
    have hw : Function.Injective w := fun _ _ he => hz.1 (congrArg Subtype.val he)
    refine (hF w).trans ((part_sum F w hw).symm.trans ?_)
    apply sum_congr rfl
    intro S _
    have he := extendZero_val x (subpart S F base) (fun j => w (pick S j))
    rw [subpart_eval] at he
    exact he.symm

end Decompose



end

-- StepBridge.lean
section

/-!
## Realize q independent steps by one law on permutations

A probability on the ball assigns equal weight to each distinct element.
The suffix may have any dependence on the initial prefix.
-/
open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer
namespace StepBridge
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W i s : ℕ} {σ p : Prob V}

def onBall (S : Finset (Equiv.Perm V)) (W : ℕ) : Prob V where
  w g := if g ∈ ball S W then ((ball S W).card : ℝ)⁻¹ else 0
  nonneg g := by split <;> positivity
  total := by
    have hc : 0 < (ball S W).card := card_pos.mpr ⟨1,one_mem S W⟩
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]

lemma onBall_E (f : Equiv.Perm V → ℝ) :
    (onBall S W).E f = (∑ g : ↥(ball S W), f g.val) / (ball S W).card := by
  simp only [E,onBall,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← mul_sum,div_eq_mul_inv]
  rw [mul_comm,← sum_attach (ball S W) f, univ_eq_attach]

theorem onBall_support (S : Finset (Equiv.Perm V)) (W : ℕ) :
    (onBall S W).Supported S W := by
  intro g hg
  by_contra h
  simp [onBall,h] at hg

def ident (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w g := if g = 1 then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

def chunk (S : Finset (Equiv.Perm V)) (W : ℕ) (σ : Prob V) : ℕ → Prob V
  | 0 => ident V
  | q+1 => (σ.thenP (onBall S W)).thenP (chunk S W σ q)

theorem support (hσ : σ.Supported S W) (q : ℕ) :
    (chunk S W σ q).Supported S (2*q*W) := by
  induction q with
  | zero =>
    intro g hg
    have he : g = 1 := by by_contra h; simp [chunk,ident,h] at hg
    rw [he]
    exact one_mem _ _
  | succ q ih =>
    rw [chunk,show 2*(q+1)*W = W+W+2*q*W by ring]
    exact (hσ.thenP (onBall_support S W)).thenP ih

def act (f : Tuple V i → (Fin s → V) → ℝ)
    (x : Tuple V i) (z : Fin s → V) (g : Equiv.Perm V) :=
  f (onTuple i g x) (postperm (Fin s) g z)

omit [Fintype V] [DecidableEq V] in
theorem act_mul (f : Tuple V i → (Fin s → V) → ℝ)
    (x : Tuple V i) (z : Fin s → V) (g h : Equiv.Perm V) :
    act f x z (h*g) = act f (onTuple i g x) (postperm (Fin s) g z) h := rfl

theorem chunk_E (S : Finset (Equiv.Perm V)) (W : ℕ) (σ : Prob V)
    (q : ℕ) (f : Tuple V i → (Fin s → V) → ℝ) (x : Tuple V i) (z : Fin s → V) :
    (chunk S W σ q).E (act f x z) =
    ((experiment S W i s σ.w σ.nonneg σ.total).step^[q] f) x z := by
  induction q generalizing x z with
  | zero =>
    simp only [chunk,ident,E,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,
      act,onTuple_one,Function.iterate_zero_apply]
    rfl
  | succ q ih =>
    rw [chunk,E_thenP,Function.iterate_succ_apply',WordBall.step]
    simp only [act_mul,ih]
    rw [E_thenP]
    simp only [onBall_E]
    rfl

/-- Push the law forward to the observed prefix and any selected coordinates. -/
def joint (p : Prob V) (x : Tuple V i) (z : Fin s → V) (y : Tuple V i) (t : Fin s → V) : ℝ :=
  ∑ g, if onTuple i g x = y then if postperm (Fin s) g z = t then p.w g else 0 else 0

lemma joint_nn (p : Prob V) (x : Tuple V i) (z : Fin s → V) (y : Tuple V i) (t : Fin s → V) :
    0 ≤ joint p x z y t := by
  refine sum_nonneg fun g _ => ?_
  split
  · split
    · exact p.nonneg g
    · exact le_rfl
  · exact le_rfl

lemma marginal (p : Prob V) (x : Tuple V i) (z : Fin s → V) (y : Tuple V i) :
    (∑ t, joint p x z y t) = ∑ g, if onTuple i g x = y then p.w g else 0 := by
  unfold joint
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  by_cases h : onTuple i g x = y <;> simp [h]

lemma joint_one (p : Prob V) (x : Tuple V i) (z : Fin s → V) :
    (∑ y, ∑ t, joint p x z y t) = 1 := by
  simp only [marginal]
  rw [sum_comm]
  simp [p.total]

lemma joint_E (p : Prob V) (x : Tuple V i) (z : Fin s → V)
    (f : Tuple V i → (Fin s → V) → ℝ) :
    (∑ y, ∑ t, joint p x z y t * f y t) = p.E (act f x z) := by
  unfold joint
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Tuple V i))) (t := (univ : Finset (Equiv.Perm V)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp [ite_mul,act]


theorem abs_chunk (p : Prob V) (S : Finset (Equiv.Perm V)) (W : ℕ) (σ : Prob V)
    (q : ℕ) (f : Tuple V i → (Fin s → V) → ℝ) (x : Tuple V i) (z : Fin s → V) :
    |(p.thenP (chunk S W σ q)).E (act f x z)| ≤
      ∑ y, ∑ t, joint p x z y t *
        |((experiment S W i s σ.w σ.nonneg σ.total).step^[q] f) y t| := by
  rw [E_thenP,joint_E p x z (fun y t =>
    |((experiment S W i s σ.w σ.nonneg σ.total).step^[q] f) y t|)]
  simp only [act_mul,chunk_E]
  unfold E
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g _
  rw [abs_mul,abs_of_nonneg (p.nonneg g)]
  exact le_rfl

end
end StepBridge

end

-- TupleSplit.lean
section

/-! ## Conditioning a test on a prefix, using one fixed suffix type -/

open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer StepBridge
namespace TupleSplit
noncomputable section
variable {V : Type*} {i r k : ℕ}

def left (x : Tuple V (i+r)) : Tuple V i where
  toFun j := x (finSumFinEquiv (.inl j))
  inj' _ _ h := Sum.inl.inj (finSumFinEquiv.injective (x.injective h))

def right (x : Tuple V (i+r)) : Fin r → V :=
  fun j => x (finSumFinEquiv (.inr j))

theorem ok (x : Tuple V (i+r)) : valid (prefixRow (left x)) (right x) := by
  constructor
  · intro j l h
    exact Sum.inr.inj (finSumFinEquiv.injective (x.injective h))
  · intro j l h
    exact Sum.inr_ne_inl (finSumFinEquiv.injective (x.injective h))

def join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) : Tuple V (i+r) :=
  let a : Fin i ⊕ Fin r ↪ V := ⟨Sum.elim x z, by
    rintro (b|b) (c|c) he
    · exact congrArg Sum.inl (x.injective he)
    · exact (h.2 c b (Eq.symm he)).elim
    · exact (h.2 b c he).elim
    · exact congrArg Sum.inr (h.1 he)⟩
  finSumFinEquiv.symm.toEmbedding.trans a

theorem left_join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) :
    left (join x z h) = x := by
  apply Function.Embedding.ext
  intro j
  simp [left,join]
  rfl

theorem right_join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) :
    right (join x z h) = z := by
  funext j
  simp [right,join]
  rfl

theorem join_parts (x : Tuple V (i+r)) :
    join (left x) (right x) (ok x) = x := by
  apply Function.Embedding.ext
  intro j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
  cases a <;> simp [left,right,join]

theorem left_act (x : Tuple V (i+r)) (g : Equiv.Perm V) :
    left (onTuple (i+r) g x) = onTuple i g (left x) := rfl
theorem right_act (x : Tuple V (i+r)) (g : Equiv.Perm V) :
    right (onTuple (i+r) g x) = postperm (Fin r) g (right x) := rfl



/-- A small-coordinate test only sees an (i+r)-tuple. -/
theorem small [Fintype V] [DecidableEq V] {p : Prob V} {e : ℝ} (hp : p.Err k e) (hk : i + r ≤ k)
    (hn : k ≤ Fintype.card V) (x : Tuple V i) (z : Fin r → V) (hz : valid (prefixRow x) z)
    (f : Tuple V i → (Fin r → V) → ℝ) (hf : ∀ x z, |f x z| ≤ 1) :
    |p.E (act f x z) - (unif V).E (act f x z)| ≤ e := by
  have h := hp.mono hk hn (join x z hz)
    (fun y => f (left y) (right y)) (fun _ => hf _ _)
  simp only [left_act,right_act,left_join,right_join] at h
  exact h

def rowTest (F : Tuple V (i+r) → ℝ) (x : Tuple V i) (z : Fin r → V) : ℝ := by
  classical
  exact if h : valid (prefixRow x) z then F (join x z h) else 0

theorem row_ok (F : Tuple V (i+r) → ℝ) (hf : ∀ y, |F y| ≤ 1) (x : Tuple V i)
    (z : Fin r → V) : |rowTest F x z| ≤ 1 := by
  unfold rowTest
  split
  · exact hf _
  · simp

theorem row_full (F : Tuple V (i+r) → ℝ) (y : Tuple V (i+r)) :
    rowTest F (left y) (right y) = F y := by
  unfold rowTest
  rw [dif_pos (ok y),join_parts]

end
end TupleSplit


end

-- BlockTransfer.lean
section

/-! Transfer the harmonic estimate to a single law that works for every
choice of positions. The error e is the full ℓ¹ distance, twice TV. -/
open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer StepBridge
namespace Blocks
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W i s t k D J : ℕ} {σ p : Prob V} {e δ : ℝ}

def Contracts (q : Prob V) (J t : ℕ) (δ : ℝ) : Prop :=
  ∀ {i s : ℕ}, i ≤ J → t ≤ s → s ≤ 2*t →
  ∀ {p : Prob V} {e : ℝ}, p.Err i e →
    ∀ (x : Tuple V i) (z : Fin s → V) (f : Tuple V i → (Fin s → V) → ℝ),
    Walk.GoodTest (harmonic prefixRow) f → (∀ y w, |f y w| ≤ 1) →
    |(p.thenP q).E (act f x z)| ≤ e / 2 + δ

lemma contracts (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hn : 9 ≤ Fintype.card V)
    (hD : (100/alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha/1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W)
    (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ)^((1 : ℝ)/1000))
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w) :
    Contracts (chunk S W σ ⌈100000 * Real.log (Fintype.card V)⌉₊) J
      ⌊alpha * D / Real.log (Fintype.card V)⌋₊ (Real.exp (-50 * (alpha * D))) := by
  intro i s hi hs hs' p e hp x z f hf hf1
  have ht : tv (joint p x z) ≤ e/2 := by
    unfold tv
    simp only [marginal]
    exact div_le_div_of_nonneg_right ((err_iff p i e).mp hp x) (by norm_num)
  refine (abs_chunk p S W σ _ f x z).trans ?_
  exact (equation_fourteen hsymm h hn hD hJ hJ₁ hJ₂ hJ₃ hi hs hs'
    σ.w σ.nonneg σ.total hinv hmix hf hf1 (joint p x z) (joint_nn p x z)
    (joint_one p x z)).trans (add_le_add ht le_rfl)

/-- Compare with the same steps started at uniform. This avoids changing
coordinates or proving that the mean vanishes a second time. -/
lemma compare {q : Prob V} (hq : Contracts q J t δ) (hi : i ≤ J)
    (hs : t ≤ s) (hs' : s ≤ 2*t) (hp : p.Err i e) (he : 0 ≤ e)
    (x : Tuple V i) (z : Fin s → V) (f : Tuple V i → (Fin s → V) → ℝ)
    (hf : Walk.GoodTest (harmonic prefixRow) f) (hf1 : ∀ y w, |f y w| ≤ 1) :
    |(p.thenP q).E (act f x z) - (unif V).E (act f x z)| ≤ 2 * (e + δ) := by
  have hu : (unif V).Err i 0 := by intro x f _; simp
  have ha := hq hi hs hs' hp x z f hf hf1
  have hb := hq hi hs hs' hu x z f hf hf1
  rw [unif_thenP] at hb
  exact (abs_sub _ _).trans (by linarith only [ha,hb,he])

end
end Blocks


end

-- BlockExtension.lean
section

/-!
# Extending the mixing bound to all bounded tests

For each final prefix, decompose its row of the test. The law does not
depend on the test or the tuple. The prefix and suffix use the same
permutation, even when a term only uses part of the suffix.
-/

open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer StepBridge
namespace Blocks
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s t k J : ℕ}
  {q p : Prob V} {e δ : ℝ}

lemma unit_term (hq : Contracts q J t δ) (hp : p.Err k e)
    (hi : i+t ≤ k) (hk : k ≤ J) (hn : J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (hs : s ≤ 2*t)
    (x : Tuple V i) (z : Fin s → V) (hz : valid (prefixRow x) z)
    (f : Tuple V i → (Fin s → V) → ℝ) (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ y w, |f y w| ≤ 1) :
    |(p.thenP q).E (act f x z) - (unif V).E (act f x z)| ≤ 2 * (e + δ) := by
  by_cases h : s ≤ t
  · exact (TupleSplit.small (hp.thenP q) (by omega : i+s ≤ k) (hk.trans hn)
      x z hz f hf1).trans (by linarith)
  · exact compare hq (by omega : i ≤ J) (by omega : t ≤ s) hs
      (hp.mono (by omega : i ≤ k) (hk.trans hn)) he x z f hf hf1

lemma term (hq : Contracts q J t δ) (hp : p.Err k e)
    (hi : i+t ≤ k) (hk : k ≤ J) (hn : J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (hs : s ≤ 2*t)
    (x : Tuple V i) (z : Fin s → V) (hz : valid (prefixRow x) z)
    (g : Tuple V i → (Fin s → V) → ℝ) (hg : Walk.GoodTest (harmonic prefixRow) g)
    {C : ℝ} (hC : 0 < C) (hb : ∀ y w, |g y w| ≤ C) :
    |(p.thenP q).E (act g x z) - (unif V).E (act g x z)| ≤ C * (2 * (e + δ)) := by
  let f := fun y w => g y w / C
  have hf : Walk.GoodTest (harmonic prefixRow) f := by
    intro y
    constructor
    · intro w hw
      simp [f,(hg y).1 w hw]
    · intro w j
      simp only [f,← sum_div,(hg y).2 w j,zero_div]
  have hf1 : ∀ y w, |f y w| ≤ 1 := by
    intro y w
    simp only [f,abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    exact hb y w
  have hscale : act g x z = fun u => C * act f x z u := by
    funext u
    simp only [act,f,mul_div_cancel₀ _ hC.ne']
  rw [hscale,E_mul,E_mul,← mul_sub,abs_mul,abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left (unit_term hq hp hi hk hn he hd hs x z hz f hf hf1) hC.le

lemma sum_two_pow (r : ℕ) :
    (∑ T : Finset (Fin r), (2:ℝ)^T.card) = 3^r := by
  have h := Finset.prod_one_add (f := fun _ : Fin r => (2:ℝ)) univ
  rw [powerset_univ] at h
  simpa only [prod_const,card_univ,Fintype.card_fin,show (1:ℝ)+2 = 3 by norm_num] using h.symm

/-- A common error bound for every bounded test on the enlarged tuple. -/
theorem extend (hq : Contracts q J t δ) (hp : p.Err k e)
    (hi : i+t ≤ k) (hk : k ≤ J) (hn : J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (hsize : 4*(2*t)^2 ≤ Fintype.card V-i) :
    (p.thenP q).Err (i+2*t) (4 * (3:ℝ)^(2*t) * (e+δ)) := by
  intro y F hF
  choose g hb hg heq using (fun x : Tuple V i =>
    Decompose.exists_parts x hsize (TupleSplit.rowTest F x) (TupleSplit.row_ok F hF x))
  let U (T : Finset (Fin (2*t))) := fun x => g x T
  let z (T : Finset (Fin (2*t))) := fun j => TupleSplit.right y (Decompose.pick T j)
  have hz (T : Finset (Fin (2*t))) : valid (prefixRow (TupleSplit.left y)) (z T) :=
    ⟨(TupleSplit.ok y).1.comp (Decompose.pick T).injective,
      fun j => (TupleSplit.ok y).2 (Decompose.pick T j)⟩
  let H (T : Finset (Fin (2*t))) := act (U T) (TupleSplit.left y) (z T)
  have hrec (a : Equiv.Perm V) : F (onTuple (i+2*t) a y) = ∑ T, H T a := by
    let w := onTuple (i+2*t) a y
    exact (TupleSplit.row_full F w).symm.trans
      (heq (TupleSplit.left w) (TupleSplit.right w) (TupleSplit.ok w))
  have hExp (v : Prob V) :
      v.E (fun a => F (onTuple (i+2*t) a y)) = ∑ T, v.E (H T) := by
    simp only [E,hrec,mul_sum]
    rw [sum_comm]
  rw [hExp,hExp,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ T : Finset (Fin (2*t)), (2:ℝ)^(T.card+1) * (2 * (e+δ)) := by
      refine sum_le_sum fun T _ => ?_
      have hs : T.card ≤ 2*t := by simpa using Finset.card_le_univ T
      exact term hq hp hi hk hn he hd hs (TupleSplit.left y) (z T) (hz T) (U T)
        (fun x => hg x T) (by positivity) (fun x => hb x T)
    _ = _ := by
      simp only [pow_succ,← sum_mul,sum_two_pow]
      ring

/-- This also covers the last block, which may add fewer than t points. -/
theorem add_block (hq : Contracts q J t δ) (hp : p.Err k e)
    (ht : 2*t ≤ k) (hk : k ≤ J) (hn : 16*t^2+J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) :
    (p.thenP q).Err (min (k+t) J) (4 * (3:ℝ)^(2*t) * (e+δ)) := by
  let i := min (k+t) J - 2*t
  have hi : i + 2*t = min (k+t) J := by unfold i; omega
  have hsize : 4*(2*t)^2 ≤ Fintype.card V-i := by
    rw [show 4*(2*t)^2 = 16*t^2 by ring]
    omega
  rw [← hi]
  exact extend hq hp (by omega) hk (by omega) he hd hsize

end
end Blocks


end

-- PropositionNine.lean
section

/-!
# Proposition 9

An accurate law on the word ball at D gives a symmetric accurate law
at J. Every error bound holds for every starting tuple. The estimate
for events is given explicitly by the last theorem.
-/
open Finset LowDegree Law Law.Prob

namespace Law.Prob
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {p : Prob V} {e : ℝ}

theorem accurate_iff (p : Prob V) (k : ℕ) :
    Accuracy.Accurate k p.w ↔ p.Err k (2 * Real.exp (-10 * k)) := by
  rw [err_iff]
  constructor
  · intro h x
    linarith only [h x]
  · intro h x
    linarith only [h x]

/-- Use the signed indicator to recover the factor 1/2 in total variation. -/
theorem Err.event (hp : p.Err k e) (x : Tuple V k) (A : Finset (Tuple V k)) :
    |(∑ g, if onTuple k g x ∈ A then p.w g else 0) -
      (A.card : ℝ) / Fintype.card (Tuple V k)| ≤ e / 2 := by
  let f := fun y : Tuple V k => if y ∈ A then (1 : ℝ) else 0
  have h := hp x (fun y => 2 * f y - 1) (by intro y; unfold f; split <;> norm_num)
  have hA : (unif V).E (fun g => f (onTuple k g x)) =
      (A.card : ℝ) / Fintype.card (Tuple V k) := by
    rw [E_unif]
    simp only [f,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have hB : p.E (fun g => f (onTuple k g x)) =
      ∑ g, if onTuple k g x ∈ A then p.w g else 0 := by
    simp only [E,f,mul_ite,mul_one,mul_zero]
  rw [E_sub,E_sub,E_const,E_const,sub_sub_sub_cancel_right,E_mul,E_mul,hA,hB,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]

end Law.Prob

namespace Blocks
variable {V : Type*} [Fintype V] [DecidableEq V]
    {p q : Prob V} {J k t : ℕ} {ε δ : ℝ}

/-- Uniform upper bound on the total variation distance of the tuple rows. -/
def WithinTV (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Tuple V k, (∑ y : Tuple V k, |p.imageMass x y -
    (Fintype.card (Tuple V k) : ℝ)⁻¹|) / 2 ≤ ε

lemma within_iff : WithinTV p k ε ↔ p.Err k (2*ε) := by
  rw [err_iff]
  unfold WithinTV imageMass
  constructor <;> intro h x <;> linarith only [h x]

/-- Equation (15) in total variation units. The input on harmonic tests
is supplied by Blocks.contracts from the word ball. -/
theorem equation_fifteen (hq : Contracts q J t δ) (hp : WithinTV p k ε)
    (ht : 2*t ≤ k) (hk : k ≤ J) (hn : 16*t^2+J ≤ Fintype.card V)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (ht' : 1 ≤ t) :
    WithinTV (p.thenP q) (min (k+t) J) (4 * (3:ℝ)^(2*t) * (ε+δ)) ∧
    4 * (3:ℝ)^(2*t) * (ε+δ) ≤ Real.exp (10*t) * (ε+δ) := by
  refine ⟨within_iff.mpr ?_,mul_le_mul_of_nonneg_right (Iteration.factor_exp t ht')
    (add_nonneg he hd)⟩
  intro x f hf
  refine (add_block hq (within_iff.mp hp) ht hk hn (by positivity) hd x f hf).trans ?_
  rw [mul_left_comm (2:ℝ) (4 * (3:ℝ)^(2*t)) (ε+δ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)

end Blocks

namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W D J : ℕ} {σ : Prob V}

/-- Proposition 9 with an explicit radius. The assumptions imply D ≤ n^(1/1000).
The construction works for any natural radius W. -/
theorem proposition_nine (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hn : 9 ≤ Fintype.card V)
    (hD : (100/alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha/1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W)
    (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ)^((1 : ℝ)/1000))
    (hσ : σ.Supported S W) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    ∃ (R : ℕ) (ρ : Prob V), (R : ℝ) ≤ 10^30 * W * (Real.log (Fintype.card V))^2 ∧
      ρ.Supported S R ∧ (∀ g, ρ.w g⁻¹ = ρ.w g) ∧ Accuracy.Accurate J ρ.w := by
  let t := ⌊alpha * D / Real.log (Fintype.card V)⌋₊
  let q := ⌈100000 * Real.log (Fintype.card V)⌉₊
  let A := alpha * D
  let ν := StepBridge.chunk S W σ q
  have hc : Blocks.Contracts ν J t (Real.exp (-50 * A)) :=
    Blocks.contracts hsymm h hn hD hJ hJ₁ hJ₂ hJ₃ hinv hmix
  obtain ⟨b,l,hb,ht,hroom,hl,hR,hErr⟩ :=
    Iteration.bounds (Fintype.card V) D J hn hD hJ hJ₁ hJ₃
  have step (k : ℕ) (e : ℝ) (v : Prob V) (R : ℕ)
      (hk : D ≤ k) (hk' : k < J) (he : 0 ≤ e) (hv : v.Err k e) (hs : v.Supported S R) :
      ∃ u : Prob V, u.Err (min (k+t) J) (4 * (3:ℝ)^(2*t) * (e + Real.exp (-50*A))) ∧
        u.Supported S (R + 2*q*W) :=
    ⟨v.thenP ν, Blocks.add_block hc hv (ht.trans hk) hk'.le hroom he (Real.exp_pos _).le,
      hs.thenP (StepBridge.support hσ q)⟩
  obtain ⟨u,hu,hub⟩ := Iteration.grow (t:=t) (q:=q) A hJ σ
    ((accurate_iff σ D).mp hmix) hσ step b hb
  obtain ⟨ρ,hρ,hρS,hsym⟩ :=
    Law.Prob.amplify hsymm hu (Iteration.err_nonneg t A D b) hub l hl
  refine ⟨2*l*((1+2*b*q)*W),ρ,?_,hρS,hsym,?_⟩
  · calc
      _ = (2*l*(1+2*b*q) : ℝ) * W := by push_cast; ring
      _ ≤ (10^30 * (Real.log (Fintype.card V))^2) * W :=
        mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg W)
      _ = _ := by ring
  · apply (accurate_iff ρ J).mpr
    intro x f hf
    exact ((hρ x f hf).trans hErr).trans (by linarith only [Real.exp_pos (-10 * (J:ℝ))])

/-- In particular, one law controls all events for every starting J-tuple. -/
theorem proposition_nine_events (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hn : 9 ≤ Fintype.card V)
    (hD : (100/alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha/1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W)
    (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ)^((1 : ℝ)/1000))
    (hσ : σ.Supported S W) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    ∃ (R : ℕ) (ρ : Prob V), (R : ℝ) ≤ 10^30 * W * (Real.log (Fintype.card V))^2 ∧
      ρ.Supported S R ∧ (∀ g, ρ.w g⁻¹ = ρ.w g) ∧ Accuracy.Accurate J ρ.w ∧
      ∀ (x : Tuple V J) (A : Finset (Tuple V J)),
        |(∑ g, if onTuple J g x ∈ A then ρ.w g else 0) -
          (A.card : ℝ) / Fintype.card (Tuple V J)| ≤ Real.exp (-10 * J) := by
  obtain ⟨R,ρ,hR,hs,hi,ha⟩ := proposition_nine hsymm h hn hD hJ hJ₁ hJ₂ hJ₃ hσ hinv hmix
  refine ⟨R,ρ,hR,hs,hi,ha,fun x A => ?_⟩
  exact (((accurate_iff ρ J).mp ha).event x A).trans (by linarith)

end WordBall


end

-- Envelope.lean
section

/-!
# One point with an error function on prefixes

The same exceptional prefixes work for every bounded harmonic test.
Keeping this fact before taking expectations allows one product of
permutations to control the average error at every prefix length.
-/
open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open Law Law.Prob WordBall BoundaryDecay StepBridge

namespace Ten
noncomputable section

def av {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ x, f x

variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}
    {G C : Type*} [Fintype G] [Fintype C]

/-- Equation (13) before averaging the error over the starting law. -/
theorem field_pointwise (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x,z,t))
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * meanSq M ≤ p * δ^2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (q : ℕ) :
    ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ c * ∑ x, a x ≤ (q:ℝ)*p + r^q * R ∧
      ∀ f : Tuple V i → (Fin s → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
        (∀ x z, |f x z| ≤ 1) → (∀ x, PrefixMixing.sq (f x) ≤ R^2) →
        ∀ x z, |(W.step^[q] f) x z| ≤ a x := by
  let R₁ := J.matrix (fun g => postperm (Fin s) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  have hE : c * ∑ x, frobSq (R₁ x - Z x) ≤ p * δ^2 := by
    change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm hs hn σ hσ hone hinv hξ hmix M).trans hnum
  have hz : ∀ x v, harmonic prefixRow x v → form (Z x) v ≤ lam * PrefixMixing.sq v := by
    intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z,R₁,Pi.sub_apply,hmat,block,z.injective,t.injective,↓reduceDIte,
      E,centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x,z,t)) (relabel i (uniformWeight _) M (index x,z,t))
  let u := fun g => postperm (Fin s) (w g)
  let E := fun x => frobSq (J.matrix u x - Z x)
  let bad := fun x => δ^2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ^2 < E x))
  have h0 (x : Tuple V i) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : Tuple V i) (hx : ¬ bad x) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v) :
      ∑ t, J.wt x t * PrefixMixing.sq (J.action u x v t) ≤ r^2 * PrefixMixing.sq v := by
    change J.energy u x v ≤ _
    rw [J.energy_eq_form]
    have hb := form_bound (J.matrix u x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ PrefixMixing.sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hz x v hv]
  have hstep := harmonic_step W prefixRow w hpref hsuf
  have hcontract (F : Tuple V i → (Fin s → V) → ℝ) (A : ℝ)
      (hF : Walk.GoodTest (harmonic prefixRow) F)
      (hA : ∀ y, PrefixMixing.sq (F y) ≤ A^2) (x : Tuple V i) (hx : ¬ bad x) :
      PrefixMixing.sq (W.step F x) ≤ (r*A)^2 := by
    apply row_bound (J.wt x) (J.action u x (W.step F x)) (fun t => F (J.Y x t))
      _ r A (J.wt_nonneg x) (J.wt_one x)
    · simpa only [PrefixMixing.sq,pow_two] using J.pairing u hsuf x F (W.step F x)
    · exact hsmall x hx _ (hstep F hF x)
    · exact fun _ => hA _
  refine ⟨fun x => W.err bad q x + r^q*R,
    fun x => add_nonneg (W.err_nonneg bad q x) (by positivity), ?_, ?_⟩
  · have hcR : c * (∑ _x : Tuple V i, r^q * R) = r^q * R := by
      rw [mul_sum,← sum_mul,hc1,one_mul]
    rw [sum_add_distrib,mul_add,W.sum_err,← mul_assoc,mul_comm c (q:ℝ),mul_assoc,hcR]
    exact add_le_add (mul_le_mul_of_nonneg_left (exceptional hc hδ E h0 hE)
      (Nat.cast_nonneg q)) le_rfl
  · intro f hf hf1 hf2
    exact W.test_bound bad _ r R hr hR (harmonic_zero prefixRow) hstep hcontract q hf hf1 hf2

variable {S : Finset (Equiv.Perm V)} {W F : ℕ}

def Envelope (w : Prob V) (i : ℕ) (a : Tuple V i → ℝ) : Prop :=
  ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
    (∀ x z, |f x z| ≤ 1) → ∀ x z, |w.E (act f x z)| ≤ a x

theorem one_point_envelope (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (p δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hrate : singleRate S W m i F + δ ≤ r^2)
    (hnum : (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ^2)
    (q : ℕ) :
    ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ (q:ℝ)*p + r^q * Real.sqrt (Fintype.card V : ℝ) ∧
      Envelope (chunk S W σ q) i a := by
  let u := BallMixing.weights (images S W m) (uniformWeight _)
  have hu (P : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u P l b := by
    unfold u BallMixing.weights uniformWeight
    split <;> positivity
  have h1 (P : Layer V m) (b : ↥(ball S W)) :
      ∑ l, u P l b = uniformWeight _ b := by simp [u,BallMixing.weights]
  have hag (P : Layer V m) (l : Tuple V m) (b c : ↥(ball S W))
      (hb : u P l b ≠ 0) (hc : u P l c ≠ 0) :
      ∀ v ∈ P.val, element S W b v = element S W c v := by
    have he (d : ↥(ball S W)) (hd' : u P l d ≠ 0) : images S W m P d = l := by
      by_contra hh
      simp [u,BallMixing.weights,hh] at hd'
    exact agree S W m P b c ((he b hb).trans (he c hc).symm)
  let J := ClassWalk.cells i m 1 hi hm (element S W) σ.w (uniformWeight _) σ.nonneg σ.total
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum u hu h1 hag
  have hp : 0 < Fintype.card (Tuple V i) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, (Fintype.card (Tuple V i) : ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have he := (mul_le_mul_of_nonneg_left (single_bound hs (by omega) hm hF)
      (sq_nonneg _)).trans hnum
  obtain ⟨a,ha,hav,hpoint⟩ := field_pointwise hi hm (by omega : 2*1 ≤ D) hD σ.w σ.nonneg σ.total hinv
    (by positivity : 0 ≤ 2 * Real.exp (-10 * D)) (Accuracy.spectral σ.w hinv hmix)
    (M S W m 1) _ J (ClassWalk.move (element S W)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq (element S W) σ.w u J rfl) _ p δ _ r _
    (by positivity) hc1 hδ hr (Real.sqrt_nonneg _) hrate he (single_form hs hF hi hm hn)
    q
  refine ⟨a,ha,hav,?_⟩
  intro f hf hf1 x z
  rw [chunk_E]
  refine hpoint f hf hf1 ?_ x z
  intro y
  rw [Real.sq_sqrt (by positivity)]
  simpa only [pow_one] using ConditionalMixing.bounded_sq (hf1 y)

end
end Ten


end

-- RowTV.lean
section

/-!
# Total variation of a single row

The distance of a row from the uniform law is the largest excess
expectation of a test with values in the unit interval.
-/

open Law Law.Prob LowDegree Finset
namespace Ten
noncomputable section

def unitTest {A : Type*} (f : A → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

variable {V : Type*} [Fintype V] [DecidableEq V] {i : ℕ}

def evalRow (w : Prob V) (x : Tuple V i) (f : Tuple V i → ℝ) : ℝ :=
  w.E (fun g => f (onTuple i g x))

def dist (w : Prob V) (x : Tuple V i) : ℝ :=
  (∑ y, |w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹|) / 2

theorem eval_unif (x : Tuple V i) (f : Tuple V i → ℝ) :
    evalRow (unif V) x f = av f := by
  rw [evalRow, E_unif, ← mul_sum, av]

theorem row_excess (w : Prob V) (x : Tuple V i) (f : Tuple V i → ℝ) :
    evalRow w x f - av f =
      ∑ y, (w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹) * f y := by
  rw [← eval_unif x f]
  exact E_diff w x f

private theorem error_sum (w : Prob V) (x : Tuple V i) :
    (∑ y, (w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹)) = 0 := by
  have h := E_diff w x (fun _ => 1)
  simp only [E_const, sub_self, mul_one] at h
  exact h.symm

theorem eval_le (w : Prob V) (x : Tuple V i) {f : Tuple V i → ℝ}
    (hf : unitTest f) : evalRow w x f ≤ av f + dist w x := by
  let r (y : Tuple V i) := w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹
  have hpoint (y) : r y * f y * 2 ≤ |r y| + r y := by
    rcases le_total 0 (r y) with h | h
    · rw [abs_of_nonneg h]
      linarith only [mul_le_of_le_one_right h (hf y).2]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonpos_of_nonneg h (hf y).1]
  have hsum := sum_le_sum (s := univ) (fun y _ => hpoint y)
  have hzero : ∑ y, r y = 0 := error_sum w x
  rw [← sum_mul, sum_add_distrib, hzero, add_zero] at hsum
  have he : evalRow w x f - av f = ∑ y, r y * f y := row_excess w x f
  change evalRow w x f ≤ av f + (∑ y, |r y|) / 2
  linarith only [hsum,he]

/-- The indicator of the positive part attains the distance. -/
theorem dist_le (w : Prob V) (x : Tuple V i) {e : ℝ}
    (h : ∀ f, unitTest f → evalRow w x f ≤ av f + e) : dist w x ≤ e := by
  let r (y : Tuple V i) := w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹
  let f (y : Tuple V i) : ℝ := if 0 ≤ r y then 1 else 0
  have hf : unitTest f := by intro y; unfold f; split <;> simp
  have hpoint (y) : r y * f y * 2 = |r y| + r y := by
    unfold f
    split
    · rename_i hy
      rw [abs_of_nonneg hy, mul_one, mul_two]
    · rename_i hy
      rw [abs_of_neg (lt_of_not_ge hy), mul_zero, zero_mul, neg_add_cancel]
  have hsum := sum_congr (s₁ := univ) rfl (fun y _ => hpoint y)
  have hzero : ∑ y, r y = 0 := error_sum w x
  rw [← sum_mul, sum_add_distrib, hzero, add_zero] at hsum
  have he : evalRow w x f - av f = ∑ y, r y * f y := row_excess w x f
  change (∑ y, |r y|) / 2 ≤ e
  linarith only [hsum,he,h f hf]

theorem dist_zero (w : Prob V) (x : Tuple V 0) : dist w x = 0 := by
  apply le_antisymm
  · apply dist_le
    intro f _
    have ht (g : Equiv.Perm V) : onTuple 0 g x = x :=
      Function.Embedding.ext fun j => Fin.elim0 j
    rw [← eval_unif x f]
    simp only [evalRow, ht, E_const, add_zero, le_rfl]
  · exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem av_eval (w : Prob V) (f : Tuple V i → ℝ) :
    av (fun y => evalRow w y f) = av f := by
  unfold av evalRow E
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, w.total, one_mul]

theorem unit_eval (w : Prob V) {f : Tuple V i → ℝ} (hf : unitTest f) :
    unitTest (fun y => evalRow w y f) := by
  intro y
  constructor
  · exact sum_nonneg fun g _ => mul_nonneg (w.nonneg g) (hf _).1
  · refine (le_abs_self _).trans (w.abs_E_le _ ?_)
    intro g
    rw [abs_of_nonneg (hf _).1]
    exact (hf _).2

theorem eval_then (w v : Prob V) (x : Tuple V i) (f : Tuple V i → ℝ) :
    evalRow (w.thenP v) x f = evalRow w x (fun y => evalRow v y f) := by
  simp only [evalRow, E_thenP, onTuple_mul]

end
end Ten


end

-- AppendOne.lean
section

/-!
# Extending a prefix by one point

Average over the points available outside the prefix. Subtracting this
average gives a harmonic test on one position.
-/
open Finset LowDegree Law Law.Prob PrefixMixing MatrixTransfer StepBridge TupleSplit Complement

namespace Ten
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i : ℕ}

/-- Uniform average of a test over the last coordinate outside the prefix. -/
def bar (f : Tuple V (i+1) → ℝ) (x : Tuple V i) : ℝ :=
  (∑ y ∈ outside x, rowTest f x (fun _ => y)) / ((Fintype.card V-i : ℕ) : ℝ)


private lemma valid_one {x : Tuple V i} {z : Fin 1 → V} (hz : z 0 ∈ outside x) :
    valid (prefixRow x) z := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro j
  rw [show j = 0 from Subsingleton.elim _ _]
  exact mem_outside.mp hz

private lemma last_outside (y : Tuple V (i+1)) :
    right y 0 ∈ outside (left y) :=
  mem_outside.mpr ((ok y).2 0)

private lemma outside_size (x : Tuple V i) : (outside x).card = Fintype.card V - i := by
  rw [← Fintype.card_coe,Complement.card]

private lemma row_const {x : Tuple V i} {v : V} (hv : v ∈ outside x)
    (f : Tuple V (i+1) → ℝ) :
    rowTest f x (fun _ => v) =
      f (TupleSplit.join x (fun _ : Fin 1 => v) (valid_one (z := fun _ => v) hv)) := by
  unfold rowTest
  rw [dif_pos (valid_one (z := fun _ => v) hv)]


/-- Each full tuple arises once from a prefix and a permitted last entry. -/
private lemma sum_extension (f : Tuple V (i+1) → ℝ) :
    ∑ x : Tuple V i, ∑ v ∈ outside x, rowTest f x (fun _ => v) = ∑ y, f y := by
  rw [sum_sigma' (σ := fun _ => V)]
  refine sum_bij'
    (fun p hp => TupleSplit.join p.1 (fun _ : Fin 1 => p.2)
      (valid_one (z := fun _ => p.2) (mem_sigma.mp hp).2))
    (fun y _ => ⟨left y, right y 0⟩)
    (fun _ _ => mem_univ _) (fun y _ => mem_sigma.mpr ⟨mem_univ _,last_outside y⟩)
    ?_ ?_ ?_
  · rintro ⟨x,v⟩ _
    simp only [left_join,right_join]
  · intro y _
    have he : (fun _ : Fin 1 => right y 0) = right y := by
      funext j
      rw [show j = 0 from Subsingleton.elim _ _]
    simp only [he,join_parts]
  · intro p hp
    exact row_const (mem_sigma.mp hp).2 f

lemma av_bar (f : Tuple V (i+1) → ℝ) : av (bar f) = av f := by
  unfold av bar
  rw [← sum_div,sum_extension,WordBall.label_card,WordBall.label_card,
    Nat.descFactorial_succ,Nat.cast_mul,mul_inv,div_eq_mul_inv]
  ring

omit [DecidableEq V] in
private lemma denom_pos (hi : i < Fintype.card V) :
    0 < ((Fintype.card V-i : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)

lemma av_left (hi : i < Fintype.card V) (f : Tuple V i → ℝ) :
    av (fun y : Tuple V (i+1) => f (left y)) = av f := by
  rw [← av_bar]
  congr 1
  funext x
  have h (v : V) (hv : v ∈ outside x) :
      rowTest (fun y : Tuple V (i+1) => f (left y)) x (fun _ => v) = f x := by
    rw [row_const hv,left_join]
  unfold bar
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,outside_size,mul_comm,
    mul_div_cancel_right₀ _ (denom_pos hi).ne']

lemma unit_bar (hi : i < Fintype.card V) {f : Tuple V (i+1) → ℝ}
    (hf : unitTest f) : unitTest (bar f) := by
  intro x
  have hu (v : V) (hv : v ∈ outside x) :
      0 ≤ rowTest f x (fun _ => v) ∧ rowTest f x (fun _ => v) ≤ 1 := by
    rw [row_const hv]
    exact hf _
  unfold bar
  refine ⟨div_nonneg (sum_nonneg fun v hv => (hu v hv).1) (denom_pos hi).le,
    (div_le_iff₀ (denom_pos hi)).mpr ?_⟩
  calc
    _ ≤ ∑ _v ∈ outside x, (1:ℝ) := sum_le_sum fun v hv => (hu v hv).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,outside_size,one_mul,mul_one]


private def centered (f : Tuple V (i+1) → ℝ) (x : Tuple V i) (z : Fin 1 → V) : ℝ :=
  if z 0 ∈ outside x then rowTest f x z - bar f x else 0

private lemma centered_harmonic (hi : i < Fintype.card V) (f : Tuple V (i+1) → ℝ)
    (x : Tuple V i) : harmonic prefixRow x (centered f x) := by
  constructor
  · intro z hz
    rw [centered,if_neg (fun h => hz (valid_one h))]
  · intro z j
    have hu (y : V) : Function.update z j y = (fun _ => y) := by
      funext k
      rw [show k = j from Subsingleton.elim _ _, Function.update_self]
    simp only [centered,hu]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
      sum_const,nsmul_eq_mul,outside_size,bar,mul_div_cancel₀ _ (denom_pos hi).ne',sub_self]

private lemma centered_bound (hi : i < Fintype.card V) {f : Tuple V (i+1) → ℝ}
    (hf : unitTest f) (x : Tuple V i) (z : Fin 1 → V) : |centered f x z| ≤ 1 := by
  unfold centered
  split
  · rename_i hz
    have hb := unit_bar hi hf x
    unfold rowTest
    rw [dif_pos (valid_one hz)]
    have hf' := hf (TupleSplit.join x z (valid_one hz))
    exact abs_le.mpr ⟨by linarith only [hb.2,hf'.1],by linarith only [hb.1,hf'.2]⟩
  · simp

/-- Pointwise comparison of a full row with the averaged prefix row. -/
def Single (w : Prob V) (i : ℕ) (a : Tuple V i → ℝ) : Prop :=
  ∀ f : Tuple V (i+1) → ℝ, unitTest f → ∀ y,
    |evalRow w y f - evalRow w (left y) (bar f)| ≤ a (left y)

theorem single {w : Prob V} {a : Tuple V i → ℝ} (hi : i < Fintype.card V)
    (hw : Envelope w i a) : Single w i a := by
  intro f hf y
  have h := hw (centered f) (centered_harmonic hi f) (centered_bound hi hf)
    (left y) (right y)
  have he : act (centered f) (left y) (right y) =
      fun g => f (onTuple (i+1) g y) - bar f (onTuple i g (left y)) := by
    funext g
    unfold act centered
    rw [← left_act, ← right_act, if_pos (last_outside _), row_full]
  rw [he,E_sub] at h
  exact h

end
end Ten



end

-- Sizes.lean
section

/-!
# Size of the layers in the one-point argument

A nonidentity element of the doubled ball fixes fewer than 49 percent
of the points. In particular a collision on any larger set is impossible.
We also record the elementary comparison of the fourth power of log n
with n for the two large-ball cases.
-/

namespace Ten
open Finset WordBall BoundaryDecay

theorem fixed_cap {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W : ℕ} (h : NoSmall S W)
    (g : Equiv.Perm V) (hg : g ∈ ball S (2*W)) (hne : g ≠ 1) :
    (fixed g).card ≤ ⌊49/100 * (Fintype.card V : ℝ)⌋₊ := by
  have hm := h g hg hne
  have he := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => g v = v)
  rw [card_univ] at he
  change 51 * Fintype.card V < 100 * (univ.filter (fun v => ¬ g v = v)).card at hm
  have hlt : 100 * (fixed g).card < 49 * Fintype.card V := by
    unfold fixed
    omega
  have hr : 100 * ((fixed g).card : ℝ) < 49 * Fintype.card V := by exact_mod_cast hlt
  exact Nat.le_floor (by linarith only [hr])

theorem sizes {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W : ℕ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hn : 2 ≤ Fintype.card V) (hT : 2 ≤ exponent S W)
    (m : ℕ) (hm : m = ⌊exponent S W - 1⌋₊) :
    m ≤ Fintype.card V ∧ (m : ℝ) ≤ 49/100 * (Fintype.card V : ℝ) ∧
      (m : ℝ) < exponent S W ∧ exponent S W ≤ (Fintype.card V : ℝ) := by
  have hcap (j : ℕ) (hj : j ≤ Fintype.card V) (hjt : (j : ℝ) < exponent S W) :
      (j : ℝ) ≤ 49/100 * (Fintype.card V : ℝ) :=
    (Nat.cast_le.mpr (le_fixed_cap hs (fixed_cap h) hn hj hjt)).trans
      (Nat.floor_le (by positivity))
  have hupper : exponent S W ≤ (Fintype.card V : ℝ) := by
    by_contra! he
    have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [hcap _ le_rfl he,hn']
  have hmt : (m : ℝ) < exponent S W := by
    rw [hm]
    exact (Nat.floor_le (by linarith only [hT])).trans_lt (sub_lt_self _ zero_lt_one)
  have hmn : m ≤ Fintype.card V := Nat.cast_le.mp (hmt.le.trans hupper)
  exact ⟨hmn,hcap m hmn hmt,hmt,hupper⟩

theorem large_D (n : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log (n : ℝ)) :
    2 ≤ ⌈(Real.log (n : ℝ))^4⌉₊ ∧ ⌈(Real.log (n : ℝ))^4⌉₊ ≤ n := by
  let L := Real.log (n : ℝ)
  change 100000000 ≤ L at hL
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hL2 : (2 : ℝ) ≤ L := by linarith only [hL]
  have hlower : (2 : ℝ) ≤ L^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 4)
  have hstep : L ≤ Real.exp (L / 4) := calc
    _ ≤ (L / 8 + 1)^2 := by
      nlinarith only [hL0,mul_le_mul_of_nonneg_right (show 64 ≤ L by linarith only [hL]) hL0]
    _ ≤ Real.exp (L / 8)^2 :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  constructor
  · have hh := hlower.trans (Nat.le_ceil _)
    exact_mod_cast hh
  · rw [Nat.ceil_le]
    refine (pow_le_pow_left₀ hL0 hstep 4).trans ?_
    rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (L / 4) = L by norm_num; ring]
    exact (Real.exp_log hp).le

end Ten


end

-- SmallNums.lean
section
/-! Numeric bounds for the first range of Lemma 10. -/
namespace Ten
open Real


private lemma tiny_exp {x A : ℝ} (ha : 0 < A) (hx : x ≤ -A) :
    exp x ≤ 1/A := by
  rw [← neg_neg x,exp_neg,← one_div]
  exact one_div_le_one_div_of_le ha (by linarith only [hx,add_one_le_exp (-x)])

private lemma pow_half (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2) (t : ℕ) :
    a^t ≤ exp ((t:ℝ)*(-1/2)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ ha (by linarith only [ha', add_one_le_exp (-1/2)]) _

private lemma fixed_le {n F : ℝ} (hn : 0 < n) (hL : 100000000 ≤ log n)
    (hF : F ≤ n ^ ((999:ℝ)/1000)) : F ≤ n/100 := by
  rw [rpow_def_of_pos hn] at hF
  calc
    F ≤ exp (log n * (999/1000)) := hF
    _ = n * exp (log n * (999/1000) - log n) := by
      rw [exp_sub, exp_log hn, mul_div_cancel₀ _ hn.ne']
    _ ≤ n * (1/100) :=
      mul_le_mul_of_nonneg_left (tiny_exp (by norm_num) (by linarith only [hL])) hn.le
    _ = n/100 := by ring


private lemma small_base {n m i : ℕ} {F T : ℝ} (hn : (1000:ℝ) ≤ n)
    (hF : F ≤ (n:ℝ)/100) (hF0 : 0 < F) (hmt : (m:ℝ) ≤ T-1)
    (hmn : (m:ℝ) ≤ 49/100*(n:ℝ)) (hi : i ≤ m) (hif : i ≤ ⌊F⌋₊) :
    ((((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1) + (n:ℝ)^((m:ℝ)-T) + 1/8 ≤ (1/2:ℝ)^2) := by
  have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
  have hin : i ≤ n := Nat.cast_le.mp (show (i:ℝ) ≤ n by linarith only [hi',hmn,hn])
  have hfrac : (((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1) ≤ 1/16 := by
    rw [Nat.cast_sub hin]
    apply (div_le_iff₀ (by linarith only [hi',hmn,hn] : 0 < (n:ℝ)-i-1)).mpr
    have hle : ((⌊F⌋₊-i:ℕ):ℝ) ≤ F := by
      rw [Nat.cast_sub hif]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.floor_le hF0.le)
    linarith only [hle,hF,hi',hmn,hn]
  have hpow : (n:ℝ)^((m:ℝ)-T) ≤ 1/16 := by
    calc
      _ ≤ (n:ℝ)^(-1:ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith only [hn]) (by linarith only [hmt])
      _ ≤ 1/16 := by
        rw [rpow_neg_one,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn])
  linarith only [hfrac,hpow]


private lemma small_decay {m i D : ℕ} {F : ℝ}
    (hF : 0 < F) (hlog : 1 ≤ log F) (hm : 0 < (m:ℝ)) (hd : 2 ≤ D)
    (hd' : (m:ℝ)/2 ≤ (D:ℝ)-1) (hdlog : log F + 1024 ≤ (D:ℝ))
    (hgap : 10000 * log F ≤ ((m-i:ℕ):ℝ)) :
    (max (2*exp (-10*D)) (LayerNorm.beta m i (D-2)))^2 * F^2 ≤ 1/256 := by
  rcases max_choice (2*exp (-10*D)) (LayerNorm.beta m i (D-2)) with he | he
  · rw [he]
    calc
      _ = 4 * exp (-10*D + log F + (-10*D + log F)) := by
        rw [exp_add, exp_add, exp_log hF]
        ring
      _ ≤ 4 * (1/1024) :=
        mul_le_mul_of_nonneg_left (tiny_exp (by norm_num)
          (by linarith only [hdlog,hlog])) (by norm_num)
      _ = _ := by norm_num
  · rw [he,LayerNorm.beta,sq_sqrt (by positivity)]
    have hhalf : max (1 - (((D-2+1:ℕ):ℝ) / m)) 0 ≤ 1/2 := by
      refine max_le ?_ (by norm_num)
      rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_one,Nat.cast_ofNat]
      have hh : 1/2 ≤ ((D:ℝ) - 2 + 1) / m :=
        (le_div_iff₀ hm).mpr (by linarith only [hd'])
      linarith only [hh]
    calc
      _ ≤ exp (((m-i:ℕ):ℝ)*(-1/2)) * F^2 :=
        mul_le_mul_of_nonneg_right (pow_half _ (le_max_right _ _) hhalf _) (sq_nonneg _)
      _ = exp (((m-i:ℕ):ℝ)*(-1/2) + (log F + log F)) := by
        rw [exp_add, exp_add,exp_log hF,sq]
      _ ≤ 1/256 := tiny_exp (by norm_num) (by linarith only [hgap,hlog])

private lemma small_variance {m n : ℕ} {T F b : ℝ} (hn : (1:ℝ) ≤ n) (hF : 1 ≤ F)
    (hmt : (m:ℝ) ≤ T-1) (hb : b^2 * F^2 ≤ 1/256) :
    b^2 * ((⌊F⌋₊:ℝ) + (n:ℝ)^((1:ℝ)+m-T)) ≤ (1/F)*(1/8)^2 := by
  have hf : 0 < F := by linarith only [hF]
  have hpow : (n:ℝ)^((1:ℝ)+m-T) ≤ 1 := by
    refine (rpow_le_rpow_of_exponent_le hn (show 1+(m:ℝ)-T ≤ 0 by linarith only [hmt])).trans ?_
    rw [rpow_zero]
  calc
    _ ≤ b^2 * (2*F) := mul_le_mul_of_nonneg_left (by
      linarith only [Nat.floor_le hf.le,hpow,hF]) (sq_nonneg _)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hf]
      linarith only [hb]


private lemma geometric_tail {q n : ℕ} {F : ℝ} (hn : (1:ℝ) ≤ n)
    (hF : 0 < F) (hFn : F ≤ n) (hq : 100 * log n ≤ (q:ℝ)) :
    (1/2:ℝ)^q * sqrt n ≤ 1/F := by
  have hn0 : 0 < (n:ℝ) := by linarith only [hn]
  have hs : sqrt n ≤ (n:ℝ) :=
    sqrt_le_iff.mpr ⟨hn0.le,by nlinarith only [hn]⟩
  apply (le_div_iff₀ hF).mpr
  calc
    _ ≤ exp ((q:ℝ)*(-1/2)) * n * n :=
      mul_le_mul (mul_le_mul (pow_half _ (by norm_num) le_rfl q)
        hs (sqrt_nonneg _) (exp_pos _).le) hFn hF.le (by positivity)
    _ = exp ((q:ℝ)*(-1/2) + log n + log n) := by rw [exp_add, exp_add, exp_log hn0]
    _ ≤ 1 := exp_le_one_iff.mpr (by linarith only [hq,log_nonneg hn])

private lemma small_total {n k q : ℕ} {F : ℝ}
    (hn : (1:ℝ) ≤ n) (hL : 100000000 ≤ log n)
    (hF : 0 < F) (hF' : (log n)^20 ≤ F) (hFn : F ≤ n)
    (hk : (k:ℝ) ≤ 5*(log n)^4) (hq : q = ⌈100*log (n:ℝ)⌉₊) :
    (k:ℝ)*((q:ℝ)*(1/F) + (1/2:ℝ)^q*sqrt n) ≤ 1/16 := by
  have hL1 : 1 ≤ log n := by linarith only [hL]
  have hq' : (q:ℝ)+1 ≤ 102 * log n := by
    rw [hq]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 100*log (n:ℝ) by linarith only [hL])
    linarith only [hL,hceil]
  have hprod : (k:ℝ) * ((q:ℝ)+1) ≤ F/16 := by
    calc
      _ ≤ (5*(log n)^4)*(102 * log n) := mul_le_mul hk hq' (by positivity) (by positivity)
      _ = (8160/16)*(log n)^5 := by ring
      _ ≤ (log n / 16)*(log n)^5 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (pow_nonneg (log_nonneg hn) _)
      _ = (log n)^6/16 := by ring
      _ ≤ F/16 :=
        div_le_div_of_nonneg_right ((pow_le_pow_right₀ hL1 (by decide : 6 ≤ 20)).trans hF')
          (by norm_num)
  have htail := geometric_tail hn hF hFn (show 100 * log n ≤ (q:ℝ) by rw [hq]; exact Nat.le_ceil _)
  calc
    _ ≤ (k:ℝ)*((q:ℝ)*(1/F) + 1/F) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) (Nat.cast_nonneg _)
    _ = ((k:ℝ)*((q:ℝ)+1))/F := by ring
    _ ≤ 1/16 := (div_le_iff₀ hF).mpr (by linarith only [hprod])


/-- In the first range one may use the same three parameters at every prefix.
The square of the contraction is at most 1/4, and a 1/F exceptional mass
already suffices for the entire product. -/
theorem small_nums {n : ℕ} (hn : 2 ≤ n) (hL : 100000000 ≤ log (n:ℝ))
    {T F : ℝ} (hT : 100000*log (n:ℝ) ≤ T) (hT' : T ≤ 5*(log (n:ℝ))^4)
    (hF : (log (n:ℝ))^20 ≤ F) (hF' : F ≤ (n:ℝ)^((999:ℝ)/1000))
    {m D k q i : ℕ} (hm : m = ⌊T-1⌋₊) (hD : D = ⌊(1-WordBall.eta)*T⌋₊)
    (hk : k = m-⌈10000*log F⌉₊) (hq : q = ⌈100*log (n:ℝ)⌉₊)
    (hd : 2 ≤ D) (hmn : (m:ℝ) ≤ 49/100*(n:ℝ)) (hmF : m ≤ ⌊F⌋₊)
    (hi : i < k) :
    ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      (((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1) + (n:ℝ)^((m:ℝ)-T) + δ ≤ r^2 ∧
      (max (2*exp (-10*D)) (LayerNorm.beta m i (D-2)))^2 *
        ((⌊F⌋₊:ℝ)+(n:ℝ)^((1:ℝ)+m-T)) ≤ p*δ^2 ∧
      (k:ℝ)*((q:ℝ)*p + r^q*sqrt n) ≤ 1/16 := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hn2]
  have hn1 : (1:ℝ) ≤ n := by linarith only [hn2]
  have hn' : (1000:ℝ) ≤ n := by linarith only [hL,log_le_sub_one_of_pos hn0]
  have hLF : log n ≤ F := by
    have hh := pow_le_pow_right₀ (show 1 ≤ log n by linarith only [hL]) (by decide : 1 ≤ 20)
    rw [pow_one] at hh
    exact hh.trans hF
  have hf : 0 < F := by linarith only [hL,hLF]
  have hf' : 1 ≤ F := by linarith only [hL,hLF]
  have hfixed := fixed_le hn0 hL hF'
  have hFn : F ≤ n := by linarith only [hfixed,hn0]
  have hlog : 1 ≤ log F :=
    (le_log_iff_exp_le hf).mpr (by linarith only [hL,hLF,exp_one_lt_three])
  have hmt : (m:ℝ) ≤ T-1 := by
    rw [hm]
    exact Nat.floor_le (by linarith only [hL,hT])
  have hkm : k ≤ m := by rw [hk]; exact Nat.sub_le _ _
  have him : i ≤ m := hi.le.trans hkm
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdl : (1-WordBall.eta)*T < (D:ℝ)+1 := by rw [hD]; exact Nat.lt_floor_add_one _
  unfold WordBall.eta at hdl
  have hd' : (m:ℝ)/2 ≤ (D:ℝ)-1 := by linarith only [hdl,hmt,hT,hL]
  have hdlog : log F + 1024 ≤ (D:ℝ) := by
    linarith only [hdl,hT,hL,log_le_log hf hFn]
  have hgap : 10000 * log F ≤ ((m-i:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  refine ⟨1/F,1/8,1/2,by norm_num,by norm_num,?_,?_,?_⟩
  · exact small_base hn' hfixed hf hmt hmn him (him.trans hmF)
  · exact small_variance hn1 hf' hmt (small_decay hf hlog hmpos hd hd' hdlog hgap)
  · have hkm' : (k:ℝ) ≤ m := by exact_mod_cast hkm
    exact small_total hn1 hL hf hF hFn (by linarith only [hkm',hmt,hT']) hq

end Ten



end
