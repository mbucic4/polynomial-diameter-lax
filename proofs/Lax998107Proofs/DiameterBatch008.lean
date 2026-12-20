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

def weight (E : Setoid X) (x : X) : ℝ := ((cls E x).card:ℝ)⁻¹

def kernel (E : Setoid X) (x y : X) : ℝ := by
  classical
  exact if E.r x y then weight E x else 0

def blocks (E : Setoid X) : ℝ := ∑ x, weight E x

/-- The orbit equivalence of the listed permutations. -/
def orbits (L : List (Equiv.Perm X)) : Setoid X where
  r x y := ∀ P : X → Prop, (∀ g ∈ L, ∀ z, P z ↔ P (g z)) → (P x ↔ P y)
  iseqv := ⟨fun _ _ _ => Iff.rfl,fun h P hP => (h P hP).symm,
    fun h k P hP => (h P hP).trans (k P hP)⟩

omit [Fintype X] in
lemma gen_rel {L : List (Equiv.Perm X)} {g : Equiv.Perm X} (hg : g ∈ L) (x : X) :
    (orbits L).r x (g x) := fun _ hP => hP _ hg x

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

variable {X : Type*} [Fintype X] [DecidableEq X]

def PairMix (p : Prob X) : Prop :=
  ∀ x y : Tuple X 2, |(Fintype.card (Tuple X 2) : ℝ)*p.imageMass x y - 1| ≤
        (Fintype.card X : ℝ)^(-2 : ℝ)

def ratio (L : List (Equiv.Perm X)) : ℝ :=
  (blocks (orbits L) - 1) / ((Fintype.card X:ℝ) - 1)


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
open LowDegree Finset WordBall _root_.Lax998107Proofs.Complement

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

open Finset LowDegree WordBall _root_.Lax998107Proofs.Complement BoundaryDecay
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

private def comm (v h : Equiv.Perm V) := (v*h)⁻¹ * (h*v)

end
end Twelve


end

-- FewOrbits.lean
section

/-!
# The two initial generators on the unused points

The longer binary products are used only to estimate the initial orbit
count. The subsequent tuple of commutators will use the generators themselves.
-/

open Finset LowDegree WordBall _root_.Lax998107Proofs.Complement BoundaryDecay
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


end
end Twelve


end

-- TupleGenerators.lean
section

/-! # Lifting the orbit-merging choices to words in the original ball -/
open Finset LowDegree Law WordBall _root_.Lax998107Proofs.Complement
namespace Twelve
noncomputable section
variable {V ι : Type*} [Fintype V] [DecidableEq V]
    {j U : ℕ} {S : Finset (Equiv.Perm V)}

/-- A law on the complement together with a short lift of each supported permutation. -/
def ShortLifts (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j)
    (p : Prob ↥(outside x)) : Prop :=
  ∀ g, p.w g ≠ 0 → ∃ a ∈ ball S U, (∀ l, a (x l) = x l) ∧
    ∀ z : ↥(outside x), (g z).val = a z.val

end
end Twelve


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

def fiber (T : Tree) (i : Letter) := T.filter (fun e => e.1 = i)

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree} {x : X}

abbrev Assignment (T : Tree) (x : X) := ↥T ↪ ↥(univ.erase x)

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

end
end Thirteen


end
