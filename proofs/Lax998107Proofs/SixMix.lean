import Lax998107Proofs.DiameterBatch011

namespace Lax998107Proofs

/-!
# A short random word mixing six labels

Choose one short word for each pair of tuples and sample uniformly among
the distinct permutations so obtained. If there are N tuples, every
transition has probability at least 1/N². For the first N steps a common
lower bound on the entries increases by at least 1/(2N²) at each step.
-/

namespace Sixteen
open WordBall LowDegree Law Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {k : ℕ}

/-- The sets reachable from a fixed tuple stabilize within N steps. -/
theorem short_path (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V k) (g : Equiv.Perm V)
    (hg : g ∈ Subgroup.closure (S : Set (Equiv.Perm V))) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = onTuple k g x := by
  let N := Fintype.card (Tuple V k)
  let C (r : ℕ) := (ball S r).image fun b => onTuple k b x
  have hx (r : ℕ) : x ∈ C r := mem_image.mpr ⟨1,one_mem S r,onTuple_one k x⟩
  have hfix : ∃ r < N, C (r+1) ⊆ C r := by
    by_contra! h
    have hcard (r : ℕ) (hr : r ≤ N) : r < (C r).card := by
      induction r with
      | zero => exact card_pos.mpr ⟨x,hx 0⟩
      | succ r ih =>
        have hlt : (C r).card < (C (r+1)).card :=
          card_lt_card ⟨image_mono _ (ball_mono (Nat.le_succ _)),h r hr⟩
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hr)) hlt
    exact (hcard N le_rfl).not_ge (card_le_univ _)
  obtain ⟨r,hr,hstable⟩ := hfix
  have hstep (a : Equiv.Perm V) (ha : a ∈ S) (z : Tuple V k) (hz : z ∈ C r) :
      onTuple k a z ∈ C r := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have ha' : a ∈ ball S 1 := mem_ball.mpr ⟨[a],by simp [ha]⟩
    apply hstable
    refine mem_image.mpr ⟨a*b,?_,onTuple_mul _ _ _ _⟩
    rw [Nat.add_comm]
    exact WordBall.mul_mem ha' hb
  have hreach : ∀ z, z ∈ C r ↔ onTuple k g z ∈ C r := by
    refine Subgroup.closure_induction
      (p := fun a _ => ∀ z, z ∈ C r ↔ onTuple k a z ∈ C r) ?_ ?_ ?_ ?_ hg
    · intro a ha z
      refine ⟨hstep a ha z,fun hz => ?_⟩
      simpa only [← onTuple_mul, inv_mul_cancel, onTuple_one] using hstep a⁻¹ (hs a ha) _ hz
    · intro z
      rw [onTuple_one]
    · intro a b _ _ h₁ h₂ z
      rw [onTuple_mul]
      exact (h₂ z).trans (h₁ _)
    · intro a _ h₁ z
      simpa only [← onTuple_mul,mul_inv_cancel,onTuple_one] using (h₁ (onTuple k a⁻¹ z)).symm
  obtain ⟨b,hb,he⟩ := mem_image.mp ((hreach x).mp (hx r))
  exact ⟨b,ball_mono hr.le hb,he⟩

theorem nine_reach (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) (h : Nine S)
    (hk : k ≤ 9) (x y : Tuple V k) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = y := by
  obtain ⟨z⟩ : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  let i : Fin k ↪ Fin 9 := Fin.castLEEmb hk
  obtain ⟨a,ha⟩ := ExtendTuples.extend (i.trans z) x
  obtain ⟨b,hb⟩ := ExtendTuples.extend (i.trans z) y
  obtain ⟨g,hg,he⟩ := h (onTuple 9 a z) (onTuple 9 b z)
  obtain ⟨c,hc,he'⟩ := short_path hs x g hg
  refine ⟨c,hc,he'.trans (Function.Embedding.ext fun j => ?_)⟩
  change g (x j) = y j
  rw [← ha j,← hb j]
  exact he (i j)

private theorem pair_law (R : ℕ) [Nonempty (Tuple V k)]
    (ht : ∀ x y : Tuple V k, ∃ b ∈ ball S R, onTuple k b x = y) :
    ∃ q : Prob V, q.Supported S R ∧ ∀ x y : Tuple V k,
      1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y := by
  choose f hmem hact using ht
  let B := (univ : Finset (Tuple V k × Tuple V k)).image fun z => f z.1 z.2
  have hf (x y : Tuple V k) : f x y ∈ B := mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  have hc : 0 < B.card := by
    obtain ⟨x⟩ : Nonempty (Tuple V k) := inferInstance
    exact card_pos.mpr ⟨_,hf x x⟩
  have hu : B.card ≤ Fintype.card (Tuple V k)^2 := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,pow_two]
  let q : Prob V :=
    { w := fun g => if g ∈ B then (B.card : ℝ)⁻¹ else 0
      nonneg := fun g => by split <;> positivity
      total := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)] }
  refine ⟨q,?_,?_⟩
  · intro g hg
    have hg' : g ∈ B := by by_contra h; simp [q,h] at hg
    obtain ⟨z,_,rfl⟩ := mem_image.mp hg'
    exact hmem _ _
  · intro x y
    unfold Prob.imageMass
    refine le_trans ?_ (single_le_sum (f := fun g => if onTuple k g x = y then q.w g else 0)
      (fun g _ => ite_nonneg (q.nonneg g) le_rfl) (mem_univ (f x y)))
    rw [if_pos (hact x y)]
    change _ ≤ if f x y ∈ B then (B.card : ℝ)⁻¹ else 0
    rw [if_pos (hf x y),← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)

private lemma row_sum (p : Prob V) (x : Tuple V k) :
    ∑ y, p.imageMass x y = 1 := by
  simpa only [Prob.E_const,mul_one] using (p.E_image x (fun _ => 1)).symm

private lemma row_product (p q : Prob V) (x y : Tuple V k) :
    (p.thenP q.reverse).imageMass x y = ∑ z, p.imageMass x z * q.imageMass y z := by
  have h (z : Tuple V k) :
      q.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = q.imageMass y z :=
    (Ten.image_indicator q.reverse z y).symm.trans (Ten.reverse_image q z y)
  rw [Ten.image_indicator,Prob.E_thenP]
  simp only [onTuple_mul,h]
  exact p.E_image x (q.imageMass y)

private theorem increase {X : Type*} [Fintype X] [Nonempty X]
    (p q : X → ℝ) (hp : ∑ z, p z = 1) (hq : ∑ z, q z = 1)
    (j : ℕ) (hj : j ≤ Fintype.card X)
    (hp' : ∀ z, (j : ℝ)/(2*(Fintype.card X : ℝ)^2) ≤ p z)
    (hq' : ∀ z, 1/(Fintype.card X : ℝ)^2 ≤ q z) :
    ((j : ℝ)+1)/(2*(Fintype.card X : ℝ)^2) ≤ ∑ z, p z * q z := by
  let N := (Fintype.card X : ℝ)
  let a := (j : ℝ)/(2*N^2)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hhalf : 1/2 ≤ 1 - N*a := by
    unfold a
    field_simp
    linarith only [hle]
  calc
    _ = (1/2)*(1/N^2) + a := by unfold a N; ring
    _ ≤ (1 - N*a)*(1/N^2) + a :=
      add_le_add (mul_le_mul_of_nonneg_right hhalf (by positivity)) le_rfl
    _ = ∑ z, ((p z - a)*(1/N^2) + a*q z) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,hp,hq,
        sum_const,card_univ,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hq' z) (sub_nonneg.mpr (hp' z))
      exact (add_le_add h (le_refl (a*q z))).trans_eq (by unfold a N; ring)

private theorem repeat_law [Nonempty (Tuple V k)] (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {R : ℕ} (q : Prob V) (hsupp : q.Supported S R)
    (hq : ∀ x y : Tuple V k, 1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y)
    (j : ℕ) (hj : j ≤ Fintype.card (Tuple V k)) :
    ∃ p : Prob V, p.Supported S (j*R) ∧ ∀ x y : Tuple V k,
      (j : ℝ) / (2 * (Fintype.card (Tuple V k) : ℝ)^2) ≤ p.imageMass x y := by
  induction j with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have h : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [h]
      exact one_mem _ _
    · intro x y
      rw [Nat.cast_zero,zero_div]
      exact Ten.image_nonneg _ x y
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨p,hp,hp'⟩ := ih hj'
    rw [Nat.succ_mul]
    refine ⟨p.thenP q.reverse,hp.thenP (hsupp.reverse hs),fun x y => ?_⟩
    rw [row_product,Nat.cast_succ]
    exact increase _ _ (row_sum p x) (row_sum q y) j hj' (hp' x) (hq y)

theorem six_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) :
    Nine S → ∃ p : Prob V, p.Supported S ((Fintype.card V)^30) ∧ ∀ x y : Tuple V 6,
      1 / (2 * (Fintype.card (Tuple V 6) : ℝ)) ≤ p.imageMass x y := by
  intro h
  let N := Fintype.card (Tuple V 6)
  let : Nonempty (Tuple V 6) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have hN : N ≤ (Fintype.card V)^6 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 6 => (x : Fin 6 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun,Fintype.card_fin] at hu
  obtain ⟨q,hq,hq'⟩ := pair_law N (nine_reach hs hn h (by decide : 6 ≤ 9))
  obtain ⟨p,hp,hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hr : N*N ≤ (Fintype.card V)^30 := by
    refine (Nat.mul_le_mul hN hN).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨p,fun g hg => ball_mono hr (hp g hg),fun x y => ?_⟩
  refine le_of_eq_of_le ?_ (hp' x y)
  have hn' : 0 < (Fintype.card (Tuple V 6) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold N
  field_simp

end Sixteen
