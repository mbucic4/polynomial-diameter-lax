import Lax998107Proofs.DiameterBatch016
import Lax998107Proofs.MixNine
import Lax998107Proofs.SixMix

namespace Lax998107Proofs

-- Exposure.lean
section

/-! Adding one compatible prescription. The sign d allows images
and preimages to be exposed with the same estimate. -/
namespace Three
open Finset Equiv Law
noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
  {p : Prob V} {A : Finset V} {g : Perm V} {x y : V} {d : Bool}

theorem cell_pos (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    0 < mass p (cell d A g) := by
  by_contra! h
  have hu := mul_nonpos_of_nonpos_of_nonneg h
    (Nat.cast_nonneg (α:=ℝ) ((Fintype.card V).descFactorial A.card))
  linarith only [hu,(cell_bounds hp hk d g).1]

theorem next_bounds (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g t : Perm V) :
    (999/1000:ℝ)/Fintype.card V * mass p (cell d A g) ≤ mass p (cell d (insert x A) t) ∧
    mass p (cell d (insert x A) t) ≤ (101/100:ℝ)/Fintype.card V * mass p (cell d A g) := by
  let n := Fintype.card V
  let B := mass p (cell d A g)
  let C := mass p (cell d (insert x A) t)
  let r : ℝ := n.descFactorial A.card
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by unfold n; omega))
  have hN : 100000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith only [hN]
  have hak : (A.card:ℝ) ≤ 9 := by exact_mod_cast hk.le
  have hle : A.card ≤ Fintype.card V := by omega
  obtain ⟨h₁,h₂⟩ := cell_bounds hp hk.le d g
  have h := cell_bounds hp (A:=insert x A) (by rw [card_insert_of_notMem hx]; omega) d t
  rw [card_insert_of_notMem hx,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hle] at h
  change (99999/100000:ℝ) ≤ B*r at h₁
  change B*r ≤ (100001/100000:ℝ) at h₂
  change (99999/100000:ℝ) ≤ C*((n-A.card)*r) ∧ C*((n-A.card)*r) ≤ (100001/100000:ℝ) at h
  have hp' : 0 ≤ C*r := mul_nonneg (mass_nn _ _) hr.le
  have hl := mul_nonneg hp' (Nat.cast_nonneg (α:=ℝ) A.card)
  have hu := mul_le_mul_of_nonneg_left (show (A.card:ℝ) ≤ (n:ℝ)/1000 by linarith only [hak,hN]) hp'
  change (999/1000:ℝ)/n * B ≤ C ∧ C ≤ (101/100:ℝ)/n * B
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hl,h.1,h₂]
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hu,h.2,h₁]

theorem subcell (hx : x ∉ A) (hy : y ∉ A.image g) (d : Bool) :
    ∃ t : Perm V, t x = y ∧ (∀ z ∈ A, t z = g z) ∧
      (cell d A g).filter (fun h => turn d h x = y) = cell d (insert x A) t := by
  let t := swap (g x) y * g
  have ht : t x = y := by simp [t]
  have he (z : V) (hz : z ∈ A) : t z = g z := by
    have hn : g z ≠ y := fun h => hy (mem_image.mpr ⟨z,hz,h⟩)
    exact swap_apply_of_ne_of_ne (g.injective.ne (by rintro rfl; contradiction)) hn
  refine ⟨t,ht,he,?_⟩
  ext h
  simp only [mem_filter,mem_cell,forall_mem_insert]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂.trans ht.symm,fun z hz => (h₁ z hz).trans (he z hz).symm⟩,
    fun ⟨h₁,h₂⟩ => ⟨fun z hz => (h₂ z hz).trans (he z hz),h₁.trans ht⟩⟩

lemma partition (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop)
    (F : Finset V) (d : Bool) (x : V) :
    (∑ y ∈ F, prob p (U.filter (fun h => turn d h x = y)) Q) =
      prob p U (fun h => turn d h x ∈ F ∧ Q h) := by
  unfold prob
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases he : turn d h x ∈ F <;> simp [he]

theorem upper_event (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    (hq : ∀ h ∈ cell d A g, Q h → turn d h x ∈ F) :
    prob p (cell d A g) Q ≤
      ((F.card:ℝ)*((101/100:ℝ)/Fintype.card V))*mass p (cell d A g) := by
  have he : prob p (cell d A g) Q =
      prob p (cell d A g) (fun h => turn d h x ∈ F ∧ Q h) := by
    refine sum_congr rfl fun h hh => ?_
    by_cases hq' : Q h
    · simp [hq',hq h hh hq']
    · simp [hq']
  rw [he,← partition,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => (prob_le _ _ _).trans ?_
  by_cases hy : y ∈ A.image g
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hz' : (cell d A g).filter (fun h => turn d h x = g z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h hh
      obtain ⟨hm,he'⟩ := mem_filter.mp hh
      have hxz := (turn d h).injective (he'.trans ((mem_cell.mp hm) z hz).symm)
      exact hx (hxz.symm ▸ hz)
    rw [hz']
    simpa only [mass,sum_empty] using mul_nonneg
      (show (0:ℝ) ≤ (101/100:ℝ)/Fintype.card V by positivity) (mass_nn p (cell d A g))
  · obtain ⟨t,_,_,ht⟩ := subcell hx hy d
    rw [ht]
    exact (next_bounds hp hn hk hx d g t).2

theorem expose (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    {q r : ℝ} (hq : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r)
    (step : ∀ y ∈ F, y ∉ A.image g → ∀ t : Perm V, t x = y → (∀ z ∈ A, t z = g z) →
      r * mass p (cell d (insert x A) t) ≤ prob p (cell d (insert x A) t) Q) :
    q*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  let B := F \ A.image g
  let l := (999/1000:ℝ)/Fintype.card V
  have he : prob p (cell d A g) (fun h => turn d h x ∈ B ∧ Q h) ≤ prob p (cell d A g) Q := by
    refine sum_le_sum fun h _ => ?_
    by_cases hq' : Q h
    · by_cases ht : turn d h x ∈ B <;> simp [ht,hq',p.nonneg h]
    · simp [hq']
  refine le_trans ?_ he
  rw [← partition]
  let m := mass p (cell d A g)
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hr)
    (mass_nn p (cell d A g))
  refine hle.trans ?_
  rw [show B.card*l*r*m = B.card*(r*(l*m)) by ring,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
  obtain ⟨t,ht,ht',he'⟩ := subcell hx hy₂ d
  rw [he']
  exact (mul_le_mul_of_nonneg_left (next_bounds hp hn hk hx d g t).1 hr).trans
    (step y hy₁ hy₂ t ht ht')

end
end Three

end

-- MultiExpose.lean
section

/-! Expose a set at once to handle repeated neighbours in transpositions. -/
namespace Three
open Finset Equiv Law
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {q r : ℝ}

omit [Fintype V] in
lemma left_after (F A : Finset V) (g : Perm V) :
    F.card ≤ (F \ A.image g).card + A.card := by
  have h := card_sdiff_add_card_inter F (A.image g)
  have hu := card_le_card (show F ∩ A.image g ⊆ A.image g from inter_subset_right)
  rw [card_image_of_injective _ g.injective] at hu
  omega

theorem expose_many (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq : q ≤ ((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card+D.card ≤ 9) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q^D.card*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  induction D using Finset.induction_on generalizing A g with
  | empty =>
    simpa using step g (fun _ _ => rfl) (by simp)
  | @insert x D hx ih =>
    have hx' : x ∉ A := fun he => disjoint_left.mp hd (mem_insert_self _ _) he
    rw [card_insert_of_notMem hx] at hk ⊢
    rw [pow_succ',mul_assoc q]
    have hav := left_after F A g
    have hq' : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V) := by
      refine hq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hu : (F.card:ℝ) ≤ (F \ A.image g).card+9 := by
        exact_mod_cast (show F.card ≤ (F \ A.image g).card+9 by omega)
      linarith only [hu]
    apply expose hp hn (by omega) hx' d g F Q hq' (by positivity)
    intro y hy _ t ht he
    have hd' : Disjoint D (insert x A) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      rcases mem_insert.mp hz' with rfl | hh
      · contradiction
      · exact disjoint_left.mp hd (mem_insert_of_mem hz) hh
    apply ih (insert x A) t (by rw [card_insert_of_notMem hx']; omega) hd'
    intro u hu hv
    rw [show insert x A ∪ D = A ∪ insert x D by ext; simp]
    apply step u (fun z hz => (hu z (mem_insert_of_mem hz)).trans (he z hz))
    intro z hz
    rcases mem_insert.mp hz with rfl | hh
    · rwa [hu _ (mem_insert_self _ _),ht]
    · exact hv z hh

theorem expose_two (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : q ≤ ((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card ≤ 7) (hD : D.card ≤ 2) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q^2*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  refine le_trans ?_ (expose_many hp hn d Q F hq₀ hq hr A D g (by omega) hd step)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁ hD) hr) (mass_nn _ _)

end
end Three

end

-- PairEvents.lean
section

/-! Expectations for the intersection and the two adjacency corrections.
Reversing all prescriptions exchanges the two corrections. -/
namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
    {A : Finset V} {q : ℝ}

omit [Fintype V] in
lemma pair_size (x y : V) : ({x,y} : Finset V).card ≤ 2 :=
  (card_insert_le x {y}).trans (by simp)

theorem avg_inter (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) :
    avg p (cell true A g) (fun h => (a.support ∩ (h*a*h⁻¹).support).card) ≤
      (4 + (a.support.card:ℝ)*((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V))) *
      mass p (cell true A g) := by
  have he := avg_high p (cell true A g) (fun h => a.support ∩ (h*a*h⁻¹).support)
    a.support (fun _ => inter_subset_left) 4
    ((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V)) (by positivity)
  push_cast at he
  apply he
  refine ⟨A,hk,?_⟩
  intro x _ hx
  exact upper_event hp hn (by omega) hx true g a.support _
    (fun h _ he' => (mem_conj a h x).mp (mem_inter.mp he').2)

theorem avg_pair (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (d : Bool) (g a : Perm V) (F : Perm V → Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
    (hF : ∀ h x, x ∈ a.support → turn d h x ∈ a.support →
      turn d h (a x) ∈ a.support → x ∈ F h) :
    ((a.support.card:ℝ)-8)*q^2*mass p (cell d A g) ≤
      avg p (cell d A g) (fun h => (F h).card) := by
  have he := avg_low p (cell d A g) F a.support 8 (q^2) (by positivity)
  push_cast at he
  apply he
  refine ⟨A ∪ A.image ⇑(a⁻¹),(card_union_le _ _).trans ?_,?_⟩
  · rw [card_image_of_injective _ (a⁻¹).injective]
    omega
  intro x hx he'
  have hd : Disjoint ({x,a x} : Finset V) A := by
    refine disjoint_left.mpr fun z hz hz' => he' ?_
    rcases mem_insert.mp hz with rfl | heq
    · exact mem_union_left _ hz'
    · rw [mem_singleton.mp heq] at hz'
      exact mem_union_right _ (mem_image.mpr ⟨_,hz',a.symm_apply_apply x⟩)
  have hq' : q ≤ ((a.support.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V) :=
    hq.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [← mul_one (q^2)]
  refine expose_two hp hn d _ _ hq₀ hq₁ hq' zero_le_one A _ g
    (by omega) (pair_size _ _) hd ?_
  intro t _ ht
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' (z : V) (hz : z ∈ ({x,a x} : Finset V)) : turn d h z ∈ a.support := by
    rw [mem_cell.mp hh z (mem_union_right _ hz)]
    exact ht z hz
  exact hF h x hx (hh' _ (by simp)) (hh' _ (by simp))

theorem avg_hits (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V)) :
    let U := cell false A g
    let B := ((a.support.card:ℝ)-8)*q^2*mass p U
    B ≤ avg p U (fun h => (hits a (h*a*h⁻¹).support).card) ∧
    B ≤ avg p U (fun h => (hits (h*a*h⁻¹) a.support).card) := by
  dsimp only
  constructor
  · rw [cell_flip]
    have hh : (A.image g).card ≤ 4 := card_image_le.trans hk
    exact avg_pair hp hn hh true g⁻¹ a (fun h => hits a (h*a*h⁻¹).support) hq₀ hq₁ hq
      (fun h x hx h₁ h₂ => mem_filter.mpr ⟨hx,(mem_conj a h x).mpr h₁,
        (mem_conj a h (a x)).mpr h₂⟩)
  · simp only [hits_conj]
    exact avg_pair hp hn hk false g a
      (fun h => a.support.filter fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)
      hq₀ hq₁ hq (fun _ _ hx h₁ h₂ => mem_filter.mpr ⟨hx,h₁,h₂⟩)

end
end Three

end

-- Neighbours.lean
section

/-! Probability of an isolated point. We expose one preimage, up to two
more preimages, then up to two images. No independence is assumed. -/
namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
  {A B : Finset V} {a t : Perm V} {x z : V} {q f : ℝ}

def fringe (a : Perm V) (A : Finset V) := A ∪ A.image a ∪ A.image ⇑(a⁻¹)

omit [Fintype V] in
theorem fringe_size (a : Perm V) (ha : A.card ≤ 4) : (fringe a A).card ≤ 12 := by
  unfold fringe
  refine (card_union_le _ _).trans ?_
  have hh := card_union_le A (A.image a)
  rw [card_image_of_injective _ a.injective] at hh
  rw [card_image_of_injective _ (a⁻¹).injective]
  omega

omit [Fintype V] in
theorem away (h : x ∉ fringe a A) : x ∉ A ∧ Disjoint (near a x) A := by
  refine ⟨fun hx => h (mem_union_left _ (mem_union_left _ hx)),?_⟩
  refine disjoint_left.mpr fun y hy hy' => h ?_
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_union_right _ (mem_image.mpr ⟨_,hy',a.symm_apply_apply x⟩)
  · rw [mem_singleton.mp hy] at hy'
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hy',a.apply_symm_apply x⟩))

lemma neighbours (hx : x ∈ a.support) :
    x ∉ near a x ∧ near a x ⊆ a.support := by
  have h := Perm.mem_support.mp hx
  constructor
  · intro hx'
    rcases mem_insert.mp hx' with he | he
    · exact h he.symm
    · exact h ((congrArg a (mem_singleton.mp he)).trans (a.apply_symm_apply _))
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Perm.apply_mem_support.mpr hx
    · rw [mem_singleton.mp hz,← Perm.apply_mem_support (f:=a),
        show a (a⁻¹ x) = x from a.apply_symm_apply x]
      exact hx

lemma cell_back (B : Finset V) (t : Perm V) :
    cell true B t = cell false (B.image t) t⁻¹ := by
  rw [cell_flip,inv_inv]
  have hh : (B.image t).image ⇑(t⁻¹) = B := by
    rw [image_image]
    rw [show (⇑(t⁻¹) ∘ ⇑t) = id from funext t.symm_apply_apply,image_id]
  rw [hh]

/-- After the preimages have been chosen, reverse the prescriptions
and expose the images of the neighbours of z. -/
lemma last_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.support) (hz : z ∈ a.support)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hk : B.card ≤ 7) (hxb : x ∈ B) (ht : t x = z)
    (hb : near a x ⊆ B) (hfix : ∀ y ∈ near a x, t y ∉ a.support)
    (hd : Disjoint (near a z) (B.image t)) :
    f^2*mass p (cell true B t) ≤
      prob p (cell true B t) (fun h => x ∈ iso a (h*a*h⁻¹)) := by
  rw [cell_back,← mul_one (f^2)]
  refine expose_two hp hn false _ _ hf₀ hf₁ hf zero_le_one _ (near a z) _
    (card_image_le.trans hk) (pair_size _ _) hd ?_
  intro u hu he
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' : h ∈ cell true B t := by
    rw [cell_back]
    refine mem_cell.mpr fun y hy => ?_
    exact (mem_cell.mp hh y (mem_union_left _ hy)).trans (hu y hy)
  refine iso_of a h x z hx hz ((mem_cell.mp hh' x hxb).trans ht) ?_ ?_
  · intro y hy
    change turn true h y ∉ a.support
    rw [mem_cell.mp hh' y (hb hy)]
    exact hfix y hy
  · intro y hy
    change turn false h y ∉ a.support
    rw [mem_cell.mp hh y (mem_union_right _ hy)]
    exact (mem_sdiff.mp (he y hy)).2

lemma middle_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.support) (hz : z ∈ a.support)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hk : A.card ≤ 4) (ht : t x = z)
    (hd : Disjoint (near a x) A) (hd' : Disjoint (near a z) (A.image t)) :
    f^2*f^2*mass p (cell true (insert x A) t) ≤
      prob p (cell true (insert x A) t) (fun h => x ∈ iso a (h*a*h⁻¹)) := by
  have ha : (insert x A).card ≤ 5 := (card_insert_le x A).trans (by omega)
  have he : Disjoint (near a x) (insert x A) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    rcases mem_insert.mp hy' with rfl | h
    · exact (neighbours hx).1 hy
    · exact disjoint_left.mp hd hy h
  refine expose_two hp hn true _ _ hf₀ hf₁ hf (sq_nonneg f) _ (near a x) _
    (by omega) (pair_size _ _) he ?_
  intro u hu hfix
  have hu' : u x = z := (hu x (mem_insert_self _ _)).trans ht
  have hcard : (insert x A ∪ near a x).card ≤ 7 :=
    (card_union_le _ _).trans (Nat.add_le_add ha (pair_size _ _))
  refine last_exposure hp hn hx hz hf₀ hf₁ hf hcard (mem_union_left _ (mem_insert_self _ _))
    hu' (fun _ hy => mem_union_right _ hy)
    (fun y hy => (mem_sdiff.mp (hfix y hy)).2) ?_
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy'
  rcases mem_union.mp hw with hw | hw
  · rcases mem_insert.mp hw with rfl | hw
    · exact (neighbours hz).1 (hu' ▸ hy)
    · exact disjoint_left.mp hd' hy (mem_image.mpr ⟨w,hw,(hu w (mem_insert_of_mem hw)).symm⟩)
  · exact (mem_sdiff.mp (hfix w hw)).2 ((neighbours hz).2 hy)

end
end Three

end

-- Isolated.lean
section

/-! Up to twelve choices of x meet one of the original prescriptions
or an immediate neighbour. Every remaining x has the same lower bound. -/
namespace Three
open Finset Equiv Law

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
    {A : Finset V} {q f : ℝ}

theorem avg_isolated (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ ((Fintype.card V:ℝ)-a.support.card-10)*((999/1000:ℝ)/Fintype.card V)) :
    ((a.support.card:ℝ)-12)*(q*(f^2*f^2))*mass p (cell true A g) ≤
      avg p (cell true A g) (fun h => (iso a (h*a*h⁻¹)).card) := by
  have hf' : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have he := avg_low p (cell true A g) (fun h => iso a (h*a*h⁻¹))
    a.support 12 (q*(f^2*f^2)) (by positivity)
  push_cast at he
  apply he
  refine ⟨fringe a A,fringe_size a hk,?_⟩
  intro x hx hex
  obtain ⟨hxa,hd⟩ := away hex
  let E := fringe a (A.image g)
  let F := a.support \ E
  have hE : E.card ≤ 12 := fringe_size a (card_image_le.trans hk)
  have h1 : a.support.card ≤ F.card + E.card := by
    have h := card_sdiff_add_card_inter a.support E
    have hu := card_le_card (show a.support ∩ E ⊆ E from inter_subset_right)
    unfold F
    omega
  have h2 := left_after F A g
  have hav : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V) := by
    have hc : (a.support.card:ℝ) ≤ (F \ A.image g).card+20 := by
      exact_mod_cast (show a.support.card ≤ (F \ A.image g).card+20 by omega)
    exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))
  refine expose hp hn (by omega) hxa true g F _ hav (by positivity) ?_
  intro z hz _ t ht he'
  obtain ⟨hz',hzE⟩ := mem_sdiff.mp hz
  refine middle_exposure hp hn hx hz' hf₀ hf₁ hf' hk ht hd ?_
  rw [show A.image t = A.image g from image_congr he']
  exact (away hzE).2

end Three

end

-- Rates.lean
section

/-! The quadratic support estimate, including all losses from the
prescribed images. The tangent to the negative quadratic at q = 1/2
gives a linear upper bound throughout the required range. -/
namespace Three

theorem rates (n m : ℕ) (hn : 10^16 ≤ n) (hm : 1000000 < m) (hc : 100*m ≤ 51*n) :
    let δ := (m:ℝ)/n
    let q := (99/100:ℝ)*δ
    let f : ℝ := 48/100
    (0 ≤ q ∧ q ≤ 1) ∧
    q ≤ ((m:ℝ)-20)*((999/1000:ℝ)/n) ∧
    f ≤ ((n:ℝ)-m-10)*((999/1000:ℝ)/n) ∧
    3*(4+(m:ℝ)*((m:ℝ)*((101/100:ℝ)/n))) - 2*((m:ℝ)-8)*q^2 -
      3*((m:ℝ)-12)*(q*(f^2*f^2)) ≤ (98/100:ℝ)*m := by
  intro δ q f
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  have hm' : (1000000:ℝ) < m := by exact_mod_cast hm
  have hc' : 100*(m:ℝ) ≤ 51*n := by exact_mod_cast hc
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  have hd : δ ≤ 51/100 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hc']
  have hq : 0 ≤ q := by unfold q δ; positivity
  have hq' : q ≤ 1 := by unfold q; linarith only [hd]
  refine ⟨⟨hq,hq'⟩,?_,?_,?_⟩
  · unfold q δ
    rw [← mul_div_assoc,← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hp).mpr (by linarith only [hm'])
  · unfold f
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    linarith only [hn',hc']
  · have gain : 3*(101/100)*δ - 2*q^2 - 3*q*(f^2*f^2) ≤ 97/100 := by
      have ht := sq_nonneg (q-1/2)
      unfold q at ht ⊢
      unfold f
      linarith only [hd,ht]
    have loss : 12 + 16*q^2 + 36*q*(f^2*f^2) ≤ 64 := by
      have hq2 := mul_le_mul_of_nonneg_left hq' hq
      unfold f
      linarith only [hq',hq2]
    have he : (m:ℝ)*((101/100:ℝ)/n) = (101/100)*δ := by unfold δ; ring
    rw [he]
    calc
      _ = (m:ℝ)*(3*(101/100)*δ - 2*q^2 - 3*q*(f^2*f^2)) +
          (12 + 16*q^2 + 36*q*(f^2*f^2)) := by ring
      _ ≤ (m:ℝ)*(97/100) + 64 := add_le_add
        (mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)) loss
      _ ≤ _ := by linarith only [hm']

theorem tiny (n m : ℕ) (hn : 10^16 ≤ n) (hm : m ≤ 1000000) :
    (m:ℝ)*((m:ℝ)*((101/100:ℝ)/n)) < 1 := by
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ 1000000 := by exact_mod_cast hm
  have hp : 0 < (n:ℝ) := by linarith only [hn']
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  linarith only [hn',pow_le_pow_left₀ (Nat.cast_nonneg m) hm' 2]

end Three


end

-- MeanCube.lean
section

/-! The support estimate after fixing any four images, with explicit
constants. The event of agreeing on those images has positive mass. -/
namespace Three
open Finset Equiv Law
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A : Finset V}

theorem avg_cube_bound (p : Prob V) (U : Finset (Perm V)) (a : Perm V) :
    avg p U (fun h => ((comm a (h*a*h⁻¹))^3).support.card) +
      avg p U (fun h => (hits a (h*a*h⁻¹).support).card) +
      avg p U (fun h => (hits (h*a*h⁻¹) a.support).card) +
      3 * avg p U (fun h => (iso a (h*a*h⁻¹)).card) ≤
      3 * avg p U (fun h => (a.support ∩ (h*a*h⁻¹).support).card) := by
  unfold avg
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have he := Nat.cast_le (α:=ℝ) |>.mpr (cube_bound a (h*a*h⁻¹))
  push_cast at he
  linarith only [mul_le_mul_of_nonneg_left he (p.nonneg h)]

theorem mean_cube (hp : Good p) (hn : 10^16 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    avg p (cell false A g) (fun h => ((comm a (h*a*h⁻¹))^3).support.card) ≤
      (98/100:ℝ)*a.support.card * mass p (cell false A g) := by
  have hn' : 100000000 ≤ Fintype.card V := by omega
  obtain ⟨⟨hq₀,hq₁⟩,hq,hf,hnum⟩ := rates _ _ hn hm hc
  have hk' : (A.image g).card ≤ 4 := card_image_le.trans hk
  have hI := avg_inter hp hn' hk' g⁻¹ a
  obtain ⟨h₁,h₂⟩ := avg_hits hp hn' hk g a hq₀ hq₁ hq
  have h₃ := avg_isolated hp hn' hk' g⁻¹ a hq₀ hq
    (by norm_num : (0:ℝ) ≤ 48/100) (by norm_num) hf
  rw [← cell_flip] at hI h₃
  have hnum' := mul_le_mul_of_nonneg_right hnum (mass_nn p (cell false A g))
  linarith only [avg_cube_bound p (cell false A g) a,hI,h₁,h₂,h₃,hnum']

end Three

end

-- TinyCycle.lean
section

/-! Once the support is small, prescribe one fixed point of h inside it.
With positive probability the conjugate meets the original support only
there. The commutator itself is then a three-cycle. -/
namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

private lemma avoid_rest (p : Prob V) (hp : Good p) (hn : 10^16 ≤ Fintype.card V)
    (M : Finset V) (hm : M.card ≤ 1000000) (x : V) :
    ∃ h : Perm V, p.w h ≠ 0 ∧ h x = x ∧ ∀ y ∈ M, h y ∈ M → y = x := by
  let U := cell false {x} (1 : Perm V)
  let F (h : Perm V) := M.filter fun y => y ≠ x ∧ h y ∈ M
  let r := (M.card:ℝ)*((101/100:ℝ)/Fintype.card V)
  have hu : 0 < mass p U := cell_pos hp (by simp : ({x} : Finset V).card ≤ 9) false 1
  have hb : avg p U (fun h => (F h).card) ≤ ((M.card:ℝ)*r)*mass p U := by
    have he (y : V) (_ : y ∈ M) (_ : y ∉ (∅ : Finset V)) :
        prob p U (fun h => y ∈ F h) ≤ r * mass p U := by
      by_cases hy : y = x
      · have hz : prob p U (fun h => y ∈ F h) = 0 := by simp [prob,F,hy]
        rw [hz]
        exact mul_nonneg (by unfold r; positivity) hu.le
      apply upper_event hp (by omega) (by simp : ({x} : Finset V).card < 9)
        (by simpa using hy : y ∉ ({x} : Finset V)) false 1 M
      exact fun _ _ hh => (mem_filter.mp hh).2.2
    simpa only [Nat.cast_zero,zero_add] using avg_high p U F M
      (fun h => filter_subset _ M) 0 r (by unfold r; positivity) ⟨∅,le_rfl,he⟩
  obtain ⟨h,hh,hp',hc⟩ := avg_witness p U _ _ hu hb
  have hz : (F h).card = 0 := by
    have ht : (F h).card < 1 := by exact_mod_cast hc.trans_lt (tiny _ _ hn hm)
    omega
  refine ⟨h,hp',mem_cell.mp hh x (mem_singleton_self _),?_⟩
  intro y hy hy'
  by_contra hne
  exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hne,hy'⟩⟩ : 0 < (F h).card).ne' hz

theorem last_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 10^16 ≤ Fintype.card V)
    (W : ℕ) (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1) (hm : a.support.card ≤ 1000000) :
    ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b.IsThreeCycle := by
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (Perm.one_lt_card_support_of_ne_one hne))
  obtain ⟨p,hsupp,hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨h,hw,hx',havoid⟩ := avoid_rest p hp hn a.support hm x
  refine ⟨_,(word_cost hs ha (hsupp h hw)).1,single_cycle _ _ (card_eq_one.mpr ⟨x,?_⟩)⟩
  ext z
  rw [mem_singleton,mem_inter,mem_conj]
  constructor
  · intro hz
    have he := havoid (h⁻¹ z) hz.2 (by simpa using hz.1)
    calc
      z = h (h⁻¹ z) := (h.apply_symm_apply z).symm
      _ = x := by rw [he,hx']
  · intro hz
    subst z
    have he : h⁻¹ x = x := by simpa only [hx'] using (show h⁻¹ (h x) = x from h.symm_apply_apply x)
    exact ⟨hx,by rwa [he]⟩

end Three

end

-- ThreeCycles.lean
section

/-! A short three-cycle supplies all three-cycles by transporting its support.
To bound the number of factors, remove two transpositions at a time.
Each transposition fixes a point and makes the support strictly smaller. -/
namespace Three
open WordBall Sixteen Finset Equiv Equiv.Perm LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}

lemma transfer_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle)
    (g : Perm V) (hg : g.IsThreeCycle) :
    g ∈ ball S (W + 2*(Fintype.card V)^3) := by
  have hc : IsConj a g := isConj_iff_cycleType_eq.mpr (h3.cycleType.trans hg.cycleType.symm)
  obtain ⟨π,rfl⟩ := isConj_iff.mp hc
  let e := (Fintype.equivFinOfCardEq (α:= ↥a.support)
    (by rw [Fintype.card_coe,h3.card_support] : Fintype.card ↥a.support = 3)).symm
  let x : Tuple V 3 := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b,hb,hbx⟩ := nine_reach hs hn h9 (by decide : 3 ≤ 9) x (onTuple 3 π x)
  have hdis : a.Disjoint (π⁻¹*b) := by
    apply disjoint_iff_disjoint_support.mpr
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    have he : b (x i) = π (x i) := DFunLike.congr_fun hbx i
    have hx : x i = y := congrArg Subtype.val hi
    rw [hx] at he
    exact (mem_support.mp h) (by simp [he])
  have ht : b*a*b⁻¹ = π*a*π⁻¹ := by
    have he := congrArg (fun f : Perm V => π*f*b⁻¹) hdis.commute.eq
    simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      using he.symm
  have hcard : Fintype.card (Tuple V 3) ≤ Fintype.card V ^ 3 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 3 => (x : Fin 3 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun,Fintype.card_fin] at hu
  rw [← ht]
  exact ball_mono (by omega) (WordBall.mul_mem (WordBall.mul_mem hb ha) (inv_mem hs hb))

private lemma pair_swaps (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ ball S (W+W) := by
  have hsame {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) :
      swap x y * swap x z ∈ ball S W := by
    by_cases hyz : y = z
    · subst z
      simpa using WordBall.one_mem S W
    exact hc _ (isThreeCycle_swap_mul_swap_same hxy hxz hyz)
  by_cases hac : a = c
  · subst c
    exact ball_mono (by omega) (hsame hab hcd)
  have heq : swap a b * swap c d = swap a b * swap a c * (swap c a * swap c d) := by
    simp [swap_comm c a, mul_assoc]
  rw [heq]
  exact WordBall.mul_mem (hsame hab hac) (hsame (Ne.symm hac) hcd)

/-- Removing the two transpositions also pays for the two three-cycles. -/
lemma even_ball (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    (g : Perm V) (he : g ∈ alternatingGroup V) : g ∈ ball S (g.support.card * W) := by
  by_cases ho : g = 1
  · subst g
    exact WordBall.one_mem _ _
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_support_of_ne_one ho))
  have hnx : x ≠ g x := (mem_support.mp hx).symm
  let b := swap x (g x) * g
  have hb : b.support.card < g.support.card := card_support_swap_mul hnx.symm
  have hob : b ≠ 1 := by
    intro h
    have hs := congrArg sign h
    rw [show b = swap x (g x) * g from rfl, map_mul, sign_swap hnx,
      mem_alternatingGroup.mp he, map_one, mul_one] at hs
    exact (by decide : (-1 : ℤˣ) ≠ 1) hs
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_support_of_ne_one hob))
  have hny : y ≠ b y := (mem_support.mp hy).symm
  let c := swap y (b y) * b
  have hcs : c.support.card < b.support.card := card_support_swap_mul hny.symm
  have hce : c ∈ alternatingGroup V := by
    change swap y (b y) * (swap x (g x) * g) ∈ alternatingGroup V
    rw [← mul_assoc]
    exact (alternatingGroup V).mul_mem (mul_mem_alternatingGroup_of_isSwap
      ⟨_,_,hny,rfl⟩ ⟨_,_,hnx,rfl⟩) he
  have hrec := even_ball hc c hce
  have hp := WordBall.mul_mem (pair_swaps hc hnx hny) hrec
  rw [show swap x (g x) * swap y (b y) * c = g by
    dsimp only [c,b]; simp [mul_assoc]] at hp
  apply ball_mono _ hp
  have hl : 2+c.support.card ≤ g.support.card := by omega
  simpa only [Nat.add_mul,two_mul] using Nat.mul_le_mul_right W hl
termination_by g.support.card
decreasing_by exact hcs.trans hb

theorem cover_from_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S ((Fintype.card V)^2 * (W + 2*(Fintype.card V)^3)) := by
  intro g hg
  have hgc := even_ball (transfer_cycle hs h9 hn a ha h3) g hg
  refine ball_mono (Nat.mul_le_mul_right _ ((card_le_univ g.support).trans ?_)) hgc
  rw [sq]
  exact Nat.le_mul_of_pos_right _ (by omega)

end Three


end

-- IterateSupport.lean
section

/-!
Each commutator step replaces the radius W by 12(W+n^60). To account
for the additive cost n^60 we track W+n^60, which grows by at most 13.
The factor m^256 in the induction bound absorbs this increase.
-/
namespace Three
open WordBall Sixteen Equiv Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

lemma shrink_cost (W A m k : ℕ) (hk : 100*k ≤ 98*m) :
    12*(12*(W+A)+A)*k^256 ≤ 12*(W+A)*m^256 := by
  have hu : 13*k^256 ≤ m^256 := by
    have h := Nat.pow_le_pow_left hk 256
    rw [mul_pow,mul_pow] at h
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (100:ℕ)^256)
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left 13 h).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 13*98^256 ≤ 100^256)
  calc
    _ ≤ 12*(13*(W+A))*k^256 := Nat.mul_le_mul_right _ (by omega)
    _ = 12*(W+A)*(13*k^256) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

lemma final_cost (n W m : ℕ) (hn : 10^16 ≤ n) (hw : 1 ≤ W) (hm : m ≤ n) :
    n^2 * (12*(W+n^60)*m^256 + 2*n^3) ≤ W*n^400 := by
  have hn1 : 1 ≤ n := by omega
  have h0 : W+n^60 ≤ 2*(W*n^60) := by
    have h1 := Nat.le_mul_of_pos_right W (one_le_pow₀ hn1 : 1 ≤ n^60)
    have h2 := Nat.le_mul_of_pos_left (n^60) hw
    omega
  have h1 : n^3 ≤ W*n^60*n^256 := by
    have he := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 3 ≤ 60)
    exact he.trans ((Nat.le_mul_of_pos_left _ hw).trans
      (Nat.le_mul_of_pos_right _ (one_le_pow₀ hn1)))
  have h2 : 26 ≤ n^82 := by
    exact (show 26 ≤ n by omega).trans (by
      simpa using Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 1 ≤ 82))
  calc
    _ ≤ n^2 * (12*(2*(W*n^60))*n^256 + 2*(W*n^60*n^256)) := by gcongr
    _ = (W*n^318)*26 := by ring
    _ ≤ (W*n^318)*n^82 := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [mul_assoc,← pow_add]

theorem iterate_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V)
    (step : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W →
      1000000 < a.support.card → 100*a.support.card ≤ 51*Fintype.card V →
      ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b ≠ 1 ∧
        100*b.support.card ≤ 98*a.support.card)
    (last : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W → a ≠ 1 → a.support.card ≤ 1000000 →
      ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b.IsThreeCycle)
    (W : ℕ) (hw : 1 ≤ W) (a : Perm V) (ha : a ∈ ball S W)
    (hne : a ≠ 1) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^400) := by
  let n := Fintype.card V
  have reduce (m : ℕ) (R : ℕ) (b : Perm V) (hb : b ∈ ball S R)
      (he : b ≠ 1) (hl : b.support.card = m) (hu : 100*m ≤ 51*n) :
      ∃ t ∈ ball S (12*(R+n^60)*m^256), t.IsThreeCycle := by
    induction m using Nat.strong_induction_on generalizing R b
    rename_i m ih
    by_cases hsmall : m ≤ 1000000
    · obtain ⟨t,ht,ht3⟩ := last R b hb he (hl.le.trans hsmall)
      have hm : 1 ≤ m := by
        have h := Perm.one_lt_card_support_of_ne_one he
        omega
      exact ⟨t,ball_mono (Nat.le_mul_of_pos_right _ (one_le_pow₀ hm)) ht,ht3⟩
    · obtain ⟨u,hU,hu',hsu⟩ := step R b hb (by omega) (by rw [hl]; exact hu)
      rw [hl] at hsu
      obtain ⟨t,ht,ht3⟩ := ih u.support.card (by omega) _ u hU hu' rfl (by omega)
      exact ⟨t,ball_mono (shrink_cost R (n^60) m _ hsu) ht,ht3⟩
  obtain ⟨t,ht,ht3⟩ := reduce _ W a ha hne rfl hc
  intro g hg
  have hcov := cover_from_cycle hs h9 (by omega) t ht ht3 g hg
  exact ball_mono (final_cost (Fintype.card V) W _ hn hw (card_le_univ a.support)) hcov

end Three


end

-- PropositionThree.lean
section

/-!
# Proposition 3. A short word of small support

The four prescribed images keep the cube of the commutator nontrivial.
The estimate for its support is uniform in the choice of prescriptions.
Iteration reduces to a single intersection and hence a three-cycle.
-/

namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

/-- The conjugator itself is short. Its commutator cube moves at least
one point and at most 98 percent of the support of a. -/
theorem shrinking_conjugator (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 10^16 ≤ Fintype.card V) (a : Perm V)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ h ∈ ball S ((Fintype.card V)^60),
      (comm a (h*a*h⁻¹))^3 ≠ 1 ∧
      100*((comm a (h*a*h⁻¹))^3).support.card ≤ 98*a.support.card := by
  obtain ⟨p,hpS,hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨A,g,hA,hkeep⟩ := pin_nontrivial a (by omega) hc
  have hu := cell_pos (p:=p) hp (A:=A) (by omega) false g
  obtain ⟨h,hh,hp',hsize⟩ := avg_witness p _ _ _ hu (mean_cube hp hn hA g a hm hc)
  refine ⟨h,hpS h hp',hkeep h (mem_cell.mp hh),?_⟩
  exact_mod_cast (show 100*(((comm a (h*a*h⁻¹))^3).support.card:ℝ) ≤
    98*(a.support.card:ℝ) by linarith only [hsize])

theorem reduce_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V) (W : ℕ) (a : Perm V) (ha : a ∈ ball S W)
    (hm : 1000000 < a.support.card) (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ b ∈ ball S (12*(W+(Fintype.card V)^60)), b ≠ 1 ∧
      100*b.support.card ≤ 98*a.support.card := by
  obtain ⟨h,hh,hne,hsize⟩ := shrinking_conjugator hs h9 hn a hm hc
  exact ⟨_,(word_cost hs ha hh).2,hne,hsize⟩

end Three

namespace WordBall
open Sixteen Three Finset Equiv
universe u

theorem proposition_three {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10^16 ≤ Fintype.card V) (W : ℕ) (hw : 1 ≤ W)
    (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1)
    (hc : 100*a.support.card ≤ 51*Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^400) :=
  iterate_support hs h9 hn (reduce_support hs h9 hn) (last_cycle hs h9 hn)
    W hw a ha hne hc

set_option exponentiation.threshold 512 in
/-- The interface used in Proposition 16, with room to enlarge both
constants to accommodate the input from Proposition 5. -/
theorem small_support_bound {n₀ M : ℕ} (hn₀ : 10^16 ≤ n₀) (hM : 400 ≤ M) :
    SmallSupportBound.{u} n₀ M := by
  intro V _ _ S hs h9 hn hn' W hw a ha hne hsup g hg
  have he : a.support = univ.filter (fun x => a x ≠ x) := by ext; simp
  have hc : 100*a.support.card ≤ 51*Fintype.card V := by rwa [he]
  have hrad : W*(Fintype.card V)^400 ≤ W*(Fintype.card V)^M :=
    Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by omega) hM)
  exact ball_mono hrad (proposition_three hs h9 (hn₀.trans hn') W hw a ha hne hc g hg)

end WordBall


end

-- UseThree.lean
section

/-! Use the verified commutator argument in the induction on the degree.
The only remaining input for this form of Proposition 16 is Proposition 5. -/
namespace WordBall
open Sixteen
universe u

theorem proposition_sixteen_of_five {n₀ M : ℕ}
    (h5 : OneMorePoint.{u} n₀ M) :
    ∃ H A : ℝ, 0 < H ∧ 0 < A ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
        (R : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ R →
        H*Real.log (Fintype.card V) ≤ exponent S R →
        ∀ g ∈ alternatingGroup V,
          g ∈ ball S ⌊(R:ℝ)*Real.exp
            (A*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)))⌋₊ := by
  have h5' : OneMorePoint.{u} (max n₀ (10^16)) (max M 400) := by
    intro V _ _ S hs h9 hn hn' W k hw hk hku hT hm hns
    have hn₀ : n₀ ≤ Fintype.card V := (le_max_left _ _).trans hn'
    have hl : 0 ≤ Real.log (Fintype.card V) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    have hu : (M:ℝ) ≤ (max M 400 : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
    exact h5 S hs h9 hn hn₀ W k hw hk hku
      ((add_le_add_right (mul_le_mul_of_nonneg_right hu hl) _).trans hT) hm hns
  exact proposition_sixteen_of_three_five
    (small_support_bound (le_max_right _ _) (le_max_right _ _)) h5'

end WordBall


end

-- FiveDefs.lean
section

/-! Common notation for expansion and the separation lemma. -/
namespace Five
open Finset WordBall LowDegree Law Complement
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}

def bit {X : Type*} [DecidableEq X] (E : Finset X) (x : X) : ℝ :=
  if x ∈ E then 1 else 0

def changeSum (E : Finset (Tuple V k)) (g : Equiv.Perm V) : ℝ :=
  ∑ x, |bit E x - bit E (onTuple k g x)|

def boundary (p : Prob V) (E : Finset (Tuple V k)) : ℝ := p.E (changeSum E)

def Close (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ ε

def Strong (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Close p j ((Fintype.card V:ℝ)^(-100:ℝ))

def Separated (p : Prob V) : Prop :=
  ∀ a b : Equiv.Perm V, p.w a ≠ 0 → p.w b ≠ 0 → a ≠ b →
    5 * (univ.filter (fun x => a x = b x)).card < 3 * Fintype.card V

def ballLaw (S : Finset (Equiv.Perm V)) (W : ℕ) : Prob V where
  w g := if g ∈ ball S W then ((ball S W).card:ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by
    have he : ((ball S W).card:ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S W⟩)).ne'
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ he]

end
end Five

end

-- SelectImage.lean
section

/-! Pick one image of the prefix and a representative over it. The same
choice controls both the size of the fibre and its mean error. -/
namespace Five
open Finset LowDegree Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}

def part (p : Prob V) (x y : Tuple V j) (f : Equiv.Perm V → ℝ) :=
  ∑ g, if onTuple j g x = y then p.w g * f g else 0

lemma part_sum (p : Prob V) (x : Tuple V j) (f : Equiv.Perm V → ℝ) :
    ∑ y, part p x y f = p.E f := by
  unfold part
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,Prob.E]

lemma part_const (p : Prob V) (x y : Tuple V j) (c : ℝ) :
    part p x y (fun _ => c) = c * p.imageMass x y := by
  rw [mul_comm,Prob.imageMass,sum_mul]
  simp only [part,ite_mul,zero_mul]

lemma representative (p : Prob V) (x y : Tuple V j) (f : Equiv.Perm V → ℝ) (c : ℝ)
    (hm : 0 < p.imageMass x y) (hu : part p x y f ≤ c * p.imageMass x y) :
    ∃ h, p.w h ≠ 0 ∧ onTuple j h x = y ∧ f h ≤ c := by
  obtain ⟨u,hu',hu''⟩ : ∃ u, p.w u ≠ 0 ∧ onTuple j u x = y := by
    by_contra! h
    apply hm.ne'
    refine sum_eq_zero fun g _ => ?_
    by_cases he : p.w g = 0
    · simp [he]
    · simp [h g he]
  by_contra! h
  rw [← part_const] at hu
  apply hu.not_gt
  refine sum_lt_sum ?_ ⟨u,mem_univ _,?_⟩
  · intro g _
    by_cases he : p.w g = 0
    · simp [he]
    by_cases he' : onTuple j g x = y
    · simpa only [he',↓reduceIte] using mul_le_mul_of_nonneg_left (h g he he').le (p.nonneg g)
    · simp [he']
  · simpa only [hu'',↓reduceIte] using
      mul_lt_mul_of_pos_left (h u hu' hu'') (lt_of_le_of_ne (p.nonneg u) (Ne.symm hu'))

theorem choose_image (p : Prob V) (x : Tuple V j) (f : Equiv.Perm V → ℝ) {b : ℝ}
    (hb : 0 < b) (hf : ∀ g, 0 ≤ f g) (hp : p.E f ≤ b) :
    ∃ h : Equiv.Perm V, p.w h ≠ 0 ∧
      1 ≤ (4:ℝ)*Fintype.card (Tuple V j)*p.imageMass x (onTuple j h x) ∧
      0 < p.imageMass x (onTuple j h x) ∧ f h ≤ 2*b ∧
      part p x (onTuple j h x) f ≤ 2*b*p.imageMass x (onTuple j h x) := by
  let N : ℝ := Fintype.card (Tuple V j)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  obtain ⟨y,hy⟩ : ∃ y, b/N ≤ 2*b*p.imageMass x y - part p x y f := by
    by_contra! hh
    let : Nonempty (Tuple V j) := ⟨x⟩
    have he := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => hh y)
    rw [sum_sub_distrib,part_sum,sum_const,card_univ,nsmul_eq_mul] at he
    have he' : ∑ y, 2*b*p.imageMass x y = 2*b := by
      simp_rw [← part_const]
      rw [part_sum,Prob.E_const]
    rw [he'] at he
    change _ < N * (b/N) at he
    rw [mul_div_cancel₀ _ hn.ne'] at he
    linarith only [hp,he]
  have hpos : 0 ≤ part p x y f := by
    refine sum_nonneg fun g _ => ?_
    split
    · exact mul_nonneg (p.nonneg g) (hf g)
    · exact le_rfl
  have hl : 1 ≤ 4*N*p.imageMass x y := by
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [(div_le_iff₀ hn).mp (show b/N ≤ 2*b*p.imageMass x y by linarith only [hpos,hy]),hb]
  have hm : 0 < p.imageMass x y := pos_of_mul_pos_right
    (by linarith only [hl] : 0 < 4*N*p.imageMass x y) (by positivity)
  have hu : part p x y f ≤ 2*b*p.imageMass x y := by linarith only [hy,div_pos hb hn]
  obtain ⟨h,hp',he,hc⟩ := representative p x y f _ hm hu
  exact ⟨h,hp',by rw [he]; exact hl,by rw [he]; exact hm,hc,by rw [he]; exact hu⟩

end
end Five

end

-- Slices.lean
section

/-! Disintegrating the boundary over prefixes. Each slice lives on the
actual complement of the prefix, so it can be used in the separation lemma. -/
namespace Five
open Finset WordBall LowDegree Law Complement Eleven InvariantEntries
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

def sectionAt (E : Finset (Tuple V (j+s))) (x : Tuple V j) :=
  univ.filter fun z : Tuple ↥(outside x) s => complete x z ∈ E

def loss (E : Finset (Tuple V (j+s))) (x : Tuple V j) (g : Equiv.Perm V) :=
  ∑ z : Tuple ↥(outside x) s,
    |bit E (complete x z) - bit E (onTuple (j+s) g (complete x z))|

lemma loss_nn (E : Finset (Tuple V (j+s))) (x : Tuple V j) (g : Equiv.Perm V) :
    0 ≤ loss E x g := sum_nonneg fun _ _ => abs_nonneg _

lemma total_bit {X : Type*} [Fintype X] [DecidableEq X] (E : Finset X) :
    ∑ x, bit E x = (E.card:ℝ) := by
  simp [bit]

lemma bit_section (E : Finset (Tuple V (j+s))) (x : Tuple V j)
    (z : Tuple ↥(outside x) s) : bit (sectionAt E x) z = bit E (complete x z) := by
  simp [bit,sectionAt]

lemma total_section (E : Finset (Tuple V (j+s))) :
    ∑ x : Tuple V j, ((sectionAt E x).card:ℝ) = E.card := by
  rw [← total_bit E,sum_complete]
  simp_rw [← bit_section,total_bit]

lemma total_loss (E : Finset (Tuple V (j+s))) (p : Prob V) :
    ∑ x : Tuple V j, p.E (loss E x) = boundary p E := by
  unfold boundary Prob.E
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum]
  unfold changeSum
  rw [sum_complete (j:=j) (s:=s)]
  rfl

lemma loss_size (E : Finset (Tuple V (j+s))) (x : Tuple V j) (g : Equiv.Perm V) :
    |((sectionAt E x).card:ℝ) - (sectionAt E (onTuple j g x)).card| ≤ loss E x g := by
  let y := onTuple j g x
  have he : ∑ z : Tuple ↥(outside x) s, bit E (onTuple (j+s) g (complete x z)) =
      ((sectionAt E y).card:ℝ) := by
    choose e he using (fun z : Tuple ↥(outside x) s => move_outside x y g rfl z)
    have hinj : Function.Injective e := by
      intro z t h
      have h' := (onTuple s g).injective ((he z).symm.trans
        ((congrArg (lift y) h).trans (he t)))
      exact Function.Embedding.ext fun i => Subtype.ext
        (congrArg (fun u : Tuple V s => u i) h')
    have hcard : Fintype.card (Tuple ↥(outside x) s) = Fintype.card (Tuple ↥(outside y) s) := by
      rw [suffix_card,suffix_card]
    have hb := (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj,hcard⟩
    rw [← total_bit (sectionAt E y)]
    refine Fintype.sum_equiv (Equiv.ofBijective e hb) _ _ fun z => ?_
    change _ = bit (sectionAt E y) (e z)
    rw [bit_section, (move_complete x y z (e z) g).mpr ⟨rfl,(he z).symm⟩]
  change |((sectionAt E x).card:ℝ) - (sectionAt E y).card| ≤ _
  rw [← he,← total_bit (sectionAt E x),← sum_sub_distrib]
  simp_rw [bit_section]
  exact abs_sum_le_sum_abs _ _

lemma relative_size (p : Prob V) (E : Finset (Tuple V (j+s))) (x : Tuple V j)
    {ε : ℝ} (hc : Close p j ε) :
    let J : ℝ := Fintype.card (Tuple V j)
    |J*(sectionAt E x).card - E.card| ≤ J*p.E (loss E x) + ε*E.card := by
  intro J
  let m (y : Tuple V j) : ℝ := (sectionAt E y).card
  have hl : |m x - p.E (fun g => m (onTuple j g x))| ≤ p.E (loss E x) := by
    rw [← p.E_const (m x),← Prob.E_sub]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
    rw [abs_mul,abs_of_nonneg (p.nonneg g)]
    exact mul_le_mul_of_nonneg_left (loss_size E x g) (p.nonneg g)
  have hr : |J*p.E (fun g => m (onTuple j g x)) - E.card| ≤ ε*E.card := by
    rw [Prob.E_image,← total_section (j:=j) (s:=s) E,mul_sum,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    change |J*(p.imageMass x y*m y) - m y| ≤ ε*m y
    rw [← mul_assoc,← sub_one_mul,abs_mul,abs_of_nonneg (show 0 ≤ m y from Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hc x y) (Nat.cast_nonneg _)
  have ha := mul_le_mul_of_nonneg_left hl (show 0 ≤ J by unfold J; positivity)
  rw [← abs_of_nonneg (show 0 ≤ J by unfold J; positivity),← abs_mul,mul_sub,abs_of_nonneg (show 0 ≤ J by unfold J; positivity)] at ha
  exact (abs_sub_le _ _ _).trans (add_le_add ha hr)

end
end Five


end

-- Anchors.lean
section

/-! Fix an image of the prefix and choose a reference permutation h
with this image. The quotient h⁻¹g acts on the complementary points.
The normalization is the mass of the chosen image. -/
namespace Five
open Finset WordBall Law LowDegree Complement InvariantEntries Eleven

variable {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}

def Anchored (p : Prob V) (x : Tuple V j) (h : Equiv.Perm V)
    (w : Prob ↥(outside x)) : Prop :=
  ∀ F : Equiv.Perm ↥(outside x) → ℝ,
    w.E F * p.imageMass x (onTuple j h x) =
      ∑ g, if onTuple j g x = onTuple j h x then
        p.w g * F (RestrictedQuotient.perm x 1 g h) else 0

theorem anchor (p : Prob V) (x : Tuple V j) (h : Equiv.Perm V)
    (hh : 0 < p.imageMass x (onTuple j h x)) : ∃ w, Anchored p x h w := by
  let q (g : Equiv.Perm V) :=
    if onTuple j g x = onTuple j h x then p.w g / p.imageMass x (onTuple j h x) else 0
  have hsum : ∑ g, q g = 1 := by
    have he : ∀ g, q g = (if onTuple j g x = onTuple j h x then p.w g else 0) /
        p.imageMass x (onTuple j h x) := by
      intro g
      unfold q
      split <;> simp
    simp only [he, ← sum_div]
    exact div_self hh.ne'
  let r := fun g => RestrictedQuotient.perm x 1 g h
  let w : Prob ↥(outside x) := {
    w := fun b => ∑ g, if r g = b then q g else 0
    nonneg := by
      intro b
      refine sum_nonneg fun g _ => ?_
      unfold q
      split_ifs <;> first | exact le_rfl | exact div_nonneg (p.nonneg g) hh.le
    total := by rw [sum_comm]; simp only [sum_ite_eq,mem_univ,↓reduceIte,hsum] }
  refine ⟨w, fun F => ?_⟩
  simp only [w,Prob.E,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : onTuple j g x = onTuple j h x
  · simp only [q,r,hg,↓reduceIte]
    field_simp
  · simp [q,hg]

variable {x : Tuple V j} {h : Equiv.Perm V} {w : Prob ↥(outside x)} {p : Prob V}

omit [Fintype V] [DecidableEq V] in
private lemma agree {g : Equiv.Perm V} (he : onTuple j g x = onTuple j h x) :
    ∀ i, g (x i) = h (x i) := fun i => congrArg (fun t : Tuple V j => t i) he

theorem anchor_entry (ha : Anchored p x h w) {s : ℕ} (z t : Tuple ↥(outside x) s) :
    w.imageMass z t * p.imageMass x (onTuple j h x) =
      p.imageMass (complete x z) (onTuple (j+s) h (complete x t)) := by
  obtain ⟨v,hv⟩ := move_outside x _ h rfl t
  have hmove := (move_complete x _ t v h).mpr ⟨rfl,hv.symm⟩
  rw [Ten.image_indicator,ha,hmove,mass_complete,hv]
  refine sum_congr rfl fun g _ => ?_
  by_cases he : onTuple j g x = onTuple j h x
  · have hg := RestrictedQuotient.action x 1 g h (agree he) z t
    simp only [onTuple_one] at hg
    simp only [he,hg,↓reduceIte,true_and,mul_ite,mul_one,mul_zero]
  · simp [he]

private lemma epsilons (n N : ℕ) (hn : 100000000 ≤ n) (hN : 0 < N) (hle : N ≤ n) :
    (n:ℝ)^(-100:ℝ) ≤ 1/2 ∧ 4*(n:ℝ)^(-100:ℝ) ≤ (N:ℝ)^(-50:ℝ) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  constructor
  · calc
      _ ≤ (2:ℝ)^(-100:ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      _ ≤ (2:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [Real.rpow_neg_one,one_div]
  · calc
      _ ≤ (n:ℝ)*(n:ℝ)^(-100:ℝ) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = (n:ℝ)^((1:ℝ)+(-100)) := by rw [Real.rpow_add hn0,Real.rpow_one]
      _ ≤ (n:ℝ)^(-50:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr hle) (by norm_num)

theorem anchor_close (hp : Strong p (j+6)) (hn : 100000000 ≤ Fintype.card V)
    (ha : Anchored p x h w) : Close w 6 ((Fintype.card ↥(outside x):ℝ)^(-50:ℝ)) := by
  intro z t
  have hN : 0 < Fintype.card ↥(outside x) :=
    Fintype.card_pos_iff.mpr ⟨z 0⟩
  have hle : Fintype.card ↥(outside x) ≤ Fintype.card V := by
    rw [Complement.card]; exact Nat.sub_le _ _
  obtain ⟨hg,hg'⟩ := epsilons _ _ hn hN hle
  have hj : 0 < (Fintype.card (Tuple V j):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have ht := hp (j+6) le_rfl (complete x z) (onTuple (j+6) h (complete x t))
  rw [full_card,← suffix_card x,Nat.cast_mul] at ht
  obtain ⟨hd,hrel⟩ := divide_entry hj hg (hp j (by omega) x (onTuple j h x)) ht
  rw [← anchor_entry ha z t,mul_div_cancel_right₀ _ hd.ne'] at hrel
  exact hrel.trans hg'


private theorem perm_value {g : Equiv.Perm V} (he : onTuple j g x = onTuple j h x)
    (v : ↥(outside x)) : g v.val = h (RestrictedQuotient.perm x 1 g h v).val :=
  (RestrictedQuotient.perm_eq x 1 g h (agree he) v _).mp rfl

private theorem quotient_injective {g f : Equiv.Perm V}
    (hg : onTuple j g x = onTuple j h x) (hf : onTuple j f x = onTuple j h x)
    (he : RestrictedQuotient.perm x 1 g h = RestrictedQuotient.perm x 1 f h) :
    g = f := by
  ext v
  by_cases hv : v ∈ outside x
  · exact (perm_value hg ⟨v,hv⟩).trans (by rw [he]; exact (perm_value hf ⟨v,hv⟩).symm)
  · rw [mem_outside] at hv
    push Not at hv
    obtain ⟨i,rfl⟩ := hv
    exact (agree hg i).trans (agree hf i).symm

private theorem agreement_bound {g f : Equiv.Perm V}
    (hg : onTuple j g x = onTuple j h x) (hf : onTuple j f x = onTuple j h x) :
    (univ.filter (fun y => RestrictedQuotient.perm x 1 g h y =
      RestrictedQuotient.perm x 1 f h y)).card ≤ (RestrictedQuotient.agreements g f).card := by
  refine card_le_card_of_injOn Subtype.val (fun v hv => ?_) (fun _ _ _ _ he => Subtype.ext he)
  change v.val ∈ RestrictedQuotient.agreements g f
  rw [RestrictedQuotient.mem_agreements,perm_value hg v,perm_value hf v,(mem_filter.mp hv).2]

variable {S : Finset (Equiv.Perm V)} {W : ℕ}

private lemma anchor_atom (ha : Anchored (ballLaw S W) x h w)
    (hpos : 0 < (ballLaw S W).imageMass x (onTuple j h x))
    (b : Equiv.Perm ↥(outside x)) (hb : w.w b ≠ 0) :
    ∃ g ∈ ball S W, onTuple j g x = onTuple j h x ∧
      RestrictedQuotient.perm x 1 g h = b ∧
      w.w b * (ballLaw S W).imageMass x (onTuple j h x) = ((ball S W).card:ℝ)⁻¹ := by
  have he := ha (fun a => if b = a then 1 else 0)
  simp only [Prob.E,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte] at he
  obtain ⟨g,hg,hgx,hgb⟩ : ∃ g ∈ ball S W, onTuple j g x = onTuple j h x ∧
      RestrictedQuotient.perm x 1 g h = b := by
    by_contra! hnone
    apply (mul_ne_zero hb hpos.ne')
    rw [he]
    refine sum_eq_zero fun g _ => ?_
    by_cases hg : g ∈ ball S W
    · by_cases hgx : onTuple j g x = onTuple j h x
      · simp [hgx, (hnone g hg hgx).symm]
      · simp [hgx]
    · simp [ballLaw,hg]
  refine ⟨g,hg,hgx,hgb,?_⟩
  rw [he,sum_eq_single g]
  · simp [hgx,hgb,ballLaw,hg]
  · intro u _ hne
    by_cases hu : onTuple j u x = onTuple j h x
    · have hne' : b ≠ RestrictedQuotient.perm x 1 u h :=
        fun eq => hne (quotient_injective hu hgx (hgb.trans eq).symm)
      simp [hne']
    · simp [hu]
  · simp

theorem anchor_ball (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 100*j ≤ Fintype.card V)
    (hn' : 9 ≤ Fintype.card V) (hns : NoSmall S (2*W)) (hh : h ∈ ball S W)
    (ha : Anchored (ballLaw S W) x h w)
    (hm : 1 ≤ (4:ℝ)*Fintype.card (Tuple V j)*(ballLaw S W).imageMass x (onTuple j h x)) :
    Separated w ∧ ∀ b, w.w b * (ball S W).card ≤ 4*(Fintype.card (Tuple V j):ℝ) := by
  have hpos : 0 < (ballLaw S W).imageMass x (onTuple j h x) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hm) (by positivity)
  constructor
  · intro a b ha' hb' hab
    obtain ⟨g,hg,hgx,rfl,_⟩ := anchor_atom ha hpos a ha'
    obtain ⟨f,hf,hfx,rfl,_⟩ := anchor_atom ha hpos b hb'
    have hne : (⟨g,hg⟩ : ↥(ball S W)) ≠ ⟨f,hf⟩ := by
      intro he
      exact hab (congrArg (fun t => RestrictedQuotient.perm x 1 t h) (congrArg Subtype.val he))
    have hsmall : NoSmall S W :=
      fun a hm => hns a (ball_mono (by omega : 2*W ≤ 2*(2*W)) hm)
    have hbound := agreements_lt hs hsmall _ _ hne
    change 100 * (RestrictedQuotient.agreements g f).card < 49 * Fintype.card V at hbound
    have hcard := agreement_bound hgx hfx
    rw [Complement.card]
    omega
  · intro b
    by_cases hb : w.w b = 0
    · rw [hb,zero_mul]
      positivity
    obtain ⟨g,hg,_,_,hatom⟩ := anchor_atom ha hpos b hb
    have hcard : 0 < ((ball S W).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨h,hh⟩)
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [mul_right_comm,hatom,inv_mul_cancel₀ hcard.ne']
    exact hm

end Five

end

-- BoundaryTransfer.lean
section

/-! Two words sending a prefix to the same tuple compare its slice
with the same target slice. Return by the inverse of a representative
whose loss does not exceed the chosen bound. -/
namespace Five
open Finset LowDegree Law Complement Eleven InvariantEntries
variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

theorem quotient_loss (E : Finset (Tuple V (j+s))) (x : Tuple V j)
    (g h : Equiv.Perm V) (he : onTuple j g x = onTuple j h x) :
    changeSum (sectionAt E x) (RestrictedQuotient.perm x 1 g h) ≤ loss E x g + loss E x h := by
  let r := onTuple s (RestrictedQuotient.perm x 1 g h)
  have hag (i : Fin j) : g (x i) = h (x i) := congrArg (fun z : Tuple V j => z i) he
  have heq (z : Tuple ↥(outside x) s) :
      onTuple (j+s) g (complete x z) = onTuple (j+s) h (complete x (r z)) := by
    have hr := (RestrictedQuotient.action x 1 g h hag z (r z)).mp rfl
    rw [onTuple_one,onTuple_one] at hr
    obtain ⟨v,hv⟩ := move_outside x _ h rfl (r z)
    exact ((move_complete x _ z v g).mpr ⟨he,hr.trans hv.symm⟩).trans
      ((move_complete x _ (r z) v h).mpr ⟨rfl,hv.symm⟩).symm
  let f (z : Tuple ↥(outside x) s) :=
    |bit E (complete x z) - bit E (onTuple (j+s) h (complete x z))|
  have hl : (∑ z, f (r z)) = loss E x h := Equiv.sum_comp r f
  rw [← hl]
  unfold changeSum loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  simp only [bit_section]
  refine (abs_sub_le _ (bit E (onTuple (j+s) g (complete x z))) _).trans ?_
  apply add_le_add le_rfl
  rw [heq z,abs_sub_comm]

theorem return_fibre (E : Finset (Tuple V (j+s))) (x : Tuple V j)
    (p : Prob V) {b : ℝ} (hb : 0 < b) (hl : p.E (loss E x) ≤ b) :
    ∃ (h : Equiv.Perm V) (w : Prob ↥(outside x)), p.w h ≠ 0 ∧
      1 ≤ (4:ℝ)*Fintype.card (Tuple V j)*p.imageMass x (onTuple j h x) ∧
      Anchored p x h w ∧ boundary w (sectionAt E x) ≤ 4*b := by
  obtain ⟨h,hh,hm,hpos,hc,hpart⟩ := choose_image p x _ hb (loss_nn E x) hl
  obtain ⟨w,hw⟩ := anchor p x h hpos
  refine ⟨h,w,hh,hm,hw,?_⟩
  apply (mul_le_mul_iff_left₀ hpos).mp
  unfold boundary
  rw [hw]
  have hsum : part p x (onTuple j h x) (loss E x) +
      part p x (onTuple j h x) (fun _ => loss E x h) ≤ 4*b*p.imageMass x (onTuple j h x) := by
    rw [part_const]
    linarith only [hpart,mul_le_mul_of_nonneg_right hc hpos.le]
  refine le_trans ?_ hsum
  unfold part
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases he : onTuple j g x = onTuple j h x
  · simp only [he,↓reduceIte,← mul_add]
    exact mul_le_mul_of_nonneg_left (quotient_loss E x g h he) (p.nonneg g)
  · simp [he]

end Five


end

-- FiveRange.lean
section

/-! Bounds for the degree left after taking a prefix and for the
density of the seven-coordinate slice. -/

namespace Five
open Real

theorem sizes (n j N₀ : ℕ) (hN : max (2*N₀) ⌈Real.exp 100000000⌉₊ ≤ n)
    (hk : ((j+6:ℕ):ℝ) ≤ Real.log n ^ 3) :
    let N := n-j
    let L := Real.log n
    100000000 ≤ L ∧ 100*j ≤ n ∧ j+7 ≤ n ∧ N₀ ≤ N ∧
      (n:ℝ)^(-100:ℝ) ≤ 1/1000 ∧ 0 < (L^120)⁻¹ ∧ (L^120)⁻¹ ≤ 1/1000 ∧
      100*(L^120)⁻¹ ≤ (Real.log N)^(-50:ℝ) := by
  intro N L
  obtain ⟨hn₀,hn⟩ := max_le_iff.mp hN
  have he := Nat.ceil_le.mp hn
  have hn' : 0 < (n:ℝ) := (exp_pos _).trans_le he
  have hL : 100000000 ≤ L := (le_log_iff_exp_le hn').mpr he
  have hn₁ : (1000:ℝ) ≤ n := by linarith only [he,add_one_le_exp 100000000]
  have hn₂ : 1000 ≤ n := by exact_mod_cast hn₁
  have hn₃ : (1:ℝ) ≤ n := by linarith only [hn₁]
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hp : 0 < L := zero_lt_one.trans_le hL₁
  have hj : 100*j ≤ n := by
    have hl : 5*L^4 ≤ (n:ℝ) :=
      (Sixteen.threshold n hL).2.1.trans
        ((rpow_le_rpow_of_exponent_le hn₃ (by norm_num : (1:ℝ)/10000 ≤ 1)).trans_eq
          (rpow_one _))
    change ((j+6:ℕ):ℝ) ≤ L^3 at hk
    push_cast at hk
    have h₁ := mul_le_mul_of_nonneg_right (by linarith only [hL] : 20 ≤ L) (pow_pos hp 3).le
    exact_mod_cast (show 100*(j:ℝ) ≤ n by linarith only [h₁,hk,hl])
  have hNP : 1 < (N:ℝ) := by exact_mod_cast (by unfold N; omega : 1 < N)
  have hlog := log_pos hNP
  have hlog' : log N ≤ L :=
    log_le_log (zero_lt_one.trans hNP) (Nat.cast_le.mpr (Nat.sub_le n j))
  have h₁₂₀ : 1000 ≤ L^120 := calc
    _ ≤ L := by linarith only [hL]
    _ ≤ _ := by simpa using pow_le_pow_right₀ hL₁ (by decide : 1 ≤ 120)
  refine ⟨hL,hj,by omega,by unfold N; omega,?_,by positivity,?_,?_⟩
  · rw [rpow_neg hn'.le,show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,
      rpow_natCast,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    simpa using hn₁.trans (show (n:ℝ) ≤ (n:ℝ)^100 by
      simpa using pow_le_pow_right₀ hn₃ (by decide : 1 ≤ 100))
  · rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    simpa using h₁₂₀
  · rw [rpow_neg hlog.le,show (50:ℝ) = ((50:ℕ):ℝ) by norm_num,
      rpow_natCast,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    calc
      _ ≤ L * L^50 := mul_le_mul (by linarith only [hL])
        (pow_le_pow_left₀ hlog.le hlog' 50) (by positivity) hp.le
      _ = L^51 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hL₁ (by decide)

theorem slice_numbers (J K m B ε r : ℝ) (hJ : 0 < J) (hK : 0 < K)
    (hB : 2*K ≤ J*B) (hr : 0 < r) (hr' : r ≤ 1/1000) (he : ε ≤ 1/1000)
    (h : |J*m-K| ≤ 2*r*K+ε*K) :
    0 < m ∧ 100*m ≤ 51*B ∧ 2*r*K/J ≤ 10*r*m := by
  have herr : 2*r*K+ε*K ≤ (3/1000)*K := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr',he]) hK.le
  obtain ⟨hlo,hhi⟩ := abs_le.mp (h.trans herr)
  refine ⟨pos_of_mul_pos_right (by linarith only [hlo,hK] : 0 < J*m) hJ.le,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hJ).mp
    linarith only [hhi,hB,hK]
  · apply (div_le_iff₀ hJ).mpr
    have hbound : 2*K ≤ 10*(J*m) := by linarith only [hlo,hK]
    linarith only [mul_le_mul_of_nonneg_left hbound hr.le]

end Five


end

-- SliceChoice.lean
section

/-! We only need one prefix whose two losses are small. Bounding
their sum chooses this prefix without separate exceptional sets. -/
namespace Five
open Finset WordBall LowDegree Law Complement Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

def blend (p q : Prob V) : Prob V where
  w g := (p.w g + q.w g) / 2
  nonneg g := div_nonneg (add_nonneg (p.nonneg _) (q.nonneg _)) (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,q.total]; norm_num

lemma blend_support {S : Finset (Equiv.Perm V)} {p q : Prob V} {W : ℕ}
    (hp : p.Supported S W) (hq : q.Supported S W) : (blend p q).Supported S W := by
  intro g hg
  by_cases he : p.w g = 0
  · refine hq g (fun h => hg ?_)
    simp [blend,he,h]
  · exact hp g he

lemma blend_boundary (p q : Prob V) (E : Finset (Tuple V s)) :
    boundary p E + boundary q E = 2*boundary (blend p q) E := by
  unfold boundary Prob.E
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change p.w g * _ + q.w g * _ = 2*((p.w g+q.w g)/2 * _)
  ring

lemma loss_nonneg (p : Prob V) (E : Finset (Tuple V (j+s))) (x : Tuple V j) :
    0 ≤ p.E (loss E x) :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg _) (loss_nn E x g)

lemma boundary_nonneg (p : Prob V) (E : Finset (Tuple V s)) : 0 ≤ boundary p E :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (sum_nonneg fun _ _ => abs_nonneg _)

theorem choose_section (p q : Prob V) (E : Finset (Tuple V (j+s)))
    (hn : j+s ≤ Fintype.card V) (he : 0 < E.card)
    (hd : 2*E.card ≤ Fintype.card (Tuple V (j+s)))
    {r ε : ℝ} (hr : 0 < r) (hu : r ≤ 1/1000) (heps : ε ≤ 1/1000) (hc : Close p j ε)
    (hb : boundary (blend p q) E ≤ r*E.card) :
    ∃ x : Tuple V j, 0 < (sectionAt E x).card ∧
      100*(sectionAt E x).card ≤ 51*Fintype.card (Tuple ↥(outside x) s) ∧
      p.E (loss E x) ≤ 10*r*(sectionAt E x).card ∧
      q.E (loss E x) ≤ 10*r*(sectionAt E x).card := by
  let J : ℝ := Fintype.card (Tuple V j)
  let K : ℝ := E.card
  have hj : 0 < Fintype.card (Tuple V j) := by
    rw [label_card]
    exact Nat.descFactorial_pos.mpr (by omega)
  have hJ : 0 < J := Nat.cast_pos.mpr hj
  have hK : 0 < K := Nat.cast_pos.mpr he
  obtain ⟨x,hx⟩ := choose_below hj (fun x => p.E (loss E x) + q.E (loss E x))
    (c:=2*r*K/J) (by
      rw [sum_add_distrib,total_loss,total_loss,blend_boundary]
      change 2*boundary (blend p q) E ≤ J*(2*r*K/J)
      rw [mul_div_cancel₀ _ hJ.ne']
      unfold K
      linarith only [hb])
  have hb' : 2*K ≤ J*Fintype.card (Tuple ↥(outside x) s) := by
    rw [suffix_card]
    unfold K J
    rw [full_card] at hd
    exact_mod_cast hd
  have hp : p.E (loss E x) ≤ 2*r*K/J :=
    (le_add_of_nonneg_right (loss_nonneg q E x)).trans hx
  have hq : q.E (loss E x) ≤ 2*r*K/J :=
    (le_add_of_nonneg_left (loss_nonneg p E x)).trans hx
  have hc' := (relative_size p E x hc).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hp hJ.le) (ε*K))
  rw [mul_div_cancel₀ _ hJ.ne'] at hc'
  obtain ⟨hpos,hfrac,hcost⟩ := slice_numbers J K (sectionAt E x).card _ ε r
    hJ hK hb' hr hu heps hc'
  exact ⟨x,Nat.cast_pos.mp hpos,by exact_mod_cast hfrac,hp.trans hcost,hq.trans hcost⟩

end
end Five

end

-- FiveSize.lean
section

/-! The atom forced by the seven-point separation lemma is larger
than any atom obtained by conditioning the uniform ball law. -/
namespace Five
open Finset WordBall Law LowDegree Complement

theorem size_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W j C : ℕ) (x : Tuple V j)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hsmall : 100*j ≤ Fintype.card V)
    (ht : ((j+6:ℕ):ℝ)+((C+1:ℕ):ℝ)*Real.log (Fintype.card V) ≤ exponent S W)
    (t : ℝ)
    (ha : (Fintype.card ↥(outside x):ℝ)^(-(C:ℝ)*Real.log (Fintype.card ↥(outside x))) ≤ t)
    (hu : t*(ball S W).card ≤ 4*(Fintype.card (Tuple V j):ℝ)) : False := by
  let n := Fintype.card V
  let N := Fintype.card ↥(outside x)
  change 100000000 ≤ Real.log n at hL
  have hn : 1 < n := by
    by_contra! h
    have hle : (n:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) hle]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : 1 ≤ N := by
    change 100*j ≤ n at hsmall
    unfold N
    rw [Complement.card]
    change 1 ≤ n-j
    omega
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hNl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hle : Real.log N ≤ Real.log n :=
    Real.log_le_log hN' (Nat.cast_le.mpr (by unfold N n; rw [Complement.card]; exact Nat.sub_le _ _))
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNl hle 2)
    (Nat.cast_nonneg (α:=ℝ) C)
  change (N:ℝ)^(-(C:ℝ)*Real.log N) ≤ t at ha
  have hpos := Real.rpow_pos_of_pos hN' (-(C:ℝ)*Real.log N)
  have ht' : 0 < t := hpos.trans_le ha
  have hlo := Real.log_le_log hpos ha
  rw [Real.log_rpow hN'] at hlo
  have hb : 0 < ((ball S W).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem _ _⟩)
  have hj : Fintype.card (Tuple V j) ≤ n^j := by
    have h := Fintype.card_le_of_injective (fun z : Tuple V j => (z : Fin j → V))
      (fun _ _ he => Function.Embedding.ext (congrFun he))
    rwa [Fintype.card_fun,Fintype.card_fin] at h
  have hcast : (Fintype.card (Tuple V j):ℝ) ≤ (n:ℝ)^j := by exact_mod_cast hj
  have hhi := Real.log_le_log (mul_pos ht' hb)
    (hu.trans (mul_le_mul_of_nonneg_left hcast (by norm_num)))
  rw [Real.log_mul ht'.ne' hb.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hhi
  have hL' : 0 < Real.log n := by linarith only [hL]
  unfold exponent at ht
  have hball := (le_div_iff₀ hL').mp ht
  change (((j+6:ℕ):ℝ)+((C+1:ℕ):ℝ)*Real.log n)*Real.log n ≤ Real.log (ball S W).card at hball
  push_cast at hball
  linarith only [hlo,hsq,hhi,hball,hL,sq_nonneg (Real.log n),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end Five


end
