import Lax998107Proofs.PolyFramework
import Lax998107Proofs.DiameterBatch001
import Lax998107Proofs.DiameterBatch067
import Lax998107Proofs.DiameterBatch003

namespace Lax998107Proofs

-- PolyArrowIntegrate
section

/-! # Integrating a variable shared by at least two factors

Cauchy–Schwarz on two of the factors suffices. All remaining factors
are bounded pointwise by their respective counting norms.
-/
namespace PolyDiam.Arrow
open Finset Real Function
noncomputable section

variable {K V L : Type} [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

def box (A : Finset K) (z : K → V) : Finset (K → V) :=
  univ.filter (fun y => ∀ j, j ∉ A → y j = z j)

lemma box_mem {z y : K → V} {A : Finset K} :
    y ∈ box A z ↔ ∀ j, j ∉ A → y j = z j := by simp [box]

lemma box_empty (z : K → V) : box ∅ z = {z} := by
  ext y
  simp [box_mem,funext_iff]

lemma box_full (z : K → V) : box univ z = univ := by
  ext y
  simp [box_mem]

lemma box_update (A : Finset K) (z : K → V) (j : K) (hj : j ∈ A) (f : (K → V) → ℝ) :
    (∑ y ∈ box A z, f y) = ∑ y ∈ box (A.erase j) z, ∑ a, f (update y j a) := by
  let q (x : (K → V) × V) := f (update x.1 j x.2)
  rw [← sum_product _ _ q]
  refine sum_bij' (fun y _ => (update y j (z j),y j)) (fun x _ => update x.1 j x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_product.mpr ⟨box_mem.mpr ?_,mem_univ _⟩
    intro k hk
    by_cases h : k = j
    · subst k; simp
    exact (update_of_ne h _ _).trans
      (box_mem.mp hy k (fun he => hk (mem_erase.mpr ⟨h,he⟩)))
  · intro x hx
    refine box_mem.mpr ?_
    intro k hk
    have he : k ≠ j := fun h => hk (h.symm ▸ hj)
    exact (update_of_ne he _ _).trans
      (box_mem.mp (mem_product.mp hx).1 k (fun hm => hk (mem_erase.mp hm).2))
  · intro y _
    simp only [update_idem,update_eq_self]
  · rintro ⟨y,a⟩ h
    have ht := box_mem.mp (mem_product.mp h).1 j (notMem_erase _ _)
    change y j = z j at ht
    simp only [update_idem,update_self,← ht,update_eq_self]
  · intro y _
    simp only [q,update_idem,update_eq_self]

def reads (A : Finset K) (f : (K → V) → ℝ) : Prop :=
  ∀ y z, (∀ i ∈ A, y i = z i) → f y = f z

def reduceAt (j : K) (A : Finset K) (f : (K → V) → ℝ) (y : K → V) : ℝ :=
  if j ∈ A then √(∑ a, f (update y j a)^2) else f y

variable {A : Finset K} {f : (K → V) → ℝ}

omit [Fintype K] [DecidableEq V] in
lemma reads.reduce (hf : reads A f) (j : K) : reads (A.erase j) (reduceAt j A f) := by
  intro y z h
  unfold reduceAt
  by_cases hj : j ∈ A
  · rw [if_pos hj,if_pos hj]
    congr 1
    refine sum_congr rfl fun a _ => congrArg (fun x : ℝ => x^2) (hf _ _ ?_)
    intro k hk
    by_cases he : k = j
    · subst k; simp
    simp only [update_of_ne he,h k (mem_erase.mpr ⟨he,hk⟩)]
  · rw [if_neg hj,if_neg hj]
    rw [erase_eq_of_notMem hj] at h
    exact hf y z h

omit [Fintype K] [DecidableEq V] in
lemma reduce_nn (hn : ∀ y, 0 ≤ f y) (j : K) (y : K → V) :
    0 ≤ reduceAt j A f y := by
  unfold reduceAt
  split
  · exact sqrt_nonneg _
  · exact hn _

omit [Fintype K] [DecidableEq V] in
lemma reads.major (hf : reads A f) (j : K) (y : K → V) (a : V) :
    f (update y j a) ≤ reduceAt j A f y := by
  unfold reduceAt
  split
  · exact le_sqrt_of_sq_le (single_le_sum (f:=fun b => f (update y j b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ a))
  · rename_i hj
    exact le_of_eq (hf _ _ (fun k hk => update_of_ne (by rintro rfl; exact hj hk) _ _))

lemma reduce_energy (z : K → V) (j : K) :
    (∑ y ∈ box (A.erase j) z, reduceAt j A f y ^ 2) =
      ∑ y ∈ box A z, f y^2 := by
  by_cases hj : j ∈ A
  · rw [box_update A z j hj (fun y => f y^2)]
    refine sum_congr rfl fun y _ => ?_
    exact (congrArg (fun x : ℝ => x^2) (if_pos hj : reduceAt j A f y = _)).trans
      (sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  · simp only [reduceAt,hj,↓reduceIte,erase_eq_of_notMem hj]

omit [Fintype K] [DecidableEq V] in
lemma integrate (f : L → (K → V) → ℝ) (S : L → Finset K) (j : K)
    (a b : L) (hab : a ≠ b) (ha : j ∈ S a) (hb : j ∈ S b)
    (hf : ∀ i, reads (S i) (f i)) (hn : ∀ i y, 0 ≤ f i y) (y : K → V) :
    ∑ v, (∏ i, f i (update y j v)) ≤ ∏ i, reduceAt j (S i) (f i) y := by
  let T := (univ.erase a).erase b
  let g i := reduceAt j (S i) (f i) y
  let u i (v : V) := f i (update y j v)
  have hcs : (∑ v, u b v * u a v) ≤ g b * g a := by
    simp only [g,reduceAt,hb,ha,↓reduceIte]
    rw [← sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ (u b) (u a))
  have eq (F : L → ℝ) : (∏ i, F i) = (∏ i ∈ T, F i) * (F b * F a) := by
    rw [← mul_assoc,prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),
      prod_erase_mul _ _ (mem_univ a)]
  rw [eq g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcs
    (prod_nonneg fun i _ => reduce_nn (hn i) _ _))
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [eq (fun i => u i v)]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun i _ => hn i _) (fun i _ => (hf i).major j y v))
    (mul_nonneg (hn b _) (hn a _))

end
end PolyDiam.Arrow

end

-- PolyArrowCover
section

/-! # The counting norm inequality for overlapping rows

Each coordinate of the assignment must be used in at least two
different rows. No assumptions about the other intersections are needed.
-/
namespace PolyDiam.Arrow
open Finset Real Function
noncomputable section

variable {K V L I : Type} [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

theorem double_cover (z : K → V) (A : Finset K) (f : L → (K → V) → ℝ)
    (S : L → Finset K) (hs : ∀ i, S i ⊆ A)
    (hc : ∀ j ∈ A, ∃ a b, a ≠ b ∧ j ∈ S a ∧ j ∈ S b)
    (hf : ∀ i, reads (S i) (f i)) (hn : ∀ i y, 0 ≤ f i y)
    (he : ∀ i, (∑ y ∈ box (S i) z, f i y ^ 2) ≤ 1) :
    ∑ y ∈ box A z, (∏ i, f i y) ≤ 1 := by
  induction A using Finset.induction_on generalizing S f with
  | empty =>
    rw [box_empty,sum_singleton]
    refine prod_le_one (fun i _ => hn i _) (fun i _ => ?_)
    have h := he i
    rw [subset_empty.mp (hs i),box_empty,sum_singleton] at h
    exact (le_sqrt_of_sq_le h).trans_eq sqrt_one
  | @insert j A hj ih =>
    obtain ⟨a,b,hab,ha,hb⟩ := hc j (mem_insert_self _ _)
    let g i := reduceAt j (S i) (f i)
    let T i := (S i).erase j
    have hT (i) : T i ⊆ A := by
      intro k hk
      exact (mem_insert.mp (hs i (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
    have hA (k) (hk : k ∈ A) : ∃ a b, a ≠ b ∧ k ∈ T a ∧ k ∈ T b := by
      have hne : k ≠ j := by rintro rfl; contradiction
      obtain ⟨a,b,hab,ha,hb⟩ := hc _ (mem_insert_of_mem hk)
      exact ⟨a,b,hab,mem_erase.mpr ⟨hne,ha⟩,mem_erase.mpr ⟨hne,hb⟩⟩
    rw [box_update _ z j (mem_insert_self j A),erase_insert hj]
    exact (sum_le_sum (fun y _ => integrate f S j a b hab ha hb hf hn y)).trans
      (ih g T hT hA (fun i => (hf i).reduce _)
        (fun i => reduce_nn (hn i) _) (fun i => (reduce_energy z _).trans_le (he i)))

lemma transfer_le {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (p : α → β) (f : α → ℝ) (g : β → ℝ)
    (hp : ∀ x ∈ A, p x ∈ B) (hi : Set.InjOn p ↑A)
    (he : ∀ x ∈ A, f x = g (p x)) (hg : ∀ y, 0 ≤ g y) :
    ∑ x ∈ A, f x ≤ ∑ y ∈ B, g y := by
  have h : A.image p ⊆ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hp x hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hg y))
  rw [sum_image hi]
  exact (sum_congr rfl he).le

lemma row_norm (p : I → K) (u : (I → V) → ℝ) (z : K → V)
    (hu : (∑ x, u x ^ 2) ≤ 1) :
    (∑ y ∈ box (univ.image p) z, |u (y ∘ p)| ^ 2) ≤ 1 := by
  refine le_trans (transfer_le _ _ (fun y => y ∘ p) _ (fun x => u x ^ 2)
    (fun _ _ => mem_univ _) ?_ (fun _ _ => sq_abs _) (fun _ => sq_nonneg _)) hu
  intro y hy y' hy' he
  funext k
  by_cases h : k ∈ univ.image p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact congrFun he i
  exact (box_mem.mp hy k h).trans (box_mem.mp hy' k h).symm

def tensor (u : (I → V) → ℝ) (z : L × I → V) := ∏ i, u (fun j => z (i,j))

theorem tensor_cover (z : K → V) (e : L × I → K) (u : (I → V) → ℝ)
    (hu : (∑ x, u x ^ 2) ≤ 1)
    (hc : ∀ j ∈ univ.image e, ∃ a b, a ≠ b ∧
      j ∈ univ.image (fun i => e (a,i)) ∧ j ∈ univ.image (fun i => e (b,i))) :
    ∑ y ∈ box (univ.image e) z, |tensor u (y ∘ e)| ≤ 1 := by
  let p (i : L) (j : I) := e (i,j)
  let f i (y : K → V) := |u (y ∘ p i)|
  let S i := univ.image (p i)
  have hs (i) : S i ⊆ univ.image e := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  have hf (i) : reads (S i) (f i) := by
    intro y y' h
    have he : y ∘ p i = y' ∘ p i := funext fun j => h _ (mem_image_of_mem _ (mem_univ j))
    unfold f
    rw [he]
  simp only [tensor,Finset.abs_prod]
  exact double_cover z _ f S hs hc hf (fun _ _ => abs_nonneg _) (fun i => row_norm (p i) u z hu)

end
end PolyDiam.Arrow

end

-- PolyArrowPatterns
section

/-! # Exact equality patterns and the singleton cancellation

When a position carries a private label, omit all restrictions at
that position and use the zero sum. Only the patterns in which
this position reuses an existing label remain.
-/
namespace PolyDiam.Arrow
open Finset Function
open scoped Classical
noncomputable section

variable {K V W : Type}

def Same (x : K → V) (y : K → W) := ∀ a b, x a = x b ↔ y a = y b

lemma Same.symm {x : K → V} {y : K → W} (h : Same x y) : Same y x :=
  fun a b => (h a b).symm

lemma Same.trans {T : Type} {x : K → V} {y : K → W} {z : K → T}
    (h : Same x y) (h' : Same y z) : Same x z :=
  fun a b => (h a b).trans (h' a b)

def Apart (e : K → K) (j : K) := ∀ a, a ≠ j → e j ≠ e a

def Free (z : K → V) (e : K → K) (j : K) :=
  ∀ a b, a ≠ j → b ≠ j → (z a = z b ↔ e a = e b)

variable [DecidableEq K] {z : K → V} {e : K → K} {j t : K}

lemma Free.update_iff (a : V) : Free (update z j a) e j ↔ Free z e j := by
  unfold Free
  exact forall_congr' fun i => forall_congr' fun k =>
    forall_congr' fun hi => forall_congr' fun hk => by
      rw [update_of_ne hi,update_of_ne hk]

lemma merged_free (h : Same z (update e j t)) : Free z e j := by
  intro i k hi hk
  simpa only [update_of_ne hi,update_of_ne hk] using h i k

omit [DecidableEq K] in
lemma Free.exact_or_repeat (he : Apart e j) (h : Free z e j) (hn : ¬ Same z e) :
    ∃ i, i ≠ j ∧ z j = z i := by
  by_contra! hc
  apply hn
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b; simp
    simp only [hc _ hb,he _ hb]
  by_cases hb : b = j
  · subst b
    simp only [(hc _ ha).symm,(he _ ha).symm]
  exact h _ _ ha hb

lemma Free.merged (h : Free z e j) {i : K} (hi : i ≠ j) (hz : z j = z i) :
    Same z (update e j (e i)) := by
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b; simp
    rw [update_self,update_of_ne hb,hz]
    exact h _ _ hi hb
  by_cases hb : b = j
  · subst b
    rw [update_self,update_of_ne ha,hz]
    exact h _ _ ha hi
  rw [update_of_ne ha,update_of_ne hb]
  exact h _ _ ha hb

variable [Fintype K]

def remaining (e : K → K) (j : K) : Finset K := (univ.erase j).image e

lemma previous (ht : t ∈ remaining e j) : ∃ i, i ≠ j ∧ e i = t := by
  simpa [remaining] using ht

lemma remaining_missing (he : Apart e j) : e j ∉ remaining e j := by
  intro h
  obtain ⟨i,hi,hi'⟩ := previous h
  exact he i hi hi'.symm

lemma old_size (he : Apart e j) :
    (univ.image e).card = (remaining e j).card+1 := by
  have hh : univ.image e = insert (e j) (remaining e j) := by
    rw [remaining,← image_insert,insert_erase (mem_univ _)]
  rw [hh,card_insert_of_notMem (remaining_missing he)]

lemma new_image (ht : t ∈ remaining e j) :
    univ.image (update e j t) = remaining e j := by
  have hh : (univ.erase j).image (update e j t) = remaining e j :=
    image_congr fun i hi => update_of_ne (mem_erase.mp hi).1 _ _
  calc
    _ = (insert j (univ.erase j)).image (update e j t) := by rw [insert_erase (mem_univ _)]
    _ = _ := by rw [image_insert,hh,update_self,insert_eq_of_mem ht]

lemma merged_only (ht : t ∈ remaining e j) (hz : Same z (update e j t)) (hz' : Same z e) :
    t = e j := by
  obtain ⟨i,hi,rfl⟩ := previous ht
  apply (hz' i j).mp
  apply (hz i j).mpr
  rw [update_of_ne hi,update_self]

lemma merged_unique {t' : K} (ht : t ∈ remaining e j) (hz : Same z (update e j t))
    (hz' : Same z (update e j t')) : t = t' := by
  obtain ⟨i,hi,rfl⟩ := previous ht
  have h := (hz.symm.trans hz') i j
  rw [update_of_ne hi,update_self,update_of_ne hi,update_self] at h
  exact h.mp rfl

lemma split_private (he : Apart e j) (z : K → V) (b : ℝ) :
    (if Free z e j then b else 0) =
      (if Same z e then b else 0) +
        ∑ t ∈ remaining e j, if Same z (update e j t) then b else 0 := by
  by_cases hz : Same z e
  · have hf : Free z e j := fun i k _ _ => hz i k
    rw [if_pos hz,if_pos hf,sum_eq_zero,add_zero]
    intro t ht
    exact if_neg (fun h => remaining_missing he ((merged_only ht h hz) ▸ ht))
  rw [if_neg hz,zero_add]
  by_cases hf : Free z e j
  · obtain ⟨i,hi,hi'⟩ := hf.exact_or_repeat he hz
    have ht : e i ∈ remaining e j := mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ _⟩)
    have hx := hf.merged hi hi'
    rw [if_pos hf,sum_eq_single_of_mem _ ht,if_pos hx]
    intro t ht' hne
    exact if_neg (fun h => hne (merged_unique ht' h hx))
  rw [if_neg hf,sum_eq_zero]
  intro t _
  exact if_neg (fun h => hf (merged_free h))

variable [Fintype V] [DecidableEq V]

def piece (e : K → K) (f : (K → V) → ℝ) := ∑ z, if Same z e then f z else 0

lemma free_zero [Nonempty V] (j : K) (e : K → K) (f : (K → V) → ℝ)
    (hf : ∀ z, ∑ a, f (update z j a) = 0) :
    ∑ z, (if Free z e j then f z else 0) = 0 := by
  let y : K → V := fun _ => Classical.arbitrary V
  rw [← box_full y,box_update _ _ j (mem_univ _)]
  apply sum_eq_zero
  intro z _
  simp only [Free.update_iff]
  by_cases h : Free z e j
  · simp only [h,↓reduceIte,hf]
  simp only [h,↓reduceIte,sum_const_zero]

theorem piece_recurrence [Nonempty V] (he : Apart e j) (f : (K → V) → ℝ)
    (hf : ∀ z, ∑ a, f (update z j a) = 0) :
    piece e f = - ∑ t ∈ remaining e j, piece (update e j t) f := by
  have hz := free_zero j e f hf
  simp_rw [split_private he] at hz
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=remaining e j)] at hz
  exact eq_neg_of_add_eq_zero_left hz

end
end PolyDiam.Arrow

end

-- PolyArrowTensor
section

/-! # Harmonic tensor sums on one equality pattern

Successively merge private positions until each label occurs in two
or more rows. Dropping distinctness at that point is harmless, by
the counting norm inequality.
-/
namespace PolyDiam.Arrow
open Finset Function HarmonicFill
open scoped Classical
noncomputable section

variable {K V L I : Type} [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq V] in
lemma tensor_harmonic {u : (I → V) → ℝ} (hu : Harmonic u) :
    Harmonic (fun z : L × I → V => tensor u z) := by
  rintro ⟨a,j⟩ z
  have he (x : V) : tensor u (update z (a,j) x) =
      (∏ i ∈ univ.erase a, u (fun k => z (i,k))) * u (update (fun k => z (a,k)) j x) := by
    unfold tensor
    rw [← prod_erase_mul _ _ (mem_univ a)]
    congr 1
    · refine prod_congr rfl fun i hi => congrArg u (funext fun k => ?_)
      exact update_of_ne (fun h => (mem_erase.mp hi).1 (congrArg Prod.fst h)) _ _
    · refine congrArg u (funext fun k => ?_)
      by_cases hk : k = j
      · subst k; simp
      simp [hk]
  simp_rw [he]
  rw [← mul_sum,hu j,mul_zero]

lemma extend_pattern [Nonempty K] (e : K → K) (z y : K → V) (hz : Same z e) :
    ∃ b ∈ box (univ.image e) y, b ∘ e = z := by
  let b (i : K) := if i ∈ univ.image e then z (invFun e i) else y i
  refine ⟨b,box_mem.mpr (fun j hj => if_neg hj),?_⟩
  funext j
  change b (e j) = z j
  rw [show b (e j) = z (invFun e (e j)) from if_pos (mem_image_of_mem e (mem_univ j))]
  exact (hz _ _).mpr (invFun_eq ⟨j,rfl⟩)

lemma abs_piece [Nonempty K] (e : K → K) (f : (K → V) → ℝ) (y : K → V) :
    |piece e f| ≤ ∑ b ∈ box (univ.image e) y, |f (b ∘ e)| := by
  let A := univ.filter (fun z : K → V => Same z e)
  have h (z : K → V) : ∃ b, z ∈ A → b ∈ box (univ.image e) y ∧ b ∘ e = z := by
    by_cases hz : z ∈ A
    · obtain ⟨b,hb,hb'⟩ := extend_pattern e z y (mem_filter.mp hz).2
      exact ⟨b,fun _ => ⟨hb,hb'⟩⟩
    exact ⟨y,fun he => (hz he).elim⟩
  choose b hb using h
  rw [piece,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans
    (transfer_le A _ b _ _ (fun z hz => (hb z hz).1) ?_ ?_ (fun _ => abs_nonneg _))
  · intro z hz z' hz' he
    exact (hb z hz).2.symm.trans ((congrArg (fun x => x ∘ e) he).trans (hb z' hz').2)
  · intro z hz
    rw [(hb z hz).2]

omit [Fintype L] [DecidableEq V] [Fintype V] [DecidableEq L] [Fintype I] [DecidableEq I] in
lemma repeated_row {e : L × I → L × I} (a : L)
    (ha : ¬ Injective (fun i => e (a,i))) {u : (I → V) → ℝ}
    (hu : ∀ x, ¬ Injective x → u x = 0) (z : L × I → V) :
    u (fun i => (z ∘ e) (a,i)) = 0 := by
  apply hu
  exact fun h => ha fun _ _ hij => h (congrArg z hij)

omit [Fintype V] [DecidableEq V] in
lemma covered_labels {e : L × I → L × I} (he : ∀ j, ¬ Apart e j)
    (hi : ∀ a, Injective (fun i => e (a,i))) :
    ∀ j ∈ univ.image e, ∃ a b, a ≠ b ∧
      j ∈ univ.image (fun i => e (a,i)) ∧ j ∈ univ.image (fun i => e (b,i)) := by
  intro j hj
  obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hj
  have h := he (a,i)
  unfold Apart at h
  push Not at h
  obtain ⟨⟨b,k⟩,hne,hk⟩ := h
  refine ⟨a,b,?_,mem_image_of_mem _ (mem_univ i),mem_image.mpr ⟨k,mem_univ _,hk.symm⟩⟩
  rintro rfl
  exact hne (congrArg (Prod.mk a) (hi a hk).symm)

theorem dense_pattern [Nonempty V] [Nonempty L] [Nonempty I]
    {e : L × I → L × I} (he : ∀ j, ¬ Apart e j)
    {u : (I → V) → ℝ} (hu : ∀ x, ¬ Injective x → u x = 0)
    (ht : (∑ x, u x ^ 2) ≤ 1) :
    |piece e (tensor u)| ≤ 1 := by
  let y : L × I → V := fun _ => Classical.arbitrary V
  refine (abs_piece e _ y).trans ?_
  by_cases hi : ∀ a, Injective (fun i => e (a,i))
  · exact tensor_cover y e u ht (covered_labels he hi)
  push Not at hi
  obtain ⟨a,ha⟩ := hi
  refine le_trans (le_of_eq (sum_eq_zero ?_)) zero_le_one
  intro z _
  rw [tensor,prod_eq_zero (mem_univ a) (repeated_row a ha hu z),abs_zero]

theorem pattern_bound [Nonempty V] [Nonempty L] [Nonempty I]
    {u : (I → V) → ℝ} (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1) (e : L × I → L × I) :
    |piece e (tensor u)| ≤ (Fintype.card (L × I) : ℝ)^(univ.image e).card := by
  let D := (Fintype.card (L × I):ℝ)
  have hd : 1 ≤ D := by unfold D; exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card (L × I))
  have main (m : ℕ) : ∀ e : L × I → L × I, (univ.image e).card = m →
      |piece e (tensor u)| ≤ D^m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro e he
      by_cases hy : ∀ j, ¬ Apart e j
      · exact (dense_pattern hy hu ht).trans (one_le_pow₀ hd)
      push Not at hy
      obtain ⟨j,hj⟩ := hy
      have hm := he.symm.trans (old_size hj)
      have h₁ : (remaining e j).card < m := by omega
      rw [piece_recurrence hj (tensor u) (tensor_harmonic hz j),abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans
        (sum_le_sum (fun t ht => ih _ h₁ _ (congrArg card (new_image ht)))) ?_)
      rw [sum_const,nsmul_eq_mul,hm,pow_succ']
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  exact main _ e rfl

end
end PolyDiam.Arrow

end

-- PolyArrowKernel
section

/-! # Invariant coefficients of the harmonic tensor

The orbit of a list is determined by its equality pattern. Give each
pattern a canonical map from positions to positions. The number of
maps is already a sufficient upper bound.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv HarmonicFill
open scoped Classical
noncomputable section
variable {K V L I : Type} [Nonempty K]

def key (z : K → V) (i : K) := Classical.epsilon fun j => z j = z i

lemma key_image (z : K → V) (i : K) : z (key z i) = z i :=
  Classical.epsilon_spec (p:=fun j => z j = z i) ⟨i,rfl⟩

lemma key_same (z : K → V) : Same z (key z) := by
  intro a b
  constructor
  · intro h; unfold key; rw [h]
  · intro h; exact (key_image z a).symm.trans ((congrArg z h).trans (key_image z b))

lemma same_key {z t : K → V} (h : Same z t) : key z = key t := by
  funext i
  unfold key
  exact congrArg Classical.epsilon (funext fun j => propext (h j i))

variable [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem Same.perm {z t : K → V} (h : Same z t) :
    ∃ g : Perm V, ∀ i, g (z i) = t i := by
  let S := Set.range z
  let p : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let q : S ↪ V := ⟨fun x => t (invFun z x.val), by
    intro a b he
    apply Subtype.ext
    exact (invFun_eq a.property).symm.trans
      (((h _ _).mpr he).trans (invFun_eq b.property))⟩
  obtain ⟨g,hg⟩ := ExtendTuples.extend p q
  refine ⟨g,fun i => (hg ⟨z i,⟨i,rfl⟩⟩).trans ?_⟩
  exact (h _ _).mp (invFun_eq ⟨i,rfl⟩)

variable [Fintype K] [DecidableEq K]

def orbitSum (e : K → K) (g : (K → V) → ℝ) :=
  ∑ z, if key z = e then g z else 0

omit [DecidableEq V] in
lemma stratify (g : (K → V) → ℝ) :
    ∑ z, g z = ∑ e, orbitSum e g := by
  unfold orbitSum
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]

omit [DecidableEq V] in
lemma orbit_value (f g : (K → V) → ℝ) (t : K → V)
    (hg : ∀ z t, Same z t → g z = g t) :
    orbitSum (key t) (fun z => f z*g z) = piece (key t) f * g t := by
  rw [orbitSum,piece,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : key z = key t
  · have hz := (show Same z (key t) from h ▸ key_same z)
    rw [if_pos h,if_pos hz,hg z t (hz.trans (key_same t).symm)]
  have hh : ¬ Same z (key t) := fun he => h (same_key (he.trans (key_same t).symm))
  rw [if_neg h,if_neg hh,zero_mul]

omit [DecidableEq V] in
lemma invariant_sum {B F : ℝ} (hb : 0 ≤ B) (hf : 0 ≤ F)
    (f g : (K → V) → ℝ)
    (h₁ : ∀ e, |piece e f| ≤ F) (hg : ∀ z t, Same z t → g z = g t)
    (h₂ : ∀ z, |g z| ≤ B) :
    |∑ z, f z * g z| ≤ (Fintype.card K:ℝ)^Fintype.card K * (F * B) := by
  rw [stratify]
  have h (e : K → K) : |orbitSum e (fun z => f z * g z)| ≤ F*B := by
    by_cases hx : ∃ z : K → V, key z = e
    · obtain ⟨z,rfl⟩ := hx
      rw [orbit_value f g z hg,abs_mul]
      exact mul_le_mul (h₁ _) (h₂ z) (abs_nonneg _) hf
    push Not at hx
    simp only [orbitSum,hx,↓reduceIte,sum_const_zero,abs_zero]
    exact mul_nonneg hf hb
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => h e).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]

variable [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

theorem tensor_estimate [Nonempty V] [Nonempty L] [Nonempty I]
    {B : ℝ} (hb : 0 ≤ B) {u : (I → V) → ℝ}
    (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (g : (L × I → V) → ℝ)
    (hg : ∀ z t, Same z t → g z = g t) (hB : ∀ z, |g z| ≤ B) :
    |∑ z, tensor u z * g z| ≤
      (Fintype.card (L × I):ℝ)^(2 * Fintype.card (L × I)) * B := by
  have h₀ : (1:ℝ) ≤ Fintype.card (L × I) := by
    exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card (L × I))
  rw [two_mul,pow_add,mul_assoc]
  exact invariant_sum hb (by positivity) _ _ (fun e => (pattern_bound hu hz ht e).trans
    (pow_le_pow_right₀ h₀ (card_le_univ _))) hg hB

end
end PolyDiam.Arrow

end

-- PolyArrowEdges
section

/-! # Collections of disjoint arrows

A partial injection is a relation with at most one successor and
one predecessor per label. Given two injective lists, we can always
extract a third of their arrows with no shared endpoint.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section
variable {V I : Type}

structure Partial (w : V → V → Prop) : Prop where
  next : ∀ {x y z}, w x y → w x z → y = z
  prev : ∀ {x y z}, w x z → w y z → x = y

def Meets (w : V → V → Prop) (x y : I → V) (p : Perm V) :=
  ∀ i, w (p (x i)) (p (y i))

def event (P : Prop) : ℝ := if P then 1 else 0

lemma event_yes {P : Prop} (h : P) : event P = 1 := if_pos h
lemma event_no {P : Prop} (h : ¬ P) : event P = 0 := if_neg h
lemma event_nn (P : Prop) : 0 ≤ event P := by unfold event; split <;> norm_num
lemma event_one (P : Prop) : event P ≤ 1 := by unfold event; split <;> norm_num
lemma event_mono {P Q : Prop} (h : P → Q) : event P ≤ event Q := by
  by_cases hp : P
  · rw [event_yes hp,event_yes (h hp)]
  rw [event_no hp]; exact event_nn _

lemma event_count {T : Type} (S : Finset T) (P : T → Prop) [DecidablePred P] :
    (∑ i ∈ S, event (P i)) = (S.filter P).card := by
  calc
    _ = ∑ i ∈ S, if P i then (1:ℝ) else 0 :=
      sum_congr rfl fun _ _ => by unfold event; split <;> simp_all
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

def Separated (x y : I → V) (D : Finset I) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → x a ≠ y b

lemma Separated.mono {x y : I → V} {D T : Finset I} (h : Separated x y D)
    (hs : T ⊆ D) : Separated x y T :=
  fun a ha b hb hab => h a (hs ha) b (hs hb) hab

variable [DecidableEq I] [DecidableEq V] {x y : I → V}

omit [DecidableEq I] in
lemma fibre_at_most_one (hx : Injective x) (D : Finset I) (v : V) :
    (D.filter fun a => x a = v).card ≤ 1 := by
  refine card_le_one.mpr ?_
  exact fun _ hi _ hj => hx ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem extract_edges (hx : Injective x) (hy : Injective y) (D : Finset I) :
    ∃ T ⊆ D, Separated x y T ∧ D.card ≤ 3*T.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases he : D.Nonempty
    · obtain ⟨a,ha⟩ := he
      let T := D.filter fun b => b ≠ a ∧ x b ≠ y a ∧ y b ≠ x a
      have hn : a ∉ T := by simp [T]
      have ht : T ⊆ D := filter_subset _ _
      obtain ⟨U,hu,hs,hc⟩ := ih _ ((ssubset_iff_of_subset ht).mpr ⟨a,ha,hn⟩)
      refine ⟨insert a U,insert_subset ha (hu.trans ht),?_,?_⟩
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl|hi'
        · rcases mem_insert.mp hj with rfl|hj'
          · exact (hij rfl).elim
          exact ((mem_filter.mp (hu hj')).2.2.2).symm
        rcases mem_insert.mp hj with rfl|hj'
        · exact (mem_filter.mp (hu hi')).2.2.1
        exact hs _ hi' _ hj' hij
      · let F := D.filter fun b => x b = y a
        let G := D.filter fun b => y b = x a
        have hF : F.card ≤ 1 := fibre_at_most_one hx _ _
        have hG : G.card ≤ 1 := fibre_at_most_one hy _ _
        have hsub : D ⊆ T ∪ (F ∪ G) ∪ {a} := by
          intro b hb
          by_cases h : b = a
          · exact mem_union_right _ (mem_singleton.mpr h)
          refine mem_union_left _ ?_
          by_cases h₁ : x b = y a
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hb,h₁⟩))
          by_cases h₂ : y b = x a
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hb,h₂⟩))
          exact mem_union_left _ (mem_filter.mpr ⟨hb,h,h₁,h₂⟩)
        have hh := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_singleton] at hh
        have h₁ := card_union_le T (F ∪ G)
        have h₂ := card_union_le F G
        rw [card_insert_of_notMem (fun h => hn (hu h))]
        omega
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,Subset.rfl,by simp [Separated],by simp⟩

variable [Fintype V]

def fixedSet (w : V → V → Prop) := univ.filter fun v => w v v
def remote (x y : I → V) (D : Finset I) := (D.image x ∪ D.image y)ᶜ
def Holds (w : V → V → Prop) (x y : I → V) (D : Finset I) (p : Perm V) :=
  ∀ i ∈ D, w (p (x i)) (p (y i))

omit [DecidableEq I] in
lemma remote_card (x y : I → V) (D : Finset I) :
    Fintype.card V ≤ (remote x y D).card + 2*D.card := by
  have h := (card_union_le (D.image x) (D.image y)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [remote,card_compl]
  omega

omit [DecidableEq I] in
lemma remote_away {D : Finset I} {v : V} (hv : v ∈ remote x y D) {i : I} (hi : i ∈ D) :
    x i ≠ v ∧ y i ≠ v := by
  have hh := mem_compl.mp hv
  exact ⟨fun h => hh (mem_union_left _ (mem_image.mpr ⟨i,hi,h⟩)),
    fun h => hh (mem_union_right _ (mem_image.mpr ⟨i,hi,h⟩))⟩

end
end PolyDiam.Arrow

end

-- PolyArrowSwitch
section

/-! # Counting arrows by transposing one endpoint

Swap the selected target with a point outside all the arrows. For
a nonloop there is at most one choice that works, and for a loop
there are at most as many choices as fixed labels. This replaces
a conditional sampling argument.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V]

def avg (f : Perm V → ℝ) := (Prob.unif V).E f

lemma avg_mono {f g : Perm V → ℝ} (h : ∀ p, f p ≤ g p) : avg f ≤ avg g :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) ((Prob.unif V).nonneg p)

lemma avg_const (a : ℝ) : avg (V:=V) (fun _ => a) = a := (Prob.unif V).E_const a

lemma avg_nn {f : Perm V → ℝ} (h : ∀ p, 0 ≤ f p) : 0 ≤ avg f :=
  (avg_const _).symm.le.trans (avg_mono h)

lemma avg_add (f g : Perm V → ℝ) :
    avg (fun p => f p + g p) = avg f + avg g := by
  simp only [avg,Prob.E,mul_add,sum_add_distrib]

lemma avg_mul (a : ℝ) (f : Perm V → ℝ) :
    avg (fun p => a * f p) = a * avg f := (Prob.unif V).E_mul a f

lemma avg_sum (s : Finset I) (f : I → Perm V → ℝ) :
    avg (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, avg (f i) := by
  simp only [avg,Prob.E,mul_sum]
  rw [sum_comm]

lemma avg_right (g : Perm V) (f : Perm V → ℝ) :
    avg (fun p => f (p*g)) = avg f :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

lemma avg_switch (s : Finset V) (a : V) (f : Perm V → ℝ) :
    avg (fun p => ∑ t ∈ s, f (p * swap a t)) = (s.card:ℝ) * avg f := by
  rw [avg_sum s (fun t p => f (p * swap a t))]
  simp only [avg_right,sum_const,nsmul_eq_mul]

variable {w : V → V → Prop} {x y : I → V} {D : Finset I} {i : I}
    {p : Perm V} {C : ℕ} [DecidableEq I]

lemma holds_erase (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) {t : V} (ht : t ∈ remote x y D)
    (h : Holds w x y D (p * swap (y i) t)) : Holds w x y (D.erase i) p := by
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  obtain ⟨ha,hb⟩ := remote_away ht hj'
  have he := h j hj'
  rw [Perm.mul_apply,Perm.mul_apply,swap_apply_of_ne_of_ne (hs j hj' i hi hne) ha,
    swap_apply_of_ne_of_ne (hy.ne hne) hb] at he
  exact he

omit [DecidableEq I] in
lemma count_switch (hw : Partial w) (hi : i ∈ D)
    (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) (p : Perm V) :
    ((remote x y D).filter (fun t => Holds w x y D (p * swap (y i) t))).card ≤ C := by
  split at hc
  · rename_i he
    refine le_trans (card_le_card_of_injOn p ?_ p.injective.injOn) hc
    intro t ht
    have ha := (mem_filter.mp ht).2 i hi
    rw [he,Perm.mul_apply,swap_apply_left] at ha
    exact mem_filter.mpr ⟨mem_univ _,ha⟩
  · rename_i he
    have h₁ (t : V) (ht : t ∈ remote x y D)
        (hh : Holds w x y D (p * swap (y i) t)) : w (p (x i)) (p t) := by
      have ha := hh i hi
      rw [Perm.mul_apply,Perm.mul_apply,
        swap_apply_of_ne_of_ne he (remote_away ht hi).1,swap_apply_left] at ha
      exact ha
    refine le_trans (card_le_one.mpr ?_) hc
    intro a ha b hb
    exact p.injective (hw.next (h₁ a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      (h₁ b (mem_filter.mp hb).1 (mem_filter.mp hb).2))

lemma switch_price (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C)
    (p : Perm V) :
    (∑ t ∈ remote x y D, event (Holds w x y D (p * swap (y i) t))) ≤
      C * event (Holds w x y (D.erase i) p) := by
  by_cases h : Holds w x y (D.erase i) p
  · rw [event_yes h,mul_one,event_count]
    exact Nat.cast_le.mpr (count_switch hw hi hc p)
  rw [event_no h,mul_zero,sum_eq_zero]
  exact fun t ht => event_no (fun h' => h (holds_erase hy hs hi ht h'))

def incidence (w : V → V → Prop) (x y : I → V) (D : Finset I) :=
  avg fun p => event (Holds w x y D p)

theorem remove_edge (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hi : i ∈ D) (hc : if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) :
    (remote x y D).card * incidence w x y D ≤
      C * incidence w x y (D.erase i) := by
  unfold incidence
  rw [← avg_switch _ (y i),← avg_mul]
  exact avg_mono (switch_price hw hy hs hi hc)

end
end PolyDiam.Arrow

end

-- PolyArrowProbability
section

/-! # Bounds for many loops and for many nonloop arrows

The input need only be one of the two lists in each copy of the
matrix coefficient. At least half of its positions are loops, or at
least a sixth give disjoint nonloop arrows.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {w : V → V → Prop} {x y : I → V} {D : Finset I} {n C : ℕ} {A B : ℝ}

omit [DecidableEq I] in
lemma remote_size (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V)
    (x y : I → V) (D : Finset I) :
    (n:ℝ) ≤ 4 * ((remote x y D).card:ℝ) := by
  have h := remote_card x y D
  have hc := card_le_univ D
  exact_mod_cast (show n ≤ 4 * (remote x y D).card by omega)

lemma incidence_bound (hw : Partial w) (hy : Injective y) (hs : Separated x y D)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hc : ∀ i ∈ D, if x i = y i then (fixedSet w).card ≤ C else 1 ≤ C) :
    incidence w x y D ≤ (4*(C:ℝ)/n)^D.card := by
  induction D using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    exact (avg_mono (fun _ => event_one _)).trans_eq (avg_const _)
  | insert i D hi ih =>
    have hsub : D ⊆ insert i D := subset_insert _ _
    have ha := remove_edge hw hy hs (mem_insert_self _ _) (hc i (mem_insert_self _ _))
    rw [erase_insert hi] at ha
    have hb := ih (hs.mono hsub) (fun j hj => hc j (hsub hj))
    have h₀ : 0 ≤ incidence w x y (insert i D) := avg_nn fun _ => event_nn _
    have ht := mul_le_mul_of_nonneg_right (remote_size hn x y (insert i D)) h₀
    have h : (n:ℝ)*incidence w x y (insert i D) ≤
        4 * ((C:ℝ) * (4*(C:ℝ)/n)^D.card) := by
      rw [mul_assoc] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left (ha.trans
        (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) (by norm_num))
    rw [card_insert_of_notMem hi,pow_succ',div_mul_eq_mul_div,le_div_iff₀ (by positivity),
      mul_comm _ (n:ℝ),mul_assoc 4]
    exact h

def Large (x y : I → V) :=
  Fintype.card I ≤ 2*(univ.filter (fun i => x i = y i)).card

def ManyLoops (w : V → V → Prop) (x : I → V) (p : Perm V) :=
  ∃ D : Finset I, Fintype.card I ≤ 2 * D.card ∧ Holds w x x D p

omit [Fintype V] [DecidableEq I] in
lemma Large.loops {p : Perm V} (h : Large x y) (hm : Meets w x y p) : ManyLoops w x p := by
  refine ⟨univ.filter (fun i => x i = y i),h,?_⟩
  intro i hi
  simpa only [(mem_filter.mp hi).2] using hm i

omit [Fintype V] [DecidableEq I] in
lemma Large.loops' {p : Perm V} (h : Large x y) (hm : Meets w x y p) : ManyLoops w y p := by
  refine ⟨univ.filter (fun i => x i = y i),h,?_⟩
  intro i hi
  simpa only [(mem_filter.mp hi).2] using hm i

theorem many_loops (hw : Partial w) (hx : Injective x)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (ha : 0 ≤ A) (hc : ∀ m : ℕ, Fintype.card I ≤ 2*m →
      (4*((fixedSet w).card:ℝ)/n)^m ≤ A) :
    avg (fun p => event (ManyLoops w x p)) ≤ 2^Fintype.card I * A := by
  let T := (univ : Finset I).powerset.filter (fun D => Fintype.card I ≤ 2*D.card)
  have hT : T.card ≤ 2^Fintype.card I := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_powerset,card_univ]
  have hp (p : Perm V) :
      event (ManyLoops w x p) ≤ ∑ D ∈ T, event (Holds w x x D p) := by
    by_cases h : ManyLoops w x p
    · rw [event_yes h]
      obtain ⟨D,hd,hh⟩ := h
      have h₁ : D ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hd⟩
      exact (event_yes hh).symm.le.trans (single_le_sum
        (f:=fun R => event (Holds w x x R p)) (fun _ _ => event_nn _) h₁)
    rw [event_no h]
    exact sum_nonneg fun _ _ => event_nn _
  refine (avg_mono hp).trans ?_
  rw [avg_sum T (fun D p => event (Holds w x x D p))]
  have ht (D : Finset I) (hd : D ∈ T) : incidence w x x D ≤ A := by
    have hs : Separated x x D := fun _ _ _ _ h => hx.ne h
    exact (incidence_bound hw hx hs hn hn' (fun _ _ => by simp)).trans
      (hc _ (mem_filter.mp hd).2)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) ha

theorem few_loops (hw : Partial w) (hx : Injective x) (hy : Injective y)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hc : ∀ m : ℕ, Fintype.card I ≤ 6*m → (4/(n:ℝ))^m ≤ B)
    (h : ¬ Large x y) :
    avg (fun p => event (Meets w x y p)) ≤ B := by
  let D := univ.filter fun i => ¬ x i = y i
  obtain ⟨T,ht,hs,hd⟩ := extract_edges hx hy D
  have hm : Fintype.card I ≤ 6*T.card := by
    have hh := card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
    rw [card_univ] at hh
    unfold Large at h
    unfold D at hd
    omega
  have ht' (i) (hi : i ∈ T) : if x i = y i then (fixedSet w).card ≤ 1 else 1 ≤ 1 := by
    rw [if_neg (mem_filter.mp (ht hi)).2]
  have hh := incidence_bound hw hy hs hn hn' ht'
  rw [Nat.cast_one,mul_one] at hh
  refine le_trans ?_ (hh.trans (hc _ hm))
  exact avg_mono (fun _ => event_mono (fun h i _ => h i))

end
end PolyDiam.Arrow

end

-- PolyArrowHeavy
section

/-! # The part with many loops

The matrix of any single partial injection has row and column sums
at most one. On the part with many loops, a row or column can be
used only if its list sees many fixed points of the conjugate.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law
open scoped Classical
noncomputable section

variable {V I T : Type} {w : V → V → Prop} {m : T → T → Prop}

lemma Partial.list (hw : Partial w) (p : Perm V) :
    Partial (fun x y : I → V => Meets w x y p) where
  next h h' := funext fun i => p.injective (hw.next (h i) (h' i))
  prev h h' := funext fun i => p.injective (hw.prev (h i) (h' i))

lemma Partial.sub (hm : Partial m) {q : T → T → Prop} (h : ∀ x y, q x y → m x y) :
    Partial q where
  next a b := hm.next (h _ _ a) (h _ _ b)
  prev a b := hm.prev (h _ _ a) (h _ _ b)

variable [Fintype T]

lemma sum_hits (A : T → Prop) (P : Prop) (h : ∀ a b, A a → A b → a = b) (hp : ∀ a, A a → P) :
    (∑ a, event (A a)) ≤ event P := by
  by_cases hh : P
  · rw [event_yes hh,event_count]
    have hu : (univ.filter A).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb => h _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact_mod_cast hu
  rw [event_no hh,sum_eq_zero]
  exact fun a _ => event_no (fun ha => hh (hp a ha))

theorem transport (hm : Partial m) (P : T → Prop) (hp : ∀ x y, m x y → P x ∧ P y)
    (u : T → ℝ) :
    |∑ x, ∑ y, u x * u y * event (m x y)| ≤ ∑ x, u x ^ 2 * event (P x) := by
  have ha : (∑ x, ∑ y, u x ^ 2 * event (m x y)) ≤ ∑ x, u x ^ 2 * event (P x) := by
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_hits _ _ (fun _ _ a b => hm.next a b) (fun y h => (hp x y h).1)) (sq_nonneg _)
  have hb : (∑ x, ∑ y, u y ^ 2 * event (m x y)) ≤ ∑ x, u x ^ 2 * event (P x) := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_hits _ _ (fun _ _ a b => hm.prev a b) (fun x h => (hp x y h).2)) (sq_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun y _ => (show |u x * u y * event (m x y)| ≤
      (u x^2 * event (m x y) + u y^2 * event (m x y))/2 from ?_))) ?_
  · rw [abs_mul,abs_of_nonneg (event_nn _),← add_mul,← div_mul_eq_mul_div,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (|u x|-|u y|),sq_abs (u x),sq_abs (u y)]) (event_nn _)
  · simp only [← sum_div,sum_add_distrib]
    linarith only [ha,hb]

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def coeff (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p)

def heavy (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p ∧ Large x y)

def light (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :=
  ∑ x, ∑ y, u x * u y * event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧ Injective y)

variable {u : (I → V) → ℝ}

lemma split_coeff (hu : ∀ x, ¬ Injective x → u x = 0) (w : V → V → Prop) (p : Perm V) :
    coeff w u p = heavy w u p + light w u p := by
  rw [coeff,heavy,light,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : Injective x
  · by_cases hy : Injective y
    · by_cases h : Large x y <;> simp [event,h,hx,hy]
    simp [hu y hy]
  simp [hu x hx]

omit [DecidableEq V] in
lemma coeff_le_one (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1) (p : Perm V) :
    |coeff w u p| ≤ 1 := by
  have h := transport (hw.list p) (fun _ => True) (fun _ _ _ => ⟨trivial,trivial⟩) u
  exact h.trans
    (show (∑ x, u x^2 * event True) ≤ 1 by simpa only [event_yes trivial,mul_one] using ht)

lemma heavy_price (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1) (p : Perm V) :
    heavy w u p * coeff w u p ≤ ∑ x, u x ^ 2 * event (ManyLoops w x p) := by
  have h : Partial (fun x y : I → V => Meets w x y p ∧ Large x y) :=
    (hw.list p).sub (fun _ _ h => h.1)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (coeff_le_one hw ht p)).trans
    (transport h _ (fun _ _ h => ⟨h.2.loops h.1,h.2.loops' h.1⟩) u)

theorem heavy_avg {A : ℝ} (hw : Partial w) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hu : ∀ x, ¬ Injective x → u x = 0) (ha : 0 ≤ A)
    (h : ∀ x : I → V, Injective x → avg (fun p => event (ManyLoops w x p)) ≤ A) :
    avg (fun p => heavy w u p * coeff w u p) ≤ A := by
  refine (avg_mono (heavy_price hw ht)).trans ?_
  rw [avg_sum _ (fun x p => u x ^ 2 * event (ManyLoops w x p))]
  refine le_trans ?_ (show (∑ x, u x ^ 2 * A) ≤ A from by
    rw [← sum_mul]; exact mul_le_of_le_one_left ha ht)
  refine sum_le_sum fun x _ => ?_
  rw [avg_mul]
  by_cases hx : Injective x
  · exact mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)
  simp only [hu _ hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,le_refl]

end
end PolyDiam.Arrow

end

-- PolyArrowLight
section

/-! # Expansion into four rows

The part having few loops on the first pair has small coefficients
on every equality pattern, regardless of what happens on the second
pair. The summation over assignments uses harmonic cancellation.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill
open scoped Classical
noncomputable section

variable {V I : Type}

abbrev Quad (I V : Type) := (Bool × Bool) × I → V

def line (z : Quad I V) (a b : Bool) (i : I) := z ((a,b),i)

def pack : (((I → V) × (I → V)) × ((I → V) × (I → V))) ≃ Quad I V where
  toFun x o := cond o.1.1 (cond o.1.2 (x.1.1 o.2) (x.1.2 o.2))
    (cond o.1.2 (x.2.1 o.2) (x.2.2 o.2))
  invFun z := ((line z true true,line z true false),(line z false true,line z false false))
  left_inv x := rfl
  right_inv z := by
    funext o
    rcases o with ⟨⟨_|_,_|_⟩,i⟩ <;> rfl

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {w : V → V → Prop} {u : (I → V) → ℝ}

def test (w : V → V → Prop) (p : Perm V) (x y : I → V) :=
  event (Meets w x y p ∧ ¬ Large x y ∧ Injective x ∧ Injective y)

def twice (w : V → V → Prop) (z : Quad I V) (p : Perm V) :=
  test w p (line z true true) (line z true false) *
    event (Meets w (line z false true) (line z false false) p)

theorem light_expand (w : V → V → Prop) (u : (I → V) → ℝ) (p : Perm V) :
    light w u p * coeff w u p = ∑ z : Quad I V, tensor u z * twice w z p := by
  rw [← pack.sum_comp]
  simp only [light,coeff,sum_mul]
  simp only [mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
  rw [tensor,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change u x * u y * test w p x y * (u v * u t * event (Meets w v t p)) =
    (u x * u y * (u v * u t)) * (test w p x y * event (Meets w v t p))
  ring

omit [Fintype V] [DecidableEq I] in
lemma large_comp (g : Perm V) (x y : I → V) : Large (g ∘ x) (g ∘ y) ↔ Large x y := by
  simp [Large]

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma inj_comp (g : Perm V) (x : I → V) : Injective (g ∘ x) ↔ Injective x :=
  ⟨fun h _ _ he => h (congrArg g he),g.injective.comp⟩

omit [Fintype V] [DecidableEq I] in
lemma twice_comp (w : V → V → Prop) (g : Perm V) (z : Quad I V) (p : Perm V) :
    twice w (g ∘ z) p = twice w z (p*g) := by
  have h (a b) : line (g ∘ z) a b = g ∘ line z a b := rfl
  simp only [twice,test,h,large_comp,inj_comp]
  rfl

omit [DecidableEq I] in
lemma same_avg [Nonempty I] (w : V → V → Prop) (z t : Quad I V) (h : Same z t) :
    avg (twice w z) = avg (twice w t) := by
  obtain ⟨g,hg⟩ := h.perm
  rw [show t = g ∘ z from (funext hg).symm,← avg_right g (twice w z)]
  exact congrArg avg (funext fun p => (twice_comp w g z p).symm)

omit [DecidableEq I] in
lemma avg_test_bound {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) (x y : I → V) :
    avg (fun p => test w p x y) ≤ B := by
  by_cases h : ¬ Large x y ∧ Injective x ∧ Injective y
  · exact (avg_mono (fun _ => event_mono (fun he => he.1))).trans (hf x y h.2.1 h.2.2 h.1)
  refine le_trans ?_ hb
  rw [← avg_const (V:=V) 0]
  exact avg_mono (fun _ => (event_no (fun he => h he.2)).le)

omit [DecidableEq I] in
lemma twice_bound {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) (z : Quad I V) :
    |avg (twice w z)| ≤ B := by
  have h₀ : 0 ≤ avg (twice w z) := avg_nn (fun _ => mul_nonneg (event_nn _) (event_nn _))
  rw [abs_of_nonneg h₀]
  refine le_trans ?_ (avg_test_bound hb hf (line z true true) (line z true false))
  exact avg_mono (fun _ => mul_le_of_le_one_right (event_nn _) (event_one _))

theorem light_avg [Nonempty V] [Nonempty I] {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, ¬ Injective x → u x = 0) (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hf : ∀ x y : I → V, Injective x → Injective y → ¬ Large x y →
      avg (fun p => event (Meets w x y p)) ≤ B) :
    avg (fun p => light w u p * coeff w u p) ≤
      (4*(Fintype.card I:ℝ))^(8 * Fintype.card I) * B := by
  simp_rw [light_expand]
  rw [avg_sum _ (fun z p => tensor u z * twice w z p)]
  simp_rw [avg_mul]
  have h := tensor_estimate hb hu hz ht _ (same_avg w) (twice_bound hb hf)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    show 2*(2*2*Fintype.card I) = 8*Fintype.card I by omega,Nat.cast_mul,
    show ((2*2:ℕ):ℝ) = 4 by norm_num] at h
  exact (le_abs_self _).trans h

end
end PolyDiam.Arrow

end

-- PolyArrowPrices
section

/-! # The two error terms for a partial injection

The loop error uses a power of n^(-τ). All costs depending on the
number of equality patterns are charged to the nonloop error.
-/
namespace PolyDiam.Arrow
open Real
noncomputable section

variable {n τ : ℝ} {s m : ℕ}

lemma four_le (hn : 0 < n) {a : ℝ} (h : 3 ≤ a * log n) : 4 ≤ n ^ a := by
  rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos hn _),log_rpow hn]
  exact (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)).trans (by linarith only [h])

lemma loop_rate (hn : 1 ≤ n) (hl : 100 ≤ τ * log n)
    {F : ℝ} (hf : F ≤ n^(1-τ)) :
    4*F/n ≤ n^(-τ/2) := by
  have hn' := zero_lt_one.trans_le hn
  have hc : 4 ≤ n ^ (τ/2) := four_le hn' (by linarith only [hl])
  rw [div_le_iff₀ hn']
  refine (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (rpow_nonneg hn'.le _)).trans_eq ?_
  rw [← rpow_add hn',show τ/2+(1-τ) = -τ/2+1 by ring,rpow_add hn',rpow_one]

lemma edge_rate (hn : 1 ≤ n) (hl : 10000 ≤ log n) :
    4/n ≤ n^(-(1:ℝ)/2) := by
  have h₀ := zero_lt_one.trans_le hn
  rw [div_le_iff₀ h₀]
  have hc : 4 ≤ n ^ (1/2:ℝ) := four_le h₀ (by linarith only [hl])
  exact hc.trans_eq (by rw [show (1:ℝ)/2 = -1/2+1 by ring,rpow_add h₀,rpow_one])

lemma loop_product (hn : 1 ≤ n) (ht : 0 < τ) (hl : 100 ≤ τ * log n)
    {F : ℝ} (hf : F ≤ n^(1-τ)) (hf' : 0 ≤ F) (hm : s ≤ 2*m) :
    (4*F/n)^m ≤ n^(-τ*(s:ℝ)/4) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : (s:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm
  refine (pow_le_pow_left₀ (by positivity) (loop_rate hn hl hf) m).trans ?_
  rw [← rpow_mul_natCast hn'.le]
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_le_mul_of_nonneg_left hm' ht.le])

lemma edge_product (hn : 1 ≤ n) (hl : 10000 ≤ log n) (hm : s ≤ 6*m) :
    (4/n)^m ≤ n^(-(s:ℝ)/12) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : (s:ℝ) ≤ 6*(m:ℝ) := by exact_mod_cast hm
  refine (pow_le_pow_left₀ (by positivity) (edge_rate hn hl) m).trans ?_
  rw [← rpow_mul_natCast hn'.le]
  exact rpow_le_rpow_of_exponent_le hn (by linarith only [hm'])

lemma loop_total (hn : 1 ≤ n) (ht : 0 < τ) (hl : 100 ≤ τ * log n) (s : ℕ) :
    2^s * n^(-τ*(s:ℝ)/4) ≤ n^(-τ*(s:ℝ)/16) := by
  have hn' := zero_lt_one.trans_le hn
  have hh : 2 ≤ n^(τ/8) := (by norm_num : (2:ℝ) ≤ 4).trans
    (four_le hn' (by linarith only [hl]))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh s)
    (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_mul_natCast hn'.le,← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) s)])

lemma tensor_total (hn : 1 ≤ n) (ht : τ ≤ 1) (hl : 10000 ≤ log n)
    (hs : (s:ℝ) ≤ n ^ ((1:ℝ)/10000)) :
    (4*(s:ℝ))^(8*s) * n^(-(s:ℝ)/12) ≤ n^(-τ*(s:ℝ)/16) := by
  have hn' := zero_lt_one.trans_le hn
  have hh : 4 ≤ n ^ ((9:ℝ)/10000) := four_le hn' (by linarith only [hl])
  have hx : 4*(s:ℝ) ≤ n ^ ((1:ℝ)/1000) := by
    refine (mul_le_mul hh hs (Nat.cast_nonneg _) (rpow_nonneg hn'.le _)).trans_eq ?_
    rw [← rpow_add hn']; norm_num
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx (8*s))
    (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_mul_natCast hn'.le,← rpow_add hn',Nat.cast_mul,Nat.cast_ofNat]
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) s),
      Nat.cast_nonneg (α:=ℝ) s])

lemma total_price (hn : 1 ≤ n) (ht : 0 < τ) (ht' : τ ≤ 1) (hl : 10000 ≤ log n)
    (hl' : 100 ≤ τ * log n) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ n ^ ((1:ℝ)/10000)) :
    2^s * n^(-τ*(s:ℝ)/4) + (4*(s:ℝ))^(8*s) * n^(-(s:ℝ)/12) ≤
      n^(-τ*(s:ℝ)/1000) := by
  have hn' := zero_lt_one.trans_le hn
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hh : 2 ≤ n^(τ*(s:ℝ)/32) := by
    refine (by norm_num : (2:ℝ) ≤ 4).trans (four_le hn' ?_)
    linarith only [hl',mul_le_mul_of_nonneg_left hs₁ (by linarith only [hl'] : 0 ≤ τ * log n)]
  refine (add_le_add (loop_total hn ht hl' s) (tensor_total hn ht' hl hs')).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hh (rpow_nonneg hn'.le _)).trans ?_
  rw [← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hn
    (by linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) s)])

end
end PolyDiam.Arrow

end

-- PolyArrowBound
section

/-! # The partial-injection estimate

This is the estimate of A21–22 for a real harmonic function on
ordered lists, extended by zero on repeated entries. No lower bound
on the number of arrows of the partial injection is used.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill Real
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {w : V → V → Prop} {u : (I → V) → ℝ} {n s : ℕ} {τ : ℝ}

theorem second_moment [Nonempty I] [Nonempty V]
    (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ∀ m : ℕ, Fintype.card I ≤ 2*m → (4*((fixedSet w).card:ℝ)/n)^m ≤ A)
    (hd : ∀ m : ℕ, Fintype.card I ≤ 6*m → (4/(n:ℝ))^m ≤ B) :
    avg (fun p => coeff w u p ^ 2) ≤
      2 ^ Fintype.card I * A + (4*(Fintype.card I:ℝ))^(8 * Fintype.card I) * B := by
  have he (p : Perm V) : coeff w u p ^ 2 =
      heavy w u p * coeff w u p + light w u p * coeff w u p := by
    rw [sq,← add_mul,← split_coeff hu]
  simp_rw [he]
  rw [avg_add]
  exact add_le_add (heavy_avg hw ht hu (by positivity)
    (fun _ hx => many_loops hw hx hn hn' ha hc))
    (light_avg hb hu hz ht (fun _ _ hx hy => few_loops hw hx hy hn hn' hd))

theorem partial_injection_raw (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hn : n + 8 * Fintype.card I ≤ 4 * Fintype.card V) (hn' : 0 < n)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log n) (hl' : 100 ≤ τ * log n)
    (hs : 1 ≤ Fintype.card I) (hs' : (Fintype.card I:ℝ) ≤ (n:ℝ)^((1:ℝ)/10000))
    (hf : ((fixedSet w).card:ℝ) ≤ (n:ℝ)^(1-τ)) :
    avg (fun p => coeff w u p ^ 2) ≤ (n:ℝ)^(-τ*(Fintype.card I:ℝ)/1000) := by
  let : Nonempty I := Fintype.card_pos_iff.mp hs
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine le_trans ?_ (total_price h₁ hτ hτ' hl hl' hs hs')
  exact second_moment hw hu hz ht hn hn' (by positivity) (by positivity)
    (fun _ h => loop_product h₁ hτ hl' hf (Nat.cast_nonneg _) h)
    (fun _ h => edge_product h₁ hl h)

theorem partial_injection {u : (Fin s → V) → ℝ} [DecidableRel w] (hw : Partial w)
    (hu : ∀ x, ¬ Injective x → u x = 0) (hz : Harmonic u) (ht : (∑ x, u x ^ 2) ≤ 1)
    (hn : n + 8*s ≤ 4*Fintype.card V) (hn' : 0 < n)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log n) (hl' : 100 ≤ τ * log n)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ (n:ℝ)^((1:ℝ)/10000))
    (hf : ((univ.filter fun v => w v v).card:ℝ) ≤ (n:ℝ)^(1-τ)) :
    (Prob.unif V).E (fun p => (∑ x, ∑ y,
      if ∀ i, w (p (x i)) (p (y i)) then u x*u y else 0)^2) ≤
        (n:ℝ)^(-τ*(s:ℝ)/1000) := by
  have he : fixedSet w = univ.filter (fun v => w v v) := by ext; simp [fixedSet]
  rw [← he] at hf
  have hh := partial_injection_raw hw hu hz ht (by rwa [Fintype.card_fin]) hn'
    hτ hτ' hl hl' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hf
  rw [Fintype.card_fin] at hh
  have eq (p : Perm V) : (∑ x, ∑ y, if ∀ i, w (p (x i)) (p (y i)) then u x*u y else 0) =
      coeff w u p := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : ∀ i, w (p (x i)) (p (y i)) <;> simp [event,Meets,h]
  simp_rw [eq]
  exact hh

end
end PolyDiam.Arrow

end

-- PolyArrowScale
section

/-! # The homogeneous estimate for an unnormalised row -/
namespace PolyDiam.Arrow
open Finset Function Equiv Law HarmonicFill Real ManyStep
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {n s : ℕ} {τ : ℝ}
    {w : V → V → Prop} {u : Row V s}

omit [DecidableEq V] in
lemma energy_scale (u : Row V s) (a : ℝ) :
    energy (fun x => a*u x) = a^2 * energy u := by
  simp only [energy,mul_pow,mul_sum]

omit [DecidableEq V] in
lemma coeff_scale (u : Row V s) (w : V → V → Prop) (p : Perm V) (a : ℝ) :
    coeff w (fun x => a*u x) p = a^2 * coeff w u p := by
  simp only [coeff,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
lemma entry_energy (u : Row V s) (x : Fin s → V) : u x ^ 2 ≤ energy u :=
  single_le_sum (f:=fun y => u y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)

theorem homogeneous {B : ℝ} (hz : Harmonic u) (hu : ∀ x, ¬ Injective x → u x = 0)
    (h : ∀ v : Row V s, Harmonic v → (∀ x, ¬ Injective x → v x = 0) →
      energy v ≤ 1 → avg (fun p => coeff w v p ^ 2) ≤ B) :
    avg (fun p => coeff w u p ^ 2) ≤ B * energy u ^ 2 := by
  by_cases ht : 0 < energy u
  · let a := (√(energy u))⁻¹
    let v : Row V s := fun x => a * u x
    have ha : a^2 = (energy u)⁻¹ := by unfold a; rw [inv_pow,sq_sqrt ht.le]
    have hv : Harmonic v := by
      intro j z
      simp only [v,← mul_sum,hz j,mul_zero]
    have hh (x : Fin s → V) (hx : ¬ Injective x) : v x = 0 := by
      unfold v; rw [hu x hx,mul_zero]
    have hv' : energy v = 1 := by
      unfold v
      rw [energy_scale,ha,inv_mul_cancel₀ ht.ne']
    have he := h v hv hh hv'.le
    simp only [v,coeff_scale,mul_pow,ha,avg_mul,inv_pow] at he
    rw [inv_mul_le_iff₀ (by positivity),mul_comm] at he
    exact he
  have hx : energy u = 0 := le_antisymm (le_of_not_gt ht)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have he (x) : u x = 0 := by
    have hh := (entry_energy u x).trans hx.le
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  simp [coeff,he,avg_const,hx]

theorem scaled_injection (hw : Partial w) (hu : ∀ x, ¬ Injective x → u x = 0)
    (hz : Harmonic u) (hn : n + 8*s ≤ 4*Fintype.card V) (hn' : 0 < n)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log n) (hl' : 100 ≤ τ * log n)
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ (n:ℝ)^((1:ℝ)/10000))
    (hf : ((fixedSet w).card:ℝ) ≤ (n:ℝ)^(1-τ)) :
    avg (fun p => coeff w u p ^ 2) ≤ (n:ℝ)^(-τ*(s:ℝ)/1000) * energy u ^ 2 := by
  refine homogeneous hz hu ?_
  intro v hv hv' ht
  have hh := partial_injection_raw hw hv' hv ht (by rwa [Fintype.card_fin]) hn'
    hτ hτ' hl hl' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hf
  rwa [Fintype.card_fin] at hh

end
end PolyDiam.Arrow

end

-- PolyArrowAmbient
section

/-! # An ambient permutation and a partially revealed prefix

The suffix relabelling is uniform on the complement of the prefix.
The comparison permutation may move prefix labels, so we keep
only the arrows whose two endpoints are in the required complement.
-/
namespace PolyDiam.Arrow
open Finset Function Equiv Law Real ManyStep LowDegree MatrixTransfer PrefixMixing
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}
  {P : Tuple V i} {u : Row V s} {τ : ℝ}

def arrows (P : Tuple V i) (g w : Perm V) (x y : ↥(Complement.outside P)) :=
  w (g x.val) = g y.val

lemma arrows_partial (P : Tuple V i) (g w : Perm V) : Partial (arrows P g w) where
  next a b := Subtype.ext (g.injective (a.symm.trans b))
  prev a b := Subtype.ext (g.injective (w.injective (a.trans b.symm)))

lemma arrows_fixed (P : Tuple V i) (g w : Perm V) :
    (fixedSet (arrows P g w)).card ≤ fixed w := by
  refine card_le_card_of_injOn (fun x : ↥(Complement.outside P) => g x.val) ?_
    (g.injective.comp Subtype.val_injective).injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

lemma restrict_sum (hu : harmonic prefixRow P u) (f : Row V s)
    (hf : ∀ z, u z = 0 → f z = 0) :
    (∑ z, f z) = ∑ z : Fin s → ↥(Complement.outside P), f (fun j => (z j).val) := by
  let lift (z : Fin s → ↥(Complement.outside P)) := fun j => (z j).val
  have hi : Injective lift := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  have he : (∑ z ∈ univ.image lift, f z) = ∑ z, f (lift z) := sum_image hi.injOn
  refine (sum_subset (subset_univ _) ?_).symm.trans he
  intro x _ hx
  apply hf
  apply hu.1
  intro h
  let y (j : Fin s) : ↥(Complement.outside P) := ⟨x j,Complement.mem_outside.mpr (h.2 j)⟩
  exact hx (mem_image.mpr ⟨y,mem_univ _,rfl⟩)

lemma restrict_energy (hu : harmonic prefixRow P u) :
    energy u = energy (Complement.restrict P u) :=
  restrict_sum hu (fun z => u z^2) (fun z hz => by rw [hz]; norm_num)

omit [Fintype V] [DecidableEq V] in
lemma arrow_entry (g w : Perm V) (x y : Fin s → V) :
    (∀ j, w (g (x j)) = g (y j)) ↔ postperm (Fin s) (g⁻¹ * w * g) x = y := by
  rw [funext_iff]
  exact forall_congr' fun j => (g.symm_apply_eq).symm

lemma ambient_coeff (hu : harmonic prefixRow P u) (g w : Perm V)
    (p : Perm ↥(Complement.outside P)) :
    corr u u ((g * Perm.ofSubtype p)⁻¹ * w * (g * Perm.ofSubtype p)) =
      coeff (arrows P g w) (Complement.restrict P u) p := by
  let a := g * Perm.ofSubtype p
  let d := a⁻¹ * w * a
  have he (x : Fin s → ↥(Complement.outside P)) (j : Fin s) :
      a (x j).val = g (p (x j)).val := by
    rw [show a = g * Perm.ofSubtype p from rfl,Perm.mul_apply,
      Perm.ofSubtype_apply_of_mem _ (x j).property]
  let lift (z : Fin s → ↥(Complement.outside P)) := fun j => (z j).val
  have hm (x y : Fin s → ↥(Complement.outside P)) :
      Meets (arrows P g w) x y p ↔ postperm (Fin s) d (lift x) = lift y := by
    rw [← arrow_entry a w]
    unfold lift
    simp only [he]
    rfl
  rw [corr,restrict_sum hu _ (fun z hz => by rw [hz,zero_mul]),coeff]
  refine sum_congr rfl fun x _ => ?_
  let f (y : Fin s → V) := u (lift x) * u y * event (postperm (Fin s) d (lift x) = y)
  have hh : (∑ y, f y) = u (lift x) * u (postperm (Fin s) d (lift x)) := by
    simp only [f,event,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  refine hh.symm.trans ((restrict_sum hu f (fun z hz => by simp [f,hz])).trans ?_)
  refine sum_congr rfl fun y _ => ?_
  rw [hm]
  rfl

theorem ambient (hu : harmonic prefixRow P u) (g w : Perm V)
    (hn : Fintype.card V + 8*s ≤ 4*(Fintype.card V-i)) (hn' : 0 < Fintype.card V)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 10000 ≤ log (Fintype.card V))
    (hl' : 100 ≤ τ * log (Fintype.card V))
    (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/10000))
    (hf : (fixed w:ℝ) ≤ (Fintype.card V:ℝ)^(1-τ)) :
    (Prob.unif ↥(Complement.outside P)).E (fun p =>
      corr u u ((g * Perm.ofSubtype p)⁻¹ * w * (g * Perm.ofSubtype p)) ^ 2) ≤
      (Fintype.card V:ℝ)^(-τ*(s:ℝ)/1000) * energy u ^ 2 := by
  have hv : ∀ x, ¬ Injective x → Complement.restrict P u x = 0 :=
    fun x hx => Classical.byContradiction fun h => hx (Complement.support hu x h)
  simp_rw [ambient_coeff hu]
  rw [restrict_energy hu]
  exact scaled_injection (arrows_partial P g w) hv (Complement.harmonic hu)
    (by rwa [Complement.card]) hn' hτ hτ' hl hl' hs hs'
    ((Nat.cast_le.mpr (arrows_fixed P g w)).trans hf)

end
end PolyDiam.Arrow

end
