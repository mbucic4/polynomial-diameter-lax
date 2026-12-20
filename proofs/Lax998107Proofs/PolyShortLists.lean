import Lax998107Proofs.PolyListScales

namespace Lax998107Proofs

-- PolyListRectangle
section

/-! # Counting small rectangles containing many marked edges -/
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    {p : Dist Ω} {G H : Ω → Perm V} {a : ℝ} {s : ℕ}

/-- Enumerate a small set using an injection into a fixed index type. -/
theorem cover_by_list {X : Type} [DecidableEq X] {B D : Finset X}
    (hd : D ⊆ B) {r : ℕ} (hr : D.card ≤ r) (hb : B.Nonempty) :
    ∃ f : Fin r → ↥B, D ⊆ univ.image (fun i => (f i).val) := by
  classical
  have : Nonempty ↥B := hb.coe_sort
  obtain ⟨e⟩ : Nonempty (↥D ↪ Fin r) := Function.Embedding.nonempty_of_card_le (by simpa)
  let g (d : ↥D) : ↥B := ⟨d.val,hd d.property⟩
  let f := Function.extend e g (fun _ => Classical.arbitrary ↥B)
  refine ⟨f,?_⟩
  intro x hx
  let z : ↥D := ⟨x,hx⟩
  refine mem_image.mpr ⟨e z,mem_univ _,?_⟩
  unfold f
  rw [e.injective.extend_apply]

theorem numbered {X : Type} {D : Finset X} {r : ℕ} (hr : r ≤ D.card) :
    ∃ e : Fin r → X, Function.Injective e ∧ ∀ i, e i ∈ D := by
  obtain ⟨e⟩ : Nonempty (Fin r ↪ ↥D) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

omit [Fintype V] [DecidableEq V] in
theorem PairSpread.all_in (hg : PairSpread p G H s a) (_ha : 0 ≤ a)
    {x : Fin s → V} (hx : Function.Injective x) (L R : Finset V) :
    p.mass (fun g => ∀ i, G g (x i) ∈ L ∧ H g (x i) ∈ R) ≤
      (L.card:ℝ)^s * (R.card:ℝ)^s * (a^s * a^s) := by
  classical
  let C := (Fin s → ↥L) × (Fin s → ↥R)
  let A := fun (z : C) g => (∀ i, G g (x i) = (z.1 i).val) ∧ (∀ i, H g (x i) = (z.2 i).val)
  have h (z : C) (_ : z ∈ univ) : p.mass (A z) ≤ a^s * a^s := by
    simpa only [Fintype.card_fin] using hg.both
      (by simp : Fintype.card (Fin s) ≤ s) (by simp : Fintype.card (Fin s) ≤ s)
      x (fun i => (z.1 i).val) x (fun i => (z.2 i).val) hx hx
  have he : (L.card:ℝ)^s * (R.card:ℝ)^s = (univ : Finset C).card := by
    simp [C]
  rw [he]
  refine p.cover_bound univ A ?_ h
  intro g he
  exact ⟨(fun i => ⟨_,(he i).1⟩,fun i => ⟨_,(he i).2⟩),mem_univ _,fun _ => rfl,fun _ => rfl⟩

omit [Fintype V] in
theorem PairSpread.rect (hg : PairSpread p G H s a) (ha : 0 ≤ a)
    (F L R : Finset V) :
    p.mass (fun g => s ≤ (F.filter fun z => G g z ∈ L ∧ H g z ∈ R).card) ≤
      (F.card:ℝ)^s * ((L.card:ℝ)^s * (R.card:ℝ)^s * (a^s * a^s)) := by
  classical
  let f := fun (z : Fin s → ↥F) g =>
    Function.Injective z ∧ ∀ i, G g (z i).val ∈ L ∧ H g (z i).val ∈ R
  have he : (F.card:ℝ)^s = (univ : Finset (Fin s → ↥F)).card := by
    simp
  rw [he]
  refine p.cover_bound univ f ?_ ?_
  · intro g hh
    obtain ⟨e,hi,hm⟩ := numbered hh
    exact ⟨fun i => ⟨_,(mem_filter.mp (hm i)).1⟩,mem_univ _,
      fun i j h => hi (congrArg Subtype.val h),fun i => (mem_filter.mp (hm i)).2⟩
  intro z _
  by_cases hz : Function.Injective z
  · exact (p.bound (fun u (hu : f z u) => hu.2)).trans (hg.all_in ha
      (x := fun i => (z i).val) (Subtype.val_injective.comp hz) L R)
  rw [p.zero (fun _ hu => hz hu.1)]
  positivity

namespace Bins
variable {h : Perm V} {t m : ℕ} (B : Bins h t m)

def vertices := B.centres.disjSum B.centres

def region (ι : V → V ⊕ V) (D : Finset (V ⊕ V)) :=
  (retained h t m).filter fun z => ι (B.pick z) ∈ D

def sparse (s : ℕ) (F : Finset V) (X Y : Perm V) : Prop :=
  ∀ D ⊆ B.vertices, D.card ≤ 2*s →
    (F.filter fun z => X z ∈ B.region Sum.inl D ∧ Y z ∈ B.region Sum.inr D).card < 4*s

theorem region_bound {ι : V → V ⊕ V} (hi : Function.Injective ι) (D : Finset (V ⊕ V)) :
    (B.region ι D).card ≤ D.card * (2*m) := by
  let U := B.centres.filter fun x => ι x ∈ D
  have hu : U.card ≤ D.card := card_le_card_of_injOn ι (fun _ h => (mem_filter.mp h).2) hi.injOn
  have hsub : B.region ι D ⊆ U.biUnion B.box := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨(B.assigned x hx).1,he⟩,B.in_box hx⟩
  have hh := sum_le_card_nsmul U (fun i => (B.box i).card) (2*m) (fun i _ => B.box_card i)
  rw [smul_eq_mul] at hh
  exact ((card_le_card hsub).trans card_biUnion_le).trans (hh.trans (Nat.mul_le_mul_right _ hu))

theorem vertices_bound (H : Scale (Fintype.card V) t m s) :
    B.vertices.card ≤ 40000*t := by
  rw [vertices,card_disjSum]
  have := B.size H
  omega

theorem density_bound (hp : PairSpread p G H (4*s) a) (ha : 0 ≤ a)
    (hs : 0 < s) (F : Finset V) :
    p.mass (fun u => ¬ B.sparse s F (G u) (H u)) ≤
      (B.vertices.card:ℝ)^(2*s) *
      ((F.card:ℝ)^(4*s)*(((4*s*m:ℝ)^(4*s))^2*(a^(4*s)*a^(4*s)))) := by
  classical
  let L := Fin (2*s) → ↥B.vertices
  let D (l : L) := univ.image fun i => (l i).val
  let f := fun (l : L) g => 4*s ≤ (F.filter fun z =>
    G g z ∈ B.region Sum.inl (D l) ∧ H g z ∈ B.region Sum.inr (D l)).card
  have he : (B.vertices.card:ℝ)^(2*s) = (univ : Finset L).card := by
    simp [L]
  rw [he]
  refine p.cover_bound univ f ?_ ?_
  · intro g hn
    unfold sparse at hn
    push Not at hn
    obtain ⟨Z,hZ,hs',hh⟩ := hn
    obtain ⟨z,hz⟩ := card_pos.mp ((Nat.mul_pos (by decide) hs).trans_le hh)
    have hmem := (mem_filter.mp (mem_filter.mp hz).2.1).2
    obtain ⟨l,hl⟩ := cover_by_list hZ hs' ⟨_,hZ hmem⟩
    refine ⟨l,mem_univ _,hh.trans (card_le_card ?_)⟩
    intro y hy
    obtain ⟨hy,hx,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,mem_filter.mpr ⟨(mem_filter.mp hx).1,hl (mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨(mem_filter.mp hy').1,hl (mem_filter.mp hy').2⟩⟩
  intro l _
  have hd : (D l).card ≤ 2*s := card_image_le.trans_eq (by simp)
  have hu {ι} (hi : Function.Injective ι) : ((B.region ι (D l)).card:ℝ) ≤ 4*s*m := by
    have hle := (B.region_bound hi (D l)).trans (Nat.mul_le_mul_right _ hd)
    exact_mod_cast (hle.trans_eq (by ring : 2*s*(2*m) = 4*s*m))
  refine (hp.rect ha F (B.region Sum.inl (D l)) (B.region Sum.inr (D l))).trans ?_
  rw [sq]
  have hl := hu Sum.inl_injective
  have hr := hu Sum.inr_injective
  gcongr

end Bins
end
end PolyDiam.Short

end

-- PolyListCollisionBounds
section

/-! # Counting factors for sparse rectangles, stars and paths -/
namespace PolyDiam.Short
open Real Finset Equiv
noncomputable section
variable {n t m s : ℕ}

theorem Scale.sparse_num (H : Scale n t m s) {c f : ℕ}
    (hc : c ≤ 40000*t) (hf : f = K*t) :
    (c:ℝ)^(2*s) * ((f:ℝ)^(4*s)*(((4*s*m:ℝ)^(4*s))^2 *
      ((4/(n:ℝ))^(4*s)*(4/(n:ℝ))^(4*s)))) ≤ 1/10 := by
  let u : ℝ := 4*s*m*(4/(n:ℝ))
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  have ht : (0:ℝ) < t := Nat.cast_pos.mpr H.bands
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : t*u ≤ (s:ℝ) := by
    have hh : 10000*((m:ℝ)*t) ≤ n := by exact_mod_cast H.small
    have hm : (16:ℝ)*(m*t) ≤ n := by linarith only [hh,show (0:ℝ) ≤ m*t by positivity]
    unfold u
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) s)]
  have hc' : (c:ℝ) ≤ 40000*t := by exact_mod_cast hc
  have hl : (n:ℝ) ≤ 2*(t:ℝ)^2 := by exact_mod_cast H.large
  have h₂ : (c:ℝ)^2 * (f:ℝ)^4 * u^8 ≤ 1/10 := by
    apply le_of_mul_le_mul_left _ (pow_pos ht 2)
    rw [hf,Nat.cast_mul]
    calc
      _ ≤ (t:ℝ)^2 * ((40000*t:ℝ)^2 * (K*t:ℝ)^4 * u^8) := by gcongr
      _ = 40000^2 * (K:ℝ)^4 * (t*u)^8 := by ring
      _ ≤ 40000^2 * (K:ℝ)^4 * (s:ℝ)^8 := by gcongr
      _ ≤ _ := by
        have he := H.power
        unfold K
        norm_num
        linarith only [he,hl,show (0:ℝ) ≤ (s:ℝ)^8 by positivity]
  have hs : 1 ≤ s := (by decide : 1 ≤ 10).trans H.path
  calc
    _ = ((c:ℝ)^2 * (f:ℝ)^4 * u^8)^s := by
      have idn (x y : ℝ) : (c:ℝ)^(2*s) * ((f:ℝ)^(4*s) * ((x^(4*s))^2 * (y^(4*s)*y^(4*s)))) =
          ((c:ℝ)^2 * (f:ℝ)^4 * (x*y)^8)^s := by
        simp only [pow_mul,mul_pow]
        ring
      exact idn _ _
    _ ≤ (1/10:ℝ)^s := pow_le_pow_left₀ (by positivity) h₂ s
    _ ≤ _ := by simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num) hs

theorem Scale.path_num (H : Scale n t m s) :
    (n:ℝ)^2 * (4*(n:ℝ)^3*t*m)^s * ((4/(n:ℝ))^(2*s)*(4/(n:ℝ))^(2*s)) ≤ 1/10 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  have h₁ : 4*(n:ℝ)^3*t*m*(4/(n:ℝ))^4 ≤ 1/4 := by
    have hh : 10000*((m:ℝ)*t) ≤ n := by exact_mod_cast H.small
    field_simp
    linarith only [hh,show (0:ℝ) ≤ m*t by positivity]
  have h₂ : (n:ℝ)^2 * (1/4:ℝ)^s ≤ 1/10 := by
    have hl : (2:ℝ) ≤ log n := le_trans
      (by linarith only [log_two_gt_d9] : (2:ℝ) ≤ 5*log 2) (by
        rw [← show ((5:ℕ):ℝ) = 5 by norm_num,← log_pow]
        exact log_le_log (by norm_num) ((by norm_num : (2:ℝ)^5 ≤ 1000).trans
          (by exact_mod_cast H.degree)))
    have hh : (log (1/4):ℝ) ≤ -1 := by
      rw [log_div (by norm_num) (by norm_num),log_one,
        show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith only [log_two_gt_d9]
    have h₃ : (log (1/10):ℝ) ≥ -4 := by
      rw [log_div (by norm_num) (by norm_num),log_one]
      have hg : log 10 ≤ log ((2:ℝ)^4) := log_le_log (by norm_num) (by norm_num)
      rw [log_pow] at hg
      norm_num at hg
      linarith only [hg,log_two_lt_d9]
    rw [← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity)
      (by positivity),log_pow,log_pow]
    push_cast
    linarith only [hl,H.enough,h₃,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s)]
  refine le_trans ?_ h₂
  rw [mul_assoc ((n:ℝ)^2),← pow_add,show 2*s+2*s = 4*s by omega, pow_mul _ 4,
    ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ s) (sq_nonneg _)

theorem Scale.star_num (H : Scale n t m s) :
    (n:ℝ)^2 * (2*m*n:ℝ)^10 * (4/(n:ℝ))^20 ≤ 1/10 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 1000).trans_le H.degree)
  let u : ℝ := 32*m/n
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : (t:ℝ)*u ≤ 1 := by
    have hh : 10000*((m:ℝ)*t) ≤ n := by exact_mod_cast H.small
    rw [show (t:ℝ)*u = 32*(m*t)/n by unfold u; ring, div_le_iff₀ hn]
    linarith only [hh,show (0:ℝ) ≤ m*t by positivity]
  have h₂ : (n:ℝ)*u^2 ≤ 2 := by
    have hl : (n:ℝ) ≤ 2*(t:ℝ)^2 := by exact_mod_cast H.large
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (by
      rw [mul_assoc,← mul_pow]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity) h₁))
  have h₃ : (1000:ℝ) ≤ n := by exact_mod_cast H.degree
  apply le_of_mul_le_mul_left _ (pow_pos hn 3)
  calc
    _ = ((n:ℝ)*u^2)^5 := by unfold u; field_simp; ring
    _ ≤ (2:ℝ)^5 := pow_le_pow_left₀ (by positivity) h₂ _
    _ ≤ (1000:ℝ)^3 * (1/10) := by norm_num
    _ ≤ _ := by gcongr

end
end PolyDiam.Short

end

-- PolyListNames
section

/-! # Names for marked points
A point in a known box costs at most 2m choices. The image of a point
in a known period class costs at most t choices. -/
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem name_exists (D : Finset V) {k : ℕ} (hp : 0 < k) :
    ∃ f : V → Fin k, D.card ≤ k → Set.InjOn f D := by
  classical
  by_cases he : D.card ≤ k
  swap
  · exact ⟨fun _ => ⟨0,hp⟩,fun h => False.elim (he h)⟩
  obtain ⟨e⟩ : Nonempty (↥D ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa)
  let f (x : V) := if hx : x ∈ D then e ⟨x,hx⟩ else (⟨0,hp⟩ : Fin k)
  refine ⟨f,fun _ x hx y hy h => ?_⟩
  have hx' : x ∈ D := hx
  have hy' : y ∈ D := hy
  simp only [f,hx',hy',↓reduceDIte] at h
  exact congrArg Subtype.val (e.injective h)

def label (D : Finset V) {k : ℕ} (hp : 0 < k) : V → Fin k :=
  Classical.choose (name_exists D hp)

def location (B : Bins h t m) (hm : 0 < m) (x : V) : Fin (2*m) :=
  label (B.box (B.pick x)) (Nat.mul_pos (by decide) hm) x

theorem location_inj (B : Bins h t m) (hm : 0 < m) {x y : V}
    (hx : x ∈ retained h t m) (hy : y ∈ retained h t m) (e : B.pick x = B.pick y)
    (he : location B hm x = location B hm y) : x = y := by
  unfold location at he
  rw [e] at he
  exact (Classical.choose_spec (name_exists (B.box (B.pick y)) (Nat.mul_pos (by decide : 0 < 2) hm))) (B.box_card _)
    (show x ∈ B.box (B.pick y) from e ▸ B.in_box hx) (B.in_box hy) he

def className (h : Perm V) (ht : 0 < t) (x y : V) : Fin t :=
  label (cyc h (period h x)) ht y

theorem className_inj (ht : 0 < t) {x : V} {a b : Perm V}
    (ha : a*h = h*a) (hb : b*h = h*b)
    (hx : x ∈ retained h t m)
    (he : className h ht x (a x) = className h ht x (b x)) : a x = b x := by
  have hu := (mem_filter.mp hx).2.2
  exact (Classical.choose_spec (name_exists (cyc h (period h x)) ht)) hu
    (mem_filter.mpr ⟨mem_univ _,period_under ha _⟩)
    (mem_filter.mpr ⟨mem_univ _,period_under hb _⟩) he

def arrowInputs (a b : Perm V) (x : Fin s → V) : Fin s ⊕ Fin s → V :=
  Sum.elim (fun i => a (x i)) (fun i => b (x i))

omit [Fintype V] [DecidableEq V] in
theorem arrowInputs_inj {a b : Perm V} {x : Fin s → V}
    (hx : Function.Injective x) (hd : ∀ i j, a (x i) ≠ b (x j)) :
    Function.Injective (arrowInputs a b x) := by
  intro i j e
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (hx (a.injective e))
    | inr j => exact False.elim (hd i j e)
  | inr i =>
    cases j with
    | inl j => exact False.elim (hd j i e.symm)
    | inr j => exact congrArg Sum.inr (hx (b.injective e))

namespace Bins
variable (B : Bins h t m)

theorem star_points {D : Finset V} (X : Perm V) (hs : 10*B.centres.card ≤ D.card)
    (hp : 0 < D.card) (hl : ∀ z ∈ D, X z ∈ retained h t m) :
    ∃ e : Fin 10 → V, Function.Injective e ∧ (∀ i, e i ∈ D) ∧
      ∀ i j, B.pick (X (e i)) = B.pick (X (e j)) := by
  let f := fun z => B.pick (X z)
  have he : ∑ _x ∈ B.centres, 10 ≤
      ∑ x ∈ B.centres, (D.filter fun z => f z = x).card := by
    rw [sum_const,smul_eq_mul,mul_comm,sum_card_fiberwise_eq_card_filter,
      filter_eq_self.mpr (fun z hz => (B.assigned _ (hl z hz)).1)]
    exact hs
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨u,_,hu⟩ := exists_le_of_sum_le ⟨f z,(B.assigned _ (hl z hz)).1⟩ he
  obtain ⟨e,hi,hm⟩ := numbered hu
  exact ⟨e,hi,fun i => (mem_filter.mp (hm i)).1,
    fun i j => (mem_filter.mp (hm i)).2.trans (mem_filter.mp (hm j)).2.symm⟩

end Bins
end
end PolyDiam.Short

end

-- PolyListStar
section

/-! # A certificate for one differing endpoint
The ten true connector values are recorded. The other ten are forced. -/
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {G : Ω → Perm V} {a b : Perm V}

structure Star (B : Bins h t m) (G : Ω → Perm V) (a b : Perm V) where
  draw : Ω
  alt : Perm V
  x : Fin 10 → V
  commute : alt*h = h*alt
  live : ∀ i, x i ∈ retained h t m
  same : ∀ i j, B.pick (x i) = B.pick (x j)
  adj : ∀ i, G draw (alt (x i)) = b (G draw (a (x i)))
  inj : Function.Injective x
  free : ∀ i j, a (x i) ≠ alt (x j)

def starEvent (B : Bins h t m) (G : Ω → Perm V) (a b : Perm V) (u : Ω) : Prop :=
  ∃ w : Star B G a b, w.draw = u

namespace Star

def name (hm : 0 < m) (w : Star B G a b) : (V × V) × (Fin 10 → Fin (2*m) × V) :=
  ((w.x 0,w.alt (w.x 0)),fun i => (location B hm (w.x i),G w.draw (a (w.x i))))

theorem decode {hm : 0 < m} {v w : Star B G a b} (e : name hm v = name hm w) :
    ∀ i, G v.draw (a (w.x i)) = G w.draw (a (w.x i)) ∧
      G v.draw (w.alt (w.x i)) = G w.draw (w.alt (w.x i)) := by
  intro i
  have h₀ : v.x 0 = w.x 0 := congrArg (fun z => z.1.1) e
  have ha : v.alt (v.x 0) = w.alt (w.x 0) := congrArg (fun z => z.1.2) e
  have hu : location B hm (v.x i) = location B hm (w.x i) := congrArg (fun z => (z.2 i).1) e
  have hx := location_inj B hm (v.live i) (w.live i)
    (by rw [v.same i 0,h₀,w.same 0 i]) hu
  rw [h₀] at ha
  have hy := B.extend v.commute w.commute (w.live 0) (w.live i) (w.same 0 i) ha
  have hh : G v.draw (a (v.x i)) = G w.draw (a (w.x i)) := congrArg (fun z => (z.2 i).2) e
  refine ⟨by rwa [hx] at hh,?_⟩
  rw [w.adj,← hy,← hh,← hx,v.adj]

variable [Fintype Ω] {p : Dist Ω}

theorem rare (H : Scale (Fintype.card V) t m s)
    (hg : Spread p G (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (starEvent B G a b) ≤ 1/10 := by
  let C := (V × V) × (Fin 10 → Fin (2*m) × V)
  let q : ℝ := 4/(Fintype.card V:ℝ)
  have hl : (Fintype.card C:ℝ) * q^20 ≤ 1/10 := by
    have he : (Fintype.card C:ℝ) =
        (Fintype.card V:ℝ)^2 * (2*m*Fintype.card V:ℝ)^10 := by simp [C,sq]
    rw [he]
    exact H.star_num
  refine le_trans (p.coded (fun w : Star B G a b => w.draw) (name H.bin)
    (fun _ h => h) (show 0 ≤ q^20 by positivity) ?_) hl
  intro w
  let x := arrowInputs a w.alt w.x
  let y := fun i => G w.draw (x i)
  have ht : Fintype.card (Fin 10 ⊕ Fin 10) = 20 := by simp
  have hu := hg (ht.le.trans (by have := H.path; omega)) x y (arrowInputs_inj w.inj w.free)
  rw [ht] at hu
  refine (p.bound ?_).trans hu
  rintro u ⟨v,rfl,e⟩ (i|i)
  · exact (decode e i).1
  exact (decode e i).2

end Star
end
end PolyDiam.Short

end

-- PolyListTravel
section

/-! # Static certificates for two differing endpoints
Each route edge records its outgoing point, the alternate image within
its period class and the incoming position within the preceding box.
The first incoming point and its alternate image are given separately.
No conditional probability for adaptive queries is needed. -/
namespace PolyDiam.Short
open Equiv Real Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {G H : Ω → Perm V} {a b c : Perm V}

structure Travel (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V) (a b c : Perm V) where
  draw : Ω
  left : Perm V
  right : Perm V
  x : Fin s → V
  y : Fin s → V
  dir : Fin s → Bool
  cl : left*h = h*left
  cr : right*h = h*right
  lx : ∀ i, x i ∈ retained h t m
  ly : ∀ i, y i ∈ retained h t m
  main : ∀ i, H draw (c (y i)) = b (G draw (a (x i)))
  alt : ∀ i, H draw (right (y i)) = G draw (left (x i))
  ix : Function.Injective x
  iy : Function.Injective y
  fx : ∀ i j, a (x i) ≠ left (x j)
  fy : ∀ i j, c (y i) ≠ right (y j)
  turn : ∀ i j : Fin s, i.val+1 = j.val → dir j = !(dir i)
  link : ∀ i j : Fin s, i.val+1 = j.val →
    Graph.back (B.pick (x i)) (B.pick (y i)) (dir i) =
    Graph.front (B.pick (x j)) (B.pick (y j)) (dir j)

def travelEvent (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V) (a b c : Perm V) (u : Ω) : Prop :=
  ∃ w : Travel B s G H a b c, w.draw = u

namespace Travel
variable (w : Travel B s G H a b c)

def entry (i : Fin s) := Graph.front (w.x i) (w.y i) (w.dir i)
def exitPt (i : Fin s) := Graph.back (w.x i) (w.y i) (w.dir i)
def enterMap (i : Fin s) := if w.dir i then w.left else w.right
def exitMap (i : Fin s) := if w.dir i then w.right else w.left

theorem entry_live (i : Fin s) : w.entry i ∈ retained h t m := by
  unfold entry Graph.front
  split
  · exact w.lx _
  exact w.ly _

theorem exit_live (i : Fin s) : w.exitPt i ∈ retained h t m := by
  unfold exitPt Graph.back
  split
  · exact w.ly _
  exact w.lx _

theorem exit_comm (i : Fin s) : w.exitMap i * h = h * w.exitMap i := by
  unfold exitMap
  split
  · exact w.cr
  exact w.cl

theorem join (i j : Fin s) (hij : i.val+1 = j.val) :
    B.pick (w.exitPt i) = B.pick (w.entry j) := by
  have he := w.link i j hij
  cases h₁ : w.dir i <;> cases h₂ : w.dir j <;>
    simpa only [exitPt,entry,Graph.back,Graph.front,h₁,h₂,Bool.false_eq_true,↓reduceIte] using he

theorem nextMap (i j : Fin s) (hij : i.val+1 = j.val) :
    w.enterMap j = w.exitMap i := by cases hi : w.dir i <;> simp [enterMap,exitMap,w.turn i j hij,hi]

abbrev Name (V : Type) (s t m : ℕ) :=
  (V × V) × (Fin s → Bool × V × V × V × Fin t × Fin (2*m))

def name (hs : 0 < s) (ht : 0 < t) (hm : 0 < m) (w : Travel B s G H a b c) : Name V s t m :=
  let i : Fin s := ⟨0,hs⟩
  ((w.entry i,w.enterMap i (w.entry i)),fun j => (w.dir j,G w.draw (a (w.x j)),
    G w.draw (w.left (w.x j)),w.exitPt j,className h ht (w.exitPt j) (w.exitMap j (w.exitPt j)),
    location B hm (w.entry j)))

variable {w} {v : Travel B s G H a b c} {hs : 0 < s} {ht : 0 < t} {hm : 0 < m}

theorem know_exit (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    v.exitPt i = w.exitPt i ∧
    v.exitMap i (v.exitPt i) = w.exitMap i (w.exitPt i) := by
  have he : v.exitPt i = w.exitPt i := congrArg (fun z => (z.2 i).2.2.2.1) e
  have hu : className h ht (v.exitPt i) (v.exitMap i (v.exitPt i)) =
      className h ht (w.exitPt i) (w.exitMap i (w.exitPt i)) :=
    congrArg (fun z => (z.2 i).2.2.2.2.1) e
  refine ⟨he,?_⟩
  rw [he] at hu ⊢
  exact className_inj ht (v.exit_comm i) (w.exit_comm i) (w.exit_live i) hu

theorem know_entry (e : name hs ht hm v = name hs ht hm w) (j : Fin s) :
    v.entry j = w.entry j ∧ v.enterMap j (v.entry j) = w.enterMap j (w.entry j) := by
  by_cases hj : j.val = 0
  · have hj' : j = ⟨0,hs⟩ := Fin.ext hj
    subst j
    exact ⟨congrArg (fun z => z.1.1) e,congrArg (fun z => z.1.2) e⟩
  let i : Fin s := ⟨j.val-1,by omega⟩
  have hij : i.val+1 = j.val := by unfold i; simp; omega
  obtain ⟨hx,hv⟩ := know_exit e i
  have hbox : B.pick (v.entry j) = B.pick (w.entry j) := by
    rw [← v.join i j hij,hx,w.join i j hij]
  have hloc : location B hm (v.entry j) = location B hm (w.entry j) :=
    congrArg (fun z => (z.2 j).2.2.2.2.2) e
  have he := location_inj B hm (v.entry_live j) (w.entry_live j) hbox hloc
  refine ⟨he,?_⟩
  rw [he,v.nextMap i j hij,w.nextMap i j hij]
  rw [hx] at hv
  exact B.extend (v.exit_comm i) (w.exit_comm i) (w.exit_live i) (w.entry_live j)
    (w.join i j hij) hv

theorem know_ends (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    v.x i = w.x i ∧ v.y i = w.y i ∧ v.left (v.x i) = w.left (w.x i) ∧
      v.right (v.y i) = w.right (w.y i) := by
  have hd : v.dir i = w.dir i := congrArg (fun z => (z.2 i).1) e
  have h₁ := know_entry e i
  have h₂ := know_exit e i
  cases hdir : w.dir i <;>
    simp only [entry,exitPt,enterMap,exitMap,Graph.front,Graph.back,hd,hdir,↓reduceIte] at h₁ h₂ <;>
    tauto

theorem decode (e : name hs ht hm v = name hs ht hm w) (i : Fin s) :
    G v.draw (a (w.x i)) = G w.draw (a (w.x i)) ∧
    G v.draw (w.left (w.x i)) = G w.draw (w.left (w.x i)) ∧
    H v.draw (c (w.y i)) = H w.draw (c (w.y i)) ∧
    H v.draw (w.right (w.y i)) = H w.draw (w.right (w.y i)) := by
  obtain ⟨hx,hy,hl,hr⟩ := know_ends e i
  have he : G v.draw (a (v.x i)) = G w.draw (a (w.x i)) := congrArg (fun z => (z.2 i).2.1) e
  have hf : G v.draw (v.left (v.x i)) = G w.draw (w.left (w.x i)) :=
    congrArg (fun z => (z.2 i).2.2.1) e
  exact ⟨by rwa [hx] at he,by rwa [hl] at hf,by rw [← hy,v.main,he,hy,w.main],
    by rw [← hr,v.alt,hf,hr,w.alt]⟩

theorem rare [Fintype Ω] {p : Dist Ω} (L : Scale (Fintype.card V) t m s)
    (hg : PairSpread p G H (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (travelEvent B s G H a b c) ≤ 1/10 := by
  let q : ℝ := 4/(Fintype.card V:ℝ)
  have hs : 0 < s := lt_of_lt_of_le (by decide) L.path
  have hl : (Fintype.card (Name V s t m):ℝ) * (q^(2*s)*q^(2*s)) ≤ 1/10 := by
    have he : (Fintype.card (Name V s t m):ℝ) =
        (Fintype.card V:ℝ)^2 * (4*(Fintype.card V:ℝ)^3*t*m)^s := by
      simp only [Name,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      apply congrArg₂ (· * ·)
      · ring
      exact congrArg (fun z : ℝ => z^s) (by ring)
    rw [he]
    exact L.path_num
  refine le_trans (p.coded (fun w : Travel B s G H a b c => w.draw) (name hs L.bands L.bin)
    (fun _ h => h) (show 0 ≤ q^(2*s)*q^(2*s) by positivity) ?_) hl
  intro w
  let x := arrowInputs a w.left w.x
  let y := arrowInputs c w.right w.y
  have ht : Fintype.card (Fin s ⊕ Fin s) = 2*s := by simp [two_mul]
  have he := hg.both (ht.le.trans (by omega)) (ht.le.trans (by omega))
    x (fun i => G w.draw (x i)) y (fun i => H w.draw (y i))
    (arrowInputs_inj w.ix w.fx) (arrowInputs_inj w.iy w.fy)
  rw [ht] at he
  refine (p.bound ?_).trans he
  rintro u ⟨v,rfl,e⟩
  constructor <;> rintro (i|i)
  · exact (decode e i).1
  · exact (decode e i).2.1
  · exact (decode e i).2.2.1
  · exact (decode e i).2.2.2

end Travel
end
end PolyDiam.Short

end

-- PolyListWitness
section

/-! # Extracting the collision certificate from a competing marking -/
namespace PolyDiam.Short
open Equiv Finset Real
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {X Y a a' b c c' : Perm V} {D F : Finset V}

structure Sound (B : Bins h t m) (s : ℕ) (F : Finset V) (X Y : Perm V) : Prop where
  first : B.stable F X
  second : B.stable F Y
  sparse : B.sparse s F X Y

theorem marked_path (L : Scale (Fintype.card V) t m s) (hf : F.card = K*t)
    (hg : Sound B s F X Y) (hd : Eligible h t m F X Y a a' c c' D) :
    ∃ (e : Fin s → V) (d : Fin s → Bool),
      Graph.Route D (fun z => B.pick (X z)) (fun z => B.pick (Y z)) e d := by
  have hcover (z) (hz : z ∈ D) :
      Sum.inl (B.pick (X z)) ∈ B.vertices ∧ Sum.inr (B.pick (Y z)) ∈ B.vertices :=
    ⟨inl_mem_disjSum.mpr (B.assigned _ (hd.left z hz)).1,
      inr_mem_disjSum.mpr (B.assigned _ (hd.right z hz)).1⟩
  have hcard : 4*s + 4*B.vertices.card ≤ D.card := by
    have hh := hd.size
    have hv := B.vertices_bound L
    have hs := L.spare
    unfold K at hf
    omega
  refine Graph.route hcover hcard ((by decide : 0 < 10).trans_le L.path) ?_
  intro U hU hcap
  apply lt_of_le_of_lt _ (hg.sparse U hU hcap)
  apply card_le_card
  intro z hz
  obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hd.sub hz,mem_filter.mpr ⟨hd.left z hz,hx⟩,
    mem_filter.mpr ⟨hd.right z hz,hy⟩⟩

def suspect (B : Bins h t m) (s : ℕ) (G H : Ω → Perm V)
    (a b c : Perm V) (u : Ω) : Prop :=
  starEvent B G a b u ∨ starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u

theorem detect (L : Scale (Fintype.card V) t m s) (hf : F.card = K*t)
    (hg : Sound B s F X Y) (hd : Eligible h t m F X Y a a' c c' D)
    (ha : a'*h = h*a') (hc : c'*h = h*c') (he : a ≠ a' ∨ c ≠ c')
    {G H : Ω → Perm V} {u : Ω}
    (hm : ∀ z ∈ F, H u (c (Y z)) = b (G u (a (X z))))
    (hw : ∀ z ∈ F, H u (c' (Y z)) = G u (a' (X z))) :
    suspect B s G H a b c u := by
  have hs : 10*B.centres.card ≤ D.card := by
    have hh := hd.size
    have hv := B.size L
    unfold K at hf
    omega
  have hp : 0 < D.card := by
    have hh := hd.size
    have hx : 0 < F.card := hf.symm ▸ Nat.mul_pos K_pos L.bands
    omega
  by_cases h₁ : c = c'
  · have he' := he.resolve_right (not_not.mpr h₁)
    obtain ⟨e,hi,hd',hbox⟩ := B.star_points X hs hp hd.left
    refine .inl ⟨⟨u,a',fun i => X (e i),ha,fun i => hd.left _ (hd' i),hbox,?_,
      X.injective.comp hi,fun i j => hd.first he' _ (hd' i) _ (hd' j)⟩,rfl⟩
    intro i
    have hx := hd.sub (hd' i)
    rw [← hw _ hx,← h₁,hm _ hx]
  by_cases h₂ : a = a'
  · obtain ⟨e,hi,hd',hbox⟩ := B.star_points Y hs hp hd.right
    refine .inr (.inl ⟨⟨u,c',fun i => Y (e i),hc,fun i => hd.right _ (hd' i),hbox,?_,
      Y.injective.comp hi,fun i j => hd.second h₁ _ (hd' i) _ (hd' j)⟩,rfl⟩)
    intro i
    have hx := hd.sub (hd' i)
    rw [hw _ hx,← h₂,hm _ hx]
    exact (b.symm_apply_apply _).symm
  obtain ⟨e,d,hpath⟩ := marked_path L hf hg hd
  refine .inr (.inr ⟨⟨u,a',c',fun i => X (e i),fun i => Y (e i),d,ha,hc,
    fun i => hd.left _ (hpath.edges i),fun i => hd.right _ (hpath.edges i),
    fun i => hm _ (hd.sub (hpath.edges i)),fun i => hw _ (hd.sub (hpath.edges i)),
    X.injective.comp hpath.injective,Y.injective.comp hpath.injective,
    fun i j => hd.first h₂ _ (hpath.edges i) _ (hpath.edges j),
    fun i j => hd.second h₁ _ (hpath.edges i) _ (hpath.edges j),
    hpath.turn,hpath.matchBox⟩,rfl⟩)

theorem sound_failure [Fintype Ω] {p : Dist Ω} {G H : Ω → Perm V}
    (B : Bins h t m) (ht : Threshold h t) (L : Scale (Fintype.card V) t m s)
    (hf : F.card = K*t)
    (hp : PairSpread p G H (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (fun u => ¬ Sound B s F (G u) (H u)) ≤ 3/10 := by
  let f (u : Ω) := ¬ B.stable F (G u)
  let g (u : Ω) := ¬ B.stable F (H u)
  let r (u : Ω) := ¬ B.sparse s F (G u) (H u)
  have h₁ : p.mass f ≤ 1/10 := B.unstable ht L hp.fst hf
  have h₂ : p.mass g ≤ 1/10 := B.unstable ht L hp.snd hf
  have h₃ : p.mass r ≤ 1/10 :=
    (B.density_bound hp (by positivity) ((by decide : 0 < 10).trans_le L.path) F).trans
      (L.sparse_num (B.vertices_bound L) hf)
  have hh : p.mass (fun u => g u ∨ r u) ≤ p.mass g + p.mass r := p.union fun _ h => h
  refine (p.union (Q := f) (R := fun u => g u ∨ r u) ?_).trans ?_
  · intro u hu
    by_contra! H'
    exact hu ⟨by simpa [f] using H'.1,by simpa [g] using H'.2.1,by simpa [r] using H'.2.2⟩
  linarith only [h₁,h₂,h₃,hh]

end
end PolyDiam.Short

end

-- PolyListDanger
section

/-! # Probability of a competing certificate
At a star the alternate image of the root has at most t choices.
Keeping this saving leaves room for all exceptional events together. -/
namespace PolyDiam.Short
open Equiv Finset Real
noncomputable section
variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    {h : Perm V} {m t s : ℕ} {B : Bins h t m}
    {G H : Ω → Perm V} {a b c : Perm V} {p : Dist Ω}

theorem Star.root_bound (L : Scale (Fintype.card V) t m s)
    (hg : Spread p G (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (starEvent B G a b) ≤ 1/100 := by
  let n := Fintype.card V
  let C := (V × Fin t) × (Fin 10 → Fin (2*m) × V)
  let f (w : Star B G a b) : C :=
    ((w.x 0,className h L.bands (w.x 0) (w.alt (w.x 0))),(name L.bin w).2)
  let q : ℝ := 4/(n:ℝ)
  have hl : (Fintype.card C:ℝ) * q^20 ≤ 1/100 := by
    have he : (Fintype.card C:ℝ) = ((n:ℝ)*t) * (2*m*n:ℝ)^10 := by simp [C,n]
    have ht : (10:ℝ)*t ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_right t (by norm_num [K] : 10 ≤ K)).trans L.cap
    have ht' : (n:ℝ)*t ≤ (n:ℝ)^2/10 := by
      linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)]
    rw [he]
    calc
      _ ≤ ((n:ℝ)^2/10) * (2*m*n:ℝ)^10 * q^20 := by gcongr
      _ = ((n:ℝ)^2 * (2*m*n:ℝ)^10 * q^20)/10 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right L.star_num (by norm_num : (0:ℝ) ≤ 10)).trans_eq
        (by norm_num)
  refine le_trans (p.coded (fun w : Star B G a b => w.draw) f
    (fun _ h => h) (show 0 ≤ q^20 by positivity) ?_) hl
  intro w
  let x := arrowInputs a w.alt w.x
  let y := fun i => G w.draw (x i)
  have ht : Fintype.card (Fin 10 ⊕ Fin 10) = 20 := by simp
  have hu := hg (ht.le.trans (by have := L.path; omega)) x y (arrowInputs_inj w.inj w.free)
  rw [ht] at hu
  refine (p.bound ?_).trans hu
  rintro u ⟨v,rfl,e⟩
  have h₁ : v.x 0 = w.x 0 := congrArg (fun z => z.1.1) e
  have h₂ : className h L.bands (v.x 0) (v.alt (v.x 0)) =
      className h L.bands (w.x 0) (w.alt (w.x 0)) := congrArg (fun z => z.1.2) e
  rw [h₁] at h₂
  have h₃ := className_inj L.bands v.commute w.commute (w.live 0) h₂
  have he : name L.bin v = name L.bin w := Prod.ext
    (Prod.ext h₁ (by change v.alt (v.x 0) = w.alt (w.x 0); rwa [h₁])) (congrArg (fun z : C => z.2) e)
  rintro (i|i)
  · exact (decode he i).1
  exact (decode he i).2

theorem suspect_rare (L : Scale (Fintype.card V) t m s)
    (hg : PairSpread p G H (4*s) (4/(Fintype.card V:ℝ))) :
    p.mass (suspect B s G H a b c) ≤ 1/5 := by
  have hr := p.union (Q := starEvent B H c b⁻¹) (R := travelEvent B s G H a b c)
    (P := fun u => starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u) (fun _ h => h)
  refine (p.union (Q := starEvent B G a b)
    (R := fun u => starEvent B H c b⁻¹ u ∨ travelEvent B s G H a b c u)
    (fun _ h => h)).trans ?_
  have he := add_le_add (Star.root_bound (B := B) (a := a) (b := b) L hg.fst)
    (hr.trans (add_le_add (Star.root_bound L hg.snd) (Travel.rare L hg)))
  exact he.trans (by norm_num)

end
end PolyDiam.Short

end

-- PolyListTriple
section

/-! # A common pair of connectors
The two endpoint variables enter symmetrically. For connectors u,v the
product used here is (v c)⁻¹ b (u a), with both u and v drawn from the
same precise law. -/
namespace PolyDiam.Short
open Equiv Finset Real WordBall Law
noncomputable section

abbrev Connector (V : Type) := Perm V × Perm V

variable {V : Type} [Fintype V] [DecidableEq V]
    {h : Perm V} {t m s : ℕ} {B : Bins h t m} {A C : Finset (Perm V)}

abbrev Triple (A C : Finset (Perm V)) := ↥A × ↥C × ↥A

def word (u : Connector V) (d : Triple A C) : Perm V :=
  (u.2 * d.2.2.val)⁻¹ * (d.2.1.val * (u.1 * d.1.val))

def uniqueGood (B : Bins h t m) (s : ℕ) (F : ↥C → Finset V)
    (u : Connector V) (d : Triple A C) : Prop :=
  Sound B s (F d.2.1) (u.1 * d.1.val)⁻¹ (u.2 * d.2.2.val)⁻¹ ∧
  ¬ suspect B s Prod.fst Prod.snd d.1.val d.2.1.val d.2.2.val u

theorem many_unique {p : Prob V} (B : Bins h t m)
    (L : Scale (Fintype.card V) t m s) (ht : Threshold h t)
    (hp : PairSpread (pair p) Prod.fst Prod.snd (4*s) (4/(Fintype.card V:ℝ)))
    {F : ↥C → Finset V} (hf : ∀ b, (F b).card = K*t) (d : Triple A C) :
    1/2 ≤ (pair p).mass (fun u => uniqueGood B s F u d) := by
  let U := fun u : Connector V => Sound B s (F d.2.1) (u.1 * d.1.val)⁻¹ (u.2 * d.2.2.val)⁻¹
  let R := suspect B s Prod.fst Prod.snd d.1.val d.2.1.val d.2.2.val
  have hu : (pair p).mass (fun u => ¬ U u) ≤ 3/10 :=
    sound_failure B ht L (hf _) (pair_inv hp (by positivity) _ _)
  have hr : (pair p).mass R ≤ 1/5 := suspect_rare L hp
  have he := (pair p).fail (fun u => uniqueGood B s F u d)
  have hh := (pair p).union (P := fun u => ¬ uniqueGood B s F u d)
    (Q := fun u => ¬ U u) (R := R) (by
      intro u h'
      by_cases e : U u
      · exact .inr (of_not_not fun hn => h' ⟨e,hn⟩)
      exact .inl e)
  linarith only [hu,hr,he,hh]

omit [Fintype V] [DecidableEq V] in
theorem true_arrow {u : Connector V} {d : Triple A C} {x y : V}
    (e : word u d x = y) :
    u.2 (d.2.2.val y) = d.2.1.val (u.1 (d.1.val x)) :=
  ((u.2 * d.2.2.val).symm_apply_eq.mp e).symm

omit [Fintype V] [DecidableEq V] in
theorem marked_arrow {u : Connector V} {d e : Triple A C} (he : word u d = word u e)
    (z : V) (hz : e.2.1.val z = z) :
    let x := (u.1 * e.1.val)⁻¹ z
    let y := (u.2 * e.2.2.val)⁻¹ z
    u.2 (d.2.2.val y) = d.2.1.val (u.1 (d.1.val x)) := by
  intro x y
  apply true_arrow (u := u) (d := d)
  rw [he]
  have hx : (u.1 * e.1.val) x = z := (u.1 * e.1.val).apply_symm_apply _
  change (u.2 * e.2.2.val)⁻¹ (e.2.1.val ((u.1 * e.1.val) x)) = _
  rw [hx,hz]

omit [Fintype V] [DecidableEq V] in
theorem endpoints_equal {u : Connector V} {d e : Triple A C}
    (he : word u d = word u e) (hl : d.1.val = e.1.val) (hr : d.2.2.val = e.2.2.val) : d = e := by
  unfold word at he
  rw [hl,hr] at he
  exact Prod.ext (Subtype.ext hl)
    (Prod.ext (Subtype.ext (mul_right_cancel (mul_left_cancel he))) (Subtype.ext hr))

theorem unique_inj (L : Scale (Fintype.card V) t m s) {F : ↥C → Finset V}
    (hf : ∀ b, (F b).card = K*t) (hfix : ∀ b, ∀ z ∈ F b, b.val z = z)
    (hm : ∀ a ∈ A, a*h = h*a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 200000*(agree a b).card ≤ Fintype.card V)
    {u : Connector V} {d e : Triple A C}
    (hd : uniqueGood B s F u d) (he : uniqueGood B s F u e)
    (hword : word u d = word u e) : d = e := by
  by_cases hends : d.1.val = e.1.val ∧ d.2.2.val = e.2.2.val
  · exact endpoints_equal hword hends.1 hends.2
  obtain ⟨D,hD⟩ := B.thin L (hf e.2.1) he.1.first he.1.second
    (hm _ d.1.property) (hm _ e.1.property) (hm _ d.2.2.property) (hm _ e.2.2.property)
    (hsep _ d.1.property _ e.1.property) (hsep _ d.2.2.property _ e.2.2.property)
  refine False.elim (hd.2 (detect L (hf e.2.1) he.1 hD (hm _ e.1.property)
    (hm _ e.2.2.property) (not_and_or.mp hends) ?_ ?_))
  · intro z hz
    exact marked_arrow hword z (hfix _ _ hz)
  intro z _
  exact ((u.2 * e.2.2.val).apply_symm_apply z).trans ((u.1 * e.1.val).apply_symm_apply z).symm

theorem product_count {p : Prob V} (B : Bins h t m)
    (L : Scale (Fintype.card V) t m s) (ht : Threshold h t)
    (hp : PairSpread (pair p) Prod.fst Prod.snd (4*s) (4/(Fintype.card V:ℝ)))
    {F : ↥C → Finset V} (hf : ∀ b, (F b).card = K*t) (hfix : ∀ b, ∀ z ∈ F b, b.val z = z)
    (hm : ∀ a ∈ A, a*h = h*a)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 200000*(agree a b).card ≤ Fintype.card V)
    {T : Finset (Perm V)} (hw : ∀ u, (pair p).w u ≠ 0 → ∀ d : Triple A C, word u d ∈ T) :
    A.card*C.card*A.card ≤ 2*T.card := by
  classical
  obtain ⟨u,hu,hsize⟩ := (pair p).large (fun u (d : Triple A C) => uniqueGood B s F u d)
    (many_unique B L ht hp hf)
  let D := univ.filter fun d : Triple A C => uniqueGood B s F u d
  have he : D.card ≤ T.card := by
    apply card_le_card_of_injOn (word u) (fun _ _ => hw u hu _)
    intro d hd e he
    exact unique_inj L hf hfix hm hsep (mem_filter.mp hd).2 (mem_filter.mp he).2
  simp only [Triple,Fintype.card_prod,Fintype.card_coe] at hsize
  rw [mul_assoc A.card]
  exact hsize.trans (Nat.mul_le_mul_left _ he)

end
end PolyDiam.Short

end

-- PolyListQuery
section

/-! # Supplying the connector queries from the precise law
Every conjugate of a suitable power supplies the required number of
marks. The radius of a represented product is at most 21W. -/
namespace PolyDiam.Short
open Equiv Real Finset WordBall Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ}
    {ρ : ℝ} {a h : Perm V}

theorem orbit_marks {d : ℕ} (hd : d ≤ PolyDiam.fixed h) (v : ↥(orbit S W h)) :
    ∃ F : Finset V, F.card = d ∧ ∀ z ∈ F, v.val z = z := by
  obtain ⟨E,he,hc⟩ := exists_subset_card_eq
    (show d ≤ (univ.filter fun x => h x = x).card from hd)
  obtain ⟨g,_,hg⟩ := mem_image.mp v.property
  refine ⟨E.image g,(card_image_of_injective _ g.injective).trans hc,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [← hg,Perm.mul_apply,Perm.mul_apply,show g⁻¹ (g x) = x from g.symm_apply_apply _,
    (mem_filter.mp (he hx)).2]

theorem word_length {p : Prob V} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hh : h ∈ ball S W)
    (hp : p.Supported S W) (u : Connector V) (hu : (pair p).w u ≠ 0)
    (d : Triple (central S W a) (orbit S W h)) : word u d ∈ ball S (30*W) := by
  have h₁ := hp u.1 (fun ht => hu (by simp [pair,ht]))
  have h₂ := hp u.2 (fun ht => hu (by simp [pair,ht]))
  have hm : d.2.1.val ∈ ball S (W+W+W) := by
    obtain ⟨g,hg,he⟩ := mem_image.mp d.2.1.property
    rw [← he]
    exact WordBall.mul_mem (WordBall.mul_mem hg hh) (inv_mem hs hg)
  exact ball_mono (by omega : W+8*W+(W+W+W+(W+8*W)) ≤ 30*W)
    (WordBall.mul_mem (inv_mem hs (WordBall.mul_mem h₂ (mem_filter.mp d.2.2.property).1))
      (WordBall.mul_mem hm (WordBall.mul_mem h₁ (mem_filter.mp d.1.property).1)))

theorem query_product (H : Sparse S U W k b ρ) : Product S W := by
  intro a t ht h hh hf
  have hn : 1000 ≤ Fintype.card V := le_trans (by decide) H.frame.degree
  obtain ⟨m,s,L,hscale⟩ := choose_scale ht hn (log_floor H.frame.logs H.frame.pos)
  obtain ⟨B⟩ := make_bins a t m L.bin
  obtain ⟨p,hp,hprec⟩ := H.precision
  have hq := precise_spread hprec (hscale.trans H.lower) ((by decide : 0 < 1000).trans_le hn) L.room
  choose F hF hfix using orbit_marks (S := S) (W := W) hf
  exact product_count B L ht hq hF hfix
    (fun _ hg => (mem_filter.mp hg).2)
    (fun _ hg _ hh => separated H (mem_filter.mp hg).1 (mem_filter.mp hh).1)
    (word_length H.frame.symm hh hp)

end
end PolyDiam.Short

end

-- PolyListVerified
section

/-! # The short lists, Appendix A12–A20
The degree assumptions already included in the starting frame suffice. -/
namespace PolyDiam.Short

theorem product_step : ProductStep 0 := by
  intro X _ _ S U W k _ H
  exact query_product H

theorem list_step : ListStep powerBudget 0 rho := step_of_product product_step

theorem short_lists {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U W k : ℕ} (H : Sparse S U W k powerBudget rho) : Lists S W :=
  lists_of_product H (query_product H)

end PolyDiam.Short

end
