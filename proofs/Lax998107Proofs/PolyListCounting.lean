import Lax998107Proofs.PolyFramework

namespace Lax998107Proofs

-- PolyList
section

/-! # The short lists for the last range (A12–A20) -/
namespace PolyDiam
open Real Equiv WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def Lists (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ (A : Finset (Perm V)) (E : Finset V), A ⊆ ball S W ∧
    ((ball S W).card : ℝ) ^ ((99 : ℝ)/100) ≤ A.card ∧
    (Fintype.card V : ℝ) ^ ((49 : ℝ)/100) ≤ E.card ∧
    ∀ y ∈ E, ((A.image fun a => a y).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 / (10:ℝ)^180)

def ListStep (b n₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k b ρ → Lists S W

end
end PolyDiam

end

-- PolyListInverse
section

/-! # Preimages in the fixed set of a word (A17)
Record one conjugate with an extra right factor. This determines the tuple
image, so division by the extra factor recovers the conjugate. -/
namespace PolyDiam.Short
open Finset Real Equiv WordBall LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ}

def central (S : Finset (Perm V)) (W : ℕ) (h : Perm V) :=
  (ball S (8*W)).filter fun g => g*h = h*g

theorem central_nonempty (S : Finset (Perm V)) (W : ℕ) (h : Perm V) :
    (central S W h).Nonempty :=
  ⟨1,mem_filter.mpr ⟨one_mem _ _,by simp⟩⟩

/-- A general conjugacy-fibre estimate. -/
theorem conjugate_count {D : Type} [Fintype D] {h : Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (B : Finset (Perm V))
    (u P : D → Perm V)
    (hu : ∀ d, u d ∈ ball S (2*W))
    (hp : ∀ d, P d ∈ B)
    (he : ∀ a b, P a = P b → u a * h * (u a)⁻¹ = u b * h * (u b)⁻¹)
    (hi : ∀ a b, P a = P b → u a = u b → a = b) :
    Fintype.card D ≤ B.card * (central S W h).card := by
  let L := univ.image P
  have H (p : ↥L) : ∃ d, P d = p.val := by
    obtain ⟨d,_,hd⟩ := mem_image.mp p.property
    exact ⟨d,hd⟩
  choose r hr using H
  let q (a : D) : ↥L := ⟨P a,mem_image_of_mem P (mem_univ _)⟩
  let v (a : D) := u (r (q a))
  have hv (a : D) : (v a)⁻¹ * u a ∈ central S W h := by
    refine mem_filter.mpr ⟨ball_mono (by omega : 2*(2*W) ≤ 8*W)
      (quotient_mem hs (hu a) (hu _)),?_⟩
    have hx : v a * h * (v a)⁻¹ = u a * h * (u a)⁻¹ :=
      he _ _ (hr (q a))
    apply_fun fun x => (v a)⁻¹ * x * u a at hx
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hx.symm
  let f (d : D) : ↥B × ↥(central S W h) :=
    (⟨P d,hp d⟩,⟨(v d)⁻¹ * u d,hv d⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have he' : P a = P b := congrArg (fun z => z.1.val) hab
    have he'' : (v a)⁻¹ * u a = (v b)⁻¹ * u b := congrArg (fun z => z.2.val) hab
    have hq : q a = q b := Subtype.ext he'
    unfold v at he''
    rw [hq] at he''
    exact hi a b he' (mul_left_cancel he'')
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Arbitrary index types are allowed, including tuples with repetitions. -/
def inverseOptions {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Finset (Perm V)) (F : Finset V) (x : ι → V) : Finset (ι → V) := by
  classical
  exact univ.filter fun y => (∀ i, y i ∈ F) ∧ ∃ v ∈ B, ∀ i, v (y i) = x i

theorem option_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Finset (Perm V)} {F : Finset V} {x y : ι → V} :
    y ∈ inverseOptions B F x ↔ (∀ i, y i ∈ F) ∧ ∃ v ∈ B, ∀ i, v (y i) = x i := by
  classical
  simp [inverseOptions]

theorem preimage_card {ι : Type} [Fintype ι] [DecidableEq ι]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) {h : Perm V} (hh : h ∈ ball S W)
    {F : Finset V} (hf : ∀ y ∈ F, h y = y) (x : ι → V) :
    (ball S W).card * (inverseOptions (ball S W) F x).card ≤
      (ball S (30*W)).card * (central S W h).card := by
  classical
  let B := ball S W
  let Z := inverseOptions B F x
  have hv (y : ↥Z) : ∃ v ∈ B, ∀ i, v (y.val i) = x i :=
    (option_mem.mp y.property).2
  choose v hv he using hv
  let f (u : ↥B) (i : ι) := u.val (x i)
  let r := Function.invFun f
  have hr (u : ↥B) : f (r (f u)) = f u :=
    Function.invFun_eq ⟨u,rfl⟩
  let w (d : ↥B × ↥Z) := d.1.val * v d.2
  let P (d : ↥B × ↥Z) := w d * h * (w d)⁻¹ * (r (f d.1)).val
  have hw (d) : w d ∈ ball S (2*W) := by
    rw [two_mul]
    exact WordBall.mul_mem d.1.property (hv d.2)
  have hx (d : ↥B × ↥Z) (i : ι) : w d (d.2.val i) = f d.1 i := by
    simp only [w,Perm.mul_apply,he,f]
  have hp (d : ↥B × ↥Z) (i : ι) : P d (x i) = f d.1 i := by
    have ht : (r (f d.1)).val (x i) = f d.1 i := congrFun (hr d.1) i
    simp only [P,Perm.mul_apply,ht,← hx d i,show (w d)⁻¹ (w d (d.2.val i)) = d.2.val i from (w d).symm_apply_apply _,
      hf _ ((option_mem.mp d.2.property).1 i)]
  have hq (a b : ↥B × ↥Z) (e : P a = P b) : f a.1 = f b.1 :=
    funext fun i => by rw [← hp a i,e,hp]
  have hcount := conjugate_count (W := W) (h := h) hs (ball S (30*W)) w P hw
    (fun d => ball_mono (by omega : 2*W+W+2*W+W ≤ 30*W)
      (WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem (hw d) hh)
        (inv_mem hs (hw d))) (r (f d.1)).property))
    (by
      intro a b e
      have hq' := hq a b e
      unfold P at e
      rw [hq'] at e
      exact mul_right_cancel e)
    (by
      intro a b e e'
      have h₂ : a.2 = b.2 := Subtype.ext (funext fun i => (w b).injective (by
        rw [← e',hx a i,e',hx b i,hq a b e]))
      have h₁ : a.1 = b.1 := by
        unfold w at e'
        rw [h₂] at e'
        exact Subtype.ext (mul_right_cancel e')
      exact Prod.ext h₁ h₂)
  simpa only [Fintype.card_prod,Fintype.card_coe] using hcount

end
end PolyDiam.Short

end

-- PolyListCharge
section

/-! # Counting paths with only some answers retained (A18)
In a fibre of the retained queries, charge a path the product of its
branch fractions at the omitted levels. With the retained answers fixed,
the total charge is at most one. -/
namespace PolyDiam.Short
open Finset Real
noncomputable section
variable {V : Type}

abbrev Path (V : Type) := (ℕ → V) × (ℕ → V)

def Before (p q : Path V) (i : ℕ) : Prop := ∀ j < i, p.2 j = q.2 j

theorem Before.symm {p q : Path V} {i : ℕ} (e : Before p q i) : Before q p i :=
  fun j h => (e j h).symm

theorem Before.trans {p q z : Path V} {i : ℕ} (e : Before p q i) (f : Before q z i) :
    Before p z i := fun j h => (e j h).trans (f j h)

theorem before_step {p q : Path V} {i : ℕ} :
    Before p q (i+1) ↔ Before p q i ∧ p.2 i = q.2 i := by
  refine ⟨fun e => ⟨fun j h => e j (by omega),e i (by omega)⟩,?_⟩
  rintro ⟨e,h⟩ j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|hj
  · exact e j hj
  · rwa [hj]

def cohort (Ω : Finset (Path V)) (p : Path V) (i : ℕ) : Finset (Path V) := by
  classical
  exact Ω.filter fun q => Before q p i

theorem mem_cohort {Ω : Finset (Path V)} {p q : Path V} {i : ℕ} :
    q ∈ cohort Ω p i ↔ q ∈ Ω ∧ Before q p i := by classical simp [cohort]

theorem cohort_same {p q : Path V} {i : ℕ} (Ω : Finset (Path V))
    (e : Before p q i) : cohort Ω p i = cohort Ω q i := by
  ext z
  simp only [mem_cohort]
  exact and_congr_right fun _ => ⟨fun h => h.trans e,fun h => h.trans e.symm⟩

@[simp] theorem cohort_zero (Ω : Finset (Path V)) (p : Path V) :
    cohort Ω p 0 = Ω := by
  ext z
  simp [mem_cohort,Before]

theorem cohort_self {Ω : Finset (Path V)} {p : Path V} (hp : p ∈ Ω) (i : ℕ) :
    p ∈ cohort Ω p i := mem_cohort.mpr ⟨hp,fun _ _ => rfl⟩

variable [DecidableEq V]
theorem cohort_split (Ω : Finset (Path V)) (p : Path V) (i : ℕ) :
    cohort Ω p (i+1) = (cohort Ω p i).filter fun q => q.2 i = p.2 i := by
  ext q
  simp only [mem_cohort,before_step,mem_filter,and_assoc]

def frac (Ω : Finset (Path V)) (p : Path V) (i : ℕ) : ℝ :=
  ((cohort Ω p (i+1)).card : ℝ) / (cohort Ω p i).card

omit [DecidableEq V] in
theorem frac_nonneg (Ω : Finset (Path V)) (p : Path V) (i : ℕ) :
    0 ≤ frac Ω p i := by unfold frac; positivity

omit [DecidableEq V] in
theorem frac_prod (Ω : Finset (Path V)) {p : Path V} (hp : p ∈ Ω) (r : ℕ) :
    (∏ i ∈ range r, frac Ω p i) * Ω.card = (cohort Ω p r).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht : 0 < ((cohort Ω p r).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨p,cohort_self hp r⟩)
    rw [prod_range_succ,mul_right_comm,ih,frac,mul_div_cancel₀ _ ht.ne']

/-- Only the omitted positions contribute to the weight. -/
def charge (Ω : Finset (Path V)) (I : Finset ℕ) (r a : ℕ) (p : Path V) : ℝ :=
  ∏ i ∈ Ico a r \ I, frac Ω p i

omit [DecidableEq V] in
theorem charge_nonneg (Ω : Finset (Path V)) (I : Finset ℕ) (r a : ℕ) (p : Path V) :
    0 ≤ charge Ω I r a p := prod_nonneg fun i _ => frac_nonneg Ω p i

omit [DecidableEq V] in
theorem charge_step (Ω : Finset (Path V)) (I : Finset ℕ) {r a : ℕ} (h : a < r)
    (p : Path V) :
    charge Ω I r a p = (if a ∈ I then 1 else frac Ω p a) * charge Ω I r (a+1) p := by
  unfold charge
  split
  next ha =>
    rw [one_mul]
    congr 1
    ext x
    simp only [mem_sdiff,mem_Ico]
    grind
  next ha =>
    have hs : Ico a r \ I = insert a (Ico (a+1) r \ I) := by
      ext x
      simp only [mem_sdiff,mem_Ico,mem_insert]
      grind
    rw [hs,prod_insert (by simp)]

variable [Fintype V]
theorem charge_bound_aux {Ω T : Finset (Path V)} {I : Finset ℕ} {r : ℕ}
    (_hsub : T ⊆ Ω)
    (hdet : ∀ p ∈ T, ∀ q ∈ T, Before p q r → p = q)
    (hfix : ∀ p ∈ T, ∀ q ∈ T, ∀ j ∈ I, p.2 j = q.2 j) :
    ∀ a ≤ r, ∀ p : Path V, ∑ q ∈ cohort T p a, charge Ω I r a q ≤ 1 := by
  intro a ha
  induction ha using Nat.decreasingInduction with
  | self =>
    intro p
    have h : (cohort T p r).card ≤ 1 := by
      apply card_le_one.mpr
      intro q hq z hz
      obtain ⟨hq,eq⟩ := mem_cohort.mp hq
      obtain ⟨hz,ez⟩ := mem_cohort.mp hz
      exact hdet q hq z hz (eq.trans ez.symm)
    simpa [charge] using (Nat.cast_le.mpr h : ((cohort T p r).card:ℝ) ≤ (↑(1:ℕ):ℝ))
  | of_succ a ha ih =>
    intro p
    by_cases h : a ∈ I
    · rcases (cohort T p a).eq_empty_or_nonempty with he | ⟨q,hq⟩
      · simp [he]
      have ht := mem_cohort.mp hq
      have hsame : cohort T p a = cohort T q (a+1) := by
        rw [cohort_split,cohort_same T ht.2]
        exact (filter_eq_self.mpr fun z hz =>
          hfix z (mem_cohort.mp hz).1 q ht.1 a h).symm
      rw [hsame]
      simpa only [charge_step Ω I ha,h,ite_true,one_mul] using ih q
    have hs (y : V) :
        ∑ q ∈ (cohort T p a).filter (fun q => q.2 a = y), charge Ω I r a q ≤
        (((cohort Ω p a).filter (fun q => q.2 a = y)).card : ℝ) / (cohort Ω p a).card := by
      rcases ((cohort T p a).filter (fun q => q.2 a = y)).eq_empty_or_nonempty with he|⟨q,hq⟩
      · rw [he,sum_empty]; positivity
      obtain ⟨hmem,hy⟩ := mem_filter.mp hq
      have hpre := (mem_cohort.mp hmem).2
      rw [← hy,← cohort_same T hpre,← cohort_split,← cohort_same Ω hpre,← cohort_split]
      refine le_trans ?_ (mul_le_of_le_one_right (frac_nonneg Ω q a) (ih q))
      rw [mul_sum]
      apply le_of_eq
      refine sum_congr rfl ?_
      intro z hz
      have he := (mem_cohort.mp hz).2
      simp only [charge_step Ω I ha,h,ite_false]
      unfold frac
      rw [cohort_same Ω he,cohort_same Ω (before_step.mp he).1]
    rw [← sum_fiberwise (cohort T p a) (fun q => q.2 a)]
    refine (sum_le_sum (fun y _ => hs y)).trans ?_
    rw [← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    simp only [mem_univ,filter_true]
    exact div_self_le_one _

theorem charge_bound {Ω T : Finset (Path V)} {I : Finset ℕ} {r : ℕ}
    (hsub : T ⊆ Ω)
    (hdet : ∀ p ∈ T, ∀ q ∈ T, Before p q r → p = q)
    (hfix : ∀ p ∈ T, ∀ q ∈ T, ∀ j ∈ I, p.2 j = q.2 j) :
    ∑ q ∈ T, charge Ω I r 0 q ≤ 1 := by
  rcases T.eq_empty_or_nonempty with he|⟨p,hp⟩
  · simp [he]
  simpa only [cohort_zero] using charge_bound_aux hsub hdet hfix 0 (Nat.zero_le _) p

end
end PolyDiam.Short

end

-- PolyListMask
section

/-! # Choosing the retained answers backwards
The criterion for retaining a position is unchanged by adding any earlier
query. This avoids any entropy or random-subset formalism. -/
namespace PolyDiam.Short
open Finset Real
noncomputable section

theorem prod_le_real_short {ι : Type} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    simp only [forall_mem_insert] at hf hg
    exact mul_le_mul hg.1 (ih hf.2 hg.2) (prod_nonneg hf.2) (hf.1.trans hg.1)

variable {V : Type}

structure Tree (P : Finset (Path V)) (r : ℕ) : Prop where
  det : ∀ p ∈ P, ∀ q ∈ P, Before p q r → p = q
  query : ∀ p ∈ P, ∀ q ∈ P, ∀ i < r, Before p q i → p.1 i = q.1 i

def questions (I : Finset ℕ) (p : Path V) : ↥I → V := fun i => p.1 i.val
def responses (I : Finset ℕ) (p : Path V) : ↥I → V := fun i => p.2 i.val

variable [DecidableEq V]

def fibre (P : Finset (Path V)) (I : Finset ℕ) (x : ↥I → V) :=
  P.filter fun p => questions I p = x

def keep (P : Finset (Path V)) (I : Finset ℕ) (Q : ℝ) (p : Path V) (i : ℕ) : Prop :=
  frac (fibre P I (questions I p)) p i ≤ 1/Q

theorem keep_insert {P : Finset (Path V)} {r i : ℕ} (ht : Tree P r) {p : Path V} (hp : p ∈ P)
    (I : Finset ℕ) (hi : i < r) (Q : ℝ) {j : ℕ} (hj : i ≤ j) :
    keep P (insert i I) Q p j ↔ keep P I Q p j := by
  have he (k : ℕ) (hk : i ≤ k) :
      cohort (fibre P (insert i I) (questions (insert i I) p)) p k =
      cohort (fibre P I (questions I p)) p k := by
    ext q
    simp only [mem_cohort,fibre,mem_filter]
    constructor
    · rintro ⟨⟨hq,he⟩,hpre⟩
      exact ⟨⟨hq,funext fun t => congrFun he ⟨t.val,mem_insert_of_mem t.property⟩⟩,hpre⟩
    rintro ⟨⟨hq,he⟩,hpre⟩
    refine ⟨⟨hq,?_⟩,hpre⟩
    funext ⟨t,ht'⟩
    rcases mem_insert.mp ht' with h | h
    · subst t
      exact ht.query q hq p hp i hi (fun z hz => hpre z (hz.trans_le hk))
    · exact congrFun he ⟨t,h⟩
  unfold keep frac
  rw [he j hj,he (j+1) (by omega)]

def Chosen (P : Finset (Path V)) (r : ℕ) (Q : ℝ) (I : Finset ℕ) (p : Path V) : Prop :=
  ∀ j < r, j ∈ I ↔ keep P I Q p j

theorem choose_mask {P : Finset (Path V)} {r : ℕ} (ht : Tree P r) {p : Path V}
    (hp : p ∈ P) (Q : ℝ) : ∃ I ⊆ range r, Chosen P r Q I p := by
  have H : ∀ i ≤ r, ∃ I ⊆ Ico i r, ∀ j ∈ Ico i r, j ∈ I ↔ keep P I Q p j := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨∅,empty_subset _,by simp⟩
    | of_succ i hi ih =>
      obtain ⟨I,hI,hkey⟩ := ih
      have hsub : I ⊆ Ico i r := fun j hj => by
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hI hj)
        exact mem_Ico.mpr ⟨by omega,h₂⟩
      by_cases h : keep P I Q p i
      · refine ⟨insert i I,insert_subset (mem_Ico.mpr ⟨le_rfl,hi⟩) hsub,?_⟩
        intro j hj
        obtain ⟨hle,hlt⟩ := mem_Ico.mp hj
        rw [keep_insert ht hp _ hi _ hle]
        rcases lt_or_eq_of_le hle with hlt'|rfl
        · rw [mem_insert,or_iff_right hlt'.ne']
          exact hkey j (mem_Ico.mpr ⟨hlt',hlt⟩)
        · exact iff_of_true (mem_insert_self _ _) h
      · refine ⟨I,hsub,?_⟩
        intro j hj
        obtain ⟨hle,hlt⟩ := mem_Ico.mp hj
        rcases lt_or_eq_of_le hle with hlt'|rfl
        · exact hkey j (mem_Ico.mpr ⟨hlt',hlt⟩)
        · exact iff_of_false (fun hi' => (Nat.lt_irrefl _) (mem_Ico.mp (hI hi')).1) h
  simpa only [Nat.Ico_zero_eq_range,mem_range,Chosen] using H 0 (Nat.zero_le _)

theorem charge_lower {P : Finset (Path V)} {r : ℕ} {I : Finset ℕ} {Q : ℝ} {p : Path V}
    (hQ : 1 ≤ Q) (hc : Chosen P r Q I p) :
    1 ≤ charge (fibre P I (questions I p)) I r 0 p * Q^r := by
  let Ω := fibre P I (questions I p)
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have h (j) (hj : j ∈ range r \ I) : 1 ≤ frac Ω p j * Q :=
    (div_le_iff₀ hp).mp (lt_of_not_ge (mt (hc j (mem_range.mp (mem_sdiff.mp hj).1)).mpr
      (mem_sdiff.mp hj).2)).le
  have he := prod_le_real_short (fun j _ => le_of_lt zero_lt_one) h
  rw [prod_mul_distrib,prod_const,one_pow,prod_const] at he
  unfold charge
  rw [Nat.Ico_zero_eq_range]
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ
    ((card_le_card sdiff_subset).trans_eq (card_range r))) (prod_nonneg fun _ _ => frac_nonneg _ _ _))

theorem charge_large {P : Finset (Path V)} {r : ℕ} {I : Finset ℕ} {Q : ℝ} {p : Path V}
    (hQ : 1 ≤ Q) (hp : p ∈ P) (hi : I ⊆ range r) (hc : Chosen P r Q I p) :
    let Ω := fibre P I (questions I p)
    Q^I.card ≤ charge Ω I r 0 p * Ω.card := by
  intro Ω
  have hpos : 0 < Q := zero_lt_one.trans_le hQ
  have hm : p ∈ Ω := mem_filter.mpr ⟨hp,rfl⟩
  have hs : 1 ≤ (∏ i ∈ range r, frac Ω p i) * Ω.card := by
    rw [frac_prod Ω hm]
    exact_mod_cast card_pos.mpr (⟨p,cohort_self hm r⟩ : (cohort Ω p r).Nonempty)
  have hsmall : ∏ i ∈ I, frac Ω p i ≤ 1/Q^I.card := by
    have he := prod_le_real_short (s := I) (f := frac Ω p) (g := fun _ => 1/Q)
      (fun i _ => frac_nonneg _ _ _) (fun i hi' => (hc i (mem_range.mp (hi hi'))).mp hi')
    rwa [prod_const,div_pow,one_pow] at he
  rw [← prod_sdiff hi] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsmall (prod_nonneg fun _ _ => frac_nonneg _ _ _))
    (Nat.cast_nonneg _))
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at ht
  simpa only [charge,Nat.Ico_zero_eq_range] using ht

end
end PolyDiam.Short

end

-- PolyListMaskedCount
section

/-! # The masked count and the adaptive search contradiction -/
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {B : Finset (Perm V)} {F : Finset V}
    {P : Finset (Path V)} {r : ℕ} {Q R : ℝ}

def Options (B : Finset (Perm V)) (F : Finset V) (R : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V),
    ((inverseOptions B F x).card : ℝ) ≤ R

def Witnesses (P : Finset (Path V)) (r : ℕ) (B : Finset (Perm V)) (F : Finset V) : Prop :=
  ∀ p ∈ P, (∀ i < r, p.2 i ∈ F) ∧ ∃ v ∈ B, ∀ i < r, v (p.2 i) = p.1 i

theorem charge_total (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) {I : Finset ℕ} (hi : I ⊆ range r) (x : ↥I → V) :
    let Ω := fibre P I x
    ∑ p ∈ Ω, charge Ω I r 0 p ≤ R := by
  intro Ω
  have hsub : Ω ⊆ P := filter_subset _ _
  have hm (p) (hp : p ∈ Ω) : responses I p ∈ inverseOptions B F x := by
    obtain ⟨hf,v,hv,he⟩ := hw p (hsub hp)
    rw [← (mem_filter.mp hp).2]
    exact option_mem.mpr ⟨fun i => hf i.val (mem_range.mp (hi i.property)),
      v,hv,fun i => he i.val (mem_range.mp (hi i.property))⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
  · intro y _
    refine charge_bound (filter_subset _ _) ?_ ?_
    · intro p hp q hq
      exact ht.det p (hsub (mem_filter.mp hp).1) q (hsub (mem_filter.mp hq).1)
    · intro p hp q hq i hi'
      exact congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) ⟨i,hi'⟩
  · simpa only [nsmul_eq_mul,mul_one] using ho ↥I x

def marked (P : Finset (Path V)) (r : ℕ) (Q : ℝ) (I : Finset ℕ) : Finset (Path V) := by
  classical
  exact P.filter fun p => Chosen P r Q I p

omit [Fintype V] in
theorem marked_sub (P : Finset (Path V)) (r : ℕ) (Q : ℝ) (I : Finset ℕ) :
    marked P r Q I ⊆ P := by classical exact filter_subset _ _

theorem marked_small (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) {I : Finset ℕ} (hi : I ⊆ range r) (hQ : 1 ≤ Q) :
    ((marked P r Q I).card:ℝ) ≤ (Fintype.card V:ℝ)^I.card * (R*Q^r) := by
  classical
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have he (x : ↥I → V) : ((fibre (marked P r Q I) I x).card:ℝ) ≤ R*Q^r := by
    let Ω := fibre P I x
    have hs : fibre (marked P r Q I) I x ⊆ Ω :=
      filter_subset_filter _ (marked_sub _ _ _ _)
    calc
      _ = ∑ _p ∈ fibre (marked P r Q I) I x, (1:ℝ) := by simp
      _ ≤ ∑ p ∈ fibre (marked P r Q I) I x, charge Ω I r 0 p * Q^r := by
        refine sum_le_sum ?_
        intro p hp
        obtain ⟨hp,hx⟩ := mem_filter.mp hp
        have h := charge_lower hQ (show Chosen P r Q I p from (mem_filter.mp hp).2)
        rwa [hx] at h
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => charge_nonneg _ _ _ _ _)).trans
            (charge_total ht hw ho hi x)) (pow_nonneg hQ₀ _)
  have hb := sum_le_sum (s := univ) fun x _ => he x
  unfold fibre at hb
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at hb
  simpa only [mem_univ,filter_true] using hb

theorem marked_large (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) {I : Finset ℕ} (hi : I ⊆ range r) (hQ : 1 ≤ Q) :
    ((marked P r Q I).card:ℝ) * Q^I.card ≤ R*P.card := by
  classical
  have he (x : ↥I → V) :
      ((fibre (marked P r Q I) I x).card:ℝ) * Q^I.card ≤ R*(fibre P I x).card := by
    let Ω := fibre P I x
    have hs : fibre (marked P r Q I) I x ⊆ Ω :=
      filter_subset_filter _ (marked_sub _ _ _ _)
    calc
      _ = ∑ _p ∈ fibre (marked P r Q I) I x, Q^I.card := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ fibre (marked P r Q I) I x, charge Ω I r 0 p * Ω.card := by
        refine sum_le_sum ?_
        intro p hp
        obtain ⟨hp,hx⟩ := mem_filter.mp hp
        have h := charge_large hQ (marked_sub P r Q I hp) hi
          (show Chosen P r Q I p from (mem_filter.mp hp).2)
        simp only [hx] at h
        exact h
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => charge_nonneg _ _ _ _ _)).trans
            (charge_total ht hw ho hi x)) (Nat.cast_nonneg _)
  have hb := sum_le_sum (s := univ) fun x _ => he x
  unfold fibre at hb
  rw [← sum_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    ← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter] at hb
  simpa only [mem_univ,filter_true] using hb

theorem no_tree (ht : Tree P r) (hw : Witnesses P r B F)
    (ho : Options B F R) (hQ : 1 ≤ Q) (hr : 0 < r) (hp : 0 < (P.card:ℝ))
    (hmask : ∀ j : ℕ, (Fintype.card V:ℝ)^j * (R*Q^r) * 4^r ≤ P.card ∨
      R*4^r ≤ Q^j) : False := by
  classical
  have hcase {I : Finset ℕ} (hi : I ∈ (range r).powerset) :
      ((marked P r Q I).card:ℝ)*4^r ≤ P.card := by
    have hI := mem_powerset.mp hi
    rcases hmask I.card with h|h
    · exact (mul_le_mul_of_nonneg_right (marked_small ht hw ho hI hQ)
        (by positivity : (0:ℝ) ≤ 4^r)).trans h
    apply le_of_mul_le_mul_right _ (by have : 0 < Q := zero_lt_one.trans_le hQ; positivity : 0 < Q^I.card)
    calc
      _ = ((marked P r Q I).card:ℝ)*Q^I.card*4^r := by ring
      _ ≤ R*P.card*4^r := mul_le_mul_of_nonneg_right (marked_large ht hw ho hI hQ) (by positivity)
      _ = (P.card:ℝ)*(R*4^r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le
  have hcover : P ⊆ (range r).powerset.biUnion (marked P r Q) := by
    intro p hp'
    obtain ⟨I,hi,hc⟩ := choose_mask ht hp' Q
    exact mem_biUnion.mpr ⟨I,mem_powerset.mpr hi,mem_filter.mpr ⟨hp',hc⟩⟩
  have h : (P.card:ℝ)*4^r ≤ (2:ℝ)^r*P.card := by
    have hk := sum_le_sum (s := (range r).powerset) fun I hi => hcase hi
    rw [← sum_mul,← Nat.cast_sum,sum_const,nsmul_eq_mul,card_powerset,card_range,
      Nat.cast_pow,Nat.cast_ofNat] at hk
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card hcover).trans card_biUnion_le)) (by positivity)).trans hk
  exact (not_lt.mpr (show 4^r ≤ (2:ℝ)^r from le_of_mul_le_mul_left
    (by rwa [mul_comm (P.card:ℝ) ((2:ℝ)^r)]) hp))
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) hr.ne')

end
end PolyDiam.Short

end

-- PolyListPruning
section

/-! # Frequent arrows and an adaptive search
A state consists of the still possible words. No uniformity of the
number of children is needed. -/
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def preimages (A : Finset (Perm V)) (F : Finset V) (x : V) : Finset V := by
  classical
  exact F.filter fun y => ∃ v ∈ A, v y = x

omit [Fintype V] in
theorem mem_preimages {A : Finset (Perm V)} {F : Finset V} {x y : V} :
    y ∈ preimages A F x ↔ y ∈ F ∧ ∃ v ∈ A, v y = x := by classical simp [preimages]

def slot (D : Finset (Perm V)) (x y : V) : Finset (Perm V) :=
  D.filter fun v => v y = x

def freq (D : Finset (Perm V)) (F : Finset V) (x : V) : Finset V :=
  F.filter fun y => D.card ≤ (Fintype.card V)^3 * (slot D x y).card

theorem trim_freq (hn : 2 ≤ Fintype.card V) (D : Finset (Perm V)) (F : Finset V) :
    ∃ A ⊆ D, D.card ≤ 2*A.card ∧ ∀ x, preimages A F x ⊆ freq D F x := by
  classical
  let n := Fintype.card V
  let loss (p : V × V) := if D.card ≤ n^3 * (slot D p.1 p.2).card then ∅ else slot D p.1 p.2
  let B := univ.biUnion loss
  let A := D \ B
  have h (p) : n^3 * (loss p).card ≤ D.card := by
    unfold loss
    split
    · simp
    · omega
  have hl : 2*B.card ≤ D.card := by
    have he := sum_le_sum (s := univ) fun p _ => h p
    rw [← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_prod] at he
    have hn' : 2 ≤ n := hn
    apply le_of_mul_le_mul_left _ (by positivity : 0 < n*n)
    calc
      n*n*(2*B.card) ≤ n^3*B.card := by
        rw [show n^3*B.card = n*n*(n*B.card) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn')
      _ ≤ _ := (Nat.mul_le_mul_left _ card_biUnion_le).trans he
  refine ⟨A,sdiff_subset,?_,?_⟩
  · have he : D.card ≤ A.card + B.card := (card_le_card (show D ⊆ A ∪ B from by
      intro d hd
      by_cases hb : d ∈ B
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hd,hb⟩))).trans (card_union_le _ _)
    omega
  intro x y hy
  obtain ⟨hf,v,hv,e⟩ := mem_preimages.mp hy
  refine mem_filter.mpr ⟨hf,?_⟩
  by_contra hne
  apply (mem_sdiff.mp hv).2
  refine mem_biUnion.mpr ⟨(x,y),mem_univ _,?_⟩
  change v ∈ if D.card ≤ n^3 * (slot D x y).card then ∅ else slot D x y
  simp only [show ¬D.card ≤ n^3 * (slot D x y).card from hne,ite_false]
  exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1,e⟩

def pool (B : Finset (Perm V)) (p : Path V) (i : ℕ) : Finset (Perm V) := by
  classical
  exact B.filter fun v => ∀ j < i, v (p.2 j) = p.1 j

omit [Fintype V] in
theorem mem_pool {B : Finset (Perm V)} {v : Perm V} {p : Path V} {i : ℕ} :
    v ∈ pool B p i ↔ v ∈ B ∧ ∀ j < i, v (p.2 j) = p.1 j := by classical simp [pool]

def appendQA (p : Path V) (i : ℕ) (x y : V) : Path V :=
  (Function.update p.1 i x, Function.update p.2 i y)

omit [Fintype V] [DecidableEq V] in
theorem append_before (p : Path V) (i : ℕ) (x y : V) :
    Before (appendQA p i x y) p i := fun _ hj => Function.update_of_ne hj.ne _ _

omit [Fintype V] in
theorem append_pool (B : Finset (Perm V)) (p : Path V) (i : ℕ) (x y : V) :
    pool B (appendQA p i x y) (i+1) = slot (pool B p i) x y := by
  ext v
  simp only [slot,mem_filter,mem_pool,appendQA]
  refine ⟨fun h => ⟨⟨h.1,?_⟩,?_⟩,fun h => ⟨h.1.1,?_⟩⟩
  · intro j hj
    simpa only [Function.update_of_ne hj.ne] using h.2 j (by omega)
  · simpa only [Function.update_self] using h.2 i (by omega)
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
    · simpa only [Function.update_of_ne h'.ne] using h.1.2 j h'
    · simpa only [Function.update_self] using h.2

structure Search (B : Finset (Perm V)) (F : Finset V) (M : ℝ)
    (P : Finset (Path V)) (i : ℕ) : Prop extends Tree P i where
  count : M^i ≤ P.card
  bound : ∀ p ∈ P, B.card ≤ (Fintype.card V)^(3*i) * (pool B p i).card
  label : ∀ p ∈ P, ∀ j < i, p.2 j ∈ F

variable {B : Finset (Perm V)} {F : Finset V} {M : ℝ} {P : Finset (Path V)} {i : ℕ}

theorem Search.witnesses (h : Search B F M P i) (hb : B.Nonempty) :
    Witnesses P i B F := by
  intro p hp
  have hpos := (card_pos.mpr hb).trans_le (h.bound p hp)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  exact ⟨h.label p hp,v,mem_pool.mp hv⟩

theorem Search.next (h : Search B F M P i) (hm : 0 ≤ M)
    (question : ∀ p ∈ P, ∃ x : V, M ≤ (freq (pool B p i) F x).card) :
    ∃ P', Search B F M P' (i+1) := by
  classical
  by_cases hP : P.Nonempty
  swap
  · have hzero : (P.card:ℝ) = 0 := by rw [not_nonempty_iff_eq_empty.mp hP]; simp
    have hx := h.count
    rw [hzero] at hx
    exact ⟨∅,⟨⟨by simp,by simp⟩,by simpa [pow_succ] using mul_nonpos_of_nonpos_of_nonneg hx hm,
      by simp,by simp⟩⟩
  obtain ⟨p₀,h₀⟩ := hP
  have : Nonempty V := ⟨p₀.1 0⟩
  choose! x hx using question
  let D (p : Path V) := freq (pool B p i) F (x p)
  let A (p : Path V) := (D p).image (appendQA p i (x p))
  let U := P.biUnion A
  have hprev (z) (hz : z ∈ U) :
      ∃ p ∈ P, ∃ y ∈ D p, z = appendQA p i (x p) y := by
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨p,hp,y,hy,rfl⟩
  have hdet (p) (hp : p ∈ P) (q) (hq : q ∈ P) (y z)
      (he : Before (appendQA p i (x p) y) (appendQA q i (x q) z) i) :
      p = q := h.det p hp q hq
    (((append_before _ _ _ _).symm.trans he).trans (append_before _ _ _ _))
  refine ⟨U,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · intro a ha b hb e
    obtain ⟨p,hp,y,_,rfl⟩ := hprev a ha
    obtain ⟨q,hq,z,_,rfl⟩ := hprev b hb
    obtain ⟨e,ey⟩ := before_step.mp e
    rw [hdet p hp q hq y z e]
    simp only [appendQA,Function.update_self] at ey
    rw [ey]
  · intro a ha b hb j hj e
    obtain ⟨p,hp,y,_,rfl⟩ := hprev a ha
    obtain ⟨q,hq,z,_,rfl⟩ := hprev b hb
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
    · have eh : Before p q j := by
        intro k hk
        simpa only [appendQA,Function.update_of_ne (hk.trans hj').ne] using e k hk
      simpa only [appendQA,Function.update_of_ne hj'.ne] using h.query p hp q hq j hj' eh
    · rw [hdet p hp q hq y z e]
      rfl
  · have hdis : (P : Set (Path V)).PairwiseDisjoint A := by
      intro p hp q hq hne
      refine disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      obtain ⟨u,_,he⟩ := mem_image.mp hz'
      exact hne (hdet p hp q hq y u (by rw [he]; exact fun _ _ => rfl))
    have hA (p) : (A p).card = (D p).card := by
      apply card_image_iff.mpr
      intro y _ z _ he
      simpa only [appendQA,Function.update_self] using congrArg (fun a => a.2 i) he
    unfold U
    rw [card_biUnion hdis,Nat.cast_sum,pow_succ]
    refine (mul_le_mul_of_nonneg_right h.count hm).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => by rw [hA p]; exact hx p hp
  · intro z hz
    obtain ⟨p,hp,y,hy,rfl⟩ := hprev z hz
    rw [append_pool,Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_assoc]
    exact (h.bound p hp).trans (Nat.mul_le_mul_left _ (mem_filter.mp hy).2)
  · intro z hz j hj
    obtain ⟨p,hp,y,hy,rfl⟩ := hprev z hz
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
    · simpa only [appendQA,Function.update_of_ne hj'.ne] using h.label p hp j hj'
    · simpa only [appendQA,Function.update_self] using (mem_filter.mp hy).1

end
end PolyDiam.Short

end

-- PolyListSearch
section

/-! # The inverse-list conclusion from a bound at each length (A18) -/
namespace PolyDiam.Short
open Finset Real Equiv
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {B : Finset (Perm V)} {F : Finset V}

theorem inverse_search (hn : 2 ≤ Fintype.card V) (hb : B.Nonempty) {M R Q C : ℝ}
    (hM : 0 < M) (hQ : 1 ≤ Q) 
    (ho : Options B F R) {r : ℕ} (hr : 0 < r)
    (hcost : ∀ i < r, 2*(Fintype.card V:ℝ)^(3*i)*C ≤ B.card)
    (hmask : ∀ j : ℕ, (Fintype.card V:ℝ)^j * (R*Q^r) * 4^r ≤ M^r ∨ R*4^r ≤ Q^j) :
    ∃ A ⊆ B, C ≤ A.card ∧ ∀ x, ((preimages A F x).card:ℝ) ≤ M := by
  classical
  by_contra! bad
  have hstart : ∃ v : V, True := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact ⟨v,trivial⟩
  have H : ∀ i ≤ r, ∃ P, Search B F M P i := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨v,_⟩ := hstart
      let p : Path V := (fun _ => v,fun _ => v)
      have hpool : pool B p 0 = B := by ext; simp [mem_pool]
      exact ⟨{p},⟨⟨by simp,by simp⟩,by simp,by simp [hpool],by simp⟩⟩
    | succ i ih =>
      obtain ⟨P,h⟩ := ih (by omega)
      refine h.next hM.le ?_
      intro p hp
      obtain ⟨A,hA,ht,hs⟩ := trim_freq hn (pool B p i) F
      have hk : C ≤ A.card := by
        have hpos : 0 < 2*(Fintype.card V:ℝ)^(3*i) := by
          have : 0 < Fintype.card V := by omega
          positivity
        apply le_of_mul_le_mul_left _ hpos
        refine (hcost i hi).trans ?_
        rw [mul_comm (2:ℝ),mul_assoc]
        exact_mod_cast (h.bound p hp).trans (Nat.mul_le_mul_left _ ht)
      obtain ⟨x,hx⟩ := bad A (hA.trans (filter_subset _ _)) hk
      exact ⟨x,hx.le.trans (Nat.cast_le.mpr (card_le_card (hs x)))⟩
  obtain ⟨P,hp⟩ := H r le_rfl
  exact no_tree hp.toTree (hp.witnesses hb) ho hQ hr
    ((pow_pos hM r).trans_le hp.count) (fun j => (hmask j).imp_left fun h => h.trans hp.count)

def kappa : ℝ := 1 / 10^182
def theta : ℝ := 1 / 10^370
def optExp : ℝ := 1 / 10^738
def zeta : ℝ := 1 / 10^740
def rho : ℝ := 1 / 10^746
def powerBudget : ℕ := 3*10^21+8
def samples : ℕ := 10^183

theorem kappa_pos : 0 < kappa := by norm_num [kappa]
theorem theta_pos : 0 < theta := by norm_num [theta]
theorem rho_pos : 0 < rho := by norm_num [rho]

set_option exponentiation.threshold 2048 in
theorem search_numbers {n B : ℝ} (hn : 0 < n) (hl : 10^1000 ≤ log n) (hb : n ≤ B) :
    ∃ r : ℕ, 0 < r ∧ (∀ i < r, 2*n^(3*i)*B^(1-theta) ≤ B) ∧
    ∀ j : ℕ, n^j * (B^optExp*(n^(kappa/2))^r) * 4^r ≤ (n^kappa)^r ∨
      B^optExp * 4^r ≤ (n^(kappa/2))^j := by
  have hB := hn.trans_le hb
  have hlp : 0 < log n := (by norm_num : (0:ℝ) < 10^1000).trans_le hl
  have hbl := log_le_log hn hb
  let a := theta * log B / (4 * log n)
  have ha : 0 < a := div_pos (mul_pos theta_pos (hlp.trans_le hbl)) (by positivity)
  let r := ⌈a⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr ha
  have h₁ : theta * log B ≤ (r:ℝ) * (4 * log n) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil a)
  have h₂ : (4:ℝ) ≤ theta*log B :=
    (by norm_num [theta] : (4:ℝ) ≤ theta*(10^1000)).trans
      (mul_le_mul_of_nonneg_left (hl.trans hbl) theta_pos.le)
  refine ⟨r,hr,?_,?_⟩
  · intro i hi
    have hx : (i:ℝ) < a := Nat.lt_ceil.mp hi
    have hx' := (lt_div_iff₀ (by positivity : 0 < 4*log n)).mp hx
    rw [← log_le_log_iff (by positivity) hB,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_rpow hB]
    push_cast
    linarith only [hx',h₂,log_two_lt_d9]
  intro j
  have h₄ : log 4 ≤ 3 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog : (10:ℝ)^1000*r ≤ (r:ℝ)*log n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg r)
  by_cases hj : (j:ℝ) ≤ kappa/4*r
  · left
    have ht := mul_le_mul_of_nonneg_right hj hlp.le
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow hB,log_pow,log_rpow hn,log_pow,log_pow,log_rpow hn]
    unfold kappa optExp at *
    unfold theta at h₁
    linarith only [h₁,h₃,hlog,ht,Nat.cast_nonneg (α:=ℝ) r]
  · right
    have ht := mul_le_mul_of_nonneg_right (lt_of_not_ge hj).le hlp.le
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow hB,log_pow,log_pow,log_rpow hn]
    unfold kappa optExp at *
    unfold theta at h₁
    linarith only [h₁,h₃,hlog,ht,Nat.cast_nonneg (α:=ℝ) r]

theorem inverse_lists (hn : 2 ≤ Fintype.card V)
    (hl : 10^1000 ≤ log (Fintype.card V)) (hb : Fintype.card V ≤ B.card)
    (ho : Options B F ((B.card:ℝ)^optExp)) :
    ∃ A ⊆ B, (B.card:ℝ)^(1-theta) ≤ A.card ∧
      ∀ x, ((preimages A F x).card:ℝ) ≤ (Fintype.card V:ℝ)^kappa := by
  have hn' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  obtain ⟨r,hr,hcost,hmask⟩ := search_numbers hn' hl (Nat.cast_le.mpr hb)
  refine inverse_search hn ?_ ?_ ?_ ho hr hcost hmask
  · exact card_pos.mp (by omega)
  · positivity
  · exact one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Fintype.card V)) (half_pos kappa_pos).le

end
end PolyDiam.Short

end

-- PolyListCycle
section

/-! # Period classes and a weighted choice of length
Choosing the length maximizing length times population avoids all estimates
for the number of divisors. -/
namespace PolyDiam.Short
open Real Equiv Finset Seventeen
noncomputable section

def gap (l r : ℕ) := l / l.gcd r

theorem gap_pos {l : ℕ} (hl : 0 < l) (r : ℕ) : 0 < gap l r :=
  Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left l r)) (Nat.gcd_pos_of_pos_left _ hl)

theorem gap_mul (l r : ℕ) : gap l r * r = l.lcm r := by
  rw [Nat.lcm_eq_mul_div,mul_comm l r,Nat.mul_div_assoc r (Nat.gcd_dvd_left l r)]
  exact Nat.mul_comm _ _

theorem gap_cross (l r : ℕ) : gap l r * r = gap r l * l := by
  rw [gap_mul,gap_mul,Nat.lcm_comm]

theorem gap_injective {l : ℕ} (hl : 0 < l) :
    Function.Injective (fun r => (gap l r,gap r l)) := by
  intro r s h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  apply Nat.eq_of_mul_eq_mul_left (gap_pos hl r)
  rw [gap_cross,f,e,gap_cross]

variable {V : Type} [Fintype V] [DecidableEq V]

def period (h : Perm V) (x : V) := orderOf (h.cycleOf x)

def bands (h : Perm V) := univ.image (period h)

def cyc (h : Perm V) (r : ℕ) := univ.filter fun x => period h x = r

def near (h : Perm V) (l : ℕ) (Q : ℝ) :=
  univ.filter fun x => (gap l (period h x):ℝ) ≤ Q^2

theorem period_mem (h : Perm V) (x : V) : period h x ∈ bands h :=
  mem_image_of_mem _ (mem_univ _)

theorem period_pos (h : Perm V) (x : V) : 0 < period h x := orderOf_pos _

theorem band_info {h : Perm V} {r : ℕ} (hr : r ∈ bands h) :
    1 ≤ r ∧ r ≤ Fintype.card V ∧ r ≤ (cyc h r).card := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  refine ⟨period_pos h x,Seventeen.period_le h x,?_⟩
  have hc := Seventeen.period_class h 0 x (by simp)
  simp at hc
  exact hc

theorem period_fixed (h : Perm V) (x : V) (j : ℕ) :
    (h^j) x = x ↔ period h x ∣ j := power_fixes h x j

theorem period_shift (h : Perm V) (x : V) (j : ℕ) : period h ((h^j) x) = period h x := by
  have he (k : ℕ) : period h ((h^j) x) ∣ k ↔ period h x ∣ k := by
    rw [← period_fixed,← period_fixed,← Perm.mul_apply,← pow_add,add_comm,pow_add,
      Perm.mul_apply,Equiv.apply_eq_iff_eq]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

theorem period_under {h a : Perm V} (ha : a * h = h * a) (x : V) :
    period h (a x) = period h x := by
  have hc : Commute a h := ha
  have he (k : ℕ) : period h (a x) ∣ k ↔ period h x ∣ k := by
    rw [← period_fixed,← period_fixed,← Perm.mul_apply,← (hc.pow_right k).eq,
      Perm.mul_apply,Equiv.apply_eq_iff_eq]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

theorem sum_bands (h : Perm V) (U : Finset ℕ) :
    (∑ r ∈ U, ((cyc h r).card:ℝ)) =
    ((univ.filter fun x => period h x ∈ U).card:ℝ) := by
  unfold cyc
  exact_mod_cast sum_card_fiberwise_eq_card_filter univ U (period h)

theorem sum_bands_total (h : Perm V) :
    (∑ r ∈ bands h, ((cyc h r).card:ℝ)) = Fintype.card V := by
  rw [sum_bands,filter_eq_self.mpr (fun x _ => period_mem h x),card_univ]

theorem near_size {h : Perm V} {l : ℕ} {Q : ℝ} (hl : l ∈ bands h)
    (hq : (∑ k ∈ Icc 1 (Fintype.card V), (k:ℝ)⁻¹) ≤ Q)
    (hmax : ∀ r ∈ bands h, r*(cyc h r).card ≤ l*(cyc h l).card) :
    ((near h l Q).card:ℝ) ≤ (cyc h l).card * Q^5 := by
  let n := Fintype.card V
  let f := (cyc h l).card
  let D := (bands h).filter fun r => (gap l r:ℝ) ≤ Q^2
  let m := ⌊Q^2⌋₊
  have hl' := (band_info hl).1
  have hq' : 0 ≤ Q := (sum_nonneg fun _ _ => by positivity).trans hq
  have hD : (∑ r ∈ D, ((cyc h r).card:ℝ)) = (near h l Q).card := by
    rw [sum_bands]
    have he : univ.filter (fun x => period h x ∈ D) = near h l Q := by
      ext x
      simp [D,period_mem,near]
    rw [he]
  let g (p : ℕ × ℕ) : ℝ := (f*Q^2) * (p.2:ℝ)⁻¹
  rw [← hD]
  calc
    _ ≤ ∑ p ∈ Icc 1 m ×ˢ Icc 1 n, g p := by
      apply sum_le_sum_of_injOn (fun r => (gap l r,gap r l)) (gap_injective hl').injOn
      · refine image_subset_iff.mpr ?_
        intro r hr
        obtain ⟨hr,hb⟩ := mem_filter.mp hr
        obtain ⟨hp,hu,_⟩ := band_info hr
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨gap_pos hl' _,Nat.le_floor hb⟩,
          mem_Icc.mpr ⟨gap_pos hp _,(Nat.div_le_self _ _).trans hu⟩⟩
      · intro r hr
        obtain ⟨hr,hb⟩ := mem_filter.mp hr
        have hp := (band_info hr).1
        have hu : (cyc h r).card * gap r l ≤ f * gap l r := by
          apply Nat.le_of_mul_le_mul_left _ hl'
          calc
            _ = (gap l r) * (r * (cyc h r).card) := by
              rw [← mul_assoc (gap l r),gap_cross l r]
              ring
            _ ≤ _ := (Nat.mul_le_mul_left _ (hmax r hr)).trans_eq (by unfold f; ring)
        unfold g
        rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr (gap_pos hp _))]
        exact (show ((cyc h r).card:ℝ)*gap r l ≤ (f:ℝ)*gap l r by exact_mod_cast hu).trans
          (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
      · intro p _ _
        unfold g
        positivity
    _ = (m:ℝ) * ((f*Q^2) * ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹) := by
      simp only [sum_product,g,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel]
      ring
    _ ≤ Q^2 * ((f*Q^2) * Q) := mul_le_mul (Nat.floor_le (sq_nonneg Q))
      (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity) (by positivity)
    _ = _ := by unfold f; ring

theorem best_length (h : Perm V) {Q : ℝ} (hn : 0 < Fintype.card V)
    (hq : (∑ k ∈ Icc 1 (Fintype.card V), (k:ℝ)⁻¹) ≤ Q) :
    ∃ l ∈ bands h, (Fintype.card V:ℝ) ≤ ((cyc h l).card:ℝ)^2*Q ∧
      ((near h l Q).card:ℝ) ≤ (cyc h l).card * Q^5 := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨l,hl,hm⟩ := exists_max_image (bands h) (fun r => r*(cyc h r).card)
    ⟨period h x,period_mem _ _⟩
  refine ⟨l,hl,?_,near_size hl hq hm⟩
  let f := (cyc h l).card
  rw [← sum_bands_total h]
  calc
    _ ≤ ∑ r ∈ bands h, (f:ℝ)^2 * (r:ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro r hr
      rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr (band_info hr).1)]
      have hu : (cyc h r).card * r ≤ f^2 := by
        rw [mul_comm,sq]
        exact (hm r hr).trans (Nat.mul_le_mul_right _ (band_info hl).2.2)
      exact_mod_cast hu
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hq) (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg
        (fun r hr => mem_Icc.mpr ⟨(band_info hr).1,(band_info hr).2.1⟩)
        (fun _ _ _ => by positivity)

end
end PolyDiam.Short

end

-- PolyListShift
section

/-! # A random power and one inverse-list test
Code a successful exponent by its residue on the first cycle, the image
on the second cycle and its quotient by the common period. -/
namespace PolyDiam.Short
open Finset Equiv Real
noncomputable section

theorem fibres_real {U V : Type} [DecidableEq V] {A : Finset U} {B : Finset V}
    (f : U → V) (hf : ∀ a ∈ A, f a ∈ B) {R : ℝ}
    (hb : ∀ b ∈ B, ((A.filter fun a => f a = b).card:ℝ) ≤ R) :
    (A.card:ℝ) ≤ B.card * R := by
  have he := sum_le_card_nsmul B (fun b => ((A.filter fun a => f a = b).card:ℝ)) R hb
  rwa [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr hf,nsmul_eq_mul] at he

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pow_eq_mod (h : Perm V) (x : V) (j : ℕ) :
    (h^j) x = (h^(j % period h x)) x := by
  have hd := (period_fixed h x (period h x * (j / period h x))).mpr (dvd_mul_right _ _)
  calc
    _ = (h^(j % period h x + period h x * (j / period h x))) x := by
      rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,Perm.mul_apply,hd]

theorem diff_period (h : Perm V) {x : V} {a b : ℕ} (ha : a ≤ b)
    (he : (h^a) x = (h^b) x) : period h x ∣ b-a := by
  apply (period_fixed _ _ _).mp
  apply (h^a).injective
  rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le ha,he]

theorem pair_code {h : Perm V} {x y : V} {a b : ℕ}
    (hr : a % period h x = b % period h x)
    (hy : (h^a) y = (h^b) y)
    (hq : a / (period h y).lcm (period h x) = b / (period h y).lcm (period h x)) :
    a = b := by
  let L := (period h y).lcm (period h x)
  have hx : (h^a) x = (h^b) x := by rw [pow_eq_mod h x a,pow_eq_mod h x b,hr]
  have H (i j : ℕ) (hi : i ≤ j) (hx : (h^i) x = (h^j) x) (hy : (h^i) y = (h^j) y) :
      i % L = j % L :=
    (Nat.modEq_iff_dvd' hi).mpr (Nat.lcm_dvd (diff_period _ hi hy) (diff_period _ hi hx))
  have hm : a % L = b % L := by
    rcases le_total a b with e|e
    · exact H a b e hx hy
    · exact (H b a e hx.symm hy.symm).symm
  calc
    _ = a % L + L * (a / L) := (Nat.mod_add_div a L).symm
    _ = _ := by
      change a / L = b / L at hq
      rw [hm,hq,Nat.mod_add_div]

def passes (A : Finset (Perm V)) (F : Finset V) (h c : Perm V) (x y : V) (j : ℕ) : Prop :=
  (h^j) y ∈ preimages A F (c ((h^j) x))

def allowed (A : Finset (Perm V)) (F : Finset V) (h c : Perm V) (x y : V) (N : ℕ) :
    Finset (Fin N) := by
  classical
  exact univ.filter fun j => passes A F h c x y j.val

omit [Fintype V] in
theorem mem_allowed {A : Finset (Perm V)} {F : Finset V} {h c : Perm V}
    {x y : V} {N : ℕ} {j : Fin N} :
    j ∈ allowed A F h c x y N ↔ passes A F h c x y j.val := by
  classical
  simp [allowed]

theorem single_test {A : Finset (Perm V)} {F : Finset V} {Q : ℝ}
    (hl : ∀ z, ((preimages A F z).card:ℝ) ≤ Q)
    (h c : Perm V) (x y : V) (N : ℕ) :
    ((allowed A F h c x y N).card:ℝ) ≤
      (((period h x * (N / (period h y).lcm (period h x) + 1) : ℕ):ℝ)) * Q := by
  let r := period h x
  let L := (period h y).lcm r
  let f (j : Fin N) := (j.val % r,j.val / L)
  let B := range r ×ˢ range (N/L+1)
  have hb : r * (N / L + 1) = B.card := by simp [B]
  change _ ≤ ((r * (N / L + 1):ℕ):ℝ) * Q
  rw [hb]
  apply fibres_real f
  · intro j _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (period_pos h x)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le))⟩
  intro b _
  refine le_trans ?_ (hl (c ((h^b.1) x)))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun j : Fin N => (h^j.val) y)
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hr : j.val % period h x = b.1 := congrArg Prod.fst he
    have hpass := mem_allowed.mp hj
    unfold passes at hpass
    rw [pow_eq_mod h x j.val,hr] at hpass
    exact hpass
  intro i hi j hj e
  have he : f i = f j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  exact Fin.ext (pair_code (x := x) (y := y) (h := h)
    (congrArg Prod.fst he) e (congrArg Prod.snd he))

theorem remote_test {A : Finset (Perm V)} {F : Finset V} {Q : ℝ}
    (hl : ∀ z, ((preimages A F z).card:ℝ) ≤ Q) (hq : 0 < Q)
    (h c : Perm V) {l : ℕ} {x y : V} (hx : x ∉ near h l Q) (hy : y ∈ cyc h l) :
    let N := (Fintype.card V)^2
    ((allowed A F h c x y N).card:ℝ) ≤ (N:ℝ) * (2/Q) := by
  intro N
  let L := (period h y).lcm (period h x)
  let d := period h x * (N/L+1)
  have hL : L ≤ N := (Nat.lcm_le_mul (period_pos h y) (period_pos h x)).trans
    ((Nat.mul_le_mul (Seventeen.period_le h y) (Seventeen.period_le h x)).trans_eq (sq _).symm)
  have hg : Q^2 ≤ (gap (period h y) (period h x):ℝ) := by
    rw [(mem_filter.mp hy).2]
    exact (lt_of_not_ge (fun h' => hx (mem_filter.mpr ⟨mem_univ _,h'⟩))).le
  have hd : d * gap (period h y) (period h x) ≤ N * 2 := by
    unfold d
    rw [mul_comm (period h x),mul_assoc,mul_comm (period h x),gap_mul,add_mul,one_mul]
    change N / L * L + L ≤ N * 2
    rw [mul_two]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hL
  refine (single_test hl h c x y N).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ hq,mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg d)).trans (by exact_mod_cast hd)

end
end PolyDiam.Short

end

-- PolyListTrials
section

/-! # A common choice of powers
All independent choices are counted as functions into finite sets. -/
namespace PolyDiam.Short
open Finset Equiv Real
noncomputable section

theorem average_good {D J : Type} [Fintype D] [Fintype J] [Nonempty J] [DecidableEq D] (G : J → Finset D)
    (h : ∀ d, Fintype.card J ≤ 2 * (univ.filter fun j => d ∈ G j).card)
    :
    ∃ j, Fintype.card D ≤ 2*(G j).card := by
  classical
  have hh := sum_le_sum (s := univ) fun d _ => h d
  have he (j : J) : (∑ d, if d ∈ G j then (1:ℕ) else 0) = (G j).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp
  have hf (d : D) : (univ.filter fun j => d ∈ G j).card =
      ∑ j, if d ∈ G j then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp_rw [hf] at hh
  rw [sum_const,smul_eq_mul,card_univ,← mul_sum,sum_comm] at hh
  simp_rw [he] at hh
  have h' : ∑ _j : J, Fintype.card D ≤ ∑ j, 2*(G j).card := by
    rw [sum_const,smul_eq_mul,card_univ,mul_comm,← mul_sum]
    exact hh
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty h'
  exact ⟨j,hj⟩

theorem good_records {D J R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype J] [Nonempty J] [Fintype R] [DecidableEq R] (G : J → Finset D)
    (key : J → D → R)
    (h : ∀ d, Fintype.card J ≤ 2 * (univ.filter fun j => d ∈ G j).card) :
    ∃ j, ∃ d ∈ G j, Fintype.card D ≤ 2 * Fintype.card R *
      ((G j).filter fun z => key j z = key j d).card := by
  obtain ⟨j,hj⟩ := average_good G h
  let H (r : R) := (G j).filter fun z => key j z = r
  have hsum : ∑ _r : R, Fintype.card D ≤
      ∑ r, 2 * Fintype.card R * (H r).card := by
    unfold H
    rw [sum_const,smul_eq_mul,card_univ,← mul_sum,sum_card_fiberwise_eq_card_filter]
    simp only [mem_univ,filter_true]
    rw [mul_comm 2 (Fintype.card R),mul_assoc]
    exact Nat.mul_le_mul_left _ hj
  have hD := Fintype.card_pos (α := D)
  have : Nonempty R := ⟨key j (Classical.arbitrary D)⟩
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le univ_nonempty hsum
  obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hD.trans_le hr))
  refine ⟨j,d,(mem_filter.mp hd).1,?_⟩
  rw [(mem_filter.mp hd).2]
  exact hr

theorem joint_count {b N : ℕ} (C : Fin b → Finset (Fin N)) {L : ℝ}
    (h : ∀ i, ((C i).card:ℝ) ≤ L) :
    ((univ.filter fun j : Fin b → Fin N => ∀ i, j i ∈ C i).card:ℝ) ≤ L^b := by
  let T := univ.filter fun j : Fin b → Fin N => ∀ i, j i ∈ C i
  let f (j : ↥T) : (i : Fin b) → ↥(C i) := fun i => ⟨j.val i,(mem_filter.mp j.property).2 i⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_pi,Fintype.card_coe] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_prod]
  have h' := prod_le_real_short (s := univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (C i).card)
    (fun i _ => h i)
  simpa only [prod_const,card_univ,Fintype.card_fin] using h'

variable {V : Type} [Fintype V] [DecidableEq V] {b : ℕ}

abbrev Trial (A : Finset (Perm V)) (b : ℕ) := ↥A × (Fin b → ↥A)
abbrev Rolls (V : Type) [Fintype V] (b : ℕ) := Fin b → Fin ((Fintype.card V)^2)

def clean {A : Finset (Perm V)} (h : Perm V) (l : ℕ) (Q : ℝ)
    (c : Trial A b) (j : Rolls V b) : Prop :=
  ∀ x, x ∉ near h l Q → ∀ y ∈ cyc h l, ¬∀ i,
    passes A (cyc h l) h (c.2 i).val x y (j i).val

def good (A : Finset (Perm V)) (h : Perm V) (l : ℕ) (Q : ℝ)
    (j : Rolls V b) : Finset (Trial A b) := by
  classical
  exact univ.filter fun c => clean h l Q c j

theorem mem_good {A : Finset (Perm V)} {h : Perm V} {l : ℕ} {Q : ℝ}
    {c : Trial A b} {j : Rolls V b} :
    c ∈ good A h l Q j ↔ clean h l Q c j := by classical simp [good]

theorem clean_count {A : Finset (Perm V)} {h : Perm V} {l : ℕ} {Q : ℝ}
    (hl : ∀ z, ((preimages A (cyc h l) z).card:ℝ) ≤ Q) (hq : 0 < Q)
    (hb : 2*(Fintype.card V:ℝ)^2 * (2/Q)^b ≤ 1)
    (c : Trial A b) :
    Fintype.card (Rolls V b) ≤ 2 * (univ.filter fun j : Rolls V b => c ∈ good A h l Q j).card := by
  classical
  let N := (Fintype.card V)^2
  let J := Rolls V b
  let T := ((near h l Q)ᶜ ×ˢ cyc h l)
  let C (p : V × V) (i : Fin b) := allowed A (cyc h l) h (c.2 i).val p.1 p.2 N
  let bad (p : V × V) := univ.filter fun j : J => ∀ i, j i ∈ C p i
  let B := univ.filter fun j : Rolls V b => ¬ c ∈ good A h l Q j
  have he : B ⊆ T.biUnion bad := by
    intro j hj
    have hn := mt mem_good.mpr (mem_filter.mp hj).2
    unfold clean at hn
    push Not at hn
    obtain ⟨x,hx,y,hy,he⟩ := hn
    exact mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨mem_compl.mpr hx,hy⟩,
      mem_filter.mpr ⟨mem_univ _,fun i => mem_allowed.mpr (he i)⟩⟩
  have hbad : 2*(B.card:ℝ) ≤ (Fintype.card J:ℝ) := by
    have hc (p) (hp : p ∈ T) : ((bad p).card:ℝ) ≤ ((N:ℝ)*(2/Q))^b := by
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact joint_count (C p) fun i => remote_test hl hq h (c.2 i).val (mem_compl.mp hx) hy
    have hT : T.card ≤ (Fintype.card V)^2 := by
      simpa only [Fintype.card_prod,sq] using card_le_univ T
    have hm : (B.card:ℝ) ≤ T.card * ((N:ℝ)*(2/Q))^b := by
      refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
      rw [Nat.cast_sum,← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hc
    have ht : (T.card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by exact_mod_cast hT
    calc
      _ ≤ 2*((Fintype.card V:ℝ)^2 * ((N:ℝ)*(2/Q))^b) := mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_right ht (by positivity))) (by norm_num)
      _ = (2*(Fintype.card V:ℝ)^2*(2/Q)^b)*(N:ℝ)^b := by rw [mul_pow]; ring
      _ ≤ (N:ℝ)^b := mul_le_of_le_one_left (by positivity) hb
      _ = _ := by simp only [J,Rolls,N,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hbad' : 2*B.card ≤ Fintype.card (Rolls V b) := by exact_mod_cast hbad
  have hsum := card_filter_add_card_filter_not (s := univ)
    (fun j : Rolls V b => c ∈ good A h l Q j)
  rw [card_univ] at hsum
  change _ + B.card = _ at hsum
  omega

end
end PolyDiam.Short

end
