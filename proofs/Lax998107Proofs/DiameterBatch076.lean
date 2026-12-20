import Lax998107Proofs.PolyFramework
import Lax998107Proofs.PolyFixingTuples
import Lax998107Proofs.DiameterBatch067
import Lax998107Proofs.PolyPartialInjection

namespace Lax998107Proofs

-- PolyConditionalMoment.lean
section

-- PolyDeferredTest
section

/-! # Comparing the two experiments, A24–25 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}

def TestBound (p : Prob V) (E : Finset V) (b m : ℕ) (δ : ℝ) : Prop :=
  ∀ (R : Tuple V b) (B : Finset V), B.card ≤ m → (∀ j, R j ∉ B) →
    ∀ F : Perm V → Perm V → ℝ, (∀ h g, |F h g| ≤ 1) →
    (∀ h g g' : Perm V, (∀ x ∈ B, g x = g' x) → F h g = F h g') →
    |p.E (fun h => p.E (fun g => ManyStep.gate (E.image h) (onTuple b g R) * F h g)) -
      p.E (fun h => (Prob.unif V).E (fun g => ManyStep.gate (E.image h) (onTuple b g R) * F h g))| ≤
      rho b E * δ

def Comparison (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (σ : Prob X) (k : ℕ) (E : Finset X),
    let n := Fintype.card X
    n₀ ≤ n → 100000000 ≤ log n → mark n ≤ k → (k:ℝ) ≤ PolyDiam.gate n →
      Precise σ k → (n:ℝ)^((49:ℝ)/100) ≤ E.card →
      TestBound σ E (k/4) (k - k/4 + 4*(k/100000)) ((n:ℝ)^(-(k:ℝ)/100))

end
end PolyDiam.Deferred


end

-- PolyDeferredCS
section

/-! # Cauchy estimates for finite expectations -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {X Y Z I : Type} [Fintype X]

/-- Pass a pointwise quadratic estimate through a finite expectation. -/
lemma average_sq (μ : Mean X) (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x)^2 ≤ u x * v x) :
    (μ.E f)^2 ≤ μ.E u * μ.E v := by
  let a (x : X) := √(μ.w x * u x)
  let b (x : X) := √(μ.w x * v x)
  have ha (x) : a x ^ 2 = μ.w x * u x := sq_sqrt (mul_nonneg (μ.nn _) (hu _))
  have hb (x) : b x ^ 2 = μ.w x * v x := sq_sqrt (mul_nonneg (μ.nn _) (hv _))
  have ht : |μ.E f| ≤ ∑ x, a x * b x := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rw [sq_abs,mul_pow,mul_pow,ha,hb]
    have hh := mul_le_mul_of_nonneg_left (hf x) (sq_nonneg (μ.w x))
    exact hh.trans_eq (by ring)
  have hh := sum_mul_sq_le_sq_mul_sq univ a b
  simp_rw [ha,hb] at hh
  exact (sq_abs (μ.E f)).symm.trans_le
    ((pow_le_pow_left₀ (abs_nonneg _) ht 2).trans hh)

lemma average_fourth (μ : Mean X) (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x)^4 ≤ (u x)^2 * v x) :
    (μ.E f)^4 ≤ (μ.E u)^2 * μ.E v := by
  have bound (x) : f x^2 ≤ u x * √(v x) := by
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hu _) (sqrt_nonneg _))).mp
    rw [mul_pow,sq_sqrt (hv _),← pow_mul]
    exact hf _
  have h := average_sq μ f u _ hu (fun _ => sqrt_nonneg _) bound
  have hs := μ.squares (fun x => √(v x))
  simp_rw [sq_sqrt (hv _)] at hs
  rw [show 4 = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

lemma mean_products (μ : Mean X) (a b : X → ℝ) :
    (μ.E fun x => a x*b x)^2 ≤ (μ.E fun x => a x^2) * μ.E (fun x => b x^2) :=
  average_sq μ _ _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow ..).le)

lemma sum_sq (f u v : X → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, (f x)^2 ≤ u x * v x) :
    (∑ x, f x)^2 ≤ (∑ x, u x) * ∑ x, v x := by
  cases isEmpty_or_nonempty X with
  | inl h => simp [sum_of_isEmpty]
  | inr h =>
    have h₀ := average_sq Mean.uniform f u v hu hv hf
    rw [Mean.all,Mean.all,Mean.all,div_pow,div_mul_div_comm,← _root_.sq] at h₀
    exact (div_le_div_iff_of_pos_right (by positivity)).mp h₀

end
end PolyDiam.Deferred


end

-- PolyDraw
section

/-! # A uniform draw within a fibre -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y]

def pool (r : X → I) (x : X) := univ.filter fun y => r y = r x

lemma own (r : X → I) (x : X) : x ∈ pool r x := mem_filter.mpr ⟨mem_univ _,rfl⟩

lemma pos_pool (r : X → I) (x : X) : 0 < ((pool r x).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,own _ _⟩)

lemma pool_eq {r : X → I} {x y : X} (h : r y = r x) : pool r y = pool r x := by
  simp only [pool,h]

def draw (r : X → I) (x : X) : Mean X where
  w y := if r y = r x then ((pool r x).card:ℝ)⁻¹ else 0
  nn _ := by split <;> positivity
  total := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (pos_pool r x).ne'

lemma draw_E (r : X → I) (x : X) (f : X → ℝ) :
    (draw r x).E f = ((pool r x).card:ℝ)⁻¹ * ∑ y ∈ pool r x, f y := by
  simp only [Mean.E,draw,ite_mul,zero_mul,← sum_filter,← mul_sum,pool]

lemma draw_only {r : X → I} {x y : X} (h : (draw r x).w y ≠ 0) : r y = r x :=
  by_contra fun e => h (if_neg e)

lemma draw_same {r : X → I} {x y : X} (h : r y = r x) : draw r y = draw r x := by
  unfold draw
  congr 1
  funext z
  simp only [h,pool_eq h]

lemma draw_symm (r : X → I) (x y : X) : (draw r x).w y = (draw r y).w x := by
  by_cases h : r y = r x
  · simp only [draw,h,pool_eq h,↓reduceIte]
  · simp only [draw,h,Ne.symm h,↓reduceIte]

lemma reroll [Nonempty X] (r : X → I) (f : X → ℝ) :
    Mean.uniform.E (fun x => (draw r x).E f) = Mean.uniform.E f := by
  rw [Mean.all,Mean.all]
  apply congrArg (· / (Fintype.card X:ℝ))
  unfold Mean.E
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [fun y => draw_symm r y x]
  rw [← sum_mul,(draw r x).total,one_mul]

def refineBy (r : X → I) (c : X → Y) (x : X) := (r x,c x)

lemma pool_finer (r : X → I) (c : X → Y) (x y : X) (hy : y ∈ pool r x) :
    pool (refineBy r c) y = (pool r x).filter fun z => c z = c y := by
  rw [← pool_eq (mem_filter.mp hy).2]
  ext z
  simp [pool,refineBy]

omit [Fintype X] in
lemma class_sum (A : Finset X) (c : X → Y) :
    ∑ x ∈ A, (((A.filter fun z => c z = c x).card:ℝ))⁻¹ = (A.image c).card := by
  rw [← sum_fiberwise_of_maps_to (t:=A.image c) (g:=c) (fun x hx => mem_image_of_mem c hx)]
  rw [show ((A.image c).card : ℝ) = ∑ _ ∈ A.image c, (1:ℝ) by simp]
  apply sum_congr rfl
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hp : (0:ℝ) < (A.filter fun z => c z = c x).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  rw [sum_congr rfl (fun z hz => by
    rw [(mem_filter.mp hz).2] : ∀ z ∈ A.filter (fun z => c z = c x),
      (((A.filter fun u => c u = c z).card:ℝ))⁻¹ = (((A.filter fun u => c u = c x).card:ℝ))⁻¹)]
  rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']

end
end PolyDiam.Deferred


end

-- PolyReveal
section

/-! # The cost of revealing extra information -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y]
variable (r : X → I) (c : X → Y)

def ratio (x : X) : ℝ :=
  (pool r x).card * ((pool (refineBy r c) x).card:ℝ)⁻¹

def weight (x y : X) := if c y = c x then ratio r c x else 0

lemma refine_draw (x : X) (f : X → ℝ) :
    (draw r x).E (fun y => weight r c x y * f y) = (draw (refineBy r c) x).E f := by
  unfold Mean.E
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc]
  apply congrArg (· * f y)
  by_cases h : r y = r x
  · by_cases he : c y = c x
    · have h₁ := pos_pool r x
      simp only [draw,weight,h,he,↓reduceIte,ratio,inv_mul_cancel_left₀ h₁.ne']
      simp [refineBy,h,he]
    · simp [draw,refineBy,weight,h,he]
  · simp [draw,h,refineBy]

lemma weight_sq (x : X) :
    (draw r x).E (fun y => weight r c x y ^ 2) = ratio r c x := by
  have e (y) : weight r c x y ^ 2 = weight r c x y * ratio r c x := by
    unfold weight
    split <;> ring
  simp_rw [e]
  rw [refine_draw,Mean.const]

lemma ratio_mean (x : X) :
    (draw r x).E (ratio r c) = ((pool r x).image c).card := by
  rw [draw_E,← class_sum]
  have h (y) (hy : y ∈ pool r x) : ratio r c y =
      (pool r x).card * (((pool r x).filter fun z => c z = c y).card:ℝ)⁻¹ := by
    rw [ratio,pool_eq (mem_filter.mp hy).2,pool_finer r c x y hy]
  rw [sum_congr rfl h,← mul_sum,inv_mul_cancel_left₀ (pos_pool r x).ne']

variable [Nonempty X]

/-- After the record r, the number of possibilities for c pays for forgetting
the equality of c on the two samples. -/
lemma forget {K : ℝ} (hl : ∀ x, (((pool r x).image c).card:ℝ) ≤ K)
    (F : X → X → ℝ) :
    (Mean.uniform.E (fun x => (draw (refineBy r c) x).E (F x)))^2 ≤
      K * Mean.uniform.E (fun x => (draw r x).E (fun y => F x y ^ 2)) := by
  let μ : Mean (X × X) := Mean.uniform.pair (draw r)
  have h := mean_products μ (fun z => weight r c z.1 z.2) (fun z => F z.1 z.2)
  simp only [μ,Mean.pair_E,refine_draw,weight_sq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Mean.nonneg _ fun _ =>
    Mean.nonneg _ fun _ => sq_nonneg _))
  rw [← reroll r]
  exact Mean.bounded _ fun x => (ratio_mean r c x).trans_le (hl x)

end
end PolyDiam.Deferred


end

-- PolyFourth
section

/-! # A fourth moment bound after revealing a short list of outputs -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {X Y Z I : Type} [Fintype X]
variable [DecidableEq I] [DecidableEq Y] [Fintype Z] [Nonempty X]

def conditional (r : X → I) (v : X → Z → ℝ) (x : X) (z : Z) :=
  (draw r x).E fun y => v y z

lemma conditional_test (r : X → I) (v u : X → Z → ℝ)
    (hu : ∀ x y, r y = r x → u y = u x) :
    Mean.uniform.E (fun x => ∑ z, conditional r v x z * u x z) =
    Mean.uniform.E (fun x => ∑ z, v x z * u x z) := by
  conv_rhs => rw [← reroll r]
  apply Mean.congr
  intro x
  rw [Mean.through]
  apply sum_congr rfl
  intro z _
  rw [conditional,← Mean.right]
  apply le_antisymm
  · exact Mean.mono_on _ fun y hy => by rw [hu x y (draw_only hy)]
  · exact Mean.mono_on _ fun y hy => by rw [hu x y (draw_only hy)]

lemma conditional_energy (r : X → I) (v : X → Z → ℝ) :
    Mean.uniform.E (fun x => ∑ z, (conditional r v x z)^2) =
    Mean.uniform.E (fun x => (draw r x).E fun y => ∑ z, v x z * v y z) := by
  simp_rw [_root_.sq]
  rw [conditional_test r v (conditional r v) (fun x y h => by funext z; rw [conditional, conditional, draw_same h])]
  apply Mean.congr
  intro x
  rw [Mean.through]
  exact sum_congr rfl fun _ _ => (Mean.left ..).symm

theorem fourth (r : X → I) (c : X → Y) (v : X → Z → ℝ) (u : Y → Z → ℝ)
    {K : ℝ} (hl : ∀ x, (((pool r x).image c).card:ℝ) ≤ K) :
    (Mean.uniform.E (fun x => ∑ z, v x z * u (c x) z))^4 ≤
      (Mean.uniform.E (fun x => ∑ z, u (c x) z ^ 2))^2 *
      (K * Mean.uniform.E (fun x => (draw r x).E fun y => (∑ z, v x z * v y z)^2)) := by
  let T := refineBy r c
  let a := conditional T v
  have he : ∀ x y, T y = T x → u (c y) = u (c x) :=
    fun _ _ hh => congrArg u (congrArg Prod.snd hh)
  have h := average_sq Mean.uniform (fun x => ∑ z, a x z * u (c x) z)
    (fun x => ∑ z, a x z ^ 2) (fun x => ∑ z, u (c x) z ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun x => sum_mul_sq_le_sq_mul_sq univ _ _)
  rw [show 4 = 2*2 by rfl,pow_mul,← conditional_test T v (fun x => u (c x)) he]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow,mul_comm,conditional_energy]
  exact mul_le_mul_of_nonneg_left (forget r c hl (fun x y => ∑ z, v x z * v y z)) (sq_nonneg _)

end
end PolyDiam.Deferred


end

-- PolyObserve
section

/-! # Information retained by the record on page A23 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}

structure Split (P : Tuple V i) (R : Tuple V b) (B : Finset V) : Prop where
  size : B.card = i-b
  inside : ∀ x ∈ B, ∃ j, P j = x
  apart : ∀ j, R j ∉ B
  hide : ∀ j, ∃ l, P l = R j
  cover : ∀ j, P j ∈ B ∨ ∃ l, R l = P j

omit [Fintype V] in
lemma split_prefix (P : Tuple V i) (hb : b ≤ i) :
    ∃ (R : Tuple V b) (B : Finset V), Split P R B := by
  let R := (Fin.castLEEmb hb).trans P
  let B := (univ.image P) \ (univ.image R)
  have f (j : Fin b) : ∃ l, P l = R j := ⟨Fin.castLE hb j,rfl⟩
  have sub : univ.image R ⊆ univ.image P := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ ((Fin.castLEEmb hb) j))
  refine ⟨R,B,?_,?_,?_,f,?_⟩
  · simp only [B,card_sdiff_of_subset sub,card_image_of_injective _ P.injective,
      card_image_of_injective _ R.injective,card_univ,Fintype.card_fin]
  · intro x hx
    simpa using (mem_sdiff.mp hx).1
  · intro j h
    exact (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))
  · intro j
    by_cases hx : P j ∈ univ.image R
    · right; simpa using hx
    exact Or.inl (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),hx⟩)

abbrev Sample (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) :=
  ↥(ball S W) × ↥A

def word (x : Sample S W A) := x.1.val

def code (h : Perm V) (x : Sample S W A) := word x * h * x.2.val⁻¹

def recKey (B : Finset V) (g h : Perm V) (x : Sample S W A) : Perm V × (↥B → V) :=
  (code h x,fun y => word x (g y))

def output (P : Tuple V i) (g : Perm V) (x : Sample S W A) :=
  onTuple i (word x*g) P

lemma code_word {x y : Sample S W A} (he : code h y = code h x) (hw : word y = word x) :
    y = x := by
  unfold code at he
  rw [hw] at he
  exact Prod.ext (Subtype.ext hw) (Subtype.ext (inv_injective (mul_left_cancel he)))

lemma code_eval (x : Sample S W A) (g h : Perm V) (v : V) :
    code h x (x.2.val (h⁻¹ (g v))) = word x (g v) := by
  simp [code,Perm.mul_apply]

lemma on_record {x y : Sample S W A} (e : recKey B g h y = recKey B g h x)
    {z : V} (hz : z ∈ B) : word y (g z) = word x (g z) :=
  congrFun (congrArg Prod.snd e) ⟨z,hz⟩

lemma directions {x y : Sample S W A} (hp : Split P R B)
    (e : recKey B g h y = recKey B g h x)
    (he : ∀ j, word y (g (R j)) = word x (g (R j))) :
    output P g y = output P g x := by
  apply Function.Embedding.ext
  intro j
  change word y (g (P j)) = word x (g (P j))
  rcases hp.cover j with hz|⟨l,hl⟩
  · exact on_record e hz
  rw [← hl,he]

end
end PolyDiam.Deferred


end

-- PolyLabel
section

/-! # The outputs left open by a record are few -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}

lemma pool_labels (hp : Split P R B)
    (he : ∀ j, (onTuple b g R) j ∈ E.image h)
    {L : ℝ} (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (x : Sample S W A) :
    (((pool (recKey B g h) x).image (output P g)).card:ℝ) ≤ L^b := by
  choose f hf using hp.hide
  let φ (Q : Tuple V i) (j : Fin b) := (code h x)⁻¹ (Q (f j))
  let T (j : Fin b) := A.image fun a => a (h⁻¹ (g (R j)))
  have hm (j) : h⁻¹ (g (R j)) ∈ E := by
    obtain ⟨z,hz,hz'⟩ := mem_image.mp (he j)
    change h z = g (R j) at hz'
    rw [← hz']; simpa using hz
  have hh (y : Sample S W A) (hy : y ∈ pool (recKey B g h) x) (j : Fin b) :
      φ (output P g y) j = y.2.val (h⁻¹ (g (R j))) := by
    have hcode : code h y = code h x := congrArg Prod.fst (mem_filter.mp hy).2
    change (code h x).symm (word y (g (P (f j)))) = _
    rw [← hcode,hf,← code_eval y g h (R j),Equiv.symm_apply_apply]
  have sub : ((pool (recKey B g h) x).image (output P g)).card ≤
      (Fintype.piFinset T).card := by
    apply card_le_card_of_injOn φ
    · intro Q hQ
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hQ
      exact Fintype.mem_piFinset.mpr fun j => mem_image.mpr ⟨_,y.2.property,(hh y hy j).symm⟩
    intro Q hQ Q' hQ' e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hQ
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hQ'
    apply directions hp ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    intro j
    have eq := (code h x).symm.injective (congrFun e j)
    change word y (g (P (f j))) = word z (g (P (f j))) at eq
    rwa [hf] at eq
  rw [Fintype.card_piFinset] at sub
  refine (Nat.cast_le.mpr sub).trans ?_
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _ : Fin b, L := by
      exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hl _ (hm j))
    _ = _ := by simp

lemma records_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W)
    (hh : h ∈ ball S W) (B : Finset V) (g : Perm V) :
    (univ.image (recKey (S:=S) (W:=W) (A:=A) B g h)).card ≤
      (ball S (30*W)).card * (Fintype.card V)^B.card := by
  have hc : univ.image (recKey (S:=S) (W:=W) (A:=A) B g h) ⊆
      ball S (30*W) ×ˢ (univ : Finset (↥B → V)) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have hx : word x ∈ ball S W := x.1.property
    have hy : x.2.val ∈ ball S W := ha x.2.property
    exact mem_product.mpr ⟨ball_mono (by omega : W+W+W ≤ 30*W)
      (WordBall.mul_mem (WordBall.mul_mem hx hh) (WordBall.inv_mem hs hy)),mem_univ _⟩
  simpa only [card_product,card_univ,Fintype.card_fun,Fintype.card_coe] using card_le_card hc

end
end PolyDiam.Deferred


end

-- PolySecond
section

/-! # The conditional second moment, A23 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma average_word (f : Perm V → ℝ) :
    Mean.uniform.E (fun x : Sample S W A => f (word x)) =
      (Mean.law (Five.ballLaw S W)).E f := by
  rw [Mean.all]
  simp only [Sample,word,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,Mean.E,Mean.law,Five.ballLaw,
    ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  rw [show (∑ x : ↥(ball S W), f x.val) = ∑ x ∈ ball S W, f x from Finset.sum_attach _ _]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=↥A))
  rw [Fintype.card_coe] at hp
  have hn : 0 < ((ball S W).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem S W⟩)
  field_simp

def quotient (x y : Sample S W A) := (word y)⁻¹ * word x

def second (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) [Nonempty ↥A]
    (B : Finset V) (v : Row V s) (h g : Perm V) :=
  Mean.uniform.E fun x : Sample S W A =>
    (draw (recKey B g h) x).E fun y =>
      (corr v v (g⁻¹ * quotient x y * g))^2

def workRow (S : Finset (Perm V)) (W : ℕ) (g : Perm V) (P : Tuple V i)
    (v : Row V s) (u : Rows V i s) :=
  (Mean.law (Five.ballLaw S W)).E fun d =>
    corr v (u (onTuple i (d*g) P)) (d*g)

def outputCost (S : Finset (Perm V)) (W : ℕ) (g : Perm V)
    (P : Tuple V i) (u : Rows V i s) :=
  (Mean.law (Five.ballLaw S W)).E fun d => energy (u (onTuple i (d*g) P))

lemma second_nn (v : Row V s) :
    0 ≤ second S W A B v h g :=
  Mean.nonneg _ fun _ => Mean.nonneg _ fun _ => sq_nonneg _

lemma output_nn (u : Rows V i s) :
    0 ≤ outputCost S W g P u :=
  Mean.nonneg _ fun _ => sum_nonneg fun _ _ => sq_nonneg _

lemma pay (hp : Split P R B)
    (he : ∀ j, (onTuple b g R) j ∈ E.image h)
    {L : ℝ} (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (v : Row V s) (u : Rows V i s) :
    workRow S W g P v u ^4 ≤
      outputCost S W g P u ^2 * (L^b * second S W A B v h g) := by
  let a (x : Sample S W A) (z : Fin s → V) := v (postperm (Fin s) (word x*g)⁻¹ z)
  have aux (x : Sample S W A) :
      (∑ z, a x z * u (output P g x) z) =
        corr v (u (output P g x)) (word x*g) := by
    have h1 : postperm (Fin s) (1 : Perm V) = 1 := Equiv.ext fun _ => rfl
    simpa only [one_mul,h1,Perm.one_apply] using (corr_shift v (u (output P g x)) 1 (word x*g)).symm
  have aux' (x y : Sample S W A) :
      (∑ z, a x z * a y z) = corr v v (g⁻¹ * quotient x y * g) := by
    rw [show g⁻¹ * quotient x y * g = (word y*g)⁻¹ * (word x*g) by
      simp only [quotient,mul_inv_rev,mul_assoc]]
    exact (corr_shift v v (word y*g)⁻¹ (word x*g)).symm
  have hh := fourth (recKey B g h) (output P g) a u (pool_labels hp he hl)
  simp_rw [aux,aux'] at hh
  unfold workRow outputCost
  rw [← average_word (A:=A),← average_word (A:=A)]
  exact hh

end
end PolyDiam.Deferred


end

-- PolyGated
section

/-! # Averaging over the auxiliary permutation -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

def gated (p q : Prob V) (E : Finset V) (R : Tuple V b)
    (F : Perm V → Perm V → ℝ) :=
  (Mean.law p).E fun h => (Mean.law q).E fun g =>
    ManyStep.gate (E.image h) (onTuple b g R) * F h g

lemma reverse_mass (p : Prob V) (P Q : Tuple V b) : p.reverse.imageMass P Q = p.imageMass Q P := by
  symm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
  have hiff : onTuple b g⁻¹ P = Q ↔ onTuple b g Q = P :=
    ((onTuple b g).symm_apply_eq).trans eq_comm
  simp only [Equiv.inv_apply,Prob.reverse,inv_inv,hiff]

lemma input_mass (hp : Five.Close p b ((1:ℝ)/2)) (E : Finset V) (R : Tuple V b) :
    rho b E / 2 ≤ (Mean.law p).E (fun h => ManyStep.gate (E.image h) R) := by
  have hn : (0:ℝ) < Fintype.card (Tuple V b) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨R⟩)
  simp only [Family.gate_image]
  rw [← reverse_E p (fun g => ManyStep.gate E (onTuple b g R)),Mean.expectation,
    Prob.E_image p.reverse R (ManyStep.gate E),← unif_gate E R,Mean.expectation,
    Prob.E_unif R (ManyStep.gate E),sum_div]
  apply sum_le_sum
  intro Q _
  rw [reverse_mass,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (gate_range _ _).1
  have hh := (abs_le.mp (hp Q R)).1
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← mul_div_assoc,mul_inv_cancel₀ hn.ne']
  linarith only [hh]

lemma average_pay (hp : Split P R B) (he : b ≤ E.card)
    (hc : Five.Close p b ((1:ℝ)/2))
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (v : Row V s) (u : Rows V i s) :
    ((Mean.law p).E fun g => workRow S W g P v u)^4 ≤
      ((Mean.law p).E fun g => outputCost S W g P u)^2 *
        ((2*L^b/rho b E) * gated p p E R (second S W A B v)) := by
  let μ := Mean.law p
  let F (g h : Perm V) := ManyStep.gate (E.image h) (onTuple b g R)
  let H (g : Perm V) := μ.E fun h => F g h * second S W A B v h g
  have hρ := rho_pos E he
  have hx : gated p p E R (second S W A B v) = μ.E H := μ.swap μ _
  rw [hx,← Mean.left]
  refine average_fourth μ _ _ _ (fun g => output_nn _) (fun g =>
    mul_nonneg (by positivity) (μ.nonneg fun h => mul_nonneg (gate_range _ _).1 (second_nn _))) ?_
  intro g
  let w := workRow S W g P v u
  let C := outputCost S W g P u
  have hpt (h : Perm V) :
      F g h * w^4 ≤ (C^2*L^b) * (F g h * second S W A B v h g) := by
    unfold F ManyStep.gate
    split
    · rename_i hh
      rw [one_mul,one_mul,mul_assoc]
      exact pay hp hh hl v u
    · simp
  have ht := μ.mono hpt
  rw [Mean.right,Mean.left] at ht
  have hy : rho b E/2*w^4 ≤ (C^2 * L^b) * H g :=
    (mul_le_mul_of_nonneg_right (input_mass hc E (onTuple b g R)) (by positivity)).trans ht
  change w^4 ≤ C^2*(2*L^b/rho b E * H g)
  apply (mul_le_mul_iff_right₀ (half_pos hρ)).mp
  exact hy.trans_eq (by field_simp)

end
end PolyDiam.Deferred


end

-- PolyRows
section

/-! # Putting all rows under the same law -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma form_E (p : Prob V) (S : Finset (Perm V)) (W : ℕ) (v u : Rows V i s) :
    form i s (p.thenP (Five.ballLaw S W)) v u =
      ∑ P, (Mean.law p).E fun g => workRow S W g P (v P) u := by
  rw [ManyStep.form,Prob.E_thenP]
  change (Mean.law p).E (fun g => (Mean.law (Five.ballLaw S W)).E
    (fun d => ∑ P, corr (v P) (u (onTuple i (d*g) P)) (d*g))) = _
  simp_rw [Mean.through]
  rfl

lemma output_total (p : Prob V) (S : Finset (Perm V)) (W : ℕ) (u : Rows V i s) :
    (∑ P, (Mean.law p).E fun g => outputCost S W g P u) =
    ∑ P, energy (u P) := by
  simp only [outputCost,← Mean.through]
  have he (d g : Perm V) :
      (∑ P, energy (u (onTuple i (d*g) P))) = ∑ P, energy (u P) :=
    Equiv.sum_comp (onTuple i (d*g)) (fun P => energy (u P))
  simp only [he,Mean.const]

theorem row_bound (hb : b ≤ i) (he : b ≤ E.card) (hc : Five.Close p b ((1:ℝ)/2))
    {L δ : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (hl : ∀ z ∈ E, ((A.image fun a => a z).card:ℝ) ≤ L)
    (hsec : ∀ (P : Tuple V i) (R : Tuple V b) (B : Finset V), Split P R B →
      ∀ v : Row V s, harmonic prefixRow P v →
      2*L^b/rho b E * gated p p E R (second S W A B v) ≤ δ^4 * energy v ^ 2) :
    RowBound i s (p.thenP (Five.ballLaw S W)) δ := by
  intro v u hh hv hu
  let X (P : Tuple V i) := (Mean.law p).E fun g => workRow S W g P (v P) u
  let Y (P : Tuple V i) := (Mean.law p).E fun g => outputCost S W g P u
  have hy (P) : 0 ≤ Y P := Mean.nonneg _ fun _ => output_nn _
  have hz (P) : 0 ≤ energy (v P) := sum_nonneg fun _ _ => sq_nonneg _
  have hxy (P) : (X P)^2 ≤ Y P * (δ^2 * energy (v P)) := by
    obtain ⟨R,B,hs⟩ := split_prefix P hb
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hy P) (mul_nonneg (sq_nonneg _) (hz P)))).mp
    rw [← pow_mul,mul_pow,mul_pow,← pow_mul]
    exact (average_pay hs he hc hL hl (v P) u).trans
      (mul_le_mul_of_nonneg_left (hsec P R B hs _ (hh P)) (sq_nonneg _))
  apply (sq_le_sq₀ (abs_nonneg _) hd).mp
  rw [sq_abs,form_E]
  refine (sum_sq X Y _ hy (fun P => mul_nonneg (sq_nonneg _) (hz P)) hxy).trans ?_
  have hu' : ∑ P, Y P ≤ 1 := (output_total p S W u).trans_le hu
  have hv' : ∑ P, δ^2 * energy (v P) ≤ δ^2 := by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) hv
  exact le_trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hz _)) hu') hv'

end
end PolyDiam.Deferred


end

-- PolyFour
section

/-! # The four suffix lists on page A24 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

abbrev Pair (V : Type) (s : ℕ) := (Fin s → V) × (Fin s → V)
abbrev Four (V : Type) (s : ℕ) := Pair V s × Pair V s

def pairTerm (v : Row V s) (x : Pair V s) := v x.1 * v x.2
def factor (v : Row V s) (x : Four V s) := pairTerm v x.1 * pairTerm v x.2

def fits (a : Perm V) (x : Pair V s) : ℝ :=
  if postperm (Fin s) a x.1 = x.2 then 1 else 0

def both (a : Perm V) (x : Four V s) := fits a x.1 * fits a x.2

lemma corr_pairs (v : Row V s) (a : Perm V) :
    corr v v a = ∑ x, pairTerm v x * fits a x := by
  rw [Fintype.sum_prod_type]
  simp only [pairTerm,fits,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  rfl

lemma corr_four (v : Row V s) (a : Perm V) :
    corr v v a ^ 2 = ∑ x, factor v x * both a x := by
  rw [corr_pairs,_root_.sq,sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by unfold factor both; dsimp; ring

def decision (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V)) [Nonempty ↥A]
    (B : Finset V) (z : Four V s) (h g : Perm V) :=
  Mean.uniform.E fun x : Sample S W A =>
    (draw (recKey B g h) x).E fun y => both (g⁻¹ * quotient x y * g) z

lemma decision_unit (z : Four V s) :
    |decision S W A B z h g| ≤ 1 := by
  refine (Mean.abs_le _ _).trans (Mean.bounded _ fun _ => ?_)
  refine (Mean.abs_le _ _).trans (Mean.bounded _ fun _ => ?_)
  unfold both fits
  split <;> split <;> norm_num

lemma second_four (v : Row V s) :
    second S W A B v h g = ∑ z, factor v z * decision S W A B z h g := by
  simp only [second,corr_four,Mean.through,Mean.left,decision]

lemma gated_four (v : Row V s) (q : Prob V) :
    gated p q E R (second S W A B v) =
      ∑ z, factor v z * gated p q E R (decision S W A B z) := by
  simp only [gated,second_four,mul_sum,Mean.through]
  apply sum_congr rfl
  intro z _
  rw [← Mean.left]
  apply Mean.congr
  intro h
  rw [← Mean.left]
  apply Mean.congr
  intro g
  ring

omit [DecidableEq V] in
lemma factor_sum (v : Row V s) :
    (∑ z, |factor v z|) ≤ (Fintype.card V:ℝ)^(2*s) * energy v ^ 2 := by
  have h₁ : (∑ z, |v z|)^2 ≤ (Fintype.card V:ℝ)^s * energy v := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin s → V => (1:ℝ)) (fun z => |v z|)
    simpa [Fintype.card_fun,energy] using hh
  have h₂ : ∑ z, |pairTerm v z| = (∑ z, |v z|)^2 := by
    rw [Fintype.sum_prod_type,_root_.sq]
    simp only [pairTerm,abs_mul,← mul_sum,← sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [factor,abs_mul,← mul_sum,← sum_mul,h₂]
  rw [← _root_.sq,mul_comm 2 s,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) h₁ 2

end
end PolyDiam.Deferred


end

-- PolySeen
section

/-! # What a term in the second moment reads -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

def coords (x : Pair V s) := univ.image x.1 ∪ univ.image x.2

def seen (B : Finset V) (x : Four V s) := B ∪ (coords x.1 ∪ coords x.2)

omit [Fintype V] in
lemma coords_le (x : Pair V s) : (coords x).card ≤ s+s := by
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add (by simpa using (card_image_le (f:=x.1) (s:=univ)))
    (by simpa using (card_image_le (f:=x.2) (s:=univ)))

omit [Fintype V] in
lemma seen_le (x : Four V s) : (seen B x).card ≤ B.card+4*s := by
  have h := (card_union_le _ _).trans (Nat.add_le_add (coords_le x.1) (coords_le x.2))
  exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (by omega :
    (coords x.1 ∪ coords x.2).card ≤ 4*s))

omit [Fintype V] [DecidableEq V] in
lemma fits_iff (a g : Perm V) (x : Pair V s) :
    postperm (Fin s) (g⁻¹*a*g) x.1 = x.2 ↔ ∀ l, a (g (x.1 l)) = g (x.2 l) := by
  rw [funext_iff]
  exact forall_congr' fun _ => g.symm_apply_eq

omit [Fintype V] in
lemma fits_congr (a g g' : Perm V) (x : Pair V s)
    (e : ∀ y ∈ coords x, g y = g' y) :
    fits (g⁻¹*a*g) x = fits (g'⁻¹*a*g') x := by
  unfold fits
  have e₁ (l) := e _ (mem_union.mpr (Or.inl (mem_image_of_mem x.1 (mem_univ l))))
  have e₂ (l) := e _ (mem_union.mpr (Or.inr (mem_image_of_mem x.2 (mem_univ l))))
  simp only [fits_iff,e₁,e₂]

omit [Nonempty ↥A] in
lemma rec_congr {g' : Perm V} (e : ∀ y ∈ B, g y = g' y) :
    recKey (S:=S) (W:=W) (A:=A) B g h = recKey B g' h := by
  funext x
  exact Prod.ext rfl (funext fun y => congrArg (word x) (e _ y.property))

lemma decision_congr (z : Four V s) (h g g' : Perm V)
    (e : ∀ y ∈ seen B z, g y = g' y) :
    decision S W A B z h g = decision S W A B z h g' := by
  have e₀ : ∀ y ∈ B, g y = g' y := fun y hy => e y (mem_union_left _ hy)
  have e₁ : ∀ y ∈ coords z.1, g y = g' y :=
    fun y hy => e y (mem_union_right _ (mem_union_left _ hy))
  have e₂ : ∀ y ∈ coords z.2, g y = g' y :=
    fun y hy => e y (mem_union_right _ (mem_union_right _ hy))
  simp only [decision,rec_congr e₀,both,fits_congr _ g g' z.1 e₁,fits_congr _ g g' z.2 e₂]

lemma fresh_pair (hp : Split P R B) (v : Row V s) (hv : harmonic prefixRow P v)
    (z : Pair V s) (hz : pairTerm v z ≠ 0) (j : Fin b) : R j ∉ coords z := by
  obtain ⟨l,hl⟩ := hp.hide j
  have h (x : Fin s → V) (hx : v x ≠ 0) : R j ∉ univ.image x := by
    have hval : valid (prefixRow P) x := by_contra fun h => hx (hv.1 x h)
    intro hr
    obtain ⟨a,_,ha⟩ := mem_image.mp hr
    exact hval.2 a l (ha.trans hl.symm)
  exact fun he => (mem_union.mp he).elim (h _ (left_ne_zero_of_mul hz))
    (h _ (right_ne_zero_of_mul hz))

lemma fresh_seen (hp : Split P R B) (v : Row V s) (hv : harmonic prefixRow P v)
    (z : Four V s) (hz : factor v z ≠ 0) (j : Fin b) : R j ∉ seen B z := by
  intro he
  rcases mem_union.mp he with h|h
  · exact hp.apart j h
  exact (mem_union.mp h).elim (fresh_pair hp v hv _ (left_ne_zero_of_mul hz) j)
    (fresh_pair hp v hv _ (right_ne_zero_of_mul hz) j)

end
end PolyDiam.Deferred


end

-- PolyTest
section

/-! # Reduction to bounded tests on the observed positions -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

theorem comparison {m : ℕ} {δ : ℝ} (hp : Split P R B)
    (hm : i-b+4*s ≤ m) (hd : 0 ≤ δ) (ht : TestBound p E b m δ)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    gated p p E R (second S W A B v) ≤
      gated p (Prob.unif V) E R (second S W A B v) +
      (Fintype.card V:ℝ)^(2*s) * energy v ^ 2 * (rho b E * δ) := by
  have he : 0 ≤ rho b E * δ := mul_nonneg (rho_nn _) hd
  rw [gated_four,gated_four,← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_sum v) he)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  by_cases hz : factor v z = 0
  · simp [hz]
  have hu : (seen B z).card ≤ m := (seen_le _).trans (by rwa [hp.size])
  have hx := ht R (seen B z) hu (fresh_seen hp v hv z hz) (decision S W A B z)
    (fun _ _ => decision_unit _) (decision_congr z)
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end
end PolyDiam.Deferred


end

-- PolyIdentity
section

/-! # The probability of a repeated word on page A26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma draw_self (r : Sample S W A → Perm V × (↥B → V)) :
    Mean.uniform.E (fun x => (draw r x).E fun y => if x = y then (1:ℝ) else 0) =
    (univ.image r).card / ((ball S W).card * (A.card:ℝ)) := by
  rw [Mean.all]
  have he (x) : (draw r x).E (fun y => if x = y then (1:ℝ) else 0) =
      ((pool r x).card:ℝ)⁻¹ := by
    rw [draw_E]
    simp [own]
  simp_rw [he]
  rw [show (∑ x, ((pool r x).card:ℝ)⁻¹) = ((univ.image r).card:ℝ) from class_sum univ r]
  simp only [Sample,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]

def diagonal (S : Finset (Perm V)) (W : ℕ) (A : Finset (Perm V))
    (m : ℕ) : ℝ :=
  ((ball S (30*W)).card:ℝ) * (Fintype.card V:ℝ)^m / ((ball S W).card * (A.card:ℝ))

lemma identity_bound (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W) (hh : h ∈ ball S W) :
    Mean.uniform.E (fun x : Sample S W A => (draw (recKey B g h) x).E fun y =>
      if x = y then (1:ℝ) else 0) ≤ diagonal S W A B.card := by
  rw [draw_self]
  exact div_le_div_of_nonneg_right (by exact_mod_cast records_count hs ha hh B g) (by positivity)

end
end PolyDiam.Deferred


end

end

-- PolyConditionalMixing.lean
section

-- PolyReference
section

/-! # Uniform relabelling on the complement of a prefix -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

structure Room (n i s : ℕ) : Prop where
  slots : n + 8*s ≤ 4*(n-i)
  pos : 0 < n
  logN : 10000 ≤ log n
  tauLog : 100 ≤ tau*log n
  lower : 1 ≤ s
  upper : (s:ℝ) ≤ (n:ℝ)^((1:ℝ)/10000)

def saving (n s : ℕ) := (n:ℝ)^(-tau*(s:ℝ)/1000)

lemma move_on (P : Tuple V i) (a : Perm ↥(Complement.outside P)) (j : Fin i) :
    (Perm.ofSubtype a) (P j) = P j :=
  Perm.ofSubtype_apply_of_not_mem a (fun he => Complement.mem_outside.mp he j rfl)

lemma move_gate (hp : Split P R B) (a : Perm ↥(Complement.outside P)) (g : Perm V) :
    onTuple b (g * Perm.ofSubtype a) R = onTuple b g R := by
  apply Function.Embedding.ext
  intro j
  change g (Perm.ofSubtype a (R j)) = g (R j)
  obtain ⟨l,hl⟩ := hp.hide j
  rw [← hl,move_on]

omit [Nonempty ↥A] in
lemma move_key (hp : Split P R B) (a : Perm ↥(Complement.outside P)) (g h : Perm V) :
    recKey (S:=S) (W:=W) (A:=A) B (g * Perm.ofSubtype a) h = recKey B g h := by
  apply rec_congr
  intro x hx
  obtain ⟨j,rfl⟩ := hp.inside x hx
  rw [Perm.mul_apply,move_on]

omit [Nonempty ↥A] in
lemma reference_pair (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30*W))
    (v : Row V s) (hv : harmonic prefixRow P v) (g : Perm V)
    (x y : Sample S W A) (he : code h y = code h x) :
    (Mean.law (Prob.unif ↥(Complement.outside P))).E (fun a =>
      corr v v ((g * Perm.ofSubtype a)⁻¹ * quotient x y * (g * Perm.ofSubtype a)) ^ 2) ≤
    ((if x = y then (1:ℝ) else 0) + saving (Fintype.card V) s) * energy v ^ 2 := by
  by_cases e : x = y
  · subst y
    have hi : postperm (Fin s) (1:Perm V) = 1 := Equiv.ext fun _ => rfl
    simp only [quotient,inv_mul_cancel,mul_one,corr,hi,Perm.one_apply,← _root_.sq,Mean.const,
      ↓reduceIte]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by unfold saving; positivity))
  have hm := WordBall.quotient_mem hs (a:=word x) (b:=word y) x.1.property y.1.property
  have hn : quotient x y ≠ 1 := by
    intro hz
    have hy : word y = word x := inv_mul_eq_one.mp hz
    exact e (code_word he hy).symm
  have hu : (fixed (quotient x y):ℝ) ≤ (Fintype.card V:ℝ)^(1-tau) :=
    le_of_not_ge fun hall => hf ⟨_,ball_mono (by omega : 2*W ≤ 30*W) hm,hn,hall⟩
  rw [if_neg e,zero_add]
  exact Arrow.ambient hv g _ hr.slots hr.pos (by norm_num [tau]) (by norm_num [tau])
    hr.logN hr.tauLog hr.lower hr.upper hu

lemma reference_fibre (hp : Split P R B) (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30*W))
    (ha : A ⊆ ball S W) (hh : h ∈ ball S W)
    (v : Row V s) (hv : harmonic prefixRow P v) (g : Perm V) :
    (Mean.law (Prob.unif ↥(Complement.outside P))).E (fun a =>
      second S W A B v h (g * Perm.ofSubtype a)) ≤
    (diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2 := by
  let H (x y : Sample S W A) :=
    ((if x = y then (1:ℝ) else 0) + saving (Fintype.card V) s) * energy v ^ 2
  simp only [second,move_key hp]
  rw [Mean.swap]
  apply le_trans (b:=Mean.uniform.E fun x => (draw (recKey B g h) x).E (H x))
  · apply Mean.mono
    intro x
    rw [Mean.swap]
    apply Mean.mono_on
    intro y hy
    exact reference_pair hr hs hf v hv g x y (congrArg Prod.fst (draw_only hy))
  · simp only [H,Mean.right,Mean.add,Mean.const]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (identity_bound hs ha hh) _) (sq_nonneg _)

end
end PolyDiam.Deferred


end

-- PolyReferenceMean
section

/-! # Averaging over the reference experiment -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]

lemma unif_shift (a : Perm V) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E (fun g => F (g*a)) = (Mean.law (Prob.unif V)).E F :=
  Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl

lemma insert_shift (P : Tuple V i) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E F =
    (Mean.law (Prob.unif V)).E fun g =>
      (Mean.law (Prob.unif ↥(Complement.outside P))).E fun a => F (g * Perm.ofSubtype a) := by
  rw [Mean.swap]
  simp_rw [unif_shift,Mean.const]

theorem reference_mean (hp : Split P R B) (hr : Room (Fintype.card V) i s)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hf : ¬ Many S (30*W))
    (ha : A ⊆ ball S W) (hw : p.Supported S W)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    gated p (Prob.unif V) E R (second S W A B v) ≤
    rho b E * ((diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2) := by
  let C := (diagonal S W A B.card + saving (Fintype.card V) s) * energy v ^ 2
  unfold gated
  conv_rhs => rw [← (Mean.law p).const (rho b E*C)]
  apply Mean.mono_on
  intro h hh
  rw [insert_shift P]
  refine le_trans (b:=(Mean.law (Prob.unif V)).E fun g =>
    ManyStep.gate (E.image h) (onTuple b g R) * C) ?_ ?_
  · apply Mean.mono
    intro g
    simp only [move_gate hp]
    rw [Mean.left]
    exact mul_le_mul_of_nonneg_left (reference_fibre hp hr hs hf ha (hw _ hh) v hv g)
      (gate_range _ _).1
  rw [Mean.right,unif_gate,Family.rho_image]

end
end PolyDiam.Deferred


end

-- PolyDiagonal
section

/-! # No stronger preliminary volume estimate is needed in A26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}

variable {m n : ℕ} {T ρ : ℝ}

lemma diagonal_price (hn : 1 ≤ (n:ℝ)) (hρ : ρ ≤ (1:ℝ)/1000)
    (hT : (1-1/100000000)*(k:ℝ) ≤ T) (hm : (m:ℝ) ≤ 4/5*(k:ℝ)) :
    ((n:ℝ)^T)^(1+ρ) * (n:ℝ)^m / ((n:ℝ)^T * ((n:ℝ)^T)^((99:ℝ)/100)) ≤
      (n:ℝ)^(-(k:ℝ)/10) := by
  have hp := zero_lt_one.trans_le hn
  have ht : 0 ≤ T := (mul_nonneg (by norm_num : (0:ℝ) ≤ 1-1/100000000)
    (Nat.cast_nonneg _)).trans hT
  rw [← rpow_mul hp.le,← rpow_mul hp.le,← rpow_natCast (n:ℝ) m,
    ← rpow_add hp,← rpow_add hp,← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [hm,hT,mul_le_mul_of_nonneg_left hρ ht,Nat.cast_nonneg (α:=ℝ) k]

lemma diagonal_small (h : Frame S)
    (hk : 100000000 ≤ k) (hkn : 2*k ≤ Fintype.card V) (hp : ExactAt S W k)
    (hρ : ρ ≤ (1:ℝ)/1000)
    (hg : ((ball S (30*W)).card:ℝ) ≤ ((ball S W).card:ℝ)^(1+ρ))
    (ha : ((ball S W).card:ℝ)^((99:ℝ)/100) ≤ A.card)
    (hm : m ≤ k-k/4) :
    diagonal S W A m ≤ (Fintype.card V:ℝ)^(-(k:ℝ)/10) := by
  let n := Fintype.card V
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) h.nine_le)
  have hb : 0 < ((ball S W).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem S W⟩)
  have he : (n:ℝ)^(exponent S W) = ((ball S W).card:ℝ) := by
    have hl : 0 < log n := h.pos
    change (n:ℝ)^(log (ball S W).card / log n) = _
    rw [rpow_def_of_pos (zero_lt_one.trans_le hn),mul_div_cancel₀ _ hl.ne',exp_log hb]
  have hm' : (m:ℝ) ≤ 4/5*(k:ℝ) := by
    have hi : 5*(m:ℝ) ≤ 4*k := by exact_mod_cast (show 5*m ≤ 4*k by omega)
    linarith only [hi]
  have ht := hp.volume h (by omega) le_rfl hkn
  have hw := diagonal_price hn hρ ht hm'
  rw [he] at hw
  refine le_trans ?_ hw
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hg (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left ha hb.le)

def rate (n s : ℕ) : ℝ := (n:ℝ)^(-tau*(s:ℝ)/8000)
def listSize (n : ℕ) : ℝ := (n:ℝ)^((1:ℝ)/10^180)

lemma other_costs (hn : 1 ≤ (n:ℝ)) (hs : 100000*s ≤ k) :
    (n:ℝ)^(-(k:ℝ)/10) ≤ saving n s ∧
    (n:ℝ)^(2*s) * (n:ℝ)^(-(k:ℝ)/100) ≤ saving n s := by
  have h₁ : 100000*(s:ℝ) ≤ k := by exact_mod_cast hs
  rw [← rpow_natCast (n:ℝ) (2*s),← rpow_add (zero_lt_one.trans_le hn)]
  push_cast
  unfold saving tau
  constructor <;> apply rpow_le_rpow_of_exponent_le hn <;>
    linarith only [h₁,Nat.cast_nonneg (α:=ℝ) s]

end
end PolyDiam.Deferred


end

-- PolyRate
section

/-! # A constant number of copies suffices in A26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall 
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}

variable {n : ℕ}

lemma all_costs (hn : 1 ≤ (n:ℝ)) (hL : 100000 ≤ tau*log n)
    (hs : 1 ≤ s) (hb : b ≤ 200000*s) :
    6 * (listSize n)^b * saving n s ≤ rate n s ^ 4 := by
  have hp := zero_lt_one.trans_le hn
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hm : 6 ≤ (n:ℝ)^(tau*s/4000) := by
    rw [rpow_def_of_pos hp]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) s),
      hs']) (add_one_le_exp _)
  have hb' : (b:ℝ) ≤ 200000*s := by exact_mod_cast hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (show 0 ≤ listSize n ^ b by unfold listSize; positivity))
    (show 0 ≤ saving n s by unfold saving; positivity)).trans ?_
  unfold saving rate listSize
  rw [← rpow_mul_natCast hp.le,← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hn
  push_cast
  unfold tau
  linarith only [hb',hs']

def copies : ℕ := 10^175

lemma rate_ge (hn : 1 ≤ (n:ℝ)) (hs : s ≤ k) :
    (n:ℝ)^(-100*(k:ℝ)) ≤ rate n s := by
  apply rpow_le_rpow_of_exponent_le hn
  unfold tau
  linarith only [show (s:ℝ) ≤ k by exact_mod_cast hs,Nat.cast_nonneg (α:=ℝ) s]

lemma power_rate (hn : 1 ≤ (n:ℝ)) (hs : k ≤ 200000*s) :
    (rate n s)^copies * (n:ℝ)^(k+s) ≤ (n:ℝ)^(-100*((k+s:ℕ):ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have hk : (k:ℝ) ≤ 200000*s := by exact_mod_cast hs
  unfold rate
  rw [← rpow_mul_natCast hp.le,← rpow_natCast (n:ℝ) (k+s),← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hn
  unfold tau copies
  push_cast
  linarith only [hk,Nat.cast_nonneg (α:=ℝ) s]

lemma pay_all {u x d e m w q t L Y : ℝ} (hw : 0 < w) (hl : 0 ≤ L)
    (h₁ : u ≤ x + m * Y^2 * (w * e)) (h₂ : x ≤ w * ((d+q)*Y^2))
    (h₃ : d ≤ q) (h₄ : m * e ≤ q) (h₅ : 6*L*q ≤ t^4) :
    2*L/w * u ≤ t^4 * Y^2 := by
  have hh : u ≤ 3*q*Y^2*w := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (show 0 ≤ Y^2*w by positivity),
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ Y^2*w by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (div_nonneg (by positivity) hw.le)).trans
  rw [show 2*L/w*(3*q*Y^2*w) = 6*L*q * Y^2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)

end
end PolyDiam.Deferred


end

-- PolyRoom
section

/-! # Room for the hidden positions and suffix -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}

theorem room_n (h : Frame S) (hk : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V)) :
    12*k ≤ Fintype.card V := by
  let n := Fintype.card V
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  have hl : 100000000 ≤ log n := h.large
  have hu : 12 * PolyDiam.gate n ≤ n := by
    rw [PolyDiam.gate]
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_mul (by norm_num) (by positivity),log_rpow hp]
    linarith only [hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  exact_mod_cast (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 12)).trans hu

lemma room (h : Frame S) (hL : 100000 ≤ tau * log (Fintype.card V))
    (hk : (k:ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (hi : i ≤ k) (hs : 1 ≤ s) (hs' : s ≤ k) :
    Room (Fintype.card V) i s := by
  have h₁ := room_n h hk
  exact ⟨by omega,by omega,by linarith only [h.large],by linarith only [hL],
    hs,(Nat.cast_le.mpr hs').trans hk⟩

lemma half_close (h : Frame S) (hp : Precise p k) (hk : 1 ≤ k) (hb : b ≤ k) :
    Five.Close p b ((1:ℝ)/2) := by
  intro x y
  refine (hp b hb x y).trans ?_
  have hn : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (le_trans (by decide : 2 ≤ 9) h.nine_le)
  refine le_trans (b:=(Fintype.card V:ℝ)^(-(1:ℝ))) ?_ ?_
  · apply rpow_le_rpow_of_exponent_le (by linarith only [hn])
    linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]
  rw [rpow_neg (by positivity),rpow_one,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hn

lemma uniform_support (S : Finset (Perm V)) (W : ℕ) :
    (Five.ballLaw S W).Supported S W := by
  intro g hg
  by_contra he
  exact hg (if_neg he)

lemma restore {q : Prob V} (hs : k ≤ 200000*s) (hs' : s ≤ k)
    (hkn : k+s ≤ Fintype.card V) (hn : 1 ≤ (Fintype.card V:ℝ))
    (hp : Precise p k) (hw : p.Supported S W) (hq : q.Supported S W)
    (hh : ∀ j, k < j → j ≤ k+s → ∃ i t, i+t = j ∧ 1 ≤ t ∧
      RowBound i t (p.thenP q) (rate (Fintype.card V) s)) :
    ExactAt S ((2*copies)*W) (k+s) := by
  have ht : 0 ≤ rate (Fintype.card V) s := by unfold rate; positivity
  have hu := ((precise_prefix hp).thenP q).weaken (rate_ge hn hs')
  have h := extend_general ht hu hh (by omega)
  rw [show 2*copies*W = copies*(W+W) by ring]
  exact h.power ht (hw.thenP hq) hkn copies (by unfold copies; decide) (power_rate hn hs)

end
end PolyDiam.Deferred


end

-- PolyLonger
section

/-! # Revealing the last positions, A23–26 -/
namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k U W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {g h : Perm V}
variable [Nonempty ↥A]
variable {c : ℕ} {ρ : ℝ}

theorem longer_row (h : Sparse S U W k c ρ) (hρ : ρ ≤ (1:ℝ)/1000)
    (hL : 100000 ≤ tau * log (Fintype.card V))
    (ha : A ⊆ ball S W) (ha' : ((ball S W).card:ℝ)^((99:ℝ)/100) ≤ A.card)
    (hl : ∀ y ∈ E, ((A.image fun a => a y).card:ℝ) ≤ listSize (Fintype.card V))
    (he : k/4 ≤ E.card) (hp : Precise p k) (hw : p.Supported S W)
    (ht : TestBound p E (k/4) (k-k/4+4*(k/100000)) ((Fintype.card V:ℝ)^(-(k:ℝ)/100)))
    (hi : k/4 ≤ i) (hi' : i ≤ k) :
    RowBound i (k/100000) (p.thenP (Five.ballLaw S W)) (rate (Fintype.card V) (k/100000)) := by
  let n := Fintype.card V
  let s := k/100000
  have hf := h.frame
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) hf.nine_le)
  have hk := (mark_large hf).trans h.lower
  have hkn := room_n hf h.upper
  have hr := room hf hL h.upper hi' (by omega : 1 ≤ k/100000) (by omega)
  have hd : 0 ≤ rate n s := by unfold rate; positivity
  have hl' : 0 ≤ listSize n := by unfold listSize; positivity
  apply row_bound hi he (half_close hf hp (by omega) (by omega)) hl' hd hl
  intro P R B hb v hv
  have h₁ := comparison (S:=S) (W:=W) (A:=A) hb (by omega : i-k/4+4*(k/100000) ≤ k-k/4+4*(k/100000))
    (by positivity : 0 ≤ (n:ℝ)^(-(k:ℝ)/100)) ht v hv
  have h₂ := reference_mean (E:=E) hb hr hf.symm h.few ha hw v hv
  obtain ⟨hu,h₄⟩ := other_costs hn (by unfold s; omega : 100000*s ≤ k)
  have h₃ := (diagonal_small (m:=B.card) hf hk (by omega) h.precision hρ h.growth ha'
    (by rw [hb.size]; omega)).trans hu
  exact pay_all (rho_pos E he) (by unfold listSize; positivity) h₁ h₂ h₃ h₄
    (all_costs hn hL (by unfold s; omega : 1 ≤ s) (by unfold s; omega : k/4 ≤ 200000*s))

theorem longer (h : Sparse S U W k c ρ) (hρ : ρ ≤ (1:ℝ)/1000)
    (hL : 100000 ≤ tau * log (Fintype.card V))
    (ha : A ⊆ ball S W) (ha' : ((ball S W).card:ℝ)^((99:ℝ)/100) ≤ A.card)
    (hl : ∀ y ∈ E, ((A.image fun a => a y).card:ℝ) ≤ listSize (Fintype.card V))
    (he : (Fintype.card V:ℝ)^((49:ℝ)/100) ≤ E.card)
    (hp : Precise p k) (hw : p.Supported S W)
    (ht : TestBound p E (k/4) (k-k/4+4*(k/100000)) ((Fintype.card V:ℝ)^(-(k:ℝ)/100))) :
    ExactAt S ((2*copies)*W) (k+k/100000) := by
  have hf := h.frame
  have hn : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) hf.nine_le)
  have hk := (mark_large hf).trans h.lower
  have hkn := room_n hf h.upper
  have he' : k/4 ≤ E.card := by
    have hh : PolyDiam.gate (Fintype.card V) ≤ (Fintype.card V:ℝ)^((49:ℝ)/100) :=
      rpow_le_rpow_of_exponent_le hn (by norm_num)
    exact le_trans (Nat.div_le_self _ _) (Nat.cast_le (α:=ℝ) |>.mp (h.upper.trans (hh.trans he)))
  apply restore (by omega) (by omega) (by omega) hn hp hw (uniform_support S W)
  intro j hj hj'
  exact ⟨j-k/100000,k/100000,by omega,by omega,
    longer_row h hρ hL ha ha' hl he' hp hw ht (by omega) (by omega)⟩

end
end PolyDiam.Deferred


end

end
