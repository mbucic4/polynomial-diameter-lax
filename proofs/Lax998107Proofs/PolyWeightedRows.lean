import Lax998107Proofs.PolyFramework
import Lax998107Proofs.PolyFixingTuples
import Lax998107Proofs.DiameterBatch066
import Lax998107Proofs.DiameterBatch067

namespace Lax998107Proofs

-- PolyManyBoundary
section

/-! # Boundary decay with a variable base
This strengthens the insertion argument of BoundaryDecay to a rate d.
-/
namespace PolyDiam.ManyStep.Variable

open Finset Equiv BoundaryDecay
noncomputable section

variable {α : Type} [DecidableEq α] {θ d : ℝ}

def fee (θ : ℝ) (w : Perm α) (S : Finset α) := θ ^ (boundary w S).card

lemma fee_nn (hθ : 0 < θ) (w : Perm α) (S : Finset α) : 0 ≤ fee θ w S := by
  unfold fee
  positivity

lemma unit (hθ : 0 < θ) (hθ' : θ ≤ 1) (w : Perm α) (S : Finset α) (z : α) (hz : z ∉ S) :
    fee θ w (insert z S) ≤
      (θ + (if w z = z then 1 else 0) + (if z ∈ touch w S then θ⁻¹ else 0)) *
      fee θ w S := by
  have hp := fee_nn hθ w S
  by_cases hb : z ∈ touch w S
  · simp only [hb,↓reduceIte]
    refine le_trans (b := θ⁻¹ * fee θ w S) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by split <;> positivity)) hp)
    have sub : boundary w S ⊆ insert z (boundary w (insert z S)) := by
      intro y hy
      obtain ⟨h,hs⟩ := mem_sdiff.mp hy
      by_cases he : y = z
      · exact mem_insert.mpr (.inl he)
      exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨image_mono w (subset_insert _ _) h,
        fun hh => (mem_insert.mp hh).elim he hs⟩))
    have hc := (card_le_card sub).trans (card_insert_le _ _)
    have h := pow_le_pow_of_le_one hθ.le hθ' hc
    rw [pow_succ] at h
    exact (le_inv_mul_iff₀ hθ).mpr ((mul_comm _ _).le.trans h)
  have hn : w z ∉ boundary w S := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact hz (w.injective he ▸ hx)
  unfold fee
  rw [untouched w S z hb]
  by_cases he : w z = z
  · simp only [hb, he, ↓reduceIte]
    unfold fee at hp
    nlinarith only [hθ,hp]
  · simp only [hb, he, ↓reduceIte, card_insert_of_notMem hn, pow_succ]
    exact le_of_eq (by ring)

variable [Fintype α]

structure Window (w : Perm α) (s : ℕ) (θ d : ℝ) : Prop where
  pos : 0 < θ
  unit : θ ≤ 1
  nn : 0 ≤ d
  step : (Fintype.card α:ℝ)*θ + PolyDiam.fixed w + 2*s*θ⁻¹ ≤ ((Fintype.card α:ℝ)-s)*d
  size : 2*s ≤ Fintype.card α
  fill : (s:ℝ) ≤ θ*((Fintype.card α:ℝ)-2*s)

variable {w : Perm α} {s : ℕ}

lemma Window.mono (h : Window w s θ d) {j : ℕ} (hj : j ≤ s) : Window w j θ d := by
  have h' : (j:ℝ) ≤ s := by exact_mod_cast hj
  refine ⟨h.pos,h.unit,h.nn,?_,by have := h.size; omega,?_⟩
  · linarith only [h.step,mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr h.pos.le),
      mul_le_mul_of_nonneg_right h' h.nn]
  · linarith only [h.fill,h',mul_le_mul_of_nonneg_left h' h.pos.le]

lemma one_step (S : Finset α) (h : Window w S.card θ d) :
    (∑ z ∈ univ \ S, fee θ w (insert z S)) ≤
      ((univ \ S).card : ℝ) * (d * fee θ w S) := by
  let L := univ \ S
  have hf : (L.filter fun z => w z = z).card ≤ PolyDiam.fixed w :=
    card_le_card (filter_subset_filter _ (subset_univ L))
  have ht : (L.filter fun z => z ∈ touch w S).card ≤ S.card + S.card := by
    have hs : (L.filter fun z => z ∈ touch w S) ⊆ touch w S :=
      fun _ h => (mem_filter.mp h).2
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hc : L.card = Fintype.card α - S.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have hh : (∑ z ∈ L, (θ + (if w z = z then 1 else 0) +
      (if z ∈ touch w S then θ⁻¹ else 0))) ≤ L.card * d := by
    have hL : (L.card:ℝ) = Fintype.card α - (S.card:ℝ) := by
      rw [hc,Nat.cast_sub (card_le_univ _)]
    have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
      (inv_nonneg.mpr h.pos.le)
    push_cast at h₁
    simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,hL]
    linarith only [h.step,h₁,(Nat.cast_le (α := ℝ)).mpr hf,
      mul_nonneg (Nat.cast_nonneg S.card) h.pos.le]
  refine (sum_le_sum (s := L) fun z hz => unit h.pos h.unit w S z (mem_sdiff.mp hz).2).trans ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (fee_nn h.pos w S)

theorem decay (h : Window w s θ d) :
    (∑ S ∈ (univ : Finset α).powersetCard s, fee θ w S) ≤
      (((univ : Finset α).powersetCard s).card : ℝ) * d^s := by
  let U : Finset α := univ
  induction s with
  | zero => simp [fee, boundary]
  | succ s ih =>
    specialize ih (h.mono (Nat.le_succ _))
    have count := DeletionStep.count_edges U s
    have hpos : 0 < ((s+1 : ℕ) : ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = ∑ S ∈ U.powersetCard (s+1), ∑ _z ∈ S, fee θ w S := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hs
        rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hs).2]
      _ = ∑ R ∈ U.powersetCard s, ∑ z ∈ U \ R, fee θ w (insert z R) :=
        DeletionStep.incidence U s (fun S _ => fee θ w S)
      _ ≤ ∑ R ∈ U.powersetCard s, ((U.card - s : ℕ) : ℝ) * (d * fee θ w R) := by
        apply sum_le_sum
        intro R hr
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hr
        have h := one_step R (h.mono (by omega))
        change ((∑ z ∈ U \ R, fee θ w (insert z R)) ≤
          ((U \ R).card : ℝ) * (d * fee θ w R)) at h
        rw [card_sdiff_of_subset hsub, hcard] at h
        exact h
      _ ≤ ((U.card - s : ℕ) : ℝ) * (d * (((U.powersetCard s).card : ℝ) * d^s)) := by
        rw [← mul_sum, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih h.nn) (by positivity)
      _ = _ := by
        change _ = ((s+1 : ℕ) : ℝ) * (((U.powersetCard (s+1)).card : ℝ) * d^(s+1))
        rw [pow_succ, ← mul_assoc ((s+1 : ℕ) : ℝ), mul_comm ((s+1 : ℕ) : ℝ), count]
        ring

end
end PolyDiam.ManyStep.Variable

end

-- PolyManyPattern
section

/-! # Filling a pattern with variable harmonic decay -/
namespace PolyDiam.ManyStep.Variable

open Finset Equiv BoundaryDecay HarmonicFill PatternDecay
noncomputable section

variable {α κ ι J Ω : Type} [DecidableEq α] [Fintype α] [DecidableEq κ] [Fintype κ]
  [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] {θ : ℝ}

lemma ratio (hθ : 0 < θ) (m k : ℕ) (hm : k ≤ m) (hk : (k:ℝ) ≤ θ * (m-k:ℝ)) :
    (k.factorial:ℝ) / m.descFactorial k ≤ θ^k := by
  have hp : 0 < (m.descFactorial k:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm)
  rw [div_le_iff₀ hp]
  calc
    _ ≤ (k:ℝ)^k := by exact_mod_cast k.factorial_le_pow
    _ ≤ (θ * (m-k:ℝ))^k := pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
    _ = θ^k * ((m-k:ℝ))^k := mul_pow _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Nat.cast_sub hm]
      norm_cast
      exact (Nat.pow_le_pow_left (by omega : m-k ≤ m+1-k) k).trans
        (Nat.pow_sub_le_descFactorial m k)

theorem conditional {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) (hθ : 0 < θ)
    (m : ℕ) (hm : Fintype.card ι ≤ m)
    (hk : (Fintype.card ι:ℝ) ≤ θ * (m-Fintype.card ι:ℝ)) :
    ∑ x, (outside Y f x / (m.descFactorial (Fintype.card ι) : ℝ)) ^ 2 ≤
      (θ ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  let k := Fintype.card ι
  let d : ℝ := m.descFactorial k
  calc
    _ = (∑ x, outside Y f x ^ 2) / d ^ 2 := by simp only [k, d, div_pow, sum_div]
    _ ≤ ((k.factorial : ℝ) ^ 2 * ∑ x, f x ^ 2) / d ^ 2 :=
        div_le_div_of_nonneg_right (outside_sq_le hf hs) (sq_nonneg _)
    _ = ((k.factorial : ℝ) / d) ^ 2 * ∑ x, f x ^ 2 := by rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (ratio hθ m k hm hk) 2)
      (sum_nonneg fun _ _ => sq_nonneg _)

theorem pattern_bound {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (inp out : J ⊕ ι ≃ κ)
    (hθ : 0 < θ)
    (hm : Fintype.card ι ≤ Fintype.card α - Fintype.card κ)
    (hk : (Fintype.card ι:ℝ) ≤ θ * (((Fintype.card α - Fintype.card κ : ℕ):ℝ) - Fintype.card ι)) :
    ∑ x, pattern inp out f x ^ 2 ≤
      (θ ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  rw [← (splitTuple inp α).symm.sum_comp (fun x => pattern inp out f x ^ 2),
      ← (splitTuple out α).symm.sum_comp (fun x => f x ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro y _
  simpa only [pattern, Equiv.apply_symm_apply, row] using
    conditional (row_harmonic hf out y) (row_supported hz out y) hθ _ hm hk

theorem blended {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (S : Finset Ω) (hne : S.Nonempty) (k : Ω → ℕ)
    (inp out : ∀ ω, Fin (Fintype.card κ - k ω) ⊕ Fin (k ω) ≃ κ)
    {d : ℝ} {w : Perm α} (h : Window w (Fintype.card κ) θ d)
    (hm : ∀ ω ∈ S, k ω ≤ Fintype.card κ)
    (C : ℝ) (hc : ∑ ω ∈ S, θ ^ k ω ≤ (S.card : ℝ) * C) :
    ∑ x, ((∑ ω ∈ S, pattern (inp ω) (out ω) f x) / (S.card : ℝ)) ^ 2 ≤
      C ^ 2 * ∑ x, f x ^ 2 := by
  let g := fun ω => pattern (inp ω) (out ω) f
  let c := fun ω => θ ^ k ω
  have hb (ω : Ω) (hω : ω ∈ S) :
      ∑ x, g ω x ^ 2 ≤ c ω ^ 2 * ∑ x, f x ^ 2 := by
    have hs := h.size
    have hm' := hm ω hω
    have h₁ : Fintype.card (Fin (k ω)) ≤ Fintype.card α - Fintype.card κ := by
      rw [Fintype.card_fin]
      omega
    have h₂ : (Fintype.card (Fin (k ω)):ℝ) ≤
        θ * (((Fintype.card α - Fintype.card κ : ℕ):ℝ)-Fintype.card (Fin (k ω))) := by
      rw [Fintype.card_fin,Nat.cast_sub (by omega)]
      have h₀ : (k ω:ℝ) ≤ Fintype.card κ := Nat.cast_le.mpr hm'
      linarith only [h.fill,h₀,mul_le_mul_of_nonneg_left h₀ h.pos.le]
    simpa only [Fintype.card_fin] using pattern_bound hf hz (inp ω) (out ω) h.pos h₁ h₂
  have hc0 (ω : Ω) (_ : ω ∈ S) : 0 ≤ c ω := pow_nonneg h.pos.le _
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hC : (∑ ω ∈ S, c ω) / (S.card : ℝ) ≤ C := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact hc
  have hR : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = (∑ x, (∑ ω ∈ S, g ω x) ^ 2) / (S.card : ℝ) ^ 2 := by
      simp only [g, div_pow]
      rw [← sum_div]
    _ ≤ ((∑ ω ∈ S, c ω) ^ 2 * ∑ x, f x ^ 2) / (S.card : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mixture_sq_le S g c _ hc0 hR hb) (sq_nonneg _)
    _ = ((∑ ω ∈ S, c ω) / (S.card : ℝ)) ^ 2 * ∑ x, f x ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (sum_nonneg hc0) hpos.le) hC 2) hR

end
end PolyDiam.ManyStep.Variable

end

-- PolyManyConj
section

/-! # Conjugating a sparse fixed-point permutation on harmonic rows -/
namespace PolyDiam.ManyStep.Variable
open Finset Equiv BoundaryDecay HarmonicFill PatternDecay Conjugation
noncomputable section
variable {α κ Ω O : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] [Fintype O] {θ d : ℝ}

theorem ordered_fee (w : Equiv.Perm α) (s : ℕ)
    (h : Window w s θ d) :
    (∑ p : Layer α s × O, fee θ w p.1.val) ≤
      (Fintype.card (Layer α s × O) : ℝ) * d^s := by
  have base : (∑ A : Layer α s, fee θ w A.val) ≤
      (Fintype.card (Layer α s) : ℝ) * d^s := by
    have h := decay h
    rw [← sum_attach _ (fee θ w)] at h
    simpa only [Layer, Fintype.card_coe, univ_eq_attach] using h
  rw [Fintype.sum_prod_type_right]
  change (∑ _ : O, ∑ A : Layer α s, fee θ w A.val) ≤ _
  rw [sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card (Layer α s) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left base (by positivity)

theorem patterns [Nonempty O] (w : Equiv.Perm α)
    (h : Window w (Fintype.card κ) θ d)
    (e : Ω ≃ Layer α (Fintype.card κ) × O) (k : Ω → ℕ)
    (hk : ∀ a, k a = (boundary w (e a).1.val).card)
    (inp out : ∀ a, Slots κ (k a) ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ a, pattern (inp a) (out a) f x) / (Fintype.card Ω : ℝ)) ^ 2) ≤
      (d^Fintype.card κ)^2 * ∑ x : κ ↪ α, f x ^ 2 := by
  have hs : Nonempty (Layer α (Fintype.card κ)) := layer_nonempty (by have := h.size; omega)
  have hne : (univ : Finset Ω).Nonempty := by
    obtain ⟨A⟩ := hs
    exact ⟨e.symm (A, Classical.arbitrary O), mem_univ _⟩
  have hm (a : Ω) (_ : a ∈ (univ : Finset Ω)) : k a ≤ Fintype.card κ := by
    rw [hk]
    exact boundary_le w (e a).1
  have hw : (∑ a, θ^k a) ≤
      ((univ : Finset Ω).card : ℝ) * d^Fintype.card κ := by
    rw [card_univ, Fintype.card_congr e]
    refine le_trans ?_ (ordered_fee (O := O) w _ h)
    rw [← e.sum_comp (fun p => fee θ w p.1.val)]
    exact le_of_eq (sum_congr rfl (fun a _ => by rw [hk]; rfl))
  have bound := blended hf hz univ hne k inp out h hm _ hw
  rw [card_univ] at bound
  exact restrict_sq_le f (fun x => (∑ a, pattern (inp a) (out a) f x) /
    (Fintype.card Ω : ℝ)) _ hz bound

theorem conj_sq (w : Equiv.Perm α)
    (h : Window w (Fintype.card κ) θ d)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ x : κ ↪ α, (conjugateMean w f x) ^ 2) ≤
      (d ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  choose inp out hord using (overlap_orderings (κ := κ) w)
  refine le_trans ?_ (patterns w h tupleEquiv
    (fun X => (boundary w (entries X)).card) (fun X => by rw [tupleEquiv_entries]) inp out hf hz)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [mean_eq w x inp out hord hz]

theorem conjugation (w : Equiv.Perm α)
    (h : Window w (Fintype.card κ) θ d)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ x : κ ↪ α, f x * conjugateMean w f x) ≤
      d ^ Fintype.card κ * ∑ x : κ ↪ α, f x ^ 2 := by
  have he : 0 ≤ ∑ x : κ ↪ α, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg h.nn _) he)
  exact (sum_mul_sq_le_sq_mul_sq univ (fun x : κ ↪ α => f x) (conjugateMean w f)).trans
    ((mul_le_mul_of_nonneg_left (conj_sq w h hf hz) he).trans_eq (by ring))

end
end PolyDiam.ManyStep.Variable

end

-- PolyManyRestricted
section

/-! # Restricting the uniform comparison to the complement of the prefix -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Variable
open Complement InvariantEntries RestrictedQuotient Conjugation

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}
  (P : Tuple V i) (g w : Perm V) (v : Row V s)

lemma lifted_sum (x : Tuple V i) (v : (Fin s → V) → ℝ)
    (hv : PrefixMixing.harmonic prefixRow x v) (F : (Fin s → V) → ℝ)
    (hF : ∀ z, v z = 0 → F z = 0) :
    (∑ z, F z) = ∑ z : Fin s ↪ ↥(outside x), F (lift x z) := by
  classical
  let embed := fun z : Fin s ↪ ↥(outside x) => (lift x z : Fin s → V)
  have he : (∑ z ∈ univ.image embed, F z) =
      ∑ z : Fin s ↪ ↥(outside x), F (lift x z) := by
    rw [sum_image]
    intro a _ b _ h
    exact Function.Embedding.ext fun k => Subtype.ext (congrFun h k)
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  apply hF
  apply hv.1
  intro h
  let w : Fin s ↪ ↥(outside x) :=
    ⟨fun k => ⟨z k, mem_outside.mpr (h.2 k)⟩, fun _ _ heq => h.1 (congrArg Subtype.val heq)⟩
  exact hz (mem_image.mpr ⟨w, mem_univ _, rfl⟩)

def ext (h : Perm ↥(outside P)) : Perm V :=
  Perm.subtypeCongr (p := fun x => x ∈ outside P) h (Equiv.refl _)

lemma ext_fixes (h : Perm ↥(outside P)) : onTuple i (ext P h) P = P := by
  refine Function.Embedding.ext fun j => ?_
  have h' : P j ∉ outside P := fun hh => (mem_outside.mp hh) j rfl
  exact Perm.subtypeCongr.right_apply h (Equiv.refl _) h'

lemma ext_moves (h : Perm ↥(outside P)) (x : ↥(outside P)) :
    ext P h x.val = (h x).val := Perm.subtypeCongr.left_apply_subtype h (Equiv.refl _) x

lemma moved (hg : ∀ j, w (g (P j)) = g (P j)) (h : Perm ↥(outside P))
    (x : Fin s ↪ ↥(outside P)) :
    v (postperm (Fin s) ((g*ext P h)⁻¹*w*(g*ext P h)) (lift P x)) =
      restrict P v (conjugate (perm P g w 1) h x) := by
  apply congrArg v
  funext j
  change (g*ext P h).symm (w ((g*ext P h) (x j).val)) =
    (h.symm (perm P g w 1 (h (x j)))).val
  rw [Equiv.symm_apply_eq,Perm.mul_apply,Perm.mul_apply,ext_moves,ext_moves,apply_symm_apply]
  exact (perm_eq P g w 1 hg _ _).mp rfl

lemma avg_corr (hg : ∀ j, w (g (P j)) = g (P j))
    (hv : PrefixMixing.harmonic prefixRow P v) :
    Mean.uniform.E (fun h : Perm ↥(outside P) =>
      corr v v ((g*ext P h)⁻¹*w*(g*ext P h))) =
    ∑ x : Fin s ↪ ↥(outside P), restrict P v x *
      conjugateMean (perm P g w 1) (restrict P v) x := by
  have h (u : Perm ↥(outside P)) :
      corr v v ((g*ext P u)⁻¹*w*(g*ext P u)) =
      ∑ x : Fin s ↪ ↥(outside P), restrict P v x *
        restrict P v (conjugate (perm P g w 1) u x) := by
    rw [corr,lifted_sum P v hv _ (by intro z hz; rw [hz,zero_mul])]
    exact sum_congr rfl fun x _ => by rw [moved P g w v hg]; rfl
  simp only [h,Mean.through,Mean.left,Mean.all,conjugateMean]

omit [DecidableEq V] in
lemma corr_le (v : Row V s) (h : Perm V) : corr v v h ≤ energy v := by
  have he : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ he
  refine (sum_mul_sq_le_sq_mul_sq univ v (fun z => v (postperm (Fin s) h z))).trans_eq ?_
  rw [Equiv.sum_comp (postperm (Fin s) h) (fun z => v z^2),_root_.sq]
  rfl

lemma avg_bound {θ d q : ℝ} (hg : ∀ j, w (g (P j)) = g (P j))
    (hv : PrefixMixing.harmonic prefixRow P v)
    (hh : (fixed w:ℝ) ≤ q → Window (perm P g w 1) s θ d) :
    Mean.uniform.E (fun h : Perm ↥(outside P) =>
      corr v v ((g*ext P h)⁻¹*w*(g*ext P h))) ≤
      (if (fixed w:ℝ) ≤ q then d^s else 1) * energy v := by
  split
  next h =>
    rw [avg_corr _ _ _ _ hg hv]
    have h' : Window (perm P g w 1) (Fintype.card (Fin s)) θ d := by
      rw [Fintype.card_fin]; exact hh h
    simpa only [Fintype.card_fin,Complement.sq_eq hv,PrefixMixing.sq,energy] using
      conjugation _ h' (Complement.harmonic hv) (Complement.support hv)
  next =>
    rw [one_mul]
    exact Mean.bounded _ fun h => corr_le _ _

end Variable
end
end PolyDiam.ManyStep


end

-- PolyManySharp
section

/-! # The uniform comparison test, with the exact probability of prefix membership -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Variable
open Complement RestrictedQuotient

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}
  (P : Tuple V i) (v : Row V s) (w : Perm V) (H : Finset V)

lemma extra :
    test (Prob.unif V) H w P v =
    (Mean.law (Prob.unif V)).E fun g => gate H (onTuple i g P) *
      Mean.uniform.E (fun h : Perm ↥(outside P) =>
        corr v v ((g*ext P h)⁻¹*w*(g*ext P h))) := by
  simp only [← Mean.left]
  rw [Mean.swap]
  symm
  refine Eq.trans ?_ (Mean.const (Mean.uniform (X := Perm ↥(outside P))) _)
  apply Mean.congr
  intro h
  refine Fintype.sum_equiv (Equiv.mulRight (ext P h)) _ _ fun g => ?_
  change (Mean.law (Prob.unif V)).w g * _ =
    (Mean.law (Prob.unif V)).w (g*ext P h) * (gate H (onTuple i (g*ext P h) P) * _)
  rw [mov,ext_fixes]
  rfl

lemma sharp {θ d q : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 ≤ d)
    (hi : i ≤ Fintype.card V) (hs : i + 2*s ≤ Fintype.card V)
    (hfill : (s:ℝ) ≤ θ * ((Fintype.card V:ℝ)-i-2*s))
    (hstep : (Fintype.card V:ℝ)*θ + q + 2*s*θ⁻¹ ≤ ((Fintype.card V:ℝ)-i-s)*d) :
    Sharp V i s q (d^s) := by
  intro H w hw P v hv
  rw [extra,← unif_gate H P,← Mean.right,← Mean.right]
  refine Mean.mono _ fun g => ?_
  rw [mul_assoc]
  by_cases hg : ∀ j, g (P j) ∈ H
  · have hh : ∀ j, w (g (P j)) = g (P j) := fun j => hw _ (hg j)
    apply mul_le_mul_of_nonneg_left _ (gate_range H (onTuple i g P)).1
    refine avg_bound (θ := θ) _ _ _ _ hh hv (fun hf => ?_)
    have h : fixed (perm P g w 1) + i = fixed w := fixed_count P g w 1 hh
    have h' : (fixed (perm P g w 1):ℝ) ≤ q :=
      (Nat.cast_le.mpr (by omega : fixed (perm P g w 1) ≤ fixed w)).trans hf
    refine ⟨hθ,hθ',hd,?_,?_,?_⟩
    · rw [Complement.card,Nat.cast_sub hi]
      linarith only [hstep,h',mul_nonneg (Nat.cast_nonneg i) hθ.le]
    · rw [Complement.card]
      omega
    · rw [Complement.card,Nat.cast_sub hi]
      exact hfill
  have he : gate H (onTuple i g P) = 0 := by
    have h : ¬∀ j, onTuple i g P j ∈ H := hg
    simp only [gate,h,↓reduceIte]
  simp only [he,zero_mul,le_refl]

end Variable
end
end PolyDiam.ManyStep


end

-- PolyManySharpNums
section

/-! # Explicit decay with as few as half a logarithmic unit of saving -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Variable

private theorem rate_aux {n b : ℝ} (hn : 1 ≤ n)
    (hb' : b ≤ 1) (hs : 1/2 ≤ b * log n) (hn' : (100:ℝ) ≤ n^((1:ℝ)/10)) :
    n^(1-b) ≤ 19/20*n*n^(-b/30) ∧ 100 ≤ n^((1:ℝ)/5)*n^(-b/30) := by
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  constructor
  · have h₀ : 20/19 ≤ n^(b-b/30) := by
      rw [Real.rpow_def_of_pos hn₀]
      exact le_trans (by linarith only [hs]) (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_left h₀ (Real.rpow_nonneg hn₀.le (1-b))
    rw [← Real.rpow_add hn₀,show 1-b + (b-b/30) = 1 + (-b/30) by ring,
      Real.rpow_add hn₀,Real.rpow_one] at h
    linarith only [h]
  · rw [← Real.rpow_add hn₀]
    exact hn'.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hb']))

private theorem step_aux {x n d a i s : ℝ} (hx : 1 ≤ x) (hN : 5*x^3 ≤ n)
    (hd : 0 < d) (hd' : d ≤ 1) (hh : 100 ≤ x*d) (ha : a ≤ 19/20*n*d)
    (hi : i ≤ x) (hs : s ≤ x) :
    i+2*s ≤ n ∧ s ≤ x⁻¹ * (n-i-2*s) ∧
    n*x⁻¹ + a + 2*s*(x⁻¹)⁻¹ ≤ (n-i-s)*d := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hx₁ : x ≤ x^2 := by nlinarith only [hx]
  have hn : 5*x^2 ≤ n := by linarith only [hN,pow_le_pow_right₀ hx (by decide : 2 ≤ 3)]
  have h₀ : 2*x ≤ n*x⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hx₀]
    linarith only [hn,sq_nonneg x]
  have h₁ : 2*x^2 ≤ n*x⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hx₀]
    linarith only [hN,show 0 ≤ x^3 by positivity]
  have h₂ : 100*(n*x⁻¹) ≤ n*d := by
    rw [mul_left_comm,← div_eq_mul_inv]
    have h₃ : 100/x ≤ d := (div_le_iff₀ hx₀).mpr (by linarith only [hh])
    exact mul_le_mul_of_nonneg_left h₃ (by linarith only [hn,sq_nonneg x])
  refine ⟨by linarith only [hx₁,hn,hi,hs,sq_nonneg x],?_,?_⟩
  · rw [le_inv_mul_iff₀ hx₀]
    linarith only [hx₁,hn,hi,hs,mul_le_mul_of_nonneg_left hs hx₀.le,sq_nonneg x]
  · rw [inv_inv]
    have h₃ := mul_le_mul_of_nonneg_right (add_le_add hi hs) hd.le
    have h₄ := mul_le_mul_of_nonneg_left hd' hx₀.le
    linarith only [ha,h₀,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hs hx₀.le,sq_nonneg x]

theorem sharp_rate {V : Type} [Fintype V] [DecidableEq V] {b : ℝ} {i s : ℕ}
    (hn : 1 ≤ (Fintype.card V:ℝ)) (hb : 0 < b) (hb' : b ≤ 1)
    (hsave : 1/2 ≤ b * log (Fintype.card V))
    (hn' : (100:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/10))
    (hi : (i:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/5))
    (hs : (s:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/5)) :
    Sharp V i s ((Fintype.card V:ℝ)^(1-b))
      ((Fintype.card V:ℝ)^(-b/30*s)) := by
  let n := (Fintype.card V:ℝ)
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hx : 1 ≤ n^((1:ℝ)/5) := Real.one_le_rpow hn (by norm_num)
  have hN : 5*(n^((1:ℝ)/5))^3 ≤ n := by
    rw [← Real.rpow_mul_natCast hn₀.le]
    refine le_trans (mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (5:ℝ) ≤ 100) hn') (by positivity)) ?_
    rw [← Real.rpow_add hn₀]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num :
      (1:ℝ)/10 + 1/5 * ((3:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hd : 0 < n^(-b/30) := Real.rpow_pos_of_pos hn₀ _
  have hd' : n^(-b/30) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith only [hb])
  obtain ⟨ha,hh⟩ := rate_aux hn hb' hsave hn'
  obtain ⟨h₀,h₁,h₂⟩ := step_aux hx hN hd hd' hh ha hi hs
  rw [Real.rpow_mul_natCast hn₀.le]
  have h : i+2*s ≤ Fintype.card V := by unfold n at h₀; exact_mod_cast h₀
  exact sharp (inv_pos.mpr (by positivity)) (inv_le_one_of_one_le₀ hx) hd.le
    (by omega) h h₁ h₂

end Variable
end
end PolyDiam.ManyStep


end

-- PolyManyRegular
section

/-! # Density increment for independent intersections -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Regular

variable {V X : Type} [Fintype V] [DecidableEq V]
  {n a e T : ℝ} (F : X → Finset V) (D : Finset X)

def bad (n e : ℝ) (U : Finset V) (x y : X) : Prop :=
  n^e * (U ∩ F x).card * (U ∩ F y).card <
    (((U ∩ F x) ∩ (U ∩ F y)).card:ℝ) * U.card

def partners (n e : ℝ) (U : Finset V) (A : Finset X) (x : X) : Finset X := by
  classical
  exact A.filter (bad F n e U x)

structure Stage (n a e T : ℝ) (j : ℕ) (U : Finset V) (A : Finset X) : Prop where
  sub : A ⊆ D
  full : n^(1-a*j) ≤ (U.card:ℝ)
  mass : n^(-a*T*j)*D.card ≤ (A.card:ℝ)
  density : ∀ x ∈ A, n^(-a+e*j)*U.card ≤ ((U ∩ F x).card:ℝ)

structure Result (n a e T : ℝ) (U : Finset V) (A : Finset X) : Prop where
  sub : A ⊆ D
  full : n^(1-a*(a/e)) ≤ (U.card:ℝ)
  mass : n^(-a*T*(a/e))*D.card ≤ (A.card:ℝ)
  density : ∀ x ∈ A, n^(-a)*U.card ≤ ((U ∩ F x).card:ℝ)
  typical : (∑ x ∈ A, ((partners F n e U A x).card:ℝ)) ≤
    A.card*(n^(-a*T)*A.card)

variable {F D} {j : ℕ} {U : Finset V} {A : Finset X}

omit [Fintype V] in
lemma Stage.lower (h : Stage F D n a e T j U A) (hn : 1 < n) (he : 0 < e) (x : X) (hx : x ∈ A) :
    n^(-a)*U.card ≤ ((U ∩ F x).card:ℝ) :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le
    (le_add_of_nonneg_right (mul_nonneg he.le (Nat.cast_nonneg _))))
    (Nat.cast_nonneg _)).trans (h.density x hx)

omit [Fintype V] in
lemma Stage.pos (h : Stage F D n a e T j U A) (hn : 1 < n) (hd : D.Nonempty) :
    A.Nonempty := by
  refine card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ?_)
  have hD : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by linarith only [hn]) _) hD) h.mass

omit [Fintype V] in
lemma Stage.length (h : Stage F D n a e T j U A) (hn : 1 < n) (he : 0 < e) (hd : D.Nonempty) :
    (j:ℝ) ≤ a/e := by
  obtain ⟨x,hx⟩ := h.pos hn hd
  have hU : 0 < (U.card:ℝ) := (Real.rpow_pos_of_pos (by linarith only [hn]) _).trans_le h.full
  have hh : n^(-a+e*j) ≤ 1 := (mul_le_mul_iff_left₀ hU).mp
    ((h.density x hx).trans (by rw [one_mul]; exact Nat.cast_le.mpr (card_le_card inter_subset_left)))
  rw [le_div_iff₀ he]
  by_contra! hneg
  exact (Real.one_lt_rpow hn (by linarith only [hneg] : 0 < -a+e*j)).not_ge hh

omit [Fintype V] in
lemma Stage.next (h : Stage F D n a e T j U A) (hn : 1 < n) (he : 0 < e) (x : X) (hx : x ∈ A)
    (hm : n^(-a*T)*A.card ≤ ((partners F n e U A x).card:ℝ)) :
    Stage F D n a e T (j+1) (U ∩ F x) (partners F n e U A x) := by
  classical
  have hn' : 0 < n := by linarith only [hn]
  have hU : 0 < (U.card:ℝ) := (Real.rpow_pos_of_pos hn' _).trans_le h.full
  have hm' (y : X) (hy : y ∈ partners F n e U A x) : y ∈ A ∧ bad F n e U x y :=
    mem_filter.mp hy
  refine ⟨fun y hy => h.sub (hm' y hy).1,?_,?_,?_⟩
  · rw [Nat.cast_succ,show 1-a*((j:ℝ)+1) = -a+(1-a*j) by ring,Real.rpow_add hn']
    exact (mul_le_mul_of_nonneg_left h.full (by positivity)).trans (h.lower hn he x hx)
  · rw [Nat.cast_succ,show -a*T*((j:ℝ)+1) = -a*T+(-a*T*j) by ring,Real.rpow_add hn',mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.mass (by positivity)).trans hm
  · intro y hy
    obtain ⟨hy',hbad⟩ := hm' y hy
    unfold bad at hbad
    rw [show (U ∩ F x) ∩ F y = (U ∩ F x) ∩ (U ∩ F y) by ext; simp; tauto,
      Nat.cast_succ,show -a+e*((j:ℝ)+1) = e+(-a+e*j) by ring,Real.rpow_add hn']
    apply (mul_le_mul_iff_left₀ hU).mp
    refine le_trans ?_ hbad.le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (h.density y hy')
      (show 0 ≤ n^e * ((U ∩ F x).card:ℝ) by positivity))

end Regular
end
end PolyDiam.ManyStep


end

-- PolyManySelect
section

/-! # Stopping the regularisation and recording the size of the survivors -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Regular
variable {V X : Type} [Fintype V] [DecidableEq V] {n a e T : ℝ}
  (F : X → Finset V) (D : Finset X)

theorem select (hn : 1 < n) (hn' : (Fintype.card V:ℝ) = n)
    (ha : 0 ≤ a) (he : 0 < e) (ht : 0 ≤ T) (hd : D.Nonempty)
    (hF : ∀ x ∈ D, n^(1-a) ≤ ((F x).card:ℝ)) :
    ∃ U A, Result F D n a e T U A := by
  classical
  have hn₀ : 0 < n := by linarith only [hn]
  by_contra hneg
  have all (j : ℕ) : ∃ U A, Stage F D n a e T j U A := by
    induction j with
    | zero =>
      refine ⟨univ,D,Subset.rfl,?_,?_,fun x hx => ?_⟩
      · simp [hn']
      · simp [Real.rpow_zero]
      · rw [Nat.cast_zero,mul_zero,add_zero,card_univ,hn',univ_inter]
        exact le_trans (le_of_eq (by rw [show 1-a = -a+1 by ring,Real.rpow_add hn₀,Real.rpow_one]))
          (hF x hx)
    | succ j ih =>
      obtain ⟨U,A,h⟩ := ih
      by_cases hstep : ∃ x ∈ A, n^(-a*T)*A.card ≤ ((partners F n e U A x).card:ℝ)
      · obtain ⟨x,hx,hx'⟩ := hstep
        exact ⟨_,_,h.next hn he x hx hx'⟩
      push Not at hstep
      have hj := h.length hn he hd
      exfalso
      refine hneg ⟨U,A,h.sub,?_,?_,fun x hx => h.lower hn he x hx,?_⟩
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hj ha) 1)) h.full
      · exact le_trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn.le
            (mul_le_mul_of_nonpos_left hj (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)))
          (Nat.cast_nonneg _)) h.mass
      · exact (sum_le_sum (s := A) fun x hx => (hstep x hx).le).trans_eq
          (by rw [sum_const,nsmul_eq_mul])
  obtain ⟨j,hj⟩ := exists_nat_gt (a/e)
  obtain ⟨_,_,hh⟩ := all j
  exact hj.not_ge (hh.length hn he hd)

end Regular
end
end PolyDiam.ManyStep


end

-- PolyManyCoefficient
section

/-! # Two deterministic bounds on the density coefficient in A9 -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


variable {V : Type} [Fintype V] {i : ℕ}

lemma desc_lo (m : ℕ) (hm : 0 < (m:ℝ)) (hi : 4*(i:ℝ)^2 ≤ m) :
    3/4 * (m:ℝ)^i ≤ m.descFactorial i := by
  have h := falling.near hm hi
  rw [falling,le_div_iff₀ (by positivity)] at h
  exact h

lemma desc_hi (m i : ℕ) : (m.descFactorial i:ℝ) ≤ (m:ℝ)^i :=
  by exact_mod_cast Nat.descFactorial_le_pow m i

lemma rho_lo (F : Finset V) (hf : 0 < (F.card:ℝ)) (hi : i ≤ F.card)
    (hsize : 4*(i:ℝ)^2 ≤ F.card) :
    3/4 * ((F.card:ℝ)/Fintype.card V)^i ≤ rho i F := by
  have hn : 0 < ((Fintype.card V).descFactorial i:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hi.trans (card_le_univ _)))
  rw [div_pow,← mul_div_assoc,rho]
  exact div_le_div₀ (Nat.cast_nonneg _) (desc_lo _ hf hsize) hn (desc_hi _ _)

lemma coeff_bound (U F G H : Finset V) {x : ℝ}
    (hf : 0 < (F.card:ℝ)) (hg : 0 < (G.card:ℝ)) (hi : i ≤ F.card) (hi' : i ≤ G.card)
    (hF : 4*(i:ℝ)^2 ≤ F.card) (hG : 4*(i:ℝ)^2 ≤ G.card)
    (hx : (H.card:ℝ)*U.card ≤ x*F.card*G.card) :
    rho i U / (rho i F * rho i G) * rho i H ≤ 2*x^i := by
  have hn : 0 < ((Fintype.card V).descFactorial i:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hi.trans (card_le_univ _)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (rho_pos _ hi) (rho_pos _ hi'))]
  simp only [rho,div_mul_div_comm]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hxp : 0 ≤ x := by
    have h := (show 0 ≤ (H.card:ℝ)*U.card by positivity).trans hx
    exact (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h hg) hf)
  calc
    _ ≤ (U.card:ℝ)^i * (H.card:ℝ)^i :=
      mul_le_mul (desc_hi _ _) (desc_hi _ _) (by positivity) (by positivity)
    _ = ((H.card:ℝ)*U.card)^i := by rw [mul_pow,mul_comm]
    _ ≤ (x * F.card * G.card)^i := pow_le_pow_left₀ (by positivity) hx _
    _ ≤ 2*x^i * ((3/4 * (F.card:ℝ)^i) * (3/4 * (G.card:ℝ)^i)) := by
      rw [mul_pow,mul_pow]
      linarith only [show 0 ≤ x^i * (F.card:ℝ)^i * (G.card:ℝ)^i by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (desc_lo _ hf hF) (desc_lo _ hg hG) (by positivity) (by positivity))
      (by positivity)

end
end PolyDiam.ManyStep


end

-- PolyManyBundle
section

/-! # The packet associated with a regularised family of fixed sets -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev regions (c : Perm V) : Finset V := BoundaryDecay.fixed c

def clash (q : ℝ) (x y : Perm V) : Prop := q < (fixed (y⁻¹*x):ℝ)
def closePairs (D : Finset (Perm V)) (q : ℝ) (x : Perm V) := D.filter (clash q x)

def Thin (D : Finset (Perm V)) (q τ : ℝ) :=
  ∀ x ∈ D, ((closePairs D q x).card:ℝ) ≤ τ * D.card

def bundle (A : Finset (Perm V)) [Nonempty (↥A)] (U : Finset V) : Family V (↥A) where
  p := Mean.uniform
  c x := x.val
  U := U
  F x := U ∩ regions x.val
  sub _ := inter_subset_left
  fixes _ _ hz := (mem_filter.mp (mem_inter.mp hz).2).2

namespace Regular
variable {A D : Finset (Perm V)} {U : Finset V} {n a e T q : ℝ} {i : ℕ}

lemma Result.pos (h : Result regions D n a e T U A) (hn : 1 < n) (hd : D.Nonempty) :
    A.Nonempty := by
  have hD : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by linarith only [hn]) _) hD) h.mass))

lemma Result.thin (h : Result regions D n a e T U A) (hn : 1 < n)
    {p : ℝ} (ht : 0 ≤ T) (hp : a+a*(a/e) ≤ p) (hD : Thin D q (n^(-p*T))) :
    Thin A q (n^(-a*T)) := by
  intro x hx
  calc
    _ ≤ ((closePairs D q x).card:ℝ) := Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ h.sub))
    _ ≤ n^(-p*T) * D.card := hD x (h.sub hx)
    _ ≤ n^(-a*T+(-a*T*(a/e))) * D.card := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hn.le
        (by linarith only [mul_le_mul_of_nonneg_right hp ht])
    _ ≤ _ := by
      have hn' : 0 < n := by linarith only [hn]
      rw [Real.rpow_add hn',mul_assoc]
      exact mul_le_mul_of_nonneg_left h.mass (by positivity)

structure Wide (U : Finset V) (A : Finset (Perm V)) (i : ℕ) : Prop where
  pos : ∀ x ∈ A, 0 < ((U ∩ regions x).card:ℝ)
  rich : ∀ x ∈ A, i ≤ (U ∩ regions x).card
  width : ∀ x ∈ A, 4*(i:ℝ)^2 ≤ (U ∩ regions x).card

variable [Nonempty (↥A)]

lemma Wide.bound (h : Wide U A i) (x y : ↥A) {c : ℝ}
    (hc : (((U ∩ regions x.val) ∩ (U ∩ regions y.val)).card:ℝ) * U.card ≤
      c*(U ∩ regions x.val).card*(U ∩ regions y.val).card) :
    (bundle A U).coeff i x y ≤ 2*c^i :=
  coeff_bound _ _ _ _ (h.pos _ x.property) (h.pos _ y.property)
    (h.rich _ x.property) (h.rich _ y.property) (h.width _ x.property)
      (h.width _ y.property) hc

lemma Wide.rough (h : Wide U A i) (hn : 1 < n)
    (hr : Result regions D n a e T U A) (x y : ↥A) :
    (bundle A U).coeff i x y ≤ 2*n^(a*(i:ℝ)) := by
  have hn' : 0 < n := by linarith only [hn]
  rw [Real.rpow_mul_natCast hn'.le]
  apply h.bound
  have hu : (U.card:ℝ) ≤ n^a * (U ∩ regions x.val).card := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hr.density _ x.property) (by positivity))
    rw [← mul_assoc,← Real.rpow_add hn',add_neg_cancel,Real.rpow_zero,one_mul]
  rw [mul_comm _ (U.card:ℝ)]
  exact mul_le_mul hu (Nat.cast_le.mpr (card_le_card inter_subset_right))
    (Nat.cast_nonneg _) (by positivity)

lemma Wide.fail_le (h : Wide U A i) (hn : 1 < n) (q e : ℝ) (x y : ↥A) :
    (bundle A U).fail i q (2*n^(e*(i:ℝ))) x y ≤
      (if bad regions n e U x.val y.val then 1 else 0) +
      (if clash q x.val y.val then 1 else 0) := by
  by_cases hb : bad regions n e U x.val y.val
  · refine (Family.fail_range _ _ _ _ _).2.trans ?_
    simp only [hb,↓reduceIte]
    split <;> norm_num
  by_cases hc : clash q x.val y.val
  · exact (Family.fail_range _ _ _ _ _).2.trans_eq (by simp [hb,hc])
  have h₁ : (bundle A U).agreement x y ≤ q := le_of_not_gt hc
  have h₂ : (bundle A U).coeff i x y ≤ 2*n^(e*(i:ℝ)) := by
    rw [Real.rpow_mul_natCast (by linarith only [hn] : 0 ≤ n)]
    exact h.bound _ _ (le_of_not_gt hb)
  simp [Family.fail,h₁,h₂,hb,hc]

theorem exceptional (h : Wide U A i) (hn : 1 < n) (hr : Result regions D n a e T U A)
    (hc : Thin A q (n^(-a*T))) :
    (bundle A U).p.E (fun x => (bundle A U).p.E
      ((bundle A U).fail i q (2*n^(e*(i:ℝ))) x)) ≤ 2*n^(-a*T) := by
  have h' : 0 < (A.card:ℝ) := by rw [← Fintype.card_coe]; positivity
  let f (x : Perm V) := ((partners regions n e U A x).card:ℝ)
  let g (x : Perm V) := ((closePairs A q x).card:ℝ)
  refine le_trans (b := Mean.uniform.E fun x : ↥A =>
    (f x.val+g x.val)/A.card) (Mean.mono _ fun x => ?_) ?_
  · change Mean.uniform.E _ ≤ _
    rw [Mean.all,Fintype.card_coe]
    refine div_le_div_of_nonneg_right ((sum_le_sum fun y _ => h.fail_le hn q e x y).trans_eq ?_) h'.le
    rw [sum_add_distrib]
    simp only [f,g,partners,closePairs]
    rw [univ_eq_attach, sum_attach A (fun y =>
      if bad regions n e U x.val y then (1:ℝ) else 0),
      sum_attach A (fun y => if clash q x.val y then (1:ℝ) else 0)]
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [Mean.all,Fintype.card_coe,← sum_div,univ_eq_attach,
    sum_attach A (fun x => f x + g x),sum_add_distrib,
    div_le_iff₀ h',div_le_iff₀ h']
  have h₁ : (∑ x ∈ A, g x) ≤ A.card * (n^(-a*T)*A.card) :=
    (sum_le_sum (s := A) fun x hx => hc x hx).trans_eq (by rw [sum_const,nsmul_eq_mul])
  exact (add_le_add hr.typical h₁).trans_eq (by ring)

end Regular
end
end PolyDiam.ManyStep


end

-- PolyManyScale
section

/-! # Parameters of the large jump -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


def alpha (r : ℝ) := (r^8)⁻¹
def beta (r : ℝ) := (r^12)⁻¹
def charge (r : ℝ) := (r^2)⁻¹
def extra (r : ℝ) := 1/(10^7*r^13)
def depth (r : ℝ) := 1/(1000*r)
def toll (n r k : ℝ) := n^(-(1/10^8:ℝ)*beta r*k)

structure Scale (n k r T : ℝ) : Prop where
  base : 12 ≤ n
  root : 100 ≤ n^((1:ℝ)/10)
  level : 1000 ≤ k
  low : k ≤ n^((1:ℝ)/10000)
  top : T ≤ n^((1:ℝ)/10000)
  big : 10^20 ≤ r
  gap : k/8 ≤ alpha r*T
  saving : 1/2 ≤ beta r * log n
  deep : 10^8 ≤ beta r*k

namespace Scale
variable {n k r T : ℝ}

lemma arithmetic (hr : (10:ℝ)^20 ≤ r) :
    alpha r + alpha r * (alpha r/extra r) ≤ charge r ∧
    alpha r + alpha r * (alpha r/extra r) ≤ depth r ∧
    depth r ≤ 1/10 ∧
    800*alpha r*r ≤ 1 ∧ beta r ≤ 1 := by
  have hr₁ : 1 ≤ r := by linarith only [hr]
  have hr₀ : 0 < r := by linarith only [hr]
  have h : alpha r + alpha r * (alpha r/extra r) = (1 + 10^7*r^5)/r^8 := by
    unfold alpha extra
    field_simp
  rw [h]
  have h₁ : 1+10^7*r^5 ≤ r^6 := by
    have h₂ := mul_le_mul_of_nonneg_right hr (pow_nonneg hr₀.le 5)
    linarith only [h₂,one_le_pow₀ hr₁ (n := 5)]
  have h₂ : (1+10^7*r^5)/r^8 ≤ charge r := by
    rw [charge,div_le_iff₀ (by positivity)]
    exact h₁.trans_eq (by field_simp)
  refine ⟨h₂,h₂.trans ?_,?_,?_,?_⟩
  · unfold charge depth
    field_simp
    linarith only [hr]
  · unfold depth
    field_simp
    linarith only [hr]
  · unfold alpha
    field_simp
    linarith only [pow_le_pow_right₀ hr₁ (by decide : 1 ≤ 7),hr]
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hr₁)

variable (h : Scale n k r T)
include h

lemma large : 1 < n := lt_of_lt_of_le (by norm_num) h.base
lemma pos : 0 < n := zero_lt_one.trans h.large
lemma rk : 0 < r := lt_of_lt_of_le (by norm_num) h.big
lemma kk : 0 < k := lt_of_lt_of_le (by norm_num) h.level
lemma alpha_pos : 0 < alpha r := inv_pos.mpr (pow_pos h.rk _)
lemma beta_pos : 0 < beta r := inv_pos.mpr (pow_pos h.rk _)
lemma extra_pos : 0 < extra r := by have := h.rk; unfold extra; positivity
lemma tt : 0 < T := pos_of_mul_pos_right ((div_pos h.kk (by norm_num)).trans_le h.gap) h.alpha_pos.le

lemma room : 100*(r*k) ≤ T := by
  have hr := h.rk
  have h₁ := mul_le_mul_of_nonneg_left h.gap hr.le
  have h₂ := mul_le_mul_of_nonneg_right (arithmetic h.big).2.2.2.1 h.tt.le
  linarith only [h₁,h₂]

lemma price : 100*(r*k) * alpha r ≤ T * alpha r :=
  mul_le_mul_of_nonneg_right h.room h.alpha_pos.le

lemma toll_range : 0 < toll n r k ∧ toll n r k ≤ 1 := by
  refine ⟨Real.rpow_pos_of_pos h.pos _,Real.rpow_le_one_of_one_le_of_nonpos h.large.le ?_⟩
  have := mul_pos h.beta_pos h.kk
  linarith only [this]

lemma attrition :
    alpha r + alpha r * (alpha r / extra r) ≤ charge r := (arithmetic h.big).1

lemma survivors :
    1-depth r ≤ 1-alpha r*(alpha r / extra r) - alpha r := by
  linarith only [(arithmetic h.big).2.1]

lemma minimum : 9/10 ≤ 1-depth r := by
  linarith only [(arithmetic h.big).2.2.1]

lemma bs : beta r ≤ 1 := (arithmetic h.big).2.2.2.2

lemma scale_up : 1 ≤ n^((1:ℝ)/10000) := Real.one_le_rpow h.large.le (by norm_num)

lemma up {i : ℝ} (hi : i ≤ r*k) : i ≤ n^((1:ℝ)/10000) := by
  have h₁ := mul_pos h.rk h.kk
  linarith only [h.room,h₁,h.top,hi]

lemma margin {i : ℝ} (hi : i ≤ r*k) : i+1 ≤ n^((1:ℝ)/100) := by
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h.large.le
    (by norm_num : (1:ℝ)/10000 + 1/10000 ≤ 1/100))
  rw [Real.rpow_add h.pos]
  have h₂ : 2 ≤ n^((1:ℝ)/10000) := by linarith only [h.low,h.level]
  nlinarith only [h₂,h.up hi]

end Scale
end
end PolyDiam.ManyStep


end

-- PolyManyBudget
section

/-! # Error and decay budgets for a single jump -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


lemma slack {x y n c : ℝ} (hn : 1 ≤ n) (hc : c ≤ n) (h : x+1 ≤ y) :
    c*n^x ≤ n^y := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn'.le x)).trans ?_
  rw [mul_comm,← Real.rpow_add_one hn'.ne']
  exact Real.rpow_le_rpow_of_exponent_le hn h

namespace Scale
variable {n k r T i s : ℝ} (h : Scale n k r T)
include h

lemma ratio {S D P : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hK : S * D ≤ n^(T/(4*r^8))) (hP : P ≤ 2*n^(-alpha r*T)) :
    S * D * P ≤ (n^(-alpha r*T/4))^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left hP (mul_nonneg hS hD)) ?_
  have hn := h.pos
  refine le_trans (mul_le_mul_of_nonneg_right hK (by positivity)) ?_
  rw [mul_left_comm,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
  refine slack h.large.le (by linarith only [h.base]) ?_
  push_cast
  rw [show T/(4*r^8) = alpha r*T/4 by unfold alpha; field_simp]
  linarith only [h.gap,h.level]

lemma pairing (hi : i ≤ r*k) (hs : k ≤ 200*s) :
    2*n^(extra r*i) * n^(-beta r/30*s) +
      2*n^(alpha r*i) * n^(-alpha r*T/4) ≤ toll n r k^2 / 2 := by
  have h₀ : 8 * n^(extra r*i+ -beta r/30*s) ≤ toll n r k^2 := by
    rw [toll,← Real.rpow_mul_natCast h.pos.le]
    apply slack h.large.le (by linarith only [h.base])
    have h₁ := mul_le_mul_of_nonneg_left hi h.extra_pos.le
    have he : extra r * (r*k) = beta r * k / 10^7 := by
      have hr := h.rk
      unfold extra beta
      field_simp
    rw [he] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hs h.beta_pos.le
    push_cast
    linarith only [h₁,h₂,h.deep]
  have h₁ : 8 * n^(alpha r*i + -alpha r*T/4) ≤ toll n r k^2 := by
    rw [toll,← Real.rpow_mul_natCast h.pos.le]
    apply slack h.large.le (by linarith only [h.base])
    have h₂ := mul_le_mul_of_nonneg_left hi h.alpha_pos.le
    have h₃ := mul_le_mul_of_nonneg_right h.bs h.kk.le
    push_cast
    linarith only [h₂,h₃,h.price,h.level,h.gap]
  rw [Real.rpow_add h.pos] at h₀ h₁
  linarith only [h₀,h₁]

lemma tilted {u : ℝ} (hu : n^(-k/200) ≤ u) :
    (n^(-k/5))^2 ≤ u^2*(toll n r k^6/8) := by
  have hn := h.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hu 2)
    (show 0 ≤ toll n r k^6/8 by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm,toll,
    ← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
  apply slack h.large.le (by linarith only [h.base])
  push_cast
  linarith only [h.level,mul_le_mul_of_nonneg_right h.bs h.kk.le]

lemma smooth_cost {s : ℕ} (hs : (s:ℝ) ≤ k/100) :
    ((n:ℝ)^s * n^(k/100) * n^(-k/5))^2 ≤ toll n r k^6 / 8 := by
  have hn := h.pos
  rw [le_div_iff₀ (by norm_num),mul_comm,toll,← Real.rpow_natCast n s,← Real.rpow_add hn,
    ← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le]
  apply slack h.large.le (by linarith only [h.base])
  push_cast
  linarith only [h.level,mul_le_mul_of_nonneg_right h.bs h.kk.le,hs]

lemma coefficient {x y u : ℝ} (hx : n^(-k/200) ≤ x) (hy : n^(-k/200) ≤ y) (hu : u ≤ 1) :
    u / (x*y) ≤ n^(k/100) := by
  have hn := h.pos
  have hh : 0 < n^(-k/200) := by positivity
  rw [div_le_iff₀ (mul_pos (hh.trans_le hx) (hh.trans_le hy))]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy hh.le (hh.trans_le hx).le) (by positivity)))
  rw [← Real.rpow_add hn,← Real.rpow_add hn,
    show k/100 + (-k/200 + -k/200) = 0 by ring,Real.rpow_zero]

end Scale
end
end PolyDiam.ManyStep


end

-- PolyManySizes
section

/-! # Lower bounds for prefix densities on the regularised sets -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


lemma wide_number {n m i : ℝ} (hn : 1 ≤ n)
    (hbig : 4 ≤ n^((1:ℝ)/10000)) (hi : i ≤ n^((1:ℝ)/10000))
    (hi' : 0 ≤ i) (hm : n^((9:ℝ)/10) ≤ m) :
    0 < m ∧ i ≤ m ∧ 4*i^2 ≤ m := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  refine ⟨(Real.rpow_pos_of_pos hn' _).trans_le hm,
    hi.trans ((Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans hm),?_⟩
  refine le_trans (mul_le_mul hbig (pow_le_pow_left₀ hi' hi 2)
    (sq_nonneg _) (by positivity)) ?_
  rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn']
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans hm

namespace Scale
variable {n k r T : ℝ} (h : Scale n k r T)
include h

lemma density {d : ℝ} (hd : n^(1-alpha r*(alpha r/extra r)) ≤ d) :
    n^(1-depth r) ≤ d ∧ n^(1-depth r) ≤ n^(-alpha r)*d := by
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le h.large.le
      (by linarith only [h.survivors,h.alpha_pos])).trans hd
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg h.pos.le _))
    rw [← Real.rpow_add h.pos]
    exact Real.rpow_le_rpow_of_exponent_le h.large.le (by linarith only [h.survivors])

lemma width {i m : ℕ} (hi : (i:ℝ) ≤ r*k) (hm : n^(1-depth r) ≤ (m:ℝ)) :
    0 < (m:ℝ) ∧ i ≤ m ∧ 4*(i:ℝ)^2 ≤ m := by
  obtain ⟨h₁,h₂,h₃⟩ := wide_number h.large.le (by linarith only [h.low,h.level]) (h.up hi)
    (Nat.cast_nonneg _) ((Real.rpow_le_rpow_of_exponent_le h.large.le h.minimum).trans hm)
  exact ⟨h₁,Nat.cast_le.mp h₂,h₃⟩

variable {V : Type} [Fintype V]

lemma density_bound (hn : (Fintype.card V:ℝ) = n) {i : ℕ} (hi : (i:ℝ) ≤ r*k)
    {F : Finset V} (hf : n^(1-depth r) ≤ (F.card:ℝ)) :
    n^(-k/200) ≤ rho i F := by
  obtain ⟨hp,h₁,h₂⟩ := h.width hi hf
  refine le_trans ?_ (rho_lo F hp h₁ h₂)
  rw [hn]
  have he : n^(-depth r) ≤ (F.card:ℝ)/n := by
    rw [le_div_iff₀ h.pos,← Real.rpow_add_one h.pos.ne',neg_add_eq_sub]
    exact hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg h.pos.le _) he i) (by norm_num : (0:ℝ) ≤ 3/4))
  rw [← Real.rpow_mul_natCast h.pos.le]
  have h₃ : 2*n^(-k/200) ≤ n^(-depth r*(i:ℝ)) := by
    apply slack h.large.le (by linarith only [h.base])
    have hr := h.rk
    have h₀ := mul_le_mul_of_nonneg_left hi (by unfold depth; positivity : 0 ≤ depth r)
    rw [show depth r * (r*k) = k/1000 by unfold depth; field_simp] at h₀
    linarith only [h₀,h.level]
  linarith only [h₃,Real.rpow_nonneg h.pos.le (-k/200)]

variable [DecidableEq V] {D A : Finset (Perm V)} {U : Finset V}

lemma counts (hn : (Fintype.card V:ℝ) = n) {i : ℕ} (hi : (i:ℝ) ≤ r*k)
    (hr : Regular.Result regions D n (alpha r) (extra r) T U A) :
    Regular.Wide U A i ∧ i ≤ U.card ∧ n^(-k/200) ≤ rho i U ∧
      ∀ x ∈ A, n^(-k/200) ≤ rho i (U ∩ regions x) := by
  obtain ⟨hu,hf⟩ := h.density hr.full
  have h₁ (x) (hx : x ∈ A) := h.width hi (hf.trans (hr.density x hx))
  exact ⟨⟨fun x hx => (h₁ x hx).1,fun x hx => (h₁ x hx).2.1,fun x hx => (h₁ x hx).2.2⟩,
    (h.width hi hu).2.1,h.density_bound hn hi hu,
    fun x hx => h.density_bound hn hi (hf.trans (hr.density x hx))⟩

end Scale
end
end PolyDiam.ManyStep


end

-- PolyManyRows
section

/-! # The weighted jump for any locally flat middle law -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Scale

variable {V : Type} [Fintype V] [DecidableEq V] {σ d : Prob V} {i k : ℕ}
  {r T : ℝ} (h : Scale (Fintype.card V) k r T)
include h

omit [DecidableEq V] in
lemma exponents {j : ℕ} (hj : (j:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/10000)) :
    j ≤ Fintype.card V ∧ 4*(j:ℝ)^2 ≤ Fintype.card V ∧
      (j:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/100) ∧
      (j:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/5) := by
  have h₀ : (Fintype.card V:ℝ)^((9:ℝ)/10) ≤ (Fintype.card V:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h.large.le
      (by norm_num : (9:ℝ)/10 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨_,h₁,h₂⟩ := wide_number h.large.le (by linarith only [h.low,h.level]) hj
    (Nat.cast_nonneg _) h₀
  exact ⟨Nat.cast_le.mp h₁,h₂,hj.trans (Real.rpow_le_rpow_of_exponent_le
    h.large.le (by norm_num)),hj.trans (Real.rpow_le_rpow_of_exponent_le h.large.le
    (by norm_num))⟩

lemma probes (hp : Precise σ k) (hi : (i:ℝ) ≤ r*k) :
    let n := (Fintype.card V:ℝ)
    Flat σ i (n^(-(k:ℝ)/5)) ∧ Smooth σ i (k/100) (n^(-(k:ℝ)/5)) ∧
    Sharp V i (k/100) (n^(1-beta r)) (n^(-beta r/30*((k/100:ℕ):ℝ))) := by
  obtain ⟨hi₁,hi₂,_,hi₃⟩ := h.exponents (h.up hi)
  obtain ⟨hk₁,_,hk₂,hk₃⟩ := h.exponents h.low
  have hk₀ : 1000 ≤ k := Nat.cast_le (α := ℝ) |>.mp (by exact_mod_cast h.level)
  have hr := compare hp h.base (by omega) hk₁ hk₂ hi₁ hi₂ (h.margin hi)
  exact ⟨hr.1,hr.2,Variable.sharp_rate h.large.le h.beta_pos h.bs h.saving h.root hi₃
    ((Nat.cast_le.mpr (Nat.div_le_self k 100)).trans hk₃)⟩

lemma rows {D A : Finset (Perm V)} [Nonempty (↥A)] {U : Finset V}
    (hp : Precise σ k) (hi : (i:ℝ) ≤ r*k)
    (hr : Regular.Result regions D (Fintype.card V) (alpha r) (extra r) T U A)
    (hD : Thin D ((Fintype.card V:ℝ)^(1-beta r)) ((Fintype.card V:ℝ)^(-charge r*T)))
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ z, d.w z ≤ M) (B : Finset (Perm V))
    (hz : ∀ g z x, x ∈ D → σ.w g ≠ 0 → d.w (z * (x * g⁻¹)) ≠ 0 → z ∈ B)
    (hB : (B.card:ℝ) * M ≤ (Fintype.card V:ℝ)^(T/(4*r^8))) {δ : ℝ}
    (hδ : PrefixBound i (triple σ d) δ) :
    RowBound i (k/100) (triple σ d) (2*δ + 7*toll (Fintype.card V) r k) := by
  obtain ⟨hw,hu,hru,hrf⟩ := h.counts rfl hi hr
  obtain ⟨hl,hsm,hsharp⟩ := h.probes hp hi
  have hf := Regular.exceptional hw h.large hr (hr.thin h.large h.tt.le h.attrition hD)
  have hprob := h.ratio (Nat.cast_nonneg B.card) hM hB hf
  have hn := h.pos
  have hk : 1000 ≤ k := by exact_mod_cast h.level
  have h₁ : (k:ℝ) ≤ 200*((k/100:ℕ):ℝ) := by
    exact_mod_cast (by omega : k ≤ 200*(k/100))
  have h₂ : ((k/100:ℕ):ℝ) ≤ (k:ℝ)/100 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : k/100*100 ≤ k)
  have h₃ : -beta r/30*((k/100:ℕ):ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [h.beta_pos]) (Nat.cast_nonneg _)
  exact (bundle A U).jump σ d (fun x => hw.rich _ x.property) hu
    hsharp (by positivity) (by positivity) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos h.large.le h₃) (hw.rough h.large hr)
    (by positivity) hd B (fun g z x => hz g z _ (hr.sub x.property))
    hprob (h.pairing hi h₁) h.toll_range.1 h.toll_range.2 hl hsm
    (fun x => h.tilted (hrf _ x.property)) (h.tilted hru)
    (fun x y => h.coefficient (hrf _ x.property) (hrf _ y.property) (rho_le _))
    (h.smooth_cost h₂) hδ

end Scale
end
end PolyDiam.ManyStep


end

-- PolyManyGain
section

/-! # A5–A10. One simultaneous family works for the entire interval of new degrees -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


open WordBall

variable {V : Type} [Fintype V] [DecidableEq V] {S D : Finset (Perm V)}
  {W k : ℕ} {r : ℝ}

structure Candidate (S : Finset (Perm V)) (W : ℕ) (D : Finset (Perm V)) (r : ℝ) : Prop where
  sub : D ⊆ ball S (10*W)
  pos : D.Nonempty
  fixed : ∀ x ∈ D, (Fintype.card V:ℝ)^(1-alpha r) ≤ (PolyDiam.fixed x:ℝ)
  thin : Thin D ((Fintype.card V:ℝ)^(1-beta r))
    ((Fintype.card V:ℝ)^(-charge r * exponent S W))

lemma uniform_ball (S : Finset (Perm V)) (R : ℕ) :
    (Five.ballLaw S R).Supported S R ∧
      ∀ z, (Five.ballLaw S R).w z ≤ ((ball S R).card:ℝ)⁻¹ := by
  constructor
  · intro g hg
    by_contra h
    exact hg (by simp [Five.ballLaw,h])
  · intro z
    change (if _ then _ else _) ≤ _
    split
    · exact le_rfl
    positivity

theorem gain (hs : ∀ g ∈ S, g⁻¹ ∈ S) (he : ExactAt S W k)
    (h : Scale (Fintype.card V) k r (exponent S W))
    (hr : r ≤ 2*(log (Fintype.card V))^((1:ℝ)/12)) (hc : Candidate S W D r) :
    ManyGain S W k := by
  obtain ⟨σ,hsσ,hp⟩ := he
  obtain ⟨U,A,hA⟩ := Regular.select regions D h.large rfl h.alpha_pos.le h.extra_pos
    h.tt.le hc.pos hc.fixed
  have : Nonempty (↥A) := by
    obtain ⟨x,hx⟩ := hA.pos h.large hc.pos
    exact ⟨⟨x,hx⟩⟩
  refine ⟨r,h.big,hr,fun R _ _ hB =>
    ⟨σ,Five.ballLaw S R,hp,hsσ,(uniform_ball S R).1,?_⟩⟩
  intro j _ hj δ _ hδ
  have hi : ((j-k/100:ℕ):ℝ) ≤ r*k :=
    (Nat.cast_le.mpr (Nat.sub_le j _)).trans ((Nat.cast_le.mpr hj).trans (Nat.floor_le
      (mul_nonneg h.rk.le (Nat.cast_nonneg _))))
  refine h.rows hp hi hA hc.thin (by positivity) (uniform_ball S R).2 (ball S (R+11*W)) ?_ ?_ hδ
  · intro g z x hx hg hz
    have hg' := hsσ g hg
    have hd := (uniform_ball S R).1 _ hz
    have h₁ := mul_mem (mul_mem hd hg') (inv_mem hs (hc.sub hx))
    rw [show z * (x * g⁻¹) * g * x⁻¹ = z by group,
      show R+W+10*W = R+11*W by omega] at h₁
    exact h₁
  · have hb : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr
      (card_pos.mpr ⟨1,WordBall.one_mem _ _⟩)
    rw [← div_eq_mul_inv,div_le_iff₀ hb,mul_comm _ ((ball S R).card:ℝ)]
    exact hB

end
end PolyDiam.ManyStep


end
