import Lax998107Proofs.DiameterBatch067
import Lax998107Proofs.DiameterBatch025

namespace Lax998107Proofs

-- PolyManyExclusions
section

/-! # Charging the exceptional rows to mean-square estimates -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}
  {σ d : Prob V} {t δ ε : ℝ}

def Flat (σ : Prob V) (i : ℕ) (ε : ℝ) : Prop :=
  ∀ H : Finset V,
    (∑ P : Tuple V i, ((Mean.law σ).E (fun g => gate H (onTuple i g⁻¹ P)) - rho i H)^2) ≤
      Fintype.card (Tuple V i) * ε^2

def retest (σ : Prob V) (H : Finset V) (P : Tuple V i) :=
  (Mean.law σ).E (fun g => tile H (onTuple i g⁻¹ P))

def Near (i : ℕ) (l : Tuple V i → ℝ) (t : ℝ) :=
  (∑ P, (l P-1)^2) ≤ Fintype.card (Tuple V i) * (t^6 / 8)

omit [DecidableEq V] in
theorem near_avg (p : Mean X) (f : X → Tuple V i → ℝ)
    (h : ∀ x, Near i (f x) t) : Near i (fun P => p.E (fun x => f x P)) t := by
  unfold Near
  refine le_trans (b := ∑ P, p.E (fun x => (f x P-1)^2)) ?_ ?_
  · refine sum_le_sum fun P _ => ?_
    have hp := p.squares (fun x => f x P-1)
    rw [Mean.sub,Mean.const] at hp
    exact hp
  rw [← Mean.through]
  exact p.bounded h

lemma flat_near (h : Flat σ i ε) (H : Finset V)
    (hp : 0 < rho i H) (he : ε^2 ≤ rho i H ^2 * (t^6 / 8)) :
    Near i (retest σ H) t := by
  have h₁ (P : Tuple V i) :
      (retest σ H P - 1)^2 =
      ((Mean.law σ).E (fun g => gate H (onTuple i g⁻¹ P)) - rho i H)^2 / rho i H ^ 2 := by
    simp only [retest,tile,div_eq_mul_inv,Mean.right]
    rw [← inv_pow,← mul_pow,sub_mul,mul_inv_cancel₀ hp.ne']
  unfold Near
  simp_rw [h₁]
  rw [← sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  exact (h H).trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring))

lemma select_small {Y : Type} [Fintype Y] (f : Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) (ht : 0 < t)
    (hh : (∑ y, f y) ≤ Fintype.card Y * (t^6/4)) :
    ∃ B : Finset Y, (B.card:ℝ) ≤ t^2 * Fintype.card Y ∧ ∀ y ∉ B, f y ≤ t^4 / 4 := by
  let B := univ.filter (fun y => t^4/4 < f y)
  refine ⟨B,?_,fun y hy => le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < t^4/4)).mp
  calc
    _ = ∑ _y ∈ B, t^4/4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ B, f y := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ ≤ ∑ y, f y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
    _ ≤ _ := hh.trans_eq (by ring)

omit [DecidableEq V] in
lemma near_small {l : Tuple V i → ℝ} (h : Near i l t) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ O : Finset (Tuple V i), (O.card:ℝ) ≤ t^2 * Fintype.card (Tuple V i) ∧
      ∀ Q ∉ O, l Q ≤ 2 := by
  obtain ⟨O,ho,hb⟩ := select_small (fun P => (l P - 1)^2)
    (fun P => sq_nonneg _) ht (h.trans (mul_le_mul_of_nonneg_left
    (by linarith only [show 0 ≤ t^6 by positivity]) (Nat.cast_nonneg _)))
  refine ⟨O,ho,fun Q hQ => ?_⟩
  have hu : t^4 ≤ 1 := pow_le_one₀ ht.le ht'
  have h₁ := le_of_sq_le_sq (show (l Q-1)^2 ≤ (1:ℝ)^2 by
    linarith only [hb Q hQ,hu]) zero_le_one
  linarith only [h₁]

namespace Packet
variable (A : Packet V R X i)

lemma left_retest (Q : Tuple V i) :
    A.data.leftCost Q σ = A.outer.E fun r => retest σ ((A.U r).image (A.rep r)) Q := by
  change (Mean.law σ).E (fun γ => A.outer.E (fun r =>
    A.data.bill r (onTuple i (A.rep r)⁻¹ (onTuple i γ⁻¹ Q)))) = _
  rw [Mean.swap]
  refine A.outer.congr fun r => (Mean.law σ).congr fun g => ?_
  rw [A.bill_eq]
  have he (B : Tuple V i) :
      gate (A.U r) (onTuple i (A.rep r)⁻¹ B) = gate ((A.U r).image (A.rep r)) B := by
    have hx (j : Fin i) : (onTuple i (A.rep r)⁻¹ B) j ∈ A.U r ↔
        B j ∈ (A.U r).image (A.rep r) := by
      rw [Finset.mem_image]
      exact ⟨fun h => ⟨_,h,(A.rep r).apply_symm_apply (B j)⟩,
        fun ⟨x,h,hx⟩ => by change (A.rep r).symm (B j) ∈ A.U r; rw [← hx,Equiv.symm_apply_apply]; exact h⟩
    simp only [gate,hx]
  simp only [tile,rho,he,card_image_of_injective _ (A.rep r).injective]

lemma left_near (h : Flat σ i ε)
    (he : ∀ r, ε^2 ≤ rho i (A.U r)^2 * (t^6/8)) :
    Near i (fun Q => A.data.leftCost Q σ) t := by
  simp_rw [left_retest]
  apply near_avg
  intro r
  apply flat_near h
  · apply rho_pos
    rw [card_image_of_injective _ (A.rep r).injective]
    exact A.full r
  · simp only [rho,card_image_of_injective _ (A.rep r).injective]
    exact he r

lemma input_small (σ : Prob V) {l : Tuple V i → ℝ} (h : Near i l t)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hc : (∑ P, A.cost σ s P) ≤ Fintype.card (Tuple V i) * (t^6 / 8)) :
    ∃ I : Finset (Tuple V i), (I.card:ℝ) ≤ t^2 * Fintype.card (Tuple V i) ∧
      ∀ P ∉ I, (Mean.law σ).E (fun g => (l (onTuple i g P)-1)^2) ≤ t^2 ∧
        A.cost σ s P ≤ (t^2/2)^2 := by
  let f (P : Tuple V i) := (Mean.law σ).E (fun g => (l (onTuple i g P)-1)^2)
  have h₁ : (∑ P, f P) = ∑ P, (l P-1)^2 := by
    unfold f
    rw [← Mean.through]
    refine Eq.trans ?_ ((Mean.law σ).const _)
    exact Mean.congr _ fun g => Equiv.sum_comp (onTuple i g) (fun P => (l P-1)^2)
  have hf (P) : 0 ≤ f P := Mean.nonneg _ fun g => sq_nonneg _
  have ha (P) : 0 ≤ A.cost σ s P := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : (∑ P, (f P + A.cost σ s P)) ≤ Fintype.card (Tuple V i) * (t^6/4) := by
    rw [sum_add_distrib,h₁]
    exact (add_le_add h hc).trans_eq (by ring)
  obtain ⟨I,hi,hb⟩ := select_small _ (fun P => add_nonneg (hf P) (ha P)) ht h₂
  refine ⟨I,hi,fun P hp => ?_⟩
  change f P ≤ _ ∧ _
  have h₃ := hb P hp
  have h₄ : t^4 ≤ t^2 := pow_le_pow_of_le_one ht.le ht' (by decide)
  constructor
  · linarith only [h₃,h₄,ha P,sq_nonneg t]
  · linarith only [h₃,hf P]

theorem weighted (σ : Prob V) {l : Tuple V i → ℝ}
    (hi : i ≤ Fintype.card V) (ht : 0 < t) (ht' : t ≤ 1)
    (hd : A.data.Represents d l) (hp : PrefixBound i (triple σ d) δ)
    (hl : Near i l t) (hu : Near i (fun Q => A.data.leftCost Q σ) t)
    (hc : (∑ P, A.cost σ s P) ≤ Fintype.card (Tuple V i) * (t^6 / 8))
    (hr : ∀ P, ∀ v : Row V s, harmonic prefixRow P v →
      A.data.rightCost P v (Prob.unif V) ≤ t^2/2 * energy v) :
    RowBound i s (triple σ d) (2*δ+7*t) := by
  obtain ⟨I,hI,hI'⟩ := A.input_small σ hl ht ht' hc
  obtain ⟨O,hO,hO'⟩ := near_small hu ht ht'
  refine Record.weighted_step hd ht hi hp I O hI hO (fun P hP => (hI' P hP).1) hO' ?_
  intro P hP v hv
  exact (A.right_transfer σ P v hv (by positivity) (hI' P hP).2).trans
    (by linarith only [hr P v hv])

end Packet
end
end PolyDiam.ManyStep


end

-- PolyManyFibre
section

/-! # Disintegrating the word law over a recorded permutation -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


structure Fibre (X Z : Type) [Fintype X] [Fintype Z] where
  prior : Mean X
  words : Mean Z
  read : X → Perm Z

namespace Fibre

variable {X Z : Type} [Fintype X] [Fintype Z] (B : Fibre X Z)

def mass (z : Z) (x : X) := B.words.w (B.read x z)
def marginal (z : Z) := B.prior.E (B.mass z)

lemma mass_total (x : X) : ∑ z, B.mass z x = 1 :=
  (Equiv.sum_comp (B.read x) _).trans B.words.total

def record : Mean Z where
  w := B.marginal
  nn z := B.prior.nonneg (fun _ => B.words.nn _)
  total := by simp only [marginal,← Mean.through,B.mass_total,Mean.const]

def cond (z : Z) : Mean X where
  w x := if B.marginal z = 0 then B.prior.w x else B.prior.w x * B.mass z x / B.marginal z
  nn x := by
    split
    · exact B.prior.nn x
    · exact div_nonneg (mul_nonneg (B.prior.nn _) (B.words.nn _)) (B.record.nn _)
  total := by
    by_cases h : B.marginal z = 0
    · simp only [h,↓reduceIte,B.prior.total]
    · simp only [h,↓reduceIte,← sum_div]
      exact div_self h

lemma joint (z : Z) (x : X) :
    B.marginal z * (B.cond z).w x = B.prior.w x * B.mass z x := by
  unfold cond
  dsimp only
  split
  next h =>
    rw [h,zero_mul]
    refine le_antisymm (mul_nonneg (B.prior.nn _) (B.words.nn _)) ?_
    exact (single_le_sum (f := fun x => B.prior.w x * B.mass z x)
      (fun i _ => mul_nonneg (B.prior.nn i) (B.words.nn _)) (mem_univ x)).trans_eq h
  next h => field_simp

lemma restore (f : X → Z → ℝ) :
    B.record.E (fun z => (B.cond z).E (fun x => f x (B.read x z))) =
      B.prior.E fun x => B.words.E (f x) := by
  change (∑ z, B.marginal z * (∑ x, (B.cond z).w x * f x (B.read x z))) = _
  simp only [mul_sum,← mul_assoc,B.joint]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    simp only [mass,mul_assoc,← mul_sum]
    exact congrArg (B.prior.w x * ·) (Equiv.sum_comp (B.read x) (fun z => B.words.w z * f x z))

def chance (f : X → X → ℝ) (z : Z) :=
  (B.cond z).E (fun x => (B.cond z).E (fun y => f x y))

lemma crosses (f : X → X → ℝ) (z : Z) :
    B.marginal z ^ 2 * B.chance f z =
      B.prior.E fun x => B.prior.E fun y => B.mass z x * B.mass z y * f x y := by
  simp only [chance,Mean.E,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  calc
    _ = B.marginal z * (B.cond z).w x * (B.marginal z * (B.cond z).w y) * f x y := by ring
    _ = _ := by rw [B.joint,B.joint]; ring

lemma chance_sq (f : X → X → ℝ) (h : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1)
    {D : ℝ} (hd : ∀ z, B.words.w z ≤ D) :
    (∑ z, (B.marginal z * B.chance f z)^2) ≤
      D * B.prior.E fun x => B.prior.E (f x) := by
  calc
    _ ≤ ∑ z, B.marginal z ^ 2 * B.chance f z := by
      refine sum_le_sum fun z _ => ?_
      rw [mul_pow]
      have h0 : 0 ≤ B.chance f z := (B.cond z).nonneg
        fun x => (B.cond z).nonneg fun y => (h x y).1
      have h1 : B.chance f z ≤ 1 := (B.cond z).bounded
        fun x => (B.cond z).bounded fun y => (h x y).2
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h0,h1]) (sq_nonneg _)
    _ ≤ ∑ z, B.prior.E fun x => B.prior.E fun y => B.mass z x * (D * f x y) := by
      refine sum_le_sum fun z _ => ?_
      rw [B.crosses]
      refine B.prior.mono fun x => B.prior.mono fun y => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd _) (h x y).1)
        (B.words.nn _)
    _ = _ := by simp only [← Mean.through,← sum_mul,B.mass_total,one_mul,Mean.left]

theorem inflation (f : X → X → ℝ) (h : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1)
    {D : ℝ} (hd : ∀ z, B.words.w z ≤ D) (S : Finset Z)
    (hs : ∀ z x, B.mass z x ≠ 0 → z ∈ S) :
    B.record.E (B.chance f) ^ 2 ≤
      (S.card:ℝ) * D * B.prior.E (fun x => B.prior.E (f x)) := by
  have hz : B.record.E (B.chance f) = ∑ z ∈ S, B.marginal z * B.chance f z := by
    symm
    refine sum_subset (subset_univ S) (fun z _ hS => ?_)
    have h0 (x : X) : B.mass z x = 0 := by_contra fun h' => hS (hs z x h')
    simp only [marginal,funext h0,Mean.const,zero_mul]
  rw [hz,mul_assoc]
  refine le_trans (sq_sum_le_card_mul_sum_sq (s := S) (f := fun z => B.marginal z * B.chance f z))
    (mul_le_mul_of_nonneg_left (le_trans ?_ (B.chance_sq f h hd)) (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end Fibre
end
end PolyDiam.ManyStep



end

-- PolyManyFamily
section

/-! # The recorded word z = d h c⁻¹ and two independent draws from its fibre -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


structure Family (V X : Type) [Fintype X] where
  p : Mean X
  c : X → Perm V
  U : Finset V
  F : X → Finset V
  sub : ∀ x, F x ⊆ U
  fixes : ∀ x z, z ∈ F x → c x z = z

namespace Family
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
  (A : Family V X) (σ d : Prob V) {i : ℕ}
  (hi : ∀ x, i ≤ (A.F x).card) (hu : i ≤ A.U.card)

def fibre (h : Perm V) : Fibre X (Perm V) where
  prior := A.p
  words := Mean.law d
  read x := Equiv.mulRight (A.c x * h⁻¹)

def packet : Packet V (Perm V × Perm V) X i where
  outer := (Mean.law σ).pair fun h => (A.fibre d h).record
  inner r := (A.fibre d r.1).cond r.2
  word r x := r.2 * (A.c x * r.1⁻¹)
  rep r := r.2 * r.1⁻¹
  U r := A.U.image r.1
  F r x := (A.F x).image r.1
  rich r x := by rw [card_image_of_injective _ r.1.injective]; exact hi x
  full r := by rw [card_image_of_injective _ r.1.injective]; exact hu
  sub r x := Finset.image_subset_image (A.sub x)
  action r x y hy := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    simp only [Perm.mul_apply,show r.1⁻¹ (r.1 v) = v from r.1.symm_apply_apply v,A.fixes x v hv]

omit [Fintype V] in
lemma gate_image (H : Finset V) (h : Perm V) (P : Tuple V i) :
    gate (H.image h) P = gate H (onTuple i h⁻¹ P) := by
  have he (j : Fin i) : P j ∈ H.image h ↔ (onTuple i h⁻¹ P) j ∈ H := by
    rw [mem_image]
    exact ⟨fun ⟨x,hx,e⟩ => by change h.symm (P j) ∈ H; rw [← e,symm_apply_apply]; exact hx,
      fun hy => ⟨_,hy,h.apply_symm_apply _⟩⟩
  simp only [gate,he]

lemma rho_image (H : Finset V) (h : Perm V) : rho i (H.image h) = rho i H := by
  simp only [rho,card_image_of_injective _ h.injective]

def expectation (S : Tuple V i) := A.p.E fun x => retest σ (A.F x) S

theorem represents : (A.packet σ d hi hu).data.Represents d (A.expectation σ) := by
  intro P f
  simp only [Packet.data,packet,Mean.pair_E]
  have h (g : Perm V) :
      (A.fibre d g).record.E (fun z => ((A.fibre d g).cond z).E
        (fun x => tile ((A.F x).image g) P * f (z * (A.c x * g⁻¹)))) =
      A.p.E (fun x => (Mean.law d).E (fun w =>
        tile ((A.F x).image g) P * f w)) :=
    (A.fibre d g).restore (fun x w => tile ((A.F x).image g) P * f w)
  simp_rw [h,Mean.left,Mean.right]
  rw [Mean.swap]
  simp only [expectation,retest,tile,gate_image,rho_image]

theorem lifted (f : X → X → ℝ) (hf : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1)
    {D : ℝ} (hd : ∀ z, d.w z ≤ D) (S : Finset (Perm V))
    (hs : ∀ h z x, σ.w h ≠ 0 → d.w (z * (A.c x * h⁻¹)) ≠ 0 → z ∈ S)
    {t : ℝ} (ht : 0 ≤ t)
    (h : (S.card:ℝ) * D * A.p.E (fun x => A.p.E (f x)) ≤ t^2) :
    (A.packet σ d hi hu).both (fun _ => f) ≤ t := by
  simp only [Packet.both,packet,Mean.pair_E]
  rw [← (Mean.law σ).const t]
  refine (Mean.law σ).mono_on fun g hg => le_of_sq_le_sq ?_ ht
  exact ((A.fibre d g).inflation f hf hd S (fun z x => hs g z x hg)).trans h

end Family
end
end PolyDiam.ManyStep



end

-- PolyManyBad
section

/-! # The two exceptional pair events in A9 -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
  {i s : ℕ}

def Sharp (V : Type) [Fintype V] [DecidableEq V] (i s : ℕ) (q u : ℝ) :=
  ∀ (H : Finset V) (w : Perm V), (∀ z ∈ H, w z = z) →
    ∀ (P : Tuple V i) (v : Row V s), harmonic prefixRow P v →
      test (Prob.unif V) H w P v ≤ rho i H * (if (fixed w:ℝ) ≤ q then u else 1) * energy v

lemma fixed_conj (g w : Perm V) : fixed (g * w * g⁻¹) = fixed w := by
  let H := univ.filter fun z => w z = z
  have he : univ.filter (fun z => (g * w * g⁻¹) z = z) = H.image g := by
    ext z
    obtain ⟨x,rfl⟩ := g.surjective z
    rw [mem_filter,mem_image]
    simp [H,g.injective.eq_iff]
  rw [fixed,he,card_image_of_injective _ g.injective]
  rfl

namespace Family
variable (A : Family V X) (σ d : Prob V)
  (hi : ∀ x, i ≤ (A.F x).card) (hu : i ≤ A.U.card)
  {u q C G D t m : ℝ}

def coeff (i : ℕ) (x y : X) :=
  rho i A.U / (rho i (A.F x) * rho i (A.F y)) * rho i (A.F x ∩ A.F y)

def agreement (x y : X) : ℝ := fixed ((A.c y)⁻¹ * A.c x)

def fail (i : ℕ) (q G : ℝ) (x y : X) :=
  if A.agreement x y ≤ q ∧ A.coeff i x y ≤ G then (0:ℝ) else 1

lemma fail_range (q G : ℝ) (x y : X) : A.fail i q G x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold fail
  split <;> simp

lemma factor_image (r : Perm V × Perm V) (x y : X) :
    (A.packet σ d hi hu).factor r x y =
      rho i A.U / (rho i (A.F x) * rho i (A.F y)) := by
  simp only [Packet.factor,packet,rho_image]

lemma coeff_image (r : Perm V × Perm V) (x y : X) :
    (A.packet σ d hi hu).factor r x y *
      rho i ((A.packet σ d hi hu).overlap r x y) = A.coeff i x y := by
  rw [A.factor_image,coeff]
  congr 1
  simp only [Packet.overlap,packet,← Finset.image_inter _ _ r.1.injective,rho_image]

lemma fixed_image (r : Perm V × Perm V) (x y : X) :
    (fixed ((A.packet σ d hi hu).quot r x y):ℝ) = A.agreement x y := by
  have h : (A.packet σ d hi hu).quot r x y = r.1 * ((A.c y)⁻¹ * A.c x) * r.1⁻¹ := by
    simp only [Packet.quot,packet]
    group
  rw [h,fixed_conj,agreement]

end Family
end
end PolyDiam.ManyStep



end

-- PolyManyJump
section

/-! # A single bilinear estimate at j = i + s (A7–A10) -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Family
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
  {i s : ℕ} (A : Family V X) (σ d : Prob V)
  (hi : ∀ x, i ≤ (A.F x).card) (hu : i ≤ A.U.card)
  {u q C G D t m ε M δ : ℝ}

theorem piece (hs : Sharp V i s q u) (hG : 0 ≤ G)
    (hU : 0 ≤ u) (hu' : u ≤ 1) (hc : ∀ x y, A.coeff i x y ≤ C)
    (P : Tuple V i) (v : Row V s) (hv : harmonic prefixRow P v)
    (r : Perm V × Perm V) (x y : X) :
    let B := A.packet σ d hi hu
    B.factor r x y * test (Prob.unif V) (B.overlap r x y) (B.quot r x y) P v ≤
      (G*u + C*A.fail i q G x y) * energy v := by
  let B := A.packet σ d hi hu
  refine (mul_le_mul_of_nonneg_left (hs _ _ (B.fixes r x y) P v hv) (B.factor_nn r x y)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  unfold B
  rw [A.coeff_image,A.fixed_image,fail]
  by_cases h : A.agreement x y ≤ q ∧ A.coeff i x y ≤ G
  · simp only [h,true_and,↓reduceIte,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right h.2 hU
  · simp only [h,↓reduceIte,mul_one]
    refine le_add_of_nonneg_of_le (mul_nonneg hG hU) ?_
    have h₀ : 0 ≤ A.coeff i x y := mul_nonneg
      (div_nonneg (rho_nn _) (mul_nonneg (rho_nn _) (rho_nn _))) (rho_nn _)
    refine le_trans (mul_le_of_le_one_right h₀ ?_) (hc x y)
    split; exact hu'; exact le_rfl

include hi hu in
theorem jump
    (hs : Sharp V i s q u) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hU : 0 ≤ u) (hu' : u ≤ 1) (hc : ∀ x y, A.coeff i x y ≤ C)
    (hm : 0 ≤ m) (hd : ∀ z, d.w z ≤ D) (S : Finset (Perm V))
    (hz : ∀ h z x, σ.w h ≠ 0 → d.w (z * (A.c x * h⁻¹)) ≠ 0 → z ∈ S)
    (hf : (S.card:ℝ) * D * A.p.E (fun x => A.p.E (A.fail i q G x)) ≤ m^2)
    (hg : G*u + C*m ≤ t^2/2)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hL : Flat σ i ε) (hR : Smooth σ i s ε)
    (hl : ∀ x, ε^2 ≤ rho i (A.F x)^2 * (t^6 / 8))
    (hr : ε^2 ≤ rho i A.U^2 * (t^6 / 8))
    (hM : ∀ x y, rho i A.U / (rho i (A.F x) * rho i (A.F y)) ≤ M)
    (he : ((Fintype.card V:ℝ)^s * M * ε)^2 ≤ t^6 / 8)
    (hp : PrefixBound i (triple σ d) δ) :
    RowBound i s (triple σ d) (2*δ+7*t) := by
  let B := A.packet σ d hi hu
  refine B.weighted σ (hu.trans (card_le_univ _)) ht ht' (A.represents σ d hi hu) hp
    ?_ ?_ ?_ ?_
  · exact near_avg A.p (fun x => retest σ (A.F x))
      (fun x => flat_near hL _ (rho_pos _ (hi x)) (hl x))
  · apply B.left_near hL
    intro r
    simp only [B,packet,rho_image]
    exact hr
  · exact (B.cost_total σ hR (fun r x y => (A.factor_image σ d hi hu r x y).le.trans
      (hM x y))).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  intro P v hv
  rw [B.right_eq]
  refine (B.both_mono (A.piece σ d hi hu hs hG hU hu' hc P v hv)).trans ?_
  have hb := A.lifted σ d hi hu _ (A.fail_range q G) hd S hz hm hf
  simp only [Packet.both,Mean.right,Mean.add,Mean.left,Mean.const]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add_right (mul_le_mul_of_nonneg_left hb hC) _).trans hg)
    (sum_nonneg fun _ _ => sq_nonneg _)

end Family
end
end PolyDiam.ManyStep



end

-- PolyManyExchange
section

/-! # Even moments by an exchangeable pair of uniform permutations -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Exchange

private lemma sub_power {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (h : |a-b| ≤ 1)
    (r : ℕ) : |a^(r+1)-b^(r+1)| ≤ ((r:ℝ)+1)*B^r := by
  have hB := (abs_nonneg a).trans ha
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [show a^(r+1+1)-b^(r+1+1) = a*(a^(r+1)-b^(r+1))+(a-b)*b^(r+1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    refine (add_le_add (mul_le_mul ha ih (abs_nonneg _) hB)
      (mul_le_mul h (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) zero_le_one)).trans ?_
    push_cast
    exact le_of_eq (by ring)

private lemma swap_bound {a b : ℝ} (h : |a-b| ≤ 1) (r : ℕ) (he : Even r) :
    (a-b)*(a^(r+1)-b^(r+1)) ≤ ((r:ℝ)+1) * (a^r+b^r) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) h) ?_
  refine (sub_power (le_max_left _ _) (le_max_right _ _) h r).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← he.pow_abs a,← he.pow_abs b]
  rcases le_total |a| |b| with hab | hab
  · rw [max_eq_right hab]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hab]
    exact le_add_of_nonneg_right (by positivity)

variable {V : Type} [Fintype V] [DecidableEq V]
  (Z : Perm V → ℝ)

def delta (x y : V) (g : Perm V) := Z g - Z (g * Equiv.swap x y)

local notation "π₀" => Mean.law (Prob.unif V)

lemma shifted (x y : V) (f : Perm V → ℝ) :
    (π₀).E (fun g => f (g * Equiv.swap x y)) = (π₀).E f :=
  Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ fun _ => rfl

lemma paired (x y : V) (h : ∀ g, |delta Z x y g| ≤ 1) (r : ℕ) (he : Even r) :
    (π₀).E (fun g => delta Z x y g * Z g ^ (r+1)) ≤
      ((r:ℝ)+1) * (π₀).E (fun g => Z g ^ r) := by
  have hd (g : Perm V) : delta Z x y (g * Equiv.swap x y) = - delta Z x y g := by
    simp [delta,mul_assoc,Equiv.swap_mul_self]
  have h₁ := shifted x y (fun g => delta Z x y g * Z g ^ (r+1))
  simp only [hd,neg_mul] at h₁
  have h₂ := (π₀).mono (fun g => swap_bound (h g) r he)
  change (π₀).E (fun g => delta Z x y g * (Z g ^ (r+1) -
    Z (g * Equiv.swap x y) ^ (r+1))) ≤ _ at h₂
  have h₃ := shifted x y (fun g => Z g ^ r)
  simp only [mul_add,mul_neg,sub_eq_add_neg,Mean.add,Mean.left,h₁,h₃] at h₂
  linarith only [h₂]

theorem moment (hn : 0 < (Fintype.card V:ℝ))
    (h : ∀ x y g, |delta Z x y g| ≤ 1)
    (hz : ∀ g, (∑ x, ∑ y, delta Z x y g) = 2 * Fintype.card V * Z g) (t : ℕ) :
    (π₀).E (fun g => Z g ^ (2*t)) ≤ ((t:ℝ)*Fintype.card V)^t := by
  induction t with
  | zero => simp only [mul_zero,pow_zero,Mean.const,le_refl]
  | succ t ih =>
    have h₁ := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun y _ => paired Z x y (h x y) (2*t) (even_two_mul _)
    simp only [← Mean.through,← sum_mul,hz,sum_const,card_univ,nsmul_eq_mul] at h₁
    have eq (g : Perm V) : 2*(Fintype.card V:ℝ)*Z g*Z g^(2*t+1) =
        2*Fintype.card V*Z g^(2*(t+1)) := by ring
    simp only [eq,Mean.left] at h₁
    have h₂ : (π₀).E (fun g => Z g^(2*t)) ≤ (((t+1:ℕ):ℝ)*Fintype.card V)^t := by
      refine ih.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right ?_ hn.le) _)
      exact_mod_cast Nat.le_succ t
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*Fintype.card V by positivity)).mp
    refine h₁.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (Fintype.card V:ℝ)^2 * ((2*t:ℕ)+1:ℝ) by positivity)
    push_cast at h₃ ⊢
    rw [pow_succ]
    linarith only [h₃,show 0 ≤ (Fintype.card V:ℝ)^2 * (((t:ℝ)+1)*Fintype.card V)^t by positivity]

end Exchange
end
end PolyDiam.ManyStep


end

-- PolyManyCollision
section

/-! # Centred intersections and their moments -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Collision
open Exchange
variable {V : Type} [Fintype V] [DecidableEq V] (A H : Finset V)

def hit (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0
def sector (g : Perm V) : Finset V := H.image (g⁻¹ : Perm V)
def count (g : Perm V) : ℝ := (A ∩ sector H g).card
def center := ((A.card:ℝ)*H.card)/Fintype.card V
def Z (g : Perm V) := count A H g - center A H

omit [Fintype V] in
theorem mem_sector (g : Perm V) (x : V) : x ∈ sector H g ↔ g x ∈ H := by
  rw [sector,mem_image]
  exact ⟨fun ⟨z,hz,e⟩ => by rw [← e]; simpa using hz,
    fun hx => ⟨_,hx,g.symm_apply_apply _⟩⟩

omit [Fintype V] in
theorem sector_card (g : Perm V) : (sector H g).card = H.card :=
  card_image_of_injective _ g⁻¹.injective

lemma sum_hit : (∑ x, hit A x) = A.card := by
  simp [hit]

lemma sum_count (g : Perm V) : (∑ x, hit A x * hit H (g x)) = count A H g := by
  have h : (fun x => hit A x * hit H (g x)) = hit (A ∩ sector H g) := by
    funext x
    simp only [hit,mem_inter,mem_sector]
    split_ifs <;> simp_all
  rw [h,sum_hit,count]

lemma Z_change (x y : V) (g : Perm V) :
    delta (Z A H) x y g = (hit A x-hit A y)*(hit H (g x)-hit H (g y)) := by
  have e (v : V) : hit A v * hit H (g v)-hit A v * hit H ((g * swap x y) v) =
      (if v = x then hit A x*(hit H (g x)-hit H (g y)) else 0) +
      (if v = y then hit A y*(hit H (g y)-hit H (g x)) else 0) := by
    by_cases hx : v = x
    · subst v
      by_cases hy : x = y
      · subst x; simp
      simp [hy,mul_sub]
    by_cases hy : v = y
    · subst v
      simp [hx,mul_sub]
    simp [swap_apply_of_ne_of_ne hx hy,hx,hy]
  simp only [delta,Z,sub_sub_sub_cancel_right,← sum_count,← sum_sub_distrib,e,
    sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  ring

lemma Z_bound (x y : V) (g : Perm V) : |delta (Z A H) x y g| ≤ 1 := by
  rw [Z_change]
  simp only [hit]
  split_ifs <;> norm_num

lemma Z_drift (hn : 0 < (Fintype.card V:ℝ)) (g : Perm V) :
    (∑ x, ∑ y, delta (Z A H) x y g) = 2 * Fintype.card V * Z A H g := by
  have h (x y : V) : delta (Z A H) x y g =
      hit A x * hit H (g x) + hit A y * hit H (g y) -
      hit A x * hit H (g y) - hit A y * hit H (g x) := by rw [Z_change]; ring
  simp only [h,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← sum_mul,sum_count,Equiv.sum_comp g (hit H),sum_hit]
  rw [Z,center]
  field_simp
  ring

theorem moment (hn : 0 < (Fintype.card V:ℝ)) (t : ℕ) :
    (Mean.law (Prob.unif V)).E (fun g => Z A H g^(2*t)) ≤ ((t:ℝ)*Fintype.card V)^t :=
  Exchange.moment _ hn (Z_bound A H) (Z_drift A H hn) t

end Collision
end
end PolyDiam.ManyStep


end

-- PolyManyCentered
section

/-! # Local tests times powers of a centred intersection -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Collision
open Four.Dist

variable {V : Type} [Fintype V] [DecidableEq V] (A H : Finset V)
  {σ : Prob V} {ε : ℝ} {k : ℕ}

def u := center A H / Fintype.card V
def z (g : Perm V) := Z A H g / Fintype.card V

omit [DecidableEq V] in
lemma u_unit (hn : 0 < (Fintype.card V:ℝ)) : u A H ∈ Set.Icc (0:ℝ) 1 := by
  unfold u center
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    rw [div_le_iff₀' hn]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_univ A)) (Nat.cast_le.mpr (card_le_univ H))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma transfer_z (hp : σ.Err k ε) (hn : k ≤ Fintype.card V) (hn' : 0 < (Fintype.card V:ℝ))
    (r : ℕ) {S : Finset V} (hs : S.card+r ≤ k)
    (F : Perm V → ℝ) (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |(Mean.law σ).E (fun g => F g * z A H g^r) -
      (Mean.law (Prob.unif V)).E (fun g => F g * z A H g^r)| ≤ ε := by
  let f (x : V) (g : Perm V) := hit A x * hit H (g x) - u A H
  have h₁ (x : V) (g : Perm V) : |f x g| ≤ 1 := by
    have h₂ : hit A x * hit H (g x) ∈ Set.Icc (0:ℝ) 1 := by
      unfold hit
      split_ifs <;> norm_num
    unfold f
    exact abs_sub_le_iff.mpr ⟨by linarith [(u_unit A H hn').1,h₂.2],
      by linarith [(u_unit A H hn').2,h₂.1]⟩
  have h₂ (x : V) : LocalOn (insert x S) (f x) := by
    intro g h hh
    unfold f
    rw [hh x (mem_insert_self _ _)]
  have h₃ (g : Perm V) : (∑ x, f x g) = Z A H g := by
    simp only [f,sum_sub_distrib,sum_count,sum_const,card_univ,nsmul_eq_mul,u,Z,
      mul_div_cancel₀ _ hn'.ne']
  have h := transfer hp hn univ f h₁ r hs h₂ F hf hb
  simp only [h₃,card_univ] at h
  simp only [z,div_pow]
  simp only [div_eq_mul_inv,← mul_assoc,Mean.right,← sub_mul,abs_mul,abs_inv,
    abs_of_pos (pow_pos hn' r)]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
    (by field_simp)

lemma moment_z (hn : 0 < (Fintype.card V:ℝ)) (t : ℕ) :
    (Mean.law (Prob.unif V)).E (fun g => z A H g^(2*t)) ≤
      ((t:ℝ) / Fintype.card V)^t := by
  simp only [z,div_pow]
  simp only [div_eq_mul_inv,Mean.right]
  refine (mul_le_mul_of_nonneg_right (moment A H hn t) (by positivity)).trans_eq ?_
  rw [pow_mul,pow_right_comm,mul_pow]
  field_simp

lemma total_z (hp : σ.Err k ε) (hn : k ≤ Fintype.card V) (hn' : 0 < (Fintype.card V:ℝ))
    (t : ℕ) (ht : 2*t ≤ k) :
    (Mean.law σ).E (fun g => z A H g^(2*t)) +
    (Mean.law (Prob.unif V)).E (fun g => z A H g^(2*t)) ≤
      2 * ((t:ℝ) / Fintype.card V)^t + ε := by
  have h := transfer_z A H hp hn hn' (2*t) (S := ∅) (by simpa using ht)
    (fun _ => 1) (fun _ _ _ => rfl) (by simp)
  simp only [one_mul] at h
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2,moment_z A H hn' t]

end Collision
end
end PolyDiam.ManyStep


end

-- PolyManyFalling
section

/-! # Normalized sampling without replacement -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


def falling (n m i : ℕ) : ℝ := (m.descFactorial i:ℝ)/(n:ℝ)^i

namespace falling
variable {n m i : ℕ}

lemma nn : 0 ≤ falling n m i := by unfold falling; positivity

lemma le (hm : m ≤ n) : falling n m i ≤ 1 := by
  unfold falling
  refine div_le_one_of_le₀ ?_ (by positivity)
  norm_cast
  exact (Nat.descFactorial_le_pow m i).trans (Nat.pow_le_pow_left hm _)

lemma zero (n m : ℕ) : falling n m 0 = 1 := by simp [falling]

lemma succ (n m i : ℕ) :
    falling n m (i+1) = ((m:ℝ)/n - (i:ℝ)/n) * falling n m i := by
  rcases le_total i m with h | h
  · rw [falling,falling,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h,pow_succ]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rcases h.eq_or_lt with h | h
  · subst i
    simp [falling]
  simp [falling,Nat.descFactorial_eq_zero_iff_lt.mpr h]

lemma lower (hn : 0 < (n:ℝ)) (i : ℕ) :
    1 - (i:ℝ)^2/n ≤ falling n n i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [succ,div_self hn.ne']
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left (le (i := i) (le_refl n))
      (show 0 ≤ (i:ℝ)/n by positivity)
    have h₂ : (i:ℝ)^2/n + (i:ℝ)/n ≤ ((i:ℝ)+1)^2/n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hn.le
    linarith only [h₁,h₂,ih]

lemma near (hn : 0 < (n:ℝ)) (hi : 4*(i:ℝ)^2 ≤ n) :
    3/4 ≤ falling n n i := by
  have h : (i:ℝ)^2/n ≤ 1/4 := (div_le_iff₀ hn).mpr (by linarith only [hi])
  linarith only [lower hn i,h]

lemma swap_base (n m i : ℕ) :
    falling n m i = falling m m i * ((m:ℝ)/n)^i := by
  by_cases hm : (m:ℝ) = 0
  · obtain rfl : m = 0 := by exact_mod_cast hm
    cases i <;> simp [falling]
  rw [falling,falling,div_pow]
  field_simp

end falling

variable {V : Type} [Fintype V] {i : ℕ}

lemma rho_falling (H : Finset V) (hn : 0 < (Fintype.card V:ℝ)) :
    rho i H = falling (Fintype.card V) H.card i /
      falling (Fintype.card V) (Fintype.card V) i := by
  rw [rho,falling,falling,div_div_div_cancel_right₀ (by positivity)]

end
end PolyDiam.ManyStep



end

-- PolyManyTaylor
section

/-! # Stopping the expansion after 2t centred factors -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Collision
open Four.Dist

variable {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V)
  (A H : Finset V) (F : Perm V → ℝ) {ε : ℝ} {k t : ℕ}

local notation "n₀" => Fintype.card V
local notation "π₀" => Mean.law (Prob.unif V)

def monomial (i r : ℕ) (g : Perm V) :=
  F g * z A H g ^ r * falling n₀ (A ∩ sector H g).card i

def loss (i r : ℕ) := (Mean.law σ).E (monomial A H F i r) - (π₀).E (monomial A H F i r)

lemma recurrence (i r : ℕ) :
    loss σ A H F (i+1) r = (u A H-(i:ℝ)/n₀)*loss σ A H F i r + loss σ A H F i (r+1) := by
  have he (g : Perm V) : monomial A H F (i+1) r g =
      (u A H-(i:ℝ)/n₀)*monomial A H F i r g + monomial A H F i (r+1) g := by
    have h : ((A ∩ sector H g).card:ℝ)/n₀ = u A H+z A H g := by
      rw [u,z,Z,count,← add_div,add_sub_cancel]
    simp only [monomial,falling.succ,h,pow_succ]
    ring
  simp only [loss,funext he,Mean.add,Mean.left]
  ring

lemma terminal (hp : σ.Err k ε) (hn : k ≤ n₀) (hn' : 0 < (n₀:ℝ))
    (hb : ∀ g, |F g| ≤ 1) (ht : 2*t ≤ k) (i : ℕ) :
    |loss σ A H F i (2*t)| ≤ 2 * ((t:ℝ) / n₀)^t + ε := by
  have h₁ (g : Perm V) : |monomial A H F i (2*t) g| ≤ z A H g^(2*t) := by
    rw [monomial,abs_mul,abs_mul,abs_of_nonneg falling.nn]
    refine le_trans (mul_le_of_le_one_right (by positivity)
      (falling.le (card_le_univ _))) ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb g)).trans_eq
      (abs_of_nonneg ((even_two_mul t).pow_nonneg _))
  refine (abs_sub _ _).trans ?_
  exact (add_le_add
    (((Mean.law σ).abs_le _).trans ((Mean.law σ).mono h₁))
    (((π₀).abs_le _).trans ((π₀).mono h₁))).trans (total_z A H hp hn hn' t ht)

lemma taylor (hp : σ.Err k ε) (hn : k ≤ n₀) (hn' : 0 < (n₀:ℝ))
    {S : Finset V} (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) (ht : S.card+2*t ≤ k)
    (i r : ℕ) (hi : i ≤ n₀) (hr : r ≤ 2*t) :
    |loss σ A H F i r| ≤ ((i:ℝ)+1)^(2*t-r) * (2 * ((t:ℝ) / n₀)^t + ε) := by
  induction i generalizing r with
  | zero =>
    have h := transfer_z A H hp hn hn' r (by omega : S.card+r ≤ k) F hf hb
    unfold loss monomial
    simp only [falling.zero,mul_one,Nat.cast_zero,zero_add,one_pow,one_mul]
    refine h.trans (le_add_of_nonneg_left ?_)
    positivity
  | succ i ih =>
    rcases hr.eq_or_lt with h|h
    · subst r
      rw [Nat.sub_self,pow_zero,one_mul]
      exact terminal σ A H F hp hn hn' hb (by omega) _
    rw [recurrence]
    have h₀ : |u A H - (i:ℝ)/n₀| ≤ 1 := by
      have h₁ : (i:ℝ)/n₀ ≤ 1 := div_le_one_of_le₀
        (Nat.cast_le.mpr (by omega)) hn'.le
      have h₂ : 0 ≤ (i:ℝ)/n₀ := by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith [(u_unit A H hn').2],
        by linarith [(u_unit A H hn').1]⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h₀).trans
      (ih r (by omega) hr)) (ih (r+1) (by omega) h)).trans ?_
    rw [← add_mul,show 2*t-r = 2*t-(r+1)+1 by omega,pow_succ,pow_succ,Nat.cast_succ]
    have hB : 0 ≤ 2 * ((t:ℝ)/n₀)^t + ε := (abs_nonneg _).trans
      (terminal σ A H F hp hn hn' hb (by omega) i)
    apply mul_le_mul_of_nonneg_right _ hB
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

theorem tilted (hp : σ.Err k ε) (hn : k ≤ n₀) (hn' : 0 < (n₀:ℝ))
    {S : Finset V} (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) (ht : S.card+2*t ≤ k)
    (i : ℕ) (hi : i ≤ n₀) (hi' : 4*(i:ℝ)^2 ≤ n₀) :
    |(Mean.law σ).E (fun g => F g * rho i (A ∩ sector H g)) -
      (π₀).E (fun g => F g * rho i (A ∩ sector H g))| ≤
      2 * (((i:ℝ)+1)^(2*t) * (2 * ((t:ℝ)/n₀)^t + ε)) := by
  have he : (falling n₀ n₀ i)⁻¹ ≤ 2 := by
    have h := falling.near hn' hi'
    rw [inv_le_iff_one_le_mul₀ (by linarith only [h])]
    linarith only [h]
  have h := taylor σ A H F hp hn hn' hf hb ht i 0 hi (by omega)
  unfold loss monomial at h
  simp only [pow_zero,mul_one,Nat.sub_zero] at h
  conv_lhs => simp only [rho_falling _ hn',div_eq_mul_inv,← mul_assoc,Mean.right,← sub_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr falling.nn)]
  rw [mul_comm]
  exact mul_le_mul he h (abs_nonneg _) (by norm_num)

end Collision
end
end PolyDiam.ManyStep


end

-- PolyManyGates
section

/-! # Counting prefixes lying inside a set -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


open Collision
variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}

def inside (H : Finset V) (i : ℕ) := univ.filter (fun P : Tuple V i => ∀ j, P j ∈ H)

theorem card_inside (H : Finset V) (i : ℕ) : (inside H i).card = H.card.descFactorial i := by
  let f (P : Tuple (↥H) i) : Tuple V i := P.trans (Function.Embedding.subtype _)
  have hf : Function.Injective f := by
    intro P Q h
    exact Function.Embedding.ext fun j => Subtype.ext (congrArg (fun R : Tuple V i => R j) h)
  have he : inside H i = univ.image f := by
    ext P
    simp only [inside,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · intro h
      exact ⟨⟨fun j => ⟨P j,h j⟩,fun _ _ hh => P.injective (congrArg Subtype.val hh)⟩,rfl⟩
    rintro ⟨Q,rfl⟩ j
    exact (Q j).2
  rw [he,card_image_of_injective _ hf,card_univ,WordBall.label_card,Fintype.card_coe]

theorem gate_sum (H : Finset V) (hi : i ≤ Fintype.card V) :
    (∑ P : Tuple V i, gate H P) = Fintype.card (Tuple V i) * rho i H := by
  have hp : (0:ℝ) < (Fintype.card V).descFactorial i :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi)
  simp only [gate,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← inside,card_inside,rho,WordBall.label_card,mul_div_cancel₀ _ hp.ne']

theorem unif_gate (H : Finset V) (P : Tuple V i) :
    (Mean.law (Prob.unif V)).E (fun g => gate H (onTuple i g P)) = rho i H := by
  have hi : i ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding P
  have hp : (0:ℝ) < Fintype.card (Tuple V i) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨P⟩)
  rw [Mean.expectation,Prob.E_unif P (gate H),← mul_sum,gate_sum H hi,
    inv_mul_cancel_left₀ hp.ne']

omit [Fintype V] in
theorem gate_sector (H : Finset V) (g : Perm V) (P : Tuple V i) :
    gate H (onTuple i g P) = gate (sector H g) P := by
  simp only [gate,mem_sector]
  rfl

omit [Fintype V] in
theorem gate_range (H : Finset V) (P : Tuple V i) : gate H P ∈ Set.Icc (0:ℝ) 1 := by
  unfold gate
  split <;> simp

lemma reverse_E (σ : Prob V) (f : Perm V → ℝ) :
    (Mean.law σ.reverse).E f = (Mean.law σ).E (fun g => f g⁻¹) := by
  symm
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun g => by
    simp only [Mean.law,Prob.reverse,Equiv.inv_apply,inv_inv]

lemma reverse_err {σ : Prob V} {ε : ℝ} (h : Five.Close σ i ε) : σ.reverse.Err i ε := by
  apply Four.Dist.err_of_close
  intro P Q
  have he : σ.reverse.imageMass P Q = σ.imageMass Q P := by
    symm
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
    have hiff : onTuple i g⁻¹ P = Q ↔ onTuple i g Q = P :=
      ((onTuple i g).symm_apply_eq).trans eq_comm
    simp only [Equiv.inv_apply,Prob.reverse,inv_inv,hiff]
  rw [he]
  exact h Q P

end
end PolyDiam.ManyStep


end

-- PolyManyRms
section

/-! # Mean square over prefixes for a local test times a membership event

Pair the signed discrepancy with itself. With one permutation held
fixed the other is tested against a falling factorial of an intersection.
This avoids any conditioning and works for overlapping input labels.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


namespace Collision
open Four.Dist

variable {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V)
  (H : Finset V) (F : Perm V → ℝ) {ε δ : ℝ} {i k t : ℕ}


def column (P : Tuple V i) :=
  (Mean.law σ).E (fun g => F g * gate H (onTuple i g P))

def difference (P : Tuple V i) := column σ H F P - column (Prob.unif V) H F P

lemma column_sum (Y : Tuple V i → ℝ) :
    (∑ P, Y P * column σ H F P) = (Mean.law σ).E (fun g =>
      F g * ∑ P, Y P * gate H (onTuple i g P)) := by
  simp only [column,← Mean.left,← Mean.through,mul_sum]
  exact Mean.congr _ fun g => sum_congr rfl fun P _ => mul_left_comm _ _ _

lemma pair_sum (g : Perm V) (hi : i ≤ Fintype.card V) :
    (∑ P, gate H (onTuple i g P) * column σ H F P) =
      Fintype.card (Tuple V i) *
      (Mean.law σ).E (fun h => F h * rho i (sector H g ∩ sector H h)) := by
  rw [column_sum]
  simp only [gate_sector,← gate_inter,gate_sum _ hi,← Mean.left]
  exact Mean.congr _ fun h => mul_left_comm _ _ _

lemma square (hi : i ≤ Fintype.card V) (hb : ∀ g, |F g| ≤ 1)
    (hc : ∀ A, |(Mean.law σ).E (fun g => F g * rho i (A ∩ sector H g)) -
      (Mean.law (Prob.unif V)).E (fun g => F g * rho i (A ∩ sector H g))| ≤ δ) :
    (∑ P : Tuple V i, difference σ H F P ^ 2) ≤ Fintype.card (Tuple V i) * (2*δ) := by
  let n := (Fintype.card (Tuple V i):ℝ)
  let Y : Tuple V i → ℝ := difference σ H F
  let J (g : Perm V) := F g * ∑ P, Y P * gate H (onTuple i g P)
  have hJ (g : Perm V) : |J g| ≤ n * δ := by
    rw [show J g = F g * ∑ P, gate H (onTuple i g P) * Y P from by
      simp only [J]; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hb g)).trans ?_
    simp only [Y,difference,mul_sub,sum_sub_distrib]
    simp only [pair_sum _ H F g hi,← mul_sub,abs_mul,
      Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hc _) (Nat.cast_nonneg _)
  have he : (∑ P, Y P ^ 2) = (Mean.law σ).E J - (Mean.law (Prob.unif V)).E J := by
    unfold J
    rw [← column_sum,← column_sum,← sum_sub_distrib]
    exact sum_congr rfl fun P _ => by rw [← mul_sub,_root_.sq]; rfl
  rw [he]
  have hl (p : Mean (Perm V)) : |p.E J| ≤ n * δ := (p.abs_le _).trans (p.bounded hJ)
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    ((add_le_add (hl _) (hl _)).trans_eq (by unfold n; ring)))

theorem rms (hp : σ.Err k ε) (hn : k ≤ Fintype.card V) (hn' : 0 < (Fintype.card V:ℝ))
    {S : Finset V} (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) (ht : S.card+2*t ≤ k)
    (hi : i ≤ Fintype.card V) (hi' : 4*(i:ℝ)^2 ≤ Fintype.card V)
    (hδ : 4 * (((i:ℝ)+1)^(2*t) * (2 * ((t:ℝ)/Fintype.card V)^t + ε)) ≤ δ^2) :
    (∑ P : Tuple V i, difference σ H F P ^ 2) ≤ Fintype.card (Tuple V i) * δ^2 := by
  refine (square σ H F hi hb (fun A => tilted σ A H F hp hn hn' hf hb ht i hi hi')).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [hδ]) (Nat.cast_nonneg _)

end Collision
end
end PolyDiam.ManyStep


end

-- PolyManySmoothing
section

/-! # The smoothing estimate for forward entries and inverse membership -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


open Four.Dist Collision

variable {V : Type} [Fintype V] [DecidableEq V] {σ : Prob V}
  {ε δ : ℝ} {i k s t : ℕ}

theorem flat (hp : Five.Close σ k ε) (hn : k ≤ Fintype.card V)
    (hn' : 0 < (Fintype.card V:ℝ)) (ht : 2*t ≤ k)
    (hi : i ≤ Fintype.card V) (hi' : 4*(i:ℝ)^2 ≤ Fintype.card V)
    (hδ : 4 * (((i:ℝ)+1)^(2*t) * (2 * ((t:ℝ)/Fintype.card V)^t + ε)) ≤ δ^2) :
    Flat σ i δ := by
  intro H
  have h := rms σ.reverse H (fun _ => 1) (reverse_err hp) hn hn'
    (S := ∅) (fun _ _ _ => rfl) (by simp) (by simpa using ht) hi hi' hδ
  simpa only [difference,column,one_mul,reverse_E,unif_gate] using h

def matchTurn (w : Perm V) (z u : Fin s → V) (g : Perm V) : ℝ :=
  if postperm (Fin s) w (postperm (Fin s) g z) = postperm (Fin s) g u then 1 else 0

omit [Fintype V] in
lemma match_local (w : Perm V) (z u : Fin s → V) :
    LocalOn (univ.image z ∪ univ.image u) (matchTurn w z u) := by
  intro g h he
  have hz : postperm (Fin s) g z = postperm (Fin s) h z :=
    funext fun j => he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu : postperm (Fin s) g u = postperm (Fin s) h u :=
    funext fun j => he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
  rw [matchTurn,matchTurn,hz,hu]

lemma cell_col (p : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : cell p H w P z u = column p H (matchTurn w z u) P := by
  simp only [cell,column,matchTurn,ite_mul,one_mul,zero_mul]

theorem smooth (hp : Five.Close σ k ε) (hn : k ≤ Fintype.card V)
    (hn' : 0 < (Fintype.card V:ℝ)) (ht : 2*s + 2*t ≤ k)
    (hi : i ≤ Fintype.card V) (hi' : 4*(i:ℝ)^2 ≤ Fintype.card V)
    (hδ : 4 * (((i:ℝ)+1)^(2*t) * (2 * ((t:ℝ)/Fintype.card V)^t + ε)) ≤ δ^2) :
    Smooth σ i s δ := by
  intro H w z u
  have hs : (univ.image z ∪ univ.image u).card + 2*t ≤ k := by
    refine le_trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _) ?_
    simpa only [card_univ,Fintype.card_fin,two_mul] using ht
  refine le_trans ?_ (rms σ H (matchTurn w z u) (err_of_close hp) hn hn'
    (match_local w z u) (fun _ => by unfold matchTurn; split <;> simp) hs hi hi' hδ)
  refine sum_le_sum fun P _ => ?_
  by_cases hy : valid (prefixRow P) z ∧ valid (prefixRow P) u
  · simp only [cellError,validCell,hy,true_and,↓reduceIte,difference,cell_col,le_refl]
  simp only [cellError,validCell,hy,↓reduceIte,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow]
  exact sq_nonneg _

end
end PolyDiam.ManyStep


end

-- PolyManyAccuracy
section

/-! # Absolute root mean square error n^(-k/5) -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


lemma accuracy {n : ℝ} {i t k : ℕ} (hn : 12 ≤ n)
    (hk : 100 ≤ k) (hi : (i:ℝ)+1 ≤ n^((1:ℝ)/100))
    (ht : (t:ℝ) ≤ n^((1:ℝ)/100)) (ht' : t ≤ k) (ht'' : 47*k ≤ 100*t) :
    4 * (((i:ℝ)+1)^(2*t) * (2 * ((t:ℝ)/n)^t + n^(-100*(k:ℝ)))) ≤
      (n^(-(k:ℝ)/5))^2 := by
  have hn' : 1 ≤ n := by linarith only [hn]
  have hn₀ : 0 < n := by linarith only [hn]
  have ht₀ : (t:ℝ) ≤ k := by exact_mod_cast ht'
  have ht₁ : 47*(k:ℝ) ≤ 100*t := by exact_mod_cast ht''
  have hk₁ : (100:ℝ) ≤ k := by exact_mod_cast hk
  have he : n^(-100*(k:ℝ)) ≤ n^((1/100-1)*(t:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [ht₀,hk₁])
  have ht₂ : ((t:ℝ)/n)^t ≤ n^((1/100-1)*(t:ℝ)) := by
    rw [Real.rpow_mul_natCast hn₀.le,Real.rpow_sub hn₀,Real.rpow_one]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht hn₀.le) _
  have hi₁ : ((i:ℝ)+1)^(2*t) ≤ n^((1/100)*((2:ℝ)*t)) := by
    rw [show (2:ℝ)*t = ((2*t:ℕ):ℝ) by push_cast; rfl,Real.rpow_mul_natCast hn₀.le]
    exact pow_le_pow_left₀ (by positivity) hi _
  calc
    _ ≤ 4 * (n^((1/100)*((2:ℝ)*t)) * (3 * n^((1/100-1)*(t:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hi₁ (by linarith only [ht₂,he])
        (by positivity) (by positivity)) (by norm_num)
    _ = 12 * (n^((1/100)*((2:ℝ)*t)) * n^((1/100-1)*(t:ℝ))) := by ring
    _ ≤ n * (n^((1/100)*((2:ℝ)*t)) * n^((1/100-1)*(t:ℝ))) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ _ := by
      conv_lhs => lhs; rw [← Real.rpow_one n]
      rw [← Real.rpow_add hn₀,← Real.rpow_add hn₀,
        ← Real.rpow_mul_natCast hn₀.le]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [ht₁,hk₁])

variable {V : Type} [Fintype V] [DecidableEq V] {σ : Prob V} {i k : ℕ}

theorem compare (hp : Precise σ k)
    (hn : 12 ≤ (Fintype.card V:ℝ)) (hk : 100 ≤ k) (hk' : k ≤ Fintype.card V)
    (hk'' : (k:ℝ) ≤ (Fintype.card V:ℝ)^((1:ℝ)/100))
    (hi : i ≤ Fintype.card V) (hi' : 4*(i:ℝ)^2 ≤ Fintype.card V)
    (hi'' : (i:ℝ)+1 ≤ (Fintype.card V:ℝ)^((1:ℝ)/100)) :
    Flat σ i ((Fintype.card V:ℝ)^(-(k:ℝ)/5)) ∧
    Smooth σ i (k/100) ((Fintype.card V:ℝ)^(-(k:ℝ)/5)) := by
  let t := 48*k/100
  have ht : t ≤ k := by unfold t; omega
  have h := accuracy (t := t) hn hk hi'' ((Nat.cast_le.mpr ht).trans hk'') ht (by unfold t; omega)
  have hn' : 0 < (Fintype.card V:ℝ) := by linarith only [hn]
  exact ⟨flat (hp k le_rfl) hk' hn' (by unfold t; omega) hi hi' h,
    smooth (hp k le_rfl) hk' hn' (by unfold t; omega) hi hi' h⟩

end
end PolyDiam.ManyStep


end
