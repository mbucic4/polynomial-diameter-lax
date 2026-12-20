import Lax998107Proofs.DiameterBatch057
import Lax998107Proofs.HexPrefixWindow
import Lax998107Proofs.DiameterBatch052
import Lax998107Proofs.DiameterBatch056
import Lax998107Proofs.DiameterBatch044

namespace Lax998107Proofs

-- HexPrefixJoin.lean
section

/-! # Charging exceptional prefixes and transferring the two matrices -/
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {k i m R : ℕ} {a : ℝ} {σ μ : Prob V} {D : Extend V}

lemma avg_le_one (D : Extend V) (σ : Prob V) {F : Finset V → V → V → ℝ}
    (h : ∀ q x z, F q x z ≤ 1) (Y : Finset V) (x z : V) :
    avgRel D σ F Y x z ≤ 1 := by
  refine le_trans ?_ (σ.E_const 1).le
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  refine (sum_le_sum (s := univ) fun q _ =>
    mul_le_mul_of_nonneg_left (h q (g x) (g z)) (D.nn (Y.image g) q)).trans_eq ?_
  rw [← sum_mul,D.one,one_mul]

def penalty (A : Finset (Tuple V i)) (Y : Finset V) :=
  if Y ∈ A.image points then (0:ℝ) else Fintype.card V

lemma penalty_small (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V j.val) :
    ∑ X, penalty A (pre X j)*(log (Fintype.card V)+1) ≤ size V k := by
  let n := (Fintype.card V:ℝ)
  let c := n*(log n+1)
  let f (P : Tuple V j.val) := penalty A (points P)*(log n+1)
  have hh (P : Tuple V j.val) : f P ≤ if P ∈ univ \ A then c else 0 := by
    by_cases h : P ∈ A
    · have hp := mem_image_of_mem points h
      simp only [f,penalty,hp,↓reduceIte,zero_mul]
      simp [h]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    simp only [f,penalty,h,mem_sdiff,mem_univ,not_false_eq_true,and_self,↓reduceIte]
    split
    · rw [zero_mul]
      exact hc
    · exact le_rfl
  have hf : av f ≤ 1 := by
    unfold av
    rw [inv_mul_le_iff₀ (size_pos (j.isLt.le.trans hk)),mul_one]
    refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    have h₁ := mul_le_mul_of_nonneg_right hA hc
    have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).1 (size_pos (j.isLt.le.trans hk)).le
    unfold c n at *
    linarith only [h₁,h₂]
  rw [← av_prefix hk j f,av,inv_mul_le_iff₀ (size_pos hk),mul_one] at hf
  simp only [f,n,points,first_set] at hf
  exact hf

structure Regular (D : Extend V) (μ σ : Prob V) (a : ℝ) (P : Tuple V i) : Prop where
  row : ∀ x, x ∉ points P → avgRel D σ (J μ) (points P) x x ≤ a
  pair : ∀ x z, x ≠ z → x ∉ points P → z ∉ points P →
    (Fintype.card V:ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4

theorem from_regular (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 0 ≤ a)
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V j.val)
    (hgood : ∀ P ∈ A, Regular D μ σ a P) :
    Nonempty (Estimate μ σ j a) := by
  refine ⟨D,penalty A,?_,penalty_small hk j hn hL A hA,?_,?_⟩
  · intro Y
    unfold penalty
    split <;> positivity
  · intro X x hx
    rw [J_draw D σ μ hn]
    apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    unfold penalty
    split
    · rename_i h
      obtain ⟨P,hP,he⟩ := mem_image.mp h
      rw [← he,add_zero]
      exact (hgood P hP).row x (he.symm ▸ hx)
    exact (avg_le_one D σ (J_le μ hn) _ _ _).trans (hn.le.trans (le_add_of_nonneg_left ha))
  · intro X x z hne hx hz
    rw [G_draw D σ μ]
    unfold penalty
    split
    · rename_i h
      obtain ⟨P,hP,he⟩ := mem_image.mp h
      rw [← he,add_zero]
      exact (hgood P hP).pair x z hne (he.symm ▸ hx) (he.symm ▸ hz)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (avg_le_one D σ (G_le μ) _ _ _)).trans (le_add_of_nonneg_left (by norm_num))

def Matches (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)
    (P : Tuple V i) :=
  ∀ x z : V, |avgRel D σ F (points P) x z -
      avgRel D (Prob.unif V) F (points P) x z| ≤ Anchor.error (Fintype.card V)^2

theorem transfer (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hmp : 0 < (m:ℝ)) (hg : (m:ℝ) ≤ 10^9*log (Fintype.card V)*((m-i:ℕ):ℝ))
    (H : Frame S) (μ σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    ∃ A : Finset (Tuple V i),
      ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V i ∧
      ∀ P ∈ A, Matches (fill V hi hm) σ (J μ) P ∧ Matches (fill V hi hm) σ (G μ) P := by
  let n := Fintype.card V
  let L := log n
  let D := mark n
  have hn : 1 < (n:ℝ) := by
    exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide) H.nine_le)
  have hdn : D ≤ n := (mark_bounds H).2.2.1
  have hl : 100000000 ≤ L := H.large
  have hbig := Anchor.long_log H.pos H.logs
  have hs : ((1:ℕ):ℝ) ≤ 11*L := by rw [Nat.cast_one]; linarith only [hl]
  obtain ⟨hsd,hdec⟩ := Anchor.decay hbig hs (show L^4 ≤ (D:ℝ) from Nat.le_ceil _) hmp hg
  obtain ⟨hcost,_⟩ := Anchor.costs (zero_lt_one.trans hn) hbig hs (by positivity) hdec
  let B (d : ℕ) := if d = 0 then fields (J μ) m else fields (G μ) m
  have hb (d : ℕ) (e : Entry V m 1) : |B d e| ≤ 1 := by
    unfold B
    split
    · exact (abs_of_nonneg (J_nn μ hn e.1.val (e.2.1 0) (e.2.2 0))).trans_le (J_le _ hn _ _ _)
    · exact (abs_of_nonneg (G_nn μ e.1.val (e.2.1 0) (e.2.2 0))).trans_le (G_le _ _ _ _)
  obtain ⟨A,hA,h⟩ := Anchor.concentration hi hm hsd hdn σ hinv hmix B hb (Anchor.error n)
    (Anchor.error n^2) (pow_pos (exp_pos _) _) hcost
  refine ⟨A,hA,fun P hp => ⟨?_,?_⟩⟩
  · intro x z
    unfold points
    rw [avg_entry,avg_entry]
    exact h P hp 0 (Nat.zero_le _) (single x) (single z)
  · intro x z
    unfold points
    rw [avg_entry,avg_entry]
    exact h P hp 1 (le_trans (by decide) H.nine_le) (single x) (single z)

end
end HexPrefix

/-! # The two independent words in Proposition 4

The law consists of a uniformly chosen word, one draw from the
retained accurate law and an independent uniform word. Averaging
over an auxiliary restriction is used only in the proof.

For a path through x ending at y put cₓ = pₓ Rₓᵧ and t = ∑ₓ cₓ.
The proof of `mean_product` uses two inequalities for L = log n.

* log⁺(nt) ≤ log⁺(n cₓ) + n(t − cₓ).
* L log⁺(n cₓ) ≤ log⁺(n pₓ) log⁺(n Rₓᵧ).

Multiply by cₓ and sum over paths. The first inequality costs only
the coincidence probability for two distinct inputs. The second
produces the product of the one-point losses from Lemma 9.
Consequently the only two fields to transfer are the normalized
row losses and the full matrix of coincidence probabilities.

For a particular tuple, predict the next image from the final
prefix. The log scores telescope to kL plus the log probability
of the tuple. Conditioning on the two stages
of the word bounds each score by the corresponding loss plus one.
This proves the image count without invoking a theory of entropy.
-/
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall Eleven Five Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {k i m R : ℕ} {η T : ℝ} {σ : Prob V}

variable (H : Scene S R η T)

include H in
lemma Scene.space' (hi : (i:ℝ) ≤ (1-η)*T) : (i:ℝ) ≤ (1-η/4)*T := by
  have hT : 0 < T := (exp_pos _).trans_le H.ht
  linarith only [hi,mul_pos H.hη hT]

include H in
lemma Scene.upper : T ≤ Fintype.card V := by
  rw [H.hT]
  exact Sixteen.exp_upper S R H.H.nine_le

include H in
lemma Scene.regular (hi : (i:ℝ) ≤ (1-η)*T) (P : Tuple V i)
    (him : i ≤ m) (hmn : m ≤ Fintype.card V) (hm : (m:ℝ) ≤ (1-η/4)*T)
    (hc : price η T m ≤ 2*price η T i)
    (hg : ((m-i:ℕ):ℝ)*log (Fintype.card V) ≤ 2*(Fintype.card V:ℝ))
    (hJ : Matches (fill V him hmn) σ (J (ballLaw S R)) P)
    (hG : Matches (fill V him hmn) σ (G (ballLaw S R)) P) :
    Regular (fill V him hmn) (ballLaw S R) σ (rate η T i) P := by
  let n := Fintype.card V
  let μ := ballLaw S R
  let D := fill V him hmn
  have hY : (points P).card = i := by
    rw [points,card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]
  obtain ⟨h₁,_,h₃⟩ := H.space (H.space' hi)
  constructor
  · intro x hx
    have hu := uniform_J μ him hmn H.hn hY hx
    obtain ⟨_,_,hb,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hi)
      (show price η T i = _ from rfl) (show rounds (price η T i) = _ from rfl)
    exact row_budget H.hn H.H.large him (by omega) hb hc hg
      (hu.trans (add_le_add (H.mean hm) le_rfl)) (hJ x x)
  · intro x z hne hx hz
    have hu := uniform_G D μ hY (by omega) hne hx hz
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (hG x z)).2 (Nat.cast_nonneg n)
    have ht := (tiny H.hn H.H.large).2.1
    unfold n at *
    change (Fintype.card V:ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4
    unfold D μ at *
    linarith only [hu,he,ht]

include H in
theorem Scene.estimate (hk : k ≤ Fintype.card V) (j : Fin k) (hj : (j.val:ℝ) ≤ (1-η)*T)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    Nonempty (Estimate (ballLaw S R) σ j (rate η T j.val)) := by
  let m := j.val + ⌈T/log (Fintype.card V)⌉₊
  obtain ⟨him,hmn,hmp,hgap,hm,hc,hg⟩ := window H.H.large H.H.logs H.ht H.upper H.he hj
    (show m = _ from rfl)
  obtain ⟨A,hA,hh⟩ := transfer him hmn hmp hgap H.H (ballLaw S R) σ hinv hmix
  have ha : 0 ≤ rate η T j.val := by
    obtain ⟨h,_,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hj)
      (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
    unfold price at h
    linarith only [h]
  exact from_regular hk j H.hn H.H.large ha A hA fun P hP =>
    H.regular hj P him hmn hm hc hg (hh P hP).1 (hh P hP).2

include H in
theorem Scene.product (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hk : (k:ℝ) ≤ (1-η)*T) :
    ∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T := by
  obtain ⟨σ,hσ,hinv,hmix⟩ := hr
  have hμ : (ballLaw S R).Supported S R := by
    intro g hg
    by_contra h
    simp [ballLaw,h] at hg
  refine of_estimates _ _ hμ hσ fun j => ?_
  have hj : (j.val:ℝ) ≤ (1-η)*T := (Nat.cast_le.mpr j.isLt.le).trans hk
  have hkn := (H.space (H.space' hk)).2.1
  exact ⟨H.input hkn j (H.space' hj),H.estimate hkn j hj hinv hmix⟩

theorem scene (F : Frame S) (hR : 1 ≤ R) (ht : Middle.target (Fintype.card V) ≤ T)
    (he : η = (log T/log (Fintype.card V))/100000000) (hT : T = exponent S R)
    (hs : ¬ Small S (12*R)) (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)) :
    Scene S R η T := by
  refine ⟨F,hR,ht,he,hT,hs,hv,fun i hi => ?_⟩
  subst T
  rw [he] at hi
  exact Anchor.seven S F R hR ht hr hs i hi

/-- In fact at least two thirds of the tuples have the required image size. -/
theorem proposition_four (F : Frame S) (hR : 1 ≤ R)
    (ht : Middle.target (Fintype.card V) ≤ T)
    (he : η = (log T/log (Fintype.card V))/100000000) (hT : T = exponent S R)
    (hk : k = ⌊(1-η)*T⌋₊)
    (hs : ¬ Small S (12*R)) (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)) :
    ∃ A : Finset (Tuple V k), 2*Fintype.card (Tuple V k) ≤ 3*A.card ∧
      ∀ P ∈ A, (Fintype.card V:ℝ)^((1-η)*k) ≤ (imagesOf S (3*R) P).card := by
  have H := scene F hR ht he hT hs hr hv
  have hn := zero_lt_one.trans H.hn
  have hu : T ≤ exp (log (Fintype.card V)) := by rw [exp_log hn]; exact H.upper
  obtain ⟨ht',hη,hh,hk',hkt⟩ := parameters F.large F.logs ht hu he hk
  obtain ⟨ν,hν,hprod⟩ := H.product hr hkt
  let A := univ.filter (fun P : Tuple V k =>
    (Fintype.card V:ℝ)^((1-η)*k) ≤ (imagesOf S (3*R) P).card)
  refine ⟨A,?_,fun _ h => (mem_filter.mp h).2⟩
  let d := η*k*log (Fintype.card V)
  have hd : 0 < d := mul_pos (mul_pos hη (by linarith only [hk',ht'])) F.pos
  have he' (P : Tuple V k) (hP : P ∈ univ \ A) : d ≤ deficit S (3*R) P := by
    have hi := (mem_sdiff.mp hP).2
    simp only [A,mem_filter,mem_univ,true_and,not_le,rpow_def_of_pos hn] at hi
    have hu' := (log_lt_iff_lt_exp (image_pos _ _ _)).mpr hi
    unfold d deficit
    linarith only [hu']
  have hb := (sum_le_sum he').trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun X _ _ => deficit_nn S (3*R) X)).trans
      (total_deficit H.hn hη ht' hh hkt hk' hν hprod))
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.cast_sub (card_le_univ A)] at hb
  change (size V k - A.card)*d ≤ size V k * (d/3) at hb
  have h : 2*size V k ≤ 3*A.card := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [hb]
  unfold size at h
  exact_mod_cast h

/-- All that remains of the orbit argument here is the implication on
the prefixes already carrying one of the laws of Lemma 7. -/
def OrbitSource : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2*(Fintype.card V-k) →
      ∀ P : Tuple V k, Anchor.Witness S R P → Last.ShortOrbits S R P

include H in
theorem Scene.many (o : OrbitSource) (hk : (k:ℝ) ≤ (1-η)*T) : Many S R k := by
  have hp := H.space' hk
  obtain ⟨A,hA,ho⟩ := H.law k hp
  refine ⟨A,?_,fun P hP => ?_⟩
  · have hn : (2:ℝ) ≤ Fintype.card V := by
      exact_mod_cast (show 2 ≤ Fintype.card V from le_trans (by decide) H.H.nine_le)
    have hb := (mul_le_mul_of_nonneg_right hn
      (show 0 ≤ Anchor.error (Fintype.card V) from (exp_pos _).le)).trans
        (small_error (zero_lt_one.trans H.hn) H.H.large)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ A)] at hA
    unfold size
    linarith only [hA,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Tuple V k)))]
  · obtain ⟨W⟩ := ho P hP
    have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
    have ht : 0 < T := (exp_pos _).trans_le H.ht
    have hh : (k:ℝ) ≤ T := by linarith only [hk,mul_pos H.hη ht]
    rw [H.hT] at hh
    have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
    exact o S H.H R H.hR k (by omega) P W

theorem prefix_of_orbits (o : OrbitSource) : Induct.Prefix growth := by
  apply prefix_of_evidence
  intro V _ _ S n F W hw _ hr R hWR hT hs T η k hv
  have hd : 9 ≤ n := F.nine_le
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hne := zero_lt_one.trans hn
  have ht : Middle.target n ≤ T := by
    rw [rpow_def_of_pos hne,mul_one_div] at hT
    exact hT
  have hr' := hr.mono hWR le_rfl (mark_bounds F).2.2.1
  have H := scene F (hw.trans hWR) ht (show η = _ from rfl) rfl hs hr' hv
  have hu : T ≤ exp (log n) := by rw [exp_log hne]; exact H.upper
  have hk := (parameters F.large F.logs ht hu (show η = _ from rfl) (show k = _ from rfl)).2.2.2.2
  exact ⟨H.product hr' hk,H.many o hk⟩

end
end HexPrefix

end

-- HexPrefixVerified.lean
section

/-! # The prefix required in the final growth argument -/
namespace HexPrefix

theorem growth_pos : 0 < growth := by norm_num [growth]

theorem verified : Hexagon.Induct.Prefix growth :=
  prefix_of_orbits Hexagon.Route.Path.orbits

open Equiv Real WordBall Hexagon Hexagon.Last Hexagon.Induct Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {δ : ℝ}

/-- The final expansion estimate for every admissible starting exponent. -/
theorem proposition_five (h : Frame S) (hw : 1 ≤ W)
    (hr : Sixteen.Ready S W (mark (Fintype.card V)))
    (hd : 1/log (log (Fintype.card V)) ≤ δ) (hd' : δ ≤ 1/2)
    (ht : (Fintype.card V:ℝ)^δ ≤ exponent S W) :
    Covers S ⌊(W:ℝ)*exp (cost (coefficient growth)*log (Fintype.card V)*log (1/δ))⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n from le_trans (by decide) h.nine_le)
  have hp := rpow_le_rpow_of_exponent_le hn hd
  have hm : Middle.target n ≤ exponent S W := by
    have hi := hp.trans ht
    rw [rpow_def_of_pos (zero_lt_one.trans_le hn),mul_one_div] at hi
    exact hi
  have hf := verified S h W hw hm hr
  have hu : PrefixInput S W δ growth := fun R hR hT => hf R hR (hp.trans hT)
  have hh : 1 < log n := by linarith only [show 100000000 ≤ log n from h.large]
  have hδ := (one_div_pos.mpr (log_pos hh)).trans_le hd
  exact of_gain_exp h.symm h.nine h.degree hw (coefficient_pos growth_pos) hδ hd' ht
    (gain_from_counts h hd (counts_of_input h hd hu))

end HexPrefix

end
