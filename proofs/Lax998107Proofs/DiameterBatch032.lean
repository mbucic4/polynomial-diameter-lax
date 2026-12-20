import Lax998107Proofs.DiameterBatch027
import Lax998107Proofs.DiameterBatch020
import Lax998107Proofs.DiameterBatch005
import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch024
import Lax998107Proofs.DiameterBatch030

namespace Lax998107Proofs

-- HexSymGenerators.lean
section

/-! # Generators for the even permutations

Maintain the product of the letters already read as a representative of
length at most one times a product of short even words. The representative
may vary at every step. This also works when no odd permutation exists. -/
namespace HexSym
open Equiv WordBall
open scoped Pointwise
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

def evenLetters (S : Finset (Perm V)) : Finset (Perm V) := by
  classical
  exact (ball (S ∪ S⁻¹) 3).filter (fun g => g ∈ alternatingGroup V)

theorem mem_evenLetters {g : Perm V} :
    g ∈ evenLetters S ↔ g ∈ ball (S ∪ S⁻¹) 3 ∧ g ∈ alternatingGroup V :=
  by classical simp [evenLetters]

private lemma pair_rep {a b : Perm V} (ha : a ∈ ball S 1) (hb : b ∈ ball S 1) :
    ∃ c ∈ ball S 1, Perm.sign c = Perm.sign (a*b) := by
  rw [map_mul]
  rcases Int.units_eq_one_or (Perm.sign a) with he|he
  · exact ⟨b,hb,by rw [he,one_mul]⟩
  rcases Int.units_eq_one_or (Perm.sign b) with hf|hf
  · exact ⟨a,ha,by rw [hf,mul_one]⟩
  exact ⟨1,one_mem _ _,by rw [map_one,he,hf,neg_mul_neg,one_mul]⟩

private lemma split_word (l : List (Perm V)) (hl : ∀ a ∈ l, a ∈ S ∪ S⁻¹) :
    ∃ c ∈ ball (S ∪ S⁻¹) 1, c⁻¹ * l.prod ∈ Subgroup.closure (evenLetters S : Set (Perm V)) := by
  induction l with
  | nil => exact ⟨1,one_mem _ _,by simp⟩
  | cons a l ih =>
    obtain ⟨b,hb,hu⟩ := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha : a ∈ ball (S ∪ S⁻¹) 1 :=
      mem_ball.mpr ⟨[a],fun x hx => (List.mem_singleton.mp hx).symm ▸ hl a List.mem_cons_self,
        le_rfl,by simp⟩
    obtain ⟨c,hc,he⟩ := pair_rep ha hb
    have hm : c⁻¹ * (a*b) ∈ evenLetters S := by
      refine mem_evenLetters.mpr ⟨WordBall.mul_mem
        (WordBall.inv_mem (Diameter.symmetric S) hc) (WordBall.mul_mem ha hb),?_⟩
      rw [Perm.mem_alternatingGroup,map_mul,map_inv,he,inv_mul_cancel]
    refine ⟨c,hc,?_⟩
    have hh := (Subgroup.closure (evenLetters S : Set (Perm V))).mul_mem
      (Subgroup.subset_closure hm) hu
    rwa [List.prod_cons,← show c⁻¹ * (a*b) * (b⁻¹*l.prod) = c⁻¹ * (a*l.prod) by
      rw [mul_assoc,mul_assoc,mul_inv_cancel_left]]

theorem representative (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) (g : Perm V) :
    ∃ c ∈ ball (S ∪ S⁻¹) 1, c⁻¹ * g ∈ Subgroup.closure (evenLetters S : Set (Perm V)) := by
  have hg := GroupGrowth.short (Diameter.symmetric S) ((Diameter.closure_symmetric S).trans hS) g
  obtain ⟨l,hl,_,rfl⟩ := GroupGrowth.mem_words.mp hg
  exact split_word l hl

theorem generate (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    Subgroup.closure (evenLetters S : Set (Perm V)) = alternatingGroup V := by
  have hle : Subgroup.closure (evenLetters S : Set (Perm V)) ≤ alternatingGroup V :=
    (Subgroup.closure_le _).mpr (fun _ hg => (mem_evenLetters.mp hg).2)
  refine le_antisymm hle ?_
  intro g hg
  obtain ⟨c,hc,hu⟩ := representative hS g
  have he : c ∈ alternatingGroup V := by
    have h := (alternatingGroup V).mul_mem hg ((alternatingGroup V).inv_mem (hle hu))
    rwa [mul_inv_rev,inv_inv,mul_inv_cancel_left] at h
  have hm := mem_evenLetters.mpr ⟨ball_mono (by decide : 1 ≤ 3) hc,he⟩
  have hh := (Subgroup.closure (evenLetters S : Set (Perm V))).mul_mem
    (Subgroup.subset_closure hm) hu
  rwa [mul_inv_cancel_left] at hh

end
end HexSym

end

-- HexSymWords.lean
section

/-! # The diameter reduction for words

A word of length W in the new generators and their inverses has length
at most 3W in the old ones. One extra generator handles the other coset. -/
namespace HexSym
open Equiv WordBall
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {W : ℕ} {g : Perm V}

private lemma expand_letter (hg : g ∈ evenLetters S ∪ (evenLetters S)⁻¹) :
    g ∈ ball (S ∪ S⁻¹) 3 := by
  rcases Finset.mem_union.mp hg with h|h
  · exact (mem_evenLetters.mp h).1
  obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp h
  exact WordBall.inv_mem (Diameter.symmetric S) (mem_evenLetters.mp ha).1

theorem expand_word (hg : g ∈ ball (evenLetters S ∪ (evenLetters S)⁻¹) W) :
    g ∈ ball (S ∪ S⁻¹) (3*W) := by
  obtain ⟨l,hl,hk,rfl⟩ := mem_ball.mp hg
  apply WordBall.ball_mono (Nat.mul_le_mul_left 3 hk)
  clear hk hg
  induction l with
  | nil => exact one_mem _ _
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,Nat.mul_succ,add_comm]
    exact WordBall.mul_mem (expand_letter (hl a List.mem_cons_self))
      (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

/-- It suffices to know an upper bound for this particular generating set
of even permutations. -/
theorem reduce_words (hS : Subgroup.closure (S : Set (Perm V)) = ⊤)
    (hA : ∀ a ∈ alternatingGroup V, a ∈ ball (evenLetters S ∪ (evenLetters S)⁻¹) W)
    (g : Perm V) : g ∈ ball (S ∪ S⁻¹) (3*W+1) := by
  obtain ⟨c,hc,hu⟩ := representative hS g
  rw [generate hS] at hu
  have h := WordBall.mul_mem hc (expand_word (hA _ hu))
  rwa [mul_inv_cancel_left,add_comm] at h

/-- Uniform word-ball version for an arbitrary bound on alternating groups. -/
theorem reduce_uniform (hS : Subgroup.closure (S : Set (Perm V)) = ⊤)
    (hA : ∀ T : Finset (Perm V), Subgroup.closure (T : Set (Perm V)) = alternatingGroup V →
      ∀ a ∈ alternatingGroup V, a ∈ ball (T ∪ T⁻¹) W)
    (g : Perm V) : g ∈ ball (S ∪ S⁻¹) (3*W+1) :=
  reduce_words hS (hA _ (generate hS)) g

/-- List version, allowing the user to supply any real bound. -/
theorem reduce_lists {B : ℝ} (hS : Subgroup.closure (S : Set (Perm V)) = ⊤)
    (hA : ∀ T : Finset (Perm V), Subgroup.closure (T : Set (Perm V)) = alternatingGroup V →
      ∀ a ∈ alternatingGroup V, ∃ w : List (Perm V),
        (∀ x ∈ w, x ∈ T ∨ x⁻¹ ∈ T) ∧ (w.length:ℝ) ≤ B ∧ w.prod = a)
    (g : Perm V) : ∃ w : List (Perm V), (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧
      (w.length:ℝ) ≤ 3*B+1 ∧ w.prod = g := by
  have hT := hA _ (generate hS)
  have he (a : Perm V) (ha : a ∈ alternatingGroup V) :
      a ∈ ball (evenLetters S ∪ (evenLetters S)⁻¹) ⌊B⌋₊ := by
    obtain ⟨w,hw,hl,hp⟩ := hT a ha
    exact mem_ball.mpr ⟨w,fun x hx => by simpa using hw x hx,Nat.le_floor hl,hp⟩
  obtain ⟨w,hw,hl,hp⟩ := mem_ball.mp (reduce_words hS he g)
  obtain ⟨u,_,hu,_⟩ := hT 1 (Subgroup.one_mem _)
  have hb : 0 ≤ B := (Nat.cast_nonneg _).trans hu
  refine ⟨w,fun x hx => by simpa using hw x hx,?_,hp⟩
  exact (Nat.cast_le (α := ℝ) |>.mpr hl).trans (by push_cast; linarith only [Nat.floor_le hb])

end HexSym

end

-- HexTimes.lean
section

/-! # A quadratic comparison needs only doubly logarithmically many scales

Use a backwards list of block lengths. If the comparison fails, the
rescaled top variance 2 L a is at least squared at each step.
-/
namespace Hexagon
open Real
noncomputable section

def stages (L : ℝ) := ⌈4 * log (2+log L)⌉₊

theorem stages_large {L : ℝ} (hL : 1 < L) :
    2*L < (2:ℝ)^(2^stages L : ℕ) := by
  have hl := log_pos hL
  have hp := zero_lt_one.trans hL
  have h₂ : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have ha : (2+log L)^2 ≤ (2:ℝ)^stages L := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
    have hn : 0 < log (2+log L) := log_pos (by linarith only [hl])
    unfold stages
    linarith only [mul_le_mul (Nat.le_ceil (4*log (2+log L))) h₂
      (by norm_num) (Nat.cast_nonneg _)]
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by norm_num) hp.ne',
      log_pow,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith only [hl,sq_nonneg (log L),log_two_lt_d9,
    mul_le_mul ha h₂ (by norm_num) (by positivity)]

theorem quadratic_pair {L : ℝ} (hL : 1 < L) (a : ℕ → ℝ)
    (ha : 1/L ≤ a 0) (hu : ∀ i, i ≤ stages L → a i ≤ 1) :
    ∃ i, i < stages L ∧ 1/L ≤ a i ∧ a (i+1) ≤ 2*L*(a i)^2 := by
  have hp := zero_lt_one.trans hL
  by_contra! hf
  have hg (i : ℕ) (hi : i ≤ stages L) : (2:ℝ)^(2^i : ℕ) ≤ 2*L*a i := by
    induction i with
    | zero =>
      norm_num only [pow_zero,pow_one]
      linarith only [(div_le_iff₀ hp).mp ha]
    | succ i ih =>
      have h := ih (by omega)
      have hu' : (2:ℝ) ≤ 2*L*a i :=
        (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by positivity : (2:ℕ)^i ≠ 0)).trans h
      have h1 : 1/L ≤ a i := (div_le_iff₀ hp).mpr (by linarith only [hu'])
      rw [pow_succ 2 i,pow_mul]
      calc
        _ ≤ (2*L*a i)^2 := pow_le_pow_left₀ (by positivity) h _
        _ = 2*L*(2*L*(a i)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hf i hi h1).le (by positivity)
  exact (stages_large hL).not_ge ((hg _ le_rfl).trans
    (mul_le_of_le_one_right (by positivity) (hu _ le_rfl)))

theorem two_times {L : ℝ} {T D : ℕ} (hL : 1 < L) (hD : 1 ≤ D)
    (hT : (D^2000)^(stages L+1) ≤ T)
    (h : ℕ → ℝ) (ha : 1/L ≤ h T) (hu : ∀ t, 0 < t → h t ≤ 1) :
    ∃ t s : ℕ, D ≤ s ∧ D^2000*s ≤ t ∧ t ≤ T ∧ 1/L ≤ h t ∧ h s ≤ 2*L*(h t)^2 := by
  let r := D^2000
  have hr : 1 ≤ r := one_le_pow₀ hD
  let f := fun i : ℕ => T / r^i
  have hl (i : ℕ) (hi : i ≤ stages L) : D ≤ f i := by
    unfold f
    apply (Nat.le_div_iff_mul_le (pow_pos hr _)).mpr
    have hh : D ≤ r := le_self_pow₀ hD (by decide : 2000 ≠ 0)
    exact (Nat.mul_le_mul_right _ hh).trans ((pow_succ' r i).symm.le.trans
      ((Nat.pow_le_pow_right hr (Nat.succ_le_succ hi)).trans hT))
  obtain ⟨i,hi,hi',hj⟩ := quadratic_pair hL (fun i => h (f i))
    (by simpa only [f,pow_zero,Nat.div_one] using ha) (fun i h' => hu _ (hD.trans (hl i h')))
  refine ⟨f i,f (i+1),hl _ hi,?_,Nat.div_le_self _ _,hi',hj⟩
  change r * (T / r^(i+1)) ≤ T / r^i
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

end
end Hexagon


end

-- HexBatchAverage.lean
section

/-! # The size and transport cost of a union of sampled graphs -/
namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    {q : ℕ} {d a : ℝ} {p : Prob V}
    {G : Fin q → (J → V) → Edges V}

def batch (G : Fin q → (J → V) → Edges V) (P : J → V) : Edges V := join (fun i => G i P)

theorem batch_mass [Nonempty V]
    (hm : ∀ i, (1-10*a)*Fintype.card V*d ≤ avg fun P => ((G i P).card:ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4*d^2) :
    (1-10*a)*Fintype.card V*(q*d) - 4*(q*d)^2 ≤
      avg fun P => ((batch G P).card:ℝ) := by
  let c (P : J → V) (i j : Fin q) := if i = j then 0 else hit (G i P) (G j P)
  have h (P : J → V) :
      ∑ i, ((G i P).card:ℝ) ≤ (batch G P).card + ∑ i, ∑ j, c P i j :=
    join_lower (fun i => G i P)
  have hu := avg_mono h
  rw [avg_sum,avg_add,avg_sum] at hu
  have hi (i : Fin q) : avg (fun P => ∑ j, c P i j) ≤ (q:ℝ)*(4*d^2) := by
    rw [avg_sum]
    have ht (j : Fin q) : avg (fun P => c P i j) ≤ 4*d^2 := by
      by_cases he : i = j
      · simp only [c,he,↓reduceIte,avg_const]
        positivity
      · simpa only [c,he,↓reduceIte] using ho i j he
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => ht j)
  have h₁ := sum_le_sum (s:=univ) (fun i _ => hm i)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => hi i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  linarith only [hu,h₁,h₂]

theorem batch_error (he : ∀ i, disturbance (G i) p ≤ 1000*a^9*Fintype.card V*d) :
    disturbance (batch G) p ≤ 1000*a^9*Fintype.card V*(q*d) := by
  have h (P : J → V) :
      p.E (fun g => ∑ z, rowChange (batch G P) (batch G (g ∘ P)) g z) ≤
      ∑ i, p.E (fun g => ∑ z, rowChange (G i P) (G i (g ∘ P)) g z) := by
    unfold Prob.E
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    unfold rowChange
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun x _ => join_lipschitz (fun i => G i P)
      (fun i => G i (g ∘ P)) (z,x) (g z,g x)
  have hu := avg_mono h
  rw [avg_sum] at hu
  refine hu.trans ?_
  have hh := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans_eq (by ring)

theorem assemble [Nonempty V] {ξ ν : Prob V}
    (hr : ∀ i P, rowBound (G i P) d) (hc : ∀ i P x, col (G i P) x ≤ d)
    (hm : ∀ i, (1-10*a)*Fintype.card V*d ≤ avg fun P => ((G i P).card:ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4*d^2)
    (hξ : ∀ i, disturbance (G i) ξ ≤ 1000*a^9*Fintype.card V*d)
    (hν : ∀ i, disturbance (G i) ν ≤ 1000*a^9*Fintype.card V*d) :
    Quality (batch G) a (q*d) ξ ν := by
  have h (P : J → V) : rowBound (batch G P) (q*d) ∧ ∀ x, col (batch G P) x ≤ q*d := by
    simpa only [batch,Fintype.card_fin] using join_degrees (fun i => G i P)
      (fun i => hr i P) (fun i => hc i P)
  exact ⟨fun P => (h P).1,fun P => (h P).2,batch_mass hm ho,batch_error hξ,batch_error hν⟩

end
end Hexagon.Batch



end

-- HexBlockGain.lean
section

/-! # Expected size of a neighbourhood

Apply the earlier two-point occupancy bound to the union graph
and the empty graph. All collisions among the lists were already
paid for in the lower bound for the size of the union. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V}

def bill (n d t a : ℝ) := 10*a*t*d + 11*(t*d)^2/n

lemma bill_bound {n s : ℝ} (hn : 0 < n) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hs' : s ≤ t) :
    s*d-bill n d t a ≤
      s/n*((1-10*a)*n*d-4*d^2) - n*(2*(s/n*d)^2+5*(1/n^2)) := by
  have hd' : 0 ≤ d := by linarith
  have ht' : 0 ≤ t := by linarith
  have h₁ : s*d^2 ≤ (t*d)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h₂ : (s*d)^2 ≤ (t*d)^2 :=
    pow_le_pow_left₀ (by positivity) (by gcongr) _
  have h₃ : 1 ≤ (t*d)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ht hd)
  have h₄ := mul_le_mul_of_nonneg_left hs' (show 0 ≤ n*a*d by positivity)
  unfold bill
  field_simp
  linarith only [h₁,h₂,h₃,h₄]

lemma at_set [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ))) (U : Finset V) (hu : (U.card:ℝ) ≤ t) :
    U.card*d-bill (Fintype.card V) d t a ≤
      avg fun P => ξ.E fun g => ((nb (U.map g.toEmbedding) (A P)).card:ℝ) := by
  let n : ℝ := Fintype.card V
  let r := (U.card:ℝ)/n
  have hn' : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 ≤ r := by unfold r; positivity
  have hempty (x : V) : col ∅ x ≤ d := by simpa [col,bit] using (show 0 ≤ d by linarith)
  have hb (P : J → V) :
      r*((A P).card:ℝ)-n*(2*(r*d)^2+5*(1/n^2)) ≤
        ξ.E (fun g => ((nb (U.map g.toEmbedding) (A P)).card:ℝ)) := by
    simpa [overlap,bit,nb,r,n] using expected_size hn hξ U (h.col P) hempty
  have hh := avg_mono hb
  rw [avg_sub,avg_mul,avg_const] at hh
  exact (bill_bound hn' hd ht ha (Nat.cast_nonneg _) hu).trans
    ((sub_le_sub (mul_le_mul_of_nonneg_left h.mass hr) le_rfl).trans hh)

def amount (S : Scheme V) : ℝ := ∑ i, S.w i*((S.U i).card:ℝ)

lemma nb_lipschitz {G : Finset (V × V)} (hr : rowBound G d)
    (U W : Finset V) (g : Perm V) (hd : 1 ≤ d) :
    ((nb (U.map g.toEmbedding) G).card:ℝ) ≤ (nb W G).card + 2*d*setChange U W g := by
  have he : rowBound (∅ : Finset (V × V)) d :=
    fun _ => by simpa using (show (0:ℝ) ≤ d by linarith)
  have h := expand_diff U W G ∅ g ((nb (U.map g.toEmbedding) G).card:ℝ) hr he
  change max (((nb (U.map g.toEmbedding) G).card:ℝ) - (nb W G).card) 0 ≤
    max (((nb (U.map g.toEmbedding) G).card:ℝ)-(nb (U.map g.toEmbedding) G).card) 0 + _ at h
  rw [sub_self,max_self,zero_add] at h
  linarith only [(le_max_left _ _).trans h]

theorem gain [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Scheme V) (hu : ∀ i, ((S.U i).card:ℝ) ≤ t) :
    amount S*d-bill (Fintype.card V) d t a ≤ amount (advance S A)+2*d*S.transport ξ := by
  let f (P : J → V) (U : Finset V) := ((nb U (A P)).card:ℝ)
  have h₁ (i : S.I) : (S.U i).card*d-bill (Fintype.card V) d t a ≤
      avg (fun P => ξ.E (fun g => f P (S.W i g))) +
        2*d*ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
    have hf (P : J → V) :
        ξ.E (fun g => f P ((S.U i).map g.toEmbedding)) ≤
        ξ.E (fun g => f P (S.W i g)) + 2*d*ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
      rw [← Prob.E_mul,← Scale.E_add]
      exact Scale.E_mono ξ (fun g => nb_lipschitz (h.row P) _ _ _ hd)
    have hh := avg_mono hf
    rw [avg_add,avg_const] at hh
    exact (at_set h hn hd ht ha hξ _ (hu i)).trans hh
  have h₂ (P : J → V) :
      ∑ i, S.w i*ξ.E (fun g => f P (S.W i g)) = ∑ i, S.w i*f P (S.U i) := by
    rw [Scale.mean_E S.w ξ (fun i g => f P (S.W i g))]
    simp_rw [S.distribution]
    exact ξ.E_const _
  have h₃ : ∑ i, S.w i*avg (fun P => ξ.E (fun g => f P (S.W i g))) = amount (advance S A) := by
    change _ = ∑ i : S.I × (J → V), Scale.drawOne S.w i * f i.2 (S.U i.1)
    simp_rw [← avg_mul]
    rw [← avg_sum]
    simp_rw [h₂]
    exact (Scale.drawOne_eq S.w (fun i P => f P (S.U i))).symm
  have hall := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)
  simp only [mul_sub,sum_sub_distrib,mul_add,sum_add_distrib,← mul_assoc,← sum_mul,S.total,one_mul] at hall
  rw [h₃] at hall
  refine hall.trans (add_le_add le_rfl (le_of_eq ?_))
  unfold Scheme.transport
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end
end Hexagon.Block



end

-- HexBlockMove.lean
section

/-! # Propagation of the upper bounds

One block costs exactly d times the preceding error, plus the cost
of changed edges at a point of the old set. Its inclusion probability
is bounded uniformly over points. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Four.Scale
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {G H : Finset (V × V)}

lemma occupied (U : Finset V) (G : Finset (V × V)) (x : V) :
    bit (nb U G) x ≤ ∑ z ∈ U, bit G (z,x) := by
  have h := expand_occupied x U G ∅
  rw [show incoming ∅ U 1 x = 0 by simp [incoming],Nat.cast_zero,add_zero] at h
  refine h.trans_eq ?_
  simp only [incoming,Perm.one_apply,Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : (z,x) ∈ G <;> simp [bit,he]

lemma nb_size (U : Finset V) (h : rowBound G d) :
    ((nb U G).card:ℝ) ≤ (U.card:ℝ)*d := by
  rw [← bit_sum]
  refine (sum_le_sum (s:=univ) fun x _ => occupied U G x).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (s:=U) fun z _ => row_total h 1 z).trans_eq
    (by simp [sum_const])

lemma moved (U W : Finset V) (G : Finset (V × V)) (g : Perm V) (h : rowBound H d) :
    setChange (nb U G) (nb W H) g ≤
      (∑ z ∈ U, rowChange G H g z)+d*setChange U W g := by
  have hz (z : V) : rowChange G G 1 z = 0 := by simp [rowChange]
  refine le_trans ?_ (show (∑ x, |(incoming G U 1 x:ℝ)-incoming H W 1 (g x)|) ≤ _ by
    simpa only [hz,sum_const_zero,zero_add] using change_counts G G H U W 1 g h)
  refine sum_le_sum fun x _ => ?_
  have he (A : Finset (V × V)) (Y : Finset V) (v : V) :
      bit (nb Y A) v = if 0 < incoming A Y 1 v then 1 else 0 := by
    simp [bit,nb,mem_expandSet,show incoming ∅ Y 1 v = 0 by simp [incoming]]
  rw [he,he]
  generalize incoming G U 1 x = m
  generalize incoming H W 1 (g x) = n
  split_ifs with h₁ h₂ h₂
  · simpa only [sub_self,abs_zero] using abs_nonneg ((m:ℝ)-n)
  · rw [show n = 0 by omega]
    simpa using (show (1:ℝ) ≤ m by exact_mod_cast h₁)
  · rw [show m = 0 by omega]
    simpa using (show (1:ℝ) ≤ n by exact_mod_cast h₂)
  · simpa only [sub_self,abs_zero] using abs_nonneg ((m:ℝ)-n)

variable [Nonempty V]

theorem point (S : Scheme V) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ x, S.marginal x ≤ r) (hc : ∀ P x, col (A P) x ≤ d) (x : V) :
    (advance S A).marginal x ≤ r*d := by
  let f (i : S.I) (P : J → V) := bit (nb (S.U i) (A P)) x
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  change avg (fun P => ∑ i, S.w i*f i P) ≤ _
  refine avg_upper ?_
  rw [mul_comm]
  refine le_trans ?_ (show (∑ _P : J → V, r*d) ≤ _ by rw [sum_const,card_univ,nsmul_eq_mul])
  refine sum_le_sum fun P _ => ?_
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (occupied (S.U i) (A P) x) (S.nn i)) ?_
  exact (mean_mask S.w S.U hm (fun z => bit (A P) (z,x))
    (fun z => by unfold bit; split <;> norm_num)).trans (mul_le_mul_of_nonneg_left (hc P x) hr)

theorem transfer (S : Scheme V) {r : ℝ} (hm : ∀ x, S.marginal x ≤ r)
    (hc : ∀ P, rowBound (A P) d) (ρ : Prob V) :
    (advance S A).transport ρ ≤ r*disturbance A ρ+d*S.transport ρ := by
  let f (i : S.I) (P : J → V) := ρ.E (fun g =>
    setChange (nb (S.U i) (A P)) (nb (S.W i g) (A (g ∘ P))) g)
  let R (P : J → V) (g : Perm V) (z : V) := rowChange (A P) (A (g ∘ P)) g z
  have h (P : J → V) :
      ∑ i, S.w i*f i P ≤ r*ρ.E (fun g => ∑ z, R P g z)+d*S.transport ρ := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Scale.E_mono ρ (fun g => moved (S.U i) (S.W i g) (A P) g (hc (g ∘ P)))) (S.nn i)) ?_
    simp only [Scale.E_add,Prob.E_mul,mul_add,sum_add_distrib]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [mean_E S.w ρ (fun i g => ∑ z ∈ S.U i, R P g z),← Prob.E_mul]
      refine Scale.E_mono ρ fun g => ?_
      exact mean_mask S.w S.U hm _ (fun z => sum_nonneg fun _ _ => abs_nonneg _)
    · unfold Scheme.transport
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  have hh := avg_mono h
  rw [avg_add,avg_mul,avg_const] at hh
  exact hh

end
end Hexagon.Block



end

-- HexFactorBasic.lean
section

/-! # A rectangular polar factor with no rank hypothesis

The zero singular values can be retained. Using a contraction for
the polar part requires neither a choice of supplementary basis
nor an injectivity condition. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

abbrev Idx (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (finrank ℝ E)

def diag {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) : E →ₗ[ℝ] E :=
  e.toBasis.constr ℝ (fun i => s i • e i)

omit [FiniteDimensional ℝ E] in
lemma diag_val {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) :
    diag e s (e i) = s i • e i := by
  exact e.toBasis.constr_basis ℝ (fun j => s j • e j) i

omit [FiniteDimensional ℝ E] in
lemma diag_entry {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) (x : E) :
    ⟪e i,diag e s x⟫ = s i * ⟪e i,x⟫ := by
  have he : diag e s x = ∑ j, ⟪e j,x⟫ • (s j • e j) := by
    simpa only [map_sum,map_smul,diag_val] using congrArg (diag e s) (e.sum_repr' x).symm
  rw [he,inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one]
    ring
  · intro j _ hj
    rw [real_inner_smul_right,real_inner_smul_right,e.inner_eq_zero (Ne.symm hj)]
    ring
  · simp

structure Data (T : E →ₗ[ℝ] F) where
  e : OrthonormalBasis (Idx E) ℝ E
  s : Idx E → ℝ
  pos : ∀ i, 0 ≤ s i
  gram : ∀ i x, ⟪T (e i),T x⟫ = s i ^ 2 * ⟪e i,x⟫

def make (T : E →ₗ[ℝ] F) : Data T := by
  let H := T.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖T (e j)‖
  have eig (j) : T.adjoint (T (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪T (e j),T x⟫ = θ j * ⟪e j,x⟫ := by
    rw [← T.adjoint_inner_left,eig,real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have hh := gram j (e j)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at hh
    exact hh.symm
  exact ⟨e,s,fun j => norm_nonneg _,fun j x => (gram j x).trans (by rw [sqval])⟩

namespace Data
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {T : E →ₗ[ℝ] F} (D : Data T)

def H : E →ₗ[ℝ] E := diag D.e D.s
def lift : E →ₗ[ℝ] F := T.comp (diag D.e (fun i => (D.s i)⁻¹))

lemma represent (x : E) : ‖D.H x‖^2 = ‖T x‖^2 := by
  have hx : T x = ∑ j, ⟪D.e j,x⟫ • T (D.e j) := by
    simpa only [map_sum,map_smul] using congrArg T (D.e.sum_repr' x).symm
  rw [← D.e.sum_sq_inner_right,← real_inner_self_eq_norm_sq (T x)]
  conv_rhs => lhs; rw [hx]
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,D.gram,H,diag_entry]
  ring

lemma contract (x : E) : ‖D.lift x‖^2 ≤ ‖x‖^2 := by
  rw [lift,LinearMap.comp_apply,← D.represent,← D.e.sum_sq_inner_right,
    ← D.e.sum_sq_inner_right x]
  refine sum_le_sum fun i _ => ?_
  rw [H,diag_entry,diag_entry,← mul_assoc]
  by_cases h : D.s i = 0
  · simp [h,sq_nonneg]
  · rw [mul_inv_cancel₀ h,one_mul]

lemma preimage (x : E) : D.lift (D.H x) = T x := by
  let B := diag D.e (fun i => (D.s i)⁻¹)
  have hh : D.H (B (D.H x) - x) = 0 := by
    apply Polar.coordinates D.e
    intro i
    unfold B H
    rw [diag_entry,inner_sub_right,diag_entry,diag_entry,inner_zero_right]
    by_cases h : D.s i = 0
    · rw [h,zero_mul]
    · rw [← mul_assoc,inv_mul_cancel₀ h,one_mul,sub_self,mul_zero]
  have hz := D.represent (B (D.H x)-x)
  rw [hh,norm_zero,zero_pow (by decide : 2 ≠ 0),map_sub] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.symm))

lemma entry (i : Idx E) (x : E) :
    ⟪D.lift (D.e i),T x⟫ = D.s i * ⟪D.e i,x⟫ := by
  rw [lift,LinearMap.comp_apply,diag_val,map_smul,real_inner_smul_left,D.gram]
  by_cases h : D.s i = 0
  · simp [h]
  · field_simp

lemma eigen (i : Idx E) : D.H (D.e i) = D.s i • D.e i := diag_val _ _ _

lemma factor (i : Idx E) : T (D.e i) = D.s i • D.lift (D.e i) := by
  rw [← D.preimage,D.eigen,map_smul]

end Data

end
end Hexagon.Factor



end

-- HexFactorMass.lean
section

/-! # Squared Hilbert–Schmidt norms

All arguments use finite sums over arbitrary orthonormal bases. -/
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {I J : Type} [Fintype I] [Fintype J]

def mass (e : OrthonormalBasis I ℝ E) (T : E →ₗ[ℝ] F) := ∑ i, ‖T (e i)‖^2

lemma adj_mass (e : OrthonormalBasis I ℝ E) (f : OrthonormalBasis J ℝ F)
    (T : E →ₗ[ℝ] F) : mass e T = mass f T.adjoint := by
  unfold mass
  have h (i : I) : ‖T (e i)‖^2 = ∑ j, ⟪T.adjoint (f j),e i⟫^2 := by
    simp_rw [T.adjoint_inner_left,f.sum_sq_inner_right]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => e.sum_sq_inner_left _

lemma same_mass (e : OrthonormalBasis I ℝ E) (b : OrthonormalBasis J ℝ E)
    (T : E →ₗ[ℝ] F) : mass e T = mass b T := by
  let f := stdOrthonormalBasis ℝ F
  exact (adj_mass e f T).trans (adj_mass b f T).symm

lemma contract_adj {L : E →ₗ[ℝ] F} (h : ∀ x, ‖L x‖^2 ≤ ‖x‖^2) (y : F) :
    ‖L.adjoint y‖^2 ≤ ‖y‖^2 := by
  let x := L.adjoint y
  have hx : ‖L x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h x)
  have he : ‖x‖^2 = ⟪y,L x⟫ := by
    rw [← L.adjoint_inner_left]
    exact (real_inner_self_eq_norm_sq x).symm
  have hu := (abs_le.mp (abs_real_inner_le_norm y (L x))).2.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  change ‖x‖^2 ≤ ‖y‖^2
  linarith only [hu,he,sq_nonneg (‖x‖-‖y‖)]

lemma frame_bound (e : OrthonormalBasis I ℝ E) {L : E →ₗ[ℝ] F}
    (h : ∀ x, ‖L x‖^2 ≤ ‖x‖^2) (y : F) :
    ∑ i, ⟪L (e i),y⟫^2 ≤ ‖y‖^2 := by
  simp_rw [← L.adjoint_inner_right,e.sum_sq_inner_right]
  exact contract_adj h y

lemma scalar (s t a b : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s*a-t*a)^2 ≤ (s*a-t*b)^2+(s*b-t*a)^2 := by
  linarith only [sq_nonneg ((s-t)*b),mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a-b))]

end
end Hexagon.Factor



end
