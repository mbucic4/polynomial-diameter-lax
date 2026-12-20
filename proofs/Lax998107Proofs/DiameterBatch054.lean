import Lax998107Proofs.DiameterBatch050
import Lax998107Proofs.DiameterBatch032
import Lax998107Proofs.DiameterBatch042
import Lax998107Proofs.DiameterBatch052
import Lax998107Proofs.DiameterBatch047

namespace Lax998107Proofs

-- HexBlockRun.lean
section

/-! # Reaching the target scale

A block may use an arbitrary number of the available lists. The
bounds in the induction do not depend on how the list count was
chosen. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V} {i ℓ : ℕ} {m D : ℝ}

theorem Built.step [Nonempty V] {S : Scheme V}
    (b : Built S ξ ν ℓ i (tolerance m) t)
    (h : Quality A (tolerance m) d ξ ν) (hj : Fintype.card J = ℓ*16)
    (hn : 100 ≤ Fintype.card V) (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) (ht : 1 ≤ t) (hd : 2 ≤ d) :
    Built (advance S A) ξ ν ℓ (i+1) (tolerance m) (t*d) := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht' : 0 ≤ t := by linarith
  have hd' : 0 ≤ d := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card (S.K ⊕ J) = _
    rw [Fintype.card_sum,b.labels,hj]
    ring
  · intro j
    change ((nb (S.U j.1) (A j.2)).card:ℝ) ≤ _
    exact (nb_size _ (h.row j.2)).trans (mul_le_mul_of_nonneg_right (b.size j.1) hd')
  · intro x
    exact (Block.point S (by positivity : 0 ≤ t/(Fintype.card V:ℝ)) b.point h.col x).trans_eq (by ring)
  · exact err_step hp hd' ht' b.low h.low (transfer S b.point h.row ξ)
  · exact err_step hp hd' ht' b.high h.high (transfer S b.point h.row ν)
  · exact loss_step hp hd b.mean (b.low.trans (err_small hm hi ht'))
      (gain h hn (by linarith) ht (tolerance_pos hm).le hξ S b.size)

theorem run (hn : 10^16 ≤ Fintype.card V) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (hξ : Strong ξ 6) (he : m = scale (log (Fintype.card V)) (ℓ+1))
    (hA : ∀ q : ℕ, 2 ≤ q → q ≤ 2^ℓ →
      ∃ A : (J → V) → Finset (V × V), Quality A (tolerance m) (q*D) ξ ν)
    (hj : Fintype.card J = ℓ*16) :
    ∃ (S : Scheme V) (i : ℕ) (t : ℝ), (i:ℝ) ≤ 5*m ∧ 1 ≤ t ∧
      t ≤ (Fintype.card V:ℝ)/10^9 ∧ (Fintype.card V:ℝ)/10^10 ≤ t*D ∧
      Built S ξ ν ℓ i (tolerance m) t := by
  have h₀ : 0 < Fintype.card V := by omega
  have hp : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card V from h₀)
  have : Nonempty V := Fintype.card_pos_iff.mp h₀
  have hh : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)) := fun x y =>
    (hξ 6 le_rfl x y).trans (rpow_le_rpow_of_exponent_le hp (by norm_num))
  have hm : 1 ≤ m := by
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (log_nonneg hp) (Nat.cast_nonneg _))
  let P (j : ℕ) (r : ℝ) := ∃ S : Scheme V, Built S ξ ν ℓ j (tolerance m) r
  have hP : P 0 1 := ⟨_,start ℓ h₀⟩
  have hs (i : ℕ) (t : ℝ) (hi : (i:ℝ)+1 ≤ 5*scale (log (Fintype.card V)) (ℓ+1))
      (ht : 1 ≤ t) (h : P i t) (q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 2^ℓ)
      (_ : t*(q*D) ≤ (Fintype.card V:ℝ)/10^9) : P (i+1) (t*(q*D)) := by
    obtain ⟨S,b⟩ := h
    obtain ⟨A,ha⟩ := hA q hq hq'
    have hq₀ : 2 ≤ (q:ℝ) := by exact_mod_cast hq
    rw [← he] at hi
    exact ⟨_,b.step ha hj (by omega) hh hm (by linarith only [hi]) ht
      (hq₀.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd))⟩
  obtain ⟨i,t,hi,ht,hu,hd',S,hS⟩ := schedule hn hl hd P hP hs
  rw [← he] at hi
  exact ⟨S,i,t,hi,ht,hu,hd',hS⟩

end
end Hexagon.Block



end

-- HexBlockTarget.lean
section

/-! # Numerical bounds on the final set

All indices give sets of size at most t. This removes the positive
part in the expected shortfall. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}


set_option exponentiation.threshold 2048 in
structure Target (S : Scheme V) (ξ ν : Prob V) (t θ : ℝ) : Prop where
  labels : (Fintype.card S.K:ℝ) ≤ 10^25*log (Fintype.card V)
  size : ∀ j, ((S.U j).card:ℝ) ≤ t
  mean : t-amount S ≤ t/10^6
  low : S.transport ξ ≤ t/10^1500
  high : S.transport ν ≤ t/10^1500
  h₁ : 1 ≤ t
  h₂ : t ≤ (Fintype.card V:ℝ)/10^9
  θ₀ : 0 < θ
  θ₁ : θ ≤ 1/2
  scale : 1/10^12 ≤ t*θ

variable {m L : ℝ} {ℓ i : ℕ}

lemma times_small (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) :
    tolerance m*i ≤ 5/10^200 := by
  have h₀ : tolerance m*m ≤ 1/10^200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4))
      (tolerance_pos hm).le
  linarith only [h₀,mul_le_mul_of_nonneg_left hi (tolerance_pos hm).le]

set_option exponentiation.threshold 2048 in
lemma transport_price (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) (ht : 1 ≤ t) :
    err i (tolerance m) t ≤ t/10^1500 := by
  have h₁ := times_small hm hi
  have hp := tolerance_pos hm
  have h₂ : tolerance m^8 ≤ (1/10^200:ℝ)^8 := pow_le_pow_left₀ hp.le (tiny hm) _
  have h₃ : 1000*(tolerance m*i)*tolerance m^8 ≤ (1:ℝ)/10^1500 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000))
      h₂ (by positivity) (by norm_num)).trans ?_
    norm_num
  unfold err
  calc
    _ = (1000*(tolerance m*i)*tolerance m^8)*t := by ring
    _ ≤ ((1:ℝ)/10^1500)*t := mul_le_mul_of_nonneg_right h₃ (by linarith)
    _ = _ := by rw [div_mul_eq_mul_div,one_mul]

lemma mean_price {n : ℝ} (hn : 0 < n) (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m)
    (ht : 1 ≤ t) (hu : t ≤ n/10^9) :
    loss n i (tolerance m) t ≤ t/10^6 := by
  have h₀ : 0 ≤ t := by linarith
  have h₁ : t^2/n ≤ t/10^9 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right hu h₀]
  unfold loss
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right (times_small hm hi) h₀,h₁,h₀]

lemma labels_price (_hl : 1 ≤ L) (hk : (ℓ:ℝ)+1 ≤ 10^21*L)
    (hi : (i:ℝ) ≤ 5*scale L (ℓ+1)) :
    1+(i:ℝ)*(ℓ*16) ≤ 10^25*L := by
  unfold scale at hi
  push_cast at hi
  have h₀ := mul_le_mul_of_nonneg_right hi (show 0 ≤ (ℓ:ℝ)+1 by positivity)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)] at h₀
  linarith only [h₀,hk,_hl,Nat.cast_nonneg (α:=ℝ) i]

theorem finish {S : Scheme V} {ξ ν : Prob V}
    (hn : 0 < Fintype.card V) (hL : 1 ≤ log (Fintype.card V))
    (hk : (ℓ:ℝ)+1 ≤ 10^21*log (Fintype.card V))
    (hm : 1 ≤ m) (he : m = scale (log (Fintype.card V)) (ℓ+1))
    (b : Built S ξ ν ℓ i (tolerance m) t) (hi : (i:ℝ) ≤ 5*m)
    (ht : 1 ≤ t) (hu : t ≤ (Fintype.card V:ℝ)/10^9)
    (hd : 0 ≤ d) (hd' : 2*d ≤ Fintype.card V)
    (hh : (Fintype.card V:ℝ)/10^10 ≤ t*((1+tolerance m)*d)) :
    Target S ξ ν t (d/Fintype.card V) := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr hn
  have ht' : 0 < t := by linarith
  have h₁ : (Fintype.card V:ℝ)/10^10 ≤ t*(2*d) :=
    hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [tiny hm]) hd) ht'.le)
  have h₂ : 0 < d := by
    by_contra! hl
    linarith only [hp,h₁,mul_nonpos_of_nonneg_of_nonpos ht'.le hl]
  refine ⟨?_,b.size,?_,b.low.trans (transport_price hm hi ht),
    b.high.trans (transport_price hm hi ht),ht,hu,by positivity,?_,?_⟩
  · rw [b.labels]
    push_cast
    exact labels_price hL hk (by rwa [← he])
  · linarith only [b.mean,mean_price hp hm hi ht hu]
  · rw [div_le_iff₀ hp]
    linarith only [hd']
  · rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [h₁,hp]

end
end Hexagon.Block



end

-- HexCutGraph.lean
section

/-! # Graphs indexed by independent labels

Use the first two entries for the endpoints and the remaining
entries for the labels. All graph estimates use the original
relation to set the scale for degrees and boundary errors. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

def pack (u : Fin ℓ → V) (z x : V) : Fin (ℓ+2) → V := Fin.cons z (Fin.cons x u)

def graph (F : Finset (Tuple V (ℓ+2))) (u : Fin ℓ → V) (z x : V) :=
  bit (lists F) (pack u z x)

def sites (ℓ : ℕ) (i : Fin ℓ) : Fin (ℓ+1) ↪ Fin (ℓ+2) := line i.succ.succ

def edges (E : Finset (Tuple V (ℓ+2))) (a : ℝ) : Finset (Tuple V (ℓ+2)) :=
  cleaned E a (line 0) (line (Fin.succ 0)) (sites ℓ)

def goodEdge (E : Finset (Tuple V (ℓ+2))) (a : ℝ) (i : Fin ℓ) :=
  graph (marked E (edges E a) a i.succ.succ)

omit [Fintype V] [DecidableEq V] in
lemma pack_zero (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) 0 v = pack u v x := by
  unfold pack
  rw [Fin.update_cons_zero]

omit [Fintype V] [DecidableEq V] in
lemma pack_one (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) (Fin.succ 0) v = pack u z v := by
  unfold pack
  rw [← Fin.cons_update,Fin.update_cons_zero]

omit [Fintype V] [DecidableEq V] in
lemma pack_site (u : Fin ℓ → V) (z x v : V) (i : Fin ℓ) :
    update (pack u z x) i.succ.succ v = pack (update u i v) z x := by
  unfold pack
  rw [Fin.cons_update,Fin.cons_update]

variable {E : Finset (Tuple V (ℓ+2))} {a : ℝ}

theorem graph_degrees (ha : 0 ≤ a) (u : Fin ℓ → V) (y : V) :
    (∑ z, graph (edges E a) u z y) ≤ (1+a)*meanDegree E (ℓ+1) ∧
    (∑ x, graph (edges E a) u y x) ≤ (1+a)*meanDegree E (ℓ+1) := by
  have hp : ∀ z ∈ edges E a, z ∈ E ∧ z ∉ discard E a (line 0) ∧
      z ∉ discard E a (line (Fin.succ 0)) :=
    fun _ hz => ⟨(cleaned_structure _ _ _ _ _ hz).1,(cleaned_structure _ _ _ _ _ hz).2.1,
      (cleaned_structure _ _ _ _ _ hz).2.2.1⟩
  have hs : edges E a ⊆ E := fun z hz => (hp z hz).1
  have hd : 0 ≤ (1+a)*meanDegree E (ℓ+1) := by unfold meanDegree; positivity
  constructor
  · simpa only [pack_zero,graph] using replace_le (edges E a) 0 _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.1)) (pack u y y)
  · simpa only [pack_one,graph] using replace_le (edges E a) (Fin.succ 0) _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.2)) (pack u y y)

theorem label_cap (ha : 0 ≤ a) (i : Fin ℓ) (u : Fin ℓ → V) (z x : V) :
    (∑ v, goodEdge E a i (update u i v) z x) ≤ (1+a)*meanDegree E (ℓ+1) := by
  have hs : edges E a ⊆ E := sdiff_subset
  simpa only [pack_site,goodEdge,graph] using marked_cap hs ha i.succ.succ (pack u z x)

omit [Fintype V] in
lemma graph_pos (F : Finset (Tuple V (ℓ+2))) (u : Fin ℓ → V) (z x : V) :
    0 ≤ graph F u z x := by unfold graph bit; split <;> norm_num

theorem many_sites (u : Fin ℓ → V) (z x : V) (J : Finset (Fin ℓ))
    (hJ : ℓ < 2*J.card) :
    (ℓ:ℝ)*graph (edges E a) u z x ≤ 4*∑ i ∈ J, goodEdge E a i u z x := by
  by_cases he : pack u z x ∈ lists (edges E a)
  · obtain ⟨y,hy,hw⟩ := mem_image.mp he
    let B := exceptional (fun i => discard E a (sites ℓ i)) y
    have hB : 10*B.card ≤ ℓ := by
      simpa only [Fintype.card_fin] using (cleaned_structure _ _ _ _ _ hy).2.2.2
    have hc : ℓ ≤ 4*(J \ B).card := by
      have h : J.card ≤ (J \ B).card+B.card := by
        exact
          (card_le_card (show J ⊆ (J \ B) ∪ B by
            intro i hi
            by_cases h : i ∈ B
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).trans (card_union_le _ _)
      omega
    have hm : (∑ i ∈ J, goodEdge E a i u z x) = ((J \ B).card:ℝ) := by
      have h₁ (i : Fin ℓ) : goodEdge E a i u z x = if i ∉ B then 1 else 0 := by
        have hi : i ∈ B ↔ y ∈ discard E a (line i.succ.succ) :=
          (mem_filter.trans (and_iff_right (mem_univ _)))
        by_cases h : i ∈ B
        · simp [goodEdge,graph,bit,← hw,lists_mem,marked,hi.mp h,h]
        · simp [goodEdge,graph,bit,← hw,lists_mem,marked,hy,mt hi.mpr h,h]
      simp only [h₁,← sum_filter,sum_const,nsmul_eq_mul,mul_one,sdiff_eq_filter]
    rw [hm,show graph (edges E a) u z x = 1 by simp [graph,bit,he],mul_one]
    exact_mod_cast hc
  · rw [show graph (edges E a) u z x = 0 by simp [graph,bit,he],mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => graph_pos _ _ _ _)

end
end Hexagon.Start



end

-- HexCutRegular.lean
section

/-! # From an almost invariant relation to regular graphs

The degree cap D is also the multiplier used for a single graph.
All estimates refer to the original relation, before trimming. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

open Real

def cap (E : Finset (Tuple V (ℓ+2))) (a : ℝ) := (1+a)*meanDegree E (ℓ+1)

structure Regular (E : Finset (Tuple V (ℓ+2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  enough : 1 ≤ cap E a
  frac : 2*meanDegree E (ℓ+1) ≤ Fintype.card V
  loss : (E.card:ℝ)-(edges E a).card ≤ 192*a^9*E.card
  full : (1-10*a)*Fintype.card V*cap E a ≤
    ((edges E a).card:ℝ)/(Fintype.card V:ℝ)^ℓ
  bound : ∀ ρ, ρ = σ ∨ ρ = ξ ∨ ρ = ν →
    boundary ρ (edges E a)/(Fintype.card V:ℝ)^ℓ ≤
      1000*a^9*Fintype.card V*cap E a

variable {E : Finset (Tuple V (ℓ+2))} {a : ℝ} {σ ξ ν : Prob V}

lemma trim_cost [Nonempty (Fin ℓ)] (ha : 0 < a) (ha' : a ≤ 1)
    (h : Cut σ ξ ν E (a^10)) :
    (E.card:ℝ)-(edges E a).card ≤ 192*a^9*E.card := by
  have hb (i : Fin (ℓ+1) ↪ Fin (ℓ+2)) : ((discard E a i).card:ℝ) ≤ 16*a^9*E.card := by
    apply (mul_le_mul_iff_right₀ ha).mp
    refine (omitted_bound E i h.expands ha.le).trans ?_
    calc
      _ ≤ 2*(8*(a^10*E.card)) := mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_left h.drift (by norm_num))
        (mul_nonneg (by norm_num) (boundary_nonneg _ _)) (by norm_num)
      _ = _ := by ring
  refine le_trans (cleaned_loss E a (line 0) (line (Fin.succ 0)) (sites ℓ) hb) ?_
  exact le_of_eq (by ring)

lemma degree_budget (hk : ℓ+1 ≤ Fintype.card V) (h : Cut σ ξ ν E (a^10)) :
    2*meanDegree E (ℓ+1) ≤ Fintype.card V := by
  let n := Fintype.card V
  have h₀ : 0 < n.descFactorial (ℓ+1) := Nat.descFactorial_pos.mpr hk
  have hb : 2*E.card ≤ n*n.descFactorial (ℓ+1) := by
    have hh := h.half
    rw [label_card,Nat.descFactorial_succ] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  rw [meanDegree,label_card,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr h₀)]
  exact_mod_cast hb

lemma cap_ge (hp : 0 < (edges E a).card) : 1 ≤ cap E a := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  let i := line (0 : Fin (ℓ+2))
  have h := cleaned_structure _ _ _ _ _ hx
  have hb : completions E i (i.trans x) ≤ cap E a := by
    rw [cap,meanDegree,← mul_div_assoc]
    exact le_of_not_gt fun he => h.2.1
      (mem_filter.mpr ⟨h.1,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  refine le_trans ?_ hb
  unfold completions
  exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨h.1,rfl⟩⟩ :
    1 ≤ (E.filter fun z => i.trans z = i.trans x).card)

lemma regular_mass {d n u v : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (ha' : a ≤ 1/1000) (hu : (1-a)*n*d ≤ u)
    (hv : u-v ≤ 192*a^9*u) (hp : 0 ≤ u) :
    (1-10*a)*n*((1+a)*d) ≤ v := by
  have h₁ : 192*a^9 ≤ a := by
    have h₂ : a^8 ≤ (1/1000:ℝ)^8 := by gcongr
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h₂ ha,ha]
  have h₂ : (1-10*a)*(1+a) ≤ (1-a)^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-a by linarith)
  linarith only [h₃,hv,mul_le_mul_of_nonneg_right h₁ hp,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hn hd)]

theorem regular [Nonempty (Fin ℓ)] (hn : 0 < Fintype.card V)
    (hk : ℓ+1 ≤ Fintype.card V) (hk' : ((ℓ:ℝ)+1)^2 ≤ a*Fintype.card V)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (h : Cut σ ξ ν E (a^10)) :
    Regular E a σ ξ ν := by
  let n : ℝ := Fintype.card V
  let d := meanDegree E (ℓ+1)
  let F := edges E a
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hd : 0 < d := by
    unfold d meanDegree
    rw [label_card]
    exact div_pos (Nat.cast_pos.mpr h.pos) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk))
  have he : (E.card:ℝ) = (Fintype.card (Tuple V (ℓ+1)):ℝ)*d := by
    have hpos : 0 < (Fintype.card (Tuple V (ℓ+1)):ℝ) := by
      rw [label_card]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
    unfold d meanDegree
    field_simp
  have hl : (1-a)*n^(ℓ+1)*d ≤ (E.card:ℝ) := by
    rw [he,label_card]
    exact mul_le_mul_of_nonneg_right (tuple_mass hn hk (by push_cast; exact hk')) hd.le
  have hu : (E.card:ℝ) ≤ n^(ℓ+1)*d := by
    rw [he,label_card]
    exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast Nat.descFactorial_le_pow _ _) hd.le
  have hcost := trim_cost ha (by linarith) h
  have hh := regular_mass (by positivity : 0 ≤ n^(ℓ+1)) hd.le ha.le ha' hl hcost (Nat.cast_nonneg _)
  have hf : 0 < (F.card:ℝ) := lt_of_lt_of_le (by
    have : 0 < 1-10*a := by linarith
    positivity) hh
  refine ⟨cap_ge (Nat.cast_pos.mp hf),degree_budget hk h,hcost,?_,?_⟩
  · change (1-10*a)*n*((1+a)*d) ≤ F.card/n^ℓ
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at hh
    linarith only [hh]
  · intro ρ hρ
    have hi : boundary ρ E ≤ a^10*E.card := by
      rcases hρ with rfl|rfl|rfl
      · exact h.drift
      · exact h.low
      · exact h.high
    have ht := trim_boundary (show F ⊆ E from sdiff_subset) ρ
    have h₁ : a^10 ≤ a^9 := pow_le_pow_of_le_one ha.le (by linarith) (by decide)
    have h₂ : boundary ρ F ≤ 385*a^9*E.card := by
      change (E.card:ℝ)-F.card ≤ _ at hcost
      linarith only [ht,hcost,hi,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) E.card)]
    change boundary ρ F/n^ℓ ≤ 1000*a^9*n*((1+a)*d)
    rw [div_le_iff₀ (by positivity)]
    exact h₂.trans (calc
      _ ≤ 1000*a^9*(n^(ℓ+1)*((1+a)*d)) := by
        have h₃ : d ≤ (1+a)*d := le_mul_of_one_le_left hd.le (by linarith)
        have h₄ := hu.trans (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ n^(ℓ+1)))
        exact mul_le_mul (by gcongr; norm_num) h₄ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring)

end
end Hexagon.Start



end
