import Lax998107Proofs.DiameterBatch044
import Lax998107Proofs.DiameterBatch046
import Lax998107Proofs.DiameterBatch025
import Lax998107Proofs.DiameterBatch028
import Lax998107Proofs.DiameterBatch037
import Lax998107Proofs.DiameterBatch045
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch022

namespace Lax998107Proofs

-- HexCodeUniform.lean
section

/-! # Each selected list is uniform

Exchange its entries with an independent list. This gives all
single-list averages without computing the sizes of fibres. -/
namespace Hexagon.Code
open Finset
noncomputable section

variable {V : Type} {k : ℕ}

abbrev Pool (V : Type) (k : ℕ) := Fin k × Letter → V

def select (P : Pool V k) (x : Word k) (i : Fin k) := P (i,x i)

def insertList (P : Pool V k) (x : Word k) (u : Fin k → V) : Pool V k :=
  fun j => if x j.1 = j.2 then u j.1 else P j

lemma insert_self (P : Pool V k) (x : Word k) (u : Fin k → V) :
    insertList (insertList P x u) x (select P x) = P := by
  funext j
  rcases j with ⟨i,a⟩
  by_cases h : x i = a
  · subst a
    simp [insertList,select]
  · simp [insertList,h]

lemma insert_read (P : Pool V k) (x : Word k) (u : Fin k → V) :
    select (insertList P x u) x = u := by
  funext j
  simp [select,insertList]

def swapList (x : Word k) : Equiv.Perm (Pool V k × (Fin k → V)) where
  toFun p := (insertList p.1 x p.2,select p.1 x)
  invFun p := (insertList p.1 x p.2,select p.1 x)
  left_inv p := by simp only [insert_self,insert_read]
  right_inv p := by simp only [insert_self,insert_read]

variable [Fintype V]

theorem uniform (x : Word k) (f : (Fin k → V) → ℝ) :
    (Fintype.card V:ℝ)^k * (∑ P : Pool V k, f (select P x)) =
      (Fintype.card (Pool V k):ℝ) * ∑ u, f u := by
  have h := Equiv.sum_comp (swapList (V:=V) x) (fun p => f p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [swapList,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using h

lemma cons_sum (f : (Fin (k+1) → V) → ℝ) :
    ∑ z, f z = ∑ x, ∑ u : Fin k → V, f (Fin.cons x u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => V)) f,Fintype.sum_prod_type]
  rfl

lemma pair_sum (f : (Fin (k+2) → V) → ℝ) :
    ∑ z, f z = ∑ u : Fin k → V, ∑ z, ∑ x, f (Fin.cons z (Fin.cons x u)) := by
  rw [cons_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [cons_sum,sum_comm]

end
end Hexagon.Code


end

-- HexCutNumbers.lean
section

/-! # Error scale for the initial range

The rounding error from passing from injections to all lists is
absorbed by the same parameter as the degree surplus. -/
namespace Hexagon.Start
open Real Induct LowDegree WordBall
noncomputable section

def constant : ℝ := ((10:ℝ)^200)^10
def tolerance (m : ℝ) : ℝ := 1/(10^200*m^4)

lemma constant_ge : 1 ≤ constant := one_le_pow₀ (one_le_pow₀ (by norm_num))

lemma tolerance_eq (L : ℝ) (k : ℕ) :
    1/price constant L k = (tolerance (scale L k))^10 := by
  unfold tolerance price constant
  rw [div_pow,one_pow,mul_pow,← pow_mul (scale L k)]

lemma tolerance_pos {m : ℝ} (hm : 1 ≤ m) : 0 < tolerance m := by
  have hp : 0 < m := by linarith
  unfold tolerance
  positivity

lemma tolerance_upper {m : ℝ} (hm : 1 ≤ m) :
    tolerance m * m^4 = 1/10^200 := by
  have hp : 0 < m := by linarith
  unfold tolerance
  field_simp

lemma tiny {m : ℝ} (hm : 1 ≤ m) : tolerance m ≤ 1/10^200 := by
  rw [← tolerance_upper hm]
  exact le_mul_of_one_le_right (tolerance_pos hm).le (one_le_pow₀ hm)

lemma tuple_mass {n k : ℕ} {a : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (h : (k:ℝ)^2 ≤ a*n) :
    (1-a)*(n:ℝ)^k ≤ n.descFactorial k := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : (k:ℝ)/n ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hk)
  have h₁ := one_add_mul_le_pow (by linarith only [h₀] : -2 ≤ -((k:ℝ)/n)) k
  have h₂ : 1-a ≤ (1-(k:ℝ)/n)^k := by
    simp only [sub_eq_add_neg]
    have he : (k:ℝ)*((k:ℝ)/n) ≤ a := by
      rw [← mul_div_assoc,div_le_iff₀ hp]
      linarith only [h]
    linarith only [h₁,he]
  calc
    _ ≤ (1-(k:ℝ)/n)^k * n^k := by gcongr
    _ = (((n-k:ℕ):ℝ))^k := by
      rw [← mul_pow,Nat.cast_sub hk,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    _ ≤ _ := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega : n-k ≤ n+1-k) k).trans
        (Nat.pow_sub_le_descFactorial n k)

lemma allowance {n k : ℕ} (hn : 10^16 ≤ n) (hl : 100000000 ≤ log n)
    (hll : 100000 ≤ log (log n)) (hk : 6 ≤ k) (hk' : k < base n) :
    let m := scale (log n) k
    1 ≤ m ∧ k ≤ n ∧ (k:ℝ)^2 ≤ tolerance m*n ∧ (k:ℝ) ≤ 10^21*log n := by
  intro m
  let L := log n
  have hL : 100000000 ≤ L := hl
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL' : 0 < L := by linarith
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hb : 1 ≤ m := le_add_of_nonneg_right (div_nonneg hL'.le (Nat.cast_nonneg k))
  have hbig : (10:ℝ)^200*2^4 ≤ L := calc
    _ ≤ (1000:ℝ)^100 := by norm_num
    _ ≤ exp 1000 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 1000)) _
    _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL').mp hll
  have hu : L^11 ≤ (n:ℝ) := by
    have he := log_le_sub_one_of_pos (show 0 < L/12 by positivity)
    rw [log_div hL'.ne' (by norm_num)] at he
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow,Nat.cast_ofNat]
    change 11*log L ≤ L
    linarith only [he,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  have hm : m ≤ 2*L := by
    change 1 + L/k ≤ 2*L
    linarith only [div_le_self hL'.le hk₁,hL]
  obtain ⟨_,h₁,h₂,h₃⟩ := Sixteen.start_degree n hl hll
  have hh : (k:ℝ) ≤ L^3 := (Nat.cast_le.mpr hk'.le).trans h₂
  have h₀ : 0 < m := zero_lt_one.trans_le hb
  refine ⟨hb,hk'.le.trans h₁,?_,(Nat.cast_le.mpr hk'.le).trans h₃⟩
  unfold tolerance
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (L^3)^2*(10^200*(2*L)^4) := by gcongr
    _ = (10^200*2^4)*L^10 := by ring
    _ ≤ L*L^10 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = L^11 := by ring
    _ ≤ _ := hu

end
end Hexagon.Start



end

-- HexCutTrim.lean
section

/-! # Removing large fibres at a cost independent of the arity

Two projections have to be good for every surviving tuple. At the
other positions it is enough that nine tenths are good, so averaging
over the positions avoids a factor k. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}

variable {I : Type} [Fintype I] [Nonempty I] {r : ℕ}

def exceptional {Y : Type} [DecidableEq Y] (B : I → Finset Y) (y : Y) : Finset I :=
  univ.filter fun i => y ∈ B i

def frequent {Y : Type} [DecidableEq Y] (E : Finset Y) (B : I → Finset Y) : Finset Y :=
  E.filter fun y => Fintype.card I < 10*(exceptional B y).card

lemma frequent_le {Y : Type} [DecidableEq Y] [Fintype Y] (E : Finset Y) (B : I → Finset Y)
    {b : ℝ} (hb : ∀ i, ((B i).card:ℝ) ≤ b) :
    ((frequent E B).card:ℝ) ≤ 10*b := by
  have hI : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ (y : Y) : (exceptional B y).card = ∑ i, if y ∈ B i then 1 else 0 := by
    simp [exceptional]
  have h₂ (y : Y) : ((exceptional B y).card:ℝ) = ∑ i, bit (B i) y := by
    rw [h₁]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit]
  apply (mul_le_mul_iff_right₀ hI).mp
  calc
    _ = ∑ _y ∈ frequent E B, (Fintype.card I:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ frequent E B, (10:ℝ)*(exceptional B y).card := by
      refine sum_le_sum fun y hy => ?_
      exact_mod_cast (mem_filter.mp hy).2.le
    _ ≤ ∑ y, (10:ℝ)*(exceptional B y).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = 10*∑ i, ((B i).card:ℝ) := by
      simp only [← mul_sum,h₂]
      rw [sum_comm]
      simp only [bit_sum]
    _ ≤ 10*∑ _i : I, b := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) (by norm_num)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

def cleaned (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) : Finset (Tuple V r) :=
  E \ (discard E a s ∪ discard E a t ∪ frequent E (fun i => discard E a (f i)))

lemma cleaned_loss (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) {b : ℝ}
    (hb : ∀ i : Fin k ↪ Fin r, ((discard E a i).card:ℝ) ≤ b) :
    (E.card:ℝ)-(cleaned E a s t f).card ≤ 12*b := by
  let T := frequent E (fun i => discard E a (f i))
  let B := discard E a s ∪ discard E a t ∪ T
  have hT : (T.card:ℝ) ≤ 10*b := frequent_le E _ fun i => hb _
  have h₁ : (E.card:ℝ) ≤ (cleaned E a s t f).card+B.card := by
    exact_mod_cast (card_le_card (show E ⊆ cleaned E a s t f ∪ B by
      intro x hx
      exact (em (x ∈ B)).elim (fun h => mem_union_right _ h)
        fun h => mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))).trans (card_union_le _ _)
  have h₂ : (B.card:ℝ) ≤ (discard E a s).card + ((discard E a t).card:ℝ) + T.card := by
    exact_mod_cast (card_union_le _ T).trans (Nat.add_le_add_right (card_union_le _ _) _)
  linarith only [hb s,hb t,hT,h₁,h₂]

omit [Nonempty I] in
lemma cleaned_structure (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) {z : Tuple V r} (hz : z ∈ cleaned E a s t f) :
    z ∈ E ∧ z ∉ discard E a s ∧ z ∉ discard E a t ∧
      10*(exceptional (fun i => discard E a (f i)) z).card ≤ Fintype.card I := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  simp only [mem_union,not_or] at h'
  exact ⟨h,h'.1.1,h'.1.2,le_of_not_gt fun hf => h'.2 (mem_filter.mpr ⟨h,hf⟩)⟩

lemma degree_cap {E F : Finset (Tuple V r)} {a : ℝ} (ha : 0 ≤ a)
    {i : Fin k ↪ Fin r} (hs : F ⊆ E) (h : ∀ z ∈ F, z ∉ discard E a i)
    (x : Tuple V k) : completions F i x ≤ (1+a)*meanDegree E k := by
  by_cases hx : (F.filter fun z => i.trans z = x).Nonempty
  · obtain ⟨z,hz⟩ := hx
    obtain ⟨hf,rfl⟩ := mem_filter.mp hz
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans ?_
    unfold meanDegree
    rw [← mul_div_assoc]
    exact le_of_not_gt fun he => h z hf (mem_filter.mpr ⟨hs hf,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  · rw [completions,not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero]
    unfold meanDegree
    positivity

end
end Hexagon.Start



end

-- HexDescent.lean
section

/-! # One rank drop suffices for the quadratic comparison -/
namespace Hexagon
open RotationWord HexRotation Finset Twenty Module Real
open scoped RealInnerProductSpace

variable {n P d : ℕ} {u h : ℝ}

theorem inner_budget (hn : 100 ≤ n) (he : P = n^100000000000)
    (hu : u = (n:ℝ)^1000000000) : Budget n P u := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  subst u
  refine ⟨hn,le_self_pow₀ h (by decide),?_,?_⟩
  · rw [he,Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ h (by decide)
  · rw [Real.log_pow]
    norm_num

theorem trace_floor (b : Budget n P u) (hl : 0 < log n) (hh : 1/log n ≤ h)
    (hd : 1 ≤ d) : 1 ≤ (d:ℝ)*(h/2)*u := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.degree)
  have hh' := (one_div_pos.mpr hl).trans_le hh
  have hs := add_one_le_exp (log n/2)
  have he : (exp (log n/2))^2 = n := by
    rw [sq,← Real.exp_add,add_halves,exp_log hn]
  have h₂ : 2*log n ≤ u := by
    have ha := pow_le_pow_left₀ (by positivity) hs 2
    rw [he] at ha
    linarith only [ha,sq_nonneg (log n/2-1),b.lower]
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [mul_assoc]
  apply one_le_mul_of_one_le_of_one_le h₁
  linarith only [mul_le_mul_of_nonneg_left h₂ hh'.le,(div_le_iff₀ hl).mp hh]

variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ}

theorem Stage.relations (s : Stage A w n P d u h)
    (hp : (2:ℝ) ≤ P) (hno : ¬ Middle A n P) : Relations A P (error P) := by
  have h₁ : 1 ≤ P := by exact_mod_cast (le_trans (by norm_num : (1:ℝ) ≤ 2) hp)
  have h₂ : 2 ≤ P := by exact_mod_cast hp
  have hlen : 2*P ≤ (P^10)^10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ h₂).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right h₁ (by decide)))
  have hb : A.PowerBound ((P^10)^10) n (1/(P:ℝ)^800) := by
    intro v hv
    obtain ⟨m,hm,hm',hg,ht⟩ := s.powers v hv
    exact ⟨m,hm,hm',hg.trans (room_le hp (by decide)),ht.trans (room_le hp (by decide))⟩
  intro v hv hg
  have hc : gap (A.rot v) 1 < cutoff n := lt_of_not_ge fun hx => hno ⟨v,hv,hx,hg⟩
  obtain ⟨ha,ht⟩ := A.equation_twenty_eight hb (hv.trans hlen) hc
  refine (add_le_add ha ht).trans ?_
  rw [← add_mul,error,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h4 : 2+2 ≤ (P:ℝ)^2 := (by norm_num : (2:ℝ)+2 ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) hp _)
  refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (P:ℝ)^200)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hp]) (by decide)

theorem descent {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {C : Action J F}
    (drop : RankDrop) (hL : 100000000 ≤ log n)
    (he : P = n^100000000000) (hu : u = (n:ℝ)^1000000000)
    (h₁ : 1 ≤ d) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h)
    (s : Stage C w n P d u h) : False := by
  by_cases hm : Middle C n P
  · obtain ⟨U,hU,B,hB⟩ := drop C w hL he hu h₁ hh hd s hm
    exact descent drop hL he hu h₁ hh hd hB
  have b := inner_budget ((by decide : 100 ≤ 100000000).trans (Five.n_of_log _ hL)) he hu
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  have hl : 0 < log n := by linarith only [hL]
  have hh' := (one_div_pos.mpr hl).trans_le hh
  have m : Spread C w P d u (h/2) (4*log n*h^2) := by
    refine ⟨s.nn,s.total,s.jump,s.mean.trans (room_le hp (by decide)),?_,?_⟩
    · exact (le_add_of_nonneg_right (by positivity)).trans s.variance
    · intro x
      refine (s.direction x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      linarith only [mul_nonneg hl.le (sq_nonneg h)]
  exact spread_impossible b hl hh hd s.rank (trace_floor b hl hh h₁) m (s.relations hp hm)
termination_by finrank ℝ F
decreasing_by exact hU

end Hexagon


end

-- HexInitial.lean
section

/-! # The initial compressed law starts the descent -/
namespace Hexagon
open RotationWord Module Real
variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ}
    {n D d : ℕ} {u h : ℝ}

theorem initial_exit (drop : RankDrop) (hL : 100000000 ≤ log n)
    (he : D = n^1000000000000) (hu : u = (n:ℝ)^1000000000)
    (h₁ : 1 ≤ d) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h) (hr : finrank ℝ E = d)
    (m : Spread A w D d u h (2*log n*h^2)) (hb : A.PowerBound (D^10) n (error D)) :
    False := by
  let P := n^100000000000
  have hP : D = P^10 := by rw [he,show P = n^100000000000 from rfl,← pow_mul]
  have b : Budget n P u := inner_budget
    ((by decide : 100 ≤ 100000000).trans (Five.n_of_log _ hL)) rfl hu
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  have hl : 0 < log n := by linarith only [hL]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 100).trans_le b.degree)
  have hs : (2:ℝ)^(finrank ℝ E) ≤ (P:ℝ)^2 := by
    rw [hr]
    exact (rank_factor hn hh hl hd).trans
      (pow_le_pow_left₀ hn.le (Nat.cast_le.mpr b.hD) _)
  rw [hP] at m hb
  refine descent (C:=A) (w:=w) (P:=P) drop hL rfl hu h₁ hh hd
    ⟨hr.le,m.nn,m.total,m.jump,m.mean.trans (reserve hp hs (by decide)),?_,m.direction,?_⟩
  · have hh' := (one_div_pos.mpr hl).trans_le hh
    rw [hr]
    exact le_trans (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hh'.le]) m.variance
  · intro v hv
    obtain ⟨k,hk,hk',hg,ht⟩ := hb v hv
    exact ⟨k,hk,hk',hg.trans (reserve hp hs (by decide)),ht.trans (reserve hp hs (by decide))⟩

end Hexagon


end

-- HexLastArrows.lean
section

/-! # Conditional bounds for a fresh source -/
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

def N (P : Tuple V i) : ℝ := (outside P).card
def scale (w : Witness S R P) := N P / w.d

theorem speed (w : Witness S R P) :
    0 < (w.d:ℝ) ∧ (w.d:ℝ) ≤ N P ∧ N P ≤ 2*(w.d:ℝ) ∧ 1 ≤ scale w ∧ scale w ≤ 2 := by
  have hm := w.many
  have hn : (outside P).card ≤ Fintype.card V := card_le_univ _
  have hd : 0 < (w.d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : N P ≤ 2*(w.d:ℝ) := by
    unfold N
    exact_mod_cast (show (outside P).card ≤ 2*w.d by omega)
  have hl : (w.d:ℝ) ≤ N P := by
    obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero (w.ρ.total.trans_ne one_ne_zero)
    obtain ⟨hfix,hsize⟩ := w.model g hg
    rw [← hsize]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro x hx
    exact mem_outside.mpr (fun j he => Perm.mem_support.mp hx (by rw [he,hfix j]))
  exact ⟨hd,hl,hu,(one_le_div hd).mpr hl,(div_le_iff₀ hd).mpr hu⟩

namespace Trace

theorem diag_sum (A : Trace V) (w : Witness S R P) :
    ∑ z ∈ outside P, (A.push z z).val w.ρ = (N P - w.d)*A.val w.ρ := by
  unfold val Prob.E
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : w.ρ.w g = 0
  · simp [hg]
  obtain ⟨hfix,hsize⟩ := w.model g hg
  have hsub : g.support ⊆ outside P := by
    intro x hx
    apply mem_outside.mpr
    intro j he
    subst x
    exact Perm.mem_support.mp hx (hfix j)
  have hx : ((outside P).filter fun z => g z = z) = outside P \ g.support := by
    ext z
    simp
  have hle := card_le_card hsub
  simp only [push,mul_ite,mul_zero,← sum_filter,hx,sum_const,nsmul_eq_mul,
    card_sdiff_of_subset hsub,N]
  rw [Nat.cast_sub hle,hsize]

theorem diag_cost (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) :
    |N P*(A.push x x).val w.ρ - (N P - w.d)*A.val w.ρ| ≤
      A.seen.card*A.val w.ρ := by
  let f y := (A.push y y).val w.ρ
  have hle (y : V) : f y ≤ A.val w.ρ :=
    (single_le_sum (fun z _ => (A.push y z).pos w.ρ) (mem_univ y)).trans_eq (A.sum_out w.ρ y)
  have h (y) (hy : y ∈ outside P) :
      |f x - f y| ≤ if y ∈ A.seen then A.val w.ρ else 0 := by
    split
    · have hx0 : 0 ≤ f x := (A.push x x).pos _
      have hy0 : 0 ≤ f y := (A.push y y).pos _
      exact abs_le.mpr ⟨by linarith only [hx0,hle y],by linarith only [hy0,hle x]⟩
    · rename_i hne
      rw [show f y = f x from A.diag_eq w hx hy hx' hne,sub_self,abs_zero]
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at hb
  rw [← A.diag_sum w]
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ hv => (mem_filter.mp hv).2))) (A.pos _))

theorem push_close (A : Trace V) (w : Witness S R P) (hA : A.seen.card+2 ≤ width (Fintype.card V))
    (x y : V) :
    |(A.push x y).val w.κ - (A.push x y).val w.ρ| ≤ error (Fintype.card V) := by
  apply close
  exact (card_insert_le x _).trans ((Nat.succ_le_succ (card_insert_le y _)).trans hA)

def off (A : Trace V) (w : Witness S R P) (x : V) (U : Finset V) :=
  ∑ y ∈ U, (A.push x y).val w.κ

theorem small_set (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hA : A.seen.card+2 ≤ width (Fintype.card V))
    (hn : 2*((A.seen.card:ℝ)+1) ≤ N P) (U : Finset V) (hu : x ∉ U) :
    A.off w x U ≤ U.card * (2*A.val w.κ/N P + 2*error (Fintype.card V)) := by
  have hn' : 0 < N P := by linarith only [hn,Nat.cast_nonneg (α:=ℝ) A.seen.card]
  have hh := (abs_le.mp (A.close w (by omega))).1
  refine le_trans ?_ (show (∑ _y ∈ U, (2*A.val w.κ/N P + 2*error (Fintype.card V))) =
      U.card * (2*A.val w.κ/N P + 2*error (Fintype.card V)) by rw [sum_const,nsmul_eq_mul]).le
  refine sum_le_sum fun y hy => ?_
  have hz := A.edge w hx hx' (fun he => hu (he.symm ▸ hy))
  have hpos := (A.push x y).pos w.ρ
  change (N P-(A.seen.card:ℝ)-1)*(A.push x y).val w.ρ ≤ A.val w.ρ at hz
  have hb : (A.push x y).val w.ρ ≤ 2*A.val w.κ/N P + error (Fintype.card V) := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hn']
    have he := mul_le_mul_of_nonneg_right hn (show 0 ≤ error (Fintype.card V) from (Real.exp_pos _).le)
    linarith only [hz,mul_le_mul_of_nonneg_right hn hpos,hh,he,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.seen.card)
        (show 0 ≤ error (Fintype.card V) from (Real.exp_pos _).le)]
  linarith only [hb,(abs_le.mp (A.push_close w hA x y)).2]

theorem move (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hA : A.seen.card+2 ≤ width (Fintype.card V))
    (hn : 2*((A.seen.card:ℝ)+1) ≤ N P) :
    |N P * (A.val w.κ - (A.push x x).val w.κ) - w.d*A.val w.κ| ≤
      A.seen.card*A.val w.κ + 3*N P*error (Fintype.card V) := by
  obtain ⟨hd,hlo,_⟩ := speed w
  obtain ⟨h₁,h₂⟩ := abs_le.mp (A.close w (by omega))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (A.push_close w hA x x)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (A.diag_cost w hx hx')
  have he : 0 ≤ error (Fintype.card V) := (Real.exp_pos _).le
  have hx1 : 0 ≤ N P - w.d := sub_nonneg.mpr hlo
  have hx2 : 0 ≤ N P := hd.le.trans hlo
  apply abs_le.mpr
  constructor <;> linarith only [h₅,h₆,mul_le_mul_of_nonneg_left h₁ hx1,
    mul_le_mul_of_nonneg_left h₂ hx1,mul_le_mul_of_nonneg_left h₃ hx2,
    mul_le_mul_of_nonneg_left h₄ hx2,mul_le_mul_of_nonneg_left h₁
      (Nat.cast_nonneg (α:=ℝ) A.seen.card), mul_le_mul_of_nonneg_right hn he,mul_nonneg hd.le he,he]

theorem pass (A : Trace V) (w : Witness S R P) {x : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen)
    (U : Finset V) (hu : x ∈ U) (hsub : U ⊆ outside P)
    {L u : ℝ} (hL : 10^16 ≤ L) (he : L = Real.log (Fintype.card V))
    (hn : 100*L ≤ N P) (hscale : u*N P = 100*L)
    (ha : (A.seen.card:ℝ) ≤ 4*L) (hU : (U.card:ℝ) ≤ 2*L) :
    let e := error (Fintype.card V)
    let Z := A.val w.κ
    |scale w*A.off w x (outside P \ U) - Z| ≤ u*Z + 20*N P*e ∧
    ∀ Y : Finset V, x ∉ Y → (Y.card:ℝ) ≤ 2*L → scale w*A.off w x Y ≤ u*Z + 20*N P*e := by
  intro e Z
  have hnn : 0 < N P := by linarith only [hL,hn]
  have hl : 0 < L := by linarith only [hL]
  have he' : 0 ≤ e := (Real.exp_pos _).le
  have hz : 0 ≤ Z := A.pos _
  have hne : 0 ≤ N P*e := mul_nonneg hnn.le he'
  obtain ⟨hd,_,_,hs,hs'⟩ := speed w
  have hw : A.seen.card+2 ≤ width (Fintype.card V) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Nat.cast_add,Nat.cast_ofNat,← he]
    linarith only [ha,hL]
  have hn' : 2*((A.seen.card:ℝ)+1) ≤ N P := by linarith only [hn,ha,hL]
  have hp : 0 ≤ scale w := zero_le_one.trans hs
  have hu' : 0 ≤ u := (pos_of_mul_pos_left (show 0 < u*N P by linarith only [hscale,hl]) hnn.le).le
  have hb (Y : Finset V) (hy : x ∉ Y) (hy' : (Y.card:ℝ) ≤ 2*L) :
      scale w*A.off w x Y ≤ u*Z/2 + 10*N P*e := by
    have h0 := A.small_set w hx hx' hw hn' Y hy
    have h : scale w*A.off w x Y ≤ 2*(2*L*(2*Z/N P + 2*e)) :=
      mul_le_mul hs' (h0.trans (mul_le_mul_of_nonneg_right hy' (by positivity)))
        (sum_nonneg fun _ _ => (A.push x _).pos _) (by norm_num)
    have h1 : 2*L*(2*Z/N P) ≤ u*Z/4 := by
      rw [← mul_div_assoc,div_le_iff₀ hnn]
      linarith only [congrArg (fun z => z*Z) hscale,mul_nonneg hl.le hz]
    linarith only [h,h1,mul_le_mul_of_nonneg_right hn he',hne]
  refine ⟨?_,fun Y hy hy' => (hb Y hy hy').trans
    (by linarith only [hne,mul_nonneg hu' hz])⟩
  have hm := A.move w hx hx' hw hn'
  have hscl : scale w = N P / w.d := rfl
  let b := (A.push x x).val w.κ
  have h₁ : |scale w*(Z-b)-Z| ≤ u*Z/2+10*N P*e := by
    apply (mul_le_mul_iff_left₀ hnn).mp
    have hh : (scale w*(Z-b)-Z)*N P = scale w*(N P*(Z-b)-w.d*Z) := by
      rw [hscl]; field_simp
    rw [← show ∀ t, |t * N P| = |t| * N P from fun t => by rw [abs_mul,abs_of_pos hnn],
      hh,abs_mul,abs_of_nonneg hp]
    have hh' := (mul_le_mul hs' hm (abs_nonneg _) (by norm_num))
    change scale w * |N P*(Z-b)-w.d*Z| ≤ 2*((A.seen.card:ℝ)*Z+3*N P*e) at hh'
    refine hh'.trans ?_
    have ha' := congrArg (fun t => t*Z) hscale
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hL,hn] : 1 ≤ N P) hne
    linarith only [ha',h2,mul_le_mul_of_nonneg_right ha hz,mul_nonneg hl.le hz,hne]
  have h₂ := hb (U.erase x) (notMem_erase _ _) ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans hU)
  have hsum : A.off w x (outside P \ U) + (A.off w x (U.erase x)+b) = Z := by
    unfold off
    rw [sum_erase_add _ _ hu,sum_sdiff hsub]
    exact A.outside_sum w.κ (fun g hg => (w.fixed g hg).1) hx
  have h₃ := congrArg (scale w * ·) hsum
  have h₄ : 0 ≤ A.off w x (U.erase x) := sum_nonneg fun y _ => (A.push x y).pos _
  apply abs_le.mpr
  constructor <;> linarith only [h₃,h₂,(abs_le.mp h₁).1,(abs_le.mp h₁).2,mul_nonneg hp h₄,
    mul_nonneg hu' hz,hne]

end Trace
end
end Hexagon.Route

end

-- HexLastBoard.lean
section

/-! # Selecting a single board of short words -/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree Complement Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

def letters (b : Board V) := (univ : Finset Colour).toList.map b

theorem palette_length {α : Type} {n : ℕ} (b : Bool × Fin n → α) :
    ((univ : Finset (Bool × Fin n)).toList.map b).length = 2*n := by
  rw [List.length_map,length_toList,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]

omit [Fintype V] [DecidableEq V] in
theorem length (b : Board V) : (letters b).length = 100000 := palette_length b

omit [Fintype V] [DecidableEq V] in
theorem mem_letters (b : Board V) (k : Colour) : b k ∈ letters b :=
  List.mem_map.mpr ⟨k,mem_toList.mpr (mem_univ _),rfl⟩

def wt (p : Prob V) (b : Board V) := ∏ k, p.w (b k)

theorem wt_start (p : Prob V) (x : V) (b : Board V) :
    dens p (start x) (start x) b = wt p b := by
  simp [dens,start,cell,Trace.both,Trace.nil,wt]

theorem weight_one (p : Prob V) : ∑ b, wt p b = 1 := by
  have he := Fintype.prod_sum (κ:=fun _ : Colour => Perm V) (fun _ => p.w)
  simpa only [wt,p.total,prod_const_one] using he.symm

theorem wt_nn (p : Prob V) (b : Board V) : 0 ≤ wt p b :=
  prod_nonneg (fun _ _ => p.nonneg _)

theorem permitted (w : Witness S R P) (b : Board V) (hb : 0 < wt w.κ b) :
    ∀ g ∈ letters b, g ∈ WordBall.ball S (4*R) ∧ ∀ j, g (P j) = P j := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  have h : w.κ.w (b k) ≠ 0 :=
    fun he => hb.ne' (prod_eq_zero (mem_univ k) he)
  exact ⟨w.supported _ h,(w.fixed _ h).1⟩

theorem reached (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V)
    (hx : B.x ∈ X) (y : V) (hy : row X a b r B y ≠ 0) :
    y ∈ X ∧ (orbits (letters b)).r B.x y := by
  induction r generalizing B with
  | zero =>
    have he : B.x = y := by
      by_contra h
      simp [row,travel,h] at hy
    rw [← he]
    exact ⟨hx,(orbits (letters b)).refl B.x⟩
  | succ r ih =>
    rw [row,travel] at hy
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hy).2
    obtain ⟨z,hz,hz'⟩ := exists_ne_zero_of_sum_ne_zero hj
    split at hz'
    · rename_i he
      obtain ⟨h₁,h₂⟩ := ih (B.next j z) (mem_sdiff.mp hz).1 hz'
      have h := gen_rel (mem_letters b (B.phase,j)) B.x
      rw [he] at h
      exact ⟨h₁,(orbits (letters b)).trans h h₂⟩
    exact False.elim (hz' rfl)

theorem pick {ι : Type} [Fintype ι] (p F : ι → ℝ) (M : ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hu : ∑ i, p i * F i ≤ M) :
    ∃ i, 0 < p i ∧ F i ≤ M := by
  by_contra! hf
  have hp : ∑ b, p b * M < ∑ b, p b * F b := by
    obtain ⟨b,hb',hb⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
    have he := (hn b).lt_of_ne hb.symm
    refine sum_lt_sum ?_ ⟨b,hb',mul_lt_mul_of_pos_left (hf b he) he⟩
    intro z _
    rcases (hn z).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hf z hz).le hz.le
  rw [← sum_mul,ht,one_mul] at hp
  exact hp.not_ge hu

theorem choose (w : Witness S R P) (a B : ℝ) (r : ℕ) (hb : 0 < B)
    (hsize : 4*((outside P).card:ℝ) ≤ Real.log (Fintype.card V)^2*B)
    (h : ∀ x ∈ outside P,
      ∑ b : Board V, wt w.κ b * score B (row (outside P) a b r (start x)) ≤ 1/200) :
    Last.ShortOrbits S R P := by
  let p (b : Board V) x := row (outside P) a b r (start x)
  let F (b : Board V) := ∑ x ∈ outside P, score B (p b x)
  let M := ((outside P).card:ℝ)/200
  have hu : ∑ b, wt w.κ b * F b ≤ M := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    unfold M
    ring
  obtain ⟨b,hb',hf⟩ := pick (wt w.κ) F M (wt_nn w.κ) (weight_one w.κ) hu
  obtain ⟨k,hk,t,Y,hy,hh⟩ := extract (outside P) (orbits (letters b)) B _ hb hsize (p b)
    (fun x hx => reached (outside P) a b r (start x) hx) hf
  rw [← Fintype.card_coe,Complement.card] at hy
  exact ⟨k,hk,letters b,length b,permitted w b hb',t,Y,hy,hh⟩

end
end Hexagon.Route.Path

end

-- HexLastDegrees.lean
section

/-! # The two possible recursive calls

A large first child pays directly for the last range. If the first
child is small, the middle range can afford another call. -/
namespace Hexagon.Induct
open Real Equiv WordBall Diameter Sixteen Middle
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {H C c : ℝ}

def finalCost (c : ℝ) := Last.cost (Last.coefficient c)

theorem finalCost_large (hc : 0 < c) : 400 ≤ finalCost c := by
  have h := Last.coefficient_pos hc
  unfold finalCost Last.cost
  linarith only [show 0 < (2+Last.coefficient c)/Last.coefficient c by positivity]

theorem first_end (h : Frame S) (hw : 1 ≤ W)
    (hH : 10^30 ≤ H) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (hr : Sixteen.Ready S W (base (Fintype.card V))) (hC : 0 ≤ C) (ih : Recurse V H C)
    (hstop : 4*(mark (Fintype.card V):ℝ) ≤ exponent S W ∨
      Child S W H (19*log (log (Fintype.card V)))) :
    let n := Fintype.card V
    ∃ X : ℕ, W ≤ X ∧ log X ≤ log W + (10^28+9999/10000*C)*log n*gain n ∧
      (Small S X ∨ (Middle.target n ≤ exponent S X ∧ Sixteen.Ready S X (mark n))) := by
  intro n
  have hl : 0 < log n := h.pos
  have hg : 1 ≤ gain n := gain_large h.large
  have hpos := zero_le_one.trans hg
  have hf := mul_le_mul_of_nonneg_left hg hl.le
  have hc : 0 ≤ C*log n*gain n := by positivity
  have hex : ∃ U : ℕ, W ≤ U ∧ 4*(mark n:ℝ) ≤ exponent S U ∧
      ((log U ≤ log W + log n + (2/10000)*C*log n*gain n) ∨
       (log U ≤ log W + log n + (999/1000)*C*log n*gain n ∧
         Middle.target n ≤ exponent S U)) := by
    rcases hstop with ht|hchild
    · exact ⟨W,le_rfl,ht,Or.inl (by linarith only [hl,hc])⟩
    · exact first_child h hw hC hchild ih
  obtain ⟨U,hU,ht,hu⟩ := hex
  obtain ⟨_,hb,hn,_⟩ := mark_bounds h
  obtain ⟨R,hR,hrc,he⟩ := up_to_mark h (hw.trans hU) ht (hr.mono hU le_rfl (hb.trans hn))
  have hWR := hU.trans hR
  change log R ≤ log U + 10^26*log n at hrc
  have hlog : log R ≤ log W + (10^28+9999/10000*C)*log n*gain n := by
    rcases hu with ha|⟨ha,_⟩ <;> linarith only [ha,hrc,hc,hf,hl]
  rcases he with hs | hready
  · exact ⟨R,hWR,hlog,Or.inl hs⟩
  rcases hu with ha|⟨_,ht'⟩
  swap
  · exact ⟨R,hWR,hlog,Or.inr ⟨ht'.trans (exp_mono S h.large hR),hready⟩⟩
  obtain ⟨X,hx,hcost,hx'⟩ := middle_end h (hw.trans hWR) hH
    (hT.trans (exp_mono S h.large hWR)) hready hC ih
  change log X ≤ log R + (10^27+999/1000*C)*log n*gain n at hcost
  exact ⟨X,hWR.trans hx,by linarith only [ha,hrc,hcost,hc,hf,hl],
    hx'.imp_right fun hh => ⟨hh,hready.mono hx le_rfl hn⟩⟩

theorem after_first (h : Frame S) (hw : 1 ≤ W)
    (hH : 10^30 ≤ H) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (hr : Sixteen.Ready S W (base (Fintype.card V))) (hC : 0 ≤ C) (ih : Recurse V H C)
    (hc : 0 < c) (p : Prefix c)
    (hstop : Small S W ∨ 4*(mark (Fintype.card V):ℝ) ≤ exponent S W ∨
      Child S W H (19*log (log (Fintype.card V)))) :
    Covers S (reach (Fintype.card V) W (10^28+9999/10000*C+finalCost c)) := by
  rcases hstop with hs | ht
  · exact h.small hw hs (by linarith only [hC,finalCost_large hc])
  obtain ⟨R,hR,hlog,he⟩ := first_end h hw hH hT hr hC ih ht
  refine h.cost hw hR hlog (le_refl _) ?_
  rcases he with hs|⟨ht,ha⟩
  · exact h.small (hw.trans hR) hs (finalCost_large hc)
  · exact finish h (hw.trans hR) hc ht ha p

end
end Hexagon.Induct

end

-- HexLastInduct.lean
section

/-! # Reducing the volume theorem to the initial, first and last estimates

The induction hypothesis takes a general symmetric generating set of
a nine-transitive action. Neither the size nor the group closure of
the alphabets on the smaller sets is used. -/
namespace Hexagon.Induct
open Real Equiv WordBall Diameter Sixteen

variable {H A B C c : ℝ}

theorem step (hH : 10^30 ≤ H) (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (init : Initial H A) (first : First H B) (p : Prefix c)
    (hC : 0 ≤ C) (hcost : A+B+10^28+finalCost c ≤ C/10000)
    {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (h : Frame S) (ih : Recurse V H C) {R : ℕ} (hr : 1 ≤ R)
    (ht : H*log (Fintype.card V) ≤ exponent S R) :
    Covers S (reach (Fintype.card V) R C) := by
  let n := Fintype.card V
  have hl : 0 < log n := h.pos
  have hg : 1 ≤ gain n := gain_large h.large
  obtain ⟨W,hw,h₁,hstart⟩ := init S h R hr ht
  change log W ≤ log R + A*log n at h₁
  have hW := hr.trans hw
  rcases hstart with hs|hs
  · have hlog : log W ≤ log R + A*log n*gain n := h₁.trans
      (add_le_add_right (le_mul_of_one_le_right (by positivity) hg) _)
    exact h.cost hr hw hlog (by linarith only [hcost,finalCost_large hc,hb,hC] : A+400 ≤ C)
      (h.small hW hs le_rfl)
  obtain ⟨U,hU,h₂,hstop⟩ := first S h W hW (ht.trans (exp_mono S h.large hw)) hs
  change log U ≤ log W + B*log n at h₂
  have hlog : log U ≤ log R + (A+B)*log n*gain n := by
    linarith only [h₁,h₂,le_mul_of_one_le_right
      (show 0 ≤ (A+B)*log n by positivity) hg]
  have hbound : A+B+(10^28+9999/10000*C+finalCost c) ≤ C := by
    linarith only [hcost]
  have hd := (start_degree n h.large h.logs).2.1
  exact h.cost hr (hw.trans hU) hlog hbound
    (after_first h (hW.trans hU) hH (ht.trans (exp_mono S h.large (hw.trans hU)))
      (hs.mono hU le_rfl hd) hC ih hc p hstop)

theorem all_degrees (hH : exp (exp 100000) ≤ H) (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (init : Initial H A) (first : First H B) (p : Prefix c)
    (hC : 0 ≤ C) (hcost : A+B+10^28+finalCost c ≤ C/10000) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Fintype.card V = n → (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ n → ∀ R : ℕ, 1 ≤ R →
        H*log n ≤ exponent S R → Covers S (reach n R C) := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro V _ _ S he hs h9 hn R hr ht
  subst n
  obtain ⟨hL,ha',hH',_,_⟩ := start_size _ H _ hn hH ht (exp_upper S R hn)
  have hbig : 10^16 ≤ Fintype.card V := by
    have hm : (10:ℝ)^16 ≤ exp 100000 := calc
      _ ≤ (1000:ℝ)^10 := by norm_num
      _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
        (le_trans (by norm_num) (add_one_le_exp 10000)) _
      _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    have hlog := (le_log_iff_exp_le (by linarith only [hL] : 0 < log (Fintype.card V))).mp ha'
    have hp : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    exact_mod_cast (hm.trans hlog).trans ((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one))
  refine step hH' hc ha hb init first p hC hcost ⟨hs,h9,hbig,hL,ha'⟩ ?_ hr ht
  intro Y P hy hlt hP hy' ht'
  have hh := ih Y.card hlt P (Fintype.card_coe Y) hP hy' hy 1 le_rfl ht'
  simpa only [reach,Nat.cast_one,one_mul] using hh

theorem volume (hH : exp (exp 100000) ≤ H) (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (init : Initial H A) (first : First H B) (p : Prefix c) :
    Volume H (10000*(A+B+10^28+finalCost c)) 0 := by
  let C := 10000*(A+B+10^28+finalCost c)
  have hC : 0 ≤ C := by unfold C; linarith only [ha,hb,finalCost_large hc]
  have hcost : A+B+10^28+finalCost c ≤ C/10000 := by unfold C; linarith
  intro V _ _ S n _ h R hr ht
  exact all_degrees hH hc ha hb init first p hC hcost n S rfl h.symm h.nine
    (le_trans (by decide) h.degree) R hr ht

end Hexagon.Induct

end

-- HexLastShort.lean
section

/-! # Constant-cost growth from a mean error estimate

The old tuple length with floor parameter L^20 is used only for its
size. A single short-word count handles the larger fixed-point cap.
-/
namespace Hexagon.Early
open Real Induct Equiv Finset WordBall BoundaryDecay LowDegree Sixteen
noncomputable section

private lemma lengths {t U : ℕ} {L : ℝ} (h : (4*(t+1):ℝ) ≤ L^12) :
    4*U ≤ ⌊(U:ℝ)*L^12⌋₊ ∧ 2*(2*U*t) ≤ ⌊(U:ℝ)*L^12⌋₊ := by
  have hh : 4*U*(t+1) ≤ ⌊(U:ℝ)*L^12⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg U))
  rw [Nat.mul_add,Nat.mul_one] at hh
  rw [show 2*(2*U*t) = 4*U*t by ring]
  omega


theorem room (n : ℕ) (hL : 100000000 ≤ log n) (ha : 100000 ≤ log (log n)) :
    let L := log n
    let t := ⌊L/2000⌋₊
    cap L < (2:ℝ)^t ∧ ((2:ℝ)^t)^2 * cap L < n := by
  intro L t
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le (two_le n hL))
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hsm := logs_small hl ha
  have hl2 : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hu2 : log (2:ℝ) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hlo : L/2000 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hup : (t:ℝ) ≤ L/2000 := Nat.floor_le (by positivity)
  unfold cap
  constructor
  · rw [← lt_log_iff_exp_lt (by positivity), log_pow]
    linarith only [mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg t),hL,hlo,hsm]
  rw [← log_lt_log_iff (by positivity) hn,log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,Nat.cast_ofNat]
  change 2 * ((t:ℝ)*log 2)+(log L)^2 < L
  linarith only [mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg t),hL,hup,hsm]

def cutoff (T L : ℝ) := ⌊T-1⌋₊ - ⌈10000*log (L^20)⌉₊ - 2

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}

theorem growth (h : Frame S) (hb : 10^30*log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ 5*log (Fintype.card V)^4) (hf : Few S W)
    (p : Law.Prob V) (hp : p.Supported S (4*W))
    (he : Ten.meanTV p (cutoff (exponent S W) (log (Fintype.card V))) ≤ 1/16) :
    let L := log (Fintype.card V)
    let T := exponent S W
    T*L + 1/10^8*T*log L ≤ log (ball S (10*(4*W))).card := by
  intro L T
  let n := Fintype.card V
  let j := cutoff T L
  let t := ⌊L/2000⌋₊
  have hL : 100000000 ≤ L := h.large
  have hn := two_le n hL
  obtain ⟨_,_,_,_,_,hl,hu,hnum⟩ := first_sizes n T (L^20) hL hb ht le_rfl (floor_cap _ hL)
  obtain ⟨htj,ht',hN,_,_,hR,_⟩ := Twelve.sizes _ j hn hL hl hu
  obtain ⟨hlo,hhi⟩ := room n hL h.logs
  have hj : j ≤ n := by
    refine Nat.cast_le (α:=ℝ) |>.mp (le_trans ?_ (exp_upper S W h.nine_le))
    have hj' : j ≤ ⌊T-1⌋₊ := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    change 10^30*L ≤ T at hb
    exact (Nat.cast_le.mpr hj').trans
      ((Nat.floor_le (by linarith only [hb,hL] : 0 ≤ T-1)).trans (by linarith only))
  have hy : ∃ x : Tuple V j, Ten.dist p x < 1/2 := by
    by_contra! hh
    have hz := Ten.av_mono hh
    have hc : (Fintype.card (Tuple V j):ℝ) ≠ 0 := by
      rw [label_card]
      exact (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)).ne'
    change Ten.av (fun _ : Tuple V j => 1/2) ≤ Ten.meanTV p j at hz
    have hh' := hz.trans he
    rw [Ten.av, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc] at hh'
    norm_num at hh'
  obtain ⟨x,hx⟩ := hy
  have hrad : 2*(2*(4*W)*t) ≤ rad W L 32 := by
    refine (lengths (U:=4*W) hR).2.trans ?_
    have hw : 4*W ≤ rad W L 20 := by
      simpa only [rad,pow_zero,mul_one] using
        rad_factor W hL (by decide : 4 ≤ 100000000) (by decide : 0 < 20)
    exact (Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
      (by positivity : 0 ≤ L^12))).trans (rad_floor W 20 hL)
  obtain ⟨C,hC,hc,hB⟩ := Seed.code h.symm x (Eleven.many_images hp x hx) t ht' htj
    (fun g hg => hf g (ball_mono hrad hg)) (exp_pos _).le hlo hhi
  exact (hnum rfl).trans (Twelve.conclusion _ _ C _ hn hL hl hu hC hc hB)

end
end Hexagon.Early

end

-- HexLastSweep.lean
section

/-! # Improving either the retained law or the volume in the first range -/
namespace Hexagon.Early
open Induct Real Equiv WordBall Sixteen LowDegree BoundaryDecay
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W D : ℕ} {H : ℝ}

def Fast : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W D : ℕ),
    let L := log (Fintype.card V)
    let T := exponent S W
    Frame S → 1 ≤ W → 10^30*L ≤ T → T ≤ 5*L^4 →
    D ≤ Fintype.card V → (T-D)*L ≤ T*(log L)^2 → Sixteen.Ready S W D →
    NoSmall S W → Few S W →
    T*L + 1/10^8*T*log L ≤ log (ball S (10*(4*W))).card

def Good (S : Finset (Perm V)) (W D : ℕ) : Prop :=
  let n := Fintype.card V
  base n ≤ D ∧ (D:ℝ) ≤ 5*log n^4 ∧ Sixteen.Ready S W D

def Done (S : Finset (Perm V)) (H : ℝ) (W : ℕ) : Prop :=
  let n := Fintype.card V
  Small S (2*W) ∨ 4*(mark n : ℝ) ≤ exponent S W ∨ Child S W H (19*log (log n))

def Action (S : Finset (Perm V)) (H : ℝ) (W D : ℕ) : Prop :=
  let L := log (Fintype.card V)
  (∃ U : ℕ, W ≤ U ∧ log U ≤ log W + 200*log L ∧ Done S H U) ∨
    ∃ (U e : ℕ) (b : ℝ), W < U ∧ b ≤ log L ∧ log U ≤ log W + 200*b ∧ Good S U e ∧
      (1/10^22)*(b*log L) ≤
        (log (exponent S U)+log e-(log (exponent S W)+log D))*L

theorem improve (fast : Fast) (h : Frame S) (hw : 1 ≤ W)
    (hH : 10^30 ≤ H) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (hg : Good S W D) (hn : ¬ Done S H W) : Action S H W D := by
  let n := Fintype.card V
  let L := log n
  let T := exponent S W
  let U := rad W L 100
  let J := ⌊(1-eta)*T⌋₊
  have hL : 100000000 ≤ L := h.large
  have ha : 100000 ≤ log L := h.logs
  have hl : 0 < L := h.pos
  have hnp : 1 ≤ (n:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 9).trans h.nine_le)
  have hb : 10^30*L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  have hp : 0 < T := by linarith only [hb,hl]
  obtain ⟨hbd,hdu,hr⟩ := hg
  obtain ⟨hm,htn,_⟩ := threshold n hL
  have ht : T ≤ 5*L^4 :=
    (le_of_not_ge (fun hh => hn (Or.inr (Or.inl hh)))).trans hm
  have hdn : D ≤ n := Nat.cast_le.mp (((hdu.trans htn).trans
    (rpow_le_rpow_of_exponent_le hnp (by norm_num : (1:ℝ)/10000 ≤ 1))).trans_eq (rpow_one _))
  have hd : (100/alpha)*log (Fintype.card V) ≤ D :=
    (show (100/alpha)*log n ≤ (base n:ℝ) from Nat.le_ceil _).trans (Nat.cast_le.mpr hbd)
  have hd0 : 0 < (D:ℝ) := hl.trans_le ((mark_bounds h).1.trans (Nat.cast_le.mpr hbd))
  have hWU : W < U := by have := two_rad W hL (by decide : 0 < 100); unfold U; omega
  have hlogU : log U ≤ log W + 200*log L := rad_cost _ _ _ hw (by decide) hL
  by_cases hsmall : Small S (2*U)
  · exact Or.inl ⟨U,hWU.le,hlogU,Or.inl hsmall⟩
  have hno : NoSmall S U := by
    intro g hg hne
    by_contra! hle
    apply hsmall
    refine ⟨g,hg,hne,?_⟩
    rwa [show g.support = Finset.univ.filter (fun x => g x ≠ x) by ext; simp]
  have hns := narrow hno hWU.le
  by_cases hfast : Few S W ∧ (T-D)*L ≤ T*(log L)^2
  · have hv := fast S W D h hw hb ht hdn hfast.2 hr hns hfast.1
    let X := 10*(4*W)
    have hx : W < X := by unfold X; omega
    have hcost : log X ≤ log W + 200*(1:ℝ) := by
      have hx' := log_le_log (Nat.cast_pos.mpr (hw.trans hx.le) : 0 < (X:ℝ))
        (Nat.cast_le.mpr (show X ≤ 4000000*W by unfold X; omega))
      linarith only [hx',constant_cost W hw]
    refine Or.inr ⟨X,D,1,hx,by linarith only [ha],hcost,
      ⟨hbd,hdu,hr.mono hx.le le_rfl hdn⟩,?_⟩
    rw [add_sub_add_right_eq_sub,one_mul]
    refine log_gap hl hp (by linarith only [ha]) (by linarith only [log_le_sub_one_of_pos hl]) ?_
    change T*L + _ ≤ log (ball S X).card/L*L
    rw [div_mul_cancel₀ _ hl.ne']
    change T*L + _ ≤ log (ball S X).card at hv
    refine le_trans ?_ hv
    linarith only [mul_nonneg hp.le (by linarith only [ha] : 0 ≤ log L)]
  have by_degree (e : ℕ) (he : D ≤ e) (het : (e:ℝ) ≤ T) (her : Sixteen.Ready S U e)
      (hin : 1/10^22*(log L)^2 ≤ (log e-log D)*L) : Action S H W D := by
    refine Or.inr ⟨U,e,log L,hWU,le_rfl,hlogU,⟨hbd.trans he,het.trans ht,her⟩,?_⟩
    have hm' := mul_le_mul_of_nonneg_right
      (log_le_log hp (exp_mono S hL hWU.le)) hl.le
    change (1/10^22)*(log L*log L) ≤ (log (exponent S U)+log e-(log T+log D))*L
    linarith only [hm',hin]
  have hJ : (J:ℝ) ≤ (1-eta)*T := Nat.floor_le (mul_nonneg (by norm_num [eta]) hp.le)
  have hJT := hJ.trans (mul_le_of_le_one_left hp.le (by norm_num [eta]))
  have hcap := (hJT.trans (ht.trans htn)).trans
    (rpow_le_rpow_of_exponent_le hnp (by norm_num : (1:ℝ)/10000 ≤ 1/1000))
  rcases extend_law h.symm hns hL hd hdn hJ hcap hr with ⟨e,he,hej,hgap,her⟩ | ⟨hfull,_⟩
  · have he' := (Nat.cast_le.mpr hej).trans hJT
    have hen := Nat.cast_le.mp (he'.trans (exp_upper S W h.nine_le))
    exact by_degree e he.le he' (her.mono (rad_mono W hL (by decide : 10 ≤ 100)) le_rfl hen)
      (by linarith only [mul_le_mul_of_nonneg_right hgap hl.le,logs_le hl ha])
  by_cases hcf : Few S W
  swap
  · rcases tall h hH hT ht hno hfull hcf with hh|hc
    · exact Or.inr ⟨U,D,log L,hWU,le_rfl,hlogU,⟨hbd,hdu,hr.mono hWU.le le_rfl hdn⟩,by
        rw [add_sub_add_right_eq_sub]; exact hh⟩
    · exact Or.inl ⟨_,rad_base W _ hL,rad_cost W _ _ hw (by decide) hL,Or.inr (Or.inr hc)⟩
  have hfar : T*(log L)^2 ≤ (T-D)*L := le_of_not_ge (fun he => hfast ⟨hcf,he⟩)
  let k := ⌊T-1⌋₊ - ⌈10000*log (cap L)⌉₊
  have hkt : (k:ℝ) ≤ T :=
    (Nat.cast_le.mpr (show k ≤ ⌊T-1⌋₊ from Nat.sub_le _ _)).trans
      ((Nat.floor_le (by linarith only [hb,hL] : 0 ≤ T-1)).trans (by linarith only))
  obtain ⟨hF,hf⟩ := cap_bounds n (zero_lt_one.trans_le hnp) hl ha
  obtain ⟨_,_,_,hloss,_⟩ := first_sizes n T _ hL hb ht hF hf
  change (T-(k:ℝ))*L ≤ 1/10^8*k*log (exp ((log L)^2)) at hloss
  rw [log_exp] at hloss
  have hdt : (D:ℝ) ≤ T := by
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hfar,mul_nonneg hp.le (sq_nonneg (log L))]
  have hinc : D*L + 1/10^10*D*((log L)^2) ≤ k*L := by
    linarith only [hloss,hfar,mul_le_mul_of_nonneg_right hdt (sq_nonneg (log L)),
      mul_le_mul_of_nonneg_right hkt (sq_nonneg (log L)),mul_nonneg hp.le (sq_nonneg (log L))]
  have hdk : D ≤ k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hinc,mul_nonneg hd0.le (sq_nonneg (log L))]
  obtain ⟨σ,hσ,hi,hmix⟩ := hfull
  have hk := approximate h.symm hns hL (by change 100000*L ≤ T; linarith only [hb,hl]) ht
    rfl hF hf (fun g hg => hcf g (ball_mono (two_rad W hL (by decide : 0 < 32)) hg)) hσ hi hmix
  exact by_degree k hdk hkt hk (log_gap hl hd0 (sq_nonneg _) (logs_le hl ha) hinc)

end
end Hexagon.Early

end

-- HexLastWalk.lean
section

/-! # Branching estimates for every exposed pair of paths -/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

def factor (w : Witness S R P) : ℝ := scale w / 50000

theorem factor_nn (w : Witness S R P) : 0 ≤ factor w :=
  div_nonneg (zero_le_one.trans (speed w).2.2.2.1) (by norm_num)

def active (c : Costs (Fintype.card V) (N P)) (B : Path V) :=
  B.Ok (outside P) (2*c.L)

def penalty (x : V) (U : Finset V) : ℝ := if x ∈ U then 2/50000 else 0

theorem cell_bound (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B) (j : Shade)
    (Y : Finset V) (hy : B.x ∉ Y) (hy' : (Y.card:ℝ) ≤ 2*c.L) :
    let Z := mass w.κ A B
    let E := 20*N P*error (Fintype.card V)
    let F := fun y => mass w.κ A (B.next j y)
    let tot := scale w * ∑ y ∈ outside P \ B.used, F y
    let hit := scale w * ∑ y ∈ Y, F y
    tot ≤ 2*Z ∧ hit ≤ 2*Z ∧ (B.x ∉ (A.seen (B.phase,j)).seen →
      |tot-Z| ≤ c.u*Z + E ∧ hit ≤ c.u*Z + E) := by
  intro Z E F tot hit
  let T := A.cell B (B.phase,j)
  obtain ⟨a,ha0,ha1,hz,hnext⟩ := mass_next w.κ A B j
  have he (D : Finset V) : scale w * ∑ y ∈ D, F y = a*(scale w*T.off w B.x D) := by
    have hh (y) : F y = a*((T.push B.x y).val w.κ) := hnext y
    simp only [hh,Trace.off,← mul_sum,mul_left_comm (scale w) a]
  have ht (D : Finset V) : scale w * ∑ y ∈ D, F y ≤ 2*Z := by
    have hle : T.off w B.x D ≤ T.val w.κ :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => (T.push _ _).pos _)).trans_eq
        (T.sum_out _ _)
    rw [he,show Z = a*T.val w.κ from hz,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (speed w).2.2.2.2 hle
      (sum_nonneg (fun _ _ => (T.push _ _).pos _)) (by norm_num)) ha0
  refine ⟨ht _,ht _,fun hfresh => ?_⟩
  have hcard : (T.seen.card:ℝ) ≤ 4*c.L := by
    have h := (card_union_le (A.seen (B.phase,j)).seen (B.seen (B.phase,j)).seen).trans
      (Nat.add_le_add (card_le_card (ha.small _)) (card_le_card (hb.small _)))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_add]
    linarith only [ha.len,hb.len]
  have hx : B.x ∉ T.seen := fun hh => (mem_union.mp hh).elim hfresh (hb.fresh j)
  obtain ⟨h₁,h₂⟩ := T.pass w (hb.sub hb.mem) hx B.used hb.mem hb.sub
    c.large c.log_eq c.size c.scaled hcard hb.len
  have he0 : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num)
    ((speed w).1.le.trans (speed w).2.1)) (Real.exp_pos _).le
  have h₃ := mul_le_of_le_one_left he0 ha1
  unfold tot hit
  rw [he,he,show Z = a*T.val w.κ from hz,← mul_sub,abs_mul,abs_of_nonneg ha0]
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ ha0).trans ?_
    change a*(c.u*T.val w.κ+E) ≤ _
    linarith only [h₃]
  · refine (mul_le_mul_of_nonneg_left (h₂ Y hy hy') ha0).trans ?_
    change a*(c.u*T.val w.κ+E) ≤ _
    linarith only [h₃]

theorem with_toll (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (D : Finset V) (hd : D ⊆ outside P) (r : ℕ) :
    let E := 20*N P*error (Fintype.card V)
    let t := c.toll
    let a := scale w
    E + a*t r * D.card ≤ c.u*t (r+1) := by
  intro E t a
  have hn : (D.card:ℝ) ≤ N P := Nat.cast_le.mpr (card_le_card hd)
  have hle : a*t r*D.card ≤ 2*(t r)*N P :=
    mul_le_mul (mul_le_mul_of_nonneg_right (speed w).2.2.2.2 (c.toll_nn r))
      hn (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (c.toll_nn _))
  have h := c.fine r
  change E + 2*N P*t r ≤ c.u*t (r+1) at h
  linarith only [h,hle]

theorem aggregate (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B)
    (U : Finset V) (hu : ∀ k, (A.seen k).seen ⊆ U)
    (r : ℕ) (Y : Finset V) (hy : Y ⊆ outside P) (hy' : B.x ∉ Y)
    (b : ℝ) (hc : (b = 0 ∧ (Y.card:ℝ) ≤ 2*c.L) ∨
      (b = 1 ∧ Y = outside P \ B.used)) :
    let Z := mass w.κ A B
    let t := c.toll
    let F := fun j y => mass w.κ A (B.next j y)
    factor w * (∑ j : Shade, ∑ y ∈ Y, (F j y + t r)) ≤
      (b+c.u+penalty B.x U)*(Z+t (r+1)) := by
  intro Z t F
  let E := 20*N P*error (Fintype.card V)
  let M := Z+t (r+1)
  have hz : 0 ≤ Z := mass_nn _ _ _
  have ht : 0 ≤ t (r+1) := c.toll_nn _
  have hm : 0 ≤ M := add_nonneg hz ht
  have h0 : 0 ≤ b := by rcases hc with h|h <;> linarith only [h.1]
  have he0 : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num)
    ((speed w).1.le.trans (speed w).2.1)) (Real.exp_pos _).le
  let pay j := scale w * (∑ y ∈ Y, (F j y + t r))
  have he := with_toll w c Y hy r
  change E + scale w*t r*Y.card ≤ c.u*t (r+1) at he
  obtain ⟨k,hk⟩ := ha.uniq B.phase B.x
  let d (j : Shade) : ℝ := if j=k then if B.x ∈ U then 2*M else 0 else 0
  have hpay (j : Shade) : pay j ≤ (b+c.u)*M + d j := by
    have h₁ : pay j = scale w*(∑ y ∈ Y, F j y) + scale w*t r*Y.card := by
      unfold pay
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    have hr : scale w*(∑ y ∈ Y, F j y) ≤ (b+c.u)*Z + E + d j := by
      have hh : (b+c.u)*Z ≥ 0 := mul_nonneg (add_nonneg h0 c.u_pos.le) hz
      have hnn : 0 ≤ d j := by unfold d; split_ifs <;> linarith only [hm]
      have hh' : scale w*(∑ y ∈ Y, F j y) ≤ 2*Z ∧
          (B.x ∉ (A.seen (B.phase,j)).seen →
            scale w*(∑ y ∈ Y, F j y) ≤ (b+c.u)*Z + E) := by
        rcases hc with ⟨rfl,hcost⟩ | ⟨rfl,rfl⟩
        · obtain ⟨_,h₂,h₃⟩ := cell_bound w c A B ha hb j Y hy' hcost
          exact ⟨h₂,fun hf => by rw [zero_add]; exact (h₃ hf).2⟩
        obtain ⟨h₁,_,h₃⟩ := cell_bound w c A B ha hb j ∅ (by simp)
          (by simp; linarith only [c.large])
        refine ⟨h₁,fun hf => ?_⟩
        have h := (abs_le.mp (h₃ hf).1).2
        change scale w*(∑ y ∈ outside P \ B.used, F j y)-Z ≤ c.u*Z+E at h
        linarith only [h]
      by_cases hf : B.x ∈ (A.seen (B.phase,j)).seen
      · have hd : d j = 2*M := by simp [d,hk _ hf,hu _ hf]
        unfold M at hd
        linarith only [hd,ht,hh,hh'.1,he0]
      exact (hh'.2 hf).trans (le_add_of_nonneg_right hnn)
    unfold M
    linarith only [h₁,hr,he,mul_nonneg h0 ht]
  have hsum := sum_le_sum (s:=univ) (fun j _ => hpay j)
  unfold pay d at hsum
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',if_pos (mem_univ k)] at hsum
  rw [Nat.cast_ofNat] at hsum
  unfold factor
  change _ ≤ (b+c.u+penalty B.x U)*M
  unfold penalty
  split <;> rename_i hc' <;> simp only [hc',↓reduceIte] at hsum <;> linarith only [hsum]

theorem lesser (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (x : V) (hx : x ∈ outside P) (B : Path V) (hb : active c B) (r : ℕ) :
    let Z := mass w.κ (start x) B
    let t := c.toll
    (1-c.u)*(Z-t (r+1)) ≤ factor w * ∑ j : Shade, ∑ y ∈ outside P \ B.used,
      (mass w.κ (start x) (B.next j y) - t r) := by
  intro Z t
  let Y := outside P \ B.used
  let F j y := mass w.κ (start x) (B.next j y)
  let E := 20*N P*error (Fintype.card V)
  have ha : active c (start x) := initial hx (by linarith only [c.large])
  have he := with_toll w c Y sdiff_subset r
  change E + scale w*t r * Y.card ≤ c.u*t (r+1) at he
  have hlo (j : Shade) :
      (1-c.u)*(Z-t (r+1)) ≤ scale w * ∑ y ∈ Y, (F j y-t r) := by
    have h := (cell_bound w c (start x) B ha hb j ∅ (by simp)
      (by rw [card_empty,Nat.cast_zero]; linarith only [c.large])).2.2 (by simp [start,Trace.nil])
    have h₁ := (abs_le.mp h.1).1
    change -(c.u*Z+E) ≤ scale w*(∑ y ∈ Y, F j y)-Z at h₁
    have h₂ : 2*c.u*t (r+1) ≤ t (r+1) := by
      linarith only [mul_le_mul_of_nonneg_right c.u_small (c.toll_nn (r+1)),c.toll_nn (r+1)]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [h₁,h₂,he]
  have hsum := sum_le_sum (s:=univ) (fun j _ => hlo j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum] at hsum
  unfold factor
  change _ ≤ scale w / 50000 * ∑ j, ∑ y ∈ Y, (F j y-t r)
  linarith only [hsum]

theorem branches (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (A B : Path V) (ha : active c A) (hb : active c B)
    (r : ℕ) (hr : r ≤ c.r) :
    let Z := mass w.κ A B
    let t := c.toll
    factor w * (∑ j, ∑ y ∈ outside P \ B.used,
      (c.a r + (if y ∈ A.used then c.b r else 0))*(mass w.κ A (B.next j y) + t r)) ≤
      (c.a (r+1) + (if B.x ∈ A.used then c.b (r+1) else 0)) * (Z+t (r+1)) := by
  intro Z t
  let U := outside P \ B.used
  let Y := U.filter (fun y => y ∈ A.used)
  let M := Z+t (r+1)
  let F j y := mass w.κ A (B.next j y) + t r
  let d := penalty B.x A.used
  have hm : 0 ≤ M := add_nonneg (mass_nn _ _ _) (c.toll_nn _)
  have hU : U ⊆ outside P := sdiff_subset
  have hx : B.x ∉ U := fun h => (mem_sdiff.mp h).2 hb.mem
  have h₁ : factor w * (∑ j, ∑ y ∈ U, F j y) ≤ (1+c.u+d)*M :=
    aggregate w c A B ha hb _ ha.small r U hU hx 1 (Or.inr ⟨rfl,rfl⟩)
  have hy : Y ⊆ U := filter_subset _ _
  have hy' : Y ⊆ A.used := fun _ h => (mem_filter.mp h).2
  have h₂ : factor w * (∑ j, ∑ y ∈ Y, F j y) ≤ (0+c.u+d)*M :=
    aggregate w c A B ha hb _ ha.small r Y (hy.trans hU) (fun h => hx (hy h)) 0
      (Or.inl ⟨rfl,(Nat.cast_le.mpr (card_le_card hy')).trans ha.len⟩)
  have hsum :
      (∑ j, ∑ y ∈ U, (c.a r + (if y ∈ A.used then c.b r else 0)) * F j y) =
      c.a r*(∑ j, ∑ y ∈ U, F j y) + c.b r*(∑ j, ∑ y ∈ Y, F j y) := by
    unfold Y
    simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,← mul_sum]
  rw [hsum]
  obtain ⟨hp,hq,_⟩ := c.pos r
  have hle : c.a r*(1+c.u+d) + c.b r*(0+c.u+d) ≤
      c.a (r+1) + (if B.x ∈ A.used then c.b (r+1) else 0) := by
    obtain ⟨h₃,h₄,_⟩ := c.recurrence r hr
    unfold d penalty
    split <;> linarith only [h₃,h₄]
  change _ ≤ _ * M
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp),
    mul_le_mul_of_nonneg_left h₂ hq]) (mul_le_mul_of_nonneg_right hle hm)

end
end Hexagon.Route.Path

end

-- HexPeriods.lean
section

/-! # Two error scales for the same rotation words

The translation bound suffices at time P^4. To obtain the stronger
commutator estimate we forget the translations and use time P^9.
The proof of commutation from the earlier bound then applies directly.
-/
namespace Hexagon
open RotationWord Real Module
noncomputable section

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rotations (A : Action J E) : Action J E := ⟨A.letter,fun _ => 0,A.rev,A.undo⟩

lemma rotations_zero (A : Action J E) (v : List J) : (rotations A).shift v = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [Action.shift,ih,map_zero,add_zero]; rfl

variable [FiniteDimensional ℝ E] [Fintype J]
    {n P d : ℕ} {A : Action J E} {w : J → ℝ} {u h : ℝ}

theorem Stage.affine_periods (s : Stage A w n P d u h) (hp : 100 ≤ P) :
    A.PowerBound ((P^4)^10) n (error (P^4)) := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P^4)^10 ≤ (P^10)^10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  have he : error (P^4) = 1/(P:ℝ)^800 := by rw [error,Nat.cast_pow,← pow_mul]
  intro v hv
  obtain ⟨m,hm,hm',hg,ht⟩ := s.powers v (hv.trans hlen)
  rw [he]
  exact ⟨m,hm,hm',hg.trans (room_le hp' (by decide)),ht.trans (room_le hp' (by decide))⟩

theorem Stage.linear_periods (s : Stage A w n P d u h) (hp : 100 ≤ P) :
    (rotations A).PowerBound ((P^9)^10) n (error (P^9)) := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P^9)^10 ≤ (P^10)^10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  intro v hv
  obtain ⟨m,hm,hm',hg,_⟩ := s.powers v (hv.trans hlen)
  refine ⟨m,hm,hm',?_,by rw [rotations_zero,norm_zero]; exact error_nonneg _⟩
  rw [error,Nat.cast_pow,← pow_mul]
  exact hg.trans (room_le hp' (by decide))

theorem Stage.commuting (s : Stage A w n P d u h) (hp : 100 ≤ P)
    (hn : 2 ≤ n) (hnp : n ≤ P) (v z : List J) (hv : v.length ≤ 4*P) (hz : z.length ≤ 4*P)
    (hx : gap (A.rot v) 1 ≤ 1/10) (hy : gap (A.rot z) 1 ≤ 1/10) :
    gap (A.rot v*A.rot z) (A.rot z*A.rot v) ≤ 1/(P:ℝ)^1700 := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have h₁ : (1:ℝ) ≤ P := by linarith only [hp']
  have hp₁ : 1 ≤ P := by omega
  have hb : n ≤ P^9 := hnp.trans (le_self_pow₀ hp₁ (by decide))
  have hlen : 4*P ≤ 2*(P^9)^3 := by
    have h₂ := Nat.mul_le_mul_right P (show 4 ≤ P by omega)
    rw [← pow_mul]
    exact h₂.trans ((sq P).symm.le.trans ((Nat.pow_le_pow_right hp₁ (by decide)).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hc := (rotations A).approximate_commute hn hb (s.linear_periods hp) v z
    (hv.trans hlen) (hz.trans hlen) hx hy
  rw [comm_gap,Nat.cast_pow,← pow_mul] at hc
  refine hc.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (P:ℝ)^1700)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h₁ (by decide)

theorem Stage.space (s : Stage A w n P d u h) (geo : Geometry) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h) (hm : Middle A n P) :
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
        1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16 := by
  have hp := b.degree.trans b.hD
  have hn := (by decide : 2 ≤ 100).trans b.degree
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast hn.trans b.hD
  have hd' : d ≤ P := by
    have hh' := (one_div_pos.mpr hl).trans_le hh
    apply Nat.cast_le (α:=ℝ) |>.mp
    have ht : 2 ≤ h*u := by
      have hf := trace_floor (d:=1) b hl hh le_rfl
      rw [Nat.cast_one,one_mul] at hf
      linarith only [hf]
    exact hd.trans ((div_le_iff₀ hh').mpr (by
      linarith only [ht,mul_le_mul_of_nonneg_left b.to_time hh'.le]))
  obtain ⟨v,hv,hlo,hhi⟩ := hm
  have hl' : 2*P ≤ (P^10)^10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (hn.trans b.hD)).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨m,hm,hm',hg,_⟩ := s.powers v (hv.trans hl')
  exact geo A hp hn b.hD (s.rank.trans hd') (fun a => (s.jump a).trans b.to_time)
    (s.affine_periods hp) (s.commuting hp hn b.hD) v hv hlo hhi hm hm'
    (hg.trans (room_le hp' (by decide)))

end
end Hexagon


end

-- HexPrefixGain.lean
section

/-! # Choosing the same prefix for the image and the orbit argument -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree Eleven WordBall Hexagon Hexagon.Induct Diameter
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k R W : ℕ} {η T c : ℝ}
  {S : Finset (Perm V)} {ν : Prob V}

def Product (ν : Prob V) (k : ℕ) (η T : ℝ) : Prop :=
  ∀ j : Fin k, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J),
    Nonempty (View ν j (rate η T j.val) I J)

def Many (S : Finset (Perm V)) (R k : ℕ) : Prop :=
  ∃ G : Finset (Tuple V k), size V k ≤ 2*G.card ∧ ∀ X ∈ G, Last.ShortOrbits S R X

theorem total_deficit (hn : 1 < (Fintype.card V:ℝ)) (hp : 0 < η) (ht : 0 < T)
    (hL : 100 ≤ η*log (Fintype.card V)) (hk : (k:ℝ) ≤ (1-η)*T) (hk' : T/2 ≤ k)
    (hs : ν.Supported S R) (hv : Product ν k η T) :
    ∑ X : Tuple V k, deficit S R X ≤ size V k * (η*k*log (Fintype.card V)/3) := by
  refine (sum_le_sum (s := univ) fun X _ => deficit_score (zero_lt_one.trans hn) hs X).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_cost hp ht (log_pos hn) hL hk hk')
    (show 0 ≤ size V k from Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨I,J,iI,iJ,⟨v⟩⟩ := hv j
  exact view_score v hn (rate_nn hp ht hk j)

theorem select_prefix (hn : 1 < (Fintype.card V:ℝ)) (hp : 0 < η) (ht : 0 < T)
    (hL : 100 ≤ η*log (Fintype.card V)) (hk : (k:ℝ) ≤ (1-η)*T) (hk' : T/2 ≤ k)
    (hkn : k ≤ Fintype.card V)
    (hs : ν.Supported S (3*R)) (hv : Product ν k η T) (ho : Many S R k) :
    ∃ P : Tuple V k, (Fintype.card V:ℝ)^((1-η)*k) ≤ (imagesOf S (3*R) P).card ∧
      Last.ShortOrbits S R P := by
  obtain ⟨G,hg,hgo⟩ := ho
  have h : Nonempty (Tuple V k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hkn)
  have hn' := zero_lt_one.trans hn
  have hsize : 0 < size V k := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)
  let d := η*k*log (Fintype.card V)
  have hd : 0 < d := mul_pos (mul_pos hp (by linarith only [hk',ht])) (log_pos hn)
  by_contra! hfail
  have hb (X : Tuple V k) (hx : X ∈ G) : d ≤ deficit S (3*R) X := by
    have he : ((imagesOf S (3*R) X).card:ℝ) < (Fintype.card V:ℝ)^((1-η)*k) :=
      lt_of_not_ge fun hw => hfail X hw (hgo X hx)
    rw [rpow_def_of_pos hn'] at he
    have hm := (log_lt_iff_lt_exp (image_pos _ _ _)).mpr he
    unfold d deficit
    linarith only [hm]
  have hj := (sum_le_sum hb).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ G)
    (fun X _ _ => deficit_nn S (3*R) X)).trans (total_deficit hn hp ht hL hk hk' hs hv))
  rw [sum_const,nsmul_eq_mul] at hj
  change (G.card:ℝ)*d ≤ size V k * (d/3) at hj
  linarith only [hj,mul_le_mul_of_nonneg_right hg hd.le,mul_pos hsize hd]

/-- The two remaining inputs use only one-point conditional estimates
and the existence of many short orbit covers. -/
def Evidence (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → Middle.target n ≤ exponent S W →
      Sixteen.Ready S W (mark n) → ∀ R, W ≤ R →
        (n:ℝ)^(1/log (log n)) ≤ exponent S R → ¬ Small S (12*R) →
        let T := exponent S R
        let η := (log T/log n)/100000000
        let k := ⌊(1-η)*T⌋₊
        ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c*η) →
        (∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T) ∧ Many S R k

theorem prefix_of_evidence (h : Evidence c) : Induct.Prefix c := by
  intro V _ _ S n H W hw htarget hr R hWR hT hs T η k hv
  obtain ⟨⟨ν,hν,hp⟩,ho⟩ := h S H W hw htarget hr R hWR hT hs hv
  have hdeg : 9 ≤ n := H.nine_le
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hne := zero_lt_one.trans hn
  have hT' : exp (log n/log (log n)) ≤ T := by
    rw [rpow_def_of_pos hne,mul_one_div] at hT
    exact hT
  have hu : T ≤ exp (log n) := by
    rw [exp_log hne]
    exact Sixteen.exp_upper S R (by omega)
  obtain ⟨ht,he,hh,hk',hk⟩ := parameters H.large H.logs hT' hu
    (show η = _ from rfl) (show k = _ from rfl)
  have hkn : k ≤ n := by
    rw [exp_log hne] at hu
    exact Nat.cast_le.mp ((hk.trans (mul_le_of_le_one_left ht.le (by linarith only [he]))).trans hu)
  exact select_prefix hn he ht hh hk hk' hkn hν hp ho

end
end HexPrefix

end

-- HexPrefixScale.lean
section

/-! # Explicit constants in the entropy test -/
namespace HexPrefix
open Real Hexagon
noncomputable section

def growth : ℝ := 1/1000000000000
def price (η T : ℝ) (i : ℕ) := rate η T i / 100
def rounds (α : ℝ) := ⌈1000/α⌉₊

variable {L T η α A B C D M : ℝ} {i b : ℕ}

theorem large_scale (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (he : η = (log T/L)/100000000) :
    1000000000000 ≤ η*L := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < log L := by linarith only [ha]
  have he₁ := log_le_sub_one_of_pos (by positivity : 0 < L/(10:ℝ)^22)
  rw [log_div hl.ne' (by norm_num),log_pow] at he₁
  norm_num only [Nat.cast_ofNat] at he₁
  have h : 100000000000000000000 ≤ log T := by
    refine le_trans ?_ ((le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht)
    apply (le_div_iff₀ hp).mpr
    linarith only [ha,he₁,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  rw [he]
  linarith only [h,div_mul_cancel₀ (log T) hl.ne']

theorem trials_scale (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (he : η = (log T/L)/100000000)
    (hi : (i:ℝ) ≤ (1-η/4)*T)
    (hp : α = price η T i) (hb : b = rounds α) :
    0 < α ∧ α ≤ 1 ∧ 1000000 ≤ α*L ∧
    100*b ≤ L ∧ 1000 ≤ b*α ∧
    4*(b:ℝ)+8 ≤ T-i ∧ 4*b*growth*η*T ≤ T-i := by
  have hl : 0 < L := by linarith only [hL]
  have ht₀ := (exp_pos _).trans_le ht
  have hη := large_scale hL ha ht he
  have hηp := pos_of_mul_pos_left (by linarith only [hη] : 0 < η*L) hl.le
  have hgap : η*T ≤ 4*(T-i) := by linarith only [hi]
  have hpos : 0 < T-i := by linarith only [hgap,mul_pos hηp ht₀]
  have hα : 0 < α := by rw [hp,price,rate]; positivity
  have hαeq : 10000*α*(T-i) = η*T := by rw [hp,price,rate]; field_simp; norm_num
  have hlower : η ≤ 10000*α := by
    apply le_of_mul_le_mul_right _ ht₀
    linarith only [hαeq,mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) i)]
  have hu : α ≤ 1 := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hαeq,hgap,hpos]
  have hbig : 1000000 ≤ α*L := by
    linarith only [mul_le_mul_of_nonneg_right hlower hl.le,hη]
  have h₁ : 1000 ≤ b*α := (div_le_iff₀ hα).mp (by rw [hb]; exact Nat.le_ceil _)
  have h₂ : b*α ≤ 1001 := by
    have he' : (b:ℝ) < 1000/α+1 := by rw [hb]; exact Nat.ceil_lt_add_one (by positivity)
    have hu' := mul_lt_mul_of_pos_right he' hα
    rw [add_mul,div_mul_cancel₀ _ hα.ne'] at hu'
    linarith only [hu,hu']
  have h₃ : 100*(b:ℝ) ≤ L := by
    apply le_of_mul_le_mul_right _ hα
    linarith only [h₂,hbig]
  have h₄ : L*L ≤ T :=
    (by rw [← sq]; exact (pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L)
      (by decide : 2 ≤ 4)).trans (Last.threshold hL ht).2)
  refine ⟨hα,hu,hbig,h₃,h₁,?_,?_⟩
  · linarith only [hL,hgap,h₃,mul_le_mul_of_nonneg_right hη hl.le,
      mul_le_mul_of_nonneg_left h₄ hηp.le]
  · unfold growth
    linarith only [mul_le_mul_of_nonneg_right h₂ hpos.le,hpos,
      congrArg (fun z : ℝ => b*z) hαeq]

theorem contradiction (hL : 100000000 ≤ L)
    (ha : 0 < α) (hal : 1000000 ≤ α*L)
    (ht : 4*(b:ℝ)+8 ≤ T-i) (hg : 4*b*growth*η*T ≤ T-i)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M)
    (hT : log B = T*L) (hI : log M ≤ i*L)
    (hsmall : D < B^(1+growth*η))
    (hclass : α*B ≤ M*C) (hcode : C^(b+1) ≤ 2*A^b) (hcount : M*A ≤ D) :
    False := by
  have hl : 0 < L := by linarith only [hL]
  have h₁ : -L ≤ log α := by
    have hi : 1/α ≤ L := (div_le_iff₀ ha).mpr (by linarith only [hal])
    have hk := log_le_sub_one_of_pos (by positivity : 0 < 1/α)
    rw [one_div,log_inv] at hk
    rw [one_div] at hi
    linarith only [hi,hk]
  have h₂ := log_le_log (mul_pos ha hB) hclass
  rw [log_mul ha.ne' hB.ne',log_mul hM.ne' hC.ne',hT] at h₂
  have h₃ := log_le_log (pow_pos hC (b+1)) hcode
  rw [log_pow,log_mul (by norm_num) (pow_pos hA b).ne',log_pow,Nat.cast_succ] at h₃
  have h₄ := log_le_log (mul_pos hM hA) hcount
  rw [log_mul hM.ne' hA.ne'] at h₄
  rw [rpow_def_of_pos hB,hT] at hsmall
  have h₅ := (log_lt_iff_lt_exp hD).mpr hsmall
  have hb : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left (h₄.trans h₅.le) hb
  have hc := mul_le_mul_of_nonneg_left (le_trans (add_le_add h₁ le_rfl) h₂)
    (add_nonneg hb zero_le_one)
  linarith only [h₃,hI,hh,hc,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right ht hl.le,mul_le_mul_of_nonneg_right hg hl.le,
    mul_nonneg hb hl.le]

end
end HexPrefix

end
