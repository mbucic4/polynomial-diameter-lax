import Lax998107Proofs.DiameterBatch047
import Mathlib.Data.Fin.Embedding
import Lax998107Proofs.DiameterBatch046
import Lax998107Proofs.DiameterBatch045

namespace Lax998107Proofs

-- HexCutLists.lean
section

/-! # Working on independent lists, including repetitions

Extend the relation by zero to all lists. For each coordinate we
mark the tuples whose fibre in the original relation is small.
Replacing a prescribed entry then has an exact counting bound. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}


def lists (E : Finset (Tuple V k)) : Finset (Fin k → V) :=
  E.image (fun z : Tuple V k => (z : Fin k → V))

omit [Fintype V] in
lemma lists_card (E : Finset (Tuple V k)) : (lists E).card = E.card :=
  card_image_of_injective E (f:=fun z : Tuple V k => (z : Fin k → V)) (fun _ _ h => Function.Embedding.ext (congrFun h))

omit [Fintype V] in
lemma lists_mem {E : Finset (Tuple V k)} {z : Tuple V k} :
    (z : Fin k → V) ∈ lists E ↔ z ∈ E := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    exact (show u = z from Function.Embedding.ext (congrFun he)) ▸ hu
  · exact fun h => mem_image_of_mem _ h

omit [Fintype V] in
lemma bit_lists (E : Finset (Tuple V k)) (z : Tuple V k) :
    bit (lists E) z = bit E z := by simp only [bit,lists_mem]

lemma sum_lists (E : Finset (Tuple V k)) : ∑ z, bit (lists E) z = E.card := by
  rw [bit_sum,lists_card]

theorem change_lists (E : Finset (Tuple V k)) (g : Equiv.Perm V) :
    ∑ z, |bit (lists E) z - bit (lists E) (g ∘ z)| = changeSum E g := by
  let e : Tuple V k ↪ (Fin k → V) := ⟨fun z => z,fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  let f (z : Fin k → V) := |bit (lists E) z - bit (lists E) (g ∘ z)|
  have hh : ∑ z, f z = ∑ z ∈ univ.map e, f z := by
    symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have h : ¬ Function.Injective z := fun h => hz (mem_map.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩)
    have h₁ : z ∉ lists E := by
      intro h'
      obtain ⟨x,_,rfl⟩ := mem_image.mp h'
      exact h x.injective
    have h₂ : (g ∘ z) ∉ lists E := by
      intro h'
      obtain ⟨x,_,he⟩ := mem_image.mp h'
      exact h fun i j hij => x.injective (by rw [congrFun he,congrFun he]; exact congrArg g hij)
    simp [f,bit,h₁,h₂]
  rw [sum_map] at hh
  refine hh.trans (sum_congr rfl fun z _ => ?_)
  change |bit (lists E) z - bit (lists E) (onTuple k g z)| = _
  rw [bit_lists,bit_lists]

def line (i : Fin (k+1)) : Fin k ↪ Fin (k+1) := i.succAboveEmb

lemma replace_le (F : Finset (Tuple V (k+1))) (i : Fin (k+1)) (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ x, completions F (line i) x ≤ D) (w : Fin (k+1) → V) :
    ∑ v : V, bit (lists F) (Function.update w i v) ≤ D := by
  let T := univ.filter fun v => Function.update w i v ∈ lists F
  have he : (∑ v, bit (lists F) (Function.update w i v)) = (T.card:ℝ) := by
    simp [T,bit]
  rw [he]
  by_cases ht : T.Nonempty
  · obtain ⟨u,hu⟩ := ht
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp hu).2
    let B := F.filter (fun y => (line i).trans y = (line i).trans x)
    have hh : T ⊆ B.image (fun z => z i) := by
      intro v hv
      obtain ⟨y,hy,hy'⟩ := mem_image.mp (mem_filter.mp hv).2
      refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,?_⟩
      · apply Function.Embedding.ext
        intro j
        change y (i.succAbove j) = x (i.succAbove j)
        rw [congrFun hy',congrFun hx]
        simp only [Function.update_of_ne (i.succAbove_ne j)]
      · rw [congrFun hy',Function.update_self]
    exact le_trans (Nat.cast_le.mpr ((card_le_card hh).trans card_image_le)) (h ((line i).trans x))
  · simpa [not_nonempty_iff_eq_empty.mp ht] using hd

def marked (E F : Finset (Tuple V (k+1))) (a : ℝ) (i : Fin (k+1)) :=
  F \ discard E a (line i)

theorem marked_cap {E F : Finset (Tuple V (k+1))} (h : F ⊆ E) {a : ℝ} (ha : 0 ≤ a)
    (i : Fin (k+1)) (w : Fin (k+1) → V) :
    ∑ v, bit (lists (marked E F a i)) (Function.update w i v) ≤ (1+a)*meanDegree E k := by
  refine replace_le _ _ _ (by unfold meanDegree; positivity) ?_ _
  exact degree_cap ha (sdiff_subset.trans h) fun _ hz => (mem_sdiff.mp hz).2

end
end Hexagon.Start



end

-- HexLastDecay.lean
section

/-! # The sharper layer decay at a nearly optimal retained degree

Keeping the factor (m-D+1)/m intact yields a power of log n for
each missing position, in place of a fixed constant contraction.
-/
namespace Hexagon.Early
open Real

theorem half_log {a : ℝ} (ha : 100000 ≤ a) :
    2*a^2 ≤ exp (a/2) := by
  have hp : 0 < a := by linarith only [ha]
  calc
    _ ≤ (a/8)^4 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 2) (sq_nonneg a)
      linarith only [h,sq_nonneg a]
    _ ≤ exp (a/8)^4 := pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (a/8)]) _
    _ = _ := by rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(a/8) = a/2 by push_cast; ring]

variable {L T : ℝ} {m D i : ℕ}

theorem retained_lower (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (hT : 10^30*L ≤ T) (hd : (T-D)*L ≤ T*(log L)^2) :
    2 ≤ D ∧ L ≤ (D:ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < T := by linarith only [hT,hl]
  have hx : (log L)^2 ≤ L/2 := by
    linarith only [logs_small hl ha,hl]
  have hh := hd.trans (mul_le_mul_of_nonneg_left hx hp.le)
  have hh' : T/2 ≤ (D:ℝ) :=
    (mul_le_mul_iff_left₀ hl).mp (by linarith only [hh])
  exact ⟨by exact_mod_cast (show (2:ℝ) ≤ D by linarith only [hT,hL,hh']),
    by linarith only [hT,hL,hh']⟩

theorem layer (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (hT : 10^30*L ≤ T) (hd : (T-D)*L ≤ T*(log L)^2)
    (hm : m = ⌊T-1⌋₊) (hi : i < cutoff T L) :
    (max (2*exp (-10*D)) (LayerNorm.beta m i (D-2)))^2 ≤ 1/(cap L)^13 := by
  have hl : 0 < L := by linarith only [hL]
  have ha' : 0 ≤ log L := by linarith only [ha]
  obtain ⟨hd',hdL⟩ := retained_lower hL ha hT hd
  have hm' : (m:ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hL,hT])
  have hmu : T-1 < (m:ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have hmp : 0 < (m:ℝ) := by linarith only [hmu,hT,hL]
  have hgap : 200000 * log L ≤ ((m-i:ℕ):ℝ) := by
    unfold cutoff at hi
    rw [← hm,log_pow,Nat.cast_ofNat] at hi
    rw [show (200000:ℝ)*log L = 10000*(20*log L) by ring]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have heq : 1/(cap L)^13 = exp (-(13*(log L)^2)) := by
    unfold cap
    rw [exp_neg,one_div,← exp_nat_mul,Nat.cast_ofNat]
  rw [heq]
  rcases max_choice (2*exp (-10*D)) (LayerNorm.beta m i (D-2)) with he|he
  · rw [he]
    calc
      _ ≤ (exp 1 * exp (-10*D))^2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)) _
      _ ≤ _ := by
        rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
        linarith only [hdL,hL,logs_small hl ha]
  rw [he,LayerNorm.beta_sq]
  have hstep : max (1-(((D-2+1:ℕ):ℝ))/m) 0 ≤ exp (-(log L/2)) := by
    refine max_le ?_ (exp_pos _).le
    have hd1 : ((D-2+1:ℕ):ℝ) = (D:ℝ)-1 := by
      rw [Nat.cast_add,Nat.cast_sub hd']
      push_cast
      ring
    rw [hd1]
    calc
      _ ≤ 2*(log L)^2/L := by
        apply (le_div_iff₀ hl).mpr
        apply (mul_le_mul_iff_right₀ hmp).mp
        rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hmp.ne']
        have hu : T ≤ 2*(m:ℝ) := by linarith only [hmu,hT,hL]
        have hx := mul_le_mul_of_nonneg_right hm' hl.le
        linarith only [hx,hd,mul_le_mul_of_nonneg_right hu (sq_nonneg (log L))]
      _ ≤ exp (log L/2)/L := div_le_div_of_nonneg_right (half_log ha) hl.le
      _ = _ := by rw [show -(log L/2) = log L/2 - log L by ring,exp_sub,exp_log hl]
  refine (pow_le_pow_left₀ (le_max_right _ _) hstep _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hgap ha',sq_nonneg (log L)]

end Hexagon.Early

end

-- HexLastInit.lean
section

/-! # The first stopping time and the reduction to a constant-radius growth step -/
namespace Hexagon.Early
open Induct Real Equiv WordBall Sixteen

theorem first {H : ℝ} (hH : 10^30 ≤ H) (fast : Fast) : First H (10^28) := by
  intro V _ _ S n h W hw hT hr
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  obtain ⟨hd,hb,_,_⟩ := mark_bounds h
  obtain ⟨hm,_,_⟩ := threshold n hL
  have hbu : (base n:ℝ) ≤ 5*L^4 := by
    refine le_trans (Nat.cast_le.mpr hb) ?_
    change 4*(mark n:ℝ) ≤ 5*L^4 at hm
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) (mark n)]
  have hinit : Good S W (base n) := ⟨le_rfl,hbu,hr⟩
  have hT' (R : ℕ) (hw' : W ≤ R) := hT.trans (exp_mono S hL hw')
  have bound (R d : ℕ) (hw' : W ≤ R) (hg : Good S R d) (hn : ¬ Done S H R) :
      1 ≤ exponent S R ∧ 1 ≤ d ∧ log (exponent S R)+log d ≤ 10*log L := by
    have ht : exponent S R ≤ 5*L^4 :=
      (le_of_not_ge (fun hh => hn (Or.inr (Or.inl hh)))).trans hm
    have h₁ : 1 ≤ exponent S R :=
      ((show (1:ℝ) ≤ 10^30*L by linarith only [hL]).trans (mul_le_mul_of_nonneg_right hH hl.le)).trans
        (hT' R hw')
    have h₂ : (1:ℝ) ≤ d := (show (1:ℝ) ≤ L by linarith only [hL]).trans
      (hd.trans (Nat.cast_le.mpr hg.1))
    have hs := poly_log hL (zero_lt_one.trans_le h₁) ht
    have hs' := poly_log hL (zero_lt_one.trans_le h₂) hg.2.1
    exact ⟨h₁,by exact_mod_cast h₂,by linarith only [hs,hs']⟩
  obtain ⟨R,hR,hcost,hend⟩ := loop (exponent S) (Good S) (Done S H) hL hw hinit bound
    (fun R _ hwr => improve fast h (hw.trans hwr) hH (hT' R hwr))
  rcases hend with hs | ht
  · have hp := hw.trans hR
    have hc := log_le_log (Nat.cast_pos.mpr (show 0 < 2*R by omega) : 0 < ((2*R:ℕ):ℝ))
        (Nat.cast_le.mpr (show 2*R ≤ 4000000*R by omega))
    refine ⟨2*R,by omega,?_,Or.inl hs⟩
    change log _ ≤ log W + 10^28*L
    linarith only [hc,hcost,constant_cost R hp,hL]
  refine ⟨R,hR,?_,Or.inr ht⟩
  change log R ≤ log W + 10^28*L
  linarith only [hcost,hL]

end Hexagon.Early

end

-- HexLastPathBound.lean
section

/-! # A single estimate for the two moments

While the first path is held fixed, the second earns an extra payoff
for reaching the terminal vertex of the first. The extra term for
hitting its vertex set decays geometrically. -/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
    {A B : Path V} {c : Costs (Fintype.card V) (N P)} {j : ℕ}

def Room (c : Costs (Fintype.card V) (N P)) (B : Path V) (j : ℕ) :=
  B.Ok (outside P) (2*c.L-j)

theorem room_start {x : V} (hx : x ∈ outside P) (c : Costs (Fintype.card V) (N P)) :
    Room c (start x) c.r := initial hx (by linarith only [c.len])

theorem Room.active (h : Room c B j) : Path.active c B :=
  ⟨h.mem,h.sub,h.len.trans (sub_le_self _ (Nat.cast_nonneg _)),h.small,h.fresh,h.uniq⟩

theorem Room.step (h : Room c B (j+1)) (k : Shade) {y : V}
    (hy : y ∈ outside P \ B.used) : Room c (B.next k y) j := by
  have hh := h.next k hy
  rwa [Nat.cast_succ,show 2*c.L-((j:ℝ)+1)+1=2*c.L-j by ring] at hh

def game (w : Witness S R P) (A B : Path V)
    (j : ℕ) (f : Board V → V → ℝ) :=
  run w.κ (outside P) (factor w) A B j f

def reward (c : Costs (Fintype.card V) (N P)) (x z : V) : ℝ :=
  1 + if z = x then c.bonus else 0

theorem second (w : Witness S R P) (ha : active c A) {y : V} (hy : y ∈ A.used)
    (hb : Room c B j) (hj : j ≤ c.r) :
    game w A B j (fun _ => reward c y) ≤
      (c.a j + (if B.x ∈ A.used then c.b j else 0))*(mass w.κ A B + c.toll j) := by
  induction j generalizing B with
  | zero =>
    rw [game,run_zero]
    have hm := mass_nn w.κ A B
    have hv : reward c y B.x ≤ c.a 0 + (if B.x ∈ A.used then c.b 0 else 0) := by
      by_cases he : B.x = y
      · rw [reward,if_pos he,if_pos (show B.x ∈ A.used from he.symm ▸ hy),
          Costs.b,pow_zero]
        linarith only [(c.pos 0).1]
      rw [reward,if_neg he,add_zero]
      split
      · linarith only [(c.pos 0).1,(c.pos 0).2.1]
      · linarith only [(c.pos 0).1]
    have hp : 0 ≤ reward c y B.x := by unfold reward; split <;> linarith only [c.start]
    rw [mul_comm (mass _ _ _)]
    exact mul_le_mul hv (le_add_of_nonneg_right (c.toll_nn _)) hm (hp.trans hv)
  | succ j ih =>
    rw [game,run_succ]
    refine le_trans ?_ (branches w c A B ha hb.active j (by omega))
    apply mul_le_mul_of_nonneg_left _ (factor_nn w)
    refine sum_le_sum fun k _ => sum_le_sum fun z hz => ?_
    exact ih (hb.step k hz) (by omega)

theorem first_upper (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) (f : Board V → V → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hbase : ∀ B : Path V, active c B → game w (start x) B 0 f ≤
      K * (mass w.κ (start x) B + c.toll c.r)) :
    game w (start x) B j f ≤ K*c.up j*(mass w.κ (start x) B + c.toll (c.r+j)) := by
  induction j generalizing B with
  | zero => simpa [Costs.up] using hbase B hb.active
  | succ j ih =>
    let M := mass w.κ (start x) B + c.toll (c.r+j.succ)
    have hm : 0 ≤ M := add_nonneg (mass_nn _ _ _) (c.toll_nn _)
    have ha := (room_start hx c).active
    have hstep := aggregate w c (start x) B ha hb.active ∅
      (by intro k; simp [start,Trace.nil]) (c.r+j) (outside P \ B.used) sdiff_subset
      (fun h => (mem_sdiff.mp h).2 hb.mem) 1 (Or.inr ⟨rfl,rfl⟩)
    rw [penalty,if_neg (notMem_empty _),add_zero] at hstep
    let F k z := mass w.κ (start x) (B.next k z) + c.toll (c.r+j)
    change factor w * (∑ k, ∑ z ∈ outside P \ B.used, F k z) ≤ (1+c.u)*M at hstep
    rw [game,run_succ]
    calc
      _ ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, K*c.up j * F k z := by
        apply mul_le_mul_of_nonneg_left _ (factor_nn w)
        exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
      _ = K*c.up j*(factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
        simp only [← mul_sum]
        ring
      _ ≤ K*c.up j*((1+c.u)*M) := mul_le_mul_of_nonneg_left hstep
        (mul_nonneg hk (c.pos j).2.2)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (c.recurrence j (by omega)).2.2.1 hk) hm
        change _ ≤ K*c.up (j+1)*M
        linarith only [h]

theorem first_lower (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) :
    c.down j * (mass w.κ (start x) B - c.toll (c.r+j)) ≤
      game w (start x) B j (fun _ _ => 1) := by
  induction j generalizing B with
  | zero =>
    rw [game,run_zero,mul_one,Costs.down,Nat.cast_zero,zero_mul,sub_zero,one_mul]
    exact sub_le_self _ (c.toll_nn _)
  | succ j ih =>
    let M := mass w.κ (start x) B - c.toll (c.r+j.succ)
    have hstep := lesser w c x hx B hb.active (c.r+j)
    let F k z := mass w.κ (start x) (B.next k z) - c.toll (c.r+j)
    change (1-c.u)*M ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z at hstep
    have hpos : 0 ≤ c.down j := by linarith only [(c.limits j (by omega)).2.2]
    rw [game,run_succ]
    by_cases hm : 0 ≤ M
    · calc
        _ ≤ (1-c.u)*c.down j*M := mul_le_mul_of_nonneg_right
          (c.recurrence j (by omega)).2.2.2 hm
        _ ≤ c.down j * (factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
          linarith only [mul_le_mul_of_nonneg_left hstep hpos]
        _ = factor w * ∑ k, ∑ z ∈ outside P \ B.used, c.down j * F k z := by
          simp only [← mul_sum]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (factor_nn w)
          exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
    have ht (l : ℕ) (C : Path V) (b : Board V) :
        0 ≤ travel (outside P) (factor w) b (fun _ => 1) l C := by
      induction l generalizing C with
      | zero => exact zero_le_one
      | succ l h =>
        rw [travel]
        refine mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
        split
        · exact h _
        exact le_rfl
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [(c.limits (j+1) hj).2.2]) (le_of_not_ge hm))
      (mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun b _ => mul_nonneg (dens_nn _ _ _ b) (ht _ _ _)))

end
end Hexagon.Route.Path

end

-- HexLastRate.lean
section

/-! # Numerical costs of averaging over the initial last point -/
namespace Hexagon.Early
open Real

theorem cap_size (n : ℕ) (hn : 0 < (n:ℝ)) (hL : 100000000 ≤ log n)
    (ha : 100000 ≤ log (log n)) :
    let L := log n
    100 ≤ cap L ∧ cap L ^ 8 ≤ (n:ℝ) ∧ 5*L^4*(6/cap L) ≤ 1/16 := by
  intro L
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hu : L^20 ≤ cap L := (cap_bounds n hn hl ha).1
  have hp : 0 < cap L := exp_pos _
  have h1 : 1 ≤ L := by linarith only [hL]
  have h5 : L^5 ≤ cap L := (pow_le_pow_right₀ h1 (by decide : 5 ≤ 20)).trans hu
  have h' : L^1 ≤ cap L := (pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)).trans h5
  rw [pow_one] at h'
  refine ⟨by linarith only [h',hL],?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hn,log_pow,Nat.cast_ofNat,cap,log_exp]
    change 8*(log L)^2 ≤ L
    linarith only [logs_small hl ha,sq_nonneg (log L)]
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    rw [pow_succ L 4] at h5
    linarith only [h5,mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L^4),
      show 0 ≤ L^4 by positivity]

variable {n i m : ℕ} {F T X : ℝ}

private theorem fee {a B N : ℝ} (hn : 0 < N) (hF : 100 ≤ F) (ha : N/2 ≤ a)
    (hb : B ≤ 2*F) :
    1/F + ((N/F^2)*B/a + (1/F^2*sqrt N)^2/(N/F^2)) ≤ 6/F := by
  have hf : 0 < F := by linarith only [hF]
  have ha' : 0 < a := by linarith only [ha,hn]
  have h1 : N/F^2*B/a ≤ 4/F := calc
    _ ≤ N/F^2*(2*F)/a := by gcongr
    _ ≤ N/F^2*(2*F)/(N/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ha
    _ = _ := by field_simp; ring
  have h2 : (1/F^2*sqrt N)^2/(N/F^2) ≤ 1/F := calc
    _ = 1/F^2 := by rw [mul_pow,sq_sqrt hn.le]; field_simp
    _ ≤ _ := one_div_le_one_div_of_le hf (by nlinarith only [hF])
  calc
    _ ≤ 1/F+(4/F+1/F) := add_le_add le_rfl (add_le_add h1 h2)
    _ = _ := by ring

private theorem rate {a b N : ℝ} (hn : 0 < N) (hF : 100 ≤ F) (hg : F^8 ≤ N)
    (ha : N/3 ≤ a) (hb : b ≤ 2*F) :
    b/a + 1/N + 1/F^5 ≤ (1/F^2)^2 := by
  have hf : 0 < F := by linarith only [hF]
  have h1 : b/a ≤ 6*F/N := calc
    _ ≤ 2*F/a := div_le_div_of_nonneg_right hb (by linarith only [ha,hn])
    _ ≤ 2*F/(N/3) := div_le_div_of_nonneg_left (by positivity) (by positivity) ha
    _ = _ := by ring
  have h2 : 6*F/N + 1/N ≤ 1/F^5 := by
    rw [← add_div,div_le_div_iff₀ hn (by positivity),one_mul]
    refine le_trans ?_ hg
    have hh : 6*F + 1 ≤ F^3 := by
      have h := pow_le_pow_right₀ (show 1 ≤ F by linarith only [hF]) (by decide : 2 ≤ 3)
      nlinarith only [h,hF]
    rw [show F^8 = F^3*F^5 by ring]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have h3 : 1/F^5 + 1/F^5 ≤ (1/F^2)^2 := by
    rw [← add_div,div_pow,one_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show 2*2 = 4 by rfl]
    linarith only [mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ F^4),
      show 0 ≤ F^4 by positivity]
  exact (add_le_add (le_trans (add_le_add h1 le_rfl) h2) le_rfl).trans h3

theorem numeric (hn : (1000:ℝ) ≤ n) (hF : 100 ≤ F) (hg : F^8 ≤ (n:ℝ))
    (hi : i ≤ m) (hmn : (m:ℝ) ≤ 49/100*(n:ℝ)) (hmt : (m:ℝ) ≤ T-1)
    (hX : X^2 ≤ 1/F^13) :
    let B := (⌊F⌋₊:ℝ)+(n:ℝ)^((1:ℝ)+m-T)
    ((((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1)+(n:ℝ)^((m:ℝ)-T)+1/F^5 ≤ (1/F^2)^2) ∧
    X^2*B ≤ 1/F*(1/F^5)^2 ∧
    1/F + ((n:ℝ)/F^2*B/((n-i:ℕ):ℝ) + (1/F^2*sqrt n)^2/((n:ℝ)/F^2)) ≤ 6/F := by
  intro B
  have hn0 : 0 < (n:ℝ) := by linarith only [hn]
  have hn1 : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hf : 0 < F := by linarith only [hF]
  have hmn' := (Nat.cast_le.mpr hi).trans hmn
  have hin : i ≤ n := Nat.cast_le.mp (show (i:ℝ) ≤ n by linarith only [hmn',hn])
  have hB : B ≤ 2*F := by
    have h := rpow_le_rpow_of_exponent_le hn1
      (show (1:ℝ)+m-T ≤ 0 by linarith only [hmt])
    rw [rpow_zero] at h
    unfold B
    linarith only [Nat.floor_le hf.le,h,hF]
  refine ⟨?_,?_,fee hn0 hF (by rw [Nat.cast_sub hin]; linarith only [hmn',hn]) hB⟩
  · have hp := rpow_le_rpow_of_exponent_le hn1 (show (m:ℝ)-T ≤ -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hp
    refine le_trans (add_le_add (add_le_add le_rfl hp) le_rfl) (rate hn0 hF hg ?_ ?_)
    · rw [Nat.cast_sub hin]
      linarith only [hmn',hn]
    have hl : ((⌊F⌋₊-i:ℕ):ℝ) ≤ F :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hf.le)
    linarith only [hl,hF]
  · calc
      _ ≤ 1/F^13 * F^2 := mul_le_mul hX (hB.trans (by nlinarith only [hF]))
        (by unfold B; positivity) (by positivity)
      _ = _ := by field_simp

end Hexagon.Early

end

-- HexPrefixEstimate.lean
section

/-! # Reducing the gain to the three conditional matrix estimates

Working with full transition matrices lets the off-diagonal estimate
be a first moment of a quotient of two words. No entrywise cutoff is
needed for any of the estimates.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (μ σ : Prob V) (j : Fin k)

omit [Fintype V] in
lemma pre_perm (X : Tuple V k) (b : Perm V) :
    pre (onTuple k b X) j = (pre X j).image b := by
  rw [pre,pre,image_image]
  rfl

lemma sum_perm (f : Finset V → ℝ) :
    (∑ X : Tuple V k, μ.E (fun b => f ((pre X j).image b))) =
      ∑ X : Tuple V k, f (pre X j) := by
  unfold Prob.E
  rw [sum_comm]
  have he (b : Perm V) :
      (∑ X, f ((pre X j).image b)) = ∑ X, f (pre X j) := by
    simp_rw [← pre_perm]
    exact Equiv.sum_comp (onTuple k b) (fun X => f (pre X j))
  simp only [← mul_sum,he,← sum_mul,μ.total,one_mul]

def Input (a : ℝ) :=
  (∑ X, μ.E (fun b => loss (Fintype.card V) (row μ (pre X j) b (X j)))) ≤
    size V k * (a * log (Fintype.card V))

structure Estimate (a : ℝ) where
  D : Extend V
  e : Finset V → ℝ
  nn : ∀ Y, 0 ≤ e Y
  small : ∑ X, e (pre X j)*(log (Fintype.card V)+1) ≤ size V k
  rows : ∀ X x, x ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * loss (Fintype.card V) (trans μ t x)
      ≤ (a + e (pre X j)) * log (Fintype.card V)
  pair : ∀ X x z, x ≠ z → x ∉ pre X j → z ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * collision (Fintype.card V) (trans μ t x) (trans μ t z)
      ≤ 4 + e (pre X j)

def actual {a : ℝ} (hin : Input μ j a) (E : Estimate μ σ j a) :
    View ((μ.thenP σ).thenP μ) j a (Tuple V k × Perm V) (Trial V) where
  X := Prod.fst
  w i := μ.w i.2
  p i := row μ (pre i.1 j) i.2 (i.1 j)
  h i := draw μ σ E.D ((pre i.1 j).image i.2)
  B _ := trans μ
  g i := output i.2
  e i := E.e ((pre i.1 j).image i.2)
  wn _ := μ.nonneg _
  wt := by simp only [Fintype.sum_prod_type,μ.total,sum_const,card_univ,nsmul_eq_mul,mul_one,size]
  pn _ _ := row_nn _ _ _ _ _
  pt _ := row_one _ _ _ _
  hn _ t := mul_nonneg (σ.nonneg _) (mul_nonneg (E.D.nn _ _) (μ.nonneg _))
  ht _ := draw_one _ _ _ _
  bn _ _ _ _ := row_nn _ _ _ _ _
  bu _ _ _ _ := row_le _ _ _ _ _
  en _ := E.nn _
  et := by
    rw [Fintype.sum_prod_type]
    exact (sum_perm μ j (fun y => E.e y * (log (Fintype.card V)+1))).trans_le E.small
  input := by rw [Fintype.sum_prod_type]; exact hin
  rows i x hx := by
    rw [← pre_perm]
    exact E.rows _ x (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
  pair i x z hne hx hz := by
    rw [← pre_perm]
    exact E.pair _ x z hne (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
      (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hz)
  split f hf := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun X _ => split_product μ σ E.D X j (f X) (hf X)

theorem of_estimates {S : Finset (Perm V)} {R : ℕ} {η T : ℝ}
    (hμ : μ.Supported S R) (hσ : σ.Supported S R)
    (h : ∀ i : Fin k, Input μ i (rate η T i.val) ∧
      Nonempty (Estimate μ σ i (rate η T i.val))) :
    ∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T := by
  refine ⟨(μ.thenP σ).thenP μ,?_,?_⟩
  · rw [show 3*R = R+R+R by omega]
    exact (hμ.thenP hσ).thenP hμ
  · intro i
    obtain ⟨hi,⟨E⟩⟩ := h i
    exact ⟨Tuple V k × Perm V,Trial V,inferInstance,inferInstance,⟨actual μ σ i hi E⟩⟩

end
end HexPrefix

end

-- HexPrefixSampling.lean
section

/-! # Averaging over extensions of a prefix

We draw m-sets containing the observed prefix. The distribution
agrees with the superset operator in the field contraction theorem.
-/
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ}

def fill (V : Type) [Fintype V] [DecidableEq V] {i m : ℕ}
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) : Extend V where
  d Y q := if Y.card = i then
       (if q.card = m ∧ Y ⊆ q then 1 / ((Fintype.card V-i).choose (m-i):ℝ) else 0)
    else if Y = q then 1 else 0
  nn _ _ := by split_ifs <;> positivity
  one Y := by
    by_cases hy : Y.card = i
    · have he : (univ.filter fun q : Finset V => q.card = m ∧ Y ⊆ q) =
          ((univ : Finset V).powersetCard m).filter (fun q => Y ⊆ q) := by
        ext q
        simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      have hp : 0 < ((Fintype.card V-i).choose (m-i):ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      simp only [hy,↓reduceIte]
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,SupersetMap.count_supersets hi
        (⟨Y,hy⟩ : Layer V i),mul_div_cancel₀ _ hp.ne']
    · simp [hy]
  sub Y q h := by
    by_cases e : Y ⊆ q
    · exact e
    have he : Y ≠ q := fun h => e h.subset
    simp [e,he] at h

variable (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)

lemma fill_card {Y q : Finset V} (hy : Y.card = i) (h : (fill V hi hm).d Y q ≠ 0) : q.card = m := by
  by_contra he
  simp [fill,hy,he] at h

lemma sum_fill {Y : Finset V} (hy : Y.card = i) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d Y q * f q) =
      1 / ((Fintype.card V-i).choose (m-i):ℝ) *
      ∑ Q : Layer V m, if Y ⊆ Q.val then f Q.val else 0 := by
  rw [mul_sum]
  let U := univ.filter fun q : Finset V => q.card = m
  refine Eq.trans (b := ∑ q ∈ U, (fill V hi hm).d Y q * f q) ?_ ?_
  · symm
    apply sum_subset (subset_univ _)
    intro q _ hq
    have he : q.card ≠ m := fun e => hq (mem_filter.mpr ⟨mem_univ _,e⟩)
    simp [fill,hy,he]
  symm
  refine sum_bij (fun Q _ => Q.val) (fun Q _ => mem_filter.mpr ⟨mem_univ _,Q.property⟩)
    (fun _ _ _ _ he => Subtype.ext he)
    (fun q h => ⟨⟨q,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩) ?_
  intro Q _
  simp only [fill,hy,Q.property,↓reduceIte,true_and]
  split <;> simp

lemma fill_move (h : Perm V) (Y q : Finset V) :
    (fill V hi hm).d (Y.image h) (q.image h) = (fill V hi hm).d Y q := by
  have he : Y.image h ⊆ q.image h ↔ Y ⊆ q := by
    refine ⟨fun h₀ y hy => ?_,fun h₀ z hz => ?_⟩
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp (h₀ (mem_image_of_mem h hy))
      exact h.injective hu' ▸ hu
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨u,h₀ hu,hu'⟩
  have hq : Y.image h = q.image h ↔ Y = q := by
    refine ⟨fun e => Subset.antisymm (he.mp e.le) ?_,fun e => by rw [e]⟩
    intro y hy
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (e.ge (mem_image_of_mem h hy))
    exact h.injective hu' ▸ hu
  simp only [fill,card_image_of_injective _ h.injective,he,hq]

def avgRel (Y : Finset V) (x z : V) :=
  σ.E (fun h => ∑ q, D.d (Y.image h) q * F q (h x) (h z))

def fields (F : Finset V → V → V → ℝ) (m : ℕ) : Rows (Entry V m 1) :=
  WithLp.toLp 2 fun e => F e.1.val (e.2.1 0) (e.2.2 0)

theorem avg_entry (P : Tuple V i) (x z : V) :
    avgRel (fill V hi hm) σ F (univ.image P) x z =
      relabel i σ.w (fields F m) (index P, single x, single z) := by
  rw [avgRel,Prob.E,relabel,walk_apply]
  refine sum_congr rfl fun h _ => congrArg (σ.w h * ·) ?_
  change _ = 1 / ((Fintype.card V-i).choose (m-i):ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index P)).val ⊆ Q.val then F Q.val (h x) (h z) else 0
  have hh : (onLayer i h (index P)).val = (univ.image P).image h := by
    change h.finsetCongr (index P).val = _
    rw [index_val,Equiv.finsetCongr_apply,map_eq_image]
    rfl
  rw [hh]
  exact sum_fill hi hm (by rw [card_image_of_injective _ h.injective,
    card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]) _

lemma fill_samples (Y : Finset V) (h : Perm V) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d (Y.image h) q * f q) =
    ∑ q, (fill V hi hm).d Y q * f (q.image h) := by
  refine (Equiv.sum_comp h.finsetCongr
    (fun q => (fill V hi hm).d (Y.image h) q * f q)).symm.trans ?_
  refine sum_congr rfl fun q _ => ?_
  rw [Equiv.finsetCongr_apply,map_eq_image]
  exact congrArg (· * f (q.image h)) (fill_move hi hm h Y q)

lemma avg_swap {Y : Finset V} {x z : V} (b : Perm V) (hb : Y.image b = Y) :
    avgRel D (Prob.unif V) F Y (b x) (b z) = avgRel D (Prob.unif V) F Y x z := by
  unfold avgRel
  let f (h : Perm V) := ∑ q, D.d (Y.image h) q * F q (h x) (h z)
  refine Eq.trans (b := (Prob.unif V).E (fun h => f (h*b))) ?_ ?_
  · apply congr_E
    intro h _
    have he : Y.image (h*b) = Y.image h := by
      rw [show Y.image (h*b) = (Y.image b).image h by rw [image_image]; rfl,hb]
    unfold f
    rw [he]
    rfl
  · simp only [Prob.E,Prob.unif,uniformWeight,← mul_sum]
    exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)

variable (μ : Prob V)

lemma col_one (q : Finset V) (g : Perm V) (y : V) : ∑ x, row μ q g x y = 1 := by
  unfold row
  rw [sum_comm]
  have he (a : Perm V) : (∑ x, if a x = y then (fresh μ q g).w a else 0) = (fresh μ q g).w a := by
    rw [Equiv.sum_comp a (fun z => if z = y then (fresh μ q g).w a else 0)]
    simp
  simp only [he,Prob.total]

def overlap (q : Finset V) (g : Perm V) (x z : V) :=
  ∑ y, row μ q g x y * row μ q g z y

lemma overlap_nn (q : Finset V) (g : Perm V) (x z : V) : 0 ≤ overlap μ q g x z :=
  sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (row_nn _ _ _ _ _)

lemma overlap_one (q : Finset V) (g : Perm V) (x : V) : ∑ z, overlap μ q g x z = 1 := by
  unfold overlap
  rw [sum_comm]
  simp only [← mul_sum,col_one,mul_one,row_one]

def G (q : Finset V) (x z : V) := μ.E (fun g => overlap μ q g x z)
def J (q : Finset V) (x _z : V) :=
  μ.E (fun g => loss (Fintype.card V) (row μ q g x) / log (Fintype.card V))

lemma G_nn (q : Finset V) (x z : V) : 0 ≤ G μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g) (overlap_nn _ _ _ _ _)

lemma G_one (q : Finset V) (x : V) : ∑ z, G μ q x z = 1 := by
  unfold G Prob.E
  rw [sum_comm]
  simp only [← mul_sum,overlap_one,mul_one,μ.total]

lemma G_le (q : Finset V) (x z : V) : G μ q x z ≤ 1 :=
  (single_le_sum (fun y _ => G_nn μ q x y) (mem_univ z)).trans_eq (G_one μ q x)

lemma J_nn (hn : 1 < (Fintype.card V:ℝ)) (q : Finset V) (x z : V) : 0 ≤ J μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g)
    (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (excess_nonneg _ _))
      (log_pos hn).le)

lemma J_le (hn : 1 < (Fintype.card V:ℝ)) (q : Finset V) (x z : V) : J μ q x z ≤ 1 := by
  refine le_trans ?_ (μ.E_const 1).le
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ((div_le_one (log_pos hn)).mpr
    (loss_le hn (row_nn μ q g x) (row_one μ q g x))) (μ.nonneg g)

lemma G_draw (Y : Finset V) (x z : V) :
    (∑ t, draw μ σ D Y t * collision (Fintype.card V) (trans μ t x) (trans μ t z)) =
    Fintype.card V * avgRel D σ (G μ) Y x z := by
  rw [draw_sum]
  simp only [avgRel,G,collision,overlap,trans,Prob.E,mul_sum]
  exact sum_congr rfl fun h _ => sum_congr rfl fun q _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun y _ => by ring

lemma J_draw (hn : 1 < (Fintype.card V:ℝ)) (Y : Finset V) (x : V) :
    (∑ t, draw μ σ D Y t * loss (Fintype.card V) (trans μ t x)) =
    avgRel D σ (J μ) Y x x * log (Fintype.card V) := by
  rw [draw_sum]
  simp only [avgRel,J,Prob.E,← mul_div_assoc,← sum_div,div_mul_cancel₀ _ (log_pos hn).ne']
  rfl

end
end HexPrefix

end

-- HexPrefixWeights.lean
section

/-! # Detecting large conditional loss by one large restriction class -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree Complement WordBall Eleven Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : Prob V} {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α : ℝ}

lemma fresh_eq {q : Finset V} {g b : Perm V} (hg : p.w g ≠ 0)
    (hb : same q g b) : fresh p q g = fresh p q b := by
  have he (u : Perm V) : same q g u ↔ same q b u :=
    ⟨fun h x hx => (hb x hx).symm.trans (h x hx),fun h x hx => (hb x hx).trans (h x hx)⟩
  have ht : part p q g = part p q b := by simp only [part,he]
  have hp : 0 < part p q g := part_pos p q g (lt_of_le_of_ne (p.nonneg g) hg.symm)
  apply Prob.ext
  intro u
  simp only [fresh,← ht,hp,he,↓reduceIte]

def points (P : Tuple V i) := univ.image P

def logWeight (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :=
  excess (Fintype.card V) (row p (points P) g x y) / log (Fintype.card V)

def grade (p : Prob V) (P : Tuple V i) (g : Perm V) :=
  ∑ x ∈ outside P, logWeight p P g x (g x)

def meanLoss (p : Prob V) (P : Tuple V i) :=
  ∑ x ∈ outside P, p.E (fun g => loss (Fintype.card V) (row p (points P) g x))

variable (hn : 1 < (Fintype.card V:ℝ))

include hn in
lemma weight_range (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :
    0 ≤ logWeight p P g x y ∧ logWeight p P g x y ≤ 1 := by
  have hl := log_pos hn
  exact ⟨div_nonneg (excess_nonneg _ _) hl.le,
    (div_le_one hl).mpr (excess_le hn (row_nn _ _ _ _ _) (row_le _ _ _ _ _))⟩

include hn in
lemma weight_sum (p : Prob V) (P : Tuple V i) (g : Perm V) (x : V) :
    ∑ y, exp (log (Fintype.card V) * logWeight p P g x y) ≤ 2*(Fintype.card V:ℝ) := by
  let n := (Fintype.card V:ℝ)
  have he (y : V) : exp (log (Fintype.card V) * logWeight p P g x y) ≤
      1 + n*row p (points P) g x y := by
    let a := n*row p (points P) g x y
    have ha := mul_nonneg (zero_lt_one.trans hn).le (row_nn p (points P) g x y)
    unfold logWeight
    rw [mul_div_cancel₀ _ (log_pos hn).ne']
    change exp (max 0 (log a)) ≤ 1+a
    rcases le_total (log a) 0 with h|h
    · rw [max_eq_left h,exp_zero]; exact le_add_of_nonneg_right ha
    · rw [max_eq_right h]
      rcases ha.eq_or_lt with e|e
      · change 0 = a at e
        rw [← e,log_zero,exp_zero,add_zero]
      · rw [exp_log e]; exact le_add_of_nonneg_left zero_le_one
  refine (sum_le_sum (s := univ) fun y _ => he y).trans_eq ?_
  unfold n
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,row_one,mul_one,two_mul]

lemma weight_identity (p : Prob V) (P : Tuple V i) (x : V) :
    p.E (fun g => logWeight p P g x (g x)) =
      p.E (fun g => loss (Fintype.card V) (row p (points P) g x)) / log (Fintype.card V) := by
  let L := log (Fintype.card V)
  have he (g : Perm V) (hg : p.w g ≠ 0) :
      (fresh p (points P) g).E (fun b => logWeight p P b x (b x)) =
      loss (Fintype.card V) (row p (points P) g x) / L := by
    calc
      _ = (fresh p (points P) g).E (fun b => logWeight p P g x (b x)) := by
        apply congr_E
        intro b hb
        unfold logWeight row
        rw [fresh_eq hg (fresh_same p (points P) g b hb)]
      _ = _ := by
        rw [← row_sum p (points P) g x (logWeight p P g x)]
        simp only [loss,phi,logWeight,L,← mul_div_assoc,← sum_div]
  rw [resample p (points P)]
  refine (congr_E p _ _ he).trans ?_
  simp only [Prob.E,← mul_div_assoc,← sum_div,L]

lemma mean_identity (p : Prob V) (P : Tuple V i) :
    p.E (grade p P) = meanLoss p P / log (Fintype.card V) := by
  unfold grade Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  unfold meanLoss
  rw [sum_div]
  exact sum_congr rfl fun x _ => weight_identity p P x

lemma average_ball (S : Finset (Perm V)) (R : ℕ) (f : Perm V → ℝ) :
    (ballLaw S R).E f = ((ball S R).card:ℝ)⁻¹ * ∑ g ∈ ball S R, f g := by
  simp only [Prob.E,ballLaw,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

include hn in
lemma large_grade (hα : 0 ≤ α) (hN : 0 < ((outside P).card:ℝ)) (H : 2*α*log (Fintype.card V)*(outside P).card <
      meanLoss (ballLaw S R) P) :
    α*(ball S R).card ≤
      (((ball S R).filter fun g => α*(outside P).card ≤ grade (ballLaw S R) P g).card:ℝ) := by
  let A := ball S R
  let f := grade (ballLaw S R) P
  let N := ((outside P).card:ℝ)
  have h₁ : 2*α*N < (ballLaw S R).E f := by
    unfold f
    rw [mean_identity,lt_div_iff₀ (log_pos hn)]
    unfold N
    linarith only [H]
  rw [average_ball] at h₁
  have hp : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem _ _⟩)
  have h₂ := (lt_inv_mul_iff₀ hp).mp h₁
  have hh (g : Perm V) : f g ≤ α*N + (if α*N ≤ f g then N else 0) := by
    split
    · have hu : f g ≤ N :=
        (sum_le_sum (s := outside P) fun x _ =>
          (weight_range hn (ballLaw S R) P g x (g x)).2).trans_eq
            (by rw [sum_const,nsmul_eq_mul,mul_one])
      exact hu.trans (le_add_of_nonneg_left (by positivity))
    · rename_i h
      rw [add_zero]
      exact le_of_not_ge h
  have ht := sum_le_sum (s := A) fun g _ => hh g
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  change α*A.card ≤ ((A.filter (fun g => α*N ≤ f g)).card:ℝ)
  apply le_of_mul_le_mul_right _ (show 0 < N from hN)
  unfold A at *
  linarith only [ht,h₂]

theorem class_pick (H : Finset (Perm V)) (hs : H ⊆ ball S R) (hh : α*(ball S R).card ≤ H.card)
    (P : Tuple V i) (hα : 0 < α) :
    ∃ b ∈ H, ∃ F : Finset (Perm V), F ⊆ H ∧
      (∀ g ∈ F, onTuple i g P = onTuple i b P) ∧
      α*(ball S R).card ≤ (imagesOf S R P).card * (F.card:ℝ) := by
  let Y := imagesOf S R P
  let f (g : Perm V) := onTuple i g P
  let G (y : Tuple V i) := H.filter (fun g => f g = y)
  have hY : Y.Nonempty := ⟨_,mem_image.mpr ⟨_,WordBall.one_mem S R,rfl⟩⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image Y (fun y => (G y).card) hY
  have he : ∑ y ∈ Y, (G y).card = H.card := by
    unfold G
    rw [sum_card_fiberwise_eq_card_filter H Y f,filter_eq_self.mpr]
    exact fun g hg => mem_image.mpr ⟨g,hs hg,rfl⟩
  have hb : H.card ≤ Y.card * (G z).card := by
    rw [← he,← smul_eq_mul,← sum_const]
    exact sum_le_sum hmax
  have ht : α*(ball S R).card ≤ (Y.card:ℝ)*(G z).card := hh.trans (by exact_mod_cast hb)
  have hp : 0 < (ball S R).card := card_pos.mpr ⟨_,WordBall.one_mem _ _⟩
  have hn : 0 < (G z).card := by
    have h := lt_of_lt_of_le (mul_pos hα (Nat.cast_pos.mpr hp)) ht
    exact Nat.cast_pos.mp (pos_of_mul_pos_right h (Nat.cast_nonneg _))
  obtain ⟨b,hb'⟩ := card_pos.mp hn
  exact ⟨b,(mem_filter.mp hb').1,G z,filter_subset _ _,fun g hg =>
    (mem_filter.mp hg).2.trans (mem_filter.mp hb').2.symm,ht⟩

end
end HexPrefix

/-! # Uniform averages over an initial segment and the next label

Right multiplication by a transposition switches any two possible
next points without changing the preceding tuple.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k i m : ℕ}

def first (X : Tuple V k) (j : Fin k) : Tuple V j.val :=
  (Fin.castLEEmb j.isLt.le).trans X

omit [Fintype V] in
lemma first_set (X : Tuple V k) (j : Fin k) :
    univ.image (first X j) = pre X j := by
  ext x
  simp only [pre,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.castLE j.isLt.le i,i.isLt,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i.val,h⟩,rfl⟩

omit [Fintype V] in
lemma pre_card (X : Tuple V k) (j : Fin k) : (pre X j).card = j.val := by
  rw [← first_set,card_image_of_injective _ (first X j).injective,card_univ,Fintype.card_fin]

lemma size_pos (hk : k ≤ Fintype.card V) : 0 < size V k := by
  have h : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)

def av (f : Tuple V k → ℝ) := (size V k)⁻¹ * ∑ X, f X

lemma av_unif (X : Tuple V k) (f : Tuple V k → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple k g X)) = av f := by
  rw [Prob.E_unif,← mul_sum]
  rfl

lemma av_prefix (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → ℝ) :
    av (fun X => f (first X j)) = av f := by
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  rw [← av_unif X,← av_unif (first X j)]
  rfl

lemma unif_right (b : Perm V) (f : Perm V → ℝ) :
    (Prob.unif V).E (fun g => f (g*b)) = (Prob.unif V).E f := by
  simp only [Prob.E,Prob.unif,uniformWeight,← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)

lemma av_swap (X : Tuple V k) (j : Fin k) (x : V) (hx : x ∈ outside (first X j))
    (f : Tuple V j.val → V → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple _ g (first X j)) (g x)) =
      av (fun Y => f (first Y j) (Y j)) := by
  have hnext : X j ∈ outside (first X j) := by
    rw [outside,first_set,mem_compl]
    exact pre_next _ _
  let b := swap (X j) x
  rw [← av_unif X,← unif_right b (fun g => f (first (onTuple k g X) j) (onTuple k g X j))]
  apply congr_E
  intro g _
  have He : onTuple j.val (g*b) (first X j) = onTuple j.val g (first X j) := by
    refine Function.Embedding.ext fun i => ?_
    change g (b (first X j i)) = g _
    rw [show b (first X j i) = first X j i from swap_apply_of_ne_of_ne
      (mem_outside.mp hnext i).symm (mem_outside.mp hx i).symm]
    rfl
  change _ = f (onTuple j.val (g*b) (first X j)) (g (b (X j)))
  rw [He,show b (X j) = x from swap_apply_left _ _]

lemma outside_perm (P : Tuple V i) (g : Perm V) :
    outside (onTuple _ g P) = (outside P).image g := by
  ext x
  rw [mem_image,mem_outside]
  constructor
  · intro hx
    refine ⟨g.symm x,mem_outside.mpr ?_,g.apply_symm_apply _⟩
    intro j he
    exact hx j (show x = g (P j) from g.symm_apply_eq.mp he)
  · rintro ⟨y,hy,rfl⟩ j he
    exact mem_outside.mp hy j (g.injective he)

theorem av_next (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → V → ℝ) :
    ((Fintype.card V-j.val:ℕ):ℝ) * av (fun X => f (first X j) (X j)) =
      av (fun P => ∑ x ∈ outside P, f P x) := by
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  let P := first X j
  have he : (outside P).card = Fintype.card V - j.val := by
    rw [← Fintype.card_coe,Complement.card]
  rw [← he,← nsmul_eq_mul,← sum_const,← av_unif P]
  refine Eq.trans (sum_congr rfl fun x hx => (av_swap X j x hx f).symm) ?_
  have hm (g : Perm V) :
      (∑ x ∈ outside (onTuple j.val g P), f (onTuple j.val g P) x) =
      ∑ x ∈ outside P, f (onTuple j.val g P) (g x) := by
    rw [outside_perm,sum_image]
    exact fun _ _ _ _ h => g.injective h
  simp only [hm,Prob.E,mul_sum]
  rw [sum_comm]

end
end HexPrefix

end
