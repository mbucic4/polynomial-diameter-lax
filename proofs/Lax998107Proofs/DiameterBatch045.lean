import Lax998107Proofs.DiameterBatch044
import Lax998107Proofs.DiameterBatch039
import Lax998107Proofs.DiameterBatch040
import Lax998107Proofs.DiameterBatch037
import Lax998107Proofs.DiameterBatch034
import Lax998107Proofs.DiameterBatch035
import Lax998107Proofs.DiameterBatch042

namespace Lax998107Proofs

-- HexLastPair.lean
section

/-! # The movement-specific matrix after relabelling -/
namespace Hexagon.Anchor
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s i : ℕ}
    {S : Finset (Perm V)} {R : ℕ}

def matrix (μ : Layer V m → Prob V) (s d : ℕ) : Rows (Entry V m s) :=
  WithLp.toLp 2 (fun e => entry (μ e.1) d e.2.1 e.2.2)

private theorem as_E (p : Prob V) (d : ℕ) (z t : Tuple V s) :
    entry p d z t = p.E
      (fun g => if onTuple s g z = t then if g.support.card = d then 1 else 0 else 0) := by
  unfold entry Prob.E
  refine sum_congr rfl fun g _ => ?_
  simp only [cut,mul_ite,mul_one,mul_zero]

theorem entry_moved (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) (d : ℕ) (z t : Tuple V s) :
    entry (moved hi hm μ σ P) d z t = relabel i σ.w (matrix μ s d) (index P,z,t) := by
  rw [as_E,moved_E,relabel,walk_apply]
  refine sum_congr rfl fun h _ => ?_
  change _ = σ.w h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
      ∑ Q : Layer V m, if (onLayer i h (index P)).val ⊆ Q.val then
        entry (μ Q) d (onTuple s h z) (onTuple s h t) else 0)
  rw [← mul_assoc,mul_one_div,mul_sum]
  refine sum_congr rfl fun Q _ => ?_
  unfold ClassWalk.coeff
  split
  · rw [as_E]
    congr 1
    apply congrArg (μ Q).E
    funext g
    have hsize : (h⁻¹*g*h).support.card = g.support.card := by
      simpa only [inv_inv] using conjugate_size h⁻¹ g
    have he : onTuple s (h⁻¹*g*h) z = t ↔ onTuple s g (onTuple s h z) = onTuple s h t := by
      rw [← (onTuple s h).injective.eq_iff,← onTuple_mul,← mul_assoc,← mul_assoc,
        mul_inv_cancel,one_mul,onTuple_mul]
    rw [hsize,if_congr he rfl rfl]
  rw [zero_mul,mul_zero]

theorem pair (P : Tuple V i) (p q : Prob V) (hp : p.w 1 ≤ 1/2)
    (hn : 1 < Fintype.card V) (hs : width (Fintype.card V) ≤ Fintype.card V)
    (hp' : ∀ g, p.w g ≠ 0 → fixes P g ∧ g ∈ ball S (4*R))
    (hq' : ∀ g, q.w g ≠ 0 → fixes P g)
    (hsym : ∀ t, fixes P t → ∀ g, q.w (t*g*t⁻¹) = q.w g)
    (hns : ¬ Small S (12*R))
    (hnum : let n := Fintype.card V
            4*n*((n:ℝ)^width n*error n^2) ≤ error n ∧ error n < 1)
    (he : ∀ d ≤ Fintype.card V, ∀ z t : Tuple V (width (Fintype.card V)),
      |entry p d z t - entry q d z t| ≤ error (Fintype.card V)^2) :
    Nonempty (Witness S R P) := by
  let n := Fintype.card V
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  let a := (n:ℝ)^width n*error n^2
  obtain ⟨d,hd,hdn,hweight⟩ := choose_weight p hn hp
  have hpos : 0 < weight p d := pos_of_mul_pos_right
    (show 0 < (n:ℝ)*weight p d by linarith only [hweight]) hn0.le
  have hc : |weight p d - weight q d| ≤ a := by
    simpa only [mul_one,weight] using test_compare hs (sq_nonneg _) (he d hdn) ∅
      (by simp) (fun _ => 1) (fun _ _ _ => rfl) (by simp)
  obtain ⟨h₁,h₂⟩ := hnum
  change 4*(n:ℝ)*a ≤ error n at h₁
  have hq : 0 < weight q d := by
    apply pos_of_mul_pos_right _ hn0.le
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hn0.le
    change 1/2 ≤ (n:ℝ)*weight p d at hweight
    linarith only [h,h₁,h₂,hweight]
  have hf : 2*a ≤ error n * weight p d := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    have h := mul_le_mul_of_nonneg_left hweight (show 0 ≤ error n from (exp_pos _).le)
    linarith only [h,h₁]
  have hm : 51*n < 100*d := by
    obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    by_cases he : g.support.card = d
    · have hb : p.w g ≠ 0 := by simpa [cut,he] using hg
      have hne : g ≠ 1 := by
        intro h
        rw [h] at he
        exact hd.ne ((Perm.card_support_eq_zero.mpr (rfl : (1:Perm V) = 1)).symm.trans he)
      by_contra! hle
      exact hns ⟨g,ball_mono (by omega : 4*R ≤ 12*R) (hp' g hb).2,hne,by rw [he]; exact hle⟩
    simp [cut,he] at hg
  refine ⟨⟨conditioned p d hpos,conditioned q d hq,d,hm,?_,?_,?_,?_,?_⟩⟩
  · exact fun g hg => (hp' g (conditioned_mem hg).1).2
  · exact fun g hg => ⟨(hp' g (conditioned_mem hg).1).1,(conditioned_mem hg).2⟩
  · exact fun g hg => ⟨hq' g (conditioned_mem hg).1,(conditioned_mem hg).2⟩
  · intro t ht g
    simp only [conditioned,cut,conjugate_size,hsym t ht g]
  · intro U hu f hf' hb
    exact condition_compare hpos hq hc hf f hb
      (test_compare hs (sq_nonneg _) (he d hdn) U hu f hf' hb)

end
end Hexagon.Anchor

end

-- HexLastPath.lean
section

/-! # Alternating two palettes

A vertex of a simple path touches at most one colour in each palette.
At a shared vertex of two paths, at most one colour is unavailable.
The colours are drawn independently only once, for the entire construction.
-/
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree Complement
noncomputable section
abbrev Shade := Fin 50000
abbrev Colour := Bool × Shade
abbrev Board (V : Type) := Colour → Perm V

variable {V : Type} [Fintype V] [DecidableEq V]

structure Path (V : Type) [Fintype V] [DecidableEq V] where
  used : Finset V
  x : V
  phase : Bool
  seen : Colour → Trace V

namespace Path

def start (x : V) : Path V := ⟨{x},x,false,fun _ => Trace.nil V⟩

def next (B : Path V) (j : Shade) (y : V) : Path V :=
  let c := (B.phase,j)
  ⟨insert y B.used,y,!B.phase,
    fun k => if k = c then (B.seen c).push B.x y else B.seen k⟩

structure Ok (B : Path V) (X : Finset V) (L : ℝ) : Prop where
  mem : B.x ∈ B.used
  sub : B.used ⊆ X
  len : (B.used.card:ℝ) ≤ L
  small : ∀ c, (B.seen c).seen ⊆ B.used
  fresh : ∀ j, B.x ∉ (B.seen (B.phase,j)).seen
  uniq : ∀ a x, ∃ j₀ : Shade, ∀ j, x ∈ (B.seen (a,j)).seen → j = j₀

variable {X : Finset V} {L : ℝ} {B : Path V}

theorem initial {x : V} (hx : x ∈ X) {l : ℝ} (hl : 1 ≤ l) : (start x).Ok X l := by
  refine ⟨by simp [start],by simpa [start] using hx,by simpa [start] using hl,?_,?_,?_⟩
  · simp [start,Trace.nil]
  · simp [start,Trace.nil]
  · intro _ _
    exact ⟨0,by simp [start,Trace.nil]⟩

theorem Ok.next (h : B.Ok X L) (j : Shade) {y : V} (hy : y ∈ X \ B.used) :
    (B.next j y).Ok X (L+1) := by
  obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
  let c := (B.phase,j)
  refine ⟨mem_insert_self _ _,insert_subset hy h.sub,?_,?_,?_,?_⟩
  · change ((insert y B.used).card:ℝ) ≤ _
    rw [card_insert_of_notMem hny,Nat.cast_add,Nat.cast_one]
    exact add_le_add h.len le_rfl
  · intro k z hz
    by_cases hk : k = c
    · subst k
      change z ∈ (if c = c then (B.seen c).push B.x y else B.seen c).seen at hz
      rw [if_pos rfl] at hz
      obtain rfl|hz := mem_insert.mp hz
      · exact mem_insert_of_mem h.mem
      obtain rfl|hz := mem_insert.mp hz
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (h.small c hz)
    · change k ≠ (B.phase,j) at hk
      exact mem_insert_of_mem (h.small k (by simpa only [Path.next,if_neg hk] using hz))
  · intro k
    have he : (!B.phase,k) ≠ c := by simp [c]
    change (!B.phase,k) ≠ (B.phase,j) at he
    simpa only [Path.next,if_neg he] using
      (show y ∉ (B.seen (!B.phase,k)).seen from fun hh => hny (h.small _ hh))
  intro a z
  obtain ⟨t,ht⟩ := h.uniq a z
  by_cases he : z = B.x ∨ z = y
  · by_cases ha : a = B.phase
    · subst a
      refine ⟨j,fun k hk => ?_⟩
      by_contra hne
      have hc : (B.phase,k) ≠ c := by simp [c,hne]
      change (B.phase,k) ≠ (B.phase,j) at hc
      have hz : z ∈ (B.seen (B.phase,k)).seen := by simpa only [Path.next,if_neg hc] using hk
      rcases he with rfl|rfl
      · exact h.fresh k hz
      · exact hny (h.small _ hz)
    · refine ⟨t,fun k hk => ht k ?_⟩
      have hc : (a,k) ≠ c := by simp [c,ha]
      change (a,k) ≠ (B.phase,j) at hc
      simpa only [Path.next,if_neg hc] using hk
  · refine ⟨t,fun k hk => ht k ?_⟩
    simp only [Path.next] at hk
    split at hk
    · rename_i hc
      rw [hc]
      simpa [Trace.push,(not_or.mp he).1,(not_or.mp he).2] using hk
    · exact hk

def cell (A B : Path V) (c : Colour) := (A.seen c).both (B.seen c)
def dens (p : Prob V) (A B : Path V) (b : Board V) :=
  ∏ c, p.w (b c) * (A.cell B c).test (b c)
def mass (p : Prob V) (A B : Path V) := ∑ b, dens p A B b

theorem dens_nn (p : Prob V) (A B : Path V) (b : Board V) :
    0 ≤ dens p A B b :=
  prod_nonneg fun c _ => mul_nonneg (p.nonneg _) ((A.cell B c).nn _)

theorem mass_nn (p : Prob V) (A B : Path V) : 0 ≤ mass p A B :=
  sum_nonneg fun b _ => dens_nn p A B b

theorem mass_eq (p : Prob V) (A B : Path V) :
    mass p A B = ∏ c, (A.cell B c).val p :=
  (Fintype.prod_sum (κ := fun _ : Colour => Perm V)
    (fun c g => p.w g * (A.cell B c).test g)).symm

theorem mass_start (p : Prob V) (x : V) : mass p (start x) (start x) = 1 := by
  rw [mass_eq]
  simp [cell,start,Trace.val,Trace.nil,Trace.both,Prob.E_const]

theorem dens_next (p : Prob V) (A B : Path V) (j : Shade) (y : V) (b : Board V) :
    dens p A (B.next j y) b = if b (B.phase,j) B.x = y then dens p A B b else 0 := by
  let c := (B.phase,j)
  split
  · rename_i he
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k = c
    · subst k
      simp [cell,next,Trace.both,Trace.push,c,he]
    change k ≠ (B.phase,j) at hk
    simp only [cell,next,if_neg hk,Trace.both]
  · rename_i he
    apply prod_eq_zero (mem_univ c)
    simp [cell,next,c,Trace.both,Trace.push,he]

theorem dens_swap (p : Prob V) (A B : Path V) (b : Board V) :
    dens p A B b = dens p B A b := by
  refine prod_congr rfl fun k _ => ?_
  change _ * ((A.seen k).test _ * (B.seen k).test _) =
    _ * ((B.seen k).test _ * (A.seen k).test _)
  rw [mul_comm ((A.seen k).test _)]

theorem mass_next (p : Prob V) (A B : Path V) (j : Shade) :
    let c := (B.phase,j)
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ mass p A B = a*(A.cell B c).val p ∧
      ∀ y, mass p A (B.next j y) = a*((A.cell B c).push B.x y).val p := by
  intro c
  let a := ∏ k ∈ univ.erase c, (A.cell B k).val p
  refine ⟨a,prod_nonneg (fun k _ => (A.cell B k).pos _),?_,?_,?_⟩
  · exact prod_le_one (fun k _ => (A.cell B k).pos _) (fun k _ => (A.cell B k).bound _)
  · rw [mass_eq]
    exact (prod_erase_mul _ _ (mem_univ c)).symm
  intro y
  rw [mass_eq,← prod_erase_mul _ _ (mem_univ c)]
  refine congrArg₂ (fun a b : ℝ => a*b) ?_ ?_
  · refine prod_congr rfl fun k hk => ?_
    have h : k ≠ c := (mem_erase.mp hk).1
    change k ≠ (B.phase,j) at h
    simp only [cell,next,if_neg h]
  · unfold Trace.val Prob.E
    refine sum_congr rfl fun g _ => ?_
    simp [cell,next,c,Trace.push,Trace.both,mul_ite]

end Path
end
end Hexagon.Route




/-! # Integrating a continuation over the exposed arrows

The same expectation can score a terminal vertex, the total
surviving mass, and two paths with a common terminal vertex.
-/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree Complement Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def travel (X : Finset V) (a : ℝ) (b : Board V) (f : V → ℝ) : ℕ → Path V → ℝ
  | 0, B => f B.x
  | r+1, B => a * ∑ j : Shade, ∑ y ∈ X \ B.used,
      if b (B.phase,j) B.x = y then travel X a b f r (B.next j y) else 0

def run (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V)
    (r : ℕ) (f : Board V → V → ℝ) :=
  ∑ b, dens p A B b * travel X a b (f b) r B

def total (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V) :=
  travel X a b (fun _ => 1) r B

def row (X : Finset V) (a : ℝ) (b : Board V) (r : ℕ) (B : Path V) (v : V) :=
  travel X a b (fun z => if z = v then 1 else 0) r B

theorem run_succ (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V)
    (r : ℕ) (f : Board V → V → ℝ) :
    run p X a A B (r+1) f = a * ∑ j : Shade, ∑ y ∈ X \ B.used,
      run p X a A (B.next j y) r f := by
  unfold run
  simp only [travel,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  rw [dens_next]
  split <;> ring

theorem run_zero (p : Prob V) (X : Finset V) (a : ℝ) (A B : Path V) (f : V → ℝ) :
    run p X a A B 0 (fun _ => f) = mass p A B * f B.x := by
  simp only [run,travel,mass,sum_mul]

theorem travel_apply (X : Finset V) (a : ℝ) (b : Board V) (B : Path V)
    (r : ℕ) (f : V → ℝ) :
    travel X a b f r B = ∑ z, row X a b r B z * f z := by
  induction r generalizing B with
  | zero => simp [row,travel]
  | succ r ih =>
    simp only [row,travel,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : b (B.phase,j) B.x = y
    · simp only [he,↓reduceIte,← mul_sum]
      exact congrArg (a * ·) (ih _)
    · simp [he]

theorem row_sum (X : Finset V) (a : ℝ) (b : Board V) (B : Path V) (r : ℕ) :
    ∑ z, row X a b r B z = total X a b r B := by
  simpa only [total,mul_one] using
    (travel_apply X a b B r (fun _ => 1)).symm

theorem both (p : Prob V) (X : Finset V) (a l : ℝ) (A B : Path V) (r : ℕ) :
    run p X a A B 0 (fun b y => travel X a b (fun z => 1+if z=y then l else 0) r A) =
      run p X a B A r (fun _ z => 1+if z=B.x then l else 0) := by
  unfold run
  refine sum_congr rfl fun b _ => ?_
  simp only [travel,dens_swap p A B]

theorem paired (p : Prob V) (X : Finset V) (a l : ℝ) (B : Path V) (r : ℕ) :
    run p X a B B r (fun b y => travel X a b (fun z => 1+if z=y then l else 0) r B) =
      ∑ b, dens p B B b *
        ((total X a b r B)^2 + l * ∑ z, (row X a b r B z)^2) := by
  unfold run
  refine sum_congr rfl fun b _ => congrArg (fun z => dens p B B b*z) ?_
  let t := total X a b r B
  let f := row X a b r B
  have he (y) : travel X a b (fun z => 1+if z=y then l else 0) r B = t + f y*l := by
    rw [travel_apply]
    simp only [mul_add,mul_one,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
      mem_univ,↓reduceIte,row_sum]
    rfl
  rw [travel_apply]
  simp only [he,mul_add,sum_add_distrib,← sum_mul,row_sum]
  change t*t + (∑ z, f z * (f z*l)) = t^2 + l * ∑ z, (f z)^2
  rw [pow_two,mul_sum]
  exact congrArg (t*t + ·) (sum_congr rfl fun z _ => by ring)

end
end Hexagon.Route.Path

end

-- HexLastPrice.lean
section

/-! # Costs for a walk with two alternating palettes -/
namespace Hexagon.Route
open Real Anchor
noncomputable section

structure Costs (n : ℕ) (N : ℝ) where
  L : ℝ
  r : ℕ
  u : ℝ
  bonus : ℝ
  toll : ℕ → ℝ
  log_eq : L = log n
  large : 10^16 ≤ L
  len : (r:ℝ)+1 ≤ 2*L
  size : 100*L ≤ N
  u_pos : 0 < u
  u_small : u ≤ 1/10^6
  charge : (r:ℝ)*u ≤ 1/10^6
  scaled : u*N = 100*L
  fine : ∀ j, 20*N*error n + 2*N*toll j ≤ u*toll (j+1)
  toll_nn : ∀ j, 0 ≤ toll j
  small : toll (2*r) ≤ 1/10^6
  start : 0 < bonus
  payment : u*bonus ≤ 1/10^6
  decay : bonus*(1/10)^r ≤ 1/10^6
  count : 4*N ≤ (log n)^2*bonus

variable {n : ℕ} {N : ℝ}

theorem costs (hn : 0 < (n:ℝ)) (hbig : 10^16 ≤ log n)
    (hN : (n:ℝ) ≤ 2*N) (hu : N ≤ n) : Nonempty (Costs n N) := by
  let L := log n
  change 10^16 ≤ L at hbig
  have hl : 0 < L := by linarith only [hbig]
  have hp : 0 < N := by linarith only [hn,hN]
  have hn' : 100 ≤ (n:ℝ) := by
    have h : L ≤ (n:ℝ)-1 := log_le_sub_one_of_pos hn
    linarith only [h,hbig]
  have hh : 10^14*L^2 ≤ N := by
    have hx : (L/4)^4 ≤ (n:ℝ) := calc
      _ ≤ exp (L/4)^4 := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (L/4)]) _
      _ = _ := by rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(L/4) = log n by unfold L; push_cast; ring,exp_log hn]
    linarith only [hx,hN,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hbig 2) (sq_nonneg L),sq_nonneg L]
  have hsq : L ≤ L^2 := by nlinarith only [hbig]
  let r := ⌈L⌉₊
  let u := 100*L/N
  let v := N/(10^8*L)
  let t (j : ℕ) := ((n:ℝ)^3)^j * error n
  have hr : L ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ)+1 ≤ 2*L := by
    have h : (r:ℝ) < L+1 := Nat.ceil_lt_add_one hl.le
    linarith only [h,hbig]
  have he : u*N = 100*L := div_mul_cancel₀ _ hp.ne'
  have h0 : 0 < u := by unfold u; positivity
  have h1 : u ≤ 1/10^6 := (mul_le_mul_iff_left₀ hp).mp (by linarith only [hh,he,hsq,hl])
  have ht (j : ℕ) : error n ≤ t j := le_mul_of_one_le_left (exp_pos _).le
    (one_le_pow₀ (one_le_pow₀ (by linarith only [hn'] : 1 ≤ (n:ℝ))))
  have ht0 (j : ℕ) : 0 ≤ t j := (exp_pos _).le.trans (ht j)
  refine ⟨⟨L,r,u,v,t,rfl,hbig,hr',by linarith only [hh,hsq,hl],h0,h1,?_,he,?_,ht0,?_,
    by unfold v; positivity,?_,?_,?_⟩⟩
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [mul_assoc,he]
    linarith only [hh,mul_le_mul_of_nonneg_right hr' hl.le,hl,sq_nonneg L]
  · intro j
    have hnu : 1 ≤ u*n := by linarith only [he,mul_le_mul_of_nonneg_left hu h0.le,hbig]
    have h2 : 22*N ≤ u*(n:ℝ)^3 := by
      linarith only [mul_le_mul_of_nonneg_right hnu (by positivity : 0 ≤ (n:ℝ)^2),
        mul_le_mul_of_nonneg_right hn' hn.le,hu,hn]
    rw [show t (j+1) = (n:ℝ)^3*t j by unfold t; rw [pow_succ]; ring]
    linarith only [mul_le_mul_of_nonneg_right h2 (ht0 j),mul_le_mul_of_nonneg_left (ht j) hp.le]
  · have hx : t (2*r) = exp (L*3*(2*r)-1000*L^2) := by
      unfold t error
      rw [exp_sub,show L*3*(2*r) = ((↑(2*r:ℕ):ℝ))*((↑(3:ℕ):ℝ)*log n) by unfold L; push_cast; ring,
        exp_nat_mul,exp_nat_mul,exp_log hn,neg_mul,exp_neg,div_eq_mul_inv]
    rw [hx]
    let z := L*3*(2*r)-1000*L^2
    have hz : z ≤ -10^6 := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_right hr' hl.le,hsq,hbig]
    rw [show L*3*(2*r)-1000*L^2 = -(-z) by unfold z; ring,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hz,add_one_le_exp (-z)])
  · unfold v
    rw [← mul_div_assoc,he,div_le_iff₀ (by positivity)]
    linarith only [hl]
  · have hx : (1/10:ℝ)^r ≤ 1/(n:ℝ) := by
      calc
        _ ≤ exp (-1)^r := pow_le_pow_left₀ (by norm_num) (by
          rw [exp_neg,← one_div]
          exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [exp_one_lt_three])) _
        _ ≤ exp (-L) := by rw [← exp_nat_mul,exp_le_exp]; linarith only [hr]
        _ = _ := by rw [exp_neg,exp_log hn,one_div]
    have hv : v ≤ (n:ℝ)/10^6 :=
      (div_le_div_of_nonneg_left hp.le (by norm_num)
        (by linarith only [hbig] : (10:ℝ)^6 ≤ 10^8*L)).trans
        (div_le_div_of_nonneg_right hu (by norm_num))
    exact (mul_le_mul hv hx (by positivity) (by positivity)).trans_eq (by field_simp)
  · change 4*N ≤ L^2*(N/(10^8*L))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbig (mul_pos hp hl).le,mul_pos hp hl]

namespace Costs
variable (c : Costs n N)

def a (j : ℕ) : ℝ := 1 + 3*j*c.u + 3/10^6*(1 - (1/10)^j)
def b (j : ℕ) : ℝ := 1/10000 + c.bonus*(1/10)^j
def up (j : ℕ) : ℝ := 1 + 2*j*c.u
def down (j : ℕ) : ℝ := 1 - j*c.u

theorem power (j : ℕ) : 0 ≤ (1/10:ℝ)^j ∧ (1/10:ℝ)^j ≤ 1 :=
  ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem pos (j : ℕ) : 1 ≤ c.a j ∧ 0 ≤ c.b j ∧ 0 ≤ c.up j := by
  have hu := c.u_pos
  have hv := c.start
  unfold a b up
  exact ⟨by linarith only [(power j).2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hu.le],
    by positivity,by positivity⟩

theorem limits (j : ℕ) (hj : j ≤ c.r) :
    c.a j ≤ 1+1/100000 ∧ c.up j ≤ 1+1/100000 ∧ 1-1/100000 ≤ c.down j := by
  have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) c.u_pos.le).trans c.charge
  unfold a up down
  constructor
  · linarith only [h,(power j).1]
  constructor <;> linarith only [h]

theorem recurrence (j : ℕ) (hj : j ≤ c.r) :
    c.a j*(1+c.u) + c.b j*c.u ≤ c.a (j+1) ∧
    (c.a j+c.b j)*(2/50000) ≤ c.b (j+1) ∧
    (1+c.u)*c.up j ≤ c.up (j+1) ∧
    c.down (j+1) ≤ (1-c.u)*c.down j := by
  have hu := c.u_pos
  obtain ⟨ha,hb,_⟩ := c.limits j hj
  have hv := c.start
  have ht := (power j).1
  refine ⟨?_,?_,?_,?_⟩
  · have hx := mul_le_mul_of_nonneg_right ha hu.le
    have hy := mul_le_mul_of_nonneg_right c.payment ht
    have hz : c.a (j+1) = c.a j + 3*c.u + 27/10^7*(1/10)^j := by
      unfold a
      rw [Nat.cast_succ,pow_succ]
      ring
    rw [hz]
    unfold b
    linarith only [hx,hy,ht,hu]
  · unfold b
    rw [pow_succ]
    linarith only [ha,mul_nonneg hv.le ht]
  · have he : c.up (j+1) = c.up j + 2*c.u := by unfold up; rw [Nat.cast_succ]; ring
    linarith only [he,mul_le_mul_of_nonneg_left hb hu.le,hu]
  · unfold down
    rw [Nat.cast_succ]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg c.u)]

theorem combined : (c.a c.r + c.b c.r)*c.up c.r*(1+c.toll (2*c.r)) ≤ 1+1/1000 ∧
    1-1/1000 ≤ c.down c.r*(1-c.toll (2*c.r)) := by
  obtain ⟨ha,hb,hc⟩ := c.limits c.r le_rfl
  have hx : c.a c.r+c.b c.r ≤ 1+1/1000/2 := by unfold b; linarith only [ha,c.decay]
  have hy : 1+c.toll (2*c.r) ≤ 1+1/10^6 := by linarith only [c.small]
  have hz : 1-1/10^6 ≤ 1-c.toll (2*c.r) := by linarith only [c.small]
  have hp := (c.pos c.r).2.2
  have ht := c.toll_nn (2*c.r)
  constructor
  · exact (mul_le_mul (mul_le_mul hx hb hp (by norm_num)) hy (by positivity) (by norm_num)).trans
      (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul hc hz (by norm_num) (by linarith only [hc]))

end Costs
end
end Hexagon.Route

end

-- HexLastSeven.lean
section

/-! # Random short words fixing a prefix

The retained law matches all local tests on almost every prefix.
Conditioning on one movement count costs at most a factor 4n in
accuracy and gives the model and the actual word the same speed. -/
namespace Hexagon.Anchor
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer Induct Sixteen
noncomputable section

theorem seven : LemmaSeven := by
  intro V _ _ S n h R _ ht hr hns i hi
  let L := log n
  let T := exponent S R
  let D := mark n
  let s := width n
  let m := ⌊T-1⌋₊
  have hn : 1 < n := lt_of_lt_of_le (by decide) h.nine_le
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hbig := long_log hl h.logs
  have hs : (s:ℝ) ≤ 11*L :=
    (Nat.ceil_lt_add_one (show 0 ≤ 10*L by positivity)).le.trans (by linarith only [hL])
  obtain ⟨hlog,hpow⟩ := Last.threshold hL ht
  have h3 : L^3 ≤ T := (pow_le_pow_right₀
      (by linarith only [hL] : 1 ≤ L) (by decide : 3 ≤ 4)).trans hpow
  obtain ⟨him,hmp,hgap⟩ := gap hbig h3 hlog (rfl : m = ⌊T-1⌋₊) hi
  have hmt : (m:ℝ) ≤ T-1 := Nat.floor_le (by
    linarith only [h3,pow_le_pow_left₀ (by norm_num) hL 3])
  have hmn : m ≤ n := Nat.cast_le.mp
    ((hmt.trans (sub_le_self _ zero_le_one)).trans (exp_upper S R h.nine_le))
  have hdn : D ≤ n := (mark_bounds h).2.2.1
  obtain ⟨hsd,hdec⟩ := decay hbig hs (show L^4 ≤ (D:ℝ) from Nat.le_ceil _) hmp hgap
  obtain ⟨hcost,hcost'⟩ := costs hp hbig hs (by positivity) hdec
  obtain ⟨σ,hσ,hinv,hmix⟩ := hr
  let μ := (kernel S R : Layer V m → Prob V)
  let A := matrix μ s
  have ha (d : ℕ) (e : Entry V m s) : |A d e| ≤ 1 := entry_le (μ e.1) d e.2.1 e.2.2
  obtain ⟨G,hG,he⟩ := concentration him hmn hsd hdn σ hinv hmix A ha (error n)
    (error n^2) (pow_pos (exp_pos _) _) hcost
  refine ⟨G,hG,fun P hP => ?_⟩
  let p := moved him hmn μ σ P
  let q := moved him hmn μ (Prob.unif V) P
  have hp1 : p.w 1 ≤ 1/2 := by
    refine (moved_one (S:=S) (R:=R) him hmn σ P hn).trans ?_
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1 ≤ (n:ℝ) := by linarith only [hn']
    have hx := rpow_le_rpow_of_exponent_le h₁ (show (m:ℝ)-T ≤ -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hx
    exact hx.trans (one_div_le_one_div_of_le (by norm_num) hn')
  refine pair P p q hp1 hn (by change s ≤ n; omega) ?_ ?_
    (moved_symm him hmn μ P) hns hcost' ?_
  · intro g hg
    have hx := moved_mem (R:=R) him hmn h.symm σ P g hg
    exact ⟨hx.1,hx.2 hσ⟩
  · exact fun g hg => (moved_mem (R:=R) him hmn h.symm (Prob.unif V) P g hg).1
  · intro d hd z t
    unfold p q
    rw [entry_moved,entry_moved]
    exact he P hP d hd z t

end
end Hexagon.Anchor

end

-- HexLastTall.lean
section

/-! # Growth from a large fixed set

The gain is quadratic in log log n. The lower bound on the degree
of a possible recursive call need only be linear in log log n. -/
namespace Hexagon.Early
open Induct Real Equiv Finset WordBall Sixteen LowDegree BoundaryDecay
noncomputable section

def cap (L : ℝ) := exp ((log L)^2)

theorem logs_small {L : ℝ} (hl : 0 < L) (ha : 100000 ≤ log L) :
    10^8*(log L)^2 ≤ L := by
  let a := log L
  change 100000 ≤ a at ha
  have hp : 0 < a := by linarith only [ha]
  calc
    _ ≤ (a/6)^6 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 4) (sq_nonneg a)
      change 10^8*a^2 ≤ _
      linarith only [h,sq_nonneg a]
    _ ≤ exp (a/6)^6 := pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (a/6)]) _
    _ = L := by rw [← exp_nat_mul,show (↑(6:ℕ):ℝ)*(a/6) = log L by unfold a; push_cast; ring,exp_log hl]

theorem logs_le {L : ℝ} (hl : 0 < L) (ha : 100000 ≤ log L) :
    (log L)^2 ≤ L := by
  linarith only [logs_small hl ha,sq_nonneg (log L)]

theorem cap_bounds (n : ℕ) (hn : 0 < (n:ℝ)) (hl : 0 < log n) (ha : 100000 ≤ log (log n)) :
    log n^20 ≤ cap (log n) ∧ cap (log n) ≤ (n:ℝ)^((999:ℝ)/1000) := by
  unfold cap
  constructor
  · rw [← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
    nlinarith only [ha]
  rw [rpow_def_of_pos hn,exp_le_exp]
  linarith only [logs_small hl ha,hl]

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W D : ℕ} {H : ℝ}

def Few (S : Finset (Perm V)) (W : ℕ) :=
  let L := log (Fintype.card V)
  ∀ g ∈ ball S (rad W L 32), g ≠ 1 → ((fixed g).card:ℝ) ≤ cap L

private theorem max_fixed (h : ¬ Few S W) (hc : Capped S (rad W (log (Fintype.card V)) 32)) :
    let n := Fintype.card V
    let L := log n
    ∃ w ∈ ball S (rad W L 32), cap L ≤ ((fixed w).card:ℝ) ∧
      ((fixed w).card:ℝ) ≤ (n:ℝ)^((999:ℝ)/1000) ∧
      ∀ g ∈ ball S (rad W L 32), g ≠ 1 → ((fixed g).card:ℝ) ≤ (fixed w).card := by
  classical
  intro n L
  change ¬ (∀ g ∈ ball S (rad W L 32), g ≠ 1 → ((fixed g).card:ℝ) ≤ cap L) at h
  push Not at h
  obtain ⟨g,hg,he,hg'⟩ := h
  let E := (ball S (rad W L 32)).erase 1
  have hm : g ∈ E := mem_erase.mpr ⟨he,hg⟩
  obtain ⟨w,hw,hmax⟩ := E.exists_max_image (fun y => ((fixed y).card:ℝ)) ⟨g,hm⟩
  obtain ⟨hne,hb⟩ := mem_erase.mp hw
  exact ⟨w,hb,hg'.le.trans (hmax g hm),hc _ hb hne,
    fun y hy hne' => hmax y (mem_erase.mpr ⟨hne',hy⟩)⟩

theorem two_rad (W : ℕ) {L : ℝ} (hl : 100000000 ≤ L) {a : ℕ} (ha : 0 < a) :
    2*W ≤ rad W L a := by
  simpa only [rad,pow_zero,mul_one] using rad_factor W hl (by decide : 2 ≤ 100000000) ha

theorem tall (h : Frame S) (hH : 10^30 ≤ H) (hT : H*log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ 5*log (Fintype.card V)^4)
    (hno : NoSmall S (rad W (log (Fintype.card V)) 100))
    (hr : Sixteen.Ready S (rad W (log (Fintype.card V)) 10) ⌊(1-eta)*exponent S W⌋₊)
    (hc : ¬ Few S W) :
    let n := Fintype.card V
    let L := log n
    (1/10^22)*(log L*log L) ≤ (log (exponent S (rad W L 100))-log (exponent S W))*L ∨
      Child S (rad W L 40) H (19*log L) := by
  intro n L
  let T := exponent S W
  have hL : 100000000 ≤ L := h.large
  have ha : 100000 ≤ log L := h.logs
  have hl : 0 < L := h.pos
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 9).trans_le h.nine_le)
  have hb : 10^30*L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  have hp : 0 < T := by linarith only [hb,hl]
  have hsm : log L*log L ≤ L := by rw [← sq]; exact logs_le hl ha
  have hnn : 0 ≤ log L*log L := by rw [← sq]; exact sq_nonneg _
  have child {x : ℝ} (hx : 19*log L ≤ x) (hd : Child S (rad W L 40) H x) :
      Child S (rad W L 40) H (19*log L) := by
    obtain ⟨Y,P,hy,hy',hlo,hh⟩ := hd
    exact ⟨Y,P,hy,hy',hx.trans hlo,hh⟩
  by_cases hcap : Capped S (rad W L 32)
  swap
  · rcases high_growth h.symm hL hH hT (ht.trans (threshold n hL).2.1) hno hr hcap with hu|hd
    · left
      apply log_gap hl hp hnn hsm
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hl.le)
      linarith only [mul_le_mul_of_nonneg_left hsm hp.le]
    · exact Or.inr (child (threshold n hL).2.2 hd)
  obtain ⟨w,hw,hlo,hup,hf⟩ := max_fixed hc hcap
  let F : ℝ := (fixed w).card
  have hF : L^20 ≤ F := (cap_bounds n hn hl ha).1.trans hlo
  have hb' : 100000*L ≤ T := by linarith only [hb,hl]
  obtain ⟨_,hk,hu,hloss,_⟩ := first_sizes n T F hL hb ht hF hup
  obtain ⟨σ,hσ,hi,hmix⟩ := hr
  obtain ⟨R,u,hR,hus,hmin⟩ := lemma_ten_one h.symm (narrow hno (rad_base W _ hL)) hL hb' ht
    rfl hF hup (fun g hg => hf g (ball_mono (two_rad W hL (by decide : 0 < 32)) hg)) hσ hi hmix
  have hu' := first_radius hL (by norm_num : (1010:ℝ) ≤ 10^7) (by decide : 5 ≤ 6) hR
  have hlog : (log L)^2 ≤ log F := (le_log_iff_exp_le ((exp_pos _).trans_le hlo)).mpr hlo
  have hlow : 19*log L ≤ (log L)^2/2 := by nlinarith only [ha]
  have hlow' : (log L)^2/2 ≤ (9999/10000 : ℝ)*log F := by
    linarith only [hlog,sq_nonneg (log L)]
  rcases many_fixed h.symm w (ball_mono (rad_mono W hL (by decide : 32 ≤ 40)) hw)
      hL hH hT (by linarith only [hlow,ha] : 10 ≤ (log L)^2/2) hlow' hup hk hu hloss
      (by
        intro p q
        obtain ⟨g,hg,hpq⟩ := reach_mass hus hmin p q
        exact ⟨g,ball_mono (hu'.trans (rad_mono W hL (by decide))) hg,hpq⟩) with hg|hd
  · left
    apply log_gap hl hp hnn hsm
    change T*L + _ ≤ log (ball S (rad W L 100)).card/L*L
    rw [div_mul_cancel₀ _ hl.ne']
    refine le_trans ?_ (hg.trans (log_ball_mono S (rad_factor W hL (by decide) (by decide))))
    linarith only [mul_nonneg hp.le hnn]
  · exact Or.inr (child hlow hd)

end
end Hexagon.Early

end

-- HexObserveRelation.lean
section

/-! # Lemma 2 from the label scheme and matrix estimates

No additional separation, sampling, moment or reconstruction hypotheses
are needed. The constants have slack compared with the label budget.
-/
namespace Hexagon.Observe
open Finset Equiv Four LowDegree Law Real
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {ξ ν : Prob V}
    {t θ a b : ℝ} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

set_option exponentiation.threshold 1600 in
theorem relation_atom (S : Scheme V) (D : MatrixInput ν θ a b G K H)
    (hn : 100 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hr : r ≤ Fintype.card V) (hξ : Five.Strong ξ 6) (hν : Five.Separated ν)
    (ht : 1 ≤ t) (hθ : 0 < θ) (hz : 1/10^12 ≤ t*θ)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hu : ∀ i, ((S.U i).card:ℝ) ≤ t)
    (hmean : t - (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ t/10^6)
    (hmξ : S.transport ξ ≤ t/10^1500) (hmν : S.transport ν ≤ t/10^1500)
    (hK : (Fintype.card S.K:ℝ) ≤ 10^25*log (Fintype.card V))
    (hR : (r:ℝ) ≤ 10^25*log (Fintype.card V)) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  have hn' : 0 < Fintype.card V := by omega
  have hm : t/10^1500 ≤ t/10^26 := div_le_div_of_nonneg_left (zero_le_one.trans ht)
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide))
  have hsum : S.transport ξ + S.transport ν ≤ t/10^25 := by
    linarith only [hmξ.trans hm,hmν.trans hm,ht]
  have hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (S.nn i)).trans ?_
    rw [← sum_mul,S.total,one_mul]
    linarith only [ht]
  have hlen : (Fintype.card S.K:ℝ) + Fintype.card (Fin r) ≤
      10^30*log (Fintype.card V) := by
    rw [Fintype.card_fin]
    linarith only [hK,hR,hl]
  refine kernel_atom (J := Tuple V r) (R := Fin r) S prefixWeight (fun X => X)
    (fun X => center (G X)) K hn hl hξ hν
    (fun _ => by unfold prefixWeight; positivity) (prefix_total hr)
    ht hθ.le hz hlen (fun X => sum_center (G X))
    (fun X => center_bound (D.entries X)) ?_ D.centered
    (fun Y => (D.bounded Y).control hn') hsize hsum
    (D.mean_discrepancy hn' hθ.le) (D.spread S hn hr hξ ht hθ ht' hu hmean)
  intro X x p
  exact (center_squares (G X) x p).trans (D.squares X x p)

end Hexagon.Observe

end

-- HexOrderChoosePower.lean
section

/-! # A power with enough fixed points and controlled short conjugates

The exclusion of small supports is needed only for the chosen power
itself. Its conjugates fit in a single enlarged word ball.
-/
namespace HexOrder
open Hexagon Finset Equiv Real WordBall Seventeen
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W R Q : ℕ} {a : Perm X} {A C : ℝ}

lemma short_turns (s : Ready S) (hw : 1 ≤ W) (ha : a ∈ ball S W)
    (hq : Q ≤ (Fintype.card X)^(R+1)) :
    ShortTurns S (W*(Fintype.card X)^(R+41)) (a^Q) := by
  let n := Fintype.card X
  have hn : 3 ≤ n := le_trans (by decide) s.degree
  have hn' : 0 < n := by omega
  have h₁ : n^40 ≤ W*n^(R+40) :=
    (Nat.pow_le_pow_right hn' (by omega : 40 ≤ R+40)).trans
      (le_mul_of_one_le_left (Nat.zero_le _) hw)
  have h₂ : W*Q ≤ W*n^(R+40) :=
    Nat.mul_le_mul_left _ (hq.trans (Nat.pow_le_pow_right hn' (by omega)))
  intro g hg
  refine ball_mono ?_ (WordBall.mul_mem (WordBall.mul_mem hg (word_power ha Q))
    (WordBall.inv_mem s.symm hg))
  calc
    n^40 + W*Q + n^40 ≤ 3*(W*n^(R+40)) := by omega
    _ ≤ n*(W*n^(R+40)) := Nat.mul_le_mul_right _ hn
    _ = W*n^(R+41) := by rw [pow_succ n (R+40)]; ac_rfl

theorem choose_power (s : Ready S) (hc : 0 < C) (he : A = 10000*(C+1))
    (hr : 2 ≤ R) (hs : 1000000*A*log (4*R) ≤ R)
    (h₁ : 16*A ≤ log (Fintype.card X)) (h₂ : 64*(R:ℝ)^2 ≤ log (Fintype.card X))
    (hw : 1 ≤ W) (ha : a ∈ ball S W)
    (ho : (Fintype.card X)^(R+41+100) < orderOf a)
    (hnos : ¬ Small S (W*(Fintype.card X)^(R+41))) :
    ∃ Q k : ℕ, ∃ T : ℝ, 1 ≤ Q ∧ Q ≤ (Fintype.card X)^(R+41) ∧
      Frame (a^Q) ⌈C*log (Fintype.card X)⌉₊ k T ∧
      ShortTurns S (W*(Fintype.card X)^(R+41)) (a^Q) := by
  let n := Fintype.card X
  have hn : 100000000 ≤ n := le_trans (by decide) s.degree
  have hn' : 0 < n := by omega
  have hl : 100000000 ≤ log n := s.large
  have hl' : 100 ≤ log n := by linarith only [hl]
  obtain ⟨T,ht,ht',hu,hup⟩ := threshold hn' (by linarith only [he,hc] : 1 ≤ A) hl' h₁ h₂
  have hT : 10000 ≤ T := by linarith only [ht,hl,add_one_le_exp (log n/2)]
  have hT' : 0 < T := by linarith only [hT]
  obtain ⟨Q,hp,hq,hfix,hm⟩ := optimal a hT'
    (large_fixed a hr hs (le_trans (by decide) hn) hl' ht ht' hu)
  obtain ⟨k,hk,hk',hmax⟩ := window (Nat.cast_pos.mp (hT'.trans_le hfix)) (card_le_univ _)
  have hq' : Q ≤ n^(R+41) := hq.trans (Nat.pow_le_pow_right hn' (by omega))
  have hword := ball_mono (Nat.mul_le_mul_left W hq') (word_power ha Q)
  have hne : a^Q ≠ 1 := by
    intro h
    have hb := Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr h)
    exact ho.not_ge (hb.trans (hq'.trans (Nat.pow_le_pow_right hn' (by omega))))
  have hhalf : 2*((a^Q).supportᶜ).card ≤ n := by
    have hh : ¬ 100*(a^Q).support.card ≤ 51*n := fun h => hnos ⟨a^Q,hword,hne,h⟩
    rw [card_compl]
    omega
  have hpos : 0 < C*log n := mul_pos hc (by linarith only [hl])
  refine ⟨Q,k,T,hp,hq',⟨hn,Nat.ceil_pos.mpr hpos,hT,?_,hup,hfix,hhalf,hm,hk,hk',hmax⟩,
    short_turns s hw ha hq⟩
  have hceil : (⌈C*log n⌉₊:ℝ) ≤ (C+1)*log n := by
    linarith only [Nat.ceil_lt_add_one hpos.le,hl]
  rw [ht',he]
  linarith only [mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n)]

end HexOrder

end

-- HexOrderComplete.lean
section

/-! # Powers with many fixed points and the polynomial large-order alternative

Constants may depend on the desired tuple length divided by log n.
All witnesses are uniform in the degree, generating set and word radius.
-/
namespace HexOrder
open Hexagon Finset Equiv Real

private theorem sufficiently_large {A : ℝ} (ha : 1 ≤ A) :
    ∃ R d : ℕ, 2 ≤ R ∧ 1000000*A*log (4*R) ≤ R ∧
      ∀ n : ℕ, d ≤ n → 2 ≤ n ∧ 100 ≤ log n ∧ 16*A ≤ log n ∧ 64*(R:ℝ)^2 ≤ log n := by
  obtain ⟨R,hr,hs⟩ := sieve_scale A ha
  let L := max 100 (max (16*A) (64*(R:ℝ)^2))
  refine ⟨R,max 2 ⌈exp L⌉₊,hr,hs,?_⟩
  intro n hn
  obtain ⟨hn,hexp⟩ := max_le_iff.mp hn
  have h : L ≤ log n := (le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr
    (Nat.ceil_le.mp hexp)
  exact ⟨hn,(max_le_iff.mp h).1,max_le_iff.mp (max_le_iff.mp h).2⟩

/-- Lemma 15. A polynomial power has at least C √(n log n) fixed points. -/
theorem lemma_fifteen {C : ℝ} (hc : 1 ≤ C) :
    ∃ B d : ℕ, 1 ≤ B ∧ ∀ {X : Type} [Fintype X] [DecidableEq X],
      let n := Fintype.card X
      d ≤ n → ∀ a : Perm X, ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ n^B ∧
        C*√(n*log n) ≤ (((a^Q).supportᶜ).card:ℝ) := by
  have ha : 1 ≤ C^2 := one_le_pow₀ hc
  obtain ⟨R,d,hr,hs,h⟩ := sufficiently_large ha
  refine ⟨R,d,by omega,?_⟩
  intro X _ _ n hn a
  obtain ⟨hn,hl,h₁,h₂⟩ := h n hn
  obtain ⟨T,ht,he,hu,_⟩ := threshold (by omega : 0 < n) ha hl h₁ h₂
  obtain ⟨Q,hp,hq,hf⟩ := large_fixed a hr hs hn hl ht he hu
  refine ⟨Q,hp,hq,le_trans ?_ hf⟩
  apply le_of_sq_le_sq _ ((exp_pos _).trans_le ht).le
  rw [mul_pow,sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hl])),he,mul_assoc]

/-- The intermediate cycle law. The auxiliary upper bound on the order
in the definition of CycleInput is unnecessary. -/
theorem cycle_input {C : ℝ} (hc : 0 < C) : ∃ E d : ℕ, CycleInput C E 2080 d := by
  let A := 10000*(C+1)
  obtain ⟨R,d,hr,hs,h⟩ := sufficiently_large (by unfold A; linarith only [hc] : 1 ≤ A)
  refine ⟨R+41,max d (210^2080),?_⟩
  intro X _ _ S n hn s _ W hw a ha ho _ hnos
  obtain ⟨hd,hl⟩ := max_le_iff.mp hn
  obtain ⟨_,_,h₁,h₂⟩ := h n hd
  obtain ⟨Q,k,T,hp,hq,H,hturn⟩ := choose_power s hc rfl hr hs h₁ h₂ hw ha ho hnos
  exact ⟨Q,hp,hq,H.averaged s hturn hl⟩

/-- Proposition 7 in the form used by the diameter theorem. -/
theorem large_order {C : ℝ} (hc : 0 < C) : ∃ j d : ℕ, LargeOrder C j d := by
  obtain ⟨E,d,h⟩ := cycle_input hc
  exact ⟨_,_,large_order_of_cycles hc h⟩

end HexOrder

end

-- HexPrefixChain.lean
section

/-! # Counting tuple images by predicted probabilities

The probability of the final tuple is the product of the predicted
probabilities of successive images. Taking logarithms gives the
telescoping identity below.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree
noncomputable section

lemma telescope (F : ℕ → ℝ) (k : ℕ) :
    (∑ j : Fin k, (F (j.val+1) - F j.val)) = F k - F 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    ring

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

def agree (X : Tuple V k) (i : ℕ) (g h : Perm V) : Prop :=
  ∀ j : Fin k, j.val < i → g (X j) = h (X j)

instance (X : Tuple V k) (i : ℕ) (g h : Perm V) : Decidable (agree X i g h) := by
  unfold agree
  infer_instance

def fiber (X : Tuple V k) (i : ℕ) (g : Perm V) :=
  univ.filter (agree X i g)

def mass (p : Prob V) (X : Tuple V k) (i : ℕ) (g : Perm V) :=
  ∑ h ∈ fiber X i g, p.w h

def guess (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V) (y : V) :=
  (∑ h ∈ fiber X j.val g, if h (X j) = y then p.w h else 0) / mass p X j.val g

def score (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V) :=
  log ((Fintype.card V:ℝ) * guess p X j g (g (X j)))

variable (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V)

lemma mass_nn (i : ℕ) : 0 ≤ mass p X i g := sum_nonneg fun h _ => p.nonneg h

lemma mass_pos (hg : 0 < p.w g) (i : ℕ) : 0 < mass p X i g := by
  refine hg.trans_le (single_le_sum (fun h _ => p.nonneg h) ?_)
  exact mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩

lemma guess_nn (y : V) : 0 ≤ guess p X j g y := by
  apply div_nonneg _ (mass_nn _ _ _ _)
  exact sum_nonneg fun h _ => by split; exact p.nonneg h; exact le_rfl

lemma guess_total : (∑ y, guess p X j g y) ≤ 1 := by
  unfold guess
  rw [← sum_div,sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  exact div_self_le_one _

lemma guess_agree {h : Perm V} (hh : agree X j.val g h) :
    guess p X j g = guess p X j h := by
  have he : fiber X j.val g = fiber X j.val h := by
    ext a
    simp only [fiber,mem_filter,mem_univ,true_and]
    exact ⟨fun u i hi => (hh i hi).symm.trans (u i hi),
      fun u i hi => (hh i hi).trans (u i hi)⟩
  funext y
  unfold guess mass
  rw [he]

theorem guess_self :
    guess p X j g (g (X j)) = mass p X (j.val+1) g / mass p X j.val g := by
  have he : (fiber X j.val g).filter (fun h => h (X j) = g (X j)) = fiber X (j.val+1) g := by
    ext a
    simp only [fiber,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h,hj⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|ht
      · exact h i ht
      · rw [Fin.ext ht]; exact hj.symm
    · exact fun h => ⟨fun i hi => h i (by omega),(h j (by omega)).symm⟩
  rw [guess,← sum_filter,he]
  rfl

theorem sum_score (hn : 0 < (Fintype.card V:ℝ)) (hg : 0 < p.w g) :
    (∑ j : Fin k, score p X j g) =
      (k:ℝ)*log (Fintype.card V) + log (mass p X k g) := by
  have h0 : mass p X 0 g = 1 := by
    have ha : fiber X 0 g = univ := by ext h; simp [fiber,agree]
    rw [mass,ha,p.total]
  have he (i : Fin k) : score p X i g = log (Fintype.card V) +
      (log (mass p X (i.val+1) g) - log (mass p X i.val g)) := by
    have hp := mass_pos p X g hg
    rw [score,guess_self,log_mul hn.ne' (div_pos (hp _) (hp _)).ne',
      log_div (hp _).ne' (hp _).ne']
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    telescope (fun i => log (mass p X i g))]
  rw [h0,log_one,sub_zero]

end
end HexPrefix

end

-- HexPrefixCount.lean
section

/-! # A score lower bound from the support of the tuple image -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree Eleven WordBall BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {k R : ℕ} {S : Finset (Perm V)} {p : Prob V}

theorem mass_full (p : Prob V) (X : Tuple V k) (g : Perm V) :
    mass p X k g = p.imageMass X (onTuple k g X) := by
  rw [mass,fiber,sum_filter,Prob.imageMass]
  refine sum_congr rfl fun h _ => ?_
  have he : agree X k g h ↔ onTuple k h X = onTuple k g X :=
    ⟨fun a => Function.Embedding.ext fun i => (a i i.isLt).symm,
      fun a i _ => (congrArg (fun f : Tuple V k => f i) a).symm⟩
  simp only [he]

lemma reciprocal_bound (hs : p.Supported S R) (X : Tuple V k) :
    (∑ g, p.w g / mass p X k g) ≤ ((imagesOf S R X).card:ℝ) := by
  have he := p.E_image X (fun y => 1 / p.imageMass X y)
  unfold Prob.E at he
  simp only [← mul_div_assoc,mul_one] at he
  simp_rw [mass_full]
  rw [he]
  let M := imagesOf S R X
  have hu (y : Tuple V k) : p.imageMass X y / p.imageMass X y ≤
      if y ∈ M then (1:ℝ) else 0 := by
    by_cases hy : p.imageMass X y = 0
    · rw [hy,zero_div]
      split <;> norm_num
    have hm : y ∈ M := by
      by_contra hw
      apply hy
      refine sum_eq_zero fun g _ => ?_
      split
      · rename_i h
        by_contra hg
        exact hw (mem_image.mpr ⟨g,hs g hg,h⟩)
      · rfl
    simp [hm, hy]
  refine (sum_le_sum (s := univ) fun y _ => hu y).trans_eq ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

lemma image_pos (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) :
    0 < ((imagesOf S R X).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_image.mpr ⟨1,WordBall.one_mem S R,rfl⟩⟩)

lemma scalar_score (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    w - w/b/a ≤ w * (log a + log b) := by
  have h := one_sub_inv_le_log_of_pos (mul_pos ha hb)
  rw [log_mul ha.ne' hb.ne'] at h
  exact le_trans (by simp only [div_eq_mul_inv,mul_inv_rev]; exact le_of_eq (by ring) :
    w - w/b/a ≤ w * (1-(a*b)⁻¹)) (mul_le_mul_of_nonneg_left h hw)

theorem image_entropy (hs : p.Supported S R) (X : Tuple V k) :
    0 ≤ ∑ g, p.w g * (log (imagesOf S R X).card + log (mass p X k g)) := by
  let a := ((imagesOf S R X).card:ℝ)
  have ha : 0 < a := image_pos _ _ _
  have hh (g : Perm V) : p.w g - p.w g / mass p X k g / a ≤
      p.w g * (log a + log (mass p X k g)) := by
    rcases (p.nonneg g).eq_or_lt with h|h
    · simp [← h]
    exact scalar_score _ _ _ ha (mass_pos p X g h k) h.le
  refine le_trans ?_ (sum_le_sum (s := univ) fun g _ => hh g)
  rw [sum_sub_distrib,p.total,← sum_div]
  exact sub_nonneg.mpr ((div_le_one ha).mpr (reciprocal_bound hs X))

def deficit (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) :=
  (k:ℝ)*log (Fintype.card V) - log (imagesOf S R X).card

theorem deficit_nn (S : Finset (Perm V)) (R : ℕ) (X : Tuple V k) : 0 ≤ deficit S R X := by
  have h : (imagesOf S R X).card ≤ (Fintype.card V)^k := by
    apply (card_le_univ _).trans
    rw [label_card]
    exact Nat.descFactorial_le_pow _ _
  have h' := log_le_log (image_pos S R X) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,log_pow] at h'
  exact sub_nonneg.mpr h'

theorem deficit_score (hn : 0 < (Fintype.card V:ℝ)) (hs : p.Supported S R)
    (X : Tuple V k) :
    deficit S R X ≤ ∑ j : Fin k, p.E (score p X j) := by
  let a := log (imagesOf S R X).card
  have ht (g : Perm V) : (∑ j : Fin k, p.w g * score p X j g) =
      p.w g * deficit S R X + p.w g * (a+log (mass p X k g)) := by
    rcases (p.nonneg g).eq_or_lt with h|h
    · simp [← h]
    rw [← mul_sum,sum_score p X g hn h]
    unfold a deficit
    ring
  unfold Prob.E
  rw [sum_comm]
  simp_rw [ht]
  rw [sum_add_distrib,← sum_mul,p.total,one_mul]
  exact le_add_of_nonneg_right (image_entropy hs X)

end
end HexPrefix

end

-- HexPrefixDecoder.lean
section

/-! # Counting by decoding with a small mean penalty

No high probability statement about the whole table is needed.
Two messages with the same encoding must pay a penalty of at
least one at every point where their proposed images differ.
-/
namespace HexPrefix
open Real Finset Equiv Law
noncomputable section
variable {I M J : Type} [Fintype I] [Fintype M] {w : I → ℝ}
    {budget : ℝ} {cost : I → M → ℝ}

theorem decode_count (carrier : Finset J) (code : I → M → J)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ∀ i, 0 < w i → ∀ m, code i m ∈ carrier)
    (hb : 0 < budget) (hn : ∀ i m, 0 ≤ cost i m)
    (ha : ∀ m, ∑ i, w i * cost i m ≤ budget/2)
    (hd : ∀ i m r, m ≠ r → code i m = code i r → 2*budget < cost i m + cost i r) :
    Fintype.card M ≤ 2 * carrier.card := by
  have h (i : I) : w i * ((Fintype.card M:ℝ)*budget) ≤
      w i * ((carrier.card:ℝ)*budget) + ∑ m, w i * cost i m := by
    rcases (hw i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [← mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hi.le
    let G := univ.filter (fun m => cost i m ≤ budget)
    have hc : G.card ≤ carrier.card := by
      refine card_le_card_of_injOn (code i) (fun m _ => hm i hi m) ?_
      intro m h₁ r h₂ he
      by_contra hne
      exact (hd i m r hne he).not_ge (by
        rw [two_mul]
        exact add_le_add (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
    have hk (m : M) : budget ≤ (if cost i m ≤ budget then budget else 0) + cost i m := by
      split
      · exact le_add_of_nonneg_right (hn i m)
      · rename_i he
        rw [zero_add]
        exact le_of_not_ge he
    have hu := sum_le_sum (s := univ) fun m _ => hk m
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hu
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb.le) le_rfl)
  have hj := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← sum_mul,← sum_mul,ht,one_mul,one_mul,sum_comm] at hj
  have hz := sum_le_sum (s := univ) fun m _ => ha m
  rw [sum_const,card_univ,nsmul_eq_mul] at hz
  have hf : (Fintype.card M:ℝ)*budget ≤ (2*carrier.card:ℝ)*budget := by
    linarith only [hj,hz]
  exact_mod_cast le_of_mul_le_mul_right hf hb

variable {V : Type} [Fintype V] [DecidableEq V] {b : ℕ} {p : Prob V}

theorem exp_draw (f : Fin b → Perm V → ℝ) (c t : ℝ)
    (h : ∀ i, p.E (fun g => exp (f i g)) ≤ exp t) :
    (∑ H, Fifteen.draw p H * exp (c + ∑ i, f i (H i))) ≤ exp (c+b*t) := by
  have he (H : Fin b → Perm V) : Fifteen.draw p H * exp (c+∑ i, f i (H i)) =
      exp c * ∏ i, (p.w (H i) * exp (f i (H i))) := by
    rw [exp_add,Real.exp_sum,prod_mul_distrib,Fifteen.draw]
    ring
  simp_rw [he]
  rw [← mul_sum,← Fintype.prod_sum (κ := fun _ : Fin b => Perm V)
    (fun i g => p.w g * exp (f i g)),exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (prod_le_prod (s := univ) (fun i _ => sum_nonneg fun g _ =>
    mul_nonneg (p.nonneg g) (exp_pos _).le) (fun i _ => h i)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]

lemma true_score {S : Perm V → ℝ} {a : ℝ}
    (hn : ∀ g, 0 ≤ S g) (hu : ∀ g, S g ≤ 1) (ha : a/3 ≤ p.E S) :
    p.E (fun g => exp (-S g)) ≤ exp (-a/10) := by
  have hs (g : Perm V) : exp (-S g) ≤ 1 - (1/2)*S g := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (S g))
      (by linarith only [hu g] : 0 ≤ 1-(1/2)*S g)
    nlinarith only [hn g,hu g,h]
  have he : p.E (fun g => exp (-S g)) ≤ p.E (fun g => 1 - (1/2)*S g) :=
    sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hs g) (p.nonneg g)
  rw [Prob.E_sub,Prob.E_const,Prob.E_mul] at he
  have hz : 0 ≤ p.E S := sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (hn g)
  linarith only [ha,he,hz,Real.add_one_le_exp (-a/10)]

lemma true_total {S : Fin b → Perm V → ℝ} {a : ℝ}
    (hs : 1000 ≤ b*a)
    (h : ∀ i, p.E (fun g => exp (-S i g)) ≤ exp (-a/10)) :
    (∑ H, Fifteen.draw p H * exp (5 - ∑ i, S i (H i))) ≤ 1/50 := by
  have he := exp_draw (fun i g => -S i g) 5 _ h
  simp only [sum_neg_distrib,← sub_eq_add_neg] at he
  refine he.trans ?_
  have ht : (50:ℝ) ≤ exp (-(5+b*(-a/10))) := by
    linarith only [hs,Real.add_one_le_exp (-(5+b*(-a/10)))]
  rw [exp_neg] at ht
  simpa only [one_div,inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 50) ht)

lemma false_total {S : Fin b → Perm V → ℝ} {L n : ℝ}
    (hn : 0 < n) (hl : L = log n) (hL : 100 ≤ L) (hb : 100*(b:ℝ) ≤ L)
    (h : ∀ i, p.E (fun g => exp (L*S i g)) ≤ exp 100) :
    (∑ H, Fifteen.draw p H * exp (L*((∑ i, S i (H i))-5))) ≤ (1/50)/n := by
  have he := exp_draw (fun i g => L*S i g) (-(L*5)) _ h
  simp only [← mul_sum] at he
  have hh (H : Fin b → Perm V) : L*((∑ i, S i (H i))-5) =
      -(L*5)+L*∑ i, S i (H i) := by ring
  simp_rw [hh]
  refine he.trans ((le_div_iff₀ hn).mpr ?_)
  rw [show n = exp L by rw [hl,exp_log hn],← exp_add]
  have ht : (50:ℝ) ≤ exp (-(-(L*5)+b*100+L)) := by
    linarith only [hL,hb,Real.add_one_le_exp (-(-(L*5)+b*100+L))]
  rw [exp_neg] at ht
  simpa only [one_div,inv_inv] using
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 50) ht)

end
end HexPrefix

/-! # From one- and two-point estimates to counting in a stabilizer -/
namespace HexPrefix
open Real Finset Equiv Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {C : Finset (Perm V)}
    {X : Finset V} {p : Prob V} {b : ℕ} {α : ℝ} {u : V → V → ℝ}

def stat (u : V → V → ℝ) (r x : V) (g : Perm V) :=
  if g x = x then (0:ℝ) else u r (g x)

def sample (u : V → V → ℝ) (a x : V) (c g : Perm V) :=
  stat u (c⁻¹ (g a)) x g

structure Tests (X : Finset V) (p : Prob V) (C : Finset (Perm V)) (u : V → V → ℝ) (α : ℝ) : Prop where
  outside : ∀ c ∈ C, ∀ y ∈ X, c y ∈ X
  true_bound : ∀ a ∈ X, ∀ c ∈ C, p.E (fun g => exp (-sample u a a c g)) ≤ exp (-α/10)
  false_bound : ∀ a ∈ X, ∀ x ∈ X, x ≠ a → ∀ c ∈ C,
    p.E (fun g => exp (log (Fintype.card V) * sample u a x c g)) ≤ exp 100

abbrev Msg (C : Finset (Perm V)) (b : ℕ) := ↥C × (Fin b → ↥C)

def enc (H : Fin b → Perm V) (m : Msg C b) (i : Fin b) : Perm V :=
  (m.2 i).val⁻¹ * (H i * m.1.val)

def test (u : V → V → ℝ) (H z : Fin b → Perm V) (y x : V) :=
  ∑ i, stat u (z i y) x (H i)

def debit (X : Finset V) (s : V → ℝ) (a : V) :=
  exp (5-s a) + ∑ x ∈ X.erase a, exp (log (Fintype.card V)*(s x-5))

def chargeTable (X : Finset V) (u : V → V → ℝ) (H : Fin b → Perm V) (m : Msg C b) :=
  ∑ y ∈ X, debit X (test u H (enc H m) y) (m.1.val y)

lemma debit_nn (s : V → ℝ) (a : V) :
    0 ≤ debit X s a :=
  add_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)

lemma debit_pair (hL : 0 ≤ log (Fintype.card V)) (s : V → ℝ) (a d : V) (hd : d ∈ X)
    (hne : d ≠ a) : 1 ≤ debit X s a + debit X s d := by
  rcases le_total (s d) 5 with h|h
  · refine le_add_of_nonneg_of_le (debit_nn _ _) ?_
    exact (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => (exp_pos _).le))
  have H := Real.one_le_exp_iff.mpr (mul_nonneg hL (sub_nonneg.mpr h))
  refine le_add_of_le_of_nonneg ?_ (debit_nn _ _)
  exact H.trans ((single_le_sum (fun x _ => (exp_pos (log (Fintype.card V)*(s x-5))).le)
    (mem_erase.mpr ⟨hne,hd⟩)).trans (le_add_of_nonneg_left (exp_pos _).le))

lemma debit_mean (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V:ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100*(b:ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b*α)
    (m : Msg C b) (y : V) (hy : y ∈ X) :
    (∑ H, Fifteen.draw p H * debit X (test u H (enc H m) y) (m.1.val y)) ≤ 1/25 := by
  let a := m.1.val y
  let S (x : V) (i : Fin b) (g : Perm V) := sample u a x (m.2 i).val g
  have hx := h.outside _ m.1.property y hy
  have h₁ := true_total (p := p) (S := S a) ha fun i =>
    h.true_bound a hx _ (m.2 i).property
  have h₂ (x : V) (hxe : x ∈ X.erase a) := false_total (p := p) (S := S x) hn rfl hL hb
    (fun i => h.false_bound a hx x (mem_erase.mp hxe).2 (mem_erase.mp hxe).1 _ (m.2 i).property)
  unfold debit
  simp only [mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (s := univ) (t := X.erase (m.1.val y))]
  refine (add_le_add h₁ (sum_le_sum h₂)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (X.erase a))
  have hu := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1/50)/(Fintype.card V:ℝ))
  rw [mul_div_cancel₀ _ hn.ne'] at hu
  linarith only [hu]

lemma total_mean (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V:ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100*(b:ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b*α) (m : Msg C b) :
    (∑ H, Fifteen.draw p H * chargeTable X u H m) ≤ (Fintype.card V:ℝ)/5/2 := by
  simp only [chargeTable,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun y hy => debit_mean h hn hL hb ha m y hy).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [hn, Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ X)]

omit [Fintype V] [DecidableEq V] in
lemma enc_equal (H : Fin b → Perm V) (m r : Msg C b)
    (he : enc H m = enc H r) (h : m.1.val = r.1.val) : m = r := by
  apply Prod.ext (Subtype.ext h)
  funext i
  apply Subtype.ext
  have hi := congrFun he i
  unfold enc at hi
  rw [h] at hi
  exact inv_injective (mul_right_cancel hi)

def apart (X : Finset V) (C : Finset (Perm V)) : Prop :=
  ∀ a ∈ C, ∀ c ∈ C, a ≠ c →
    2*((Fintype.card V:ℝ)/5) < ((X.filter (fun y => c y ≠ a y)).card:ℝ)

lemma total_gap (h : Tests X p C u α) (hL : 0 ≤ log (Fintype.card V))
    (hsep : apart X C) (H : Fin b → Perm V) (m r : Msg C b)
    (hne : m ≠ r) (he : enc H m = enc H r) :
    2*((Fintype.card V:ℝ)/5) < chargeTable X u H m + chargeTable X u H r := by
  refine (hsep _ m.1.property _ r.1.property (fun e => hne (enc_equal H m r he e))).trans_le ?_
  let A := X.filter (fun y => r.1.val y ≠ m.1.val y)
  rw [chargeTable,chargeTable,he,← sum_add_distrib]
  change (A.card:ℝ) ≤ _
  rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show A ⊆ X from filter_subset _ X)
    (fun _ _ _ => add_nonneg (debit_nn _ _) (debit_nn _ _)))
  refine sum_le_sum fun y hy => ?_
  exact debit_pair hL _ _ _ (h.outside _ r.1.property y (mem_filter.mp hy).1)
    (mem_filter.mp hy).2

theorem code_bound (h : Tests X p C u α)
    (hn : 0 < (Fintype.card V:ℝ)) (hL : 100 ≤ log (Fintype.card V))
    (hb : 100*(b:ℝ) ≤ log (Fintype.card V)) (ha : 1000 ≤ b*α)
    (hsep : apart X C) (B : Finset (Perm V))
    (hm : ∀ c ∈ C, ∀ d ∈ C, ∀ g : Perm V, p.w g ≠ 0 → c⁻¹ * (g * d) ∈ B) :
    C.card^(b+1) ≤ 2*B.card^b := by
  let Y := univ.image (fun z : Fin b → ↥B => fun i => (z i).val)
  have hc : Y.card ≤ B.card^b := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have hm' (H : Fin b → Perm V) (hH : 0 < Fifteen.draw p H) (m : Msg C b) :
      enc H m ∈ Y := by
    have he (i : Fin b) : p.w (H i) ≠ 0 := by
      intro e
      exact hH.ne' (prod_eq_zero (mem_univ i) e)
    exact mem_image.mpr ⟨fun i => ⟨enc H m i,hm _ (m.2 i).property _ m.1.property _ (he i)⟩,
      mem_univ _,rfl⟩
  have ht := decode_count Y (enc (C:=C) (b:=b)) (Fifteen.draw_nn p)
    (Fifteen.draw_total p b) hm' (by positivity : 0 < (Fintype.card V:ℝ)/5)
    (fun H m => sum_nonneg fun y _ => debit_nn (X:=X) (test u H (enc H m) y) (m.1.val y))
    (total_mean h hn hL hb ha) (total_gap h (by linarith only [hL]) hsep)
  change Fintype.card (↥C × (Fin b → ↥C)) ≤ 2*Y.card at ht
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    mul_comm C.card,← pow_succ] at ht
  exact ht.trans (Nat.mul_le_mul_left _ hc)

end
end HexPrefix

end

-- HexPrefixMatrix.lean
section

/-! # Off-diagonal coincidences and the product of two losses -/
namespace HexPrefix
open Real Finset
noncomputable section
variable {X Y I : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Fintype I]
    {n : ℝ} {p : X → ℝ} {R : X → Y → ℝ}

def mix (p : X → ℝ) (R : X → Y → ℝ) (y : Y) := ∑ x, p x * R x y

def collision (n : ℝ) (f g : Y → ℝ) := n * ∑ y, f y * g y

lemma column_charge (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (hr : ∀ x y, 0 ≤ R x y) (hr' : ∀ x y, R x y ≤ 1) (x : X) :
    (∑ y, p x * R x y * excess n (mix p R y)) ≤
      phi n (p x) * loss n (R x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (R x) (R z) := by
  let f := fun y => ∑ z ∈ univ.erase x, p z * R z y
  have h (y : Y) : mix p R y = p x * R x y + f y :=
    (add_sum_erase _ (fun z => p z * R z y) (mem_univ x)).symm
  have hf (y : Y) : 0 ≤ f y := sum_nonneg fun z _ => mul_nonneg (hp z) (hr z y)
  calc
    _ ≤ ∑ y, (phi n (p x) * phi n (R x y) / log n + n*(p x*R x y)*f y) := by
      refine sum_le_sum fun y _ => ?_
      rw [h]
      exact charge hn (hp x) (hp' x) (hr x y) (hr' x y) (hf y)
    _ = _ := by
      rw [sum_add_distrib,← sum_div,← mul_sum,loss]
      congr 1
      unfold f collision
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring

theorem product_loss (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (hr : ∀ x y, 0 ≤ R x y) (hr' : ∀ x y, R x y ≤ 1) :
    loss n (mix p R) ≤ ∑ x, (phi n (p x) * loss n (R x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (R x) (R z)) := by
  have h (y : Y) : phi n (mix p R y) = ∑ x, p x * R x y * excess n (mix p R y) := by
    rw [← sum_mul]; rfl
  rw [loss]
  simp_rw [h]
  rw [sum_comm]
  exact sum_le_sum fun x _ => column_charge hn hp hp' hr hr' x

variable {w : I → ℝ} {B : I → X → Y → ℝ} {a C : ℝ}

lemma column_mean (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hc : 0 ≤ C) (x : X)
    (ha : 0 < p x → (∑ i, w i * loss n (B i x)) ≤ a * log n)
    (hb : ∀ z, x ≠ z → 0 < p x → 0 < p z →
      (∑ i, w i * collision n (B i x) (B i z)) ≤ C) :
    (∑ i, w i * (phi n (p x) * loss n (B i x) / log n +
        ∑ z ∈ univ.erase x, p x * p z * collision n (B i x) (B i z))) ≤
      phi n (p x) * a + p x * C := by
  rcases (hp x).eq_or_lt with hx|hx
  · simp [← hx,phi]
  have hL := log_pos hn
  simp only [mul_add,sum_add_distrib,mul_sum]
  refine add_le_add ?_ ?_
  · have h : (∑ i, w i * (phi n (p x) * loss n (B i x) / log n)) =
        phi n (p x) * (∑ i, w i * loss n (B i x)) / log n := by
      rw [mul_sum,sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [h,div_le_iff₀ hL,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha hx) (mul_nonneg hx.le (excess_nonneg _ _))
  · rw [sum_comm]
    calc
      _ ≤ ∑ z ∈ univ.erase x, p x * p z * C := by
        refine sum_le_sum fun z hz => ?_
        rcases (hp z).eq_or_lt with h|h
        · simp [← h]
        simp_rw [mul_left_comm (w _) (p x*p z)]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hb z (mem_erase.mp hz).1.symm hx h)
          (mul_nonneg hx.le h.le)
      _ ≤ ∑ z, p x*p z*C := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun z _ _ => mul_nonneg (mul_nonneg hx.le (hp z)) hc)
      _ = _ := by rw [← sum_mul,← mul_sum,ht,mul_one]

theorem mean_product (hn : 1 < n) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hB : ∀ i x y, 0 ≤ B i x y) (hB' : ∀ i x y, B i x y ≤ 1)
    (hc : 0 ≤ C)
    (ha : ∀ x, 0 < p x → (∑ i, w i * loss n (B i x)) ≤ a * log n)
    (hb : ∀ x z, x ≠ z → 0 < p x → 0 < p z →
      (∑ i, w i * collision n (B i x) (B i z)) ≤ C) :
    (∑ i, w i * loss n (mix p (B i))) ≤ loss n p * a + C := by
  have hu (x : X) : p x ≤ 1 := (single_le_sum (fun z _ => hp z) (mem_univ x)).trans_eq ht
  refine le_trans (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (product_loss hn hp hu (hB i) (hB' i)) (hw i))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun x _ => column_mean hn hp ht hc x (ha x) (hb x))).trans_eq
    (by rw [sum_add_distrib,← sum_mul,← sum_mul,ht,one_mul]; rfl)

end
end HexPrefix

end
