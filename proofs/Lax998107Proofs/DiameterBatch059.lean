import Lax998107Proofs.DiameterBatch047
import Lax998107Proofs.DiameterBatch046
import Lax998107Proofs.DiameterBatch054
import Lax998107Proofs.DiameterBatch032
import Lax998107Proofs.DiameterBatch056
import Lax998107Proofs.DiameterBatch034

namespace Lax998107Proofs

-- HexBatchLists.lean
section

/-! # A sampled graph for each word

Each graph has the same mean size and the same boundary cost.
Two distinct words give a small expected intersection even though
they draw their labels from a common pool. -/
namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section

open Start Code
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ}
  {E : Finset (Tuple V (ℓ+2))} {a d : ℝ} {ρ : Prob V}

def sampled (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (P : Pool V ℓ) : Edges V :=
  univ.filter fun e => pack (Code.select P w) e.1 e.2 ∈ lists F

lemma sampled_bit (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (P : Pool V ℓ) (z x : V) :
    bit (sampled F w P) (z,x) = graph F (Code.select P w) z x := by
  simp [sampled,graph,bit]

lemma degrees (ha : 0 ≤ a) (w : Word ℓ) (P : Pool V ℓ) :
    rowBound (sampled (edges E a) w P) ((1+a)*meanDegree E (ℓ+1)) ∧
    ∀ x, col (sampled (edges E a) w P) x ≤ (1+a)*meanDegree E (ℓ+1) := by
  constructor
  · intro z
    have h := (graph_degrees (E:=E) ha (Code.select P w) z).2
    simp_rw [← sampled_bit] at h
    simpa [bit] using h
  · intro x
    simp only [col,sampled_bit]
    exact (graph_degrees ha _ _).1

omit [DecidableEq V] in
lemma read_mean [Nonempty V] (w : Word ℓ) (f : (Fin ℓ → V) → ℝ) :
    avg (fun P => f (Code.select P w)) = (∑ u, f u) / (Fintype.card V:ℝ)^ℓ := by
  have h : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' : 0 < (Fintype.card (Pool V ℓ):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg,inv_mul_eq_div,div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ (Fintype.card (Pool V ℓ):ℝ)]
  exact Code.uniform w f

theorem number [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) :
    avg (fun P => ((sampled F w P).card:ℝ)) = (F.card:ℝ)/(Fintype.card V:ℝ)^ℓ := by
  have he (P : Pool V ℓ) :
      ((sampled F w P).card:ℝ) = ∑ z, ∑ x, graph F (Code.select P w) z x := by
    rw [← bit_sum,Fintype.sum_prod_type]
    simp only [sampled_bit]
  simp_rw [he]
  rw [read_mean w (fun u => ∑ z, ∑ x, graph F u z x)]
  have hh := Code.pair_sum (bit (lists F))
  rw [sum_lists] at hh
  exact congrArg (· / (Fintype.card V:ℝ)^ℓ) hh.symm

omit [Fintype V] [DecidableEq V] in
lemma pack_map (u : Fin ℓ → V) (z x : V) (g : Perm V) :
    g ∘ pack u z x = pack (g ∘ u) (g z) (g x) := by
  funext i
  cases i using Fin.cases
  · rfl
  · rename_i j
    cases j using Fin.cases <;> rfl

lemma moved_mean [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (g : Perm V) :
    avg (fun P => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z) =
      changeSum F g / (Fintype.card V:ℝ)^ℓ := by
  let B (u : Fin ℓ → V) := ∑ z, ∑ x, |graph F u z x - graph F (g ∘ u) (g z) (g x)|
  simp only [rowChange,sampled_bit]
  change avg (fun P => B (Code.select P w)) = _
  rw [read_mean,← change_lists,Code.pair_sum]
  change (∑ u, B u) / _ = (∑ u, ∑ z, ∑ x,
    |bit (lists F) (pack u z x) - bit (lists F) (g ∘ pack u z x)|) / _
  simp only [B,graph,pack_map]

theorem expense [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (p : Prob V) :
    disturbance (sampled F w) p = boundary p F/(Fintype.card V:ℝ)^ℓ := by
  unfold disturbance
  have he {I : Type} [Fintype I] (f : I → Perm V → ℝ) :
      avg (fun i => p.E (f i)) = p.E (fun g => avg (fun i => f i g)) := by
    simp only [avg,Prob.E,mul_sum]
    rw [sum_comm (f:=fun i g => (Fintype.card I:ℝ)⁻¹*(p.w g*f i g))]
    exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he (fun P g => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z)]
  simp_rw [moved_mean]
  simp only [boundary,Prob.E,sum_div,mul_div_assoc]

theorem intersect_cost [Nonempty V] (ha : 0 ≤ a) (x y : Word ℓ)
    (hxy : ℓ < 2*(diff x y).card) :
    let d := (1+a)*meanDegree E (ℓ+1)
    avg (fun P => hit (sampled (edges E a) x P) (sampled (edges E a) y P)) ≤ 4*d^2 := by
  intro d
  let F := edges E a
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 ≤ d := by unfold d meanDegree; positivity
  have h (e : V × V) :
      n*(∑ P, bit (sampled F x P) e * bit (sampled F y P) e) ≤
        4*d*∑ P, bit (sampled F x P) e := by
    rcases e with ⟨z,v⟩
    simp only [sampled_bit]
    exact joint x y hxy (fun u => graph F u z v) (fun i u => goodEdge E a i u z v)
      d hd (fun _ => graph_pos _ _ _ _) (fun i u => label_cap ha i u z v)
      (fun u => many_sites u z v _ hxy)
  have hh := sum_le_sum (s:=univ) fun e _ => h e
  rw [← mul_sum,← mul_sum,sum_comm,sum_comm (f:=fun e P => bit (sampled F x P) e)] at hh
  have hi (P : Pool V ℓ) : ((sampled F x P).card:ℝ) ≤ n*d := by
    rw [← bit_sum,Fintype.sum_prod_type]
    have hr := (degrees (E:=E) ha x P).1
    exact (sum_le_sum (s:=univ) fun z _ => row_total hr 1 z).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  simp only [bit_sum] at hh
  have h₁ := sum_le_sum (s:=univ) fun P _ => hi P
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  apply avg_upper
  apply (mul_le_mul_iff_right₀ hn).mp
  exact hh.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*d)).trans_eq (by ring))

end
end Hexagon.Batch



end

-- HexBatchSet.lean
section

/-! # The set with few labels

This gives the output of Section 3 for the same relation and laws
as in the expansion argument. The cap on completions enters both
the minimum scale and the budget for graph errors. -/
namespace Hexagon.Batch
open Finset Equiv Law LowDegree Five Four Code Start Block Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ}
  {E : Finset (Tuple V (ℓ+2))} {a d : ℝ} {ρ : Prob V}

variable {σ ξ ν : Prob V}

theorem quality [Nonempty V] (h : Regular E a σ ξ ν) (ha : 0 ≤ a)
    (hq : q ≤ 2^ℓ) :
    ∃ A : Pool V ℓ → Edges V, Quality A a (q*cap E a) ξ ν := by
  obtain ⟨f,hf⟩ := family hq
  let G (i : Fin q) := sampled (edges E a) (f i)
  refine ⟨batch G,assemble ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i P => (degrees ha (f i) P).1
  · exact fun i P => (degrees ha (f i) P).2
  · intro i
    unfold G
    rw [number]
    exact h.full
  · exact fun i j hne => intersect_cost ha _ _ (hf _ _ hne)
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inl rfl))
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inr rfl))

theorem make_set (hn : 10^16 ≤ Fintype.card V)
    (hL : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V)))
    (hk : 6 ≤ ℓ+1) (hu : ℓ+1 < Induct.base (Fintype.card V))
    (h : Cut σ ξ ν E (1/price constant (log (Fintype.card V)) (ℓ+1))) :
    let n := Fintype.card V
    let a := tolerance (scale (log n) (ℓ+1))
    Regular E a σ ξ ν ∧ ∃ (S : Scheme V) (t : ℝ),
      Target S ξ ν t (meanDegree E (ℓ+1)/n) := by
  intro n a
  let m := scale (log n) (ℓ+1)
  have hn' : 0 < n := by change 10^16 ≤ n at hn; omega
  have : Nonempty V := Fintype.card_pos_iff.mp hn'
  have : Nonempty (Fin ℓ) := ⟨⟨0,by omega⟩⟩
  obtain ⟨hm,hd,hk',hl⟩ := allowance hn hL hll hk hu
  rw [tolerance_eq] at h
  change Cut σ ξ ν E (a^10) at h
  change 1 ≤ m at hm
  have ha : 0 < a := tolerance_pos hm
  have ha' : a ≤ 1/1000 := (tiny hm).trans (by norm_num)
  have hr := regular hn' hd (by simpa only [Nat.cast_add,Nat.cast_one] using hk') ha ha' h
  have hj : Fintype.card (Fin ℓ × Letter) = ℓ*16 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨S,i,t,hi,ht,h₁,h₂,b⟩ := run (J:=Fin ℓ × Letter) (ν:=ν) (m:=m)
    hn (by omega : 1 ≤ ℓ) hr.enough h.close rfl
    (fun q _ hq => quality hr ha.le hq) hj
  refine ⟨hr,S,t,finish hn' (by linarith only [hL])
    (by simpa only [Nat.cast_add,Nat.cast_one] using hl)
    hm rfl b hi ht h₁ ?_ hr.frac h₂⟩
  unfold meanDegree
  positivity

end
end Hexagon.Batch



end

-- HexObserveRawMass.lean
section

/-! # Average squared Frobenius norms and the column bound -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

theorem mass_lower : 2/5*(Fintype.card V:ℝ)^5*density E ≤
    ∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X) := by
  unfold prefixWeight
  rw [← mul_sum]
  have h := sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => D.low X
  rw [← mul_sum,show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card
    from count_graph _] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le))
  linarith only [D.many,mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le]

theorem mass_upper : (∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X)) ≤
    2*(Fintype.card V:ℝ)^5*density E := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.high X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul,prefix_total D.fits,one_mul]
  linarith only [mul_le_mul_of_nonneg_left D.cap_le (pow_nonneg D.npos.le 4)]

theorem columns :
    (∑ X : Tuple V r, prefixWeight X * ∑ p, ∑ z, (∑ x, raw E a X x p z)^2) ≤
      (Fintype.card V:ℝ)^6*density E/10^60 := by
  let n := (Fintype.card V:ℝ)
  let C := cap E a
  have hn : 0 < n := D.npos
  have hc : 0 < C := zero_lt_one.trans_le D.regular.enough
  have ha := D.positive
  have hd := D.density_pos
  have he : C^2 ≤ 2*n^2*density E := by
    have he₁ : C ≤ n := by
      have h : C ≤ 51/100*n := D.cap_upper
      linarith only [h,hn]
    have he₂ : C ≤ 2*n*density E := D.cap_le
    linarith only [mul_le_mul he₁ he₂ hc.le hn.le]
  have hf : (1-10*a)*n^4*C ≤ (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card :=
    D.affine
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.column_mass X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  have heq : (∑ X : Tuple V r, prefixWeight X * (C*(n^4*C-edgeCount (edges E a) X))) =
      C*(n^4*C - (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card) := by
    unfold prefixWeight
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card from count_graph _]
    rw [mul_left_comm _ C,mul_sub,inv_mul_cancel_left₀ D.tuple_pos.ne']
  change (∑ X : Tuple V r, prefixWeight X * (C*(n^4*C-edgeCount (edges E a) X))) ≤
    n^6*density E/10^60
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hf hc.le,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a*n^4),
    mul_le_mul_of_nonneg_right D.small (by positivity : 0 ≤ n^6*density E),
    mul_nonneg (pow_nonneg hn.le 6) hd.le]

end RawInput
end
end Hexagon.Observe

end

-- HexObserveRawMove.lean
section

/-! # Relabelling the graph changes the centered matrix by little -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

lemma moved_slice (E : Finset (Tuple V (r+3+2))) (a : ℝ)
    (Y : Fin r → V) (g : Perm V) (p : Test V) (x : V) :
    (∑ z, (raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z))^2) ≤
      ∑ z, |array (edges E a) Y x p z -
        array (edges E a) (g ∘ Y) (g x) (g ∘ p) (g z)| := by
  let F := edges E a
  let B : Kernel V := fun i b z =>
    array F Y i b z - array F (g ∘ Y) (g i) (g ∘ b) (g z)
  have he (z : V) :
      raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z) = center B x p z := by
    unfold raw center B mean F
    rw [sum_sub_distrib,Equiv.sum_comp g (array (edges E a) (g ∘ Y) (g x) (g ∘ p))]
    ring
  simp_rw [he]
  refine (center_squares B x p).trans ?_
  refine sum_le_sum fun z _ => ?_
  unfold B F
  rcases binary (edges E a) Y x z p with h|h <;>
    rcases binary (edges E a) (g ∘ Y) (g x) (g z) (g ∘ p) with hh|hh <;>
    rw [h,hh] <;> norm_num

theorem RawInput.moved (D : RawInput E a σ ξ ν) (ρ : Prob V)
    (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (∑ X : Tuple V r, prefixWeight X * ρ.E (fun g =>
      frob (raw E a X) (pull (raw E a (g ∘ X)) g))) ≤
      (Fintype.card V:ℝ)^5*density E/10^60 := by
  let f (X : Tuple V r) (g : Perm V) := frob (raw E a X) (pull (raw E a (g ∘ X)) g)
  have h (g : Perm V) : (∑ X, prefixWeight X * f X g) ≤
      (Fintype.card (Tuple V r):ℝ)⁻¹ * changeSum (edges E a) g := by
    unfold prefixWeight
    rw [← mul_sum,← count_changed]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum fun X _ => sum_le_sum fun p _ => sum_le_sum fun x _ =>
      moved_slice E a X g p x
  rw [← avg_weights ρ prefixWeight f]
  refine (e_mono ρ h).trans ?_
  rw [ρ.E_mul]
  exact D.little_move ρ hρ

end
end Hexagon.Observe

end
