import Lax998107Proofs.DiameterBatch011
import Lax998107Proofs.DiameterBatch012
import Lax998107Proofs.BootstrapMix

namespace Lax998107Proofs

-- SmallFinish.lean
section

/-! The small-support input from Proposition 3. -/
namespace Sixteen
open WordBall Finset
universe u

def SmallSupportBound (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W : ℕ, 1 ≤ W → ∀ a ∈ ball S W, a ≠ 1 →
      100 * (univ.filter (fun v => a v ≠ v)).card ≤ 51 * Fintype.card V →
      ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^M)

variable {n₀ M : ℕ} {H : ℝ}

lemma above_threshold (n : ℕ) (T : ℝ)
    (hH : Real.exp (Real.exp 100000) ≤ H) (h₀ : (n₀:ℝ) ≤ H)
    (hn : 9 ≤ n) (ht : H*Real.log n ≤ T) (hu : T ≤ n) : n₀ ≤ n := by
  have hl := (start_size n H T hn hH ht hu).1
  have h₁ : 1 ≤ Real.log n := by linarith only [hl]
  exact Nat.cast_le.mp (h₀.trans ((le_mul_of_one_le_right
    ((Nat.cast_nonneg n₀).trans h₀) h₁).trans (ht.trans hu)))

theorem finish_from_three (h3 : SmallSupportBound.{u} n₀ M)
    (hH : Real.exp (Real.exp 100000) ≤ H) (h₀ : (n₀:ℝ) ≤ H)
    {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
    (R W : ℕ) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 9 ≤ Fintype.card V) (hw : 1 ≤ W)
    (ht : H*Real.log (Fintype.card V) ≤ exponent S R)
    (hm : ¬ NoSmall S W) : Target S W ((M:ℝ)+10^26) := by
  let n := Fintype.card V
  have hu := exp_upper S R hn
  have hne := above_threshold n _ hH h₀ hn ht hu
  obtain ⟨hl,hll,_,_,_⟩ := start_size n H _ hn hH ht hu
  unfold NoSmall at hm
  push Not at hm
  obtain ⟨a,ha,hne',hsup⟩ := hm
  have hc := h3 S hs h9 hn hne (2*W) (by omega) a ha hne' hsup
  have hn' : 0 < n := (by change 9 ≤ n at hn; omega)
  refine ⟨2*W*n^M,by exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_,hc⟩
  change Real.log ((2*W*n^M:ℕ):ℝ) ≤ Real.log W + ((M:ℝ)+10^26)*Real.log n*Real.log (Real.log n)
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : 0 ≤ Real.log n := by linarith only [hl]
  have hb := le_mul_of_one_le_right
    (show 0 ≤ ((M:ℝ)+10^26)*Real.log n by positivity)
    (by linarith only [hll] : 1 ≤ Real.log (Real.log n))
  linarith only [hb,hlog,hl]

end Sixteen

end

-- InitialLaw.lean
section

/-!
# From six points to the first accurate law

We use the one-point increase of Proposition 5 as an explicit input.
At every step the original exponent lower bound still applies. Finding a
small-support word early is an alternative to completing the iteration.
-/
namespace Sixteen
open WordBall Law LowDegree
universe u

/-- Proposition 5 in logarithmic notation. NoSmall S (2*W) tests B_(4W). -/
def OneMorePoint (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W k : ℕ, 1 ≤ W → 6 ≤ k → (k:ℝ) ≤ Real.log (Fintype.card V)^3 →
      (k:ℝ) + M*Real.log (Fintype.card V) ≤ exponent S W →
      Mix S W k → NoSmall S (2*W) →
      Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1)

variable {n₀ M : ℕ} {H : ℝ}
    {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {R : ℕ}

theorem entry_from_five (h5 : OneMorePoint.{u} n₀ M)
    (hH : Real.exp (Real.exp 100000) ≤ H) (h₀ : (n₀:ℝ) ≤ H)
    (hM : (M:ℝ)+10^21 ≤ H)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 9 ≤ Fintype.card V) (hr : 1 ≤ R)
    (ht : H*Real.log (Fintype.card V) ≤ exponent S R)
    (h6 : Mix S ((Fintype.card V)^30) 6) :
    Entry S R ((M:ℝ)+10^26) := by
  let n := Fintype.card V
  let L := Real.log n
  let D := ⌈(100/alpha)*L⌉₊
  have hu := exp_upper S R hn
  have hne := above_threshold n _ hH h₀ hn ht hu
  obtain ⟨hl,hll,_,_,_⟩ := start_size n H _ hn hH ht hu
  obtain ⟨h6D,hDn,hD3,hD⟩ := start_degree n hl hll
  change 6 ≤ D at h6D
  change D ≤ n at hDn
  change (D:ℝ) ≤ L^3 at hD3
  change (D:ℝ) ≤ 10^21*L at hD
  have hL : 0 ≤ L := by unfold L; linarith only [hl]
  have hll' : 0 ≤ Real.log L := by unfold L; linarith only [hll]
  have grow (k : ℕ) (hk : 6 ≤ k) (hk' : k ≤ D) :
      ∃ W : ℕ, R ≤ W ∧
        Real.log W ≤ Real.log R + 30*L + 600*(k:ℝ)*Real.log L ∧
        (Mix S W k ∨ ¬ NoSmall S (2*W)) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hn' : 1 ≤ n := by change 9 ≤ n at hn; omega
      have hnp : 1 ≤ n^30 := one_le_pow₀ hn'
      refine ⟨R*n^30,Nat.le_mul_of_pos_right _ hnp,?_,Or.inl ?_⟩
      · push_cast
        rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
        unfold L at *
        push_cast
        linarith only [hll']
      · obtain ⟨p,hp,hm⟩ := h6
        exact ⟨p,fun g hg => ball_mono (Nat.le_mul_of_pos_left _ hr) (hp g hg),hm⟩
    | succ k hk ih =>
      have hkd : k ≤ D := by omega
      obtain ⟨W,hw,hcost,hcase⟩ := ih hkd
      by_cases hns : NoSmall S (2*W)
      · have hkn : (k:ℝ) ≤ D := Nat.cast_le.mpr hkd
        have he : (k:ℝ) + M*L ≤ exponent S W := by
          refine le_trans ?_ (ht.trans (exp_mono S hl hw))
          change (k:ℝ) + M*L ≤ H*L
          linarith only [hkn,hD,mul_le_mul_of_nonneg_right hM hL]
        have hj := h5 S hs h9 hn hne W k (hr.trans hw) hk (hkn.trans hD3)
          he (hcase.resolve_right (not_not.mpr hns)) hns
        obtain ⟨ha,hb⟩ := start_next n W hl (hr.trans hw)
        refine ⟨_,hw.trans ha,?_,Or.inl hj⟩
        change Real.log _ ≤ Real.log W + 600*Real.log L at hb
        push_cast
        linarith only [hcost,hb]
      · refine ⟨W,hw,?_,Or.inr hns⟩
        push_cast
        linarith only [hcost,hll']
  obtain ⟨W,hw,hcost,hcase⟩ := grow D h6D le_rfl
  have hb := start_cost n R W D 30 hl hll hr hw (by norm_num) h6D hDn hD hcost
  have hc : Real.log (100*D*W:ℕ) ≤ Real.log R + ((M:ℝ)+10^26)*L*Real.log L := by
    have hg : (30:ℝ)+10^25 ≤ M+10^26 := by linarith only [Nat.cast_nonneg (α:=ℝ) M]
    exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg hL) hll') _)
  have h2 : 2*W ≤ 100*D*W := Nat.mul_le_mul_right _ (by omega)
  rcases hcase with hm | hsmall
  · exact Or.inl ⟨100*D*W,D,hw.trans (by omega),hc,by omega,Nat.le_ceil _,hDn,
      bootstrap_mix hs hl h6D hDn hm⟩
  · have hw' := hr.trans hw
    exact Or.inr ⟨2*W,by omega,(Real.log_le_log (by positivity) (Nat.cast_le.mpr h2)).trans hc,
      hsmall⟩

end Sixteen

end
