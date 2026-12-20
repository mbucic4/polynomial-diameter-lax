import Lax998107Proofs.SixMix
import Lax998107Proofs.BootstrapMix

namespace Lax998107Proofs

/-!
# Pointwise mixing on nine labels

Use short paths to give every transition weight at least 1/N². After
N such steps each row contains half the uniform measure. The contraction
for two more copies of this law then gives exponentially small error.
-/

namespace Three
open WordBall LowDegree Law Finset Sixteen
open private pair_law repeat_law from Lax998107Proofs.SixMix
open private two_steps from Lax998107Proofs.BootstrapMix

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

private lemma card_bound (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V)^k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin] at hu

private lemma radius_bound (n N : ℕ) (hn : 100000000 ≤ n) (hN : N ≤ n^9) :
    2*(n*10)*(N*N + N*N) ≤ n^60 := by
  calc
    _ = 40*n*N*N := by ring
    _ ≤ n*n*n^9*n^9 := by
      have h : 40 ≤ n := by omega
      gcongr
    _ = n^20 := by ring
    _ ≤ n^60 := Nat.pow_le_pow_right (by omega) (by decide)

private lemma error_bound (n K : ℕ) (hn : 100000000 ≤ n) (hK : K ≤ n^9) :
    ((1/2:ℝ)^(n*10)/2) * K ≤ 1/100000 := by
  have hnat : 100000*K ≤ 2^(n*10) := by
    calc
      _ ≤ n*n^9 := Nat.mul_le_mul (by omega) hK
      _ = n^10 := by ring
      _ ≤ (2^n)^10 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _
      _ = _ := (pow_mul 2 n 10).symm
  have hcast : 100000*(K:ℝ) ≤ 2^(n*10) := by exact_mod_cast hnat
  rw [one_div_pow]
  field_simp
  linarith only [hcast,Nat.cast_nonneg (α:=ℝ) K]

/-- A single law with pointwise relative error at most 10⁻⁵, also on
shorter tuples. The same estimate therefore applies to inverse images. -/
theorem mix_nine (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 100000000 ≤ Fintype.card V) :
    ∃ p : Prob V, p.Supported S ((Fintype.card V)^60) ∧
      ∀ k ≤ 9, ∀ x y : Tuple V k,
        (99999/100000:ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
        p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001/100000:ℝ) := by
  let n := Fintype.card V
  have h9n : 9 ≤ Fintype.card V := by omega
  let N := Fintype.card (Tuple V 9)
  let : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨q,hq,hq'⟩ := pair_law N (nine_reach hs h9n h9 le_rfl)
  obtain ⟨p,hp,hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hm (x y : Tuple V 9) : 1 / (2 * (N:ℝ)) ≤ p.imageMass x y := by
    refine le_of_eq_of_le ?_ (hp' x y)
    have hn' : 0 < (Fintype.card (Tuple V 9) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold N
    field_simp
  obtain ⟨u,hu,hsupp,_⟩ := Prob.amplify hs (two_steps p h9n hm)
    (by norm_num) (hp.thenP hp) (n*10) (by unfold n; omega)
  refine ⟨u,fun g hg => ball_mono (radius_bound n N hn (card_bound V 9)) (hsupp g hg),
    fun k hk x y => ?_⟩
  let K := Fintype.card (Tuple V k)
  have hk' : K ≤ n^9 :=
    (card_bound V k).trans (Nat.pow_le_pow_right (by omega) hk)
  have hkpos : 0 < (K:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have herr := (hu.mono hk h9n).event x {y}
  simp only [mem_singleton,card_singleton,Nat.cast_one] at herr
  change |u.imageMass x y - 1/(K:ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_right herr hkpos.le).trans (error_bound n K hn hk')
  have hab (r : ℝ) : |r| * (K:ℝ) = |r*K| := by rw [abs_mul,abs_of_pos hkpos]
  rw [hab,sub_mul] at hb
  have hK : (1/(K:ℝ))*K = 1 := by field_simp
  rw [hK] at hb
  have hh := abs_le.mp hb
  change (99999/100000:ℝ) ≤ u.imageMass x y * (K:ℝ) ∧
      u.imageMass x y * (K:ℝ) ≤ (100001/100000:ℝ)
  constructor <;> linarith only [hh.1,hh.2]

end Three
