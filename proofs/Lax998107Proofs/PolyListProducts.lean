import Lax998107Proofs.PolyListCounting

namespace Lax998107Proofs

-- PolyListRecords
section

/-! # Synchronizing the range on one period class (A19–A20)
Taking negative powers in the record makes the tests use positive
powers, as in the residue count. -/
namespace PolyDiam.Short
open Finset Equiv WordBall LowDegree Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}
    {A : Finset (Perm V)} {h : Perm V} {l b : ℕ} {Q : ℝ}

def record (h : Perm V) (j : Rolls V b) (c : Trial A b) (i : Fin b) :=
  c.1.val * (h^(j i).val)⁻¹ * (c.2 i).val⁻¹

theorem in_record (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : A ⊆ ball S W)
    (hh : ∀ j < (Fintype.card V)^2, h^j ∈ ball S W) (j : Rolls V b)
    (c : Trial A b) (i : Fin b) : record h j c i ∈ ball S (30*W) :=
  ball_mono (by omega : W+W+W ≤ 30*W) (WordBall.mul_mem (WordBall.mul_mem
    (ha c.1.property) (inv_mem hs (hh _ (j i).isLt))) (inv_mem hs (ha (c.2 i).property)))

omit [DecidableEq V] in
theorem record_inj {j : Rolls V b} {c d : Trial A b}
    (he : record h j c = record h j d) (h₁ : c.1.val = d.1.val) : c = d := by
  refine Prod.ext (Subtype.ext h₁) (funext fun i => Subtype.ext ?_)
  have hx := congrFun he i
  unfold record at hx
  rw [h₁] at hx
  exact inv_injective (mul_left_cancel hx)

theorem record_shift {j : Rolls V b} {c d : Trial A b}
    (he : record h j c = record h j d) {y : V} (hy : y ∈ cyc h l) (i : Fin b) :
    passes A (cyc h l) h (c.2 i).val (c.1.val⁻¹ (d.1.val y)) y (j i).val := by
  refine mem_preimages.mpr ⟨mem_filter.mpr ⟨mem_univ _,(period_shift _ _ _).trans
    (mem_filter.mp hy).2⟩,(d.2 i).val,(d.2 i).property,?_⟩
  have he' := congrArg (fun g : Perm V => g⁻¹ (d.1.val y)) (congrFun he i).symm
  simpa only [record,mul_inv_rev,inv_inv,Perm.mul_apply,
    show d.1.val⁻¹ (d.1.val y) = y from d.1.val.symm_apply_apply y] using he'

theorem range_record {j : Rolls V b} {c d : Trial A b}
    (hg : clean h l Q c j) (he : record h j c = record h j d) {y : V}
    (hy : y ∈ cyc h l) : d.1.val y ∈ (near h l Q).image c.1.val := by
  by_contra hnot
  have hbad : c.1.val⁻¹ (d.1.val y) ∉ near h l Q := fun he' =>
    hnot (mem_image.mpr ⟨_,he',c.1.val.apply_symm_apply _⟩)
  exact hg _ hbad y hy (record_shift he hy)

theorem common_range (hn : 0 < Fintype.card V) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (ha : A ⊆ ball S W) (ha' : A.Nonempty)
    (hh : ∀ j < (Fintype.card V)^2, h^j ∈ ball S W)
    (hl : ∀ z, ((preimages A (cyc h l) z).card:ℝ) ≤ Q) (hq : 0 < Q)
    (hb : 2*(Fintype.card V:ℝ)^2 * (2/Q)^b ≤ 1) :
    ∃ A' ⊆ A, ∃ U : Finset V, U.card ≤ (near h l Q).card ∧
      (∀ d ∈ A', ∀ y ∈ cyc h l, d y ∈ U) ∧
      A.card^(b+1) ≤ 2*(ball S (30*W)).card^b*A'.card := by
  classical
  have : Nonempty ↥A := ha'.coe_sort
  have : Nonempty (Rolls V b) := ⟨fun _ => ⟨0,pow_pos hn 2⟩⟩
  let key (j : Rolls V b) (c : Trial A b) (i : Fin b) : ↥(ball S (30*W)) :=
    ⟨record h j c i,in_record hs ha hh j c i⟩
  obtain ⟨j,c,hc,hb'⟩ :=
    good_records (good A h l Q) key (clean_count hl hq hb)
  let D := (good A h l Q j).filter fun d => key j d = key j c
  let A' := D.image fun d => d.1.val
  have hrec (d) (hd : d ∈ D) : record h j c = record h j d :=
    funext fun i => congrArg Subtype.val (congrFun (mem_filter.mp hd).2.symm i)
  have he : A'.card = D.card := by
    apply card_image_iff.mpr
    intro d hd e he e'
    exact record_inj ((hrec d hd).symm.trans (hrec e he)) e'
  refine ⟨A',image_subset_iff.mpr (fun d _ => d.1.property),
    (near h l Q).image c.1.val,card_image_le,?_,?_⟩
  · intro v hv y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact range_record (mem_good.mp hc) (hrec d hd) hy
  · simp only [Trial,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hb'
    rw [he,pow_succ,mul_comm (A.card^b)]
    exact hb'

omit [Fintype V] in
/-- A common range and inverse lists bound the sum of forward list sizes. -/
theorem forward_sum {A' : Finset (Perm V)} {F U : Finset V} (ha : A' ⊆ A)
    (hr : ∀ d ∈ A', ∀ y ∈ F, d y ∈ U)
    (hl : ∀ z, ((preimages A F z).card:ℝ) ≤ Q) :
    ∑ y ∈ F, (((A'.image fun d => d y).card):ℝ) ≤ U.card * Q := by
  classical
  have he (y) (hy : y ∈ F) :
      (((A'.image fun d => d y).card):ℝ) ≤ ∑ z ∈ U, if y ∈ preimages A F z then (1:ℝ) else 0 := by
    rw [sum_boole]
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨hr d hd y hy,mem_preimages.mpr ⟨hy,d,ha hd,rfl⟩⟩
  refine (sum_le_sum he).trans ?_
  rw [sum_comm,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro z _
  rw [sum_boole]
  exact (Nat.cast_le.mpr (card_le_card fun y hy => (mem_filter.mp hy).2)).trans (hl z)

omit [Fintype V] in
theorem many_forward {A' : Finset (Perm V)} {F : Finset V} (hq : 2 ≤ Q)
    (hs : ∑ y ∈ F, (((A'.image fun d => d y).card):ℝ) ≤ F.card * Q^6) :
    ∃ E : Finset V, F.card ≤ 2*E.card ∧
      ∀ y ∈ E, (((A'.image fun d => d y).card):ℝ) ≤ Q^7 := by
  let L (y : V) := (((A'.image fun d => d y).card):ℝ)
  let E := F.filter fun y => L y ≤ Q^7
  let U := F.filter fun y => ¬ L y ≤ Q^7
  have hpos : 0 < Q := by linarith only [hq]
  have hu : 2 * U.card ≤ F.card := by
    suffices he : (2:ℝ) * U.card ≤ F.card by exact_mod_cast he
    apply le_of_mul_le_mul_right _ (pow_pos hpos 6)
    calc
      _ ≤ Q * U.card * Q^6 := by gcongr
      _ = ∑ _y ∈ U, Q^7 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ U, L y := sum_le_sum fun y hy => (lt_of_not_ge (mem_filter.mp hy).2).le
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)).trans hs
  have he : E.card + U.card = F.card :=
    card_filter_add_card_filter_not (fun y => L y ≤ Q^7)
  exact ⟨E,by omega,fun _ hy => (mem_filter.mp hy).2⟩

end
end PolyDiam.Short

end

-- PolyListBounds
section

/-! # Numerical estimates for the inverse-list and range arguments -/
namespace PolyDiam.Short
open Finset Equiv Real WordBall Hexagon.Induct
noncomputable section

theorem log_floor {n : ℕ} (h : 100000 ≤ log (log n)) (h' : 0 < log n) :
    10^1000 ≤ log n := by
  rw [← log_le_log_iff (by positivity) h',log_pow]
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  norm_num
  linarith only [hh,h]

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ}
    {ρ : ℝ}

theorem size_of_start (h : Start S U) (hw : U ≤ W) : Fintype.card V ≤ (ball S W).card := by
  have hB : (0:ℝ) < (ball S W).card := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem _ _⟩)
  have hT := h.volume.trans (Sixteen.exp_mono S h.frame.large hw)
  have hL := (mark_bounds h.frame).1.trans (Nat.cast_le.mpr (mark_bounds h.frame).2.1)
  have h₁ : 1 ≤ exponent S W := by linarith only [hT,hL,h.frame.large]
  have hlog := (le_div_iff₀ h.frame.pos).mp
    (show 1 ≤ log (ball S W).card / log (Fintype.card V) from h₁)
  rw [one_mul] at hlog
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr
    ((by decide : 0 < 9).trans_le h.frame.nine_le)) hB).mp hlog)

theorem sparse_size (h : Sparse S U W k b ρ) : Fintype.card V ≤ (ball S W).card :=
  size_of_start h.toStart ((Nat.le_mul_of_pos_right _ (pow_pos
    ((by decide : 0 < 9).trans_le h.frame.nine_le) _)).trans h.budget)

set_option exponentiation.threshold 2048 in
theorem listScale {n : ℕ} (hn : 0 < n) (hl : 10^1000 ≤ log n) :
    let Q := (n:ℝ)^kappa
    2 ≤ Q ∧ (∑ i ∈ Icc 1 n, (i:ℝ)⁻¹) ≤ Q ∧
    2*(n:ℝ)^2*(2/Q)^samples ≤ 1 ∧
    Q^7 ≤ (n:ℝ)^(1/(10:ℝ)^180) ∧
    (2*(n:ℝ)^((49:ℝ)/100))^2*Q ≤ n := by
  intro Q
  have hnp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hL : (1:ℝ) ≤ log n := (by norm_num : (1:ℝ) ≤ 10^1000).trans hl
  have hqp : 0 < Q := rpow_pos_of_pos hnp _
  have hq : 1 + log n ≤ Q := by
    have he : 4 ≤ kappa^2 * log n :=
      (by norm_num [kappa] : (4:ℝ) ≤ kappa^2 * 10^1000).trans
        (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    unfold Q
    rw [rpow_def_of_pos hnp,mul_comm]
    refine le_trans ?_ (pow_div_factorial_le_exp _ (mul_nonneg kappa_pos.le
      (zero_le_one.trans hL)) 2)
    norm_num [Nat.factorial]
    linarith only [hL,mul_le_mul_of_nonneg_right he (zero_le_one.trans hL)]
  refine ⟨by linarith only [hq,hL],?_,?_,?_,?_⟩
  · have he := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at he
    simpa only [Rat.cast_inv,Rat.cast_natCast] using he.trans hq
  · rw [← log_le_log_iff (by positivity) zero_lt_one,log_one,log_mul (by positivity)
      (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,log_div
      (by norm_num) hqp.ne',show log Q = _ from log_rpow hnp kappa]
    unfold samples kappa
    push_cast
    linarith only [hl,log_two_lt_d9]
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hnp,log_rpow hnp]
    unfold kappa
    norm_num
    linarith only [hL]
  · rw [← log_le_log_iff (by positivity) hnp,log_mul (by positivity) hqp.ne',
      log_pow,log_mul (by norm_num) (by positivity),log_rpow hnp,
      show log Q = _ from log_rpow hnp kappa]
    unfold kappa
    push_cast
    linarith only [hl,log_two_lt_d9]

set_option exponentiation.threshold 2048 in
theorem family_size {B A M C : ℕ} (hb : 0 < B) (hl : 10^1000 ≤ log B)
    (hA : (B:ℝ)^(1-theta) ≤ A)
    (hM : (M:ℝ) ≤ (B:ℝ)^(1+rho))
    (hc : A^(samples+1) ≤ 2*M^samples*C) :
    (B:ℝ)^((99:ℝ)/100) ≤ C := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hb
  have hbt : 0 < (B:ℝ)^(1+rho) := by positivity
  have hcost : (B:ℝ)^((99:ℝ)/100) * (2*((B:ℝ)^(1+rho))^samples) ≤
      ((B:ℝ)^(1-theta))^(samples+1) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,
      log_rpow hp,log_rpow hp,log_rpow hp]
    unfold samples theta rho
    push_cast
    linarith only [hl,log_two_lt_d9]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*((B:ℝ)^(1+rho))^samples)
  calc
    _ ≤ (A:ℝ)^(samples+1) := hcost.trans (pow_le_pow_left₀ (by positivity) hA _)
    _ ≤ 2*(M:ℝ)^samples*C := by exact_mod_cast hc
    _ ≤ _ := by
      rw [mul_comm _ (C:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) (by norm_num))
        (by positivity)

set_option exponentiation.threshold 2048 in
theorem option_size {B Z M C : ℕ} (hb : 0 < B)
    (hC : (C:ℝ) ≤ (B:ℝ)^zeta) (hM : (M:ℝ) ≤ (B:ℝ)^(1+rho))
    (hZ : B*Z ≤ M*C) : (Z:ℝ) ≤ (B:ℝ)^optExp := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hb
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (M:ℝ)*C := by exact_mod_cast hZ
    _ ≤ (B:ℝ)^(1+rho)*(B:ℝ)^zeta := mul_le_mul hM hC (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hp]
      rw [show (B:ℝ)*(B:ℝ)^optExp = (B:ℝ)^((1:ℝ)+optExp) by
        rw [rpow_add hp,rpow_one]]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hb)
        (by norm_num [rho,zeta,optExp])

end
end PolyDiam.Short

end

-- PolyListFromPowers
section

/-! # Short lists from simultaneous centralizer estimates
This is the interface between A16 and A17–A20. -/
namespace PolyDiam.Short
open Finset Real Equiv WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ}

structure Powers (S : Finset (Perm V)) (W : ℕ) (h : Perm V) : Prop where
  words : ∀ j < (Fintype.card V)^2, h^j ∈ ball S W
  short : ∀ j, 1 ≤ j → j ≤ Fintype.card V →
    ((central S W (h^j)).card:ℝ) ≤ ((ball S W).card:ℝ)^zeta

def PowerStep (b n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k b rho → ∃ h, Powers S W h

theorem options_of_powers (H : Sparse S U W k b rho) {h : Perm V}
    (hp : Powers S W h) (l : ℕ) (hl : l ∈ bands h) :
    Options (ball S W) (cyc h l) (((ball S W).card:ℝ)^optExp) := by
  obtain ⟨hlo,hhi,_⟩ := band_info hl
  have hn := H.frame.nine_le
  have hu : l < (Fintype.card V)^2 := hhi.trans_lt (by nlinarith)
  have hf (y) (hy : y ∈ cyc h l) : (h^l) y = y :=
    (period_fixed h y l).mpr ((mem_filter.mp hy).2.dvd)
  intro ι _ _ x
  exact option_size (card_pos.mpr ⟨1,one_mem _ _⟩) (hp.short l hlo hhi)
    H.growth (preimage_card H.frame.symm (hp.words _ hu) hf x)

theorem lists_of_powers (H : Sparse S U W k b rho) {h : Perm V}
    (hp : Powers S W h) : Lists S W := by
  let n := Fintype.card V
  let Q := (n:ℝ)^kappa
  have hn : 2 ≤ n := (by decide : 2 ≤ 9).trans H.frame.nine_le
  have hn' : 0 < Fintype.card V := (by decide : 0 < 2).trans_le hn
  have hl := log_floor H.frame.logs H.frame.pos
  obtain ⟨hq,harm,hunion,hsmall,hf⟩ := listScale hn' hl
  have hqp : 0 < Q := (by norm_num : (0:ℝ) < 2).trans_le hq
  obtain ⟨l,hmem,hbig,hnear⟩ := best_length h hn' harm
  obtain ⟨A,ha,hsize,hlist⟩ := inverse_lists hn hl (sparse_size H)
    (options_of_powers H hp l hmem)
  have hB : 0 < (ball S W).card := card_pos.mpr ⟨_,one_mem _ _⟩
  have ha' : A.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((by positivity : (0:ℝ) < ((ball S W).card:ℝ)^(1-theta)).trans_le hsize))
  obtain ⟨A',ha',E₀,he₀,hr,hcount⟩ :=
    common_range hn' H.frame.symm ha ha' hp.words hlist hqp hunion
  have hlB := hl.trans (log_le_log (Nat.cast_pos.mpr hn') (Nat.cast_le.mpr (sparse_size H)))
  have hsize' := family_size hB hlB hsize H.growth hcount
  have hsum := forward_sum ha' hr hlist
  have hsum' : ∑ y ∈ cyc h l, (((A'.image fun d => d y).card):ℝ) ≤ (cyc h l).card * Q^6 :=
    hsum.trans ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr he₀).trans hnear) hqp.le).trans_eq
      (by change (↑(cyc h l).card * Q^5 * Q:ℝ) = _; ring))
  obtain ⟨E,he,hfwd⟩ := many_forward hq hsum'
  refine ⟨A',E,ha'.trans ha,hsize',?_,fun y hy => (hfwd y hy).trans hsmall⟩
  have hb := le_of_mul_le_mul_right (hf.trans hbig) hqp
  have htop := le_of_sq_le_sq hb (Nat.cast_nonneg (α:=ℝ) _)
  have hbot : ((cyc h l).card:ℝ) ≤ 2*E.card := by exact_mod_cast he
  exact le_of_mul_le_mul_left (htop.trans hbot) (by norm_num : (0:ℝ) < 2)

theorem list_of_power_step {b n₀ : ℕ} (h : PowerStep b n₀) : ListStep b n₀ rho := by
  intro X _ _ S U W k hn hs
  obtain ⟨g,hg⟩ := h S U W k hn hs
  exact lists_of_powers hs hg

end
end PolyDiam.Short

end

-- PolyListThreshold
section

/-! # Selecting a power with many fixed points (A16)
Use the K-th largest nonempty period population as the cutoff.
Every strictly larger class is small by the excluded fixed-set case. -/
namespace PolyDiam.Short
open Finset Real Equiv WordBall
noncomputable section

def K : ℕ := 10^18
def iterations : ℕ := 3000
def limit : ℕ := K*iterations + 5

theorem K_pos : 1 ≤ K := by norm_num [K]

set_option exponentiation.threshold 2048 in
theorem many_tiny {n : ℕ} (hn : 0 < n) (hl : 10^1000 ≤ log n) :
    (1000:ℝ)*K*(n:ℝ)^(1-tau) < n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht := log_le_sub_one_of_pos (by norm_num [K] : 0 < (1000:ℝ)*K)
  rw [← log_lt_log_iff (by have hk := K_pos; positivity) hp,log_mul
    (by have hk := K_pos; positivity) (by positivity),log_rpow hp]
  unfold K tau at *
  push_cast at ht ⊢
  norm_num at hl ht ⊢
  linarith only [ht,hl]

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : Perm V} {S : Finset (Perm V)} {W : ℕ}

def heavy (g : Perm V) (t : ℕ) := univ.filter fun x => t < (cyc g (period g x)).card

structure Threshold (g : Perm V) (t : ℕ) : Prop where
  pos : 0 < t
  cap : K*t ≤ Fintype.card V
  exceptional : 1000*(heavy g t).card ≤ Fintype.card V
  large : Fintype.card V ≤ 2*t^2

def upper (g : Perm V) (t : ℕ) := (bands g).filter fun r => t ≤ (cyc g r).card

theorem heavy_count (g : Perm V) (t : ℕ) :
    ∑ r ∈ upper g (t+1), ((cyc g r).card:ℝ) = (heavy g t).card := by
  rw [sum_bands]
  have he : univ.filter (fun x => period g x ∈ upper g (t+1)) = heavy g t := by
    ext x
    simp [heavy,upper,period_mem]
  rw [he]

theorem small_total {t : ℕ} (h : 1000*(heavy g t).card ≤ Fintype.card V) :
    Fintype.card V ≤ 2*t^2 := by
  let L := (bands g).filter fun r => (cyc g r).card ≤ t
  have hm : L ⊆ Icc 1 t := by
    intro r hr
    obtain ⟨hr,ht⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(band_info hr).1,(band_info hr).2.2.trans ht⟩
  have hl : L.card ≤ t := by simpa using card_le_card hm
  have hc : ∑ r ∈ L, (cyc g r).card ≤ t^2 := by
    refine (sum_le_card_nsmul L (fun r => (cyc g r).card) t
      (fun r hr => (mem_filter.mp hr).2)).trans ?_
    rw [smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ hl
  have he : (∑ r ∈ L, (cyc g r).card) + (heavy g t).card = Fintype.card V := by
    have he' := sum_filter_add_sum_filter_not (bands g) (fun r => (cyc g r).card ≤ t)
      (fun r => ((cyc g r).card:ℝ))
    rw [sum_bands_total] at he'
    have hu : ((bands g).filter fun r => ¬ (cyc g r).card ≤ t) = upper g (t+1) := by
      ext r
      simp [upper]
    rw [hu,heavy_count] at he'
    unfold L
    exact_mod_cast he'
  omega

theorem small_bands {n : ℕ} (_hn : n = Fintype.card V)
    (ht : (1000:ℝ)*K*(n:ℝ)^(1-tau) < n)
    (hg : ∀ r ∈ bands g, ((cyc g r).card:ℝ) ≤ (n:ℝ)^(1-tau))
    {D : Finset ℕ} (hd : D ⊆ bands g) (hc : D.card ≤ K) :
    1000*(∑ r ∈ D, ((cyc g r).card:ℝ)) < n := by
  apply lt_of_le_of_lt _ ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he := sum_le_card_nsmul D (fun r => ((cyc g r).card:ℝ)) ((n:ℝ)^(1-tau))
    (fun r h => hg r (hd h))
  rw [nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))

theorem kth (hn : 0 < Fintype.card V)
    (ht : (1000:ℝ)*K*(Fintype.card V:ℝ)^(1-tau) < Fintype.card V)
    (hg : ∀ r ∈ bands g, ((cyc g r).card:ℝ) ≤ (Fintype.card V:ℝ)^(1-tau)) :
    ∃ t : ℕ, 0 < t ∧ K ≤ (upper g t).card ∧ 1000*(heavy g t).card ≤ Fintype.card V := by
  let n := Fintype.card V
  have hu : K ≤ (upper g 1).card := by
    have he : upper g 1 = bands g := filter_eq_self.mpr fun r hr =>
      (band_info hr).1.trans (band_info hr).2.2
    rw [he]
    by_contra! h
    have hb := small_bands rfl ht hg (Subset.rfl) h.le
    rw [sum_bands_total] at hb
    linarith only [hb,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  let M := (Icc 1 n).filter fun t => K ≤ (upper g t).card
  obtain ⟨t,ht',hmax⟩ := exists_max_image M id ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,hu⟩⟩
  obtain ⟨ht',hU⟩ := mem_filter.mp ht'
  have hp := (mem_Icc.mp ht').1
  have hnext : (upper g (t+1)).card < K := by
    by_contra! h
    obtain ⟨r,hr⟩ := card_pos.mp (K_pos.trans h)
    have ht'' := (mem_filter.mp hr).2.trans (card_le_univ _)
    exact (Nat.lt_irrefl _) (hmax (t+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht''⟩,h⟩))
  have hv := small_bands rfl ht hg (show upper g (t+1) ⊆ bands g from filter_subset _ _) hnext.le
  rw [heavy_count] at hv
  exact ⟨t,hp,hU,by exact_mod_cast hv.le⟩

theorem threshold_power (hn : 0 < Fintype.card V)
    (hl : 10^1000 ≤ log (Fintype.card V))
    (hg : ∀ r ∈ bands g, ((cyc g r).card:ℝ) ≤ (Fintype.card V:ℝ)^(1-tau)) :
    ∃ t q : ℕ, Threshold g t ∧ 1 ≤ q ∧ q ≤ (Fintype.card V)^K ∧
      K*t ≤ PolyDiam.fixed (g^q) := by
  obtain ⟨t,hp,hU,he⟩ := kth hn (many_tiny hn hl) hg
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq hU
  let q := ∏ r ∈ D, r
  have hm : D ⊆ bands g := hD.trans (filter_subset _ _)
  have h₁ : 0 < q := prod_pos fun r hr => (band_info (hm hr)).1
  have h₂ : q ≤ (Fintype.card V)^K := by
    rw [← hc,← prod_const]
    exact prod_le_prod' fun r hr => (band_info (hm hr)).2.1
  have h₃ : K*t ≤ PolyDiam.fixed (g^q) := by
    have hf : (∑ r ∈ D, (cyc g r).card) =
        (univ.filter fun x => period g x ∈ D).card := by exact_mod_cast sum_bands g D
    calc
      _ = ∑ _r ∈ D, t := by rw [sum_const,smul_eq_mul,hc]
      _ ≤ ∑ r ∈ D, (cyc g r).card := sum_le_sum fun r hr => (mem_filter.mp (hD hr)).2
      _ ≤ _ := by
        rw [hf]
        refine card_le_card ?_
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(period_fixed _ _ _).mpr
          (dvd_prod_of_mem id (mem_filter.mp hx).2)⟩
  exact ⟨t,q,⟨hp,h₃.trans (card_le_univ _),he,small_total he⟩,h₁,h₂,h₃⟩

end
end PolyDiam.Short

end

-- PolyListOrder
section

/-! # Prescribing enough cycle lengths for all starting powers -/
namespace PolyDiam.Short
open Finset Equiv Real WordBall LowDegree Hexagon.Middle
noncomputable section

theorem limit_pos : 0 < limit := by unfold limit; omega

theorem budget_eq : powerBudget = limit + 3 := by
  norm_num [powerBudget,limit,K,iterations]

theorem length_room {n : ℕ} (hn : 0 < n) (hl : 10^1000 ≤ log n) :
    let m := ⌈10*log (n^limit:ℕ)⌉₊
    n^limit < Nat.lcmUpto m ∧ m^2 ≤ ⌈log n^4⌉₊ ∧ 0 < m := by
  intro m
  have hl' : 10^100 ≤ log n := le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) hl
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : log (n^limit:ℕ) = limit*log n := by rw [Nat.cast_pow,log_pow]
  have ht : 100000000 ≤ log (n^limit:ℕ) := by
    rw [he]
    have hh : (1:ℝ) ≤ limit := by exact_mod_cast limit_pos
    exact le_trans ((by norm_num : (100000000:ℝ) ≤ 10^100).trans hl')
      (le_mul_of_one_le_left (by linarith only [hl']) hh)
  refine ⟨(many_lengths ht rfl).1,?_,Nat.ceil_pos.mpr (by linarith only [ht])⟩
  have hu : (m:ℝ) ≤ (log n)^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10*log (n^limit:ℕ) by linarith only [ht])
    rw [he] at h
    unfold limit K iterations at h
    norm_num at h
    unfold m
    rw [he]
    unfold limit K iterations
    norm_num
    nlinarith only [h,hl']
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans
    ((show ((log n)^2)^2 = log n^4 by ring).le.trans (Nat.le_ceil _))

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {U W k : ℕ} {ρ : ℝ}

theorem forcing (H : Start S U) :
    ∃ g ∈ ball S (2*U), (Fintype.card V)^limit < orderOf g := by
  let n := Fintype.card V
  let m := ⌈10*log (n^limit:ℕ)⌉₊
  have hn := (Hexagon.Induct.mark_bounds H.frame).2.2.1
  have hp : 0 < n := (by decide : 0 < 9).trans_le H.frame.nine_le
  obtain ⟨h₁,h₂,hm⟩ := length_room hp (log_floor H.frame.logs H.frame.pos)
  let t := Fintype.card (Blocks m)
  have ht : t ≤ Hexagon.Induct.mark n := (blocks_fit m).trans h₂
  have ht' : 1 ≤ t := Fintype.card_pos_iff.mpr ⟨⟨⟨0,hm⟩,0⟩⟩
  obtain ⟨σ,hσ,_,ha⟩ := H.law.mono le_rfl ht hn
  obtain ⟨e⟩ : Nonempty (Blocks m ↪ V) := Function.Embedding.nonempty_of_card_le (ht.trans hn)
  let b : Fin t ≃ Blocks m := (Fintype.equivFin _).symm
  let rot : Perm (Blocks m) := Equiv.sigmaCongrRight (fun i => Equiv.addRight (1:Fin (i.val+1)))
  obtain ⟨g,hg,hgp⟩ := reach_accurate H.frame.symm ht' hσ ha
    (b.toEmbedding.trans e) ((b.trans rot).toEmbedding.trans e)
  refine ⟨g,hg,h₁.trans_le (Nat.le_of_dvd (orderOf_pos _) (forced_order e g ?_))⟩
  intro i j
  obtain ⟨x,hx⟩ := b.surjective ⟨i,j⟩
  have he : g (e (b x)) = e (rot (b x)) := hgp x
  rw [hx] at he
  exact he

structure Long (S : Finset (Perm V)) (W : ℕ) (g : Perm V) : Prop where
  words : ∀ j ≤ (Fintype.card V)^limit, g^j ∈ ball S W
  fresh : ∀ j, 0 < j → j ≤ (Fintype.card V)^limit → g^j ≠ 1

theorem long_word (H : Sparse S U W k powerBudget ρ) : ∃ g, Long S W g := by
  obtain ⟨g,hg,ho⟩ := forcing H.toStart
  refine ⟨g,?_,?_⟩
  · intro j hj
    refine ball_mono (le_trans ?_ H.budget) (Seventeen.word_power hg j)
    have hn : 2 ≤ (Fintype.card V)^3 :=
      ((by decide : 2 ≤ 9).trans H.frame.nine_le).trans
        (le_self_pow₀ (by have := H.frame.nine_le; omega) (by decide))
    rw [budget_eq,pow_add,show 2*U*j = U*(j*2) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hj hn)
  · intro j hp hj he
    exact (hj.trans_lt ho).not_ge (Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr he))

end
end PolyDiam.Short

end

-- PolyListProduct
section

/-! # Using the product bound (A16)
The only form needed has both endpoint sets equal to one short
centralizer and the middle set equal to a family of conjugates. -/
namespace PolyDiam.Short
open Finset Equiv Real WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {U W k b : ℕ} {ρ : ℝ} {g : Perm V}

def orbit (S : Finset (Perm V)) (W : ℕ) (h : Perm V) :=
  (ball S W).image fun a => a * h * a⁻¹

theorem orbit_nonempty (S : Finset (Perm V)) (W : ℕ) (h : Perm V) :
    (orbit S W h).Nonempty :=
  ⟨_,mem_image_of_mem _ (one_mem S W)⟩

theorem orbit_size (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Perm V) :
    (ball S W).card ≤ (orbit S W h).card * (central S W h).card := by
  have he := conjugate_count (W := W) (h := h) hs (orbit S W h)
    (fun d : ↥(ball S W) => d.val) (fun d => d.val*h*d.val⁻¹)
    (fun d => ball_mono (by omega : W ≤ 2*W) d.property)
    (fun d => mem_image_of_mem _ d.property) (fun _ _ h => h) (fun _ _ _ h => Subtype.ext h)
  rwa [Fintype.card_coe] at he

def Product (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ (g : Perm V) (t : ℕ), Threshold g t →
    ∀ h ∈ ball S W, K*t ≤ PolyDiam.fixed h →
      (central S W g).card * (orbit S W h).card * (central S W g).card ≤
        2 * (ball S (30*W)).card

theorem central_pair (hs : ∀ g ∈ S, g⁻¹ ∈ S) (prod : Product S W)
    {t : ℕ} (ht : Threshold g t) {h : Perm V}
    (hh : h ∈ ball S W) (hf : K*t ≤ PolyDiam.fixed h) :
    (central S W g).card^2 * (ball S W).card ≤
      2 * (ball S (30*W)).card * (central S W h).card := by
  refine (Nat.mul_le_mul_left _ (orbit_size hs h)).trans ?_
  rw [show (central S W g).card^2 * ((orbit S W h).card * (central S W h).card) =
    ((central S W g).card * (orbit S W h).card * (central S W g).card) *
      (central S W h).card by ring]
  exact Nat.mul_le_mul_right _ (prod g t ht h hh hf)

theorem log_central_pair (H : Sparse S U W k b ρ) (prod : Product S W)
    {t : ℕ} (ht : Threshold g t) {h : Perm V}
    (hh : h ∈ ball S W) (hf : K*t ≤ PolyDiam.fixed h) :
    2*log (central S W g).card ≤ log (central S W h).card + ρ * log (ball S W).card + 1 := by
  have hB : (0:ℝ) < (ball S W).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,one_mem _ _⟩)
  have hC : (0:ℝ) < (central S W g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
  have hD : (0:ℝ) < (central S W h).card :=
    Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
  have h₁ : ((central S W g).card:ℝ)^2 * (ball S W).card ≤
      2 * ((ball S W).card:ℝ)^(1+ρ) * (central S W h).card := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left H.growth (by norm_num : (0:ℝ) ≤ 2)) hD.le)
    exact_mod_cast central_pair H.frame.symm prod ht hh hf
  have hx := log_le_log (by positivity) h₁
  rw [log_mul (by positivity) hB.ne',log_mul (by positivity) hD.ne',
    log_mul (by norm_num) (by positivity),log_pow,log_rpow hB] at hx
  push_cast at hx
  linarith only [hx,log_two_lt_d9]

theorem power_bands (H : Sparse S U W k b ρ) (h : Long S W g)
    {a : ℕ} (ha : 0 < a) (hu : a*(Fintype.card V)^K ≤ (Fintype.card V)^limit) :
    ∀ d ∈ bands (g^a), ((cyc (g^a) d).card:ℝ) ≤ (Fintype.card V:ℝ)^(1-tau) := by
  intro d hd
  obtain ⟨hd₁,hd₂,_⟩ := band_info hd
  have hD : a*d ≤ (Fintype.card V)^limit := (Nat.mul_le_mul_left a
    (hd₂.trans (le_self_pow₀ ((by decide : 1 ≤ 9).trans H.frame.nine_le)
    (Nat.ne_of_gt K_pos)))).trans hu
  have hc : (cyc (g^a) d).card ≤ PolyDiam.fixed (g^(a*d)) := by
    refine card_le_card ?_
    intro x hx
    rw [pow_mul]
    exact mem_filter.mpr ⟨mem_univ _,(period_fixed _ _ _).mpr ((mem_filter.mp hx).2.dvd)⟩
  apply le_trans (Nat.cast_le.mpr hc)
  by_contra! hlt
  exact H.few ⟨g^(a*d),ball_mono (by omega : W ≤ 30*W) (h.words _ hD),
    h.fresh _ (Nat.mul_pos ha hd₁) hD,hlt.le⟩

theorem next_central (H : Sparse S U W k b ρ) (prod : Product S W) (h : Long S W g)
    {a : ℕ} (ha : 0 < a) (hu : a*(Fintype.card V)^K ≤ (Fintype.card V)^limit) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (Fintype.card V)^K ∧
      2*log (central S W (g^a)).card ≤
      log (central S W (g^(a*q))).card + ρ * log (ball S W).card + 1 := by
  have hn : 0 < Fintype.card V := (by decide : 0 < 9).trans_le H.frame.nine_le
  obtain ⟨t,q,ht,hq,hup,hf⟩ := threshold_power hn
    (log_floor H.frame.logs H.frame.pos) (power_bands H h ha hu)
  have hw := h.words _ ((Nat.mul_le_mul_left _ hup).trans hu)
  rw [pow_mul] at hw
  refine ⟨q,hq,hup,?_⟩
  rw [pow_mul]
  exact log_central_pair H prod ht hw hf

end
end PolyDiam.Short

end

-- PolyListIteration
section

/-! # Iterating the small-centralizer estimate
A common long-order permutation works for every exponent between 1 and n.
All radius costs occur before starting the iteration. -/
namespace PolyDiam.Short
open Equiv Real WordBall Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {U W k b : ℕ}
    {ρ : ℝ} {g : Perm V}

theorem central_iterations (H : Sparse S U W k b ρ) (prod : Product S W) (h : Long S W g)
    (hrho : 0 ≤ ρ) (r : ℕ) {a : ℕ} (ha : 0 < a)
    (hu : a*(Fintype.card V)^(K*r) ≤ (Fintype.card V)^limit) :
    log (central S W (g^a)).card ≤
      (1/2:ℝ)^r * ((1+ρ) * log (ball S W).card) + (ρ*log (ball S W).card+1) := by
  induction r generalizing a with
  | zero =>
    have hC : (0:ℝ) < (central S W (g^a)).card :=
      Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
    have hB : (1:ℝ) ≤ (ball S W).card := by
      exact_mod_cast (show 1 ≤ (ball S W).card from card_pos.mpr ⟨1,one_mem _ _⟩)
    have hsub : central S W (g^a) ⊆ ball S (30*W) :=
      (filter_subset _ _).trans (ball_mono (by omega : 8*W ≤ 30*W))
    have hle := log_le_log hC ((Nat.cast_le.mpr (card_le_card hsub)).trans H.growth)
    rw [log_rpow (zero_lt_one.trans_le hB)] at hle
    rw [pow_zero,one_mul]
    exact le_add_of_le_of_nonneg hle (add_nonneg (mul_nonneg hrho (log_nonneg hB)) zero_le_one)
  | succ r ih =>
    have hn : 0 < Fintype.card V := (by decide : 0 < 9).trans_le H.frame.nine_le
    rw [Nat.mul_succ,add_comm (K*r),pow_add,← mul_assoc] at hu
    have hu' := (Nat.le_mul_of_pos_right _ (pow_pos hn _)).trans hu
    obtain ⟨q,hq,hup,he⟩ := next_central H prod h ha hu'
    have hc := ih (Nat.mul_pos ha hq)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hup)).trans hu)
    rw [pow_succ]
    linarith only [he,hc]

set_option exponentiation.threshold 4096 in
theorem central_scale {B : ℕ} (hl : 10^1000 ≤ log B) :
    (1/2:ℝ)^iterations * ((1+rho) * log B) + (rho*log B+1) ≤ zeta * log B := by
  unfold iterations rho zeta
  norm_num at hl ⊢
  linarith only [hl]

theorem powers_of_product (H : Sparse S U W k powerBudget rho)
    (prod : Product S W) : ∃ g, Powers S W g := by
  obtain ⟨g,hg⟩ := long_word H
  have hn := H.frame.nine_le
  have hn' : 1 ≤ Fintype.card V := by omega
  refine ⟨g,?_,?_⟩
  · intro j hj
    exact hg.words j (hj.le.trans
      (Nat.pow_le_pow_right hn' (by unfold limit; omega : 2 ≤ limit)))
  intro j hj hj'
  have hu : j*(Fintype.card V)^(K*iterations) ≤ (Fintype.card V)^limit := by
    rw [limit,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (hj'.trans (le_self_pow₀ hn' (by decide)))
  have hl := (log_floor H.frame.logs H.frame.pos).trans
    (log_le_log (Nat.cast_pos.mpr hn') (Nat.cast_le.mpr (sparse_size H)))
  have hb : (0:ℝ) < (ball S W).card := Nat.cast_pos.mpr (hn'.trans (sparse_size H))
  have hc : (0:ℝ) < (central S W (g^j)).card :=
    Nat.cast_pos.mpr (card_pos.mpr (central_nonempty _ _ _))
  rw [← log_le_log_iff hc (by positivity),log_rpow hb]
  exact (central_iterations H prod hg rho_pos.le iterations hj hu).trans (central_scale hl)

theorem lists_of_product (H : Sparse S U W k powerBudget rho)
    (prod : Product S W) : Lists S W := by
  obtain ⟨g,hg⟩ := powers_of_product H prod
  exact lists_of_powers H hg

def ProductStep (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k powerBudget rho → Product S W

theorem step_of_product {n₀ : ℕ} (h : ProductStep n₀) : ListStep powerBudget n₀ rho := by
  intro X _ _ S U W k hn hs
  exact lists_of_product hs (h S U W k hn hs)

end
end PolyDiam.Short

end
