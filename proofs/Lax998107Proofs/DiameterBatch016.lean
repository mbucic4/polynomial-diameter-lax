import Lax998107Proofs.DiameterBatch014
import Lax998107Proofs.SixMix

namespace Lax998107Proofs

-- PropositionSixteen.lean
section

/-!
# Proposition 16

The two inputs still needed in this development are stated as hypotheses,
with a common sufficiently-large-degree threshold and a common upper bound
on their constants. They are the small-support conclusion of Proposition 3
and the one-point mixing increase of Proposition 5. No mixing law is assumed
for the starting ball.
-/
namespace WordBall
open Sixteen Finset
universe u

/-- Proposition 16 conditional on Propositions 3 and 5. The generating
set is symmetric, as in the convention for word balls throughout. -/
theorem proposition_sixteen_of_three_five {n₀ M : ℕ}
    (h3 : SmallSupportBound.{u} n₀ M) (h5 : OneMorePoint.{u} n₀ M) :
    ∃ H A : ℝ, 0 < H ∧ 0 < A ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
        (R : ℕ), (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → 1 ≤ R →
        H*Real.log (Fintype.card V) ≤ exponent S R →
        ∀ g ∈ alternatingGroup V,
          g ∈ ball S ⌊(R:ℝ)*Real.exp
            (A*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)))⌋₊ := by
  let C : ℝ := M + 10^26
  let H := Real.exp (Real.exp 100000) + n₀ + C
  let A := 10^40 + 10000*C
  have hc : 0 ≤ C := by unfold C; positivity
  have hH : Real.exp (Real.exp 100000) ≤ H := by unfold H; linarith [Nat.cast_nonneg (α:=ℝ) n₀]
  have h₀ : (n₀:ℝ) ≤ H := by unfold H; linarith only [Real.exp_pos (Real.exp 100000),hc]
  have hM : (M:ℝ)+10^21 ≤ H := by
    unfold H C
    linarith only [Real.exp_pos (Real.exp 100000),Nat.cast_nonneg (α:=ℝ) n₀]
  have hA : 10^40 ≤ A := by unfold A; linarith only [hc]
  have hac : 10000*C ≤ A := by unfold A; linarith
  refine ⟨H,A,(Real.exp_pos _).trans_le hH,by linarith only [hA],?_⟩
  intro V _ _ S R hs h9 hn hr ht
  have entry {E : Type u} [Fintype E] [DecidableEq E] (P : Finset (Equiv.Perm E)) (r : ℕ)
      (hp : ∀ g ∈ P, g⁻¹ ∈ P) (h9' : Nine P) (hn' : 9 ≤ Fintype.card E)
      (hr' : 1 ≤ r) (ht' : H*Real.log (Fintype.card E) ≤ exponent P r) :
      Entry P r C :=
    entry_from_five h5 hH h₀ hM hp h9' hn' hr' ht' (six_mix hp hn' h9')
  obtain ⟨X,hx,hcost,hfull⟩ := induction_on_degree hH hA hc hac (fun P r => entry P r)
    (fun P r w => finish_from_three h3 hH h₀ P r w) S R hs h9 hn hr ht
  exact fun g hg => ball_mono (log_radius _ X R A hx hr hcost) (hfull g hg)

end WordBall

end

-- CommDefs.lean
section

/-! The intersection, adjacent pairs, and isolated points used in Proposition 3. -/
namespace Three
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

def comm (a b : Perm V) := a*b*a⁻¹*b⁻¹

def near (a : Perm V) (x : V) : Finset V := {a x, a⁻¹ x}

def iso (a b : Perm V) : Finset V :=
  (a.support ∩ b.support).filter fun x =>
    Disjoint (near a x) b.support ∧ Disjoint (near b x) a.support

def hits (a : Perm V) (N : Finset V) := a.support.filter fun x => x ∈ N ∧ a x ∈ N

end Three


end

-- CommSupport.lean
section

/-!
# Counting the support of the cube of a commutator

We count the overlap with each image separately. The three disjoint sets
of points in the isolated cycles can then all be removed.
-/
namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x : V}

private lemma ainv (a : Perm V) (x : V) : a (a⁻¹ x) = x := a.apply_symm_apply x

private lemma inva (a : Perm V) (x : V) : a⁻¹ (a x) = x := a.symm_apply_apply x

variable [Fintype V] [DecidableEq V]

private lemma inv_fix (h : x ∉ a.support) : a⁻¹ x = x := by
  apply a.injective
  rw [ainv,Perm.notMem_support.mp h]

private lemma inv_mem (h : x ∈ a.support) : a⁻¹ x ∈ a.support := by
  rw [← Perm.apply_mem_support (f:=a),ainv]
  exact h

theorem support_cover (a b : Perm V) :
    let I := a.support ∩ b.support
    (comm a b).support ⊆ I ∪ I.image a ∪ I.image b := by
  intro I x hx
  have hm := Perm.mem_support.mp hx
  change a (b (a⁻¹ (b⁻¹ x))) ≠ x at hm
  by_cases ha : x ∈ a.support
  · by_cases hb : x ∈ b.support
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hb⟩))))
    · have h' : a⁻¹ x ∈ b.support := by
        by_contra hn
        exact hm (by rw [inv_fix hb,Perm.notMem_support.mp hn,ainv])
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨_,mem_inter.mpr ⟨inv_mem ha,h'⟩,ainv _ _⟩))))
  · have h' : b⁻¹ x ∈ a.support := by
      by_contra hn
      exact hm (by rw [inv_fix hn,ainv,Perm.notMem_support.mp ha])
    have hb : x ∈ b.support := by
      by_contra hn
      rw [inv_fix hn] at h'
      exact ha h'
    exact mem_union.mpr (.inr
      (mem_image.mpr ⟨_,mem_inter.mpr ⟨h',inv_mem hb⟩,ainv _ _⟩))

private lemma hits_le (a b : Perm V) :
    let I := a.support ∩ b.support
    (hits a b.support).card ≤ (I ∩ I.image a).card := by
  intro I
  rw [← card_image_of_injective (hits a b.support) a.injective]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb,hb'⟩ := mem_filter.mp hx
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨Perm.apply_mem_support.mpr ha,hb'⟩,
    mem_image.mpr ⟨x,mem_inter.mpr ⟨ha,hb⟩,rfl⟩⟩

private lemma cover_bound (a b : Perm V) :
    let I := a.support ∩ b.support
    (comm a b).support.card + (hits a b.support).card + (hits b a.support).card ≤
      3*I.card := by
  intro I
  have ha := hits_le a b
  have hb := hits_le b a
  dsimp only at ha hb
  rw [inter_comm b.support a.support] at hb
  have h₁ := card_union_add_card_inter I (I.image a)
  have h₂ := card_union_add_card_inter (I ∪ I.image a) (I.image b)
  rw [card_image_of_injective I a.injective] at h₁
  rw [card_image_of_injective I b.injective] at h₂
  have hb' : (hits b a.support).card ≤ ((I ∪ I.image a) ∩ I.image b).card :=
    hb.trans (card_le_card (inter_subset_inter (subset_union_left) (Subset.refl _)))
  have hs := card_le_card (support_cover a b)
  change (hits a b.support).card ≤ (I ∩ I.image a).card at ha
  change (comm a b).support.card ≤ (I ∪ I.image a ∪ I.image b).card at hs
  omega

lemma iso_conditions (h : x ∈ iso a b) :
    x ∈ a.support ∧ x ∈ b.support ∧ a x ∉ b.support ∧ a⁻¹ x ∉ b.support ∧
      b x ∉ a.support ∧ b⁻¹ x ∉ a.support := by
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  exact ⟨ha,hb,disjoint_left.mp h₁ (by simp [near]),disjoint_left.mp h₁ (by simp [near]),
    disjoint_left.mp h₂ (by simp [near]),disjoint_left.mp h₂ (by simp [near])⟩

theorem isolated_cycle (h : x ∈ iso a b) :
    comm a b x = a x ∧ comm a b (a x) = b x ∧ comm a b (b x) = x := by
  obtain ⟨_,_,ha,ha',hb,hb'⟩ := iso_conditions h
  simp only [comm,Perm.mul_apply]
  refine ⟨?_,?_,?_⟩
  · rw [inv_fix hb',ainv]
  · rw [inv_fix ha,inva,Perm.notMem_support.mp hb]
  · rw [inva,Perm.notMem_support.mp ha',ainv]

private def triples (a b : Perm V) :=
  iso a b ∪ (iso a b).image a ∪ (iso a b).image b

private lemma triples_card (a b : Perm V) : (triples a b).card = 3*(iso a b).card := by
  have h₁ : Disjoint (iso a b) ((iso a b).image a) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact (iso_conditions hx).2.2.1 (iso_conditions hy).2.1
  have h₂ : Disjoint (iso a b ∪ (iso a b).image a) ((iso a b).image b) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    apply (iso_conditions hx).2.2.2.2.1
    rcases mem_union.mp hy with h | h
    · exact (iso_conditions h).1
    · obtain ⟨z,hz,he⟩ := mem_image.mp h
      rw [← he]
      exact Perm.apply_mem_support.mpr (iso_conditions hz).1
  rw [triples,card_union_of_disjoint h₂,card_union_of_disjoint h₁,
    card_image_of_injective _ a.injective,card_image_of_injective _ b.injective]
  omega

private lemma triples_move (a b : Perm V) : triples a b ⊆ (comm a b).support := by
  intro y hy
  rw [Perm.mem_support]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · rw [(isolated_cycle h).1]
      exact Perm.mem_support.mp (iso_conditions h).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [(isolated_cycle hx).2.1]
      intro he
      apply (iso_conditions hx).2.2.1
      rw [← he]
      exact Perm.apply_mem_support.mpr (iso_conditions hx).2.1
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [(isolated_cycle hx).2.2]
    exact (Perm.mem_support.mp (iso_conditions hx).2.1).symm

private lemma triples_fixed (a b : Perm V) :
    Disjoint ((comm a b)^3).support (triples a b) := by
  refine disjoint_right.mpr fun y hy => Perm.notMem_support.mpr ?_
  rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle h
      rw [h₁,h₂,h₃]
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle hx
      rw [h₂,h₃,h₁]
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle hx
    rw [h₃,h₁,h₂]

theorem cube_bound (a b : Perm V) :
    ((comm a b)^3).support.card + (hits a b.support).card + (hits b a.support).card +
      3*(iso a b).card ≤ 3*(a.support ∩ b.support).card := by
  have h := card_le_card (union_subset (Perm.support_pow_le (comm a b) 3) (triples_move a b))
  rw [card_union_of_disjoint (triples_fixed a b),triples_card] at h
  have hb := cover_bound a b
  dsimp only at hb
  omega

theorem single_cycle (a b : Perm V) (h : (a.support ∩ b.support).card = 1) :
    (comm a b).IsThreeCycle := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have hi : x ∈ a.support ∩ b.support := by rw [hx]; simp
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  have only (y : V) (hya : y ∈ a.support) (hyb : y ∈ b.support) : y = x :=
    mem_singleton.mp (hx ▸ (show y ∈ a.support ∩ b.support from mem_inter.mpr ⟨hya,hyb⟩))
  have hix : x ∈ iso a b := by
    refine mem_filter.mpr ⟨hi,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_support.mp ha (only _ (Perm.apply_mem_support.mpr ha) h')
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ a⁻¹.support := by rwa [Perm.support_inv]
        exact Perm.mem_support.mp h₀ (only _ (inv_mem ha) h')
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_support.mp hb (only _ h' (Perm.apply_mem_support.mpr hb))
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ b⁻¹.support := by rwa [Perm.support_inv]
        exact Perm.mem_support.mp h₀ (only _ h' (inv_mem hb))
  apply card_support_eq_three_iff.mp
  have ht := card_le_card (triples_move a b)
  rw [triples_card] at ht
  have hp := card_pos.mpr (show (iso a b).Nonempty from ⟨x,hix⟩)
  have hc := cover_bound a b
  dsimp only at hc
  omega

end Three


end

-- Pin.lean
section

/-! Four prescribed images suffice to force a 2-cycle of the commutator.
The cube therefore remains nontrivial. -/
namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x y : V}

private lemma flip_cube (hne : x ≠ y) (h : a x = y) (h' : a y = x) : a^3 ≠ 1 := by
  intro he
  have hh := congrArg (fun c : Perm V => c x) he
  change (a^3) x = x at hh
  rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply,h,h',h] at hh
  exact hne hh.symm

private lemma inv_image {p : Perm V} {u v : V} (hp : p u = v) : p⁻¹ v = u := by
  rw [← hp]
  exact p.symm_apply_apply u

private lemma conj_image {p : Perm V} {u v : V} (hx : p u = x)
    (ha : a u = v) (hy : p v = y) : (p*a*p⁻¹) x = y := by
  change p (a (p⁻¹ x)) = y
  rw [inv_image hx,ha,hy]

private lemma comm_image {p q r : V}
    (hb : b p = x) (ha : a q = p) (hb' : b q = r) (ha' : a r = y) :
    comm a b x = y := by
  change a (b (a⁻¹ (b⁻¹ x))) = y
  rw [inv_image hb,inv_image ha,hb',ha']

variable [DecidableEq V]

private lemma four_le (u v s t : V) : ({u,v,s,t} : Finset V).card ≤ 4 := by
  have h₁ := card_insert_le u ({v,s,t} : Finset V)
  have h₂ := card_insert_le v ({s,t} : Finset V)
  have h₃ := card_insert_le s ({t} : Finset V)
  rw [card_singleton] at h₃
  omega

private lemma pin_long {p u : V} (hap : a p = x) (hax : a x = y)
    (hau : a u = u) (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y)
    (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  refine ⟨{p,x,y,u},swap p u,four_le _ _ _ _,?_⟩
  intro h hh
  have hp : h p = u := (hh p (by simp)).trans (swap_apply_left _ _)
  have hu : h u = p := (hh u (by simp)).trans (swap_apply_right _ _)
  have hx : h x = x := (hh x (by simp)).trans (swap_apply_of_ne_of_ne hxp hxu)
  have hy : h y = y := (hh y (by simp)).trans (swap_apply_of_ne_of_ne hyp hyu)
  have hbu := conj_image hp hap hx
  have hbx := conj_image hx hax hy
  have hbp := conj_image hu hau hu
  exact flip_cube hxy (comm_image hbu hau hbu hax) (comm_image hbx hap hbp hap)

private lemma pin_pairs {u v p q : V} (hau : a u = x) (hax : a x = u)
    (hay : a y = v) (hap : a p = p) (haq : a q = q)
    (hux : u ≠ x) (huy : u ≠ y) (huv : u ≠ v) (hxy : x ≠ y)
    (hxv : x ≠ v) (hyv : y ≠ v) (hpu : p ≠ u) (hpx : p ≠ x) (hpy : p ≠ y)
    (hqu : q ≠ u) (hqx : q ≠ x) (hqy : q ≠ y) (hqp : q ≠ p) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  let g : Perm V := swap q v * swap p u * swap u x * swap x y
  refine ⟨{u,x,p,q},g,four_le _ _ _ _,?_⟩
  intro h hh
  have hu : h u = x := by
    rw [hh u (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hux huy,swap_apply_left,
      swap_apply_of_ne_of_ne hpx.symm hux.symm,swap_apply_of_ne_of_ne hqx.symm hxv]
  have hx : h x = y := by
    rw [hh x (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne huy.symm hxy.symm,
      swap_apply_of_ne_of_ne hpy.symm huy.symm,swap_apply_of_ne_of_ne hqy.symm hyv]
  have hp : h p = u := by
    rw [hh p (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hpx hpy,swap_apply_of_ne_of_ne hpu hpx,
      swap_apply_left,swap_apply_of_ne_of_ne hqu.symm huv]
  have hq : h q = v := by
    rw [hh q (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hqx hqy,swap_apply_of_ne_of_ne hqu hqx,
      swap_apply_of_ne_of_ne hqp hqu,swap_apply_left]
  have hbu := conj_image hp hap hp
  have hbv := conj_image hq haq hq
  have hbx := conj_image hu hau hx
  have hby := conj_image hx hax hu
  exact flip_cube huv (comm_image hbu hax hbx hay) (comm_image hbv hay hby hax)

private lemma outside_ne [Fintype V] {u x : V} (hu : u ∉ a.support)
    (hx : x ∈ a.support) : u ≠ x := by
  intro he
  exact hu (he.symm ▸ hx)

theorem pin_nontrivial [Fintype V] (a : Perm V) (hm : 4 < a.support.card)
    (hn : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ x ∈ A, h x = g x) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  have hc : 1 < (univ \ a.support).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hc
  have hp' := (mem_sdiff.mp hp).2
  have hq' := (mem_sdiff.mp hq).2
  have hap := Perm.notMem_support.mp hp'
  have haq := Perm.notMem_support.mp hq'
  by_cases hinv : ∀ z, a (a z) = z
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < a.support.card by omega)
    have hx := Perm.apply_mem_support.mpr hu
    have hex : 0 < (a.support \ {u,a u}).card := by
      rw [card_sdiff]
      have ht : (({u,a u} : Finset V) ∩ a.support).card ≤ ({u,a u} : Finset V).card :=
        card_le_card inter_subset_left
      have hz := card_insert_le u ({a u} : Finset V)
      rw [card_singleton] at hz
      omega
    obtain ⟨y,hy⟩ := card_pos.mp hex
    obtain ⟨hy',hd⟩ := mem_sdiff.mp hy
    have huy : u ≠ y := fun h => hd (by simp [h])
    have hxy : a u ≠ y := fun h => hd (by simp [h])
    have huv : u ≠ a y := by
      intro h
      exact hxy ((congrArg a h).trans (hinv y))
    exact pin_pairs (a:=a) (x:=a u) (v:=a y) rfl (hinv u) rfl hap haq
      (Perm.mem_support.mp hu).symm huy huv hxy
      (fun h => huy (a.injective h)) (Perm.mem_support.mp hy').symm
      (outside_ne hp' hu) (outside_ne hp' hx) (outside_ne hp' hy')
      (outside_ne hq' hu) (outside_ne hq' hx) (outside_ne hq' hy') hpq.symm
  · push Not at hinv
    obtain ⟨z,hz⟩ := hinv
    have hxz : a z ≠ z := fun e => hz (by rw [e,e])
    have hxy : a z ≠ a (a z) := fun e => hxz (a.injective e).symm
    have hx := Perm.mem_support.mpr hxy.symm
    exact pin_long (a:=a) (p:=z) (y:=a (a z)) rfl rfl hap hxz hz hxy (outside_ne hp' hx).symm
      (outside_ne hp' (Perm.apply_mem_support.mpr hx)).symm

end Three


end

-- ConjSupport.lean
section

/-!
# Changing coordinates by a conjugating word

The second overlap count uses forward images. The isolation criterion
uses both forward images and preimages of the neighbors.
-/
namespace Three
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_conj (a h : Perm V) (x : V) :
    x ∈ (h*a*h⁻¹).support ↔ h⁻¹ x ∈ a.support := by
  rw [Perm.mem_support,Perm.mem_support,Perm.mul_apply,Perm.mul_apply]
  have he : h (a (h⁻¹ x)) = x ↔ a (h⁻¹ x) = h⁻¹ x := by
    constructor
    · intro e
      exact h.injective (e.trans (h.apply_symm_apply x).symm)
    · intro e
      rw [e]
      exact h.apply_symm_apply x
  exact not_congr he

theorem hits_conj (a h : Perm V) :
    (hits (h*a*h⁻¹) a.support).card =
      (a.support.filter (fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)).card := by
  let U := a.support.filter (fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)
  have he : hits (h*a*h⁻¹) a.support = U.image h := by
    ext x
    obtain ⟨z,rfl⟩ := h.surjective x
    rw [h.injective.mem_finset_image]
    have hh : h⁻¹ (h z) = z := h.symm_apply_apply z
    unfold hits U
    rw [mem_filter,mem_filter,mem_conj,Perm.mul_apply,Perm.mul_apply,hh]
  rw [he,card_image_of_injective _ h.injective]

theorem iso_of (a h : Perm V) (x z : V)
    (hx : x ∈ a.support) (hz : z ∈ a.support) (he : h⁻¹ x = z)
    (h₁ : ∀ y ∈ near a x, h⁻¹ y ∉ a.support)
    (h₂ : ∀ y ∈ near a z, h y ∉ a.support) : x ∈ iso a (h*a*h⁻¹) := by
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hx,(mem_conj a h x).mpr (he.symm ▸ hz)⟩,
    disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro y hy hy'
    exact h₁ y hy ((mem_conj a h y).mp hy')
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · rw [Perm.mul_apply,Perm.mul_apply,he]
      exact h₂ (a z) (by simp [near])
    · obtain rfl := mem_singleton.mp hy'
      rw [mul_inv_rev,mul_inv_rev,inv_inv,Perm.mul_apply,Perm.mul_apply,he]
      exact h₂ (a⁻¹ z) (by simp [near])

theorem word_cost {S : Finset (Perm V)} {W R : ℕ} {a h : Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hh : h ∈ ball S R) :
    comm a (h*a*h⁻¹) ∈ ball S (12*(W+R)) ∧ (comm a (h*a*h⁻¹))^3 ∈ ball S (12*(W+R)) := by
  have hb := WordBall.mul_mem (WordBall.mul_mem hh ha) (WordBall.inv_mem hs hh)
  have hc : comm a (h*a*h⁻¹) ∈ ball S (4*(W+R)) := by
    have hw := WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem ha hb)
      (WordBall.inv_mem hs ha)) (WordBall.inv_mem hs hb)
    exact ball_mono (by omega : W+(R+W+R)+W+(R+W+R) ≤ 4*(W+R)) hw
  refine ⟨ball_mono (by omega : 4*(W+R) ≤ 12*(W+R)) hc,?_⟩
  rw [pow_succ,pow_two]
  exact ball_mono (by omega : 4*(W+R)+4*(W+R)+4*(W+R) ≤ 12*(W+R))
    (WordBall.mul_mem (WordBall.mul_mem hc hc) hc)

end Three


end

-- Cells.lean
section

/-! Partial prescriptions for a random conjugator. All estimates use
unnormalized masses, so the conditional estimates need no division by
the probability of the prescriptions. -/
namespace Three
open Finset Equiv Law WordBall LowDegree
noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def Good (p : Prob V) : Prop :=
  ∀ k ≤ 9, ∀ x y : Tuple V k, (99999/100000:ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
    p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001/100000:ℝ)

def turn (d : Bool) (h : Perm V) : Perm V := if d then h⁻¹ else h

def cell (d : Bool) (A : Finset V) (g : Perm V) :=
  univ.filter fun h : Perm V => ∀ x ∈ A, turn d h x = g x

@[simp] theorem mem_cell {d : Bool} {A : Finset V} {g h : Perm V} :
    h ∈ cell d A g ↔ ∀ x ∈ A, turn d h x = g x := by simp [cell]

def mass (p : Prob V) (U : Finset (Perm V)) := ∑ h ∈ U, p.w h

def prob (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :=
  ∑ h ∈ U, if Q h then p.w h else 0

variable {p : Prob V} {U : Finset (Perm V)} {Q : Perm V → Prop}
  {A : Finset V} {g : Perm V} {d : Bool}

theorem mass_nn (p : Prob V) (U : Finset (Perm V)) : 0 ≤ mass p U :=
  sum_nonneg fun h _ => p.nonneg h

theorem prob_nn (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) : 0 ≤ prob p U Q := by
  refine sum_nonneg fun h _ => ?_
  split
  · exact p.nonneg h
  · exact le_rfl

theorem prob_le (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :
    prob p U Q ≤ mass p U := by
  refine sum_le_sum fun h _ => ?_
  split
  · exact le_rfl
  · exact p.nonneg h

theorem prob_all (p : Prob V) (h : ∀ t ∈ U, Q t) : prob p U Q = mass p U := by
  exact sum_congr rfl fun t ht => by simp only [h t ht,↓reduceIte]

theorem cell_flip (A : Finset V) (g : Perm V) :
    cell false A g = cell true (A.image g) g⁻¹ := by
  ext h
  simp only [mem_cell,turn,Bool.false_eq_true,↓reduceIte,mem_image]
  constructor
  · rintro hh _ ⟨x,hx,rfl⟩
    have hg : g⁻¹ (g x) = x := g.symm_apply_apply x
    rw [hg,← hh x hx]
    exact h.symm_apply_apply x
  · intro hh x hx
    have he := hh (g x) ⟨x,hx,rfl⟩
    rw [show g⁻¹ (g x) = x from g.symm_apply_apply x] at he
    exact (congrArg h he).symm.trans (h.apply_symm_apply _)

theorem cell_bounds (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    (99999/100000:ℝ) ≤ mass p (cell d A g) * (Fintype.card V).descFactorial A.card ∧
    mass p (cell d A g) * (Fintype.card V).descFactorial A.card ≤ (100001/100000:ℝ) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let x : Tuple V A.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let y := onTuple A.card g x
  have eqn (h : Perm V) : (∀ t ∈ A, turn d h t = g t) ↔
      onTuple A.card (turn d h) x = y := by
    constructor
    · intro hh
      exact Function.Embedding.ext fun i => hh _ (e i).property
    · intro hh t ht
      obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
      have he : turn d h (e i).val = g (e i).val := congrArg (fun z : Tuple V A.card => z i) hh
      rwa [hi] at he
  rw [← label_card]
  unfold mass cell
  rw [sum_filter]
  cases d
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn false h t = g t then p.w h else 0) =
        p.imageMass x y := by
      unfold Prob.imageMass
      simp only [eqn]
      rfl
    rw [he]
    exact hp _ hk x y
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn true h t = g t then p.w h else 0) =
        p.imageMass y x := by
      refine sum_congr rfl fun h _ => ?_
      have ht : onTuple A.card h⁻¹ x = y ↔ onTuple A.card h y = x := by
        constructor
        · intro hy
          rw [← hy,← onTuple_mul,mul_inv_cancel,onTuple_one]
        · intro hy
          rw [← hy,← onTuple_mul,inv_mul_cancel,onTuple_one]
      simp only [eqn]
      simp only [turn,↓reduceIte,ht]
    rw [he]
    exact hp _ hk y x

end
end Three

end

-- CountEvents.lean
section

/-!
# Counting points by summing their event probabilities

A bound on the weight of each point outside an exceptional set gives
a bound on the weighted cardinality, with the size of that set as loss.
-/

namespace Three
open WordBall Finset Law Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def avg (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ) : ℝ :=
  ∑ h ∈ U, p.w h * (f h:ℝ)

theorem avg_card (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) :
    avg p U (fun h => (F h).card) = ∑ x ∈ M, prob p U (fun h => x ∈ F h) := by
  unfold avg prob
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  symm
  refine Eq.trans (b := ∑ x ∈ M, if x ∈ F h then p.w h else 0) ?_ ?_
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ F h <;> simp [hx]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hf : M.filter (fun x => x ∈ F h) = F h := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub h hx))
  rw [hf,mul_comm]

theorem avg_low (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      r * mass p U ≤ prob p U (fun h => x ∈ F h)) :
    ((M.card:ℝ)-k)*r*mass p U ≤ avg p U (fun h => (F h).card) := by
  obtain ⟨E,hk,hE⟩ := hex
  have hcount : (M.card:ℝ)-k ≤ (M \ E).card := by
    apply sub_le_iff_le_add.mpr
    have he : (M ∩ E).card ≤ k := (card_le_card inter_subset_right).trans hk
    exact_mod_cast (show M.card ≤ (M \ E).card + k by
      have := card_sdiff_add_card_inter M E
      omega)
  rw [avg_card p U F univ (fun _ => subset_univ _)]
  calc
    _ ≤ ((M \ E).card:ℝ)*r*mass p U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hr) (mass_nn p U)
    _ = ∑ _x ∈ M \ E, r * mass p U := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ x ∈ M \ E, prob p U (fun h => x ∈ F h) :=
      sum_le_sum fun x hx => hE x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prob_nn _ _ _)

theorem avg_high (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      prob p U (fun h => x ∈ F h) ≤ r * mass p U) :
    avg p U (fun h => (F h).card) ≤ ((k:ℝ)+M.card*r)*mass p U := by
  obtain ⟨E,hk,hE⟩ := hex
  have hk' : ((M.filter fun x => x ∈ E).card:ℝ) ≤ k := by
    exact Nat.cast_le.mpr ((card_le_card (show M.filter (fun x => x ∈ E) ⊆ E from
      fun _ hx => (mem_filter.mp hx).2)).trans hk)
  rw [avg_card p U F M hsub]
  calc
    _ ≤ ∑ x ∈ M, ((if x ∈ E then mass p U else 0) + r * mass p U) := by
      refine sum_le_sum fun x hx => ?_
      split
      · exact (prob_le _ _ _).trans (le_add_of_nonneg_right (mul_nonneg hr (mass_nn p U)))
      · rename_i he
        rw [zero_add]
        exact hE x hx he
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        add_mul,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hk' (mass_nn p U)) le_rfl

theorem avg_witness (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ)
    (r : ℝ) (hu : 0 < mass p U) (ha : avg p U f ≤ r * mass p U) :
    ∃ h ∈ U, p.w h ≠ 0 ∧ (f h:ℝ) ≤ r := by
  have hw : ∃ h ∈ U, 0 < p.w h := by
    by_contra! h
    exact hu.not_ge (sum_nonpos h)
  obtain ⟨a,ha',hpos⟩ := hw
  by_contra! h
  apply ha.not_gt
  unfold avg mass
  rw [mul_comm,sum_mul]
  refine sum_lt_sum (fun b hb => ?_) ⟨a,ha',?_⟩
  · by_cases hz : p.w b = 0
    · simp only [hz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (h b hb hz).le (p.nonneg b)
  · exact mul_lt_mul_of_pos_left (h a ha' hpos.ne') hpos

end
end Three


end
