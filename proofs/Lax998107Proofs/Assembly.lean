import Lax998107.BoundedOrder
import Lax998107.LargeOrder
import Lax998107.SmallSupport
import Lax998107.WordBound
import Lax998107.Diameter
import Lax998107.SignedWords
import Lax998107Proofs.Growth
import Lax998107Proofs.PolyVerified

namespace Lax998107Proofs.Assembly
open Equiv Real Lax998107
open scoped Pointwise

/--
---
conclusion: Lax998107.BoundedOrder.growth
assumptions:
---
Choose a scale depending on $\lceil H\rceil$. Apply the bounded-order
estimate to the walk on the prepared generators. Its alternative of
covering the group at the expanded radius is excluded by hypothesis.
-/
theorem bounded_order :
    ∀ H : ℝ, 0 < H → ∃ b n₀ : ℕ, 1 ≤ b ∧
      ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
        let n := Fintype.card X
        n₀ ≤ n → Setup.Prepared S → ¬ Setup.Covers S ((n^b)^40) →
          (∀ g ∈ Setup.ball S (n^b), orderOf g ≤ n^2) →
            H * (log n)^2 ≤ log (Setup.ball S (n^b)).card := by
  intro H hp
  obtain ⟨b,d,hb,h⟩ := PolyWalk.bounded_order H hp
  refine ⟨b,d,hb,?_⟩
  intro X _ _ S n hn hs
  exact h S hn (Interface.prepared_iff.mp hs)

/--
---
conclusion: Lax998107.LargeOrder.routes
assumptions:
---
Use the cycle structure of an element of large order. Unless we
obtain small support, the resulting permutations allow prescribed
images for a logarithmic number of points.
-/
theorem large_order :
    ∀ C : ℝ, 0 < C → ∃ j d : ℕ,
      ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
        let n := Fintype.card X
        d ≤ n → Setup.Prepared S → ∀ R : ℕ, 1 ≤ R →
          ∀ g ∈ Setup.ball S R, n^2 < orderOf g →
            Setup.Small S (R*n^j) ∨
              ∀ x y : Setup.Tuple X ⌈C*log n⌉₊, ∃ a ∈ Setup.ball S (R*n^j),
                Setup.onTuple ⌈C*log n⌉₊ a x = y := by
  intro C hp
  obtain ⟨j,d,h⟩ := HexOrder.large_order hp
  refine ⟨j,d,?_⟩
  intro X _ _ S n hn hs
  exact h S hn (Interface.prepared_iff.mp hs)

/--
---
conclusion: Lax998107.SmallSupport.cover
assumptions:
---
Take commutators with suitable conjugates to reduce the support.
Once we have a short three-cycle, its conjugates suffice to write
every even permutation. The bound includes the cost of conjugation.
-/
theorem small_support :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Setup.Prepared S → ∀ R : ℕ, 1 ≤ R → Setup.Small S R →
        Setup.Covers S (R * (Fintype.card V)^400) := by
  intro X _ _ S hs R hr ha
  exact Hexagon.small_covers (Interface.prepared_iff.mp hs) hr ha

/--
---
conclusion: Lax998107.WordBound.cover
assumptions:
- Lax998107.Volume.cover
- Lax998107.BoundedOrder.growth
- Lax998107.LargeOrder.routes
- Lax998107.SmallSupport.cover
---
Choose the volume threshold first. At the scale given by the bounded-order
estimate, either the expanded ball covers the group, the estimate applies,
or we have an element of large order. In the last case we get small
support or can count the images of one tuple to reach the threshold.
Take the maximum of the exponents and absorb the finitely many small
degrees using the factorial bound.
-/
theorem word_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
        Setup.Covers (S ∪ S⁻¹) ⌊(Fintype.card V : ℝ)^C⌋₊ := by
  obtain ⟨H,A,hH,_,hv⟩ := Growth.from_volume
  obtain ⟨b,d,_,hb⟩ := Lax998107.BoundedOrder.growth H hH
  obtain ⟨j,d',ho⟩ := Lax998107.LargeOrder.routes (2*H+2) (by linarith only [hH])
  refine PolyDiam.diameter_of_inputs (b := b) (j := j) (d₂ := d') (d₃ := d) ?_ hH hv ?_ ?_
  · intro X _ _ T hs R hr ha
    exact Lax998107.SmallSupport.cover T (Interface.prepared_iff.mpr hs) R hr ha
  · intro X _ _ T n hn hs
    exact ho T hn (Interface.prepared_iff.mpr hs)
  · intro X _ _ T n hn hs
    exact hb T hn (Interface.prepared_iff.mpr hs)

/--
---
conclusion: Lax998107.Diameter.bound
assumptions:
- Lax998107.WordBound.cover
---
Pass from signed words to paths in the Cayley graph. In the symmetric
group use the two cosets of the alternating group to obtain short
generators for the even permutations. An odd permutation costs at most
one additional letter. Increasing the common exponent by two suffices.
-/
theorem diameter_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) := PolyDiam.graph Lax998107.WordBound.cover

/--
---
conclusion: Lax998107.SignedWords.bound
assumptions:
- Lax998107.Diameter.bound
---
Round the common real exponent up to an integer. The ball about the
identity in the undirected Cayley graph consists exactly of products
of generators and their inverses up to the specified length.
-/
theorem signed_words :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g) := PolyPaper.specifications_agree.mp Lax998107.Diameter.bound

end Lax998107Proofs.Assembly
