# Polynomial diameter of alternating and symmetric groups

[**Registered Lax submission · lax-998107**](https://laxarchive.org/lax-998107/)

Lean formalization by Matija Bucić.

For some absolute $C>0$, every generating set of $A_n$ or $S_n$ gives a connected undirected Cayley graph of diameter at most $n^C$ for every $n\ge 3$. The [main statement](concepts/Lax998107/Diameter.lean) imports only Mathlib. The existential quantifier on $C$ precedes the degree, the choice of group and the generating set.

## Original source

Matija Bucić, Fankang He and Filip Kučerák, [*Polynomial diameter bounds for alternating and symmetric groups*](https://hexagonmath.org/2612.04299v2), Hexagon 2612.04299v2, 19 December 2026.

## Proof at a glance

An arrow points from a result to a proof that uses it. The fifteen boxes correspond to the fifteen statements in the Lax proof network.

```mermaid
flowchart TD
  Lists["Short lists of images"] --> More["Mixing on longer tuples"]
  Test["Comparison of laws"] --> More
  More --> Last["Iteration at polynomial cost"]
  Fixed["Many fixed points"] --> Last
  Start["Mixing on short tuples"] --> Volume["From volume to diameter"]
  Last --> Volume
  Smaller["Growth or a smaller action"] --> Volume
  Volume --> Word["Uniform word bound for Aₙ"]
  Bounded["Bounded orders"] --> Word
  Large["Large order and tuple routing"] --> Word
  Small["Small support and commutators"] --> Word
  Word --> Main["Polynomial diameter of Aₙ and Sₙ"]
  Main --> Signed["Signed words"]
  Main --> Order["Bound in terms of group order"]
  classDef main fill:#18554b,color:#fff,stroke:#103b34
  class Main main
```

Start at the [word bound](concepts/Lax998107/WordBound.lean). At a suitable polynomial radius, either the ball already covers the group at an expanded radius, every element has bounded order, or one element has large order. The last two cases give enough volume or a word of small support. Commutators handle small support.

The [volume proposition](concepts/Lax998107/Volume.lean) explains why a single lower bound on the size of a word ball suffices. The first part of its proof mixes short tuples and can pass to a smaller action. The [last part](concepts/Lax998107/LastRange.lean) tracks the growth of the ball and the length of tuples on which we have a precise law. At slow growth we can finish if a nonidentity word fixes many points. Otherwise short image lists and a comparison estimate extend the tuple law.

The [signed word statement](concepts/Lax998107/SignedWords.lean) replaces graph distance by a product of generators and their inverses, with a positive integer exponent. The [group order statement](concepts/Lax998107/GroupOrder.lean) expresses the result in the form $(\log |G|)^C$. Both conclusions are uniform over the two families.

## Reading the Lean files

The [basic definitions](concepts/Lax998107/Setup.lean) and [definitions for the last part](concepts/Lax998107/Stage.lean) give the notation used by the intermediate statements. Each remaining concept declares one proposition as a Lean axiom. Lax checks a separate proof against each proposition and computes the other statements used in that proof.

| Proof file | Mathematical content |
| --- | --- |
| [Endgame](proofs/Lax998107Proofs/Endgame.lean) | Short lists, comparison, longer tuples, fixed points and iteration |
| [Growth](proofs/Lax998107Proofs/Growth.lean) | Initial mixing, the smaller action and induction on the degree |
| [Assembly](proofs/Lax998107Proofs/Assembly.lean) | The order cases, commutators, the word bound, graph diameter and signed words |
| [OrderCorollary](proofs/Lax998107Proofs/OrderCorollary.lean) | Passing from degree to group order |

[Interface](proofs/Lax998107Proofs/Interface.lean) relates the public definitions to those used in the supporting proofs. The underlying proof also retains a [direct Lean theorem](proofs/Lax998107Proofs/PolyComplete.lean) and a [separate check of the metric](proofs/Lax998107Proofs/PolyVerified.lean).

## Local checks

With the Lax CLI installed, run these commands in the submission root.

```sh
lax build --replay
lax serve
```

The Lean version and Mathlib revision are pinned in [manifest.yaml](manifest.yaml).
