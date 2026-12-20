There is an absolute constant $C>0$ such that every undirected Cayley graph of $A_n$ or $S_n$ on a generating set has diameter at most $n^C$ for $n\ge 3$. The same exponent works for both families, all degrees and all generating sets. This gives the polylogarithmic bound in the order of the group predicted by Babai's conjecture for these families.

This formalization follows [Polynomial diameter bounds for alternating and symmetric groups](https://hexagonmath.org/2612.04299v2) by Matija Bucić, Fankang He and Filip Kučerák (Hexagon 2612.04299v2).

The main step turns a lower bound on the size of one word ball into coverage of the alternating group. We first mix on short tuples and use induction on the degree. For longer tuples we track both the size of the ball and the number of points on which a random word is nearly uniform. When growth is slow, a word with many fixed points lets us finish. In the remaining case, short lists of possible images and a comparison of two probability laws extend the mixing estimate. The cost of the iteration is polynomial.

To obtain the initial ball, we distinguish whether it contains a permutation of order greater than $n^2$. The two cases lead to the required volume or to a word of small support, where commutators give a direct argument.
