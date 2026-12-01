# A noncomplementary diametral pair in the six-strand square flip graph

The square flip graph for the top cell of `Gr(3,6)` has diameter six. Of its 19 unordered diametral pairs, two have noncomplementary face labels. Either pair refutes the exclusivity clause in Wellman's 2018 statement of Farber's Conjecture 6.6. The proposed diameter takes the correct value at six strands. [Wellman, pp. 4, 18](https://math.mit.edu/documents/spur/2018Wellman.pdf)

Write `135` for the face label `{1,3,5}`. Each collection below also contains the six cyclic intervals `123, 234, 345, 456, 156, 126`.

| Collection | Remaining face labels |
| --- | --- |
| X | 135, 235, 145, 136 |
| Y | 124, 246, 346, 256 |
| Complement of X | 246, 146, 236, 245 |

The distance from X to Y is six. Complements use the same labeled hexagon and permute the six cyclic intervals. For example, the complement of `135` is `246`.

The [proof](PROOF.md) gives a six-move path, a lower bound for its length, and a certificate for the global diameter. The [Lean theorem](../../lean/SolvedConjectures/WellmanPlabic66.lean) covers all maximal weakly separated collections and all square moves in the face-label model. The published correspondence identifies that model with reduced plabic graphs modulo trivalent moves. [Oh, Postnikov and Speyer, Theorems 1.4 and 1.5 and Section 6](https://arxiv.org/pdf/1109.4434)

## Reproduce

From this directory, run the independent [Python verifier](verify.py).

```sh
python3 -B verify.py
```

It reconstructs all 34 vertices and 60 edges, computes shortest distances from every vertex, counts the diametral pairs, and checks the six moves from X to Y. It uses the Python standard library.

From the repository's `lean` directory, run the kernel-checked proof.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/WellmanPlabic66.lean
```

## Kernel axiom reports

```text
'WellmanPlabic66.maximal_iff_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'WellmanPlabic66.square_iff_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WellmanPlabic66.row_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'WellmanPlabic66.witness_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'WellmanPlabic66.witness_noncomplementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WellmanPlabic66.global_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WellmanPlabic66.six_strand_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```
