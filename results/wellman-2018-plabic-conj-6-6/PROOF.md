# Proof

## The square flip graph in face labels

Take six boundary points in cyclic order with fixed names 1 through 6. Two triples A and B are weakly separated if no four distinct points in cyclic order alternate between A ∖ B and B ∖ A. A vertex is an inclusion-maximal collection of pairwise weakly separated triples. For a cyclic quadruple a, b, c, d and a fifth point e, a move requires the four side labels eab, ebc, ecd and eda. It exchanges eac and ebd and preserves all other labels. This is the face-label description of the square flip graph for the uniform positroid. Its six cyclic interval labels form the Grassmann necklace. From each interval to the next, the point leaving is replaced by the point three positions ahead, giving Wellman's prescribed connectivity. [Oh, Postnikov and Speyer, Theorems 1.4, 1.5 and Section 6](https://arxiv.org/pdf/1109.4434) · [Wellman, pp. 4, 13, 18](https://math.mit.edu/documents/spur/2018Wellman.pdf)

## A pair exactly six moves apart

Suppress the six intervals 123, 234, 345, 456, 156 and 126. Take X with variable labels 135, 235, 145 and 136, and Y with variable labels 124, 246, 346 and 256. Complementing each triple of X gives variable labels 246, 146, 236 and 245. In particular, 124 belongs to Y and its complement 356 is absent from X.

The alternating-quadruple test gives the following compatibility table.

| Label of Y | Compatible variable labels of X |
| --- | --- |
| 124 | 145 |
| 246 | none |
| 346 | 136 |
| 256 | 235 |

When a path first inserts a variable label of Y, at most one of the four original variable labels can still be present. At least three original labels have therefore been removed, with at most one removal occurring on this first target insertion. At least two moves precede it. All four target labels must be inserted on different moves. Every path thus uses at least six moves.

The following exchanges give a path of that length. The third column lists the four side labels present immediately before each move.

| Step | Exchange | Four sides |
| --- | --- | --- |
| 1 | 235 → 134 | 123, 234, 345, 135 |
| 2 | 135 → 146 | 134, 145, 156, 136 |
| 3 | 136 → 124 | 123, 134, 146, 126 |
| 4 | 145 → 346 | 134, 345, 456, 146 |
| 5 | 134 → 246 | 124, 234, 346, 146 |
| 6 | 146 → 256 | 126, 246, 456, 156 |

## The global bound

Each cyclic interval is compatible with every triple, so maximality forces all six intervals. Of the 20 triples, 14 remain available. Exhausting their 16,384 subsets and testing pairwise weak separation and inclusion maximality gives 34 vertices. Applying the square rule for every increasing quadruple, each possible fifth point, and either diagonal gives 60 undirected edges. The numbers of vertices at distances zero through six from X are 1, 3, 6, 10, 6, 6 and 2. Breadth-first search from each of the 34 vertices gives maximum distance six. Seventeen complementary pairs and two further unordered pairs attain it. The [Python verifier](verify.py) derives all counts from the labeled hexagon.

The [Lean proof](../../lean/SolvedConjectures/WellmanPlabic66.lean) checks an all-pairs distance table against the following conditions, for every source i and destination j.

1. The entry is zero exactly when i = j.
2. For every neighbor k of i, the entry at (i,j) is at most one plus the entry at (k,j).
3. If i differs from j, some neighbor k of i has entry exactly one smaller.

The second condition bounds the entry by the length of every walk to j. Repeated descent in the third condition constructs a walk whose length equals the entry. All entries are at most six and the (X,Y) entry is six.

Lean checks its compatibility lookup for all 400 ordered pairs of triples against the alternating-quadruple definition. To certify that the distance table covers the graph, it branches on each variable label, skipping or keeping it while pruning conflicting choices. Its coverage lemma proves that each weakly separated collection lies in the union of the frozen labels and some leaf. It checks that each such union lies in a listed vertex, and that each listed vertex is weakly separated and maximal. Inclusion maximality then identifies every vertex with a table row. For every row, Lean checks equality of its listed neighbors with the set obtained from the defining square rule.

Wellman's statement requires every diametral pair in the square flip graph to have complementary face labels. X and Y contradict that requirement with the prescribed boundary labeling. Galashin, Postnikov and Williams depict the six-strand graph in Figure 1 and formulate a separate prediction concerning distances to designated opposites in Conjecture 2.10. [Wellman, Conjecture 6.6](https://math.mit.edu/documents/spur/2018Wellman.pdf) · [Galashin, Postnikov and Williams](https://arxiv.org/pdf/1909.05435)
