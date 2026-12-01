# Proof

Write a vertex as $(i,j)$, with rows and columns numbered from zero. Consecutive entries in a row or column are adjacent. Join the last column in row $i$ to the first column in row $3-i$. In the four-by-four case this gives 16 vertices and 28 undirected edges.

## Seven colored vertices suffice

Read each nonzero digit as a single color.

```text
0 2 0 1
0 0 1 0
1 0 0 2
0 2 0 1
```

Each empty vertex has a neighbor of each color. For example, the empty top-left vertex sees color 2 immediately to its right and color 1 across the reflected seam. The two colors occur at distinct neighbors because each occupied vertex has one color. The support therefore also gives an ordinary 2-dominating set of size seven. Taking cardinalities of the color sets produces a weak 2-dominating function of weight seven.

## Six units cannot suffice

Let $f(v)$ be a weak 2-domination label and let $W$ be its total weight. Put $L(v)=2f(v)+\sum_{w\sim v}f(w)$. A positive label gives $L(v)\ge2$ by itself. At a zero this is the weak domination condition.

Give each vertex in an outer row multiplier 4 and each vertex in an inner row multiplier 3. The sum of the multipliers is 56. In the weighted sum of the loads, the coefficient of every $f(w)$ is 19. At an outer vertex the contributions are $2\cdot4+4+4+3$. At an inner vertex they are $2\cdot3+3+3+4+3$. The seam preserves the outer and inner row classes.

Thus $19W=112+\sum_v m(v)(L(v)-2)$. If $W\le6$, integrality forces $W=6$ and the slack sum must equal 2. Each summand is zero or at least 3, a contradiction. This proves $W\ge7$ without exhaustive search.

An ordinary 2-dominating set gives a feasible weak labeling by its indicator. Any 2-rainbow labeling gives a weak labeling by the cardinalities of its color sets. The lower bound therefore applies to all four minima. At $m=n=4$, the proposed bound $(m+2)n/3$ equals 8. [Conjecture and definitions](https://doi.org/10.1007/s40314-025-03201-2)

## Arbitrarily long reflected grids

Concatenate four-column copies of the matrix, reversing the row order in every other copy. At each internal block boundary, a horizontal neighbor supplies exactly the color seen across the seam of the original four-column witness. For odd $k$ the final block has the original row order and the closing seam is reflected. There are exactly seven singleton labels per block. This proves an upper bound of $7k$ for every odd $k$, below the proposed $8k$. Optimality on the longer grids is a separate question.

## Verification

The Lean theorem `ZerovnikMobius.four_minima` states attainment and minimality for each parameter. `weak_lower` proves the weighted inequality and `odd_lift_four_bounds` supplies witnesses for all four parameters on every odd lift. The Python verifier independently rebuilds the adjacency lists and exhausts all 59,229 weak labelings of weight at most six.

For comparison, a Roman label requires a neighbor of weight two at each zero. A weak Roman label allows one unit to move from an adjacent occupied vertex to the zero provided the resulting support dominates. Number the sites $4i+j$. Doubled Roman sites $0,3,9,10$ give weight eight. Single weak Roman sites $0,1,4,7,10,13$ give weight six. Python exhausts all lighter labelings for each definition.

<details>
<summary>Lean axiom audit</summary>

```text
'ZerovnikMobius.witness_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.witness_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.weak_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.four_minima' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.roman_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.weakRoman_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.lift_singletonRainbow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.lift_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.odd_lift_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZerovnikMobius.odd_lift_four_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
