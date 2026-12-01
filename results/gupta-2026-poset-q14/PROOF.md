# A four-cycle lost when comparable edges are removed

Let $e(P)$ denote the number of linear extensions of a finite poset, and let $n(u,v)$ count extensions placing $u$ before $v$. Put an arrow $u\to v$ in $D(P)$ when $2n(u,v)>e(P)$. The digraph $D_{\mathrm{inc}}(P)$ retains the arrows between incomparable elements. A cycle spectrum is the set of lengths of simple directed cycles. Gupta asks whether the spectra always agree. [Question 14, §8](https://arxiv.org/html/2607.23926v2#S8)

## A 34-element witness

Take increasing chains $C_1,\ldots,C_{25}$, $X_1,\ldots,X_5$, and $Y_1,\ldots,Y_4$. Take the transitive closure after adjoining the nine relations

$$
\begin{gathered}
Y_2<C_8,\quad X_1<C_{17},\quad X_3<C_{21},\quad X_5<C_{22},
\quad C_{20}<X_3,\\
C_1<Y_1,\quad C_5<Y_2,\quad C_6<Y_3,\quad C_8<Y_4.
\end{gathered}
$$

Every prefix of a linear extension is the union of three chain prefixes. Their lengths $(c,x,y)$ describe an ideal precisely when inclusion of an upper endpoint of each displayed relation implies inclusion of its lower endpoint. Adding one eligible vertex at a time gives a bijection between the extensions and unit-step paths from $(0,0,0)$ to $(25,5,4)$ through eligible triples.

Let $p(s)$ count paths from the origin to $s$ and $q(s)$ paths from $s$ to the terminal state. An ineligible state has both counts zero. The initial prefix and terminal suffix counts are one. At other eligible states, sum the prefix counts of all predecessors or the suffix counts of all successors, respectively. Then $e(P)=4{,}225{,}719$. For each transition $s\to t$ that places $u$ while $v$ is still absent from $t$, add $p(s)q(t)$ to $n(u,v)$. Each extension with $u$ before $v$ has exactly one such transition. For distinct vertices, an arrow survives the restriction precisely when the reverse count is positive.

Partition the vertices into the following ordered blocks. An unbracketed vertex forms a singleton block.

```text
C1 C2 C3 Y1 C4 C5 X1 C6 Y2 C7 C8 C9 C10 C11 C12
[C13 C14 X2 Y3]
C15 C16 C17 C18 C19 C20 X3 Y4 X4 C21 X5 C22 C23 C24 C25
```

The counts give forward arrows between blocks. Thus every cycle lies in the displayed four-point block. The six winning comparisons inside it are

| Tail | Head | Extensions in this direction | Comparable? |
|---|---|---:|---|
| C13 | C14 | 4,225,719 | Yes |
| C14 | X2 | 2,118,018 | No |
| X2 | Y3 | 2,112,939 | No |
| Y3 | C13 | 2,112,915 | No |
| C13 | X2 | 2,377,122 | No |
| Y3 | C14 | 2,373,195 | No |

The first four rows form a four-cycle. Its first edge disappears on restriction. In the restricted block, both C vertices have X2 as their sole successor, so no simple cycle can use both. The directed triangle C13, X2, Y3 survives. This gives spectra $\{3,4\}$ and $\{3\}$ and answers Question 14 negatively.

### Lean proof for the finite witness

**Tier 1 (bulletproof).** `extensionWordEquiv` reads the inverse rank permutation from highest to lowest rank and writes the tag of each vertex's chain. To decode, start at the full triple. The head tag identifies the last vertex of that chain in the current prefix. Removing it leaves the legal predecessor triple. Induction recovers the unique labeled list and its rank permutation. `prefixWords_nodup` proves the enumeration lists each word once.

A permutation ranks $u$ before $v$ exactly when one of its chronological prefixes contains $u$ and omits $v$. These prefixes are suffixes of the reversed word. `extensionWordEquiv_separates` proves the equivalence for every pair, including $u=v$. To count qualifying words, mark the edge on which $u$ enters while $v$ is absent. Weight the prefix counts at each state by the number of completions from that state. Summing their recurrence over the grid cancels the contributions carried through intermediate states. The remaining sum is $p(s)q(t)$ over the marked edges, which is precisely `before u v`. This proves `card_linear_extensions_before`. Substitution into the strict-majority test gives `linear_extension_spectra` and `question14_counterexample_linear_extensions`.

## An unbounded difference

For each $N$, form the disjoint union of a chain $C_1<\cdots<C_N$ and two six-point orders $A,B$ with covers

$$
 A_0<A_1<A_5,\quad A_2<A_3<A_4<A_5,\qquad
 B_0<B_1,\quad B_0<B_2<B_3<B_4<B_5.
$$

Write $a=A_1$, $b=B_1$. There are 10 extensions of $A$ and 5 of $B$, hence $46{,}200\binom{N+12}{12}$ of the whole order. Deleting the chain from a uniform extension leaves a uniform extension of $A\sqcup B$, since every extension of the two arms has the same number of chain insertions.

Assign a uniform independent coordinate on $[0,1]$ to each vertex, condition on each component's order relations, and sort. Each total order originally has the same probability, so conditioning gives a uniform linear extension. The conditioned coordinates of different components are independent. For an arm vertex $z$, let $h_r$ count the arm extensions in which its rank is $r$. Its distribution function is

$$
F_z(t)=\frac{1}{\sum_{r=1}^6 h_r}\sum_{r=1}^6h_r
              \sum_{i=r}^6\binom 6i t^i(1-t)^{6-i}.
$$

Indeed, the $r$-th order statistic is at most $t$ exactly when at least $r$ of six independent draws are at most $t$. Each term with positive weight has positive density on $(0,1)$, so $F_z$ has a unique median there. The script enumerates the arm extensions, checks the following rational median brackets at both endpoints, and counts the 66 pairwise majorities of the arm union. The median lies strictly between $m/1000$ and $(m+1)/1000$.

| Vertex | B0 | A2 | A0 | B2 | A3 | B3 | b | a | A4 | B4 | B5 | A5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $m$ | 109 | 173 | 246 | 292 | 419 | 483 | 582 | 589 | 664 | 675 | 865 | 890 |

Every arm comparison points forward in this list except $a\to b$, which has probability $2327/4620$.

If $j/N\to t$ with $0<t<1$, the $j$-th chain coordinate has mean $j/(N+1)$ and variance at most $1/[4(N+2)]$. It therefore converges in probability to $t$. For an independent arm vertex $z$, the probability that $z$ precedes $C_j$ tends to $F_z(t)$, by boundedness and continuity. This probability increases strictly with $j$. Choose two rational points on opposite sides of each median, keeping the twelve intervals disjoint. For all sufficiently large $N$, the first chain index at which the probability reaches or exceeds one half falls inside the corresponding rescaled interval. The twelve cut positions consequently have the displayed order.

Delete $a\to b$. Inserting each arm vertex at its chain cut now gives a total vertex ordering in which all remaining arrows point forward. A tie yields no arrow and either placement works. Every cycle must therefore traverse $a\to b$ followed by a return path from $b$ to $a$. As the two are consecutive in the arm ordering, all internal vertices of that path belong to the chain. In the restricted graph, there is room for at most one internal vertex because all chain-to-chain edges disappear.

Set $u=7/12$ and $v=10/17$. Substitution into the rank formula gives

$$
 F_b(u)=\frac{1496117}{2985984}>\tfrac12,\qquad
 F_a(v)=\frac{12028150}{24137569}<\tfrac12.
$$

For all sufficiently large $N$, this yields $b\to C_j\to a$ throughout $\lceil uN\rceil\le j\le\lfloor vN\rfloor$. Choosing any nonempty increasing subsequence of these chain points gives a simple full cycle after adjoining $a\to b$. Each singleton also gives a restricted triangle. Thus the restricted spectrum is exactly $\{3\}$, while the full spectrum contains every integer from 3 through

$$
 \lfloor 10N/17\rfloor-\lceil 7N/12\rceil+3 .
$$

Since $v-u=1/204$, the number of lengths lost grows at least as $N/204-O(1)$.

## Kernel axiom reports

Lean 4.37.0-rc1 checked the module in 34.85 seconds of wall time, including Lake startup. Both the Lean command and the independent Python verifier exited 0.

```text
'GuptaPosetQ14.all_large_chain_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.growing_full_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.unbounded_missing_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.full_iff_path_majority' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.witness_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.discrepancy_for_witness_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.total_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.finite_spectra' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.question14_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.prefixWords_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.extensionWordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.extensionWordEquiv_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.cycle_length_of_vertex_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.cycle_from_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.pre_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.post_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.witnessOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.card_linear_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.card_linear_extensions_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.linear_extension_spectra' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.question14_counterexample_linear_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
```
