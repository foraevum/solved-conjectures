# A sign obstruction to equivariant log-concavity

Write $V_d=R(\Pi_{n,m})_d$. Zhu's Conjecture 4.3 requires an $S_n$-equivariant injection $V_{d-1}\otimes V_{d+1}\hookrightarrow V_d\otimes V_d$ in each interior degree for $n\ge9$. The two sides have sign multiplicities 4 and 1 at $(n,m,d)=(20,6,15)$. For each odd $k\ge5$, taking $n=k^2-1$, $d=n-k$ and $k+1\le m\le n$ gives multiplicities 1 and 0. [Zhu, Conjecture 4.3](https://arxiv.org/html/2602.12623v1#S4)

## From partitions to matrices

By Proposition 3.29 and its proof, $V_d$ has a permutation basis indexed by the partitions of $[n]$ with $n-d$ blocks of sizes at most $m$. Tensoring two such permutation modules gives the simultaneous permutation representation on ordered pairs of partitions. [Zhu, Proposition 3.29](https://arxiv.org/html/2602.12623v1#S3.SS3)

Give the first partition's blocks row labels and the second partition's blocks column labels. Each element lies in one cell. The matrix of cell sizes determines the $S_n$-orbit up to independent row and column permutations. Indeed, after matching rows and columns, choose a bijection between the elements of each pair of matching cells. The union of those bijections relabels the entire ground set.

On one orbit, let $H$ be a point stabilizer. A sign eigenvector is determined by its coefficient $c$ at that point. Its coefficient at the translate by $g$ is $\operatorname{sgn}(g)c$. A nonzero choice of $c$ is consistent exactly when every element of $H$ is even. Thus each orbit contributes zero or one copy of sign. An intersection of size at least two allows an odd transposition within one cell, so only zero-one matrices contribute. For a zero-one matrix the stabilizer permutes its occupied cells by row and column permutations preserving the matrix.

## The obstruction for every odd k

A central tensor product at $d=n-k$ has a $k$ by $k$ matrix. A simple matrix occupies $k^2-1$ cells and therefore has one hole. Exchanging two of the $k-1$ rows away from that hole acts on the occupied cells as $k$ disjoint transpositions. Since $k$ is odd, the square has sign multiplicity zero.

The adjacent tensor product has $k+1$ rows and $k-1$ columns, with exactly $(k+1)(k-1)=n$ available cells. A simple matrix must occupy the whole rectangle. It is admissible because each block has size $k-1$ or $k+1$, and it is the only possible simple orbit. Every row transposition exchanges $k-1$ pairs of cells. Every column transposition exchanges $k+1$ pairs. Both are even, and these transpositions generate the stabilizer. The adjacent tensor product therefore has sign multiplicity one.

Here $n\ge24$. The largest degree is $n-\lceil n/m\rceil$, since at least $\lceil n/m\rceil$ blocks are needed. As $n=(k-1)(k+1)$ and $m\ge k+1$, one has $\lceil n/m\rceil\le k-1$, so $0<d<n-\lceil n/m\rceil$. An equivariant injection would send the adjacent sign line injectively into the zero sign space in the square. This proves the conjecture false for every such $k$.

## The finite witness

At $n=20$ and $d=15$ the shapes are $5\times5$ and $6\times4$. Every simple matrix in either shape respects the upper bound $m=6$. The degree is interior since $0<15<20-\lceil20/6\rceil=16$. The following table gives every sign-contributing orbit, with bit $j$ of each row mask indicating occupancy in column $j$, starting at $j=0$.

| Product | Occupied row masks |
| --- | --- |
| $V_{15}\otimes V_{15}$ | (31, 30, 30, 29, 19) |
| $V_{14}\otimes V_{16}$ | (15, 15, 15, 15, 12, 12) |
| | (15, 15, 15, 15, 12, 10) |
| | (15, 15, 15, 14, 13, 12) |
| | (15, 15, 15, 14, 13, 10) |

The [Python verifier](verify.py) generates sorted multisets of hole masks with the required total, tests the degree bounds, and keeps the lexicographically first representative under column permutations. For each surviving matrix it checks transpositions of equal rows. It then lifts each column permutation preserving the multiset of row masks to one matching row permutation and checks its sign on the occupied cells. Any two lifts differ by a permutation of equal rows. This exhausts the stabilizer. Thus the multiplicity in the target minus that in the source is $1-4=-3$. The same count applies for $6\le m\le20$.

## The kernel-checked finite count

The formal proof represents an admissible coefficient function by its values on the labeling orbits whose stabilizers are even. These values are independent complex coordinates. Every contributing labeling is injective, and its complement in the grid is its set of holes. Two simple labelings give the same hole-set orbit precisely when the ordered partition pairs differ by relabeling. The stabilizer signs on elements agree with the signs on occupied cells. This proves that the complex dimension of the sign subspace equals the number of admissible even hole-set orbits.

The finite proof starts with the empty set. At each level it adds one cell to every previous representative in every possible position, then checks an explicit row and column permutation carrying each extension to a listed representative. Removing a cell proves by induction that the resulting list covers every orbit. For the $5\times5$ grid the six levels have 1, 1, 3, 6, 16 and 34 representatives. For the $6\times4$ grid the five levels have 1, 1, 3, 6 and 16.

A final representative is excluded by an empty occupied row or column, or by exhibiting an odd stabilizer. For those that survive, each row-column stabilizer induces an even permutation of the occupied cells. The full-grid sign is $\operatorname{sgn}(p)^s\operatorname{sgn}(q)^r$ for row permutation $p$ and column permutation $q$. Multiplying it by the sign on the holes gives the occupied-cell sign.

Number cells by $is+j$ for row $i$ and column $j$, starting at zero, and let a set bit mean a hole. The surviving $5\times5$ representative has mask 33868. The four surviving $6\times4$ masks are 51, 53, 291 and 293. They have respectively $(2,2),(2,3),(3,2),(3,3)$ distinct rows and columns meeting the holes, so they give four distinct orbits. The Python table uses occupied row masks and chooses its own representatives.

## A second finite count by cycle types

Let $P(r,s,n)$ count sign-contributing simple orbits on an $r\times s$ grid with $n$ occupied cells, allowing empty rows and columns. Such an orbit is the unordered incidence matrix of its nonempty rows and columns padded with zeros. Permuting empty rows and columns fixes every occupied cell. Hence the number with exactly $r$ nonempty rows and $s$ nonempty columns is
$$P(r,s,n)-P(r-1,s,n)-P(r,s-1,n)+P(r-1,s-1,n).$$

Average over all row-column permutations $g$. For each $g$ sum, over its invariant $n$-subsets $A$ of cells, the sign of its restriction to $A$. In one orbit, exchanging the order of summation gives its stabilizer's average sign. The average is 1 when every stabilizer element is even. Otherwise multiplication by an odd element pairs opposite signs, giving average 0. Thus the overall average equals $P(r,s,n)$.

For row and column cycle lengths $a,b$, their Cartesian product has $\gcd(a,b)$ cycles of length $\operatorname{lcm}(a,b)$. Write $L$ for the resulting multiset of cell-cycle lengths and $h=rs-n$. A stable set of holes is a union of cycles. Its sign times the full-grid sign is the occupied-set sign. The contribution is therefore
$$(-1)^{rs-|L|}[t^h]\prod_{\ell\in L}(1+(-1)^{\ell-1}t^\ell).$$
Weight each row type $\lambda$ by $r!/\prod_{j} j^{m_j(\lambda)}m_j(\lambda)!$ and each column type analogously, then divide by $r!s!$. The [Lean calculation](../../lean/SolvedConjectures/ZhuEquivariant43.lean) evaluates this integer formula for both shapes. For these two shapes, `finite_sign_formula` identifies the formula with the actual sign-space dimensions by comparing the evaluations with the independent orbit classification.

| Grid | Signed numerator | Group order | Padded count |
| --- | ---: | ---: | ---: |
| $5\times5$ | 14,400 | 14,400 | 1 |
| $6\times4$ | 69,120 | 17,280 | 4 |
| $4\times5$ or $5\times4$ | 0 | 2,880 | 0 |

The other correction grids have fewer than 20 cells. The difference between padded and exact counts therefore vanishes in both computations. In Lean, `finite_witness_cap` verifies the cap and the interior degree, `stabilizer_sign_sum` gives the cancellation of odd stabilizer signs, and `signedCoefficient_sublists` identifies the coefficient recursion with the signed sum over choices of whole cycles.
