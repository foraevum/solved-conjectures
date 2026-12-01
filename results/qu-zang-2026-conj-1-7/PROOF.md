# Counting hooks with two or three boxes outside

A 2-regular partition of $n$ is a nonincreasing list of positive odd integers summing to $n$. Its diagram has one left-justified row per part. The hook at a marked cell consists of that cell, all cells to its right in the same row, and all cells below it in the same column. Write $b_{2,h}(n)$ for the number of marked cells of hook length $h$ across these diagrams.

Qu and Zang's Conjecture 1.7 asserts that $b_{2,k}(n)\ge b_{2,k+1}(n)$ whenever $k\ge8$ is even, $n\ge0$ and $n\ne k+1$. [Qu and Zang, Conjecture 1.7](https://arxiv.org/html/2501.13753v1#S1) · [Journal article](https://doi.org/10.1016/j.jnt.2025.08.016)

## The diagonal count

Let $k\ge8$ be even and put $n=k+3$. Thus $n$ is odd and at least 11. A hook of length $k$ leaves exactly three boxes outside it, and a hook of length $k+1$ leaves two. Write $d$ for this number of outside boxes. Count pairs consisting of a diagram and a marked cell, so two marks in one diagram count separately.

**Interior cell.** If the mark lies below row 1 and to the right of column 1, the entire first row lies outside its hook. That row reaches column 2 and has odd length, so contains at least three boxes. The box immediately to the left of the mark gives a fourth. This rules out every interior mark.

**Upper left corner.** Each lower row of width $a$ contributes $a-1$ outside boxes, an even number. Thus $d=3$ is impossible. For $d=2$ exactly one lower row has width 3 and all other lower rows have width 1. The partition is $(a,3,1^{n-a-3})$, where the exponent counts repeated ones. The top width $a$ ranges over the odd integers from 3 to $n-4$ inclusive. This gives $(n-5)/2$ marks.

**Top row, column $j\ge2$.** The mark leaves $j-1$ boxes outside in its own row. Each lower row has positive outside contribution: a row of width $a$ contributes $a$ when $a<j$ and $a-1$ when $a\ge j$. The sum of the lower row widths is even because $n$ and the top width are odd. Hence the number of lower rows is even.

* If there are no lower rows, the single row $(n)$ gives one mark for each $d$, in column $d+1$.
* Otherwise there are at least two lower rows. The budget $d\le3$ forces $j=2$, $d=3$, and exactly two lower rows contributing one each. For $j=2$ the only odd width contributing one is 1. This gives the mark in column 2 of $(n-2,1,1)$.

Thus the top row away from the corner contributes two marks for $d=3$ and one for $d=2$.

**First column, row $i\ge2$.** Every row above the mark lies entirely outside its hook. Each row below contributes its width minus one. If all rows above the mark have width 1, monotonicity makes the whole partition a column. It gives one mark for each $d$, in row $d+1$. Otherwise at least one upper row has width 3 or more. The budget forces $d=3$, exactly one upper row of width 3, and every lower row of width 1. The marked row is then row 2, of width either 1 or 3. Both give a unique diagram once $n$ is fixed: $(3,1^{n-3})$ and $(3,3,1^{n-6})$. This edge contributes three marks for $d=3$ and one for $d=2$.

| Mark location | Three outside | Two outside |
| --- | ---: | ---: |
| Interior | 0 | 0 |
| Upper left | 0 | $(n-5)/2$ |
| Rest of top row | 2 | 1 |
| Rest of first column | 3 | 1 |
| Total | **5** | $(n-1)/2$ |

Substituting $n=k+3$ gives

$$
b_{2,k}(k+3)=5,\qquad b_{2,k+1}(k+3)=k/2+1.
$$

The counts tie for $k=8$. For every even $k\ge10$ the second count is larger, and $k+3$ satisfies the exclusion $n\ne k+1$. In particular, $(n,k)=(13,10)$ gives $5<6$.

## The witness at size 13

Specializing the classification gives the following marked cells. Coordinates are one-based. A blank entry means the partition has no hook of that length. The remaining ten odd partitions of 13 contribute to neither column.

| Partition | Mark with length 10 | Mark with length 11 |
| --- | --- | --- |
| $(13)$ | $(1,4)$ | $(1,3)$ |
| $(11,1^2)$ | $(1,2)$ | |
| $(9,3,1)$ | | $(1,1)$ |
| $(7,3,1^3)$ | | $(1,1)$ |
| $(5,3,1^5)$ | | $(1,1)$ |
| $(3,3,1^7)$ | $(2,1)$ | $(1,1)$ |
| $(3,1^{10})$ | $(2,1)$ | |
| $(1^{13})$ | $(4,1)$ | $(3,1)$ |

## Minimality in the partition size

A hook consists of distinct cells of the diagram, so $k>n$ forces both counts to vanish. The table covers every eligible pair with $k\le n\le13$. When $n<8$ there is no even $k$ in $[8,n]$. When $n=9$ the only candidate in that interval has $n=k+1$ and is excluded.

| $n$ | $k$ | $b_{2,k}(n)$ | $b_{2,k+1}(n)$ |
| ---: | ---: | ---: | ---: |
| 8 | 8 | 4 | 0 |
| 10 | 8 | 5 | 1 |
| 10 | 10 | 5 | 0 |
| 11 | 8 | 5 | 5 |
| 12 | 8 | 9 | 5 |
| 12 | 10 | 6 | 1 |
| 12 | 12 | 6 | 0 |
| 13 | 8 | 11 | 10 |
| **13** | **10** | **5** | **6** |

To reconstruct the table, start at the largest odd part $p\le n$. Choose its multiplicity $m$ from 0 through $\lfloor n/p\rfloor$, then repeat with remaining sum $n-mp$ and largest allowed part $p-2$. A remaining sum of zero gives one diagram, including the empty diagram at $n=0$. A positive remainder with no allowed parts gives none. Each odd partition occurs exactly once because its multiplicities determine each choice uniquely.

For each diagram $\lambda$, number rows and columns from 1. In row $i$ and column $j$ count one occurrence at length

$$
1+(\lambda_i-j)+\#\{r>i:\lambda_r\ge j\}.
$$

These are the mark, its arm, and its leg. Summing these occurrences gives the table directly. The [standalone verifier](verify.py) implements this enumeration and checks the total diagram count against the coefficients of the product of $(1-q^p)^{-1}$ over odd $p$. The sole reversal through size 13 occurs at $k=10$, so 13 is the least partition size with a counterexample.
