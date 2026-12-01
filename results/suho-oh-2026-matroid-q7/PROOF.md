# A truncated h-vector with no matroid realization

## Computing the truncation

Let $M=U_{3,6}$ and take the first three labels as the basis $B$. For an outside label $i$, its fundamental circuit is $C_i=B\cup\{i\}$. For each nonempty set $S$ of outside labels, let $U_S$ contain precisely the elements belonging to one circuit in $S$. Coordinate $i\in S$ has baseline $|C_i\cap U_S|$. A stratum fires when every exponent reaches its baseline. In the zero-offset truncation a firing is allowed exactly when $U_S$ is independent and every exponent on $S$ equals its baseline. These are the definitions in [§4.1, §4.8 and Question 7.2 of the preprint](https://arxiv.org/html/2609.17446v2).

A singleton has baseline four and its unique union is dependent, so all exponents are at most three. On any larger $S$, the unique union equals $S$ and every baseline is one. A mixed monomial can therefore only be squarefree. The maximal accepted monomials are $x^3,y^3,z^3,xyz$. Their divisors give the degree counts $(1,3,6,4)$.

## Excluding every matroid

For an independence complex let $F(x)=\sum_I x^{|I|}$, where the sum ranges over independent sets, and let $r$ be its rank. The inverse h-transform is $F(x)=\sum_j h_j x^j(1+x)^{r-j}$. A realization of the four coefficients above would have $r\ge3$ and
$$
F(x)=(1+x)^{r-3}(1+6x+15x^2+14x^3).
$$

A coloop contributes a factor $1+x$. Conversely, a coloop-free matroid has $F(-1)\ne0$. To see this, set $b(M)=(-1)^r F_M(-1)$. Deleting a loop preserves $b$. A coloop gives $b=0$. For an element that is neither, deletion and contraction give $b(M)=b(M\setminus e)+b(M/e)$. Induction from the empty ground shows $b\ge0$. In a coloop-free matroid contraction preserves coloop-freeness, hence the contraction term is positive whenever a nonloop remains. This proves the converse and allows one to remove $r-3$ coloops.

The resulting face polynomial has six independent singletons, fifteen independent pairs and fourteen independent triples. Delete the loops. Every pair of the six remaining points is independent, and six of the twenty triples are dependent. Let a line be a maximal rank-two flat. Distinct lines share at most one point.

* A line of five or more points already accounts for at least ten dependent triples.
* A four-point line accounts for four dependent triples. Any additional dependent triple must contain both points outside the line, whose line is unique. With no line of size five, this permits at most one additional such triple.
* With at most three points per line, six dependent triples require eighteen distinct pairs. There are only fifteen.

Thus the computed truncated vector cannot be the ordinary h-vector of any finite matroid.

## Corank two in higher ranks

For $U_{d,d+2}$ the same firing rule leaves the two pure powers through degree $d$ and the additional monomial $xy$. For $d\ge4$, the sequence starts $(1,2,3,2,2)$. These five entries alone exclude every ordinary matroid h-vector.

Suppose a realizing matroid has rank $r\ge4$. After loops are removed it has $r+2$ elements by the linear term of its face polynomial. Subtract its face polynomial from $(1+x)^{r+2}$ to count dependent sets by size. Through degree four the difference is $(1+x)^{r-4}$ times the difference
$$
(1+x)^6-\left((1+x)^4+2x(1+x)^3+3x^2(1+x)^2+2x^3(1+x)+2x^4\right)
=2x^3+5x^4+6x^5+x^6 .
$$
Thus all pairs are independent, exactly two triples are dependent, and exactly $2r-3$ quadruples are dependent. The two triples cannot share a pair, since then their four-point union would have rank two and contain four dependent triples. Each triple extends to $r-1$ quadruples, with disjoint extension families. This forces at least $2r-2$ dependent quadruples, a contradiction.

## Paving matroids and Question 7.3

This written argument uses the published pure O-sequence theorem for paving matroids. Fix any basis of a paving matroid $M$ of rank $d$. The low-rank cases are covered by Theorem 6.8 of the preprint. Assume $d\ge3$. For each dead stratum $S$, let $A_S$ be its circuit union and put $K_S=(M|A_S)/U_S$, of rank $k_S=r(A_S)-|U_S|$. The basis elements in $A_S$ are independent and span all of $A_S$. Thus $r(A_S)=|A_S|-|S|$ and $K_S$ has corank $|S|$. The restriction has no coloops, since each element belongs to one of the circuits. Contraction preserves this property. The minor is paving since adjoining $U_S$ to fewer than $k_S$ remaining elements gives fewer than $r(A_S)\le d$ elements.

The paving theorem supplies a pure order ideal $F(S)$ with the h-vector of $K_S$. Its number of active variables is $h_1\le |S|$, and coloop-freeness gives top degree $k_S$. For $j<k_S$, all $j$-sets are independent. Substituting those face numbers in the h-transform gives $\binom{|S|+j-1}{j}$, so the fibre contains every monomial at those degrees. For uniform $K_S$ the same conclusion holds at degree $k_S$. [Pure O-sequences for paving matroids](https://arxiv.org/abs/1008.2031)

For a fibre monomial $u$, translate by its baseline, $a=b_S+u$. The sum of baseline coordinates is $|U_S|$, so $|a|\le r(A_S)\le d$. Every coordinate is positive because each outside label occurs in its own circuit alone. For any proper nonempty firing $T\subset S$, the restricted total is therefore at most $d-1$. In particular $|U_T|\le d-1$, so $T$ is dead. The offset on $T$ has degree at most $d-1-|U_T|$. A fundamental circuit contains at least $d-1$ basis elements, hence $r(A_T)$ is either $d$ or $d-1$. In the former case the offset degree is strictly below $k_T$. In the latter the restriction to $A_T$ is uniform, as is its contraction by the independent set $U_T$. In either case the offset belongs to $F(T)$, proving compatibility in Definition 4.6. [Fibre system conditions](https://arxiv.org/html/2609.17446v2)

For an explicit nonuniform nongraphic family, take $2d$ elements with $d\ge3$ and declare all $d$-sets except one fixed $H$ to be bases. For basis exchange, at most one candidate swap can yield $H$, and if only one swap is available it gives the other basis. All smaller sets are independent. Deleting a point of $H$ leaves a uniform matroid; contracting $d-2$ elements there and retaining four points gives a $U_{2,4}$ minor. This proves nongraphicness and supplies examples of unbounded rank and corank.
