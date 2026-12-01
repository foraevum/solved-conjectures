# Packing the permutation 2413

Four positions $i<j<k<l$ in a permutation $\pi$ give an occurrence precisely when $\pi(k)<\pi(i)<\pi(l)<\pi(j)$. Write $\nu(\pi)$ for the number of occurrences. The ordinary density at length $n\ge4$ is $\nu(\pi)/\binom n4$. The packing density is the limit of the largest ordinary density at each length. These maxima decrease with $n$, since deleting a uniformly random entry preserves the density in expectation.

A probability measure with atomless coordinate marginals gives a lower bound on the packing density. Draw $n$ independent points, sort by horizontal coordinate, and rank their vertical coordinates. Every four labels have the same probability $p$ of inducing 2413. Linearity of expectation gives expected ordinary density $p$, so the maximum is at least $p$ at every length. Applying the two marginal CDFs to their respective coordinates gives uniform marginals and preserves all sampled orders almost surely.

## Substitution and simplicity

A permutation is simple if every consecutive set of positions whose values are consecutive has size zero, one, or the full length. In 2413 the adjacent pairs have value ranges of sizes 3, 4, and 3. Both triples have value range of size 4. Thus 2413 is simple.

Suppose an outer permutation has block masses $w_i\ge0$ summing to one. The occupied points of a block lie in intervals in both coordinate orders. Its intersection with a four-point pattern is therefore an interval of that pattern. A successful sample lies in four distinct blocks or entirely in one block. The contribution from four distinct blocks is
\[
N=24\sum_{i<j<k<l\, :\,\pi(k)<\pi(i)<\pi(l)<\pi(j)}
 w_iw_jw_kw_l .
\]
The factor 24 accounts for all label orders. If the copy inside every block has density $d_k$, one more substitution gives $d_{k+1}=N+S d_k$, where $S=\sum_i w_i^4$. For at least two positive weights, $S<1$ and the limit is $N/(1-S)$. Equivalently, sort finite words of block choices lexicographically, using block position in the first coordinate and block value in the second. Independent infinite words have ties of probability zero, since two paths share their first $k$ choices with probability $(\sum w_i^2)^k$. A single block of full mass leaves the internal order undetermined. In the finite-word construction started at one atom, all levels then have zero density. The module proves this case separately.

The same count applies to isolated rectangles inside a continuous construction. If originally each such rectangle is monotone, it contributes no internal occurrence. Replacing its interior preserves outside comparisons. With base rate $B$ and rectangle masses $m_j$, the recursive rate is $B/(1-\sum_jm_j^4)$.

## Two exact witnesses

Use the bottom segment $(1/4+t/2,(1-t)/4)$, $0\le t\le1$, and its three quarter-turn rotations about the center of the unit square. Each segment has mass $1/4$. Specify the conditional CDF $F$ of $t$ on $[0,1/2]$ and set $F(1-t)=1-2t+F(t)$ there. An initial value zero and slopes in $[0,2]$ give a continuous nondecreasing CDF with $F(1)=1$. Both coordinate marginals are atomless.

For the small witness, interpolate the following vertices, dividing both coordinates by 1,000.

| $t$ | 0 | 165 | 175 | 337 | 500 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $F(t)$ | 0 | 0 | 20 | 152 | 305 |

A half-interval of width $w$ with slope zero or two isolates four monotone segments of mass $w/2$ apiece. In the central coordinate band one of the two colors occupies the entire interval. In the other coordinate the occupied segment lies in an outer band, where the segment parameter is strictly monotone. The four rotated rectangles are isolated on both axes. These disjoint intervals have widths $165/1000$ and $10/1000$.

For the larger witness take $Q=10^6$, $a=164580$, $b=174230$, and $e=100$, in integer units. Put
\[
 K=(2(b-a)-b+3Q/2)^2-(b-Q/2)^2,\qquad
 h(t)=t-3Q/2+\lfloor\sqrt{(t-Q/2)^2+K}\rfloor .
\]
Start with $(0,0),(a,0),(b+e,2(b+e-a)),(c,2(b+e-a))$, where $c=174494$. For $i=1,\dots,64$, append $(t_i,h(t_i))$ with $t_i=c+\lfloor i(Q/2-c)/64\rfloor$. Divide by $Q$ and interpolate. The three pure widths in integer units are $164580,9750,164$. In either construction the total mass in the recursion boxes is less than one, so a point eventually exits with probability one. Each exiting piece has atomless coordinate marginals.

Here is a direct four-point count. Split the arms into the middle-$x$ pair (bottom/top) and the middle-$y$ pair (right/left). In each pair assign colors 0 and 1 in that order and read colors in increasing middle coordinate. For one probability strip the conditional color masses are $A=\Delta F/2$ and $B=\Delta t-A$. Conditional on the strip, the middle coordinate is uniform and independent of color. Comparing the outer bands and the monotone order within each color gives all successful pairs of words.

| Middle-$x$ | empty | 0 | 1 | 10 | 010 | 101 | 0101 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Middle-$y$ | 0101 | 101 | 010 | 10 | 0 | 1 | empty |

For a word $w$, let $H(w)$ be the probability that $|w|$ samples lie in the processed strips and have sorted word $w$. Initially only the empty word has mass one. Appending a strip replaces $H(w)$ by
\[
 \sum_{w=uv}\binom{|w|}{|v|} H(u) A^{\#0(v)} B^{\#1(v)} .
\]
The binomial coefficient chooses the labels falling in the last strip. Summing $2^{-4}\binom4{|w|}H(w)H(z)$ over the table gives the base probability. In units of $(4Q)^4$, the results are as follows. The retry weight is the sum of the fourth powers of the individual box masses in integer units.

| Vertices | Base count | $(4Q)^4$ minus retry weight | Recursive probability |
| ---: | ---: | ---: | --- |
| 5 | 26808156056640 | 255952562520000 | $27925162559/266617252625$ |
| 68 | 26808510284609777785414336 | 255953043733891029337291776 | $418882973197027777897099/3999266308342047333395184$ |

Exact cross multiplication puts both probabilities above $1047360252660355/10^{16}$. This rational is larger than every real number beginning with the decimal digits in Conjecture 10.1. Thus its proposed value for the packing density is false.

## From sorted color words to the integral formula

For a continuous piecewise smooth profile put $A(t)=F(t)/2$, $B(t)=t-A(t)$, and $P(t)=\int_0^t A(s)\,ds$. Both color measures have total mass $1/2$. Let $I_w$ be the integral over increasing sample coordinates, using $dA$ for each zero in $w$ and $dB$ for each one. The probability for a sorted word of length $k$ is $k! I_w$. The seven-pair table gives
\[
 \Phi=3I_{0101}+\tfrac32(I_{010}+I_{101})+\tfrac32 I_{10}^2 .
\]
Write $P_1=P(1)$. The three identities below use integrals over $[0,1]$.
\[
 \begin{aligned}
 I_{10}&=3/8-P_1,\\
 I_{010}+I_{101}&=-1/8+\int (2tA-2A^2)\,dt,\\
 I_{0101}&=1/384-P_1/8+P_1^2/2
            +\int ((t-1/2)A^2-2A^3/3)\,dt .
 \end{aligned}
\]
For the first, integrate $B\,dA$. For the second, condition on the middle point to get $\int A(1/2-A)\,dB+B(1/2-B)\,dA$. For the third, condition on the third point. Its two predecessors have integral $\int_0^t A\,dB=P-A^2/2$. The final point has mass $1/2-B$, so the expression to integrate is $(1/2-t+A)(P-A^2/2)\,dA$. A primitive with respect to $A$, holding $t,P$ fixed, is $(1/2-t)(PA-A^3/6)+PA^2/2-A^4/8$. Integrate by parts, use $P'=A$, and evaluate at the endpoints to obtain the third identity.

Substituting these identities and using reflection to evaluate $\int_0^1(t-1/2)F(t)\,dt=1/12$ gives the full-domain formula
\[
 \Phi=5/32+\tfrac34\left(\int_0^1F(t)\,dt\right)^2+
 \int_0^1\big((3t/4-9/8)F(t)^2-F(t)^3/4\big)\,dt.
\]
Splitting at $1/2$ and substituting $F(1-t)=1-2t+F(t)$ gives the half-domain functional in the local proof below. Simpson's rule and the cubic 3/8 rule are exact on any interval where $F$ is linear. This supplies two independent quadrature checks of the direct word count.

## An ordinary permutation construction

The half-word in the verifier is a list of 128 bits. Append the complemented reversal to obtain a word of length $H=256$. For each $0\le i<H$ insert two points. For bit zero use $(2H+i,H-i)$ and $(4H+i,2H+i)$. For bit one use $(2H+i,5H-i)$ and $(i,2H+i)$. Ranking gives a permutation of length $M=512$. Maximal monochrome runs in each group form 300 monotone blocks of consecutive positions and values. Direct counting gives $\nu=299841229$ and $\sum\ell^4=12448000$ for block lengths $\ell$.

The runs also give a weighted template on 300 positions. Assign weight $\ell/512$ to a run of length $\ell$ and rank its vertical interval among the 300 intervals. To check its numerator directly, fix the first and second runs with vertical ranks $a<b$. Scan the remaining runs from left to right. Accumulate the total weight of runs with rank below $a$. At each rank in $(a,b)$, multiply its weight by that accumulated weight. The sum, multiplied by the first two weights and then summed over the initial pairs, counts precisely the increasing position quadruples that realize 2413. With integer run sizes this gives $299841229$, independently of counting binary words.

The Lean evaluator computes these same subtotals by scanning each suffix in reverse. Fix $a$ and let $M$ be the mass seen below $a$. For a threshold $b$, let $D$ be the mass seen in $(a,b)$ and let $E$ sum, for each such entry, its mass times the value of $M$ when the scan first reached it. Then $MD-E$ counts exactly the ordered low-then-middle pairs in the suffix. The difference discards low entries that occur after the middle entry. A binary tree over the 300 vertical ranks supplies $D$ and $E$ by prefix sums. The proof verifies this invariant before evaluating the subtotals.

In each block of length $\ell$, replace each entry of a copy of the preceding permutation by an increasing run of length $\ell$. The $k$th permutation has length $M^k$. By simplicity, a crossing occurrence uses four blocks and an internal occurrence uses one. Each increasing run contributes no internal 2413. Hence $24\nu_k/M^{4k}$ satisfies the preceding recurrence with $N=24\nu/M^4$ and $S=\sum\ell^4/M^4$. The ordinary normalization has the same limit since $24\binom{n}{4}/n^4\to1$. This gives a further lower bound of $299841229/2862792864$ using only ordinary permutations.

There is a direct passage from rational weighted levels to ordinary maxima. At depth $k$, each word has mass $c/512^k$ with $c$ a nonnegative integer. Replace that word by $c$ labelled points, breaking ties in the same order on each axis. Every occurrence on four distinct words survives, with multiplicity the product of their copy counts. Multiplying every copy count by the same positive integer gives arbitrarily large lengths without changing their relative masses. Since $24\binom n4\le n^4$, the ordinary density of each such permutation is at least the density calculated from the weighted words. For every $z<299841229/2862792864$, choose a depth whose density exceeds $z$. The maxima at arbitrarily large lengths then exceed $z$. Their limit is therefore at least the displayed fraction.

## The published benchmark

Section 10 imposes a zero arc on $[0,a]$, a rising arc $2(t-a)$ on $[a,b]$, and a mixed arc
\[
 F(t)=t-3/2+\sqrt{(t-1/2)^2+3/2+4J},\qquad J=\int_0^{1/2}F(t)\,dt .
\]
The join requires $F(b)=2(b-a)$. Page 315 gives $a=0.14861089461296151506\ldots$ and $b=0.14909030676438411460\ldots$. These data are inconsistent. To see this allow the larger intervals
\[
 .14861089\le a\le .14861090,\qquad .14909030\le b\le .14909031.
\]
Squaring the join gives $K=3/2+4J=(2-2a)(1+2b-2a)$. Bounding these positive factors gives $J<.051102728$ and $K>r^2$, where $r=1.30553085$.

Set $c=.14909031$, $u=1/2-t$, and $x=u^2/r^2$. On $[c,1/2]$ we have $0\le x\le1/10$. A polynomial lower bound for $\sqrt{1+x}$ is $p(x)=1+x/2-x^2/8+x^3/18$. Indeed
\[
 1+x-p(x)^2=x^3(1/72-41x/576)+x^5(1/72-x/324)\ge0 .
\]
With $U=1/2-c$, integration of $r p(u^2/r^2)-1-u$ yields
\[
 J\ \ge\int_c^{1/2}F(t)\,dt
 > (r-1)U-U^2/2+U^3/(6r)-U^5/(40r^3)+U^7/(126r^5)
 > .0511028 .
\]
The last comparison uses rational arithmetic. Consequently no CDF realizes all the published data. The logarithmic equation in Section 8 appears in the discussion of the earlier unbubbled profile. It cannot supply a defining polynomial for the Section 10 benchmark. [Presutti and Stromquist, pp. 313–316](https://doi.org/10.1017/CBO9780511902499.015)

One can instead fix the displayed 20-digit coordinates as exact rationals, impose continuity at $b$, and evaluate the density with the actual area. Put $K=(2-2a)(1+2b-2a)$ in the arc. The recursive density of this specified interpretation is strictly between $0.10473612$ and $0.10473621$. In particular it exceeds the requested upper bound for the purported benchmark. Both polygonal witnesses and the finite permutation lift still improve on it.

For the enclosure, linearly interpolate the arc at 4,097 nodes, rounding each ordinate down to the $10^{-20}$ grid. The curvature is $K((t-1/2)^2+K)^{-3/2}\le1$. If the maximum mesh width is $h$, the uniform error is at most $h^2+10^{-20}$, by Taylor's theorem on each interval. For the functional below, the pointwise bound $|\partial_y f|\le27/4$ and $0\le J\le1/2$ give a base-rate error of at most $(39/8)(h^2+10^{-20})$. Exact cubic quadrature and division by $1-(a^4+(b-a)^4)/4$ give the stated interval. The verifier computes its rational endpoints before making either comparison.

The verifier also encloses every continuous join in the two printed parameter windows. On the half domain the joined CDF equals $\max(0,\min(2(t-a),t-3/2+\sqrt{(t-1/2)^2+K}))$. Moving the parameters changes it in uniform norm by at most $\max(2|\Delta a|,|\Delta K|/2)$, since both square roots exceed one. The exact endpoint bounds keep every profile below $1/3$. There $|\partial_y f|\le29/12$ and the area-square term contributes at most one times the integral of the absolute CDF difference. Applying the resulting uniform Lipschitz constant $41/24$, and bounding the denominator at the endpoints, gives the interval $(0.1047361,0.10473623)$ throughout the windows.

There is also a short analytic enclosure for the same joined curve. Put $L=b-a$, $U=1/2-b$, $V=1+U+2L$, and $C=9/4-3K/4$, so $K=V^2-U^2$. On the mixed arc write $v=\sqrt{K+u^2}$ and $y=v-1-u$. Direct differentiation, using $v^2=K+u^2$, gives
\[
 f(1/2-u,y)-Cy=E'(u),\qquad
 E(u)=-u^4/4-3u^2/8-7u/4+C(u+u^2/2)+uv^3/4.
\]
Integrating the rising arc directly, the numerator is
\[
 3/32+3J^2+C(J-L^2)+E(U)+L^2(8aL+12a+2L^2-4L-3)/4,
\]
where $J$ now denotes the actual integral of the joined curve. Rational squaring gives $1.30553087895<\sqrt K<1.30553087896$. For $0\le x\le0.073$, squaring the bounding polynomials proves
\[
 1+x/2-x^2/8+(19/320)x^3\le\sqrt{1+x}\le1+x/2-x^2/8+x^3/16 .
\]
Use the lower radius on the left and the upper radius on the right in $r\sqrt{1+u^2/r^2}$, and integrate. This gives $0.05110315<J<0.05110324$. Substitution in the exact numerator proves that the joined rate is above $1047360252660355/10^{16}$ and below $0.1047363$.

## Strictly improving nearby measures

The local argument applies to every admissible profile of the above shape with $J\ge0$ and $0\le a<b<1/2$. It only needs the mixed arc and the continuous join. It therefore also applies to the continuous-join interpretation. Let $d>0$ be its recursively filled rate and $L=b-a$. For positivity, choose a small upper-arm neighborhood with middle parameter strictly between $b$ and $1/2$. The mixed slope is at most one, so this upper color has positive mass. One point from each of its four rotated neighborhoods has order 2413. Presutti and Stromquist's Theorem 7.2 gives
\[
 \Phi(F)=3/32+3\left(\int_0^{1/2}F\right)^2+\int_0^{1/2} f(t,F(t))\,dt,
 \qquad f(t,y)=(3t-3/4)y+(3t/2-9/4)y^2-y^3/2 .
\]
On the mixed arc, $1/2\le F'\le1$. For $0<\varepsilon<(1/2-b)/4$, put
\[
 G_\varepsilon(t)=\max\{F(t),F(b)+2\min(t-b,\varepsilon)\}.
\]
It extends the rising interval by $\varepsilon$ and rejoins the original profile by $b+4\varepsilon$. It is nondecreasing, has slopes bounded by two, agrees with $F$ to the left of $b$, and differs by at most $2\varepsilon$. The changed interval has length at most $4\varepsilon$. The bound on $\partial_y f$ and the area-square term give $|\Phi(G_\varepsilon)-\Phi(F)|\le78\varepsilon^2$. The Lean estimate uses the coarser constant 104, which gives the same derivative.

Fill the original first boxes and the enlarged second boxes with the original recursive measure. The new horizontal plateau retains its monotone mass. If $D(\varepsilon)$ denotes the resulting density, then
\[
 D(\varepsilon)-d=\Phi(G_\varepsilon)-\Phi(F)
       +\tfrac d4\big((L+\varepsilon)^4-L^4\big),\qquad
 D'(0+)=dL^3>0 .
\]
This gives strict improvement for all sufficiently small positive $\varepsilon$. The profiles converge uniformly to $F$. The new measures also converge weakly to the original recursive measure. The changed base mass tends to zero, the masses of the eight filled boxes converge, and the affine maps placing the original measure into the moving boxes converge uniformly. Integration against a continuous test function on the compact square gives weak convergence. The limiting coordinate CDFs are continuous, so the marginal CDFs converge uniformly. Applying the marginal CDFs to the two coordinates of each measure therefore preserves weak convergence and gives the same local improvement in the space of permutons.

## Reference

Cathleen Battiste Presutti and Walter Stromquist, “Packing rates of measures and a conjecture for the packing density of 2413,” in *Permutation Patterns*, ed. Steve Linton, Nik Ruškuc, and Vincent Vatter, London Mathematical Society Lecture Note Series 376, Cambridge University Press, 2010, pp. 287–316. Theorem 7.2 and Conjecture 10.1. [Cambridge University Press](https://doi.org/10.1017/CBO9780511902499.015)
