# Classification of primitive six-set Beatty covers

For integers 0 < p < q and r, put B(p,r) = {⌊nq/p⌋ + r : n ∈ Z}. A perfect cover counts each integer exactly c times for a fixed c. Assume q ≥ 3, six distinct p values, gcd(q,p₁,…,p₆) = 1, and no nonempty proper subcollection of the p values summing to 0 modulo q. The published conjecture predicts that q is odd, 2 has order six modulo q, and after reordering there are a unit δ and a shift γ with

> pₖ ≡ δ 2<sup>6−k</sup>, rₖ ≡ γ − δ<sup>−1</sup> 2<sup>k−1</sup> (mod q), 1 ≤ k ≤ 6.

The theorem here proves both directions for m = 6. The source proves the classification through five sets and gives the Fourier kernel used below. [Graham and O'Bryant, Conjecture 1.4 and Theorem 4.7](https://doi.org/10.4064/aa118-3-4)

### The necessary Fourier inequality

Write gᵢ = gcd(pᵢ,q), tᵢ = q/gᵢ and uᵢ = (pᵢ/gᵢ)<sup>−1</sup> modulo tᵢ. In a reduced period tᵢ, the unshifted Beatty set consists of the residues −uᵢℓ, 0 ≤ ℓ < pᵢ/gᵢ. Indeed, the interval [xpᵢ/q,(x+1)pᵢ/q) contains an integer exactly when the least residue of −x(pᵢ/gᵢ) is less than pᵢ/gᵢ modulo tᵢ.

Take ζ = exp(2πi/q). At a nonzero frequency j modulo q the sum of ζ<sup>−jx</sup> over B(pᵢ,rᵢ) modulo q vanishes if gᵢ does not divide j. Otherwise the gᵢ repetitions and a geometric series give gᵢ ζ<sup>−jrᵢ</sup>(1−ζ<sup>j</sup>)/(1−ζ<sup>juᵢ</sup>). A constant covering function makes the sum over i vanish at every such j, and vanishing at every such j implies constancy by finite Fourier inversion.

Set j = pₖ, isolate the kth summand, cancel the common numerator and take absolute values. Write ∥v∥ for the distance to the nearest multiple of q. Each surviving denominator is nonzero. The resulting necessary condition is

> 1 ≤ Σ<sub>i≠k, gᵢ divides pₖ</sub> (gᵢ/gₖ) sin(πgₖ/q) / sin(π∥pₖuᵢ∥/q). (1)

### Why a unit must occur

Choose a gcd g minimal under divisibility among the six gᵢ. For gₖ = g, the active indices in (1) have gᵢ = g. Divide by g and put t = q/g. The absolute residues ∥(pₖ/g)uᵢ∥ modulo t are distinct because pₖ/g is a unit modulo t. Equality up to sign would give equal or complementary original numerators. Both are excluded. The self residue has magnitude 1, so every other magnitude is at least 2.

One or two members cannot constitute this class. With two, the other sine is strictly larger than sin(π/t). Thus each minimal class has at least three members. If no unit occurs there must be at least two minimal classes, since a unique minimal g would divide all gᵢ. There must then be exactly two classes of three.

## From unbounded moduli to 75 cases

For a minimal class of three, the two other magnitudes are at least 2 and 3 in increasing order. For t ≥ 8, put θ = π/t. Their combined contribution to (1) is at most

> 1/(2 cos θ) + 1/(1 + 2 cos 2θ) < 6/11 + 5/12 < 1.

Here cos(π/8) = √(2+√2)/2 > 11/12 and √2 > 7/5. For t ≤ 6 there are fewer than three unit classes up to sign. A class of three therefore forces t = 7. The two distinct minimal gcds would both equal q/7, a contradiction. At least one pᵢ is a unit. The same contradiction for $t\ge8$ follows using the rational sine envelope below, since $U(8,2)+U(8,3)=6280/6321<1$. This is the bound used in Lean.

### Normalizing a cover

If s is a unit, sending each pᵢ to the least positive residue of spᵢ and each rᵢ to s<sup>−1</sup>rᵢ preserves the vanishing Fourier conditions. In the sum after cancelling 1−ζ<sup>j</sup>, this replaces frequency j by s<sup>−1</sup>j. The gcds and zero-sum subset conditions are preserved. The operation is invertible. A common translation also preserves covering. We may arrange p₁ = 1 and r₁ = 0. Multiplicity can change under the unit operation.

There is also an elementary proof of the normalization. Let $R_i(x)$ be the least nonnegative residue of $-p_i(x-r_i)$ and let $F(x)=\sum_i R_i(x)$. A single step changes $R_i$ by $q-p_i$ when the row hits $x$, and by $-p_i$ otherwise. A covering of multiplicity $c$ therefore has $F(x+1)-F(x)=qc-\sum_i p_i$. Telescoping over a period shows $qc=\sum_i p_i$. Conversely, constant $F$ forces the same covering count at every residue. Scaling the numerators by a unit $s$ and the shifts by $s^{-1}$ sends $F(x)$ to $F(sx)$, which preserves constancy.

### A directed graph on unit classes

Let n count the unit numerators. For a unit row k, every contributing i is a unit. Its magnitude d = ∥pₖ pᵢ<sup>−1</sup>∥ is distinct up to sign as i varies. Sine increases on [0,π/2]. For q ≥ 34, use the rational upper bound

> sin(π/q)/sin(πd/q) ≤ U(q,d) = 6q² / [d(6q² − 10d²)], 1 ≤ d ≤ q/2.

It follows from sin x ≤ x, sin x ≥ x − x³/6 and π² < 10. For fixed d the bound decreases with q. With up to four other unit classes, absence of magnitude 2 bounds the row by Σ<sub>d=3…6</sub> U(34,d) = 308846446136/316153477255 < 1. With five other classes, absence of magnitudes 2 and 3 gives Σ<sub>d=4…8</sub> U(34,d) = 1427009221647599/1533436910928120 < 1. For each sum, monotonicity of the exact sine first replaces the actual distances with the smallest possible distinct ones.

When n ≤ 5, every unit vertex has an outgoing edge to a vertex with ratio ±2. Following edges yields a cycle of length ℓ ≤ 5, hence q divides 2<sup>ℓ</sup> ± 1 and q ≤ 33. Consequently all six numerators are units whenever q ≥ 34.

For six units, choose one outgoing edge per vertex with ratio ±2 or ±3. On a cycle the unsigned product is 2<sup>a</sup>3<sup>b</sup> ≡ ±1 modulo q, with 1 ≤ a+b ≤ 6. Thus q ≤ 730. A cycle of length at most three would give q ≤ 28. Two disjoint cycles cannot fit on six vertices for q ≥ 34, so the chosen graph is connected after forgetting direction.

Every normalized candidate above 33 is therefore a connected six-element set containing 1 in the graph of unit classes up to sign. Its edges multiply by 2, 3 or their inverses, whenever the multiplier is a unit. Exact division leaves 44 candidate moduli above 33. The 31 moduli from 3 through 33 are treated without a connectivity assumption.

## Finite certificate for the six-set theorem

At small q, enumerate every set of six distinct magnitudes containing 1. At large q, grow the singleton {1} by adjoining neighbors five times. Every connected six-set containing 1 has a spanning tree that generates such an order. Distinct positive numerators sharing a magnitude would form a prohibited complementary pair.

The Lean search above 33 can grow the same candidates with fewer branches. Every vertex of a target has an outgoing edge of ratio $\pm2$ or $\pm3$. If a partial set contains a vertex with no successor yet, add one of its possible successors. Otherwise, if the target is larger, a connected target has an edge from the partial set to an outside target vertex. At six vertices, keep the set only if every vertex has a successor. Induction on the number of vertices still missing proves that this visits every qualifying target. The standalone verifier also grows all 31,062 connected supports without this pruning and confirms that the two searches give exactly the same 631 directed supports.

For each magnitude support, apply (1). With d = ∥pₖuᵢ∥, its ith summand is at most gᵢ U(q,d), by the same sine estimates. Replace this upper bound by its ceiling on the grid of multiples of 2<sup>−24</sup>. A row sum below 1 safely excludes all sign choices. Restore the signs, keep total sum 0 modulo q, and reject any zero-sum subset of sizes one through three. A larger proper zero-sum subset has a zero-sum complement of size at most three. Identify equivalent supports by renormalizing at each unit.

| Moduli | Number | Magnitude sets | After row test | Distinct phase tests |
|---|---:|---:|---:|---:|
| 3 through 33 | 31 | 16,016 | 119 | 8 |
| 34 through 730, divisor candidates | 44 | 31,062 | 2 | 1 |

| q | Normalized numerators p | Phase solutions |
|---:|---|---:|
| 17 | 1, 2, 5, 6, 7, 13 | 0 |
| 19 | 1, 2, 3, 9, 11, 12 | 0 |
| 19 | 1, 2, 5, 6, 9, 15 | 0 |
| 19 | 1, 2, 5, 7, 8, 15 | 0 |
| 19 | 1, 2, 12, 13, 14, 15 | 0 |
| 23 | 1, 2, 6, 8, 11, 18 | 0 |
| 23 | 1, 2, 7, 8, 9, 19 | 0 |
| 23 | 1, 2, 15, 16, 17, 18 | 0 |
| 63 | 1, 2, 4, 8, 16, 32 | 1 |

For each surviving support the verifier tries every rᵢ modulo q/gᵢ after fixing r₁ = 0. It encodes a translated set by the integer Σ 8<sup>x</sup> over its occupied residues. Six indicators never carry in base 8. Pair sums are matched against the complement of triple sums in c(8<sup>q</sup>−1)/7 minus the fixed first set, with c = Σpᵢ/q. All matches are tested against the predicted shifts. The unique normalized solution has q = 63.

The converse is explicit. For each unit δ modulo 63 take the six least positive residues p = δ2<sup>j</sup>, 0 ≤ j < 6, and assign r(p) = γ − (2p)<sup>−1</sup> modulo 63. They are the unit transforms and translates of the computed cover. Multiplication by a unit preserves every nonzero proper subsum of (1,2,4,8,16,32). To see that the conjecture's formula yields no other admissible modulus, order six requires q to divide 63. The odd divisors of order six are 9, 21 and 63. Modulo 9 the orbit contains 1 and −1. Modulo 21 it contains 1, 4 and 16 with sum 21. Both violate the hypotheses even after unit scaling. This completes the six-set equivalence.

## Independent phase check in Lean

For the fixed binary support, translate the set with numerator 32 to phase zero. A partition allows no overlap. Test its 63 possible relative shifts against the 16-set, then successively fit the 8-set, 4-set, 2-set and singleton into the remaining residues. The only possible phases in descending numerator order are $(0,62,60,56,48,32)$. Translating the singleton back to zero gives the shifts reported above. The Lean proof checks these exclusions directly using the modular membership criterion, independently of the Python phase search.

## Exhausting all partitions of period 63

In a multiplicity-one cover the six different positive numerators sum to 63. Sort them in decreasing order and translate the largest row to phase zero. For numerator $p$, set bit $x$ of its base mask at each $x=\lfloor 63n/p\rfloor$, $0\le n<p$. A shift rotates the 63 bits. Its possible masks are exhausted by $0\le r<63/\gcd(63,p)$, since increasing $n$ by $p/\gcd(63,p)$ adds $63/\gcd(63,p)$ to the floor.

Consider a partial packing with $k$ rows left, numerator sum $s$ left, and previous numerator $u$. Its next numerator $p$ must satisfy $0<p<u$, $p\le s$, and $s\le kp$, because all later numerators are smaller. For each such $p$, try every translated mask whose bitwise intersection with the occupied mask is zero. Recurse with $k-1$, $s-p$, and the union of the occupied masks. At depth six accept precisely when the remaining sum is zero. Induction on the number of remaining rows proves that the search includes every completion.

The search returns $(32,16,8,4,2,1)$, with one completion after the first phase is fixed. This calculation covers every six-set multiplicity-one partition at period 63 independently of the Fourier exclusions above.

The final Lean theorem `period63_disjoint_cover` takes the literal covering equation for every residue. Summing it over one period gives numerator sum 63 because translation permutes the positions and a row of numerator $p$ has exactly $p$ hits. At each position the covering equation also excludes overlap between every row and the union of its predecessors. This supplies the search with its disjointness hypotheses. After the search fixes the numerators, the phase check fixes the five relative shifts.

## A second phase certificate

If one keeps every signed support before identifying unit-equivalent tuples, the integer sieve leaves six tuples at period 17, twenty-four at 19, eighteen at 23, and the binary tuple at 63. For a small surviving period let $M=(5^q-1)/4$, and let $C_a$ be the sum modulo $M$ of $5^x$ over the unshifted row of numerator $a$. Since $5^q=1$ modulo $M$, translation by $r$ multiplies this sum by $5^r$. Constant covering would imply $\sum_i C_{p_i}5^{r_i}=0$ modulo $M$, since $1+5+\cdots+5^{q-1}=M$.

Write $C_i$ for the coefficient of the $i$th row and split the six terms into two triples. Factor out the first power of 5 in each triple and raise both sides to the $q$th power to remove those factors. The values of $(C_1+C_2 5^u+C_3 5^v)^q$ would then intersect the values of $(-C_4-C_5 5^u-C_6 5^v)^q$, all modulo $M$, for $0\le u,v<q$. These sets are disjoint in each of the 48 small-period cases. The test uses 39,840 values and requires no primality assumption on $M$. At 63 the binary support has total numerator sum 63, so its normalized cover has multiplicity one and the fixed-period phase theorem applies.
