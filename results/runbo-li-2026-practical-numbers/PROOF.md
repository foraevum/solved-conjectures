# Practical shifted powers

Call $n\ge1$ practical when every integer from 1 through $n$ is a sum of distinct positive divisors of $n$. Conjecture 1.1 asks for infinitely many practical bases $q$ at every positive exponent $C$, with both $q^C$ and $q^C+2$ practical. [Journal article](https://doi.org/10.7546/nntdm.2026.32.3.544-555)

## Every multiple of 30 fails

Write $x=q^m$ and $N=x^{30}+2$. An odd $x$ gives an odd $N\ge3$. The only positive divisor at most 2 is then 1, so the sum 2 is missing. This includes $q=1$.

For even $x$, the following exclusions cover every candidate divisor up to 13 except $1,2,3,6$.

| Modulus | Reason it cannot divide $N$ |
| --- | --- |
| 4 | $N\equiv2\pmod4$. |
| 9 | A unit has sixth power 1 modulo 9. A multiple of 3 has thirtieth power 0 modulo 9. |
| 5, 7, 13 | $-2$ is a quadratic nonresidue modulo each prime, and $x^{30}$ is a square. |
| 11 | Every nonzero residue has tenth power 1 modulo 11. The zero residue gives $N\equiv2$. |

The four possible divisors sum to 12. Every other divisor exceeds 13, so no subset sums to 13. Since $x\ge2$, the target 13 lies below $N$. This proves the claim for every positive $q$ and $m$.

## Positive families

Use the following two sets of parameters. Write $M_j=2(2^{A b^j}+1)$ for $j\ge0$.

| Target $p$ | $A$ | $b$ | Seed exponent $g$ |
| --- | --- | --- | --- |
| 3 | $5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23$ | 5 | 35 |
| 5 | $9\cdot7\cdot11\cdot13$ | 3 | 9 |

**A divisor-chain criterion.** Suppose a positive integer $P$ has a chain of divisors from 1 to $P$, in strictly increasing order, with each at most twice its predecessor. These divisors represent every integer through $P$. Indeed the first divisor covers $[0,1]$. If the current chain ends at $a$, induction gives a cumulative sum of at least $2a-1$ (true initially and preserved upon appending $c\le2a$). The next element is therefore at most the previous sum plus one, so its translated subset sums join the previous interval without a gap.

If $1\le t\le2P$, take the sorted union of this chain and its multiple by $t$. All elements divide $Pt$. Each chain has consecutive ratios at most two. Their ranges overlap when $t\le P$, and when $P<t\le2P$ the intervening ratio is at most two. Thus the union has the same property and runs from 1 to $Pt$. This permits adjoining composite factors and repeated primes.

**Cyclotomic factor bounds.** Put $f_d(x)=|\Phi_d(-x)|$ for odd $d$ and $x\ge2$. Let $D=\varphi(d)$ and $E=2^{\omega(d)}$, where $\omega$ counts distinct prime factors. Then

$$
2^{-E}x^D\le f_d(x)\le 2^E x^D.
$$

For $d=1$ this follows from $f_1(x)=x+1$. For an odd prime $r$ dividing $d$, the cyclotomic identity gives $f_{rd}(x)=f_d(x^r)$. This multiplies the degree by $r$ and leaves $E$ unchanged. When $r$ is a new prime, $f_{rd}(x)f_d(x)=f_d(x^r)$. Dividing the upper bound for the numerator by the lower bound for the denominator gives $2^{2E}x^{(r-1)D}$. Interchanging the bounds gives the lower estimate. These two cases prove the claim by induction.

**Building the towers.** For odd $a$, $x^a+1=\prod_{d\mid a}f_d(x)$ by the cyclotomic factorization of $(-x)^a-1$. The increasing divisors of each seed $2(2^g+1)$ form a chain with consecutive ratios at most two. The verifier checks this directly.

In the base step use $x=2$. Append the factors for $d\mid A$ with $d\nmid g$, in increasing order of $(D,d)$. Keep an integer $L$ for which the current product is at least $x^L$, initialized to the floor base-two logarithm of the seed. At every row the verifier checks $D\ge E$ and $L\ge D+E$. The factor bound places $f_d(x)$ between $x^{D-E}$ and $x^{D+E}$, so it may be appended by the divisor-chain criterion. Increase $L$ by $D-E$. The final product is exactly $M_0$.

For the induction put $x=2^{b^j}$, start at $M_j\ge x^A$, and append the factors for $d\mid Ab$ with $d\nmid A$. The same inequalities hold uniformly for every $x\ge2$. The minimum slack is the least value of $L-D-E$ before an attachment.

| $p$ | Base factors | Induction factors | Base minimum slack | Induction minimum slack |
| --- | ---: | ---: | ---: | ---: |
| 3 | 124 | 64 | 24 | 3,432,467 |
| 5 | 21 | 8 | 2 | 1,053 |

This proves that every $M_j$ has the required divisor chain.

**Infinitely many bases.** The multiplicative order of $b$ modulo $p^2$ is 6 in the first row and 20 in the second. In each case $b$ generates the units modulo $p$, and $p$ divides $b^{p-1}-1$ exactly once. For odd $p$, the binomial expansion shows that raising $1+p^v u$ to the $p$th power increases $v$ by one when $v\ge1$ and $p\nmid u$. It follows that the order of $b$ modulo $p^h$ is $(p-1)p^{h-1}$ for every $h\ge1$. As $A$ is a unit, infinitely many indices $j$ satisfy $A b^j\equiv-1\pmod{p^h}$.

Set $C=p^h$ and $q=2^{(A b^j+1)/C}$. Both $q$ and $q^C$ are practical by binary expansion, and $q^C+2=M_j$. The indices in this congruence class give strictly increasing bases.
