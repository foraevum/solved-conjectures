# Exact hyperbolicity thresholds for the partition Jensen polynomials

Let $p(n)$ count integer partitions of $n$, with $p(0)=1$, and put
$J^{d,n}(X)=\sum_{j=0}^d\binom dj p(n+j)X^j$. A polynomial is hyperbolic if all its complex roots are real, counted with multiplicity. Define $N(d)$ as the least shift from which every subsequent polynomial is hyperbolic. Griffin, Ono, Rolen and Zagier proved eventual hyperbolicity and tabulated conjectural minima. All seven entries below occur on page 3 of the second arXiv version. [Preprint, Theorem 4 and following table](https://arxiv.org/pdf/1902.07321v2#page=3) · [Published paper](https://doi.org/10.1073/pnas.1902572116)

| Degree $d$ | $N(d)$ | Last failure | Finite failures | Analytic tail begins $T$ | Certificate order |
|---:|---:|---:|---:|---:|---:|
| 6 | 610 | 609 | 607 | 1600 | 1 |
| 7 | 908 | 907 | 899 | 4000 | 1 |
| 8 | 1269 | 1268 | 1262 | 6000 | 1 |
| 9 | 1701 | 1700 | 1697 | 15000 | 1 |
| 10 | 2210 | 2209 | 2199 | 9000 | 2 |
| 11 | 2787 | 2786 | 2786 | 14000 | 2 |
| 12 | 3455 | 3454 | 3444 | 24000 | 2 |

We show that each polynomial has $d$ distinct negative roots for every $n\ge N(d)$ and that the preceding shift has exactly two nonreal roots. The finite range and the infinite tail require different arguments.

## Finite range

Compute $p(n)$ by Euler's generalized pentagonal recurrence through $n=24011$. For each $k\ge1$, add the two terms with shifts $k(3k\pm1)/2$ and sign $(-1)^{k-1}$, taking negative indices as zero. An independent dynamic program multiplies the partition-generating factors $(1-q^k)^{-1}$ through degree 3467. It agrees at every index in that range, including every coefficient used at the fourteen boundary shifts.

For each $1\le n<T$, form the integer coefficient list of $J^{d,n}$. Start the Sturm sequence with the polynomial and its derivative. Each subsequent entry is the negative remainder, scaled by a positive rational factor to give primitive integer coefficients. At each infinity its sign is determined by the leading coefficient and degree. The difference of the two sign-variation counts gives the number of distinct real roots. Whenever this is smaller than $d$, the verifier checks that reduction modulo the prime $2^{61}-1$ preserves the degree and that the polynomial and its derivative have constant gcd there. Their resultant is then nonzero over the integers, so all roots are simple. This distinguishes complex roots from a possible multiplicity at a real root.

There are 73,593 finite degree-shift pairs. The scan finds the failure counts and last failures above. In every row, the Sturm count is $d-2$ at $N(d)-1$ and $d$ at $N(d)$. Positive coefficients and a positive constant term force any real root to be negative.

## A uniform partition approximation

Write $\mu(t)=\pi\sqrt{24t-1}/6$, $c=2\pi^2/3$, and
$f(t)=\sqrt{12}\,e^{\mu(t)}(1-1/\mu(t))/(24t-1)$.
In the two-term Hardy-Ramanujan-Rademacher expansion, the exponential sums are $A_1(m)=1$ and $A_2(m)=(-1)^m$. Equations (2.7) and (2.8) of Chen, Jia and Wang give the expansion and Lehmer's truncation bound. For $u=\mu(m)$ the latter specializes to
$$
 |R_2(m,2)|<
 \frac{\pi^2 2^{-2/3}}{\sqrt3}
 \left[(2/u)^3\sinh(u/2)+1/6-(2/u)^2\right].
$$
[Chen, Jia and Wang, equations (2.7) through (2.10)](https://arxiv.org/pdf/1706.10245#page=7)

Set $p(m)=f(m)(1+\varepsilon_m)$. To bound the normalized remainder multiply by $(24m-1)e^{-u}/\sqrt{12}$, use $24m-1=36u^2/\pi^2$, $\sinh(u/2)\le e^{u/2}/2$, and $2^{-2/3}<0.63$. The second series term contributes at most $2^{-1/2}(e^{-u/2}+2e^{-3u/2})$ before dividing by $1-1/u$. The decaying exponential in the first term contributes at most $2e^{-2u}$. Together these give, for $u\ge100$,
$$
 |\varepsilon_m|\le e^{-u/2}
 \frac{2^{-1/2}+15.12/u+2e^{-3u/2}+\sqrt2e^{-u}+0.63u^2e^{-u/2}}{1-1/u}
 <2e^{-u/2}.
$$
Each numerator term is nonincreasing there and the denominator increases. The verifier checks the last inequality at $u=100$ with outward rational bounds.

## Taylor coefficients and derivative enclosures

For the remainder of the proof fix a shift $n$, write $u=\mu(n)$, and put $g(t)=\log(f(n+t)/f(n))$. Since $\mu(n+t)^2=u^2+ct$, expansion in $s=ct/u^2$ gives $g(t)=\sum_{k\ge1}g_kt^k$, where
$$
 g_k=c^ku^{-2k}\gamma_k,\qquad
 \gamma_k=u\binom{1/2}{k}+(-1)^k/k-
 \sum_{m\ge1}\frac{u^{-m}}m\binom{-m/2}{k}.
$$
On $|s|=1/2$, $|u^{-1}(1+s)^{-1/2}|\le\sqrt2/u$. The logarithm of one minus this quantity in the expansion has absolute value bounded by $(\sqrt2/u)/(1-\sqrt2/u)\le1.5/u$. Cauchy's coefficient estimate therefore gives
$|\gamma_k|\le u|\binom{1/2}k|+1/k+1.5\,2^k/u$.

Set $\delta^2=-2g_2=c^2\kappa/(4u^3)$, taking $\delta>0$. Direct expansion gives
$$
 \kappa=1-4/u+\sum_{m\ge1}(m+2)u^{-m-1},
 \qquad 1-4/u\le\kappa\le1-4/u+3.1/u^2.
$$
The upper bound follows by summing the series at $1/u\le1/100$ after extracting $u^{-2}$. Write $h(t)=\sum_{k\ge3}g_kt^k$. For $0\le t\le d$ we need $H_0\ge |h(t)|$ and $\rho_r\ge|h^{(r)}(t)|/\delta^r$ for $1\le r\le d$. Sum the coefficient bounds multiplied by $k!d^{k-r}/(k-r)!$ from $k=\max(3,r)$ through $K=24$. The omitted absolute derivative series is bounded by $M_{K+1}/(1-q)$, with
$$
 M_k=(u+3)2^kc^ku^{-2k}k^r d^{k-r},\qquad
 q=2cd(1+1/K)^r/u^2.
$$
Indeed $M_k$ bounds each omitted term and its successive ratio is at most $q$. The program checks $q<1/2$ in each use. This also justifies the termwise differentiations on the whole interval. For $r>0$, divide the derivative bound by the lower enclosure for $\delta^r$ at the evaluation endpoint.

Two tighter signed bounds use $\bar\eta_r=r!g_r/\delta^r$. Expansion at orders three and four gives
$$
\begin{aligned}
 \bar\eta_3 &=48\gamma_3 u^{-3/2}\kappa^{-3/2},&
 \gamma_3 &=u/16-1/3+\tfrac1{48}\sum_{m\ge1}(m+2)(m+4)u^{-m},\\
 \bar\eta_4 &=384\gamma_4 u^{-2}\kappa^{-2},&
 \gamma_4 &=-5u/128+1/4-\tfrac1{384}\sum_{m\ge1}(m+2)(m+4)(m+6)u^{-m}.
\end{aligned}
$$
The two sums are bounded respectively by $15/u+30/u^2$ and $105/u+212/u^2$. After the first term, the first remaining coefficients are 24 and 192, and each subsequent coefficient grows by a factor below two. Thus geometric upper bounds give the stated constants. In particular $\bar\eta_3>0$ and $\bar\eta_4<0$. Use these sum bounds and $\kappa\ge1-4/u$ to bound their magnitudes by $b_3,b_4$. For $\eta_r(t)=h^{(r)}(t)/\delta^r$, the mean value theorem gives
$$
 -w_3\le\eta_3(t)\le b_3+w_3,\qquad
 -b_4-w_4\le\eta_4(t)\le w_4,\qquad
 w_r=d\delta\rho_{r+1}.
$$

## From finite differences to Hermite polynomials

Use $X(y)=-\exp(-g_1+\delta y)$ and let $J_f$ denote the Jensen polynomial formed with $f$. Its signed normalization is
$$
 \Phi(y)=\frac{(-1)^dJ_f(X(y))}{\delta^d f(n)}
 =\delta^{-d}\Delta^d\!\left[e^{\delta yt-\delta^2t^2/2+h(t)}\right]_{t=0},
$$
where $\Delta$ is the unit forward difference. Replace $e^{-\delta^2t^2/2}$ by $\mathbb E e^{i\delta tG}$ for a standard Gaussian $G$. By $d$ applications of the fundamental theorem of calculus, $\Delta^d F(0)=\mathbb E F^{(d)}(S)$ for $S$ the sum of $d$ independent uniform variables on $[0,1]$. All Gaussian derivatives here are bounded on the compact $t$ interval by a constant times a polynomial in $|G|$, so expectation and differentiation commute.

Differentiate the exponential by the set-partition form of Faà di Bruno's formula. After dividing by $\delta^d$, singleton blocks contribute $y+iG+h'(S)/\delta$ and each other block of size $r$ contributes $\eta_r(S)$. For any polynomial $Q$,
$\mathbb E[e^{i\tau G}Q(z+iG)]=e^{-\tau^2/2}\mathbb E Q(z-\tau+iG)$, by differentiating the Gaussian generating function. With $\tau=\delta S$, the singleton moments become the probabilists' Hermite polynomials $\mathrm{He}_k(z)=\mathbb E(z+iG)^k$. Thus
$$
 \Phi(y)=\mathbb E_S[P(S)\Psi(y',\eta)],\quad
 P(S)=e^{\delta y S-\delta^2 S^2/2+h(S)},\quad
 y'=y-\delta S+h'(S)/\delta,
$$
$$
 \Psi(y',\eta)=\sum_{\pi}\mathrm{He}_{s(\pi)}(y')
             \prod_{B\in\pi,\ |B|\ge2}\eta_{|B|}(S).
$$
Here $s(\pi)$ counts singleton blocks. In particular $P(S)>0$ and $|y'-y|\le D=d\delta+\rho_1$.

## Certifying the sign

At each stored rational $y$, let $\sigma=\operatorname{sign}\mathrm{He}_d(y)$. Order one retains $\mathrm{He}_d+\binom d3\eta_3\mathrm{He}_{d-3}$. Order two also retains $\binom d4\eta_4\mathrm{He}_{d-4}$ and $\binom d3\binom{d-3}3\eta_3^2\mathrm{He}_{d-6}/2$. At $y$ the signed retained expression is affine in $\eta_4$ and at most quadratic in $\eta_3$. Evaluate the interval endpoints and, for the quadratic, any interior stationary point. Bound the loss in moving to $y'$ by summing $|Q^{(j)}(y)|D^j/j!$ for each Hermite polynomial $Q$ and $1\le j\le\deg Q$, including the corresponding coefficient bounds.

For each remaining block-size pattern with $m_r$ blocks of size $r$, multiply
$d!/\prod_r ((r!)^{m_r}m_r!)$ by a Taylor upper bound on $|\mathrm{He}_{m_1}(y')|$ and by $\prod_{r\ge2}\rho_r^{m_r}$. Subtract their sum. The resulting rational margin $M$ is a lower bound on $\sigma\Psi$ throughout the box.

The true partition coefficients add at most
$$
 E=2^{d+1}\delta^{-d}\exp(H_0+d\delta |y|)e^{-u/2}
$$
in absolute value to the signed normalization. This follows termwise from $|\varepsilon_{n+j}|\le2e^{-u/2}$ and the binomial sum. Also $P(S)\ge\exp(-d\delta|y|-d^2\delta^2/2-H_0)$. The program checks
$M>E\exp(d\delta|y|+d^2\delta^2/2+H_0)$ at every point. Hence the signed normalization with the true partition coefficients has sign $\sigma$.

### Why one endpoint covers the whole tail

Take a rational lower enclosure $u_1\le\mu(T)$ with $u_1\ge100$. The bounds used above extend from $u_1$ to every $u\ge u_1$ for the following reasons.

* The squared upper bound for $\delta$ is proportional to $u^{-3}-4u^{-4}+3.1u^{-5}$, decreasing for $u\ge100$. The geometric-tail ratio $q$ also decreases.
* In the bound for each normalized derivative, division by the lower analytic envelope for $\delta^r$ contributes a factor proportional to $u^{3r/2}(1-4/u)^{-r/2}$. Every term at index $k$ has net power of $u$ at most $1-2k+3r/2<0$, since $k\ge\max(3,r)$. The same calculation applies to $M_{K+1}$. The remaining factors $(1-4/u)^{-r/2}$ and $(1-q)^{-1}$ decrease. This proves uniformity of $H_0,\rho_r,D,w_3,w_4$.
* In $b_3$ the grouped leading term $(u/16-1/3)u^{-3/2}$ decreases for $u>16$. In $b_4$ the corresponding term $(5u/128-1/4)u^{-2}$ decreases for $u>64/5$. All remaining powers have positive coefficients and negative exponents, and the inverse powers of $1-4/u$ also decrease.
* The factor $\delta^{-d}$ in $E$ grows. Group it with $e^{-u/2}$. Up to a constant, the upper envelope is $(1-4/u)^{-d/2}u^{3d/2}e^{-u/2}$. The log derivative of the last two factors together is $(3d-u)/(2u)<0$ throughout this domain, since $d\le12$. The endpoint calculation uses its lower enclosure of $\delta(u_1)$ to bound this grouped product.

Consequently a single box of parameter values covers the whole tail. All inequalities are evaluated with integer and rational arithmetic. Square roots use scaled integer square roots on a $10^{-40}$ grid. Where used, dyadic rounding is outward on a $2^{-640}$ grid. The rational endpoints for $\pi$ are $3.14159265358979$ and $3.14159265358980$, checked by the alternating arctangent series in Machin's identity. For an upper exponential bound the argument is halved to at most $1/8$, the first 29 terms are summed, and twice the first omitted term bounds the remaining series before squaring back. For $e^{-x}$ the reciprocal of a positive Taylor partial sum for $e^x$ is an upper bound.

The verifier requires exactly $d+1$ strictly increasing abscissas, nonzero Hermite values, positive certified margins, and alternating signs. The map $y\mapsto X(y)$ is strictly decreasing. The intermediate value theorem therefore supplies a different negative root in each of $d$ disjoint open intervals. The degree excludes any further roots. Tests of both certificate orders reject distinct out-of-order lists, a duplicated point, a repeated alternating pair and a wrong-length list. The exact witnesses and the complete arithmetic replay are in [verify.py](verify.py).

The analytic inputs are the published partition-series estimate and the calculus and algebra derived above. The Python replay checks the resulting rational inequalities and finite root counts. Together they establish the claimed minima. Prior explicit results include the degree-three through degree-five thresholds of Larson and Wagner. [2019 paper](https://doi.org/10.1007/s40993-019-0157-y) · [Correction](https://doi.org/10.1007/s40993-019-0159-9)

## What the Lean kernel checks

The module defines $p(n)=\#\operatorname{Nat.Partition}(n)$, forms the real polynomial, proves its coefficient formula and proves that its degree is exactly $d$. Hyperbolicity means `Polynomial.Splits` over the real numbers.

**Partition coefficients.** The generating function of the partition counts times the pentagonal series equals one. Taking coefficients gives Euler's signed recurrence and uniqueness of its initial segment. The module stores the 24,012 proposed coefficients as blocks of sixteen base-$2^{576}$ digits. A mask bounds each digit by $2^{558}-1$. A single integer congruence verifies the product with the finite signed pentagonal series modulo $(2^{576})^{24012}$. The absolute bound on each signed coefficient discrepancy is smaller than the base. Successive reduction modulo the base therefore proves each recurrence individually. This links every stored coefficient through $p(24011)$ to the cardinality definition.

**Last failures.** If a real polynomial $P$ splits, its real linear factorization gives $(P'(x))^2-P(x)P''(x)\ge0$ for every real $x$. At the seven predecessor shifts, exact integer arithmetic gives a strictly negative value at the rational witnesses below. Thus the kernel directly excludes splitting even if a hypothetical real factorization were to have repeated roots.

| Degree | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Laguerre witness | $-24/25$ | $-79/82$ | $-65/67$ | $-106/109$ | $-42/43$ | $-97/99$ | $-103/105$ |

**Finite hyperbolicity.** The kernel checks 93 blocks of rational sign witnesses. Each list has $d+1$ entries, and adjacent entries must be strictly increasing. Integer homogenization by the positive common denominator gives the exact sign of each real evaluation. Positive and negative integer contributions occupy separate packed columns with a proved bound preventing carries. The intermediate value theorem supplies distinct roots in disjoint open intervals. Rolle's theorem and $(J^{d+1,n})'=(d+1)J^{d,n+1}$ extend the checks to every shift from $N(d)$ through 23,999 in every row. This proves 155,060 degree-shift cases. The Python scan independently gives the exact root counts at the fourteen boundary cases.

**Infinite tail.** `grouped_tail_antitone` proves the strict decrease of the grouped exponential error for $u>3d$. `relative_error_of_two_term_partition_formula` proves the relative error estimate assuming the normalized two-term series identity and its remainder inequality. In degree six the kernel also verifies the retained Hermite expression on the seven complete rational boxes. The displacement bound is $19/1000$, the cubic coefficient ranges from $-4/1000$ to $302/1000$, and the error budgets in point order are $303,24,4,5,6,20,310$. The Python replay checks that these numbers enclose the analytical error bounds at the tail start. `degree6_of_hermite_model` proves splitting under an integrable positive-weight representation with those uniform bounds. In the written representation, an additive scalar perturbation can be absorbed inside the probability integral by dividing it by the positive weight.

The published partition expansion, its remainder inequality for actual partition counts, and the derivation of the uniform Hermite representation and parameter bounds for those counts are outside the Lean proof. The theorem `seven_thresholds_iff_degree12_tail` proves that the seven exact minima together are equivalent to splitting in degree 12 at every shift from 24,000 onward. Its right-hand side follows from the analytic argument and rational replay above. The Lean module leaves this side as a proposition.

## Kernel output

The single-module check with Lean 4.37.0-rc1 exited 0 in 70.54 seconds. The standalone Python replay exited 0 in 146.42 seconds. The following block reproduces the Lean command's entire output.

```text
'_private.SolvedConjectures.GriffinOnoJensen.0.GriffinOnoJensen.largePacked_congruence' depends on axioms: [propext]
'_private.SolvedConjectures.GriffinOnoJensen.0.GriffinOnoJensen.validBand12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GriffinOnoJensen.partitionJensen_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionSeries_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionSeries_mul_pentagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionNumber_eq_of_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionNumber_eq_largeData' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionNumber_eq_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.strictly_increasing_sign_changes_implies_splits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GriffinOnoJensen.partitionJensen_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionJensen_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionJensen_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.partitionJensen_descend' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan12_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan11_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan10_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan9_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan8_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan7_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan6_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.finite_scan6' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.boundary6' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.boundary7' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.boundary8' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.boundary9' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.boundary10' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.boundary11' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.boundary12' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.splits_laguerre' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.failure6' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.failure7' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.failure8' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.failure9' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.failure10' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.failure11' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.failure12' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.lastFailures_of_partitionData' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.lastFailures' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.grouped_tail_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.tailSixHermite_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.tailSixHermite_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.tailSixPoint_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.lehmerEnvelope_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.lehmer_normalized_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.relative_error_of_two_term_partition_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GriffinOnoJensen.threshold_lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.threshold6_iff_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.exp_abscissas_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.degree6_of_hermite_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'GriffinOnoJensen.seven_thresholds_iff_degree12_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
```
