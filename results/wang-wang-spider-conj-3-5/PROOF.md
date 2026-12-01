# A negative elementary coefficient

Write $P_j$ for the chromatic symmetric function of the path on $j$ vertices, with $P_0=1$. For a partition $\lambda$, $e_\lambda$ is the product of the elementary symmetric functions indexed by its parts. A negative coefficient in this basis contradicts elementary positivity. The target is Conjecture 3.5 in version 1 of the preprint. [Original statement and path identities](https://arxiv.org/pdf/2112.06619v1)

## Two identities

Let $n=a+b+2$. For a spider with three arms of lengths $a,b,1$, the identity is

$$X_{S(a,b,1)}=P_n+P_1P_{n-1}-P_{b+1}P_{a+1}.$$

To see this, remove the edges from the center $v$ to the short leaf $u$ and to the first vertex $w$ of the $b$-arm. On proper colorings of the resulting forest, use $I_{ij}$ for the indicator that vertices $i,j$ have distinct colors. Pointwise $I_{uv}(I_{vw}-I_{uw})=I_{vw}-I_{uw}$. If $u,v$ have equal colors the parenthesized difference is zero. Summing the identity with coloring weights gives the four graph terms above.

Let $E(z)=\sum_{j\ge0}e_jz^j$. Inclusion-exclusion on the edges of a path gives ordered components of sizes $j$ and signed weights $(-1)^{j-1}p_j$, with $p_j$ the power sum. The generating series of a nonempty single component is $zE'(z)/E(z)$ by the logarithmic derivative of $E$. Summing ordered lists gives

$$\sum_{j\ge0}P_jz^j=\frac{E(z)}{E(z)-zE'(z)}
=1+\frac{zE'(z)}{1-\sum_{i\ge2}(i-1)e_i z^i}.$$

Consequently a nonempty ordered composition $(i_1,\ldots,i_s)$ contributes $i_1\prod_{h=2}^s(i_h-1)$ to $[e_{i_1}\cdots e_{i_s}]P_{\sum i_h}$.

## The family

Take $a=b^2+b$ and $b+1=dk$ with $d,k\ge2$. Set $u=dk^2-1$. The monomial $e_{d+1}e_d^u$ has degree $(b+1)^2+1=n$. Let $F(j)$ denote the path coefficient for one part $d+1$ and $j$ parts $d$. For $j\ge1$, choosing the position of the exceptional part gives

$$F(j)=(d+1)(d-1)^j+j d^2(d-1)^{j-1}.$$

The $P_1$ term contributes zero. In $P_{b+1}P_{a+1}$, the short factor must receive exactly $k$ parts of size $d$. Including the exceptional part would make its degree $1$ modulo $d$. The coefficient for the short factor is $d(d-1)^{k-1}$. Thus the desired coefficient is $F(u)-d(d-1)^{k-1}F(u-k)$. Dividing by $(d-1)^{u-2}$ leaves

$$(d+1)(d-1)^2+u d^2(d-1)-d\big((d+1)(d-1)+(u-k)d^2\big)
=1-d^3k(k-1).$$

The last equality substitutes $u=dk^2-1$. The coefficient is strictly negative. In particular $b=30t+24$ is even and divisible by three for every integer $t\ge0$, with $d=5$ and $k=6t+5$. These are distinct admissible counterexamples of unbounded order.

For $t=0$ the graph is $S(600,24,1)$, the partition is $(6,5^{124})$, and the coefficient is $-2499\cdot4^{122}$.

## Computational cross-check

The verifier constructs the actual 626-vertex tree, recovers its arm lengths, and evaluates the edge-subset expansion by dynamic programming on rooted subtrees. It sets $e_5=1$, $e_6=s+h$, and retains the constant and linear terms modulo $h^2$. Homogeneity makes the coefficient of $h$ at $s=0$ the witness. It also checks the complete two-generator projection at 21 positive values of $s$, together with its derivative at each value.
