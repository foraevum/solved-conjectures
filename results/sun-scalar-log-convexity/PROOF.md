# Strict log-convexity of weighted rising binomial sums

Fix real numbers $m\ge2$ and $q\ge2^{2-m}$. Write $B_n=\binom{2n}{n}$ and $t=(2^m q)^{-1}$. Then $0<t\le1/4$. We show $R_{n+1}^2<R_nR_{n+2}$ for each integer $n\ge0$.

## Reverse and normalize the sum

For $j\le n$ set

$$
P_{n,j}=\prod_{i=0}^{j-1}\frac{2(n-i)}{2n-i},\qquad
s_n=\sum_{j=0}^n t^j P_{n,j}^m.
$$

The empty product is one. Each step from column $k$ to column $k-1$ multiplies $\binom{n+k}{k}$ by $k/(n+k)$. Starting at $k=n$ gives $B_nP_{n,j}=2^j\binom{2n-j}{n-j}$. Reindexing by $j=n-k$ therefore gives $R_n=q^nB_n^m s_n$ exactly.

Every factor lies in $[0,1]$ and increases weakly with $n$. Accordingly $1\le s_n\le s_{n+1}$. For $n\ge1$, extend the product to $j=n+1$ in the shorter row by appending its zero factor at $i=n$. For $0\le i\le n$, the factor increment is

$$
\frac{2(n+1-i)}{2n+2-i}-\frac{2(n-i)}{2n-i}
=\frac{2i}{(2n-i)(2n+2-i)}\le\frac{2i}{n(n+2)}.
$$

Changing one factor at a time and bounding the other factors by one yields $0\le P_{n+1,j}-P_{n,j}\le j(j-1)/(n(n+2))$. For $0\le x\le y\le1$ one has $y^m-x^m\le m(y-x)$. Indeed, when $y>0$, Bernoulli's inequality at $x/y$ gives $y^m-x^m\le m y^m(1-x/y)\le m y(1-x/y)$. When $y=0$, both sides vanish. Applying this estimate and the bound on $t$ gives

$$
s_{n+1}-s_n\le\frac{m}{n(n+2)}
\sum_{j=0}^{n+1}4^{-j}j(j-1)
\le\frac{8m}{27n(n+2)}.
$$

For the last inequality let $T(x)=4x^2/3-4x/9+8/27$. Then $T(x)-T(x+1)/4=x(x-1)$, and $T(x)>0$ by completing the square. The sum through $j=N-1$ is $8/27-4^{-N}T(N)$.

## Compare with the central binomial factors

The recurrence $(n+1)B_{n+1}=2(2n+1)B_n$ gives

$$
\frac{B_nB_{n+2}}{B_{n+1}^2}
=1+x_n,\qquad x_n=\frac{1}{(n+2)(2n+1)}.
$$

For $n\ge1$, the increment bound is strictly below $m x_n$, since $8(2n+1)<27n$. At $n=0$, direct evaluation gives $s_0=1$ and $s_1=1+t$, hence $s_1-s_0=t\le1/4<m/2=m x_0$.

Bernoulli's inequality gives $1+m x_n\le(1+x_n)^m$. Since $s_n\ge1$,

$$
s_{n+1}<s_n+m x_n\le s_n(1+m x_n)\le s_n(1+x_n)^m.
$$

Multiply by $s_{n+1}\le s_{n+2}$, using positivity, to get $s_{n+1}^2<(1+x_n)^m s_ns_{n+2}$. Substituting the central binomial ratio and the formula for $R_n$ gives the strict determinant inequality. Setting $q=1$ is permitted for every $m\ge2$ and proves the scalar claim.

[Sun's scalar conjecture](https://mathoverflow.net/questions/479301/#comment1340597_513542)

## Lean axiom audit

```text
'SunLogConvexity.weighted_strict_log_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunLogConvexity.scalar_strict_log_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
```
