# Sun's scalar log-convexity conjecture

For every real exponent $m\ge 2$, the sequence

$$
R_n(m)=\sum_{k=0}^n \binom{n+k}{k}^{m}
$$

is strictly log-convex at every integer $n\ge 1$. Thus $R_n(m)^2<R_{n-1}(m)R_{n+1}(m)$. This includes the integer exponents $m\ge5$ in Sun's scalar follow-up. [Sun's original comment](https://mathoverflow.net/questions/479301/#comment1340597_513542)

The proof also covers the weighted sum $R_n(m,q)=\sum_{k=0}^n\binom{n+k}{k}^{m}q^k$ for every real $q\ge 2^{2-m}$. The parameter $q$ is evaluated at a real number. Coefficientwise inequalities between polynomials are a separate question.

- [Proof](PROOF.md)
- [Lean formalization](../../lean/SolvedConjectures/SunLogConvexity.lean) with theorems `SunLogConvexity.scalar_strict_log_convex` and `SunLogConvexity.weighted_strict_log_convex`. Both use the center $n+1$ for $n\in\mathbb N$.
- [Independent arithmetic checks](verify.py) cover 1,520 exact determinants at integer exponents and rational weights, together with bounds used in the proof.

From the repository root, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 results/sun-scalar-log-convexity/verify.py
(cd lean && lake env lean SolvedConjectures/SunLogConvexity.lean)
```
