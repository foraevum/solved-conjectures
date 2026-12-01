# A spider with a negative elementary coefficient

The 626-vertex tree $S(600,24,1)$ has coefficient $-2499\cdot4^{122}$ at $e_6e_5^{124}$. Its arm lengths meet the hypotheses of Conjecture 3.5. The same calculation supplies counterexamples at $b=30t+24$ for every integer $t\ge0$. [Preprint, version 1](https://arxiv.org/pdf/2112.06619v1)

The [proof](PROOF.md) gives the coefficient formula for every factorization $b+1=dk$ with $d,k\ge2$. The [Lean module](../../lean/SolvedConjectures/WangWangSpider35.lean) develops the coloring identity and coefficient extraction.

Run `python3 verify.py` in this directory with Python 3.10 or later. The standalone verifier independently computes the witness from the edges of the spider and from the elementary expansion of paths. Its checks also cover all 21 coefficients in the two-generator projection at this order. It uses exact integer arithmetic and requires no external files or packages.

## Lean declarations

All names below belong to `WangWangSpider35`.

| Declaration | Result |
|---|---|
| `colorSpider_identity`, `spiderElementary_colors` | The spider coloring sum satisfies the path identity and the corresponding generating-series identity. |
| `colorElementary_coeff`, `spiderPolynomial_specializes` | The series coefficients are elementary symmetric polynomials, and specialization commutes with the full spider expansion. |
| `spiderPolynomial_colors`, `spiderPolynomial_esymm` | Evaluation of the elementary expansion gives the proper-coloring enumerator on every finite alphabet, including at the ordinary elementary symmetric polynomials. |
| `spiderCoefficient_eq_coeff` | The extracted coefficient equals the coefficient of the specified monomial in the full polynomial. |
| `composite_coefficient`, `spiderPolynomial_coefficient` | The closed formula holds for every factorization $b+1=dk$ with $d,k\ge2$. |
| `witness_626`, `infinite_family` | The specific coefficient and the $b=30t+24$ family are strictly negative. |
| `composite_not_ePositive`, `unbounded_counterexamples`, `conjecture_false` | Composite cases fail positivity, counterexamples are unbounded, and the preprint’s universal assertion is false. |

The module prints the kernel dependencies of each declaration listed here.

## Verification record

The ordered Lean check exited 0 in 48.814 seconds of wall time. The standalone Python verifier exited 0.

<details>
<summary>Kernel output for the 14 declarations</summary>

```text
'WangWangSpider35.colorElementary_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.spiderPolynomial_specializes' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.colorSpider_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.spiderElementary_colors' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.spiderPolynomial_colors' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.spiderPolynomial_esymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.spiderCoefficient_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.composite_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.spiderPolynomial_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.witness_626' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.infinite_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.composite_not_ePositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.unbounded_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'WangWangSpider35.conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
