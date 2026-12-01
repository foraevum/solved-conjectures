# Eventual quasipolynomiality of greedy terms

Fix $h\ge1$. Begin with zero and repeatedly choose the least integer above the current maximum for which all unordered sums of exactly $h$ elements remain distinct. Repetitions are allowed. Write $g_k(h)$ for the $k$-th positive term. A vector of multiplicities for positive terms, with coordinate sum at most $h$, uniquely determines an $h$-multiset by padding with zeros.

## A uniform bound on candidate multiplicity

For a valid prefix of $k$ positive terms with maximum $x$, stars and bars counts $\binom{h+k}{k}$ sums in $[0,hx]$. The product $(h+1)\cdots(h+k)$ contains the constant term $k!$ and leading term $h^k$, with nonnegative intermediate coefficients. Therefore $k!x\ge h^{k-1}$. Conversely $hA+1$ always extends a valid prefix of maximum $A$. After cancellation, a single excess copy outweighs any sum of old terms. This gives $g_k(h)+1\le 2h^{k-1}$ for $h\ge2$.

At the next choice, restrict candidates $x>A=g_{k-1}(h)$ to the necessary cut $k!x\ge h^{k-1}$. If adding $x$ causes a collision, cancel common copies of $x$. Equal residual counts of $x$ would give a collision within the valid prefix, so some $q>0$ satisfies

$$
 \sum_{j<k} a_jg_j(h)=qx+\sum_{j<k} b_jg_j(h),\qquad
 \sum a_j\le h,\quad q+\sum b_j\le h .
$$

Only positive old terms are included. Conversely every such identity is a collision after padding with zeros. Since $qx\le hA\le 2h^{k-1}\le 2k!x$, it suffices to consider the constant list $1\le q\le2k!$. This bounds the number of unmatched copies of the candidate. The argument supplies no corresponding bound on the quasipolynomial period.

## From collisions to residue polynomials

Induct on $k$. On a common eventual residue class of $h$, each old term agrees with a rational polynomial. Clear denominators. For each of the finitely many choices of $q$, the collision equation is linear in the unknown multiplicities and candidate, with coefficients polynomial in the single parameter $h$. The budgets and candidate cut have the same form. Minimality can be expressed by excluding all smaller admissible candidates. Existence follows from the large extension above. The resulting relation defines a singleton. The one-parameter selection theorem gives an eventual quasipolynomial for that singleton. Take a common multiple of the resulting periods across the finitely many original residue classes. [Selection theorem, Theorem 1.15](https://arxiv.org/abs/1608.08520)

There is also a direct bounded-digit derivation. In base $h\ge2$, a fixed number of digits suffices for a candidate or smaller candidate because $g_k(h)<h^k$. The multiplicities already lie in $[0,h]$. In any cleared polynomial comparison, each column is an integral affine function of the bounded variables with absolute value at most $Ch$. Carrying a column therefore requires only finitely many signed values, uniformly in $h$. Once a carry is fixed, its product with $h$ is linear. Ordinary semilinear sets are closed under Boolean operations and projection, so the selected digit graph is semilinear.

A linear component of a single-valued digit graph lies on a rational affine line. If its additive periods are $u,v$ with $u_1>0$, translate its base by $v_1u$ and by $u_1v$. The first coordinates agree, hence $v_1u_2=u_1v_2$. Components without a positive horizontal period are single points. The horizontal projection of every component is ultimately periodic. A common period stabilizes membership in every component, so on each eventual residue class each selected digit is affine. Reconstructing the candidate from its digits gives a polynomial on that class.

Both growth bounds apply on each unbounded residue class. They bound $g_k(h)/h^{k-1}$ above and away from zero. Thus each constituent polynomial has degree exactly $k-1$.

## The first terms

For every $h\ge1$, the first three positive terms are $1$, $h+1$ and $h^2+h+1$. The fourth is $(h+1)^3/2$ at odd $h$ and $(h^3+2h^2+3h+2)/2$ at even $h$. Each constituent has degree three. With the parameter $h$ as input, piecewise affinity applies to the encoded digits. The reconstructed terms can have higher degree. [Fourth-term theorem](https://arxiv.org/abs/2311.14021)

The general question appears in §7 of the single-author bounds paper. The fourth-term formula appears in a separate joint paper. [Bounds paper](https://arxiv.org/html/2312.10910v3#S7) · [Fourth-term paper](https://arxiv.org/abs/2311.14021)

## Fifth-term check

For $h\ne4$ the fifth-term formula checked by the Python verifier is

$$
g_5(h)=\frac{2h^4+a_rh^3+b_rh^2+c_rh+d_r}{6},\qquad r=h\bmod 6 .
$$

| $r$ | $a_r$ | $b_r$ | $c_r$ | $d_r$ |
|---:|---:|---:|---:|---:|
| 0 | 5 | 8 | 7 | 6 |
| 1 | 5 | 7 | 7 | 9 |
| 2 | 4 | 10 | 6 | 4 |
| 3 | 7 | 5 | 9 | 3 |
| 4 | 6 | 6 | 8 | 8 |
| 5 | 6 | 6 | 8 | 6 |

The exception is $g_5(4)=153$. The verifier directly constructs the prefix for orders 1 through 6. For larger orders it checks admissibility and coverage below the proposed value by integer elimination on six unbounded progressions. This explicit fifth-term computation is separate from the Lean proof of eventual quasipolynomiality. [Formula as originally conjectured](https://arxiv.org/html/2312.10910v3)

<details>
<summary>Lean axiom audit</summary>

```text
'OBryantNathansonBh.greedyPrefix_get' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.collision_greedyPrefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.countsOfVector_surjective' depends on axioms: [propext, Quot.sound]
'OBryantNathansonBh.size_countsOfVector' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.weight_countsOfVector' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.largest_greedyPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_pow_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.not_isBh_cons_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.collision_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyPrefix_isBh' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.weight_le_size_mul_largest' depends on axioms: [propext]
'OBryantNathansonBh.isBh_cons_of_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.exists_greedyNext' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyNext_unique' does not depend on any axioms
'OBryantNathansonBh.greedy_first' depends on axioms: [propext]
'OBryantNathansonBh.greedy_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedy_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.stars_and_bars_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.admissible_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.candidate_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.collision_copy_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.bounded_collision_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_four_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'SemilinearSelection.polynomial_on_residues' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.DigitArithmetic.semilinear_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.DigitArithmetic.Represented.semilinear_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OBryantNathansonBh.greedyTerm_eventually_quasipolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.degrees_of_residue_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.degree_on_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.degree_of_frequent_greedyTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
'OBryantNathansonBh.greedyTerm_quasipolynomial_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
