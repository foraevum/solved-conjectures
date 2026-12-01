# A counterexample to Question 5.9 on hypersimplex dilations

## Statement

For \(0<r<n\), the hypersimplex \(\Delta_{r,n}\) consists of points of the unit \(n\)-cube whose coordinates sum to \(r\). It is the base polytope of the uniform matroid \(U_{r,n}\). Its dimension is \(n-1\), since the point with all coordinates \(r/n\) is interior to the cube and lies on the defining hyperplane.

Write \(E_{r,n}(t)\) for the number of lattice points in \(t\Delta_{r,n}\) at integers \(t\geq0\), extended polynomially. The magic index is the least positive integer \(s\) for which the coefficients \(b_i\) in
\[
E_{r,n}(sx)=\sum_{i=0}^{n-1}b_i x^i(1+x)^{n-1-i}
\]
are all nonnegative. Question 5.9 asks whether this minimum equals \(k+2\) whenever \(0\leq k\leq\lfloor n/2\rfloor-2\) and \(r=\lfloor n/2\rfloor-k\). The source is *On the magic positivity of Ehrhart polynomials of dilated polytopes*, arXiv:2504.21395v1 [math.CO], April 30, 2025, §5.4. [Numbered question](https://arxiv.org/html/2504.21395v1#S5.Thmthm9)

**Counterexample.** Take \(n=10\), \(k=2\). The allowed upper bound on \(k\) is 3, the rank is 3, and the predicted index is 4. We prove the index equals 3.

## Counting lattice points

An integer vector in \(t\Delta_{3,10}\) has ten entries in \(\{0,\ldots,t\}\) with sum \(3t\). Its counting polynomial \(E=E_{3,10}\) therefore satisfies
\[
\begin{aligned}
E(t)
&=[z^{3t}](1+z+\cdots+z^t)^{10}\\
&=[z^{3t}](1-z^{t+1})^{10}(1-z)^{-10}\\
&=\binom{3t+9}{9}-10\binom{2t+8}{9}+45\binom{t+7}{9}.
\end{aligned}
\]
The fourth numerator term starts in degree \(3(t+1)>3t\). For \(t=0,1\), the corresponding terms with upper binomial argument below nine vanish. This derives, for the witness, the rank-three formula also given in the proof of Proposition 5.8 of the source. In the polynomial identities below, \(\binom{y}{9}\) denotes \(y(y-1)\cdots(y-8)/9!\). [Source formula](https://arxiv.org/html/2504.21395v1#S5.SS4)

## The third dilation

For \(d=9\) set \(B_i(x)=x^i(1+x)^{9-i}\). The substitution \(x=u/(1-u)\), followed by multiplication by \((1-u)^9\), sends \(B_i\) to \(u^i\). Thus the coefficients below can be checked by ordinary polynomial multiplication. Substituting \(3x\) for \(t\) in the count gives \(9!E(3x)=\sum_{i=0}^9 c_iB_i(x)\) with

| \(i\) | \(c_i\) | \(i\) | \(c_i\) |
|---:|---:|---:|---:|
| 0 | 362880 | 5 | 91046052 |
| 1 | 2873664 | 6 | 39207888 |
| 2 | 16234128 | 7 | 5549904 |
| 3 | 47753712 | 8 | 354240 |
| 4 | 84146796 | 9 | 0 |

All entries are nonnegative, so the index is at most 3. This already disproves the universal prediction.

## Why the index is exactly three

The counting formula gives \(E(-3)=0\), since the three binomial upper arguments are \(0,2,4\). If \(E(sx)\) were magic positive for \(s=1\) or \(s=2\), evaluate its basis expansion at \(x=-3/s<-1\). Each \(B_i(x)\) is strictly negative there, since its two negative factors have total exponent nine. The constant basis coefficient is \(b_0=E(0)=1\). The sum would be strictly negative, contradicting \(E(-3)=0\). This proves minimality.

Lean also verifies minimality directly from integer evaluations. At dilation one the evaluations at zero and one give \(b_0=1\) and \(E(1)=120\). Nonnegativity would force \(E(1)\geq 2^9b_0=512\). At dilation two, the linear combination of the ten evaluation equations at \(0,\ldots,9\) in the module isolates \(120960b_5=-5504\).

## Formal statement and independent verification

`latticeCount r n t` is the cardinality of the coordinate-sum filter on all functions from an \(n\)-element set to \(\{0,\ldots,t\}\). `MagicAt` quantifies over nonnegative **real** coefficients and requires equality on every natural dilation. Equality there determines an Ehrhart polynomial uniquely. `HasMagicIndex` expresses the least positive dilation using `IsLeast`. The guard \(k+2\leq\lfloor n/2\rfloor\) encodes the published range without truncated subtraction at small \(n\). The proof derives the lattice count with formal power series. It takes no Ehrhart formula or computational table as a hypothesis.

The independent script counts bounded ten-tuples with a dynamic program. For each dilation it reconstructs the degree-nine polynomial from ten lattice counts, converts from monomials to the magic basis, and checks four additional counts beyond the interpolation range. Exact fractions suffice throughout. Its output gives \(9!\,b_1=-1219392\) at dilation one and \(9!\,b_5=-16512\) at dilation two. Its exit code was 0.

Lean 4.37.0-rc1 checked the isolated module in **3.560 seconds** of wall time, including Lake startup, with exit code 0. Verbatim output from the four axiom queries follows.

```text
'HypersimplexMagic.lattice_count_three_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypersimplexMagic.magic_at_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypersimplexMagic.index_three_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'HypersimplexMagic.question_5_9_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Priority search log

All searches below were run on **2026-12-01**. The subject survey and candidate-specific priority searches preceded selection of this target. Follow-up searches checked aliases, citations and repository coverage. No earlier proof or counterexample for Question 5.9 was located.

| Source searched | Query or material examined | Finding |
|---|---|---|
| 2024 to 2026 specialist literature | Tropical geometry and polytropes, matroid and polymatroid polytopes, Ehrhart and \(h^*\)-polynomials, and order polytopes and linear extensions. Sources included arXiv math.CO and math.AG, *Algebraic Combinatorics*, *European Journal of Combinatorics*, *Electronic Journal of Combinatorics* and *SIAM Journal on Discrete Mathematics*. | Representative records include [tropical polytropes](https://arxiv.org/abs/2402.14287), [tropical intersection theory](https://arxiv.org/abs/2606.24339), [root polytopes](https://alco.centre-mersenne.org/articles/10.5802/alco.404/), [discrete polymatroids](https://doi.org/10.37236/12818), [order polytopes](https://doi.org/10.1016/j.ejc.2025.104304), [linear extensions](https://arxiv.org/abs/2611.26888) and [finite poset saturation](https://doi.org/10.1137/25M1821260). |
| Candidate exclusions | Local contents index, published proof catalogs, DataCite and Zenodo | The local index had no hypersimplex magic-index entry. An earlier candidate involving the 13-gon was dropped when the exact coefficient and a broader result were found. [13-gon counterexample](https://doi.org/10.5281/zenodo.24665844) and [general coefficient signs](https://doi.org/10.5281/zenodo.24554683). |
| arXiv and citing literature | Source identifier, title, question number, hypersimplex, hypersimplices, uniform matroid, magic positivity, magic index and m-index. The source record listed one version. OpenAlex listed six citing works. | The closest follow-up treats the distinct minimal-matroid problem in Question 5.5. The source's Proposition 5.8 gives the upper bound 5 for this witness. [Source record](https://arxiv.org/abs/2504.21395), [follow-up](https://arxiv.org/abs/2610.32050) and [citing works](https://api.openalex.org/works?filter=cites:W4417522615). |
| Zenodo | Exact source identifier, hypersimplex or hypersimplices with magic, and hypersimplex with m-index | The targeted queries returned zero results. A search for magic positivity found work on other polytope families. [Repository query](https://zenodo.org/api/records?q=hypersimplex%20AND%20magic&size=25). |
| DataCite | Magic positivity, magic index, magic basis, m-index and Ehrhart, plus combinations with hypersimplex, hypersimplices and uniform matroid | The records included the source, minimal-matroid work and deposits about other families. No matching disproof was found. [Title query](https://api.datacite.org/dois?query=titles.title%3A%22magic%20positivity%22) and [subject query](https://api.datacite.org/dois?query=%22hypersimplex%22%20AND%20%22magic%22). |
| MathOverflow | Site-specific web searches and a direct question search for the hypersimplex and magic-positivity terms | No matching resolution was located. [Question search](https://mathoverflow.net/search?q=hypersimplex+%22magic%22). |
| GitHub, five required repositories | Repository-scoped live issue and pull-request searches, including closed items, for the source author and hypersimplex terms. Repository README files, available file listings and the excluded project's published catalog were also checked. | The author-name search returned 0, 0, 0, 2 and 0 results, respectively. One of the two hits concerns Question 5.5 and the other concerns a different real-rootedness conjecture. [Repository 1](https://github.com/aliromman/math/issues?q=hypersimplex), [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/issues?q=hypersimplex), [FlareZ123/sniper](https://github.com/FlareZ123/sniper/issues?q=hypersimplex), [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/issues?q=hypersimplex), [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/issues?q=hypersimplex) and [Question 5.5 entry](https://github.com/the-omega-institute/trureturing/issues/25135). |

The audit covers public, discoverable material as of the search date. Two recursive GitHub file listings were truncated, for the second and fourth repositories. Their issue and pull-request searches were available separately.
