# Fixed-column hooks and marked parts

## Statement

The source is *Fixed Hooks in Arbitrary Columns of Partitions*, **INTEGERS 25 (2025), A28, §5, Conjecture 1, p. 13**, published March 26, 2025. Its displayed assertion asks for positivity of the following formal series for every $k\ge m\ge2$. The parameter $n$ below denotes the coefficient degree. [Journal PDF](https://math.colgate.edu/~integers/z28/z28.pdf#page=13) · [Publication record](https://doi.org/10.5281/zenodo.15091075)

$$
D_{m,k}(q)=
\frac{q^{m-1}}{(1-q^{m-1})(q;q)_\infty}
-
\frac{q^{m+k-1}}{(q^k;q)_\infty}
\sum_{\ell=1}^k
\frac{q^{(m-1)(k-\ell)}(q^m;q)_{\ell-1}}
     {(q;q)_{\ell-1}(q;q)_{k-\ell}} .
$$

Here $(a;q)_j=\prod_{r=0}^{j-1}(1-aq^r)$. Infinite products are interpreted coefficient by coefficient. The first summand counts all occurrences of the part $m-1$, and the second counts all hooks of size $k$ in column $m$, both at the same degree. The latter identification is Theorem 4 of the source. The proof below establishes positivity directly for the displayed products. [Theorem 4](https://math.colgate.edu/~integers/z28/z28.pdf#page=3)

## Formal-series proof

Write $s=m-1$, $h=k-1$, $x=q^s$, and $P=1/(q;q)_\infty$. For $0\le i\le h$, let

$$
G_{h,i}=\frac{(q;q)_h}{(q;q)_i(q;q)_{h-i}} .
$$

These are polynomials with nonnegative coefficients. With entries outside $0\le i\le h$ set to zero, they satisfy $G_{0,0}=1$ and $G_{h+1,i}=q^iG_{h,i}+G_{h,i-1}$. Clearing the finite denominators verifies the recurrence using $q^i(1-q^{h+1-i})+(1-q^i)=1-q^{h+1}$.

The finite identity underlying the proof is

$$
\sum_{i=0}^h G_{h,i}x^{h-i}(x;q)_i=1.
$$

For $h=0$ the only term is 1. To pass to $h+1$, insert the recurrence and pair the contribution from $G_{h,i}$ at adjacent indices. The two multipliers of $G_{h,i}x^{h-i}(x;q)_i$ are $xq^i$ and $1-xq^i$. Their sum is 1, proving the identity by induction.

Set

$$
S=\sum_{i=0}^hG_{h,i}x^{h-i}(qx;q)_i,\qquad
T=\sum_{i=0}^hG_{h,i}x^{h-i}q^i(x;q)_i.
$$

The identity $(1-x)(qx;q)_i=(1-xq^i)(x;q)_i$ gives $(1-x)S=1-xT$. In the published formula substitute $i=\ell-1$. Since $(q^k;q)_\infty^{-1}=P(q;q)_h$, the second summand becomes $xq^kPS$. Consequently

$$
\boxed{D_{m,k}(q)=\frac{x}{1-x}
    \left((1-q^k)P+q^k x\,PT\right).}
$$

Each term of $PT$ has nonnegative coefficients. Indeed, $P(q^s;q)_i$ counts partitions omitting the sizes $s,s+1,\ldots,s+i-1$. The other factors are a monomial and $G_{h,i}$. The series $(1-q^k)P$ counts partitions omitting $k$. Since $k\ge2$, it contains the all-ones partition in every positive degree and the empty partition in degree zero. Thus the bracket has a positive coefficient in every degree. Multiplication by $x/(1-x)=q^s+q^{2s}+\cdots$ gives zero coefficients for $n<s$ and strictly positive coefficients for all $n\ge s$. This proves the exact displayed conjecture and determines its support.

## Exact stabilization after shifting the hook term

Theorem 5 of the article considers the coefficientwise limit as $k$ grows after removing $q^k$ from the hook term. The same finite identity yields an exact bound for each $k$. Let $M_s(n)$ count parts of size $s$ and $H_{m,k}(n)$ count column-$m$ hooks of size $k$. Then

$$
M_s(n)-H_{m,k}(n+k)
\begin{cases}
=0,& n<2s+h,\\
>0,& n\ge 2s+h,
\end{cases}
\qquad 2s+h=2m+k-3.
$$

Removing $q^k$ from the normalized hook series $xq^kPS$ gives $xPS$. Subtracting this from $xP/(1-x)$ leaves $x^2 PT/(1-x)$. Every term of $T$ contains the power $q^{s(h-i)+i}$, and $s(h-i)+i=h+(s-1)(h-i)$. After taking out $q^{2s+h}$, the remaining series is

$$
\sum_{i=0}^h q^{(s-1)(h-i)}G_{h,i}\,
\frac{P(q^s;q)_i}{1-q^s}.
$$

Every term has nonnegative coefficients. At $i=h$, the monomial and the polynomial $G_{h,h}$ both equal 1. In this term the denominator restores the allowed part size $s$, so the only excluded sizes are $s+1,\ldots,s+h-1$. The all-ones partition therefore contributes in every degree. This proves the stated threshold. [Published stabilization theorem](https://math.colgate.edu/~integers/z28/z28.pdf#page=3)

## Formalization and independent checks

`difference m k` and `hookSeries m k` are literal integer power series. The finite inverse factors are products of the series for unrestricted multiplicities of individual part sizes. The infinite inverse factors are formal generating functions of partitions with the corresponding allowed parts. The formalization uses Mathlib's product theorem for restricted partitions to identify those generating functions and proves cancellation of each geometric factor in the kernel.

`verify.py` computes the two printed series independently by truncated integer multiplication and division by $1-q^d$. A second calculation enumerates every partition through degree 32, counts parts with multiplicity, and counts a cell's hook as one plus the number of cells to its right and below it. The program compares both counts to the corresponding product coefficients. It also checks a same-size row-splitting injection on these diagrams. Run `python3 -B verify.py` from the directory containing the script.

## Priority search

All entries below were checked on **December 1, 2026**. The search found the source, related hook identities, and other solved conjectures. It found no earlier public proof or counterexample to this exact conjecture. This is a dated search result. An unindexed manuscript or a result under different terminology could escape these searches.

| Source | Search and result |
|---|---|
| Published article and arXiv | Compared the two versions. The 2024 preprint gives the hook series in Theorem 1.5. The final 2025 journal version adds the numbered conjecture in §5. An exact-title arXiv API query returned the source preprint. Searches also used the title with “positivity”, “counterexample”, “column hooks”, and the arXiv identifier. [Preprint](https://arxiv.org/abs/2406.08609) · [Preprint §5](https://arxiv.org/html/2406.08609v1#S5) · [Title query](https://export.arxiv.org/api/query?search_query=ti%3A%22fixed%20hooks%20in%20arbitrary%20columns%22) · [Published §5](https://math.colgate.edu/~integers/z28/z28.pdf#page=13) |
| DOI and deposit indexes | The title query returned one Zenodo record, the journal article. DataCite returned three DOI records for the article, its concept record, and the arXiv version. The author-and-subject searches also covered deposits referring to fixed hooks and positivity. [Zenodo title query](https://zenodo.org/api/records?q=metadata.title%3A%22Fixed%20hooks%20in%20arbitrary%20columns%22) · [DataCite title query](https://api.datacite.org/dois?query=titles.title%3A%22Fixed%20hooks%20in%20arbitrary%20columns%22) |
| MathOverflow and citation index | The arXiv identifier returned zero MathOverflow questions. Broader searches for “arbitrary columns hooks” and “fixed-column hook” returned discussions on tableaux, characters, diagrams and other hook formulas. The indexed preprint had zero citing works in OpenAlex. [MathOverflow identifier query](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=2406.08609) · [Broader query](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=fixed-column%20hook) · [OpenAlex record](https://openalex.org/W4399695118) |
| Project contents and excluded repository | Searched the project contents index for the paper, identifier, author and column-hook terminology. Searched the excluded repository's issue tracker and file tree. No entry for this conjecture appeared. [Excluded repository](https://github.com/1337isnot1337/solved-conjectures) · [Identifier query](https://github.com/1337isnot1337/solved-conjectures/issues?q=2406.08609) |
| Four further proof repositories | Each issue tracker returned zero matches for the exact arXiv identifier. Searched issue titles and main or default branch filenames using the author, DOI, title and fixed-column variants. Also checked the development and main branches of the fourth repository. The broader issue hits concerned other problems. [Repository 1](https://github.com/aliromman/math/issues?q=2406.08609) · [Repository 2](https://github.com/lefttosolve2/open-math-agents/issues?q=2406.08609) · [Repository 3](https://github.com/FlareZ123/sniper/issues?q=2406.08609) · [Repository 4](https://github.com/the-omega-institute/trureturing/issues?q=2406.08609) |
| Earlier hook identities | Examined the joint distribution of arm, leg and coarm and its bijective proof. They prove a symmetry of pointed partitions. The published fixed-column difference compares counts with marked parts of the preceding size. [Joint symmetry](https://doi.org/10.1016/j.disc.2009.05.012) · [Involution](https://doi.org/10.1016/j.disc.2010.01.011) |
| Specialist search across the four requested areas | Reviewed 2024–2026 partition hook biases and partition statistics, distinct covering systems and complementary sequences, zero-sum constants, restricted sumsets and disjoint rulers. [Journal of Number Theory](https://doi.org/10.1016/j.jnt.2024.05.001) · [Partition-statistics article](https://doi.org/10.1007/s11139-025-01185-5) · [Covering systems](https://arxiv.org/abs/2605.18644) · [Complementary sieve](https://doi.org/10.1080/00150517.2026.2691762) · [Acta Arithmetica](https://doi.org/10.4064/aa240825-15-11) · [Restricted sumsets](https://arxiv.org/abs/2503.09121) · [Disjoint rulers](https://arxiv.org/abs/2409.14409) |
| Rejected candidates | The covering-system density question had an explicit earlier counterexample in one of the named repositories. Two proposed discrepancy bounds for complementary sequences were already resolved in an October 2026 deposit. [Covering-system counterexample](https://github.com/the-omega-institute/trureturing/issues/28076) · [Discrepancy results](https://doi.org/10.5281/zenodo.23406165) |

## Verification record

Lean v4.37.0-rc1 checked the complete module on December 1, 2026. The specified single-module invocation exited 0 in **2.288 seconds** of wall time using the existing Mathlib cache. The complete compiler output was

```text
'ColumnHooks.conjecture_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColumnHooks.coefficient_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColumnHooks.shifted_support' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent Python verifier exited **0**. Its output was

```text
Enumerated 43,820 partitions through n = 32.
Verified 449,538 marked-hook images with no collisions.
Checked 442,320 coefficient differences for 0 <= n <= 96, 2 <= m <= k <= 96.
Every difference was zero for n < m - 1 and positive for n >= m - 1.
Verified the shifted difference and its exact threshold n = 2*m + k - 3 in 147,440 cases.
```
