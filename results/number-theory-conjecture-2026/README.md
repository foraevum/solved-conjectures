# Positivity for fixed-column partition hooks

**Conjecture 1 is true.** Fix integers $k\ge m\ge2$. Across all partitions of $n$, let $M_{m-1}(n)$ count parts of size $m-1$, with multiplicity, and let $H_{m,k}(n)$ count cells in column $m$ whose hook length is $k$. Then

$$
M_{m-1}(n)-H_{m,k}(n)
\begin{cases}
=0,&0\le n<m-1,\\
>0,&n\ge m-1.
\end{cases}
$$

This is the coefficient of the formal series printed in *Fixed Hooks in Arbitrary Columns of Partitions*, **INTEGERS 25 (2025), article A28, §5, Conjecture 1, p. 13**. Theorem 4 on p. 3 gives the hook interpretation. [Published conjecture](https://math.colgate.edu/~integers/z28/z28.pdf#page=13) · [Version of record](https://doi.org/10.5281/zenodo.15091075)

| Item | What it establishes |
|---|---|
| `ColumnHooks.conjecture_one` | Every coefficient of the published difference is nonnegative. |
| `ColumnHooks.coefficient_support` | The exact zero range and strict positivity in every degree thereafter. |
| `ColumnHooks.shifted_support` | The sharper comparison with hooks in partitions of $n+k$, including its exact threshold $2m+k-3$. |
| `PROOF.md` | The formal-series argument, source and priority audit, and kernel axiom output. |
| `verify.py` | Independent exact-product and diagram counts using the Python standard library. |

The proof works in integer formal power series. After one finite sum identity, its remaining factors count restricted partitions. A partition made entirely of ones supplies the strict inequality in every degree beginning at $m-1$.
