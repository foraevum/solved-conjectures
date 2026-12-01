# Proof of the boundary values

Write $p_k(n)$ for the number of partitions of $n$ into positive parts indivisible by $k$. Define

$$
\Delta_k(n)=p_k(n)^2-p_k(n-1)p_k(n+1).
$$

Every part of a partition of $n$ has size at most $n$. Consequently $p_k(n)=p(n)$ whenever $k>n$, where $p(n)$ denotes the unrestricted count. In particular, all four degrees from 24 through 27 stabilize for $k\ge28$.

## Counting by the largest admissible part

Let $B_k(r,n)$ count partitions of $n$ whose parts are at most $r$ and indivisible by $k$. We have $B_k(0,0)=1$ and $B_k(0,n)=0$ for $n>0$. For $r\ge1$, partitions omitting $r$ contribute $B_k(r-1,n)$. If $k\nmid r$ and $r\le n$, removing one copy of $r$ gives a bijection from the remaining partitions to those counted by $B_k(r,n-r)$. Its inverse adjoins a single $r$. Thus

$$
B_k(r,n)=B_k(r-1,n)+
\begin{cases}
 B_k(r,n-r), & r\le n\text{ and }k\nmid r,\\
 0, & \text{otherwise}.
\end{cases}
$$

The desired count is $B_k(n,n)$. Lean proves this recurrence for finite sets of mathlib partitions. A table gives candidate counts for all part bounds and degrees from 0 through 30. For each modulus from 26 through 29, Lean checks the base row and every recurrence entry in the kernel, then proves by induction that all 961 entries equal the partition counts. The Python verifier checks the counts by enumerating nonincreasing tuples and independently multiplying the truncated geometric factors.

| $k$ | $p_k(24)$ | $p_k(25)$ | $p_k(26)$ | $p_k(27)$ |
| --- | ---: | ---: | ---: | ---: |
| $26$ | 1575 | 1958 | 2435 | 3009 |
| $27$ | 1575 | 1958 | 2436 | 3009 |
| $k\ge28$ | 1575 | 1958 | 2436 | 3010 |

For $k=26$, the excluded partition at degree $26$ is $(26)$, and the one at degree $27$ is $(26,1)$. For $k=27$, the first exclusion is $(27)$. These account for the unit corrections in the table.

## Determinants

At center $25$, the stable value is $1958^2-1575\cdot2436=-2936$ for every $k\ge27$. At $k=26$ the last factor drops by one, so the determinant increases to $-2936+1575=-1361$.

At center $26$, the stable value is $2436^2-1958\cdot3010=40516$ for every $k\ge28$. At $k=27$ the degree-27 count drops by one, giving $40516+1958=42474$. At $k=26$ the center count drops as well, giving $2435^2-1958\cdot3009=37603$.

Any starting index $N$ for which $\Delta_k(n)\ge0$ at every $n\ge N$ must exceed 25 whenever $k\ge26$. The positive value at 26 verifies the next individual index. Modulus 29 illustrates the distinction. Its counts in degrees 28, 29 and 30 are $3718,4564,5603$. Thus $\Delta_{29}(29)=4564^2-3718\cdot5603=-1858$, even though $\Delta_{29}(26)>0$. Proving $N_k=26$ in the published range $k\ge30$ also requires nonnegativity for every $n\ge27$. [Heim and Neuhauser, §4](https://doi.org/10.1007/s40993-025-00684-0)
