# Proof of the additional-degree family

Write $T_r=r(r+1)/2$. Let $D(n)$ be the number of conjugacy classes of $S_n$ on which every irreducible complex character is nonzero.

**Theorem.** If $n=s^2+1=T_r+4$ with $s\ge2$ and $r\ge4$, then $D(n)=1$ and $n$ lies outside Duro's Corollary 4.16. Infinitely many distinct $n$ satisfy these equalities. This settles the infinitude part of Duro's Question 4.17. [Duro, §4](https://link.springer.com/article/10.1007/s11139-025-01311-3)

## Reducing the possible columns

Duro's Proposition 4.15 restricts a zero-free cycle type to $3^a 2^b 1^c$ with $b$ even. It also forces $a=0$ when $3n+1$ is represented by $x^2+xy+y^2$. Here $x=s-2$ and $y=s+2$ give $x^2+xy+y^2=3s^2+4=3n+1$. Thus only an even number of transpositions and fixed points can occur. [Duro, Proposition 4.15](https://link.springer.com/article/10.1007/s11139-025-01311-3)

The staircase $(r,r-1,\ldots,1)$ is a 2-core of size $n-4$. The core bound says that a $t$-core of size $n-tw$ forces a character zero on each class containing more than $w$ cycles of length $t$. Taking $t=w=2$ yields $b\le2$. Since $b$ is even, the sole remaining nonidentity candidate is a double transposition. [Defant, Hariharan, Lau and Ono, Lemmas 2.1 and 4.1](https://arxiv.org/html/2608.27718v1)

## A hook that vanishes on the double transposition

Put $N=n-1$. A double transposition acting on the natural permutation representation has two eigenvectors with eigenvalue $-1$. Removing the trivial summand leaves the standard representation $V$ with two negative and $N-2$ positive eigenvalues. Its $k$th exterior power is the irreducible hook representation $(n-k,1^k)$. [Marin, §1](https://www.lamfa.u-picardie.fr/marin/arts/HOOKSbig.pdf)

The exterior basis has $\binom Nk$ vectors. Exactly $2\binom{N-2}{k-1}$ of them select one negative eigenvector and $k-1$ positive ones. The trace therefore equals

$$
\binom Nk-4\binom{N-2}{k-1}
=\binom Nk\frac{(N-2k)^2-N}{N(N-1)}.
$$

Take $k=\binom{s}{2}$. Then $0<k<N$, and $N-2k=s$. The numerator vanishes because $N=s^2$. This eliminates the double transposition. The identity column consists of positive dimensions, so $D(n)=1$.

## Producing infinitely many degrees

Start from $(u,s)=(25,9)$, which satisfies $u^2-8s^2=-23$. The substitution $(u,s)\mapsto(3u+8s,u+3s)$ preserves the quadratic form by expansion. It preserves positivity and oddness of $u$, and increases both coordinates strictly. For $r=(u-1)/2$ the equation gives $r(r+1)+6=2s^2$, so $s^2+1=T_r+4$. All iterates have $r\ge12$.

Duro's sufficient family requires $n$ or $n-2$ to be triangular. Because $T_{r+1}-T_r=r+1>4$, both $n-2=T_r+2$ and $n=T_r+4$ lie strictly between consecutive triangular numbers. The strictly increasing values $n=s^2+1$ are therefore infinitely many additional degrees. [Duro, Theorem 4.12 and Corollaries 4.13 and 4.16](https://link.springer.com/article/10.1007/s11139-025-01311-3)

## Formal statement

The Lean function `parameters` stores $(r,s)$ directly. Its recurrence is $(r,s)\mapsto(3r+4s+1,2r+3s+1)$, which is the substitution above with $u=2r+1$. Theorem `square_hook_zero` proves the integer binomial identity for every $s\ge2$. Theorem `witness_of_shape` supplies the four arithmetic properties for all parameters in the stated family. Theorems `degree_strictMono`, `degree_witness`, and `infinitely_many_degrees` establish strict growth, the witnesses at every index, and infinitude. The character-theoretic identifications in the first two sections are mathematical inputs to the written deduction. [Lean source](../../lean/SolvedConjectures/LewisHurwitzF4.lean)
