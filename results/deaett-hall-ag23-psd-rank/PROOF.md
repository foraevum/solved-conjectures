# Minimum positive semidefinite rank of the affine plane incidence graph

Label the nine points of the affine plane over the field with three elements by $3a+b$, where $a,b$ are the two coordinates in $\{0,1,2\}$. A line consists of three distinct points whose coordinatewise sum is zero modulo three. Each pair determines its third point uniquely. There are twelve lines and 36 incidences. Order the lines lexicographically and follow them with the points in numerical order.

## Attaining rank 15

Let the rows of $U$ be the following nine vectors in point order.

```
(-1, 1,-1)   ( 2, 1, 2)   ( 0, 1, 0)
( 1,-1, 0)   ( 0,-1, 2)   ( 2, 1,-2)
( 0, 1, 2)   (-2,-1, 0)   ( 2,-1,-2)
```

Put $H=UU^T$. For line $i<j<k$ set $d=-H_{ij}H_{ik}/H_{jk}$. The twelve values, in line order, are

```
3, 2, 1, 1/5, 1/3, 15, 5/3, 1, 1/3, 1/7, 1/5, 5/3
```

Let $D$ be their diagonal matrix. Each row of the incidence block $C$ has entries $d,-H_{ij},-H_{ik}$ on its line and zero elsewhere. Every off-diagonal entry of $C^TD^{-1}C$ cancels the corresponding entry of $H$, since a pair lies on exactly one line. Thus $P=C^TD^{-1}C+H$ is diagonal. In block notation the lab certificate is

$$
M=\begin{pmatrix}D&C\\ C^T&P\end{pmatrix}
=T^T\operatorname{diag}(D,I_3)T,
\qquad T=\begin{pmatrix}I_{12}&D^{-1}C\\0&U^T\end{pmatrix}.
$$

The middle factor is positive definite. The twelve line columns are independent, and the residuals of points 0, 1, and 3 have determinant of absolute value 3. Thus $T$ and $M$ both have rank 15. The off-diagonal nonzero entries are precisely the incidences. The same witness works over the real and complex numbers.

## Why the prescribed rational Euclidean factor is impossible

Take the principal submatrix on the twelve lines and points 0, 1, and 3. Its determinant is $(10/63)3^2=10/7$, by the displayed decomposition. In a rational Euclidean factorization with fifteen rows, the same determinant would be the square of the corresponding square column minor. The reduced numerator of $10/7$ is 10, which is not an integer square. This excludes the requested factor for this particular matrix. Over the reals, $\operatorname{diag}(\sqrt D,I_3)T$ supplies one.

The Lean proof uses the same square obstruction after changing coordinates. Its explicit rational right inverse $S$ of $T$ gives $S^TMS=\operatorname{diag}(D,I_3)$, whose determinant is $10/63$. If $M=B^TB$, the determinant would equal $\det(BS)^2$. The two determinant values differ by the square $3^2$.

The second witness supplied in the module and verifier gives a rational matrix $B$ with 15 rows and 21 columns explicitly. Its product $B^TB$ has the same incidence graph and rank. All entries of $B$, its rank, and the off-diagonal support of the product can be checked with rational arithmetic alone.

## Excluding dimensions below 15

For a faithful complex Gram representation in at most fourteen dimensions, append zero coordinates to reach fourteen. The twelve line vectors are pairwise orthogonal and all are nonzero. Use their normalized directions as the first twelve coordinate axes. Write $u_i\in\mathbb C^2$ for the remaining coordinates of point $i$.

On a line $L$, restrict each of its three point vectors to the coordinate for $L$ and the two residual coordinates. The restricted vectors are pairwise orthogonal, since the line is the only line coordinate shared by each pair. Their first coordinates are nonzero. The residual components are nonzero as well, since a zero residual would prevent orthogonality with either other restricted vector. Divide each restricted vector by its norm. The resulting columns form a unitary three-by-three matrix. Its bottom two rows give

$$
\sum_{i\in L} w_{L,i}u_i u_i^*=I_2,\qquad w_{L,i}>0.
$$

For each point $i$, evaluation $S\mapsto u_i^*Su_i$ on the real space of traceless Hermitian two-by-two matrices is a nonzero linear functional. Indeed, $u_i u_i^*$ has rank one and its traceless part is nonzero. A finite union of proper real hyperplanes cannot fill that space, so choose $S$ for which all nine evaluations are nonzero. Their signs define two colors. Taking the trace of $S$ times the identity above shows that both colors appear on each line. Each such line contains exactly two differently colored pairs. The twelve lines would then contain 24 different such pairs, but a split of nine points into two classes has at most $4\cdot5=20$. This contradiction proves the lower bound over the complex numbers, hence also over the reals. [Theorem 4.4 and Question 5.3](https://arxiv.org/pdf/1708.07741)

Over the reals the coloring admits a shorter construction. Flip each point vector, if necessary, so its first residual coordinate is nonnegative. Color by the sign of its second residual coordinate, grouping zero with the nonnegative values. Some line is monochromatic. Every residual dot product of two points on that line is nonnegative. Orthogonality forces every pair of their three nonzero line-coordinate entries to have negative product. Three real numbers cannot have this property.
