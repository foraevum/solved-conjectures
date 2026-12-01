# Proof of the counterexample

Conjecture 1 prescribes a positive multiplicity vector and a naturally labeled divisibility poset with at least one strict relation. It asserts uniqueness of a reflexive IDP simplex with these data. We fix the four-label poset whose strict relations are $(1,3),(1,4),(2,4)$. [Published statement, *The Integer Decomposition Property and Weighted Projective Space Simplices*, Integers 24 (2024), A60, p. 10](https://math.colgate.edu/~integers/y60/y60.pdf#page=10)

## Geometry and the integer height test

For positive integer weights $q=(q_1,\ldots,q_n)$, take $P=\operatorname{conv}(-q,e_1,\ldots,e_n)$ in the standard lattice. The matrix of edges from $-q$ is $I+q\mathbf 1^T$, with determinant $V=1+\sum_i q_i$. Thus $P$ is full dimensional with normalized volume $V$. The origin has positive barycentric coordinates $(1,q_1,\ldots,q_n)/V$. The facets opposite $-q$ and $e_i$ have respective outer normals $\mathbf 1$ and $\mathbf 1-(V/q_i)e_i$, scaled to have value one on the facet. Substitution gives a strict inequality at the omitted vertex. The normals are the polar vertices, so $P$ is reflexive whenever all $q_i$ divide $V$.

Lift each vertex $v$ to $(v,1)$. Any lattice point $(x,k)$ in their cone has unique nonnegative coefficients. Subtracting their integer parts times the lifted vertices leaves a lattice point in the half-open fundamental parallelepiped (the box), where each coefficient is in $[0,1)$. Before or after reduction, the coefficient at $(-q,1)$ is $(k-\sum_i x_i)/V$. In the box it therefore has the form $b/V$, $0\le b<V$. Integrality of each spatial coordinate now forces the entire row of barycentric numerators to be

$$
R(b)=(b,\ bq_1\bmod V,\ldots,bq_n\bmod V).
$$

Conversely each row divided by $V$ gives a box lattice point. Its spatial coordinate $i$ is $-\lfloor bq_i/V\rfloor$, and its last coordinate, or height, is

$$
h(b)=\frac{\sum_j R(b)_j}{V}=b-\sum_i \left\lfloor\frac{bq_i}{V}\right\rfloor.
$$

IDP means that for every positive integer $k$, every lattice point of $kP$ is a sum of $k$ lattice points of $P$. Equivalently, all cone lattice points split into height-one lattice points. The box reduction shows that it suffices to split every box point. Conversely, each summand of a box point lies in the box since all coefficients are nonnegative and their sum in each coordinate is less than one.

Here is the resulting arithmetic test. Choose indices $u_1,\ldots,u_l$ of height one with $\sum u_i=b$. In each coordinate, adding their residues gives the target residue plus a nonnegative multiple of $V$. Hence $\sum h(u_i)-h(b)$ counts the total number of carries across the coordinates, with multiplicity. Exactly when $l=h(b)$ the rows add coordinatewise to $R(b)$. Every geometric decomposition gives such indices by its first barycentric coordinate. The empty sum handles $b=0$.

## The three four-dimensional simplices

All four weights in each row are distinct with multiplicity one. Checking the six increasing pairs in each support gives precisely the three strict relations above.

| $q$ | $V$ | $(V/q_i)_i$ | Counts by box height $0,1,2,3,4$ |
| --- | ---: | --- | --- |
| $(2,9,24,36)$ | 72 | $(36,8,3,2)$ | $(1,16,38,16,1)$ |
| $(5,9,30,45)$ | 90 | $(18,10,3,2)$ | $(1,19,50,19,1)$ |
| $(4,15,40,60)$ | 120 | $(30,8,3,2)$ | $(1,26,66,26,1)$ |

For each row, [verify.py](verify.py) computes $R(b)$ for every $0\le b<V$. Starting with index zero it visits positive indices in order. It accepts $b$ when some height-one index $u\le b$ has $R(u)+R(b-u)=R(b)$ with $b-u$ already generated. All 282 indices pass. Induction on $b$ therefore proves IDP. The vectors in the last column are also the $h^*$-vectors, since the box reduction gives a unique box remainder and an arbitrary nonnegative integer coefficient at each lifted vertex. Thus the lattice-point generating series is $\sum_b z^{h(b)}/(1-z)^{n+1}$.

The volume column distinguishes all three simplices up to affine unimodular equivalence. This contradicts uniqueness for the specified multiplicity vector and non-antichain.

## The same four-label poset in every dimension at least four

Fix $a\ge1$ and $s\in\{2,4\}$. Put $t=1+as$ and take $a$ copies of $s$ followed by $3t,8t,12t$. The support is increasing and the multiplicities are $(a,1,1,1)$. Since $t\equiv1\pmod s$, $s$ divides $8t$ and $12t$ and does not divide $3t$. Of the last three labels only $3t$ divides $12t$. This gives the same four-label poset. Each weight divides $V=24t$, proving reflexivity. At each fixed $a$, the volumes $24(1+2a)$ and $24(1+4a)$ are distinct.

Write $D_a=V/s=24a+24/s$ and $g(b)=b-\lfloor b/8\rfloor-\lfloor b/3\rfloor-\lfloor b/2\rfloor$. Then

$$
h_a(b)=g(b)-a\lfloor b/D_a\rfloor,\qquad g(b+24)=g(b)+1.
$$

Every $0\le b<sD_a$ has a unique expression $b=jD_a+24k+w$, with $0\le j<s$, $0\le w<24$ and $0\le24k+w<D_a$. Since $D_a-D_1=24(a-1)$ and $w<D_1$, the period identity gives

$$
h_a(b)=g(jD_1+w)+j(a-1)+k-aj=h_1(jD_1+w)+k.
$$

Take a base decomposition of $jD_1+w$ and write its height-one indices as $iD_1+r$, $0\le r<D_1$. The first coordinate implies that these indices sum to $jD_1+w$. The barycentric coefficient for weight $s$ is $r/D_1$ for each summand and $w/D_1$ for the target. It adds exactly in a box decomposition. Thus $\sum r=w$, $\sum i=j$, and every $r<24$. The verifier checks these identities for all $2\cdot24+4\cdot24=144$ choices of $(s,j,w)$ using the decompositions of the volume-72 and volume-120 base cases.

Replace each index by $iD_a+r$. Its height is still one by the displayed identity with $k=0$. Append $k$ copies of index 24, which has height one since $24<D_a$ and $g(24)=1$. The new indices sum to $b$ and the number of summands is $h_1(jD_1+w)+k=h_a(b)$. The arithmetic test proves IDP for every $a$. The dimension is $a+3$, giving two inequivalent realizations in every dimension claimed.

## An alternative lift preserving three realizations

For any reflexive IDP example above, append $m\ge1$ copies of its volume $V$. The new volume is $(m+1)V$, divisible by every old and new weight, and $V$ is a distinct greatest support label. Write $b'=(m+1)b+t$, $0\le t\le m$, $0\le b<V$. For each old weight set $d=V/q_i$. Then $\lfloor(b+t/(m+1))/d\rfloor=\lfloor b/d\rfloor$ by integer division of $b$ by $d$. Each appended weight gives floor $b$. Consequently the new box height is $h'(b')=h(b)+t$.

Scale the indices of an old decomposition by $m+1$ and append $t$ copies of index one. Each index has new height one, their sum is $b'$, and their count is $h'(b')$. This proves IDP. The new height distribution gives $h'^*(z)=(1+z+\cdots+z^m)h^*(z)$. Applying this to the three base rows gives a common five-label poset and multiplicities $(1,1,1,1,m)$ with three different volumes in dimension $4+m$.

The [Lean formalization](../../lean/SolvedConjectures/BraunSolus2024.lean) names the carry-free decomposition theorem `box_decomposition`, the passage to lattice IDP `idp_of_box`, and the two transport lemmas `family_idp` and `appendVolume_idp`. The final polynomial factorization above follows in the text by summing the heights in `appendVolume_height`.
