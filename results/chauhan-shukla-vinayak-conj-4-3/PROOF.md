# The cut complex of a squared cycle

Let $k\ge4$ and $n\ge2k+3$. Two vertices of the cyclically ordered set $V=\mathbb Z/n$ are adjacent when they differ by $\pm1$ or $\pm2$. The facets of $\Delta$ are precisely the complements of disconnected induced $k$-vertex subgraphs. At least one such subgraph exists. For example, take $0,1,\ldots,k-2$ together with $k+1$. Thus $\Delta$ is pure of dimension $d=n-k-1$. [Conjecture 4.3](https://arxiv.org/html/2406.01979v2#S4)

## The upper faces of the dual

Write $K=\{S\subseteq V:V\setminus S\notin\Delta\}$. A set belongs to $K$ exactly when each of its $k$-subsets is connected. This includes all sets of size less than $k$.

A cyclic gap is the clockwise distance in unit steps between two successive occupied vertices. Two gaps of length at least three separate the occupied vertices into blocks with no edges between them. With at most one such gap the other gaps give a spanning path. A connected $k$-set has a unique long gap since $n>2k$. After this gap, record the starting vertex and a word of $k-1$ internal gaps in $\{1,2\}$. Every such code occurs, and the exterior gap is at least $n-2(k-1)\ge5$. There are $n2^{k-1}$ upper faces of size $k$.

A dual face of size $k+1$ is connected since its connected $k$-subsets overlap. Its long gap exists since $n>2(k+1)$. An internal gap of length two meets an interior vertex of the ordered block. Deleting that vertex merges the gap with another internal gap to produce a second long gap. Thus all internal gaps equal one. Conversely, deleting one vertex from a consecutive $(k+1)$-interval leaves a connected $k$-set. This gives exactly $n$ faces. An interval together with one outside point has a $(k+1)$-subset obtained by deleting an interior point of the interval. The resulting internal hole and an exterior hole prevent it from being an interval. This excludes every face of size at least $k+2$.

## An elementary collapse sequence

First remove each $(k+1)$-interval with the $k$-face obtained by deleting its second vertex. The unique long exterior gap of the latter determines the endpoints and hence its unique upper coface.

In a remaining word, deleting an interior vertex between two gaps merges them. If the resulting gap has length three or four, a connected $k$-completion must fill it. Inserting into the exterior gap, whose length is at least five, would leave a gap of at least three there as well. A merged four admits only the split $2+2$. A merged three admits the two splits $1+2$ and $2+1$.

1. For words with two or more twos, order by the sum of the vertex positions measured from the starting vertex. If an adjacent pair of twos exists, merge the leftmost such pair. Otherwise take the first two and the one immediately following it. The alternative split replaces $2,1$ by $1,2$. It moves just the middle vertex one position to the left, so its sum is smaller and that completion has already been removed.
2. For a word with one two, count its position from the start. The first position was removed with an upper interval. In increasing order of the remaining positions, merge the two with its preceding one. The alternate completion has already been removed.
3. For the all-ones word delete an interior vertex. The punctured interval has just one consecutive $k$-set completion, since the unique exterior gap fixes its endpoints.

Each indicated lower face has exactly one remaining upper coface and has codimension one. These are elementary collapses. The residual dual $K'$ has dimension at most $k-2$.

## From connectivity to the homotopy type

Complementation reverses inclusion and turns removal of a free pair in the dual into attachment of the complementary free pair in the primal. An elementary expansion preserves the homotopy type. Hence $\Delta\simeq(K')^*$. A set of at most $d+1$ vertices has a complement of size at least $k$, so $(K')^*$ contains the entire $d$-skeleton of the simplex. This skeleton is $(d-1)$-connected by cellular approximation in the simplex. Attaching cells of dimension at least $d+1$ preserves this connectivity.

The original $d$-dimensional complex therefore has reduced integral homology concentrated in degree $d$. Its top homology is free of finite rank $B$, since it is a subgroup of its top chain group. Here $d\ge2$. Represent a basis by maps of $d$-spheres using the Hurewicz isomorphism. Their wedge maps to $\Delta$ by an integral homology isomorphism between simply connected CW complexes, hence by a homotopy equivalence. The case of rank zero gives a point. [Algebraic topology, Chapters 2 and 4](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html)

## Count the spheres

Complementary faces give $\widetilde\chi(\Delta)=(-1)^{n-3}\widetilde\chi(K)$. The levels of $K$ below size $k$ contribute $(-1)^k\binom{n-1}{k-1}$ by the alternating partial binomial sum. The remaining levels contribute $(-1)^{k-1}n2^{k-1}+(-1)^k n$. Since $\widetilde\chi(\Delta)=(-1)^d B$, the answer is

$$B=\binom{n-1}{k-1}-n(2^{k-1}-1).$$


## The geometric model used in Lean

Lean constructs the equivalence by an explicit second sequence of free pairs. If $r$ is a marked $(k-1)$-set remaining from the dual collapses, $V\setminus r$ is an extra $(d+1)$-simplex. Find a vertex $x\notin r$ so that $r\cup\{x\}$ contains the apex $0$ and every other marked ridge inside it has already been removed. In the expanded primal, $V\setminus(r\cup\{x\})$ is then a free $d$-face. It avoids $0$, so removing the pair preserves the entire cone on the $(d-1)$-skeleton with apex $0$.

For a marked word with exterior gap at least ten, one can add a vertex at distance at least five from every vertex of the ridge. Every vertex in a marked ridge has another vertex within four steps. An alternative marked ridge inside the extension would therefore have to omit the new vertex, forcing equality. For words of length at least twelve with a shorter exterior gap, the word must contain adjacent twos. The marking rule chooses the first such pair. Add the vertex three steps beyond the last occupied vertex. The clockwise gaps force any competing marked ridge to omit the old last vertex. The gaps of the resulting replacement cannot match the marked first pair. These arguments give private extensions for all $n\ge2k+8$ and for all $k\ge13$ in the entire conjectured range.

For the bounded remainder, there are 45 pairs with $4\le k\le12$ and $2k+3\le n\le2k+7$. Rotation transports a private extension from a rooted word to its entire orbit. Each ordinary certificate stores a pivot and a proposed extension for each binary gap word. The checker reconstructs the actual marked vertex set, checks that its mask occurs in the rooted dictionary, and tests alternatives obtained by adding the proposed vertex and deleting one old vertex. An alternative of the same cardinality must have this form. A marked alternative would hit the dictionary under some rotation. Thus a negative lookup at every rotation certifies its absence. Words with exterior gap at least ten use the preceding geometric argument for their private extension.

The exceptional pair $(n,k)=(13,5)$ uses ranks on the actual vertex sets. Its three rounds remove 92, 92, and 11 ridges. For each marked ridge the checker tests that the extension contains vertex zero and that its other marked subridges have smaller rank. After all extra simplices have been peeled, the remaining top simplices avoiding $0$ meet the cone along their entire boundaries. Their number is the reduced Euler characteristic with sign $(-1)^d$.

The simplicial bouquet has one shared apex and $d+1$ private vertices per sphere. Each petal is the boundary of the simplex on its private vertices and the apex. Lean constructs a homotopy equivalence from a coned subcomplex with top simplices attached along their boundaries to this bouquet. The argument applies to any finite number of top simplices of the same dimension.

There is also an explicit homeomorphism to the coordinate sphere wedge in the conjecture. On one simplex boundary, subtract one reference barycentric coordinate from all the others. The resulting vector is nonzero, and normalization gives a point on the unit sphere. To recover the barycentric coordinates, adjoin a zero reference coordinate, subtract the minimum of all coordinates, and divide by their sum. Exchanging the apex coordinate with the first private coordinate before applying the map sends the shared apex to the north pole. The finite collection of petal maps agrees there.

## A separate finite certificate

For each parameter pair covered by the verifier, there is also a direct check of the bouquet decomposition. After the dual collapses, the expanded primal contains the full $d$-skeleton. Its only larger simplices are the complements of the removed $(k-1)$-ridges. For a live ridge $r$, the verifier finds a $k$-set $u$ containing $r$ and vertex zero, with no other live ridge inside $u$. Then $V\setminus u$ is a free $d$-face of the unique $(d+1)$-simplex $V\setminus r$. The verifier removes that pair and continues until all larger simplices have been removed.

Each removed $d$-face avoids vertex zero. All surviving $d$-faces containing zero, together with the full $(d-1)$-skeleton, form a cone. Every other surviving $d$-simplex attaches to this contractible subcomplex along its full boundary. For $(n,k)=(11,4)$, the two sequences use 88 dual pairs and 77 primal pairs and leave 43 such simplices.
