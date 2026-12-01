# Proof of the homomorphism bound

Write $m=2k+1$. The target has a pole and $k$ layers of $m$ vertices each. Its bottom layer is the cycle. In consecutive layers, neighbors differ in longitude by one modulo $m$. The pole is joined to the entire top layer. When $k=1$, the target is the complete graph on four vertices.

## From the source graph to labels

Choose a chordal completion in which each vertex has at most two earlier neighbors, forming a clique. Such a completion characterizes the finite partial 2-trees. The equivalence with excluding a four-clique minor is Theorem 9 of the source paper. [Original paper](https://arxiv.org/html/1610.03999)

Label each completion edge by the source distance capped at $k$. Give vertices in different source components label $k$. These labels satisfy the triangle inequalities. For a completion triangle with labels $p,q,r$, any odd perimeter is at least $m$. Indeed, if one label equals $k$, the other two sum to at least $k$. An odd perimeter is then at least $2k+1$. If every label is less than $k$, the three shortest source walks concatenate to a closed walk of length $p+q+r$. The odd-girth assumption applies directly.

It suffices to extend any already labeled pair at $p$ by a third target vertex with labels $q,r$ whenever these triangle and parity conditions hold. The ordering of the completion then gives a map one vertex at a time. The zero- and one-neighbor cases only require a starting point and a nonempty sphere of the requested label. Every original edge has label one.

## Realizing the two new labels

Regard a cyclic interval of $m$ positions and its complement as giving the same unordered pair of boundary gaps. A degenerate chord will project to the pole. For two chords, put their four endpoints in cyclic order $a,b,c,d$ and sum alternate gap lengths. The two sums, $s,t$, add to $m$. Both are available as labels of the pair. They are the two possible symmetric-difference sizes obtained by choosing lifts of the chords.

Suppose a pair has label $p\le k$. Choose lifts at symmetric difference $p$. For an admissible triple, take $R=r$ for even perimeter and $R=m-r$ for odd perimeter. Then $u=(p+q-R)/2$ is an integer between zero and $p$. With $v=q-u$, we have $0\le v\le m-p$, $u+v=q$, and $p-u+v=R$. Thus the third interval needs to change $u$ positions where the lifts differ and $v$ where they agree. Using the other lift of the resulting interval complements both counts and preserves the folded labels.

The four gaps alternate between the difference class and the agreement class. Each count is attained by placing the new interval endpoints within these gaps. For crossing chords both counts range independently over their full intervals. For disjoint chords the agreement count can be placed in either agreement gap, covering every value through the larger gap length. Complementation covers the rest. For nested chords the same argument uses the two difference gaps. The three rectangle lemmas in the module give the endpoints explicitly in each case, including coincident endpoints.

For example, take crossing lifts $X=[a,c)$ and $Y=[b,d)$. When $u\le b-a$ and $v\le c-b$, choose $Z=[a+u,c-v)$. Trimming the left end removes $u$ positions outside $Y$, and trimming the right end removes $v$ positions inside $Y$. Thus the distance from $X$ is $u+v$, while the distance from $Y$ changes from $p$ to $p-u+v$.

## Projection to the literal target

For a chord with endpoints $i,j$, let $t$ be the length of its shorter arc. Send $t=0$ to the pole. For positive $t$, use layer $t-1$ counted from the pole and longitude $i+j\pmod m$. A pair of label one has an alternating gap sum of one, so those two gaps have lengths zero and one. Either the projections are the pole and a vertex of the nearest layer, or the longitudes differ by one. In the latter case the layers are consecutive or both are on the bottom cycle. Hence every unit-labeled pair projects to a target edge. Composing with the source labeling gives the required graph homomorphism.
