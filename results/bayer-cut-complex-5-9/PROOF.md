# A four-edge obstruction to shellability

For a graph with vertex set $V$, the facets of its $k$-cut complex are the complements of the $k$-element subsets that induce disconnected graphs. All facets thus have the same size. Conjecture 5.9 proposes shellability for rectangular grids whenever $3\le k\le mn-3$. The parameters $(m,n,k)=(3,5,10)$ satisfy $3\le10\le12$. [Conjecture 5.9](https://arxiv.org/pdf/2407.08158v1)

Number the vertices in row order.

```text
 1   2   3   4   5
 6   7   8   9  10
11  12  13  14  15
```

Vertices at horizontal or vertical distance one are adjacent. Write $A=\{5,10,15\}$ for the last column. Since each facet has five vertices, a facet containing $A$ has the form $A\cup e$ for a two-element subset $e$ of the remaining 3 by 4 grid. It occurs exactly when deleting $e$ disconnects that grid. Checking all 66 pairs gives the following link facets.

| First component | Second component |
| --- | --- |
| $\{2,6\}$ | $\{3,9\}$ |
| $\{6,12\}$ | $\{9,13\}$ |

Each listed pair isolates a corner of the smaller rectangle. In particular $A$ lies in a facet. The independent verifier obtains the same list by enumerating all ten-vertex subsets of the original grid and retaining the disconnected ones.

Suppose the original complex admits a shelling. The pairwise shelling criterion says that for each earlier facet $F$ and later facet $G$, some facet $H$ preceding $G$ satisfies $F\cap G\subseteq H\cap G$ and $|G\setminus H|=1$. If $F$ and $G$ contain $A$, so does $H$. Restrict the order to facets containing $A$, then remove $A$ from each. The same criterion gives a shelling of the link.

In a one-dimensional shelling, each edge after the first must meet some earlier edge. The first edge from whichever path appears second has no vertex in common with any earlier edge. This contradiction rules out a shelling of the original complex.
