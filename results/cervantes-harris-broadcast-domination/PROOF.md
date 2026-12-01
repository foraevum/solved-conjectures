# Broadcast densities on the truncated square tiling

At each $(x,y)\in\mathbb Z^2$ put four ports $N,E,S,W$ in a cycle, in that order. Each port is also adjacent to the opposite port of the square one step in its own direction. A tower of strength $t$ contributes $\max(t-d,0)$ at graph distance $d$. A broadcast with demand $r$ supplies at least $r$ at every port. [Graph, windows and Conjectures 4.10 and 6.2](https://doi.org/10.1007/s40687-026-00623-0)

## Four strength-four patterns

Each row specifies the towers in the entire infinite graph. A pair $(z,p)$ selects port $p$ in every square of residue $z$.

| Demand | Square residue | Pairs | Tower density |
|---|---|---|---|
| 1 | $x-2y\pmod4$ | $(0,N)$ | $1/16$ |
| 2 | $x-y\pmod5$ | $(0,N),(2,E)$ | $1/10$ |
| 3 | $(x\bmod2)+2(y\bmod2)$ | $(0,N),(3,E)$ | $1/8$ |
| 4 | $x-2y\pmod7$ | $(0,N),(1,E),(3,W),(4,S)$ | $1/7$ |

For each receiver, enumerate distinct vertices at distances $0,1,2,3$ in the infinite graph. There are respectively $1,3,5,8$. Add the weights $4,3,2,1$ for towers in these shells. In order of increasing residue, the resulting four-digit blocks list reception at $N,E,S,W$.

| Demand | Reception by residue |
|---|---|
| 1 | 4323 1112 2232 1211 |
| 2 | 4324 2233 3442 4324 3442 |
| 3 | 5333 4444 4455 3533 |
| 4 | 4444 4565 5454 6545 4444 4445 4544 |

The minimum in each row meets demand. In particular, graph balls must be enumerated before the vertices are reduced modulo the pattern period, since distinct towers can occupy the same residue. The pattern is periodic in both coordinates, with period respectively $4,5,2,7$. Boxes formed from complete period squares have exactly the tabulated tower fraction. In the centered window of radius $n$, the strips of incomplete period squares and the clipped boundary ports contain $O(n)$ vertices. The window contains order $n^2$ vertices, so these strips make a vanishing contribution. The resulting four fractions are upper bounds on optimal density. The final three strictly improve the published conjectured upper bounds $9/80,1/7,1/6$.

## Lower density without a periodicity assumption

For $t\ge2$ put $k=t-1$ and let $b_k$ be the cardinality of a closed graph ball of radius $k$. Translations and quarter turns act transitively on ports, so this count is independent of the center. Let $D$ be any demand-one broadcast, including any aperiodic broadcast. Let $W_n$ contain the ports whose underlying directed grid edge has both endpoints in $[-n,n]^2$. Counting the two directions on every horizontal and vertical edge gives $|W_n|=16n^2+8n$.

For $n\ge k+1$, take every port over $[-n+k+1,n-k-1]^2$. This core has $4(2n-2k-1)^2$ vertices. A walk of length at most $k$ changes either square coordinate by at most $k$, so every tower serving a core vertex lies in $W_n$. Each core vertex needs at least one tower and each tower serves at most $b_k$ vertices. Therefore

$$b_k\,|D\cap W_n|\ \ge\ 4(2n-2k-1)^2.$$

Dividing by $|W_n|$ and taking lower limits gives

$$\liminf_{n\to\infty}\frac{|D\cap W_n|}{|W_n|}\ \ge\ \frac{1}{b_k}.$$

This implies Conjecture 6.2 whenever a broadcast density exists and also covers broadcasts without a limiting density. At strength four $b_3=17$, giving $1/17\le\delta_{4,1}\le1/16$. No equality at general strength follows from this bound.
