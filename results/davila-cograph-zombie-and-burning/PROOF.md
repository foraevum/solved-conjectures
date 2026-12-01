# Two graph games

## Burning a path in exactly t rounds

Use vertices numbered from 1 through n. Each round starts with a simultaneous spread. If a vertex is still unburned, the active player must ignite one. Burner starts and minimizes the number of rounds. Staller maximizes it. A final spread that burns the entire path counts as a round.

Let t be even, at least 4, and set n = t(t+1)/2 + 2. Burner opens at t+1. By round t this covers the interval from 2 through 2t. The remaining Burner moves have final radii t-3, t-5, ..., 1. Their interval lengths sum to n-2t-1. In the suffix from 2t+1 through n, these blocks fit with exactly one vacant site. Moving that gap past a block changes the vacant site by the block length. Thus the permitted gaps begin at 2t+1, end at n, and are separated by at most 2t-5 sites.

Let x be Staller's second-round move. If x is at most t-1, its final radius t-2 covers vertex 1. If x is at least t+3, select a permissible gap within t-2 of x. The extreme gaps reach the left and right ends of this range, and consecutive radius-(t-2) intervals overlap or touch. The middle three choices of x are already burning and hence illegal. Burner plays the midpoint of each block at the appropriate round. If the midpoint is already burning, its full final interval is already guaranteed. Any legal replacement works. By the last spread at most one site remains. Staller must ignite it.

For the matching lower bound, track the set that will burn at a fixed deadline under the sources already played. A Burner ignition with r future spreads can add at most 2r+1 sites. Once fire is present, Staller can choose an unburned vertex adjacent to the current fire after the spread. At every later deadline the new interval adds at most one site beyond the interval guaranteed by its burning neighbor. On a path with a mixture of burned and unburned sites such a boundary always exists. If everything already burns, the projected set gains nothing.

At an odd deadline 2s+1, Burner's possible contributions are 4s+1, 4s-3, ..., 1. Staller has s moves. Their total is 2s²+4s+1. With t = 2s+2 this is strictly smaller than n. Thus t rounds are necessary as well as sufficient.

For n in this family there is no k for which n = k(k+1)/2+1. The ordinary branch of Question 22 predicts the least r with r(r+1)/2 at least n, which is t+1. In particular P12 has value 4 and the proposal gives 5. [Question 22 and the original lower bound](https://arxiv.org/html/2409.11328v2#S5)

## Zombie damage on cographs

**Tier 1 (bulletproof) for Conjecture 20.** The hypothesis `P4Free G` is equivalent to the absence of an induced embedding of Mathlib's four-vertex path. The theorem `seinsche` proves that for a finite such graph on at least two vertices, either the graph or its complement is disconnected.

Here is the separation argument for a connected graph. Fix $x$. For each $y$ nonadjacent to $x$, including $x$ itself, consider $A_y=N(x)\cap N(y)$. Choose $y$ minimizing $|A_y|$. The set $A_y$ is nonempty because any two distinct nonadjacent vertices in a connected induced-$P_4$-free graph have a common neighbor. For $y=x$, use a neighbor of $x$. The absence of an induced four-vertex path forces $A_y$ to be contained in $A_z$ for every nonneighbor $z$ of $x$. If the two sets were incomparable, choosing one vertex from each difference yields an induced path by checking adjacency between the two chosen vertices. Consequently every vertex of $A_y$ is adjacent to every nonneighbor of $x$. It is also adjacent to every neighbor of $x$ outside $A_y$, since a missing edge would give an induced four-vertex path through $y$ and $x$. Thus $A_y$ and its nonempty complement have no edge between them in the complement graph.

Induced subgraphs inherit the forbidden-path condition. Split each nontrivial vertex set into the connected components of its graph or its complement, then recurse on the strictly smaller parts. Each part is connected on the side just used, so the next split alternates between union and join. Conversely, an induced four-vertex path at a union node must lie in one child because it is connected. At a join node its complement, also a four-vertex path, gives the same conclusion. An empty or singleton leaf contains no such path. This proves `p4Free_iff_isCograph` on the given vertex set.

A reduced cotree represents a graph by alternating disjoint unions and complete joins. At every internal node there are at least two nonempty children. In a connected nontrivial cograph the root is a join. Each child is a leaf or a disjoint union. Distinct children have no complement edge between them, and the complement inside each child is connected. The root children are therefore the co-components.

For a set of vertices H, let q(H) be the minimum number of strict nonneighbors in H of any vertex in H. This equals |H|-1 minus the maximum internal degree. Assume the graph has no universal vertex. Let K be the sum of the two smallest root-child deficits.

For the upper bound pick minimizing vertices a and b in those two children. Start the zombie at a. Capture whenever possible. Otherwise move from a to b or from b to a. The survivor is in the current child's strict nonneighbor set, so the other vertex is a common neighbor and the move is geodesic. Every scored vertex belongs to the union of the two chosen nonneighbor sets. Its size is K.

For the lower bound, let D be the set of vertices already scored. A survivor turn scores the site from which the survivor departs. At a safe position the players are distinct and nonadjacent. Their distance is two, so the zombie can choose any common neighbor. The survivor may pass or move along an edge. The inductive reachability condition requires a winning response to every such zombie choice. A loop that can postpone the score forever does not establish reachability.

Call a subtree H large at D if twice the quantity q(H)-|D ∩ H| is at least K-|D|. The proof keeps the following condition on a join S. Its children have positive deficits, and every pair of distinct children A and B satisfies

    K + |D ∩ S| ≤ |D| + q(A) + q(B).

The root satisfies this initially, and scoring more vertices preserves it. At most one child of such a join can be small. Indeed, the two intersections with D are disjoint subsets of D ∩ S, so adding the two strict smallness inequalities contradicts the displayed bound.

At a large subtree there is a winning fresh choice, given winning continuations on exits after the score increases. Prove this by structural induction. At a union, take a fresh vertex in a different child from the zombie if one exists. Every common neighbor is outside that union. If all sites outside the current child are old, passing into that child preserves largeness because the deficit drops by at most the number of outside sites. At a join, the current child's deficit is at least the join deficit, and it contains no more old sites. Thus this child stays large. The join inequalities provide continuations when the zombie exits it. A singleton cannot be large below the target.

In the one possible small child the survivor starts across its top union from the zombie. This forces an exit. If the site was fresh the score has increased. Otherwise the zombie must enter a different child, which is large, or exit the containing join, where the continuation applies. Induction on K-|D| supplies all continuations after new damage. At the root no move leaves the graph. This proves the survivor can force K. [Game definitions, Proposition 9 and Conjecture 20](https://arxiv.org/html/2607.16382v1)

The theorem `p4Free_join_coComponents` identifies the join partition with the connected components of the complement. Under the no-universal-vertex hypothesis, `zombieDamage_eq_two_smallest` selects a co-component $A$ minimizing $q$ and a co-component $B$ minimizing $q$ among those distinct from $A$. It proves $\operatorname{zdmg}(G)=q(A)+q(B)$, including equal minima.

## Kernel axiom reports

Lean 4.37.0-rc1 checked the module in 1.58 seconds of wall time, including Lake startup. Both the Lean command and the independent Python verifier exited 0.

```text
'DavilaCographZombie.p4Free_iff_no_pathGraph_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.InducedP4.distinct' does not depend on any axioms
'DavilaCographZombie.seinsche' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.P4Free.induce' depends on axioms: [propext, Quot.sound]
'DavilaCographZombie.isCograph_of_p4Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.Cotree.p4Free_induce' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.p4Free_iff_isCograph' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.p4Free_join_coComponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.davila_conjecture_20_p4Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.zombieDamage_eq_two_smallest' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.deficit_eq_order_sub_maxDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.forces_iff_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.root_parts_eq_coComponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.canForce_iff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DavilaCographZombie.davila_conjecture_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.near_one_iff_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.coherent_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.coherent_ignite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.ignite_current' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.even_family_wins' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.even_family_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.question22_even_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathBurning.path_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
```
