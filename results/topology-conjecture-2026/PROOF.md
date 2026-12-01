# Shedding vertices in links of higher independence complexes of trees

**Source.** *On the Vertex Decomposability of $r$-Independence Complexes of Trees*, submitted May 24, 2026. Question 3.7 asks for a combinatorial characterization of all shedding vertices in the link of an arbitrary face of the higher independence complex of a tree. Lemma 3.1 gives a rooted-subtree criterion for the empty face. [Question 3.7, p. 15](https://arxiv.org/pdf/2605.25150#page=15) · [arXiv record](https://arxiv.org/abs/2605.25150)

**Answer.** There are two equivalent tests. The first gives a local forbidden-set certificate for a vertex to fail shedding. It only needs the marked graph within distance $3r$ of that vertex and applies to every finite simple graph. The second, specialized to trees, calculates a minimum contribution from each branch adjacent to the vertex. The vertex is shedding exactly when their sum is at least $r$. The branch test takes $O(nr^3)$ arithmetic operations per candidate and avoids enumerating faces.

## Definitions

Let $G$ be a finite simple graph and $r\ge 1$. A set is *admissible* if every connected component of its induced subgraph has at most $r$ vertices. These sets form the simplicial complex $\operatorname{Ind}_r(G)$. Fix an admissible set $A$, the marked face. Its link $L$ consists of sets $F$ disjoint from $A$ for which $A\cup F$ is admissible. The candidates are precisely the vertices $v\notin A$ for which $A\cup\{v\}$ is admissible. All statements below about shedding assume $v$ is a candidate.

The deletion of $v$ consists of the faces of $L$ omitting $v$. A vertex $v$ fails shedding if and only if some inclusion-maximal face $F$ of this deletion admits $F\cup\{v\}\in L$. Indeed, such an $F$ is automatically maximal in the vertex link as well, since that link is contained in the deletion. Equivalently, there is an admissible set $M\supseteq A$, maximal within $V(G)\setminus\{v\}$, for which $M\cup\{v\}$ is admissible. Translating by $A$ identifies these two formulations.

Definition 2.5 of the source explicitly gives this facet test. Its recursive vertex-decomposition conditions are automatic for the tree links in the question. A further link is a link of a face in the vertex-decomposable tree complex. The deletion is a link in the higher independence complex of the forest obtained by deleting the candidate, a join of vertex-decomposable tree complexes. For general graphs, the extension below concerns the stated facet test. [Definitions and tree theorem](https://arxiv.org/html/2605.25150v1#S2)

Call a set of $r+1$ vertices a *forbidden set* if its induced subgraph is connected. Admissibility is equivalent to containing no forbidden set. To see the nontrivial direction, take a spanning tree in any component with at least $r+1$ vertices and remove leaves until exactly $r+1$ remain.

## Local obstruction certificate

**Theorem 1.** For every forbidden set $D$ containing $v$, choose a distinguished vertex $x_D\in D\setminus(A\cup\{v\})$ and a forbidden set $E_D$ containing $x_D$ and omitting $v$. Write
$$
 X=\{x_D:D\ni v\},\qquad
 Y=\bigcup_{D\ni v}(E_D\setminus\{x_D\}).
$$
Then $v$ fails shedding exactly when such choices exist simultaneously with
$$
 (A\cup Y)\cap X=\varnothing
 \qquad\text{and}\qquad
 A\cup Y\cup\{v\}\text{ admissible}.
$$
The same distinguished vertex or witness set may serve several choices. When no forbidden set contains $v$, the empty choices satisfy the test.

*Proof.* Suppose $M$ witnesses failure of shedding. Every $D\ni v$ contains an element $x_D\notin M\cup\{v\}$, since $M\cup\{v\}$ is admissible. By maximality of $M$ away from $v$, adding $x_D$ to $M$ creates a forbidden set $E_D\subseteq M\cup\{x_D\}$. It must contain $x_D$, and it omits $v$. Now $A\cup Y\subseteq M$ and $M\cap X=\varnothing$, proving both requirements.

Conversely, extend $A\cup Y$ to an inclusion-maximal admissible subset $M$ of $V(G)\setminus\{v\}$. Such an extension exists by finiteness. It omits each $x_D$ because incorporating that vertex would complete $E_D$. Thus no forbidden set through $v$ is contained in $M\cup\{v\}$. Forbidden sets away from $v$ are already absent from $M$, so $M\cup\{v\}$ is admissible. This is a witness to failure of shedding. ∎

**Corollary 2 (locality).** The marked induced ball of radius $3r$ about $v$ determines its shedding status, provided $A$ is admissible. In particular, two such rooted balls isomorphic as marked graphs give the same verdict.

*Proof.* Every vertex of $D\ni v$ lies within distance $r$ of $v$. Every vertex of $E_D$ is within distance $r$ of $x_D$, hence within distance $2r$ of $v$. Thus $X$ and the additional seed vertices $Y$ lie within the radius-$2r$ ball. To check admissibility of $A\cup Y\cup\{v\}$, any offending forbidden set must meet $Y\cup\{v\}$, since $A$ alone is admissible. Its other vertices are at distance at most $r$ from that point, so the entire offending set lies within the radius-$3r$ ball. The candidate condition itself is local by the same argument using only $A\cup\{v\}$. These tests use only the induced edges and marks in the stated ball. ∎

The four-vertex path shows why the marks matter. Take $r=1$ and root the path $0,1,2,3$ at $0$. With no marks the deletion facet $\{2\}$ extends by $0$. Marking $3$ leaves only $0,1$ as vertices of the link, and each is shedding. The marked radius-two balls agree. Thus no uniform bound $cr$ with $c<3$ works for all positive $r$. The example does not determine the smallest radius for each larger $r$.

## Branch criterion on a tree

Now let $G=T$ be a tree. Delete $v$, root each resulting branch at its unique neighbor $u$ of $v$, and require all marked vertices in each branch to be occupied. In an admissible occupied set the *contact size* of a branch is the size of the occupied component containing its root, or zero if its root is unoccupied.

Let $m_u$ be the least contact size among inclusion-maximal admissible occupied sets of that branch containing all its marks. Such sets exist by extending the marks. Global maximality away from $v$ is equivalent to maximality in every branch separately. On adjoining $v$, its new component has size exactly one plus the sum of the contact sizes. The branch configurations can be chosen independently, including a minimizing configuration on every branch. Consequently
$$
                v\text{ is shedding}\quad\Longleftrightarrow\quad
                \sum_{u\sim v}m_u\ \ge r.                 \tag{1}
$$
The following recurrence computes $m_u$ entirely from marked rooted subtrees.

### States and transitions

If an unoccupied vertex $z$ is adjoined, it joins precisely the occupied components incident to it. In a tree two distinct neighbors of $z$ cannot belong to the same occupied component without creating a cycle through $z$. It follows that $z$ is blocked from being adjoined exactly when the sum of its incident occupied component sizes is at least $r$. An admissible occupied set is maximal exactly when every unoccupied vertex is blocked.

For a descendant subtree rooted at $u$, use the following Boolean states. In either state all marked vertices are occupied and all occupied components are subject to the size bound $r$.

* $O_u(h)$, for $0\le h\le r$, means that $u$ is unoccupied. Every unoccupied vertex must be blocked. In testing blockage at $u$ alone, its parent side contributes an additional occupied component of size $h$, with $h=0$ meaning that there is no such component.
* $P_u(q,s)$, for $1\le s\le q\le r$, means that $u$ is occupied and its occupied component has $s$ vertices inside this subtree. In testing blockage of unoccupied vertices incident to this component, count its eventual size as $q$. All other occupied component sizes are their actual subtree sizes, and all unoccupied vertices must be blocked. The parameter $q-s$ specifies a boundary condition for attachment to a parent.

Write $w$ for a child of $u$. To compute $O_u(h)$, set
$$
 C_w=\{0: O_w(0)\}\ \cup\ \{k:1\le k\le r,\ P_w(k,k)\}.
$$
Here and below the notation $\{0:P\}$ gives the singleton zero when $P$ holds and the empty set otherwise. Then $O_u(h)$ holds exactly when $u\notin A$, every $C_w$ is nonempty, and
$$
                     h+\sum_w \max C_w\ \ge r.               \tag{2}
$$
Indeed, an omitted child receives zero from the omitted parent. An occupied child's component terminates below that parent, so its whole size is $k$. The choices in different child subtrees are independent. The largest possible sum therefore tests whether the parent can be blocked.

To compute $P_u(q,s)$, set
$$
 C_w(q)=\{0: O_w(q)\}\ \cup\ \{i:1\le i\le q,\ P_w(q,i)\}.
$$
Then $P_u(q,s)$ holds exactly when
$$
                  s-1\in\Bigl\{\sum_w i_w:i_w\in C_w(q)
                                     \text{ for every }w\Bigr\}.                \tag{3}
$$
An omitted child sees a parent component of size $q$ and contributes zero occupied vertices to it. An occupied child contributes $i_w$ vertices to that same component. The eventual size $q$ also governs blockage at its boundary. Summing the contributions with one vertex for $u$ gives exactly $s$. Conversely, solutions in the child subtrees glue at the occupied parent without changing any other component or any required blockage. Occupying $u$ is allowed whether marked or unmarked.

The empty sum is zero. In particular an occupied leaf has $s=1$, and an unmarked omitted leaf requires $h\ge r$. These base cases and the two gluing arguments prove (2) and (3) by induction on subtree size. At the root $u$ of a whole branch, an omitted root has no parent contribution and an occupied root's component is complete. Thus
$$
                  m_u=\min\bigl(\{0:O_u(0)\}
                         \cup\{k:1\le k\le r,\ P_u(k,k)\}\bigr).              \tag{4}
$$
Equations (1) through (4) are a combinatorial characterization using only the rooted tree and its marks.

**Cost.** For fixed $q$, accumulate possible sums in (3) one child at a time, discarding sums exceeding $q-1$. A Boolean table of length $q$ suffices, and one child costs $O(q^2)$ operations. Summing over $q\le r$ and all child-parent edges gives $O(nr^3)$ operations and $O(nr^2)$ stored Boolean states per candidate. Equation (2) fits within these bounds. If $r\ge n$, the complex is a simplex, and every candidate fails shedding.

### Recovery of the empty-face criterion

For $A=\varnothing$, a branch with at most $r$ vertices has only one maximal admissible set, its full vertex set. Its minimum contact size is its order. In any larger branch one can omit its root $u$. The child subtrees of $u$ have at least $r$ vertices in total. Select exactly $r$ vertices from their union so that each nonempty selection in a child subtree is connected and contains that child. This is possible by assigning counts up to the respective subtree orders and using parent-before-child traversal within each selected subtree. These selections are admissible before adding $u$. Adding $u$ connects them into $r+1$ vertices. Any maximal extension of this selection must still omit $u$, so the least contact size is zero. Equation (1) now says that the sizes of the branches of order at most $r$ sum to at least $r$, exactly the condition of Lemma 3.1 in the source on its stated domain.

## Finite validation

The standalone verifier compares (1) through (4), the forbidden-set certificate, and an independent enumeration of the actual link and its maximal deletion faces. The larger run covered all 95 unlabeled trees on one through nine vertices, all admissible $A$, every candidate or nonvertex, and every radius from 1 through $n+1$. Of 2,193,046 tree cases, 366,518 were shedding, 674,483 failed shedding and 1,152,045 were nonvertices. Five cyclic graph fixtures supplied 5,616 further comparisons between Theorem 1 and the literal definition. Every verdict agreed. Run `python3 -B verify.py --max-order 9` to reproduce this census. The proofs above establish the unbounded statements.

## Priority search on December 1, 2026

The target is the numbered question in the publicly posted math.CO preprint, version 1, submitted May 24, 2026. The source proves vertex decomposability for trees and identifies shedding vertices when the marked face is empty. Its final question asks about the link at an arbitrary face. No journal publication was identified for this preprint in the records inspected. [Source record](https://arxiv.org/abs/2605.25150v1) · [Question 3.7](https://arxiv.org/html/2605.25150v1#S3.Thmtheorem7)

**Specialist literature.** The initial search covered 2024 through 2026 work on combinatorial topology, simplicial and independence complexes, Hom and box complexes, neighborhood and cut complexes, matching complexes and discrete Morse theory. Searches included math.CO, math.AT, the *Journal of Homotopy and Related Structures*, *Discrete & Computational Geometry*, the *Electronic Journal of Combinatorics* and *Journal of Combinatorial Theory, Series A*. Examples consulted in the search include [squared-cycle cut complexes](https://arxiv.org/abs/2406.01979), [triangulations and open problems](https://doi.org/10.1007/s00454-026-00854-6), [simplicial complexes and matroids](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i2p12), [dominance and neighborhood complexes](https://doi.org/10.1016/j.jcta.2024.105978), [box complexes](https://doi.org/10.1016/j.disc.2025.114422), [Hom complexes](https://doi.org/10.1016/j.jctb.2026.01.005), and [discrete Morse theory for matching complexes](https://arxiv.org/abs/2505.01477).

**Screening decisions.** The local catalog `CONTENTS.md` contained no source identifier or matching shedding-vertex entry. Two other targets were excluded on positive evidence. A 2026 preprint already disproves the proposed recursive decomposition of real-rooted face polynomials. A separate public repository already contains the exact 12-vertex counterexample, 520 versus 519, to the total-persistence question in the 2025 computational geometry proceedings. [Prior polynomial counterexamples](https://arxiv.org/abs/2609.23694) · [Earlier persistence proof, immutable revision](https://github.com/FlareZ123/sniper/blob/bfee569e8f77c0a3668854fca5b5090426bae1c1/problems/flag-betti-extremal-joins/im-results/total-persistence-agent25.md)

### Targeted searches

| Source | Query and observed result |
| --- | --- |
| arXiv | Searching both phrases returned the source preprint alone. Additional full-text web searches used the title, identifier, `Question 3.7`, `shedding vertices`, `links`, and `higher independence`. [arXiv API](https://export.arxiv.org/api/query?search_query=all%3A%22shedding%20vertices%22%20AND%20all%3A%22trees%22&max_results=30) |
| Zenodo | The phrase pair and the preprint identifier returned no records. [Phrase query](https://zenodo.org/api/records?q=%22shedding%20vertices%22%20AND%20%22trees%22&size=20) · [Identifier query](https://zenodo.org/api/records?q=%222605.25150%22) |
| DataCite | The phrase pair returned one unrelated work on edge-stable equimatchable graphs. The source has its own registered arXiv DOI. [Search](https://api.datacite.org/dois?query=%22shedding%20vertices%22%20AND%20%22links%22) · [Source DOI](https://doi.org/10.48550/arXiv.2605.25150) |
| MathOverflow | The advanced search returned zero items for `higher independence shedding tree link`. A site-restricted web search also found no solution. [MathOverflow API query](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=higher%20independence%20shedding%20tree%20link&pagesize=100) |
| OpenAlex | The source record reported zero indexed citations when checked. [Citing works](https://api.openalex.org/works?filter=cites:W7162474028) |

Each of the following repositories was searched separately using site-restricted queries, its issues and pull-request search, and its recursive file-finder listing. Repository searches included the source identifier and `shedding vertices`. Filename searches also covered higher independence and vertex decomposability. None surfaced a prior answer. The revision and number of filenames in one set of snapshots are recorded below.

| Public repository at the inspected revision | Filenames | Issue and pull-request search |
| --- | ---: | --- |
| [aliromman/math, 6316731b](https://github.com/aliromman/math/tree/6316731b) | 963 | [Search](https://github.com/aliromman/math/issues?q=%22shedding+vertices%22) |
| [lefttosolve2/open-math-agents, 39d1c62e](https://github.com/lefttosolve2/open-math-agents/tree/39d1c62e) | 74,175 | [Search](https://github.com/lefttosolve2/open-math-agents/issues?q=%22shedding+vertices%22) |
| [FlareZ123/sniper, 1ca096c2](https://github.com/FlareZ123/sniper/tree/1ca096c2) | 9,475 | [Search](https://github.com/FlareZ123/sniper/issues?q=%22shedding+vertices%22) |
| [the-omega-institute/trureturing, c9adc422](https://github.com/the-omega-institute/trureturing/tree/c9adc422) | 94,797 | [Search](https://github.com/the-omega-institute/trureturing/issues?q=%22shedding+vertices%22) |
| [1337isnot1337/solved-conjectures, 523f5e19](https://github.com/1337isnot1337/solved-conjectures/tree/523f5e19) | 19,530 | [Search](https://github.com/1337isnot1337/solved-conjectures/issues?q=%22shedding+vertices%22) |

These checks cover indexed records, public issues, and file listings at the inspected revisions. They leave open the possibility of an unindexed manuscript or a proof in an unrelated filename. In particular, the negative search result does not establish first discovery.

### Mathematical antecedents

The private-edge method predates this question. In a minimal hitting set every chosen vertex has a hyperedge meeting the hitting set only at that vertex. The private-edge characterization of extensions to minimal hitting sets explains the second forbidden set in Theorem 1 after taking complements. A related hypergraph shedding argument explicitly combines witnesses of the form $E_x\setminus\{x\}$ and extends their union to a facet. These are antecedents of the certificate used here. [Extension of minimal hitting sets](https://arxiv.org/abs/1805.01310) · [Earlier positive Boolean function formulation](https://doi.org/10.1080/10556789808805708) · [Hypergraph shedding arguments, Lemmas 1.5 and 2.8](https://arxiv.org/pdf/1305.5954v3)

For ordinary graph independence, the distance-two independent domination test already characterizes shedding when $r=1$ and $A$ is empty. For $r=1$ a marked link can also be obtained by deleting the closed neighborhood of the marks. The present result treats all $r$, identifies a sufficient marked radius $3r$, and provides the branch recurrence for trees. The priority search found no earlier work stating this solution to Question 3.7. [Ordinary graph criterion](https://doi.org/10.1007/s00373-024-02777-6)

The unmarked maximum-cardinality problem for sets inducing components of bounded size already has a tree algorithm. The present branch recurrence instead requires inclusion-maximal extensions of prescribed marks and minimizes the component touching a specified root. For each fixed $r$, general monadic second-order methods on trees also imply decidability in linear time, since failure of shedding and maximality of a witness are expressible by set quantifiers. The explicit recurrence gives its dependence on $r$. [Maximum-cardinality tree algorithm](https://doi.org/10.1155/2021/5540604) · [Bounded-treewidth algorithms](https://doi.org/10.1016/0196-6774(91)90006-K)

## Formal verification

The Lean module starts from component cardinalities in an induced simple graph. It proves that connected sets of size $r+1$ detect every violation, proves the equivalence of the two facet formulations of shedding, and derives the local certificate. The declaration `TopologyConjecture2026.question_3_7` specializes the graph theorem to the exact tree, positive-parameter, and admissible-face hypotheses. The seed in the formal certificate may contain extra vertices from two intersecting forbidden sets. Given valid witnesses, discarding the extras gives the union $Y$ in Theorem 1. The radius restriction and the marked-path example are also kernel checked. The branch recurrence in equations (1) through (4) is proved above and tested by Python.

Lean 4.37.0-rc1 checked the standalone module against the existing Mathlib cache with exit code 0 and no warnings. The final run took 2.741 seconds of wall time. Each of the eleven public theorems has a dependency audit. The larger Python run exited 0 after 22.66 seconds.

Verbatim output from the eleven `#print axioms` commands follows.

```text
'TopologyConjecture2026.rIndependent_iff_avoids' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.connected_finset_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.two_connected_finsets_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.three_connected_finsets_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.shedding_iff_deletion_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.shedding_iff_no_blocker' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.graph_shedding_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.question_3_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.shedding_restrict_region' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.shedding_restrict_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'TopologyConjecture2026.path_four_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
```
