# Shedding vertices in links of tree independence complexes

Question 3.7 has an affirmative answer for every finite tree, every integer $r\ge 1$, and every prescribed face $A$, including disconnected faces. For a candidate vertex $v$, its shedding status is determined by the induced graph and the marks $A$ within distance $3r$ of $v$. The same local test works on every finite simple graph. [Original question, May 24, 2026](https://arxiv.org/html/2605.25150v1#S3.Thmtheorem7)

A tree also has a numerical test. Delete $v$. In each resulting branch, consider maximal sets containing the branch's marks whose occupied components have at most $r$ vertices. Record the smallest possible size of the occupied component at the neighbor of $v$, counting an unoccupied neighbor as zero. **The link vertex is shedding exactly when these minima sum to at least $r$.** A rooted recurrence computes the minima in $O(nr^3)$ operations per candidate.

For example, take the path $0,1,2,3$ with $r=1$ and candidate $0$. With no marks, $\{2\}$ is a maximal independent set after deleting $0$ and still accepts $0$. With $A=\{3\}$, the link is the independence complex of the single edge $0,1$, and $0$ is shedding. The two marked radius-two balls are identical.

| Artifact | Contents |
| --- | --- |
| `TopologyConjecture2026.lean` | Kernel-checked answer in `TopologyConjecture2026.question_3_7`, its finite-graph extension, and the radius bound in `TopologyConjecture2026.shedding_restrict_ball`. |
| `PROOF.md` | Proof of the local characterization, derivation of the tree recurrence, prior-work comparison, dated search log, and verbatim Lean audit. |
| `verify.py` | Standard-library Python checker comparing the certificate and the rooted recurrence against the defining facet test. |

From this results directory, run `python3 -B verify.py` for the default census through eight vertices or `python3 -B verify.py --max-order 9` for all 2,198,662 cases. Lean proves the local characterization for arbitrary finite input. The additional polynomial-time recurrence has a mathematical proof and independent finite checks.

The December 1, 2026 priority search found related private-edge and ordinary graph results and no earlier answer to the marked-tree question. Search coverage and limitations are recorded in `PROOF.md`.
