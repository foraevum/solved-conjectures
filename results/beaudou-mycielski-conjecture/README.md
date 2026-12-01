# A generalized Mycielski homomorphism bound

For every integer $k\ge 1$, every finite graph of treewidth at most two and odd girth at least $2k+1$ has a homomorphism to the level-$k$ generalized Mycielski graph of the cycle of length $2k+1$. Bipartite and disconnected source graphs are included.

The conjecture is item 2 of Section 8. The source class has two equivalent descriptions, by exclusion of a four-clique minor and by a partial 2-tree construction. The Lean statement uses the construction, as in Theorem 9 of the paper. Odd girth is expressed as a lower bound on the length of every odd closed walk. [Original statement and Theorem 9](https://arxiv.org/html/1610.03999)

The main declaration is `BeaudouMycielski.mycielski_homomorphism_bound`. Its conclusion is a Mathlib graph homomorphism to the graph with the specified layers and apex. [Lean source](../../lean/SolvedConjectures/BeaudouMycielski.lean) · [Proof](PROOF.md)

Run `python3 verify.py` for an independent finite check over $1\le k\le16$. An optional positive integer changes the upper limit. The verifier builds the height graph, checks its interval cover and distances, and enumerates the ordered local extension conditions. Running `python3 verify.py 30` checks 128,924,784 ordered extension conditions through $k=30$.

From the repository's `lean` directory, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/BeaudouMycielski.lean
```

## Kernel axiom reports

```text
'BeaudouMycielski.partialTwoTree_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
'BeaudouMycielski.chord_unit_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
'BeaudouMycielski.chordLabel_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'BeaudouMycielski.chordExtensionSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
'BeaudouMycielski.mycielski_homomorphism_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
