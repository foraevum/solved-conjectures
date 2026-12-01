# Gupta's Question 14 on majority cycles

**A 34-element poset has full cycle spectrum $\{3,4\}$ and incomparable-pair spectrum $\{3\}$.** In the full majority digraph, C13 → C14 → X2 → Y3 → C13 forms a directed four-cycle. C13 < C14 is the only forced edge in this cycle. Deleting forced edges leaves two triangles and eliminates every four-cycle. The distinction answers Gupta's question negatively. [*Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements*, Question 14 (2026)](https://arxiv.org/html/2607.23926v2#S8)

The difference can grow without bound. In a family consisting of an $N$-element chain and two six-point posets, the full graph has a consecutive interval of cycle lengths growing linearly in $N$. The mathematical proof gives restricted spectrum $\{3\}$ for all sufficiently large $N$. [Construction and proof](PROOF.md)

**Tier 1 (bulletproof) for the finite negative answer to Question 14.** The majority relation counts permutations that preserve the strict order of the 34-element witness.

## Reproduce the counts

Run the following command from this directory with Python 3.9 or later. The script uses only the standard library.

```sh
python3 verify.py
```

The script checks all 561 unordered pairs by two independent recurrences, enumerates the simple cycles in the cyclic components and verifies the exact arm probabilities and median brackets used in the infinite-family proof. The finite witness has 4,225,719 linear extensions. [Python verifier](verify.py)

## Lean statements

`extensionWordEquiv` identifies order-preserving rank permutations with the enumerated words. `card_linear_extensions_before` proves the pairwise count for every pair of vertices. `linear_extension_spectra` gives both spectra using these permutation counts, and `question14_counterexample_linear_extensions` states the total and the four-cycle discrepancy directly.

The infinite-family theorem `unbounded_missing_lengths` provides arbitrarily long intervals of missing cycle lengths. The corollary `all_large_chain_lengths` gives a missing 25-cycle for every chain length at least 204,004,488. The proof bounds restricted cycles by 24 using the twelve arm vertices as a vertex cover and proves full cycles of unbounded length by integer shuffle counts. The sharper eventual restricted spectrum in the written proof uses the median ordering of all twelve arm vertices.

From the repository's `lean` directory, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/GuptaPosetQ14.lean
```

The file includes `#print axioms` commands for the principal results. [Lean source](../../lean/SolvedConjectures/GuptaPosetQ14.lean)

## Kernel axiom reports

Lean 4.37.0-rc1 checked the module in 34.85 seconds of wall time, including Lake startup. Both the Lean command and the independent Python verifier exited 0.

```text
'GuptaPosetQ14.all_large_chain_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.growing_full_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.unbounded_missing_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.full_iff_path_majority' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.witness_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.discrepancy_for_witness_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.total_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.finite_spectra' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.question14_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.prefixWords_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.extensionWordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.extensionWordEquiv_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.cycle_length_of_vertex_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.cycle_from_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.pre_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.post_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.witnessOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.card_linear_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.card_linear_extensions_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.linear_extension_spectra' depends on axioms: [propext, Classical.choice, Quot.sound]
'GuptaPosetQ14.question14_counterexample_linear_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
```
