# Regular partitions at the proposed log-concavity threshold

For every $k\ge26$, the log-concavity determinant of the $k$-regular partition function is **negative at 25 and positive at 26**. Its exact values depend on the modulus at the edge of this range.

| Modulus | $\Delta_k(25)$ | $\Delta_k(26)$ |
| --- | ---: | ---: |
| $26$ | $-1{,}361$ | $37{,}603$ |
| $27$ | $-2{,}936$ | $42{,}474$ |
| $k\ge28$ | $-2{,}936$ | $40{,}516$ |

Heim and Neuhauser conjecture that for $k\ge30$ the least index from which log-concavity holds forever is $26$. The formal result proves the lower bound on that index and strict log-concavity at the proposed first index. The upper bound requires controlling every later index. The modulus cutoff cannot be lowered to 29 because $\Delta_{29}(29)=-1858$. [Original paper, §4](https://doi.org/10.1007/s40993-025-00684-0)

- [Lean proof](../../lean/SolvedConjectures/HeimNeuhauserThreshold.lean), especially `delta_25`, `delta_26`, `exceptional_values`, `signs_at_25_and_26` and `threshold_lower_bound` in namespace `HeimNeuhauserThreshold`.
- [Derivation of the counts and the exceptional moduli](PROOF.md)
- [Standalone Python verifier](verify.py)

Lean checks every cell of a finite count table against the remove-one-part recurrence and proves that these values equal the cardinalities of the restricted partition sets.

From the Lean project directory, run

```sh
lake env lean SolvedConjectures/HeimNeuhauserThreshold.lean
```

From this result directory, run

```sh
python3 -B verify.py
```

## Lean verification

The module compiled in 1271.18 seconds of wall time in the sequential verification run. The standalone Python verifier exited 0. Lean printed the following axiom audit.

```text
'HeimNeuhauserThreshold.p_k_eq_p_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.delta_eq_ordinary_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.ordinary_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.modulus_26_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.modulus_27_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.delta_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.delta_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.exceptional_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.delta_25_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.signs_at_25_and_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.delta_29_at_29' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeimNeuhauserThreshold.threshold_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
