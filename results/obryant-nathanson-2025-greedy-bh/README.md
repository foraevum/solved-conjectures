# Greedy B_h terms on residue classes

For each fixed positive index $k$, the greedy term $g_k(h)$ eventually agrees with a rational polynomial in $h$ on each residue class of a common modulus. Each constituent has degree $k-1$. The modulus and the threshold can depend on $k$.

The constant $2k!$ bounds the number of excess candidate copies in a collision. Enumerating this finite range removes the product of two unknowns from the search for the next term. The resulting digit graphs are semilinear. [Proof](PROOF.md)

| Positive index | Exact value for all positive $h$ |
|---|---|
| 1 | $1$ |
| 2 | $h+1$ |
| 3 | $h^2+h+1$ |
| 4, odd $h$ | $(h+1)^3/2$ |
| 4, even $h$ | $(h^3+2h^2+3h+2)/2$ |

Run `python3 -IB verify.py` in this directory for an independent symbolic check of the small-index formulas through index five. The script also constructs the sixth term for seven orders from 34 through 40 and compares direct multiset enumeration for orders 1 through 5. These checks complement the general proof. [Python verifier](verify.py)

The Lean theorem `greedyTerm_quasipolynomial_degree` gives a common positive modulus, an eventual threshold and one rational polynomial of the required degree on each residue. `greedyTerm_four_parity` proves the fourth-term identity directly from the greedy definition. `collision_copy_cap` bounds the unmatched copies. Run `lake env lean SolvedConjectures/OBryantNathansonBh.lean` from the Lean project. [Lean source](../../lean/SolvedConjectures/OBryantNathansonBh.lean)

The 2025 journal article poses the all-index question in §7. The fourth-term formula was proved in a separate paper. [2025 journal article](https://doi.org/10.37236/12977) · [Fourth-term theorem](https://arxiv.org/abs/2311.14021)
