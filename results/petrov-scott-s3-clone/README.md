# A negative clone Schur coefficient in a shifted minor of $S_3$

The minor on rows $1,2$ and columns $2,3$ of Petrov and Scott's matrix has coefficient $-1$ at $s_{121}(p,q)\otimes s_{121}(x,y)$ under Goodman and Kerov's column-ordered determinant. The same submatrix occurs in every $S_n$ with $n\ge3$. For the four standard quasideterminants, a commutative specialization instead gives a pole at $0$ or $1$, precluding a finite clone Schur expansion. [Published conjecture, Section 18.5](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/random-fibonacci-words-via-clone-schur-functions/DCE2A23F9C5382CCF04F09C2EDACCE3A) · [Proof and conventions](PROOF.md)

The Lean module defines the two alphabets, the matrix entries, column-ordered minor, and Okada's recursively defined clone Schur functions. `PetrovScottS3.coefficient_of_schur_expansion` identifies the coefficient functional on every finite Schur expansion, and `PetrovScottS3.shiftedMinor_coefficient` computes its value. `PetrovScottS3.no_positive_expansion` excludes every finite expansion with nonnegative integer coefficients. `PetrovScottS3.shiftedMinor_full_expansion` reconstructs the polynomial from all of its nonzero Schur terms. Reversing the word convention in both alphabets gives the same coefficient. The four pole certificates are checked by `PetrovScottS3.pivot_pole_certificate`. [Lean source](../../lean/SolvedConjectures/PetrovScottS3.lean)

Run `python3 verify.py` in this directory. The independent standard-library verifier builds the weight-four basis from the predecessor recursion, inverts the basis matrix over exact fractions, reconstructs every monomial of the minor from its 25 Schur coefficients, and checks all four poles. [Verifier](verify.py)

To check the formal proof from the repository root, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake env lean SolvedConjectures/PetrovScottS3.lean
```
