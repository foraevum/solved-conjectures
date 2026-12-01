# The magic index of the hypersimplex \(\Delta_{3,10}\)

**The index is 3.** With \(n=10\) and \(k=2\), Question 5.9 predicts \(k+2=4\) for this uniform matroid base polytope. Its third dilation has a nonnegative expansion in the magic basis, and its first two dilations each have a negative coefficient. [Question 5.9, arXiv:2504.21395v1, April 30, 2025](https://arxiv.org/html/2504.21395v1#S5.Thmthm9)

| Dilation \(s\) | Certificate for the polynomial \(E_{3,10}(sx)\) |
|---|---|
| 1 | \(9!\,b_1=-1219392\) |
| 2 | \(9!\,b_5=-16512\) |
| 3 | \(b_0,\ldots,b_8>0\) and \(b_9=0\) |

Here \(b_i\) is the coefficient of \(x^i(1+x)^{9-i}\). The definition allows zero coefficients.

The Lean theorem `HypersimplexMagic.index_three_ten` proves the exact minimum. `HypersimplexMagic.question_5_9_false` negates the universal statement. Both start from counts of integer vectors in the dilated hypersimplex. The independent Python verifier reconstructs the polynomials by counting bounded integer compositions.

Lean 4.37.0-rc1 checked the module in 3.560 seconds. All four public theorems use only the three standard axioms listed in `PROOF.md`. `verify.py` exited 0. The December 1, 2026 search found no earlier resolution of Question 5.9 in the sources audited.
