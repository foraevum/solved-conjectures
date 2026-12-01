# Parity of L-tromino tilings

Every rectangle of positive width and height has an even number of L-tromino tilings. In particular this holds at widths 10 and 12, at every positive height. The Lean theorem pairs distinct tilings of the labeled board by reflecting a slab. All four orientations are allowed. This rectangle result also follows from Lemma 3.1 of the original paper. [Reid, *Parity and tiling by trominoes*](https://ajc.maths.uq.edu.au/pdf/40/ajc_v40_p115.pdf)

Reid's Conjecture B concerns a scaled L, formed from three $m\times n$ rectangles. A $1\times1$ rectangle has zero tilings, while the corresponding scaled L has one. For the scaled L at widths 10 and 12, Lean checks a complete binary transfer certificate and proves zero seam parity at every positive height. The proof document gives the counting bijection between this seam and geometric tilings of the scaled L. The Python verifier independently checks the frontiers and initial seam pairings.

- [Proof and certificate data](PROOF.md)
- [Lean module](../../lean/SolvedConjectures/ReidLTromino.lean)
- [Standalone verifier](verify.py)

Run `python3 -IB verify.py` with Python 3.10 or later. From the Lean project directory, check the module with

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/ReidLTromino.lean
```
