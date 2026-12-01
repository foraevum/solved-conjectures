# A six-element counterexample to Question 7.2

The basis with labels $0,1,2$ in $U_{3,6}$ has truncated degree sequence **$(1,3,6,4)$**. Its maximal monomials are $x^3,y^3,z^3,xyz$. No finite matroid has this ordinary independence h-vector.

* [Lean source](../../lean/SolvedConjectures/SuHoOh2026.lean)
* [Proof, corank-two extension, and paving case](PROOF.md)
* [Independent Python verifier](verify.py)
* [Original definitions and questions](https://arxiv.org/html/2609.17446v2#S7)

The main Lean declaration is `SuHoOh2026.UniformSix.question_7_2_counterexample`. The predicates use a Mathlib matroid and its finite ground. The proof computes the full truncated ideal and applies `normalize_face_polynomial` to arbitrary candidate realizations.

The all-ranks declaration `CorankTwo.all_ranks_counterexample` treats every $U_{d,d+2}$ for $d\ge4$. The paving argument for Question 7.3 is given as a written proof using the published pure O-sequence theorem for paving matroids. [Paving theorem, Corollary 3.9](https://arxiv.org/abs/1008.2031)

Run the Lean command in the configured Lean project and the Python command in this result directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SolvedConjectures/SuHoOh2026.lean
```

```sh
python3 -B verify.py
```

The Python verifier constructs the fundamental circuits, enumerates the firing strata and accepted exponent vectors, and screens all 352 labelled six-point simple rank-three line systems. It checks the first corank-two example against all 202 labelled rank-two parallel-class partitions with at least two classes.
