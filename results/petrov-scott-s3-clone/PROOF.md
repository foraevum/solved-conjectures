# The shifted minor of $S_3$

## Matrix and conventions

In the tensor product of the two free algebras on $(p,q)$ and $(x,y)$, Petrov and Scott use the bands

$$
 A=px,\qquad B=q(x^2-y)+(p^2-q)y,\qquad C=qpyx.
$$

The subdiagonal is $1$, the diagonal is $A$, and the next two superdiagonals are $B,C$. Rows $1,2$ and columns $2,3$ give $M=\left(\begin{smallmatrix}B&C\\A&B\end{smallmatrix}\right)$ in every $S_n$ for $n\ge3$. Section 18.5 proposes positivity for matrix minors and calls these quasi-determinants. It gives no pivot or multiplication order for an arbitrary minor. We compute the Goodman and Kerov column-ordered polynomial and the four Gelfand–Retakh quasideterminants of this block. [Petrov and Scott, Section 18.5](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/random-fibonacci-words-via-clone-schur-functions/DCE2A23F9C5382CCF04F09C2EDACCE3A) · [Goodman and Kerov, equation (5.5)](https://arxiv.org/pdf/math/9712266#page=15)

## The column-ordered polynomial

Write $X,Y$ for the generators of either tensor factor, of weights $1,2$. In Okada's right multiplication convention,

$$
 s_{\varnothing}=1,\qquad s_{2w}=s_wY,\qquad
 s_{1w}=s_w X-\left(\sum_{v\lessdot w}s_v\right)Y .
$$

The predecessors of $1w$ consist of $w$. The predecessors of $2w$ are $1w$ and each $2v$ for $v\lessdot w$. This gives the identity $\sum_{u\lessdot 2w}s_u=s_wX$ used in the Lean implementation. [Okada, slides 6 and 16](https://www.mat.univie.ac.at/~slc/wpapers/s93vortrag/okada.pdf#page=16)

The degree-four part has five words. Applying the recursion gives

| Index | Clone Schur polynomial |
| --- | --- |
| $1111$ | $X^4-YX^2-XYX-X^2Y+Y^2$ |
| $112$ | $YX^2-XYX-Y^2$ |
| $121$ | $XYX-X^2Y$ |
| $211$ | $X^2Y-Y^2$ |
| $22$ | $Y^2$ |

Let $[m]F$ denote the ordinary monomial coefficient. The functional

$$
 L(F)=2[X^4]F+[YX^2]F+[XYX]F
$$

takes value $1$ on $s_{121}$ and zero on the other four basis elements. Homogeneity makes it zero on every clone Schur function of a different weight. Consequently $L\otimes L$ extracts the coefficient of $s_{121}(p,q)\otimes s_{121}(x,y)$ in any finite expansion.

Column order gives $H=B^2-AC$. In the product $B^2$, use

$$
 B=Y\otimes X^2+X^2\otimes Y-2Y\otimes Y.
$$

Every product has a $Y^2$ factor except the two cross terms of the first two summands. Each of those has an $X^2Y$ factor. Both $Y^2$ and $X^2Y$ have $L$-value zero. On the other hand $AC=XYX\otimes XYX$, so $(L\otimes L)(AC)=1$. The desired coefficient in $H$ is therefore $-1$. The opposite word convention reverses monomials in both alphabets. This exchanges $X^2Y$ and $YX^2$, so each cross term still has a factor killed by $L$. Both $Y^2$ and $XYX$ are fixed. The coefficient remains $-1$.

## The four quasideterminants

Specialize $p=x=t,\ q=y=1$. The matrix $M$ has diagonal entries $b=2(t^2-1)$ and off-diagonal entries $a=t^2$. Its ordinary determinant is $D=b^2-a^2=3t^4-8t^2+4$. Over the field of rational functions, the quasideterminant at $(i,j)$ is $(-1)^{i+j}D$ divided by the complementary entry. All four complementary entries are nonzero polynomials, so all four rational expressions are defined generically. [Gelfand, Gelfand, Retakh and Wilson, Section 1.2](https://arxiv.org/pdf/math/0208146)

At a diagonal pivot the denominator is $b$, with $b(1)=0$ and $D(1)=-1$. At an off-diagonal pivot the denominator is $a$, with $a(0)=0$ and $D(0)=4$. In either case the denominator cannot divide the signed numerator. Indeed, a polynomial multiple of the denominator vanishes at its zero. Each specialized quasideterminant is a nonpolynomial rational function. A finite clone Schur expansion before specialization would give a polynomial afterwards, contradicting this calculation.

The negative coefficient concerns the column-ordered polynomial. The pole obstruction concerns the four standard quasideterminants. Other ordered polynomial definitions of a minor require a separate calculation.

## Lean axiom audit

```text
'PetrovScottS3.opposite_coefficient_of_schur_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.opposite_word_minor_coefficient' depends on axioms: [propext]
'PetrovScottS3.pivot_pole_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.no_cleared_quasideterminant_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.lower_eq_predecessor_sum' depends on axioms: [propext, Quot.sound]
'PetrovScottS3.schur_recursion' depends on axioms: [propext, Quot.sound]
'PetrovScottS3.dual121_on_schur' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.coefficient_of_schur_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.shiftedMinor_full_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.shiftedMinor_eq' depends on axioms: [propext]
'PetrovScottS3.larger_matrix_same_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.shiftedMinor_coefficient' depends on axioms: [propext]
'PetrovScottS3.any_expansion_has_negative_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'PetrovScottS3.no_positive_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
```
