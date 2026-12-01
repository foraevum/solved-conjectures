# Proof for a single cut in a polygon

## From the cluster variable to the recurrence

Take an arbitrary initial triangulation of a convex polygon and orient the target arc from a boundary vertex $s$. A single lamination separates the vertices into two boundary intervals. Starting after $s$, the color-1 vertices form one consecutive block, while $s$ has color 0. For vertices $i,j$, let $d_{ij}$ be 1 when their colors differ and 0 otherwise. This is the minimal intersection number with the lamination, including for boundary sides.

The tropical lambda length of $ij$ is $q^{-d_{ij}/2}$. Substitute the ordinary lambda lengths $q^{-d_{ij}/2}X_{ij}$ into Ptolemy's relation and specialize every initial and boundary side value $X_{ij}$ to 1. For cyclic vertices $s,a,j,b$ with the three sides of triangle $ajb$ initial, the result is

$$
X_{sj}=q^u X_{sa} + q^v X_{sb},\qquad
2u=d_{sj}+d_{ab}-d_{sa}-d_{jb},\qquad
2v=d_{sj}+d_{ab}-d_{sb}-d_{aj}.
$$

The identification of these normalized variables with the geometric-type seed and its mutations is Fomin and Thurston's Theorem 15.6. Kang, Lee and Lim's Definition 20 specifies the specialization. [Fomin and Thurston, §§14–15](https://arxiv.org/html/1210.5569v2#S15) · [Kang, Lee and Lim, v4](https://arxiv.org/html/2508.04396v4#S5)

An initial target gives 1. Otherwise take the first triangle traversed by the target. Its two sides incident to $s$ give initial endpoint values $(1,1)$. Behind its opposite side $ab$, the adjacent triangle has a third vertex $j$ between $a$ and $b$. Its remaining sides bound triangulations of the intervals $[a,j]$ and $[j,b]$. This gives the recursive type `Triangulation`. Following the unique subtree containing the target vertex gives `arcValue`. Subpolygons on the other side of the starting triangle contribute no variables to this computation.

When both endpoints have the same color, the new value is their sum. If the endpoints have different colors, call their values $O$ at color 0 and $I$ at color 1. The new value is $O+I$ at color 0 and $I+qO$ at color 1. The computation of the two exponents from the cut is `update_eq_normalized_ptolemy`. The impossible alternating pattern would require a color-0 vertex between two color-1 vertices.

## Excluding nonreal and nonnegative zeros

Fix $z$ with nonzero imaginary part. For complex numbers $a,b$ put

$$D(a,b)=\operatorname{Im}(z)\bigl(\operatorname{Re}(a)\operatorname{Im}(b)-\operatorname{Im}(a)\operatorname{Re}(b)\bigr).$$

In particular $D(a,za)=\operatorname{Im}(z)^2 |a|^2>0$ for $a\ne0$. During a mixed-color stretch the invariant is $O,I\ne0$, $D(O,I)\ge0$ and $D(I,zO)\ge0$. Positive real initial endpoint values satisfy it. Both pairs $(O,I)$ and $(I,zO)$ have nonzero nonnegative linear combinations whenever at least one scalar is positive. For the first pair, if $uO+vI=0$, taking $D(\cdot,zO)$ forces $u=0$, then $v=0$. For the second, taking $D(O,\cdot)$ first forces $v=0$.

Keeping both colors replaces $O$ by $O+I$ or $I$ by $I+zO$. Bilinearity and $D(a,a)=0$ preserve both inequalities, and the linear-combination argument preserves nonvanishing. When an update first produces two endpoints of the same color following a mixed state, the interval between those endpoints is monochromatic. Its endpoint pair is either $(O,O+I)$ or $(I,I+zO)$. It therefore still has nonvanishing nonnegative combinations. Every subsequent update is ordinary addition. Before the first mixed state all endpoint values are positive integers. This proves the nonvanishing claim for every strip length and for either sign of the imaginary part. Substitution of any real $z\ge0$ gives strictly positive values by induction on the same recurrence.

## From the roots to the coefficients

The normalized polynomial $p$ has natural coefficients. The fundamental theorem of algebra and the root result factor its real image into a positive leading coefficient times factors $X+r$, with $r>0$. Extend the real coefficients $a_i$ by zero outside the support and let $i\le j$. The two-by-two inequalities $a_i a_{j+1}\le a_{i+1}a_j$ hold for a constant. Upon multiplication by $X+r$, the new coefficients are $b_i=a_{i-1}+ra_i$. Expand $b_{i+1}b_j-b_i b_{j+1}$. The terms in $1$ and $r^2$ are old minors. For $i<j$ the coefficient of $r$ is nonnegative because

$$a_{i-1}a_{j+1}\le a_i a_j\le a_{i+1}a_{j-1}.$$

At $i=j$ the desired inequality is equality. Induction on the multiset of roots gives all the minors. Taking $j=i+1$ proves log-concavity. Let $m$ be the first index at which $a_{m+1}<a_m$, which exists since $a_d>0=a_{d+1}$. Applying the minors with $i=m$ shows $a_{k+1}\le a_k$ for every $k\ge m$, proving unimodality.

## Matchings, the continuant and the formal boundary

For crossed tiles in order, the perfect matchings of the snake graph are represented by the order ideals of its fence. The two partial sums are the weights of ideals excluding and including the last tile. For a new tile of weight $w$, their updates are $(A+B,wB)$ for an upward relation and $(A,w(A+B))$ for a downward relation. The formal theorem `matching_transfer_word` derives these updates by enumerating admissible membership choices for every tile and for arbitrary word length. In the disk specialization, use $w=q^{b_i}$ at shear coordinate $b_i$ and shift the minimum exponent to zero. [Kang, Lee and Lim, §3](https://arxiv.org/html/2508.04396v4#S3)

In the mixed-color Ptolemy transfer, consecutive updates of the same endpoint give an upper or lower shear, respectively of weight 1 or $q$ per step. Group consecutive updates and let $c_i$ be the sum of their weights in run $i$. Successive runs alternate endpoints, so the updated values obey $K_{i+1}=K_{i-1}+c_i K_i$. The identity `continuant_transfer` proves this for arbitrary coefficients and boundary data. The real-root proof uses the colored Ptolemy recurrence directly.

The two recurrences use the same crossed diagonals. Write $a,b$ for the ordered endpoints of a crossed diagonal, $c$ for the next triangle's third vertex, and $d$ for the preceding triangle's third vertex. For the first diagonal take $d=s$. Its shear is

$$
b_i=\frac{d_{cb}+d_{da}-d_{ac}-d_{bd}}{2}.
$$

The two opposite-side crossing patterns give $+1$ and $-1$. All remaining patterns give zero. For the first tile, $b_1=v_1-u_1$. If the lower endpoint changes at tile $i$, the next shear is $v_{i+1}-u_{i+1}-v_i$. If the upper endpoint changes, it is $v_{i+1}-u_{i+1}+u_i$. The identities follow from the cut colors of the four vertices.

At tile $i$, let $(A_i,B_i)$ be the current Ptolemy endpoint values. The two partial fence sums equal

$$(q^{\lambda_i+u_i} A_i,\ q^{\lambda_i+v_i} B_i).$$

Initially $A_1=B_1=1$ and $\lambda_1=-u_1$. On a lower-endpoint change the fence recurrence gives a new shift $\lambda_{i+1}=\lambda_i-u_{i+1}$. On an upper-endpoint change it gives $\lambda_{i+1}=\lambda_i+u_i-u_{i+1}$. At the last tile the sum over all fence ideals is therefore $q^{\lambda_i}X_{st}(q)$. Since the normalized polynomial has positive constant term, $\lambda_i$ is the minimum exponent in the fence sum. The theorem `triangulation_matching_formula` constructs a crossing path from the triangulation and proves the identity at every nonzero argument in every field. In particular it applies at the indeterminate of the rational function field.

Lean starts with recursive polygon triangulations and the explicit normalized exchange formula. The identification with marked disks and geometric cluster mutation uses Fomin and Thurston's normalized lambda lengths. The interpretation of the weighted fence ideals as perfect matchings of the snake graph uses the published matching correspondence. The arithmetic identity between the two models is formalized for arbitrary triangulations. The verifier also compares each half-shear with the corresponding extended-seed row entry and each computed shift with the minimum exponent of the independently enumerated fence sum. The stronger normalized Newton inequalities follow from the negative-root factorization and are checked in the verifier. The coefficient inequality proved in Lean is ordinary log-concavity. [Musiker and Schiffler](https://arxiv.org/abs/0810.3638) · [Kang, Lee and Lim, §3](https://arxiv.org/html/2508.04396v4#S3)

## The discrepancy in Example 6

In ascending order, Example 6 prints $(2,5,9,12,11,10,6,4,2)$. Its degree-six coefficient gives $6^2=36<10\cdot4=40$. The TikZ source sets the polygon size to 12 and draws the target from vertex 6 to vertex 11. In that drawing, label the start vertex 0 and number counterclockwise. The target is $(0,5)$, and the curve ends on sides $(11,0)$ and $(5,6)$. The crossed diagonals, in order, are $(1,11),(1,10),(1,9),(2,9),(2,8),(3,8),(4,8),(4,7),(4,6)$. Their exchange polynomial is $5+22q+26q^2+8q^3$. Both polynomials give 61 at $q=1$. This arithmetic discrepancy concerns the printed example. [Example 6](https://arxiv.org/html/2508.04396v4#S5.SS1) · [Authors’ figure source](https://arxiv.org/src/2508.04396v4) · [Exact reconstruction](verify.py)
