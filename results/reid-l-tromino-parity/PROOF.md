# Parity on a rectangle

Let the board be the cells $(x,y)$ with $0\le x<w$ and $0\le y<h$, where $w,h>0$. An L-tromino occupies three corners of a $2\times2$ box of cells. A tiling is an unordered collection of placements covering each cell exactly once.

For a given tiling, let $k$ be the first positive column boundary that no tile crosses. The outer right edge guarantees that $k$ exists. Reflect the tiles in columns $0,\ldots,k-1$ about the vertical midline of that slab. The tiles to the right still fit because none crosses the cut.

The boundary at $k$ stays clear. For each $0<i<k$, some tile originally crossed boundary $k-i$. Its image crosses boundary $i$. The reflected tiling therefore selects the same $k$, and a second reflection recovers the original tiling.

**The reflection has no fixed tiling.** It reverses which side of each tile contains the cell on its one-cell row. If $k$ is odd, take the tile covering the bottom cell of the middle column. Its distinct image covers the same cell. If $k$ is even, some tile crosses the internal boundary $k/2$. Its two-cell row lies symmetrically across the midline, so its distinct image covers the same two cells. In either case, a fixed tiling would cover a cell twice.

The tilings fall into pairs. In Lean, `ReidLTromino.rectangle_even` proves divisibility by two for arbitrary positive dimensions, and `ReidLTromino.widths_ten_twelve` specializes it to widths 10 and 12. The verifier enumerates both members of every pair on seven small boards. It also computes independent exact counts for both requested widths at heights 1 through 8.

## The scaled L and its transfer certificate

Reid defines $L_{m,n}$ as the bottom $n$ rows of width $2m$ followed by $n$ rows of width $m$, aligned on the left. Let $V_w(h)[S]$ be the parity of the tilings of $h$ complete rows of width $w$ together with the cells $S$ of the next row. Thus $V_w(0)$ has only the empty-mask bit set. The four tile orientations give a linear row transfer over $\mathbf F_2$. [Reid, *Parity and tiling by trominoes*, §3](https://ajc.maths.uq.edu.au/pdf/40/ajc_v40_p115.pdf)

Use the first narrow row as an interface. Tiles meeting the $n-1$ rows above it cover a mask $S$ in the interface row. The remaining tiles meet the $n$ wide rows and fill exactly the complementary mask there. Each tile spans two rows, so this assignment is unique. With $U=\{0,\ldots,m-1\}$, gluing the two partial tilings gives

$$
T(m,n)\bmod 2
= \sum_{S\subseteq U} V_m(n-1)[S]\,V_{2m}(n)[U\setminus S].
$$

The verifier packs a vector into an integer, with bit $S$ representing the coefficient of mask $S$. It sweeps the boxes of a row from left to right. In each box one may place no tile or exactly one of the four three-corner tiles. Occupied cells cannot be covered again, and the upper-left cell must be covered when it leaves the sweep. The two carry planes implement these moves in parallel. The program independently compares their output with direct enumeration for *every* incoming mask at widths 1 through 6. A separate exact-cover count checks the seam formula for all $1\le m,n\le4$, including $T(4,4)=409$.

Number the four corners of a box as upper left, upper right, lower left and lower right. The last corner has no incoming occupation. Let $s=a+2b+4c$ encode the first three occupation bits. After placing a legal tile or leaving the box alone, retire the upper-left cell and record lower left $+\,2\,\text{upper right}+4\,\text{lower right}$. Deleting each of the four possible corners gives the following complete table.

| Incoming $s$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Possible outputs | 3, 6, 5 | 0, 7 | 7 | 2 | 7 | 1 | none | 3 |

Every tile has a unique bounding box, and two tiles in the same box would overlap. Requiring each cell to be covered when it retires gives a bijection between successful sweeps and tilings. In the packed implementation, different assignments to the other frontier bits occupy disjoint lanes. The same eight-state update acts in each lane. Contributions to the same bit add by exclusive-or. At the right edge only states with the final upper cell occupied survive.

| $m$ | Equal narrow frontiers | Exponents $E$ of the wide identity | Initial heights |
|---|---|---|---|
| 10 | $V_{10}(5)=V_{10}(11)$ | 10, 16, 40, 58, 64, 76, 82, 88, 94, 100 | 1 through 100 |
| 12 | $V_{12}(4)=V_{12}(8)$ | 34, 40, 42, 52, 58, 60, 64, 72, 78, 80, 82, 84, 92, 94, 96, 98, 100, 106, 108, 112 | 1 through 224 |

For each row of the table the program checks $\sum_{e\in E}V_{2m}(e)=0$ on the complete frontier. For width 12 it also checks the identity for the doubled exponents directly. Use $D=E$ at width 10 and $D=2E$ at width 12. The elements of $D$ have the same residue modulo the narrow period (6 or 4), and every $e-1$ lies in the periodic range. After any shift $t\ge0$, the same narrow seam functional therefore applies at every height $t+e$. Applying the wide transfer $t$ times to the vector identity and pairing with that functional yields

$$
\sum_{e\in D} T(m,t+e)=0 \pmod 2.
$$

The term at $t+\max D$ is determined by earlier heights. The verified initial segment of zero parities proves all later ones by strong induction. The Lean theorems `ReidLTromino.ScaledL.width10_transfer_even` and `ReidLTromino.ScaledL.width12_transfer_even` apply this deduction to the packed transfer. A numerical evaluator proposes the next packed state. At each row the Lean kernel checks an equality between the actual transfer of the previous state and that proposed value. Separate kernel-checked equalities assemble the wide residual, the narrow period and the initial seam pairings. The shift and all-height induction use `ReidLTromino.seam_zero_of_transfer_certificate`.

The scaled-L statements use the row-transfer definition of parity. The geometric identification with exact covers is the gluing bijection above. The rectangle statements use the cardinality of an explicit finite type of geometric tilings.

## Lean axiom audit

```text
'ReidLTromino.rectangle_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReidLTromino.widths_ten_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReidLTromino.seam_zero_of_transfer_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReidLTromino.ScaledL.local_transition_table' depends on axioms: [propext, Classical.choice]
'ReidLTromino.ScaledL.local_box_matches_placements' depends on axioms: [propext, Classical.choice]
'ReidLTromino.ScaledL.width10_transfer_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReidLTromino.ScaledL.width12_transfer_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```
