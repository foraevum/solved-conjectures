# Proofs and certificates

## A mouse that moves once

The vertex set is $\{0,\ldots,10\}$. Take cliques on $\{0,1,2,3\}$ and $\{4,5,6,7\}$, add the edge $(0,4)$, and add the path $0,8,9,10,5$. The degrees in vertex order are $(5,3,3,3,4,4,3,3,2,2,2)$. The cat jumps at rate one and chooses each neighbor with probability $1/\deg(x)$. The graph has 17 edges, so $\pi(x)=\deg(x)/34$. On every directed edge $\pi(x)P(x,y)=1/34$. This proves detailed balance and stationarity. Lean also checks connectivity, absence of loops, and normalization of every row.

### Static hiding

Write $H_a(x)$ for the mean capture time when the cat starts at $x$ and the mouse stays at $a$. Each holding time has mean one, giving the system

$$
H_a(a)=0,\qquad H_a(x)=1+\sum_y P(x,y)H_a(y)\quad(x\ne a).
$$

Deleting the target gives $(I-P_{\rm sub})h=\mathbf 1$. The module checks every equation of the rational solution for all 11 targets. For uniqueness, let $u$ be the difference of two solutions, let $w=1+H_a$, and suppose $c=\max_x u(x)/w(x)>0$. A maximizing vertex $j$ lies off the target. There $u(j)=(Pu)(j)\le c(Pw)(j)=c(w(j)-1)<u(j)$, a contradiction. Interchanging the two solutions gives equality.

The finite sum of the probabilities of avoiding $a$ through jumps $0,\ldots,n-1$ is the truncated mean. These sums increase, are bounded by $H_a$, and satisfy the first-step recursion. Their limit solves the same system. In continuous time, integrating each Poisson weight $e^{-t}t^k/k!$ over $t>0$ gives one. Thus the integral of the continuous-time survival probability has the same value. Lean proves both representations, including the exchange of sum and integral.

| Hiding target $a$ | $\max_x H_a(x)$ | $\sum_x\pi(x)H_a(x)$ |
|---|---:|---:|
| 0 | 16 | 307/34 |
| 1, 2, 3 | 30 | 681/34 |
| 4 | 196/11 | 4057/374 |
| 5 | 265/11 | 5281/374 |
| 6, 7 | 1247/44 | 13741/748 |
| 8 | 320/11 | 8545/374 |
| 9 | 377/11 | **10585/374** |
| 10 | **378/11** | 9497/374 |

The ordered pairs attaining $378/11$ are $(1,10),(2,10),(3,10)$. Vertex 9 gives the best static hide under the stationary starting law.

### The move at time 17

Start the cat at 1. The mouse stays at 10 until clock time 17, moves to its neighbor 9, and stays there. Let $Q$ be the jump kernel killed at 10, acting on functions that vanish at 10. Set $g(x)=H_9(x)-H_{10}(x)$ off 10 and $g(10)=0$. Capture when the mouse arrives at 9 is included because $H_9(9)=0$.

For a start at $i$, the mean time already spent before the move is the integral of the pre-switch survival probability from 0 to 17. Add the expected remaining time at the surviving endpoints and subtract the same decomposition for a mouse staying at 10. The elapsed-time terms cancel, giving

$$
\mathbb E_i M-H_{10}(i)= e^{-17}\sum_{k=0}^{\infty}\frac{17^k}{k!}(Q^k g)(i).
$$

The factors $Q^k$ come from summing products of transition probabilities along paths avoiding 10. The Poisson weights allow every possible number of jumps by time 17. The Lean proof establishes the path sums, the continuous-time survival integrals, and convergence of the series.

At $i=1$, the unnormalized sum through $k=6$ is $9089612485861/456192000>0$. Every entry of $Q^7g$ is nonnegative. On the surviving vertices the smallest entry is $541427/2534400$. Positivity of $Q$ makes every subsequent term nonnegative. Hence the move strictly beats $378/11$. For a stationary start, the first seven stationary averages of $Q^kg$ are at most $5/2$. Once the vector is nonnegative, killing can only decrease its stationary average. The stationary moving mean is therefore at most $9497/374+5/2<10585/374$.

The independent Python calculation propagates the surviving distribution forward through $k=148$. The remaining unnormalized Poisson weight is at most $(17^{149}/149!)/(1-17/150)$. Multiplying that bound by $\max_x|g(x)|$ bounds the numerator error. The same tail bound encloses $e^{17}$ in the denominator. This gives $35.397753449094\le\mathbb E_1 M\le35.397753449095$ and $26.398161085201\le\mathbb E_\pi M\le26.398161085202$.

## Metropolis on complete graphs

Write $d=n-1$ for $n\ge3$. On the cyclic group of order $n$, choosing any nonzero increment uniformly gives the complete-graph proposal $K$. The geometric stopping law is $\mu_p=p\sum_{k\ge0}(1-p)^k K^k(0,\cdot)$ for $0<p<1$, with the uniform law at $p=0$. It has mass $a$ at the identity and $b$ at every other vertex, where

$$
a=\frac1n+\frac{(n-1)^2p}{n(n-p)},\qquad b=\frac{1-p}{n-p},\qquad a+db=1.
$$

From the identity, a proposal to another vertex is accepted with probability $b/a$. From a nonidentity vertex all proposals are accepted. Constants have eigenvalue 1. Functions supported off the identity with sum zero have eigenvalue $-1/d$. On functions constant off the identity the two-block kernel has off-diagonal probabilities $b/a$ and $1/d$. Its remaining eigenvalue is

$$
\lambda_2=1-\frac ba-\frac1d=1-\frac1{da}.
$$

Since $a\ge1/n$, this eigenvalue is at least $-1/d$. The eigenfunction equations exhaust the spectrum. The constant direction is simple. For $p>0$ the contrast eigenspace has $n-2$ free coordinates. At $p=0$ the two nonconstant eigenvalues coincide. With relaxation time defined by the reciprocal of the gap below 1,

$$
\tau(p)=da,\qquad \frac{\tau(1/2)}{\tau(0)}=1+\frac{(n-1)^2}{2n-1}.
$$

Lean proves strict increase in $p$ on $[0,1)$ and that the ratio exceeds any prescribed real constant for some $n\ge3$. The first result answers the decreasing-monotonicity question. The second rules out a universal bound relative to $\tau(0)$, the uniform-target benchmark identified with $\tau(\infty)$ when infinity refers to mean stopping time. [2009 problem statement](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html)

## The 12-cycle

For generators $\pm1$ and $p=1/2$, the geometric target in cyclic order is

$$
\mu=\frac{1}{2340}(1351,362,97,26,7,2,1,2,7,26,97,362).
$$

Lean checks the geometric series for this target and applies the Metropolis acceptance rule to the two neighbors at each vertex. Exact polynomial combinations of the 12 eigenvector equations eliminate the components of any candidate nonconstant eigenvector with eigenvalue at least $171/200$. The two factors used in elimination are positive throughout this interval, as their expansions about $171/200$ have positive constants and nonnegative coefficients. The proof exhibits a nonunit eigenvalue, proves the spectral maximum is attained, and identifies the uniform chain's second eigenvalue as $\sqrt3/2$. Thus

$$
\tau(1/2)<\frac{200}{29}<\tau(0)=\frac1{1-\sqrt3/2}.
$$

The Python verifier instead eliminates the rational symmetric matrix $D_\mu(P-\theta I)$ by congruence. At $\theta=171/200$ the positive, negative, and zero counts are $(1,11,0)$ for the half-parameter chain and $(3,9,0)$ for the uniform chain. It also checks the strict comparison $\tau(0)<8<\tau(1/50)$ on this same cycle.

## Lean axiom audit

The pinned Lean compiler exited 0 in 5.577 seconds with zero errors and zero warnings. All 65 public theorems were audited. The standalone Python verifier also exited 0. The compiler output follows verbatim.

```text
'CatMouse.simple_undirected' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.legal_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.P_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.P_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.stationary_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.stationary_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.detailed_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.H_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.H_le_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.H_attains_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.H_firstStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.firstStep_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.survives_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.cappedMean_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.cappedMean_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.static_mean_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.static_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.static_survival_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.poisson_gain_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.pathMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.pathMass_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.pathExpectation_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.pathExpectation_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.payoff_pathExpectation' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.survives_pathExpectation' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.wait_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.switch_gain_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.moving_beats_static' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.preSwitchTime_survival_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.continuation_by_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.meetingMean_survival_integrals' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.graph_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.total_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.walk_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.stationary_hiding_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.stationary_hiding_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.static_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.moving_beats_every_hide' depends on axioms: [propext, Classical.choice, Quot.sound]
'CatMouse.stationary_move_below_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.target_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.metropolis_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.top_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.second_is_greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.relaxation_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.strictly_increasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.half_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.ratio_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.geometric_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.contrast_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.complete_graph_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.cayley_proposal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompleteWalk.cyclic_metropolis_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.target_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.target_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.target_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.stopped_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.uniform_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.unit_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.spectral_maxima' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.uniform_second_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.relaxation_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cycle12.reverse_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound]
```
