# Seven deletions

Let $I=\{0,\ldots,n-1\}$ and $m=n-1$. Both possible sums and differences occupy intervals of size $2m+1$. Every difference below is an integer, so the two signs count separately.

## Why six deletions cannot suffice

Suppose $A\subseteq I$ has at most six holes. For a missing difference $1\le d\le m$, the $m-d+1$ pairs $(i,i+d)$ all meet a hole. Each hole occurs in at most two pairs. If $n\ge24$, this gives $m-d\le11$ and $2(m-d)<m$. Now the left and right endpoints of the pairs form disjoint intervals, so each hole can kill only one pair. Thus $m-d\le5$.

Write $L=A\cap[0,5]$ and $R=(m-A)\cap[0,5]$, with $|L|+|R|\ge6$. For a fringe $D$ put $P(D)=D\cup[6,11]$, and write $c_w(T)=|T\cap[0,w-1]|$. The finite inequality
$$
c_{12}(P(L)+P(L))+c_{12}(P(R)+P(R))
\le 12+2c_6(L+R)
$$
holds for all eligible pairs of six-bit masks. Padding gives an upper bound on the sums present at each end, even if exterior positions of $I$ are missing. The number of missing signed differences is $2(6-c_6(L+R))$ whenever every positive difference of offset at least six is present. The disjoint twelve-position ends of the sum interval already miss at least that many sums. This rules out sum dominance.

For $16\le n<24$, consider a missing difference $d>0$ with $d+6<n$. Seven disjoint pairs of that difference already force seven holes. In the remaining cases scan the pairs $(i,i+d)$. Whenever both endpoints remain, branch on which one is a hole. At six deletions the surviving superset must equal the original candidate. Direct calculation checks that it either realizes $d$ or has at least as many differences as sums. If there is no such missing $d$, the same padded fringe inequality applies. The Python checker independently enumerates all subsets with at most seven holes through $n=27$.

## Attainment

At $n=16$ one witness is $I\setminus\{2,4,5,6,9,10,12\}$. For $n\ge17$, use
$$
I\setminus\{1,4,5,6,m-3,m-4,m-6\}.
$$
The seven holes are distinct. The sumset contains every allowable sum except $1$, and neither sign of $m-6$ occurs as a difference. Hence $|A+A|>|A-A|$. The two bounds give maximum cardinality $n-7$ for every $n\ge16$.

## The four extremizers

For $n\ge28$, trim unoccupied endpoints and translate the minimum to zero. With $e$ exterior holes and $h\le7-e$ internal holes, the new diameter is at least $4h-1$. The pair argument confines missing positive differences to offsets at most $h-1$. Let $s$ be the largest missing offset and take the two occupied fringes through $s$. Both contain zero. Necessarily $s\notin L+R$ and
$$
c_{s+1}(L+L)+c_{s+1}(R+R)>2c_{s+1}(L+R).
$$
Enumerating the finite fringe pairs under the seven-hole budget leaves four ordered pairs, all with $s=6$ and all using every hole in the fringes. In particular $e=0$. The left and reflected right hole sets are

| Left holes | Reflected right holes |
|---|---|
| $\{1,4,5,6\}$ | $\{3,4,6\}$ |
| $\{2,4,5,6\}$ | $\{3,5,6\}$ |

The other two are their reflections. For each pattern the two ends of the sum interval through depth 13 miss one sum altogether. Each deeper sum has at least eight disjoint unordered representations in the full interval, so it survives seven holes. Both signs of $m-6$ are missing. Direct enumeration gives the same four sets for $19\le n\le27$. The counts at $n=16,17,18$ are six, ten, and eight, respectively.

The published problem is Conjecture 1.3 in [Integers 20, A87 (2020)](https://math.colgate.edu/~integers/u87/u87.pdf). The order-six fringe patterns also appear in [Sets Characterized by Missing Sums and Differences, §2](https://arxiv.org/abs/0911.2292).
