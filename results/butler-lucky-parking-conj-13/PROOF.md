# Proof of the lucky-spot formula

Let *L*<sub>n,j</sub> count the successful preference words of length *n* with lucky spot *j*. Write *r* = *n* − *j* + 1. For 1 ≤ *j* ≤ *n*,

$$
L_{n,j}=\frac{j+1}{2j}(n+1)^{n-1}-r^{\,r}f_j(n),
$$

$$
f_j(n)=\frac{1}{2j}\sum_{h=1}^{j-1} h^{h-1}(j-h)^{j-h-1}
 \binom{n}{h-1}\binom{n-h}{j-h-1}.
$$

The first unoccupied spot in a shorter street accounts for each summand. The sum has positive leading coefficient and degree *j* − 2 for *j* ≥ 2. At *j* = 1 the sum is empty and spot 1 is always lucky. Exact checks cover all 2,080 pairs with *n* ≤ 64.

## Counting a lucky spot

Cars enter in label order. A car with preference *p* takes the first vacant spot at or to the right of *p*. All *n* cars must park in the initially empty street [1, *n*]. A spot is lucky if its occupant preferred it. The published conjecture predicts this polynomial correction and a rational multiple of *e*<sup>−j</sup> in the limiting probability. [Butler and coauthors, §3](https://arxiv.org/html/2412.07873v1#S3)

### A shorter street with overflow

For 0 ≤ *s* ≤ *t*, the number of words for which *s* cars park in *t* spots is

$$
P(s,t)=(t+1-s)(t+1)^{s-1},\qquad P(0,t)=1.
$$

To see this, park on a circle of *t* + 1 spots. Each of the (*t* + 1)<sup>s</sup> words leaves *t* + 1 − *s* vacant spots. Count pairs of a word and a marked vacant spot. Rotation makes each possible marked spot equally frequent. Marking the last spot cuts the circle into a linear street, since no car could have reached that spot while it was empty. In particular let *P*<sub>n</sub> = *P*(*n*,*n*) = (*n* + 1)<sup>n−1</sup>, with *P*<sub>0</sub> = 1.

Now give *m* ≥ *j* cars preferences in [1, *j*], discarding cars that pass *j*. The fate of spot *j* is decided within the first *j* cars. To make it lucky, some *s* ≤ *j* − 1 earlier cars must all park on [1, *j* − 1], and the next car must prefer *j*. In a uniform word these disjoint possibilities give

$$
\alpha_j=\sum_{s=0}^{j-1}\frac{P(s,j-1)}{j^{s+1}}
         =\sum_{s=0}^{j-1}\frac{j-s}{j^2}=\frac{j+1}{2j}.
$$

### The first empty spot

Write *U*<sub>j</sub>(*m*) for the number of these words that fill [1, *j*], and *V*<sub>j</sub>(*m*) for the number that fill it with spot *j* lucky. If a word leaves a hole, its first hole *h* satisfies 1 ≤ *h* < *j*. Indeed, if the last spot remained vacant, no car could have passed it and at most *j* − 1 cars could have parked, contradicting *m* ≥ *j*. Exactly *h* − 1 cars preferred spots left of *h* and filled them. Nobody preferred *h* or crossed it. The other preferences lie in the *q* = *j* − *h* spots to its right. Thus the number of words with first hole *h* is

$$
C_h(m)=\binom{m}{h-1}P_{h-1}q^{m-h+1}.
$$

Every interleaving works. The right subword has *m* − *h* + 1 ≥ *q* letters, so a fraction α<sub>q</sub> makes its last spot lucky. Subtracting the hole classes from the unrestricted words yields the exact correction

$$
\alpha_j U_j(m)-V_j(m)=\sum_{h=1}^{j-1}(\alpha_{j-h}-\alpha_j)C_h(m).
$$

## From the first hole to the polynomial

Let *m* count the preferences in [1, *j*]. A square street parks successfully exactly when at least *k* cars prefer [1, *k*] for each *k*. Necessity follows by counting the first *k* occupants. For sufficiency, if a first hole *h* remains, exactly *h* − 1 cars preferred [1, *h*], contradicting the condition at *h*.

For thresholds *k* ≤ *j*, these inequalities say that the left subword fills [1, *j*] when overflow is discarded. This follows by the same first-hole argument, for any number of cars. For *k* ≥ *j*, the equivalent inequalities say that at most *n* − *k* cars prefer the suffix [*k* + 1, *n*]. Only the right subword contributes. On any shorter street such suffix bounds characterize successful parking: if some car overflows, take the rightmost final hole. Every spot beyond it is occupied by a car preferring beyond it, and at least one additional car preferring beyond it overflowed. If no hole remains, the number of processed cars exceeds the street's capacity. Thus global success is equivalent to the left subword filling its street and the right subword parking successfully. Right-side traffic cannot reach spot *j*, so the left subword also decides whether *j* is lucky. The number of choices of interleaving and right preferences is therefore

$$
W_m=\binom{n}{m}P(n-m,n-j)=\binom{n}{m}(m-j+1)r^{n-m-1}.
$$

Summing *W*<sub>m</sub>*U*<sub>j</sub>(*m*) gives *P*<sub>n</sub>. Summing *W*<sub>m</sub>*V*<sub>j</sub>(*m*) gives *L*<sub>n,j</sub>. For one fixed hole, put *q* = *j* − *h*, *N* = *n* − *h* + 1 = *q* + *r*, and *t* = *m* − *h* + 1. Using the binomial rule for nested choices, the contribution to α<sub>j</sub>*P*<sub>n</sub> − *L*<sub>n,j</sub> is

$$
(\alpha_q-\alpha_j)\binom{n}{h-1}P_{h-1}
\sum_{t=q+1}^{N}(t-q)\binom{N}{t} q^t r^{N-t-1}.
$$

Define *D*<sub>t</sub> = C(*N* − 1, *t* − 1) *q*<sup>t</sup>*r*<sup>N−t</sup>, with *D*<sub>N+1</sub> = 0. The summand is *D*<sub>t</sub> − *D*<sub>t+1</sub>, since *tr* − (*N* − *t*)*q* = *N*(*t* − *q*). The sum equals C(*N* − 1, *q*) *q*<sup>q+1</sup>*r*<sup>r−1</sup>. Finally,

$$
\alpha_q-\alpha_j=\frac{h}{2jq},\qquad
\frac{1}{r}\binom{n-h}{q}=\frac{1}{q}\binom{n-h}{q-1},
\qquad hP_{h-1}=h^{h-1}.
$$

Substitution gives exactly *r*<sup>r</sup>*f*<sub>j</sub>(*n*) above. For fixed *j* ≥ 2 each product of binomial polynomials has degree (*h* − 1) + (*j* − *h* − 1) = *j* − 2 and positive leading coefficient. In particular, writing that coefficient as *r*<sub>j</sub>,

$$
r_j=\frac{1}{2j}\sum_{h=1}^{j-1}
\frac{h^{h-1}(j-h)^{j-h-1}}{(h-1)!(j-h-1)!},
\qquad \lim_{n\to\infty}\frac{L_{n,j}}{P_n}=\alpha_j-r_j e^{-j}.
$$

Indeed *f*<sub>j</sub>(*n*)/(*n* + 1)<sup>j−2</sup> tends to *r*<sub>j</sub>, and (1 − *j*/(*n* + 1))<sup>n−j+1</sup> tends to *e*<sup>−j</sup>. The empty correction gives the first-spot limit 1. This completes the count, the exact-degree assertion for *j* ≥ 2, and the asymptotic assertion.



For the sixth spot, the first case beyond the five formulas in the journal article, the sum gives

$$
12 f_6(n) = 115n^4-920n^3+2436n^2-2384n+625.
$$

Its leading coefficient is $115/12$. Thus $L_{6,6}=7776$ and the limiting probability is $(7-115e^{-6})/12$.

### Splitting at the last arrival

Suppose the last car parks at *k*. Immediately beforehand, *k* is a barrier between two full independent streets of lengths *a* = *k* − 1 and *b* = *n* − *k*. Choose which *a* of the first *n* − 1 labels parked on the left. The last preference can be any of 1 through *k*. If the marked spot is *k*, only preference *k* makes it lucky. Consequently, sum over *k* the factor C(*n* − 1, *a*) times the applicable entry below.

| Location of *j* | Contribution before the shuffle factor |
|---|---|
| *j* < *k* | *k* · *L*<sub>a,j</sub> · *P*<sub>b</sub> |
| *j* = *k* | *P*<sub>a</sub> · *P*<sub>b</sub> |
| *j* > *k* | *k* · *P*<sub>a</sub> · *L*<sub>b,j−k</sub> |

This recurrence reproduces every closed-form count through *n* = 64. Literal preference simulation independently checks through *n* = 7 in the accompanying Python verifier. Substituting *j* = *n* − 1 in the theorem also gives a finite sum for the penultimate column in the authors' Question 15. Its nine displayed values agree. [OEIS A374533](https://oeis.org/A374533)
