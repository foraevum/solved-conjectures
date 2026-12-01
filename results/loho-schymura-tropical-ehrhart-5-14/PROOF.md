# Computing the first tropical Ehrhart coefficient

For the normalized max-plus hull $P$ of a matrix $M$, the tropical Ehrhart function at integer base $b\ge2$ and dilation $k\ge0$ counts ordinary lattice points in $b^k\exp_b(P)$. Write $s=b^k$. Conjecture 5.14 bounds the growth $\lim_{b\to\infty}\log_b |c_i(b)|$ of its coefficient of $s^i$ by the largest tropical $i$-minor. For $i=1$ this minor is simply the largest entry. [Definitions and conjecture](https://doi.org/10.1007/s40687-020-00228-1)

## Recovering the hull

Take $v=(1,0,1)$ and add to it the four columns $(0,0,0),(1,0,0),(1,1,0),(1,1,1)$. A normalized tropical combination takes their coordinatewise maximum after adding weights with maximum zero. Subtracting $v$, every resulting point satisfies $0\le u_3\le u_2\le u_1\le1$. Conversely the weights $0,u_1-1,u_2-1,u_3-1$ realize any such point. All matrix entries are nonnegative integers and the maximum is 2.

## Counting by height

Take any positive integer $s$, and put $L=(b-1)s$. Exponentiate each coordinate of the hull in base $b$, multiply by $s$, and subtract $s(b,1,b)$. This integer translation puts the region in the form

$$
0\le y_3/b\le y_2\le y_1/b\le L.
$$

At height $y_2=j$, there are $bj+1$ choices for $y_3$ and $b(L-j)+1$ choices for $y_1$. Summing the product gives

$$
E_b(s)=\frac{b^2(L^3-L)}6+(bL+1)(L+1).
$$

Indeed, the summand is $b^2j(L-j)+bL+1$, and $\sum_{j=0}^L j(L-j)=(L^3-L)/6$. In particular $E_b$ agrees with the tropical count at every $s=b^k$. These values uniquely determine the polynomial for each fixed $b\ge2$.

## The violated inequality

The coefficient of $s$ is $(b-1)(1+b-b^2/6)$. Thus $6c_1(b)=-b^3+7b^2-6$. Since $|c_1(b)|/b^3\to 1/6$, the logarithm of this ratio stays bounded while $\log b\to\infty$. Consequently $\log_b|c_1(b)|\to3$. The conjectured upper bound for this matrix is 2.
