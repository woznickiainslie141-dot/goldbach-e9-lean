# Rough Möbius layers and Dickman–Buchstab identities

This note extracts the exact parity decomposition and the density identities from the December 3 Landau–Siegel sign-reversal manuscript. These are algebraic and integral identities. The exceptional-zero response of a prime-pair average involves additional arithmetic estimates.

## Exact arithmetic decomposition

For even $N\geq4$ and $0<\theta<1$, sum $\mu(N-p)$ over primes $p<N$ for which $P^-(N-p)>N^\theta$, with $P^-(1)=+\infty$. Denote this sum by $S_\theta(N)$. Let $R_j(N;y)$ count expressions $N=p+q_1\cdots q_j$ with $p$ prime and $y<q_1<\cdots<q_j$ prime. Then

```math
S_\theta(N)=\mathbf 1_{\{N-1\,\mathrm{prime}\}}+
\sum_{1\leq j<1/\theta}(-1)^jR_j(N;N^\theta).
```

Indeed a squarefree product of $j$ primes above $N^\theta$ exceeds $N^{j\theta}$, so it is less than $N$ only when $j\theta<1$. The factors of a squarefree integer in the count are unique in increasing order. The Möbius function kills the other positive integers except for $1$, which contributes the displayed indicator.

In particular, for $1/5\leq\theta<1/3$, strict negativity of $S_\theta(N)$ implies $R_1+R_3>0$ and hence a prime plus either one prime or a product of three distinct primes. For $1/3\leq\theta<1$, strict negativity forces $R_1>0$.

## Continuous layer densities

For $v>1$ define $D_1(v)=1$. For $j\geq2$ set $D_j(v)=0$ for $v\leq j$ and otherwise set

```math
D_j(v)=\frac1{j!}
\int_{s_1,\ldots,s_j>1/v,\ \sum s_i=1}\frac{ds_1\cdots ds_{j-1}}{s_1\cdots s_j},
\qquad s_j=1-\sum_{i<j}s_i.
```

Inserting $1=\sum s_i$ in the numerator shows, by symmetry, that this equals

```math
\frac1{(j-1)!}
\int_{\substack{x_1,\ldots,x_{j-1}>1\\x_1+\cdots+x_{j-1}<v-1}}
\frac{dx_1\cdots dx_{j-1}}{x_1\cdots x_{j-1}}.
```

Here $x_i=vs_i$. The symmetry is valid for the displayed simplex measure, since interchanging a free coordinate with the last coordinate has Jacobian of absolute value one. Differentiate the latter integral by integrating in the variable $x_{j-1}$ at the upper boundary. For $v>j$, scaling the remaining coordinates by $v-1$ gives

```math
D_j'(v)=\frac{D_{j-1}(v-1)}{v-1}.
```

For $j=2$ the formula reads $D_2'(v)=1/(v-1)$ for $v>2$, so $D_2(v)=\log(v-1)$. The integrands are bounded on compact domains in the rescaled coordinates, and the allowed simplex collapses at $v=j$, giving continuity at the breakpoints for $j\geq2$.

Let $\omega_{\mathrm B}$ denote Buchstab's function and $\rho$ Dickman's function. The two layer sums satisfy

```math
\sum_{j\geq1}D_j(v)=v\omega_{\mathrm B}(v),\qquad
\sum_{j\geq1}(-1)^{j-1}D_j(v)=\rho(v-1).
```

To see this, both sums equal $1$ on $(1,2]$. For $v>2$, off the integer breakpoints, the unsigned sum satisfies $B'(v)=B(v-1)/(v-1)$ and the alternating sum satisfies $A'(v)=-A(v-1)/(v-1)$. These are the defining delay equations for $v\omega_{\mathrm B}(v)$ and $\rho(v-1)$ with exactly these initial values. Continuity and induction over unit intervals give the identities. In particular for $v>2$ their difference is twice the sum of even layers, which is at least $2\log(v-1)>0$.
