# A square-modulus observation and a conditional odd P₃ sieve

This note retains the square-modulus argument and the weighted sieve from the December 3 Gemini-assisted Huang–Li manuscript. The result is conditional on Möbius-twisted progression estimates and lies outside the Lean audit of the exact band-restricted Goldbach theorem.

## The mean forced by all moduli

For even $N$, write $T_N(y)=\sum_{n\leq y}\Lambda(n)\mu(N-n)$ with $y<N$. We use the [Huang–Li all-moduli hypothesis](https://arxiv.org/abs/2005.03811v2), which states for fixed $\vartheta>0$ and every $A>0$ that

```math
\sum_{q\leq N^\vartheta}
\max_{y<N}\max_{(a,q)=1}
\left|\sum_{\substack{n\leq y\\n\equiv a\bmod q}}\Lambda(n)\mu(N-n)
-\frac{T_N(y)}{\varphi(q)}\right|
\ll_{A,\vartheta}\frac{N}{(\log N)^A}.
```

Let $v$ be the smallest prime not dividing $N$. All primes below $v$ divide $N$, so Chebyshev's bound on their logarithms gives $v\ll\log N$. Eventually $v^2\leq N^\vartheta$. The progression $n\equiv N\bmod v^2$ is reduced and every summand in it vanishes, because $v^2\mid N-n$. Its discrepancy is exactly $|T_N(y)|/\varphi(v^2)$. Using the hypothesis with exponent $A+2$ proves

```math
\max_{y<N}|T_N(y)|\ll_{A,\vartheta}\frac{N}{(\log N)^A}
\quad\text{for every } A>0.
```

The estimate $\sum_{q\leq X}1/\varphi(q)\ll\log(2X)$ then gives the zero-mean version of the hypothesis, with $T_N(y)/\varphi(q)$ omitted. One can obtain that reciprocal-totient estimate by writing $n/\varphi(n)=\sum_{d\mid n}\mu(d)^2/\varphi(d)$ and summing $1/n$. Under the two distribution hypotheses in Huang and Li's Theorem 1, this supplies their condition $T_N(N-1)=o(N)$ and hence the stated binary Goldbach asymptotic. The argument uses the square modulus $v^2$. A hypothesis restricted to squarefree moduli may instead impose the zero-mean bound directly.

## Conditional conclusion

Under the preceding all-moduli hypothesis for any fixed $\vartheta>27/100$, every sufficiently large even $N$ has $\gg_\vartheta\mathfrak S(N;1)N/(\log N)^2$ representations with $p$ prime and $N-p$ squarefree, having either one or three prime factors. One may also use the zero-mean estimate for squarefree moduli only, and only in the classes $n\equiv N\bmod d$ with $(d,N)=1$. The Goldbach singular series $\mathfrak S(N;1)$ is as defined in the [main paper](2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.pdf).

Take $m=N-n$ with weight $a_m=\Lambda(N-m)(1-\mu(m))$. It is nonnegative. For squarefree $d$ coprime to $N$, Bombieri–Vinogradov for $\Lambda$ and the zero-mean hypothesis give

```math
\sum_{d\mid m}a_m=\frac{N}{\varphi(d)}+r_d,\qquad
\sum_{\substack{d\leq N^{d_0}\\(d,N)=1,\ d\ {\rm squarefree}}}|r_d|
\ll_A N(\log N)^{-A}.
```

Here and below the sieve level is $N^{d_0}$ with fixed $d_0<\min(\vartheta,1/2)$. Set $b_0=d_0/4$, $z=N^{b_0}$, and let $P_N(z)$ be the product of primes at most $z$ coprime to $N$. For fixed $b_0<a_0<d_0$ and $0<\lambda_0\leq5-1/a_0$, put $y=N^{a_0}$ and use the Richert weight

```math
W(m)=1-\lambda_0^{-1}\sum_{\substack{z<q<y\\q\mid m,\ q\ {\rm prime},\ q\nmid N}}
\left(1-\frac{\log q}{\log y}\right).
```

For sifted squarefree $m$ coprime to $N$ with at least five factors, every prime divisor exceeds $z$. Extending the sum in the weight to all prime factors adds only nonpositive terms. The extended sum is $\Omega(m)-\log m/\log y>5-1/a_0$, so $W(m)<0$. For the remaining squarefree integers the parity weight kills the even layers, including $m=1$.

The linear lower-bound sieve with parameter $d_0/b_0=4$ supplies the positive part. For each prime $q$ in the weight, apply the upper-bound sieve on the subsequence $q\mid m$ with level $N^{d_0}/q$. At $t=\log q/\log N$ the upper sieve function is $2e^\gamma b_0/(d_0-t)$ when $(d_0-t)/b_0\geq2$ since this ratio is at most $3$. If the ratio drops below $2$, lower the sifting limit to $N^{(d_0-t)/2}$ and use the upper function at $2$. The ratio of the two sieve products contributes $2b_0/(d_0-t)$ asymptotically and gives the same bound. Standard prime partial summation then gives the lower main term as

```math
\frac{2}{d_0}\frac{\mathfrak S(N;1)N}{\log N}
\left(\log 3-\frac1{\lambda_0}
\int_{b_0}^{a_0}\frac{1-t/a_0}{t(1-t/d_0)}\,dt+o(1)\right).
```

The normalization follows from $\prod_{v\leq z,\ v\nmid N}(1-1/(v-1))\sim e^{-\gamma}\mathfrak S(N;1)/\log z$, with products over primes. Each combined remainder modulus is at most $N^{d_0}$ and contains at most four primes greater than $z$, so the accumulated remainder is negligible.

At the simpler choice $(3/10,3/40,1/4,1)$ the coefficient exceeds $0.19545$. At $(d_0,b_0,a_0,\lambda_0)=(27/100,27/400,166/625,617/500)$ the coefficient inside parentheses before the $o(1)$ exceeds $0.0399$. The integral is
$\log(a_0/b_0)+(d_0/a_0-1)\log((d_0-a_0)/(d_0-b_0))$.
All inequalities are strict except for $b_0=d_0/4$. For $\vartheta>27/100$, increase $d_0$ slightly and keep $b_0=d_0/4$ to preserve positivity. The [rational arithmetic check](../scripts/check_companion_arithmetic.py) bounds the logarithms by finite rational sums and a geometric tail.

Finally $W(m)\leq1$. The sum of positive weights with $\gcd(m,N)>1$, or with $N-m$ a proper prime power, is at most $O((\log N)^2+N^{1/2}\log N)$. Every remaining nonsquarefree sifted $m$ is divisible by the square of a prime exceeding $z$, and these terms contribute $O(N\log N/z)$. The remaining positive weight comes from prime $N-m$ and squarefree $m$ with $\Omega(m)=1$ or $3$. Dividing the lower bound by $2\log N$ gives the asserted count.
