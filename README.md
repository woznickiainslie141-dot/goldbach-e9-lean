# Exact band-restricted Goldbach under quasi-GRH

Under $\mathrm{QRH}(\sigma_0)$, Lean proves that **every sufficiently large even integer** has an exact $1+E_r$ representation for each fixed $r\ge9$. Here $E_r$ is a product of exactly $r$ distinct primes. The theorem also counts the representations subject to prescribed prime bands and a fixed congruence condition. The canonical $r=9$ result includes a variant in which the prime summand is a sum of two squares.

[Paper (PDF)](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.pdf) · [LaTeX source](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.tex) · [中文综合稿](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.md) · [Lean verification report](verification/README.md)

## Main theorem

### Hypothesis and prime bands

$\mathrm{QRH}(\sigma_0)$ assumes $\tfrac12\le\sigma_0<1$ and that every primitive Dirichlet $L$-function is zero-free in $\operatorname{Re}s>\sigma_0$, including the Riemann zeta function away from its pole at $s=1$. The case $\sigma_0=\tfrac12$ gives the Dirichlet GRH specialization. [Lean definition](GoldbachE9/Statement.lean#L32)

Fix $k=r-1\ge8$ and band multipliers $c_i>1$. For each even $N$, the prime $r_i$ lies in the band $(e^{\lambda_i},e^{c_i\lambda_i}]$ and does not divide $N$. [WindowConfig](GoldbachE9/Statement.lean#L59) supports two families.

1. **Increasing exponents.** $\lambda_i=(\log N)^{\alpha_i}$ with $0<\alpha_1<\cdots<\alpha_k<(k-7)/(2k+3)$.
2. **Geometric separation.** $\lambda_i=s^{i-1}(\log N)^\alpha$ with $0<\alpha<(k-7)/(2k+3)$ and $s>1+\tfrac83\max_i c_i$.

For eight bands the exponent bound is $1/19$.

### What the count measures

Let $q\ge1$ be fixed. A residue class $a\bmod q$ is admissible for $N$ if $\gcd(a,q)=\gcd(N-a,q)=1$. The count $R(N;q,a)$ counts each prime $p<N$ once if $p\equiv a\bmod q$ and $N-p=\ell r_1\cdots r_k$ for a prime $\ell$ and primes $r_i$ in their prescribed bands. Let $R_{\mathrm{dist}}$ also require $p,\ell,r_1,\ldots,r_k$ to be pairwise distinct. [Lean counting definitions](GoldbachE9/Statement.lean#L137)

Write $B=\prod_{i=1}^k\log c_i$. For even $N$, the normalization is

$$
M_q(N)=\frac{\mathfrak S(N;q)}{\varphi(q)}\frac{N}{(\log N)^2},
\qquad
\mathfrak S(N;q)=2C_2
\prod_{\substack{v\mid Nq\\ v>2,\ v\ \mathrm{prime}}}\frac{v-1}{v-2},
$$

where $C_2=\prod_{v>2,\ v\ \mathrm{prime}}(1-(v-1)^{-2})$ is the twin-prime constant. Then, as $N$ tends to infinity through even integers,

$$
R(N;q,a)=(B+o(1))M_q(N),\qquad
R_{\mathrm{dist}}(N;q,a)=(B+o(1))M_q(N).
$$

Both errors are uniform over admissible $a$ for the fixed modulus and window configuration. The paper also shows that allowing window primes dividing $N$ changes the count by at most $\omega(N)$, since such a window prime must equal $p$.

### Consequences

- **Exact $1+E_r$.** For each fixed $r\ge9$ and every sufficiently large even $N$, each admissible class contains a representation with all $r+1$ primes pairwise distinct. The formal conclusion includes squarefree $N-p$, $\omega(N-p)=\Omega(N-p)=r$, and $\mu(N-p)=(-1)^r$.
- **Canonical $1+E_9$.** Take $k=8$, $c_i=2$, and $\lambda_i=8^{i-1}(\log N)^{1/500}$. With $q=1$, the count has leading coefficient $(\log 2)^8$ on the scale $\mathfrak S(N;1)N/(\log N)^2$. Every sufficiently large even $N$ admits such a representation with ten distinct primes and $\mu(N-p)=-1$.
- **Two-square prime summand.** With the same eight bands and $p\equiv1\bmod4$, the leading coefficient is $\tfrac12(\log 2)^8$ on the same scale. Lean proves eventual existence with all ten primes distinct and with $p=x^2+y^2$.
- **Fixed smooth weights.** For a fixed smooth $0\le w\le1$ supported in $[\eta/2,1-\eta/2]$ for fixed $0<\eta\le1/10$, the weighted count has main term $B M_q(N)\int_0^1w(t)\,dt$ and error $O(M_q(N)(\log N)^{-\delta})$ for some $\delta>0$. The weight in the count is $w(p/N)$.

## Lean declarations and verification

All the linked declarations are in the namespace GoldbachE9.

| Result | Audited Lean declarations |
| --- | --- |
| Uniform full-range asymptotic and its fixed-residue filter form | [theorem_1_uniform](GoldbachE9/Main.lean#L2925), [theorem_1_general](GoldbachE9/Main.lean#L2941) |
| Fixed smooth-weight asymptotic with logarithmic saving | [theorem_1_smooth](GoldbachE9/Main.lean#L2901) |
| Pairwise-distinct asymptotic and eventual existence for every fixed $r\ge9$ | [corollary_1_general_er_asymptotic](GoldbachE9/Corollaries.lean#L80), [corollary_1_general_er_existence](GoldbachE9/Corollaries.lean#L92) |
| Canonical eight-window asymptotic and existence | [theorem_1_canonical_k8](GoldbachE9/Main.lean#L2954), [corollary_1_part1_e9](GoldbachE9/Main.lean#L2968) |
| Canonical $p\equiv1\bmod4$ asymptotic and two-square existence | [corollary_1_part2_e9_sum_two_squares](GoldbachE9/Main.lean#L2989) |
| Direct Dirichlet GRH specializations of the canonical and general conclusions | [GRH corollaries](GoldbachE9/Corollaries.lean#L109) |
| Analytic inputs for the main theorem | [Type I main term](GoldbachE9/Analysis/TypeI.lean#L1542), [Type II bound](GoldbachE9/Main.lean#L2232), [reflected major-arc estimate](GoldbachE9/Analysis/MajorArc.lean#L8858), [reflected minor-arc estimate](GoldbachE9/MinorArc/MinorArcEngine.lean#L3229) |

The independent theorem [minor_arc_per_box_bound_general](GoldbachE9/MinorArc/MinorArcEngine.lean#L2637) permits different auxiliary prime multiplicities in different windows and proves a bound of the form $C_{\mathrm{out}}(MN_0)Y(\log h)^{\theta_0-E_0}$ for the restricted reflected minor-arc form on a box. Its inputs include window separation, box and cutoff hypotheses, and upper bounds on the endpoint energies. QRH is unnecessary for this estimate.

The acceptance run included the Lake build, separate source checks of the Windows, Main, and Corollaries Lean modules, and kernel replay of Main and Corollaries. It used the existing dependency and build cache. The [axiom audit](GoldbachE9/AxiomAudit.lean) checked 22 declarations, including the analytic inputs and theorem specializations. Every [recorded axiom list](verification/axioms.txt) contains exactly `propext`, `Classical.choice`, and `Quot.sound`. QRH is an explicit argument of the Goldbach theorem types.

## Results discussed in the paper

For fixed $0\le u<v\le1$, the paper derives the count $(B(v-u)+o(1))M_q(N)$ for $uN<p\le vN$ by squeezing with fixed smooth weights. This is a paper corollary of two audited Lean statements. The proposed moving intervals of length $N/(\log N)^C$, wider window domains, unconditional affine-prime asymptotics for $p+2$ and $2p+1$, and the $E_7$ and Chowla extensions have outstanding proof steps described in the paper.

## Reproduce the checks

Use Elan with the pinned Lean v4.35.0 toolchain and the [pinned Mathlib revision](lake-manifest.json). Run from the repository root.

~~~sh
lake exe cache get
lake build
lake env lean --threads=1 --memory=3072 GoldbachE9/AxiomAudit.lean
lake env leanchecker --verbose GoldbachE9.Main
lake env leanchecker --verbose GoldbachE9.Corollaries
python scripts/master_paper_complete_cert.py
~~~

The Python script checks selected finite calculations. The [verification report](verification/README.md) records the Lean checks and their exact scope.
