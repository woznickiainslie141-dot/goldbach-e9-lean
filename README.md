# Exact 1+E₉ Goldbach under quasi-GRH

[Paper (PDF)](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.pdf) · [LaTeX source](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.tex) · [中文综合稿](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.md) · [Lean verification report](verification/README.md)

## Exact 1+E₉ Goldbach — proved in Lean

**Assuming quasi-GRH, every sufficiently large even integer $N$ is a prime plus a product of exactly nine distinct primes.** All ten primes can be chosen pairwise distinct, with eight of the nine factors in prescribed subexponential prime bands.

```math
N=p+\ell r_1r_2r_3r_4r_5r_6r_7r_8
```

In the canonical construction, set $\lambda_i=8^{i-1}(\log N)^{1/500}$ and take $e^{\lambda_i}<r_i\leq e^{2\lambda_i}$ for $1\leq i\leq8$, with $r_i$ coprime to $N$. As $N$ tends to infinity through even integers, the number of eligible primes $p$ with all ten primes distinct is

```math
\bigl((\log 2)^8+o(1)\bigr)\mathfrak S(N;1)\frac{N}{(\log N)^2}.
```

Lean also proves that $N-p$ is squarefree, $\omega(N-p)=\Omega(N-p)=9$, and $\mu(N-p)=-1$. Here $\omega$ counts distinct prime factors and $\Omega$ counts them with multiplicity. [Exact 1+E₉ theorem](GoldbachE9/Main.lean#L2968)

### Exact 1+E₉ with a two-square prime summand

In the same bands, require $p\equiv1\bmod4$. Every sufficiently large even $N$ still has a representation with all ten primes distinct, and Lean proves $p=x^2+y^2$. The main term for the pairwise-distinct count is

```math
\frac{1}{2}(\log 2)^8\mathfrak S(N;1)\frac{N}{(\log N)^2}.
```

[Two-square theorem](GoldbachE9/Main.lean#L2989) · [Dirichlet GRH versions](GoldbachE9/Corollaries.lean#L109)

## Exact E₉ for p+2 and 2p+1 — proposed unconditional results

The affine program in the manuscript targets two separate asymptotic formulas for primes $p\leq x$. In each formula, $\ell,r_1,\ldots,r_8$ are distinct primes and each $r_i$ belongs to its prescribed band.

- **Twin-prime-type target.** Count primes $p$ for which $p+2=\ell r_1\cdots r_8$.
- **Sophie Germain-type target.** Count primes $p$ for which $2p+1=\ell r_1\cdots r_8$.

With eight disjoint bands of multipliers $c_i=2$, such as the geometric bands above with $x$ in place of $N$, the proposed leading term for **each** count is

```math
2C_2(\log 2)^8\frac{x}{(\log x)^2}.
```

The manuscript computes the affine local factors and proves a scalar rough Möbius convolution identity. To obtain either asymptotic, the congruence-restricted Type I evaluation still needs summable sieve remainders with the prime-quotient condition, and the affine Type II estimate needs a complete proof. These are open steps in this project, and the two asymptotics are outside the Lean audit. [Manuscript’s affine audit](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.pdf)

## General theorem — exact 1+Eᵣ for each fixed r ≥ 9

### Hypothesis and prime bands

$\mathrm{QRH}(\sigma_0)$ assumes $\tfrac12\le\sigma_0<1$ and that every primitive Dirichlet $L$-function is zero-free to the right of the vertical line with real part $\sigma_0$, including the Riemann zeta function away from its pole at $s=1$. The case $\sigma_0=\tfrac12$ gives the Dirichlet GRH specialization. [Lean definition](GoldbachE9/Statement.lean#L32)

Fix $k=r-1\ge8$ and band multipliers $c_i>1$. For each even $N$, the prime $r_i$ lies in the band $(e^{\lambda_i},e^{c_i\lambda_i}]$ and does not divide $N$. [WindowConfig](GoldbachE9/Statement.lean#L59) supports two families.

1. **Increasing exponents.** $\lambda_i=(\log N)^{\alpha_i}$ with $0<\alpha_1<\cdots<\alpha_k<(k-7)/(2k+3)$.
2. **Geometric separation.** $\lambda_i=s^{i-1}(\log N)^\alpha$ with $0<\alpha<(k-7)/(2k+3)$ and $s>1+\tfrac83\max_i c_i$.

For eight bands the exponent bound is $1/19$.

### What the count measures

Let $q\ge1$ be fixed. A residue class $a\bmod q$ is admissible for $N$ if $\gcd(a,q)=\gcd(N-a,q)=1$. The count $R(N;q,a)$ counts each prime $p<N$ once if $p\equiv a\bmod q$ and $N-p=\ell r_1\cdots r_k$ for a prime $\ell$ and primes $r_i$ in their prescribed bands. Let $R_{\mathrm{dist}}$ also require $p,\ell,r_1,\ldots,r_k$ to be pairwise distinct. [Lean counting definitions](GoldbachE9/Statement.lean#L137)

Write $B=\prod_{i=1}^k\log c_i$. For even $N$, the normalization is

```math
M_q(N)=\frac{\mathfrak S(N;q)}{\varphi(q)}\frac{N}{(\log N)^2},\qquad \mathfrak S(N;q)=2C_2\prod_{v\mid Nq,\ v>2}\frac{v-1}{v-2}.
```

The products are over primes. Here $C_2=\prod_{v>2}(1-(v-1)^{-2})$ is the twin-prime constant. As $N$ tends to infinity through even integers,

```math
R(N;q,a)=(B+o(1))M_q(N),\qquad
R_{\mathrm{dist}}(N;q,a)=(B+o(1))M_q(N).
```

Both errors are uniform over admissible $a$ for the fixed modulus and window configuration. The paper also shows that allowing window primes dividing $N$ changes the count by at most $\omega(N)$, since such a window prime must equal $p$.

### Eventual existence and fixed smooth weights

- **Exact $1+E_r$.** For each fixed $r\ge9$ and every sufficiently large even $N$, each admissible class contains a representation with all $r+1$ primes pairwise distinct. The formal conclusion includes squarefree $N-p$, $\omega(N-p)=\Omega(N-p)=r$, and $\mu(N-p)=(-1)^r$.
- **Fixed smooth weights.** For a fixed smooth $0\le w\le1$ supported in $[\eta/2,1-\eta/2]$ for fixed $0<\eta\le1/10$, the weighted count has main term $B M_q(N)\int_0^1w(t)\,dt$ and error $O(M_q(N)(\log N)^{-\delta})$ for some $\delta>0$. The weight in the count is $w(p/N)$.

## Where to read the proof

Section 2 of the paper proves the main asymptotic from the formalized analytic estimates. It gives the parameter choice, Vaughan decomposition, singular series, logarithmic saving, and steps from weighted counts to sharp counts and exact representations. The linked Lean sources contain the complete machine-checked proofs of the analytic estimates and the final theorem.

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

## Further results and proof scope

For fixed $0\le u<v\le1$, the paper derives the count $(B(v-u)+o(1))M_q(N)$ for $uN<p\le vN$ by squeezing with fixed smooth weights. This is a paper corollary of two audited Lean statements. The proposed moving intervals of length $N/(\log N)^C$, wider reflected window domains, exact $E_7$ sign equidistribution, and the Chowla and $1+E_7$ cross-scale extensions have outstanding proof steps described in the paper.

## Companion notes

### Chen's sieve and smaller exact factor counts

For a fixed sufficiently large even $N=v+au$, the two new research notes count solutions in which each of $u,v$ is a prime or a product of two distinct primes, with every prime factor exceeding $N^{1/6}$. The first note gives separate lower bounds for the counts with $u$ prime and with $v$ prime. In particular, if $N$ has no exact $p+E_7$ representation, the same $N$ has both exact $p+E_6$ and exact $p+E_8$ representations. The long-interval statement is unconditional. The note also gives a shorter-interval version under Dirichlet GRH. [Two Chen sieve bounds (中文)](papers/2026-12-04-goldbach-chen-marginals-and-semiprime-correlation.md)

The count with both $u,v$ prime equals their marginal product divided by the sample size, plus a single centered count of semiprime pairs. The second note evaluates the two mixed terms obtained by keeping one large cofactor prime and replacing the other prime indicator by a normalized roughness weight. A pointwise lower bound for the remaining correlation is open, both for binary Goldbach and for exact $p+E_7$. These are analytic manuscripts. The standalone Python check certifies the sieve margin $>5277/10^6$ by rational arithmetic and tests the finite identities. [Large-cofactor calculation (中文)](papers/2026-12-04-semiprime-cofactors-in-goldbach.md) · [Runnable certificate](scripts/check_goldbach_chen_margins.py)

### Earlier companion notes

| Note | What it contains |
| --- | --- |
| [Reflected minor-arc proof](papers/reflected-minor-arc-proof-notes.md) | More detail on the lattice lift, the 259-candidate mesh bound, the operator moment and its Lean dependencies. |
| [Conditional odd-P₃ sieve](papers/conditional-odd-p3-sieve.md) | The square-modulus argument under the Huang–Li all-moduli hypothesis and a weighted sieve yielding an odd number of at most three prime factors. |
| [Audited extension material](papers/extension-manuscript-notes.md) | Symmetric-power moments, a primitive lattice-point bound, Gaussian local factors, a subset-sum lemma and the remaining analytic gaps in three Gemini-assisted drafts. |
| [Reflected rough Liouville slopes (中文)](papers/reflected-rough-liouville-slopes.md) | Subexponential mean-square cancellation, an explicit negative first moment for polynomial slopes, and an exact cube-root parity identity. |
| [Rough Möbius layers](papers/rough-mobius-layer-identities.md) | Exact parity decomposition and the Dickman–Buchstab layer identities. |

The companion notes preserve checked material from the November 30, December 3 and December 4 drafts. Run the [exact rational check](scripts/check_companion_arithmetic.py) for the numerical margins in the parity and cross-scale notes.

## Reproduce the checks

Use Elan with the pinned Lean v4.35.0 toolchain and the [pinned Mathlib revision](lake-manifest.json). Run from the repository root.

~~~sh
lake exe cache get
lake build
lake env lean --threads=1 --memory=3072 GoldbachE9/AxiomAudit.lean
lake env leanchecker --verbose GoldbachE9.Main
lake env leanchecker --verbose GoldbachE9.Corollaries
python scripts/master_paper_complete_cert.py
python scripts/check_goldbach_chen_margins.py
~~~

The Python scripts check selected finite calculations. The verification report records the Lean checks and their scope. [Lean verification report](verification/README.md)
