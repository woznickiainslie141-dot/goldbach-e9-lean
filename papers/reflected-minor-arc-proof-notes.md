# The reflected minor-arc proof in Lean

This companion to the [Goldbach manuscript](2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.pdf) recovers the lattice, path and endpoint arguments from the December 3 Gemini-assisted manuscript. The statements below use the reflected setting of the released Lean proof. The [full per-box theorem](../GoldbachE9/MinorArc/MinorArcEngine.lean#L2637) supplies the estimate used by the paper.

## From the bilinear sum to a lattice

In a fixed Type II box, expanding the second moment in the common quotient prime leads to

```math
b'dr-bd'r'=h(b'-b).
```

Here $h=N$ in the Goldbach application. The shared-band-prime terms and the Fourier major arcs are handled before estimating the remaining minor-arc form. The lattice argument uses the divisibility of the relevant determinant by $h$.

For a primitive vector $v_0=(x,y)$ with both coordinates coprime to $h$, its slope class is $\kappa=yx^{-1}\bmod h$. The corresponding lattice is

```math
L_\kappa=\{(u,v)\in\mathbb Z^2:v\equiv \kappa u\bmod h\}.
```

Its index in $\mathbb Z^2$ is $h$, since $(u,v)\mapsto v-\kappa u\bmod h$ is onto. Two physical vectors are in the same slope class exactly when their determinant is divisible by $h$.

Choose $w$ as the least nonnegative residue with $yw\equiv h\bmod x$, and set $g=(yw-h)/x$. The vector $(w,g)$ lies in $L_\kappa$, since $xg=yw-h$. The matrix $G^+$ with columns $(x,y)$ and $(x-w,y-g)$ has determinant $h$, so its image is exactly $L_\kappa$. Consequently

```math
\det(G^+a,G^+b)=h\det(a,b).
```

Primitivity here is in $L_\kappa$. An integer vector $a$ is primitive in $\mathbb Z^2$ exactly when $G^+a$ is primitive in $L_\kappa$. This follows because $G^+$ is a bijection of the two lattices and preserves integer multiples. The normalized first coordinate of $G^+a$ is $\tau(a;r)=a_1+(1-r)a_2$, where $r=w/x$. Store the phase and primitive coordinates, so the determinant identity can be used without choosing a new lift at every step. [Slope classes and the positive-orientation basis](../GoldbachE9/MinorArc/Lattice.lean#L94)

## Why one mesh bounds all primitive paths

Take an active primitive transition from $a$ to $a'$ with determinant $j_1$. Complete $a$ to an integral basis $(a,\widehat a)$ of determinant $1$. Then $a'=j_0a+j_1\widehat a$ for a unique integer $j_0$. If $j_1=0$, primitivity and positivity of $\tau$ give $a'=a$.

For a nonzero $j_1$, at an active phase $r_*$ the two normalized coordinates lie in $[1/16,16]$. Their ratio lies in $[1/256,256]$ and equals

```math
j_0+j_1F(r_*),\qquad F(r)=\frac{\tau(\widehat a;r)}{\tau(a;r)}.
```

Put $r_*$ in a mesh cell with left endpoint $r_m$ and length at most $1/(2000C_{\mathrm{pos}} C_\psi R D Y)$. Under the theorem's bounds $|a_2|\leq C_{\mathrm{pos}}RDY$ and $C_\psi\geq4$, the first normalized coordinate stays above $1/20$ on the cell. The determinant-one basis gives $F'(r)=-1/\tau(a;r)^2$. In particular the bound on $F'$ does not depend on the size of the Bézout complement. Since $|j_1|\leq2C_\psi DY$, replacing the phase by $r_m$ moves $j_1F$ by at most $2/5$. Thus every possible $j_0$ satisfies

```math
-1\leq j_0+j_1F(r_m)\leq257.
```

When the determinant is zero, primitivity forces $a'=\pm a$, and active positivity picks $a$. In the other cases the interval leaves at most 259 choices in the whole cell for the given determinant, independently of the active phase. Combining the fixed-cell choices with the weighted transition bounds gives the finite path majorant used in base-point averaging. [Exact mesh step and candidate bound](../GoldbachE9/MinorArc/PathMesh.lean#L180) · [Weighted path counting](../GoldbachE9/MinorArc/PathMesh.lean#L257)

## The moment, endpoint norms, and dyadic sum

For a self-adjoint finite-dimensional transfer operator $A$ and an integer $R\geq1$, expand $f$ in an orthonormal eigenbasis. Hölder applied to the positive measure with masses given by the squared eigen-coefficients gives

```math
|\langle f,Af\rangle|
\leq (\|f\|_2^2)^{1-1/(2R)}(\|A^R f\|_2^2)^{1/(2R)}.
```

The first factor uses an endpoint energy upper bound. The high moment comes from summing closed paths based at physical states, replacing that average by the relative phase model, and bounding the model transitions. In the formal proof the no-return, raw linked, and major-arc linked terms are treated separately. The model bounds for each term are in the source, including the partial-reactivation case. Together they give a power of $(\log h)^{-E_1}$ per step on the averaged model path. The subsequent physical-moment bound includes the averaging error. [Spectral Hölder](../GoldbachE9/MinorArc/Interpolation.lean#L70) · [Model transition bounds](../GoldbachE9/MinorArc/ModelStepNorm.lean#L7665) · [Physical moment](../GoldbachE9/MinorArc/PhysicalMoment.lean#L4355)

The endpoint mass can be summed over dyadic values of $D$. In one window, expanding $(\sum_{p\in P}1/p)^{J+1}$ bounds $(J+1)!$ times the reciprocal sum over unordered sets of $J+1$ distinct primes. Multiplying over the windows gives normalized mass at most $1$ for different $J_i$ as well. Each fixed product $c$ meets at most six of the dyadic intervals $[DY/2,16DY]$, so the total normalized dyadic mass is at most six. For $m$ dyadic scales and $\theta=1-1/(2R)$, Hölder gives

```math
\sum_D\varpi_D^\theta
\leq m^{1-\theta}\left(\sum_D\varpi_D\right)^\theta .
```

The function $u\mapsto u^\theta$ is increasing on the nonnegative reals. One can therefore insert the endpoint energy envelope directly, including when the actual energy is zero. This is why the reflected per-box statement needs only an upper energy bound. [Heterogeneous mass normalization](../GoldbachE9/MinorArc/Interpolation.lean#L874) · [Dyadic collapse under an upper energy envelope](../GoldbachE9/MinorArc/Interpolation.lean#L985)

## Proof dependencies

| Step | Lean source |
| --- | --- |
| The determinant, compatible slope classes, and separation of box variables | [BilinearSplit](../GoldbachE9/Reduction/BilinearSplit.lean), [Lattice](../GoldbachE9/MinorArc/Lattice.lean) |
| Physical transition operator and averaging of primitive paths | [TransferOperator](../GoldbachE9/MinorArc/TransferOperator.lean), [RootAverage](../GoldbachE9/MinorArc/RootAverage.lean), [PhysicalMoment](../GoldbachE9/MinorArc/PhysicalMoment.lean) |
| Separate model bounds for the three transition types | [PrimeLifetimeModel](../GoldbachE9/MinorArc/PrimeLifetimeModel.lean), [ModelStepNorm](../GoldbachE9/MinorArc/ModelStepNorm.lean) |
| Assembly into the reflected estimate and its prime-coefficient specialization | [General per-box theorem](../GoldbachE9/MinorArc/MinorArcEngine.lean#L2637), [Prime-coefficient bound](../GoldbachE9/MinorArc/MinorArcEngine.lean#L3229) |
| QRH major arcs and full Type II estimate | [MajorArc](../GoldbachE9/Analysis/MajorArc.lean#L8858), [typeII_T3_bound](../GoldbachE9/Main.lean#L2232) |

The starting point for the prime-list operator method is [Lichtman's paper](https://arxiv.org/abs/2611.28392). The companion note records the reflected arguments and their role in the theorem in this repository.
