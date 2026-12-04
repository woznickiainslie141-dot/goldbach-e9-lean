# Lean verification and manuscript correspondence

Rechecked on December 4, 2026. This checkout contains the exact Lean source files used in the recheck. The library comprises 34 modules, with a separate axiom audit module.

## Statement correspondence

| Published claim | Lean declaration | Scope |
| --- | --- | --- |
| Full-range main term | [theorem_1_uniform, theorem_1_general](../GoldbachE9/Main.lean) | Each fixed $k\ge8$ and fixed $q>0$, under QRH. The error is uniform in admissible residues. |
| Interior smooth weights | [theorem_1_smooth](../GoldbachE9/Main.lean) | A fixed smooth $w\in[0,1]$, supported in $[\eta/2,1-\eta/2]$ for fixed $0<\eta\le1/10$, with a positive logarithmic saving. |
| Exact $1+E_r$ and distinct counts | [corollary_1_general_er_asymptotic, corollary_1_general_er_existence](../GoldbachE9/Corollaries.lean) | Squarefree $N-p$, $\omega=\Omega=k+1$, and $\mu=(-1)^{k+1}$ for the existence conclusion. |
| Canonical $1+E_9$ and the prime $p\equiv1\bmod 4$ | [corollary_1_part1_e9, corollary_1_part2_e9_sum_two_squares](../GoldbachE9/Main.lean) | $c_i=2$, separation $8$, exponent $1/500$. Distinct-prime counts and existence. The class $1\bmod4$ halves the main coefficient and yields $p=x^2+y^2$. |
| Heterogeneous reflected per-box minor-arc estimate | [minor_arc_per_box_bound_general](../GoldbachE9/MinorArc/MinorArcEngine.lean) | The restricted reflected form under the explicit box, cutoff, window, and energy assumptions of the theorem. No QRH premise or positive lower bound on the endpoint energies. |

[WindowConfig](../GoldbachE9/Statement.lean) covers increasing exponents with scales $(\log N)^{\alpha_i}$, or a common exponent with a geometric separation factor. The exponent bound is $\alpha_i<(k-7)/(2k+3)$. It is $1/19$ for the eight-window case. The prime bands exclude divisors of $N$. The paper proves that including them changes the count by at most $\omega(N)$. The residue comparison uses the standard representatives $0\le a<q$ and sufficiently large even $N$, so the natural-number subtraction in the Lean predicate agrees with integer subtraction.

The fixed proportional interval corollary in the paper follows by squeezing with fixed smooth weights. Broader heterogeneous window domains, moving log-short intervals, unconditional affine-prime asymptotics, exact $E_7$, and Chowla are outside the scope of the formal package.

## Recheck

- Lean v4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Mathlib checkout at 56a005855ea17e0b0958f73ec801ae140b0a1679, the revision in the manifest.
- `lake build` exited 0 after 3903 jobs. The build reused existing Mathlib and project artifacts and emitted import and deprecation warnings.
- `lake env lean --threads=1 --memory=3072` succeeded separately on `GoldbachE9/Combinatorics/Windows.lean`, `GoldbachE9/Main.lean`, and `GoldbachE9/Corollaries.lean`, using cached imports.
- `lake env leanchecker --verbose` replayed `GoldbachE9.Main` and `GoldbachE9.Corollaries` successfully.
- `lake env lean --threads=1 --memory=3072 GoldbachE9/AxiomAudit.lean` exited 0. Each of the [22 results](axioms.txt) lists exactly `propext`, `Classical.choice`, and `Quot.sound`. QRH occurs in the final theorem types and has no role as a global axiom.

[SHA256SUMS](SHA256SUMS) contains release-file hashes. Git preserves the exact bytes in those records.
