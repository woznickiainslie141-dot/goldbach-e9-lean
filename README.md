# Exact band-restricted Goldbach under quasi-GRH

The Lean 4 development proves a full-range asymptotic for $N=p+\ell r_1\cdots r_k$ under $\mathrm{QRH}(\sigma_0)$, for every fixed $k\ge8$ in two specified families of subexponential prime windows. The counts are uniform over admissible classes of a fixed modulus. The main term is unchanged when all primes must be pairwise distinct. The canonical eight-window specialization gives exact $1+E_9$ and the sum-of-two-squares prime variant.

- [Revised paper (PDF)](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.pdf) and [LaTeX source](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.tex)
- [中文综合稿](papers/2026-12-03-master-paper-exact-e9-goldbach-twin-e7-mobius-and-operator-engines.md)
- [Main Lean theorems](GoldbachE9/Main.lean) and [corollaries](GoldbachE9/Corollaries.lean)
- [Verification scope and run record](verification/README.md), [axiom audit source](GoldbachE9/AxiomAudit.lean), and [axiom output](verification/axioms.txt)

The paper derives the fixed proportional interval result from the Lean theorems and records the open steps in the proposed wider window domain, moving short intervals, unconditional affine-prime asymptotics, exact $E_7$, and Chowla extensions. Lean separately proves a reflected per-box minor-arc bound with heterogeneous shim sizes and endpoint energy upper bounds. That declaration does not assume QRH.

## Reproduce

With Elan installed, use Lean v4.35.0 and the Mathlib revision pinned in the manifest. In a fresh checkout, first fetch the pinned dependency and available build cache.

~~~sh
lake exe cache get
lake build
lake env lean --threads=1 --memory=3072 GoldbachE9/AxiomAudit.lean
lake env leanchecker --verbose GoldbachE9.Main
lake env leanchecker --verbose GoldbachE9.Corollaries
python scripts/master_paper_complete_cert.py
~~~

The Python script checks selected finite calculations. The Lean audit covers 22 declarations and reports only `propext`, `Classical.choice`, and `Quot.sound`. The mathematical premise QRH is explicit in the final Goldbach theorem types.
