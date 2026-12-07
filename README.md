# Irrationality of the 2-adic Dirichlet Beta Value $\beta_2(4)$

Lean 4 (`v4.35.0`) formalization using Mathlib (`v4.35.0`) of:

> **Irrationality of the 2-adic Dirichlet beta value $\beta_2(4)$**  
> Prince Anand (December 2026)

## Overview

This repository formalizes the proof of Theorem 1.1 of the accompanying manuscript:

1. The Kubota–Leopoldt 2-adic Dirichlet beta value $\beta_2(4) = \lim_{r \to \infty} \beta(4 - 2^r)$ exists in $\mathbb{Q}_2$.
2. $\beta_2(4)$ is irrational ($\beta_2(4) \notin \mathbb{Q}$).
3. Its 2-adic irrationality measure satisfies
   $$\mu(\beta_2(4)) \le \frac{20 \log 2}{8 \log 2 - 5} < 25.4284.$$

The locked statement file `comparator/Challenge.lean` contains only `Irrationality2adicBeta4.theorem_1_1` with no hypotheses and no external axioms. Supporting analytic prerequisites cited in the manuscript—Schikhof's $C^1(\mathbb{Z}_2)$ Volkenborn integration and the Prime Number Theorem for Chebyshev's $\theta(n)$—are proved within the repository on top of Mathlib.

## Repository Layout

| Path | Lines | Description |
| :--- | ---: | :--- |
| `comparator/ChallengeDefs.lean` | 57 | Public definitions (`chiNeg4`, `genBernoulliChiNeg4`, `beta2At4Seq`, `beta2At4`, `IsTwoAdicIrrationalityExponent`, `twoAdicIrrationalityMeasure`) |
| `comparator/Challenge.lean` | 28 | Locked statement of `theorem_1_1` (checked by `leanprover/comparator`) |
| `comparator/Solution.lean` | 2 | Comparator entry point re-exporting `ChallengeDefs` and `Irrationality2adicBeta4` |
| `Irrationality2adicBeta4.lean` | 5 | Root library import aggregator |
| `Irrationality2adicBeta4/Section2Volkenborn.lean` | 1,803 | $C^1(\mathbb{Z}_2)$ functions, Volkenborn integral existence and continuity, Lemma 2.1, Proposition 2.2 ($W_2 = 6\beta_2(4)$), Lemma 2.3 |
| `Irrationality2adicBeta4/PrimeNumberTheorem.lean` | 1,688 | Newman's Tauberian theorem and the Prime Number Theorem for $\psi$ and $\theta$ (`pnt_psi`, `pnt_theta`, `pnt_theta_upper`) |
| `Irrationality2adicBeta4/Section3And4Algebra.lean` | 2,530 | Rational functions $R_n(u)$, auxiliary series $G_M(x)$, partial fractions, Lemma 3.1, Lemmas 4.1–4.4, Proposition 4.5, Lemma 4.7 |
| `Irrationality2adicBeta4/Section5GeneratingFunction.lean` | 2,219 | Factorization $R_n(4t) = 2^{6n} Q_n(t) U_n(t)$, leading integral $(n!)^4/(2n+1)!$, generating function, Stirling 2-adic valuation bound (Lemmas 5.1–5.4) |
| `Irrationality2adicBeta4/Section6MainTheorem.lean` | 1,138 | Propositions 3.2, 4.8, 5.5, irrationality of $W_2$ and $\beta_2(4)$, irrationality measure bound, and `theorem_1_1` |
| `Irrationality2adicBeta4/AuditAxioms.lean` | 27 | `#print axioms` check for `theorem_1_1` and 17 supporting theorems |

Total: 10 Lean files, 9,497 lines.

## Documentation

- [`THEOREM_CORRESPONDENCE.md`](THEOREM_CORRESPONDENCE.md): Manuscript-to-Lean correspondence table and notes on formalization choices.
- [`AXIOM_REGISTER.md`](AXIOM_REGISTER.md): Axiom inventory and `comparator.json` configuration.
- [`AUDIT_REPORT.md`](AUDIT_REPORT.md): Verification gate results and independent audit summary.

## Building and Verification

Requires Lean `v4.35.0` (managed via `elan` and `lean-toolchain`).

```bash
lake exe cache get
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge Irrationality2adicBeta4 Solution
lake env lean Irrationality2adicBeta4/AuditAxioms.lean
lake comparator
```

If user namespaces (`bubblewrap`) are unavailable in a restricted container environment, run `lake comparator --inadvisably-no-sandbox`.

## License

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE).
