# Irrationality2adicBeta4

Kernel-verified Lean 4 (`v4.35.0`) formalization built purely on top of Mathlib (`v4.35.0`)—with **zero hypotheses**, **zero external axioms**, and **zero `sorry`**—of:

> **Irrationality of the 2-adic Dirichlet beta value $\beta_2(4)$**  
> Prince Anand (December 2026)

## Main Theorem (`comparator/Challenge.lean`)

`comparator/Challenge.lean` contains **only** the main theorem (`Irrationality2adicBeta4.theorem_1_1`), with **zero hypotheses** (even classical external results such as Schikhof's Volkenborn integral existence/continuity and the Prime Number Theorem for Chebyshev's $\theta(n)$ are proved from scratch on top of Mathlib):

- Existence of the Kubota–Leopoldt 2-adic limit $\beta_2(4) = \lim_{r \to \infty} \beta(4 - 2^r) \in \mathbb{Q}_2$,
- Irrationality: $\beta_2(4) \notin \mathbb{Q}$,
- Effective 2-adic irrationality measure bound: $\mu(\beta_2(4)) \le \frac{20 \log 2}{8 \log 2 - 5} < 25.4284$.

## Verification Status

- **Toolchain**: `leanprover/lean4:v4.35.0`, `mathlib` `v4.35.0`, `leanprover/comparator` `v4.35.0`
- **Axioms**: `Irrationality2adicBeta4.theorem_1_1` and all 17 audited supporting theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`Irrationality2adicBeta4/AuditAxioms.lean`)
- **Comparator**: `lake comparator --inadvisably-no-sandbox` passes (`Lean default kernel accepts the solution` / `Your solution is okay!`) with `"definition_names": []`
- **Statement Lock**: `sha256sum -c statement_lock.sha256` passes (`comparator/ChallengeDefs.lean`, `comparator/Challenge.lean`, `comparator.json`)
- **Hygiene**: 0 occurrences of `sorry`, `sorryAx`, `admit`, custom `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, or `local instance` across all 9 non-Challenge Lean files

## File & LOC Breakdown

| File | Lines | Contents |
| :--- | ---: | :--- |
| `comparator/ChallengeDefs.lean` | 57 | First-principles definitions of `chiNeg4`, `genBernoulliChiNeg4`, `beta2At4`, and `twoAdicIrrationalityMeasure` (Eq. 1.2) |
| `comparator/Challenge.lean` | 28 | Locked zero-hypothesis statement of Theorem 1.1 (`sorry` placeholder verified by `comparator`) |
| `comparator/Solution.lean` | 2 | Comparator re-export entry point |
| `Irrationality2adicBeta4.lean` | 5 | Root library import aggregator |
| `Irrationality2adicBeta4/Section2Volkenborn.lean` | 1,803 | $C^1(\mathbb{Z}_2)$ Banach algebra, Volkenborn integration from scratch (Schikhof Prop. 55.2), Lemma 2.1, Proposition 2.2 ($W_2 = 6\beta_2(4)$), Lemma 2.3 |
| `Irrationality2adicBeta4/PrimeNumberTheorem.lean` | 1,688 | Unconditional first-principles proof of the Prime Number Theorem (`newman_tauberian`, `pnt_psi`, `pnt_theta`, `pnt_theta_upper`) from Mathlib's $\zeta(s)$ nonvanishing |
| `Irrationality2adicBeta4/Section3And4Algebra.lean` | 2,530 | Rational functions $R_n(u)$, $G_M(x)$, partial fractions, Lemmas 3.1 and 4.1–4.4 (double-zero cancellation), global integrality (Proposition 4.5), Cauchy Archimedean bounds (Lemma 4.7) |
| `Irrationality2adicBeta4/Section5GeneratingFunction.lean` | 2,219 | Factorization $R_n(4t) = 2^{6n} Q_n(t) U_n(t)$, leading integral $(n!)^4/(2n+1)!$, exponential generating function, universal Stirling 2-adic valuation bound (Lemmas 5.1–5.4) |
| `Irrationality2adicBeta4/Section6MainTheorem.lean` | 1,138 | Propositions 3.2, 4.8, 5.5, irrationality of $W_2$ and $\beta_2(4)$, irrationality measure bound $\mu(\beta_2(4)) \le \frac{20 \log 2}{8 \log 2 - 5} < 25.4284$, and zero-hypothesis `theorem_1_1` |
| `Irrationality2adicBeta4/AuditAxioms.lean` | 27 | Kernel axiom audit (`#print axioms`) across `theorem_1_1` and 17 supporting theorems |
| **Total (10 Lean files)** | **9,497** | **Zero hypotheses, zero `sorry`, zero custom axioms, comparator-verified `theorem_1_1`** |

## Reproducing Verification

```bash
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge Irrationality2adicBeta4 Solution
lake env lean Irrationality2adicBeta4/AuditAxioms.lean
lake comparator --inadvisably-no-sandbox
```

## License

Apache License 2.0 (see `LICENSE`).
