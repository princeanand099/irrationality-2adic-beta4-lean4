# Irrationality of the 2-adic Dirichlet Beta Value $\beta_2(4)$

Prince Anand · December 2026

We prove in Lean 4 that the Kubota–Leopoldt 2-adic Dirichlet beta value $\beta_2(4) = L_2(4, \mathbf{1}) = \lim_{r \to \infty} \beta(4 - 2^r) \in \mathbb{Q}_2$ is irrational and satisfies the 2-adic irrationality measure bound
$$\mu(\beta_2(4)) \le \frac{20 \log 2}{8 \log 2 - 5} < 25.4284.$$

The proof expresses $W_2 = 6\beta_2(4)$ as a Volkenborn integral on $\mathbb{Z}_2$, constructs linear forms $S_n = A_n W_2 + B_n$ from symmetric rational functions $R_n(4t)$, controls denominators via double-zero cancellation at odd primes $p > n$ together with the Prime Number Theorem for $\theta(n)$, and determines $v_2(S_n) = 5n + 3v_2(n!)$ via a generating-function and Stirling-number argument.

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorem 1.1 of the accompanying manuscript ([PDF](Irrationality2adicBeta4.pdf), [LaTeX](irrationality_2adic_beta4.tex)) with no hypotheses and no external axioms, including self-contained proofs of $C^1(\mathbb{Z}_2)$ Volkenborn integration and the Prime Number Theorem for Chebyshev's $\theta(n)$.

*Note on the manuscript:* Because the Lean 4 formalization was completed after the manuscript was originally drafted, the accompanying PDF/LaTeX write-up may still contain minor repairable errors or discrepancies relative to the formal proof. The manuscript has been synced to the Lean formalization as closely as possible, and community pull requests to further align the exposition with the formal proof are welcome.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (Irrationality & measure bound) | `Irrationality2adicBeta4.theorem_1_1` | `Irrationality2adicBeta4/Section6MainTheorem.lean`, `comparator/Challenge.lean` |
| Section 2 (Volkenborn integral, Lemma 2.1, Prop. 2.2, Lemma 2.3) | `volkenbornInt_tendsto`, `lemma_2_1_a`, `lemma_2_1_b`, `lemma_2_1_c`, `beta2At4Seq_tendsto`, `W2_eq_six_mul_beta2At4`, `lemma_2_3` | `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Section 3 (Symmetry & linear forms: Lemma 3.1, Prop. 3.2) | `R_rat_partial_fraction`, `lemma_3_1_symm`, `lemma_3_1_sum_one`, `lemma_3_1_sum_two`, `lemma_3_1_sum_four`, `prop_3_2` | `Irrationality2adicBeta4/Section3And4Algebra.lean`, `Irrationality2adicBeta4/Section6MainTheorem.lean` |
| Section 4 (Denominators, double-zero cancellation, Cauchy bound, Prop. 4.5, Prop. 4.8) | `lemma_4_1`, `double_zero_deriv_identity`, `lemma_4_2_B`, `lemma_4_3_B`, `lemma_4_4_B`, `prop_4_5`, `lemma_4_7_c_coeff`, `prop_4_8` | `Irrationality2adicBeta4/Section3And4Algebra.lean`, `Irrationality2adicBeta4/Section6MainTheorem.lean` |
| Prime Number Theorem (used in Prop. 4.8) | `newman_tauberian`, `pnt_psi`, `pnt_theta`, `pnt_theta_upper` | `Irrationality2adicBeta4/PrimeNumberTheorem.lean` |
| Section 5 (Factorization, generating function, 2-adic valuation: Lemmas 5.1–5.4, Prop. 5.5) | `hasUnit2AdicBound_U_series`, `volkPoly_Q_n`, `I_n_genfun`, `padicValRat_volkPoly_Q_n_mul_X_pow_ge`, `prop_5_5_S_n`, `prop_5_5_asymp` | `Irrationality2adicBeta4/Section5GeneratingFunction.lean`, `Irrationality2adicBeta4/Section6MainTheorem.lean` |
| Section 6 (Irrationality & irrationality measure) | `W2_irrational`, `isTwoAdicIrrationalityExponent_W2_of_gt`, `W2_irrationality_measure_le`, `mu_bound_lt` | `Irrationality2adicBeta4/Section6MainTheorem.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/irrationality-2adic-beta4-lean4.git
cd irrationality-2adic-beta4-lean4
lake exe cache get
lake build Irrationality2adicBeta4 Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean Irrationality2adicBeta4/AuditAxioms.lean
lake comparator
```

`Irrationality2adicBeta4/AuditAxioms.lean` checks axiom dependencies across 18 declarations (`propext`, `Classical.choice`, `Quot.sound`); `lake comparator` checks the standalone challenge statement `Irrationality2adicBeta4.theorem_1_1` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (6 library modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026Beta2At4,
  author       = {Prince Anand},
  title        = {{Irrationality of the 2-adic Dirichlet beta value $\beta_2(4)$}},
  howpublished = {\url{https://github.com/princeanand099/irrationality-2adic-beta4-lean4}},
  month        = {December},
  year         = {2026}
}
```
