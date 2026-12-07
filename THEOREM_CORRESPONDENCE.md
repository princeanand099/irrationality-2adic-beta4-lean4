# Theorem Correspondence

Mapping between Prince Anand's manuscript *Irrationality of the 2-adic Dirichlet beta value $\beta_2(4)$* (December 2026) and the Lean 4 formalization in `Irrationality2adicBeta4`.

## Main Results and Lemmas

| Manuscript Reference | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1, $\chi_{-4}$ | `chiNeg4` | `comparator/ChallengeDefs.lean` |
| Eq. (1.1), $B_{m, \chi_{-4}}$, $\beta_2(4)$ | `genBernoulliChiNeg4`, `beta2At4Seq`, `beta2At4` | `comparator/ChallengeDefs.lean` |
| Eq. (1.2), $\mu(\xi)$ | `IsTwoAdicIrrationalityExponent`, `twoAdicIrrationalityMeasure` | `comparator/ChallengeDefs.lean` |
| Theorem 1.1 (Eq. 1.3) | `theorem_1_1` | `comparator/Challenge.lean`, `Irrationality2adicBeta4/Section6MainTheorem.lean` |
| Section 2.1, $C^1(\mathbb{Z}_2)$ and Volkenborn integral (Eqs. 2.1–2.3) | `StrictDiffZ2`, `c1Norm`, `volkenbornInt`, `volkenbornInt_tendsto`, `volkenbornInt_norm_le` | `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Lemma 2.1(a) (Eq. 2.4) | `lemma_2_1_a` | `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Lemma 2.1(b) (Eq. 2.5) | `lemma_2_1_b` | `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Lemma 2.1(c) (Eq. 2.6) | `lemma_2_1_c` | `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Proposition 2.2 (Eqs. 2.7–2.8) | `W2`, `beta2At4Seq_tendsto_W2`, `beta2At4Seq_tendsto`, `W2_eq_six_mul_beta2At4` | `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Lemma 2.3 | `lemma_2_3`, `twoAdicIrrationalityMeasure_beta2At4_eq_W2`, `irrational_beta2At4_of_W2` | `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Section 3.1, $R_n(u)$ (Eqs. 3.1–3.2) | `R_rat`, `R_rat_partial_fraction` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Lemma 3.1 (Eqs. 3.3–3.4) | `lemma_3_1_symm`, `lemma_3_1_sum_one`, `lemma_3_1_sum_two`, `lemma_3_1_sum_four` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Proposition 3.2 (Eqs. 3.5–3.7) | `S_n`, `A_n`, `B_n`, `prop_3_2` | `Irrationality2adicBeta4/Section3And4Algebra.lean`, `Irrationality2adicBeta4/Section6MainTheorem.lean` |
| Section 4.1, $G_M(x)$ (Eq. 4.1) | `G_rat`, `G_series`, `F_rat`, `F_series` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Lemma 4.1 (Eqs. 4.2–4.3) | `lemma_4_1`, `lemma_4_1_s` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Section 4.2, $\tilde{D}_n, e_2(n), M_n$ (Eqs. 4.4–4.6) | `Dtilde`, `e2`, `M_n` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Lemma 4.2 (odd primes $p > n$) | `double_zero_deriv_identity`, `lemma_4_2_c_coeff`, `lemma_4_2_A`, `lemma_4_2_B` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Lemma 4.3 (odd primes $3 \le p \le n$) | `lemma_4_3_c_coeff`, `lemma_4_3_A`, `lemma_4_3_B` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Lemma 4.4 ($p = 2$) | `lemma_4_4_c_coeff`, `lemma_4_4_A`, `lemma_4_4_B` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Proposition 4.5 ($M_n A_n, M_n B_n \in \mathbb{Z}$) | `a_int`, `b_int`, `a_int_cast`, `b_int_cast`, `prop_4_5` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Lemma 4.7 (Eqs. 4.7–4.8) | `lemma_4_7_c_coeff`, `lemma_4_7_A`, `lemma_4_7_B` | `Irrationality2adicBeta4/Section3And4Algebra.lean` |
| Prime Number Theorem for $\theta(n)$ (used in Prop. 4.8) | `newman_tauberian`, `pnt_psi`, `pnt_theta`, `pnt_theta_upper` | `Irrationality2adicBeta4/PrimeNumberTheorem.lean` |
| Proposition 4.8 (Eq. 4.9) | `log_Dtilde_le_tight`, `prop_4_8` | `Irrationality2adicBeta4/Section3And4Algebra.lean`, `Irrationality2adicBeta4/Section6MainTheorem.lean` |
| Lemma 5.1 (Eqs. 5.1–5.3) | `Q_n`, `U_series`, `hasUnit2AdicBound_U_series`, `tsum_u_coeff_eq_U_n_eval`, `R_n_eval_four_mul` | `Irrationality2adicBeta4/Section5GeneratingFunction.lean` |
| Lemma 5.2 (Eqs. 5.4–5.7) | `volkPoly_Q_n`, `padicValRat_volkPoly_Q_n` | `Irrationality2adicBeta4/Section5GeneratingFunction.lean` |
| Lemma 5.3 (Eqs. 5.8–5.9) | `derivative_G_series_eq`, `coeff_G_series_eq_D_poly`, `I_n_genfun` | `Irrationality2adicBeta4/Section5GeneratingFunction.lean` |
| Lemma 5.4 (Eq. 5.10) | `J_val_div_I_n_zero`, `factorial_mul_coeff_W_series_pow`, `padicValRat_volkPoly_Q_n_mul_X_pow_ge` | `Irrationality2adicBeta4/Section5GeneratingFunction.lean` |
| Proposition 5.5 (Eqs. 5.11–5.13) | `volkenbornInt_poly_eval`, `prop_5_5_S_n`, `linear_form_eq_and_norm`, `prop_5_5_asymp` | `Irrationality2adicBeta4/Section6MainTheorem.lean` |
| Section 6.1 (Irrationality of $\beta_2(4)$) | `W2_irrational`, `irrational_beta2At4_of_W2` | `Irrationality2adicBeta4/Section6MainTheorem.lean`, `Irrationality2adicBeta4/Section2Volkenborn.lean` |
| Section 6.2 (Irrationality measure bound) | `isTwoAdicIrrationalityExponent_W2_of_gt`, `W2_irrationality_measure_le`, `mu_bound_lt` | `Irrationality2adicBeta4/Section6MainTheorem.lean` |

## Notes on Formalization Choices

1. **External prerequisites proved directly**: Schikhof's existence and continuity bound for Volkenborn integrals on $C^1(\mathbb{Z}_2)$ and the Prime Number Theorem for Chebyshev's $\theta(n)$ are proved in `Section2Volkenborn.lean` and `PrimeNumberTheorem.lean` respectively rather than assumed as hypotheses or axioms.
2. **Definition of $\beta_2(4)$**: Defined in `ChallengeDefs.lean` as the 2-adic limit $\lim_{r \to \infty} (-B_{2^r - 3, \chi_{-4}} / (2^r - 3)) \in \mathbb{Q}_2$; convergence of the sequence is proved explicitly as the first conjunct of `theorem_1_1`.
3. **Construction of partial fraction coefficients**: `c_coeff` is defined directly via the Taylor coefficients of $F_{n,j}(\varepsilon)$ (Lemma 4.1) and shown to satisfy the partial fraction identity `R_rat_partial_fraction` by clearing denominators.
4. **Index selection in Section 6.2**: In `isTwoAdicIrrationalityExponent_W2_of_gt`, the approximation index is chosen explicitly as $n = \lfloor \log(2H) / (\alpha - \beta - 2\varepsilon) \rfloor + 1$ rather than as the minimal index violating $|a_n W_2 + b_n|_2 \ge (2 H H_n)^{-1}$; both yield the same exponent $\frac{20 \log 2}{8 \log 2 - 5}$.
5. **Illustrative remarks and examples**: Numerical examples (Examples 3.3 and 5.6) and expository remarks (Remarks 2.4 and 4.6) are not formalized as standalone Lean theorems.
