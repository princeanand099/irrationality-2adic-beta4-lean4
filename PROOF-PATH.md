# Proof Architecture

1. **Volkenborn Integration and $\beta_2(4)$ (Section 2)**
   - `Section2Volkenborn` develops the $C^1(\mathbb{Z}_2)$ Banach algebra (`StrictDiffZ2`, `diffQuot`, `c1Norm`), proves existence and continuity of the Volkenborn integral (`volkenbornInt_tendsto`, `volkenbornInt_norm_le`), establishes Lemma 2.1(a)–(c), identifies $`W_2 = \int_{\mathbb{Z}_2} (4t + 1)^{-3}\,dt = 6\beta_2(4)`$ (`beta2At4Seq_tendsto`, `W2_eq_six_mul_beta2At4`, Proposition 2.2), and proves scaling invariance of the 2-adic irrationality measure (`lemma_2_3`).

2. **Rational Functions, Denominators, and Prime Number Theorem (Sections 3–4)**
   - `Section3And4Algebra` defines $R_n(u)$, $G_M(x)$, $F_{n,j}(\varepsilon)$, and the partial fraction coefficients `c_coeff`, proving Lemma 4.1, `R_rat_partial_fraction`, and Lemma 3.1 (`lemma_3_1_symm`, `lemma_3_1_sum_one/two/four`).
   - Double-zero differentiation at $u_0 = -4(j - m)$ (`double_zero_deriv_identity`) yields Lemma 4.2 (odd primes $p > n$), combined with Lemma 4.3 ($3 \le p \le n$) and Lemma 4.4 ($p = 2$) to establish global integrality $`M_n A_n, M_n B_n \in \mathbb{Z}`$ (`prop_4_5`). Cauchy's integral formula on $|\varepsilon| = 1/4$ gives Lemma 4.7 and `log_Dtilde_le_tight`.
   - `PrimeNumberTheorem` proves Newman's Tauberian theorem (`newman_tauberian`) and deduces `pnt_psi`, `pnt_theta`, and `pnt_theta_upper` ($\theta(n) \le (1 + \varepsilon)n$ eventually) from Mathlib's $\zeta(s)$ nonvanishing on $\mathrm{Re}(s) \ge 1$.

3. **2-adic Valuation and Main Theorem (Sections 5–6)**
   - `Section5GeneratingFunction` proves the factorization $`R_n(4t) = 2^{6n} Q_n(t) U_n(t)`$ with $`v_2(u_r) \ge 2\lceil r/2\rceil`$ (Lemma 5.1), evaluates `volkPoly_Q_n` (Lemma 5.2), establishes the formal generating-function PDE (`derivative_G_series_eq`, `I_n_genfun`, Lemma 5.3), and proves the universal Stirling 2-adic valuation bound (`padicValRat_volkPoly_Q_n_mul_X_pow_ge`, Lemma 5.4).
   - `Section6MainTheorem` combines all four pillars to prove Proposition 3.2 (`prop_3_2`), Proposition 4.8 (`prop_4_8`), Proposition 5.5 (`prop_5_5_S_n`, `prop_5_5_asymp`), irrationality (`W2_irrational`), the irrationality measure bound (`W2_irrationality_measure_le`, `mu_bound_lt`), and `theorem_1_1`.

4. **Verification**
   - `AuditAxioms` prints axiom dependencies for 18 declarations.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), the locked zero-hypothesis statement (`Challenge.lean`), and the re-export entry point (`Solution.lean`) checked by `lake comparator`.
