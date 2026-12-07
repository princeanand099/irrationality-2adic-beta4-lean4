# Axiom Register

## External Axioms

None. Every declaration in `Irrationality2adicBeta4` is proved from Mathlib `v4.35.0` using only Lean 4's three standard foundational axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

## Comparator Configuration

`comparator.json` restricts the checked theorem (`Irrationality2adicBeta4.theorem_1_1`) to:

- `"definition_names": []`
- `"permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]`

## Audited Declarations (`Irrationality2adicBeta4/AuditAxioms.lean`)

Running `lake env lean Irrationality2adicBeta4/AuditAxioms.lean` confirms that all 18 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`:

1. `Irrationality2adicBeta4.theorem_1_1`
2. `Irrationality2adicBeta4.W2_irrational`
3. `Irrationality2adicBeta4.W2_irrationality_measure_le`
4. `Irrationality2adicBeta4.isTwoAdicIrrationalityExponent_W2_of_gt`
5. `Irrationality2adicBeta4.mu_bound_lt`
6. `Irrationality2adicBeta4.prop_3_2`
7. `Irrationality2adicBeta4.prop_4_5`
8. `Irrationality2adicBeta4.prop_4_8`
9. `Irrationality2adicBeta4.prop_5_5_S_n`
10. `Irrationality2adicBeta4.prop_5_5_asymp`
11. `Irrationality2adicBeta4.linear_form_eq_and_norm`
12. `Irrationality2adicBeta4.volkenbornInt_poly_eval`
13. `Irrationality2adicBeta4.pnt_theta`
14. `Irrationality2adicBeta4.pnt_theta_upper`
15. `Irrationality2adicBeta4.beta2At4Seq_tendsto`
16. `Irrationality2adicBeta4.W2_eq_six_mul_beta2At4`
17. `Irrationality2adicBeta4.twoAdicIrrationalityMeasure_beta2At4_eq_W2`
18. `Irrationality2adicBeta4.irrational_beta2At4_of_W2`
