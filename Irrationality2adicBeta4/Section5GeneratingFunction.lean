import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log

/-!
# Section 5: Factorization, Generating Function, and 2-Adic Valuation Bounds

This file formalizes the complete algebraic and combinatorial core of Section 5 of
*Irrationality of the 2-adic Dirichlet beta value `β₂(4)`*:

- The rational polynomial Volkenborn functional `volkPoly : Polynomial ℚ →ₗ[ℚ] ℚ` defined on
  monomials by `volkPoly (X ^ k) = _root_.bernoulli k`, together with its shift identity, Bernoulli
  polynomial evaluation, and Mahler basis evaluation `volkPoly (choosePoly m) = (-1)^m / (m + 1)`.
- **Lemma 5.1**: Factorization `R_n(4t) = 2^(6n) Q_n(t) U_n(t)`, 2-adic coefficient bounds
  `v₂(u_0) = 0`, `v₂(u_r) ≥ 2 ⌈r / 2⌉`, and 2-adic convergence `∑' r, u_r t^r = U_n(t)` on `ℤ_[2]`.
- **Lemma 5.2**: Closed-form leading Volkenborn integral `volkPoly (Q_n n) = (n!)^4 / (2n + 1)!`
  (Eq. 5.4) and exact 2-adic valuation `v₂(volkPoly (Q_n n)) = 3 v₂(n!) - n` (Eq. 5.5), via the
  shifted binomial identities (Eq. 5.6 and Eq. 5.7).
- **Lemma 5.3**: Exponential generating function `∑_{r=0}^∞ I_n(r) z^r / r! = ∫₀¹ x^n D_r(x) dx`
  (Eq. 5.8) via the differential recurrence `D_{r+1}(x) = x d/dx ((1 - x) D_r(x))` (Eq. 5.9).
- **Lemma 5.4**: Universal 2-adic valuation lower bound
  `v₂(volkPoly (Q_n n * X^r)) ≥ v₂(volkPoly (Q_n n)) - ⌊log₂(r + 1)⌋` (Eq. 5.10).
- **Arithmetic Gap Lemma**: `⌊log₂(r + 1)⌋ + 1 ≤ 2 ⌈r / 2⌉` for all `r ≥ 1`.
-/

open scoped BigOperators
open Polynomial Finset

namespace Irrationality2adicBeta4

/-! ## Part 0: The Polynomial Volkenborn Functional `volkPoly` and Unit-Interval Integral `intUnit` -/

/-- The rational polynomial Volkenborn functional `volkPoly : ℚ[X] →ₗ[ℚ] ℚ`, defined on monomials
    by `volkPoly (X ^ k) = _root_.bernoulli k`. -/
noncomputable def volkPoly : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun p := p.sum (fun k c => c * _root_.bernoulli k)
  map_add' p q := Polynomial.sum_add_index p q (fun k c => c * _root_.bernoulli k)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' a p := by
    simp only [RingHom.id_apply, smul_eq_mul]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [smul_add,
        Polynomial.sum_add_index (a • p) (a • q) (fun k c => c * _root_.bernoulli k)
          (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Polynomial.sum_add_index p q (fun k c => c * _root_.bernoulli k)
          (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        hp, hq, mul_add]
    | monomial k c =>
      simp only [Polynomial.smul_monomial, smul_eq_mul, Polynomial.sum_monomial_index, zero_mul]
      ring

@[simp]
lemma volkPoly_monomial (k : ℕ) (c : ℚ) :
    volkPoly (Polynomial.monomial k c) = c * _root_.bernoulli k := by
  simp [volkPoly, Polynomial.sum_monomial_index]

@[simp]
lemma volkPoly_X_pow (k : ℕ) : volkPoly (X ^ k : Polynomial ℚ) = _root_.bernoulli k := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, volkPoly_monomial, one_mul]

@[simp]
lemma volkPoly_C (c : ℚ) : volkPoly (C c) = c := by
  rw [← Polynomial.monomial_zero_left, volkPoly_monomial, _root_.bernoulli_zero, mul_one]

lemma volkPoly_X_add_C_pow (a : ℚ) (k : ℕ) :
    volkPoly ((X + C a) ^ k) = (Polynomial.bernoulli k).eval a := by
  rw [add_pow, map_sum]
  have h1 : ∀ m ∈ range (k + 1),
      volkPoly (X ^ m * C a ^ (k - m) * (k.choose m : Polynomial ℚ)) =
      a ^ (k - m) * (k.choose m : ℚ) * _root_.bernoulli m := by
    intro m _
    have : X ^ m * C a ^ (k - m) * (k.choose m : Polynomial ℚ) =
        (a ^ (k - m) * (k.choose m : ℚ)) • (X ^ m : Polynomial ℚ) := by
      rw [Polynomial.smul_eq_C_mul, map_mul, map_pow, map_natCast]
      ring
    rw [this, map_smul, volkPoly_X_pow, smul_eq_mul]
  rw [Finset.sum_congr rfl h1]
  rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hmk, Nat.choose_symm hmk]
  ring

/-- Shift identity for `volkPoly`: `volkPoly (P(X + 1)) - volkPoly (P(X)) = P'(0)`. -/
lemma volkPoly_comp_X_add_one (P : Polynomial ℚ) :
    volkPoly (P.comp (X + 1)) - volkPoly P = (Polynomial.derivative P).eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, map_add, Polynomial.eval_add]
    linarith
  | monomial k c =>
    have hcomp : (Polynomial.monomial k c).comp (X + 1) = c • (X + C (1 : ℚ)) ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.smul_eq_C_mul, map_one]
    rw [hcomp, map_smul, volkPoly_X_add_C_pow, volkPoly_monomial, smul_eq_mul]
    have hB : (Polynomial.bernoulli k).eval 1 =
        (Polynomial.bernoulli k).eval 0 + (k : ℚ) * (0 : ℚ) ^ (k - 1) := by
      simpa using Polynomial.bernoulli_eval_one_add k 0
    have hB0 : (Polynomial.bernoulli k).eval 0 = _root_.bernoulli k :=
      Polynomial.bernoulli_eval_zero k
    rw [hB, hB0, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- The binomial polynomial `choosePoly m = X (X - 1) ⋯ (X - m + 1) / m! = \binom{X}{m}`. -/
noncomputable def choosePoly (m : ℕ) : Polynomial ℚ :=
  ((m.factorial : ℚ)⁻¹) • descPochhammer ℚ m

lemma choosePoly_zero : choosePoly 0 = 1 := by
  simp [choosePoly]

lemma choosePoly_eval_nat (m t : ℕ) :
    (choosePoly m).eval (t : ℚ) = (t.choose m : ℚ) := by
  simp only [choosePoly, Polynomial.eval_smul, smul_eq_mul]
  rw [descPochhammer_eval_eq_descFactorial]
  rw [Nat.choose_eq_descFactorial_div_factorial]
  have hdiv : m.factorial ∣ t.descFactorial m := Nat.factorial_dvd_descFactorial t m
  rw [Nat.cast_div hdiv (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  field_simp

/-- Pascal's identity for `choosePoly`: `choose(X + 1, m + 1) - choose(X, m + 1) = choose(X, m)`. -/
lemma choosePoly_comp_X_add_one (m : ℕ) :
    (choosePoly (m + 1)).comp (X + 1) - choosePoly (m + 1) = choosePoly m := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have h1 : (t : ℚ) + 1 = ((t + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [h1, choosePoly_eval_nat, choosePoly_eval_nat, choosePoly_eval_nat]
  rw [Nat.choose_succ_succ]
  push_cast
  ring

/-- Derivative of `descPochhammer ℚ (m + 1)` evaluated at `0` equals `(-1)^m * m!`. -/
lemma derivative_descPochhammer_eval_zero (m : ℕ) :
    (Polynomial.derivative (descPochhammer ℚ (m + 1))).eval 0 =
      (-1 : ℚ) ^ m * (m.factorial : ℚ) := by
  induction m with
  | zero =>
    simp [descPochhammer_one]
  | succ m ih =>
    rw [descPochhammer_succ_right]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_natCast, sub_zero, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, zero_sub]
    have h0 : (descPochhammer ℚ (m + 1)).eval 0 = 0 := by
      rw [descPochhammer_succ_left]
      simp
    rw [ih, h0, add_zero, Nat.factorial_succ]
    push_cast
    ring

/-- Volkenborn integral of the Mahler basis polynomial (Lemma 2.1(b)):
    `volkPoly (choosePoly m) = (-1)^m / (m + 1)`. -/
lemma volkPoly_choosePoly (m : ℕ) :
    volkPoly (choosePoly m) = (-1 : ℚ) ^ m / ((m : ℚ) + 1) := by
  rw [← choosePoly_comp_X_add_one m, map_sub, volkPoly_comp_X_add_one]
  simp only [choosePoly, Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul]
  rw [derivative_descPochhammer_eval_zero, Nat.factorial_succ]
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The purely algebraic unit-interval integral functional `intUnit : ℚ[X] →ₗ[ℚ] ℚ`,
    defined on monomials by `intUnit (X^k) = 1 / (k + 1)`. -/
noncomputable def intUnit : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun p := p.sum (fun k c => c / ((k : ℚ) + 1))
  map_add' p q := Polynomial.sum_add_index p q (fun k c => c / ((k : ℚ) + 1))
    (fun _ => zero_div _) (fun _ _ _ => add_div _ _ _)
  map_smul' a p := by
    simp only [RingHom.id_apply, smul_eq_mul]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [smul_add,
        Polynomial.sum_add_index (a • p) (a • q) (fun k c => c / ((k : ℚ) + 1))
          (fun _ => zero_div _) (fun _ _ _ => add_div _ _ _),
        Polynomial.sum_add_index p q (fun k c => c / ((k : ℚ) + 1))
          (fun _ => zero_div _) (fun _ _ _ => add_div _ _ _),
        hp, hq, mul_add]
    | monomial k c =>
      simp only [Polynomial.smul_monomial, smul_eq_mul, Polynomial.sum_monomial_index, zero_div]
      ring

@[simp]
lemma intUnit_monomial (k : ℕ) (c : ℚ) :
    intUnit (Polynomial.monomial k c) = c / ((k : ℚ) + 1) := by
  simp [intUnit, Polynomial.sum_monomial_index]

@[simp]
lemma intUnit_X_pow (k : ℕ) : intUnit (X ^ k : Polynomial ℚ) = 1 / ((k : ℚ) + 1) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, intUnit_monomial]

lemma continuous_eval_real_poly (P : Polynomial ℝ) : Continuous (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact continuous_const.mul (continuous_pow k)

lemma intUnit_eq_intervalIntegral (P : Polynomial ℚ) :
    (intUnit P : ℝ) = ∫ x in (0 : ℝ)..1, (P.map (Rat.castHom ℝ)).eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Rat.cast_add, Polynomial.map_add, Polynomial.eval_add]
    rw [intervalIntegral.integral_add]
    · rw [hp, hq]
    · exact (continuous_eval_real_poly _).intervalIntegrable 0 1
    · exact (continuous_eval_real_poly _).intervalIntegrable 0 1
  | monomial k c =>
    rw [intUnit_monomial]
    simp only [Polynomial.map_monomial, Rat.coe_castHom, Polynomial.eval_monomial]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp [div_eq_mul_inv]

/-- Algebraic Fundamental Theorem of Calculus for `intUnit`. -/
lemma intUnit_derivative (P : Polynomial ℚ) :
    intUnit (Polynomial.derivative P) = P.eval 1 - P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add]
    linarith
  | monomial k c =>
    rw [Polynomial.derivative_monomial, intUnit_monomial, Polynomial.eval_monomial,
      Polynomial.eval_monomial]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel, one_pow, mul_one, zero_pow (Nat.succ_ne_zero k'), mul_zero,
        sub_zero]
      have hne : ((k' : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp

/-- Algebraic integration by parts for `intUnit`. -/
lemma intUnit_mul_derivative (P Q : Polynomial ℚ) :
    intUnit (P * Polynomial.derivative Q) =
      P.eval 1 * Q.eval 1 - P.eval 0 * Q.eval 0 - intUnit (Polynomial.derivative P * Q) := by
  have h := intUnit_derivative (P * Q)
  rw [Polynomial.derivative_mul, map_add, Polynomial.eval_mul, Polynomial.eval_mul] at h
  linarith

/-- Beta integral evaluation: `intUnit (X^a * (1 - X)^n) = a! * n! / (a + n + 1)!`. -/
lemma intUnit_X_pow_mul_one_sub_pow (a n : ℕ) :
    intUnit (X ^ a * (1 - X : Polynomial ℚ) ^ n) =
      ((a.factorial * n.factorial : ℕ) : ℚ) / ((a + n + 1).factorial : ℚ) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, intUnit_X_pow, Nat.factorial_zero, add_zero,
      Nat.factorial_succ]
    have ha : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  | succ n ih =>
    have hsplit : (X : Polynomial ℚ) ^ a * (1 - X) ^ (n + 1) =
        X ^ a * (1 - X) ^ n - X ^ (a + 1) * (1 - X) ^ n := by ring
    rw [hsplit, map_sub, ih a, ih (a + 1)]
    have h1 : a + (n + 1) + 1 = (a + n + 1) + 1 := by omega
    have h2 : a + 1 + n + 1 = (a + n + 1) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ (a + n + 1), Nat.factorial_succ n, Nat.factorial_succ a]
    have hf1 : ((a + n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (((a + n + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Symmetry of `intUnit` under `x ↦ 1 - x`. -/
lemma intUnit_comp_one_sub (P : Polynomial ℚ) :
    intUnit (P.comp (1 - X)) = intUnit P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, map_add, hp, hq]
  | monomial k c =>
    have hcomp : (Polynomial.monomial k c).comp (1 - X) =
        c • (X ^ 0 * (1 - X : Polynomial ℚ) ^ k) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.smul_eq_C_mul, pow_zero, one_mul]
    rw [hcomp, map_smul, intUnit_X_pow_mul_one_sub_pow, intUnit_monomial, smul_eq_mul]
    simp only [Nat.factorial_zero, one_mul, zero_add, Nat.factorial_succ]
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

/-! ## Part 1: Lemma 5.1 — Factorization, Power Series `U_series`, and 2-Adic Convergence -/

/-- `Q_n(t) = ∏_{m=1}^n (t + m)^2 ∈ ℚ[t]` (Eq. 5.1). -/
noncomputable def Q_n (n : ℕ) : Polynomial ℚ :=
  ∏ m ∈ Finset.Icc 1 n, (X + C (m : ℚ)) ^ 2

/-- Predicate capturing formal power series `∑ a_r X^r ∈ ℚ[[X]]` with `v₂(a₀) = 0` (`a₀ ≠ 0`)
    and `v₂(a_r) ≥ 2 ⌈r / 2⌉` for all `r ≥ 1`. -/
def HasUnit2AdicBound (f : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 f ≠ 0 ∧
  padicValRat 2 (PowerSeries.coeff 0 f) = 0 ∧
  ∀ r : ℕ, 1 ≤ r →
    PowerSeries.coeff r f = 0 ∨ (2 * ((r + 1) / 2 : ℕ) : ℤ) ≤ padicValRat 2 (PowerSeries.coeff r f)

/-- Subadditivity of `⌈r / 2⌉`: `⌈a / 2⌉ + ⌈b / 2⌉ ≥ ⌈(a + b) / 2⌉`. -/
lemma ceil_half_subadd (a b : ℕ) : (a + b + 1) / 2 ≤ (a + 1) / 2 + (b + 1) / 2 := by
  omega

/-- Auxiliary: `padicValRat 2` of an odd natural number is `0`. -/
lemma padicValRat_two_of_odd_nat {m : ℕ} (hm : m % 2 = 1) :
    padicValRat 2 (m : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  have hndvd : ¬ (2 ∣ m) := by omega
  simp [padicValNat.eq_zero_of_not_dvd hndvd]

/-- Auxiliary: `padicValRat 2 (4 : ℚ) = 2`. -/
lemma padicValRat_two_four : padicValRat 2 (4 : ℚ) = 2 := by
  have h4 : (4 : ℚ) = ((4 : ℕ) : ℚ) := by norm_num
  rw [h4, padicValRat.of_nat]
  have : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  omega

/-- Ultrametric inequality for finite sums in `padicValRat 2`. -/
lemma padicValRat_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℚ) (B : ℤ)
    (h : ∀ i ∈ s, f i = 0 ∨ B ≤ padicValRat 2 (f i)) :
    ∑ i ∈ s, f i = 0 ∨ B ≤ padicValRat 2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rcases h1 with ha0 | hBa
    · rw [ha0, zero_add]; exact h2
    · rcases h2 with hs0 | hBs
      · rw [hs0, add_zero]; right; exact hBa
      · by_cases hsum : f a + ∑ i ∈ s, f i = 0
        · left; exact hsum
        · right
          exact le_trans (le_min hBa hBs) (padicValRat.min_le_padicValRat_add hsum)

lemma HasUnit2AdicBound.one : HasUnit2AdicBound (1 : PowerSeries ℚ) := by
  refine ⟨by simp, by simp, fun r hr => ?_⟩
  left
  rw [PowerSeries.coeff_one, ite_eq_right (by omega)]

lemma HasUnit2AdicBound.mul {f g : PowerSeries ℚ}
    (hf : HasUnit2AdicBound f) (hg : HasUnit2AdicBound g) :
    HasUnit2AdicBound (f * g) := by
  rcases hf with ⟨hf0, hfv0, hfr⟩
  rcases hg with ⟨hg0, hgv0, hgr⟩
  have h0mul : PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0mul]; exact mul_ne_zero hf0 hg0
  · rw [h0mul, padicValRat.mul hf0 hg0, hfv0, hgv0, add_zero]
  · intro r hr
    rw [PowerSeries.coeff_mul]
    refine padicValRat_sum_ge _ _ _ fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = r := Finset.mem_antidiagonal.mp hkl
    have hval1 : PowerSeries.coeff kl.1 f = 0 ∨
        (2 * ((kl.1 + 1) / 2 : ℕ) : ℤ) ≤ padicValRat 2 (PowerSeries.coeff kl.1 f) := by
      rcases Nat.eq_zero_or_pos kl.1 with h0 | hpos
      · rw [h0]; right; rw [hfv0]; norm_num
      · exact hfr kl.1 hpos
    have hval2 : PowerSeries.coeff kl.2 g = 0 ∨
        (2 * ((kl.2 + 1) / 2 : ℕ) : ℤ) ≤ padicValRat 2 (PowerSeries.coeff kl.2 g) := by
      rcases Nat.eq_zero_or_pos kl.2 with h0 | hpos
      · rw [h0]; right; rw [hgv0]; norm_num
      · exact hgr kl.2 hpos
    rcases hval1 with h10 | hv1
    · left; simp [h10]
    · rcases hval2 with h20 | hv2
      · left; simp [h20]
      · by_cases h1 : PowerSeries.coeff kl.1 f = 0
        · left; simp [h1]
        · by_cases h2 : PowerSeries.coeff kl.2 g = 0
          · left; simp [h2]
          · right
            rw [padicValRat.mul h1 h2]
            have hceil : (r + 1) / 2 ≤ (kl.1 + 1) / 2 + (kl.2 + 1) / 2 := by
              rw [← hsum]; exact ceil_half_subadd kl.1 kl.2
            omega

lemma HasUnit2AdicBound.pow {f : PowerSeries ℚ} (hf : HasUnit2AdicBound f) (k : ℕ) :
    HasUnit2AdicBound (f ^ k) := by
  induction k with
  | zero => simpa using HasUnit2AdicBound.one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

lemma HasUnit2AdicBound.prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, HasUnit2AdicBound (f i)) :
    HasUnit2AdicBound (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasUnit2AdicBound.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Inverse power series `(4X + (4j + 1))⁻¹ ∈ ℚ[[X]]` defined explicitly via geometric expansion:
    `∑_{r=0}^∞ (-1)^r * (4j + 1)^{-(r+1)} * 4^r * X^r`. -/
noncomputable def invLinearSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => (-1 : ℚ) ^ r * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1) * (4 : ℚ) ^ r

lemma invLinearSeries_mul (j : ℕ) :
    (PowerSeries.C ((4 * j + 1 : ℕ) : ℚ) + PowerSeries.C (4 : ℚ) * PowerSeries.X) *
      invLinearSeries j = 1 := by
  have ha : ((4 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  ext r
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul]
  cases r with
  | zero =>
    simp only [invLinearSeries, PowerSeries.coeff_mk, pow_zero, one_mul, zero_add, pow_one,
      mul_one, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_one, ↓reduceIte]
    exact mul_inv_cancel₀ ha
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [invLinearSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte]
    have h1 : ((4 * j + 1 : ℕ) : ℚ) * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 2) =
        ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1) := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    calc ((4 * j + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (r + 1) * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 2) * (4 : ℚ) ^ (r + 1)) +
          4 * ((-1 : ℚ) ^ r * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1) * (4 : ℚ) ^ r)
        = (-1 : ℚ) ^ (r + 1) * (((4 * j + 1 : ℕ) : ℚ) * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 2)) * (4 : ℚ) ^ (r + 1) +
          4 * ((-1 : ℚ) ^ r * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1) * (4 : ℚ) ^ r) := by ring
      _ = (-1 : ℚ) ^ (r + 1) * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1) * (4 : ℚ) ^ (r + 1) +
          4 * ((-1 : ℚ) ^ r * ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1) * (4 : ℚ) ^ r) := by rw [h1]
      _ = 0 := by rw [pow_succ, pow_succ]; ring

/-- The formal power series `U_n(t) = (4t + 2n + 1) ∏_{m=1}^n (2t + 2m - 1)^2 / ∏_{j=0}^n (4t + 4j + 1)^4`
    in `ℚ[[X]]` (Eq. 5.2). -/
noncomputable def U_series (n : ℕ) : PowerSeries ℚ :=
  (PowerSeries.C ((2 * n + 1 : ℕ) : ℚ) + PowerSeries.C (4 : ℚ) * PowerSeries.X) *
  (∏ m ∈ Finset.Icc 1 n,
    (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2) *
  (∏ j ∈ Finset.range (n + 1), (invLinearSeries j) ^ 4)

/-- The `r`-th Taylor coefficient `u_r` of `U_n(t)`. -/
noncomputable def u_coeff (n r : ℕ) : ℚ := PowerSeries.coeff r (U_series n)

lemma hasUnit2AdicBound_linear_num (n : ℕ) :
    HasUnit2AdicBound (PowerSeries.C ((2 * n + 1 : ℕ) : ℚ) + PowerSeries.C (4 : ℚ) * PowerSeries.X) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X,
      mul_zero, add_zero]
    positivity
  · simp only [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X,
      mul_zero, add_zero]
    exact padicValRat_two_of_odd_nat (by omega)
  · intro r hr
    rcases r with _ | r'
    · omega
    · rcases r' with _ | r''
      · right
        simp only [map_add, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte, zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ↓reduceIte, mul_one, padicValRat_two_four]
        norm_num
      · left
        simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          show r'' + 2 ≠ 0 by omega, show r'' + 2 ≠ 1 by omega, ↓reduceIte, mul_zero, add_zero]

lemma hasUnit2AdicBound_sq_factor (m : ℕ) (hm : 1 ≤ m) :
    HasUnit2AdicBound ((PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2) := by
  have hexp : (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 =
      PowerSeries.C (((2 * m - 1) ^ 2 : ℕ) : ℚ) +
      PowerSeries.C (4 * ((2 * m - 1 : ℕ) : ℚ)) * PowerSeries.X +
      PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 2 := by
    simp only [Nat.cast_pow, map_pow, map_mul, map_ofNat]
    ring
  rw [hexp]
  have hodd : (2 * m - 1) % 2 = 1 := by omega
  have hodd_sq : ((2 * m - 1) ^ 2) % 2 = 1 := by
    rw [Nat.pow_mod, hodd]
  have hne : ((2 * m - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX2_0 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [PowerSeries.coeff_X_pow]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X,
      hX2_0, mul_zero, add_zero]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero 2 (by omega))
  · simp only [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X,
      hX2_0, mul_zero, add_zero]
    exact padicValRat_two_of_odd_nat hodd_sq
  · intro r hr
    match r with
    | 0 => omega
    | 1 =>
      right
      simp only [map_add, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ↓reduceIte, mul_one,
        PowerSeries.coeff_X_pow, show (1 : ℕ) ≠ 2 by omega, mul_zero, add_zero]
      rw [padicValRat.mul (by norm_num) hne, padicValRat_two_of_odd_nat hodd, add_zero,
        padicValRat_two_four]
      norm_num
    | 2 =>
      right
      simp only [map_add, PowerSeries.coeff_C, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, show (2 : ℕ) ≠ 1 by omega, mul_zero,
        PowerSeries.coeff_X_pow, ↓reduceIte, mul_one, padicValRat_two_four]
      norm_num
    | r + 3 =>
      left
      simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow, show r + 3 ≠ 0 by omega, show r + 3 ≠ 1 by omega,
        show r + 3 ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]

lemma hasUnit2AdicBound_invLinearSeries (j : ℕ) :
    HasUnit2AdicBound (invLinearSeries j) := by
  have hodd : (4 * j + 1) % 2 = 1 := by omega
  have hne : ((4 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [invLinearSeries, PowerSeries.coeff_mk, pow_zero, one_mul, zero_add, pow_one, mul_one]
    exact inv_ne_zero hne
  · simp only [invLinearSeries, PowerSeries.coeff_mk, pow_zero, one_mul, zero_add, pow_one,
      mul_one, padicValRat.inv]
    rw [padicValRat_two_of_odd_nat hodd, neg_zero]
  · intro r hr
    right
    simp only [invLinearSeries, PowerSeries.coeff_mk]
    have h1 : (-1 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have h2 : ((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (inv_ne_zero hne)
    have h3 : (4 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    rw [padicValRat.mul (mul_ne_zero h1 h2) h3, padicValRat.mul h1 h2]
    have hv1 : padicValRat 2 ((-1 : ℚ) ^ r) = 0 := by
      rw [padicValRat.pow, padicValRat.neg, padicValRat.one, mul_zero]
    have hv2 : padicValRat 2 (((4 * j + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1)) = 0 := by
      rw [padicValRat.pow, padicValRat.inv, padicValRat_two_of_odd_nat hodd, neg_zero, mul_zero]
    have hv3 : padicValRat 2 ((4 : ℚ) ^ r) = 2 * (r : ℤ) := by
      rw [padicValRat.pow, padicValRat_two_four]
      ring
    rw [hv1, hv2, hv3, zero_add, zero_add]
    have : (r + 1) / 2 ≤ r := by omega
    omega

/-- **Lemma 5.1 (coefficient bounds)**: `U_series n` satisfies `HasUnit2AdicBound`. -/
lemma hasUnit2AdicBound_U_series (n : ℕ) : HasUnit2AdicBound (U_series n) := by
  unfold U_series
  refine ((hasUnit2AdicBound_linear_num n).mul ?_).mul ?_
  · exact HasUnit2AdicBound.prod _ _ fun m hm =>
      hasUnit2AdicBound_sq_factor m (Finset.mem_Icc.mp hm).1
  · exact HasUnit2AdicBound.prod _ _ fun j _ =>
      (hasUnit2AdicBound_invLinearSeries j).pow 4

lemma u_coeff_zero_ne_zero (n : ℕ) : u_coeff n 0 ≠ 0 :=
  (hasUnit2AdicBound_U_series n).1

lemma padicValRat_u_coeff_zero (n : ℕ) : padicValRat 2 (u_coeff n 0) = 0 :=
  (hasUnit2AdicBound_U_series n).2.1

lemma padicValRat_u_coeff_ge (n r : ℕ) (hr : 1 ≤ r) :
    u_coeff n r = 0 ∨ (2 * ((r + 1) / 2 : ℕ) : ℤ) ≤ padicValRat 2 (u_coeff n r) :=
  (hasUnit2AdicBound_U_series n).2.2 r hr

/-- 2-adic norm bound for a rational `q` with `v₂(q) ≥ k`. -/
lemma padic_norm_ratCast_le_of_val_ge {q : ℚ} {k : ℤ}
    (hq : q = 0 ∨ k ≤ padicValRat 2 q) :
    ‖(q : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-k) := by
  rcases hq with rfl | hk
  · simp only [Rat.cast_zero, norm_zero]
    positivity
  · by_cases hq0 : q = 0
    · simp only [hq0, Rat.cast_zero, norm_zero]; positivity
    · have hq0' : (q : ℚ_[2]) ≠ 0 := by exact_mod_cast hq0
      rw [Padic.norm_eq_zpow_neg_valuation hq0', Padic.valuation_ratCast]
      have h2 : (1 : ℝ) ≤ 2 := by norm_num
      exact zpow_le_zpow_right₀ h2 (neg_le_neg hk)

lemma norm_coeff_le_of_hasUnit2AdicBound {f : PowerSeries ℚ} (hf : HasUnit2AdicBound f) (r : ℕ) :
    ‖((PowerSeries.coeff r f : ℚ) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := padic_norm_ratCast_le_of_val_ge (q := PowerSeries.coeff 0 f) (k := 0) (Or.inr hf.2.1.ge)
    simpa using this
  · exact padic_norm_ratCast_le_of_val_ge (hf.2.2 r hr)

lemma summable_norm_coeff_mul_pow_of_hasUnit2AdicBound {f : PowerSeries ℚ}
    (hf : HasUnit2AdicBound f) (t : ℤ_[2]) :
    Summable (fun r : ℕ => ‖((PowerSeries.coeff r f : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r‖) := by
  have hgeom : Summable (fun r : ℕ => ((1 / 2 : ℝ) ^ r)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hgeom
  rw [norm_mul, norm_pow]
  have ht : ‖(t : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one t
  have hpow : ‖(t : ℚ_[2])‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) ht
  calc ‖((PowerSeries.coeff r f : ℚ) : ℚ_[2])‖ * ‖(t : ℚ_[2])‖ ^ r
      ≤ ‖((PowerSeries.coeff r f : ℚ) : ℚ_[2])‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖((PowerSeries.coeff r f : ℚ) : ℚ_[2])‖ := mul_one _
    _ ≤ (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) := norm_coeff_le_of_hasUnit2AdicBound hf r
    _ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        have : r ≤ 2 * ((r + 1) / 2) := by omega
        omega
    _ = (1 / 2 : ℝ) ^ r := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Evaluation of `U_n(t)` in `ℚ_[2]` (Eq. 5.2). -/
noncomputable def U_n_eval (n : ℕ) (t : ℚ_[2]) : ℚ_[2] :=
  (4 * t + ((2 * n + 1 : ℕ) : ℚ_[2])) *
  (∏ m ∈ Finset.Icc 1 n, (2 * t + ((2 * m - 1 : ℕ) : ℚ_[2])) ^ 2) /
  (∏ j ∈ Finset.range (n + 1), (4 * t + ((4 * j + 1 : ℕ) : ℚ_[2])) ^ 4)

/-- Evaluation of `R_n(u)` in `ℚ_[2]` (Eq. 3.1). -/
noncomputable def R_n_eval (n : ℕ) (u : ℚ_[2]) : ℚ_[2] :=
  (u + ((2 * n + 1 : ℕ) : ℚ_[2])) *
  (∏ k ∈ Finset.Icc 1 (2 * n), (u + ((2 * k : ℕ) : ℚ_[2])) ^ 2) /
  (∏ j ∈ Finset.range (n + 1), (u + ((4 * j + 1 : ℕ) : ℚ_[2])) ^ 4)

lemma tsum_mul_of_hasUnit2AdicBound {f g : PowerSeries ℚ}
    (hf : HasUnit2AdicBound f) (hg : HasUnit2AdicBound g) (t : ℤ_[2]) :
    (∑' r : ℕ, ((PowerSeries.coeff r (f * g) : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) =
      (∑' r : ℕ, ((PowerSeries.coeff r f : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) *
      (∑' r : ℕ, ((PowerSeries.coeff r g : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_coeff_mul_pow_of_hasUnit2AdicBound hf t)
    (summable_norm_coeff_mul_pow_of_hasUnit2AdicBound hg t)]
  congr 1
  ext r
  rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hsum : kl.1 + kl.2 = r := Finset.mem_antidiagonal.mp hkl
  rw [Rat.cast_mul, ← hsum, pow_add]
  ring

lemma tsum_pow_of_hasUnit2AdicBound {f : PowerSeries ℚ} (hf : HasUnit2AdicBound f)
    (k : ℕ) (t : ℤ_[2]) :
    (∑' r : ℕ, ((PowerSeries.coeff r (f ^ k) : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) =
      (∑' r : ℕ, ((PowerSeries.coeff r f : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    rw [tsum_eq_single 0]
    · simp
    · intro r hr; simp [PowerSeries.coeff_one, hr]
  | succ k ih =>
    rw [pow_succ, pow_succ, tsum_mul_of_hasUnit2AdicBound (hf.pow k) hf t, ih]

lemma tsum_prod_of_hasUnit2AdicBound {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, HasUnit2AdicBound (f i)) (t : ℤ_[2]) :
    (∑' r : ℕ, ((PowerSeries.coeff r (∏ i ∈ s, f i) : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) =
      ∏ i ∈ s, (∑' r : ℕ, ((PowerSeries.coeff r (f i) : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [tsum_eq_single 0]
    · simp
    · intro r hr; simp [PowerSeries.coeff_one, hr]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [tsum_mul_of_hasUnit2AdicBound (hf a (Finset.mem_insert_self a s))
      (HasUnit2AdicBound.prod s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))) t]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma tsum_invLinearSeries (j : ℕ) (t : ℤ_[2]) :
    (∑' r : ℕ, ((PowerSeries.coeff r (invLinearSeries j) : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r) =
      (4 * (t : ℚ_[2]) + ((4 * j + 1 : ℕ) : ℚ_[2]))⁻¹ := by
  set a : ℚ_[2] := ((4 * j + 1 : ℕ) : ℚ_[2])
  have ha_ne : a ≠ 0 := by
    change ((4 * j + 1 : ℕ) : ℚ_[2]) ≠ 0
    exact Nat.cast_ne_zero.mpr (by omega)
  have ha_norm : ‖a‖ = 1 := by
    have hq : ((4 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have ha_eq : a = (((4 * j + 1 : ℕ) : ℚ) : ℚ_[2]) := by
      simp only [a, Rat.cast_natCast]
    rw [ha_eq, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hq), Padic.valuation_ratCast,
      padicValRat_two_of_odd_nat (by omega)]
    simp
  set ξ : ℚ_[2] := -(4 * (t : ℚ_[2]) * a⁻¹)
  have hξ_norm : ‖ξ‖ < 1 := by
    rw [norm_neg, norm_mul, norm_mul, norm_inv, ha_norm, inv_one, mul_one]
    have h4 : ‖(4 : ℚ_[2])‖ = (1 / 4 : ℝ) := by
      have : (4 : ℚ_[2]) = ((4 : ℚ) : ℚ_[2]) := by norm_num
      rw [this, Padic.norm_eq_zpow_neg_valuation (by norm_num), Padic.valuation_ratCast,
        padicValRat_two_four]
      norm_num
    rw [h4]
    have ht : ‖(t : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one t
    linarith
  have hterm : ∀ r : ℕ, ((PowerSeries.coeff r (invLinearSeries j) : ℚ) : ℚ_[2]) * (t : ℚ_[2]) ^ r =
      a⁻¹ * ξ ^ r := by
    intro r
    set tv : ℚ_[2] := (t : ℚ_[2])
    have hξr : ξ ^ r = (-1 : ℚ_[2]) ^ r * (4 : ℚ_[2]) ^ r * tv ^ r * a⁻¹ ^ r := by
      have : ξ = (-1 : ℚ_[2]) * 4 * tv * a⁻¹ := by simp only [ξ, tv]; ring
      rw [this, mul_pow, mul_pow, mul_pow]
    rw [hξr]
    simp only [invLinearSeries, PowerSeries.coeff_mk, a, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, Rat.cast_ofNat]
    rw [pow_succ']
    ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hξ_norm]
  have h1 : 1 - ξ = (4 * (t : ℚ_[2]) + a) * a⁻¹ := by
    simp only [ξ]
    field_simp [ha_ne]
    ring
  rw [h1, mul_inv, inv_inv, mul_comm (4 * (t : ℚ_[2]) + a)⁻¹ a, ← mul_assoc, inv_mul_cancel₀ ha_ne,
    one_mul]

/-- **Lemma 5.1 (2-adic evaluation)**: For all `t : ℤ_[2]`, the series `∑' r, u_r t^r` converges
    in `ℚ_[2]` to `U_n(t)`. -/
lemma tsum_u_coeff_eq_U_n_eval (n : ℕ) (t : ℤ_[2]) :
    (∑' r : ℕ, (u_coeff n r : ℚ_[2]) * (t : ℚ_[2]) ^ r) = U_n_eval n (t : ℚ_[2]) := by
  unfold u_coeff U_series
  rw [tsum_mul_of_hasUnit2AdicBound
    ((hasUnit2AdicBound_linear_num n).mul
      (HasUnit2AdicBound.prod _ _ fun m hm => hasUnit2AdicBound_sq_factor m (Finset.mem_Icc.mp hm).1))
    (HasUnit2AdicBound.prod _ _ fun j _ => (hasUnit2AdicBound_invLinearSeries j).pow 4) t]
  rw [tsum_mul_of_hasUnit2AdicBound (hasUnit2AdicBound_linear_num n)
    (HasUnit2AdicBound.prod _ _ fun m hm => hasUnit2AdicBound_sq_factor m (Finset.mem_Icc.mp hm).1) t]
  have hlin : (∑' r : ℕ,
      ((PowerSeries.coeff r (PowerSeries.C ((2 * n + 1 : ℕ) : ℚ) + PowerSeries.C (4 : ℚ) * PowerSeries.X) : ℚ) : ℚ_[2]) *
        (t : ℚ_[2]) ^ r) = 4 * (t : ℚ_[2]) + ((2 * n + 1 : ℕ) : ℚ_[2]) := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), map_add, PowerSeries.coeff_C_mul,
        pow_zero, mul_one, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_X, pow_one]
      push_cast; ring
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        hr.1, hr.2, ↓reduceIte, mul_zero, add_zero, Rat.cast_zero, zero_mul]
  have hquad : (∑' r : ℕ,
      ((PowerSeries.coeff r (∏ m ∈ Finset.Icc 1 n,
        (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2) : ℚ) : ℚ_[2]) *
        (t : ℚ_[2]) ^ r) = ∏ m ∈ Finset.Icc 1 n, (2 * (t : ℚ_[2]) + ((2 * m - 1 : ℕ) : ℚ_[2])) ^ 2 := by
    rw [tsum_prod_of_hasUnit2AdicBound _ _ (fun m hm => hasUnit2AdicBound_sq_factor m (Finset.mem_Icc.mp hm).1) t]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hexp : (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 =
        PowerSeries.C (((2 * m - 1) ^ 2 : ℕ) : ℚ) +
        PowerSeries.C (4 * ((2 * m - 1 : ℕ) : ℚ)) * PowerSeries.X +
        PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 2 := by
      simp only [Nat.cast_pow, map_pow, map_mul, map_ofNat]; ring
    rw [hexp, tsum_eq_sum (s := {0, 1, 2})]
    · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
        show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega,
        ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, pow_zero, pow_one]
      push_cast; ring
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow, hr.1, hr.2.1, hr.2.2, ↓reduceIte, mul_zero, add_zero,
        Rat.cast_zero, zero_mul]
  have hden : (∑' r : ℕ,
      ((PowerSeries.coeff r (∏ j ∈ Finset.range (n + 1), (invLinearSeries j) ^ 4) : ℚ) : ℚ_[2]) *
        (t : ℚ_[2]) ^ r) = (∏ j ∈ Finset.range (n + 1), (4 * (t : ℚ_[2]) + ((4 * j + 1 : ℕ) : ℚ_[2])) ^ 4)⁻¹ := by
    rw [tsum_prod_of_hasUnit2AdicBound _ _ (fun j _ => (hasUnit2AdicBound_invLinearSeries j).pow 4) t]
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [tsum_pow_of_hasUnit2AdicBound (hasUnit2AdicBound_invLinearSeries j) 4 t,
      tsum_invLinearSeries j t, inv_pow]
  rw [hlin, hquad, hden, U_n_eval, div_eq_mul_inv]

/-- **Lemma 5.1 (factorization Eq. 5.2)**: `R_n(4t) = 2^(6n) * Q_n(t) * U_n(t)` in `ℚ_[2]`. -/
lemma R_n_eval_four_mul (n : ℕ) (t : ℚ_[2]) :
    R_n_eval n (4 * t) =
      (2 : ℚ_[2]) ^ (6 * n) * (Q_n n).eval₂ (Rat.castHom ℚ_[2]) t * U_n_eval n t := by
  unfold R_n_eval U_n_eval Q_n
  have hsplit : ∏ k ∈ Finset.Icc 1 (2 * n), (4 * t + ((2 * k : ℕ) : ℚ_[2])) ^ 2 =
      (2 : ℚ_[2]) ^ (6 * n) *
        (∏ m ∈ Finset.Icc 1 n, (t + (m : ℚ_[2])) ^ 2) *
        (∏ m ∈ Finset.Icc 1 n, (2 * t + ((2 * m - 1 : ℕ) : ℚ_[2])) ^ 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc1 : Finset.Icc 1 (2 * (n + 1)) =
          insert (2 * n + 2) (insert (2 * n + 1) (Finset.Icc 1 (2 * n))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ih,
        hIcc2, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have heven : (4 * t + ((2 * (2 * n + 2) : ℕ) : ℚ_[2])) ^ 2 =
          (2 : ℚ_[2]) ^ 4 * (t + ((n + 1 : ℕ) : ℚ_[2])) ^ 2 := by
        push_cast; ring
      have hodd : (4 * t + ((2 * (2 * n + 1) : ℕ) : ℚ_[2])) ^ 2 =
          (2 : ℚ_[2]) ^ 2 * (2 * t + ((2 * (n + 1) - 1 : ℕ) : ℚ_[2])) ^ 2 := by
        have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [hsub]; push_cast; ring
      rw [heven, hodd]
      have hpow : (2 : ℚ_[2]) ^ (6 * (n + 1)) = (2 : ℚ_[2]) ^ 4 * (2 : ℚ_[2]) ^ 2 * (2 : ℚ_[2]) ^ (6 * n) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      ring
  have hQ : Polynomial.eval₂ (Rat.castHom ℚ_[2]) t (∏ m ∈ Finset.Icc 1 n, (X + C (m : ℚ)) ^ 2) =
      ∏ m ∈ Finset.Icc 1 n, (t + (m : ℚ_[2])) ^ 2 := by
    change (Polynomial.eval₂RingHom (Rat.castHom ℚ_[2]) t)
        (∏ m ∈ Finset.Icc 1 n, (X + C (m : ℚ)) ^ 2) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X]
  rw [hsplit, hQ]
  ring

/-! ## Part 2: Lemma 5.2 — Evaluation of the Leading Volkenborn Integral -/

/-- Chu–Vandermonde identity for `choosePoly`:
    `choose(X + n, m) = ∑_{j=0}^n \binom{n}{j} choose(X, m - j)` for `n ≤ m`. -/
lemma choosePoly_comp_add_nat (n m : ℕ) (hnm : n ≤ m) :
    (choosePoly m).comp (X + C (n : ℚ)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) • choosePoly (m - j) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
  have htn : (t : ℚ) + (n : ℚ) = ((t + n : ℕ) : ℚ) := by push_cast; ring
  rw [htn, choosePoly_eval_nat]
  simp_rw [choosePoly_eval_nat]
  norm_cast
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => t.choose a * n.choose b)]
  rw [← Finset.sum_range_reflect]
  have hsimp : ∑ j ∈ Finset.range m.succ, t.choose (m.succ - 1 - j) * n.choose (m - (m.succ - 1 - j)) =
      ∑ j ∈ Finset.range (m + 1), t.choose (m - j) * n.choose j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : m.succ - 1 - j = m - j := by omega
    have h2 : m - (m - j) = j := by omega
    rw [h1, h2]
  rw [hsimp]
  have hsplit : ∑ x ∈ Finset.range (m + 1), t.choose (m - x) * n.choose x =
      ∑ x ∈ Finset.range (n + 1), t.choose (m - x) * n.choose x := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun x hx hxn => ?_
    have hgt : n < x := by
      simp only [Finset.mem_range] at hx hxn; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Eq. (5.6)**: For `n ≤ m`,
    `volkPoly (choose(X + n, m)) = (-1)^(m - n) / ((m + 1) * \binom{m}{n})`. -/
lemma volkPoly_choosePoly_comp_add (n m : ℕ) (hnm : n ≤ m) :
    volkPoly ((choosePoly m).comp (X + C (n : ℚ))) =
      (-1 : ℚ) ^ (m - n) / (((m : ℚ) + 1) * (m.choose n : ℚ)) := by
  rw [choosePoly_comp_add_nat n m hnm, map_sum]
  simp only [map_smul, volkPoly_choosePoly, smul_eq_mul]
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hrew : ∑ j ∈ Finset.range (n + 1),
      (n.choose (n - j) : ℚ) * ((-1 : ℚ) ^ (m - (n - j)) / (((m - (n - j) : ℕ) : ℚ) + 1)) =
      (-1 : ℚ) ^ (m - n) * intUnit (X ^ (m - n) * (1 - X : Polynomial ℚ) ^ n) := by
    have h1sub : (1 - X : Polynomial ℚ) ^ n =
        ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j * (n.choose j : ℚ)) • (X ^ j : Polynomial ℚ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_pow, Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one,
        map_natCast]
      ring
    rw [h1sub, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : X ^ (m - n) * (((-1 : ℚ) ^ j * (n.choose j : ℚ)) • (X ^ j : Polynomial ℚ)) =
        ((-1 : ℚ) ^ j * (n.choose j : ℚ)) • (X ^ (m - n + j) : Polynomial ℚ) := by
      rw [mul_smul_comm, pow_add]
    rw [hmul, map_smul, intUnit_X_pow, smul_eq_mul, Nat.choose_symm hjn]
    have hexp : m - (n - j) = m - n + j := by omega
    rw [hexp, pow_add]
    push_cast
    ring
  rw [hrew, intUnit_X_pow_mul_one_sub_pow]
  have hadd : m - n + n + 1 = m + 1 := by omega
  rw [hadd, Nat.factorial_succ m, Nat.choose_eq_factorial_div_factorial hnm]
  have hdvd : n.factorial * (m - n).factorial ∣ m.factorial :=
    Nat.factorial_mul_factorial_dvd_factorial hnm
  rw [Nat.cast_div hdvd (by positivity)]
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmnf : ((m - n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp

/-- **Eq. (5.7)**: Polynomial expansion of `choose(X + n, n)^2` in the shifted binomial basis. -/
lemma choosePoly_comp_add_sq (n : ℕ) :
    ((choosePoly n).comp (X + C (n : ℚ))) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        (((n.choose j) * ((n + j).choose j) : ℕ) : ℚ) •
          ((choosePoly (n + j)).comp (X + C (n : ℚ))) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_smul,
    smul_eq_mul]
  have htn : (t : ℚ) + (n : ℚ) = ((t + n : ℕ) : ℚ) := by push_cast; ring
  rw [htn, choosePoly_eval_nat]
  simp_rw [choosePoly_eval_nat]
  norm_cast
  have hterm : ∀ j ∈ Finset.range (n + 1),
      n.choose j * (n + j).choose j * (t + n).choose (n + j) =
      (t + n).choose n * (n.choose (n - j) * t.choose j) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.choose_symm hjn]
    have h1 : (t + n).choose (n + j) * (n + j).choose n = (t + n).choose n * t.choose j := by
      have := Nat.choose_mul (n := t + n) (k := n + j) (s := n) (by omega)
      have hsub : t + n - n = t := by omega
      have hsub2 : n + j - n = j := by omega
      rw [hsub, hsub2] at this
      exact this
    have hsym : (n + j).choose j = (n + j).choose n := by
      rw [← Nat.choose_symm (Nat.le_add_right n j)]
      congr 1; omega
    rw [hsym]
    calc n.choose j * (n + j).choose n * (t + n).choose (n + j)
        = n.choose j * ((t + n).choose (n + j) * (n + j).choose n) := by ring
      _ = n.choose j * ((t + n).choose n * t.choose j) := by rw [h1]
      _ = (t + n).choose n * (n.choose j * t.choose j) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sq]
  congr 1
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => t.choose a * n.choose b)]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- `Q_n n = (n!)^2 * choose(X + n, n)^2` (Eq. 5.1). -/
lemma Q_n_eq_factorial_sq_mul_choosePoly_sq (n : ℕ) :
    Q_n n = ((n.factorial : ℚ) ^ 2) • (((choosePoly n).comp (X + C (n : ℚ))) ^ 2) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, Q_n, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_smul, Polynomial.eval_comp, smul_eq_mul]
  have htn : (t : ℚ) + (n : ℚ) = ((t + n : ℕ) : ℚ) := by push_cast; ring
  rw [htn, choosePoly_eval_nat]
  rw [Finset.prod_pow, ← mul_pow]
  congr 1
  have hprod : ∀ k : ℕ, ∏ m ∈ Finset.Icc 1 k, ((t : ℚ) + (m : ℚ)) = ((t + k).descFactorial k : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih]
      have hdesc : (t + (k + 1)).descFactorial (k + 1) = (t + k + 1) * (t + k).descFactorial k := by
        rw [show t + (k + 1) = (t + k) + 1 by omega, Nat.succ_descFactorial_succ]
      rw [hdesc]
      push_cast; ring
  rw [hprod n, Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : n.factorial ∣ (t + n).descFactorial n := Nat.factorial_dvd_descFactorial _ _
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- **Lemma 5.2 (Eq. 5.4)**: `volkPoly (Q_n n) = (n!)^4 / (2n + 1)!`. -/
lemma volkPoly_Q_n (n : ℕ) :
    volkPoly (Q_n n) = (n.factorial : ℚ) ^ 4 / ((2 * n + 1).factorial : ℚ) := by
  rw [Q_n_eq_factorial_sq_mul_choosePoly_sq, map_smul, choosePoly_comp_add_sq, map_sum, smul_eq_mul]
  simp only [map_smul, smul_eq_mul]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((n.choose j * (n + j).choose j : ℕ) : ℚ) *
        volkPoly ((choosePoly (n + j)).comp (X + C (n : ℚ))) =
      (-1 : ℚ) ^ j * (n.choose j : ℚ) / (((n + j : ℕ) : ℚ) + 1) := by
    intro j _
    rw [volkPoly_choosePoly_comp_add n (n + j) (Nat.le_add_right n j)]
    have hsub : n + j - n = j := by omega
    have hsym : (n + j).choose n = (n + j).choose j := by
      rw [← Nat.choose_symm (Nat.le_add_right n j), Nat.add_sub_cancel_left]
    rw [hsub, hsym]
    have hpos : ((n + j).choose j : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left j n)).ne'
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hint : ∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ j * (n.choose j : ℚ) / (((n + j : ℕ) : ℚ) + 1) =
      intUnit (X ^ n * (1 - X : Polynomial ℚ) ^ n) := by
    have h1sub : (1 - X : Polynomial ℚ) ^ n =
        ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j * (n.choose j : ℚ)) • (X ^ j : Polynomial ℚ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_pow, Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one,
        map_natCast]
      ring
    rw [h1sub, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : X ^ n * (((-1 : ℚ) ^ j * (n.choose j : ℚ)) • (X ^ j : Polynomial ℚ)) =
        ((-1 : ℚ) ^ j * (n.choose j : ℚ)) • (X ^ (n + j) : Polynomial ℚ) := by
      rw [mul_smul_comm, pow_add]
    rw [hmul, map_smul, intUnit_X_pow, smul_eq_mul]
    push_cast; ring
  rw [hint, intUnit_X_pow_mul_one_sub_pow]
  have h2n : n + n + 1 = 2 * n + 1 := by omega
  rw [h2n]
  push_cast
  ring

/-- `v₂((2n)!) = n + v₂(n!)`. -/
lemma padicValNat_two_mul_factorial (n : ℕ) :
    padicValNat 2 (2 * n).factorial = n + padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h1, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n)]
    have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
    rw [h2, padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero _)]
    have hodd : padicValNat 2 (2 * n + 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (by omega)
    rw [padicValNat.self (by norm_num), hodd, ih, Nat.factorial_succ n,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero n)]
    omega

/-- **Lemma 5.2 (Eq. 5.5)**: `v₂(volkPoly (Q_n n)) = 3 v₂(n!) - n`. -/
lemma padicValRat_volkPoly_Q_n (n : ℕ) :
    padicValRat 2 (volkPoly (Q_n n)) = 3 * (padicValNat 2 n.factorial : ℤ) - (n : ℤ) := by
  rw [volkPoly_Q_n]
  have hnum : (n.factorial : ℚ) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hden : ((2 * n + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [padicValRat.div hnum hden, padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat]
  rw [Nat.factorial_succ (2 * n), padicValNat.mul (by positivity) (Nat.factorial_ne_zero _)]
  have hodd : padicValNat 2 (2 * n + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [hodd, zero_add, padicValNat_two_mul_factorial n]
  push_cast
  ring

/-! ## Part 3: Lemma 5.3 — Exponential Generating Function for Higher-Order Moments -/

/-- Normalized Volkenborn moment `I_n(r) = volkPoly (Q_n n * X^r) / (n!)^2`. -/
noncomputable def I_n (n r : ℕ) : ℚ :=
  volkPoly (Q_n n * X ^ r) / (n.factorial : ℚ) ^ 2

lemma I_n_zero (n : ℕ) : I_n n 0 = (n.factorial : ℚ) ^ 2 / ((2 * n + 1).factorial : ℚ) := by
  unfold I_n
  rw [pow_zero, mul_one, volkPoly_Q_n]
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma I_n_zero_ne_zero (n : ℕ) : I_n n 0 ≠ 0 := by
  rw [I_n_zero]
  positivity

/-- Recurrence coefficients `d_{r,j}` for the shifted binomial expansion of `choose(t+n, n)^2 t^r`. -/
def d_coeff (n : ℕ) : ℕ → ℕ → ℚ
  | 0, j => (n.choose j : ℚ)
  | r + 1, j => (j : ℚ) * (d_coeff n r j + if j = 0 then 0 else d_coeff n r (j - 1))

lemma d_coeff_eq_zero_of_gt (n r j : ℕ) (h : n + r < j) : d_coeff n r j = 0 := by
  induction r generalizing j with
  | zero =>
    simp only [d_coeff]
    exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))
  | succ r ih =>
    simp only [d_coeff]
    have h1 : d_coeff n r j = 0 := ih j (by omega)
    have h2 : (if j = 0 then 0 else d_coeff n r (j - 1)) = 0 := by
      split_ifs with hj
      · rfl
      · exact ih (j - 1) (by omega)
    rw [h1, h2, add_zero, mul_zero]

/-- The polynomials `D_r(x) ∈ ℚ[x]` satisfying `D_0(x) = (1 - x)^n` and
    `D_{r+1}(x) = x * d/dx ((1 - x) D_r(x))` (Eq. 5.9). -/
noncomputable def D_poly (n : ℕ) : ℕ → Polynomial ℚ
  | 0 => (1 - X) ^ n
  | r + 1 => X * Polynomial.derivative ((1 - X) * D_poly n r)

lemma D_poly_zero (n : ℕ) : D_poly n 0 = (1 - X) ^ n := rfl

lemma D_poly_succ (n r : ℕ) :
    D_poly n (r + 1) = X * Polynomial.derivative ((1 - X) * D_poly n r) := rfl

lemma coeff_D_poly (n r j : ℕ) :
    (D_poly n r).coeff j = (-1 : ℚ) ^ j * d_coeff n r j := by
  induction r generalizing j with
  | zero =>
    rw [D_poly_zero, sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ((-X : Polynomial ℚ) ^ i * 1 ^ (n - i) * (n.choose i : Polynomial ℚ)).coeff j =
        if i = j then (-1 : ℚ) ^ j * (n.choose j : ℚ) else 0 := by
      intro i _
      have : (-X : Polynomial ℚ) ^ i * 1 ^ (n - i) * (n.choose i : Polynomial ℚ) =
          Polynomial.monomial i ((-1 : ℚ) ^ i * (n.choose i : ℚ)) := by
        rw [one_pow, mul_one, neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          map_neg, map_one, map_natCast]
        ring
      rw [this, Polynomial.coeff_monomial]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · simp only [Finset.mem_range, not_lt] at hj
      simp [d_coeff, Nat.choose_eq_zero_of_lt (by omega : n < j)]
  | succ r ih =>
    rw [D_poly_succ]
    cases j with
    | zero =>
      simp [d_coeff]
    | succ j =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hmul : ((1 - X) * D_poly n r).coeff (j + 1) =
          (D_poly n r).coeff (j + 1) - (D_poly n r).coeff j := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
      rw [hmul, ih (j + 1), ih j]
      simp only [d_coeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_succ]
      push_cast
      ring

lemma D_poly_eq_sum (n r : ℕ) :
    D_poly n r = ∑ j ∈ Finset.range (n + r + 1), Polynomial.monomial j ((-1 : ℚ) ^ j * d_coeff n r j) := by
  ext k
  rw [coeff_D_poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp only [Finset.mem_range, not_lt] at hk
    rw [d_coeff_eq_zero_of_gt n r k (by omega), mul_zero]

/-- Multiplication by `X` on the shifted binomial basis:
    `X * choose(X + n, n + j) = (n + j + 1) * choose(X + n, n + j + 1) + j * choose(X + n, n + j)`. -/
lemma X_mul_choosePoly_comp_add (n j : ℕ) :
    X * (choosePoly (n + j)).comp (X + C (n : ℚ)) =
      ((n + j + 1 : ℕ) : ℚ) • (choosePoly (n + j + 1)).comp (X + C (n : ℚ)) +
      (j : ℚ) • (choosePoly (n + j)).comp (X + C (n : ℚ)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_smul, smul_eq_mul]
  have htn : (t : ℚ) + (n : ℚ) = ((t + n : ℕ) : ℚ) := by push_cast; ring
  rw [htn, choosePoly_eval_nat, choosePoly_eval_nat]
  by_cases h : t < j
  · have h1 : (t + n).choose (n + j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (t + n).choose (n + j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  · have hnat : (t + n).choose (n + j) * (t - j) = (t + n).choose (n + j + 1) * (n + j + 1) := by
      have hsr := Nat.choose_succ_right_eq (t + n) (n + j)
      have hsub : t + n - (n + j) = t - j := by omega
      rw [hsub] at hsr
      exact hsr.symm
    have hq : ((t + n).choose (n + j) : ℚ) * ((t : ℚ) - (j : ℚ)) =
        ((t + n).choose (n + j + 1) : ℚ) * ((n + j + 1 : ℕ) : ℚ) := by
      have hsub : ((t - j : ℕ) : ℚ) = (t : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
      rw [← hsub]
      exact_mod_cast hnat
    linarith

/-- Expansion of `choose(X + n, n)^2 * X^r` in the shifted binomial basis. -/
lemma choosePoly_comp_add_sq_mul_X_pow (n r : ℕ) :
    ((choosePoly n).comp (X + C (n : ℚ))) ^ 2 * X ^ r =
      ∑ j ∈ Finset.range (n + r + 1),
        (d_coeff n r j * ((n + j).choose n : ℚ)) • (choosePoly (n + j)).comp (X + C (n : ℚ)) := by
  induction r with
  | zero =>
    rw [pow_zero, mul_one, add_zero, choosePoly_comp_add_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : (n + j).choose j = (n + j).choose n := by
      rw [← Nat.choose_symm (Nat.le_add_right n j)]; congr 1; omega
    rw [hsym, d_coeff, Nat.cast_mul]
  | succ r ih =>
    rw [pow_succ X r, ← mul_assoc, ih, Finset.sum_mul]
    have hstep : ∀ j ∈ Finset.range (n + r + 1),
        ((d_coeff n r j * ((n + j).choose n : ℚ)) • (choosePoly (n + j)).comp (X + C (n : ℚ))) * X =
        (d_coeff n r j * ((n + j).choose n : ℚ) * ((n + j + 1 : ℕ) : ℚ)) •
          (choosePoly (n + j + 1)).comp (X + C (n : ℚ)) +
        (d_coeff n r j * ((n + j).choose n : ℚ) * (j : ℚ)) •
          (choosePoly (n + j)).comp (X + C (n : ℚ)) := by
      intro j _
      rw [smul_mul_assoc, mul_comm ((choosePoly (n + j)).comp (X + C (n : ℚ))) X,
        X_mul_choosePoly_comp_add, smul_add, smul_smul, smul_smul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (n + r + 1),
        (d_coeff n r j * ((n + j).choose n : ℚ) * ((n + j + 1 : ℕ) : ℚ)) •
          (choosePoly (n + j + 1)).comp (X + C (n : ℚ)) =
      ∑ j ∈ Finset.range (n + (r + 1) + 1),
        ((j : ℚ) * (if j = 0 then 0 else d_coeff n r (j - 1)) * ((n + j).choose n : ℚ)) •
          (choosePoly (n + j)).comp (X + C (n : ℚ)) := by
      symm
      rw [show n + (r + 1) + 1 = (n + r + 1) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.cast_zero, ↓reduceIte, mul_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hchoose : (n + j).choose n * (n + j + 1) = (j + 1) * (n + (j + 1)).choose n := by
        apply Nat.mul_right_cancel (by positivity : 0 < n.factorial * j.factorial)
        have h1 : (n + j).choose n * n.factorial * j.factorial = (n + j).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n j)
          rwa [Nat.add_sub_cancel_left] at this
        have h2 : (n + (j + 1)).choose n * n.factorial * (j + 1).factorial = (n + (j + 1)).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n (j + 1))
          rwa [Nat.add_sub_cancel_left] at this
        calc (n + j).choose n * (n + j + 1) * (n.factorial * j.factorial)
            = ((n + j).choose n * n.factorial * j.factorial) * (n + j + 1) := by ring
          _ = (n + j).factorial * (n + j + 1) := by rw [h1]
          _ = (n + j + 1).factorial := by rw [Nat.factorial_succ]; ring
          _ = (n + (j + 1)).factorial := by rw [Nat.add_assoc]
          _ = (n + (j + 1)).choose n * n.factorial * (j + 1).factorial := h2.symm
          _ = (n + (j + 1)).choose n * n.factorial * ((j + 1) * j.factorial) := by rw [Nat.factorial_succ]
          _ = (j + 1) * (n + (j + 1)).choose n * (n.factorial * j.factorial) := by ring
      have hchooseQ : ((n + j).choose n : ℚ) * ((n + j + 1 : ℕ) : ℚ) =
          (((j + 1 : ℕ) : ℚ)) * ((n + (j + 1)).choose n : ℚ) := by
        exact_mod_cast hchoose
      rw [show n + (j + 1) = n + j + 1 by omega]
      congr 1
      push_cast at hchooseQ ⊢
      rw [show n + (j + 1) = n + j + 1 by omega] at hchooseQ
      calc ((j : ℚ) + 1) * d_coeff n r j * ((n + j + 1).choose n : ℚ)
          = d_coeff n r j * (((j : ℚ) + 1) * ((n + j + 1).choose n : ℚ)) := by ring
        _ = d_coeff n r j * (((n + j).choose n : ℚ) * ((n : ℚ) + (j : ℚ) + 1)) := by rw [← hchooseQ]
        _ = d_coeff n r j * ((n + j).choose n : ℚ) * ((n : ℚ) + (j : ℚ) + 1) := by ring
    have hsum2 : ∑ j ∈ Finset.range (n + r + 1),
        (d_coeff n r j * ((n + j).choose n : ℚ) * (j : ℚ)) •
          (choosePoly (n + j)).comp (X + C (n : ℚ)) =
      ∑ j ∈ Finset.range (n + (r + 1) + 1),
        ((j : ℚ) * d_coeff n r j * ((n + j).choose n : ℚ)) •
          (choosePoly (n + j)).comp (X + C (n : ℚ)) := by
      symm
      rw [show n + (r + 1) + 1 = (n + r + 1) + 1 by omega, Finset.sum_range_succ]
      have h0 : d_coeff n r (n + r + 1) = 0 := d_coeff_eq_zero_of_gt n r (n + r + 1) (by omega)
      rw [h0, mul_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    simp only [d_coeff]
    ring

/-- **Lemma 5.3 (algebraic integral identity)**: `I_n n r = intUnit (X^n * D_poly n r)`. -/
lemma I_n_eq_intUnit (n r : ℕ) : I_n n r = intUnit (X ^ n * D_poly n r) := by
  unfold I_n
  rw [Q_n_eq_factorial_sq_mul_choosePoly_sq, smul_mul_assoc, map_smul, smul_eq_mul]
  have hnf : (n.factorial : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [mul_div_cancel_left₀ _ hnf]
  rw [choosePoly_comp_add_sq_mul_X_pow, map_sum, D_poly_eq_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, volkPoly_choosePoly_comp_add n (n + j) (Nat.le_add_right n j)]
  have hsub : n + j - n = j := by omega
  rw [hsub]
  have hpos : ((n + j).choose n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n j)).ne'
  have hmon : (X : Polynomial ℚ) ^ n * Polynomial.monomial j ((-1 : ℚ) ^ j * d_coeff n r j) =
      Polynomial.monomial (n + j) ((-1 : ℚ) ^ j * d_coeff n r j) := by
    rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.monomial_mul_monomial, one_mul]
  rw [hmon, intUnit_monomial]
  push_cast
  field_simp

/-- **Lemma 5.3 (real integral identity)**:
    `I_n n r = ∫ x in (0 : ℝ)..1, x^n * D_r(x)`. -/
lemma I_n_eq_intervalIntegral (n r : ℕ) :
    (I_n n r : ℝ) = ∫ x in (0 : ℝ)..1, x ^ n * ((D_poly n r).map (Rat.castHom ℝ)).eval x := by
  rw [I_n_eq_intUnit, intUnit_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow]

/-- The denominator power series `H(x, z) = 1 - x + x e^z ∈ ℚ[x][[z]]`. -/
noncomputable def H_series : PowerSeries (Polynomial ℚ) :=
  PowerSeries.C (1 - X) + PowerSeries.C X * PowerSeries.exp (Polynomial ℚ)

lemma constantCoeff_H_series : PowerSeries.constantCoeff H_series = 1 := by
  simp only [H_series, map_add, map_mul, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_exp, Nat.factorial_zero,
    Nat.cast_one, div_one, map_one, mul_one]
  ring

lemma isUnit_H_series : IsUnit H_series :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_H_series]; exact isUnit_one)

/-- Multiplicative inverse of `H_series` in `ℚ[x][[z]]`. -/
noncomputable def H_series_inv : PowerSeries (Polynomial ℚ) :=
  ((isUnit_H_series.unit)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ)

lemma H_series_mul_inv : H_series * H_series_inv = 1 := isUnit_H_series.unit.mul_inv
lemma H_series_inv_mul : H_series_inv * H_series = 1 := isUnit_H_series.unit.inv_mul

/-- The bivariate generating series `G_n(x, z) = (1 - x)^n / (1 - x + x e^z)^{n+1} ∈ ℚ[x][[z]]`. -/
noncomputable def G_gen_series (n : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.C ((1 - X) ^ n) * H_series_inv ^ (n + 1)

lemma H_pow_mul_G_series (n : ℕ) :
    H_series ^ (n + 1) * G_gen_series n = PowerSeries.C ((1 - X) ^ n) := by
  unfold G_gen_series
  rw [mul_comm (PowerSeries.C ((1 - X) ^ n)), ← mul_assoc, ← mul_pow, H_series_mul_inv, one_pow,
    one_mul]

/-- Formal differentiation `∂/∂x` on `ℚ[x][[z]]`, applied coefficientwise. -/
noncomputable def diffX : PowerSeries (Polynomial ℚ) →ₗ[ℚ] PowerSeries (Polynomial ℚ) where
  toFun F := PowerSeries.mk fun r => Polynomial.derivative (PowerSeries.coeff r F)
  map_add' F G := by ext r; simp
  map_smul' a F := by ext r; simp

@[simp]
lemma coeff_diffX (F : PowerSeries (Polynomial ℚ)) (r : ℕ) :
    PowerSeries.coeff r (diffX F) = Polynomial.derivative (PowerSeries.coeff r F) := by
  simp [diffX]

lemma diffX_C (p : Polynomial ℚ) :
    diffX (PowerSeries.C p) = PowerSeries.C (Polynomial.derivative p) := by
  ext r
  simp only [coeff_diffX, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma diffX_exp : diffX (PowerSeries.exp (Polynomial ℚ)) = 0 := by
  apply PowerSeries.ext
  intro r
  rw [coeff_diffX, PowerSeries.coeff_exp, map_zero]
  change Polynomial.derivative (C (1 / (r.factorial : ℚ))) = 0
  exact Polynomial.derivative_C

lemma diffX_mul (F G : PowerSeries (Polynomial ℚ)) :
    diffX (F * G) = diffX F * G + F * diffX G := by
  ext r
  simp only [coeff_diffX, map_add, PowerSeries.coeff_mul, map_sum, Polynomial.derivative_mul]
  rw [Finset.sum_add_distrib]

lemma diffX_pow_succ (F : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    diffX (F ^ (k + 1)) = ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * F ^ k * diffX F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, diffX_mul, ih]
    push_cast
    ring

lemma powerSeries_derivative_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    PowerSeries.derivative (F * G) =
      F * PowerSeries.derivative G + G * PowerSeries.derivative F := by
  simp [smul_eq_mul]

lemma powerSeries_derivative_pow_succ {R : Type*} [CommRing R] (F : PowerSeries R) (k : ℕ) :
    PowerSeries.derivative (F ^ (k + 1)) =
      ((k + 1 : ℕ) : PowerSeries R) * F ^ k * PowerSeries.derivative F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, powerSeries_derivative_mul, ih]
    push_cast
    ring

/-- Formal PDE in `ℚ[x][[z]]`: `∂G/∂z = x ∂/∂x ((1 - x) G)`. -/
lemma derivative_G_series_eq (n : ℕ) :
    PowerSeries.derivative (G_gen_series n) =
      PowerSeries.C X * diffX (PowerSeries.C (1 - X) * G_gen_series n) := by
  have hdzH : PowerSeries.derivative H_series = PowerSeries.C X * PowerSeries.exp (Polynomial ℚ) := by
    unfold H_series
    rw [map_add, PowerSeries.derivative_C, zero_add, powerSeries_derivative_mul,
      PowerSeries.derivative_C, PowerSeries.derivative_exp, mul_zero, add_zero]
  have hdxH : diffX H_series = PowerSeries.exp (Polynomial ℚ) - 1 := by
    unfold H_series
    rw [map_add, diffX_C, diffX_mul, diffX_C, diffX_exp, mul_zero, add_zero]
    have h1 : Polynomial.derivative (1 - X : Polynomial ℚ) = -1 := by simp
    have h2 : Polynomial.derivative (X : Polynomial ℚ) = 1 := Polynomial.derivative_X
    rw [h1, h2, map_neg, map_one, one_mul]
    ring
  -- Step 1: Differentiate H^(n+1) * G = C ((1 - X)^n) w.r.t. z
  have h1 : H_series * PowerSeries.derivative (G_gen_series n) =
      -((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * PowerSeries.C X *
        PowerSeries.exp (Polynomial ℚ) * G_gen_series n := by
    have h := congrArg PowerSeries.derivative (H_pow_mul_G_series n)
    rw [powerSeries_derivative_mul, powerSeries_derivative_pow_succ, hdzH, PowerSeries.derivative_C] at h
    have hmul := congrArg (fun Z => H_series_inv ^ n * Z) h
    simp only [mul_zero, mul_add] at hmul
    have hcancel1 : H_series_inv ^ n * (G_gen_series n * (((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
        H_series ^ n * (PowerSeries.C X * PowerSeries.exp (Polynomial ℚ)))) =
        ((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * PowerSeries.C X *
          PowerSeries.exp (Polynomial ℚ) * G_gen_series n := by
      calc H_series_inv ^ n * (G_gen_series n * (((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
              H_series ^ n * (PowerSeries.C X * PowerSeries.exp (Polynomial ℚ))))
          = (H_series_inv * H_series) ^ n * (((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
              PowerSeries.C X * PowerSeries.exp (Polynomial ℚ) * G_gen_series n) := by
                rw [mul_pow]; ring
        _ = ((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * PowerSeries.C X *
              PowerSeries.exp (Polynomial ℚ) * G_gen_series n := by
                rw [H_series_inv_mul, one_pow, one_mul]
    have hcancel2 : H_series_inv ^ n * (H_series ^ (n + 1) * PowerSeries.derivative (G_gen_series n)) =
        H_series * PowerSeries.derivative (G_gen_series n) := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, H_series_inv_mul, one_pow, one_mul]
    rw [hcancel1, hcancel2] at hmul
    linear_combination hmul
  -- Step 2: Differentiate H^(n+1) * (C (1 - X) * G) = C ((1 - X)^(n+1)) w.r.t. x
  have h2 : H_series * diffX (PowerSeries.C (1 - X) * G_gen_series n) =
      -((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * PowerSeries.exp (Polynomial ℚ) * G_gen_series n := by
    have hprod : H_series ^ (n + 1) * (PowerSeries.C (1 - X) * G_gen_series n) =
        PowerSeries.C ((1 - X) ^ (n + 1)) := by
      calc H_series ^ (n + 1) * (PowerSeries.C (1 - X) * G_gen_series n)
          = PowerSeries.C (1 - X) * (H_series ^ (n + 1) * G_gen_series n) := by ring
        _ = PowerSeries.C (1 - X) * PowerSeries.C ((1 - X) ^ n) := by rw [H_pow_mul_G_series]
        _ = PowerSeries.C ((1 - X) ^ (n + 1)) := by rw [← map_mul, pow_succ']
    have h := congrArg diffX hprod
    rw [diffX_mul, diffX_pow_succ, hdxH, diffX_C] at h
    have hderiv : Polynomial.derivative ((1 - X : Polynomial ℚ) ^ (n + 1)) =
        -((n + 1 : ℕ) : Polynomial ℚ) * (1 - X) ^ n := by
      rw [Polynomial.derivative_pow]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
        zero_sub, Nat.add_sub_cancel, map_natCast]
      ring
    rw [hderiv, map_mul PowerSeries.C, map_neg PowerSeries.C, map_natCast PowerSeries.C,
      ← H_pow_mul_G_series n] at h
    have hmul := congrArg (fun Z => H_series_inv ^ n * Z) h
    simp only [mul_add] at hmul
    have hcancel1 : H_series_inv ^ n * (((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * H_series ^ n *
        (PowerSeries.exp (Polynomial ℚ) - 1) * (PowerSeries.C (1 - X) * G_gen_series n)) =
        ((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * (PowerSeries.exp (Polynomial ℚ) - 1) *
          PowerSeries.C (1 - X) * G_gen_series n := by
      calc H_series_inv ^ n * (((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * H_series ^ n *
              (PowerSeries.exp (Polynomial ℚ) - 1) * (PowerSeries.C (1 - X) * G_gen_series n))
          = (H_series_inv * H_series) ^ n * (((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
              (PowerSeries.exp (Polynomial ℚ) - 1) * PowerSeries.C (1 - X) * G_gen_series n) := by
                rw [mul_pow]; ring
        _ = _ := by rw [H_series_inv_mul, one_pow, one_mul]
    have hcancel2 : H_series_inv ^ n * (H_series ^ (n + 1) * diffX (PowerSeries.C (1 - X) * G_gen_series n)) =
        H_series * diffX (PowerSeries.C (1 - X) * G_gen_series n) := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, H_series_inv_mul, one_pow, one_mul]
    have hcancel3 : H_series_inv ^ n * (-((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
        (H_series ^ (n + 1) * G_gen_series n)) =
        -((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * H_series * G_gen_series n := by
      calc H_series_inv ^ n * (-((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
              (H_series ^ (n + 1) * G_gen_series n))
          = (H_series_inv * H_series) ^ n * (-((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
              H_series * G_gen_series n) := by rw [pow_succ, mul_pow]; ring
        _ = _ := by rw [H_series_inv_mul, one_pow, one_mul]
    rw [hcancel1, hcancel2, hcancel3] at hmul
    have hcomb : H_series + PowerSeries.C (1 - X) * (PowerSeries.exp (Polynomial ℚ) - 1) =
        PowerSeries.exp (Polynomial ℚ) := by
      unfold H_series
      have : PowerSeries.C (1 - X : Polynomial ℚ) + PowerSeries.C X = 1 := by
        rw [← map_add]; simp
      calc PowerSeries.C (1 - X) + PowerSeries.C X * PowerSeries.exp (Polynomial ℚ) +
            PowerSeries.C (1 - X) * (PowerSeries.exp (Polynomial ℚ) - 1)
          = (PowerSeries.C (1 - X) + PowerSeries.C X) * PowerSeries.exp (Polynomial ℚ) := by ring
        _ = PowerSeries.exp (Polynomial ℚ) := by rw [this, one_mul]
    calc H_series * diffX (PowerSeries.C (1 - X) * G_gen_series n)
        = -((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
            (H_series + PowerSeries.C (1 - X) * (PowerSeries.exp (Polynomial ℚ) - 1)) * G_gen_series n := by
              linear_combination hmul
      _ = -((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * PowerSeries.exp (Polynomial ℚ) * G_gen_series n := by
            rw [hcomb]
  -- Step 3: Compare h1 and C X * h2 and cancel unit H_series
  have h3 : H_series * PowerSeries.derivative (G_gen_series n) =
      H_series * (PowerSeries.C X * diffX (PowerSeries.C (1 - X) * G_gen_series n)) := by
    calc H_series * PowerSeries.derivative (G_gen_series n)
        = PowerSeries.C X * (-((n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) *
            PowerSeries.exp (Polynomial ℚ) * G_gen_series n) := by rw [h1]; ring
      _ = PowerSeries.C X * (H_series * diffX (PowerSeries.C (1 - X) * G_gen_series n)) := by rw [h2]
      _ = H_series * (PowerSeries.C X * diffX (PowerSeries.C (1 - X) * G_gen_series n)) := by ring
  calc PowerSeries.derivative (G_gen_series n)
      = H_series_inv * (H_series * PowerSeries.derivative (G_gen_series n)) := by
          rw [← mul_assoc, H_series_inv_mul, one_mul]
    _ = H_series_inv * (H_series * (PowerSeries.C X * diffX (PowerSeries.C (1 - X) * G_gen_series n))) := by
          rw [h3]
    _ = PowerSeries.C X * diffX (PowerSeries.C (1 - X) * G_gen_series n) := by
          rw [← mul_assoc, H_series_inv_mul, one_mul]

/-- The `z^r / r!` coefficient of `G_gen_series n` is `D_poly n r`. -/
lemma coeff_G_series_eq_D_poly (n r : ℕ) :
    (r.factorial : ℚ) • PowerSeries.coeff r (G_gen_series n) = D_poly n r := by
  induction r with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, one_smul, D_poly_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    have h0 : PowerSeries.constantCoeff H_series_inv = 1 := by
      have h := congrArg PowerSeries.constantCoeff H_series_mul_inv
      rw [map_mul, constantCoeff_H_series, one_mul, map_one] at h
      exact h
    simp [G_gen_series, h0]
  | succ r ih =>
    rw [D_poly_succ, ← ih, Nat.factorial_succ]
    have h := congrArg (PowerSeries.coeff r) (derivative_G_series_eq n)
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_diffX,
      PowerSeries.coeff_C_mul] at h
    push_cast
    rw [mul_comm ((r : ℚ) + 1) (r.factorial : ℚ), mul_smul]
    have hsmul : ((r : ℚ) + 1) • PowerSeries.coeff (r + 1) (G_gen_series n) =
        PowerSeries.coeff (r + 1) (G_gen_series n) * ((r : Polynomial ℚ) + 1) := by
      rw [Polynomial.smul_eq_C_mul, map_add, map_natCast, map_one, mul_comm]
    rw [hsmul, h, Polynomial.smul_eq_C_mul, mul_smul_comm, Polynomial.derivative_smul,
      mul_smul_comm, Polynomial.smul_eq_C_mul]

/-- **Lemma 5.3 (Eq. 5.8)**: Formal exponential generating function identity in `ℚ[[z]]`. -/
lemma I_n_genfun (n : ℕ) :
    PowerSeries.mk (fun r => I_n n r / (r.factorial : ℚ)) =
      PowerSeries.mk (fun r => intUnit (X ^ n * PowerSeries.coeff r (G_gen_series n))) := by
  ext r
  simp only [PowerSeries.coeff_mk]
  rw [I_n_eq_intUnit, ← coeff_G_series_eq_D_poly n r, mul_smul_comm, map_smul, smul_eq_mul]
  have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp

/-! ## Part 4: Lemma 5.4 — Universal 2-Adic Valuation Lower Bound -/

/-- Truncated negative binomial expansion `∑_{m=0}^r (-1)^m \binom{n + m}{m} Y^m`. -/
def negBinomTrunc (n r : ℕ) {A : Type*} [CommRing A] (Y : A) : A :=
  ∑ m ∈ Finset.range (r + 1), (-1 : A) ^ m * ((n + m).choose m : A) * Y ^ m

/-- Truncated negative binomial identity: `(1 + Y)^(n+1) * negBinomTrunc n r Y ≡ 1 (mod Y^(r+1))`. -/
lemma one_add_pow_mul_negBinomTrunc (n r : ℕ) {A : Type*} [CommRing A] (Y : A) :
    ∃ R : A, (1 + Y) ^ (n + 1) * negBinomTrunc n r Y = 1 + Y ^ (r + 1) * R := by
  induction n with
  | zero =>
    refine ⟨(-1 : A) ^ r, ?_⟩
    rw [pow_one, negBinomTrunc]
    have h : ∑ m ∈ Finset.range (r + 1), (-1 : A) ^ m * ((0 + m).choose m : A) * Y ^ m =
        ∑ m ∈ Finset.range (r + 1), (-Y) ^ m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [zero_add, Nat.choose_self, Nat.cast_one, mul_one, ← mul_pow, neg_one_mul]
    rw [h, add_mul, one_mul, Finset.mul_sum]
    have hgeom : ∀ k : ℕ, (∑ m ∈ Finset.range (k + 1), (-Y) ^ m) +
        (∑ m ∈ Finset.range (k + 1), Y * (-Y) ^ m) = 1 + (-1 : A) ^ k * Y ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ (fun m => (-Y) ^ m), Finset.sum_range_succ (fun m => Y * (-Y) ^ m)]
        have hstep : (-Y) ^ (k + 1) + Y * (-Y) ^ (k + 1) =
            (-1 : A) ^ (k + 1) * Y ^ (k + 2) - (-1 : A) ^ k * Y ^ (k + 1) := by
          rw [neg_pow, neg_pow, pow_succ (-1 : A), pow_succ Y]
          ring
        linear_combination ihk + hstep
    rw [hgeom r]
    ring
  | succ n ih =>
    have hstep : (1 + Y) * negBinomTrunc (n + 1) r Y =
        negBinomTrunc n r Y + Y ^ (r + 1) * ((-1 : A) ^ r * ((n + 1 + r).choose r : A)) := by
      unfold negBinomTrunc
      rw [add_mul, one_mul, Finset.mul_sum]
      have h1 : ∑ m ∈ Finset.range (r + 1), Y * ((-1 : A) ^ m * ((n + 1 + m).choose m : A) * Y ^ m) =
          (∑ m ∈ Finset.range r, (-1 : A) ^ m * ((n + 1 + m).choose m : A) * Y ^ (m + 1)) +
          Y ^ (r + 1) * ((-1 : A) ^ r * ((n + 1 + r).choose r : A)) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
        · rw [pow_succ]; ring
      rw [h1, ← add_assoc]
      congr 1
      rw [Finset.sum_range_succ', Finset.sum_range_succ', add_right_comm]
      have h0 : (-1 : A) ^ 0 * ((n + 1 + 0).choose 0 : A) * Y ^ 0 =
          (-1 : A) ^ 0 * ((n + 0).choose 0 : A) * Y ^ 0 := by simp
      rw [h0, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hchoose : (n + 1 + (m + 1)).choose (m + 1) =
          (n + (m + 1)).choose (m + 1) + (n + 1 + m).choose m := by
        have h' := Nat.choose_succ_succ (n + m + 1) m
        simp only [Nat.succ_eq_add_one] at h'
        rw [show n + 1 + (m + 1) = n + m + 1 + 1 by omega,
          show n + (m + 1) = n + m + 1 by omega,
          show n + 1 + m = n + m + 1 by omega]
        omega
      have hchooseA : ((n + 1 + (m + 1)).choose (m + 1) : A) =
          ((n + (m + 1)).choose (m + 1) : A) + ((n + 1 + m).choose m : A) := by
        rw [← Nat.cast_add]; exact congrArg Nat.cast hchoose
      rw [hchooseA, pow_succ (-1 : A)]
      ring
    rcases ih with ⟨R, hR⟩
    refine ⟨R + (1 + Y) ^ (n + 1) * ((-1 : A) ^ r * ((n + 1 + r).choose r : A)), ?_⟩
    rw [pow_succ, mul_assoc, hstep, mul_add, hR]
    ring

/-- If `coeff 0 F = 0`, then `coeff k (F^(r+1) * G) = 0` for all `k ≤ r`. -/
lemma coeff_pow_mul_eq_zero_of_le {R : Type*} [CommRing R] {F G : PowerSeries R}
    (hF : PowerSeries.coeff 0 F = 0) {r k : ℕ} (hk : k ≤ r) :
    PowerSeries.coeff k (F ^ (r + 1) * G) = 0 := by
  have hpow : ∀ m j : ℕ, j < m → PowerSeries.coeff j (F ^ m) = 0 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun kl hkl => ?_
      have hsum : kl.1 + kl.2 = j := Finset.mem_antidiagonal.mp hkl
      by_cases hkl2 : kl.2 = 0
      · rw [hkl2, hF, mul_zero]
      · rw [ih kl.1 (by omega), zero_mul]
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl => ?_
  have hsum : kl.1 + kl.2 = k := Finset.mem_antidiagonal.mp hkl
  rw [hpow (r + 1) kl.1 (by omega), zero_mul]

/-- If `(1 + F)^(n+1) * G = 1` with `coeff 0 F = 0`, then `G` agrees with `negBinomTrunc n r F`
    at all coefficients `k ≤ r`. -/
lemma coeff_inv_one_add_pow_eq_negBinomTrunc {R : Type*} [CommRing R] {F G : PowerSeries R}
    (n r k : ℕ) (hF : PowerSeries.coeff 0 F = 0) (hinv : (1 + F) ^ (n + 1) * G = 1) (hk : k ≤ r) :
    PowerSeries.coeff k G = PowerSeries.coeff k (negBinomTrunc n r F) := by
  rcases one_add_pow_mul_negBinomTrunc n r F with ⟨S, hS⟩
  have hdiff : G - negBinomTrunc n r F = -(F ^ (r + 1) * (S * G)) := by
    have hmul := congrArg (fun Z => G * Z) hS
    rw [mul_comm G ((1 + F) ^ (n + 1) * negBinomTrunc n r F), mul_assoc,
      mul_comm (negBinomTrunc n r F) G, ← mul_assoc, hinv, one_mul, mul_add, mul_one] at hmul
    linear_combination -hmul
  have hc := congrArg (PowerSeries.coeff k) hdiff
  rw [map_sub, map_neg, coeff_pow_mul_eq_zero_of_le hF hk, neg_zero] at hc
  exact sub_eq_zero.mp hc

/-- Weighted unit-interval integral `L_n(P) = intUnit (X^n (1 - X)^n P)`. -/
noncomputable def L_n (n : ℕ) (P : Polynomial ℚ) : ℚ :=
  intUnit (X ^ n * (1 - X) ^ n * P)

/-- Odd powers of `2X - 1` integrate to `0` against `X^n (1 - X)^n`. -/
lemma L_n_odd_eq_zero (n k : ℕ) :
    L_n n ((2 * X - 1 : Polynomial ℚ) ^ (2 * k + 1)) = 0 := by
  unfold L_n
  have hsym := intUnit_comp_one_sub (X ^ n * (1 - X : Polynomial ℚ) ^ n * (2 * X - 1) ^ (2 * k + 1))
  have hcomp : (X ^ n * (1 - X : Polynomial ℚ) ^ n * (2 * X - 1) ^ (2 * k + 1)).comp (1 - X) =
      -(X ^ n * (1 - X : Polynomial ℚ) ^ n * (2 * X - 1) ^ (2 * k + 1)) := by
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp, Polynomial.ofNat_comp, Nat.cast_ofNat]
    have h1 : (1 - (1 - X) : Polynomial ℚ) = X := by ring
    have h2 : (2 * (1 - X) - 1 : Polynomial ℚ) = -(2 * X - 1) := by ring
    rw [h1, h2, neg_pow, show (-1 : Polynomial ℚ) ^ (2 * k + 1) = -1 by
      rw [pow_succ, pow_mul, show (-1 : Polynomial ℚ) ^ 2 = 1 by ring, one_pow, one_mul]]
    ring
  rw [hcomp, map_neg] at hsym
  linarith

/-- Even symmetric moments `J_val n k = intUnit (X^n (1 - X)^n (2X - 1)^(2k))`. -/
noncomputable def J_val (n k : ℕ) : ℚ :=
  L_n n ((2 * X - 1 : Polynomial ℚ) ^ (2 * k))

lemma J_val_zero (n : ℕ) : J_val n 0 = I_n n 0 := by
  unfold J_val L_n
  rw [mul_zero, pow_zero, mul_one, intUnit_X_pow_mul_one_sub_pow, I_n_zero]
  have h2n : n + n + 1 = 2 * n + 1 := by omega
  rw [h2n]
  push_cast
  ring

/-- Recurrence `(2n + 2k + 3) J_{n, k+1} = (2k + 1) J_{n, k}` via algebraic integration by parts. -/
lemma J_val_recurrence (n k : ℕ) :
    ((2 * n + 2 * k + 3 : ℕ) : ℚ) * J_val n (k + 1) =
      ((2 * k + 1 : ℕ) : ℚ) * J_val n k := by
  set P : Polynomial ℚ := (2 * X - 1) ^ (2 * k + 1)
  set Q : Polynomial ℚ := (X * (1 - X)) ^ (n + 1)
  have hQ0 : Q.eval 0 = 0 := by simp [Q]
  have hQ1 : Q.eval 1 = 0 := by simp [Q]
  have hdQ : Polynomial.derivative Q =
      -((n + 1 : ℕ) : Polynomial ℚ) * (X * (1 - X)) ^ n * (2 * X - 1) := by
    simp only [Q, Polynomial.derivative_pow, Nat.add_sub_cancel, map_natCast]
    have h1 : Polynomial.derivative (X * (1 - X) : Polynomial ℚ) = -(2 * X - 1) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X]
      ring
    rw [h1]; ring
  have hdP : Polynomial.derivative P =
      ((2 * (2 * k + 1) : ℕ) : Polynomial ℚ) * (2 * X - 1) ^ (2 * k) := by
    simp only [P, Polynomial.derivative_pow, Nat.add_sub_cancel, map_natCast]
    have h1 : Polynomial.derivative (2 * X - 1 : Polynomial ℚ) = 2 := by
      simp [Polynomial.derivative_mul]
    rw [h1]; push_cast; ring
  have hibp := intUnit_mul_derivative P Q
  rw [hQ0, hQ1, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hlhs : intUnit (P * Polynomial.derivative Q) = -((n + 1 : ℕ) : ℚ) * J_val n (k + 1) := by
    rw [hdQ]
    have heq : P * (-((n + 1 : ℕ) : Polynomial ℚ) * (X * (1 - X)) ^ n * (2 * X - 1)) =
        (-((n + 1 : ℕ) : ℚ)) • (X ^ n * (1 - X) ^ n * (2 * X - 1) ^ (2 * (k + 1))) := by
      simp only [P, Polynomial.smul_eq_C_mul, map_neg, map_natCast]
      rw [mul_pow, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      ring
    rw [heq, map_smul, smul_eq_mul]; rfl
  have hrhs2 : 2 * intUnit (Polynomial.derivative P * Q) =
      ((2 * k + 1 : ℕ) : ℚ) * (J_val n k - J_val n (k + 1)) := by
    rw [← smul_eq_mul (2 : ℚ), ← map_smul, hdP]
    have heq : (2 : ℚ) • (((2 * (2 * k + 1) : ℕ) : Polynomial ℚ) * (2 * X - 1) ^ (2 * k) * Q) =
        ((2 * k + 1 : ℕ) : ℚ) •
          (X ^ n * (1 - X) ^ n * (2 * X - 1) ^ (2 * k) -
           X ^ n * (1 - X) ^ n * (2 * X - 1) ^ (2 * (k + 1))) := by
      simp only [Q, Polynomial.smul_eq_C_mul, map_ofNat, map_natCast]
      rw [pow_succ (X * (1 - X)), mul_pow,
        show (2 * X - 1 : Polynomial ℚ) ^ (2 * (k + 1)) = (2 * X - 1) ^ (2 * k) * (2 * X - 1) ^ 2 by
          rw [← pow_add, mul_add, mul_one]]
      push_cast
      ring
    rw [heq, map_smul, map_sub, smul_eq_mul]; rfl
  rw [hlhs] at hibp
  push_cast at hibp hrhs2 ⊢
  linarith

/-- Closed form and 2-adic unit property of `J_{n,k} / J_{n,0}`. -/
lemma J_val_div_I_n_zero (n k : ℕ) :
    J_val n k / I_n n 0 =
      (∏ j ∈ Finset.Icc 1 k, ((2 * j - 1 : ℕ) : ℚ)) /
      (∏ j ∈ Finset.Icc 1 k, ((2 * n + 2 * j + 1 : ℕ) : ℚ)) := by
  induction k with
  | zero =>
    rw [J_val_zero, div_self (I_n_zero_ne_zero n)]
    simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have hrec := J_val_recurrence n k
    have hden : ((2 * n + 2 * k + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    have hJ : J_val n (k + 1) / I_n n 0 =
        (((2 * k + 1 : ℕ) : ℚ) / ((2 * n + 2 * k + 3 : ℕ) : ℚ)) * (J_val n k / I_n n 0) := by
      have h1 : J_val n (k + 1) = ((2 * k + 1 : ℕ) : ℚ) / ((2 * n + 2 * k + 3 : ℕ) : ℚ) * J_val n k := by
        rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith
      rw [h1, mul_div_assoc]
    rw [hJ, ih]
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : 2 * n + 2 * (k + 1) + 1 = 2 * n + 2 * k + 3 := by omega
    rw [h1, h2]
    ring

lemma padicValRat_J_val_div_I_n_zero (n k : ℕ) :
    padicValRat 2 (J_val n k / I_n n 0) = 0 := by
  rw [J_val_div_I_n_zero]
  have hnum : (∏ j ∈ Finset.Icc 1 k, ((2 * j - 1 : ℕ) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have := (Finset.mem_Icc.mp hj).1
    exact Nat.cast_ne_zero.mpr (by omega)
  have hden : (∏ j ∈ Finset.Icc 1 k, ((2 * n + 2 * j + 1 : ℕ) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  rw [padicValRat.div hnum hden]
  have hv_prod : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ j ∈ s, f j % 2 = 1) →
      padicValRat 2 (∏ j ∈ s, (f j : ℚ)) = 0 := by
    intro s f hf
    rw [← Nat.cast_prod, padicValRat.of_nat]
    have hodd : (∏ j ∈ s, f j) % 2 = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod, hf a (Finset.mem_insert_self a s),
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    have hndvd : ¬ (2 ∣ ∏ j ∈ s, f j) := by omega
    simp [padicValNat.eq_zero_of_not_dvd hndvd]
  rw [hv_prod _ (fun j => 2 * j - 1) (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega),
    hv_prod _ (fun j => 2 * n + 2 * j + 1) (fun j _ => by omega), sub_zero]

/-- Stirling numbers of the second kind `S(r, m)`. -/
def stirlingSecond : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | r + 1, m + 1 => (m + 1) * stirlingSecond r (m + 1) + stirlingSecond r m

/-- `W_series = e^z - 1 ∈ ℚ[[z]]`. -/
noncomputable def W_series : PowerSeries ℚ := PowerSeries.exp ℚ - 1

lemma coeff_zero_W_series : PowerSeries.coeff 0 W_series = 0 := by
  simp [W_series]

lemma derivative_W_series : PowerSeries.derivative W_series = W_series + 1 := by
  unfold W_series
  rw [map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one]
  ring

/-- `r! * [z^r] (e^z - 1)^m = m! * S(r, m)`. -/
lemma factorial_mul_coeff_W_series_pow (r m : ℕ) :
    (r.factorial : ℚ) * PowerSeries.coeff r (W_series ^ m) =
      (m.factorial : ℚ) * (stirlingSecond r m : ℚ) := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => simp [stirlingSecond]
    | succ m =>
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, stirlingSecond, Nat.cast_zero, mul_zero]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_zero_W_series, zero_pow (Nat.succ_ne_zero m)]
  | succ r ih =>
    cases m with
    | zero =>
      simp [stirlingSecond, PowerSeries.coeff_one]
    | succ m =>
      have hderiv : PowerSeries.derivative (W_series ^ (m + 1)) =
          ((m + 1 : ℕ) : PowerSeries ℚ) * W_series ^ (m + 1) +
          ((m + 1 : ℕ) : PowerSeries ℚ) * W_series ^ m := by
        rw [powerSeries_derivative_pow_succ, derivative_W_series]
        ring
      have hc := congrArg (PowerSeries.coeff r) hderiv
      rw [PowerSeries.coeff_derivative, map_add] at hc
      have hcmul : ∀ (k : ℕ) (F : PowerSeries ℚ),
          PowerSeries.coeff r (((k : ℕ) : PowerSeries ℚ) * F) = (k : ℚ) * PowerSeries.coeff r F := by
        intro k F
        rw [show ((k : ℕ) : PowerSeries ℚ) = PowerSeries.C (k : ℚ) by simp, PowerSeries.coeff_C_mul]
      rw [hcmul, hcmul] at hc
      have hstep : ((r + 1).factorial : ℚ) * PowerSeries.coeff (r + 1) (W_series ^ (m + 1)) =
          ((m + 1 : ℕ) : ℚ) * ((r.factorial : ℚ) * PowerSeries.coeff r (W_series ^ (m + 1))) +
          ((m + 1 : ℕ) : ℚ) * ((r.factorial : ℚ) * PowerSeries.coeff r (W_series ^ m)) := by
        rw [Nat.factorial_succ r]
        push_cast
        calc ((r : ℚ) + 1) * (r.factorial : ℚ) * PowerSeries.coeff (r + 1) (W_series ^ (m + 1))
            = (r.factorial : ℚ) * (PowerSeries.coeff (r + 1) (W_series ^ (m + 1)) * ((r : ℚ) + 1)) := by ring
          _ = (r.factorial : ℚ) * (((m + 1 : ℕ) : ℚ) * PowerSeries.coeff r (W_series ^ (m + 1)) +
                ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff r (W_series ^ m)) := by rw [hc]
          _ = _ := by push_cast; ring
      rw [hstep, ih (m + 1), ih m]
      simp only [stirlingSecond, Nat.factorial_succ m]
      push_cast
      ring

/-- `W_half = (e^z - 1) / 2 ∈ ℚ[[z]]`. -/
noncomputable def W_half : PowerSeries ℚ := PowerSeries.C (1 / 2 : ℚ) * W_series

lemma coeff_zero_W_half : PowerSeries.coeff 0 W_half = 0 := by
  simp [W_half, PowerSeries.coeff_C_mul, coeff_zero_W_series]

/-- `U_w = 1 + (e^z - 1) / 2 ∈ ℚ[[z]]`. -/
noncomputable def U_w : PowerSeries ℚ := 1 + W_half

lemma isUnit_U_w : IsUnit U_w := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have : PowerSeries.constantCoeff U_w = 1 := by
    simp [U_w, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_W_half]
  rw [this]; exact isUnit_one

noncomputable def U_w_inv : PowerSeries ℚ := ((isUnit_U_w.unit)⁻¹ : (PowerSeries ℚ)ˣ)

lemma U_w_mul_inv : U_w * U_w_inv = 1 := isUnit_U_w.unit.mul_inv

/-- `V_w = (W / 2) / (1 + W / 2) ∈ ℚ[[z]]`. -/
noncomputable def V_w : PowerSeries ℚ := W_half * U_w_inv

lemma coeff_zero_V_w : PowerSeries.coeff 0 V_w = 0 := by
  rw [V_w, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_W_half, zero_mul]

/-- The symmetric coefficients `γ_{n,m} ∈ ℤ₂` in `I_n(r)/I_n(0) = ∑ γ_{n,m} (m!/2^m) S(r, m)`. -/
noncomputable def gammaCoeff (n m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m / 2 + 1),
    ((n + 2 * k).choose (2 * k) : ℚ) * (J_val n k / I_n n 0) *
      ((-1 : ℚ) ^ (m - 2 * k) * ((n + m).choose (m - 2 * k) : ℚ))

lemma padicValRat_gammaCoeff_nonneg (n m : ℕ) :
    gammaCoeff n m = 0 ∨ 0 ≤ padicValRat 2 (gammaCoeff n m) := by
  unfold gammaCoeff
  refine padicValRat_sum_ge _ _ 0 fun k _ => ?_
  by_cases h0 : ((n + 2 * k).choose (2 * k) : ℚ) * (J_val n k / I_n n 0) *
      ((-1 : ℚ) ^ (m - 2 * k) * ((n + m).choose (m - 2 * k) : ℚ)) = 0
  · left; exact h0
  · right
    have h1 : ((n + 2 * k).choose (2 * k) : ℚ) ≠ 0 := by
      intro h; apply h0; simp [h]
    have h2 : J_val n k / I_n n 0 ≠ 0 := by
      intro h; apply h0; simp [h]
    have h3 : (-1 : ℚ) ^ (m - 2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4 : ((n + m).choose (m - 2 * k) : ℚ) ≠ 0 := by
      intro h; apply h0; simp [h]
    rw [padicValRat.mul (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
      padicValRat.mul h1 h2, padicValRat.mul h3 h4,
      padicValRat_J_val_div_I_n_zero, padicValRat.of_nat, padicValRat.of_nat,
      padicValRat.pow, padicValRat.neg, padicValRat.one]
    omega

/-- **Key expansion of Lemma 5.4**: For all `n ≥ 0` and `r ≥ 1`,
    `I_n(r) / I_n(0) = ∑_{m=1}^r γ_{n,m} * (m! / 2^m) * S(r, m)`. -/
lemma I_n_div_I_n_zero_eq_sum_gamma (n r : ℕ) (hr : 1 ≤ r) :
    I_n n r / I_n n 0 =
      ∑ m ∈ Finset.Icc 1 r,
        gammaCoeff n m * ((m.factorial : ℚ) / (2 : ℚ) ^ m) * (stirlingSecond r m : ℚ) := by
  set φ : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map (Polynomial.C)
  have hφ_coeff : ∀ (F : PowerSeries ℚ) (k : ℕ),
      PowerSeries.coeff k (φ F) = Polynomial.C (PowerSeries.coeff k F) := fun F k => by
    simp [φ]
  have hφ_exp : φ (PowerSeries.exp ℚ) = PowerSeries.exp (Polynomial ℚ) := by
    ext k
    rw [hφ_coeff, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
    rfl
  have hH_factor : H_series = φ U_w * (1 + PowerSeries.C (2 * X - 1) * φ V_w) := by
    have h1 : φ U_w * φ V_w = φ W_half := by
      rw [← map_mul, V_w, mul_comm W_half, ← mul_assoc, U_w_mul_inv, one_mul]
    rw [mul_add, mul_one, mul_comm (PowerSeries.C (2 * X - 1)), ← mul_assoc, h1]
    have h2 : φ U_w = 1 + φ W_half := by simp [U_w]
    have h3 : φ W_half = PowerSeries.C (C (1 / 2 : ℚ)) * (PowerSeries.exp (Polynomial ℚ) - 1) := by
      rw [W_half, map_mul, W_series, map_sub, map_one, hφ_exp]
      ext k; simp [φ, PowerSeries.coeff_C_mul]
    rw [h2]
    have hrew : 1 + φ W_half + φ W_half * PowerSeries.C (2 * X - 1) =
        1 + (PowerSeries.C (2 * X - 1) + 1) * φ W_half := by ring
    rw [hrew]
    have h4 : PowerSeries.C (2 * X - 1 : Polynomial ℚ) + 1 = PowerSeries.C (2 * X) := by
      rw [← map_one PowerSeries.C, ← map_add]; congr 1; ring
    rw [h4, h3, ← mul_assoc, ← map_mul]
    have h5 : (2 * X : Polynomial ℚ) * C (1 / 2 : ℚ) = X := by
      rw [mul_comm, ← Polynomial.smul_eq_C_mul]; ext k; simp [Polynomial.coeff_X]
    rw [h5]
    unfold H_series
    rw [mul_sub, mul_one, ← add_sub_assoc]
    have h6 : (1 : PowerSeries (Polynomial ℚ)) - PowerSeries.C X = PowerSeries.C (1 - X) := by
      rw [← map_one PowerSeries.C, ← map_sub]
    rw [← h6]; ring
  set K : PowerSeries (Polynomial ℚ) := H_series_inv * φ U_w
  have hK_inv : (1 + PowerSeries.C (2 * X - 1) * φ V_w) ^ (n + 1) * K ^ (n + 1) = 1 := by
    rw [← mul_pow]
    have : (1 + PowerSeries.C (2 * X - 1) * φ V_w) * K = 1 := by
      calc (1 + PowerSeries.C (2 * X - 1) * φ V_w) * (H_series_inv * φ U_w)
          = H_series_inv * (φ U_w * (1 + PowerSeries.C (2 * X - 1) * φ V_w)) := by ring
        _ = H_series_inv * H_series := by rw [← hH_factor]
        _ = 1 := H_series_inv_mul
    rw [this, one_pow]
  have hF0 : PowerSeries.coeff 0 (PowerSeries.C (2 * X - 1) * φ V_w) = 0 := by
    rw [PowerSeries.coeff_C_mul, hφ_coeff, coeff_zero_V_w, map_zero, mul_zero]
  have hHinv_factor : H_series_inv ^ (n + 1) = φ (U_w_inv ^ (n + 1)) * K ^ (n + 1) := by
    rw [map_pow, ← mul_pow]
    congr 1
    calc H_series_inv = H_series_inv * (φ U_w * φ U_w_inv) := by
            rw [← map_mul, U_w_mul_inv, map_one, mul_one]
      _ = φ U_w_inv * (H_series_inv * φ U_w) := by ring
  have hcoeffG : PowerSeries.coeff r (G_gen_series n) =
      (1 - X) ^ n * PowerSeries.coeff r (φ (U_w_inv ^ (n + 1)) * negBinomTrunc n r (PowerSeries.C (2 * X - 1) * φ V_w)) := by
    rw [G_gen_series, PowerSeries.coeff_C_mul, hHinv_factor, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = r := Finset.mem_antidiagonal.mp hkl
    rw [coeff_inv_one_add_pow_eq_negBinomTrunc n r kl.2 hF0 hK_inv (by omega)]
  have hgen := congrArg (PowerSeries.coeff r) (I_n_genfun n)
  simp only [PowerSeries.coeff_mk] at hgen
  rw [hcoeffG, ← mul_assoc] at hgen
  have hL_step : I_n n r / (r.factorial : ℚ) =
      ∑ m ∈ Finset.range (r + 1),
        (-1 : ℚ) ^ m * ((n + m).choose m : ℚ) * L_n n ((2 * X - 1) ^ m) *
          PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ m) := by
    rw [hgen, negBinomTrunc, Finset.mul_sum, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hterm : φ (U_w_inv ^ (n + 1)) * ((-1 : PowerSeries (Polynomial ℚ)) ^ m *
        (((n + m).choose m : ℕ) : PowerSeries (Polynomial ℚ)) *
        (PowerSeries.C (2 * X - 1) * φ V_w) ^ m) =
      PowerSeries.C (C ((-1 : ℚ) ^ m * ((n + m).choose m : ℚ)) * (2 * X - 1) ^ m) *
        φ (U_w_inv ^ (n + 1) * V_w ^ m) := by
      rw [mul_pow, ← map_pow PowerSeries.C, ← map_pow φ, map_mul φ]
      have hC1 : (-1 : PowerSeries (Polynomial ℚ)) ^ m = PowerSeries.C (C ((-1 : ℚ) ^ m)) := by
        simp [map_pow]
      have hC2 : (((n + m).choose m : ℕ) : PowerSeries (Polynomial ℚ)) =
          PowerSeries.C (C (((n + m).choose m : ℕ) : ℚ)) := by
        simp
      rw [hC1, hC2, map_mul Polynomial.C, map_mul PowerSeries.C, map_mul PowerSeries.C]
      ring
    rw [hterm, PowerSeries.coeff_C_mul, hφ_coeff]
    have hpoly : X ^ n * (1 - X) ^ n * (C ((-1 : ℚ) ^ m * ((n + m).choose m : ℚ)) *
        (2 * X - 1) ^ m * C (PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ m))) =
        ((-1 : ℚ) ^ m * ((n + m).choose m : ℚ) * PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ m)) •
          (X ^ n * (1 - X) ^ n * (2 * X - 1) ^ m) := by
      simp only [Polynomial.smul_eq_C_mul, map_mul]; ring
    rw [hpoly, map_smul, smul_eq_mul]
    unfold L_n; ring
  have hL_even : I_n n r / (r.factorial : ℚ) =
      ∑ k ∈ Finset.range (r / 2 + 1),
        ((n + 2 * k).choose (2 * k) : ℚ) * J_val n k *
          PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ (2 * k)) := by
    rw [hL_step]
    have hsplit : ∑ m ∈ Finset.range (r + 1),
        (-1 : ℚ) ^ m * ((n + m).choose m : ℚ) * L_n n ((2 * X - 1) ^ m) *
          PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ m) =
      ∑ m ∈ (Finset.range (r + 1)).filter Even,
        (-1 : ℚ) ^ m * ((n + m).choose m : ℚ) * L_n n ((2 * X - 1) ^ m) *
          PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ m) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hm
      · rfl
      · rcases Nat.not_even_iff_odd.mp hm with ⟨k, rfl⟩
        rw [L_n_odd_eq_zero, mul_zero, zero_mul]
    rw [hsplit]
    symm
    refine Finset.sum_nbij (fun k => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
      exact ⟨by omega, even_two_mul k⟩
    · intro k₁ _ k₂ _ h; dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      rcases hm.2 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro k _
      have hneg : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [hneg, one_mul]; rfl
  have hUV : ∀ k : ℕ, k ≤ r / 2 →
      PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ (2 * k)) =
      ∑ ℓ ∈ Finset.range (r - 2 * k + 1),
        (-1 : ℚ) ^ ℓ * ((n + 2 * k + ℓ).choose ℓ : ℚ) *
          PowerSeries.coeff r (W_half ^ (2 * k + ℓ)) := by
    intro k hk
    have heq : U_w_inv ^ (n + 1) * V_w ^ (2 * k) = W_half ^ (2 * k) * U_w_inv ^ (n + 2 * k + 1) := by
      rw [V_w, mul_pow]
      have : n + 2 * k + 1 = (n + 1) + 2 * k := by omega
      rw [this, pow_add]; ring
    rw [heq, PowerSeries.coeff_mul]
    have htrunc : ∀ kl ∈ Finset.antidiagonal r,
        PowerSeries.coeff kl.1 (W_half ^ (2 * k)) * PowerSeries.coeff kl.2 (U_w_inv ^ (n + 2 * k + 1)) =
        PowerSeries.coeff kl.1 (W_half ^ (2 * k)) *
          PowerSeries.coeff kl.2 (negBinomTrunc (n + 2 * k) (r - 2 * k) W_half) := by
      intro kl hkl
      have hsum : kl.1 + kl.2 = r := Finset.mem_antidiagonal.mp hkl
      by_cases h1 : kl.1 < 2 * k
      · have hz : PowerSeries.coeff kl.1 (W_half ^ (2 * k)) = 0 := by
          cases h2k : 2 * k with
          | zero => omega
          | succ m =>
            have := coeff_pow_mul_eq_zero_of_le (G := 1) coeff_zero_W_half (r := m) (k := kl.1) (by omega)
            simpa [h2k] using this
        rw [hz, zero_mul, zero_mul]
      · congr 1
        have hinv : (1 + W_half) ^ (n + 2 * k + 1) * U_w_inv ^ (n + 2 * k + 1) = 1 := by
          rw [← mul_pow]; change (U_w * U_w_inv) ^ _ = 1; rw [U_w_mul_inv, one_pow]
        exact coeff_inv_one_add_pow_eq_negBinomTrunc (n + 2 * k) (r - 2 * k) kl.2 coeff_zero_W_half
          hinv (by omega)
    rw [Finset.sum_congr rfl htrunc, ← PowerSeries.coeff_mul, negBinomTrunc, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hterm : W_half ^ (2 * k) * ((-1 : PowerSeries ℚ) ^ ℓ * (((n + 2 * k + ℓ).choose ℓ : ℕ) : PowerSeries ℚ) * W_half ^ ℓ) =
        PowerSeries.C ((-1 : ℚ) ^ ℓ * ((n + 2 * k + ℓ).choose ℓ : ℚ)) * W_half ^ (2 * k + ℓ) := by
      rw [pow_add, map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    rw [hterm, PowerSeries.coeff_C_mul]
  have hdiv : I_n n r / I_n n 0 / (r.factorial : ℚ) =
      ∑ m ∈ Finset.range (r + 1), gammaCoeff n m * PowerSeries.coeff r (W_half ^ m) := by
    rw [div_right_comm, hL_even, Finset.sum_div]
    have hsub : ∑ k ∈ Finset.range (r / 2 + 1),
        ((n + 2 * k).choose (2 * k) : ℚ) * J_val n k *
          PowerSeries.coeff r (U_w_inv ^ (n + 1) * V_w ^ (2 * k)) / I_n n 0 =
      ∑ k ∈ Finset.range (r / 2 + 1), ∑ ℓ ∈ Finset.range (r - 2 * k + 1),
        ((n + 2 * k).choose (2 * k) : ℚ) * (J_val n k / I_n n 0) *
          ((-1 : ℚ) ^ ℓ * ((n + 2 * k + ℓ).choose ℓ : ℚ)) *
            PowerSeries.coeff r (W_half ^ (2 * k + ℓ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hUV k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hsub]
    simp_rw [gammaCoeff, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨2 * p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, ℓ⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨k₁, ℓ₁⟩ _ ⟨k₂, ℓ₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      have : ℓ₁ = ℓ₂ := by omega
      subst this; rfl
    · rintro ⟨m, k⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨k, m - 2 * k⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
    · rintro ⟨k, ℓ⟩ _
      simp only [Nat.add_sub_cancel_left]
      have : n + 2 * k + ℓ = n + (2 * k + ℓ) := by omega
      rw [this]
  have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hmul : I_n n r / I_n n 0 =
      ∑ m ∈ Finset.range (r + 1),
        gammaCoeff n m * ((r.factorial : ℚ) * PowerSeries.coeff r (W_half ^ m)) := by
    have := congrArg (fun x => x * (r.factorial : ℚ)) hdiv
    rw [div_mul_cancel₀ _ hrf, Finset.sum_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hmul, Finset.sum_range_succ']
  have h0 : PowerSeries.coeff r (W_half ^ 0) = 0 := by
    rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]
  rw [h0, mul_zero, mul_zero, add_zero]
  have hIcc : Finset.Icc 1 r = (Finset.range r).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  have hWhalf_pow : W_half ^ (k + 1) = PowerSeries.C ((1 / 2 : ℚ) ^ (k + 1)) * W_series ^ (k + 1) := by
    rw [W_half, mul_pow, map_pow]
  rw [hWhalf_pow, PowerSeries.coeff_C_mul]
  calc gammaCoeff n (k + 1) * ((r.factorial : ℚ) * ((1 / 2 : ℚ) ^ (k + 1) * PowerSeries.coeff r (W_series ^ (k + 1))))
      = gammaCoeff n (k + 1) * (1 / 2 : ℚ) ^ (k + 1) *
          ((r.factorial : ℚ) * PowerSeries.coeff r (W_series ^ (k + 1))) := by ring
    _ = gammaCoeff n (k + 1) * (1 / 2 : ℚ) ^ (k + 1) *
          (((k + 1).factorial : ℚ) * (stirlingSecond r (k + 1) : ℚ)) := by
            rw [factorial_mul_coeff_W_series_pow]
    _ = gammaCoeff n (k + 1) * (((k + 1).factorial : ℚ) / (2 : ℚ) ^ (k + 1)) *
          (stirlingSecond r (k + 1) : ℚ) := by
            rw [one_div, inv_pow]; ring

/-- `v₂(m!) ≤ m` for all `m : ℕ`. -/
lemma padicValNat_two_factorial_le (m : ℕ) : padicValNat 2 m.factorial ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m'
    · simp
    · rcases Nat.even_or_odd' (m' + 1) with ⟨k, hk | hk⟩
      · have hlt : k < m' + 1 := by omega
        have := ih k hlt
        rw [hk, padicValNat_two_mul_factorial k]
        omega
      · have hlt : k < m' + 1 := by omega
        have := ih k hlt
        rw [hk, Nat.factorial_succ (2 * k), padicValNat.mul (by positivity) (Nat.factorial_ne_zero _)]
        have hodd : padicValNat 2 (2 * k + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
        rw [hodd, zero_add, padicValNat_two_mul_factorial k]
        omega

/-- Legendre's bound: `m - v₂(m!) ≤ ⌊log₂(m + 1)⌋` for all `m : ℕ`. -/
lemma nat_sub_padicValNat_factorial_le_log (m : ℕ) :
    m - padicValNat 2 m.factorial ≤ Nat.log 2 (m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m'
    · simp
    · rcases Nat.even_or_odd' (m' + 1) with ⟨k, hk | hk⟩
      · have hlt : k < m' + 1 := by omega
        have hih := ih k hlt
        rw [hk, padicValNat_two_mul_factorial k]
        have hsub : 2 * k - (k + padicValNat 2 k.factorial) = k - padicValNat 2 k.factorial := by omega
        rw [hsub]
        exact le_trans hih (Nat.log_mono_right (by omega))
      · have hlt : k < m' + 1 := by omega
        have hih := ih k hlt
        have hle := padicValNat_two_factorial_le k
        rw [hk, Nat.factorial_succ (2 * k), padicValNat.mul (by positivity) (Nat.factorial_ne_zero _)]
        have hodd : padicValNat 2 (2 * k + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
        rw [hodd, zero_add, padicValNat_two_mul_factorial k]
        have hlog : Nat.log 2 (2 * k + 1 + 1) = Nat.log 2 (k + 1) + 1 := by
          rw [show 2 * k + 1 + 1 = (k + 1) * 2 by omega, Nat.log_mul_base (by norm_num) (by omega)]
        omega

/-- **Lemma 5.4 (Eq. 5.10)**: Universal 2-adic valuation lower bound for all `n ≥ 1` and `r ≥ 1`. -/
lemma padicValRat_volkPoly_Q_n_mul_X_pow_ge (n r : ℕ) (_hn : 1 ≤ n) (hr : 1 ≤ r) :
    I_n n r = 0 ∨
      padicValRat 2 (volkPoly (Q_n n)) - (Nat.log 2 (r + 1) : ℤ) ≤
        padicValRat 2 (volkPoly (Q_n n * X ^ r)) := by
  by_cases h0 : I_n n r = 0
  · exact Or.inl h0
  · right
    have hQ0 : volkPoly (Q_n n) ≠ 0 := by
      rw [volkPoly_Q_n]; positivity
    have hQr0 : volkPoly (Q_n n * X ^ r) ≠ 0 := by
      intro h; apply h0; unfold I_n; rw [h, zero_div]
    have hrat : I_n n r / I_n n 0 = volkPoly (Q_n n * X ^ r) / volkPoly (Q_n n) := by
      unfold I_n
      rw [pow_zero, mul_one]
      have hnf : (n.factorial : ℚ) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      field_simp
    have hdiv_ne : I_n n r / I_n n 0 ≠ 0 := div_ne_zero h0 (I_n_zero_ne_zero n)
    have hbound : -(Nat.log 2 (r + 1) : ℤ) ≤ padicValRat 2 (I_n n r / I_n n 0) := by
      rw [I_n_div_I_n_zero_eq_sum_gamma n r hr]
      have hsum := padicValRat_sum_ge (Finset.Icc 1 r)
        (fun m => gammaCoeff n m * ((m.factorial : ℚ) / (2 : ℚ) ^ m) * (stirlingSecond r m : ℚ))
        (-(Nat.log 2 (r + 1) : ℤ)) fun m hm => ?_
      · rcases hsum with hsum0 | hge
        · exfalso; exact hdiv_ne (by rw [I_n_div_I_n_zero_eq_sum_gamma n r hr]; exact hsum0)
        · exact hge
      · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmr : m ≤ r := (Finset.mem_Icc.mp hm).2
        by_cases ht0 : gammaCoeff n m * ((m.factorial : ℚ) / (2 : ℚ) ^ m) * (stirlingSecond r m : ℚ) = 0
        · left; exact ht0
        · right
          have hg0 : gammaCoeff n m ≠ 0 := fun h => ht0 (by simp [h])
          have hf0 : (m.factorial : ℚ) / (2 : ℚ) ^ m ≠ 0 := by positivity
          have hs0 : (stirlingSecond r m : ℚ) ≠ 0 := fun h => ht0 (by simp [h])
          rw [padicValRat.mul (mul_ne_zero hg0 hf0) hs0, padicValRat.mul hg0 hf0]
          have hvg : 0 ≤ padicValRat 2 (gammaCoeff n m) :=
            (padicValRat_gammaCoeff_nonneg n m).resolve_left hg0
          have hvs : 0 ≤ padicValRat 2 (stirlingSecond r m : ℚ) := by
            rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
          have hv2 : padicValRat 2 (2 : ℚ) = 1 := by
            rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
              padicValNat.self (by norm_num)]
            rfl
          have hvf : padicValRat 2 ((m.factorial : ℚ) / (2 : ℚ) ^ m) =
              (padicValNat 2 m.factorial : ℤ) - (m : ℤ) := by
            rw [padicValRat.div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (by positivity),
              padicValRat.of_nat, padicValRat.pow, hv2]
            ring
          rw [hvf]
          have hleg := nat_sub_padicValNat_factorial_le_log m
          have hmono : Nat.log 2 (m + 1) ≤ Nat.log 2 (r + 1) := Nat.log_mono_right (by omega)
          omega
    rw [hrat, padicValRat.div hQr0 hQ0] at hbound
    linarith

/-! ## Part 5: Arithmetic Gap Lemma -/

/-- **Arithmetic Gap Lemma**: For all `r ≥ 1`, `⌊log₂(r + 1)⌋ + 1 ≤ 2 ⌈r / 2⌉`. -/
lemma log_two_add_one_le_two_mul_ceil_half (r : ℕ) (hr : 1 ≤ r) :
    Nat.log 2 (r + 1) + 1 ≤ 2 * ((r + 1) / 2) := by
  suffices h : r + 1 < 2 ^ (2 * ((r + 1) / 2)) by
    exact Nat.log_lt_of_lt_pow (by omega) h
  rcases r with _ | r'
  · omega
  · rcases r' with _ | r''
    · norm_num
    · rcases r'' with _ | r'''
      · norm_num
      · have h3 : ∀ k : ℕ, 3 ≤ k → k + 1 < 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk3 : 3 ≤ k
            · have := ih hk3
              rw [pow_succ]; omega
            · have hk2 : k = 2 := by omega
              subst hk2; norm_num
        calc r''' + 3 + 1 < 2 ^ (r''' + 3) := h3 (r''' + 3) (by omega)
          _ ≤ 2 ^ (2 * ((r''' + 3 + 1) / 2)) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)

end Irrationality2adicBeta4
