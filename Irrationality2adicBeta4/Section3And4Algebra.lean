import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Sections 3 & 4: Rational Functions, Partial Fractions, Denominator Control, and Archimedean Bounds

Formalizes Sections 3 and 4 (everything except the final PNT substitution in Proposition 4.8) of
*Irrationality of the 2-adic Dirichlet beta value β₂(4)* (December 2026):
1. Rational functions `R_rat` (Eq. 3.1), `G_rat` (Eq. 4.1), `F_rat` (Eq. 4.3).
2. Formal power series `G_series`, `F_series` in `PowerSeries ℚ`.
3. Partial fraction coefficients `c_coeff` via Lemma 4.1, Laurent-decomposition identity (Eq. 3.2),
   and reflection symmetry / residue vanishing (Lemma 3.1, Eqs. 3.3–3.4).
4. Linear form coefficients `A_n`, `B_n` (Eq. 3.7) and multipliers `Dtilde`, `e2`, `M_n` (Eqs. 4.4–4.6).
5. Denominator control at odd primes `p > n` (Lemma 4.2), odd primes `3 ≤ p ≤ n` (Lemma 4.3),
   `p = 2` (Lemma 4.4), and global integrality (Proposition 4.5).
6. Archimedean bounds via Cauchy's integral formula on `|ε| = 1/4` (Lemma 4.7) and Chebyshev helper
   bound for Proposition 4.8.
-/

open Finset BigOperators Polynomial PowerSeries Complex Real

namespace Irrationality2adicBeta4

/-! ## Section 1: Rational Functions & Formal Power Series (Eqs. 3.1, 4.1, 4.3) -/

/-- The rational function `R_n(u)` from Eq. (3.1), defined polymorphically over any field `K`:
    `R_n(u) = (u + 2n + 1) * ∏_{k=1}^{2n} (u + 2k)^2 / ∏_{j=0}^n (u + 4j + 1)^4`. -/
def R_rat {K : Type*} [Field K] (n : ℕ) (u : K) : K :=
  ((u + (2 * n + 1 : ℕ)) * ∏ k ∈ Finset.Icc 1 (2 * n), (u + (2 * k : ℕ)) ^ 2) /
    (∏ j ∈ Finset.range (n + 1), (u + (4 * j + 1 : ℕ)) ^ 4)

/-- The auxiliary rational function `G_M(x)` from Eq. (4.1), defined polymorphically over any field `K`:
    `G_M(x) = ∏_{m=1}^{2M} (2m - 1 + 4x) / ∏_{a=1}^M (a + x)^2`. -/
def G_rat {K : Type*} [Field K] (M : ℕ) (x : K) : K :=
  (∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) + 4 * x)) /
    (∏ a ∈ Finset.Icc 1 M, ((a : K) + x) ^ 2)

/-- The local Laurent numerator `F_{n,j}(ε)` from Eq. (4.3), defined polymorphically over any field `K`:
    `F_{n,j}(ε) = 4^{-4n} (2(n - 2j) + 4ε) G_j(-ε)^2 G_{n-j}(ε)^2`. -/
def F_rat {K : Type*} [Field K] (n j : ℕ) (ε : K) : K :=
  (4 : K)⁻¹ ^ (4 * n) * (2 * ((n : K) - 2 * (j : K)) + 4 * ε) *
    (G_rat j (-ε)) ^ 2 * (G_rat (n - j) ε) ^ 2

/-- Formal power series for `(a + X)^{-2} = ∑_{k≥0} (-1)^k (k + 1) a^{-(k+2)} X^k`. -/
noncomputable def invSqSeries (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (-1 : ℚ) ^ k * (k + 1 : ℚ) * (a⁻¹) ^ (k + 2)

lemma coeff_invSqSeries (a : ℚ) (k : ℕ) :
    PowerSeries.coeff k (invSqSeries a) = (-1 : ℚ) ^ k * (k + 1 : ℚ) * (a⁻¹) ^ (k + 2) := by
  simp [invSqSeries]

/-- `(a + X)^2 * invSqSeries a = 1` in `PowerSeries ℚ` for `a ≠ 0`. -/
lemma mul_invSqSeries {a : ℚ} (ha : a ≠ 0) :
    (PowerSeries.C a + PowerSeries.X) ^ 2 * invSqSeries a = 1 := by
  ext k
  have hsq : (PowerSeries.C a + PowerSeries.X : PowerSeries ℚ) ^ 2 =
      PowerSeries.C (a ^ 2) + PowerSeries.C (2 * a) * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [map_pow, map_mul, map_ofNat]; ring
  rw [hsq, add_mul, add_mul, map_add, map_add, PowerSeries.coeff_C_mul,
    mul_assoc, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    simp [coeff_invSqSeries, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow_mul', ha]
  | succ k' =>
    cases k' with
    | zero =>
      have h1 : PowerSeries.coeff 1 (PowerSeries.X * invSqSeries a) =
          PowerSeries.coeff 0 (invSqSeries a) := PowerSeries.coeff_succ_X_mul 0 _
      have h2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * invSqSeries a) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']; simp
      rw [h1, h2]
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, coeff_invSqSeries, inv_pow]
      field_simp [ha]
      ring
    | succ m =>
      have h1 : PowerSeries.coeff (m + 2) (PowerSeries.X * invSqSeries a) =
          PowerSeries.coeff (m + 1) (invSqSeries a) := PowerSeries.coeff_succ_X_mul (m + 1) _
      have h2 : PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * invSqSeries a) =
          PowerSeries.coeff m (invSqSeries a) := by
        rw [PowerSeries.coeff_X_pow_mul']; simp
      rw [h1, h2]
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, coeff_invSqSeries]
      have hpow1 : (a⁻¹) ^ (m + 2 + 2) = (a⁻¹) ^ (m + 2) * (a⁻¹) ^ 2 := by ring
      have hpow2 : (a⁻¹) ^ (m + 1 + 2) = (a⁻¹) ^ (m + 2) * a⁻¹ := by ring
      rw [hpow1, hpow2]
      push_cast
      simp only [inv_pow]
      field_simp [ha]
      ring

/-- Negation substitution `f(X) ↦ f(-X)` on `PowerSeries ℚ`. -/
noncomputable def negXSeries (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (-1 : ℚ) ^ k * PowerSeries.coeff k f

lemma coeff_negXSeries (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (negXSeries f) = (-1 : ℚ) ^ k * PowerSeries.coeff k f := by
  simp [negXSeries]

lemma negXSeries_add (f g : PowerSeries ℚ) :
    negXSeries (f + g) = negXSeries f + negXSeries g := by
  ext k; simp [coeff_negXSeries, mul_add]

lemma negXSeries_mul (f g : PowerSeries ℚ) :
    negXSeries (f * g) = negXSeries f * negXSeries g := by
  ext k
  simp only [coeff_negXSeries, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  rw [← hsum, pow_add]
  ring

lemma negXSeries_pow (f : PowerSeries ℚ) (m : ℕ) :
    negXSeries (f ^ m) = (negXSeries f) ^ m := by
  induction m with
  | zero =>
    ext k; cases k <;> simp [coeff_negXSeries]
  | succ m ih =>
    rw [pow_succ, pow_succ, negXSeries_mul, ih]

lemma negXSeries_C (c : ℚ) : negXSeries (PowerSeries.C c) = PowerSeries.C c := by
  ext k; cases k <;> simp [coeff_negXSeries]

lemma negXSeries_X : negXSeries PowerSeries.X = -PowerSeries.X := by
  ext k
  rcases k with _ | _ | k <;> simp [coeff_negXSeries, PowerSeries.coeff_X]

lemma negXSeries_negXSeries (f : PowerSeries ℚ) : negXSeries (negXSeries f) = f := by
  ext k
  simp [coeff_negXSeries, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]

lemma negXSeries_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    negXSeries (∏ i ∈ s, f i) = ∏ i ∈ s, negXSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k; cases k <;> simp [coeff_negXSeries]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, negXSeries_mul, ih]

/-- Formal power series expansion of `G_M(x)` at `x = 0` in `PowerSeries ℚ`. -/
noncomputable def G_series (M : ℕ) : PowerSeries ℚ :=
  (∏ m ∈ Finset.Icc 1 (2 * M),
      (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X)) *
    (∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ))

/-- Formal power series expansion of `F_{n,j}(ε)` at `ε = 0` in `PowerSeries ℚ`. -/
noncomputable def F_series (n j : ℕ) : PowerSeries ℚ :=
  PowerSeries.C ((4 : ℚ)⁻¹ ^ (4 * n)) *
    (PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) *
    (negXSeries (G_series j)) ^ 2 * (G_series (n - j)) ^ 2

lemma G_series_mul_den (M : ℕ) :
    G_series M * (∏ a ∈ Finset.Icc 1 M, (PowerSeries.C (a : ℚ) + PowerSeries.X) ^ 2) =
      ∏ m ∈ Finset.Icc 1 (2 * M),
        (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X) := by
  unfold G_series
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : ∀ a ∈ Finset.Icc 1 M,
      invSqSeries (a : ℚ) * (PowerSeries.C (a : ℚ) + PowerSeries.X) ^ 2 = 1 := by
    intro a ha
    rw [mul_comm]
    apply mul_invSqSeries
    have : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    positivity
  rw [Finset.prod_eq_one h1, mul_one]

lemma negXSeries_G_series_mul_den (M : ℕ) :
    negXSeries (G_series M) *
        (∏ a ∈ Finset.Icc 1 M, (PowerSeries.C (a : ℚ) - PowerSeries.X) ^ 2) =
      ∏ m ∈ Finset.Icc 1 (2 * M),
        (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) - PowerSeries.C 4 * PowerSeries.X) := by
  have h := congrArg negXSeries (G_series_mul_den M)
  rw [negXSeries_mul, negXSeries_prod, negXSeries_prod] at h
  have hL : (∏ a ∈ Finset.Icc 1 M, negXSeries ((PowerSeries.C (a : ℚ) + PowerSeries.X) ^ 2)) =
      ∏ a ∈ Finset.Icc 1 M, (PowerSeries.C (a : ℚ) - PowerSeries.X) ^ 2 := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [negXSeries_pow, negXSeries_add, negXSeries_C, negXSeries_X, sub_eq_add_neg]
  have hR : (∏ m ∈ Finset.Icc 1 (2 * M),
      negXSeries (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X)) =
      ∏ m ∈ Finset.Icc 1 (2 * M),
        (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) - PowerSeries.C 4 * PowerSeries.X) := by
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [negXSeries_add, negXSeries_C, negXSeries_mul, negXSeries_C, negXSeries_X]
    ring
  rw [hL, hR] at h
  exact h

/-! ## Section 2: Partial Fraction Coefficients, Lemma 4.1, Eq. 3.2, and Lemma 3.1 -/

/-- Partial fraction coefficients `c_{j,r} ∈ ℚ` defined via Lemma 4.1 (`4^{4-r} c_{j,r} = [ε^{4-r}] F_{n,j}(ε)`). -/
noncomputable def c_coeff (n j r : ℕ) : ℚ :=
  if 1 ≤ r ∧ r ≤ 4 then (4 : ℚ)⁻¹ ^ (4 - r) * PowerSeries.coeff (4 - r) (F_series n j) else 0

/-- **Lemma 4.1** (Eq. 4.2): `4^{4-r} c_{j,r} = [ε^{4-r}] F_{n,j}(ε)` for `1 ≤ r ≤ 4`. -/
theorem lemma_4_1 (n j r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    (4 : ℚ) ^ (4 - r) * c_coeff n j r = PowerSeries.coeff (4 - r) (F_series n j) := by
  simp only [c_coeff, hr1, hr4, and_self, ↓reduceIte]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- **Lemma 4.1** in `s`-indexed form (`s ∈ {0, 1, 2, 3}`): `4^s c_{j, 4-s} = [ε^s] F_{n,j}(ε)`. -/
theorem lemma_4_1_s (n j s : ℕ) (hs : s ≤ 3) :
    (4 : ℚ) ^ s * c_coeff n j (4 - s) = PowerSeries.coeff s (F_series n j) := by
  have h1 : 1 ≤ 4 - s := by omega
  have h4 : 4 - s ≤ 4 := by omega
  have hsub : 4 - (4 - s) = s := by omega
  have h := lemma_4_1 n j (4 - s) h1 h4
  rwa [hsub] at h

/-- Reflection antisymmetry of `F_{n,j}`: `F_{n, n-j}(-ε) = -F_{n, j}(ε)` for `j ≤ n`. -/
lemma negXSeries_F_series_symm {n j : ℕ} (hj : j ≤ n) :
    negXSeries (F_series n (n - j)) = -F_series n j := by
  unfold F_series
  rw [negXSeries_mul, negXSeries_mul, negXSeries_mul, negXSeries_C,
    negXSeries_add, negXSeries_C, negXSeries_mul, negXSeries_C, negXSeries_X,
    negXSeries_pow, negXSeries_pow, negXSeries_negXSeries]
  have hsub : n - (n - j) = j := Nat.sub_sub_self hj
  rw [hsub]
  have hlin : (PowerSeries.C (2 * ((n : ℚ) - 2 * ((n - j : ℕ) : ℚ))) +
      PowerSeries.C 4 * -PowerSeries.X) =
      -(PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) := by
    have hcast : ((n - j : ℕ) : ℚ) = (n : ℚ) - (j : ℚ) := Nat.cast_sub hj
    rw [hcast]
    have hc : PowerSeries.C (2 * ((n : ℚ) - 2 * ((n : ℚ) - (j : ℚ)))) =
        -PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) := by
      rw [← map_neg]
      congr 1
      ring
    rw [hc]
    ring
  rw [hlin]
  ring

/-- **Lemma 3.1** (Eq. 3.3): `c_{n-j, r} = (-1)^{r+1} c_{j, r}` for `0 ≤ j ≤ n` and `1 ≤ r ≤ 4`. -/
theorem lemma_3_1_symm {n j r : ℕ} (hj : j ≤ n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    c_coeff n (n - j) r = (-1 : ℚ) ^ (r + 1) * c_coeff n j r := by
  have hF := congrArg (PowerSeries.coeff (4 - r)) (negXSeries_F_series_symm hj)
  rw [coeff_negXSeries, map_neg] at hF
  rw [← lemma_4_1 n (n - j) r hr1 hr4, ← lemma_4_1 n j r hr1 hr4] at hF
  interval_cases r <;> norm_num at hF ⊢ <;> linarith

/-- **Lemma 3.1** (Eq. 3.4, `r = 2`): `∑_{j=0}^n c_{j,2} = 0`. -/
theorem lemma_3_1_sum_two (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), c_coeff n j 2 = 0 := by
  have hrev : ∑ j ∈ Finset.range (n + 1), c_coeff n j 2 =
      ∑ j ∈ Finset.range (n + 1), c_coeff n (n - j) 2 := by
    rw [← Finset.sum_range_reflect (fun j => c_coeff n j 2) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : n + 1 - 1 - j = n - j := by omega
    rw [this]
  have hneg : ∑ j ∈ Finset.range (n + 1), c_coeff n (n - j) 2 =
      - ∑ j ∈ Finset.range (n + 1), c_coeff n j 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [lemma_3_1_symm hjle (by omega) (by omega)]
    norm_num
  linarith

/-- **Lemma 3.1** (Eq. 3.4, `r = 4`): `∑_{j=0}^n c_{j,4} = 0`. -/
theorem lemma_3_1_sum_four (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), c_coeff n j 4 = 0 := by
  have hrev : ∑ j ∈ Finset.range (n + 1), c_coeff n j 4 =
      ∑ j ∈ Finset.range (n + 1), c_coeff n (n - j) 4 := by
    rw [← Finset.sum_range_reflect (fun j => c_coeff n j 4) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : n + 1 - 1 - j = n - j := by omega
    rw [this]
  have hneg : ∑ j ∈ Finset.range (n + 1), c_coeff n (n - j) 4 =
      - ∑ j ∈ Finset.range (n + 1), c_coeff n j 4 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [lemma_3_1_symm hjle (by omega) (by omega)]
    norm_num
  linarith

/-! ### Polynomial identity for Partial Fraction Decomposition (Eq. 3.2) -/

/-- Numerator polynomial of `R_n(u)` in `ℚ[X]`. -/
noncomputable def numPoly (n : ℕ) : ℚ[X] :=
  (Polynomial.X + Polynomial.C ((2 * n + 1 : ℕ) : ℚ)) *
    ∏ k ∈ Finset.Icc 1 (2 * n), (Polynomial.X + Polynomial.C ((2 * k : ℕ) : ℚ)) ^ 2

/-- Denominator polynomial of `R_n(u)` in `ℚ[X]`. -/
noncomputable def denPoly (n : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ 4

/-- Partial fraction numerator polynomial in `ℚ[X]`:
    `∑_{j=0}^n ∑_{r=1}^4 c_{j,r} (X + 4j + 1)^{4-r} ∏_{l ≠ j} (X + 4l + 1)^4`. -/
noncomputable def pfNumPoly (n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
    Polynomial.C (c_coeff n j r) *
      (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r) *
      ∏ l ∈ (Finset.range (n + 1)).erase j, (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4

/-- Evaluating `numPoly n` at `-(4j + 1) + 4 X` gives the shifted numerator polynomial. -/
lemma numPoly_comp_shift {n j : ℕ} (hj : j ≤ n) :
    (numPoly n).comp (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X) =
      (Polynomial.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + Polynomial.C 4 * Polynomial.X) *
        (∏ m ∈ Finset.Icc 1 (2 * j),
          (Polynomial.C ((2 * m - 1 : ℕ) : ℚ) - Polynomial.C 4 * Polynomial.X) ^ 2) *
        (∏ m ∈ Finset.Icc 1 (2 * (n - j)),
          (Polynomial.C ((2 * m - 1 : ℕ) : ℚ) + Polynomial.C 4 * Polynomial.X) ^ 2) := by
  unfold numPoly
  rw [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.prod_comp]
  have hlin : Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
      Polynomial.C ((2 * n + 1 : ℕ) : ℚ) =
      Polynomial.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + Polynomial.C 4 * Polynomial.X := by
    have : -((4 * j + 1 : ℕ) : ℚ) + ((2 * n + 1 : ℕ) : ℚ) = 2 * ((n : ℚ) - 2 * (j : ℚ)) := by
      push_cast; ring
    rw [add_right_comm, ← Polynomial.C_add, this]
  rw [hlin, mul_assoc]
  congr 1
  have hsplit : Finset.Icc 1 (2 * n) = Finset.Icc 1 (2 * j) ∪ Finset.Icc (2 * j + 1) (2 * n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (2 * j)) (Finset.Icc (2 * j + 1) (2 * n)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun k _ => 2 * j + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro m hm; refine ⟨2 * j + 1 - m, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at hm ⊢ <;> omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hsub : 2 * (2 * j + 1 - k) - 1 = 4 * j + 1 - 2 * k := by omega
      have hc : -((4 * j + 1 : ℕ) : ℚ) + ((2 * k : ℕ) : ℚ) =
          -((2 * (2 * j + 1 - k) - 1 : ℕ) : ℚ) := by
        rw [hsub, Nat.cast_sub (by omega)]; ring
      have hneg : Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
          Polynomial.C ((2 * k : ℕ) : ℚ) =
          -(Polynomial.C ((2 * (2 * j + 1 - k) - 1 : ℕ) : ℚ) - Polynomial.C 4 * Polynomial.X) := by
        rw [add_right_comm, ← Polynomial.C_add, hc, map_neg]; ring
      rw [hneg, neg_sq]
  · refine Finset.prod_bij (fun k _ => k - 2 * j) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro m hm; refine ⟨m + 2 * j, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at hm ⊢ <;> omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hsub : 2 * (k - 2 * j) - 1 = 2 * k - (4 * j + 1) := by omega
      have hc : -((4 * j + 1 : ℕ) : ℚ) + ((2 * k : ℕ) : ℚ) =
          ((2 * (k - 2 * j) - 1 : ℕ) : ℚ) := by
        rw [hsub, Nat.cast_sub (by omega)]; ring
      rw [add_right_comm, ← Polynomial.C_add, hc]

/-- Evaluating `∏_{l ≠ j} (X + 4l + 1)^4` at `-(4j + 1) + 4 X`. -/
lemma erase_denPoly_comp_shift {n j : ℕ} (hj : j ≤ n) :
    (∏ l ∈ (Finset.range (n + 1)).erase j,
        (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).comp
        (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X) =
      Polynomial.C ((4 : ℚ) ^ (4 * n)) *
        (∏ a ∈ Finset.Icc 1 j, (Polynomial.C (a : ℚ) - Polynomial.X) ^ 4) *
        (∏ a ∈ Finset.Icc 1 (n - j), (Polynomial.C (a : ℚ) + Polynomial.X) ^ 4) := by
  simp only [Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  have hsplit : (Finset.range (n + 1)).erase j = Finset.range j ∪ Finset.Icc (j + 1) n := by
    ext l; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Icc (j + 1) n) := by
    rw [Finset.disjoint_left]; intro l hl1 hl2
    simp only [Finset.mem_range, Finset.mem_Icc] at hl1 hl2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ l ∈ Finset.range j,
      (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
        Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4 =
      Polynomial.C ((4 : ℚ) ^ (4 * j)) *
        ∏ a ∈ Finset.Icc 1 j, (Polynomial.C (a : ℚ) - Polynomial.X) ^ 4 := by
    have hbij : ∏ l ∈ Finset.range j,
        (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
          Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4 =
        ∏ a ∈ Finset.Icc 1 j, (Polynomial.C (4 : ℚ) ^ 4 * (Polynomial.C (a : ℚ) - Polynomial.X) ^ 4) := by
      refine Finset.prod_bij (fun l _ => j - l) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l1 hl1 l2 hl2 h; simp only [Finset.mem_range] at hl1 hl2; omega
      · intro a ha; refine ⟨j - a, ?_, ?_⟩ <;> simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢ <;> omega
      · intro l hl
        simp only [Finset.mem_range] at hl
        have hcast : ((j - l : ℕ) : ℚ) = (j : ℚ) - (l : ℚ) := Nat.cast_sub (by omega)
        have hlin : Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
            Polynomial.C ((4 * l + 1 : ℕ) : ℚ) =
            -(Polynomial.C 4 * (Polynomial.C ((j - l : ℕ) : ℚ) - Polynomial.X)) := by
          have hc : -((4 * j + 1 : ℕ) : ℚ) + ((4 * l + 1 : ℕ) : ℚ) = -(4 * ((j - l : ℕ) : ℚ)) := by
            rw [hcast]; push_cast; ring
          rw [add_right_comm, ← Polynomial.C_add, hc, map_neg, map_mul]
          ring
        rw [hlin, Even.neg_pow (by decide : Even 4), mul_pow]
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have hcard : j + 1 - 1 = j := by omega
    rw [hcard, ← map_pow, ← map_pow, ← pow_mul]
  have h2 : ∏ l ∈ Finset.Icc (j + 1) n,
      (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
        Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4 =
      Polynomial.C ((4 : ℚ) ^ (4 * (n - j))) *
        ∏ a ∈ Finset.Icc 1 (n - j), (Polynomial.C (a : ℚ) + Polynomial.X) ^ 4 := by
    have hbij : ∏ l ∈ Finset.Icc (j + 1) n,
        (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
          Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4 =
        ∏ a ∈ Finset.Icc 1 (n - j),
          (Polynomial.C (4 : ℚ) ^ 4 * (Polynomial.C (a : ℚ) + Polynomial.X) ^ 4) := by
      refine Finset.prod_bij (fun l _ => l - j) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
      · intro l1 hl1 l2 hl2 h; simp only [Finset.mem_Icc] at hl1 hl2; omega
      · intro a ha; refine ⟨a + j, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at ha ⊢ <;> omega
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        have hcast : ((l - j : ℕ) : ℚ) = (l : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
        have hlin : Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
            Polynomial.C ((4 * l + 1 : ℕ) : ℚ) =
            Polynomial.C 4 * (Polynomial.C ((l - j : ℕ) : ℚ) + Polynomial.X) := by
          have hc : -((4 * j + 1 : ℕ) : ℚ) + ((4 * l + 1 : ℕ) : ℚ) = 4 * ((l - j : ℕ) : ℚ) := by
            rw [hcast]; push_cast; ring
          rw [add_right_comm, ← Polynomial.C_add, hc, map_mul]
          ring
        rw [hlin, mul_pow]
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have hcard : n - j + 1 - 1 = n - j := by omega
    rw [hcard, ← map_pow, ← map_pow, ← pow_mul]
  rw [h1, h2]
  have hexp : 4 * j + 4 * (n - j) = 4 * n := by omega
  have hc : Polynomial.C ((4 : ℚ) ^ (4 * j)) * Polynomial.C ((4 : ℚ) ^ (4 * (n - j))) =
      Polynomial.C ((4 : ℚ) ^ (4 * n)) := by
    rw [← map_mul, ← pow_add, hexp]
  rw [← hc]
  ring

private lemma coe_poly_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ((∏ i ∈ s, f i : ℚ[X]) : PowerSeries ℚ) = ∏ i ∈ s, ((f i : ℚ[X]) : PowerSeries ℚ) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s

/-- `F_series n j` multiplied by the shifted denominator equals the shifted numerator in `PowerSeries ℚ`. -/
lemma F_series_mul_shifted_den {n j : ℕ} (hj : j ≤ n) :
    F_series n j *
        (((∏ l ∈ (Finset.range (n + 1)).erase j,
          (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).comp
          (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X) : ℚ[X]) :
          PowerSeries ℚ) =
      (((numPoly n).comp
        (Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X) : ℚ[X]) :
        PowerSeries ℚ) := by
  rw [erase_denPoly_comp_shift hj, numPoly_comp_shift hj]
  simp only [Polynomial.coe_mul, coe_poly_prod, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X]
  unfold F_series
  have h4 : PowerSeries.C ((4 : ℚ)⁻¹ ^ (4 * n)) * PowerSeries.C ((4 : ℚ) ^ (4 * n)) = 1 := by
    rw [← map_mul, ← mul_pow]
    norm_num
  have h1 : (negXSeries (G_series j)) ^ 2 *
      (∏ a ∈ Finset.Icc 1 j, (PowerSeries.C (a : ℚ) - PowerSeries.X) ^ 4) =
      ∏ m ∈ Finset.Icc 1 (2 * j),
        (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) - PowerSeries.C 4 * PowerSeries.X) ^ 2 := by
    have h := negXSeries_G_series_mul_den j
    have hsq := congrArg (· ^ 2) h
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow] at hsq
    convert hsq using 2
    refine Finset.prod_congr rfl fun a _ => by ring
  have h2 : (G_series (n - j)) ^ 2 *
      (∏ a ∈ Finset.Icc 1 (n - j), (PowerSeries.C (a : ℚ) + PowerSeries.X) ^ 4) =
      ∏ m ∈ Finset.Icc 1 (2 * (n - j)),
        (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X) ^ 2 := by
    have h := G_series_mul_den (n - j)
    have hsq := congrArg (· ^ 2) h
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow] at hsq
    convert hsq using 2
    refine Finset.prod_congr rfl fun a _ => by ring
  calc
    PowerSeries.C ((4 : ℚ)⁻¹ ^ (4 * n)) *
        (PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) *
        negXSeries (G_series j) ^ 2 * G_series (n - j) ^ 2 *
        (PowerSeries.C ((4 : ℚ) ^ (4 * n)) *
          (∏ a ∈ Finset.Icc 1 j, (PowerSeries.C (a : ℚ) - PowerSeries.X) ^ 4) *
          ∏ a ∈ Finset.Icc 1 (n - j), (PowerSeries.C (a : ℚ) + PowerSeries.X) ^ 4)
      = (PowerSeries.C ((4 : ℚ)⁻¹ ^ (4 * n)) * PowerSeries.C ((4 : ℚ) ^ (4 * n))) *
          (PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) *
          (negXSeries (G_series j) ^ 2 *
            ∏ a ∈ Finset.Icc 1 j, (PowerSeries.C (a : ℚ) - PowerSeries.X) ^ 4) *
          (G_series (n - j) ^ 2 *
            ∏ a ∈ Finset.Icc 1 (n - j), (PowerSeries.C (a : ℚ) + PowerSeries.X) ^ 4) := by ring
    _ = (PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) *
          (∏ m ∈ Finset.Icc 1 (2 * j),
            (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) - PowerSeries.C 4 * PowerSeries.X) ^ 2) *
          (∏ m ∈ Finset.Icc 1 (2 * (n - j)),
            (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X) ^ 2) := by
        rw [h4, one_mul, h1, h2]

/-- Degree bound for `numPoly n`: `natDegree (numPoly n) ≤ 4 * n + 1`. -/
lemma natDegree_numPoly_le (n : ℕ) : (numPoly n).natDegree ≤ 4 * n + 1 := by
  unfold numPoly
  calc
    ((Polynomial.X + Polynomial.C ((2 * n + 1 : ℕ) : ℚ)) *
        ∏ k ∈ Finset.Icc 1 (2 * n), (Polynomial.X + Polynomial.C ((2 * k : ℕ) : ℚ)) ^ 2).natDegree
      ≤ (Polynomial.X + Polynomial.C ((2 * n + 1 : ℕ) : ℚ)).natDegree +
        (∏ k ∈ Finset.Icc 1 (2 * n), (Polynomial.X + Polynomial.C ((2 * k : ℕ) : ℚ)) ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 (2 * n),
        ((Polynomial.X + Polynomial.C ((2 * k : ℕ) : ℚ)) ^ 2).natDegree := by
        gcongr
        · exact (Polynomial.natDegree_X_add_C _).le
        · exact Polynomial.natDegree_prod_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 (2 * n), 2 := by
        gcongr with k _
        calc ((Polynomial.X + Polynomial.C ((2 * k : ℕ) : ℚ)) ^ 2).natDegree
            ≤ 2 * (Polynomial.X + Polynomial.C ((2 * k : ℕ) : ℚ)).natDegree := Polynomial.natDegree_pow_le
          _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (Polynomial.natDegree_X_add_C _).le
          _ = 2 := by ring
    _ = 4 * n + 1 := by
        simp [Nat.card_Icc]; omega

/-- Degree of `denPoly n` is `4 * n + 4`. -/
lemma natDegree_denPoly (n : ℕ) : (denPoly n).natDegree = 4 * n + 4 := by
  unfold denPoly
  have hmonic : ∀ j ∈ Finset.range (n + 1),
      ((Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ 4).Monic := fun j _ =>
    (Polynomial.monic_X_add_C _).pow 4
  rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
  have hdeg : ∀ j ∈ Finset.range (n + 1),
      ((Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ 4).natDegree = 4 := fun j _ => by
    rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  rw [Finset.sum_congr rfl hdeg]
  simp; ring

/-- Degree bound for `pfNumPoly n`: `natDegree (pfNumPoly n) ≤ 4 * n + 3`. -/
lemma natDegree_pfNumPoly_le (n : ℕ) : (pfNumPoly n).natDegree ≤ 4 * n + 3 := by
  unfold pfNumPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  simp only [Finset.mem_Icc] at hr
  have h1 : (Polynomial.C (c_coeff n j r) *
      (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r) *
      ∏ l ∈ (Finset.range (n + 1)).erase j,
        (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree ≤
      (Polynomial.C (c_coeff n j r) *
        (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree +
      (∏ l ∈ (Finset.range (n + 1)).erase j,
        (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.C (c_coeff n j r) *
      (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree ≤ 3 := by
    calc (Polynomial.C (c_coeff n j r) *
          (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree
        ≤ (Polynomial.C (c_coeff n j r)).natDegree +
          ((Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (4 - r) * (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)).natDegree := by
          gcongr
          · simp
          · exact Polynomial.natDegree_pow_le
      _ ≤ 0 + (4 - r) * 1 := by gcongr; exact (Polynomial.natDegree_X_add_C _).le
      _ ≤ 3 := by omega
  have h3 : (∏ l ∈ (Finset.range (n + 1)).erase j,
      (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree ≤ 4 * n := by
    calc (∏ l ∈ (Finset.range (n + 1)).erase j,
          (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree
        ≤ ∑ l ∈ (Finset.range (n + 1)).erase j,
          ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ l ∈ (Finset.range (n + 1)).erase j, 4 := by
          gcongr with l _
          calc ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree
              ≤ 4 * (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)).natDegree :=
                Polynomial.natDegree_pow_le
            _ ≤ 4 * 1 := Nat.mul_le_mul_left 4 (Polynomial.natDegree_X_add_C _).le
            _ = 4 := by ring
      _ = 4 * n := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_range]
          simp; ring
  omega

/-- Each factor `(X + 4j + 1)^4` divides `numPoly n - pfNumPoly n`. -/
lemma pole_pow_dvd_numPoly_sub_pfNumPoly {n j : ℕ} (hj : j ≤ n) :
    (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ 4 ∣ numPoly n - pfNumPoly n := by
  set σ : ℚ[X] := Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X
  set τ : ℚ[X] := Polynomial.C (4 : ℚ)⁻¹ * (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ))
  have hστ : σ.comp τ = Polynomial.X := by
    simp only [σ, τ, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [← mul_assoc, ← Polynomial.C_mul]
    norm_num
    ring
  have hX4 : Polynomial.X ^ 4 ∣ (numPoly n - pfNumPoly n).comp σ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro s hs
    rw [Polynomial.sub_comp, Polynomial.coeff_sub]
    have hpf : ((pfNumPoly n).comp σ).coeff s =
        ((∑ r ∈ Finset.Icc 1 4, Polynomial.C (c_coeff n j r) *
            (Polynomial.C 4 * Polynomial.X) ^ (4 - r)) *
          ((∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).comp σ)).coeff s := by
      unfold pfNumPoly
      rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
      have hjmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      rw [← Finset.add_sum_erase _ _ hjmem]
      have hrest : ∑ i ∈ (Finset.range (n + 1)).erase j,
          ((∑ r ∈ Finset.Icc 1 4, Polynomial.C (c_coeff n i r) *
            (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) ^ (4 - r) *
            ∏ l ∈ (Finset.range (n + 1)).erase i,
              (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).comp σ).coeff s = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hj_in : j ∈ (Finset.range (n + 1)).erase i :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hjmem⟩
        have hdvd : Polynomial.X ^ 4 ∣
            (∑ r ∈ Finset.Icc 1 4, Polynomial.C (c_coeff n i r) *
              (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) ^ (4 - r) *
              ∏ l ∈ (Finset.range (n + 1)).erase i,
                (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).comp σ := by
          rw [Polynomial.sum_comp]
          refine Finset.dvd_sum fun r _ => ?_
          rw [Polynomial.mul_comp, Polynomial.prod_comp]
          refine dvd_mul_of_dvd_right ?_ _
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hj_in)
          simp only [σ, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.C_comp]
          have h4X : Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
              Polynomial.C ((4 * j + 1 : ℕ) : ℚ) = Polynomial.C 4 * Polynomial.X := by
            rw [add_right_comm, ← Polynomial.C_add, neg_add_cancel, map_zero, zero_add]
          rw [h4X, mul_pow]
          exact dvd_mul_left _ _
        exact (Polynomial.X_pow_dvd_iff.mp hdvd) s hs
      rw [hrest, add_zero]
      apply congrArg (fun p : ℚ[X] => p.coeff s)
      rw [Polynomial.sum_comp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [σ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      have h4X : Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X +
          Polynomial.C ((4 * j + 1 : ℕ) : ℚ) = Polynomial.C 4 * Polynomial.X := by
        rw [add_right_comm, ← Polynomial.C_add, neg_add_cancel, map_zero, zero_add]
      rw [h4X]
    rw [hpf]
    set Q : ℚ[X] := (∏ l ∈ (Finset.range (n + 1)).erase j,
        (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).comp σ
    set T : ℚ[X] := ∑ r ∈ Finset.Icc 1 4,
        Polynomial.C (c_coeff n j r) * (Polynomial.C 4 * Polynomial.X) ^ (4 - r)
    have hnum_eq : ((numPoly n).comp σ).coeff s =
        PowerSeries.coeff s (F_series n j * (Q : PowerSeries ℚ)) := by
      rw [F_series_mul_shifted_den hj, Polynomial.coeff_coe]
    have hT_eq : (T * Q).coeff s = PowerSeries.coeff s ((T : PowerSeries ℚ) * (Q : PowerSeries ℚ)) := by
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
    rw [hnum_eq, hT_eq, ← map_sub, ← sub_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hi_lt : ij.1 < 4 := by
      have := Finset.mem_antidiagonal.mp hij; omega
    have hcoeff_zero : PowerSeries.coeff ij.1 (F_series n j - (T : PowerSeries ℚ)) = 0 := by
      rw [map_sub, Polynomial.coeff_coe]
      have hT_coeff : T.coeff ij.1 = (4 : ℚ) ^ ij.1 * c_coeff n j (4 - ij.1) := by
        simp only [T, Polynomial.finsetSum_coeff, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
          ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
        have hmem : 4 - ij.1 ∈ Finset.Icc 1 4 := by simp; omega
        rw [Finset.sum_eq_single (4 - ij.1)]
        · have : 4 - (4 - ij.1) = ij.1 := by omega
          rw [this, ite_eq_left rfl]; ring
        · intro r hr hne
          simp only [Finset.mem_Icc] at hr
          have : ij.1 ≠ 4 - r := by omega
          rw [ite_eq_right this]
        · intro h; exact absurd hmem h
      rw [hT_coeff, lemma_4_1_s n j ij.1 (by omega), sub_self]
    rw [hcoeff_zero, zero_mul]
  rcases hX4 with ⟨q, hq⟩
  have hsub := congrArg (fun p => p.comp τ) hq
  rw [Polynomial.comp_assoc, hστ, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp] at hsub
  refine ⟨Polynomial.C ((4 : ℚ)⁻¹ ^ 4) * q.comp τ, ?_⟩
  rw [hsub]
  simp only [τ, mul_pow, ← Polynomial.C_pow]
  ring

/-- **Polynomial partial fraction identity**: `numPoly n = pfNumPoly n` in `ℚ[X]`. -/
theorem numPoly_eq_pfNumPoly (n : ℕ) : numPoly n = pfNumPoly n := by
  have hdvd : denPoly n ∣ numPoly n - pfNumPoly n := by
    unfold denPoly
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      refine IsCoprime.pow ?_
      have hne : ((4 * i + 1 : ℕ) : ℚ) - ((4 * j + 1 : ℕ) : ℚ) ≠ 0 := by
        intro heq
        have : (4 * i + 1 : ℕ) = 4 * j + 1 := by exact_mod_cast sub_eq_zero.mp heq
        exact hij (by omega)
      refine ⟨Polynomial.C (((4 * i + 1 : ℕ) : ℚ) - ((4 * j + 1 : ℕ) : ℚ))⁻¹,
        -Polynomial.C (((4 * i + 1 : ℕ) : ℚ) - ((4 * j + 1 : ℕ) : ℚ))⁻¹, ?_⟩
      have : Polynomial.C (((4 * i + 1 : ℕ) : ℚ) - ((4 * j + 1 : ℕ) : ℚ))⁻¹ *
          (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) +
          -Polynomial.C (((4 * i + 1 : ℕ) : ℚ) - ((4 * j + 1 : ℕ) : ℚ))⁻¹ *
          (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) =
          Polynomial.C ((((4 * i + 1 : ℕ) : ℚ) - ((4 * j + 1 : ℕ) : ℚ))⁻¹ *
            (((4 * i + 1 : ℕ) : ℚ) - ((4 * j + 1 : ℕ) : ℚ))) := by
        rw [Polynomial.C_mul, Polynomial.C_sub]; ring
      rw [this, inv_mul_cancel₀ hne, map_one]
    · intro j hj
      exact pole_pow_dvd_numPoly_sub_pfNumPoly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  by_contra hne
  have hsub_ne : numPoly n - pfNumPoly n ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_le : (denPoly n).natDegree ≤ (numPoly n - pfNumPoly n).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  have hdeg_sub : (numPoly n - pfNumPoly n).natDegree ≤ 4 * n + 3 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (natDegree_numPoly_le n) (by omega)) (natDegree_pfNumPoly_le n))
  rw [natDegree_denPoly] at hdeg_le
  omega

/-- **Partial Fraction Identity (Eq. 3.2)** over any field `K` of characteristic `0`
    (in particular `ℚ`, `ℝ`, `ℂ`, `ℚ_[2]`):
    `R_n(u) = ∑_{j=0}^n ∑_{r=1}^4 c_{j,r} / (u + 4j + 1)^r` for all `u ∉ {-(4j+1)}`. -/
theorem R_rat_partial_fraction {K : Type*} [Field K] [CharZero K] (n : ℕ) (u : K)
    (hu : ∀ j ≤ n, u + (4 * j + 1 : ℕ) ≠ 0) :
    R_rat n u = ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
      (c_coeff n j r : K) / (u + (4 * j + 1 : ℕ)) ^ r := by
  have heval := congrArg (Polynomial.aeval u) (numPoly_eq_pfNumPoly n)
  have hnum_eval : Polynomial.aeval u (numPoly n) =
      (u + (2 * n + 1 : ℕ)) * ∏ k ∈ Finset.Icc 1 (2 * n), (u + (2 * k : ℕ)) ^ 2 := by
    unfold numPoly
    simp [map_mul, map_add, map_prod, map_pow, Polynomial.aeval_C]
  have hpf_eval : Polynomial.aeval u (pfNumPoly n) =
      ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
        (c_coeff n j r : K) * (u + (4 * j + 1 : ℕ)) ^ (4 - r) *
          ∏ l ∈ (Finset.range (n + 1)).erase j, (u + (4 * l + 1 : ℕ)) ^ 4 := by
    unfold pfNumPoly
    simp [map_sum, map_mul, map_add, map_prod, map_pow, Polynomial.aeval_C]
  rw [hnum_eval, hpf_eval] at heval
  unfold R_rat
  rw [heval, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hr4 : r ≤ 4 := (Finset.mem_Icc.mp hr).2
  have hsplit : ∏ l ∈ Finset.range (n + 1), (u + (4 * l + 1 : ℕ)) ^ 4 =
      (u + (4 * j + 1 : ℕ)) ^ 4 *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (u + (4 * l + 1 : ℕ)) ^ 4 := by
    rw [← Finset.mul_prod_erase _ _ hj]
  rw [hsplit]
  have hprod_ne : (∏ l ∈ (Finset.range (n + 1)).erase j, (u + (4 * l + 1 : ℕ)) ^ 4) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact pow_ne_zero 4 (hu l (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))))
  have hu_ne : u + (4 * j + 1 : ℕ) ≠ 0 := hu j hjle
  have hpow4 : (u + (4 * j + 1 : ℕ)) ^ 4 = (u + (4 * j + 1 : ℕ)) ^ (4 - r) * (u + (4 * j + 1 : ℕ)) ^ r := by
    rw [← pow_add]; congr 1; omega
  rw [hpow4]
  field_simp [hprod_ne, hu_ne]

/-- **Lemma 3.1** (Eq. 3.4, `r = 1`): `∑_{j=0}^n c_{j,1} = 0`. -/
theorem lemma_3_1_sum_one (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), c_coeff n j 1 = 0 := by
  have h := congrArg (fun p : ℚ[X] => p.coeff (4 * n + 3)) (numPoly_eq_pfNumPoly n)
  have hL : (numPoly n).coeff (4 * n + 3) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_numPoly_le n) (by omega))
  have hR : (pfNumPoly n).coeff (4 * n + 3) = ∑ j ∈ Finset.range (n + 1), c_coeff n j 1 := by
    unfold pfNumPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 1]
    · have hmonic : ((Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - 1) *
          ∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).Monic := by
        refine ((Polynomial.monic_X_add_C _).pow 3).mul ?_
        exact Polynomial.monic_prod_of_monic _ _ fun l _ => (Polynomial.monic_X_add_C _).pow 4
      have hdeg : ((Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - 1) *
          ∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree = 4 * n + 3 := by
        rw [Polynomial.natDegree_mul
          (((Polynomial.monic_X_add_C _).pow 3).ne_zero)
          ((Polynomial.monic_prod_of_monic _ _ fun l _ => (Polynomial.monic_X_add_C _).pow 4).ne_zero)]
        have d1 : ((Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ 3).natDegree = 3 := by
          rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        have d2 : (∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree = 4 * n := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ => (Polynomial.monic_X_add_C _).pow 4]
          have h4 : ∀ l ∈ (Finset.range (n + 1)).erase j,
              ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree = 4 := fun l _ => by
            rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_erase_of_mem hj,
            Finset.card_range]
          simp; ring
        rw [d1, d2]; ring
      rw [mul_assoc, Polynomial.coeff_C_mul, ← hdeg, Polynomial.coeff_natDegree,
        hmonic.leadingCoeff, mul_one]
    · intro r hr hne
      simp only [Finset.mem_Icc] at hr
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have h1 : (Polynomial.C (c_coeff n j r) *
          (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r) *
          ∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree ≤
          (Polynomial.C (c_coeff n j r) *
            (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree +
          (∏ l ∈ (Finset.range (n + 1)).erase j,
            (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree :=
        Polynomial.natDegree_mul_le
      have h2 : (Polynomial.C (c_coeff n j r) *
          (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree ≤ 2 := by
        calc (Polynomial.C (c_coeff n j r) *
              (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree
            ≤ (Polynomial.C (c_coeff n j r)).natDegree +
              ((Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)) ^ (4 - r)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (4 - r) * (Polynomial.X + Polynomial.C ((4 * j + 1 : ℕ) : ℚ)).natDegree := by
              gcongr
              · simp
              · exact Polynomial.natDegree_pow_le
          _ ≤ 0 + (4 - r) * 1 := by gcongr; exact (Polynomial.natDegree_X_add_C _).le
          _ ≤ 2 := by omega
      have h3 : (∏ l ∈ (Finset.range (n + 1)).erase j,
          (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree ≤ 4 * n := by
        calc (∏ l ∈ (Finset.range (n + 1)).erase j,
              (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree
            ≤ ∑ l ∈ (Finset.range (n + 1)).erase j,
              ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ l ∈ (Finset.range (n + 1)).erase j, 4 := by
              gcongr with l _
              calc ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).natDegree
                  ≤ 4 * (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)).natDegree :=
                    Polynomial.natDegree_pow_le
                _ ≤ 4 * 1 := Nat.mul_le_mul_left 4 (Polynomial.natDegree_X_add_C _).le
                _ = 4 := by ring
          _ = 4 * n := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_range]
              simp; ring
      omega
    · intro h; exact absurd (by simp) h
  rw [hL, hR] at h
  exact h.symm

/-! ## Section 3: Linear Form Coefficients and Multipliers (Eqs. 3.7, 4.4–4.6) -/

/-- Coefficient `A_n = ∑_{j=0}^n c_{j,3}` (Eq. 3.7). -/
noncomputable def A_n (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), c_coeff n j 3

/-- Coefficient `B_n = -∑_{j=1}^n ∑_{r=1}^4 4 r c_{j,r} ∑_{m=0}^{j-1} 1/(4m+1)^{r+1}` (Eq. 3.7). -/
noncomputable def B_n (n : ℕ) : ℚ :=
  - ∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc (1 : ℕ) 4,
      (4 * (r : ℚ)) * c_coeff n j r *
        ∑ m ∈ Finset.range j, (1 : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1)

/-- Odd-prime denominator multiplier `D̃_n = ∏_{3 ≤ p ≤ n, p prime} p^{⌊log_p(4n)⌋}` (Eq. 4.4). -/
def Dtilde (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 3 n).filter Nat.Prime, p ^ Nat.log p (4 * n)

/-- 2-adic denominator exponent `e_2(n) = 8n + 4 v_2(n!) + 3 ⌊log_2 n⌋ + 6` (Eq. 4.5). -/
def e2 (n : ℕ) : ℕ :=
  8 * n + 4 * padicValNat 2 n.factorial + 3 * Nat.log 2 n + 6

/-- Global integer multiplier `M_n = 2^{e_2(n)} D̃_n^5` (Eq. 4.6). -/
def M_n (n : ℕ) : ℕ :=
  2 ^ e2 n * (Dtilde n) ^ 5

lemma Dtilde_pos (n : ℕ) : 0 < Dtilde n := by
  unfold Dtilde
  refine Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

lemma M_n_pos (n : ℕ) : 0 < M_n n := by
  unfold M_n
  exact mul_pos (pow_pos (by norm_num) _) (pow_pos (Dtilde_pos n) _)

/-! ## Section 4: Denominator Control (Lemmas 4.2, 4.3, 4.4, Proposition 4.5) -/

/-- `HasValGe p k q` means `q = 0 ∨ k ≤ padicValRat p q`, avoiding `padicValRat p 0 = 0` pitfalls
    for positive `k`. When `k ≤ 0`, it is equivalent to `k ≤ padicValRat p q`. -/
def HasValGe (p : ℕ) (k : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ k ≤ padicValRat p q

lemma HasValGe.to_le {p : ℕ} {k : ℤ} {q : ℚ} (hk : k ≤ 0) (h : HasValGe p k q) :
    k ≤ padicValRat p q := by
  rcases h with rfl | h
  · simpa using hk
  · exact h

lemma HasValGe.zero (p : ℕ) (k : ℤ) : HasValGe p k 0 := Or.inl rfl

lemma HasValGe.mono {p : ℕ} {k₁ k₂ : ℤ} {q : ℚ} (h : k₁ ≤ k₂) (hq : HasValGe p k₂ q) :
    HasValGe p k₁ q :=
  hq.imp id (le_trans h)

lemma HasValGe.neg {p : ℕ} {k : ℤ} {q : ℚ} (hq : HasValGe p k q) :
    HasValGe p k (-q) := by
  rcases hq with rfl | h
  · exact Or.inl (by simp)
  · right; rwa [padicValRat.neg]

lemma HasValGe.add {p : ℕ} [Fact p.Prime] {k : ℤ} {q₁ q₂ : ℚ}
    (h1 : HasValGe p k q₁) (h2 : HasValGe p k q₂) : HasValGe p k (q₁ + q₂) := by
  rcases h1 with rfl | h1
  · simpa using h2
  rcases h2 with rfl | h2
  · rw [add_zero]; exact Or.inr h1
  by_cases hsum : q₁ + q₂ = 0
  · exact Or.inl hsum
  · right
    exact le_trans (le_min h1 h2) (padicValRat.min_le_padicValRat_add hsum)

lemma HasValGe.sum {ι : Type*} {p : ℕ} [Fact p.Prime] {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, HasValGe p k (f i)) : HasValGe p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasValGe.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma HasValGe.mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {q₁ q₂ : ℚ}
    (h1 : HasValGe p k₁ q₁) (h2 : HasValGe p k₂ q₂) : HasValGe p (k₁ + k₂) (q₁ * q₂) := by
  rcases h1 with rfl | h1
  · exact Or.inl (by simp)
  rcases h2 with rfl | h2
  · exact Or.inl (by simp)
  by_cases hq1 : q₁ = 0
  · exact Or.inl (by simp [hq1])
  by_cases hq2 : q₂ = 0
  · exact Or.inl (by simp [hq2])
  right
  rw [padicValRat.mul hq1 hq2]
  exact add_le_add h1 h2

lemma HasValGe.pow {p : ℕ} [Fact p.Prime] {k : ℤ} {q : ℚ} (hq : HasValGe p k q) (m : ℕ) :
    HasValGe p (m * k) (q ^ m) := by
  induction m with
  | zero =>
    right; simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hq

lemma HasValGe.intCast {p : ℕ} [Fact p.Prime] (z : ℤ) : HasValGe p 0 (z : ℚ) := by
  by_cases hz : z = 0
  · exact Or.inl (by simp [hz])
  · right
    rw [padicValRat.of_int]
    exact Nat.cast_nonneg _

lemma HasValGe.natCast {p : ℕ} [Fact p.Prime] (m : ℕ) : HasValGe p 0 (m : ℚ) := by
  simpa using HasValGe.intCast (p := p) (m : ℤ)

lemma HasValGe.inv_natCast {p : ℕ} [Fact p.Prime] (m : ℕ) :
    HasValGe p (-(padicValNat p m : ℤ)) ((m : ℚ)⁻¹) := by
  right
  rw [padicValRat.inv, padicValRat.of_nat]

lemma HasValGe.inv_intCast_of_not_dvd {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : ¬ ((p : ℤ) ∣ z)) :
    HasValGe p 0 ((z : ℚ)⁻¹) := by
  right
  rw [padicValRat.inv, padicValRat.of_int]
  have h0 : padicValInt p z = 0 := by
    unfold padicValInt
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    exact hz (Int.natCast_dvd.mpr hdvd)
  simp [h0]

lemma HasValGe.inv_four_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HasValGe p 0 ((4 : ℚ)⁻¹) := by
  have hndvd : ¬ ((p : ℤ) ∣ 4) := by
    intro hdvd
    have hnat : p ∣ 4 := Int.natCast_dvd_natCast.mp hdvd
    have hprime : p.Prime := Fact.out
    have : p ∣ 2 * 2 := hnat
    rcases hprime.dvd_mul.mp this with h | h <;>
      exact hp2 (Nat.dvd_prime Nat.prime_two |>.mp h |>.resolve_left hprime.ne_one)
  simpa using HasValGe.inv_intCast_of_not_dvd (p := p) hndvd

/-- Slope valuation predicate for formal power series:
    `∀ k, HasValGe p (c - k * E) (coeff k f)`. -/
def SeriesHasSlopeVal (p : ℕ) (c E : ℤ) (f : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, HasValGe p (c - (k : ℤ) * E) (PowerSeries.coeff k f)

lemma SeriesHasSlopeVal.mono {p : ℕ} {c₁ c₂ E : ℤ} {f : PowerSeries ℚ}
    (hc : c₁ ≤ c₂) (hf : SeriesHasSlopeVal p c₂ E f) : SeriesHasSlopeVal p c₁ E f :=
  fun k => (hf k).mono (by linarith)

lemma SeriesHasSlopeVal.mul {p : ℕ} [Fact p.Prime] {c₁ c₂ E : ℤ} {f g : PowerSeries ℚ}
    (hf : SeriesHasSlopeVal p c₁ E f) (hg : SeriesHasSlopeVal p c₂ E g) :
    SeriesHasSlopeVal p (c₁ + c₂) E (f * g) := by
  intro k
  rw [PowerSeries.coeff_mul]
  refine HasValGe.sum _ _ fun ij hij => ?_
  have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  have h := (hf ij.1).mul (hg ij.2)
  refine h.mono ?_
  have hcast : (ij.1 : ℤ) + (ij.2 : ℤ) = (k : ℤ) := by exact_mod_cast hsum
  rw [← hcast]; ring_nf; rfl

lemma SeriesHasSlopeVal.pow {p : ℕ} [Fact p.Prime] {c E : ℤ} {f : PowerSeries ℚ}
    (hf : SeriesHasSlopeVal p c E f) (m : ℕ) :
    SeriesHasSlopeVal p (m * c) E (f ^ m) := by
  induction m with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, PowerSeries.coeff_one, ↓reduceIte]
      exact HasValGe.natCast 1
    | succ k =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      exact HasValGe.zero _ _
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

lemma SeriesHasSlopeVal.prod {ι : Type*} {p : ℕ} [Fact p.Prime] {E : ℤ}
    (s : Finset ι) (c : ι → ℤ) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, SeriesHasSlopeVal p (c i) E (f i)) :
    SeriesHasSlopeVal p (∑ i ∈ s, c i) E (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero =>
      simp only [Finset.sum_empty, Finset.prod_empty, Nat.cast_zero, zero_mul, sub_zero,
        PowerSeries.coeff_one, ↓reduceIte]
      exact HasValGe.natCast 1
    | succ k =>
      simp only [Finset.prod_empty, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      exact HasValGe.zero _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma SeriesHasSlopeVal.negXSeries {p : ℕ} [Fact p.Prime] {c E : ℤ} {f : PowerSeries ℚ}
    (hf : SeriesHasSlopeVal p c E f) : SeriesHasSlopeVal p c E (negXSeries f) := by
  intro k
  rw [coeff_negXSeries]
  simpa using (HasValGe.intCast (p := p) ((-1 : ℤ) ^ k)).mul (hf k)

lemma SeriesHasSlopeVal.C {p : ℕ} {c E : ℤ} {a : ℚ} (ha : HasValGe p c a) :
    SeriesHasSlopeVal p c E (PowerSeries.C a) := by
  intro k
  cases k with
  | zero => simpa using ha
  | succ k => simp [PowerSeries.coeff_C, HasValGe.zero]

lemma SeriesHasSlopeVal.C_add_C_mul_X {p : ℕ} [Fact p.Prime] {E : ℤ} {a b : ℚ}
    (ha : HasValGe p 0 a) (hb : HasValGe p (-E) b) :
    SeriesHasSlopeVal p 0 E (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) := by
  intro k
  cases k with
  | zero =>
    simpa [PowerSeries.coeff_zero_X_mul] using ha
  | succ k' =>
    cases k' with
    | zero =>
      simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_one, Nat.cast_one, one_mul, zero_sub]
      exact hb
    | succ m =>
      simp [PowerSeries.coeff_X, HasValGe.zero]

/-- Double-zero derivative identity used in Lemma 4.2:
    At `u₀ = -4(j - m)` (for `1 ≤ j ≤ n` and `0 ≤ m < j`),
    `∑_{l=0}^n ∑_{r=1}^4 r c_{l,r} / (u₀ + 4l + 1)^{r+1} = 0`. -/
lemma double_zero_deriv_identity {n j m : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hm : m < j) :
    ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc (1 : ℕ) 4,
      (r : ℚ) * c_coeff n l r / ((-((4 * (j - m) : ℕ) : ℚ) + ((4 * l + 1 : ℕ) : ℚ)) ^ (r + 1)) = 0 := by
  set u₀ : ℚ := -((4 * (j - m) : ℕ) : ℚ)
  -- (1) Every denominator factor u₀ + (4l + 1) is nonzero (it is an odd integer!)
  have hu_ne : ∀ l : ℕ, u₀ + ((4 * l + 1 : ℕ) : ℚ) ≠ 0 := by
    intro l heq
    have hint : ((4 * (l : ℤ) + 1) - (4 * ((j - m : ℕ) : ℤ))) = 0 := by
      have : (((4 * (l : ℤ) + 1) - (4 * ((j - m : ℕ) : ℤ)) : ℤ) : ℚ) = 0 := by
        have hu0 : u₀ = -((4 * (j - m) : ℕ) : ℚ) := rfl
        rw [hu0] at heq; push_cast at heq ⊢; linarith
      exact_mod_cast this
    omega
  have hden_ne : (denPoly n).eval u₀ ≠ 0 := by
    unfold denPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero 4 (hu_ne l)
  -- (2) (X - C u₀)^2 divides numPoly n, so numPoly(u₀) = 0 and numPoly'(u₀) = 0
  have hdvd2 : (Polynomial.X - Polynomial.C u₀) ^ 2 ∣ numPoly n := by
    unfold numPoly
    refine dvd_mul_of_dvd_right ?_ _
    have hkmem : 2 * (j - m) ∈ Finset.Icc 1 (2 * n) := by
      simp only [Finset.mem_Icc]; omega
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hkmem)
    have heq : Polynomial.X - Polynomial.C u₀ = Polynomial.X + Polynomial.C ((2 * (2 * (j - m)) : ℕ) : ℚ) := by
      simp only [u₀, map_neg, sub_neg_eq_add]
      congr 2; push_cast; ring
    rw [heq]
  have hnum0 : (numPoly n).eval u₀ = 0 := by
    rcases hdvd2 with ⟨q, hq⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by norm_num), zero_mul]
  have hnum'0 : (Polynomial.derivative (numPoly n)).eval u₀ = 0 := by
    rcases hdvd2 with ⟨q, hq⟩
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp
  -- (3) Differentiate numPoly n = pfNumPoly n
  have hpf0 : (pfNumPoly n).eval u₀ = 0 := by rw [← numPoly_eq_pfNumPoly, hnum0]
  have hpf'0 : (Polynomial.derivative (pfNumPoly n)).eval u₀ = 0 := by
    rw [← numPoly_eq_pfNumPoly, hnum'0]
  -- (4) For each (l, r), compute P'_{l,r}(u₀)/D(u₀) - (D'(u₀)/D(u₀)) * P_{l,r}(u₀)/D(u₀)
  have hterm : ∀ l ∈ Finset.range (n + 1), ∀ r ∈ Finset.Icc (1 : ℕ) 4,
      let P : ℚ[X] := (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ (4 - r) *
        ∏ i ∈ (Finset.range (n + 1)).erase l, (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) ^ 4
      ((Polynomial.derivative P).eval u₀ / (denPoly n).eval u₀ -
        ((Polynomial.derivative (denPoly n)).eval u₀ / (denPoly n).eval u₀) *
          (P.eval u₀ / (denPoly n).eval u₀)) =
      -(r : ℚ) / (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r + 1) := by
    intro l hl r hr
    dsimp only
    set P : ℚ[X] := (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ (4 - r) *
      ∏ i ∈ (Finset.range (n + 1)).erase l, (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) ^ 4
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr4 : r ≤ 4 := (Finset.mem_Icc.mp hr).2
    have hPD : P * (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ r = denPoly n := by
      unfold denPoly
      rw [← Finset.mul_prod_erase _ _ hl]
      have hpow : (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ (4 - r) *
          (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ r =
          (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4 := by
        rw [← pow_add]; congr 1; omega
      calc P * (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ r
          = ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ (4 - r) *
              (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ r) *
              ∏ i ∈ (Finset.range (n + 1)).erase l,
                (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) ^ 4 := by
            simp only [P]; ring
        _ = _ := by rw [hpow]
    have hPD_eval : P.eval u₀ * (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ r = (denPoly n).eval u₀ := by
      have h := congrArg (Polynomial.eval u₀) hPD
      simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C] using h
    have hPD'_eval : (Polynomial.derivative P).eval u₀ * (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ r +
        P.eval u₀ * ((r : ℚ) * (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r - 1)) =
        (Polynomial.derivative (denPoly n)).eval u₀ := by
      have h := congrArg (fun p => (Polynomial.derivative p).eval u₀) hPD
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at h
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C] using h
    have hne : u₀ + ((4 * l + 1 : ℕ) : ℚ) ≠ 0 := hu_ne l
    have hpow_r : (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ r =
        (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r - 1) * (u₀ + ((4 * l + 1 : ℕ) : ℚ)) := by
      rw [← pow_succ]; congr 1; omega
    have hpow_r1 : (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r + 1) =
        (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ r * (u₀ + ((4 * l + 1 : ℕ) : ℚ)) := pow_succ _ _
    have hPeval : P.eval u₀ = (denPoly n).eval u₀ / (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ r := by
      rw [eq_div_iff (pow_ne_zero r hne)]; exact hPD_eval
    have hP'eval : (Polynomial.derivative P).eval u₀ =
        ((Polynomial.derivative (denPoly n)).eval u₀ -
          P.eval u₀ * ((r : ℚ) * (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r - 1))) /
        (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ r := by
      rw [eq_div_iff (pow_ne_zero r hne)]; linarith
    rw [hP'eval, hPeval, hpow_r1, hpow_r]
    field_simp [hden_ne, hne]
    ring
  -- (5) Sum over l and r with weights c_coeff n l r
  have hsum_zero : ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc (1 : ℕ) 4,
      c_coeff n l r * (-(r : ℚ) / (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r + 1)) = 0 := by
    have hrew : ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc (1 : ℕ) 4,
        c_coeff n l r * (-(r : ℚ) / (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r + 1)) =
        (Polynomial.derivative (pfNumPoly n)).eval u₀ / (denPoly n).eval u₀ -
          ((Polynomial.derivative (denPoly n)).eval u₀ / (denPoly n).eval u₀) *
            ((pfNumPoly n).eval u₀ / (denPoly n).eval u₀) := by
      have h1 : (pfNumPoly n).eval u₀ =
          ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
            c_coeff n l r * ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ (4 - r) *
              ∏ i ∈ (Finset.range (n + 1)).erase l,
                (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) ^ 4).eval u₀ := by
        unfold pfNumPoly
        simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
      have h2 : (Polynomial.derivative (pfNumPoly n)).eval u₀ =
          ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
            c_coeff n l r * (Polynomial.derivative
              ((Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ (4 - r) *
                ∏ i ∈ (Finset.range (n + 1)).erase l,
                  (Polynomial.X + Polynomial.C ((4 * i + 1 : ℕ) : ℚ)) ^ 4)).eval u₀ := by
        unfold pfNumPoly
        simp only [map_sum, Polynomial.eval_finset_sum, mul_assoc, Polynomial.derivative_C_mul,
          Polynomial.eval_mul, Polynomial.eval_C]
      rw [h1, h2, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← hterm l hl r hr]
      ring
    rw [hrew, hpf0, hpf'0]
    simp
  have hneg : -(∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc (1 : ℕ) 4,
      (r : ℚ) * c_coeff n l r / (u₀ + ((4 * l + 1 : ℕ) : ℚ)) ^ (r + 1)) = 0 := by
    rw [← hsum_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  exact neg_eq_zero.mp hneg

/-- **Lemma 4.2** (coefficients): For odd prime `p > n`, `0 ≤ padicValRat p (c_coeff n j r)`. -/
theorem lemma_4_2_c_coeff {n j r p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : n < p) (hj : j ≤ n) :
    0 ≤ padicValRat p (c_coeff n j r) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hG : ∀ M ≤ n, SeriesHasSlopeVal p 0 0 (G_series M) := by
    intro M hM
    unfold G_series
    have hnum : SeriesHasSlopeVal p 0 0
        (∏ m ∈ Finset.Icc 1 (2 * M),
          (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X)) := by
      simpa using SeriesHasSlopeVal.prod (p := p) (E := 0) (Finset.Icc 1 (2 * M)) (fun _ => 0) _
        fun m _ => SeriesHasSlopeVal.C_add_C_mul_X (HasValGe.natCast _) (HasValGe.natCast 4)
    have hden : SeriesHasSlopeVal p 0 0 (∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ)) := by
      simpa using SeriesHasSlopeVal.prod (p := p) (E := 0) (Finset.Icc 1 M) (fun _ => 0) _
        fun a ha => by
          intro k
          rw [coeff_invSqSeries, mul_zero, sub_zero]
          have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_lt : a < p := lt_of_le_of_lt (le_trans (Finset.mem_Icc.mp ha).2 hM) hpn
          have hndvd : ¬ ((p : ℤ) ∣ (a : ℤ)) := by
            intro h
            have hnat : p ∣ a := Int.natCast_dvd_natCast.mp h
            exact absurd (Nat.le_of_dvd (by omega) hnat) (by omega)
          have hinv : HasValGe p 0 ((a : ℚ)⁻¹) := HasValGe.inv_intCast_of_not_dvd hndvd
          have hpow := hinv.pow (k + 2)
          have hc1 : HasValGe p 0 ((-1 : ℚ) ^ k * (k + 1 : ℚ)) := by
            simpa using (HasValGe.intCast (p := p) ((-1 : ℤ) ^ k)).mul (HasValGe.natCast (k + 1))
          simpa using hc1.mul hpow
    simpa using hnum.mul hden
  have hF : SeriesHasSlopeVal p 0 0 (F_series n j) := by
    unfold F_series
    have h4 : SeriesHasSlopeVal p 0 0 (PowerSeries.C ((4 : ℚ)⁻¹ ^ (4 * n))) :=
      SeriesHasSlopeVal.C (by simpa using (HasValGe.inv_four_odd hp2).pow (4 * n))
    have hlin : SeriesHasSlopeVal p 0 0
        (PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) := by
      refine SeriesHasSlopeVal.C_add_C_mul_X ?_ (HasValGe.natCast 4)
      have hz : (2 * ((n : ℚ) - 2 * (j : ℚ))) = ((2 * ((n : ℤ) - 2 * (j : ℤ)) : ℤ) : ℚ) := by
        push_cast; ring
      rw [hz]; exact HasValGe.intCast _
    have h1 := ((hG j hj).negXSeries).pow 2
    have h2 := (hG (n - j) (Nat.sub_le n j)).pow 2
    simpa using ((h4.mul hlin).mul h1).mul h2
  unfold c_coeff
  split_ifs with hr
  · have h := ((HasValGe.inv_four_odd hp2).pow (4 - r)).mul (hF (4 - r))
    exact (by simpa using h : HasValGe p 0 _).to_le le_rfl
  · simp

/-- **Lemma 4.2** (`A_n`): For odd prime `p > n`, `0 ≤ padicValRat p (A_n n)`. -/
theorem lemma_4_2_A {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : n < p) :
    0 ≤ padicValRat p (A_n n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine (HasValGe.sum (p := p) (k := 0) (Finset.range (n + 1)) _ fun j hj => ?_).to_le le_rfl
  exact Or.inr (lemma_4_2_c_coeff hp hp2 hpn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- **Lemma 4.2** (`B_n`): For odd prime `p > n`, `0 ≤ padicValRat p (B_n n)` via double-zero cancellation. -/
theorem lemma_4_2_B {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : n < p) :
    0 ≤ padicValRat p (B_n n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hB' : B_n n = (4 : ℚ) * ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range j,
      (- ∑ r ∈ Finset.Icc (1 : ℕ) 4, (r : ℚ) * c_coeff n j r / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1)) := by
    unfold B_n
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hswap : (∑ r ∈ Finset.Icc (1 : ℕ) 4, (4 * (r : ℚ)) * c_coeff n j r *
        ∑ m ∈ Finset.range j, (1 : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1)) =
        ∑ m ∈ Finset.range j, ∑ r ∈ Finset.Icc (1 : ℕ) 4,
          (4 * (r : ℚ)) * c_coeff n j r * ((1 : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hB']
  have hsum : HasValGe p 0 (∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range j,
      (- ∑ r ∈ Finset.Icc (1 : ℕ) 4, (r : ℚ) * c_coeff n j r / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1))) := by
    refine HasValGe.sum _ _ fun j hj => HasValGe.sum _ _ fun m hm => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hmj : m < j := Finset.mem_range.mp hm
    by_cases hdvd : p ∣ (4 * m + 1)
    · -- Case p ∣ 4m + 1: use double_zero_deriv_identity to rewrite T_{j,m}
      have hdz := double_zero_deriv_identity hj1 hjn hmj
      have hjmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)
      rw [← Finset.add_sum_erase _ _ hjmem] at hdz
      have hj_term : ∑ r ∈ Finset.Icc (1 : ℕ) 4,
          (r : ℚ) * c_coeff n j r / ((-((4 * (j - m) : ℕ) : ℚ) + ((4 * j + 1 : ℕ) : ℚ)) ^ (r + 1)) =
          ∑ r ∈ Finset.Icc (1 : ℕ) 4, (r : ℚ) * c_coeff n j r / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have harg : -((4 * (j - m) : ℕ) : ℚ) + ((4 * j + 1 : ℕ) : ℚ) = ((4 * m + 1 : ℕ) : ℚ) := by
          have hsub : ((j - m : ℕ) : ℚ) = (j : ℚ) - (m : ℚ) := Nat.cast_sub (by omega)
          push_cast [hsub]; ring
        rw [harg]
      rw [hj_term] at hdz
      have hT_eq : (- ∑ r ∈ Finset.Icc (1 : ℕ) 4, (r : ℚ) * c_coeff n j r / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1)) =
          ∑ l ∈ (Finset.range (n + 1)).erase j, ∑ r ∈ Finset.Icc (1 : ℕ) 4,
            (r : ℚ) * c_coeff n l r / ((-((4 * (j - m) : ℕ) : ℚ) + ((4 * l + 1 : ℕ) : ℚ)) ^ (r + 1)) := by
        linarith
      rw [hT_eq]
      refine HasValGe.sum _ _ fun l hl => HasValGe.sum _ _ fun r _ => ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
      set d : ℤ := 4 * ((l : ℤ) - (j : ℤ)) + (4 * (m : ℤ) + 1)
      have hd_cast : -((4 * (j - m) : ℕ) : ℚ) + ((4 * l + 1 : ℕ) : ℚ) = (d : ℚ) := by
        have hsub : ((j - m : ℕ) : ℚ) = (j : ℚ) - (m : ℚ) := Nat.cast_sub (by omega)
        simp only [d]; push_cast [hsub]; ring
      rw [hd_cast, div_eq_mul_inv, ← inv_pow]
      have hndvd_d : ¬ ((p : ℤ) ∣ d) := by
        intro hpd
        have hp4m : (p : ℤ) ∣ (4 * (m : ℤ) + 1) := by exact_mod_cast hdvd
        have hp4lj : (p : ℤ) ∣ 4 * ((l : ℤ) - (j : ℤ)) := by
          have : 4 * ((l : ℤ) - (j : ℤ)) = d - (4 * (m : ℤ) + 1) := by simp [d]
          rw [this]; exact dvd_sub hpd hp4m
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_int.dvd_or_dvd hp4lj with h4 | hlj_dvd
        · have hnat : p ∣ 4 := Int.natCast_dvd_natCast.mp h4
          rcases hp.dvd_mul.mp (show p ∣ 2 * 2 from hnat) with h | h <;>
            exact hp2 (Nat.dvd_prime Nat.prime_two |>.mp h |>.resolve_left hp.ne_one)
        · have habs : p ∣ ((l : ℤ) - (j : ℤ)).natAbs := Int.natCast_dvd.mp hlj_dvd
          have hpos : 0 < ((l : ℤ) - (j : ℤ)).natAbs := by omega
          have hle : ((l : ℤ) - (j : ℤ)).natAbs ≤ n := by omega
          exact absurd (Nat.le_of_dvd hpos habs) (by omega)
      have h1 := HasValGe.natCast (p := p) r
      have h2 : HasValGe p 0 (c_coeff n l r) := Or.inr (lemma_4_2_c_coeff hp hp2 hpn hln)
      have h3 := (HasValGe.inv_intCast_of_not_dvd (p := p) hndvd_d).pow (r + 1)
      simpa using (h1.mul h2).mul h3
    · -- Case ¬ (p ∣ 4m + 1): direct bound
      refine (HasValGe.sum _ _ fun r _ => ?_).neg
      rw [div_eq_mul_inv, ← inv_pow]
      have hndvd : ¬ ((p : ℤ) ∣ ((4 * m + 1 : ℕ) : ℤ)) := by
        intro h; exact hdvd (Int.natCast_dvd_natCast.mp h)
      have h1 := HasValGe.natCast (p := p) r
      have h2 : HasValGe p 0 (c_coeff n j r) := Or.inr (lemma_4_2_c_coeff hp hp2 hpn hjn)
      have h3 : HasValGe p 0 (((4 * m + 1 : ℕ) : ℚ)⁻¹ ^ (r + 1)) := by
        simpa using (HasValGe.inv_intCast_of_not_dvd (p := p) hndvd).pow (r + 1)
      simpa using (h1.mul h2).mul h3
  exact (by simpa using (HasValGe.natCast (p := p) 4).mul hsum : HasValGe p 0 _).to_le le_rfl

/-- Combinatorial identity for the constant prefactor in Lemma 4.3:
    `(∏_{m=1}^{2M} (2m - 1)) / (M!)^2 = 4^{-M} * (4M).choose (2M) * (2M).choose M`. -/
private lemma prod_Icc_eq_factorial (M : ℕ) :
    ∏ a ∈ Finset.Icc 1 M, (a : ℚ) = (M.factorial : ℚ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]
    push_cast; ring

lemma prod_odd_div_factorial_sq (M : ℕ) :
    (∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) / ((M.factorial : ℚ) ^ 2) =
      (4 : ℚ)⁻¹ ^ M * ((Nat.choose (4 * M) (2 * M) : ℕ) : ℚ) * ((Nat.choose (2 * M) M : ℕ) : ℚ) := by
  have hdouble : (∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) *
      ((4 : ℚ) ^ M * ((2 * M).factorial : ℚ)) = ((4 * M).factorial : ℚ) := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hsplit : Finset.Icc 1 (2 * (M + 1)) =
          Finset.Icc 1 (2 * M) ∪ {2 * M + 1, 2 * M + 2} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Icc 1 (2 * M)) {2 * M + 1, 2 * M + 2} := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2; omega
      rw [hsplit, Finset.prod_union hdisj]
      have hpair : ∏ m ∈ ({2 * M + 1, 2 * M + 2} : Finset ℕ), ((2 * m - 1 : ℕ) : ℚ) =
          ((4 * M + 1 : ℕ) : ℚ) * ((4 * M + 3 : ℕ) : ℚ) := by
        rw [Finset.prod_pair (by omega)]
        congr 1 <;> congr 1 <;> omega
      rw [hpair]
      have hfac2 : ((2 * (M + 1)).factorial : ℚ) =
          ((2 * M + 2 : ℕ) : ℚ) * ((2 * M + 1 : ℕ) : ℚ) * ((2 * M).factorial : ℚ) := by
        have : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hfac4 : ((4 * (M + 1)).factorial : ℚ) =
          ((4 * M + 4 : ℕ) : ℚ) * ((4 * M + 3 : ℕ) : ℚ) * ((4 * M + 2 : ℕ) : ℚ) *
            ((4 * M + 1 : ℕ) : ℚ) * ((4 * M).factorial : ℚ) := by
        have : 4 * (M + 1) = (((4 * M + 1) + 1) + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hfac2, hfac4, pow_succ]
      calc (∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) *
            (((4 * M + 1 : ℕ) : ℚ) * ((4 * M + 3 : ℕ) : ℚ)) *
            ((4 : ℚ) ^ M * 4 * (((2 * M + 2 : ℕ) : ℚ) * ((2 * M + 1 : ℕ) : ℚ) * ((2 * M).factorial : ℚ)))
          = ((∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) *
              ((4 : ℚ) ^ M * ((2 * M).factorial : ℚ))) *
            (4 * ((4 * M + 1 : ℕ) : ℚ) * ((4 * M + 3 : ℕ) : ℚ) *
              ((2 * M + 2 : ℕ) : ℚ) * ((2 * M + 1 : ℕ) : ℚ)) := by ring
        _ = ((4 * M).factorial : ℚ) *
            (4 * ((4 * M + 1 : ℕ) : ℚ) * ((4 * M + 3 : ℕ) : ℚ) *
              ((2 * M + 2 : ℕ) : ℚ) * ((2 * M + 1 : ℕ) : ℚ)) := by rw [ih]
        _ = _ := by push_cast; ring
  have hchoose1 : ((Nat.choose (4 * M) (2 * M) : ℕ) : ℚ) *
      (((2 * M).factorial : ℚ) * ((2 * M).factorial : ℚ)) = ((4 * M).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * M ≤ 4 * M by omega)
    have hsub : 4 * M - 2 * M = 2 * M := by omega
    rw [hsub] at h
    have hq : ((Nat.choose (4 * M) (2 * M) : ℕ) : ℚ) * ((2 * M).factorial : ℚ) *
        ((2 * M).factorial : ℚ) = ((4 * M).factorial : ℚ) := by exact_mod_cast h
    linarith
  have hchoose2 : ((Nat.choose (2 * M) M : ℕ) : ℚ) *
      ((M.factorial : ℚ) * (M.factorial : ℚ)) = ((2 * M).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
    have hsub : 2 * M - M = M := by omega
    rw [hsub] at h
    have hq : ((Nat.choose (2 * M) M : ℕ) : ℚ) * (M.factorial : ℚ) *
        (M.factorial : ℚ) = ((2 * M).factorial : ℚ) := by exact_mod_cast h
    linarith
  have hMne : (M.factorial : ℚ) ≠ 0 := by positivity
  have h2Mne : ((2 * M).factorial : ℚ) ≠ 0 := by positivity
  have h4ne : (4 : ℚ) ^ M ≠ 0 := by positivity
  rw [div_eq_iff (pow_ne_zero 2 hMne)]
  have hgoal : (∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) * ((4 : ℚ) ^ M * ((2 * M).factorial : ℚ)) =
      ((4 : ℚ)⁻¹ ^ M * ((Nat.choose (4 * M) (2 * M) : ℕ) : ℚ) * ((Nat.choose (2 * M) M : ℕ) : ℚ) *
        (M.factorial : ℚ) ^ 2) * ((4 : ℚ) ^ M * ((2 * M).factorial : ℚ)) := by
    rw [hdouble]
    have h4cancel : (4 : ℚ)⁻¹ ^ M * (4 : ℚ) ^ M = 1 := by rw [← mul_pow]; norm_num
    calc ((4 * M).factorial : ℚ)
        = ((Nat.choose (4 * M) (2 * M) : ℕ) : ℚ) *
            (((2 * M).factorial : ℚ) * ((2 * M).factorial : ℚ)) := hchoose1.symm
      _ = ((Nat.choose (4 * M) (2 * M) : ℕ) : ℚ) *
            ((((Nat.choose (2 * M) M : ℕ) : ℚ) * ((M.factorial : ℚ) * (M.factorial : ℚ))) *
              ((2 * M).factorial : ℚ)) := by rw [← hchoose2]
      _ = ((4 : ℚ)⁻¹ ^ M * (4 : ℚ) ^ M) * ((Nat.choose (4 * M) (2 * M) : ℕ) : ℚ) *
            ((Nat.choose (2 * M) M : ℕ) : ℚ) * (M.factorial : ℚ) ^ 2 * ((2 * M).factorial : ℚ) := by
          rw [h4cancel]; ring
      _ = _ := by ring
  exact mul_right_cancel₀ (mul_ne_zero h4ne h2Mne) hgoal

/-- Helper: `padicValNat p k ≤ Nat.log p N` whenever `1 ≤ k ≤ N` and `p.Prime`. -/
lemma padicValNat_le_log {p k N : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    padicValNat p k ≤ Nat.log p N := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine Nat.le_log_of_pow_le hp.one_lt ?_
  exact le_trans (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) hkN

/-- **Lemma 4.3** (coefficients): For `n ≥ 1` and odd prime `3 ≤ p ≤ n`,
    `v_p(c_{j,r}) ≥ -(4 - r) ⌊log_p(4n)⌋`. -/
theorem lemma_4_3_c_coeff {n j r p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hj : j ≤ n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    -(((4 - r) * Nat.log p (4 * n) : ℕ) : ℤ) ≤ padicValRat p (c_coeff n j r) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  set E : ℤ := (Nat.log p (4 * n) : ℤ)
  have hG : ∀ M ≤ n, SeriesHasSlopeVal p 0 E (G_series M) := by
    intro M hM
    -- Rewrite G_series M = C (prefactor) * (∏ (1 + (4/(2m-1)) X)) * (∏ (C (a^2) * invSqSeries a))
    have hrew : G_series M =
        PowerSeries.C ((∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) / ((M.factorial : ℚ) ^ 2)) *
        (∏ m ∈ Finset.Icc 1 (2 * M),
          (PowerSeries.C 1 + PowerSeries.C (4 / ((2 * m - 1 : ℕ) : ℚ)) * PowerSeries.X)) *
        (∏ a ∈ Finset.Icc 1 M, (PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ))) := by
      unfold G_series
      have hnum : ∏ m ∈ Finset.Icc 1 (2 * M),
          (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X) =
          PowerSeries.C (∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) *
            ∏ m ∈ Finset.Icc 1 (2 * M),
              (PowerSeries.C 1 + PowerSeries.C (4 / ((2 * m - 1 : ℕ) : ℚ)) * PowerSeries.X) := by
        rw [map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hne : ((2 * m - 1 : ℕ) : ℚ) ≠ 0 := by
          have : 0 < 2 * m - 1 := by omega
          positivity
        rw [mul_add, ← map_mul, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hne]
      have hden : ∏ a ∈ Finset.Icc 1 M, (PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ)) =
          PowerSeries.C ((M.factorial : ℚ) ^ 2) * ∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ) := by
        rw [Finset.prod_mul_distrib, ← map_prod]
        congr 2
        rw [Finset.prod_pow]
        congr 1
        exact prod_Icc_eq_factorial M
      rw [hnum, hden]
      have hfac_ne : (M.factorial : ℚ) ^ 2 ≠ 0 := by positivity
      calc PowerSeries.C (∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) *
              (∏ m ∈ Finset.Icc 1 (2 * M),
                (PowerSeries.C 1 + PowerSeries.C (4 / ((2 * m - 1 : ℕ) : ℚ)) * PowerSeries.X)) *
              ∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ)
          = (PowerSeries.C ((∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) /
                (M.factorial : ℚ) ^ 2) * PowerSeries.C ((M.factorial : ℚ) ^ 2)) *
              (∏ m ∈ Finset.Icc 1 (2 * M),
                (PowerSeries.C 1 + PowerSeries.C (4 / ((2 * m - 1 : ℕ) : ℚ)) * PowerSeries.X)) *
              ∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ) := by
            rw [← map_mul, div_mul_cancel₀ _ hfac_ne]
        _ = _ := by ring
    rw [hrew]
    have hpref : SeriesHasSlopeVal p 0 E
        (PowerSeries.C ((∏ m ∈ Finset.Icc 1 (2 * M), ((2 * m - 1 : ℕ) : ℚ)) / ((M.factorial : ℚ) ^ 2))) := by
      rw [prod_odd_div_factorial_sq]
      refine SeriesHasSlopeVal.C ?_
      have h1 := (HasValGe.inv_four_odd (p := p) hp2).pow M
      have h2 := HasValGe.natCast (p := p) (Nat.choose (4 * M) (2 * M))
      have h3 := HasValGe.natCast (p := p) (Nat.choose (2 * M) M)
      simpa using (h1.mul h2).mul h3
    have hnum_s : SeriesHasSlopeVal p 0 E
        (∏ m ∈ Finset.Icc 1 (2 * M),
          (PowerSeries.C 1 + PowerSeries.C (4 / ((2 * m - 1 : ℕ) : ℚ)) * PowerSeries.X)) := by
      simpa using SeriesHasSlopeVal.prod (p := p) (E := E) (Finset.Icc 1 (2 * M)) (fun _ => 0) _
        fun m hm => by
          refine SeriesHasSlopeVal.C_add_C_mul_X (HasValGe.natCast 1) ?_
          rw [div_eq_mul_inv]
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm2 : m ≤ 2 * M := (Finset.mem_Icc.mp hm).2
          have hle : padicValNat p (2 * m - 1) ≤ Nat.log p (4 * n) :=
            padicValNat_le_log hp (by omega) (by omega)
          have hinv : HasValGe p (-E) (((2 * m - 1 : ℕ) : ℚ)⁻¹) :=
            (HasValGe.inv_natCast (p := p) (2 * m - 1)).mono (by
              simp only [E]; omega)
          simpa using (HasValGe.natCast (p := p) 4).mul hinv
    have hden_s : SeriesHasSlopeVal p 0 E
        (∏ a ∈ Finset.Icc 1 M, (PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ))) := by
      have hprod := SeriesHasSlopeVal.prod (p := p) (E := E) (Finset.Icc 1 M) (fun _ => 0)
        (fun a => PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ))
        fun a ha => by
          intro k
          rw [PowerSeries.coeff_C_mul, coeff_invSqSeries, zero_sub]
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have haM : a ≤ M := (Finset.mem_Icc.mp ha).2
          have hane : (a : ℚ) ≠ 0 := by positivity
          have hsimp : (a : ℚ) ^ 2 * ((-1 : ℚ) ^ k * (k + 1 : ℚ) * (a : ℚ)⁻¹ ^ (k + 2)) =
              ((-1 : ℚ) ^ k * (k + 1 : ℚ)) * ((a : ℚ)⁻¹) ^ k := by
            have h1 : (a : ℚ) ^ 2 * (a : ℚ)⁻¹ ^ 2 = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hane, one_pow]
            rw [pow_add (a : ℚ)⁻¹ k 2]
            calc (a : ℚ) ^ 2 * ((-1 : ℚ) ^ k * (k + 1 : ℚ) * ((a : ℚ)⁻¹ ^ k * (a : ℚ)⁻¹ ^ 2))
                = ((-1 : ℚ) ^ k * (k + 1 : ℚ) * (a : ℚ)⁻¹ ^ k) * ((a : ℚ) ^ 2 * (a : ℚ)⁻¹ ^ 2) := by ring
              _ = _ := by rw [h1, mul_one]
          rw [hsimp]
          have hle : padicValNat p a ≤ Nat.log p (4 * n) :=
            padicValNat_le_log hp ha1 (by omega)
          have hinv : HasValGe p (-E) ((a : ℚ)⁻¹) :=
            (HasValGe.inv_natCast (p := p) a).mono (by simp only [E]; omega)
          have hc : HasValGe p 0 ((-1 : ℚ) ^ k * (k + 1 : ℚ)) := by
            simpa using (HasValGe.intCast (p := p) ((-1 : ℤ) ^ k)).mul (HasValGe.natCast (k + 1))
          have hpow := hinv.pow k
          simpa [mul_neg] using hc.mul hpow
      simpa using hprod
    simpa using (hpref.mul hnum_s).mul hden_s
  have hF : SeriesHasSlopeVal p 0 E (F_series n j) := by
    unfold F_series
    have h4 : SeriesHasSlopeVal p 0 E (PowerSeries.C ((4 : ℚ)⁻¹ ^ (4 * n))) :=
      SeriesHasSlopeVal.C (by simpa using (HasValGe.inv_four_odd (p := p) hp2).pow (4 * n))
    have hlin : SeriesHasSlopeVal p 0 E
        (PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) := by
      refine SeriesHasSlopeVal.C_add_C_mul_X ?_ ((HasValGe.natCast (p := p) 4).mono (by simp only [E]; omega))
      have hz : (2 * ((n : ℚ) - 2 * (j : ℚ))) = ((2 * ((n : ℤ) - 2 * (j : ℤ)) : ℤ) : ℚ) := by
        push_cast; ring
      rw [hz]; exact HasValGe.intCast _
    have h1 := ((hG j hj).negXSeries).pow 2
    have h2 := (hG (n - j) (Nat.sub_le n j)).pow 2
    simpa using ((h4.mul hlin).mul h1).mul h2
  simp only [c_coeff, hr1, hr4, and_self, ↓reduceIte]
  have h := ((HasValGe.inv_four_odd (p := p) hp2).pow (4 - r)).mul (hF (4 - r))
  refine (h.mono ?_).to_le (by omega)
  simp only [E, zero_add, zero_sub, Nat.cast_mul]; ring_nf; rfl

/-- Valuation of `Dtilde n` at a prime `p`: equals `Nat.log p (4 * n)` if `3 ≤ p ≤ n`, else `0`. -/
lemma padicValNat_Dtilde_eq {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpn : p ≤ n) :
    padicValNat p (Dtilde n) = Nat.log p (4 * n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold Dtilde
  have hmem : p ∈ (Finset.Icc 3 n).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpn⟩, hp⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hne1 : p ^ Nat.log p (4 * n) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hne2 : (∏ q ∈ ((Finset.Icc 3 n).filter Nat.Prime).erase p, q ^ Nat.log q (4 * n)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      pow_ne_zero _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.ne_zero
  rw [padicValNat.mul hne1 hne2, padicValNat.prime_pow]
  have hndvd : ¬ p ∣ ∏ q ∈ ((Finset.Icc 3 n).filter Nat.Prime).erase p, q ^ Nat.log q (4 * n) := by
    intro hdvd
    rw [hp.prime.dvd_finset_prod_iff] at hdvd
    rcases hdvd with ⟨q, hq, hq_dvd⟩
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_prime : q.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hq_dvd
    exact hq_ne ((Nat.dvd_prime hq_prime).mp hpq |>.resolve_left hp.ne_one).symm
  rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

/-- **Lemma 4.3** (`A_n`): For `n ≥ 1` and odd prime `3 ≤ p ≤ n`, `0 ≤ padicValRat p (D̃_n^5 * A_n)`. -/
theorem lemma_4_3_A {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp3 : 3 ≤ p) (hpn : p ≤ n) :
    0 ≤ padicValRat p ((Dtilde n : ℚ) ^ 5 * A_n n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set E : ℤ := (Nat.log p (4 * n) : ℤ)
  have hA : HasValGe p (-5 * E) (A_n n) := by
    refine HasValGe.sum _ _ fun j hj => ?_
    have h : HasValGe p (-(((4 - 3) * Nat.log p (4 * n) : ℕ) : ℤ)) (c_coeff n j 3) :=
      Or.inr (lemma_4_3_c_coeff (r := 3) hn hp hp3 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by omega) (by omega))
    refine h.mono ?_
    simp only [E]; norm_num; omega
  have hD : HasValGe p (5 * E) ((Dtilde n : ℚ) ^ 5) := by
    have hD1 : HasValGe p E (Dtilde n : ℚ) := by
      right; rw [padicValRat.of_nat, padicValNat_Dtilde_eq hp hp3 hpn]
    simpa using hD1.pow 5
  exact (by simpa using hD.mul hA : HasValGe p 0 _).to_le le_rfl

/-- **Lemma 4.3** (`B_n`): For `n ≥ 1` and odd prime `3 ≤ p ≤ n`, `0 ≤ padicValRat p (D̃_n^5 * B_n)`. -/
theorem lemma_4_3_B {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp3 : 3 ≤ p) (hpn : p ≤ n) :
    0 ≤ padicValRat p ((Dtilde n : ℚ) ^ 5 * B_n n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set E : ℤ := (Nat.log p (4 * n) : ℤ)
  have hB : HasValGe p (-5 * E) (B_n n) := by
    unfold B_n
    refine (HasValGe.sum (p := p) _ _ fun j hj => HasValGe.sum (p := p) _ _ fun r hr => ?_).neg
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr4 : r ≤ 4 := (Finset.mem_Icc.mp hr).2
    have hc : HasValGe p (-((4 - r : ℕ) : ℤ) * E) (c_coeff n j r) := by
      have h : HasValGe p (-(((4 - r) * Nat.log p (4 * n) : ℕ) : ℤ)) (c_coeff n j r) :=
        Or.inr (lemma_4_3_c_coeff hn hp hp3 hjn hr1 hr4)
      refine h.mono ?_
      simp only [E, Nat.cast_mul]; ring_nf; rfl
    have h4r : HasValGe p 0 ((4 * r : ℕ) : ℚ) := HasValGe.natCast (4 * r)
    have hsum : HasValGe p (-((r + 1 : ℕ) : ℤ) * E)
        (∑ m ∈ Finset.range j, (1 : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1)) := by
      refine HasValGe.sum _ _ fun m hm => ?_
      have hmj : m < j := Finset.mem_range.mp hm
      rw [one_div, ← inv_pow]
      have hle : padicValNat p (4 * m + 1) ≤ Nat.log p (4 * n) :=
        padicValNat_le_log hp (by omega) (by omega)
      have hinv : HasValGe p (-E) (((4 * m + 1 : ℕ) : ℚ)⁻¹) :=
        (HasValGe.inv_natCast (p := p) (4 * m + 1)).mono (by simp only [E]; omega)
      exact (hinv.pow (r + 1)).mono (by push_cast; ring_nf; rfl)
    have hmul := (HasValGe.mul (by simpa using h4r) hc).mul hsum
    refine hmul.mono ?_
    have h4sub : ((4 - r : ℕ) : ℤ) = 4 - (r : ℤ) := Nat.cast_sub hr4
    rw [zero_add, h4sub]
    push_cast; ring_nf; rfl
  have hD : HasValGe p (5 * E) ((Dtilde n : ℚ) ^ 5) := by
    have hD1 : HasValGe p E (Dtilde n : ℚ) := by
      right; rw [padicValRat.of_nat, padicValNat_Dtilde_eq hp hp3 hpn]
    simpa using hD1.pow 5
  exact (by simpa using hD.mul hB : HasValGe p 0 _).to_le le_rfl

/-- **Lemma 4.4** (coefficients): For `n ≥ 1`, `0 ≤ j ≤ n`, `1 ≤ r ≤ 4`, `v_2(c_{j,r}) ≥ -e_2(n)`. -/
theorem lemma_4_4_c_coeff {n j r : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    -(e2 n : ℤ) ≤ padicValRat 2 (c_coeff n j r) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set L : ℤ := (Nat.log 2 n : ℤ)
  have hG : ∀ M ≤ n, SeriesHasSlopeVal 2 (-2 * (padicValNat 2 M.factorial : ℤ)) L (G_series M) := by
    intro M hM
    have hrew : G_series M =
        PowerSeries.C (((M.factorial : ℚ) ^ 2)⁻¹) *
        (∏ m ∈ Finset.Icc 1 (2 * M),
          (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X)) *
        (∏ a ∈ Finset.Icc 1 M, (PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ))) := by
      unfold G_series
      have hden : ∏ a ∈ Finset.Icc 1 M, (PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ)) =
          PowerSeries.C ((M.factorial : ℚ) ^ 2) * ∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ) := by
        rw [Finset.prod_mul_distrib, ← map_prod]
        congr 2
        rw [Finset.prod_pow]
        congr 1
        exact prod_Icc_eq_factorial M
      rw [hden]
      have hfac_ne : (M.factorial : ℚ) ^ 2 ≠ 0 := by positivity
      have h1 : PowerSeries.C (((M.factorial : ℚ) ^ 2)⁻¹) * PowerSeries.C ((M.factorial : ℚ) ^ 2) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hfac_ne, map_one]
      calc (∏ m ∈ Finset.Icc 1 (2 * M),
              (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X)) *
              ∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ)
          = (PowerSeries.C (((M.factorial : ℚ) ^ 2)⁻¹) * PowerSeries.C ((M.factorial : ℚ) ^ 2)) *
              (∏ m ∈ Finset.Icc 1 (2 * M),
                (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X)) *
              ∏ a ∈ Finset.Icc 1 M, invSqSeries (a : ℚ) := by rw [h1, one_mul]
        _ = _ := by ring
    rw [hrew]
    have hpref : SeriesHasSlopeVal 2 (-2 * (padicValNat 2 M.factorial : ℤ)) L
        (PowerSeries.C (((M.factorial : ℚ) ^ 2)⁻¹)) := by
      refine SeriesHasSlopeVal.C ?_
      rw [← inv_pow]
      have h := (HasValGe.inv_natCast (p := 2) M.factorial).pow 2
      exact h.mono (by ring_nf; rfl)
    have hnum_s : SeriesHasSlopeVal 2 0 L
        (∏ m ∈ Finset.Icc 1 (2 * M),
          (PowerSeries.C ((2 * m - 1 : ℕ) : ℚ) + PowerSeries.C 4 * PowerSeries.X)) := by
      simpa using SeriesHasSlopeVal.prod (p := 2) (E := L) (Finset.Icc 1 (2 * M)) (fun _ => 0) _
        fun m _ => SeriesHasSlopeVal.C_add_C_mul_X (HasValGe.natCast _)
          ((HasValGe.natCast 4).mono (by simp only [L]; omega))
    have hden_s : SeriesHasSlopeVal 2 0 L
        (∏ a ∈ Finset.Icc 1 M, (PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ))) := by
      have hprod := SeriesHasSlopeVal.prod (p := 2) (E := L) (Finset.Icc 1 M) (fun _ => 0)
        (fun a => PowerSeries.C ((a : ℚ) ^ 2) * invSqSeries (a : ℚ))
        fun a ha => by
          intro k
          rw [PowerSeries.coeff_C_mul, coeff_invSqSeries, zero_sub]
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have haM : a ≤ M := (Finset.mem_Icc.mp ha).2
          have hane : (a : ℚ) ≠ 0 := by positivity
          have hsimp : (a : ℚ) ^ 2 * ((-1 : ℚ) ^ k * (k + 1 : ℚ) * (a : ℚ)⁻¹ ^ (k + 2)) =
              ((-1 : ℚ) ^ k * (k + 1 : ℚ)) * ((a : ℚ)⁻¹) ^ k := by
            have h1 : (a : ℚ) ^ 2 * (a : ℚ)⁻¹ ^ 2 = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hane, one_pow]
            rw [pow_add (a : ℚ)⁻¹ k 2]
            calc (a : ℚ) ^ 2 * ((-1 : ℚ) ^ k * (k + 1 : ℚ) * ((a : ℚ)⁻¹ ^ k * (a : ℚ)⁻¹ ^ 2))
                = ((-1 : ℚ) ^ k * (k + 1 : ℚ) * (a : ℚ)⁻¹ ^ k) * ((a : ℚ) ^ 2 * (a : ℚ)⁻¹ ^ 2) := by ring
              _ = _ := by rw [h1, mul_one]
          rw [hsimp]
          have hle : padicValNat 2 a ≤ Nat.log 2 n :=
            padicValNat_le_log Nat.prime_two ha1 (by omega)
          have hinv : HasValGe 2 (-L) ((a : ℚ)⁻¹) :=
            (HasValGe.inv_natCast (p := 2) a).mono (by simp only [L]; omega)
          have hc : HasValGe 2 0 ((-1 : ℚ) ^ k * (k + 1 : ℚ)) := by
            simpa using (HasValGe.intCast (p := 2) ((-1 : ℤ) ^ k)).mul (HasValGe.natCast (k + 1))
          simpa [mul_neg] using hc.mul (hinv.pow k)
      simpa using hprod
    simpa using (hpref.mul hnum_s).mul hden_s
  -- Combine factors of F_series n j
  have hfac_le : padicValNat 2 j.factorial + padicValNat 2 (n - j).factorial ≤
      padicValNat 2 n.factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial hj
    have hne1 : Nat.choose n j ≠ 0 := (Nat.choose_pos hj).ne'
    have hne2 : j.factorial ≠ 0 := Nat.factorial_ne_zero j
    have hne3 : (n - j).factorial ≠ 0 := Nat.factorial_ne_zero (n - j)
    have hval := congrArg (padicValNat 2) hch
    rw [padicValNat.mul (mul_ne_zero hne1 hne2) hne3, padicValNat.mul hne1 hne2] at hval
    omega
  have hF : SeriesHasSlopeVal 2 (-(8 * (n : ℤ)) - 4 * (padicValNat 2 n.factorial : ℤ)) L (F_series n j) := by
    unfold F_series
    have h4 : SeriesHasSlopeVal 2 (-(8 * (n : ℤ))) L (PowerSeries.C ((4 : ℚ)⁻¹ ^ (4 * n))) := by
      refine SeriesHasSlopeVal.C ?_
      have h2inv : HasValGe 2 (-1) ((2 : ℚ)⁻¹) := by
        right; rw [padicValRat.inv, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
      have h4inv : HasValGe 2 (-2) ((4 : ℚ)⁻¹) := by
        have h := h2inv.pow 2
        rw [show ((2 : ℚ)⁻¹) ^ 2 = (4 : ℚ)⁻¹ by norm_num] at h
        exact h.mono (by norm_num)
      exact (h4inv.pow (4 * n)).mono (by push_cast; ring_nf; rfl)
    have hlin : SeriesHasSlopeVal 2 0 L
        (PowerSeries.C (2 * ((n : ℚ) - 2 * (j : ℚ))) + PowerSeries.C 4 * PowerSeries.X) := by
      refine SeriesHasSlopeVal.C_add_C_mul_X ?_ ((HasValGe.natCast 4).mono (by simp only [L]; omega))
      have hz : (2 * ((n : ℚ) - 2 * (j : ℚ))) = ((2 * ((n : ℤ) - 2 * (j : ℤ)) : ℤ) : ℚ) := by
        push_cast; ring
      rw [hz]; exact HasValGe.intCast _
    have h1 := ((hG j hj).negXSeries).pow 2
    have h2 := (hG (n - j) (Nat.sub_le n j)).pow 2
    refine (((h4.mul hlin).mul h1).mul h2).mono ?_
    have : (padicValNat 2 j.factorial : ℤ) + (padicValNat 2 (n - j).factorial : ℤ) ≤
        (padicValNat 2 n.factorial : ℤ) := by exact_mod_cast hfac_le
    push_cast; linarith
  simp only [c_coeff, hr1, hr4, and_self, ↓reduceIte]
  have h4s : HasValGe 2 (-2 * ((4 - r : ℕ) : ℤ)) ((4 : ℚ)⁻¹ ^ (4 - r)) := by
    have h2inv : HasValGe 2 (-1) ((2 : ℚ)⁻¹) := by
      right; rw [padicValRat.inv, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
    have h4inv : HasValGe 2 (-2) ((4 : ℚ)⁻¹) := by
      have h := h2inv.pow 2
      rw [show ((2 : ℚ)⁻¹) ^ 2 = (4 : ℚ)⁻¹ by norm_num] at h
      exact h.mono (by norm_num)
    exact (h4inv.pow (4 - r)).mono (by ring_nf; rfl)
  have h := h4s.mul (hF (4 - r))
  refine (h.mono ?_).to_le (by omega)
  have hs3 : (4 - r : ℕ) ≤ 3 := by omega
  have hs3z : ((4 - r : ℕ) : ℤ) ≤ 3 := by exact_mod_cast hs3
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hmul : ((4 - r : ℕ) : ℤ) * L ≤ 3 * L := mul_le_mul_of_nonneg_right hs3z hL0
  simp only [e2, L]; push_cast; linarith

/-- **Lemma 4.4** (`A_n`): For `n ≥ 1`, `0 ≤ padicValRat 2 (2^{e_2(n)} * A_n)`. -/
theorem lemma_4_4_A {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ padicValRat 2 ((2 : ℚ) ^ e2 n * A_n n) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : HasValGe 2 (-(e2 n : ℤ)) (A_n n) :=
    HasValGe.sum _ _ fun j hj =>
      Or.inr (lemma_4_4_c_coeff hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by omega) (by omega))
  have h2 : HasValGe 2 (e2 n : ℤ) ((2 : ℚ) ^ e2 n) := by
    have h2_1 : HasValGe 2 1 (2 : ℚ) := by right; rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
    simpa using h2_1.pow (e2 n)
  exact (by simpa using h2.mul hA : HasValGe 2 0 _).to_le le_rfl

/-- **Lemma 4.4** (`B_n`): For `n ≥ 1`, `0 ≤ padicValRat 2 (2^{e_2(n)} * B_n)`. -/
theorem lemma_4_4_B {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ padicValRat 2 ((2 : ℚ) ^ e2 n * B_n n) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB : HasValGe 2 (-(e2 n : ℤ)) (B_n n) := by
    unfold B_n
    refine (HasValGe.sum (p := 2) _ _ fun j hj => HasValGe.sum (p := 2) _ _ fun r hr => ?_).neg
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr4 : r ≤ 4 := (Finset.mem_Icc.mp hr).2
    have h4r : HasValGe 2 0 ((4 * r : ℕ) : ℚ) := HasValGe.natCast (4 * r)
    have hc : HasValGe 2 (-(e2 n : ℤ)) (c_coeff n j r) :=
      Or.inr (lemma_4_4_c_coeff hn hjn hr1 hr4)
    have hsum : HasValGe 2 0
        (∑ m ∈ Finset.range j, (1 : ℚ) / ((4 * m + 1 : ℕ) : ℚ) ^ (r + 1)) := by
      refine HasValGe.sum _ _ fun m _ => ?_
      rw [one_div, ← inv_pow]
      have hodd : ¬ ((2 : ℤ) ∣ ((4 * m + 1 : ℕ) : ℤ)) := by omega
      simpa using (HasValGe.inv_intCast_of_not_dvd (p := 2) hodd).pow (r + 1)
    exact ((HasValGe.mul (by simpa using h4r) hc).mul hsum).mono (by omega)
  have h2 : HasValGe 2 (e2 n : ℤ) ((2 : ℚ) ^ e2 n) := by
    have h2_1 : HasValGe 2 1 (2 : ℚ) := by right; rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
    simpa using h2_1.pow (e2 n)
  exact (by simpa using h2.mul hB : HasValGe 2 0 _).to_le le_rfl

/-- A rational number with nonnegative `p`-adic valuation at every prime `p` is an integer. -/
lemma rat_eq_int_of_forall_padicValRat_nonneg {q : ℚ}
    (hq : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) :
    (q.num : ℚ) = q := by
  have hden : q.den = 1 := by
    by_contra hne
    have hp := Nat.exists_prime_and_dvd hne
    rcases hp with ⟨p, hp, hpdvd⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hval := hq p hp
    have hq_ne : q ≠ 0 := by
      intro h0; subst h0; simp at hne
    have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq_ne
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hp_ndvd_num : ¬ (p ∣ q.num.natAbs) := by
      intro h
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpdvd)
    have hval_eq : padicValRat p q =
        (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) := by
      rw [padicValRat_def]
      rfl
    have hnum_v : padicValNat p q.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hp_ndvd_num
    have hden_pos : 0 < padicValNat p q.den :=
      Nat.pos_of_ne_zero (fun h0 =>
        hp.not_dvd_one (by
          have := (padicValNat.eq_zero_iff.mp h0).resolve_left hp.ne_one |>.resolve_left q.den_nz
          exact absurd hpdvd this))
    rw [hval_eq, hnum_v] at hval
    omega
  rw [← Rat.num_div_den q, hden]
  simp

/-- Explicit integer `a_n = M_n A_n ∈ ℤ`. -/
noncomputable def a_int (n : ℕ) : ℤ :=
  ((M_n n : ℚ) * A_n n).num

/-- Explicit integer `b_n = M_n B_n ∈ ℤ`. -/
noncomputable def b_int (n : ℕ) : ℤ :=
  ((M_n n : ℚ) * B_n n).num

/-- **Proposition 4.5** (`A_n` integrality): `(M_n : ℚ) * A_n = a_int n` for `n ≥ 1`. -/
theorem a_int_cast {n : ℕ} (hn : 1 ≤ n) :
    (a_int n : ℚ) = (M_n n : ℚ) * A_n n := by
  refine rat_eq_int_of_forall_padicValRat_nonneg fun p hp => ?_
  haveI : Fact p.Prime := ⟨hp⟩
  unfold M_n
  push_cast
  by_cases hp2 : p = 2
  · subst hp2
    rw [mul_assoc, mul_left_comm]
    exact (HasValGe.mul (HasValGe.pow (HasValGe.natCast (Dtilde n)) 5)
      (Or.inr (lemma_4_4_A hn))).to_le le_rfl
  · by_cases hpn : p ≤ n
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      rw [mul_assoc]
      exact (HasValGe.mul (HasValGe.pow (HasValGe.natCast 2) (e2 n))
        (Or.inr (lemma_4_3_A hn hp hp3 hpn))).to_le le_rfl
    · have h1 : HasValGe p 0 ((2 : ℚ) ^ e2 n * (Dtilde n : ℚ) ^ 5) := by
        simpa using ((HasValGe.natCast (p := p) 2).pow (e2 n)).mul
          ((HasValGe.natCast (p := p) (Dtilde n)).pow 5)
      exact (HasValGe.mul h1 (Or.inr (lemma_4_2_A hp hp2 (by omega)))).to_le le_rfl

/-- **Proposition 4.5** (`B_n` integrality): `(M_n : ℚ) * B_n = b_int n` for `n ≥ 1`. -/
theorem b_int_cast {n : ℕ} (hn : 1 ≤ n) :
    (b_int n : ℚ) = (M_n n : ℚ) * B_n n := by
  refine rat_eq_int_of_forall_padicValRat_nonneg fun p hp => ?_
  haveI : Fact p.Prime := ⟨hp⟩
  unfold M_n
  push_cast
  by_cases hp2 : p = 2
  · subst hp2
    rw [mul_assoc, mul_left_comm]
    exact (HasValGe.mul (HasValGe.pow (HasValGe.natCast (Dtilde n)) 5)
      (Or.inr (lemma_4_4_B hn))).to_le le_rfl
  · by_cases hpn : p ≤ n
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      rw [mul_assoc]
      exact (HasValGe.mul (HasValGe.pow (HasValGe.natCast 2) (e2 n))
        (Or.inr (lemma_4_3_B hn hp hp3 hpn))).to_le le_rfl
    · have h1 : HasValGe p 0 ((2 : ℚ) ^ e2 n * (Dtilde n : ℚ) ^ 5) := by
        simpa using ((HasValGe.natCast (p := p) 2).pow (e2 n)).mul
          ((HasValGe.natCast (p := p) (Dtilde n)).pow 5)
      exact (HasValGe.mul h1 (Or.inr (lemma_4_2_B hp hp2 (by omega)))).to_le le_rfl

/-- **Proposition 4.5** (existential form): For every `n ≥ 1`, `M_n A_n` and `M_n B_n` are integers. -/
theorem prop_4_5 {n : ℕ} (hn : 1 ≤ n) :
    ∃ a b : ℤ, (M_n n : ℚ) * A_n n = a ∧ (M_n n : ℚ) * B_n n = b :=
  ⟨a_int n, b_int n, (a_int_cast hn).symm, (b_int_cast hn).symm⟩


/-! ## Section 5: Archimedean Bounds (Lemma 4.7) & Chebyshev Helper Bound (Prop. 4.8) -/

/-- Pointwise bound on `G_M(ε)` on the circle `‖ε‖ = 1/4` (Eq. 4.8):
    `‖G_M(ε)‖ ≤ 2 (M + 1)^2 · 16^M`. -/
lemma G_rat_bound (M : ℕ) {ε : ℂ} (hε : ‖ε‖ = 1 / 4) :
    ‖G_rat M ε‖ ≤ 2 * ((M : ℝ) + 1) ^ 2 * (16 : ℝ) ^ M := by
  by_cases hM : M = 0
  · subst hM
    simp [G_rat]
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
  unfold G_rat
  rw [norm_div, norm_prod, norm_prod]
  -- Numerator bound: ∏_{m=1}^{2M} ‖2m - 1 + 4ε‖ ≤ 2^{2M} * (2M)!
  have hnum : ∏ m ∈ Finset.Icc 1 (2 * M), ‖((2 * m - 1 : ℕ) : ℂ) + 4 * ε‖ ≤
      (2 : ℝ) ^ (2 * M) * ((2 * M).factorial : ℝ) := by
    have h1 : ∏ m ∈ Finset.Icc 1 (2 * M), ‖((2 * m - 1 : ℕ) : ℂ) + 4 * ε‖ ≤
        ∏ m ∈ Finset.Icc 1 (2 * M), (2 * (m : ℝ)) := by
      gcongr with m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      calc ‖((2 * m - 1 : ℕ) : ℂ) + 4 * ε‖
          ≤ ‖((2 * m - 1 : ℕ) : ℂ)‖ + ‖(4 : ℂ) * ε‖ := norm_add_le _ _
        _ = ((2 * m - 1 : ℕ) : ℝ) + 4 * ‖ε‖ := by
            rw [Complex.norm_natCast, norm_mul, Complex.norm_ofNat]
        _ = 2 * (m : ℝ) := by
            rw [hε, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    have h2 : ∏ m ∈ Finset.Icc 1 (2 * M), (2 * (m : ℝ)) =
        (2 : ℝ) ^ (2 * M) * ((2 * M).factorial : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      have hcard : 2 * M + 1 - 1 = 2 * M := by omega
      rw [hcard]
      congr 1
      have hfac := congrArg (fun q : ℚ => (q : ℝ)) (prod_Icc_eq_factorial (2 * M))
      simpa using hfac
    exact h2 ▸ h1
  -- Denominator lower bound: ∏_{a=1}^M ‖a + ε‖ ≥ (3 / (4 * M)) * M!
  have hden_lin : (3 / (4 * (M : ℝ))) * (M.factorial : ℝ) ≤
      ∏ a ∈ Finset.Icc 1 M, ‖(a : ℂ) + ε‖ := by
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have h1 : (3 / 4 : ℝ) ≤ ‖((1 : ℕ) : ℂ) + ε‖ := by
      have htri : ‖((1 : ℕ) : ℂ)‖ ≤ ‖((1 : ℕ) : ℂ) + ε‖ + ‖ε‖ := by
        calc ‖((1 : ℕ) : ℂ)‖ = ‖(((1 : ℕ) : ℂ) + ε) - ε‖ := by ring_nf
          _ ≤ ‖((1 : ℕ) : ℂ) + ε‖ + ‖ε‖ := norm_sub_le _ _
      simp only [Nat.cast_one, norm_one, hε] at htri
      linarith
    have hrest : ((M - 1).factorial : ℝ) ≤ ∏ a ∈ Finset.Icc 2 M, ‖(a : ℂ) + ε‖ := by
      have hfac_eq : ((M - 1).factorial : ℝ) = ∏ a ∈ Finset.Icc 2 M, ((a - 1 : ℕ) : ℝ) := by
        have hbij : ∏ a ∈ Finset.Icc 2 M, ((a - 1 : ℕ) : ℝ) =
            ∏ b ∈ Finset.Icc 1 (M - 1), (b : ℝ) := by
          refine Finset.prod_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
          · intro a1 ha1 a2 ha2 h; simp only [Finset.mem_Icc] at ha1 ha2; omega
          · intro b hb; refine ⟨b + 1, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at hb ⊢ <;> omega
          · intro a _; rfl
        rw [hbij]
        have hfac := congrArg (fun q : ℚ => (q : ℝ)) (prod_Icc_eq_factorial (M - 1))
        simpa using hfac.symm
      rw [hfac_eq]
      gcongr with a ha
      have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
      have htri : ‖(a : ℂ)‖ ≤ ‖(a : ℂ) + ε‖ + ‖ε‖ := by
        calc ‖(a : ℂ)‖ = ‖((a : ℂ) + ε) - ε‖ := by ring_nf
          _ ≤ ‖(a : ℂ) + ε‖ + ‖ε‖ := norm_sub_le _ _
      rw [Complex.norm_natCast, hε] at htri
      rw [Nat.cast_sub (by omega : 1 ≤ a)]; push_cast
      linarith
    have hMfac : (M.factorial : ℝ) = (M : ℝ) * ((M - 1).factorial : ℝ) := by
      have h : M.factorial = M * (M - 1).factorial := (Nat.mul_factorial_pred hM).symm
      exact_mod_cast h
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    calc (3 / (4 * (M : ℝ))) * (M.factorial : ℝ)
        = (3 / 4 : ℝ) * ((M - 1).factorial : ℝ) := by
          rw [hMfac]; field_simp [hMpos.ne']
      _ ≤ ‖((1 : ℕ) : ℂ) + ε‖ * ∏ a ∈ Finset.Icc 2 M, ‖(a : ℂ) + ε‖ :=
          mul_le_mul h1 hrest (by positivity) (norm_nonneg _)
  have hden_sq : ((3 / (4 * (M : ℝ))) * (M.factorial : ℝ)) ^ 2 ≤
      ∏ a ∈ Finset.Icc 1 M, ‖((a : ℂ) + ε) ^ 2‖ := by
    have hprod_sq : ∏ a ∈ Finset.Icc 1 M, ‖((a : ℂ) + ε) ^ 2‖ =
        (∏ a ∈ Finset.Icc 1 M, ‖(a : ℂ) + ε‖) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ => norm_pow _ 2
    rw [hprod_sq]
    exact pow_le_pow_left₀ (by positivity) hden_lin 2
  have hden_pos : 0 < ((3 / (4 * (M : ℝ))) * (M.factorial : ℝ)) ^ 2 := by positivity
  -- Combine numerator and denominator bounds
  calc (∏ m ∈ Finset.Icc 1 (2 * M), ‖((2 * m - 1 : ℕ) : ℂ) + 4 * ε‖) /
        (∏ a ∈ Finset.Icc 1 M, ‖((a : ℂ) + ε) ^ 2‖)
      ≤ ((2 : ℝ) ^ (2 * M) * ((2 * M).factorial : ℝ)) /
        (((3 / (4 * (M : ℝ))) * (M.factorial : ℝ)) ^ 2) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_sq
    _ = (16 / 9 : ℝ) * (M : ℝ) ^ 2 * (2 : ℝ) ^ (2 * M) * ((Nat.choose (2 * M) M : ℕ) : ℝ) := by
        have hch : ((Nat.choose (2 * M) M : ℕ) : ℝ) * (M.factorial : ℝ) ^ 2 = ((2 * M).factorial : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
          rw [show 2 * M - M = M by omega] at h
          have hr : ((Nat.choose (2 * M) M : ℕ) : ℝ) * (M.factorial : ℝ) * (M.factorial : ℝ) =
              ((2 * M).factorial : ℝ) := by exact_mod_cast h
          linarith
        have hMne : (M : ℝ) ≠ 0 := by positivity
        have hFne : (M.factorial : ℝ) ≠ 0 := by positivity
        rw [← hch]
        field_simp [hMne, hFne]
        ring
    _ ≤ 2 * ((M : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * M) * (2 : ℝ) ^ (2 * M) := by
        have hch_le : ((Nat.choose (2 * M) M : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * M) := by
          have hnat : Nat.choose (2 * M) M ≤ 2 ^ (2 * M) := by
            rw [← Nat.sum_range_choose (2 * M)]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          exact_mod_cast hnat
        have h169 : (16 / 9 : ℝ) * (M : ℝ) ^ 2 ≤ 2 * ((M : ℝ) + 1) ^ 2 := by
          have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          nlinarith
        have h1 : (16 / 9 : ℝ) * (M : ℝ) ^ 2 * (2 : ℝ) ^ (2 * M) ≤
            2 * ((M : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * M) :=
          mul_le_mul_of_nonneg_right h169 (by positivity)
        exact mul_le_mul h1 hch_le (by positivity) (by positivity)
    _ = 2 * ((M : ℝ) + 1) ^ 2 * (16 : ℝ) ^ M := by
        have h16 : (2 : ℝ) ^ (2 * M) * (2 : ℝ) ^ (2 * M) = (16 : ℝ) ^ M := by
          rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, pow_mul]; norm_num
        calc 2 * ((M : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * M) * (2 : ℝ) ^ (2 * M)
            = 2 * ((M : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (2 * M) * (2 : ℝ) ^ (2 * M)) := by ring
          _ = _ := by rw [h16]

/-- Pointwise bound on `F_{n,j}(ε)` on the circle `‖ε‖ = 1/4`:
    `‖F_{n,j}(ε)‖ ≤ 16 (2n + 1) (n + 1)^8`. -/
lemma F_rat_bound {n j : ℕ} (hj : j ≤ n) {ε : ℂ} (hε : ‖ε‖ = 1 / 4) :
    ‖F_rat n j ε‖ ≤ 16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8 := by
  unfold F_rat
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
  have hlin : ‖(2 : ℂ) * ((n : ℂ) - 2 * (j : ℂ)) + 4 * ε‖ ≤ 2 * (n : ℝ) + 1 := by
    have hdiff : ‖((n : ℂ) - 2 * (j : ℂ))‖ ≤ (n : ℝ) := by
      have hreal : ((n : ℂ) - 2 * (j : ℂ)) = (((n : ℝ) - 2 * (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hjr : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
      constructor <;> linarith
    calc ‖(2 : ℂ) * ((n : ℂ) - 2 * (j : ℂ)) + 4 * ε‖
        ≤ ‖(2 : ℂ) * ((n : ℂ) - 2 * (j : ℂ))‖ + ‖(4 : ℂ) * ε‖ := norm_add_le _ _
      _ = 2 * ‖((n : ℂ) - 2 * (j : ℂ))‖ + 4 * ‖ε‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
      _ ≤ 2 * (n : ℝ) + 1 := by rw [hε]; linarith
  have hG1 : ‖G_rat j (-ε)‖ ^ 2 ≤ (2 * ((j : ℝ) + 1) ^ 2 * (16 : ℝ) ^ j) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (G_rat_bound j (by rwa [norm_neg])) 2
  have hG2 : ‖G_rat (n - j) ε‖ ^ 2 ≤ (2 * (((n - j : ℕ) : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (n - j)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (G_rat_bound (n - j) hε) 2
  have hprod : (4 : ℝ)⁻¹ ^ (4 * n) * ‖(2 : ℂ) * ((n : ℂ) - 2 * (j : ℂ)) + 4 * ε‖ *
      ‖G_rat j (-ε)‖ ^ 2 * ‖G_rat (n - j) ε‖ ^ 2 ≤
      (4 : ℝ)⁻¹ ^ (4 * n) * (2 * (n : ℝ) + 1) *
      (2 * ((j : ℝ) + 1) ^ 2 * (16 : ℝ) ^ j) ^ 2 *
      (2 * (((n - j : ℕ) : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (n - j)) ^ 2 := by
    gcongr
  refine le_trans hprod ?_
  have h16cancel : (4 : ℝ)⁻¹ ^ (4 * n) * ((16 : ℝ) ^ j) ^ 2 * ((16 : ℝ) ^ (n - j)) ^ 2 = 1 := by
    have h4 : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc ((4 : ℝ)⁻¹ ^ (4 * n)),
      ← pow_add, inv_pow]
    have hexp : 2 * (j * 2) + 2 * ((n - j) * 2) = 4 * n := by omega
    rw [hexp, inv_mul_cancel₀ (by positivity)]
  have hpoly : ((j : ℝ) + 1) * (((n - j : ℕ) : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hj
    rw [hcast]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hnj0 : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
      have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj; linarith
    nlinarith
  have hpoly4 : (((j : ℝ) + 1) * (((n - j : ℕ) : ℝ) + 1)) ^ 4 ≤ (((n : ℝ) + 1) ^ 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hpoly 4
  calc (4 : ℝ)⁻¹ ^ (4 * n) * (2 * (n : ℝ) + 1) *
        (2 * ((j : ℝ) + 1) ^ 2 * (16 : ℝ) ^ j) ^ 2 *
        (2 * (((n - j : ℕ) : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (n - j)) ^ 2
      = 16 * (2 * (n : ℝ) + 1) *
        (((j : ℝ) + 1) * (((n - j : ℕ) : ℝ) + 1)) ^ 4 *
        ((4 : ℝ)⁻¹ ^ (4 * n) * ((16 : ℝ) ^ j) ^ 2 * ((16 : ℝ) ^ (n - j)) ^ 2) := by ring
    _ = 16 * (2 * (n : ℝ) + 1) * (((j : ℝ) + 1) * (((n - j : ℕ) : ℝ) + 1)) ^ 4 := by
        rw [h16cancel, mul_one]
    _ ≤ 16 * (2 * (n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2) ^ 4 := by gcongr
    _ = 16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8 := by ring

private lemma differentiableOn_finset_prod_apply {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (t : Set ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) t) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using differentiableOn_const (1 : ℂ)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self _ _)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert h1.mul h2 using 1; ext z; simp [Finset.prod_insert ha]

/-- `G_rat M : ℂ → ℂ` is differentiable on the open unit ball `Metric.ball 0 1`. -/
lemma differentiableOn_G_rat (M : ℕ) :
    DifferentiableOn ℂ (G_rat M : ℂ → ℂ) (Metric.ball 0 1) := by
  unfold G_rat
  refine DifferentiableOn.div ?_ ?_ ?_
  · refine differentiableOn_finset_prod_apply _ _ _ fun m _ => ?_
    exact (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
  · refine differentiableOn_finset_prod_apply _ _ _ fun a _ => ?_
    exact ((differentiableOn_const _).add differentiableOn_id).pow 2
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    refine pow_ne_zero 2 fun hzero => ?_
    have hnorm : ‖(a : ℂ)‖ = ‖z‖ := by
      have : (a : ℂ) = -z := eq_neg_of_add_eq_zero_left hzero
      rw [this, norm_neg]
    rw [Complex.norm_natCast] at hnorm
    have ha1r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith

/-- `F_rat n j : ℂ → ℂ` is differentiable on the open unit ball `Metric.ball 0 1`. -/
lemma differentiableOn_F_rat (n j : ℕ) :
    DifferentiableOn ℂ (F_rat n j : ℂ → ℂ) (Metric.ball 0 1) := by
  unfold F_rat
  have h1 : DifferentiableOn ℂ (fun ε : ℂ => (4 : ℂ)⁻¹ ^ (4 * n) *
      (2 * ((n : ℂ) - 2 * (j : ℂ)) + 4 * ε)) (Metric.ball 0 1) :=
    (differentiableOn_const _).mul
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
  have h2 : DifferentiableOn ℂ (fun ε : ℂ => (G_rat j (-ε)) ^ 2) (Metric.ball 0 1) := by
    refine (DifferentiableOn.comp (differentiableOn_G_rat j) differentiableOn_id.neg ?_).pow 2
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    simpa [norm_neg] using hz
  have h3 : DifferentiableOn ℂ (fun ε : ℂ => (G_rat (n - j) ε) ^ 2) (Metric.ball 0 1) :=
    (differentiableOn_G_rat (n - j)).pow 2
  exact (h1.mul h2).mul h3

private lemma hasDerivAt_poly_eval (P : ℂ[X]) (z : ℂ) :
    HasDerivAt (fun w : ℂ => P.eval w) ((Polynomial.derivative P).eval z) z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd := hp.add hq
    rw [map_add, Polynomial.eval_add]
    convert hadd using 1
    ext w; simp [Polynomial.eval_add]
  | monomial n a =>
    have h : (fun w : ℂ => (Polynomial.monomial n a).eval w) = fun w => a * w ^ n := by
      ext w; simp [Polynomial.eval_monomial]
    rw [h, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    have hd := (hasDerivAt_pow n z).const_mul a
    convert hd using 1
    ring

private lemma contDiff_poly_eval (P : ℂ[X]) : ContDiff ℂ ⊤ (fun w : ℂ => P.eval w) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    have h : (fun w : ℂ => (Polynomial.monomial n a).eval w) = fun w => a * w ^ n := by
      ext w; simp [Polynomial.eval_monomial]
    rw [h]
    exact contDiff_const.mul (contDiff_id.pow n)

/-- For any complex polynomial `P`, `iteratedDeriv k (fun z => P.eval z) 0 = k! * P.coeff k`. -/
lemma iteratedDeriv_poly_eval_zero (P : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => P.eval z) 0 = (k.factorial : ℂ) * P.coeff k := by
  induction k generalizing P with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun z : ℂ => P.eval z) = fun z : ℂ => (Polynomial.derivative P).eval z := by
      ext z; exact (hasDerivAt_poly_eval P z).deriv
    rw [hderiv, ih (Polynomial.derivative P), Polynomial.coeff_derivative, Nat.factorial_succ]
    push_cast; ring

/-- The `s`-th formal power series coefficient of `F_series n j` equals
    `iteratedDeriv s (F_rat n j : ℂ → ℂ) 0 / s!`. -/
lemma coeff_F_series_eq_iteratedDeriv {n j : ℕ} (hj : j ≤ n) (s : ℕ) :
    ((PowerSeries.coeff s (F_series n j) : ℚ) : ℂ) =
      iteratedDeriv s (F_rat n j : ℂ → ℂ) 0 / (s.factorial : ℂ) := by
  -- Define shifted denominator Q and numerator N as complex polynomials
  set σ : ℚ[X] := Polynomial.C (-((4 * j + 1 : ℕ) : ℚ)) + Polynomial.C 4 * Polynomial.X
  set Qq : ℚ[X] := (∏ l ∈ (Finset.range (n + 1)).erase j,
      (Polynomial.X + Polynomial.C ((4 * l + 1 : ℕ) : ℚ)) ^ 4).comp σ
  set Nq : ℚ[X] := (numPoly n).comp σ
  set Qc : ℂ[X] := Qq.map (algebraMap ℚ ℂ)
  set Nc : ℂ[X] := Nq.map (algebraMap ℚ ℂ)
  -- (1) Pointwise identity on Metric.ball 0 1: F_rat n j z * Qc.eval z = Nc.eval z
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1, F_rat n j z * Qc.eval z = Nc.eval z := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hQc : Qc.eval z = (4 : ℂ) ^ (4 * n) *
        (∏ a ∈ Finset.Icc 1 j, ((a : ℂ) - z) ^ 4) *
        (∏ a ∈ Finset.Icc 1 (n - j), ((a : ℂ) + z) ^ 4) := by
      simp only [Qc, Qq, σ, erase_denPoly_comp_shift hj, Polynomial.eval_map, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X]
      simp
    have hNc : Nc.eval z = (2 * ((n : ℂ) - 2 * (j : ℂ)) + 4 * z) *
        (∏ m ∈ Finset.Icc 1 (2 * j), (((2 * m - 1 : ℕ) : ℂ) - 4 * z) ^ 2) *
        (∏ m ∈ Finset.Icc 1 (2 * (n - j)), (((2 * m - 1 : ℕ) : ℂ) + 4 * z) ^ 2) := by
      simp only [Nc, Nq, σ, numPoly_comp_shift hj, Polynomial.eval_map, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X]
      simp
    rw [hQc, hNc]
    unfold F_rat G_rat
    have hne1 : (∏ a ∈ Finset.Icc 1 j, ((a : ℂ) - z) ^ 2) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero 2 fun h0 => ?_
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      have : (a : ℂ) = z := sub_eq_zero.mp h0
      have hnorm : (a : ℝ) = ‖z‖ := by rw [← Complex.norm_natCast, this]
      linarith
    have hne2 : (∏ a ∈ Finset.Icc 1 (n - j), ((a : ℂ) + z) ^ 2) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero 2 fun h0 => ?_
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      have : (a : ℂ) = -z := eq_neg_of_add_eq_zero_left h0
      have hnorm : (a : ℝ) = ‖z‖ := by rw [← Complex.norm_natCast, this, norm_neg]
      linarith
    have h4cancel : (1 / 4 : ℂ) ^ (4 * n) * (4 : ℂ) ^ (4 * n) = 1 := by
      rw [← mul_pow]; norm_num
    have hsq1 : (∏ a ∈ Finset.Icc 1 j, ((a : ℂ) - z) ^ 4) =
        (∏ a ∈ Finset.Icc 1 j, ((a : ℂ) - z) ^ 2) ^ 2 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun a _ => by ring
    have hsq2 : (∏ a ∈ Finset.Icc 1 (n - j), ((a : ℂ) + z) ^ 4) =
        (∏ a ∈ Finset.Icc 1 (n - j), ((a : ℂ) + z) ^ 2) ^ 2 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun a _ => by ring
    have hGneg_num : (∏ m ∈ Finset.Icc 1 (2 * j), (((2 * m - 1 : ℕ) : ℂ) + 4 * -z)) ^ 2 =
        ∏ m ∈ Finset.Icc 1 (2 * j), (((2 * m - 1 : ℕ) : ℂ) - 4 * z) ^ 2 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun m _ => by ring
    have hGneg_den : (∏ a ∈ Finset.Icc 1 j, ((a : ℂ) + -z) ^ 2) =
        ∏ a ∈ Finset.Icc 1 j, ((a : ℂ) - z) ^ 2 := by
      refine Finset.prod_congr rfl fun a _ => by ring
    have hGpos_num : (∏ m ∈ Finset.Icc 1 (2 * (n - j)), (((2 * m - 1 : ℕ) : ℂ) + 4 * z)) ^ 2 =
        ∏ m ∈ Finset.Icc 1 (2 * (n - j)), (((2 * m - 1 : ℕ) : ℂ) + 4 * z) ^ 2 := by
      rw [← Finset.prod_pow]
    rw [div_pow, div_pow, hGneg_num, hGneg_den, hGpos_num, hsq1, hsq2]
    field_simp [hne1, hne2]
    calc (1 / 4 : ℂ) ^ (4 * n) * (2 * ((n : ℂ) - 2 * (j : ℂ)) + 4 * z) *
          (∏ m ∈ Finset.Icc 1 (2 * j), (((2 * m - 1 : ℕ) : ℂ) - 4 * z) ^ 2) *
          (∏ m ∈ Finset.Icc 1 (2 * (n - j)), (((2 * m - 1 : ℕ) : ℂ) + 4 * z) ^ 2) *
          (4 : ℂ) ^ (4 * n)
        = ((1 / 4 : ℂ) ^ (4 * n) * (4 : ℂ) ^ (4 * n)) *
          ((2 * ((n : ℂ) - 2 * (j : ℂ)) + 4 * z) *
          (∏ m ∈ Finset.Icc 1 (2 * j), (((2 * m - 1 : ℕ) : ℂ) - 4 * z) ^ 2) *
          (∏ m ∈ Finset.Icc 1 (2 * (n - j)), (((2 * m - 1 : ℕ) : ℂ) + 4 * z) ^ 2)) := by ring
      _ = _ := by rw [h4cancel, one_mul]
  -- (2) Compare formal power series S_F and (F_series n j).map (algebraMap ℚ ℂ)
  set S_F : PowerSeries ℂ :=
    PowerSeries.mk fun k => iteratedDeriv k (F_rat n j : ℂ → ℂ) 0 / (k.factorial : ℂ)
  have hS_mul : S_F * (Qc : PowerSeries ℂ) = (Nc : PowerSeries ℂ) := by
    ext k
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe]
    have hcontF : ContDiffAt ℂ ⊤ (F_rat n j : ℂ → ℂ) 0 :=
      ((differentiableOn_F_rat n j).contDiffOn Metric.isOpen_ball).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by simp))
    have hcontQ : ContDiffAt ℂ ⊤ (fun z : ℂ => Qc.eval z) 0 :=
      (contDiff_poly_eval Qc).contDiffAt
    have hev : (fun z : ℂ => F_rat n j z * Qc.eval z) =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Nc.eval z) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simp)) hpt
    have hderiv_eq : iteratedDeriv k (fun z : ℂ => F_rat n j z * Qc.eval z) 0 =
        iteratedDeriv k (fun z : ℂ => Nc.eval z) 0 :=
      Filter.EventuallyEq.iteratedDeriv_eq k hev
    change iteratedDeriv k ((F_rat n j : ℂ → ℂ) * (fun z : ℂ => Qc.eval z)) 0 = _ at hderiv_eq
    rw [iteratedDeriv_mul (hcontF.of_le le_top) (hcontQ.of_le le_top)] at hderiv_eq
    rw [iteratedDeriv_poly_eval_zero Nc k] at hderiv_eq
    have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsum_eq : (∑ ij ∈ Finset.antidiagonal k,
        (PowerSeries.coeff ij.1) S_F * (PowerSeries.coeff ij.2) (Qc : PowerSeries ℂ)) =
        (∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℂ) * iteratedDeriv i (F_rat n j : ℂ → ℂ) 0 *
            iteratedDeriv (k - i) (fun z : ℂ => Qc.eval z) 0)) / (k.factorial : ℂ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l =>
        (PowerSeries.coeff i) S_F * (PowerSeries.coeff l) (Qc : PowerSeries ℂ)), Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [S_F, PowerSeries.coeff_mk, Polynomial.coeff_coe]
      rw [iteratedDeriv_poly_eval_zero Qc (k - i)]
      have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) = (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      have hifac : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hkifac : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      field_simp [hkfac, hifac, hkifac]
      linear_combination -(iteratedDeriv i (F_rat n j : ℂ → ℂ) 0 * Qc.coeff (k - i)) * hch
    rw [hsum_eq, hderiv_eq, mul_div_cancel_left₀ _ hkfac]
  have hF_mul : (F_series n j).map (algebraMap ℚ ℂ) * (Qc : PowerSeries ℂ) = (Nc : PowerSeries ℂ) := by
    have hq := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (F_series_mul_shifted_den hj)
    rw [map_mul] at hq
    have hmapQ : PowerSeries.map (algebraMap ℚ ℂ) (Qq : PowerSeries ℚ) = (Qc : PowerSeries ℂ) := by
      ext k; simp [Qc]
    have hmapN : PowerSeries.map (algebraMap ℚ ℂ) (Nq : PowerSeries ℚ) = (Nc : PowerSeries ℂ) := by
      ext k; simp [Nc]
    rwa [hmapQ, hmapN] at hq
  have hQ0_ne : Qc.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hQc0 : Qc.eval 0 = (4 : ℂ) ^ (4 * n) *
        (∏ a ∈ Finset.Icc 1 j, (a : ℂ) ^ 4) *
        (∏ a ∈ Finset.Icc 1 (n - j), (a : ℂ) ^ 4) := by
      simp only [Qc, Qq, σ, erase_denPoly_comp_shift hj, Polynomial.eval_map, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X]
      simp
    rw [hQc0]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_ <;>
      exact Finset.prod_ne_zero_iff.mpr fun a ha =>
        pow_ne_zero 4 (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha).1; omega))
  have hdiff_mul : ((F_series n j).map (algebraMap ℚ ℂ) - S_F) * (Qc : PowerSeries ℂ) = 0 := by
    rw [sub_mul, hF_mul, hS_mul, sub_self]
  have hdiff_zero : ∀ k : ℕ, PowerSeries.coeff k ((F_series n j).map (algebraMap ℚ ℂ) - S_F) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hk := congrArg (PowerSeries.coeff k) hdiff_mul
      rw [map_zero, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l =>
          PowerSeries.coeff i ((F_series n j).map (algebraMap ℚ ℂ) - S_F) *
            PowerSeries.coeff l (Qc : PowerSeries ℂ)),
        Finset.sum_range_succ] at hk
      have hprev : ∑ i ∈ Finset.range k,
          PowerSeries.coeff i ((F_series n j).map (algebraMap ℚ ℂ) - S_F) *
            PowerSeries.coeff (k - i) (Qc : PowerSeries ℂ) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hprev, zero_add, Nat.sub_self, Polynomial.coeff_coe] at hk
      exact (mul_eq_zero.mp hk).resolve_right hQ0_ne
  have hs := hdiff_zero s
  rw [map_sub, sub_eq_zero] at hs
  simpa [S_F] using hs

/-- **Lemma 4.7** (Eq. 4.7): For every `n ≥ 1`, `0 ≤ j ≤ n`, `1 ≤ r ≤ 4`,
    `|(c_coeff n j r : ℝ)| ≤ 16 (2n + 1) (n + 1)^8`. -/
theorem lemma_4_7_c_coeff {n j r : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    |(c_coeff n j r : ℝ)| ≤ 16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8 := by
  set s : ℕ := 4 - r
  set M : ℝ := 16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8
  have hM0 : 0 ≤ M := by positivity
  -- Use Cauchy's integral formula on C(0, 1/4)
  have hdiff : DifferentiableOn ℂ (F_rat n j : ℂ → ℂ) (Metric.closedBall 0 (1 / 4 : ℝ)) :=
    (differentiableOn_F_rat n j).mono (Metric.closedBall_subset_ball (by norm_num))
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul (show (0 : ℝ) < 1 / 4 by norm_num) s
  simp only [sub_zero] at hcauchy
  have hbound : ‖∮ z in C(0, (1 / 4 : ℝ)), (1 / z ^ (s + 1)) • F_rat n j z‖ ≤
      2 * Real.pi * (1 / 4 : ℝ) * (M / (1 / 4 : ℝ) ^ (s + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (E := ℂ) (show (0 : ℝ) ≤ 1 / 4 by norm_num) fun z hz => ?_
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (F_rat_bound hj hz) (by positivity)
  rw [hcauchy] at hbound
  have hnorm_lhs : ‖((2 * Real.pi * Complex.I / (s.factorial : ℂ)) •
      iteratedDeriv s (F_rat n j : ℂ → ℂ) 0)‖ =
      2 * Real.pi * ‖iteratedDeriv s (F_rat n j : ℂ → ℂ) 0 / (s.factorial : ℂ)‖ := by
    rw [smul_eq_mul, div_mul_eq_mul_div, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, mul_div_assoc, ← norm_div]
  rw [hnorm_lhs] at hbound
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcoeff_bound : ‖iteratedDeriv s (F_rat n j : ℂ → ℂ) 0 / (s.factorial : ℂ)‖ ≤
      M * (4 : ℝ) ^ s := by
    have h1 : 2 * Real.pi * ‖iteratedDeriv s (F_rat n j : ℂ → ℂ) 0 / (s.factorial : ℂ)‖ ≤
        2 * Real.pi * (M * (4 : ℝ) ^ s) := by
      refine le_trans hbound ?_
      have hsimp : (1 / 4 : ℝ) * (M / (1 / 4 : ℝ) ^ (s + 1)) = M * (4 : ℝ) ^ s := by
        rw [pow_succ, one_div, inv_pow]; field_simp
      rw [mul_assoc, hsimp]
    exact le_of_mul_le_mul_left h1 hpi
  rw [← coeff_F_series_eq_iteratedDeriv hj s] at hcoeff_bound
  have hnorm_rat : ‖((PowerSeries.coeff s (F_series n j) : ℚ) : ℂ)‖ =
      |((PowerSeries.coeff s (F_series n j) : ℚ) : ℝ)| := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_rat] at hcoeff_bound
  have hc_eq : (c_coeff n j r : ℝ) = (4 : ℝ)⁻¹ ^ s * ((PowerSeries.coeff s (F_series n j) : ℚ) : ℝ) := by
    have h := lemma_4_1 n j r hr1 hr4
    have hr : (4 : ℝ) ^ s * (c_coeff n j r : ℝ) = ((PowerSeries.coeff s (F_series n j) : ℚ) : ℝ) := by
      exact_mod_cast h
    have h4ne : (4 : ℝ) ^ s ≠ 0 := by positivity
    calc (c_coeff n j r : ℝ)
        = (4 : ℝ)⁻¹ ^ s * ((4 : ℝ) ^ s * (c_coeff n j r : ℝ)) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ = _ := by rw [hr]
  rw [hc_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ s)]
  calc (4 : ℝ)⁻¹ ^ s * |((PowerSeries.coeff s (F_series n j) : ℚ) : ℝ)|
      ≤ (4 : ℝ)⁻¹ ^ s * (M * (4 : ℝ) ^ s) := mul_le_mul_of_nonneg_left hcoeff_bound (by positivity)
    _ = M * ((4 : ℝ)⁻¹ ^ s * (4 : ℝ) ^ s) := by ring
    _ = M := by rw [← mul_pow]; norm_num

/-- **Lemma 4.7** (`A_n` bound): `|(A_n n : ℝ)| ≤ 16 (2n + 1) (n + 1)^9`. -/
theorem lemma_4_7_A {n : ℕ} (hn : 1 ≤ n) :
    |(A_n n : ℝ)| ≤ 16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 9 := by
  unfold A_n
  push_cast
  calc |∑ j ∈ Finset.range (n + 1), (c_coeff n j 3 : ℝ)|
      ≤ ∑ j ∈ Finset.range (n + 1), |(c_coeff n j 3 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (n + 1), (16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8) := by
        refine Finset.sum_le_sum fun j hj =>
          lemma_4_7_c_coeff hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by omega) (by omega)
    _ = ((n : ℝ) + 1) * (16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 9 := by ring

/-- **Lemma 4.7** (`B_n` bound): `|(B_n n : ℝ)| ≤ 640 n^2 (2n + 1) (n + 1)^8`. -/
theorem lemma_4_7_B {n : ℕ} (hn : 1 ≤ n) :
    |(B_n n : ℝ)| ≤ 640 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8 := by
  set M : ℝ := 16 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8
  unfold B_n
  push_cast
  rw [abs_neg]
  calc |∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc (1 : ℕ) 4,
        (4 * (r : ℝ)) * (c_coeff n j r : ℝ) *
          ∑ m ∈ Finset.range j, (1 : ℝ) / (4 * (m : ℝ) + 1) ^ (r + 1)|
      ≤ ∑ j ∈ Finset.Icc 1 n, |∑ r ∈ Finset.Icc (1 : ℕ) 4,
          (4 * (r : ℝ)) * (c_coeff n j r : ℝ) *
            ∑ m ∈ Finset.range j, (1 : ℝ) / (4 * (m : ℝ) + 1) ^ (r + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc (1 : ℕ) 4,
          |(4 * (r : ℝ)) * (c_coeff n j r : ℝ) *
            ∑ m ∈ Finset.range j, (1 : ℝ) / (4 * (m : ℝ) + 1) ^ (r + 1)| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc (1 : ℕ) 4, (4 * (r : ℝ)) * M * (j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun r hr => ?_
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr4 : r ≤ 4 := (Finset.mem_Icc.mp hr).2
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ))]
        have hc : |(c_coeff n j r : ℝ)| ≤ M := lemma_4_7_c_coeff hn hjn hr1 hr4
        have hmsum : |∑ m ∈ Finset.range j, (1 : ℝ) / (4 * (m : ℝ) + 1) ^ (r + 1)| ≤ (j : ℝ) := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun m _ => by positivity)]
          calc ∑ m ∈ Finset.range j, (1 : ℝ) / (4 * (m : ℝ) + 1) ^ (r + 1)
              ≤ ∑ _m ∈ Finset.range j, (1 : ℝ) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have h1 : (1 : ℝ) ≤ (4 * (m : ℝ) + 1) ^ (r + 1) :=
                  one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * m + 1))
                exact div_le_one_of_le₀ h1 (by positivity)
            _ = (j : ℝ) := by simp
        exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hmsum (abs_nonneg _) (by positivity)
    _ = 40 * (∑ j ∈ Finset.Icc 1 n, (j : ℝ)) * M := by
        have h40 : ∑ r ∈ Finset.Icc (1 : ℕ) 4, (4 * (r : ℝ)) = 40 := by
          norm_num [Finset.sum_Icc_succ_top]
        have hinner : ∀ j ∈ Finset.Icc 1 n,
            ∑ r ∈ Finset.Icc (1 : ℕ) 4, (4 * (r : ℝ)) * M * (j : ℝ) = 40 * (j : ℝ) * M := by
          intro j _
          calc ∑ r ∈ Finset.Icc (1 : ℕ) 4, (4 * (r : ℝ)) * M * (j : ℝ)
              = (∑ r ∈ Finset.Icc (1 : ℕ) 4, (4 * (r : ℝ))) * (M * (j : ℝ)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            _ = 40 * (j : ℝ) * M := by rw [h40]; ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 40 * (n : ℝ) ^ 2 * M := by
        have hsum_j : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ≤ (n : ℝ) ^ 2 := by
          calc ∑ j ∈ Finset.Icc 1 n, (j : ℝ)
              ≤ ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) :=
                Finset.sum_le_sum fun j hj => Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
            _ = (n : ℝ) ^ 2 := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                have : n + 1 - 1 = n := by omega
                rw [this]; ring
        have hM0 : 0 ≤ M := by positivity
        nlinarith
    _ = 640 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8 := by
        simp only [M]; ring

/-- Tight Chebyshev helper bound for Proposition 4.8:
    For every `n ≥ 1`, `log (D̃_n) ≤ θ(n) + √(4n) log(4n)`. -/
theorem log_Dtilde_le_tight {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Dtilde n : ℝ) ≤ Chebyshev.theta (n : ℝ) + Real.sqrt (4 * (n : ℝ)) * Real.log (4 * (n : ℝ)) := by
  unfold Dtilde
  push_cast
  rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero)]
  -- Split primes 3 ≤ p ≤ n into small (p^2 ≤ 4*n) and large (4*n < p^2)
  set S := (Finset.Icc 3 n).filter Nat.Prime
  set S_small := S.filter (fun p => p * p ≤ 4 * n)
  set S_large := S.filter (fun p => ¬ (p * p ≤ 4 * n))
  have hsplit : ∑ p ∈ S, Real.log ((p : ℝ) ^ Nat.log p (4 * n)) =
      (∑ p ∈ S_large, Real.log ((p : ℝ) ^ Nat.log p (4 * n))) +
      (∑ p ∈ S_small, Real.log ((p : ℝ) ^ Nat.log p (4 * n))) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hlarge : ∑ p ∈ S_large, Real.log ((p : ℝ) ^ Nat.log p (4 * n)) ≤ Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.theta]
    have hfloor : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
    rw [hfloor]
    have hsub : S_large ⊆ (Finset.Ioc 0 n).filter Nat.Prime := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpIcc := (Finset.mem_filter.mp hpS).1
      have hpPrime := (Finset.mem_filter.mp hpS).2
      simp only [Finset.mem_Icc] at hpIcc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpIcc.2⟩, hpPrime⟩
    calc ∑ p ∈ S_large, Real.log ((p : ℝ) ^ Nat.log p (4 * n))
        ≤ ∑ p ∈ S_large, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Real.log_pow]
          have hpS := (Finset.mem_filter.mp hp).1
          have hpPrime := (Finset.mem_filter.mp hpS).2
          have hp2 : 4 * n < p ^ 2 := by
            have hnot := (Finset.mem_filter.mp hp).2
            rw [sq]; omega
          have hlog1 : Nat.log p (4 * n) ≤ 1 := by
            have hlt : Nat.log p (4 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) hp2
            omega
          have hlog1r : (Nat.log p (4 * n) : ℝ) ≤ 1 := by exact_mod_cast hlog1
          have hlogp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpPrime.one_le)
          nlinarith
      _ ≤ ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  have hsmall : ∑ p ∈ S_small, Real.log ((p : ℝ) ^ Nat.log p (4 * n)) ≤
      Real.sqrt (4 * (n : ℝ)) * Real.log (4 * (n : ℝ)) := by
    have hterm : ∀ p ∈ S_small, Real.log ((p : ℝ) ^ Nat.log p (4 * n)) ≤ Real.log (4 * (n : ℝ)) := by
      intro p hp
      have hpPrime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hpow_le : p ^ Nat.log p (4 * n) ≤ 4 * n := Nat.pow_log_le_self p (by omega)
      have hpow_le_r : ((p : ℝ) ^ Nat.log p (4 * n)) ≤ 4 * (n : ℝ) := by exact_mod_cast hpow_le
      exact Real.log_le_log (pow_pos (by exact_mod_cast hpPrime.pos) _) hpow_le_r
    have hcard : (S_small.card : ℝ) ≤ Real.sqrt (4 * (n : ℝ)) := by
      have hsub : S_small ⊆ Finset.Icc 1 (Nat.sqrt (4 * n)) := by
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hpIcc := (Finset.mem_filter.mp hpS).1
        have hp2 := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_Icc] at hpIcc ⊢
        exact ⟨by omega, Nat.le_sqrt.mpr hp2⟩
      have hcard_nat : S_small.card ≤ Nat.sqrt (4 * n) := by
        calc S_small.card ≤ (Finset.Icc 1 (Nat.sqrt (4 * n))).card := Finset.card_le_card hsub
          _ = Nat.sqrt (4 * n) := by rw [Nat.card_Icc]; omega
      have hsq_nat : (S_small.card : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
        have h1 : S_small.card * S_small.card ≤ 4 * n :=
          le_trans (Nat.mul_le_mul hcard_nat hcard_nat) (Nat.sqrt_le (4 * n))
        have h2 : (S_small.card : ℝ) * (S_small.card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast h1
        linarith
      exact Real.le_sqrt_of_sq_le hsq_nat
    calc ∑ p ∈ S_small, Real.log ((p : ℝ) ^ Nat.log p (4 * n))
        ≤ ∑ _p ∈ S_small, Real.log (4 * (n : ℝ)) := Finset.sum_le_sum hterm
      _ = (S_small.card : ℝ) * Real.log (4 * (n : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt (4 * (n : ℝ)) * Real.log (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * n)))
  linarith

/-- Chebyshev helper bound for Proposition 4.8 (in the explicit form requested):
    For every `n ≥ 1`,
    `log (D̃_n) ≤ θ(n) + (4 √(4n) + 4) log(4n)`. -/
theorem log_Dtilde_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Dtilde n : ℝ) ≤
      Chebyshev.theta (n : ℝ) + (4 * Real.sqrt (4 * (n : ℝ)) + 4) * Real.log (4 * (n : ℝ)) := by
  have h1 := log_Dtilde_le_tight hn
  have hlog0 : 0 ≤ Real.log (4 * (n : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  have hsq0 : 0 ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_nonneg _
  nlinarith

end Irrationality2adicBeta4
