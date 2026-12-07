import Mathlib.Analysis.Complex.ExponentialBounds
import Irrationality2adicBeta4.Section2Volkenborn
import Irrationality2adicBeta4.PrimeNumberTheorem
import Irrationality2adicBeta4.Section3And4Algebra
import Irrationality2adicBeta4.Section5GeneratingFunction

/-!
# Section 6: Final Wiring and Proof of Theorem 1.1

This module combines the four pillars:
1. `Section2Volkenborn` (Volkenborn integral, `W2`, `β₂(4)` limit, Lemma 2.1, Lemma 2.3)
2. `PrimeNumberTheorem` (`pnt_theta_upper`)
3. `Section3And4Algebra` (Laurent decomposition, `A_n`, `B_n`, `M_n`, `a_int`, `b_int`, bounds)
4. `Section5GeneratingFunction` (`volkPoly`, `Q_n`, `U_series`, `u_coeff`, 2-adic valuation bounds)

to prove:
- **Proposition 3.2**: `S_n n = (A_n n : ℚ_[2]) * W2 + (B_n n : ℚ_[2])`.
- **Proposition 4.8**: `max |a_n| |b_n| ≤ exp((12 log 2 + 5 + ε) n)` eventually.
- **Proposition 5.5**: Exact 2-adic valuation of `S_n n`, non-vanishing of `a_n W2 + b_n`,
  and two-sided asymptotic 2-adic norm bounds `exp(-(20 log 2 ± ε) n)`.
- **Section 6.1 & 6.2 & Theorem 1.1**: Irrationality of `W2` and `β₂(4)` and the
  2-adic irrationality measure bound `μ(β₂(4)) ≤ (20 log 2) / (8 log 2 - 5) < 25.4284`.
-/

open Filter Topology BigOperators

namespace Irrationality2adicBeta4

/-! ### Part 1: Proposition 3.2 -/

/-- The Volkenborn integral `S_n = ∫_{ℤ₂} R_n(4t) dt`. -/
noncomputable def S_n (n : ℕ) : ℚ_[2] :=
  volkenbornInt (fun t : ℤ_[2] => R_rat n (4 * (t : ℚ_[2])))

private lemma strictDiffZ2_inv_four_mul_add_one :
    StrictDiffZ2 (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹) :=
  strictDiffZ2_inv strictDiffZ2_four_mul_add_one four_mul_add_one_ne_zero

private lemma strictDiffZ2_inv_four_mul_add_one_pow (r : ℕ) :
    StrictDiffZ2 (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ r) :=
  strictDiffZ2_pow_nat strictDiffZ2_inv_four_mul_add_one r

private lemma derivZ2_inv_four_mul_add_one (x : ℤ_[2]) :
    derivZ2 (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹) x =
      -4 * (4 * (x : ℚ_[2]) + 1)⁻¹ ^ 2 := by
  have hΦ : Continuous (fun p : ℤ_[2] × ℤ_[2] =>
      -(4 : ℚ_[2]) / ((4 * (p.1 : ℚ_[2]) + 1) * (4 * (p.2 : ℚ_[2]) + 1))) := by
    refine Continuous.div continuous_const ?_ (fun p : ℤ_[2] × ℤ_[2] =>
      mul_ne_zero (four_mul_add_one_ne_zero p.1) (four_mul_add_one_ne_zero p.2))
    exact ((continuous_const.mul (continuous_coe_padicInt.comp continuous_fst)).add continuous_const).mul
      ((continuous_const.mul (continuous_coe_padicInt.comp continuous_snd)).add continuous_const)
  have hdiff : diffQuot (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹) =
      fun p : ℤ_[2] × ℤ_[2] =>
        -(4 : ℚ_[2]) / ((4 * (p.1 : ℚ_[2]) + 1) * (4 * (p.2 : ℚ_[2]) + 1)) := by
    apply strictDiffZ2_inv_four_mul_add_one.diffQuot_eq hΦ
    intro a b hab
    have ha : (4 : ℚ_[2]) * (a : ℚ_[2]) + 1 ≠ 0 := four_mul_add_one_ne_zero a
    have hb : (4 : ℚ_[2]) * (b : ℚ_[2]) + 1 ≠ 0 := four_mul_add_one_ne_zero b
    have hsub : (a : ℚ_[2]) - (b : ℚ_[2]) ≠ 0 := fun h => hab (Subtype.ext (sub_eq_zero.mp h))
    field_simp [ha, hb, hsub]
    ring
  unfold derivZ2
  rw [hdiff]
  have hx : (4 : ℚ_[2]) * (x : ℚ_[2]) + 1 ≠ 0 := four_mul_add_one_ne_zero x
  field_simp [hx]

private lemma derivZ2_inv_four_mul_add_one_pow (r : ℕ) (x : ℤ_[2]) :
    derivZ2 (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ r) x =
      -(4 * (r : ℚ_[2])) * (4 * (x : ℚ_[2]) + 1)⁻¹ ^ (r + 1) := by
  induction r with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, neg_zero, zero_mul]
    exact derivZ2_const 1 x
  | succ r ih =>
    have hfun : (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ (r + 1)) =
        (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ r * (4 * (t : ℚ_[2]) + 1)⁻¹) := by
      ext t; rw [pow_succ]
    rw [hfun, derivZ2_mul (strictDiffZ2_inv_four_mul_add_one_pow r) strictDiffZ2_inv_four_mul_add_one x,
      ih, derivZ2_inv_four_mul_add_one x]
    push_cast
    ring

private lemma four_mul_add_shift_eq (t : ℤ_[2]) (j : ℕ) :
    (4 : ℚ_[2]) * (t : ℚ_[2]) + ((4 * j + 1 : ℕ) : ℚ_[2]) =
      (4 : ℚ_[2]) * (((t + (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) + 1 := by
  push_cast
  ring

/-- **Proposition 3.2**: For all `n : ℕ`, `S_n n = (A_n n : ℚ_[2]) * W2 + (B_n n : ℚ_[2])`. -/
theorem prop_3_2 (n : ℕ) :
    S_n n = (A_n n : ℚ_[2]) * W2 + (B_n n : ℚ_[2]) := by
  unfold S_n
  have hpf : (fun t : ℤ_[2] => R_rat n (4 * (t : ℚ_[2]))) =
      fun t : ℤ_[2] => ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
        (c_coeff n j r : ℚ_[2]) * (4 * (((t + (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) + 1)⁻¹ ^ r := by
    ext t
    rw [R_rat_partial_fraction n (4 * (t : ℚ_[2]))]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [four_mul_add_shift_eq t j, div_eq_mul_inv, inv_pow]
    · intro j _
      rw [four_mul_add_shift_eq t j]
      exact four_mul_add_one_ne_zero (t + (j : ℤ_[2]))
  rw [hpf]
  have hsd_term : ∀ j r : ℕ,
      StrictDiffZ2 (fun t : ℤ_[2] =>
        (c_coeff n j r : ℚ_[2]) * (4 * (((t + (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) + 1)⁻¹ ^ r) := by
    intro j r
    exact strictDiffZ2_smul _ (strictDiffZ2_shift (strictDiffZ2_inv_four_mul_add_one_pow r) (j : ℤ_[2]))
  rw [volkenbornInt_finset_sum (Finset.range (n + 1)) _ (fun j _ =>
    strictDiffZ2_finset_sum (Finset.Icc 1 4) _ (fun r _ => hsd_term j r))]
  have hinner : ∀ j ∈ Finset.range (n + 1),
      volkenbornInt (fun t : ℤ_[2] => ∑ r ∈ Finset.Icc 1 4,
        (c_coeff n j r : ℚ_[2]) * (4 * (((t + (j : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) + 1)⁻¹ ^ r) =
      ∑ r ∈ Finset.Icc 1 4, (c_coeff n j r : ℚ_[2]) *
        (volkenbornInt (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ r) -
          (4 * (r : ℚ_[2])) * ∑ m ∈ Finset.range j,
            (1 : ℚ_[2]) / ((4 * m + 1 : ℕ) : ℚ_[2]) ^ (r + 1)) := by
    intro j _
    rw [volkenbornInt_finset_sum (Finset.Icc 1 4) _ (fun r _ => hsd_term j r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [volkenbornInt_smul _ (strictDiffZ2_shift (strictDiffZ2_inv_four_mul_add_one_pow r) (j : ℤ_[2]))]
    congr 1
    rw [lemma_2_1_a (strictDiffZ2_inv_four_mul_add_one_pow r) j]
    have hderiv_sum : ∑ m ∈ Finset.range j,
        derivZ2 (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ r) (m : ℤ_[2]) =
        -((4 * (r : ℚ_[2])) * ∑ m ∈ Finset.range j,
          (1 : ℚ_[2]) / ((4 * m + 1 : ℕ) : ℚ_[2]) ^ (r + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [derivZ2_inv_four_mul_add_one_pow r (m : ℤ_[2])]
      have hcast : (4 : ℚ_[2]) * ((m : ℤ_[2]) : ℚ_[2]) + 1 = ((4 * m + 1 : ℕ) : ℚ_[2]) := by
        push_cast; ring
      rw [hcast, one_div, inv_pow]
      ring
    rw [hderiv_sum, ← sub_eq_add_neg]
  rw [Finset.sum_congr rfl hinner]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  -- First sum: swap j and r
  have hsum1 : ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
      (c_coeff n j r : ℚ_[2]) * volkenbornInt (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ r) =
      (A_n n : ℚ_[2]) * W2 := by
    rw [Finset.sum_comm]
    have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true]
    simp_rw [← Finset.sum_mul]
    have h1 : (∑ j ∈ Finset.range (n + 1), (c_coeff n j 1 : ℚ_[2])) = 0 := by
      rw [← Rat.cast_sum, lemma_3_1_sum_one n, Rat.cast_zero]
    have h2 : (∑ j ∈ Finset.range (n + 1), (c_coeff n j 2 : ℚ_[2])) = 0 := by
      rw [← Rat.cast_sum, lemma_3_1_sum_two n, Rat.cast_zero]
    have h4 : (∑ j ∈ Finset.range (n + 1), (c_coeff n j 4 : ℚ_[2])) = 0 := by
      rw [← Rat.cast_sum, lemma_3_1_sum_four n, Rat.cast_zero]
    have h3 : (∑ j ∈ Finset.range (n + 1), (c_coeff n j 3 : ℚ_[2])) = (A_n n : ℚ_[2]) := by
      unfold A_n; rw [Rat.cast_sum]
    rw [h1, h2, h3, h4]
    simp only [zero_mul, zero_add, add_zero]
    rfl
  -- Second sum: equals -(B_n n : ℚ_[2])
  have hsum2 : -(∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc 1 4,
      (c_coeff n j r : ℚ_[2]) *
        ((4 * (r : ℚ_[2])) * ∑ m ∈ Finset.range j,
          (1 : ℚ_[2]) / ((4 * m + 1 : ℕ) : ℚ_[2]) ^ (r + 1))) = (B_n n : ℚ_[2]) := by
    unfold B_n
    rw [Rat.cast_neg]
    congr 1
    rw [Rat.cast_sum]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : (∑ r ∈ Finset.Icc 1 4, (c_coeff n 0 r : ℚ_[2]) *
        ((4 * (r : ℚ_[2])) * ∑ m ∈ Finset.range 0,
          (1 : ℚ_[2]) / ((4 * m + 1 : ℕ) : ℚ_[2]) ^ (r + 1))) = 0 := by
      simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    ring
  rw [hsum1, sub_eq_add_neg, hsum2]

/-! ### Part 2: Proposition 4.8 -/

private lemma real_log_le_four_mul_sqrt_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  set s := Real.sqrt (Real.sqrt y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy)
  have hs4 : s ^ 4 = y := by
    have h1 : s ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg y)
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y) ^ 2 := by rw [h1]
      _ = y := Real.sq_sqrt (le_of_lt hy)
  calc Real.log y = Real.log (s ^ 4) := by rw [hs4]
    _ = 4 * Real.log s := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (s - 1) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
    _ ≤ 4 * s := by linarith

private lemma real_log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 2 * Real.sqrt y := by
  set s := Real.sqrt y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hs2 : s ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  calc Real.log y = Real.log (s ^ 2) := by rw [hs2]
    _ = 2 * Real.log s := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (s - 1) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
    _ ≤ 2 * s := by linarith

private lemma eventually_sqrt_mul_log_le (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * Real.sqrt (4 * (n : ℝ)) * Real.log (4 * (n : ℝ)) ≤ δ * (n : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((16 * C / δ + 1) ^ 4) + 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h4n_pos : (0 : ℝ) < 4 * (n : ℝ) := by linarith
  set s := Real.sqrt (Real.sqrt (4 * (n : ℝ)))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Real.sqrt (4 * (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = 4 * (n : ℝ) := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (4 * (n : ℝ))) ^ 2 := by rw [hs2]
      _ = 4 * (n : ℝ) := Real.sq_sqrt (le_of_lt h4n_pos)
  have hlog : Real.log (4 * (n : ℝ)) ≤ 4 * s := real_log_le_four_mul_sqrt_sqrt h4n_pos
  have hbig : (16 * C / δ + 1) ^ 4 ≤ 4 * (n : ℝ) := by
    have hceil : (16 * C / δ + 1) ^ 4 ≤ (n : ℝ) := by
      have : (Nat.ceil ((16 * C / δ + 1) ^ 4) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((16 * C / δ + 1) ^ 4) ≤ n)
      exact le_trans (Nat.le_ceil _) this
    linarith
  have hs_ge : 16 * C / δ + 1 ≤ s := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 ≤ 16 * C / δ + 1 := by positivity
    have hpow : s ^ 4 < (16 * C / δ + 1) ^ 4 := by
      exact pow_lt_pow_left₀ hlt hs_nonneg (by norm_num)
    linarith
  have h16C : 16 * C ≤ δ * s := by
    have : 16 * C / δ ≤ s := by linarith
    have := mul_le_mul_of_nonneg_left this (le_of_lt hδ)
    rwa [mul_div_cancel₀ _ (ne_of_gt hδ)] at this
  calc C * Real.sqrt (4 * (n : ℝ)) * Real.log (4 * (n : ℝ))
      ≤ C * s ^ 2 * (4 * s) := by
        rw [← hs2]
        exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hC (sq_nonneg s))
    _ = (16 * C) * s ^ 3 / 4 := by ring
    _ ≤ (δ * s) * s ^ 3 / 4 := by
        gcongr
    _ = δ * (s ^ 4 / 4) := by ring
    _ = δ * (n : ℝ) := by rw [hs4]; ring

private lemma eventually_log_linear_le (C c1 c2 δ : ℝ) (hC : 0 ≤ C) (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * Real.log (c1 * (n : ℝ) + c2) ≤ δ * (n : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((2 * C / δ) ^ 2 * (c1 + c2)) + 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpos : 0 < c1 * (n : ℝ) + c2 := by nlinarith
  have hlog : Real.log (c1 * (n : ℝ) + c2) ≤ 2 * Real.sqrt (c1 * (n : ℝ) + c2) :=
    real_log_le_two_mul_sqrt hpos
  have hbound : c1 * (n : ℝ) + c2 ≤ (c1 + c2) * (n : ℝ) := by nlinarith
  have hsq : (2 * C / δ) ^ 2 * (c1 + c2) ≤ (n : ℝ) := by
    have : (Nat.ceil ((2 * C / δ) ^ 2 * (c1 + c2)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((2 * C / δ) ^ 2 * (c1 + c2)) ≤ n)
    exact le_trans (Nat.le_ceil _) this
  have hsq2 : (2 * C * Real.sqrt (c1 * (n : ℝ) + c2)) ^ 2 ≤ (δ * (n : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos)]
    have hmul : (2 * C / δ) ^ 2 * (c1 + c2) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have h1 : (2 * C) ^ 2 * ((c1 + c2) * (n : ℝ)) ≤ (δ * (n : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hmul (le_of_lt hδ2)
      have heq : δ ^ 2 * ((2 * C / δ) ^ 2 * (c1 + c2) * (n : ℝ)) =
          (2 * C) ^ 2 * ((c1 + c2) * (n : ℝ)) := by
        field_simp [ne_of_gt hδ]
      linarith
    have h2 : (2 * C) ^ 2 * (c1 * (n : ℝ) + c2) ≤ (2 * C) ^ 2 * ((c1 + c2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    nlinarith
  have hle : 2 * C * Real.sqrt (c1 * (n : ℝ) + c2) ≤ δ * (n : ℝ) := by
    have hnn1 : 0 ≤ 2 * C * Real.sqrt (c1 * (n : ℝ) + c2) := by positivity
    have hnn2 : 0 ≤ δ * (n : ℝ) := by positivity
    nlinarith
  calc C * Real.log (c1 * (n : ℝ) + c2)
      ≤ C * (2 * Real.sqrt (c1 * (n : ℝ) + c2)) := mul_le_mul_of_nonneg_left hlog hC
    _ = 2 * C * Real.sqrt (c1 * (n : ℝ) + c2) := by ring
    _ ≤ δ * (n : ℝ) := hle

private lemma nat_log_two_mul_log_two_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpow
  rwa [Real.log_pow] at hlog

/-- **Proposition 4.8**: For every `ε > 0`, eventually
    `max |(a_int n : ℝ)| |(b_int n : ℝ)| ≤ Real.exp ((12 * Real.log 2 + 5 + ε) * n)`. -/
theorem prop_4_8 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      max |(a_int n : ℝ)| |(b_int n : ℝ)| ≤
        Real.exp ((12 * Real.log 2 + 5 + ε) * (n : ℝ)) := by
  have h_theta := pnt_theta_upper (ε / 10) (by linarith)
  have h_t1 := eventually_sqrt_mul_log_le 20 (ε / 10) (by norm_num) (by linarith)
  have h_t2 := eventually_log_linear_le 20 4 0 (ε / 10) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have h_t3 := eventually_log_linear_le 14 1 1 (ε / 10) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have h_const : ∀ᶠ n : ℕ in Filter.atTop,
      6 * Real.log 2 + Real.log 1280 ≤ (ε / 10) * (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((6 * Real.log 2 + Real.log 1280) / (ε / 10)) + 1, fun n hn => ?_⟩
    have hle : (6 * Real.log 2 + Real.log 1280) / (ε / 10) ≤ (n : ℝ) := by
      have : (Nat.ceil ((6 * Real.log 2 + Real.log 1280) / (ε / 10)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((6 * Real.log 2 + Real.log 1280) / (ε / 10)) ≤ n)
      exact le_trans (Nat.le_ceil _) this
    have := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ ε / 10)
    rwa [mul_div_cancel₀ _ (by linarith : ε / 10 ≠ 0)] at this
  filter_upwards [Filter.eventually_ge_atTop 1, h_theta, h_t1, h_t2, h_t3, h_const] with
    n hn htheta ht1 ht2 ht3 hconst
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Bound both |A_n| and |B_n| by 1280 * (n + 1) ^ 11
  have hA : |(A_n n : ℝ)| ≤ 1280 * ((n : ℝ) + 1) ^ 11 := by
    have h1 := lemma_4_7_A hn
    have h2 : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    have h3 : (16 : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 9 ≤
        32 * ((n : ℝ) + 1) ^ 10 := by
      have : 0 ≤ ((n : ℝ) + 1) ^ 9 := by positivity
      nlinarith
    have h4 : (32 : ℝ) * ((n : ℝ) + 1) ^ 10 ≤ 1280 * ((n : ℝ) + 1) ^ 11 := by
      have : 1 ≤ (n : ℝ) + 1 := by linarith
      have : 0 ≤ ((n : ℝ) + 1) ^ 10 := by positivity
      nlinarith
    linarith
  have hB : |(B_n n : ℝ)| ≤ 1280 * ((n : ℝ) + 1) ^ 11 := by
    have h1 := lemma_4_7_B hn
    have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h3 : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    have h4 : (640 : ℝ) * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8 ≤
        1280 * ((n : ℝ) + 1) ^ 11 := by
      have hpos8 : 0 ≤ ((n : ℝ) + 1) ^ 8 := by positivity
      have hprod : (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 * (2 * ((n : ℝ) + 1)) :=
        mul_le_mul h2 h3 (by linarith) (by positivity)
      calc (640 : ℝ) * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 8
          = 640 * ((n : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 8 := by ring
        _ ≤ 640 * (((n : ℝ) + 1) ^ 2 * (2 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) ^ 8 := by
            gcongr
        _ = 1280 * ((n : ℝ) + 1) ^ 11 := by ring
    linarith
  have ha_eq : (a_int n : ℝ) = (M_n n : ℝ) * (A_n n : ℝ) := by
    have h := congr_arg (fun q : ℚ => (q : ℝ)) (a_int_cast hn)
    simpa using h
  have hb_eq : (b_int n : ℝ) = (M_n n : ℝ) * (B_n n : ℝ) := by
    have h := congr_arg (fun q : ℚ => (q : ℝ)) (b_int_cast hn)
    simpa using h
  have hM_pos : (0 : ℝ) < (M_n n : ℝ) := by exact_mod_cast M_n_pos n
  have hmax_le : max |(a_int n : ℝ)| |(b_int n : ℝ)| ≤
      (M_n n : ℝ) * (1280 * ((n : ℝ) + 1) ^ 11) := by
    rw [ha_eq, hb_eq, abs_mul, abs_mul, abs_of_pos hM_pos]
    exact max_le (mul_le_mul_of_nonneg_left hA (le_of_lt hM_pos))
      (mul_le_mul_of_nonneg_left hB (le_of_lt hM_pos))
  refine le_trans hmax_le ?_
  have hprod_pos : 0 < (M_n n : ℝ) * (1280 * ((n : ℝ) + 1) ^ 11) := by positivity
  rw [← Real.exp_log hprod_pos]
  apply Real.exp_le_exp.mpr
  -- Compute log of M_n * 1280 * (n+1)^11
  have hD_pos : (0 : ℝ) < (Dtilde n : ℝ) := by exact_mod_cast Dtilde_pos n
  have hM_cast : (M_n n : ℝ) = (2 : ℝ) ^ (e2 n) * (Dtilde n : ℝ) ^ 5 := by
    unfold M_n; push_cast; rfl
  have hlog_prod : Real.log ((M_n n : ℝ) * (1280 * ((n : ℝ) + 1) ^ 11)) =
      (e2 n : ℝ) * Real.log 2 + 5 * Real.log (Dtilde n : ℝ) +
        Real.log 1280 + 11 * Real.log ((n : ℝ) + 1) := by
    rw [Real.log_mul (ne_of_gt hM_pos) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      hM_cast, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog_prod]
  -- Bound e2 n * log 2
  have hv2 : (padicValNat 2 n.factorial : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast padicValNat_two_factorial_le n
  have he2_le : (e2 n : ℝ) * Real.log 2 ≤
      12 * Real.log 2 * (n : ℝ) + 3 * Real.log ((n : ℝ) + 1) + 6 * Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnatlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      le_trans (nat_log_two_mul_log_two_le n hn) (Real.log_le_log hn_pos (by linarith))
    have he2_cast : (e2 n : ℝ) = 8 * (n : ℝ) + 4 * (padicValNat 2 n.factorial : ℝ) +
        3 * (Nat.log 2 n : ℝ) + 6 := by
      unfold e2; push_cast; ring
    rw [he2_cast]
    nlinarith
  have hD_le := log_Dtilde_le hn
  have hD_exp : 5 * ((4 * Real.sqrt (4 * (n : ℝ)) + 4) * Real.log (4 * (n : ℝ))) =
      20 * Real.sqrt (4 * (n : ℝ)) * Real.log (4 * (n : ℝ)) + 20 * Real.log (4 * (n : ℝ)) := by ring
  have htarget : (12 * Real.log 2 + 5 + ε) * (n : ℝ) =
      12 * Real.log 2 * (n : ℝ) + 5 * (n : ℝ) + 10 * (ε / 10 * (n : ℝ)) := by ring
  have h5theta : 5 * ((1 + ε / 10) * (n : ℝ)) = 5 * (n : ℝ) + 5 * (ε / 10 * (n : ℝ)) := by ring
  have h4n_eq : 4 * (n : ℝ) + 0 = 4 * (n : ℝ) := by ring
  rw [h4n_eq] at ht2
  have hn1_eq : 1 * (n : ℝ) + 1 = (n : ℝ) + 1 := by ring
  rw [hn1_eq] at ht3
  have hεn : 0 ≤ ε / 10 * (n : ℝ) := by positivity
  linarith

/-! ### Part 3: Proposition 5.5 -/

/-- For every rational polynomial `P : Polynomial ℚ`, the Volkenborn integral of
    `t ↦ P(t)` over `ℤ₂` equals `(volkPoly P : ℚ_[2])`. -/
theorem volkenbornInt_poly_eval (P : Polynomial ℚ) :
    volkenbornInt (fun t : ℤ_[2] => P.eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) =
      (volkPoly P : ℚ_[2]) := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have hsd_p : StrictDiffZ2 (fun t : ℤ_[2] => p.eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) := by
      have h := strictDiffZ2_polynomial (p.map (Rat.castHom ℚ_[2]))
      simpa [Polynomial.eval_map] using h
    have hsd_q : StrictDiffZ2 (fun t : ℤ_[2] => q.eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) := by
      have h := strictDiffZ2_polynomial (q.map (Rat.castHom ℚ_[2]))
      simpa [Polynomial.eval_map] using h
    have hadd : (fun t : ℤ_[2] => (p + q).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) =
        fun t : ℤ_[2] => p.eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]) +
          q.eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]) := by
      ext t; exact Polynomial.eval₂_add _ _
    rw [hadd, volkenbornInt_add hsd_p hsd_q, hp, hq, map_add, Rat.cast_add]
  · intro k c
    have hmon : (fun t : ℤ_[2] => (Polynomial.monomial k c).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) =
        fun t : ℤ_[2] => (c : ℚ_[2]) * (t : ℚ_[2]) ^ k := by
      ext t; simp [Polynomial.eval₂_monomial]
    rw [hmon, volkenbornInt_smul _ (strictDiffZ2_pow k)]
    have hpow : volkenbornInt (fun t : ℤ_[2] => (t : ℚ_[2]) ^ k) =
        (_root_.bernoulli k : ℚ_[2]) := by
      have h := lemma_2_1_c k 0
      simp only [add_zero] at h
      rw [h]
      have hev : (Polynomial.bernoulli k).eval₂ (Rat.castHom ℚ_[2]) 0 =
          (((Polynomial.bernoulli k).eval 0 : ℚ) : ℚ_[2]) := by
        rw [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
        rfl
      rw [hev, Polynomial.bernoulli_eval_zero]
    rw [hpow, volkPoly_monomial, Rat.cast_mul]

/-- Same identity phrased via `Polynomial.aeval`. -/
theorem volkenbornInt_aeval (P : Polynomial ℚ) :
    volkenbornInt (fun t : ℤ_[2] => Polynomial.aeval (t : ℚ_[2]) P) =
      (volkPoly P : ℚ_[2]) := by
  have halg : algebraMap ℚ ℚ_[2] = Rat.castHom ℚ_[2] := RingHom.ext (fun q => by simp)
  simpa [Polynomial.aeval_def, halg] using volkenbornInt_poly_eval P

private lemma padic_norm_ratCast_eq_of_ne_zero {q : ℚ} (hq : q ≠ 0) :
    ‖(q : ℚ_[2])‖ = (2 : ℝ) ^ (-padicValRat 2 q) := by
  have hq' : (q : ℚ_[2]) ≠ 0 := by exact_mod_cast hq
  rw [Padic.norm_eq_zpow_neg_valuation hq', Padic.valuation_ratCast]
  norm_cast

private lemma norm_S_n_term_zero (n : ℕ) :
    ‖(2 : ℚ_[2]) ^ (6 * n) * (u_coeff n 0 : ℚ_[2]) * (volkPoly (Q_n n) : ℚ_[2])‖ =
      (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ))) := by
  rw [norm_mul, norm_mul, norm_two_pow_padic (6 * n)]
  have hu0 : ‖(u_coeff n 0 : ℚ_[2])‖ = 1 := by
    rw [padic_norm_ratCast_eq_of_ne_zero (u_coeff_zero_ne_zero n), padicValRat_u_coeff_zero n]
    simp
  have hvQ_ne : volkPoly (Q_n n) ≠ 0 := by
    rw [volkPoly_Q_n n]
    exact div_ne_zero (pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n + 1)))
  have hvQ : ‖(volkPoly (Q_n n) : ℚ_[2])‖ =
      (2 : ℝ) ^ (-(3 * (padicValNat 2 n.factorial : ℤ) - (n : ℤ))) := by
    rw [padic_norm_ratCast_eq_of_ne_zero hvQ_ne, padicValRat_volkPoly_Q_n n]
  rw [hu0, hvQ, mul_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  push_cast
  ring

private lemma norm_S_n_term_ge_one (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ‖(2 : ℚ_[2]) ^ (6 * n) * (u_coeff n r : ℚ_[2]) *
        (volkPoly (Q_n n * Polynomial.X ^ r) : ℚ_[2])‖ ≤
      (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ) + 1)) := by
  rw [norm_mul, norm_mul, norm_two_pow_padic (6 * n)]
  have hu : ‖(u_coeff n r : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) :=
    padic_norm_ratCast_le_of_val_ge (padicValRat_u_coeff_ge n r hr)
  have hv : ‖(volkPoly (Q_n n * Polynomial.X ^ r) : ℚ_[2])‖ ≤
      (2 : ℝ) ^ (-(padicValRat 2 (volkPoly (Q_n n)) - (Nat.log 2 (r + 1) : ℤ))) := by
    rcases padicValRat_volkPoly_Q_n_mul_X_pow_ge n r hn hr with hI0 | hval
    · have hvp0 : volkPoly (Q_n n * Polynomial.X ^ r) = 0 := by
        unfold I_n at hI0
        have hfac : (n.factorial : ℚ) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        exact (div_eq_zero_iff.mp hI0).resolve_right hfac
      rw [hvp0, Rat.cast_zero, norm_zero]
      positivity
    · exact padic_norm_ratCast_le_of_val_ge (Or.inr hval)
  calc (2 : ℝ) ^ (-(6 * n : ℤ)) * ‖(u_coeff n r : ℚ_[2])‖ *
        ‖(volkPoly (Q_n n * Polynomial.X ^ r) : ℚ_[2])‖
      ≤ (2 : ℝ) ^ (-(6 * n : ℤ)) * (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) *
          (2 : ℝ) ^ (-(padicValRat 2 (volkPoly (Q_n n)) - (Nat.log 2 (r + 1) : ℤ))) := by
        gcongr
    _ = (2 : ℝ) ^ (-(6 * (n : ℤ)) - (2 * ((r + 1) / 2 : ℕ) : ℤ) -
          (padicValRat 2 (volkPoly (Q_n n)) - (Nat.log 2 (r + 1) : ℤ))) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
    _ ≤ (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ) + 1)) := by
        apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        rw [padicValRat_volkPoly_Q_n n]
        have hlog : (Nat.log 2 (r + 1) : ℤ) + 1 ≤ (2 * ((r + 1) / 2 : ℕ) : ℤ) := by
          exact_mod_cast log_two_add_one_le_two_mul_ceil_half r hr
        linarith

/-- **Proposition 5.5 (Part 1)**: Exact 2-adic norm and non-vanishing of `S_n n` for `n ≥ 1`. -/
theorem prop_5_5_S_n {n : ℕ} (hn : 1 ≤ n) :
    S_n n ≠ 0 ∧
    ‖S_n n‖ = (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ))) := by
  let g : ℕ → ℤ_[2] → ℚ_[2] := fun r t =>
    ((2 : ℚ_[2]) ^ (6 * n) * (u_coeff n r : ℚ_[2])) *
      ((Q_n n * Polynomial.X ^ r).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]))
  have hS_eq : S_n n = volkenbornInt (fun t : ℤ_[2] => ∑' r : ℕ, g r t) := by
    unfold S_n
    congr 1
    ext t
    have hR : R_rat n (4 * (t : ℚ_[2])) = R_n_eval n (4 * (t : ℚ_[2])) := rfl
    rw [hR, R_n_eval_four_mul n (t : ℚ_[2]), ← tsum_u_coeff_eq_U_n_eval n t]
    have hsum : Summable (fun r : ℕ => (u_coeff n r : ℚ_[2]) * (t : ℚ_[2]) ^ r) :=
      Summable.of_norm (summable_norm_coeff_mul_pow_of_hasUnit2AdicBound (hasUnit2AdicBound_U_series n) t)
    rw [← tsum_mul_left]
    congr 1
    ext r
    simp only [g, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    ring
  have hg_sd : ∀ r : ℕ, StrictDiffZ2 (g r) := by
    intro r
    apply strictDiffZ2_smul
    have h := strictDiffZ2_polynomial ((Q_n n * Polynomial.X ^ r).map (Rat.castHom ℚ_[2]))
    simpa [Polynomial.eval_map] using h
  have hg_c1_tendsto : Tendsto (fun r : ℕ => c1Norm (g r)) atTop (nhds 0) := by
    have hQ_sd : StrictDiffZ2 (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) := by
      have h := strictDiffZ2_polynomial ((Q_n n).map (Rat.castHom ℚ_[2]))
      simpa [Polynomial.eval_map] using h
    have hC_nonneg : 0 ≤ ‖(2 : ℚ_[2]) ^ (6 * n)‖ *
        c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) :=
      mul_nonneg (norm_nonneg _) hQ_sd.c1Norm_nonneg
    have hbound : ∀ r : ℕ, c1Norm (g r) ≤
        (‖(2 : ℚ_[2]) ^ (6 * n)‖ *
          c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]))) *
        (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) := by
      intro r
      have hgr_eq : g r = fun t : ℤ_[2] =>
          ((2 : ℚ_[2]) ^ (6 * n) * (u_coeff n r : ℚ_[2])) *
            ((Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]) * (t : ℚ_[2]) ^ r) := by
        ext t; simp only [g, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
      rw [hgr_eq, c1Norm_smul _ (strictDiffZ2_mul hQ_sd (strictDiffZ2_pow r)), norm_mul]
      have hmul_le : c1Norm (fun t : ℤ_[2] =>
          (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]) * (t : ℚ_[2]) ^ r) ≤
          c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) := by
        calc c1Norm (fun t : ℤ_[2] =>
              (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]) * (t : ℚ_[2]) ^ r)
            ≤ c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) *
              c1Norm (fun t : ℤ_[2] => (t : ℚ_[2]) ^ r) :=
              c1Norm_mul_le hQ_sd (strictDiffZ2_pow r)
          _ ≤ c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) * 1 :=
              mul_le_mul_of_nonneg_left (c1Norm_pow_le_one r) hQ_sd.c1Norm_nonneg
          _ = c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) := mul_one _
      have hu : ‖(u_coeff n r : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) :=
        norm_coeff_le_of_hasUnit2AdicBound (hasUnit2AdicBound_U_series n) r
      have hmul_nn : 0 ≤ c1Norm (fun t : ℤ_[2] =>
          (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]) * (t : ℚ_[2]) ^ r) :=
        (strictDiffZ2_mul hQ_sd (strictDiffZ2_pow r)).c1Norm_nonneg
      calc ‖(2 : ℚ_[2]) ^ (6 * n)‖ * ‖(u_coeff n r : ℚ_[2])‖ *
            c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]) * (t : ℚ_[2]) ^ r)
          ≤ ‖(2 : ℚ_[2]) ^ (6 * n)‖ * (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) *
            c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) := by
            gcongr
        _ = (‖(2 : ℚ_[2]) ^ (6 * n)‖ *
              c1Norm (fun t : ℤ_[2] => (Q_n n).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2]))) *
            (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ)) := by ring
    refine squeeze_zero (fun r => (hg_sd r).c1Norm_nonneg) hbound ?_
    have hpow_zero : Tendsto (fun r : ℕ => (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ))) atTop (nhds 0) := by
      have hgeom : Tendsto (fun r : ℕ => ((1 / 2 : ℝ) ^ r)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine squeeze_zero (fun r => by positivity) (fun r => ?_) hgeom
      have hle : (r : ℤ) ≤ (2 * ((r + 1) / 2 : ℕ) : ℤ) := by omega
      calc (2 : ℝ) ^ (-(2 * ((r + 1) / 2 : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (-(r : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
        _ = (1 / 2 : ℝ) ^ r := by
            rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    simpa using hpow_zero.const_mul _
  have htsum := volkenbornInt_tsum_of_c1Norm hg_sd hg_c1_tendsto
  have hhasSum : HasSum (fun r : ℕ => volkenbornInt (g r)) (S_n n) := by
    rw [hS_eq]; exact htsum.1
  have hval_term : ∀ r : ℕ, volkenbornInt (g r) =
      (2 : ℚ_[2]) ^ (6 * n) * (u_coeff n r : ℚ_[2]) *
        (volkPoly (Q_n n * Polynomial.X ^ r) : ℚ_[2]) := by
    intro r
    have hsd_poly : StrictDiffZ2 (fun t : ℤ_[2] =>
        (Q_n n * Polynomial.X ^ r).eval₂ (Rat.castHom ℚ_[2]) (t : ℚ_[2])) := by
      have h := strictDiffZ2_polynomial ((Q_n n * Polynomial.X ^ r).map (Rat.castHom ℚ_[2]))
      simpa [Polynomial.eval_map] using h
    rw [volkenbornInt_smul _ hsd_poly, volkenbornInt_poly_eval]
  have hsplit : S_n n = volkenbornInt (g 0) + ∑' k : ℕ, volkenbornInt (g (k + 1)) := by
    rw [← hhasSum.tsum_eq, hhasSum.summable.tsum_eq_zero_add]
  have hnorm0 : ‖volkenbornInt (g 0)‖ =
      (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ))) := by
    rw [hval_term 0, pow_zero, mul_one]
    exact norm_S_n_term_zero n
  have htail_tendsto : Tendsto (fun k : ℕ => volkenbornInt (g (k + 1))) atTop (nhds 0) :=
    (hhasSum.summable.tendsto_cofinite_zero.comp
      (Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat 1))
  have htail_le : ‖∑' k : ℕ, volkenbornInt (g (k + 1))‖ ≤
      (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ) + 1)) := by
    refine norm_tsum_le_of_le htail_tendsto (by positivity) (fun k => ?_)
    rw [hval_term (k + 1)]
    exact norm_S_n_term_ge_one n (k + 1) hn (Nat.succ_pos k)
  have hstrict : ‖∑' k : ℕ, volkenbornInt (g (k + 1))‖ < ‖volkenbornInt (g 0)‖ := by
    refine lt_of_le_of_lt htail_le ?_
    rw [hnorm0]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hnorm_S : ‖S_n n‖ = (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ))) := by
    rw [hsplit, norm_add_eq_left_of_lt hstrict, hnorm0]
  refine ⟨?_, hnorm_S⟩
  intro h0
  rw [h0, norm_zero] at hnorm_S
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(5 * (n : ℤ) + 3 * (padicValNat 2 n.factorial : ℤ))) := by
    positivity
  linarith

private lemma padicValNat_two_Dtilde (n : ℕ) : padicValNat 2 (Dtilde n) = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply padicValNat.eq_zero_of_not_dvd
  unfold Dtilde
  intro hdvd
  rw [Prime.dvd_finset_prod_iff Nat.prime_two.prime] at hdvd
  rcases hdvd with ⟨p, hp_mem, hp_dvd⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp_mem
  have h2dvd : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hp_dvd
  have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_mem.2).mp h2dvd
  omega

private lemma padicValNat_two_M_n (n : ℕ) : padicValNat 2 (M_n n) = e2 n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold M_n
  have hD5 : padicValNat 2 (Dtilde n ^ 5) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hd : 2 ∣ Dtilde n := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
    have hpos : 0 < padicValNat 2 (Dtilde n) :=
      one_le_padicValNat_of_dvd (ne_of_gt (Dtilde_pos n)) hd
    rw [padicValNat_two_Dtilde n] at hpos
    omega
  rw [padicValNat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero 5 (ne_of_gt (Dtilde_pos n))),
    padicValNat.prime_pow, hD5, add_zero]

/-- Exact identity and exact 2-adic norm of the linear form `a_n W_2 + b_n`. -/
theorem linear_form_eq_and_norm {n : ℕ} (hn : 1 ≤ n) :
    (a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2]) = (M_n n : ℚ_[2]) * S_n n ∧
    (a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2]) ≠ 0 ∧
    ‖(a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])‖ =
      (2 : ℝ) ^ (-((13 * n + 7 * padicValNat 2 n.factorial + 3 * Nat.log 2 n + 6 : ℕ) : ℤ)) := by
  have hlin : (a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2]) = (M_n n : ℚ_[2]) * S_n n := by
    rw [prop_3_2 n]
    have ha : (a_int n : ℚ_[2]) = (M_n n : ℚ_[2]) * (A_n n : ℚ_[2]) := by
      have h := congr_arg (fun q : ℚ => (q : ℚ_[2])) (a_int_cast hn)
      simpa using h
    have hb : (b_int n : ℚ_[2]) = (M_n n : ℚ_[2]) * (B_n n : ℚ_[2]) := by
      have h := congr_arg (fun q : ℚ => (q : ℚ_[2])) (b_int_cast hn)
      simpa using h
    rw [ha, hb]
    ring
  have hS := prop_5_5_S_n hn
  have hM_ne : (M_n n : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (M_n_pos n))
  have hne : (a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2]) ≠ 0 := by
    rw [hlin]
    exact mul_ne_zero hM_ne hS.1
  have hnorm : ‖(a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])‖ =
      (2 : ℝ) ^ (-((13 * n + 7 * padicValNat 2 n.factorial + 3 * Nat.log 2 n + 6 : ℕ) : ℤ)) := by
    rw [hlin, norm_mul, norm_natCast_padic_eq (M_n n) (ne_of_gt (M_n_pos n)),
      padicValNat_two_M_n n, hS.2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    unfold e2
    push_cast
    ring
  exact ⟨hlin, hne, hnorm⟩

/-- **Proposition 5.5 (Part 2)**: Asymptotic two-sided 2-adic norm bounds for `a_n W2 + b_n`. -/
theorem prop_5_5_asymp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(20 * Real.log 2 + ε) * (n : ℝ)) ≤
        ‖(a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])‖ ∧
      ‖(a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])‖ ≤
        Real.exp (-(20 * Real.log 2 - ε) * (n : ℝ)) := by
  have h_log1 := eventually_log_linear_le 7 1 1 ε (by norm_num) (by norm_num) (by norm_num) hε
  have h_log2 := eventually_log_linear_le 3 1 1 (ε / 2) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have h_const : ∀ᶠ n : ℕ in Filter.atTop, 6 * Real.log 2 ≤ (ε / 2) * (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (6 * Real.log 2 / (ε / 2)) + 1, fun n hn => ?_⟩
    have hle : 6 * Real.log 2 / (ε / 2) ≤ (n : ℝ) := by
      have : (Nat.ceil (6 * Real.log 2 / (ε / 2)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (6 * Real.log 2 / (ε / 2)) ≤ n)
      exact le_trans (Nat.le_ceil _) this
    have := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ ε / 2)
    rwa [mul_div_cancel₀ _ (by linarith : ε / 2 ≠ 0)] at this
  filter_upwards [Filter.eventually_ge_atTop 1, h_log1, h_log2, h_const] with
    n hn hlog1 hlog2 hconst
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlin := (linear_form_eq_and_norm hn).2.2
  rw [hlin]
  set E : ℕ := 13 * n + 7 * padicValNat 2 n.factorial + 3 * Nat.log 2 n + 6
  have hzpow : (2 : ℝ) ^ (-(E : ℤ)) = Real.exp (-(E : ℝ) * Real.log 2) := by
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_neg]
    congr 1; ring
  rw [hzpow]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv_le : (padicValNat 2 n.factorial : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast padicValNat_two_factorial_le n
  have hv_ge : (n : ℝ) - (Nat.log 2 (n + 1) : ℝ) ≤ (padicValNat 2 n.factorial : ℝ) := by
    have h1 := nat_sub_padicValNat_factorial_le_log n
    have h2 : padicValNat 2 n.factorial ≤ n := padicValNat_two_factorial_le n
    have h3 : (n : ℝ) - (padicValNat 2 n.factorial : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := by
      rw [← Nat.cast_sub h2]
      exact_mod_cast h1
    linarith
  have hnatlog_n : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    le_trans (nat_log_two_mul_log_two_le n hn) (Real.log_le_log hn_pos (by linarith))
  have hnatlog_n1 : (Nat.log 2 (n + 1) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using nat_log_two_mul_log_two_le (n + 1) (by omega)
  have h1n1 : 1 * (n : ℝ) + 1 = (n : ℝ) + 1 := by ring
  rw [h1n1] at hlog1 hlog2
  constructor
  · apply Real.exp_le_exp.mpr
    have hE_upper : (E : ℝ) * Real.log 2 ≤ (20 * Real.log 2 + ε) * (n : ℝ) := by
      have hEc : (E : ℝ) = 13 * (n : ℝ) + 7 * (padicValNat 2 n.factorial : ℝ) +
          3 * (Nat.log 2 n : ℝ) + 6 := by
        simp only [E]; push_cast; ring
      rw [hEc]
      nlinarith
    linarith
  · apply Real.exp_le_exp.mpr
    have hE_lower : (20 * Real.log 2 - ε) * (n : ℝ) ≤ (E : ℝ) * Real.log 2 := by
      have hEc : (E : ℝ) = 13 * (n : ℝ) + 7 * (padicValNat 2 n.factorial : ℝ) +
          3 * (Nat.log 2 n : ℝ) + 6 := by
        simp only [E]; push_cast; ring
      rw [hEc]
      have hnn : 0 ≤ (Nat.log 2 n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hlog2_pos)
      nlinarith
    linarith

/-! ### Part 4: Section 6.1, Section 6.2, and Theorem 1.1 -/

/-- The denominator `8 log 2 - 5` is strictly positive. -/
theorem eight_log_two_sub_five_pos : 0 < 8 * Real.log 2 - 5 := by
  linarith [Real.log_two_gt_d9]

/-- The irrationality measure upper bound satisfies `20 log 2 / (8 log 2 - 5) < 25.4284`. -/
theorem mu_bound_lt : 20 * Real.log 2 / (8 * Real.log 2 - 5) < 25.4284 := by
  rw [div_lt_iff₀ eight_log_two_sub_five_pos]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma norm_intCast_padic_le_one (z : ℤ) : ‖(z : ℚ_[2])‖ ≤ 1 := by
  have h : (z : ℚ_[2]) = ((z : ℤ_[2]) : ℚ_[2]) := by simp
  rw [h]
  exact coe_padicInt_norm_le_one (z : ℤ_[2])

private lemma norm_intCast_padic_ge_inv_abs {z : ℤ} (hz : z ≠ 0) :
    (|(z : ℝ)|)⁻¹ ≤ ‖(z : ℚ_[2])‖ := by
  have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hnorm : ‖(z : ℚ_[2])‖ = ‖(z.natAbs : ℚ_[2])‖ := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [hnorm, norm_natCast_padic_eq z.natAbs hna]
  have hdvd : 2 ^ padicValNat 2 z.natAbs ∣ z.natAbs := pow_padicValNat_dvd
  have hle : (2 : ℝ) ^ padicValNat 2 z.natAbs ≤ |(z : ℝ)| := by
    have h1 : 2 ^ padicValNat 2 z.natAbs ≤ z.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hna) hdvd
    have h2 : (z.natAbs : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [← h2]
    exact_mod_cast h1
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) hle

/-- **Section 6.1**: `W2` is irrational (`W2 ≠ (r : ℚ_[2])` for every `r : ℚ`). -/
theorem W2_irrational : ∀ r : ℚ, W2 ≠ (r : ℚ_[2]) := by
  intro r hr
  set p : ℤ := r.num
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hq_ne : (q : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
  have hr_eq : (r : ℚ_[2]) = (p : ℚ_[2]) / (q : ℚ_[2]) := by
    have h : r = (p : ℚ) / (q : ℚ) := (Rat.num_div_den r).symm
    conv_lhs => rw [h]
    push_cast
    rfl
  set γ : ℝ := 8 * Real.log 2 - 5
  have hγ : 0 < γ := eight_log_two_sub_five_pos
  have h48 := prop_4_8 (γ / 4) (by linarith)
  have h55 := prop_5_5_asymp (γ / 4) (by linarith)
  have h_small : ∀ᶠ n : ℕ in Filter.atTop,
      (|(p : ℝ)| + (q : ℝ)) * Real.exp (-(γ / 2) * (n : ℝ)) < 1 := by
    have htend : Tendsto (fun n : ℕ => (|(p : ℝ)| + (q : ℝ)) * Real.exp (-(γ / 2) * (n : ℝ)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => -(γ / 2) * (n : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith : -(γ / 2) < 0) tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (|(p : ℝ)| + (q : ℝ))
    exact htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev := (Filter.eventually_ge_atTop 1).and (h48.and (h55.and h_small))
  rcases hev.exists with ⟨n, hn, hmax, ⟨_, hupper⟩, hlt1⟩
  have hlin_ne := (linear_form_eq_and_norm hn).2.1
  set z : ℤ := a_int n * p + b_int n * (q : ℤ)
  have hz_cast : (z : ℚ_[2]) = (q : ℚ_[2]) * ((a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])) := by
    rw [hr, hr_eq]
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hq_ne]
  have hz_ne : z ≠ 0 := by
    intro h0
    have hq0 : (q : ℚ_[2]) * ((a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])) = 0 := by
      rw [← hz_cast, h0, Int.cast_zero]
    exact hlin_ne ((mul_eq_zero.mp hq0).resolve_left hq_ne)
  have hnorm_lower : (|(z : ℝ)|)⁻¹ ≤ ‖(z : ℚ_[2])‖ := norm_intCast_padic_ge_inv_abs hz_ne
  have hnorm_upper : ‖(z : ℚ_[2])‖ ≤ Real.exp (-(20 * Real.log 2 - γ / 4) * (n : ℝ)) := by
    rw [hz_cast, norm_mul]
    have hq_le : ‖(q : ℚ_[2])‖ ≤ 1 := by
      simpa using norm_intCast_padic_le_one (q : ℤ)
    calc ‖(q : ℚ_[2])‖ * ‖(a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])‖
        ≤ 1 * ‖(a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])‖ :=
          mul_le_mul_of_nonneg_right hq_le (norm_nonneg _)
      _ = ‖(a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])‖ := one_mul _
      _ ≤ Real.exp (-(20 * Real.log 2 - γ / 4) * (n : ℝ)) := hupper
  have habs_z : |(z : ℝ)| ≤ (|(p : ℝ)| + (q : ℝ)) *
      Real.exp ((12 * Real.log 2 + 5 + γ / 4) * (n : ℝ)) := by
    have hz_real : (z : ℝ) = (a_int n : ℝ) * (p : ℝ) + (b_int n : ℝ) * (q : ℝ) := by
      simp only [z]; push_cast; rfl
    rw [hz_real]
    have h1 : |(a_int n : ℝ) * (p : ℝ) + (b_int n : ℝ) * (q : ℝ)| ≤
        |(a_int n : ℝ)| * |(p : ℝ)| + |(b_int n : ℝ)| * (q : ℝ) := by
      calc |(a_int n : ℝ) * (p : ℝ) + (b_int n : ℝ) * (q : ℝ)|
          ≤ |(a_int n : ℝ) * (p : ℝ)| + |(b_int n : ℝ) * (q : ℝ)| := abs_add_le _ _
        _ = |(a_int n : ℝ)| * |(p : ℝ)| + |(b_int n : ℝ)| * |(q : ℝ)| := by rw [abs_mul, abs_mul]
        _ = |(a_int n : ℝ)| * |(p : ℝ)| + |(b_int n : ℝ)| * (q : ℝ) := by
            rw [abs_of_pos (by exact_mod_cast hq_pos : (0 : ℝ) < (q : ℝ))]
    have ha_le : |(a_int n : ℝ)| ≤ Real.exp ((12 * Real.log 2 + 5 + γ / 4) * (n : ℝ)) :=
      le_trans (le_max_left _ _) hmax
    have hb_le : |(b_int n : ℝ)| ≤ Real.exp ((12 * Real.log 2 + 5 + γ / 4) * (n : ℝ)) :=
      le_trans (le_max_right _ _) hmax
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith [abs_nonneg (p : ℝ)]
  have hz_abs_pos : 0 < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz_ne)
  have h1_le : 1 ≤ |(z : ℝ)| * ‖(z : ℚ_[2])‖ := by
    have := mul_le_mul_of_nonneg_left hnorm_lower (le_of_lt hz_abs_pos)
    rwa [mul_inv_cancel₀ (ne_of_gt hz_abs_pos)] at this
  have hprod_le : |(z : ℝ)| * ‖(z : ℚ_[2])‖ ≤
      (|(p : ℝ)| + (q : ℝ)) * Real.exp (-(γ / 2) * (n : ℝ)) := by
    calc |(z : ℝ)| * ‖(z : ℚ_[2])‖
        ≤ ((|(p : ℝ)| + (q : ℝ)) * Real.exp ((12 * Real.log 2 + 5 + γ / 4) * (n : ℝ))) *
            Real.exp (-(20 * Real.log 2 - γ / 4) * (n : ℝ)) :=
          mul_le_mul habs_z hnorm_upper (norm_nonneg _) (by positivity)
      _ = (|(p : ℝ)| + (q : ℝ)) *
            (Real.exp ((12 * Real.log 2 + 5 + γ / 4) * (n : ℝ)) *
              Real.exp (-(20 * Real.log 2 - γ / 4) * (n : ℝ))) := by ring
      _ = (|(p : ℝ)| + (q : ℝ)) * Real.exp (-(γ / 2) * (n : ℝ)) := by
          rw [← Real.exp_add]
          congr 2
          simp only [γ]
          ring
  linarith

/-- **Section 6.2**: Every `μ > 20 log 2 / (8 log 2 - 5)` is an admissible
    2-adic irrationality exponent for `W2`. -/
theorem isTwoAdicIrrationalityExponent_W2_of_gt {μ : ℝ}
    (hμ : 20 * Real.log 2 / (8 * Real.log 2 - 5) < μ) :
    IsTwoAdicIrrationalityExponent W2 μ := by
  set α : ℝ := 12 * Real.log 2 + 5
  set β : ℝ := 20 * Real.log 2
  set γ : ℝ := β - α
  have hγ : 0 < γ := by
    have : γ = 8 * Real.log 2 - 5 := by simp only [γ, β, α]; ring
    rw [this]; exact eight_log_two_sub_five_pos
  have hβ : 0 < β := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hμ0_eq : β / γ = 20 * Real.log 2 / (8 * Real.log 2 - 5) := by
    simp only [β, γ, α]; ring
  set δ : ℝ := μ - β / γ
  have hδ : 0 < δ := by linarith
  have hμ_pos : 0 < μ := lt_trans (div_pos hβ hγ) (hμ0_eq ▸ hμ)
  -- Choose ε > 0 small enough that γ - 2ε > 0 and (β + ε) / (γ - 2ε) < β / γ + δ / 2
  set ε : ℝ := min (γ / 4) (δ * γ ^ 2 / (4 * (γ + 2 * β + δ * γ)))
  have hε_pos : 0 < ε := by
    apply lt_min (by linarith)
    positivity
  have hγ_sub_pos : 0 < γ - 2 * ε := by
    have : ε ≤ γ / 4 := min_le_left _ _
    linarith
  set θ : ℝ := (β + ε) / (γ - 2 * ε)
  have hθ_lt : θ < β / γ + δ / 2 := by
    have hε_le : ε ≤ δ * γ ^ 2 / (4 * (γ + 2 * β + δ * γ)) := min_le_right _ _
    have hden_pos : 0 < 4 * (γ + 2 * β + δ * γ) := by positivity
    have hε_mul : ε * (4 * (γ + 2 * β + δ * γ)) ≤ δ * γ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hε_le (le_of_lt hden_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at this
    rw [show θ = (β + ε) / (γ - 2 * ε) from rfl, div_lt_iff₀ hγ_sub_pos]
    have hdiff : (β / γ + δ / 2) * (γ - 2 * ε) - (β + ε) =
        (δ * γ ^ 2 - 2 * ε * (γ + 2 * β + δ * γ)) / (2 * γ) := by
      field_simp [ne_of_gt hγ]
      ring
    have hnum_pos : 0 < δ * γ ^ 2 - 2 * ε * (γ + 2 * β + δ * γ) := by
      have h1 : 2 * ε * (γ + 2 * β + δ * γ) ≤ δ * γ ^ 2 / 2 := by linarith
      have h2 : 0 < δ * γ ^ 2 := by positivity
      linarith
    have : 0 < (β / γ + δ / 2) * (γ - 2 * ε) - (β + ε) := by
      rw [hdiff]; exact div_pos hnum_pos (by linarith)
    linarith
  have hθ_pos : 0 < θ := div_pos (by linarith) hγ_sub_pos
  have hgap : δ / 2 < μ - θ := by linarith
  -- Extract threshold N0 from Propositions 4.8 and 5.5
  have hev := (Filter.eventually_ge_atTop 1).and ((prop_4_8 ε hε_pos).and (prop_5_5_asymp ε hε_pos))
  rcases Filter.eventually_atTop.mp hev with ⟨N0, hN0⟩
  -- Choose H0 large enough so that:
  -- (1) log(2*H) / (γ - 2ε) ≥ N0, so n = floor(...) + 1 ≥ N0
  -- (2) H^(μ - θ) ≥ exp(β + ε) * 2^θ
  set C : ℝ := Real.exp (β + ε) * (2 : ℝ) ^ θ
  have hC_pos : 0 < C := by positivity
  set H1 : ℕ := Nat.ceil (Real.exp ((γ - 2 * ε) * (N0 : ℝ))) + 1
  set H2 : ℕ := Nat.ceil (Real.exp (Real.log C / (δ / 2))) + 2
  refine ⟨hμ_pos, max H1 H2, fun p q hq hH_ge => ?_⟩
  set H : ℕ := max p.natAbs q.natAbs
  have hH_ge_H1 : H1 ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH_ge_H2 : H2 ≤ H := le_trans (le_max_right _ _) hH_ge
  have hH_ge_two : 2 ≤ H := le_trans (by omega : 2 ≤ H2) hH_ge_H2
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_gt_one : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
  have h2H_pos : (0 : ℝ) < 2 * (H : ℝ) := by linarith
  -- Choose n = floor(log(2H) / (γ - 2ε)) + 1
  set x : ℝ := Real.log (2 * (H : ℝ)) / (γ - 2 * ε)
  have hx_nonneg : 0 ≤ x := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hγ_sub_pos)
  set n : ℕ := Nat.floor x + 1
  have hn_gt_x : x < (n : ℝ) := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one x
  have hn_le_x1 : (n : ℝ) ≤ x + 1 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hx_nonneg]
  have hn_ge_N0 : N0 ≤ n := by
    have hexp_le : Real.exp ((γ - 2 * ε) * (N0 : ℝ)) ≤ (H : ℝ) := by
      have : (Nat.ceil (Real.exp ((γ - 2 * ε) * (N0 : ℝ))) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp ((γ - 2 * ε) * (N0 : ℝ))) ≤ H)
      exact le_trans (Nat.le_ceil _) this
    have hlog_ge : (γ - 2 * ε) * (N0 : ℝ) ≤ Real.log (2 * (H : ℝ)) := by
      have h1 : Real.exp ((γ - 2 * ε) * (N0 : ℝ)) ≤ 2 * (H : ℝ) := by linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hN0_le_x : (N0 : ℝ) ≤ x := by
      rw [le_div_iff₀ hγ_sub_pos]
      linarith
    have hN0_lt_n : (N0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hN0_le_x hn_gt_x
    exact_mod_cast le_of_lt hN0_lt_n
  obtain ⟨hn1, hmax_n, hlower_n, hupper_n⟩ := hN0 n hn_ge_N0
  have h2H_lt_exp : 2 * (H : ℝ) < Real.exp ((γ - 2 * ε) * (n : ℝ)) := by
    have h1 : Real.log (2 * (H : ℝ)) < (γ - 2 * ε) * (n : ℝ) := by
      have := (div_lt_iff₀ hγ_sub_pos).mp hn_gt_x
      linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log h2H_pos] at h2
  -- Show ‖W2 - p/q‖ ≥ exp(-(β + ε) * n) in both cases
  have hnorm_ge_exp : Real.exp (-(β + ε) * (n : ℝ)) ≤ ‖W2 - (p : ℚ_[2]) / (q : ℚ_[2])‖ := by
    set L : ℚ_[2] := (a_int n : ℚ_[2]) * W2 + (b_int n : ℚ_[2])
    set z : ℤ := a_int n * p + b_int n * q
    have hq_ne : (q : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hident : (a_int n : ℚ_[2]) * (q : ℚ_[2]) * (W2 - (p : ℚ_[2]) / (q : ℚ_[2])) =
        (q : ℚ_[2]) * L - (z : ℚ_[2]) := by
      simp only [L, z, Int.cast_add, Int.cast_mul]
      field_simp [hq_ne]
      ring
    by_cases hz : z = 0
    · -- Case B: z = 0 ⇒ (a_int n) * (W2 - p/q) = L
      have hL_eq : L = (a_int n : ℚ_[2]) * (W2 - (p : ℚ_[2]) / (q : ℚ_[2])) := by
        have h1 : (q : ℚ_[2]) * ((a_int n : ℚ_[2]) * (W2 - (p : ℚ_[2]) / (q : ℚ_[2]))) =
            (q : ℚ_[2]) * L := by
          rw [hz, Int.cast_zero, sub_zero] at hident
          linear_combination hident
        exact (mul_left_cancel₀ hq_ne h1).symm
      have ha_le1 : ‖(a_int n : ℚ_[2])‖ ≤ 1 := norm_intCast_padic_le_one (a_int n)
      calc Real.exp (-(β + ε) * (n : ℝ))
          ≤ ‖L‖ := hlower_n
        _ = ‖(a_int n : ℚ_[2])‖ * ‖W2 - (p : ℚ_[2]) / (q : ℚ_[2])‖ := by rw [hL_eq, norm_mul]
        _ ≤ 1 * ‖W2 - (p : ℚ_[2]) / (q : ℚ_[2])‖ :=
            mul_le_mul_of_nonneg_right ha_le1 (norm_nonneg _)
        _ = ‖W2 - (p : ℚ_[2]) / (q : ℚ_[2])‖ := one_mul _
    · -- Case A: z ≠ 0 ⇒ ultrametric dominance
      have habs_z : |(z : ℝ)| ≤ 2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)) := by
        have hz_r : (z : ℝ) = (a_int n : ℝ) * (p : ℝ) + (b_int n : ℝ) * (q : ℝ) := by
          simp only [z]; push_cast; rfl
        rw [hz_r]
        have hp_le : |(p : ℝ)| ≤ (H : ℝ) := by
          have h1 : (p.natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_max_left p.natAbs q.natAbs
          have h2 : |(p : ℝ)| = (p.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          linarith
        have hq_le : |(q : ℝ)| ≤ (H : ℝ) := by
          have h1 : (q.natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_max_right p.natAbs q.natAbs
          have h2 : |(q : ℝ)| = (q.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          linarith
        have ha_le : |(a_int n : ℝ)| ≤ Real.exp ((α + ε) * (n : ℝ)) :=
          le_trans (le_max_left _ _) hmax_n
        have hb_le : |(b_int n : ℝ)| ≤ Real.exp ((α + ε) * (n : ℝ)) :=
          le_trans (le_max_right _ _) hmax_n
        calc |(a_int n : ℝ) * (p : ℝ) + (b_int n : ℝ) * (q : ℝ)|
            ≤ |(a_int n : ℝ) * (p : ℝ)| + |(b_int n : ℝ) * (q : ℝ)| := abs_add_le _ _
          _ = |(a_int n : ℝ)| * |(p : ℝ)| + |(b_int n : ℝ)| * |(q : ℝ)| := by rw [abs_mul, abs_mul]
          _ ≤ Real.exp ((α + ε) * (n : ℝ)) * (H : ℝ) + Real.exp ((α + ε) * (n : ℝ)) * (H : ℝ) :=
              add_le_add (mul_le_mul ha_le hp_le (abs_nonneg _) (le_of_lt (Real.exp_pos _)))
                (mul_le_mul hb_le hq_le (abs_nonneg _) (le_of_lt (Real.exp_pos _)))
          _ = 2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)) := by ring
      have hz_abs_pos : 0 < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz)
      have hz_norm_ge : (2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)))⁻¹ ≤ ‖(z : ℚ_[2])‖ :=
        le_trans (inv_anti₀ hz_abs_pos habs_z) (norm_intCast_padic_ge_inv_abs hz)
      have hqL_lt : ‖(q : ℚ_[2]) * L‖ < ‖-(z : ℚ_[2])‖ := by
        rw [norm_neg, norm_mul]
        have hq_le1 : ‖(q : ℚ_[2])‖ ≤ 1 := norm_intCast_padic_le_one q
        have hqL_le : ‖(q : ℚ_[2])‖ * ‖L‖ ≤ Real.exp (-(β - ε) * (n : ℝ)) := by
          calc ‖(q : ℚ_[2])‖ * ‖L‖ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right hq_le1 (norm_nonneg _)
            _ = ‖L‖ := one_mul _
            _ ≤ Real.exp (-(β - ε) * (n : ℝ)) := hupper_n
        have hexp_lt : Real.exp (-(β - ε) * (n : ℝ)) <
            (2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)))⁻¹ := by
          rw [← one_div, lt_div_iff₀ (by positivity)]
          have hexp_mul_lt : Real.exp (-(β - ε) * (n : ℝ)) * (2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ))) < 1 := by
            have hmul : 2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)) <
                Real.exp ((γ - 2 * ε) * (n : ℝ)) * Real.exp ((α + ε) * (n : ℝ)) :=
              mul_lt_mul_of_pos_right h2H_lt_exp (Real.exp_pos _)
            have hmul2 := mul_lt_mul_of_pos_left hmul (Real.exp_pos (-(β - ε) * (n : ℝ)))
            refine lt_of_lt_of_eq hmul2 ?_
            rw [← Real.exp_add, ← Real.exp_add]
            have hzero : -(β - ε) * (n : ℝ) + ((γ - 2 * ε) * (n : ℝ) + (α + ε) * (n : ℝ)) = 0 := by
              simp only [γ]; ring
            rw [hzero, Real.exp_zero]
          exact hexp_mul_lt
        exact lt_of_le_of_lt hqL_le (lt_of_lt_of_le hexp_lt hz_norm_ge)
      have hdom : ‖(a_int n : ℚ_[2]) * (q : ℚ_[2]) * (W2 - (p : ℚ_[2]) / (q : ℚ_[2]))‖ =
          ‖(z : ℚ_[2])‖ := by
        rw [hident, show (q : ℚ_[2]) * L - (z : ℚ_[2]) = -(z : ℚ_[2]) + (q : ℚ_[2]) * L by ring,
          norm_add_eq_left_of_lt hqL_lt, norm_neg]
      have haq_le1 : ‖(a_int n : ℚ_[2]) * (q : ℚ_[2])‖ ≤ 1 := by
        rw [norm_mul]
        exact mul_le_one₀ (norm_intCast_padic_le_one _) (norm_nonneg _) (norm_intCast_padic_le_one _)
      have h_exp_le : Real.exp (-(β + ε) * (n : ℝ)) ≤
          (2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)))⁻¹ := by
        have h1 : Real.exp (-(β + ε) * (n : ℝ)) ≤ Real.exp (-(β - ε) * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        refine le_trans h1 (le_of_lt ?_)
        rw [← one_div, lt_div_iff₀ (by positivity)]
        have hmul : 2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)) <
            Real.exp ((γ - 2 * ε) * (n : ℝ)) * Real.exp ((α + ε) * (n : ℝ)) :=
          mul_lt_mul_of_pos_right h2H_lt_exp (Real.exp_pos _)
        have hmul2 := mul_lt_mul_of_pos_left hmul (Real.exp_pos (-(β - ε) * (n : ℝ)))
        refine lt_of_lt_of_eq hmul2 ?_
        rw [← Real.exp_add, ← Real.exp_add]
        have hzero : -(β - ε) * (n : ℝ) + ((γ - 2 * ε) * (n : ℝ) + (α + ε) * (n : ℝ)) = 0 := by
          simp only [γ]; ring
        rw [hzero, Real.exp_zero]
      calc Real.exp (-(β + ε) * (n : ℝ))
          ≤ (2 * (H : ℝ) * Real.exp ((α + ε) * (n : ℝ)))⁻¹ := h_exp_le
        _ ≤ ‖(z : ℚ_[2])‖ := hz_norm_ge
        _ = ‖(a_int n : ℚ_[2]) * (q : ℚ_[2]) * (W2 - (p : ℚ_[2]) / (q : ℚ_[2]))‖ := hdom.symm
        _ = ‖(a_int n : ℚ_[2]) * (q : ℚ_[2])‖ * ‖W2 - (p : ℚ_[2]) / (q : ℚ_[2])‖ := norm_mul _ _
        _ ≤ 1 * ‖W2 - (p : ℚ_[2]) / (q : ℚ_[2])‖ :=
            mul_le_mul_of_nonneg_right haq_le1 (norm_nonneg _)
        _ = ‖W2 - (p : ℚ_[2]) / (q : ℚ_[2])‖ := one_mul _
  -- Finally, show H^(-μ) ≤ exp(-(β + ε) * n)
  refine le_trans ?_ hnorm_ge_exp
  have h1 : Real.exp (-(β + ε) * (x + 1)) ≤ Real.exp (-(β + ε) * (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  refine le_trans ?_ h1
  have hH_cast : (max (p.natAbs : ℝ) (q.natAbs : ℝ)) = (H : ℝ) := by
    simp only [H, Nat.cast_max]
  rw [hH_cast, Real.rpow_def_of_pos hH_pos]
  apply Real.exp_le_exp.mpr
  have hC_le_H : C ≤ (H : ℝ) ^ (δ / 2) := by
    have hlogC : Real.log C / (δ / 2) ≤ Real.log (H : ℝ) := by
      have hexp_le : Real.exp (Real.log C / (δ / 2)) ≤ (H : ℝ) := by
        have : (Nat.ceil (Real.exp (Real.log C / (δ / 2))) : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.log C / (δ / 2))) ≤ H)
        exact le_trans (Nat.le_ceil _) this
      have := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at this
    rw [Real.rpow_def_of_pos hH_pos, ← Real.exp_log hC_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hlogC (by linarith : 0 ≤ δ / 2)
    rwa [div_mul_cancel₀ _ (by linarith : δ / 2 ≠ 0)] at this
  have hlogC_le : Real.log C ≤ (δ / 2) * Real.log (H : ℝ) := by
    have := Real.log_le_log hC_pos hC_le_H
    rwa [Real.log_rpow hH_pos] at this
  have hlogC_eq : Real.log C = (β + ε) + θ * Real.log 2 := by
    simp only [C]
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity),
      Real.log_exp, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hx_eq : -(β + ε) * (x + 1) = -θ * Real.log (H : ℝ) - Real.log C := by
    rw [hlogC_eq]
    have hlog2H : Real.log (2 * (H : ℝ)) = Real.log 2 + Real.log (H : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hH_pos)
    simp only [x, θ]
    rw [hlog2H]
    field_simp [ne_of_gt hγ_sub_pos]
    ring
  rw [hx_eq]
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos hH_gt_one
  nlinarith

/-- **Section 6.2 (Summary)**: `twoAdicIrrationalityMeasure W2 ≤ ENNReal.ofReal (20 log 2 / (8 log 2 - 5))`. -/
theorem W2_irrationality_measure_le :
    twoAdicIrrationalityMeasure W2 ≤
      ENNReal.ofReal (20 * Real.log 2 / (8 * Real.log 2 - 5)) := by
  set μ0 : ℝ := 20 * Real.log 2 / (8 * Real.log 2 - 5)
  have hμ0_nonneg : 0 ≤ μ0 := le_of_lt (div_pos
    (mul_pos (by norm_num) (Real.log_pos (by norm_num))) eight_log_two_sub_five_pos)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hexp : IsTwoAdicIrrationalityExponent W2 (μ0 + (δ : ℝ)) :=
    isTwoAdicIrrationalityExponent_W2_of_gt (by linarith)
  have hmem : ENNReal.ofReal (μ0 + (δ : ℝ)) ∈
      { x : ENNReal | ∃ μ : ℝ, x = ENNReal.ofReal μ ∧ IsTwoAdicIrrationalityExponent W2 μ } :=
    ⟨μ0 + (δ : ℝ), rfl, hexp⟩
  calc twoAdicIrrationalityMeasure W2
      ≤ ENNReal.ofReal (μ0 + (δ : ℝ)) := csInf_le (OrderBot.bddBelow _) hmem
    _ = ENNReal.ofReal μ0 + ENNReal.ofReal (δ : ℝ) :=
        ENNReal.ofReal_add hμ0_nonneg (le_of_lt hδ_pos)
    _ = ENNReal.ofReal μ0 + (δ : ENNReal) := by
        rw [ENNReal.ofReal_coe_nnreal]

/-- **Theorem 1.1**:
    1. The Kubota–Leopoldt 2-adic Dirichlet beta value `β₂(4) = lim_{r→∞} β(4 - 2^r)` exists in `ℚ₂`.
    2. `β₂(4)` is irrational (`β₂(4) ∉ ℚ`).
    3. Its 2-adic irrationality measure satisfies
       `μ(β₂(4)) ≤ (20 log 2) / (8 log 2 - 5) < 25.4284`. -/
theorem theorem_1_1 :
    Filter.Tendsto beta2At4Seq Filter.atTop (nhds beta2At4) ∧
    (∀ r : ℚ, beta2At4 ≠ (r : ℚ_[2])) ∧
    twoAdicIrrationalityMeasure beta2At4 ≤
      ENNReal.ofReal (20 * Real.log 2 / (8 * Real.log 2 - 5)) ∧
    20 * Real.log 2 / (8 * Real.log 2 - 5) < 25.4284 := by
  refine ⟨beta2At4Seq_tendsto, irrational_beta2At4_of_W2 W2_irrational, ?_, mu_bound_lt⟩
  rw [twoAdicIrrationalityMeasure_beta2At4_eq_W2]
  exact W2_irrationality_measure_le

end Irrationality2adicBeta4
