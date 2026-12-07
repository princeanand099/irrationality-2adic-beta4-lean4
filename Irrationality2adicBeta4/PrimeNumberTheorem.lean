import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open scoped Real Complex Topology BigOperators
open Complex MeasureTheory Filter Set ArithmeticFunction

namespace Irrationality2adicBeta4

/-!
# Prime Number Theorem (Newman–Korevaar–Zagier Proof)

This file provides a completely self-contained, unconditional proof of the Prime Number Theorem
in Chebyshev's form:
  `Filter.Tendsto (fun x : ℝ => Chebyshev.theta x / x) Filter.atTop (nhds 1)`
and the upper bound needed for Proposition 4.8:
  `∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, Chebyshev.theta (n : ℝ) ≤ (1 + ε) * (n : ℝ)`.
-/

section NewmanTauberian

/-! ### Part 1: Contour-integral Cauchy identity on right half-disk ∪ left rectangle -/

private lemma exp_pi_div_two_mul_I : Complex.exp ((Real.pi / 2 : ℝ) * I) = I := by
  rw [Complex.exp_mul_I]
  simp

private lemma exp_neg_pi_div_two_mul_I : Complex.exp ((-Real.pi / 2 : ℝ) * I) = -I := by
  rw [Complex.exp_mul_I]
  have h1 : Complex.cos ((-Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, neg_div, Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero]
  have h2 : Complex.sin ((-Real.pi / 2 : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_sin, neg_div, Real.sin_neg, Real.sin_pi_div_two, Complex.ofReal_neg,
        Complex.ofReal_one]
  rw [h1, h2]
  ring

/-- Substitution for complex-valued interval integrals. -/
private lemma integral_comp_ofReal_mul_deriv {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (uIcc a b))
    (hg : ContinuousOn g (f '' uIcc a b)) :
    (∫ x in a..b, (f' x : ℂ) * g (f x)) = ∫ y in f a..f b, g y := by
  have hre : (∫ x in a..b, f' x * (g (f x)).re) = ∫ y in f a..f b, (g y).re := by
    simpa only [Function.comp_apply, mul_comm] using
      intervalIntegral.integral_comp_mul_deriv' hf hf' (Complex.continuous_re.comp_continuousOn hg)
  have him : (∫ x in a..b, f' x * (g (f x)).im) = ∫ y in f a..f b, (g y).im := by
    simpa only [Function.comp_apply, mul_comm] using
      intervalIntegral.integral_comp_mul_deriv' hf hf' (Complex.continuous_im.comp_continuousOn hg)
  have hcont_f : ContinuousOn f (uIcc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hint_lhs : IntervalIntegrable (fun x => (f' x : ℂ) * g (f x)) volume a b := by
    refine ((Complex.continuous_ofReal.comp_continuousOn hf').mul ?_).intervalIntegrable
    exact hg.comp hcont_f (mapsTo_image f _)
  have hint_rhs : IntervalIntegrable g volume (f a) (f b) := by
    have hsub : uIcc (f a) (f b) ⊆ f '' uIcc a b := by
      rcases le_total (f a) (f b) with h | h
      · rw [uIcc_of_le h]
        exact (isPreconnected_uIcc.image f hcont_f).Icc_subset
          (mem_image_of_mem f left_mem_uIcc) (mem_image_of_mem f right_mem_uIcc)
      · rw [uIcc_of_ge h]
        exact (isPreconnected_uIcc.image f hcont_f).Icc_subset
          (mem_image_of_mem f right_mem_uIcc) (mem_image_of_mem f left_mem_uIcc)
    exact (hg.mono hsub).intervalIntegrable
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_lhs,
        ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_rhs]
    simpa [Complex.reCLM_apply] using hre
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_lhs,
        ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_rhs]
    simpa [Complex.imCLM_apply] using him

/-- For a function `f` differentiable on an open set containing the closed right half-plane
`{z | 0 ≤ z.re}`, the integral over the right half-circle equals the integral
along the imaginary axis from `-iR` to `iR`. -/
private lemma integral_right_half_circle_eq_imag_axis {f : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I))) =
      I * (∫ y in (-R)..R, f (y * I)) := by
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < R →
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I))) -
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (ε * Complex.exp (θ * I)) * (ε * Complex.exp (θ * I))) -
      I * (∫ y in ε..R, f (y * I)) - I * (∫ y in (-R)..(-ε), f (y * I)) = 0 := by
    intro ε hε hεR
    set F : ℂ → ℂ := fun w => f (Complex.exp w) * Complex.exp w
    have hF_diff : DifferentiableOn ℂ F (uIcc (Real.log ε) (Real.log R) ×ℂ uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      intro w hw
      have hre_exp : 0 ≤ (Complex.exp w).re := by
        rw [Complex.exp_re]
        have him : w.im ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          have h2 : w.im ∈ uIcc (-Real.pi / 2) (Real.pi / 2) := hw.2
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at h2
          exact ⟨by linarith [h2.1], h2.2⟩
        exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc him)
      have h_at : DifferentiableAt ℂ F w := by
        have hf_at : DifferentiableAt ℂ f (Complex.exp w) :=
          hf.differentiableAt (hU.mem_nhds (hsub hre_exp))
        exact (hf_at.comp w Complex.differentiableAt_exp).mul Complex.differentiableAt_exp
      exact h_at.differentiableWithinAt
    set z₀ : ℂ := Real.log ε + (-Real.pi / 2 : ℝ) * I
    set w₀ : ℂ := Real.log R + (Real.pi / 2 : ℝ) * I
    have hz_re : z₀.re = Real.log ε := by simp [z₀]
    have hz_im : z₀.im = -Real.pi / 2 := by simp [z₀]
    have hw_re : w₀.re = Real.log R := by simp [w₀]
    have hw_im : w₀.im = Real.pi / 2 := by simp [w₀]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₀ w₀ (by
      simpa only [hz_re, hz_im, hw_re, hw_im] using hF_diff)
    simp only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul] at hrect
    have h_right : (∫ y in (-Real.pi / 2)..(Real.pi / 2), F (Real.log R + y * I)) =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [F, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
    have h_left : (∫ y in (-Real.pi / 2)..(Real.pi / 2), F (Real.log ε + y * I)) =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (ε * Complex.exp (θ * I)) * (ε * Complex.exp (θ * I)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [F, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hε]
    have h_top : (∫ x in Real.log ε..Real.log R, F (x + ((Real.pi / 2 : ℝ) : ℂ) * I)) =
        I * (∫ y in ε..R, f (y * I)) := by
      have h1 : (∫ x in Real.log ε..Real.log R, F (x + ((Real.pi / 2 : ℝ) : ℂ) * I)) =
          I * (∫ x in Real.log ε..Real.log R, (Real.exp x : ℂ) * f ((Real.exp x : ℝ) * I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [F, Complex.exp_add, exp_pi_div_two_mul_I, ← Complex.ofReal_exp]
        ring
      rw [h1]
      congr 1
      have hcont : ContinuousOn (fun y : ℝ => f (y * I)) (uIcc ε R) :=
        hf.continuousOn.comp (continuous_ofReal.mul continuous_const).continuousOn
          (fun y _ => hsub (by simp))
      have hsub_int := integral_comp_ofReal_mul_deriv
        (a := Real.log ε) (b := Real.log R)
        (f := Real.exp) (f' := Real.exp) (g := fun y : ℝ => f (y * I))
        (fun x _ => Real.hasDerivAt_exp x) (Real.continuous_exp.continuousOn)
        (by
          refine hcont.mono ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [Set.uIcc_of_le hεR.le]
          rw [Set.uIcc_of_le (Real.log_le_log hε hεR.le)] at hx
          exact ⟨(Real.exp_log hε) ▸ Real.exp_le_exp.mpr hx.1,
                 (Real.exp_log hR) ▸ Real.exp_le_exp.mpr hx.2⟩)
      rw [Real.exp_log hε, Real.exp_log hR] at hsub_int
      exact hsub_int
    have h_bot : (∫ x in Real.log ε..Real.log R, F (x + ((-Real.pi / 2 : ℝ) : ℂ) * I)) =
        -(I * (∫ y in (-R)..(-ε), f (y * I))) := by
      have h1 : (∫ x in Real.log ε..Real.log R, F (x + ((-Real.pi / 2 : ℝ) : ℂ) * I)) =
          (-I) * (∫ x in Real.log ε..Real.log R, (Real.exp x : ℂ) * f ((-(Real.exp x) : ℝ) * I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [F, Complex.exp_add, exp_neg_pi_div_two_mul_I, ← Complex.ofReal_exp,
            Complex.ofReal_neg]
        ring_nf
      rw [h1]
      have hcont : ContinuousOn (fun y : ℝ => f ((-y : ℝ) * I)) (uIcc ε R) :=
        hf.continuousOn.comp
          ((continuous_ofReal.comp continuous_neg).mul continuous_const).continuousOn
          (fun y _ => hsub (by simp))
      have hsub_int := integral_comp_ofReal_mul_deriv
        (a := Real.log ε) (b := Real.log R)
        (f := Real.exp) (f' := Real.exp) (g := fun y : ℝ => f ((-y : ℝ) * I))
        (fun x _ => Real.hasDerivAt_exp x) (Real.continuous_exp.continuousOn)
        (by
          refine hcont.mono ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [Set.uIcc_of_le hεR.le]
          rw [Set.uIcc_of_le (Real.log_le_log hε hεR.le)] at hx
          exact ⟨(Real.exp_log hε) ▸ Real.exp_le_exp.mpr hx.1,
                 (Real.exp_log hR) ▸ Real.exp_le_exp.mpr hx.2⟩)
      rw [Real.exp_log hε, Real.exp_log hR] at hsub_int
      rw [hsub_int]
      have h3 : (∫ y in ε..R, f ((-y : ℝ) * I)) = ∫ y in (-R)..(-ε), f (y * I) :=
        intervalIntegral.integral_comp_neg (f := fun y : ℝ => f (y * I))
      rw [h3]
      ring
    rw [h_right, h_left, h_top, h_bot] at hrect
    linear_combination hrect
  have hcont_f : ContinuousOn f U := hf.continuousOn
  have hcont_axis : ContinuousOn (fun y : ℝ => f (y * I)) (uIcc (-R) R) :=
    hcont_f.comp (continuous_ofReal.mul continuous_const).continuousOn (fun y _ => hsub (by simp))
  have hint_axis : IntervalIntegrable (fun y : ℝ => f (y * I)) volume (-R) R :=
    hcont_axis.intervalIntegrable
  have hf_at0 : ContinuousAt f 0 := hcont_f.continuousAt (hU.mem_nhds (hsub (by simp)))
  obtain ⟨r₀, hr₀_pos, hbound⟩ : ∃ r₀ > 0, ∀ z, ‖z‖ ≤ r₀ → ‖f z‖ ≤ ‖f 0‖ + 1 := by
    have hmem : {z | dist (f z) (f 0) < 1} ∈ 𝓝 (0 : ℂ) :=
      hf_at0.eventually (Metric.ball_mem_nhds (f 0) zero_lt_one)
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨r₀ / 2, half_pos hr₀, fun z hz => ?_⟩
    have hz' : z ∈ Metric.ball 0 r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hlt : ‖f z - f 0‖ < 1 := by
      have hdist : dist (f z) (f 0) < 1 := hball hz'
      rwa [Complex.dist_eq] at hdist
    have := norm_sub_norm_le (f z) (f 0)
    linarith
  have h_small_arc : Tendsto (fun ε : ℝ =>
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (ε * Complex.exp (θ * I)) * (ε * Complex.exp (θ * I))))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hpos : 0 < (‖f 0‖ + 1) * Real.pi + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀_pos (div_pos hη hpos))] with ε hε
    rw [dist_zero_right, norm_mul, Complex.norm_I, one_mul]
    have hε_pos : 0 < ε := hε.1
    have hε_r₀ : ε ≤ r₀ := (hε.2.trans_le (min_le_left _ _)).le
    have hε_η : ε < η / ((‖f 0‖ + 1) * Real.pi + 1) := hε.2.trans_le (min_le_right _ _)
    have hle : ‖∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        f (ε * Complex.exp (θ * I)) * (ε * Complex.exp (θ * I))‖ ≤
        ((‖f 0‖ + 1) * ε) * |Real.pi / 2 - (-Real.pi / 2)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_norm : ‖(ε : ℂ) * Complex.exp (θ * I)‖ ≤ r₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hε_r₀
      exact mul_le_mul_of_nonneg_right (hbound _ hz_norm) hε_pos.le
    have habs : |Real.pi / 2 - (-Real.pi / 2)| = Real.pi := by
      rw [show Real.pi / 2 - (-Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [habs] at hle
    calc ‖∫ θ in (-Real.pi / 2)..(Real.pi / 2),
            f (ε * Complex.exp (θ * I)) * (ε * Complex.exp (θ * I))‖
        ≤ (‖f 0‖ + 1) * ε * Real.pi := hle
      _ = ε * ((‖f 0‖ + 1) * Real.pi) := by ring
      _ < ε * ((‖f 0‖ + 1) * Real.pi + 1) := by nlinarith
      _ < η := (lt_div_iff₀ hpos).mp hε_η
  have h_axis_lim : Tendsto (fun ε : ℝ =>
      I * (∫ y in ε..R, f (y * I)) + I * (∫ y in (-R)..(-ε), f (y * I)))
      (𝓝[>] 0) (𝓝 (I * (∫ y in (-R)..R, f (y * I)))) := by
    have hsplit : ∀ ε : ℝ, 0 < ε → ε < R →
        (∫ y in ε..R, f (y * I)) + (∫ y in (-R)..(-ε), f (y * I)) =
        (∫ y in (-R)..R, f (y * I)) - (∫ y in (-ε)..ε, f (y * I)) := by
      intro ε hε hεR
      have h1 : (∫ y in (-R)..(-ε), f (y * I)) + (∫ y in (-ε)..ε, f (y * I)) =
          ∫ y in (-R)..ε, f (y * I) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_axis.mono_set (uIcc_subset_uIcc (by simp) (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)))
          (hint_axis.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)
            (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)))
      have h2 : (∫ y in (-R)..ε, f (y * I)) + (∫ y in ε..R, f (y * I)) =
          ∫ y in (-R)..R, f (y * I) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_axis.mono_set (uIcc_subset_uIcc (by simp) (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)))
          (hint_axis.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith) (by simp)))
      linear_combination h1 + h2
    have h_mid : Tendsto (fun ε : ℝ => ∫ y in (-ε)..ε, f (y * I)) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hpos : 0 < 2 * (‖f 0‖ + 1) + 1 := by positivity
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀_pos (div_pos hη hpos))] with ε hε
      rw [dist_zero_right]
      have hε_pos : 0 < ε := hε.1
      have hε_r₀ : ε ≤ r₀ := (hε.2.trans_le (min_le_left _ _)).le
      have hε_η : ε < η / (2 * (‖f 0‖ + 1) + 1) := hε.2.trans_le (min_le_right _ _)
      have hle : ‖∫ y in (-ε)..ε, f (y * I)‖ ≤ (‖f 0‖ + 1) * |ε - (-ε)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [uIoc_of_le (by linarith)] at hy
        refine hbound (y * I) ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [show ε - (-ε) = 2 * ε by ring, abs_of_pos (by linarith)] at hle
      calc ‖∫ y in (-ε)..ε, f (y * I)‖
          ≤ (‖f 0‖ + 1) * (2 * ε) := hle
        _ = ε * (2 * (‖f 0‖ + 1)) := by ring
        _ < ε * (2 * (‖f 0‖ + 1) + 1) := by nlinarith
        _ < η := (lt_div_iff₀ hpos).mp hε_η
    have h_ev : (fun ε : ℝ => I * (∫ y in ε..R, f (y * I)) + I * (∫ y in (-R)..(-ε), f (y * I))) =ᶠ[𝓝[>] 0]
        fun ε : ℝ => I * ((∫ y in (-R)..R, f (y * I)) - (∫ y in (-ε)..ε, f (y * I))) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      rw [← mul_add, hsplit ε hε.1 hε.2]
    refine Tendsto.congr' h_ev.symm ?_
    have := (tendsto_const_nhds (x := ∫ y in (-R)..R, f (y * I))).sub h_mid
    simpa only [sub_zero] using this.const_mul I
  have h_const : Tendsto (fun ε : ℝ =>
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I))) -
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (ε * Complex.exp (θ * I)) * (ε * Complex.exp (θ * I))) -
      (I * (∫ y in ε..R, f (y * I)) + I * (∫ y in (-R)..(-ε), f (y * I))))
      (𝓝[>] 0) (𝓝 (I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I))) -
        0 - I * (∫ y in (-R)..R, f (y * I)))) :=
    ((tendsto_const_nhds.sub h_small_arc).sub h_axis_lim)
  have h_zero : Tendsto (fun ε : ℝ =>
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I))) -
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (ε * Complex.exp (θ * I)) * (ε * Complex.exp (θ * I))) -
      (I * (∫ y in ε..R, f (y * I)) + I * (∫ y in (-R)..(-ε), f (y * I))))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    have := h_eps ε hε.1 hε.2
    linear_combination -this
  have heq := tendsto_nhds_unique h_const h_zero
  linear_combination heq

/-- Integral of `1/z` along the three outer edges of the left rectangle `[-δ, 0] × [-R, R]`
equals `π * I`. -/
private lemma integral_inv_left_rect_outer {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    (∫ x in (-δ)..0, ((x : ℂ) + (-R : ℝ) * I)⁻¹) -
    (∫ x in (-δ)..0, ((x : ℂ) + (R : ℝ) * I)⁻¹) -
    I * (∫ y in (-R)..R, ((-δ : ℝ) + (y : ℂ) * I)⁻¹) = Real.pi * I := by
  have hlog_deriv : ∀ z : ℂ, -z ∈ Complex.slitPlane →
      HasDerivAt (fun w : ℂ => Complex.log (-w)) z⁻¹ z := by
    intro z hz
    have hzne : z ≠ 0 := by
      intro h0
      rw [h0, neg_zero] at hz
      exact Complex.zero_notMem_slitPlane hz
    have h1 : HasDerivAt (fun w : ℂ => Complex.log (-w)) ((-z)⁻¹ * -1) z :=
      (Complex.hasDerivAt_log hz).comp z (hasDerivAt_neg z)
    have heq : (-z)⁻¹ * -1 = z⁻¹ := by field_simp [hzne]
    rwa [heq] at h1
  have hbot : (∫ x in (-δ)..0, ((x : ℂ) + (-R : ℝ) * I)⁻¹) =
      Complex.log (R * I) - Complex.log (δ + R * I) := by
    have hd : ∀ x ∈ uIcc (-δ) 0,
        HasDerivAt (fun t : ℝ => Complex.log (-((t : ℂ) + (-R : ℝ) * I)))
          (((x : ℂ) + (-R : ℝ) * I)⁻¹) x := by
      intro x _
      have hslit : -((x : ℂ) + (-R : ℝ) * I) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        right
        simp [hR.ne']
      have hinner : HasDerivAt (fun t : ℝ => (t : ℂ) + (-R : ℝ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((-R : ℝ) * I)
      have h2 := (((hlog_deriv _ hslit).hasFDerivAt.restrictScalars ℝ).comp x hinner.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using h2
    have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + (-R : ℝ) * I)⁻¹) (uIcc (-δ) 0) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · exact (continuous_ofReal.add continuous_const).continuousOn
      · intro x _ h0
        have := congr_arg Complex.im h0
        simp at this
        linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    rw [hftc]
    congr 1
    · congr 1; simp
    · congr 1; simp; ring
  have htop : (∫ x in (-δ)..0, ((x : ℂ) + (R : ℝ) * I)⁻¹) =
      Complex.log (-(R * I)) - Complex.log (δ - R * I) := by
    have hd : ∀ x ∈ uIcc (-δ) 0,
        HasDerivAt (fun t : ℝ => Complex.log (-((t : ℂ) + (R : ℝ) * I)))
          (((x : ℂ) + (R : ℝ) * I)⁻¹) x := by
      intro x _
      have hslit : -((x : ℂ) + (R : ℝ) * I) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        right
        simp [hR.ne']
      have hinner : HasDerivAt (fun t : ℝ => (t : ℂ) + (R : ℝ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((R : ℝ) * I)
      have h2 := (((hlog_deriv _ hslit).hasFDerivAt.restrictScalars ℝ).comp x hinner.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using h2
    have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + (R : ℝ) * I)⁻¹) (uIcc (-δ) 0) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · exact (continuous_ofReal.add continuous_const).continuousOn
      · intro x _ h0
        have := congr_arg Complex.im h0
        simp at this
        linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    rw [hftc]
    congr 1
    · congr 1; simp
    · congr 1; simp; ring
  have hleft : I * (∫ y in (-R)..R, ((-δ : ℝ) + (y : ℂ) * I)⁻¹) =
      Complex.log (δ - R * I) - Complex.log (δ + R * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ y ∈ uIcc (-R) R,
        HasDerivAt (fun t : ℝ => Complex.log (-((-δ : ℝ) + (t : ℂ) * I)))
          (I * ((-δ : ℝ) + (y : ℂ) * I)⁻¹) y := by
      intro y _
      have hslit : -((-δ : ℝ) + (y : ℂ) * I) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        simp [hδ]
      have hinner : HasDerivAt (fun t : ℝ => ((-δ : ℝ) : ℂ) + (t : ℂ) * I) I y := by
        have := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa using this.const_add ((-δ : ℝ) : ℂ)
      have h2 := (((hlog_deriv _ hslit).hasFDerivAt.restrictScalars ℝ).comp y hinner.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, mul_comm] using h2
    have hcont : ContinuousOn (fun y : ℝ => I * ((-δ : ℝ) + (y : ℂ) * I)⁻¹) (uIcc (-R) R) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_)
      · exact (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      · intro y _ h0
        have := congr_arg Complex.re h0
        simp at this
        linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    rw [hftc]
    congr 1 <;> (congr 1; simp; ring)
  rw [hbot, htop, hleft]
  have hlog_pos : Complex.log (R * I) = Real.log R + (Real.pi / 2 : ℝ) * I := by
    rw [Complex.log_mul (by exact_mod_cast hR.ne') Complex.I_ne_zero]
    · rw [Complex.ofReal_log hR.le, Complex.log_I]
      push_cast; ring
    · rw [Complex.arg_ofReal_of_nonneg hR.le, Complex.arg_I]
      constructor <;> linarith [Real.pi_pos]
  have hlog_neg : Complex.log (-(R * I)) = Real.log R - (Real.pi / 2 : ℝ) * I := by
    have heq : -((R : ℂ) * I) = (R : ℂ) * (-I) := by ring
    rw [heq, Complex.log_mul (by exact_mod_cast hR.ne') (neg_ne_zero.mpr Complex.I_ne_zero)]
    · rw [Complex.ofReal_log hR.le, Complex.log_neg_I]
      push_cast; ring
    · rw [Complex.arg_ofReal_of_nonneg hR.le, Complex.arg_neg_I]
      constructor <;> linarith [Real.pi_pos]
  rw [hlog_pos, hlog_neg]
  push_cast
  ring

/-- Cauchy integral formula on the D-shaped contour (right half-circle of radius `R` union
the three outer sides of the left rectangle `[-δ, 0] × [-R, R]`). -/
private lemma cauchy_half_disk_left_rect {F : ℂ → ℂ} {U : Set ℂ} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hU : IsOpen U) (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hrect_sub : uIcc (-δ) 0 ×ℂ uIcc (-R) R ⊆ U)
    (hF : DifferentiableOn ℂ F U) :
    2 * Real.pi * I * F 0 =
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), F (R * Complex.exp (θ * I))) +
      (∫ x in (-δ)..0, F ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) -
      (∫ x in (-δ)..0, F ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) -
      I * (∫ y in (-R)..R, F ((-δ : ℝ) + (y : ℂ) * I) / ((-δ : ℝ) + (y : ℂ) * I)) := by
  set q : ℂ → ℂ := dslope F 0
  have hq : DifferentiableOn ℂ q U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds (hsub (by simp)))).mpr hF
  have hright := integral_right_half_circle_eq_imag_axis hR hU hsub hq
  set z₀ : ℂ := (-δ : ℝ) + (-R : ℝ) * I
  set w₀ : ℂ := (0 : ℝ) + (R : ℝ) * I
  have hz_re : z₀.re = -δ := by simp [z₀]
  have hz_im : z₀.im = -R := by simp [z₀]
  have hw_re : w₀.re = 0 := by simp [w₀]
  have hw_im : w₀.im = R := by simp [w₀]
  have hleft_rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn q z₀ w₀ (by
    simpa only [hz_re, hz_im, hw_re, hw_im] using hq.mono hrect_sub)
  simp only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul, Complex.ofReal_zero, zero_add] at hleft_rect
  have hsum :
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), q (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I))) +
      (∫ x in (-δ)..0, q ((x : ℂ) + (-R : ℝ) * I)) -
      (∫ x in (-δ)..0, q ((x : ℂ) + (R : ℝ) * I)) -
      I * (∫ y in (-R)..R, q ((-δ : ℝ) + (y : ℂ) * I)) = 0 := by
    linear_combination hleft_rect + hright
  have h_arc : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      q (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I))) =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), F (R * Complex.exp (θ * I))) - Real.pi * F 0 := by
    have hcongr : ∀ θ ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
        q (R * Complex.exp (θ * I)) * (R * Complex.exp (θ * I)) = F (R * Complex.exp (θ * I)) - F 0 := by
      intro θ _
      have hne : (R : ℂ) * Complex.exp (θ * I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hR.ne') (Complex.exp_ne_zero _)
      simp only [q, dslope_of_ne _ hne, slope_def_field, sub_zero]
      exact div_mul_cancel₀ _ hne
    rw [intervalIntegral.integral_congr hcongr]
    have hcont : ContinuousOn (fun θ : ℝ => F (R * Complex.exp (θ * I))) (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      refine hF.continuousOn.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const))).continuousOn ?_
      intro θ hθ
      refine hsub ?_
      change 0 ≤ ((R : ℂ) * Complex.exp (θ * I)).re
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hθ' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc hθ')
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  have h_bot : (∫ x in (-δ)..0, q ((x : ℂ) + (-R : ℝ) * I)) =
      (∫ x in (-δ)..0, F ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) -
      F 0 * (∫ x in (-δ)..0, ((x : ℂ) + (-R : ℝ) * I)⁻¹) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (-R : ℝ) * I ≠ 0 := fun x h0 => by
      have := congr_arg Complex.im h0; simp at this; linarith
    have hcongr : ∀ x ∈ uIcc (-δ) 0,
        q ((x : ℂ) + (-R : ℝ) * I) =
        F ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I) - F 0 * ((x : ℂ) + (-R : ℝ) * I)⁻¹ := by
      intro x _
      dsimp only [q]
      rw [dslope_of_ne _ (hne x), slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]
    rw [intervalIntegral.integral_congr hcongr]
    have hc1 : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) (uIcc (-δ) 0) := by
      refine ContinuousOn.div ?_ (continuous_ofReal.add continuous_const).continuousOn (fun x _ => hne x)
      refine hF.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn ?_
      intro x hx
      exact hrect_sub ⟨by simpa using hx, by simp [hR.le]⟩
    have hc2 : ContinuousOn (fun x : ℝ => F 0 * ((x : ℂ) + (-R : ℝ) * I)⁻¹) (uIcc (-δ) 0) :=
      continuousOn_const.mul ((continuous_ofReal.add continuous_const).continuousOn.inv₀ (fun x _ => hne x))
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
        intervalIntegral.integral_const_mul]
  have h_top : (∫ x in (-δ)..0, q ((x : ℂ) + (R : ℝ) * I)) =
      (∫ x in (-δ)..0, F ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) -
      F 0 * (∫ x in (-δ)..0, ((x : ℂ) + (R : ℝ) * I)⁻¹) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (R : ℝ) * I ≠ 0 := fun x h0 => by
      have := congr_arg Complex.im h0; simp at this; linarith
    have hcongr : ∀ x ∈ uIcc (-δ) 0,
        q ((x : ℂ) + (R : ℝ) * I) =
        F ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I) - F 0 * ((x : ℂ) + (R : ℝ) * I)⁻¹ := by
      intro x _
      dsimp only [q]
      rw [dslope_of_ne _ (hne x), slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]
    rw [intervalIntegral.integral_congr hcongr]
    have hc1 : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) (uIcc (-δ) 0) := by
      refine ContinuousOn.div ?_ (continuous_ofReal.add continuous_const).continuousOn (fun x _ => hne x)
      refine hF.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn ?_
      intro x hx
      exact hrect_sub ⟨by simpa using hx, by simp [hR.le]⟩
    have hc2 : ContinuousOn (fun x : ℝ => F 0 * ((x : ℂ) + (R : ℝ) * I)⁻¹) (uIcc (-δ) 0) :=
      continuousOn_const.mul ((continuous_ofReal.add continuous_const).continuousOn.inv₀ (fun x _ => hne x))
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
        intervalIntegral.integral_const_mul]
  have h_left : (∫ y in (-R)..R, q ((-δ : ℝ) + (y : ℂ) * I)) =
      (∫ y in (-R)..R, F ((-δ : ℝ) + (y : ℂ) * I) / ((-δ : ℝ) + (y : ℂ) * I)) -
      F 0 * (∫ y in (-R)..R, ((-δ : ℝ) + (y : ℂ) * I)⁻¹) := by
    have hne : ∀ y : ℝ, ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congr_arg Complex.re h0; simp at this; linarith
    have hcongr : ∀ y ∈ uIcc (-R) R,
        q ((-δ : ℝ) + (y : ℂ) * I) =
        F ((-δ : ℝ) + (y : ℂ) * I) / ((-δ : ℝ) + (y : ℂ) * I) - F 0 * ((-δ : ℝ) + (y : ℂ) * I)⁻¹ := by
      intro y _
      dsimp only [q]
      rw [dslope_of_ne _ (hne y), slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]
    rw [intervalIntegral.integral_congr hcongr]
    have hc1 : ContinuousOn (fun y : ℝ => F ((-δ : ℝ) + (y : ℂ) * I) / ((-δ : ℝ) + (y : ℂ) * I)) (uIcc (-R) R) := by
      refine ContinuousOn.div ?_ (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
        (fun y _ => hne y)
      refine hF.continuousOn.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn ?_
      intro y hy
      exact hrect_sub ⟨by simp [hδ.le], by simpa using hy⟩
    have hc2 : ContinuousOn (fun y : ℝ => F 0 * ((-δ : ℝ) + (y : ℂ) * I)⁻¹) (uIcc (-R) R) :=
      continuousOn_const.mul ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn.inv₀
        (fun y _ => hne y))
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
        intervalIntegral.integral_const_mul]
  rw [h_arc, h_bot, h_top, h_left] at hsum
  have hinv := integral_inv_left_rect_outer hδ hR
  linear_combination -hsum - F 0 * hinv

/-- Compactness helper: an open set containing `{z | 0 ≤ z.re}` contains `[-δ, 0] × [-R, R]`
for some `δ > 0`. -/
private lemma exists_delta_rect_subset {U : Set ℂ} {R : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U) :
    ∃ δ > 0, uIcc (-δ) 0 ×ℂ uIcc (-R) R ⊆ U := by
  set K : Set ℂ := (fun y : ℝ => (y : ℂ) * I) '' Icc (-R) R
  have hK_compact : IsCompact K :=
    isCompact_Icc.image (continuous_ofReal.mul continuous_const)
  have hK_sub : K ⊆ U := by
    rintro _ ⟨y, _, rfl⟩
    exact hsub (by simp)
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_compact.exists_thickening_subset_open hU hK_sub
  refine ⟨δ / 2, half_pos hδ_pos, fun z hz => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  have hre : z.re ∈ Icc (-δ / 2) 0 := by
    have := hz.1
    rw [Set.uIcc_of_le (by linarith)] at this
    exact ⟨by linarith [this.1], this.2⟩
  have him : z.im ∈ Icc (-R) R := by
    have := hz.2
    rw [Set.uIcc_of_le (by linarith)] at this
    exact this
  refine ⟨(z.im : ℂ) * I, ⟨z.im, him, rfl⟩, ?_⟩
  rw [Complex.dist_eq]
  have hdiff : z - (z.im : ℂ) * I = (z.re : ℂ) := by
    apply Complex.ext <;> simp
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre.2]
  linarith [hre.1]

/-- Finite Laplace transform `g_T(z) = ∫ t in Ioc 0 T, f t * exp (-z * t)` is entire. -/
private lemma finite_laplace_differentiable {f : ℝ → ℂ} {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ C) :
    Differentiable ℂ (fun z : ℂ => ∫ t in Ioc 0 T, f t * Complex.exp (-z * t)) := by
  intro z₀
  have hsub : Ioc 0 T ⊆ Ici 0 := fun t ht => ht.1.le
  have hf_meas' : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)) := hf_meas.mono_set hsub
  set μ := volume.restrict (Ioc 0 T)
  set F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-z * t)
  set F' : ℂ → ℝ → ℂ := fun z t => f t * (-(t : ℂ) * Complex.exp (-z * t))
  set B : ℝ → ℝ := fun _ => C * T * Real.exp ((‖z₀‖ + 1) * T)
  have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := z₀)
    (s := Metric.ball z₀ 1) (F := F) (F' := F') (bound := B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z =>
      hf_meas'.mul (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_ofReal))).aestronglyMeasurable)
    (by
      refine Integrable.mono' (integrable_const (C * Real.exp (‖z₀‖ * T)))
        (hf_meas'.mul (Complex.continuous_exp.comp
          ((continuous_const.mul continuous_ofReal))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, mul_zero, sub_zero]
        calc -z₀.re * t ≤ |z₀.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht.1.le
          _ ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z₀) ht.1.le
          _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
      exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hC)
    (hf_meas'.mul ((continuous_ofReal.neg).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      simp only [F', B, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
          Complex.norm_exp]
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := Metric.mem_ball.mp hz
        rw [Complex.dist_eq] at this
        have := norm_sub_norm_le z z₀
        linarith
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, mul_zero, sub_zero]
        calc -z.re * t ≤ |z.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht.1.le
          _ ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) ht.1.le
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hz_norm ht.2 ht.1.le (by positivity)
      calc ‖f t‖ * (t * Real.exp (-z * (t : ℂ)).re)
          ≤ C * (T * Real.exp ((‖z₀‖ + 1) * T)) :=
            mul_le_mul (hf_bdd t ht.1.le)
              (mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hT)
              (mul_nonneg ht.1.le (Real.exp_pos _).le) hC
        _ = C * T * Real.exp ((‖z₀‖ + 1) * T) := by ring)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        have := (hasDerivAt_neg z).mul_const (t : ℂ)
        simpa using this
      have h2 := h1.cexp
      simpa only [F, F', mul_comm (-(t : ℂ))] using h2.const_mul (f t))
  exact h_diff.2.differentiableAt

/-- Key algebraic identity on the circle `|z| = R`: `‖1 + (R e^{iθ})^2 / R^2‖ = 2 |cos θ|`. -/
private lemma norm_one_add_sq_div_sq_on_circle {R θ : ℝ} (hR : 0 < R) :
    ‖(1 : ℂ) + ((R : ℂ) * Complex.exp (θ * I)) ^ 2 / (R : ℂ) ^ 2‖ = 2 * |Real.cos θ| := by
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 : (1 : ℂ) + ((R : ℂ) * Complex.exp (θ * I)) ^ 2 / (R : ℂ) ^ 2 =
      Complex.exp (θ * I) * (Complex.exp (-(θ * I)) + Complex.exp (θ * I)) := by
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hRne), mul_add,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, sq]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Complex.exp (-(θ * I)) + Complex.exp (θ * I) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show -(θ * I) = -(θ : ℂ) * I by ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Newman's Tauberian Theorem** (Korevaar 1982 / Zagier 1997):
If `f : ℝ → ℂ` is measurable and bounded on `[0, ∞)`, and its Laplace transform
`z ↦ ∫ t in Ici 0, f t * exp (-z * t)` agrees on `{z | 0 < z.re}` with a function `g`
differentiable on an open set `U` containing `{z | 0 ≤ z.re}`, then
`∫ t in Ioc 0 T, f t → g 0` as `T → ∞`. -/
theorem newman_tauberian {f : ℝ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ C)
    (hU : IsOpen U) (hsub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ici 0, f t * Complex.exp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in Ioc 0 T, f t) atTop (nhds (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R : ℝ := max 1 (4 * (C + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCR : 2 * C / R < ε / 2 := by
    have h1 : 4 * (C + 1) / ε ≤ R := le_max_right _ _
    have h2 : 4 * (C + 1) ≤ R * ε := (div_le_iff₀ hε).mp h1
    rw [div_lt_iff₀ hR_pos]
    nlinarith
  obtain ⟨δ, hδ_pos, hrect_sub⟩ := exists_delta_rect_subset hR_pos hU hsub
  set G : ℂ → ℂ := fun z => g z * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hG_cont_bot : ContinuousOn (fun x : ℝ => G ((x : ℂ) + (-R : ℝ) * I)) (Icc (-δ) 0) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (-R : ℝ) * I ≠ 0 := fun x h0 => by
      have := congr_arg Complex.im h0; simp at this; linarith
    refine ContinuousOn.div ?_ (continuous_ofReal.add continuous_const).continuousOn (fun x _ => hne x)
    refine (hg_diff.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn ?_).mul
      (continuousOn_const.add (((continuous_ofReal.add continuous_const).pow 2).div_const _).continuousOn)
    intro x hx
    exact hrect_sub ⟨by simpa [Set.uIcc_of_le (by linarith : -δ ≤ 0)] using hx, by simp [hR_pos.le]⟩
  have hG_cont_top : ContinuousOn (fun x : ℝ => G ((x : ℂ) + (R : ℝ) * I)) (Icc (-δ) 0) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (R : ℝ) * I ≠ 0 := fun x h0 => by
      have := congr_arg Complex.im h0; simp at this; linarith
    refine ContinuousOn.div ?_ (continuous_ofReal.add continuous_const).continuousOn (fun x _ => hne x)
    refine (hg_diff.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn ?_).mul
      (continuousOn_const.add (((continuous_ofReal.add continuous_const).pow 2).div_const _).continuousOn)
    intro x hx
    exact hrect_sub ⟨by simpa [Set.uIcc_of_le (by linarith : -δ ≤ 0)] using hx, by simp [hR_pos.le]⟩
  have hG_cont_left : ContinuousOn (fun y : ℝ => G ((-δ : ℝ) + (y : ℂ) * I)) (Icc (-R) R) := by
    have hne : ∀ y : ℝ, ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congr_arg Complex.re h0; simp at this; linarith
    refine ContinuousOn.div ?_ (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun y _ => hne y)
    refine (hg_diff.continuousOn.comp
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn ?_).mul
      (continuousOn_const.add
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).pow 2).div_const _).continuousOn)
    intro y hy
    exact hrect_sub ⟨by simp [hδ_pos.le],
      by simpa [Set.uIcc_of_le (by linarith : -R ≤ R)] using hy⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont_bot
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont_top
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont_left
  set M : ℝ := max (max M₁ M₂) (max M₃ 0)
  have hM_nonneg : 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_err_lim : Tendsto (fun T : ℝ => (2 * M / T + 2 * R * M * Real.exp (-T * δ)) / (2 * Real.pi))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun T : ℝ => 2 * M / T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ => 2 * R * M * Real.exp (-T * δ)) atTop (nhds 0) := by
      have hexp : Tendsto (fun T : ℝ => Real.exp (-T * δ)) atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hlin : Tendsto (fun T : ℝ => -(T * δ)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ_pos)
        exact hlin.congr fun T => by ring
      simpa only [mul_zero] using hexp.const_mul (2 * R * M)
    have h3 := (h1.add h2).div_const (2 * Real.pi)
    simpa only [add_zero, zero_div] using h3
  have h_ev := (Metric.tendsto_nhds.mp h_err_lim) (ε / 2) (half_pos hε)
  filter_upwards [h_ev, eventually_gt_atTop (0 : ℝ)] with T hT_err hT_pos
  rw [Complex.dist_eq]
  set gT : ℂ → ℂ := fun z => ∫ t in Ioc 0 T, f t * Complex.exp (-z * t)
  have hgT_zero : gT 0 = ∫ t in Ioc 0 T, f t := by simp [gT]
  rw [← hgT_zero, norm_sub_rev]
  set K : ℂ → ℂ := fun z => Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hK_diff : Differentiable ℂ K :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul (T : ℂ))).mul
      (differentiable_const _ |>.add ((differentiable_id.pow 2).div_const _))
  have hK_zero : K 0 = 1 := by simp [K]
  have hcauchy_g := cauchy_half_disk_left_rect (F := fun z => g z * K z) hR_pos hδ_pos hU hsub hrect_sub
    (hg_diff.mul hK_diff.differentiableOn)
  simp only [hK_zero, mul_one] at hcauchy_g
  have hgT_diff : Differentiable ℂ gT := finite_laplace_differentiable hC hT_pos.le hf_meas hf_bdd
  have hcircle_gT : 2 * Real.pi * I * gT 0 =
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) +
      I * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) := by
    have hcif := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
      (R := R) hR_pos (f := fun z => gT z * K z) (c := 0) (s := ∅) countable_empty
      (hgT_diff.mul hK_diff).continuous.continuousOn
      (fun z _ => (hgT_diff.mul hK_diff).differentiableAt)
    simp only [sub_zero, smul_eq_mul, hK_zero, mul_one] at hcif
    have hci_eq : (∮ z in C(0, R), z⁻¹ * (gT z * K z)) =
        I * (∫ θ in (0 : ℝ)..(2 * Real.pi), gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) := by
      simp only [circleIntegral, circleMap, zero_add, deriv_circleMap, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hne : (R : ℂ) * Complex.exp (θ * I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hR_pos.ne') (Complex.exp_ne_zero _)
      have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
      field_simp [hne, hRne]
    rw [hci_eq] at hcif
    have hper : Function.Periodic (fun θ : ℝ => gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I)))
        (2 * Real.pi) := by
      intro θ
      have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.exp_two_pi_mul_I, mul_one]
      simp only [hexp]
    have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) =
        ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I)) := by
      have := hper.intervalIntegral_add_eq (-Real.pi / 2) 0
      simpa only [zero_add, show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring] using this.symm
    rw [hshift] at hcif
    have hcont_gTK : Continuous (fun θ : ℝ => gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) :=
      (hgT_diff.mul hK_diff).continuous.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_gTK.intervalIntegrable (μ := volume) (-Real.pi / 2) (Real.pi / 2))
      (hcont_gTK.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
    rw [← hsplit, mul_add] at hcif
    linear_combination -hcif
  have hcont_gK_right : ContinuousOn (fun θ : ℝ => g (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I)))
      (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
    refine (hg_diff.continuousOn.comp
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const))).continuousOn ?_).mul
      (hK_diff.continuous.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const)))).continuousOn
    intro θ hθ
    refine hsub ?_
    change 0 ≤ ((R : ℂ) * Complex.exp (θ * I)).re
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hθ' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    exact mul_nonneg hR_pos.le (Real.cos_nonneg_of_mem_Icc hθ')
  have hcont_gTK_right : ContinuousOn (fun θ : ℝ => gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I)))
      (uIcc (-Real.pi / 2) (Real.pi / 2)) :=
    ((hgT_diff.mul hK_diff).continuous.comp
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const)))).continuousOn
  have hdiff_formula : 2 * Real.pi * I * (g 0 - gT 0) =
      I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))) +
      (∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))) -
      (∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I))) -
      I * (∫ y in (-R)..R, G ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (T * ((-δ : ℝ) + (y : ℂ) * I))) -
      I * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) := by
    have hsub_int : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))) =
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), g (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) -
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))) := by
      rw [← intervalIntegral.integral_sub hcont_gK_right.intervalIntegrable hcont_gTK_right.intervalIntegrable]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    have hG_eq : ∀ z : ℂ, g z * K z / z = G z * Complex.exp (T * z) := fun z => by
      dsimp only [G, K]; ring
    have hc1 : (∫ x in (-δ)..0, g ((x : ℂ) + (-R : ℝ) * I) * K ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) =
        ∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I)) :=
      intervalIntegral.integral_congr fun x _ => hG_eq _
    have hc2 : (∫ x in (-δ)..0, g ((x : ℂ) + (R : ℝ) * I) * K ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) =
        ∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I)) :=
      intervalIntegral.integral_congr fun x _ => hG_eq _
    have hc3 : (∫ y in (-R)..R, g ((-δ : ℝ) + (y : ℂ) * I) * K ((-δ : ℝ) + (y : ℂ) * I) / ((-δ : ℝ) + (y : ℂ) * I)) =
        ∫ y in (-R)..R, G ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (T * ((-δ : ℝ) + (y : ℂ) * I)) :=
      intervalIntegral.integral_congr fun y _ => hG_eq _
    rw [hc1, hc2, hc3] at hcauchy_g
    rw [hsub_int]
    linear_combination hcauchy_g - hcircle_gT
  -- Bound 4a: Right half-circle integral `≤ 2 * π * C / R`
  have hI1 : ‖I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I)))‖ ≤
      2 * Real.pi * C / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ‖∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))‖ ≤
        (2 * C / R) * |Real.pi / 2 - (-Real.pi / 2)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      by_cases hθ_end : θ = Real.pi / 2
      · subst hθ_end
        have hK0 : K ((R : ℂ) * Complex.exp ((Real.pi / 2 : ℝ) * I)) = 0 := by
          simp only [K, exp_pi_div_two_mul_I, mul_pow, Complex.I_sq]
          have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
          field_simp [hRne]
          ring
        rw [hK0, mul_zero, norm_zero]
        positivity
      · have hcos_pos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 hθ_end⟩
        set z : ℂ := (R : ℂ) * Complex.exp (θ * I)
        have hz_re : z.re = R * Real.cos θ := by
          simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
        have hz_re_pos : 0 < z.re := by rw [hz_re]; positivity
        have h_dom : IntegrableOn (fun t : ℝ => C * Real.exp (-z.re * t)) (Ici 0) :=
          IntegrableOn.congr_set_ae
            ((integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul C)
            Ioi_ae_eq_Ici.symm
        have h_int_full : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * t)) (Ici 0) := by
          refine h_dom.mono'
            (hf_meas.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          rw [norm_mul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hf_bdd t ht) (Real.exp_pos _).le
        have hsub_tail : g z - gT z = ∫ t in Ioi T, f t * Complex.exp (-z * t) := by
          rw [hg_eq z hz_re_pos]
          have hunion : Ioc 0 T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT_pos.le
          have hdisj : Disjoint (Ioc 0 T) (Ioi T) := Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2
          have hsplit := setIntegral_union hdisj measurableSet_Ioi
            (h_int_full.mono_set (fun t ht => ht.1.le))
            (h_int_full.mono_set (fun t ht => le_trans hT_pos.le ht.le))
          rw [hunion, setIntegral_congr_set Ioi_ae_eq_Ici] at hsplit
          linear_combination hsplit
        have htail_bound : ‖g z - gT z‖ ≤ C * Real.exp (-z.re * T) / z.re := by
          rw [hsub_tail]
          calc ‖∫ t in Ioi T, f t * Complex.exp (-z * t)‖
              ≤ ∫ t in Ioi T, ‖f t * Complex.exp (-z * t)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t in Ioi T, C * Real.exp (-z.re * t) := by
                refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t ht => ?_
                · exact (h_int_full.mono_set (fun t ht => le_trans hT_pos.le ht.le)).norm
                · exact (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) T).const_mul C
                · rw [norm_mul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
                  exact mul_le_mul_of_nonneg_right (hf_bdd t (le_trans hT_pos.le ht.le)) (Real.exp_pos _).le
            _ = C * (∫ t in Ioi T, Real.exp (-z.re * t)) := integral_const_mul _ _
            _ = C * (Real.exp (-z.re * T) / z.re) := by
                rw [integral_exp_mul_Ioi (by linarith : -z.re < 0) T]
                ring
            _ = C * Real.exp (-z.re * T) / z.re := by ring
        have hK_norm : ‖K z‖ = Real.exp (T * z.re) * (2 * Real.cos θ) := by
          simp only [K, norm_mul, Complex.norm_exp]
          have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
          rw [hre_Tz, norm_one_add_sq_div_sq_on_circle hR_pos, abs_of_pos hcos_pos]
        rw [norm_mul, hK_norm]
        calc ‖g z - gT z‖ * (Real.exp (T * z.re) * (2 * Real.cos θ))
            ≤ (C * Real.exp (-z.re * T) / z.re) * (Real.exp (T * z.re) * (2 * Real.cos θ)) :=
              mul_le_mul_of_nonneg_right htail_bound (by positivity)
          _ = 2 * C / R := by
              rw [hz_re] at hz_re_pos ⊢
              field_simp [hR_pos.ne', hcos_pos.ne']
              rw [mul_assoc, ← Real.exp_add]
              ring_nf
              simp
    have habs : |Real.pi / 2 - (-Real.pi / 2)| = Real.pi := by
      rw [show Real.pi / 2 - (-Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [habs] at hle
    calc ‖∫ θ in (-Real.pi / 2)..(Real.pi / 2),
            (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))‖
        ≤ (2 * C / R) * Real.pi := hle
      _ = 2 * Real.pi * C / R := by ring
  -- Bound 4b: Left half-circle integral `≤ 2 * π * C / R`
  have hI5 : ‖I * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
      gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I)))‖ ≤
      2 * Real.pi * C / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ‖∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))‖ ≤
        (2 * C / R) * |3 * Real.pi / 2 - Real.pi / 2| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      by_cases hθ_end : θ = 3 * Real.pi / 2
      · subst hθ_end
        have hexp3 : Complex.exp ((3 * Real.pi / 2 : ℝ) * I) = -I := by
          rw [show (3 * Real.pi / 2 : ℝ) = -Real.pi / 2 + 2 * Real.pi by ring,
              Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
              Complex.exp_two_pi_mul_I, mul_one, exp_neg_pi_div_two_mul_I]
        have hK0 : K ((R : ℂ) * Complex.exp ((3 * Real.pi / 2 : ℝ) * I)) = 0 := by
          simp only [K, hexp3, mul_pow, neg_sq, Complex.I_sq]
          have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
          field_simp [hRne]
          ring
        rw [hK0, mul_zero, norm_zero]
        positivity
      · have hcos_neg : Real.cos θ < 0 := by
          have h1 : θ - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [hθ.1], by linarith [lt_of_le_of_ne hθ.2 hθ_end]⟩
          have h2 : 0 < Real.cos (θ - Real.pi) := Real.cos_pos_of_mem_Ioo h1
          rw [Real.cos_sub_pi] at h2
          linarith
        set z : ℂ := (R : ℂ) * Complex.exp (θ * I)
        have hz_re : z.re = R * Real.cos θ := by
          simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
        have hz_re_neg : z.re < 0 := by rw [hz_re]; nlinarith
        have hgT_bound : ‖gT z‖ * Real.exp (T * z.re) ≤ C / (-z.re) := by
          have h1 : ‖gT z‖ ≤ ∫ t in Ioc 0 T, C * Real.exp (-z.re * t) := by
            calc ‖∫ t in Ioc 0 T, f t * Complex.exp (-z * t)‖
                ≤ ∫ t in Ioc 0 T, ‖f t * Complex.exp (-z * t)‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ t in Ioc 0 T, C * Real.exp (-z.re * t) := by
                  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht => ?_
                  · refine (Integrable.mono' (integrable_const (C * Real.exp (-z.re * T)))
                      ((hf_meas.mono_set (fun t ht => ht.1.le)).mul
                        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).aestronglyMeasurable) ?_).norm
                    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                    change ‖f t * Complex.exp (-z * t)‖ ≤ _
                    rw [norm_mul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
                    exact mul_le_mul (hf_bdd t ht.1.le)
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
                      (Real.exp_pos _).le hC
                  · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
                  · rw [norm_mul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
                    exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (Real.exp_pos _).le
          have h2 : (∫ t in Ioc 0 T, C * Real.exp (-z.re * t)) =
              C * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le hT_pos.le]
            congr 1
            have hd : ∀ t ∈ uIcc (0 : ℝ) T,
                HasDerivAt (fun u : ℝ => Real.exp (-z.re * u) / (-z.re)) (Real.exp (-z.re * t)) t := by
              intro t _
              have hne : -z.re ≠ 0 := by linarith
              have h := ((hasDerivAt_id' t).const_mul (-z.re)).exp.div_const (-z.re)
              have hval : Real.exp (-z.re * t) * (-z.re * 1) / -z.re = Real.exp (-z.re * t) := by
                have hz0 : z.re ≠ 0 := by linarith
                field_simp [hne, hz0]
              rwa [hval] at h
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
            simp [sub_div]
          have hexp_c : Real.exp (-z.re * T) * Real.exp (T * z.re) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc ‖gT z‖ * Real.exp (T * z.re)
              ≤ (C * ((Real.exp (-z.re * T) - 1) / (-z.re))) * Real.exp (T * z.re) :=
                mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.exp_pos _).le
            _ = C * ((Real.exp (-z.re * T) * Real.exp (T * z.re) - Real.exp (T * z.re)) / (-z.re)) := by ring
            _ = C * ((1 - Real.exp (T * z.re)) / (-z.re)) := by rw [hexp_c]
            _ ≤ C * (1 / (-z.re)) := by
                have hpos_den : 0 < -z.re := by linarith
                have h1_le : (1 - Real.exp (T * z.re)) / (-z.re) ≤ 1 / (-z.re) :=
                  div_le_div_of_nonneg_right (by linarith [Real.exp_pos (T * z.re)]) hpos_den.le
                exact mul_le_mul_of_nonneg_left h1_le hC
            _ = C / (-z.re) := by ring
        have hK_norm : ‖K z‖ = Real.exp (T * z.re) * (2 * (-Real.cos θ)) := by
          simp only [K, norm_mul, Complex.norm_exp]
          have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
          rw [hre_Tz, norm_one_add_sq_div_sq_on_circle hR_pos, abs_of_neg hcos_neg]
        rw [norm_mul, hK_norm]
        calc ‖gT z‖ * (Real.exp (T * z.re) * (2 * -Real.cos θ))
            = (‖gT z‖ * Real.exp (T * z.re)) * (2 * -Real.cos θ) := by ring
          _ ≤ (C / (-z.re)) * (2 * -Real.cos θ) :=
              mul_le_mul_of_nonneg_right hgT_bound (by linarith)
          _ = 2 * C / R := by
              rw [hz_re]
              field_simp [hR_pos.ne', hcos_neg.ne]
    have habs : |3 * Real.pi / 2 - Real.pi / 2| = Real.pi := by
      rw [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [habs] at hle
    calc ‖∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
            gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))‖
        ≤ (2 * C / R) * Real.pi := hle
      _ = 2 * Real.pi * C / R := by ring
  -- Bound 4c, 4d: Bottom and top horizontal edges of left rectangle `≤ M / T`
  have hI2 : ‖∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))‖ ≤
      M / T := by
    have h1 : ‖∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))‖ ≤
        ∫ x in (-δ)..0, M * Real.exp (T * x) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      filter_upwards with x hx
      rw [norm_mul, Complex.norm_exp, show ((T : ℂ) * ((x : ℂ) + (-R : ℝ) * I)).re = T * x by simp]
      have hx_mem : x ∈ Icc (-δ) 0 := ⟨hx.1.le, hx.2⟩
      exact mul_le_mul_of_nonneg_right
        ((hM₁ x hx_mem).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
        (Real.exp_pos _).le
    have h2 : (∫ x in (-δ)..0, M * Real.exp (T * x)) = M * ((1 - Real.exp (-T * δ)) / T) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ x ∈ uIcc (-δ) 0,
          HasDerivAt (fun u : ℝ => Real.exp (T * u) / T) (Real.exp (T * x)) x := by
        intro x _
        have h := ((hasDerivAt_id' x).const_mul T).exp.div_const T
        have hval : Real.exp (T * x) * (T * 1) / T = Real.exp (T * x) := by
          field_simp [hT_pos.ne']
        rwa [hval] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (-δ) 0)]
      simp [mul_neg, sub_div]
    calc ‖∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))‖
        ≤ M * ((1 - Real.exp (-T * δ)) / T) := h1.trans_eq h2
      _ ≤ M * (1 / T) := by gcongr; linarith [Real.exp_pos (-T * δ)]
      _ = M / T := by ring
  have hI3 : ‖∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I))‖ ≤
      M / T := by
    have h1 : ‖∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I))‖ ≤
        ∫ x in (-δ)..0, M * Real.exp (T * x) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      filter_upwards with x hx
      rw [norm_mul, Complex.norm_exp, show ((T : ℂ) * ((x : ℂ) + (R : ℝ) * I)).re = T * x by simp]
      have hx_mem : x ∈ Icc (-δ) 0 := ⟨hx.1.le, hx.2⟩
      exact mul_le_mul_of_nonneg_right
        ((hM₂ x hx_mem).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
        (Real.exp_pos _).le
    have h2 : (∫ x in (-δ)..0, M * Real.exp (T * x)) = M * ((1 - Real.exp (-T * δ)) / T) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ x ∈ uIcc (-δ) 0,
          HasDerivAt (fun u : ℝ => Real.exp (T * u) / T) (Real.exp (T * x)) x := by
        intro x _
        have h := ((hasDerivAt_id' x).const_mul T).exp.div_const T
        have hval : Real.exp (T * x) * (T * 1) / T = Real.exp (T * x) := by
          field_simp [hT_pos.ne']
        rwa [hval] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (-δ) 0)]
      simp [mul_neg, sub_div]
    calc ‖∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I))‖
        ≤ M * ((1 - Real.exp (-T * δ)) / T) := h1.trans_eq h2
      _ ≤ M * (1 / T) := by gcongr; linarith [Real.exp_pos (-T * δ)]
      _ = M / T := by ring
  -- Bound 4e: Left vertical edge of left rectangle `≤ 2 * R * M * exp (-T * δ)`
  have hI4 : ‖I * (∫ y in (-R)..R, G ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (T * ((-δ : ℝ) + (y : ℂ) * I)))‖ ≤
      2 * R * M * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ‖∫ y in (-R)..R, G ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (T * ((-δ : ℝ) + (y : ℂ) * I))‖ ≤
        (M * Real.exp (-T * δ)) * |R - (-R)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [uIoc_of_le (by linarith)] at hy
      rw [norm_mul, Complex.norm_exp, show ((T : ℂ) * ((-δ : ℝ) + (y : ℂ) * I)).re = -T * δ by simp]
      exact mul_le_mul_of_nonneg_right
        ((hM₃ y ⟨hy.1.le, hy.2⟩).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
        (Real.exp_pos _).le
    rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)] at hle
    linarith
  have hnorm_lhs : ‖2 * Real.pi * I * (g 0 - gT 0)‖ = 2 * Real.pi * ‖g 0 - gT 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have htotal : 2 * Real.pi * ‖g 0 - gT 0‖ ≤
      4 * Real.pi * C / R + (2 * M / T + 2 * R * M * Real.exp (-T * δ)) := by
    rw [← hnorm_lhs, hdiff_formula]
    calc ‖_‖
        ≤ ‖I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
              (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I)))‖ +
          ‖∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))‖ +
          ‖∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I))‖ +
          ‖I * (∫ y in (-R)..R, G ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (T * ((-δ : ℝ) + (y : ℂ) * I)))‖ +
          ‖I * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
              gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I)))‖ := by
          have t1 := norm_sub_le
            (I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
              (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))) +
            (∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))) -
            (∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I))) -
            I * (∫ y in (-R)..R, G ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (T * ((-δ : ℝ) + (y : ℂ) * I))))
            (I * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
              gT (R * Complex.exp (θ * I)) * K (R * Complex.exp (θ * I))))
          have t2 := norm_sub_le
            (I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
              (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))) +
            (∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))) -
            (∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I))))
            (I * (∫ y in (-R)..R, G ((-δ : ℝ) + (y : ℂ) * I) * Complex.exp (T * ((-δ : ℝ) + (y : ℂ) * I))))
          have t3 := norm_sub_le
            (I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
              (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))) +
            (∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I))))
            (∫ x in (-δ)..0, G ((x : ℂ) + (R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (R : ℝ) * I)))
          have t4 := norm_add_le
            (I * (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
              (g (R * Complex.exp (θ * I)) - gT (R * Complex.exp (θ * I))) * K (R * Complex.exp (θ * I))))
            (∫ x in (-δ)..0, G ((x : ℂ) + (-R : ℝ) * I) * Complex.exp (T * ((x : ℂ) + (-R : ℝ) * I)))
          linarith
      _ ≤ 2 * Real.pi * C / R + M / T + M / T + 2 * R * M * Real.exp (-T * δ) + 2 * Real.pi * C / R := by
          linarith [hI1, hI2, hI3, hI4, hI5]
      _ = 4 * Real.pi * C / R + (2 * M / T + 2 * R * M * Real.exp (-T * δ)) := by ring
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hdiv : ‖g 0 - gT 0‖ ≤ 2 * C / R + (2 * M / T + 2 * R * M * Real.exp (-T * δ)) / (2 * Real.pi) := by
    have heq : (2 * C / R + (2 * M / T + 2 * R * M * Real.exp (-T * δ)) / (2 * Real.pi)) * (2 * Real.pi) =
        4 * Real.pi * C / R + (2 * M / T + 2 * R * M * Real.exp (-T * δ)) := by
      field_simp [hpi2.ne']
      ring
    nlinarith
  have herr_lt : (2 * M / T + 2 * R * M * Real.exp (-T * δ)) / (2 * Real.pi) < ε / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT_err
    exact hT_err
  linarith

end NewmanTauberian

/-! ### Part 2: Laplace transform of `ψ(e^t)/e^t - 1` and its analytic continuation -/

section LaplacePsi

/-- The entire function `(s - 1) * ζ(s)` (with removable singularity at `s = 1` filled by `1`). -/
private noncomputable def zetaShift : ℂ → ℂ :=
  Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1

private lemma zetaShift_differentiable : Differentiable ℂ zetaShift := by
  rw [← differentiableOn_univ]
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) univ_mem]
  refine ⟨?_, ?_⟩
  · intro s hs
    have hsne : s ≠ 1 := by simpa using hs
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).mul (differentiableAt_riemannZeta hsne)
    have hev : zetaShift =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hsne] with w hw
      exact Function.update_of_ne hw _ _
    exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
  · rw [continuousAt_iff_punctured_nhds, show zetaShift 1 = 1 by simp [zetaShift]]
    have hcongr : zetaShift =ᶠ[𝓝[≠] (1 : ℂ)] fun w : ℂ => (w - 1) * riemannZeta w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact Function.update_of_ne hw _ _
    exact riemannZeta_residue_one.congr' hcongr.symm

private lemma zetaShift_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaShift s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp [zetaShift]
  · rw [zetaShift, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- Analytic continuation of `z ↦ (1/(z+1)) (-ζ'(z+1)/ζ(z+1)) - 1/z` to `{z | z + 1 ≠ 0 ∧ zetaShift (z + 1) ≠ 0}`. -/
private noncomputable def gPsi (z : ℂ) : ℂ :=
  -(1 / (z + 1)) - (1 / (z + 1)) * (deriv zetaShift (z + 1) / zetaShift (z + 1))

private lemma gPsi_differentiableOn :
    DifferentiableOn ℂ gPsi {z : ℂ | z + 1 ≠ 0 ∧ zetaShift (z + 1) ≠ 0} := by
  intro z hz
  have h_add : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
    differentiableAt_id.add (differentiableAt_const (1 : ℂ))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / (w + 1)) z :=
    (differentiableAt_const (1 : ℂ)).div h_add hz.1
  have h1 : DifferentiableAt ℂ (fun w : ℂ => -((1 : ℂ) / (w + 1))) z := h2.neg
  have h3 : DifferentiableAt ℂ (fun w : ℂ => deriv zetaShift (w + 1) / zetaShift (w + 1)) z := by
    have hd : DifferentiableAt ℂ (fun w : ℂ => deriv zetaShift (w + 1)) z :=
      (zetaShift_differentiable.deriv.differentiableAt).comp z h_add
    have hval : DifferentiableAt ℂ (fun w : ℂ => zetaShift (w + 1)) z :=
      (zetaShift_differentiable.differentiableAt).comp z h_add
    exact hd.div hval hz.2
  exact (h1.sub (h2.mul h3)).differentiableWithinAt

private lemma gPsi_eq_LSeries {z : ℂ} (hz : 0 < z.re) :
    gPsi z = (1 / (z + 1)) * LSeries (fun n => (vonMangoldt n : ℂ)) (z + 1) - 1 / z := by
  set s : ℂ := z + 1
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hz_ne0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hs_ne0 : s ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hL : LSeries (fun n => (vonMangoldt n : ℂ)) s = -deriv riemannZeta s / riemannZeta s :=
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  have hzs : zetaShift s = z * riemannZeta s := by
    rw [zetaShift, Function.update_of_ne hs_ne1]
    simp [s]
  have hdzs : deriv zetaShift s = riemannZeta s + z * deriv riemannZeta s := by
    have hev : zetaShift =ᶠ[𝓝 s] fun w : ℂ => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs_ne1] with w hw
      exact Function.update_of_ne hw _ _
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hd2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs_ne1).hasDerivAt
    have hprod : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s := hd1.mul hd2
    rw [hprod.deriv]
    simp [s]
  simp only [gPsi, ← show s = z + 1 from rfl, hL, hzs, hdzs]
  field_simp [hs_ne0, hz_ne0, hzeta_ne]
  ring

/-- Complex exponential integral `∫ t in Ici a, exp (-s * t) = exp (-s * a) / s` for `Re s > 0`. -/
private lemma integral_cexp_neg_mul_Ici {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    (∫ t in Ici a, Complex.exp (-s * t)) = Complex.exp (-s * a) / s := by
  have hsne : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Ici a) := by
    refine (IntegrableOn.congr_set_ae (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) a) Ioi_ae_eq_Ici.symm).mono'
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    rw [Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
  have hlim : Tendsto (fun T : ℝ => ∫ t in a..T, Complex.exp (-s * t)) atTop
      (nhds (∫ t in Ioi a, Complex.exp (-s * t))) :=
    intervalIntegral_tendsto_integral_Ioi a (hint.mono_set Ioi_subset_Ici_self) tendsto_id
  have hval : ∀ T : ℝ, (∫ t in a..T, Complex.exp (-s * t)) =
      (Complex.exp (-s * a) - Complex.exp (-s * T)) / s := by
    intro T
    have hd : ∀ t ∈ uIcc a T,
        HasDerivAt (fun u : ℝ => -Complex.exp (-s * u) / s) (Complex.exp (-s * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => -s * (u : ℂ)) (-s) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
      have h2 := h1.cexp.neg.div_const s
      have h3 : -(Complex.exp (-s * (t : ℂ)) * -s) / s = Complex.exp (-s * (t : ℂ)) := by
        field_simp [hsne]
      rwa [h3] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).intervalIntegrable a T)]
    ring
  have hlim2 : Tendsto (fun T : ℝ => (Complex.exp (-s * a) - Complex.exp (-s * T)) / s) atTop
      (nhds (Complex.exp (-s * a) / s)) := by
    have h0 : Tendsto (fun T : ℝ => Complex.exp (-s * T)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun T : ℝ => ‖Complex.exp (-s * (T : ℂ))‖) = fun T : ℝ => Real.exp (-s.re * T) := by
        ext T; rw [Complex.norm_exp]; simp
      rw [hnorm]
      refine Real.tendsto_exp_atBot.comp ?_
      have hlin : Tendsto (fun T : ℝ => -(s.re * T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hs)
      exact hlin.congr fun T => by ring
    simpa only [sub_zero] using ((tendsto_const_nhds.sub h0).div_const s)
  rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
  exact tendsto_nhds_unique hlim (hlim2.congr fun T => (hval T).symm)

/-- Laplace transform of `ψ(e^t)`: `∫ t in Ici 0, ψ(e^t) * exp (-s * t) = (1/s) * L(Λ, s)` for `Re s > 1`. -/
private lemma laplace_psi_exp_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ici (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t)) =
      (1 / s) * LSeries (fun n => (vonMangoldt n : ℂ)) s := by
  have hs_pos : 0 < s.re := by linarith
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs_pos; simp at hs_pos
  set F : ℕ → ℝ → ℂ := fun n t =>
    if (1 ≤ n ∧ Real.log n ≤ t) then (vonMangoldt n : ℂ) * Complex.exp (-s * t) else 0
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ici 0) := by
    intro n
    by_cases hn : 1 ≤ n
    · have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have h_eq : F n = (Ici (Real.log n)).indicator (fun t => (vonMangoldt n : ℂ) * Complex.exp (-s * t)) := by
        ext t; simp [F, hn, Set.indicator]
      rw [h_eq]
      have hint_base : IntegrableOn (fun t : ℝ => (vonMangoldt n : ℂ) * Complex.exp (-s * t)) (Ici (Real.log n)) := by
        refine (IntegrableOn.congr_set_ae
            ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) (Real.log n)).const_mul ‖(vonMangoldt n : ℂ)‖)
            Ioi_ae_eq_Ici.symm).mono'
          ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
        rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn, Measure.restrict_restrict measurableSet_Ici]
      exact hint_base.mono_set inter_subset_left
    · have h0 : F n = 0 := by ext t; simp [F, hn]
      rw [h0]
      exact integrableOn_zero
  have hF_eval : ∀ n : ℕ, (∫ t in Ici (0 : ℝ), F n t) = (1 / s) * LSeries.term (fun n => (vonMangoldt n : ℂ)) s n := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : ∀ t, F 0 t = 0 := fun t => by simp [F]
      simp [h0, LSeries.term_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have h_eq : F n = (Ici (Real.log n)).indicator (fun t => (vonMangoldt n : ℂ) * Complex.exp (-s * t)) := by
        ext t; simp [F, hn1, Set.indicator]
      rw [h_eq, setIntegral_indicator measurableSet_Ici,
          inter_eq_right.mpr (Ici_subset_Ici.mpr hlog_nonneg),
          integral_const_mul, integral_cexp_neg_mul_Ici hs_pos (Real.log n),
          LSeries.term_of_ne_zero hn]
      have hpow : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.exp_neg,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
        congr 1; ring
      rw [hpow]
      ring
  have hF_norm_eval : ∀ n : ℕ, (∫ t in Ici (0 : ℝ), ‖F n t‖) = ‖LSeries.term (fun n => (vonMangoldt n : ℂ)) s n‖ / s.re := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : ∀ t, ‖F 0 t‖ = 0 := fun t => by simp [F]
      simp [h0, LSeries.term_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have h_eq : (fun t => ‖F n t‖) = (Ici (Real.log n)).indicator (fun t => vonMangoldt n * Real.exp (-s.re * t)) := by
        ext t
        by_cases ht : Real.log (n : ℝ) ≤ t
        · simp [F, hn1, ht, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
            Complex.norm_exp]
        · simp [F, hn1, ht]
      rw [h_eq, setIntegral_indicator measurableSet_Ici,
          inter_eq_right.mpr (Ici_subset_Ici.mpr hlog_nonneg),
          integral_const_mul, ← setIntegral_congr_set Ioi_ae_eq_Ici,
          integral_exp_mul_Ioi (by linarith : -s.re < 0) (Real.log n),
          LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
          Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hexp_rpow : Real.exp (-s.re * Real.log (n : ℝ)) = ((n : ℝ) ^ s.re)⁻¹ := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
        congr 1; ring
      rw [hexp_rpow]
      ring
  have hF_sum : Summable (fun n : ℕ => ∫ t in Ici (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm_eval]
    exact (LSeriesSummable_vonMangoldt hs).norm.div_const s.re
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : ∀ t : ℝ, 0 ≤ t →
      (∑' n : ℕ, F n t) = (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) := by
    intro t ht
    rw [Chebyshev.psi]
    have hfin : ∑' n : ℕ, F n t = ∑ n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊, F n t := by
      refine tsum_eq_sum fun n hn => ?_
      simp only [Finset.mem_Ioc, not_and, not_le] at hn
      simp only [F, ite_eq_right_iff]
      intro ⟨hn1, hlog⟩
      exfalso
      have hpos : 0 < n := hn1
      have hlt : ⌊Real.exp t⌋₊ < n := hn hpos
      have hle_exp : (n : ℝ) ≤ Real.exp t := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log (by exact_mod_cast hpos)] at this
      have hle_floor : n ≤ ⌊Real.exp t⌋₊ := Nat.le_floor hle_exp
      omega
    rw [hfin]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ioc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hlog : Real.log (n : ℝ) ≤ t := by
      have h1 : (n : ℝ) ≤ Real.exp t := (Nat.le_floor_iff (Real.exp_pos t).le).mp hn.2
      have h2 := Real.log_le_log (by exact_mod_cast hn.1) h1
      rwa [Real.log_exp] at h2
    simp [F, hn1, hlog]
  have h_lhs : (∫ t in Ici (0 : ℝ), ∑' n : ℕ, F n t) =
      ∫ t in Ici (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) :=
    setIntegral_congr_fun measurableSet_Ici htsum_eq
  rw [h_lhs] at hhas
  have h_rhs : HasSum (fun n : ℕ => ∫ t in Ici (0 : ℝ), F n t) ((1 / s) * LSeries (fun n => (vonMangoldt n : ℂ)) s) := by
    simp_rw [hF_eval]
    exact (LSeriesSummable_vonMangoldt hs).hasSum.mul_left (1 / s)
  exact hhas.unique h_rhs

/-- The normalized Chebyshev function `fPsi t = ψ(e^t)/e^t - 1` (as a complex-valued function). -/
private noncomputable def fPsi (t : ℝ) : ℂ :=
  ((Chebyshev.psi (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ)

private lemma laplace_fPsi_eq_gPsi {z : ℂ} (hz : 0 < z.re) :
    gPsi z = ∫ t in Ici (0 : ℝ), fPsi t * Complex.exp (-z * t) := by
  have hs_re : 1 < (z + 1).re := by simp; linarith
  have h1 := laplace_psi_exp_eq_LSeries hs_re
  have h2 := integral_cexp_neg_mul_Ici hz 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h2
  have h_int1 : IntegrableOn (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * t)) (Ici 0) := by
    refine (IntegrableOn.congr_set_ae
        ((integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul (Real.log 4 + 4))
        Ioi_ae_eq_Ici.symm).mono'
      (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)).mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Complex.norm_exp]
    have hre : (-(z + 1) * (t : ℂ)).re = -z.re * t - t := by simp; ring
    rw [hre, Real.exp_sub]
    have hbdd := Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
    calc Chebyshev.psi (Real.exp t) * (Real.exp (-z.re * t) / Real.exp t)
        ≤ ((Real.log 4 + 4) * Real.exp t) * (Real.exp (-z.re * t) / Real.exp t) :=
          mul_le_mul_of_nonneg_right hbdd (by positivity)
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) := by
          field_simp [(Real.exp_pos t).ne']
  have h_int2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Ici 0) := by
    refine (IntegrableOn.congr_set_ae (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0)
        Ioi_ae_eq_Ici.symm).mono'
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    rw [Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
  have h_sub : (∫ t in Ici (0 : ℝ), fPsi t * Complex.exp (-z * t)) =
      (∫ t in Ici (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * t)) -
      (∫ t in Ici (0 : ℝ), Complex.exp (-z * t)) := by
    rw [← integral_sub h_int1 h_int2]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    simp only [fPsi, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_exp]
    have hexp : Complex.exp (-(z + 1) * (t : ℂ)) = Complex.exp (-z * (t : ℂ)) / Complex.exp (t : ℂ) := by
      rw [show -(z + 1) * (t : ℂ) = -z * (t : ℂ) - (t : ℂ) by ring, Complex.exp_sub]
    rw [hexp]
    ring
  rw [h_sub, h1, h2, gPsi_eq_LSeries hz]

/-- Convergence of the improper integral `∫_0^∞ (ψ(e^t)/e^t - 1) dt`. -/
private lemma integral_psi_exp_sub_one_converges :
    ∃ L : ℝ, Tendsto (fun T : ℝ => ∫ t in Ioc 0 T, (Chebyshev.psi (Real.exp t) / Real.exp t - 1))
      atTop (nhds L) := by
  set U : Set ℂ := {z : ℂ | z + 1 ≠ 0 ∧ zetaShift (z + 1) ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage (continuous_id.add continuous_const)).inter
      (isOpen_ne.preimage (zetaShift_differentiable.continuous.comp (continuous_id.add continuous_const)))
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz' : 0 ≤ z.re := hz
    have hre1 : 1 ≤ (z + 1).re := by simp; linarith
    refine ⟨fun h0 => ?_, zetaShift_ne_zero_of_one_le_re hre1⟩
    have := congr_arg Complex.re h0; simp at this; linarith
  have hf_meas : AEStronglyMeasurable fPsi (volume.restrict (Ici 0)) :=
    (Complex.continuous_ofReal.measurable.comp
      (((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
        Real.continuous_exp.measurable).sub measurable_const)).aestronglyMeasurable
  have hf_bdd : ∀ t ≥ 0, ‖fPsi t‖ ≤ Real.log 4 + 5 := by
    intro t _
    rw [fPsi, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
      div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le
    have hle : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 :=
      (div_le_iff₀ (Real.exp_pos t)).mpr (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
    rw [abs_le]
    constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hC : 0 ≤ Real.log 4 + 5 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hnewman := newman_tauberian hC hf_meas hf_bdd hU_open hU_sub gPsi_differentiableOn
    (fun z hz => laplace_fPsi_eq_gPsi hz)
  refine ⟨(gPsi 0).re, ?_⟩
  have hre_tendsto := (Complex.continuous_re.tendsto (gPsi 0)).comp hnewman
  refine hre_tendsto.congr fun T => ?_
  dsimp only [Function.comp_apply, fPsi]
  have h := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioc 0 T)) (f := fun t => Chebyshev.psi (Real.exp t) / Real.exp t - 1)
  simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using congr_arg Complex.re h

end LaplacePsi

/-! ### Part 3 & 4: Monotonicity deduction `ψ(x)/x → 1` and `θ(x)/x → 1` -/

section PNT

/-- **Prime Number Theorem for Chebyshev's ψ function**: `ψ(x) / x → 1` as `x → ∞`. -/
theorem pnt_psi : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  obtain ⟨L, hL⟩ := integral_psi_exp_sub_one_converges
  set g : ℝ → ℝ := fun t => Chebyshev.psi (Real.exp t) / Real.exp t - 1
  have hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (∫ t in Ioc a b, g t) = (∫ t in Ioc 0 b, g t) - (∫ t in Ioc 0 a, g t) := by
    intro a b ha hab
    have hdom : ∀ T ≥ 0, IntegrableOn g (Ioc 0 T) := by
      intro T _
      refine (integrableOn_const (C := Real.log 4 + 5) (hs := measure_Ioc_lt_top.ne)).mono'
        ((((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
          Real.continuous_exp.measurable).sub measurable_const).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      have hnn : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
        div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le
      have hle : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 :=
        (div_le_iff₀ (Real.exp_pos t)).mpr (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
      rw [abs_le]
      constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hunion : Ioc 0 a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc ha hab
    have hdisj : Disjoint (Ioc 0 a) (Ioc a b) := Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2.1
    have hsplit := setIntegral_union hdisj measurableSet_Ioc
      (hdom a ha) ((hdom b (ha.trans hab)).mono_set (fun t ht => ⟨lt_of_le_of_lt ha ht.1, ht.2⟩))
    rw [hunion] at hsplit
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min ε (1 / 2)
  have hη_pos : 0 < η := lt_min hε (by norm_num)
  have hη_le : η ≤ ε := min_le_left _ _
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  -- Upper bound: eventually `ψ(x)/x < 1 + η`
  have h_upper : ∀ᶠ x : ℝ in atTop, Chebyshev.psi x / x < 1 + η := by
    set δ : ℝ := Real.log (1 + η / 2)
    have hδ_pos : 0 < δ := Real.log_pos (by linarith)
    set c : ℝ := δ * (η / (2 + η))
    have hc_pos : 0 < c := by positivity
    have hL_ev := (Metric.tendsto_nhds.mp hL) (c / 2) (half_pos hc_pos)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL_ev
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ 0), fun x hx => ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    by_contra hcontra
    push Not at hcontra
    set t₀ : ℝ := Real.log x
    have ht₀_ge_T₀ : T₀ ≤ t₀ := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at this
      exact le_trans (le_max_left _ _) this
    have ht₀_nonneg : 0 ≤ t₀ := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at this
      exact le_trans (le_max_right _ _) this
    have h_low : ∀ t ∈ Ioc t₀ (t₀ + δ), η / (2 + η) ≤ g t := by
      intro t ht
      have hmono : Chebyshev.psi x ≤ Chebyshev.psi (Real.exp t) := by
        apply Chebyshev.psi_mono
        have : x = Real.exp t₀ := (Real.exp_log hx_pos).symm
        rw [this]
        exact Real.exp_le_exp.mpr ht.1.le
      have h1 : (1 + η) * Real.exp t₀ ≤ Chebyshev.psi (Real.exp t) := by
        have hx_eq : Real.exp t₀ = x := Real.exp_log hx_pos
        rw [hx_eq]
        exact le_trans ((le_div_iff₀ hx_pos).mp hcontra) hmono
      have hexp_ratio : Real.exp t ≤ (1 + η / 2) * Real.exp t₀ := by
        calc Real.exp t ≤ Real.exp (t₀ + δ) := Real.exp_le_exp.mpr ht.2
          _ = Real.exp δ * Real.exp t₀ := by rw [Real.exp_add]; ring
          _ = (1 + η / 2) * Real.exp t₀ := by rw [Real.exp_log (by linarith)]
      have hdiv : (1 + η) / (1 + η / 2) ≤ Chebyshev.psi (Real.exp t) / Real.exp t := by
        rw [div_le_div_iff₀ (by linarith) (Real.exp_pos t)]
        calc (1 + η) * Real.exp t
            ≤ (1 + η) * ((1 + η / 2) * Real.exp t₀) :=
              mul_le_mul_of_nonneg_left hexp_ratio (by linarith)
          _ = (1 + η / 2) * ((1 + η) * Real.exp t₀) := by ring
          _ ≤ (1 + η / 2) * Chebyshev.psi (Real.exp t) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = Chebyshev.psi (Real.exp t) * (1 + η / 2) := by ring
      have halg : (1 + η) / (1 + η / 2) - 1 = η / (2 + η) := by
        field_simp [show (1 : ℝ) + η / 2 ≠ 0 by linarith, show (2 : ℝ) + η ≠ 0 by linarith]
        ring
      dsimp only [g]
      linarith
    have hint_ge : c ≤ ∫ t in Ioc t₀ (t₀ + δ), g t := by
      have hconst : (∫ _ in Ioc t₀ (t₀ + δ), (η / (2 + η) : ℝ)) = c := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ measurableSet_Ioc h_low
      refine (integrableOn_const (C := Real.log 4 + 5) (hs := measure_Ioc_lt_top.ne)).mono'
        ((((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
          Real.continuous_exp.measurable).sub measurable_const).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      have hnn : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
        div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le
      have hle : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 :=
        (div_le_iff₀ (Real.exp_pos t)).mpr (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
      rw [abs_le]
      constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hdiff := hg_int t₀ (t₀ + δ) ht₀_nonneg (by linarith)
    have hdist1 : |((∫ t in Ioc 0 t₀, g t) - L)| < c / 2 := by
      simpa only [Real.dist_eq] using hT₀ t₀ ht₀_ge_T₀
    have hdist2 : |((∫ t in Ioc 0 (t₀ + δ), g t) - L)| < c / 2 := by
      simpa only [Real.dist_eq] using hT₀ (t₀ + δ) (by linarith)
    rw [abs_lt] at hdist1 hdist2
    linarith
  -- Lower bound: eventually `1 - η < ψ(x)/x`
  have h_lower : ∀ᶠ x : ℝ in atTop, 1 - η < Chebyshev.psi x / x := by
    set δ : ℝ := -Real.log (1 - η / 2)
    have hδ_pos : 0 < δ := by
      have : Real.log (1 - η / 2) < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    set c : ℝ := δ * (η / (2 - η))
    have hc_pos : 0 < c := by
      have : 0 < 2 - η := by linarith
      positivity
    have hL_ev := (Metric.tendsto_nhds.mp hL) (c / 2) (half_pos hc_pos)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL_ev
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ 0 + δ), fun x hx => ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    by_contra hcontra
    push Not at hcontra
    set t₀ : ℝ := Real.log x
    have ht₀_sub_ge : T₀ ≤ t₀ - δ := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at this
      linarith [le_max_left T₀ 0]
    have ht₀_sub_nonneg : 0 ≤ t₀ - δ := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at this
      linarith [le_max_right T₀ 0]
    have h_hi : ∀ t ∈ Ioc (t₀ - δ) t₀, g t ≤ -(η / (2 - η)) := by
      intro t ht
      have hmono : Chebyshev.psi (Real.exp t) ≤ Chebyshev.psi x := by
        apply Chebyshev.psi_mono
        have : x = Real.exp t₀ := (Real.exp_log hx_pos).symm
        rw [this]
        exact Real.exp_le_exp.mpr ht.2
      have h1 : Chebyshev.psi (Real.exp t) ≤ (1 - η) * Real.exp t₀ := by
        have hx_eq : Real.exp t₀ = x := Real.exp_log hx_pos
        rw [hx_eq]
        exact le_trans hmono ((div_le_iff₀ hx_pos).mp hcontra)
      have hexp_ratio : (1 - η / 2) * Real.exp t₀ ≤ Real.exp t := by
        calc (1 - η / 2) * Real.exp t₀
            = Real.exp (-δ) * Real.exp t₀ := by
              dsimp only [δ]; rw [neg_neg, Real.exp_log (x := 1 - η / 2) (by linarith)]
          _ = Real.exp (t₀ - δ) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1.le
      have hdiv : Chebyshev.psi (Real.exp t) / Real.exp t ≤ (1 - η) / (1 - η / 2) := by
        rw [div_le_div_iff₀ (Real.exp_pos t) (by linarith)]
        calc Chebyshev.psi (Real.exp t) * (1 - η / 2)
            ≤ ((1 - η) * Real.exp t₀) * (1 - η / 2) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = (1 - η) * ((1 - η / 2) * Real.exp t₀) := by ring
          _ ≤ (1 - η) * Real.exp t :=
              mul_le_mul_of_nonneg_left hexp_ratio (by linarith)
      have halg : (1 - η) / (1 - η / 2) - 1 = -(η / (2 - η)) := by
        field_simp [show (1 : ℝ) - η / 2 ≠ 0 by linarith, show (2 : ℝ) - η ≠ 0 by linarith]
        ring
      dsimp only [g]
      linarith
    have hint_le : (∫ t in Ioc (t₀ - δ) t₀, g t) ≤ -c := by
      have hconst : (∫ _ in Ioc (t₀ - δ) t₀, (-(η / (2 - η)) : ℝ)) = -c := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc h_hi
      refine (integrableOn_const (C := Real.log 4 + 5) (hs := measure_Ioc_lt_top.ne)).mono'
        ((((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
          Real.continuous_exp.measurable).sub measurable_const).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      have hnn : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
        div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le
      have hle : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 :=
        (div_le_iff₀ (Real.exp_pos t)).mpr (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
      rw [abs_le]
      constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hdiff := hg_int (t₀ - δ) t₀ ht₀_sub_nonneg (by linarith)
    have hdist1 : |((∫ t in Ioc 0 (t₀ - δ), g t) - L)| < c / 2 := by
      simpa only [Real.dist_eq] using hT₀ (t₀ - δ) ht₀_sub_ge
    have hdist2 : |((∫ t in Ioc 0 t₀, g t) - L)| < c / 2 := by
      simpa only [Real.dist_eq] using hT₀ t₀ (by linarith)
    rw [abs_lt] at hdist1 hdist2
    linarith
  filter_upwards [h_upper, h_lower] with x hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Prime Number Theorem for Chebyshev's θ function**: `θ(x) / x → 1` as `x → ∞`. -/
theorem pnt_theta : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) := by
  have hdiff_lim : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (nhds 0) := by
    have h_upper : Tendsto (fun x : ℝ => 2 * Real.log x / Real.sqrt x) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 := h1.const_mul 2
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hle := Chebyshev.psi_sub_theta_le hx
      calc (Chebyshev.psi x - Chebyshev.theta x) / x
          ≤ (2 * Real.sqrt x * Real.log x) / x := div_le_div_of_nonneg_right hle hx_pos.le
        _ = 2 * Real.log x / Real.sqrt x := by
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            field_simp [(Real.sqrt_pos.mpr hx_pos).ne']
            rw [sq, hsq]
            ring
  have hsub := pnt_psi.sub hdiff_lim
  rw [sub_zero] at hsub
  refine hsub.congr fun x => ?_
  ring

/-- Chebyshev theta upper bound needed for Proposition 4.8 of the manuscript:
for every `ε > 0`, eventually `θ(n) ≤ (1 + ε) * n`. -/
theorem pnt_theta_upper :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, Chebyshev.theta (n : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => Chebyshev.theta (n : ℝ) / (n : ℝ)) atTop (nhds 1) :=
    pnt_theta.comp tendsto_natCast_atTop_atTop
  have hev := (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [Real.dist_eq, abs_lt] at hn
  exact (div_le_iff₀ hn_rpos).mp (by linarith [hn.2])

end PNT

end Irrationality2adicBeta4
