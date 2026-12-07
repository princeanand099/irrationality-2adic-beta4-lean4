import ChallengeDefs
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 2: Volkenborn Integration and the 2-adic Beta Value `β₂(4)`

Formalizes Section 2 of Prince Anand's manuscript
*Irrationality of the 2-adic Dirichlet beta value β₂(4)* (December 2026)
completely from first principles on top of Mathlib `v4.35.0`:

1. Strictly differentiable functions `C¹(ℤ₂)` (`StrictDiffZ2`), difference quotient `diffQuot`,
   derivative `derivZ2`, and the `C¹` norm `c1Norm` with its Banach-algebra properties,
   power series, and pole-free rational functions.
2. The Volkenborn integral `volkenbornInt` on `C¹(ℤ₂)`, proving Schikhof Prop. 55.2 from scratch:
   existence of the limit, continuity bound `‖∫ f‖ ≤ 2 ‖f‖_{C¹}`, linearity, and limit/series
   interchange.
3. **Lemma 2.1**: Shift identity (a), Mahler basis integral (b), and Bernoulli polynomial
   integral (c).
4. **Proposition 2.2**: Definition of `W₂ = ∫_{ℤ₂} (4t + 1)⁻³ dt`, unconditional convergence
   `beta2At4Seq → (6 : ℚ_[2])⁻¹ * W2` and `beta2At4Seq → beta2At4`, and `W2 = 6 * beta2At4`.
5. **Lemma 2.3**: Rational scaling invariance of `twoAdicIrrationalityMeasure`, giving
   `μ(β₂(4)) = μ(W₂)` and irrationality reduction from `W₂` to `β₂(4)`.
-/

open Filter Topology BigOperators

namespace Irrationality2adicBeta4

/-! ### Part 1: Ultrametric and 2-adic Preliminaries -/

/-- Ultrametric inequality for addition in `ℚ_[2]`. -/
lemma norm_add_le_max_padic (x y : ℚ_[2]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max x 0 (-y)
  simpa [dist_eq_norm, sub_neg_eq_add, norm_neg] using h

/-- Ultrametric inequality for subtraction in `ℚ_[2]`. -/
lemma norm_sub_le_max_padic (x y : ℚ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max_padic x (-y)

/-- Strong ultrametric triangle inequality: if `‖y‖ < ‖x‖`, then `‖x + y‖ = ‖x‖`. -/
lemma norm_add_eq_left_of_lt {x y : ℚ_[2]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact le_trans (norm_add_le_max_padic x y) (max_le le_rfl (le_of_lt h))
  · have h1 : ‖x‖ = ‖(x + y) - y‖ := by simp
    rw [h1]
    have h2 := norm_sub_le_max_padic (x + y) y
    rcases max_cases ‖x + y‖ ‖y‖ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at h2; exact h2
    · rw [hm] at h2; linarith

/-- Ultrametric inequality for finite sums in `ℚ_[2]`. -/
lemma norm_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[2]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (norm_add_le_max_padic _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Ultrametric Cauchy criterion: in `ℚ_[2]`, a sequence whose consecutive differences tend to `0`
    is Cauchy. -/
lemma cauchySeq_of_tendsto_succ_sub {u : ℕ → ℚ_[2]}
    (h : Tendsto (fun n => u (n + 1) - u n) atTop (nhds 0)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  have htel : u n - u m = ∑ k ∈ Finset.Ico m n, (u (k + 1) - u k) := by
    clear hn hm
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, ← ih]
      ring
  rw [dist_eq_norm, show u m - u n = -(u n - u m) by ring, norm_neg, htel]
  have hle : ‖∑ k ∈ Finset.Ico m n, (u (k + 1) - u k)‖ ≤ ε / 2 := by
    apply norm_sum_le_of_le _ _ (le_of_lt (half_pos hε))
    intro k hk
    have hkN : N ≤ k := le_trans hm (Finset.mem_Ico.mp hk).1
    have := hN k hkN
    rw [dist_zero_right] at this
    exact le_of_lt this
  linarith

/-- Ultrametric summability criterion: in `ℚ_[2]`, a sequence tending to `0` is summable. -/
lemma summable_of_tendsto_zero {u : ℕ → ℚ_[2]} (h : Tendsto u atTop (nhds 0)) : Summable u := by
  rw [summable_iff_cauchySeq_finset]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨Finset.range N, fun s hs t ht => ?_⟩
  rw [dist_eq_norm]
  have hdiff : ∑ i ∈ s, u i - ∑ i ∈ t, u i =
      ∑ i ∈ s \ t, u i - ∑ i ∈ t \ s, u i := by
    have h1 : ∑ i ∈ s \ (s ∩ t), u i + ∑ i ∈ s ∩ t, u i = ∑ i ∈ s, u i :=
      Finset.sum_sdiff Finset.inter_subset_left
    have h2 : ∑ i ∈ t \ (s ∩ t), u i + ∑ i ∈ s ∩ t, u i = ∑ i ∈ t, u i :=
      Finset.sum_sdiff Finset.inter_subset_right
    have hs1 : s \ (s ∩ t) = s \ t := by ext x; simp
    have ht1 : t \ (s ∩ t) = t \ s := by ext x; simp
    rw [hs1] at h1
    rw [ht1] at h2
    linear_combination -h1 + h2
  rw [hdiff]
  have hbound : ∀ A : Finset ℕ, (∀ i ∈ A, N ≤ i) → ‖∑ i ∈ A, u i‖ ≤ ε / 2 := by
    intro A hA
    apply norm_sum_le_of_le _ _ (le_of_lt (half_pos hε))
    intro i hi
    have := hN i (hA i hi)
    rw [dist_zero_right] at this
    exact le_of_lt this
  have hs' : ∀ i ∈ s \ t, N ≤ i := by
    intro i hi
    have hni : i ∉ Finset.range N := fun hmem => (Finset.mem_sdiff.mp hi).2 (ht hmem)
    exact not_lt.mp (by simpa [Finset.mem_range] using hni)
  have ht' : ∀ i ∈ t \ s, N ≤ i := by
    intro i hi
    have hni : i ∉ Finset.range N := fun hmem => (Finset.mem_sdiff.mp hi).2 (hs hmem)
    exact not_lt.mp (by simpa [Finset.mem_range] using hni)
  have hle : ‖∑ i ∈ s \ t, u i - ∑ i ∈ t \ s, u i‖ ≤ ε / 2 :=
    le_trans (norm_sub_le_max_padic _ _) (max_le (hbound _ hs') (hbound _ ht'))
  linarith

/-- If `u : ℕ → ℚ_[2]` tends to `0` and `‖u n‖ ≤ C` for all `n`, then `‖∑' n, u n‖ ≤ C`. -/
lemma norm_tsum_le_of_le {u : ℕ → ℚ_[2]} (h : Tendsto u atTop (nhds 0)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ‖u n‖ ≤ C) : ‖∑' n, u n‖ ≤ C := by
  have hsum := (summable_of_tendsto_zero h).hasSum
  have hlim : Tendsto (fun N => ‖∑ n ∈ Finset.range N, u n‖) atTop (nhds ‖∑' n, u n‖) :=
    (continuous_norm.tendsto _).comp hsum.tendsto_sum_nat
  exact le_of_tendsto hlim (Eventually.of_forall fun N => norm_sum_le_of_le _ _ hC (fun n _ => hb n))

/-- The coercion `ℤ_[2] → ℚ_[2]` has norm at most `1`. -/
lemma coe_padicInt_norm_le_one (x : ℤ_[2]) : ‖(x : ℚ_[2])‖ ≤ 1 := by
  rw [PadicInt.norm_coe]
  exact PadicInt.norm_le_one x

/-- The coercion `ℤ_[2] → ℚ_[2]` is continuous. -/
lemma continuous_coe_padicInt : Continuous (fun x : ℤ_[2] => (x : ℚ_[2])) :=
  continuous_subtype_val

/-- `‖(2 : ℚ_[2]) ^ N‖ = (2 : ℝ) ^ (-(N : ℤ))`. -/
lemma norm_two_pow_padic (N : ℕ) : ‖(2 : ℚ_[2]) ^ N‖ = (2 : ℝ) ^ (-(N : ℤ)) := by
  simpa using (Padic.norm_p_pow (p := 2) N)

/-- `(2 : ℚ_[2]) ^ N → 0` as `N → ∞`. -/
lemma tendsto_two_pow_padic : Tendsto (fun N : ℕ => (2 : ℚ_[2]) ^ N) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun N : ℕ => ‖(2 : ℚ_[2]) ^ N‖) = fun N : ℕ => ((2 : ℝ)⁻¹) ^ N := by
    ext N
    rw [norm_two_pow_padic, zpow_neg, zpow_natCast, inv_pow]
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- `(2 : ℤ_[2]) ^ N → 0` as `N → ∞`. -/
lemma tendsto_two_pow_padicInt : Tendsto (fun N : ℕ => (2 : ℤ_[2]) ^ N) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun N : ℕ => ‖(2 : ℤ_[2]) ^ N‖) = fun N : ℕ => ‖(2 : ℚ_[2]) ^ N‖ := by
    ext N
    rw [← PadicInt.norm_coe]
    norm_cast
  rw [h]
  exact tendsto_zero_iff_norm_tendsto_zero.mp tendsto_two_pow_padic

/-- `‖4 * t + 1‖ = 1` for every `t : ℤ_[2]`. -/
lemma norm_four_mul_add_one (t : ℤ_[2]) : ‖(4 : ℚ_[2]) * (t : ℚ_[2]) + 1‖ = 1 := by
  have h4 : ‖(4 : ℚ_[2])‖ = (1 / 4 : ℝ) := by
    have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
    rw [this, norm_two_pow_padic]
    norm_num
  have hlt : ‖(4 : ℚ_[2]) * (t : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
    rw [norm_mul, h4, norm_one]
    have ht := coe_padicInt_norm_le_one t
    linarith
  rw [add_comm, norm_add_eq_left_of_lt hlt, norm_one]

/-- `4 * t + 1 ≠ 0` for every `t : ℤ_[2]`. -/
lemma four_mul_add_one_ne_zero (t : ℤ_[2]) : (4 : ℚ_[2]) * (t : ℚ_[2]) + 1 ≠ 0 := by
  intro h
  have := norm_four_mul_add_one t
  rw [h, norm_zero] at this
  norm_num at this

/-! ### Part 2: Strictly Differentiable Functions `C¹(ℤ₂)` and the `C¹` Norm -/

/-- A function `f : ℤ_[2] → ℚ_[2]` is strictly differentiable (class `C¹(ℤ₂)`) if its first
    difference quotient `(f x - f y) / (x - y)` extends continuously to `ℤ_[2] × ℤ_[2]`. -/
def StrictDiffZ2 (f : ℤ_[2] → ℚ_[2]) : Prop :=
  ∃ Φ : ℤ_[2] × ℤ_[2] → ℚ_[2], Continuous Φ ∧
    ∀ x y : ℤ_[2], x ≠ y → Φ (x, y) = (f x - f y) / ((x : ℚ_[2]) - (y : ℚ_[2]))

/-- The continuous extension `Φ₁f : ℤ_[2] × ℤ_[2] → ℚ_[2]` of the first difference quotient of `f`
    (defined as `0` if `f` is not strictly differentiable). -/
noncomputable def diffQuot (f : ℤ_[2] → ℚ_[2]) : ℤ_[2] × ℤ_[2] → ℚ_[2] := by
  classical
  exact if h : StrictDiffZ2 f then h.choose else 0

/-- The derivative `f'(x) = Φ₁f(x, x)` of a strictly differentiable function `f : ℤ_[2] → ℚ_[2]`. -/
noncomputable def derivZ2 (f : ℤ_[2] → ℚ_[2]) (x : ℤ_[2]) : ℚ_[2] :=
  diffQuot f (x, x)

/-- Two continuous functions on `ℤ_[2] × ℤ_[2]` that agree off the diagonal are equal everywhere. -/
lemma eq_of_continuous_eq_off_diag {Φ₁ Φ₂ : ℤ_[2] × ℤ_[2] → ℚ_[2]}
    (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂)
    (h : ∀ x y : ℤ_[2], x ≠ y → Φ₁ (x, y) = Φ₂ (x, y)) : Φ₁ = Φ₂ := by
  ext ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    have htend : Tendsto (fun N : ℕ => (x + (2 : ℤ_[2]) ^ N, x)) atTop (nhds (x, x)) := by
      have h1 : Tendsto (fun N : ℕ => x + (2 : ℤ_[2]) ^ N) atTop (nhds (x + 0)) :=
        tendsto_const_nhds.add tendsto_two_pow_padicInt
      rw [add_zero] at h1
      exact h1.prodMk_nhds tendsto_const_nhds
    have hlim₁ : Tendsto (fun N : ℕ => Φ₁ (x + (2 : ℤ_[2]) ^ N, x)) atTop (nhds (Φ₁ (x, x))) :=
      (h₁.tendsto (x, x)).comp htend
    have hlim₂ : Tendsto (fun N : ℕ => Φ₂ (x + (2 : ℤ_[2]) ^ N, x)) atTop (nhds (Φ₂ (x, x))) :=
      (h₂.tendsto (x, x)).comp htend
    have heq : (fun N : ℕ => Φ₁ (x + (2 : ℤ_[2]) ^ N, x)) =
        (fun N : ℕ => Φ₂ (x + (2 : ℤ_[2]) ^ N, x)) := by
      ext N
      apply h
      intro hcontra
      have h2zero : (2 : ℤ_[2]) ^ N = 0 := by
        have := congrArg (· - x) hcontra
        simp at this
      have h2ne : (2 : ℤ_[2]) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      exact h2ne h2zero
    rw [heq] at hlim₁
    exact tendsto_nhds_unique hlim₁ hlim₂
  · exact h x y hxy

lemma StrictDiffZ2.continuous_diffQuot {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    Continuous (diffQuot f) := by
  classical
  simp only [diffQuot, dite_eq_left, hf]
  exact hf.choose_spec.1

lemma StrictDiffZ2.diffQuot_eq_of_ne {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f)
    {x y : ℤ_[2]} (hxy : x ≠ y) :
    diffQuot f (x, y) = (f x - f y) / ((x : ℚ_[2]) - (y : ℚ_[2])) := by
  classical
  simp only [diffQuot, dite_eq_left, hf]
  exact hf.choose_spec.2 x y hxy

lemma StrictDiffZ2.diffQuot_eq {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f)
    {Φ : ℤ_[2] × ℤ_[2] → ℚ_[2]} (hΦ : Continuous Φ)
    (h : ∀ x y : ℤ_[2], x ≠ y → Φ (x, y) = (f x - f y) / ((x : ℚ_[2]) - (y : ℚ_[2]))) :
    diffQuot f = Φ :=
  eq_of_continuous_eq_off_diag hf.continuous_diffQuot hΦ
    (fun x y hxy => by rw [hf.diffQuot_eq_of_ne hxy, h x y hxy])

lemma StrictDiffZ2.sub_eq_mul_diffQuot {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (x y : ℤ_[2]) :
    f x - f y = ((x : ℚ_[2]) - (y : ℚ_[2])) * diffQuot f (x, y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [hf.diffQuot_eq_of_ne hxy]
    have hne : (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 := by
      intro h
      exact hxy (Subtype.ext (sub_eq_zero.mp h))
    exact (mul_div_cancel₀ _ hne).symm

lemma StrictDiffZ2.continuous {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) : Continuous f := by
  have heq : f = fun x : ℤ_[2] => f 0 + (x : ℚ_[2]) * diffQuot f (x, 0) := by
    ext x
    have h := hf.sub_eq_mul_diffQuot x 0
    simp only [PadicInt.coe_zero, sub_zero] at h
    linear_combination h
  rw [heq]
  have hprod : Continuous (fun x : ℤ_[2] => (x, (0 : ℤ_[2]))) :=
    continuous_id.prodMk continuous_const
  exact continuous_const.add (continuous_coe_padicInt.mul (hf.continuous_diffQuot.comp hprod))

/-- The `C¹(ℤ₂)` norm `‖f‖_{C¹} = max (sup_x ‖f x‖, sup_{x,y} ‖Φ₁f(x, y)‖)`. -/
noncomputable def c1Norm (f : ℤ_[2] → ℚ_[2]) : ℝ :=
  max (⨆ x : ℤ_[2], ‖f x‖) (⨆ p : ℤ_[2] × ℤ_[2], ‖diffQuot f p‖)

lemma StrictDiffZ2.bddAbove_norm {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    BddAbove (Set.range fun x : ℤ_[2] => ‖f x‖) := by
  have hcomp : IsCompact ((fun x : ℤ_[2] => ‖f x‖) '' Set.univ) :=
    isCompact_univ.image hf.continuous.norm
  simpa [Set.image_univ] using hcomp.bddAbove

lemma StrictDiffZ2.bddAbove_diffQuot_norm {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    BddAbove (Set.range fun p : ℤ_[2] × ℤ_[2] => ‖diffQuot f p‖) := by
  have hcomp : IsCompact ((fun p : ℤ_[2] × ℤ_[2] => ‖diffQuot f p‖) '' Set.univ) :=
    isCompact_univ.image hf.continuous_diffQuot.norm
  simpa [Set.image_univ] using hcomp.bddAbove

lemma StrictDiffZ2.norm_le_c1Norm {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (x : ℤ_[2]) :
    ‖f x‖ ≤ c1Norm f :=
  le_trans (le_ciSup hf.bddAbove_norm x) (le_max_left _ _)

lemma StrictDiffZ2.norm_diffQuot_le_c1Norm {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f)
    (p : ℤ_[2] × ℤ_[2]) : ‖diffQuot f p‖ ≤ c1Norm f :=
  le_trans (le_ciSup hf.bddAbove_diffQuot_norm p) (le_max_right _ _)

lemma StrictDiffZ2.c1Norm_nonneg {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) : 0 ≤ c1Norm f :=
  le_trans (norm_nonneg (f 0)) (hf.norm_le_c1Norm 0)

lemma StrictDiffZ2.c1Norm_le {f : ℤ_[2] → ℚ_[2]} (_hf : StrictDiffZ2 f) {C : ℝ} (_hC : 0 ≤ C)
    (h1 : ∀ x : ℤ_[2], ‖f x‖ ≤ C) (h2 : ∀ p : ℤ_[2] × ℤ_[2], ‖diffQuot f p‖ ≤ C) :
    c1Norm f ≤ C :=
  max_le (ciSup_le h1) (ciSup_le h2)

/-! #### Banach-Algebra Structure of `C¹(ℤ₂)` -/

lemma strictDiffZ2_const (c : ℚ_[2]) : StrictDiffZ2 (fun _ : ℤ_[2] => c) :=
  ⟨fun _ => 0, continuous_const, fun _ _ _ => by simp⟩

lemma diffQuot_const (c : ℚ_[2]) : diffQuot (fun _ : ℤ_[2] => c) = 0 :=
  (strictDiffZ2_const c).diffQuot_eq continuous_const (fun _ _ _ => by simp)

lemma derivZ2_const (c : ℚ_[2]) (x : ℤ_[2]) : derivZ2 (fun _ : ℤ_[2] => c) x = 0 := by
  simp [derivZ2, diffQuot_const]

lemma c1Norm_const (c : ℚ_[2]) : c1Norm (fun _ : ℤ_[2] => c) = ‖c‖ := by
  apply le_antisymm
  · exact (strictDiffZ2_const c).c1Norm_le (norm_nonneg c) (fun _ => le_rfl)
      (fun _ => by simp [diffQuot_const])
  · exact (strictDiffZ2_const c).norm_le_c1Norm 0

lemma strictDiffZ2_zero : StrictDiffZ2 (fun _ : ℤ_[2] => (0 : ℚ_[2])) := strictDiffZ2_const 0

lemma c1Norm_zero : c1Norm (fun _ : ℤ_[2] => (0 : ℚ_[2])) = 0 := by
  simpa using c1Norm_const 0

lemma strictDiffZ2_id : StrictDiffZ2 (fun x : ℤ_[2] => (x : ℚ_[2])) :=
  ⟨fun _ => 1, continuous_const, fun x y hxy => by
    have hne : (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 := fun h => hxy (Subtype.ext (sub_eq_zero.mp h))
    exact (div_self hne).symm⟩

lemma diffQuot_id : diffQuot (fun x : ℤ_[2] => (x : ℚ_[2])) = fun _ => 1 :=
  strictDiffZ2_id.diffQuot_eq continuous_const (fun x y hxy => by
    have hne : (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 := fun h => hxy (Subtype.ext (sub_eq_zero.mp h))
    exact (div_self hne).symm)

lemma derivZ2_id (x : ℤ_[2]) : derivZ2 (fun t : ℤ_[2] => (t : ℚ_[2])) x = 1 := by
  simp [derivZ2, diffQuot_id]

lemma strictDiffZ2_add {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    StrictDiffZ2 (fun t => f t + g t) := by
  refine ⟨fun p => diffQuot f p + diffQuot g p,
    hf.continuous_diffQuot.add hg.continuous_diffQuot, fun x y hxy => ?_⟩
  dsimp only
  rw [hf.diffQuot_eq_of_ne hxy, hg.diffQuot_eq_of_ne hxy]
  ring

lemma diffQuot_add {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    diffQuot (fun t => f t + g t) = fun p => diffQuot f p + diffQuot g p :=
  (strictDiffZ2_add hf hg).diffQuot_eq (hf.continuous_diffQuot.add hg.continuous_diffQuot)
    (fun x y hxy => by rw [hf.diffQuot_eq_of_ne hxy, hg.diffQuot_eq_of_ne hxy]; ring)

lemma derivZ2_add {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) (x : ℤ_[2]) :
    derivZ2 (fun t => f t + g t) x = derivZ2 f x + derivZ2 g x := by
  simp [derivZ2, diffQuot_add hf hg]

lemma c1Norm_add_le {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    c1Norm (fun t => f t + g t) ≤ max (c1Norm f) (c1Norm g) := by
  refine (strictDiffZ2_add hf hg).c1Norm_le (le_trans hf.c1Norm_nonneg (le_max_left _ _)) ?_ ?_
  · intro x
    exact le_trans (norm_add_le_max_padic _ _)
      (max_le_max (hf.norm_le_c1Norm x) (hg.norm_le_c1Norm x))
  · intro p
    rw [diffQuot_add hf hg]
    exact le_trans (norm_add_le_max_padic _ _)
      (max_le_max (hf.norm_diffQuot_le_c1Norm p) (hg.norm_diffQuot_le_c1Norm p))

lemma strictDiffZ2_neg {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    StrictDiffZ2 (fun t => -f t) := by
  refine ⟨fun p => -diffQuot f p, hf.continuous_diffQuot.neg, fun x y hxy => ?_⟩
  dsimp only
  rw [hf.diffQuot_eq_of_ne hxy]
  ring

lemma diffQuot_neg {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    diffQuot (fun t => -f t) = fun p => -diffQuot f p :=
  (strictDiffZ2_neg hf).diffQuot_eq hf.continuous_diffQuot.neg
    (fun x y hxy => by rw [hf.diffQuot_eq_of_ne hxy]; ring)

lemma c1Norm_neg {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    c1Norm (fun t => -f t) = c1Norm f := by
  simp [c1Norm, diffQuot_neg hf, norm_neg]

lemma strictDiffZ2_sub {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    StrictDiffZ2 (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using strictDiffZ2_add hf (strictDiffZ2_neg hg)

lemma diffQuot_sub {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    diffQuot (fun t => f t - g t) = fun p => diffQuot f p - diffQuot g p := by
  simpa [sub_eq_add_neg, diffQuot_neg hg] using diffQuot_add hf (strictDiffZ2_neg hg)

lemma c1Norm_sub_le {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    c1Norm (fun t => f t - g t) ≤ max (c1Norm f) (c1Norm g) := by
  simpa [sub_eq_add_neg, c1Norm_neg hg] using c1Norm_add_le hf (strictDiffZ2_neg hg)

lemma strictDiffZ2_smul (c : ℚ_[2]) {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    StrictDiffZ2 (fun t => c * f t) := by
  refine ⟨fun p => c * diffQuot f p, continuous_const.mul hf.continuous_diffQuot, fun x y hxy => ?_⟩
  dsimp only
  rw [hf.diffQuot_eq_of_ne hxy]
  ring

lemma diffQuot_smul (c : ℚ_[2]) {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    diffQuot (fun t => c * f t) = fun p => c * diffQuot f p :=
  (strictDiffZ2_smul c hf).diffQuot_eq (continuous_const.mul hf.continuous_diffQuot)
    (fun x y hxy => by rw [hf.diffQuot_eq_of_ne hxy]; ring)

lemma derivZ2_smul (c : ℚ_[2]) {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (x : ℤ_[2]) :
    derivZ2 (fun t => c * f t) x = c * derivZ2 f x := by
  simp [derivZ2, diffQuot_smul c hf]

lemma c1Norm_smul (c : ℚ_[2]) {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    c1Norm (fun t => c * f t) = ‖c‖ * c1Norm f := by
  apply le_antisymm
  · refine (strictDiffZ2_smul c hf).c1Norm_le (mul_nonneg (norm_nonneg c) hf.c1Norm_nonneg) ?_ ?_
    · intro x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf.norm_le_c1Norm x) (norm_nonneg c)
    · intro p
      rw [diffQuot_smul c hf, norm_mul]
      exact mul_le_mul_of_nonneg_left (hf.norm_diffQuot_le_c1Norm p) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, c1Norm_zero]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos]
      refine hf.c1Norm_le (div_nonneg (strictDiffZ2_smul c hf).c1Norm_nonneg (le_of_lt hpos)) ?_ ?_
      · intro x
        rw [le_div_iff₀' hpos, ← norm_mul]
        exact (strictDiffZ2_smul c hf).norm_le_c1Norm x
      · intro p
        rw [le_div_iff₀' hpos, ← norm_mul]
        simpa [diffQuot_smul c hf] using (strictDiffZ2_smul c hf).norm_diffQuot_le_c1Norm p

lemma strictDiffZ2_mul {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    StrictDiffZ2 (fun t => f t * g t) := by
  refine ⟨fun p => f p.1 * diffQuot g p + diffQuot f p * g p.2, ?_, fun x y hxy => ?_⟩
  · exact ((hf.continuous.comp continuous_fst).mul hg.continuous_diffQuot).add
      (hf.continuous_diffQuot.mul (hg.continuous.comp continuous_snd))
  · dsimp only
    rw [hf.diffQuot_eq_of_ne hxy, hg.diffQuot_eq_of_ne hxy]
    ring

lemma diffQuot_mul {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    diffQuot (fun t => f t * g t) = fun p => f p.1 * diffQuot g p + diffQuot f p * g p.2 :=
  (strictDiffZ2_mul hf hg).diffQuot_eq
    (((hf.continuous.comp continuous_fst).mul hg.continuous_diffQuot).add
      (hf.continuous_diffQuot.mul (hg.continuous.comp continuous_snd)))
    (fun x y hxy => by rw [hf.diffQuot_eq_of_ne hxy, hg.diffQuot_eq_of_ne hxy]; ring)

lemma derivZ2_mul {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) (x : ℤ_[2]) :
    derivZ2 (fun t => f t * g t) x = f x * derivZ2 g x + derivZ2 f x * g x := by
  simp [derivZ2, diffQuot_mul hf hg]

/-- Banach algebra submultiplicativity: `‖fg‖_{C¹} ≤ ‖f‖_{C¹} ‖g‖_{C¹}`. -/
lemma c1Norm_mul_le {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    c1Norm (fun t => f t * g t) ≤ c1Norm f * c1Norm g := by
  refine (strictDiffZ2_mul hf hg).c1Norm_le (mul_nonneg hf.c1Norm_nonneg hg.c1Norm_nonneg) ?_ ?_
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hf.norm_le_c1Norm x) (hg.norm_le_c1Norm x) (norm_nonneg _) hf.c1Norm_nonneg
  · intro p
    rw [diffQuot_mul hf hg]
    refine le_trans (norm_add_le_max_padic _ _) (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hf.norm_le_c1Norm p.1) (hg.norm_diffQuot_le_c1Norm p)
        (norm_nonneg _) hf.c1Norm_nonneg
    · rw [norm_mul]
      exact mul_le_mul (hf.norm_diffQuot_le_c1Norm p) (hg.norm_le_c1Norm p.2)
        (norm_nonneg _) hf.c1Norm_nonneg

lemma strictDiffZ2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ_[2] → ℚ_[2])
    (hf : ∀ i ∈ s, StrictDiffZ2 (f i)) :
    StrictDiffZ2 (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using strictDiffZ2_zero
  | insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact strictDiffZ2_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma c1Norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ_[2] → ℚ_[2])
    (hf : ∀ i ∈ s, StrictDiffZ2 (f i)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i ∈ s, c1Norm (f i) ≤ C) :
    c1Norm (fun t => ∑ i ∈ s, f i t) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [c1Norm_zero] using hC
  | insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := strictDiffZ2_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine le_trans (c1Norm_add_le hfa hfs) (max_le (hb a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))

/-- Monomials `t ↦ t^r` are strictly differentiable with `c1Norm ≤ 1`. -/
lemma strictDiffZ2_pow (r : ℕ) : StrictDiffZ2 (fun t : ℤ_[2] => (t : ℚ_[2]) ^ r) := by
  induction r with
  | zero => simpa using strictDiffZ2_const 1
  | succ r ih =>
    simpa [pow_succ] using strictDiffZ2_mul ih strictDiffZ2_id

lemma c1Norm_id : c1Norm (fun t : ℤ_[2] => (t : ℚ_[2])) = 1 := by
  apply le_antisymm
  · refine strictDiffZ2_id.c1Norm_le (by norm_num) coe_padicInt_norm_le_one ?_
    intro p; simp [diffQuot_id]
  · simpa using strictDiffZ2_id.norm_le_c1Norm 1

lemma c1Norm_pow_le_one (r : ℕ) : c1Norm (fun t : ℤ_[2] => (t : ℚ_[2]) ^ r) ≤ 1 := by
  induction r with
  | zero =>
    simp [c1Norm_const]
  | succ r ih =>
    have heq : (fun t : ℤ_[2] => (t : ℚ_[2]) ^ (r + 1)) =
        fun t : ℤ_[2] => (t : ℚ_[2]) ^ r * (t : ℚ_[2]) := by
      ext t; rw [pow_succ]
    rw [heq]
    calc c1Norm (fun t : ℤ_[2] => (t : ℚ_[2]) ^ r * (t : ℚ_[2]))
        ≤ c1Norm (fun t : ℤ_[2] => (t : ℚ_[2]) ^ r) * c1Norm (fun t : ℤ_[2] => (t : ℚ_[2])) :=
          c1Norm_mul_le (strictDiffZ2_pow r) strictDiffZ2_id
      _ ≤ 1 * 1 := by rw [c1Norm_id]; linarith
      _ = 1 := one_mul 1

lemma c1Norm_pow (r : ℕ) : c1Norm (fun t : ℤ_[2] => (t : ℚ_[2]) ^ r) = 1 := by
  apply le_antisymm (c1Norm_pow_le_one r)
  simpa using (strictDiffZ2_pow r).norm_le_c1Norm 1

/-- Reciprocal of a nonvanishing `C¹(ℤ₂)` function lies in `C¹(ℤ₂)`. -/
lemma strictDiffZ2_inv {g : ℤ_[2] → ℚ_[2]} (hg : StrictDiffZ2 g) (hne : ∀ t : ℤ_[2], g t ≠ 0) :
    StrictDiffZ2 (fun t => (g t)⁻¹) := by
  refine ⟨fun p => -diffQuot g p / (g p.1 * g p.2), ?_, fun x y hxy => ?_⟩
  · refine hg.continuous_diffQuot.neg.div
      ((hg.continuous.comp continuous_fst).mul (hg.continuous.comp continuous_snd)) ?_
    intro p
    exact mul_ne_zero (hne p.1) (hne p.2)
  · dsimp only
    rw [hg.diffQuot_eq_of_ne hxy]
    have hx := hne x
    have hy := hne y
    have hxy' : (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 := fun h => hxy (Subtype.ext (sub_eq_zero.mp h))
    field_simp [hx, hy, hxy']
    ring

lemma strictDiffZ2_div {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g)
    (hne : ∀ t : ℤ_[2], g t ≠ 0) : StrictDiffZ2 (fun t => f t / g t) := by
  simpa [div_eq_mul_inv] using strictDiffZ2_mul hf (strictDiffZ2_inv hg hne)

lemma strictDiffZ2_pow_nat {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (k : ℕ) :
    StrictDiffZ2 (fun t => (f t) ^ k) := by
  induction k with
  | zero => simpa using strictDiffZ2_const 1
  | succ k ih => simpa [pow_succ] using strictDiffZ2_mul ih hf

/-- Translation of a `C¹(ℤ₂)` function by `j : ℤ_[2]` is `C¹(ℤ₂)`. -/
lemma strictDiffZ2_shift {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (j : ℤ_[2]) :
    StrictDiffZ2 (fun t => f (t + j)) := by
  refine ⟨fun p => diffQuot f (p.1 + j, p.2 + j), ?_, fun x y hxy => ?_⟩
  · exact hf.continuous_diffQuot.comp
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
  · dsimp only
    have hxy' : x + j ≠ y + j := fun h => hxy (add_right_cancel h)
    rw [hf.diffQuot_eq_of_ne hxy']
    simp

lemma diffQuot_shift {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (j : ℤ_[2]) :
    diffQuot (fun t => f (t + j)) = fun p => diffQuot f (p.1 + j, p.2 + j) :=
  (strictDiffZ2_shift hf j).diffQuot_eq
    (hf.continuous_diffQuot.comp
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)))
    (fun x y hxy => by
      have hxy' : x + j ≠ y + j := fun h => hxy (add_right_cancel h)
      rw [hf.diffQuot_eq_of_ne hxy']
      simp)

lemma derivZ2_shift {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (j x : ℤ_[2]) :
    derivZ2 (fun t => f (t + j)) x = derivZ2 f (x + j) := by
  simp [derivZ2, diffQuot_shift hf j]

/-- Every polynomial `P ∈ ℚ_[2][X]` defines a `C¹(ℤ₂)` function. -/
lemma strictDiffZ2_polynomial (P : Polynomial ℚ_[2]) :
    StrictDiffZ2 (fun t : ℤ_[2] => P.eval (t : ℚ_[2])) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using strictDiffZ2_add hp hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using strictDiffZ2_smul a (strictDiffZ2_pow n)

/-- Every pole-free rational function `P / Q` (with `Q(t) ≠ 0` on `ℤ_[2]`) lies in `C¹(ℤ₂)`. -/
lemma strictDiffZ2_rational (P Q : Polynomial ℚ_[2])
    (hQ : ∀ t : ℤ_[2], Q.eval (t : ℚ_[2]) ≠ 0) :
    StrictDiffZ2 (fun t : ℤ_[2] => P.eval (t : ℚ_[2]) / Q.eval (t : ℚ_[2])) :=
  strictDiffZ2_div (strictDiffZ2_polynomial P) (strictDiffZ2_polynomial Q) hQ

/-- `C¹`-completeness for series: if `g r ∈ C¹(ℤ₂)` with `c1Norm (g r) → 0`, then
    `t ↦ ∑' r, g r t` lies in `C¹(ℤ₂)`, its finite prefix sums converge to it in `c1Norm`,
    and `c1Norm (∑' r, g r) ≤ C` whenever `∀ r, c1Norm (g r) ≤ C`. -/
lemma strictDiffZ2_tsum {g : ℕ → ℤ_[2] → ℚ_[2]} (hg : ∀ r, StrictDiffZ2 (g r))
    (htend : Tendsto (fun r => c1Norm (g r)) atTop (nhds 0)) :
    StrictDiffZ2 (fun t => ∑' r, g r t) ∧
    Tendsto (fun N => c1Norm (fun t => (∑ r ∈ Finset.range N, g r t) - ∑' r, g r t))
      atTop (nhds 0) ∧
    (∀ C : ℝ, 0 ≤ C → (∀ r, c1Norm (g r) ≤ C) → c1Norm (fun t => ∑' r, g r t) ≤ C) := by
  have htend_val : ∀ t : ℤ_[2], Tendsto (fun r => g r t) atTop (nhds 0) := by
    intro t
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun r => norm_nonneg _) (fun r => (hg r).norm_le_c1Norm t) htend
  have htend_dq : ∀ p : ℤ_[2] × ℤ_[2], Tendsto (fun r => diffQuot (g r) p) atTop (nhds 0) := by
    intro p
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun r => norm_nonneg _) (fun r => (hg r).norm_diffQuot_le_c1Norm p) htend
  let Φ : ℤ_[2] × ℤ_[2] → ℚ_[2] := fun p => ∑' r, diffQuot (g r) p
  have hΦ_unif : TendstoUniformly (fun N p => ∑ r ∈ Finset.range N, diffQuot (g r) p) Φ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN p
    rw [dist_comm, dist_eq_norm]
    have htail : Φ p - ∑ r ∈ Finset.range N, diffQuot (g r) p =
        ∑' k, diffQuot (g (k + N)) p := by
      have h2 := (summable_of_tendsto_zero (htend_dq p)).sum_add_tsum_nat_add N
      linear_combination h2.symm
    rw [show (∑ r ∈ Finset.range N, diffQuot (g r) p) - Φ p =
        -(Φ p - ∑ r ∈ Finset.range N, diffQuot (g r) p) by ring, norm_neg, htail]
    have hle : ‖∑' k, diffQuot (g (k + N)) p‖ ≤ ε / 2 := by
      apply norm_tsum_le_of_le
      · exact (htend_dq p).comp (tendsto_add_atTop_nat N)
      · exact le_of_lt (half_pos hε)
      · intro k
        have hkn : N₀ ≤ k + N := le_trans hN (Nat.le_add_left N k)
        have hc := hN₀ (k + N) hkn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg (k + N)).c1Norm_nonneg] at hc
        exact le_trans ((hg (k + N)).norm_diffQuot_le_c1Norm p) (le_of_lt hc)
    linarith
  have hΦ_cont : Continuous Φ :=
    hΦ_unif.continuous (Eventually.of_forall fun N =>
      continuous_finsetSum (Finset.range N) fun r _ => (hg r).continuous_diffQuot).frequently
  have hΦ_eq : ∀ x y : ℤ_[2], x ≠ y →
      Φ (x, y) = ((∑' r, g r x) - (∑' r, g r y)) / ((x : ℚ_[2]) - (y : ℚ_[2])) := by
    intro x y hxy
    have hx := (summable_of_tendsto_zero (htend_val x)).hasSum
    have hy := (summable_of_tendsto_zero (htend_val y)).hasSum
    have hsub := hx.sub hy
    have hdiv := hsub.div_const ((x : ℚ_[2]) - (y : ℚ_[2]))
    have hfun : (fun r => (g r x - g r y) / ((x : ℚ_[2]) - (y : ℚ_[2]))) =
        (fun r => diffQuot (g r) (x, y)) := by
      ext r; exact ((hg r).diffQuot_eq_of_ne hxy).symm
    rw [hfun] at hdiv
    exact hdiv.tsum_eq
  have hsd : StrictDiffZ2 (fun t => ∑' r, g r t) := ⟨Φ, hΦ_cont, hΦ_eq⟩
  have hdq : diffQuot (fun t => ∑' r, g r t) = Φ := hsd.diffQuot_eq hΦ_cont hΦ_eq
  refine ⟨hsd, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩
    have hsdN : StrictDiffZ2 (fun t => (∑ r ∈ Finset.range N, g r t) - ∑' r, g r t) :=
      strictDiffZ2_sub (strictDiffZ2_finset_sum _ _ fun r _ => hg r) hsd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsdN.c1Norm_nonneg]
    have hle : c1Norm (fun t => (∑ r ∈ Finset.range N, g r t) - ∑' r, g r t) ≤ ε / 2 := by
      refine hsdN.c1Norm_le (le_of_lt (half_pos hε)) ?_ ?_
      · intro t
        have htail : (∑ r ∈ Finset.range N, g r t) - ∑' r, g r t = -(∑' k, g (k + N) t) := by
          have h2 := (summable_of_tendsto_zero (htend_val t)).sum_add_tsum_nat_add N
          linear_combination h2
        rw [htail, norm_neg]
        apply norm_tsum_le_of_le ((htend_val t).comp (tendsto_add_atTop_nat N))
          (le_of_lt (half_pos hε))
        intro k
        have hc := hN₀ (k + N) (le_trans hN (Nat.le_add_left N k))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg (k + N)).c1Norm_nonneg] at hc
        exact le_trans ((hg (k + N)).norm_le_c1Norm t) (le_of_lt hc)
      · intro p
        have hsd_sum := strictDiffZ2_finset_sum (Finset.range N) g (fun r _ => hg r)
        rw [diffQuot_sub hsd_sum hsd, hdq]
        dsimp only
        have hdq_sum : diffQuot (fun t => ∑ r ∈ Finset.range N, g r t) p =
            ∑ r ∈ Finset.range N, diffQuot (g r) p := by
          have hcont : Continuous (fun q => ∑ r ∈ Finset.range N, diffQuot (g r) q) :=
            continuous_finsetSum _ fun r _ => (hg r).continuous_diffQuot
          have heq := hsd_sum.diffQuot_eq hcont (fun x y hxy => by
            rw [← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun r _ => (hg r).diffQuot_eq_of_ne hxy)
          exact congrFun heq p
        rw [hdq_sum]
        have htail : (∑ r ∈ Finset.range N, diffQuot (g r) p) - Φ p =
            -(∑' k, diffQuot (g (k + N)) p) := by
          have h2 := (summable_of_tendsto_zero (htend_dq p)).sum_add_tsum_nat_add N
          linear_combination h2
        rw [htail, norm_neg]
        apply norm_tsum_le_of_le ((htend_dq p).comp (tendsto_add_atTop_nat N))
          (le_of_lt (half_pos hε))
        intro k
        have hc := hN₀ (k + N) (le_trans hN (Nat.le_add_left N k))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg (k + N)).c1Norm_nonneg] at hc
        exact le_trans ((hg (k + N)).norm_diffQuot_le_c1Norm p) (le_of_lt hc)
    linarith
  · intro C hC hb
    refine hsd.c1Norm_le hC ?_ ?_
    · intro t
      exact norm_tsum_le_of_le (htend_val t) hC (fun r => le_trans ((hg r).norm_le_c1Norm t) (hb r))
    · intro p
      rw [hdq]
      exact norm_tsum_le_of_le (htend_dq p) hC
        (fun r => le_trans ((hg r).norm_diffQuot_le_c1Norm p) (hb r))

/-- Any convergent power series `f(t) = ∑' r, a r * t^r` with `‖a r‖ → 0` lies in `C¹(ℤ₂)`
    with `c1Norm f ≤ ⨆ r, ‖a r‖`. -/
lemma strictDiffZ2_powerSeries {a : ℕ → ℚ_[2]}
    (ha : Tendsto (fun r => ‖a r‖) atTop (nhds 0)) :
    StrictDiffZ2 (fun t : ℤ_[2] => ∑' r, a r * (t : ℚ_[2]) ^ r) ∧
    c1Norm (fun t : ℤ_[2] => ∑' r, a r * (t : ℚ_[2]) ^ r) ≤ ⨆ r, ‖a r‖ := by
  let g : ℕ → ℤ_[2] → ℚ_[2] := fun r t => a r * (t : ℚ_[2]) ^ r
  have hg : ∀ r, StrictDiffZ2 (g r) := fun r => strictDiffZ2_smul (a r) (strictDiffZ2_pow r)
  have hnorm : ∀ r, c1Norm (g r) = ‖a r‖ := fun r => by
    change c1Norm (fun t : ℤ_[2] => a r * (t : ℚ_[2]) ^ r) = ‖a r‖
    rw [c1Norm_smul (a r) (strictDiffZ2_pow r), c1Norm_pow, mul_one]
  have htend : Tendsto (fun r => c1Norm (g r)) atTop (nhds 0) := by
    simpa [hnorm] using ha
  have hbdd : BddAbove (Set.range fun r => ‖a r‖) := by
    rw [Metric.tendsto_atTop] at ha
    obtain ⟨N, hN⟩ := ha 1 one_pos
    refine ⟨max 1 (∑ r ∈ Finset.range N, ‖a r‖), ?_⟩
    rintro _ ⟨r, rfl⟩
    by_cases hr : r < N
    · exact le_trans (Finset.single_le_sum (fun i _ => norm_nonneg (a i))
        (Finset.mem_range.mpr hr)) (le_max_right _ _)
    · have h1 := hN r (not_lt.mp hr)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans (le_of_lt h1) (le_max_left _ _)
  have hres := strictDiffZ2_tsum hg htend
  refine ⟨hres.1, hres.2.2 (⨆ r, ‖a r‖) (le_trans (norm_nonneg (a 0)) (le_ciSup hbdd 0)) ?_⟩
  intro r
  rw [hnorm r]
  exact le_ciSup hbdd r

/-! ### Part 3: The Volkenborn Integral (Schikhof Prop. 55.2) -/

/-- The `N`-th Volkenborn Riemann sum `2^{-N} ∑_{t=0}^{2^N - 1} f(t)`. -/
noncomputable def volkenbornSum (f : ℤ_[2] → ℚ_[2]) (N : ℕ) : ℚ_[2] :=
  (2 ^ N : ℚ_[2])⁻¹ * ∑ t ∈ Finset.range (2 ^ N), f (t : ℤ_[2])

/-- The Volkenborn integral `∫_{ℤ₂} f(t) dt := lim_{N→∞} 2^{-N} ∑_{t=0}^{2^N - 1} f(t) ∈ ℚ_[2]`. -/
noncomputable def volkenbornInt (f : ℤ_[2] → ℚ_[2]) : ℚ_[2] :=
  Filter.limUnder Filter.atTop (fun N => (2 ^ N : ℚ_[2])⁻¹ * ∑ t ∈ Finset.range (2 ^ N), f (t : ℤ_[2]))

lemma volkenbornInt_eq_limUnder (f : ℤ_[2] → ℚ_[2]) :
    volkenbornInt f = Filter.limUnder Filter.atTop (volkenbornSum f) := rfl

lemma padicInt_coe_two : ((2 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) := by
  exact_mod_cast rfl

/-- Consecutive difference identity for Volkenborn sums:
    `S_{N+1}(f) - S_N(f) = 2⁻¹ ∑_{t=0}^{2^N - 1} Φ₁f(t + 2^N, t)`. -/
lemma volkenbornSum_succ_sub {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (N : ℕ) :
    volkenbornSum f (N + 1) - volkenbornSum f N =
      (2 : ℚ_[2])⁻¹ * ∑ t ∈ Finset.range (2 ^ N),
        diffQuot f ((t : ℤ_[2]) + (2 : ℤ_[2]) ^ N, (t : ℤ_[2])) := by
  unfold volkenbornSum
  have hsplit : ∑ t ∈ Finset.range (2 ^ (N + 1)), f (t : ℤ_[2]) =
      ∑ t ∈ Finset.range (2 ^ N), f (t : ℤ_[2]) +
      ∑ t ∈ Finset.range (2 ^ N), f (((t + 2 ^ N : ℕ) : ℤ_[2])) := by
    rw [pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [add_comm]
  rw [hsplit]
  have hpow : ((2 : ℚ_[2]) ^ (N + 1))⁻¹ = (2 : ℚ_[2])⁻¹ * ((2 : ℚ_[2]) ^ N)⁻¹ := by
    rw [pow_succ, mul_inv, mul_comm]
  have hsub : (2 : ℚ_[2])⁻¹ * ((2 : ℚ_[2]) ^ N)⁻¹ *
      (∑ t ∈ Finset.range (2 ^ N), f (t : ℤ_[2]) +
       ∑ t ∈ Finset.range (2 ^ N), f (((t + 2 ^ N : ℕ) : ℤ_[2]))) -
      ((2 : ℚ_[2]) ^ N)⁻¹ * ∑ t ∈ Finset.range (2 ^ N), f (t : ℤ_[2]) =
      (2 : ℚ_[2])⁻¹ * ∑ t ∈ Finset.range (2 ^ N),
        (f (((t + 2 ^ N : ℕ) : ℤ_[2])) - f (t : ℤ_[2])) / (2 : ℚ_[2]) ^ N := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, div_eq_mul_inv]
    ring
  rw [hpow, hsub]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have hne : (t : ℤ_[2]) + (2 : ℤ_[2]) ^ N ≠ (t : ℤ_[2]) := by
    intro h
    have h0 : (2 : ℤ_[2]) ^ N = 0 := by
      have := congrArg (· - (t : ℤ_[2])) h
      simp at this
    exact pow_ne_zero N (by norm_num) h0
  rw [hf.diffQuot_eq_of_ne hne]
  have hcoe2 : (((t : ℤ_[2]) + (2 : ℤ_[2]) ^ N : ℤ_[2]) : ℚ_[2]) =
      ((t : ℤ_[2]) : ℚ_[2]) + (2 : ℚ_[2]) ^ N := by
    rw [PadicInt.coe_add, PadicInt.coe_pow, padicInt_coe_two]
  rw [hcoe2]
  push_cast
  ring

/-- Uniform bound on Volkenborn Riemann sums: `‖S_N(f)‖ ≤ 2 * c1Norm f` for all `N`. -/
lemma volkenbornSum_norm_le {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (N : ℕ) :
    ‖volkenbornSum f N‖ ≤ 2 * c1Norm f := by
  induction N with
  | zero =>
    have h0 : volkenbornSum f 0 = f 0 := by simp [volkenbornSum]
    rw [h0]
    have hle := hf.norm_le_c1Norm 0
    have hnn := hf.c1Norm_nonneg
    linarith
  | succ N ih =>
    have hdecomp : volkenbornSum f (N + 1) =
        volkenbornSum f N + (volkenbornSum f (N + 1) - volkenbornSum f N) := by ring
    rw [hdecomp]
    refine le_trans (norm_add_le_max_padic _ _) (max_le ih ?_)
    rw [volkenbornSum_succ_sub hf N, norm_mul, norm_inv]
    have h2 : (‖(2 : ℚ_[2])‖)⁻¹ = 2 := by
      have : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
      rw [this, inv_inv]
    rw [h2]
    have hsum : ‖∑ t ∈ Finset.range (2 ^ N),
        diffQuot f ((t : ℤ_[2]) + (2 : ℤ_[2]) ^ N, (t : ℤ_[2]))‖ ≤ c1Norm f :=
      norm_sum_le_of_le _ _ hf.c1Norm_nonneg (fun t _ => hf.norm_diffQuot_le_c1Norm _)
    linarith

/-- Existence of the Volkenborn limit (Schikhof Prop. 55.2): for every `f ∈ C¹(ℤ₂)`,
    the sequence of Volkenborn Riemann sums is Cauchy in `ℚ_[2]`. -/
lemma volkenbornSum_cauchySeq {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    CauchySeq (volkenbornSum f) := by
  apply cauchySeq_of_tendsto_succ_sub
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif : UniformContinuous (diffQuot f) :=
    isCompact_univ.uniformContinuousOn_of_continuous hf.continuous_diffQuot.continuousOn
      |> fun h => by simpa [uniformContinuousOn_univ] using h
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif (ε / 4) (by linarith)
  have hpow_zero : Tendsto (fun M : ℕ => ((2 : ℝ)⁻¹) ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hpow_zero
  obtain ⟨M, hM⟩ := hpow_zero δ hδ
  have h2M_lt : (2 : ℝ) ^ (-(M : ℤ)) < δ := by
    have := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    simpa [zpow_neg, zpow_natCast, inv_pow] using this
  have hK_tend : Tendsto (fun K : ℕ => ((2 : ℝ)⁻¹) ^ K * c1Norm f) atTop (nhds (0 * c1Norm f)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
  rw [zero_mul, Metric.tendsto_atTop] at hK_tend
  obtain ⟨K, hK⟩ := hK_tend (ε / 4) (by linarith)
  refine ⟨M + K, fun N hN => ?_⟩
  rw [dist_zero_right, volkenbornSum_succ_sub hf N, norm_mul, norm_inv]
  have h2inv : (‖(2 : ℚ_[2])‖)⁻¹ = 2 := by
    have : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
    rw [this, inv_inv]
  rw [h2inv]
  have hMN : M ≤ N := le_trans (Nat.le_add_right M K) hN
  have hpow_split : 2 ^ N = 2 ^ M * 2 ^ (N - M) := by
    rw [← pow_add, Nat.add_sub_of_le hMN]
  have hsum_split : ∑ t ∈ Finset.range (2 ^ N),
      diffQuot f ((t : ℤ_[2]) + (2 : ℤ_[2]) ^ N, (t : ℤ_[2])) =
      ∑ r ∈ Finset.range (2 ^ M), ∑ q ∈ Finset.range (2 ^ (N - M)),
        (diffQuot f (((r + 2 ^ M * q : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ N,
            ((r + 2 ^ M * q : ℕ) : ℤ_[2])) -
          diffQuot f ((r : ℤ_[2]), (r : ℤ_[2]))) +
      (2 : ℚ_[2]) ^ (N - M) * ∑ r ∈ Finset.range (2 ^ M), diffQuot f ((r : ℤ_[2]), (r : ℤ_[2])) := by
    have hbij : ∑ t ∈ Finset.range (2 ^ N),
        diffQuot f ((t : ℤ_[2]) + (2 : ℤ_[2]) ^ N, (t : ℤ_[2])) =
        ∑ r ∈ Finset.range (2 ^ M), ∑ q ∈ Finset.range (2 ^ (N - M)),
          diffQuot f (((r + 2 ^ M * q : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ N,
            ((r + 2 ^ M * q : ℕ) : ℤ_[2])) := by
      rw [hpow_split, Finset.sum_comm]
      symm
      rw [← Finset.sum_product']
      apply Finset.sum_nbij (fun p : ℕ × ℕ => p.2 + 2 ^ M * p.1)
      · intro ⟨q, r⟩ hp
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        calc r + 2 ^ M * q < 2 ^ M + 2 ^ M * q := Nat.add_lt_add_right hp.2 _
          _ = 2 ^ M * (q + 1) := by ring
          _ ≤ 2 ^ M * 2 ^ (N - M) := Nat.mul_le_mul_left _ hp.1
      · intro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        have hq : q₁ = q₂ := by
          have h1 := congrArg (· / 2 ^ M) heq
          simp only [Nat.add_mul_div_left _ _ (pow_pos (by norm_num : 0 < 2) M),
            Nat.div_eq_of_lt hp₁.2, Nat.div_eq_of_lt hp₂.2, zero_add] at h1
          exact h1
        subst hq
        have hr : r₁ = r₂ := Nat.add_right_cancel heq
        exact Prod.ext rfl hr
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_range] at ht
        refine ⟨(t / 2 ^ M, t % 2 ^ M), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
          refine ⟨Nat.div_lt_of_lt_mul ht,
            Nat.mod_lt t (pow_pos (by norm_num) M)⟩
        · dsimp only
          rw [add_comm, Nat.div_add_mod]
      · intro ⟨q, r⟩ _
        rfl
    rw [hbij]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    ring
  rw [hsum_split]
  have hpart1 : ‖∑ r ∈ Finset.range (2 ^ M), ∑ q ∈ Finset.range (2 ^ (N - M)),
      (diffQuot f (((r + 2 ^ M * q : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ N,
          ((r + 2 ^ M * q : ℕ) : ℤ_[2])) -
        diffQuot f ((r : ℤ_[2]), (r : ℤ_[2])))‖ ≤ ε / 4 := by
    refine norm_sum_le_of_le _ _ (by linarith) fun r _ =>
      norm_sum_le_of_le _ _ (by linarith) fun q _ => ?_
    have hd1 : dist (((r + 2 ^ M * q : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ N) (r : ℤ_[2]) < δ := by
      rw [dist_eq_norm, ← PadicInt.norm_coe]
      have hcoe : ((((r + 2 ^ M * q : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ N - (r : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) =
          (2 : ℚ_[2]) ^ M * ((q : ℚ_[2]) + (2 : ℚ_[2]) ^ (N - M)) := by
        rw [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_pow, padicInt_coe_two]
        push_cast
        simp only [padicInt_coe_two]
        rw [mul_add, ← pow_add, Nat.add_sub_of_le hMN]
        ring
      rw [hcoe, norm_mul, norm_two_pow_padic]
      have hq_le : ‖(q : ℚ_[2]) + (2 : ℚ_[2]) ^ (N - M)‖ ≤ 1 := by
        have hcoe' : (((q : ℤ_[2]) + (2 : ℤ_[2]) ^ (N - M) : ℤ_[2]) : ℚ_[2]) =
            (q : ℚ_[2]) + (2 : ℚ_[2]) ^ (N - M) := by
          rw [PadicInt.coe_add, PadicInt.coe_pow, padicInt_coe_two]
          simp
        rw [← hcoe']
        exact coe_padicInt_norm_le_one _
      calc (2 : ℝ) ^ (-(M : ℤ)) * ‖(q : ℚ_[2]) + (2 : ℚ_[2]) ^ (N - M)‖
          ≤ (2 : ℝ) ^ (-(M : ℤ)) * 1 := mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = (2 : ℝ) ^ (-(M : ℤ)) := mul_one _
        _ < δ := h2M_lt
    have hd2 : dist (((r + 2 ^ M * q : ℕ) : ℤ_[2])) (r : ℤ_[2]) < δ := by
      rw [dist_eq_norm, ← PadicInt.norm_coe]
      have hcoe : ((((r + 2 ^ M * q : ℕ) : ℤ_[2]) - (r : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) =
          (2 : ℚ_[2]) ^ M * (q : ℚ_[2]) := by
        rw [PadicInt.coe_sub]
        push_cast
        simp only [padicInt_coe_two]
        ring
      rw [hcoe, norm_mul, norm_two_pow_padic]
      have hq_le : ‖(q : ℚ_[2])‖ ≤ 1 := by
        have : ((q : ℤ_[2]) : ℚ_[2]) = (q : ℚ_[2]) := by simp
        rw [← this]
        exact coe_padicInt_norm_le_one _
      calc (2 : ℝ) ^ (-(M : ℤ)) * ‖(q : ℚ_[2])‖
          ≤ (2 : ℝ) ^ (-(M : ℤ)) * 1 := mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = (2 : ℝ) ^ (-(M : ℤ)) := mul_one _
        _ < δ := h2M_lt
    have hprod : dist ((((r + 2 ^ M * q : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ N,
        ((r + 2 ^ M * q : ℕ) : ℤ_[2]))) ((r : ℤ_[2]), (r : ℤ_[2])) < δ :=
      max_lt hd1 hd2
    have hres := hδ_spec hprod
    rw [dist_eq_norm] at hres
    exact le_of_lt hres
  have hpart2 : ‖(2 : ℚ_[2]) ^ (N - M) *
      ∑ r ∈ Finset.range (2 ^ M), diffQuot f ((r : ℤ_[2]), (r : ℤ_[2]))‖ ≤ ε / 4 := by
    rw [norm_mul, norm_two_pow_padic]
    have hsum_le : ‖∑ r ∈ Finset.range (2 ^ M), diffQuot f ((r : ℤ_[2]), (r : ℤ_[2]))‖ ≤ c1Norm f :=
      norm_sum_le_of_le _ _ hf.c1Norm_nonneg (fun r _ => hf.norm_diffQuot_le_c1Norm _)
    have hK_le : K ≤ N - M := Nat.le_sub_of_add_le' hN
    have hK_bound := hK (N - M) hK_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hf.c1Norm_nonneg)] at hK_bound
    have hpow_eq : (2 : ℝ) ^ (-((N - M : ℕ) : ℤ)) = ((2 : ℝ)⁻¹) ^ (N - M) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow_eq]
    calc ((2 : ℝ)⁻¹) ^ (N - M) *
          ‖∑ r ∈ Finset.range (2 ^ M), diffQuot f ((r : ℤ_[2]), (r : ℤ_[2]))‖
        ≤ ((2 : ℝ)⁻¹) ^ (N - M) * c1Norm f :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ε / 4 := le_of_lt hK_bound
  have htot : ‖∑ r ∈ Finset.range (2 ^ M), ∑ q ∈ Finset.range (2 ^ (N - M)),
        (diffQuot f (((r + 2 ^ M * q : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ N,
            ((r + 2 ^ M * q : ℕ) : ℤ_[2])) -
          diffQuot f ((r : ℤ_[2]), (r : ℤ_[2]))) +
      (2 : ℚ_[2]) ^ (N - M) * ∑ r ∈ Finset.range (2 ^ M), diffQuot f ((r : ℤ_[2]), (r : ℤ_[2]))‖
      ≤ ε / 4 :=
    le_trans (norm_add_le_max_padic _ _) (max_le hpart1 hpart2)
  linarith

/-- **Schikhof Prop. 55.2 (Existence)**: For every `f ∈ C¹(ℤ₂)`, the Volkenborn Riemann sums
    converge to `volkenbornInt f`. -/
theorem volkenbornInt_tendsto {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    Tendsto (volkenbornSum f) atTop (nhds (volkenbornInt f)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (volkenbornSum_cauchySeq hf)
  have heq : volkenbornInt f = L := hL.limUnder_eq
  rwa [heq]

/-- Uniqueness of the Volkenborn integral from a known limit of Riemann sums. -/
lemma volkenbornInt_eq_of_tendsto {f : ℤ_[2] → ℚ_[2]} {L : ℚ_[2]}
    (h : Tendsto (volkenbornSum f) atTop (nhds L)) : volkenbornInt f = L :=
  h.limUnder_eq

/-- **Schikhof Prop. 55.2 (Continuity bound)**: `‖∫_{ℤ₂} f(t) dt‖ ≤ 2 ‖f‖_{C¹}`. -/
theorem volkenbornInt_norm_le {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    ‖volkenbornInt f‖ ≤ 2 * c1Norm f := by
  have hlim : Tendsto (fun N => ‖volkenbornSum f N‖) atTop (nhds ‖volkenbornInt f‖) :=
    (continuous_norm.tendsto _).comp (volkenbornInt_tendsto hf)
  exact le_of_tendsto hlim (Eventually.of_forall (volkenbornSum_norm_le hf))

/-- Linearity (addition) of the Volkenborn integral. -/
theorem volkenbornInt_add {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    volkenbornInt (fun t => f t + g t) = volkenbornInt f + volkenbornInt g := by
  apply volkenbornInt_eq_of_tendsto
  have hsum : volkenbornSum (fun t => f t + g t) = fun N => volkenbornSum f N + volkenbornSum g N := by
    ext N; simp [volkenbornSum, Finset.sum_add_distrib, mul_add]
  rw [hsum]
  exact (volkenbornInt_tendsto hf).add (volkenbornInt_tendsto hg)

/-- Linearity (scalar multiplication) of the Volkenborn integral. -/
theorem volkenbornInt_smul (c : ℚ_[2]) {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    volkenbornInt (fun t => c * f t) = c * volkenbornInt f := by
  apply volkenbornInt_eq_of_tendsto
  have hmul : volkenbornSum (fun t => c * f t) = fun N => c * volkenbornSum f N := by
    ext N; simp [volkenbornSum, ← Finset.mul_sum]; ring
  rw [hmul]
  exact tendsto_const_nhds.mul (volkenbornInt_tendsto hf)

lemma volkenbornInt_neg {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    volkenbornInt (fun t => -f t) = -volkenbornInt f := by
  simpa using volkenbornInt_smul (-1) hf

lemma volkenbornInt_sub {f g : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (hg : StrictDiffZ2 g) :
    volkenbornInt (fun t => f t - g t) = volkenbornInt f - volkenbornInt g := by
  simpa [sub_eq_add_neg, volkenbornInt_neg hg] using volkenbornInt_add hf (strictDiffZ2_neg hg)

lemma volkenbornInt_zero : volkenbornInt (fun _ : ℤ_[2] => (0 : ℚ_[2])) = 0 := by
  apply volkenbornInt_eq_of_tendsto
  have : volkenbornSum (fun _ : ℤ_[2] => (0 : ℚ_[2])) = fun _ => 0 := by
    ext N; simp [volkenbornSum]
  rw [this]
  exact tendsto_const_nhds

/-- Linearity (finite sums) of the Volkenborn integral. -/
theorem volkenbornInt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ_[2] → ℚ_[2])
    (hf : ∀ i ∈ s, StrictDiffZ2 (f i)) :
    volkenbornInt (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, volkenbornInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using volkenbornInt_zero
  | insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    rw [volkenbornInt_add (hf a (Finset.mem_insert_self a s))
      (strictDiffZ2_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Limit interchange for `C¹`-convergent sequences. -/
theorem volkenbornInt_tendsto_of_c1Norm {f : ℕ → ℤ_[2] → ℚ_[2]} {g : ℤ_[2] → ℚ_[2]}
    (hf : ∀ n, StrictDiffZ2 (f n)) (hg : StrictDiffZ2 g)
    (hconv : Tendsto (fun n => c1Norm (fun t => f n t - g t)) atTop (nhds 0)) :
    Tendsto (fun n => volkenbornInt (f n)) atTop (nhds (volkenbornInt g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => 2 * c1Norm (fun t => f n t - g t))
    (fun n => norm_nonneg _) (fun n => ?_) ?_
  · rw [← volkenbornInt_sub (hf n) hg]
    exact volkenbornInt_norm_le (strictDiffZ2_sub (hf n) hg)
  · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hconv

/-- Term-by-term Volkenborn integration for `C¹`-convergent series. -/
theorem volkenbornInt_tsum_of_c1Norm {g : ℕ → ℤ_[2] → ℚ_[2]} (hg : ∀ r, StrictDiffZ2 (g r))
    (htend : Tendsto (fun r => c1Norm (g r)) atTop (nhds 0)) :
    HasSum (fun r => volkenbornInt (g r)) (volkenbornInt (fun t => ∑' r, g r t)) ∧
    volkenbornInt (fun t => ∑' r, g r t) = ∑' r, volkenbornInt (g r) := by
  have hres := strictDiffZ2_tsum hg htend
  have hterm_zero : Tendsto (fun r => volkenbornInt (g r)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun r => norm_nonneg _) (fun r => volkenbornInt_norm_le (hg r))
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul htend)
  have hsummable := summable_of_tendsto_zero hterm_zero
  have hlim_part : Tendsto (fun N => ∑ r ∈ Finset.range N, volkenbornInt (g r)) atTop
      (nhds (volkenbornInt (fun t => ∑' r, g r t))) := by
    have heq : (fun N => ∑ r ∈ Finset.range N, volkenbornInt (g r)) =
        fun N => volkenbornInt (fun t => ∑ r ∈ Finset.range N, g r t) := by
      ext N; exact (volkenbornInt_finset_sum _ _ fun r _ => hg r).symm
    rw [heq]
    exact volkenbornInt_tendsto_of_c1Norm
      (fun N => strictDiffZ2_finset_sum _ _ fun r _ => hg r) hres.1 hres.2.1
  have heq_tsum : ∑' r, volkenbornInt (g r) = volkenbornInt (fun t => ∑' r, g r t) :=
    tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat hlim_part
  exact ⟨heq_tsum ▸ hsummable.hasSum, heq_tsum.symm⟩

/-! ### Part 4: Lemma 2.1 (Shift Identity, Mahler Basis, Bernoulli Polynomials) -/

/-- **Lemma 2.1(a)** (base case `j = 1`): `∫ f(t + 1) dt = ∫ f(t) dt + f'(0)`. -/
lemma volkenbornInt_shift_one {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) :
    volkenbornInt (fun t => f (t + 1)) = volkenbornInt f + derivZ2 f 0 := by
  have hsub : volkenbornInt (fun t => f (t + 1)) - volkenbornInt f = derivZ2 f 0 := by
    have htend1 := volkenbornInt_tendsto (strictDiffZ2_shift hf 1)
    have htend0 := volkenbornInt_tendsto hf
    have hdiff := htend1.sub htend0
    have htel : (fun N => volkenbornSum (fun t => f (t + 1)) N - volkenbornSum f N) =
        fun N => diffQuot f ((2 : ℤ_[2]) ^ N, 0) := by
      ext N
      unfold volkenbornSum
      have hsum : ∑ t ∈ Finset.range (2 ^ N), f ((t : ℤ_[2]) + 1) -
          ∑ t ∈ Finset.range (2 ^ N), f (t : ℤ_[2]) =
          f ((2 : ℤ_[2]) ^ N) - f 0 := by
        have h1 : ∑ t ∈ Finset.range (2 ^ N), (f ((t : ℤ_[2]) + 1) - f (t : ℤ_[2])) =
            f ((2 ^ N : ℕ) : ℤ_[2]) - f ((0 : ℕ) : ℤ_[2]) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Finset.sum_range_sub (fun k : ℕ => f (k : ℤ_[2])) (2 ^ N)
        rw [Finset.sum_sub_distrib] at h1
        simpa using h1
      have hne : (2 : ℤ_[2]) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      rw [← mul_sub, hsum, hf.diffQuot_eq_of_ne hne, PadicInt.coe_pow, padicInt_coe_two,
        PadicInt.coe_zero, sub_zero, div_eq_inv_mul]
    rw [htel] at hdiff
    have hlim_dq : Tendsto (fun N => diffQuot f ((2 : ℤ_[2]) ^ N, 0)) atTop (nhds (derivZ2 f 0)) := by
      have hp : Tendsto (fun N : ℕ => ((2 : ℤ_[2]) ^ N, (0 : ℤ_[2]))) atTop (nhds (0, 0)) :=
        tendsto_two_pow_padicInt.prodMk_nhds tendsto_const_nhds
      exact (hf.continuous_diffQuot.tendsto (0, 0)).comp hp
    exact tendsto_nhds_unique hdiff hlim_dq
  linear_combination hsub

/-- **Lemma 2.1(a)** (Shift identity): for every `f ∈ C¹(ℤ₂)` and `j : ℕ`,
    `∫_{ℤ₂} f(t + j) dt = ∫_{ℤ₂} f(t) dt + ∑_{m=0}^{j-1} f'(m)`. -/
theorem lemma_2_1_a {f : ℤ_[2] → ℚ_[2]} (hf : StrictDiffZ2 f) (j : ℕ) :
    volkenbornInt (fun t => f (t + (j : ℤ_[2]))) =
      volkenbornInt f + ∑ m ∈ Finset.range j, derivZ2 f (m : ℤ_[2]) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : (fun t : ℤ_[2] => f (t + ((j + 1 : ℕ) : ℤ_[2]))) =
        fun t : ℤ_[2] => (fun s => f (s + (j : ℤ_[2]))) (t + 1) := by
      ext t; push_cast; ring_nf
    rw [heq, volkenbornInt_shift_one (strictDiffZ2_shift hf (j : ℤ_[2])), ih,
      derivZ2_shift hf (j : ℤ_[2]) 0, zero_add, Finset.sum_range_succ, add_assoc]

/-- Hockey-stick identity: `∑_{t=0}^{n-1} C(t, m) = C(n, m + 1)`. -/
lemma sum_range_choose_eq (n m : ℕ) :
    ∑ t ∈ Finset.range n, t.choose m = n.choose (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

/-- Product expansion of `descPochhammer R (m + 1)`:
    `(descPochhammer R (m + 1)).eval x = x * ∏ j ∈ range m, (x - (j + 1))`. -/
lemma descPochhammer_succ_eval {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (descPochhammer R (m + 1)).eval x =
      x * ∏ j ∈ Finset.range m, (x - ((j + 1 : ℕ) : R)) := by
  induction m with
  | zero => simp [descPochhammer_one]
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

/-- **Lemma 2.1(b)** (Mahler basis integral): for every `m : ℕ`,
    `∫_{ℤ₂} (t)_m / m! dt = (-1)^m / (m + 1)`. -/
theorem lemma_2_1_b (m : ℕ) :
    volkenbornInt (fun t : ℤ_[2] =>
      (descPochhammer ℚ_[2] m).eval (t : ℚ_[2]) / (m.factorial : ℚ_[2])) =
      (-1 : ℚ_[2]) ^ m / ((m : ℚ_[2]) + 1) := by
  apply volkenbornInt_eq_of_tendsto
  have hsum_eq : volkenbornSum (fun t : ℤ_[2] =>
        (descPochhammer ℚ_[2] m).eval (t : ℚ_[2]) / (m.factorial : ℚ_[2])) =
      fun N : ℕ => (((m + 1).factorial : ℚ_[2]))⁻¹ *
        ∏ j ∈ Finset.range m, ((2 : ℚ_[2]) ^ N - ((j + 1 : ℕ) : ℚ_[2])) := by
    ext N
    unfold volkenbornSum
    have hterm : ∀ t : ℕ,
        (descPochhammer ℚ_[2] m).eval ((t : ℤ_[2]) : ℚ_[2]) / (m.factorial : ℚ_[2]) =
        (t.choose m : ℚ_[2]) := by
      intro t
      have hcoe : ((t : ℤ_[2]) : ℚ_[2]) = (t : ℚ_[2]) := by simp
      rw [hcoe, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      have hfac : (m.factorial : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hfac]
    have hsum1 : ∑ t ∈ Finset.range (2 ^ N),
        (descPochhammer ℚ_[2] m).eval ((t : ℤ_[2]) : ℚ_[2]) / (m.factorial : ℚ_[2]) =
        ((2 ^ N).choose (m + 1) : ℚ_[2]) := by
      rw [Finset.sum_congr rfl fun t _ => hterm t, ← Nat.cast_sum, sum_range_choose_eq]
    rw [hsum1]
    have hchoose : (((m + 1).factorial : ℚ_[2])) * ((2 ^ N).choose (m + 1) : ℚ_[2]) =
        (2 : ℚ_[2]) ^ N * ∏ j ∈ Finset.range m, ((2 : ℚ_[2]) ^ N - ((j + 1 : ℕ) : ℚ_[2])) := by
      have h1 : (((m + 1).factorial * (2 ^ N).choose (m + 1) : ℕ) : ℚ_[2]) =
          ((2 ^ N).descFactorial (m + 1) : ℚ_[2]) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      have h2 := descPochhammer_eval_eq_descFactorial (R := ℚ_[2]) (2 ^ N) (m + 1)
      have h3 := descPochhammer_succ_eval (R := ℚ_[2]) m ((2 ^ N : ℕ) : ℚ_[2])
      push_cast at h1 h2 h3 ⊢
      rw [← h1] at h2
      rw [← h2, h3]
    have h2N : (2 : ℚ_[2]) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have hfac : (((m + 1).factorial : ℚ_[2])) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp [h2N, hfac]
    linear_combination hchoose
  rw [hsum_eq]
  have hprod_tend : Tendsto
      (fun N : ℕ => ∏ j ∈ Finset.range m, ((2 : ℚ_[2]) ^ N - ((j + 1 : ℕ) : ℚ_[2])))
      atTop (nhds (∏ j ∈ Finset.range m, ((0 : ℚ_[2]) - ((j + 1 : ℕ) : ℚ_[2])))) :=
    tendsto_finsetProd (Finset.range m) fun j _ =>
      tendsto_two_pow_padic.sub tendsto_const_nhds
  have hprod_val : ∏ j ∈ Finset.range m, ((0 : ℚ_[2]) - ((j + 1 : ℕ) : ℚ_[2])) =
      (-1 : ℚ_[2]) ^ m * (m.factorial : ℚ_[2]) := by
    clear hsum_eq hprod_tend
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, pow_succ, Nat.factorial_succ]
      push_cast
      ring
  rw [hprod_val] at hprod_tend
  have hlim := tendsto_const_nhds (x := (((m + 1).factorial : ℚ_[2]))⁻¹).mul hprod_tend
  have heq_target : (((m + 1).factorial : ℚ_[2]))⁻¹ * ((-1 : ℚ_[2]) ^ m * (m.factorial : ℚ_[2])) =
      (-1 : ℚ_[2]) ^ m / ((m : ℚ_[2]) + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    have hfac : (m.factorial : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℚ_[2]) + 1) ≠ 0 := by
      have : ((m + 1 : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simpa using this
    field_simp [hfac, hm1]
  rwa [heq_target] at hlim

/-- Difference quotient of any polynomial `P ∈ ℚ_[2][X]` along `h_N = 2^N → 0` converges
    to `P.derivative.eval a`. -/
lemma tendsto_polynomial_diffQuot (P : Polynomial ℚ_[2]) (a : ℚ_[2]) :
    Tendsto (fun N : ℕ => (P.eval (a + (2 : ℚ_[2]) ^ N) - P.eval a) / (2 : ℚ_[2]) ^ N)
      atTop (nhds (P.derivative.eval a)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun N : ℕ => ((p + q).eval (a + (2 : ℚ_[2]) ^ N) - (p + q).eval a) /
          (2 : ℚ_[2]) ^ N) =
        fun N : ℕ => (p.eval (a + (2 : ℚ_[2]) ^ N) - p.eval a) / (2 : ℚ_[2]) ^ N +
          (q.eval (a + (2 : ℚ_[2]) ^ N) - q.eval a) / (2 : ℚ_[2]) ^ N := by
      ext N; simp [Polynomial.eval_add]; ring
    rw [heq, Polynomial.derivative_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n c =>
    cases n with
    | zero =>
      simp
    | succ n =>
      have heq : (fun N : ℕ =>
            ((Polynomial.monomial (n + 1) c).eval (a + (2 : ℚ_[2]) ^ N) -
              (Polynomial.monomial (n + 1) c).eval a) / (2 : ℚ_[2]) ^ N) =
          fun N : ℕ => c * ∑ i ∈ Finset.range (n + 1),
            (a + (2 : ℚ_[2]) ^ N) ^ i * a ^ (n - i) := by
        ext N
        simp only [Polynomial.eval_monomial]
        have h2N : (2 : ℚ_[2]) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
        have hgeom : (a + (2 : ℚ_[2]) ^ N) ^ (n + 1) - a ^ (n + 1) =
            (2 : ℚ_[2]) ^ N * ∑ i ∈ Finset.range (n + 1),
              (a + (2 : ℚ_[2]) ^ N) ^ i * a ^ (n - i) := by
          have := geom_sum₂_mul (a + (2 : ℚ_[2]) ^ N) a (n + 1)
          simp only [add_sub_cancel_left] at this
          rw [mul_comm] at this
          exact this.symm
        rw [← mul_sub, hgeom]
        field_simp [h2N]
      rw [heq, Polynomial.derivative_monomial, Polynomial.eval_monomial]
      have hsum_tend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (n + 1),
            (a + (2 : ℚ_[2]) ^ N) ^ i * a ^ (n - i)) atTop
          (nhds (∑ i ∈ Finset.range (n + 1), (a + 0) ^ i * a ^ (n - i))) :=
        tendsto_finsetSum (Finset.range (n + 1)) fun i _ =>
          ((tendsto_const_nhds.add tendsto_two_pow_padic).pow i).mul tendsto_const_nhds
      have hsum_val : ∑ i ∈ Finset.range (n + 1), (a + 0) ^ i * a ^ (n - i) =
          ((n + 1 : ℕ) : ℚ_[2]) * a ^ n := by
        have hterm : ∀ i ∈ Finset.range (n + 1), (a + 0) ^ i * a ^ (n - i) = a ^ n := by
          intro i hi
          rw [add_zero, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_val] at hsum_tend
      have hlim := tendsto_const_nhds (x := c).mul hsum_tend
      simpa [mul_assoc, mul_left_comm, mul_comm] using hlim

/-- **Lemma 2.1(c)** (Bernoulli polynomial integral): for every `k : ℕ` and `a : ℚ_[2]`,
    `∫_{ℤ₂} (t + a)^k dt = B_k(a)`. -/
theorem lemma_2_1_c (k : ℕ) (a : ℚ_[2]) :
    volkenbornInt (fun t : ℤ_[2] => ((t : ℚ_[2]) + a) ^ k) =
      (Polynomial.bernoulli k).eval₂ (Rat.castHom ℚ_[2]) a := by
  apply volkenbornInt_eq_of_tendsto
  let P : Polynomial ℚ_[2] := (Polynomial.bernoulli (k + 1)).map (Rat.castHom ℚ_[2])
  have hstep : ∀ x : ℚ_[2], P.eval (x + 1) - P.eval x = ((k + 1 : ℕ) : ℚ_[2]) * x ^ k := by
    intro x
    have hpoly := Polynomial.bernoulli_comp_one_add_X (k + 1)
    have hmap := congrArg (Polynomial.eval₂ (Rat.castHom ℚ_[2]) x) hpoly
    simp only [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_X, nsmul_eq_mul, Nat.add_sub_cancel, Polynomial.eval₂_mul,
      Polynomial.eval₂_natCast, Polynomial.eval₂_pow] at hmap
    have heval : ∀ y : ℚ_[2], P.eval y = (Polynomial.bernoulli (k + 1)).eval₂ (Rat.castHom ℚ_[2]) y :=
      fun y => Polynomial.eval_map (Rat.castHom ℚ_[2]) y
    rw [heval (x + 1), heval x, add_comm x 1, hmap]
    ring
  have hsum_eq : volkenbornSum (fun t : ℤ_[2] => ((t : ℚ_[2]) + a) ^ k) =
      fun N : ℕ => ((k + 1 : ℕ) : ℚ_[2])⁻¹ *
        ((P.eval (a + (2 : ℚ_[2]) ^ N) - P.eval a) / (2 : ℚ_[2]) ^ N) := by
    ext N
    unfold volkenbornSum
    have htel : ((k + 1 : ℕ) : ℚ_[2]) * ∑ t ∈ Finset.range (2 ^ N), (((t : ℤ_[2]) : ℚ_[2]) + a) ^ k =
        P.eval (a + (2 : ℚ_[2]) ^ N) - P.eval a := by
      rw [Finset.mul_sum]
      have hterm : ∀ t : ℕ, ((k + 1 : ℕ) : ℚ_[2]) * (((t : ℤ_[2]) : ℚ_[2]) + a) ^ k =
          P.eval (a + ((t + 1 : ℕ) : ℚ_[2])) - P.eval (a + (t : ℚ_[2])) := by
        intro t
        have h1 := hstep (a + (t : ℚ_[2]))
        have hcoe : ((t : ℤ_[2]) : ℚ_[2]) = (t : ℚ_[2]) := by simp
        rw [hcoe, add_comm (t : ℚ_[2]) a, ← h1]
        congr 1; push_cast; ring_nf
      calc ∑ t ∈ Finset.range (2 ^ N), ((k + 1 : ℕ) : ℚ_[2]) * (((t : ℤ_[2]) : ℚ_[2]) + a) ^ k
          = ∑ t ∈ Finset.range (2 ^ N),
              (P.eval (a + ((t + 1 : ℕ) : ℚ_[2])) - P.eval (a + (t : ℚ_[2]))) :=
            Finset.sum_congr rfl fun t _ => hterm t
        _ = P.eval (a + ((2 ^ N : ℕ) : ℚ_[2])) - P.eval (a + ((0 : ℕ) : ℚ_[2])) :=
            Finset.sum_range_sub (fun t : ℕ => P.eval (a + (t : ℚ_[2]))) (2 ^ N)
        _ = P.eval (a + (2 : ℚ_[2]) ^ N) - P.eval a := by simp
    have hk1 : ((k + 1 : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h2N : (2 : ℚ_[2]) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    field_simp [hk1, h2N]
    linear_combination htel
  rw [hsum_eq]
  have hlim := tendsto_const_nhds (x := ((k + 1 : ℕ) : ℚ_[2])⁻¹).mul
    (tendsto_polynomial_diffQuot P a)
  have hderiv : P.derivative.eval a =
      ((k + 1 : ℕ) : ℚ_[2]) * (Polynomial.bernoulli k).eval₂ (Rat.castHom ℚ_[2]) a := by
    have hd : P.derivative = (Polynomial.derivative (Polynomial.bernoulli (k + 1))).map (Rat.castHom ℚ_[2]) := by
      simp [P, Polynomial.derivative_map]
    rw [hd, Polynomial.derivative_bernoulli_add_one k, Polynomial.eval_map]
    simp [Polynomial.eval₂_mul]
  rw [hderiv] at hlim
  have hk1 : ((k : ℚ_[2]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast at hlim ⊢
  rwa [inv_mul_cancel_left₀ hk1] at hlim

/-! ### Part 5: Proposition 2.2 (`W2 = 6 * beta2At4`) -/

/-- The Volkenborn integral `W₂ := ∫_{ℤ₂} (4t + 1)⁻³ dt ∈ ℚ₂` (Eq. 2.7). -/
noncomputable def W2 : ℚ_[2] :=
  volkenbornInt (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3)

lemma strictDiffZ2_four_mul_add_one :
    StrictDiffZ2 (fun t : ℤ_[2] => (4 : ℚ_[2]) * (t : ℚ_[2]) + 1) :=
  strictDiffZ2_add (strictDiffZ2_smul 4 strictDiffZ2_id) (strictDiffZ2_const 1)

lemma strictDiffZ2_W2_integrand :
    StrictDiffZ2 (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3) :=
  strictDiffZ2_pow_nat (strictDiffZ2_inv strictDiffZ2_four_mul_add_one four_mul_add_one_ne_zero) 3

/-- For odd `m ≥ 1`, `B_{m, χ_{-4}} = (1/2) * 4^m * B_m(1/4)`. -/
lemma genBernoulliChiNeg4_odd {m : ℕ} (hm_odd : Odd m) (hm_pos : 1 ≤ m) :
    genBernoulliChiNeg4 m = (1 / 2 : ℚ) * (4 : ℚ) ^ m * (Polynomial.bernoulli m).eval (1 / 4 : ℚ) := by
  unfold genBernoulliChiNeg4
  have h34 : (3 / 4 : ℚ) = 1 - (1 / 4 : ℚ) := by norm_num
  rw [h34, Polynomial.bernoulli_eval_one_sub m (1 / 4 : ℚ), hm_odd.neg_one_pow]
  have hpow : (4 : ℚ) ^ m = 4 * (4 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ, mul_comm]
  rw [hpow]
  ring

/-- For `r ≥ 3`, letting `m = 2^r - 3`, we have
    `∫_{ℤ₂} (4t + 1)^m dt = -2 * m * beta2At4Seq r`. -/
lemma volkenbornInt_four_mul_add_one_pow {r : ℕ} (hr : 3 ≤ r) :
    volkenbornInt (fun t : ℤ_[2] => ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r - 3)) =
      -2 * ((2 ^ r - 3 : ℕ) : ℚ_[2]) * beta2At4Seq r := by
  set m : ℕ := 2 ^ r - 3
  have h2r_ge : 8 ≤ 2 ^ r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hm_pos : 1 ≤ m := by omega
  have hm_odd : Odd m := by
    have heven : Even (2 ^ r) := by
      have : r = (r - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      rw [this, pow_succ]
      exact ⟨2 ^ (r - 1), by ring⟩
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - 2, ?_⟩
    omega
  have hfun : (fun t : ℤ_[2] => ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ m) =
      fun t : ℤ_[2] => (4 : ℚ_[2]) ^ m * ((t : ℚ_[2]) + (1 / 4 : ℚ_[2])) ^ m := by
    ext t
    rw [← mul_pow]
    congr 1
    ring
  rw [hfun]
  have hsd_shift : StrictDiffZ2 (fun t : ℤ_[2] => ((t : ℚ_[2]) + (1 / 4 : ℚ_[2])) ^ m) :=
    strictDiffZ2_pow_nat (strictDiffZ2_add strictDiffZ2_id (strictDiffZ2_const _)) m
  rw [volkenbornInt_smul ((4 : ℚ_[2]) ^ m) hsd_shift, lemma_2_1_c m (1 / 4 : ℚ_[2])]
  have h14 : (1 / 4 : ℚ_[2]) = Rat.castHom ℚ_[2] (1 / 4 : ℚ) := by simp
  have heval_rat : (Polynomial.bernoulli m).eval₂ (Rat.castHom ℚ_[2]) (Rat.castHom ℚ_[2] (1 / 4 : ℚ)) =
      (((Polynomial.bernoulli m).eval (1 / 4 : ℚ) : ℚ) : ℚ_[2]) := by
    have h := Polynomial.hom_eval₂ (Polynomial.bernoulli m) (RingHom.id ℚ) (Rat.castHom ℚ_[2]) (1 / 4 : ℚ)
    simpa [Polynomial.eval₂_id] using h.symm
  rw [h14, heval_rat]
  have hgen := genBernoulliChiNeg4_odd hm_odd hm_pos
  have hgen_cast : (genBernoulliChiNeg4 m : ℚ_[2]) =
      (1 / 2 : ℚ_[2]) * (4 : ℚ_[2]) ^ m * (((Polynomial.bernoulli m).eval (1 / 4 : ℚ) : ℚ) : ℚ_[2]) := by
    rw [hgen]
    push_cast
    rfl
  unfold beta2At4Seq
  change (4 : ℚ_[2]) ^ m * (((Polynomial.bernoulli m).eval (1 / 4 : ℚ) : ℚ) : ℚ_[2]) =
    -2 * (m : ℚ_[2]) * (((-genBernoulliChiNeg4 m / (m : ℚ) : ℚ)) : ℚ_[2])
  have hm_ne : (m : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [hgen_cast]
  field_simp [hm_ne]

/-- Elementary inequality `j ≤ 2^(2*j - 2)` for all `j ≥ 1`. -/
lemma le_two_pow_two_mul_sub_two {j : ℕ} (hj : 1 ≤ j) : j ≤ 2 ^ (2 * j - 2) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hstep : 2 * (j + 1) - 2 = (2 * j - 2) + 2 := by omega
    rw [hstep, pow_add]
    calc j + 1 ≤ 2 * j := by omega
      _ ≤ 2 * 2 ^ (2 * j - 2) := Nat.mul_le_mul_left 2 ih
      _ ≤ 2 ^ (2 * j - 2) * 2 ^ 2 := by norm_num; linarith

/-- Norm of a nonzero natural number in `ℚ_[2]` in terms of `padicValNat 2`. -/
lemma norm_natCast_padic_eq (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℚ_[2])‖ = (2 : ℝ) ^ (-(padicValNat 2 n : ℤ)) := by
  have hpow : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  obtain ⟨m, hm⟩ := hpow
  have h2_ndvd : ¬ (2 ∣ m) := by
    intro h2m
    obtain ⟨k, hk⟩ := h2m
    have hdvd : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      refine ⟨k, ?_⟩
      calc n = 2 ^ padicValNat 2 n * m := hm
        _ = 2 ^ padicValNat 2 n * (2 * k) := by rw [hk]
        _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [pow_succ]; ring
    have hle := (padicValNat_dvd_iff_le hn).mp hdvd
    omega
  have hm_odd : m = 2 * (m / 2) + 1 := by omega
  have hm_norm : ‖(m : ℚ_[2])‖ = 1 := by
    have hm_cast : (m : ℚ_[2]) = 1 + (2 : ℚ_[2]) * ((m / 2 : ℕ) : ℚ_[2]) := by
      have : (m : ℚ_[2]) = ((2 * (m / 2) + 1 : ℕ) : ℚ_[2]) := by exact_mod_cast hm_odd
      rw [this]; push_cast; ring
    have h2lt : ‖(2 : ℚ_[2]) * ((m / 2 : ℕ) : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
      rw [norm_mul, norm_one]
      have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
      have hq : ‖((m / 2 : ℕ) : ℚ_[2])‖ ≤ 1 := by
        have : (((m / 2 : ℕ) : ℤ_[2]) : ℚ_[2]) = ((m / 2 : ℕ) : ℚ_[2]) := by simp
        rw [← this]
        exact coe_padicInt_norm_le_one _
      rw [h2]; linarith
    rw [hm_cast, norm_add_eq_left_of_lt h2lt, norm_one]
  have hcast : (n : ℚ_[2]) = (2 : ℚ_[2]) ^ padicValNat 2 n * (m : ℚ_[2]) := by
    exact_mod_cast hm
  rw [hcast, norm_mul, norm_two_pow_padic, hm_norm, mul_one]

/-- Coefficient 2-adic norm bound for `g_r(t) = (4t + 1)^{2^r} - 1`:
    for all `1 ≤ j ≤ 2^r`, `‖C(2^r, j) * 4^j‖ ≤ 2^{-(r + 2)}`. -/
lemma norm_choose_two_pow_mul_four_pow_le (r j : ℕ) (hj1 : 1 ≤ j) (_hjr : j ≤ 2 ^ r) :
    ‖((2 ^ r).choose j : ℚ_[2]) * (4 : ℚ_[2]) ^ j‖ ≤ (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) := by
  have hj_ne : j ≠ 0 := by omega
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hcomb : j * (2 ^ r).choose j = 2 ^ r * (2 ^ r - 1).choose (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ r - 1) (j - 1)
    rw [Nat.sub_add_cancel h2r_pos, Nat.sub_add_cancel hj1] at h
    linarith
  have hcomb_q : ((2 ^ r).choose j : ℚ_[2]) * (4 : ℚ_[2]) ^ j =
      (2 : ℚ_[2]) ^ r * (4 : ℚ_[2]) ^ j / (j : ℚ_[2]) * ((2 ^ r - 1).choose (j - 1) : ℚ_[2]) := by
    have hjq : (j : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne
    have hcq : (j : ℚ_[2]) * ((2 ^ r).choose j : ℚ_[2]) =
        (2 : ℚ_[2]) ^ r * ((2 ^ r - 1).choose (j - 1) : ℚ_[2]) := by
      exact_mod_cast hcomb
    calc ((2 ^ r).choose j : ℚ_[2]) * (4 : ℚ_[2]) ^ j
        = ((j : ℚ_[2]) * ((2 ^ r).choose j : ℚ_[2])) * (4 : ℚ_[2]) ^ j / (j : ℚ_[2]) := by
          field_simp [hjq]
      _ = ((2 : ℚ_[2]) ^ r * ((2 ^ r - 1).choose (j - 1) : ℚ_[2])) * (4 : ℚ_[2]) ^ j / (j : ℚ_[2]) := by
          rw [hcq]
      _ = (2 : ℚ_[2]) ^ r * (4 : ℚ_[2]) ^ j / (j : ℚ_[2]) * ((2 ^ r - 1).choose (j - 1) : ℚ_[2]) := by
          ring
  rw [hcomb_q, norm_mul, norm_div, norm_mul]
  have hc_le : ‖((2 ^ r - 1).choose (j - 1) : ℚ_[2])‖ ≤ 1 := by
    have : ((((2 ^ r - 1).choose (j - 1) : ℕ) : ℤ_[2]) : ℚ_[2]) =
        ((2 ^ r - 1).choose (j - 1) : ℚ_[2]) := by simp
    rw [← this]
    exact coe_padicInt_norm_le_one _
  have h4j : ‖(4 : ℚ_[2]) ^ j‖ = (2 : ℝ) ^ (-((2 * j : ℕ) : ℤ)) := by
    have : (4 : ℚ_[2]) ^ j = (2 : ℚ_[2]) ^ (2 * j) := by
      rw [pow_mul]; norm_num
    rw [this, norm_two_pow_padic]
  rw [norm_two_pow_padic, h4j, norm_natCast_padic_eq j hj_ne]
  have hv_le : padicValNat 2 j ≤ 2 * j - 2 := by
    have h1 : 2 ^ padicValNat 2 j ≤ j :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : 2 ^ padicValNat 2 j ≤ 2 ^ (2 * j - 2) :=
      le_trans h1 (le_two_pow_two_mul_sub_two hj1)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2
  have hexp : -(r : ℤ) + -((2 * j : ℕ) : ℤ) - -(padicValNat 2 j : ℤ) ≤ -((r + 2 : ℕ) : ℤ) := by
    omega
  calc (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (-((2 * j : ℕ) : ℤ)) /
        (2 : ℝ) ^ (-(padicValNat 2 j : ℤ)) * ‖((2 ^ r - 1).choose (j - 1) : ℚ_[2])‖
      ≤ (2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ (-((2 * j : ℕ) : ℤ)) /
        (2 : ℝ) ^ (-(padicValNat 2 j : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left hc_le (by positivity)
    _ = (2 : ℝ) ^ (-(r : ℤ) + -((2 * j : ℕ) : ℤ) - -(padicValNat 2 j : ℤ)) := by
        rw [mul_one, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    _ ≤ (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hexp

/-- `C¹`-norm convergence `(4t + 1)^{2^r - 3} → (4t + 1)^{-3}` as `r → ∞`. -/
lemma c1Norm_four_mul_add_one_pow_sub_tendsto :
    Tendsto (fun r : ℕ => c1Norm (fun t : ℤ_[2] =>
      ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r - 3) - (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3))
      atTop (nhds 0) := by
  let g : ℕ → ℤ_[2] → ℚ_[2] := fun r t => ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r) - 1
  have hg_expand : ∀ r t, g r t =
      ∑ j ∈ Finset.Icc 1 (2 ^ r), ((2 ^ r).choose j : ℚ_[2]) * (4 : ℚ_[2]) ^ j * (t : ℚ_[2]) ^ j := by
    intro r t
    simp only [g]
    have hbin := add_pow ((4 : ℚ_[2]) * (t : ℚ_[2])) (1 : ℚ_[2]) (2 ^ r)
    rw [hbin, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (2 ^ r))]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, add_sub_cancel_left]
    have hIco : Finset.Ico 1 (2 ^ r + 1) = Finset.Icc 1 (2 ^ r) := rfl
    rw [hIco]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  have hg_sd : ∀ r, StrictDiffZ2 (g r) := fun r =>
    strictDiffZ2_sub (strictDiffZ2_pow_nat strictDiffZ2_four_mul_add_one (2 ^ r))
      (strictDiffZ2_const 1)
  have hg_norm : ∀ r, c1Norm (g r) ≤ (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) := by
    intro r
    have hfun : g r = fun t : ℤ_[2] =>
        ∑ j ∈ Finset.Icc 1 (2 ^ r),
          ((2 ^ r).choose j : ℚ_[2]) * (4 : ℚ_[2]) ^ j * (t : ℚ_[2]) ^ j := by
      ext t; exact hg_expand r t
    rw [hfun]
    apply c1Norm_finset_sum_le
    · intro j _
      exact strictDiffZ2_smul _ (strictDiffZ2_pow j)
    · positivity
    · intro j hj
      rw [c1Norm_smul _ (strictDiffZ2_pow j), c1Norm_pow, mul_one]
      exact norm_choose_two_pow_mul_four_pow_le r j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hbound : ∀ᶠ r in atTop,
      c1Norm (fun t : ℤ_[2] =>
        ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r - 3) - (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3) ≤
      c1Norm (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3) * (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with r hr
    have h2r_ge : 3 ≤ 2 ^ r := by
      calc 3 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have hfac : (fun t : ℤ_[2] =>
        ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r - 3) - (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3) =
        fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3 * g r t := by
      ext t
      have hne := four_mul_add_one_ne_zero t
      simp only [g, mul_sub, mul_one, inv_pow]
      congr 1
      have hpow : ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r) =
          ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ 3 * ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r - 3) := by
        rw [← pow_add, Nat.add_sub_of_le h2r_ge]
      rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hne), one_mul]
    rw [hfac]
    calc c1Norm (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3 * g r t)
        ≤ c1Norm (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3) * c1Norm (g r) :=
          c1Norm_mul_le strictDiffZ2_W2_integrand (hg_sd r)
      _ ≤ c1Norm (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3) * (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left (hg_norm r) strictDiffZ2_W2_integrand.c1Norm_nonneg
  have hrhs_tend : Tendsto
      (fun r : ℕ => c1Norm (fun t : ℤ_[2] => (4 * (t : ℚ_[2]) + 1)⁻¹ ^ 3) *
        (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun r : ℕ => (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ))) atTop (nhds 0) := by
      have heq : (fun r : ℕ => (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ))) =
          fun r : ℕ => ((2 : ℝ)⁻¹) ^ (r + 2) := by
        ext r; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [heq]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    simpa using tendsto_const_nhds.mul hpow
  refine squeeze_zero' (Eventually.of_forall fun r => ?_) hbound hrhs_tend
  exact (strictDiffZ2_sub (strictDiffZ2_pow_nat strictDiffZ2_four_mul_add_one (2 ^ r - 3))
    strictDiffZ2_W2_integrand).c1Norm_nonneg

/-- **Proposition 2.2 (part 1)**: `beta2At4Seq → (6 : ℚ_[2])⁻¹ * W2` as `r → ∞`. -/
theorem beta2At4Seq_tendsto_W2 :
    Filter.Tendsto beta2At4Seq Filter.atTop (nhds ((6 : ℚ_[2])⁻¹ * W2)) := by
  have hvolk_tend : Tendsto
      (fun r : ℕ => volkenbornInt (fun t : ℤ_[2] =>
        ((4 : ℚ_[2]) * (t : ℚ_[2]) + 1) ^ (2 ^ r - 3)))
      atTop (nhds W2) :=
    volkenbornInt_tendsto_of_c1Norm
      (fun r => strictDiffZ2_pow_nat strictDiffZ2_four_mul_add_one (2 ^ r - 3))
      strictDiffZ2_W2_integrand
      c1Norm_four_mul_add_one_pow_sub_tendsto
  have hprod_tend : Tendsto
      (fun r : ℕ => -2 * ((2 ^ r - 3 : ℕ) : ℚ_[2]) * beta2At4Seq r)
      atTop (nhds W2) := by
    refine hvolk_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with r hr
    exact volkenbornInt_four_mul_add_one_pow hr
  have hcoeff_tend : Tendsto (fun r : ℕ => -2 * ((2 ^ r - 3 : ℕ) : ℚ_[2])) atTop (nhds (6 : ℚ_[2])) := by
    have h1 : Tendsto (fun r : ℕ => -2 * ((2 : ℚ_[2]) ^ r - 3)) atTop (nhds (-2 * ((0 : ℚ_[2]) - 3))) :=
      tendsto_const_nhds.mul (tendsto_two_pow_padic.sub tendsto_const_nhds)
    have h6 : (-2 : ℚ_[2]) * (0 - 3) = 6 := by norm_num
    rw [h6] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with r hr
    have h2r_ge : 3 ≤ 2 ^ r := by
      calc 3 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    rw [Nat.cast_sub h2r_ge]
    push_cast
    rfl
  have hinv_tend : Tendsto (fun r : ℕ => (-2 * ((2 ^ r - 3 : ℕ) : ℚ_[2]))⁻¹) atTop
      (nhds ((6 : ℚ_[2])⁻¹)) :=
    hcoeff_tend.inv₀ (by norm_num)
  have hmul := hinv_tend.mul hprod_tend
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with r hr
  have h2r_ge : 8 ≤ 2 ^ r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hne : -2 * ((2 ^ r - 3 : ℕ) : ℚ_[2]) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Proposition 2.2 (part 2)**: `beta2At4Seq` converges to `beta2At4`. -/
theorem beta2At4Seq_tendsto :
    Filter.Tendsto beta2At4Seq Filter.atTop (nhds beta2At4) := by
  have heq : beta2At4 = (6 : ℚ_[2])⁻¹ * W2 := beta2At4Seq_tendsto_W2.limUnder_eq
  rw [heq]
  exact beta2At4Seq_tendsto_W2

/-- **Proposition 2.2 (part 3)**: `W2 = 6 * beta2At4`. -/
theorem W2_eq_six_mul_beta2At4 : W2 = 6 * beta2At4 := by
  have heq : beta2At4 = (6 : ℚ_[2])⁻¹ * W2 := beta2At4Seq_tendsto_W2.limUnder_eq
  rw [heq]
  have h6 : (6 : ℚ_[2]) ≠ 0 := by norm_num
  field_simp [h6]

/-! ### Part 6: Lemma 2.3 (Rational Scaling Invariance of `twoAdicIrrationalityMeasure`) -/

/-- Helper for Lemma 2.3: `μ(cξ) ≤ μ(ξ)` for any `c ∈ ℚˣ`. -/
lemma twoAdicIrrationalityMeasure_mul_rat_le (ξ : ℚ_[2]) {c : ℚ} (hc : c ≠ 0) :
    twoAdicIrrationalityMeasure ((c : ℚ_[2]) * ξ) ≤ twoAdicIrrationalityMeasure ξ := by
  unfold twoAdicIrrationalityMeasure
  apply le_sInf
  rintro x ⟨μ, rfl, hμ_pos, H0, hH0⟩
  -- It suffices to show `sInf S₁ ≤ ENNReal.ofReal (μ + ε)` for every `ε > 0`.
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      sInf { y : ENNReal | ∃ ν : ℝ, y = ENNReal.ofReal ν ∧
        IsTwoAdicIrrationalityExponent ((c : ℚ_[2]) * ξ) ν } ≤
      ENNReal.ofReal (μ + ε) := by
    intro ε hε
    apply sInf_le
    refine ⟨μ + ε, rfl, by linarith, ?_⟩
    set u : ℤ := c.num
    set w : ℕ := c.den
    have hu_ne : u ≠ 0 := Rat.num_ne_zero.mpr hc
    have hw_pos : 1 ≤ w := c.pos
    have hu_natAbs_pos : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu_ne
    set M : ℕ := max u.natAbs w
    have hM_pos : 1 ≤ M := le_trans hu_natAbs_pos (le_max_left _ _)
    have hc_padic_ne : (c : ℚ_[2]) ≠ 0 := by exact_mod_cast hc
    have hC_pos : 0 < ‖(c : ℚ_[2])‖ * (M : ℝ) ^ (-μ) := by
      apply mul_pos (norm_pos_iff.mpr hc_padic_ne)
      exact Real.rpow_pos_of_pos (by exact_mod_cast hM_pos) _
    -- Choose H1 ≥ max H0 1 so that `(H1 : ℝ) ^ (-ε) ≤ ‖c‖ * M^(-μ)`
    have htend_eps : Tendsto (fun H : ℕ => (H : ℝ) ^ (-ε)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop] at htend_eps
    obtain ⟨H1', hH1'⟩ := htend_eps (‖(c : ℚ_[2])‖ * (M : ℝ) ^ (-μ)) hC_pos
    refine ⟨max (max H0 1) H1', fun p q hq hH => ?_⟩
    set H : ℕ := max p.natAbs q.natAbs
    have hH_ge_H0 : H0 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
    have hH_ge_1 : 1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
    have hH_ge_H1' : H1' ≤ H := le_trans (le_max_right _ _) hH
    let s : ℤ := if 0 ≤ u then 1 else -1
    have hs_natAbs : s.natAbs = 1 := by
      dsimp only [s]; split_ifs <;> decide
    have hs_mul_u : s * u = (u.natAbs : ℤ) := by
      dsimp only [s]
      split_ifs with h
      · rw [one_mul, Int.natAbs_of_nonneg h]
      · have hle : u ≤ 0 := le_of_lt (lt_of_not_ge h)
        rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos hle]
    let p' : ℤ := s * (w : ℤ) * p
    let q' : ℤ := (u.natAbs : ℤ) * q
    have hq' : 1 ≤ q' := by
      have : (1 : ℤ) ≤ (u.natAbs : ℤ) := by exact_mod_cast hu_natAbs_pos
      nlinarith
    have hp'_abs : p'.natAbs = w * p.natAbs := by
      simp only [p', Int.natAbs_mul, hs_natAbs, one_mul, Int.natAbs_natCast]
    have hq'_abs : q'.natAbs = u.natAbs * q.natAbs := by
      simp only [q', Int.natAbs_mul, Int.natAbs_natCast]
    set H' : ℕ := max p'.natAbs q'.natAbs
    have hH_le_H' : H ≤ H' := by
      refine max_le ?_ ?_
      · exact le_trans (by rw [hp'_abs]; exact Nat.le_mul_of_pos_left _ hw_pos) (le_max_left _ _)
      · exact le_trans (by rw [hq'_abs]; exact Nat.le_mul_of_pos_left _ hu_natAbs_pos) (le_max_right _ _)
    have hH'_le_MH : H' ≤ M * H := by
      refine max_le ?_ ?_
      · rw [hp'_abs]
        exact Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _)
      · rw [hq'_abs]
        exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    have hH0_le_H' : H0 ≤ H' := le_trans hH_ge_H0 hH_le_H'
    have hH'_pos : (0 : ℝ) < (H' : ℝ) := by
      have : 1 ≤ H' := le_trans hH_ge_1 hH_le_H'
      exact_mod_cast this
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge_1
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    -- Algebraic identity `c * ξ - p / q = c * (ξ - p' / q')`
    have hrat_eq : (c : ℚ_[2]) * ξ - (p : ℚ_[2]) / (q : ℚ_[2]) =
        (c : ℚ_[2]) * (ξ - (p' : ℚ_[2]) / (q' : ℚ_[2])) := by
      have hc_eq : (c : ℚ_[2]) = (u : ℚ_[2]) / (w : ℚ_[2]) := by
        have hcw : c = (u : ℚ) / (w : ℚ) := (Rat.num_div_den c).symm
        exact_mod_cast hcw
      have hq_ne : (q : ℚ_[2]) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hw_ne : (w : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hu_ne_q : (u : ℚ_[2]) ≠ 0 := by exact_mod_cast hu_ne
      have huabs_ne : ((u.natAbs : ℤ) : ℚ_[2]) ≠ 0 := by exact_mod_cast (by omega : (u.natAbs : ℤ) ≠ 0)
      have hsu : (s : ℚ_[2]) * (u : ℚ_[2]) = ((u.natAbs : ℤ) : ℚ_[2]) := by exact_mod_cast hs_mul_u
      have hmul_eq : (c : ℚ_[2]) * ((p' : ℚ_[2]) / (q' : ℚ_[2])) = (p : ℚ_[2]) / (q : ℚ_[2]) := by
        simp only [p', q', Int.cast_mul, Int.cast_natCast]
        rw [hc_eq]
        have hsu' : (s : ℚ_[2]) * (u : ℚ_[2]) = ((u.natAbs : ℕ) : ℚ_[2]) := by simpa using hsu
        calc ((u : ℚ_[2]) / (w : ℚ_[2])) * (((s : ℚ_[2]) * (w : ℚ_[2]) * (p : ℚ_[2])) /
              (((u.natAbs : ℕ) : ℚ_[2]) * (q : ℚ_[2])))
            = (((s : ℚ_[2]) * (u : ℚ_[2])) * (w : ℚ_[2]) * (p : ℚ_[2])) /
              ((w : ℚ_[2]) * (((u.natAbs : ℕ) : ℚ_[2]) * (q : ℚ_[2]))) := by ring
          _ = (((u.natAbs : ℕ) : ℚ_[2]) * (w : ℚ_[2]) * (p : ℚ_[2])) /
              ((w : ℚ_[2]) * (((u.natAbs : ℕ) : ℚ_[2]) * (q : ℚ_[2]))) := by rw [hsu']
          _ = (p : ℚ_[2]) / (q : ℚ_[2]) := by
              have huabs_ne' : ((u.natAbs : ℕ) : ℚ_[2]) ≠ 0 := by simpa using huabs_ne
              field_simp [hw_ne, huabs_ne', hq_ne]
      rw [mul_sub, hmul_eq]
    rw [hrat_eq, norm_mul]
    have hbase : (H' : ℝ) ^ (-μ) ≤ ‖ξ - (p' : ℚ_[2]) / (q' : ℚ_[2])‖ := by
      simpa [H', Nat.cast_max] using hH0 p' q' hq' hH0_le_H'
    have hrpow_mono : ((M : ℝ) * (H : ℝ)) ^ (-μ) ≤ (H' : ℝ) ^ (-μ) := by
      have hle : (H' : ℝ) ≤ (M : ℝ) * (H : ℝ) := by exact_mod_cast hH'_le_MH
      exact Real.rpow_le_rpow_of_nonpos hH'_pos hle (by linarith)
    have hHeps_le : (H : ℝ) ^ (-ε) ≤ ‖(c : ℚ_[2])‖ * (M : ℝ) ^ (-μ) := by
      have h1 := hH1' H hH_ge_H1'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hH_pos) _)] at h1
      exact le_of_lt h1
    rw [show (max p.natAbs q.natAbs : ℝ) = (H : ℝ) by simp [H]]
    calc (H : ℝ) ^ (-(μ + ε))
        = (H : ℝ) ^ (-ε) * (H : ℝ) ^ (-μ) := by
          rw [← Real.rpow_add hH_pos]; congr 1; ring
      _ ≤ (‖(c : ℚ_[2])‖ * (M : ℝ) ^ (-μ)) * (H : ℝ) ^ (-μ) :=
          mul_le_mul_of_nonneg_right hHeps_le (Real.rpow_nonneg (le_of_lt hH_pos) _)
      _ = ‖(c : ℚ_[2])‖ * ((M : ℝ) * (H : ℝ)) ^ (-μ) := by
          rw [mul_assoc, Real.mul_rpow (le_of_lt hM_real_pos) (le_of_lt hH_pos)]
      _ ≤ ‖(c : ℚ_[2])‖ * (H' : ℝ) ^ (-μ) :=
          mul_le_mul_of_nonneg_left hrpow_mono (norm_nonneg _)
      _ ≤ ‖(c : ℚ_[2])‖ * ‖ξ - (p' : ℚ_[2]) / (q' : ℚ_[2])‖ :=
          mul_le_mul_of_nonneg_left hbase (norm_nonneg _)
  -- Pass `ε → 0⁺` in `ENNReal`
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  calc sInf { y : ENNReal | ∃ ν : ℝ, y = ENNReal.ofReal ν ∧
          IsTwoAdicIrrationalityExponent ((c : ℚ_[2]) * ξ) ν }
      ≤ ENNReal.ofReal (μ + (δ : ℝ)) := hle_eps (δ : ℝ) hδ_pos
    _ = ENNReal.ofReal μ + ENNReal.ofReal (δ : ℝ) :=
        ENNReal.ofReal_add (le_of_lt hμ_pos) (le_of_lt hδ_pos)
    _ = ENNReal.ofReal μ + (δ : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Lemma 2.3**: Rational scaling invariance of the 2-adic irrationality measure:
    for every `ξ : ℚ_[2]` and `c : ℚ` with `c ≠ 0`, `μ(cξ) = μ(ξ)`. -/
theorem lemma_2_3 (ξ : ℚ_[2]) {c : ℚ} (hc : c ≠ 0) :
    twoAdicIrrationalityMeasure ((c : ℚ_[2]) * ξ) = twoAdicIrrationalityMeasure ξ := by
  apply le_antisymm
  · exact twoAdicIrrationalityMeasure_mul_rat_le ξ hc
  · have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hc
    have h := twoAdicIrrationalityMeasure_mul_rat_le ((c : ℚ_[2]) * ξ) hc_inv
    have hcancel : ((c⁻¹ : ℚ) : ℚ_[2]) * ((c : ℚ_[2]) * ξ) = ξ := by
      have hc_padic : (c : ℚ_[2]) ≠ 0 := by exact_mod_cast hc
      rw [Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hc_padic, one_mul]
    rwa [hcancel] at h

/-- Corollary of Proposition 2.2 and Lemma 2.3: `μ(β₂(4)) = μ(W₂)`. -/
theorem twoAdicIrrationalityMeasure_beta2At4_eq_W2 :
    twoAdicIrrationalityMeasure beta2At4 = twoAdicIrrationalityMeasure W2 := by
  rw [W2_eq_six_mul_beta2At4]
  have h6 : ((6 : ℚ) : ℚ_[2]) = (6 : ℚ_[2]) := by norm_num
  rw [← h6, lemma_2_3 beta2At4 (by norm_num)]

/-- Irrationality of `W₂` implies irrationality of `β₂(4)`. -/
theorem irrational_beta2At4_of_W2 (hW2 : ∀ r : ℚ, W2 ≠ (r : ℚ_[2])) :
    ∀ r : ℚ, beta2At4 ≠ (r : ℚ_[2]) := by
  intro r hr
  apply hW2 (6 * r)
  rw [W2_eq_six_mul_beta2At4, hr]
  push_cast
  rfl

end Irrationality2adicBeta4
