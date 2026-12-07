import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Basic

/-!
# ChallengeDefs: Public Definitions for Theorem 1.1 (`Irrationality2adicBeta4`)

Defines from first principles on top of Mathlib `v4.35.0`:
1. The primitive odd Dirichlet character `χ_{-4}` of conductor 4 (`chiNeg4`).
2. The generalized Bernoulli numbers `B_{m, χ_{-4}}` (`genBernoulliChiNeg4`).
3. The Kubota–Leopoldt 2-adic Dirichlet beta value `β₂(4) = L₂(4, 1) = lim_{r→∞} β(4 - 2^r) ∈ ℚ₂`
   (`beta2At4Seq`, `beta2At4`).
4. The 2-adic irrationality measure `μ(ξ) ∈ ℝ≥0∞` (`IsTwoAdicIrrationalityExponent`,
   `twoAdicIrrationalityMeasure`), matching Eq. (1.2) of the manuscript verbatim.
-/

open Filter Topology

namespace Irrationality2adicBeta4

/-- The primitive odd Dirichlet character `χ_{-4}` of conductor 4. -/
def chiNeg4 (m : ℕ) : ℚ :=
  if m % 2 = 0 then 0 else if m % 4 = 1 then 1 else -1

/-- The `m`-th generalized Bernoulli number attached to `χ_{-4}`:
    `B_{m, χ_{-4}} = 4^{m - 1} ∑_{a=1}^4 χ_{-4}(a) B_m(a / 4) = 4^{m - 1} (B_m(1/4) - B_m(3/4))`. -/
noncomputable def genBernoulliChiNeg4 (m : ℕ) : ℚ :=
  (4 : ℚ) ^ (m - 1) *
    ((Polynomial.bernoulli m).eval (1 / 4 : ℚ) - (Polynomial.bernoulli m).eval (3 / 4 : ℚ))

/-- The interpolating sequence `r ↦ β(4 - 2^r) = -B_{2^r - 3, χ_{-4}} / (2^r - 3)` in `ℚ_[2]`
    (for `r ≥ 3`, where `m_r = 2^r - 3` is odd and `1 - m_r = 4 - 2^r → 4` in `ℤ₂`). -/
noncomputable def beta2At4Seq (r : ℕ) : ℚ_[2] :=
  let m : ℕ := 2 ^ r - 3
  ((-genBernoulliChiNeg4 m / (m : ℚ) : ℚ) : ℚ_[2])

/-- The Kubota–Leopoldt 2-adic Dirichlet beta value `β₂(4) = L₂(4, 1) = lim_{r→∞} β(4 - 2^r) ∈ ℚ₂`. -/
noncomputable def beta2At4 : ℚ_[2] :=
  Filter.limUnder Filter.atTop beta2At4Seq

/-- Predicate asserting that `μ > 0` is an admissible 2-adic irrationality exponent for `ξ ∈ ℚ_[2]`
    (Eq. 1.2): `|ξ - p/q|₂ ≥ max{|p|, |q|}^{-μ}` for all integers `p, q` with `q ≥ 1` and
    `max{|p|, |q|}` sufficiently large. -/
def IsTwoAdicIrrationalityExponent (ξ : ℚ_[2]) (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ H0 : ℕ, ∀ (p q : ℤ), 1 ≤ q →
    H0 ≤ max p.natAbs q.natAbs →
    (max p.natAbs q.natAbs : ℝ) ^ (-μ) ≤ ‖ξ - (p : ℚ_[2]) / (q : ℚ_[2])‖

/-- The 2-adic irrationality measure `μ(ξ) ∈ ℝ≥0∞` (Eq. 1.2): the infimum of all real numbers
    `μ > 0` satisfying `IsTwoAdicIrrationalityExponent ξ μ`. -/
noncomputable def twoAdicIrrationalityMeasure (ξ : ℚ_[2]) : ENNReal :=
  sInf { x : ENNReal | ∃ μ : ℝ, x = ENNReal.ofReal μ ∧ IsTwoAdicIrrationalityExponent ξ μ }

end Irrationality2adicBeta4
