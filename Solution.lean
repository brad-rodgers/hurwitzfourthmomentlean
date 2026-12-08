import Mathlib
import Theorem1Final

/-!
# Solution for `Challenge.lean`

The definitions are copied verbatim from `Challenge.lean`; the comparator checks that they agree.
Each theorem is a one-line bridge to the project: `D4.theorem1_general_of_shiu`,
`D4.theorem1_of_shiu` (both in `Theorem1Final.lean`) and `D4.exists_paperZeta`
(`Theorem1General.lean`).  The definitions here unfold to the project's
`BilinearDivisor.ShiuTau`, `D4.IrrExp`, `D4.theorem1_statement` and
`D4.theorem1_general_statement`, so each bridge is checked by definitional unfolding.
-/

open MeasureTheory intervalIntegral HurwitzZeta Filter

noncomputable section

namespace HRS

/-- The divisor function on `ℤ`: `τ(n)` = number of positive divisors of `|n|`. -/
def tau (n : ℤ) : ℕ := n.natAbs.divisors.card

/-- **Shiu's bound for `τ` in short progressions.**  For `0 < α`, `0 < β < 1/2` there is `κ` such
that, for coprime `u ≥ 1, v`, `2 ≤ x`, `x^α ≤ y ≤ x`, `u < y^{1-β}`, and any finite set `I` of `n`
with `x − y < un + v ≤ x` (and `un + v > 0`):
`∑_{n ∈ I} τ(un+v) ≤ κ (y/u) log x`. -/
def ShiuTau : Prop :=
  ∀ (α β : ℝ), 0 < α → 0 < β → β < 1 / 2 → ∃ κ : ℝ, 0 < κ ∧
    ∀ (u v : ℤ) (x y : ℝ) (I : Finset ℤ),
      1 ≤ u → IsCoprime u v → 2 ≤ x → 0 < y → y ≤ x → x ^ α ≤ y →
      (u : ℝ) < y ^ (1 - β) →
      (∀ n ∈ I, 0 < u * n + v) →
      (∀ n ∈ I, x - y < ((u * n + v : ℤ) : ℝ) ∧ ((u * n + v : ℤ) : ℝ) ≤ x) →
      (∑ n ∈ I, (tau (u * n + v) : ℝ)) ≤ κ * (y / (u : ℝ)) * Real.log x

/-- `x` has irrationality exponent at most `mu`: `|x − p/q| ≥ c q^{-mu}` for all `p/q`. -/
def IrrExp (x : ℝ) (mu : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c * (q : ℝ) ^ (-mu) ≤ |x - (p : ℝ) / (q : ℝ)|

/-- **Theorem 1, `α ∈ (0,1)`**, with Mathlib's Hurwitz zeta function. -/
def Theorem1UnitInterval : Prop :=
  ∀ (α : ℝ) (mu : ℝ), 0 < α → α < 1 → 2 ≤ mu → IrrExp α mu →
    Tendsto
      (fun T : ℝ => ((1 / T) * ∫ t in T..(2 * T),
          ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + t * Complex.I)‖ ^ 4)
        / (2 * (Real.log T) ^ 2))
      atTop (nhds 1)

/-- **Theorem 1, every `α > 0`.**  `Z` is the paper's `ζ(s,α)`: holomorphic off `s = 1` and equal
to `∑_{n≥0} (n+α)^{-s}` for `Re s > 1`. -/
def Theorem1 : Prop :=
  ∀ (α mu : ℝ) (Z : ℂ → ℂ), 0 < α → 2 ≤ mu → IrrExp α mu →
    DifferentiableOn ℂ Z {s | s ≠ 1} →
    (∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => ((n : ℂ) + α) ^ (-s)) (Z s)) →
    Tendsto
      (fun T : ℝ => ((1 / T) * ∫ t in T..(2 * T), ‖Z (1 / 2 + t * Complex.I)‖ ^ 4)
        / (2 * (Real.log T) ^ 2))
      atTop (nhds 1)

theorem theorem1 (hShiu : ShiuTau) : Theorem1 :=
  D4.theorem1_general_of_shiu hShiu

theorem theorem1_unit_interval (hShiu : ShiuTau) : Theorem1UnitInterval :=
  D4.theorem1_of_shiu hShiu

theorem paperZeta_exists (α : ℝ) (hα : 0 < α) (hirr : Irrational α) :
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s | s ≠ 1} ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => ((n : ℂ) + α) ^ (-s)) (Z s) :=
  D4.exists_paperZeta hα hirr

end HRS

/-- info: 'HRS.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HRS.theorem1

/-- info: 'HRS.theorem1_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HRS.theorem1_unit_interval

/-- info: 'HRS.paperZeta_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HRS.paperZeta_exists
