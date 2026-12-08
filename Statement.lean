import Mathlib
open MeasureTheory intervalIntegral HurwitzZeta
noncomputable section

/-- The gamma factor `χ(s) = 2^s π^{s-1} sin(πs/2) Γ(1-s)` of the functional equation. -/
noncomputable def chi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s)

/-- Irrationality exponent (as in the earlier development). -/
def IrrExp (x : ℝ) (mu : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c * (q : ℝ) ^ (-mu) ≤ |x - (p : ℝ) / (q : ℝ)|

/-- **Theorem 1** of Heap–Rodgers–Sahay, with `α` fixed in `(0,1)`:

`(1/T) ∫_T^{2T} ‖ζ(1/2+it, α)‖⁴ dt ∼ 2 (log T)²`.

The paper states this for any irrational `α`; restricting to `α ∈ (0,1)` loses nothing (for
`α ∉ (0,1)` the paper's own final paragraph gives `ζ(s,α) = ζ(s,{α}) + E` with `E` a finite sum of
`(n+{α})^{-s}`, whence `∫|ζ(α)|⁴ = ∫|ζ({α})|⁴ + O(T (log T)^{3/2})` by Hölder against the very
bound being proved), and it has two positive effects: `hurwitzZeta (α : UnitAddCircle)` is then
*literally* the paper's `ζ(s,α) = ∑_{n≥0}(n+α)^{-s}` rather than its 1-periodization, and no
fractional-part reduction is needed.

The general-`α` statement, with the paper's non-periodic `ζ(s,α)`, is
`D4.theorem1_general_statement` (`Theorem1General.lean`), proved from this one. -/
def theorem1_statement : Prop :=
  ∀ (α : ℝ) (mu : ℝ), 0 < α → α < 1 → 2 ≤ mu → IrrExp α mu →
    Filter.Tendsto
      (fun T : ℝ => ((1 / T) * ∫ t in T..(2 * T), ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + t * Complex.I)‖ ^ 4)
        / (2 * (Real.log T) ^ 2))
      Filter.atTop (nhds 1)

end
