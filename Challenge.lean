import Mathlib

/-!
# Challenge: Theorem 1 of Heap–Rodgers–Sahay, conditional on Shiu's divisor bound

This is the **only file a reader needs to trust**.  It imports nothing but Mathlib and states,
with `sorry`, the theorems that `Solution.lean` proves.  The
[comparator](https://github.com/leanprover/comparator) (`comparator.json`) checks three things:
`Solution.lean` proves exactly these statements, using exactly these definitions; it uses no axioms
beyond `propext`, `Quot.sound` and `Classical.choice`; and the Lean kernel accepts it.

**Theorem 1** (Heap–Rodgers–Sahay).  For `α` a fixed irrational number with finite irrationality
exponent,  `(1/T) ∫_T^{2T} |ζ(1/2+it, α)|⁴ dt ∼ 2 (log T)²`,  where `ζ(s,α) = ∑_{n≥0} (n+α)^{-s}`.

**The one assumption** is `ShiuTau`: `∑ τ(n) ≪ (y/u) log x` over `n ≡ v (mod u)` in a short
interval `(x−y, x]`.  It follows from Shiu's Brun–Titchmarsh theorem for multiplicative functions
(P. Shiu, *J. reine angew. Math.* 313 (1980), 161–170, Theorem 1) with `f = τ`, using
`exp(∑_{p≤x, p∤u} 2/p) ≪ (log x)² (φ(u)/u)²` to turn Shiu's `y/φ(u)` into `y/u`.  It appears as an explicit
hypothesis of each theorem below.  It is not a `sorry` and not an axiom.

## Reading notes

* `IrrExp x mu` says `|x − p/q| ≥ c q^{-mu}` for all `p/q`.  "Finite irrationality exponent" means
  `IrrExp x mu` for some `mu`, and `IrrExp` implies irrationality.  The hypothesis `2 ≤ mu` costs
  nothing, since `IrrExp x mu` implies `IrrExp x mu'` for `mu' ≥ mu`.
* `∼` is stated as: the ratio of the two sides tends to `1` as `T → ∞`.
* `theorem1` is the paper's statement for every `α > 0`.  It does not define `ζ(s,α)`.  Instead `Z`
  ranges over all functions that are holomorphic on `ℂ ∖ {1}` and equal `∑_{n≥0}(n+α)^{-s}` for
  `Re s > 1`.  Such a `Z` is unique (identity theorem), and it exists (`paperZeta_exists`), so the
  hypotheses are not vacuous.
* `theorem1_unit_interval` is the same statement for `α ∈ (0,1)`, written with Mathlib's
  `hurwitzZeta`.  On that range `hurwitzZeta` is literally the paper's `ζ(s,α)`.  For other `α` it
  is not: Mathlib's `hurwitzZeta` is 1-periodic in `α`.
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

/-- **Main result**: Shiu's bound implies Theorem 1 (every `α > 0`). -/
theorem theorem1 (hShiu : ShiuTau) : Theorem1 := sorry

/-- Shiu's bound implies Theorem 1 for `α ∈ (0,1)`, with Mathlib's `hurwitzZeta`. -/
theorem theorem1_unit_interval (hShiu : ShiuTau) : Theorem1UnitInterval := sorry

/-- The hypotheses on `Z` in `Theorem1` can be met: the paper's `ζ(s,α)` exists. -/
theorem paperZeta_exists (α : ℝ) (hα : 0 < α) (hirr : Irrational α) :
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s | s ≠ 1} ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => ((n : ℂ) + α) ^ (-s)) (Z s) := sorry

end HRS
