import Prop10Asm
import Prop10Dual

open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The `cpow` bridge `n^{−1/2+it} = n^{−1/2}·e^{i log n·t}`

`DualPolShort_eq_coefSum` (`Prop10Asm.lean:790`) writes `B″` as

`∑_{n ∈ Icc 1 ⌊δ_T T⌋₊} cCoef α n · n^{−1/2+it} · Φ̃(n/δ_T T)`,

while `M1.meanSq_shortDirichlet` (`ShortPoly.lean:178`) is stated for

`∑_{n ∈ Icc 1 N} cCoef α n · (n^{−1/2}Φ̃(n/(δT))) · exp(i·log n·t)`.

The summands are the same complex number, but by `ring` after a `cpow` computation, not by `rfl`.
This file proves it in the exact shapes of the two statements (`((n:ℝ):ℂ)`, not `(n:ℂ)`, because
that is how `DualPolShort_eq_coefSum` prints the base).
-/

namespace D4

/-- `exp(log n / 2) = √n`. -/
theorem exp_log_div_two {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]
  congr 1
  ring

/-- **`n^{−1/2+it} = n^{−1/2}·e^{i log n·t}`** in the `Complex.exp (I·(log n)·t)` shape used by
`M1.meanSq_shortDirichlet`. -/
theorem cpow_neg_half_add_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I)
      = ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)
        * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : ((n : ℝ) : ℂ) ≠ 0 := by
    have h : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    exact_mod_cast h
  have hlog : Complex.log (((n : ℝ) : ℂ)) = ((Real.log (n : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_log hnpos.le).symm
  rw [Complex.cpow_def_of_ne_zero hn0, hlog]
  have hexp : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      = ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ)
        + Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
  have hreal : Real.exp (-(Real.log (n : ℝ) / 2)) = 1 / Real.sqrt (n : ℝ) := by
    rw [Real.exp_neg, exp_log_div_two hn, inv_eq_one_div]
  rw [hreal]

/-- **The summand identity.**  The summand of `DualPolShort_eq_coefSum` equals the summand of
`M1.meanSq_shortDirichlet` at the same cutoff. -/
theorem dualSummand_eq_shortForm {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (M t : ℝ) :
    cCoef α n * ((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I)
        * (PhiTilde ((n : ℝ) / M) : ℂ)
      = cCoef α n * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / M) : ℝ) : ℂ)
        * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  rw [cpow_neg_half_add_I hn t]
  push_cast
  ring

/-- The same for the whole sum over `n ∈ Icc 1 N`. -/
theorem dualSum_eq_shortForm {α : ℝ} (N : ℕ) {M t : ℝ} :
    ∑ n ∈ Finset.Icc 1 N,
        cCoef α n * ((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I)
          * (PhiTilde ((n : ℝ) / M) : ℂ)
      = ∑ n ∈ Finset.Icc 1 N,
          cCoef α n * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / M) : ℝ) : ℂ)
            * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  refine Finset.sum_congr rfl fun n hmem => ?_
  exact dualSummand_eq_shortForm (Finset.mem_Icc.1 hmem).1 M t

/-- **The bridge, ready for the mean value theorem.**  `DualPolShort` is literally the Dirichlet
polynomial that `M1.meanSq_shortDirichlet` is stated for, at `δ = δ_T`, `N = ⌊δ_T T⌋₊`. -/
theorem DualPolShort_eq_shortForm {α : ℝ} {T t : ℝ} (hT : 1 < T) :
    DualPolShort α T t =
      ∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        cCoef α n * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / (delta T * T)) : ℝ) : ℂ)
          * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  rw [DualPolShort_eq_coefSum hT, dualSum_eq_shortForm]
  rfl

end D4
