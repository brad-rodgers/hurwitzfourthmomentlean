import Mathlib
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The `√` and `rpow` bookkeeping for Corollary 6

`X^{-1/2} ≤ π√2 / t` when `X > t²/(2π²)` — this is what turns Theorem 5's error `X^{-1/2} t^ε`
into `t^{-1+ε}`.  Also `√(2π²) = π√2` and `2π² ≤ 20`.
-/

namespace D4

theorem sqrt_two_pi_sq : Real.sqrt (2 * Real.pi ^ 2) = Real.pi * Real.sqrt 2 := by
  rw [show (2 * Real.pi ^ 2 : ℝ) = Real.pi ^ 2 * 2 by ring,
    Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq (le_of_lt Real.pi_pos)]

theorem two_pi_sq_le : (2 : ℝ) * Real.pi ^ 2 ≤ 20 := by
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- `X^{-1/2} ≤ π√2 / t` when `0 < t`, `0 < X` and `t²/(2π²) < X`. -/
theorem rpow_neg_half_le {X t : ℝ} (ht : 0 < t) (hX : 0 < X)
    (h : t ^ 2 / (2 * Real.pi ^ 2) < X) :
    X ^ (-(1 / 2 : ℝ)) ≤ Real.pi * Real.sqrt 2 / t := by
  have hX1 : X ^ (-(1 / 2 : ℝ)) = (Real.sqrt X)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hX)]
    congr 1
    exact (Real.sqrt_eq_rpow X).symm
  have hsqrt : Real.sqrt (t ^ 2 / (2 * Real.pi ^ 2)) = t / (Real.pi * Real.sqrt 2) := by
    rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ t ^ 2),
      show Real.sqrt (t ^ 2) = t from Real.sqrt_sq (le_of_lt ht), sqrt_two_pi_sq]
  have hlt : Real.sqrt (t ^ 2 / (2 * Real.pi ^ 2)) < Real.sqrt X :=
    Real.sqrt_lt_sqrt (by positivity) h
  have h1 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have h2 : 0 < Real.sqrt (t ^ 2 / (2 * Real.pi ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  have step : (Real.sqrt X)⁻¹ ≤ (Real.sqrt (t ^ 2 / (2 * Real.pi ^ 2)))⁻¹ := by
    rw [inv_le_inv₀ h1 h2]
    exact le_of_lt hlt
  calc X ^ (-(1 / 2 : ℝ)) = (Real.sqrt X)⁻¹ := hX1
    _ ≤ (Real.sqrt (t ^ 2 / (2 * Real.pi ^ 2)))⁻¹ := step
    _ = (t / (Real.pi * Real.sqrt 2))⁻¹ := by rw [hsqrt]
    _ = Real.pi * Real.sqrt 2 / t := by rw [inv_div]

end D4

#print axioms D4.sqrt_two_pi_sq
#print axioms D4.rpow_neg_half_le
