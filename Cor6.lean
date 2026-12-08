import Assumed
import SqrtTool
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Corollary 6: the approximate functional equation at every cutoff `X > 2(t/2π)²`

`‖ζ(1/2+it,α)² − DP α X t‖ ≤ C t^{-1+ε}` for `2(t/2π)² < X ≤ 25t²`.

The proof is short because the dual term dies.  Theorem 5 with `N = X` and `M = (t/2π)²/X` gives

`ζ² = DP α X · + χ²·DualDP α M t + O(X^{-1/2}t^ε)`,

and `X > 2(t/2π)²` is exactly `2M < 1`, so `DualDP α M t = 0`.  The upper bound `X ≤ 25t²` is exactly
`M ≥ 1/(100π²) = h`.  Finally `X^{-1/2} < π√2/t` (`SqrtTool.rpow_neg_half_le`) turns `X^{-1/2}t^ε`
into `t^{-1+ε}`.  `χ` never appears.
-/

namespace D4

theorem cor6 {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h5 : Theorem5) : Cor6 α := by
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  have hh : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity
  have hh2 : 1 / (100 * Real.pi ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    nlinarith [Real.two_le_pi]
  obtain ⟨C, hCpos, hC⟩ := h5 (α / 2) (by linarith) (by linarith) (ε / 2) hε2
    (1 / (100 * Real.pi ^ 2)) hh hh2
  refine ⟨C * (Real.pi * Real.sqrt 2) + 1, by positivity, fun t ht X hX1 hX2 => ?_⟩
  have ht0 : (0 : ℝ) < t := by linarith
  -- `Q = (t/2π)² = t²/(4π²)`
  set Q : ℝ := (t / (2 * Real.pi)) ^ 2 with hQ
  have hQval : Q = t ^ 2 / (4 * Real.pi ^ 2) := by
    rw [hQ, div_pow, mul_pow]; norm_num
  have hQpos : 0 < Q := by
    have : (0 : ℝ) < t / (2 * Real.pi) := by positivity
    rw [hQ]; positivity
  have hXpos : 0 < X := lt_of_lt_of_le (by linarith : (0:ℝ) < 2 * Q) (le_of_lt hX1)
  set M : ℝ := Q / X with hM
  have hMpos : 0 < M := div_pos hQpos hXpos
  have hM1 : 2 * M < 1 := by
    rw [hM, mul_div_assoc', div_lt_one hXpos]; linarith
  have hNM : X * M = Q := by rw [hM]; field_simp
  -- the two side conditions of Theorem 5
  have hN : 1 / (100 * Real.pi ^ 2) ≤ X := by
    have ht4 : (4 : ℝ) ≤ t ^ 2 := by nlinarith
    have hlow : 1 / (100 * Real.pi ^ 2) ≤ t ^ 2 / (2 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, ht4]
    have h2Q : t ^ 2 / (2 * Real.pi ^ 2) = 2 * Q := by rw [hQval]; field_simp; ring
    linarith
  have hMh : 1 / (100 * Real.pi ^ 2) ≤ M := by
    rw [hM, le_div_iff₀ hXpos]
    have h1 : 1 / (100 * Real.pi ^ 2) * X ≤ 1 / (100 * Real.pi ^ 2) * (25 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have h2 : 1 / (100 * Real.pi ^ 2) * (25 * t ^ 2) = t ^ 2 / (4 * Real.pi ^ 2) := by
      field_simp; ring
    rw [hQval]
    linarith
  have hkey : ‖Zsq α t - DP α X t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2
      * DualDP α M t‖ ≤ C * X ^ (-(1 / 2 : ℝ)) * t ^ (ε / 2) :=
    hC α (by linarith) (le_of_lt hα1) t ht X M hN hMh hNM
  rw [DualDP_eq_zero hMpos hM1, mul_zero, sub_zero] at hkey
  -- convert `X^{-1/2} t^{ε/2}` into `t^{-1+ε}`
  have hX1' : t ^ 2 / (2 * Real.pi ^ 2) < X := by
    have h2Q : t ^ 2 / (2 * Real.pi ^ 2) = 2 * Q := by rw [hQval]; field_simp; ring
    linarith
  have hb : X ^ (-(1 / 2 : ℝ)) ≤ Real.pi * Real.sqrt 2 / t :=
    rpow_neg_half_le ht0 hXpos hX1'
  have hbound : ‖Zsq α t - DP α X t‖ ≤ C * (Real.pi * Real.sqrt 2 / t) * t ^ (ε / 2) :=
    le_trans hkey (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (le_of_lt hCpos))
      (Real.rpow_nonneg (le_of_lt ht0) _))
  have heq2 : C * (Real.pi * Real.sqrt 2 / t) * t ^ (ε / 2)
      = C * (Real.pi * Real.sqrt 2) * t ^ (-1 + ε / 2) := by
    have h1 : t ^ (-1 + ε / 2) = t ^ (-1 : ℝ) * t ^ (ε / 2) := Real.rpow_add ht0 _ _
    have h2 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    rw [h1, h2, div_eq_mul_inv]
    ring
  have hmono : t ^ (-1 + ε / 2) ≤ t ^ (-1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ t) (by linarith)
  have hnn : (0 : ℝ) ≤ t ^ (-1 + ε) := Real.rpow_nonneg (le_of_lt ht0) _
  have hc2 : (0 : ℝ) ≤ C * (Real.pi * Real.sqrt 2) := by positivity
  have hfin : C * (Real.pi * Real.sqrt 2) * t ^ (-1 + ε / 2)
      ≤ (C * (Real.pi * Real.sqrt 2) + 1) * t ^ (-1 + ε) := by nlinarith
  rw [heq2] at hbound
  simpa only [Zsq] using le_trans hbound hfin

/-- `Cor6` for every `0 < α < 1`, in the shape `theorem1_of_components` consumes. -/
theorem cor6_all (h5 : Theorem5) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Cor6 α :=
  fun α hα hα1 _ => cor6 hα hα1 h5

end D4

#print axioms D4.cor6
