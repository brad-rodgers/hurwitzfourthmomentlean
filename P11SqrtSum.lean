import P11Solid
import P11SideM2

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 0. `x^{-1/2}` and a square-root telescoping sum -/

lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg (le_of_lt hx), Real.sqrt_eq_rpow]

theorem sum_inv_sqrt_nat_le (B : ℕ) :
    ∑ b ∈ Finset.range B, ((b : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt B := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : Real.sqrt ((n:ℝ)+1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (n:ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hA : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hB : 0 < Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ) := by
      linarith [Real.sqrt_nonneg (n:ℝ)]
    have h8 : Real.sqrt ((n:ℝ)+1) - Real.sqrt (n:ℝ)
        = 1 / (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) := by
      rw [eq_div_iff (ne_of_gt hB)]; nlinarith
    have hgoall : 1 / Real.sqrt ((n:ℝ)+1) ≤ 2 / (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) := by
      rw [le_div_iff₀ hB]
      have he : 1 / Real.sqrt ((n:ℝ)+1) * (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ))
          = (Real.sqrt ((n:ℝ)+1) + Real.sqrt (n:ℝ)) / Real.sqrt ((n:ℝ)+1) := by
        field_simp
      rw [he, div_le_iff₀ hA]
      linarith
    have hstep : ((n:ℝ)+1) ^ (-(1 / 2 : ℝ)) ≤ 2 * (Real.sqrt ((n:ℝ)+1) - Real.sqrt (n:ℝ)) := by
      rw [rpow_neg_half_eq_inv_sqrt hpos, inv_eq_one_div, h8, mul_one_div]
      exact hgoall
    have hcast : (((n + 1 : ℕ)) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hstep]

/-- `∑_{b ≤ B} (b+α)^{-1/2} ≤ α^{-1/2} + 2√B`. -/
theorem sum_inv_sqrt_shift_le {α : ℝ} (hα : 0 < α) (B : ℕ) :
    ∑ b ∈ Finset.range (B + 1), ((b : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ α ^ (-(1 / 2 : ℝ)) + 2 * Real.sqrt B := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add]
  have hsum : ∑ k ∈ Finset.range B, ((((k+1 : ℕ)) : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ 2 * Real.sqrt B := by
    refine le_trans (Finset.sum_le_sum ?_) (sum_inv_sqrt_nat_le B)
    intro b _
    have h1 : 0 < (((b+1 : ℕ)) : ℝ) := by positivity
    have h2 : (((b+1 : ℕ)) : ℝ) ≤ (((b+1 : ℕ)) : ℝ) + α := by linarith
    have h3 : ((((b+1 : ℕ)) : ℝ) + α) ^ (-(1 / 2 : ℝ))
        ≤ ((((b+1 : ℕ)) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num)
    have h4 : (((b : ℝ) + 1)) = (((b+1 : ℕ)) : ℝ) := by push_cast; ring
    rw [h4]
    exact h3
  linarith [hsum]

end D4
