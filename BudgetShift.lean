import Lemma7Tool
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The `k+3` window budget is `16 ×` the `k+2` budget

The corrected per-window bound (`window_budget'`) uses the three-window neighbourhood
`2^k/2 ≤ ν < 2^(k+3)`, hence the height `max U₀ 2^(k+3)` and the width
`(C₀/T)·min (2^(k+3)) (2X)`.  The arithmetic summation is proved for the `k+2` budget; term-by-term:

* `min (2^(k+3)) (2X) = min (2·2^(k+2)) (2X) ≤ 2·min (2^(k+2)) (2X)`;
* `max U₀ 2^(k+3) = max U₀ (2·2^(k+2)) ≤ 2·max U₀ 2^(k+2)`;
* `(log (max U₀ 2^(k+3)))^(-10) ≤ (log (max U₀ 2^(k+2)))^(-10)` (the log entry decreases);
* `(log (max U₀ 2^(k+3)))² ≤ 4 (log (max U₀ 2^(k+2)))²`, since `max U₀ 2^(k+2) ≥ U₀ ≥ 3 > e` gives
  `log(max U₀ 2^(k+3)) ≤ log(2·max U₀ 2^(k+2)) = log 2 + log(max U₀ 2^(k+2)) ≤ 2 log(max U₀ 2^(k+2))`.

So `budget_{k+3}(C) ≤ 16 · budget_{k+2}(C) = budget_{k+2}(16 C)`, and the `∀ C` statement absorbs it.
-/

namespace D4

theorem min_two_mul_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : min (2 * A) B ≤ 2 * min A B := by
  rcases le_total B (2 * A) with h | h
  · rw [min_eq_right h]
    rcases le_total B A with h' | h'
    · rw [min_eq_right h']; linarith
    · rw [min_eq_left h']; linarith
  · rw [min_eq_left h, min_eq_left (by linarith : A ≤ B)]

theorem max_le_two_mul_max {U A : ℝ} (hU : 0 ≤ U) : max U (2 * A) ≤ 2 * max U A := by
  have h1 : U ≤ 2 * max U A := by
    have := le_max_left U A; linarith
  have h2 : 2 * A ≤ 2 * max U A := by
    have := le_max_right U A; linarith
  exact max_le h1 h2

/-- **Term-by-term comparison of the `k+3` and `k+2` window budgets.** -/
theorem budget_term_shift {C₀ T U₀ C : ℝ} (hC₀ : 0 ≤ C₀ / T) (hU₀ : 3 ≤ U₀)
    (hC : 0 ≤ C) (h2X : 0 < 2 * cutN T) (k : ℕ) :
    (2 / (2 : ℝ) ^ k) *
        (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * cutN T))
            ((Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ (-(10 : ℝ))))
          * (max U₀ ((2 : ℝ) ^ (k + 3))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ 2)
      ≤ (2 / (2 : ℝ) ^ k) *
        ((16 * C) * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T))
            ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))))
          * (max U₀ ((2 : ℝ) ^ (k + 2))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2) := by
  set A : ℝ := (2 : ℝ) ^ (k + 2) with hA
  set U2 : ℝ := max U₀ A with hU2
  set L2 : ℝ := Real.log U2 with hL2
  set U3 : ℝ := max U₀ ((2 : ℝ) ^ (k + 3)) with hU3
  set L3 : ℝ := Real.log U3 with hL3
  set d2 : ℝ := (C₀ / T) * min A (2 * cutN T) with hd2
  set d3 : ℝ := (C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * cutN T) with hd3
  set c2 : ℝ := max d2 (L2 ^ (-(10 : ℝ))) with hc2
  set c3 : ℝ := max d3 (L3 ^ (-(10 : ℝ))) with hc3
  have hA0 : 0 < A := by rw [hA]; positivity
  have hU20 : 0 < U2 := lt_of_lt_of_le (by linarith : (0 : ℝ) < U₀) (le_max_left _ _)
  have hU23 : 3 ≤ U2 := le_trans hU₀ (le_max_left _ _)
  have hL2one : 1 ≤ L2 := by
    have h1 : Real.log 3 ≤ Real.log U2 := Real.log_le_log (by norm_num) hU23
    have h2 : (1 : ℝ) < Real.log 3 := by
      have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      rwa [Real.log_exp] at h
    rw [hL2]; linarith
  have hL2pos : 0 < L2 := by linarith
  have hpow3 : (2 : ℝ) ^ (k + 3) = 2 * A := by
    rw [hA, show k + 3 = (k + 2) + 1 from rfl, pow_succ]; ring
  have hU3eq : U3 = max U₀ (2 * A) := by rw [hU3, hpow3]
  have hU3pos : 0 < U3 := by
    rw [hU3eq]
    exact lt_of_lt_of_le (by linarith : (0:ℝ) < U₀) (le_max_left _ _)
  have hU3nn : 0 ≤ U3 := le_trans (by linarith : (0 : ℝ) ≤ U₀) (le_max_left _ _)
  have hU2nn : 0 ≤ U2 := le_of_lt hU20
  have hL3nn : 0 ≤ L3 := by
    rw [hL3]
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ U₀ := by linarith
    exact le_trans this (le_max_left _ _)
  have hA2 : 0 ≤ (2 : ℝ) ^ (k + 2) := le_of_lt hA0
  -- `d3 ≤ 2 d2`
  have hd32 : d3 ≤ 2 * d2 := by
    have hmin : min ((2 : ℝ) ^ (k + 3)) (2 * cutN T) ≤ 2 * min A (2 * cutN T) := by
      rw [hpow3]; exact min_two_mul_le (le_of_lt hA0) (le_of_lt h2X)
    have h := mul_le_mul_of_nonneg_left hmin hC₀
    rw [hd3, hd2]
    calc (C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * cutN T)
        ≤ (C₀ / T) * (2 * min A (2 * cutN T)) := h
      _ = 2 * ((C₀ / T) * min A (2 * cutN T)) := by ring
  -- `U3 ≤ 2 U2`
  have hU32 : U3 ≤ 2 * U2 := by
    rw [hU3eq, hU2]
    exact max_le_two_mul_max (by linarith)
  -- `L3 ≤ 2 L2`, hence `L3^2 ≤ 4 L2^2`
  have hL32 : L3 ≤ 2 * L2 := by
    have hle : U3 ≤ 2 * U2 := hU32
    have h1 : Real.log U3 ≤ Real.log (2 * U2) := Real.log_le_log hU3pos hle
    have h2 : Real.log (2 * U2) = Real.log 2 + Real.log U2 :=
      Real.log_mul (by norm_num) (ne_of_gt hU20)
    have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    rw [hL3, hL2]; linarith
  -- `(log U3)^{-10} ≤ 2 (log U2)^{-10}` (in fact `≤`), via monotonicity
  have hlog3 : L3 ^ (-(10 : ℝ)) ≤ 2 * (L2 ^ (-(10 : ℝ))) := by
    have hbase : L2 ≤ L3 := by
      rw [hL2, hL3]
      apply Real.log_le_log hU20
      rw [hU3eq, hU2]
      exact max_le_max_left _ (by linarith)
    have hstep := Real.rpow_le_rpow_of_nonpos (x := L2) hL2pos hbase (by norm_num : (-(10 : ℝ)) ≤ 0)
    have hnn : 0 ≤ L2 ^ (-(10 : ℝ)) := Real.rpow_nonneg (le_of_lt hL2pos) _
    linarith
  -- `c3 ≤ 2 c2`
  have hc32 : c3 ≤ 2 * c2 := by
    rw [hc3, hc2]
    apply max_le
    · have h1 : d3 ≤ 2 * d2 := hd32
      have h2 : d2 ≤ max d2 (L2 ^ (-(10 : ℝ))) := le_max_left _ _
      linarith
    · have h1 : L3 ^ (-(10 : ℝ)) ≤ 2 * (L2 ^ (-(10 : ℝ))) := hlog3
      have h2 : L2 ^ (-(10 : ℝ)) ≤ max d2 (L2 ^ (-(10 : ℝ))) := le_max_right _ _
      linarith
  have hc2nn : 0 ≤ c2 := by
    rw [hc2]
    apply le_trans _ (le_max_left d2 (L2 ^ (-(10 : ℝ))))
    rw [hd2]
    exact mul_nonneg hC₀ (le_min (le_of_lt hA0) (le_of_lt h2X))
  have hc3nn : 0 ≤ c3 := by
    rw [hc3]
    apply le_trans _ (le_max_left d3 (L3 ^ (-(10 : ℝ))))
    rw [hd3]
    exact mul_nonneg hC₀ (le_min (by positivity) (le_of_lt h2X))
  have hL3sq : L3 ^ 2 ≤ 4 * L2 ^ 2 := by nlinarith [hL32, hL3nn, hL2pos]
  have hnn : 0 ≤ 2 / (2 : ℝ) ^ k := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hnn
  -- the four-factor chain
  have e1 : C * c3 * U3 * L3 ^ 2 ≤ C * (2 * c2) * U3 * L3 ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg L3)
    apply mul_le_mul_of_nonneg_right _ hU3nn
    exact mul_le_mul_of_nonneg_left hc32 hC
  have e2 : C * (2 * c2) * U3 * L3 ^ 2 ≤ C * (2 * c2) * (2 * U2) * L3 ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg L3)
    exact mul_le_mul_of_nonneg_left hU32 (mul_nonneg hC (by linarith))
  have e3 : C * (2 * c2) * (2 * U2) * L3 ^ 2 ≤ C * (2 * c2) * (2 * U2) * (4 * L2 ^ 2) := by
    apply mul_le_mul_of_nonneg_left hL3sq
    exact mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)
  have e4 : C * (2 * c2) * (2 * U2) * (4 * L2 ^ 2) = 16 * C * c2 * U2 * L2 ^ 2 := by ring
  linarith [e1, e2, e3, e4, hc2nn]

end D4
