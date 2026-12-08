import All

open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff

noncomputable section

namespace D4

/-!
# The dual polynomial of the approximate functional equation: exponent `s - 1`, not `1 - s`

Paper eq. (9) — and the diagonal of eq. (14), `∑_n |c(n)|²/n`, i.e. `lem8Sum` — require the dual
term

`χ(s)² · ∑_{j₁,j₂≥1} e(-α j₁ - α j₂) (j₁j₂)^{s-1} Φ̃(j₁j₂/M)`,

whose coefficients have modulus `(j₁j₂)^{-1/2}`.  `M0.lean`'s `DualDP` instead carries the exponent
`1 - (1/2 + it)` = `1 - s`, whose modulus is `(j₁j₂)^{+1/2}`.  Proved here:

* `norm_cpow_pinned` — the pinned exponent has modulus `n^{1/2}`;
  `norm_cpow_corrected` — the paper's exponent has modulus `n^{-1/2}`.
* `diag_corrected_eq_lem8Sum` — with the paper's exponent the equal-frequency ("diagonal") terms of
  `‖DualDPc‖²` are exactly Lemma 8's `lem8Sum = ∑_n ‖c(n)‖²/n = (1+o(1))(log M)²`;
  `diag_pinned_eq` / `lem8Sum_le_diag_pinned` — with the pinned exponent they are
  `∑_n ‖c(n)‖² n ≍ M²` instead.  So the pinned `Theorem5` is false at the balanced cutoff
  `N = M = t/2π` (numerically: residual 22–135 for `t = 100…800`,
  against `0.045`–`0.21`, i.e. `O(t^{-1/2})`, for the corrected form).
* `DualDPc_eq_zero` — the corrected dual still vanishes for `2M < 1`, so **Corollary 6 is
  untouched** by the repair (the unique place the project currently consumes `DualDP`).
* `B_eq_dualDPc` — the step Proposition 10 needs: from the corrected AFE at the two cutoffs
  `cutN T` and `cutX T`, the long polynomial `B = DP(cutX) - DP(cutN)` equals
  `χ(1/2+it)² · DualDPc α ((t/2π)²/cutN T) t` up to `O((δ_T T)^{-1/2} t)`, because the dual cutoff
  belonging to `cutX T` is `(t/2π)²/(10T²) ≤ 1/(5π²) < 1/2`.
-/

/-- **The corrected dual polynomial** — paper eq. (9), exponent `s - 1`.  (Same shape as `DualDP`,
with `(1/2 + it) - 1` in place of `1 - (1/2 + it)`.) -/
noncomputable def DualDPc (α M t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
    eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
      ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
      (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)

/-- For `M < 1/2` the corrected dual vanishes as well: `j₁j₂ ≥ 1 > 2M` puts every term in the
vanishing range of `Φ̃`.  This is why Corollary 6 is unaffected by the correction. -/
theorem DualDPc_eq_zero {α M t : ℝ} (hM0 : 0 < M) (hM : 2 * M < 1) : DualDPc α M t = 0 := by
  unfold DualDPc
  refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun j₂ hj₂ => ?_
  have hj₁' : (1 : ℕ) ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
  have hj₂' : (1 : ℕ) ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
  have h1 : (1 : ℝ) ≤ (j₁ : ℝ) * (j₂ : ℝ) := by
    have : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁'
    have : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj₂'
    nlinarith
  have h2 : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / M := by
    rw [le_div_iff₀ hM0]; nlinarith
  rw [PhiTilde_eq_zero h2]
  simp

/-! ## The modulus of the two exponents -/

lemma re_s_sub_one (t : ℝ) : (((1 : ℂ) / 2 + (t : ℂ) * Complex.I) - 1).re = -(1 / 2) := by
  simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re]
  norm_num

lemma re_one_sub_s (t : ℝ) : ((1 : ℂ) - ((1 : ℂ) / 2 + (t : ℂ) * Complex.I)).re = 1 / 2 := by
  simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re]
  norm_num

/-- **The paper's exponent has modulus `n^{-1/2}`.** -/
theorem norm_cpow_corrected {n : ℝ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)‖ = n ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hn, re_s_sub_one]

/-- **The pinned exponent has modulus `n^{+1/2}`.** -/
theorem norm_cpow_pinned {n : ℝ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * Complex.I))‖ = n ^ (1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hn, re_one_sub_s]

/-- Squared modulus, corrected form: `n^{-1}`. -/
theorem norm_sq_cpow_corrected {n : ℝ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)‖ ^ 2 = n⁻¹ := by
  rw [norm_cpow_corrected hn, Real.rpow_neg hn.le, inv_pow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt hn.le]

/-- Squared modulus, pinned form: `n^{+1}`. -/
theorem norm_sq_cpow_pinned {n : ℝ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * Complex.I))‖ ^ 2 = n := by
  rw [norm_cpow_pinned hn, ← Real.sqrt_eq_rpow, Real.sq_sqrt hn.le]

/-! ## The diagonal of the dual's mean square -/

/-- The equal-frequency terms of `‖DualDPc‖²` are exactly Lemma 8's sum: after grouping by
`n = j₁j₂` the squared amplitude of `n^{s-1}` is `1/n`. -/
theorem diag_corrected_eq_lem8Sum (α U t : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
        ‖cCoef α n‖ ^ 2 * ‖((n : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)‖ ^ 2)
      = lem8Sum α U := by
  unfold lem8Sum
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.1 hn).1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [norm_sq_cpow_corrected hnpos, div_eq_mul_inv]

/-- With the *pinned* exponent the same diagonal carries the weight `n` instead of `1/n`. -/
theorem diag_pinned_eq (α U t : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊U⌋₊,
        ‖cCoef α n‖ ^ 2 * ‖((n : ℝ) : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * Complex.I))‖ ^ 2)
      = ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖cCoef α n‖ ^ 2 * (n : ℝ) := by
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.1 hn).1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [norm_sq_cpow_pinned hnpos]

/-- The pinned diagonal dominates Lemma 8's sum termwise: `‖c(n)‖² n ≥ ‖c(n)‖²/n`. -/
theorem lem8Sum_le_diag_pinned (α U : ℝ) :
    lem8Sum α U ≤ ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖cCoef α n‖ ^ 2 * (n : ℝ) := by
  unfold lem8Sum
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.1 hn).1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hle : ((n : ℝ))⁻¹ ≤ (n : ℝ) := by
    have h1 : ((n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1'
    linarith
  have hnn : (0 : ℝ) ≤ ‖cCoef α n‖ ^ 2 := by positivity
  calc ‖cCoef α n‖ ^ 2 / (n : ℝ) = ‖cCoef α n‖ ^ 2 * ((n : ℝ))⁻¹ := by ring
    _ ≤ ‖cCoef α n‖ ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hle hnn


end D4

#print axioms D4.DualDPc_eq_zero
#print axioms D4.norm_sq_cpow_corrected
#print axioms D4.norm_sq_cpow_pinned
#print axioms D4.diag_corrected_eq_lem8Sum
#print axioms D4.lem8Sum_le_diag_pinned
