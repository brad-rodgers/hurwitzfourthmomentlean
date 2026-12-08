import Assumed

/-!
# AFE, piece P7: the functional equation in `χ`-form, with an exponentially small error

Write `P(s,a) = expZeta a s` and `E = e^{πiz/2}`.

* `chi_eq_gammaFactor`: `χ(z) = (2π)^{z−1} Γ(1−z) (E⁻¹ − E) i`;
* `hurwitzZeta_eq_chi_mul_expZeta` (exact, from Mathlib's `hurwitzZeta_one_sub` at `s = 1 − z`):
  `ζ(z,α) = χ(z) P(1−z,−α) − i (2π)^{z−1} Γ(1−z) E (P(1−z,α) − P(1−z,−α))`,
  for `z ≠ 0` and `1 − z ∉ −ℕ`;
* `fe_error_bound`: for `Im z ≥ 1`,
  `‖ζ(z,α) − χ(z) P(1−z,−α)‖ ≤ 2 e^{−π Im z} ‖χ(z)‖ ‖P(1−z,α) − P(1−z,−α)‖`.

No bound on `Γ` is needed: the error term is compared with `χ(z)` itself.
-/

open Complex HurwitzZeta Real

noncomputable section

namespace D4.AFE

/-- `χ(z) = (2π)^{z−1} Γ(1−z) (E⁻¹ − E) i`, where `E = e^{πiz/2}`. -/
lemma chi_eq_gammaFactor (z : ℂ) :
    chi z = (2 * π : ℂ) ^ (z - 1) * Gamma (1 - z)
      * ((cexp (π * I * z / 2))⁻¹ - cexp (π * I * z / 2)) * I := by
  have a1 : -(↑π * z / 2) * I = -(↑π * I * z / 2) := by ring
  have a2 : ↑π * z / 2 * I = ↑π * I * z / 2 := by ring
  have hsin : Complex.sin (π * z / 2)
      = ((cexp (π * I * z / 2))⁻¹ - cexp (π * I * z / 2)) * I / 2 := by
    rw [Complex.sin, a1, a2, Complex.exp_neg]
  have c1 : (2 * π : ℂ) ^ (z - 1) = (2 : ℂ) ^ (z - 1) * (π : ℂ) ^ (z - 1) := by
    rw [show (2 * π : ℂ) = ((2 : ℝ) : ℂ) * (π : ℂ) by push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le, Complex.ofReal_ofNat]
  have c2 : (2 : ℂ) ^ (z - 1) = 2 ^ z / 2 := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  unfold chi
  rw [hsin, c1, c2]
  ring

/-- **The functional equation in `χ`-form** (exact). -/
theorem hurwitzZeta_eq_chi_mul_expZeta (α : ℝ) {z : ℂ} (hz : ∀ n : ℕ, 1 - z ≠ -n)
    (hz0 : z ≠ 0) :
    hurwitzZeta α z = chi z * expZeta (-α : ℝ) (1 - z)
      - I * (2 * π) ^ (z - 1) * Gamma (1 - z) * cexp (π * I * z / 2)
          * (expZeta α (1 - z) - expZeta (-α : ℝ) (1 - z)) := by
  have hs' : (α : UnitAddCircle) ≠ 0 ∨ 1 - z ≠ 1 :=
    Or.inr (by intro h; apply hz0; linear_combination -h)
  have h := hurwitzZeta_one_sub (α : UnitAddCircle) hz hs'
  rw [sub_sub_cancel] at h
  have e1 : cexp (-π * I * (1 - z) / 2) = -I * cexp (π * I * z / 2) := by
    rw [← exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
    congr 1
    ring
  have e2 : cexp (π * I * (1 - z) / 2) = I * (cexp (π * I * z / 2))⁻¹ := by
    have : cexp (π * I * (1 - z) / 2) = cexp (π / 2 * I) * (cexp (π * I * z / 2))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      ring
    rw [this, exp_pi_div_two_mul_I]
  have e3 : (2 * π : ℂ) ^ (-(1 - z)) = (2 * π) ^ (z - 1) := by rw [neg_sub]
  rw [h, chi_eq_gammaFactor, AddCircle.coe_neg, e1, e2, e3]
  ring

lemma norm_exp_pi_I_div_two (z : ℂ) :
    ‖cexp (π * I * z / 2)‖ = Real.exp (-(π * z.im / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

/-- **The FE error is exponentially small relative to `χ`**, for `Im z ≥ 1`. -/
theorem fe_error_bound (α : ℝ) {z : ℂ} (hz : 1 ≤ z.im) :
    ‖hurwitzZeta α z - chi z * expZeta (-α : ℝ) (1 - z)‖
      ≤ 2 * Real.exp (-π * z.im) * ‖chi z‖
          * ‖expZeta α (1 - z) - expZeta (-α : ℝ) (1 - z)‖ := by
  have hzn : ∀ n : ℕ, 1 - z ≠ -n := by
    intro n h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hz
    linarith
  have herr : hurwitzZeta α z - chi z * expZeta (-α : ℝ) (1 - z)
      = -I * ((2 * π : ℂ) ^ (z - 1) * Gamma (1 - z)) * cexp (π * I * z / 2)
          * (expZeta α (1 - z) - expZeta (-α : ℝ) (1 - z)) := by
    rw [hurwitzZeta_eq_chi_mul_expZeta α hzn hz0]
    ring
  -- `u = ‖E‖`, `A = ‖E⁻¹‖`
  have hEu := norm_exp_pi_I_div_two z
  have hEA : ‖(cexp (π * I * z / 2))⁻¹‖ = Real.exp (π * z.im / 2) := by
    rw [norm_inv, hEu, Real.exp_neg, inv_inv]
  have hu : 0 < Real.exp (-(π * z.im / 2)) := Real.exp_pos _
  have hAu : Real.exp (π * z.im / 2) * Real.exp (-(π * z.im / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hu2 : Real.exp (-(π * z.im / 2)) ^ 2 = Real.exp (-π * z.im) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexpπ : Real.exp (-π * z.im) ≤ 1 / 2 := by
    have h1 : Real.exp (-π * z.im) ≤ Real.exp (-π) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have h2 : π + 1 ≤ Real.exp π := Real.add_one_le_exp π
    have h3 : Real.exp (-π) = (Real.exp π)⁻¹ := Real.exp_neg π
    have h4 : (Real.exp π)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    linarith
  have hdiff : Real.exp (π * z.im / 2) - Real.exp (-(π * z.im / 2))
      ≤ ‖(cexp (π * I * z / 2))⁻¹ - cexp (π * I * z / 2)‖ := by
    rw [← hEA, ← hEu]
    exact norm_sub_norm_le _ _
  have key : Real.exp (-(π * z.im / 2))
      ≤ 2 * Real.exp (-π * z.im) * ‖(cexp (π * I * z / 2))⁻¹ - cexp (π * I * z / 2)‖ := by
    rw [← hu2]
    calc Real.exp (-(π * z.im / 2))
        ≤ 2 * Real.exp (-(π * z.im / 2)) * (1 - Real.exp (-(π * z.im / 2)) ^ 2) := by
          nlinarith
      _ = 2 * Real.exp (-(π * z.im / 2)) ^ 2
            * (Real.exp (π * z.im / 2) - Real.exp (-(π * z.im / 2))) := by
          linear_combination (-2 * Real.exp (-(π * z.im / 2))) * hAu
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by positivity)
  rw [herr, chi_eq_gammaFactor]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, hEu]
  calc ‖(2 * π : ℂ) ^ (z - 1)‖ * ‖Gamma (1 - z)‖ * Real.exp (-(π * z.im / 2))
        * ‖expZeta α (1 - z) - expZeta (-α : ℝ) (1 - z)‖
      ≤ ‖(2 * π : ℂ) ^ (z - 1)‖ * ‖Gamma (1 - z)‖
          * (2 * Real.exp (-π * z.im) * ‖(cexp (π * I * z / 2))⁻¹ - cexp (π * I * z / 2)‖)
          * ‖expZeta α (1 - z) - expZeta (-α : ℝ) (1 - z)‖ := by gcongr
    _ = _ := by ring

end D4.AFE

#print axioms D4.AFE.chi_eq_gammaFactor
#print axioms D4.AFE.hurwitzZeta_eq_chi_mul_expZeta
#print axioms D4.AFE.fe_error_bound
