import Assumed
open MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace D4

/-!
# The factor `χ` on the critical line: `‖χ(1/2 + it)‖ = 1`

`chi` (`Assumed.lean`) is the paper's

  `χ(s) = 2^s π^{s-1} sin(πs/2) Γ(1-s)`.

The paper uses `|χ(1/2 + it)| = 1` in (12) and in Proposition 10 (`B = χ(1/2+it)² B′ + …`).
The proof is the classical one:

* `‖2^{1/2+it}‖² = 2`, `‖π^{-1/2+it}‖² = π⁻¹`  (positive real base, `Complex.norm_cpow_eq_rpow_re_of_pos`);
* `‖sin(π/4 + iπt/2)‖² = cosh(πt)/2`  (`Complex.sin_eq` + `cosh 2x = cosh²x + sinh²x`);
* `‖Γ(1/2 - it)‖² = Γ(1/2-it)Γ(1/2+it) = π/sin(π(1/2-it)) = π/cosh(πt)`
  (`Complex.Gamma_conj` + `Complex.Gamma_mul_Gamma_one_sub` with `z = 1/2 - it`,
  and `sin(π/2 - iπt) = cos(iπt) = cosh(πt)`).

The four factors multiply to `2 · π⁻¹ · (cosh πt / 2) · (π / cosh πt) = 1`.
-/

/-- `‖Γ(1/2 - it)‖² = π / cosh(πt)`. -/
theorem norm_Gamma_half_sub_I (t : ℝ) :
    ‖Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I)‖ ^ 2
      = Real.pi / Real.cosh (Real.pi * t) := by
  have hsq : ((‖Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)
      = Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I)
        * (starRingEnd ℂ) (Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hargc : (starRingEnd ℂ) (1 / 2 - (t : ℂ) * Complex.I)
      = 1 / 2 + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hconj : (starRingEnd ℂ) (Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I))
      = Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I) := by
    rw [← Complex.Gamma_conj, hargc]
  have hrefl : Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I)
      * Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I)
      = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (1 / 2 - (t : ℂ) * Complex.I)) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 - (t : ℂ) * Complex.I)
    rwa [show (1 : ℂ) - (1 / 2 - (t : ℂ) * Complex.I) = 1 / 2 + (t : ℂ) * Complex.I by ring] at h
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2 - (t : ℂ) * Complex.I))
      = (Real.cosh (Real.pi * t) : ℂ) := by
    have harg : (Real.pi : ℂ) * (1 / 2 - (t : ℂ) * Complex.I)
        = ((Real.pi / 2 : ℝ) : ℂ) - ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.sin_eq]
    have hre : (((Real.pi / 2 : ℝ) : ℂ) - ((Real.pi * t : ℝ) : ℂ) * Complex.I).re
        = Real.pi / 2 := by simp
    have him : (((Real.pi / 2 : ℝ) : ℂ) - ((Real.pi * t : ℝ) : ℂ) * Complex.I).im
        = -(Real.pi * t) := by simp
    rw [hre, him]
    simp [Real.cosh_neg]
  have hfin : ((‖Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)
      = ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    rw [hsq, hconj, hrefl, hsin, ← Complex.ofReal_div]
  exact Complex.ofReal_inj.mp hfin

/-- `‖sin(π(1/2 + it)/2)‖² = cosh(πt)/2`. -/
theorem norm_sin_critical_arg (t : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * (1 / 2 + (t : ℂ) * Complex.I) / 2)‖ ^ 2
      = Real.cosh (Real.pi * t) / 2 := by
  have harg : (Real.pi : ℂ) * (1 / 2 + (t : ℂ) * Complex.I) / 2
      = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  have hsin : Complex.sin (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I)
      = ((Real.sin (Real.pi / 4) * Real.cosh (Real.pi * t / 2) : ℝ) : ℂ)
        + ((Real.cos (Real.pi / 4) * Real.sinh (Real.pi * t / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_eq]
    have hre : (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I).re
        = Real.pi / 4 := by simp
    have him : (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I).im
        = Real.pi * t / 2 := by simp
    rw [hre, him, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    push_cast
    ring_nf
  rw [hsin]
  set X : ℝ := Real.sin (Real.pi / 4) * Real.cosh (Real.pi * t / 2)
  set Y : ℝ := Real.cos (Real.pi / 4) * Real.sinh (Real.pi * t / 2)
  have hnorm : ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : (((X : ℂ) + (Y : ℂ) * Complex.I)).re = X := by simp
    have h2 : (((X : ℂ) + (Y : ℂ) * Complex.I)).im = Y := by simp
    rw [h1, h2]; ring
  rw [hnorm]
  have hsin2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcos2 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hX : X ^ 2 = (1 / 2) * Real.cosh (Real.pi * t / 2) ^ 2 := by
    simp only [X]
    rw [mul_pow, hsin2]
  have hY : Y ^ 2 = (1 / 2) * Real.sinh (Real.pi * t / 2) ^ 2 := by
    simp only [Y]
    rw [mul_pow, hcos2]
  rw [hX, hY]
  have h2 : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
  have hcosh := Real.cosh_two_mul (Real.pi * t / 2)
  rw [h2] at hcosh
  linarith [hcosh]

/-- **`‖χ(1/2 + it)‖ = 1`** — the critical-line modulus that Proposition 10 and (12) use. -/
theorem norm_chi_critical (t : ℝ) : ‖chi (1 / 2 + (t : ℂ) * Complex.I)‖ = 1 := by
  have hsq : ‖chi (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 = 1 := by
    unfold chi
    rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
    have h2 : ‖(2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = 2 := by
      show ‖(((2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = 2
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)]
      have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
      rw [hre, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : ‖(Real.pi : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ^ 2 = Real.pi⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (x := Real.pi) Real.pi_pos]
      have hre : (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1).re = -(1 / 2) := by
        simp
        norm_num
      rw [hre, Real.rpow_neg (le_of_lt Real.pi_pos), ← Real.sqrt_eq_rpow, inv_pow,
        Real.sq_sqrt (le_of_lt Real.pi_pos)]
    have hsin := norm_sin_critical_arg t
    have hG : ‖Complex.Gamma (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2
        = Real.pi / Real.cosh (Real.pi * t) := by
      rw [show (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 1 / 2 - (t : ℂ) * Complex.I
        by ring]
      exact norm_Gamma_half_sub_I t
    rw [h2, h1, hsin, hG]
    have hc : Real.cosh (Real.pi * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp
  have hnn : 0 ≤ ‖chi (1 / 2 + (t : ℂ) * Complex.I)‖ := norm_nonneg _
  nlinarith [hsq, hnn]

/-- `χ(1/2+it) ≠ 0`. -/
theorem chi_critical_ne_zero (t : ℝ) : chi (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 := norm_chi_critical t
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- `‖χ(1/2+it)²‖ = 1` — the form in which Proposition 10 uses the modulus. -/
theorem norm_chi_sq_critical (t : ℝ) : ‖chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2‖ = 1 := by
  rw [norm_pow, norm_chi_critical, one_pow]

/-- `‖χ(1/2+it)‖^2 = 1`. -/
theorem norm_sq_chi_critical (t : ℝ) : ‖chi (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 = 1 := by
  rw [norm_chi_critical, one_pow]

#print axioms D4.norm_chi_critical
#print axioms D4.norm_Gamma_half_sub_I
#print axioms D4.norm_sin_critical_arg
#print axioms D4.chi_critical_ne_zero
#print axioms D4.norm_chi_sq_critical

end D4
