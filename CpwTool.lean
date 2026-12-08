import Assumed
open MeasureTheory intervalIntegral Filter
open D4
noncomputable section

/-!
# The `n^{-1/2-it}` calculus toolkit, and a machine-checked audit of `DualDP`

Three blocks, all elementary and independent of the assumed analytic inputs:

* **§1 cpow moduli.** `‖(c:ℂ)^{s}‖ = c^{Re s}` for `c > 0` instantiated on the critical line.
  This is what turns `‖B''‖²` into `∑ |c(n)|²/n · Φ̃(n/δT)²` (the diagonal of the paper's Prop 10).
  It also isolates the exponent discrepancy of `Assumed.DualDP` (§1.3).
* **§2 the test-function layer.** `Φ` is antitone, `Φ̃ = 1 - Φ(1/x)` is antitone, lies in `[0,1]`,
  is `0` for `x ≥ 1` and `1` for `0 < x ≤ 1/2`.  Note this is *not* the paper's stated
  `0 for x > 2`: with the paper's `Φ` (and with the repo's) `Φ̃` vanishes from `1` on.
* **§3 single-term oscillatory integrals.** The exact value of `∫_T^{2T} e^{iλt}`, and the two
  bounds `≤ T` and `≤ 2/|λ|` (the `O(1/|λ|)` of Lemma 2), plus the exact single-term diagonal
  `∫_T^{2T} ‖a e^{iλt}‖² = T‖a‖²`.
-/

namespace M1

/-! ## §1 `cpow` moduli on the critical line -/

/-- `‖c^{s}‖ = c^{Re s}` on the critical line: the exponent is `-(1/2 + it)`, whose real part is
`-1/2`. This is the modulus of each summand of the paper's `A` / `B''`. -/
theorem norm_cpow_crit {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(c : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ = c ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]
  have hre : (-(1 / 2 + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by
    simp [Complex.add_re, Complex.mul_re]
  rw [hre]

/-- `c^{-1/2} = 1/√c`, the form in which the diagonal `∑ 1/n` is summed. -/
theorem rpow_neg_half_eq_inv_sqrt {c : ℝ} (hc : 0 < c) :
    c ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt c := by
  rw [Real.rpow_neg (le_of_lt hc), ← Real.sqrt_eq_rpow, inv_eq_one_div]

/-- **The paper's dual exponent `s - 1 = -1/2 + it`**: modulus `c^{-1/2}`. -/
theorem norm_cpow_dual {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(c : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)‖ = c ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]
  have hre : ((1 / 2 + (t : ℂ) * Complex.I) - 1).re = -(1 / 2 : ℝ) := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
    norm_num
  rw [hre]

/-- **The exponent used by `Assumed.DualDP`, `1 - s = +1/2 - it`**: modulus `c^{+1/2}`. -/
theorem norm_cpow_repo {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(c : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * Complex.I))‖ = c ^ (1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]
  have hre : (1 - (1 / 2 + (t : ℂ) * Complex.I)).re = (1 / 2 : ℝ) := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
    norm_num
  rw [hre]

/-- **The audit, as a Lean identity.** On the critical line the modulus of the exponent that
`Assumed.DualDP` actually uses exceeds the paper's by exactly the factor `c = j₁j₂`, per term.
So the dual sum of `Assumed.lean:64` is the paper's `B'` with each summand multiplied by `j₁j₂`
in modulus: its diagonal would be `∑ n |c(n)|² Φ̃(n/M)²` instead of `∑ |c(n)|² Φ̃(n/M)²/n`. -/
theorem norm_cpow_repo_eq_mul_norm_cpow_dual {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(c : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * Complex.I))‖
      = c * ‖(c : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)‖ := by
  rw [norm_cpow_repo hc, norm_cpow_dual hc]
  have h2 := Real.rpow_add hc 1 (-(1 / 2))
  rw [show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num, Real.rpow_one] at h2
  linarith [h2]

/-- `‖e(x)‖ = 1`: the `e(−α(j₁+j₂))` phase never changes a modulus. -/
theorem norm_eFun (x : ℝ) : ‖eFun x‖ = 1 := by
  unfold eFun
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

/-- The same for the critical-line factor of `DP`: `‖ν^{-1/2-it}‖ = ν^{-1/2}`. -/
theorem norm_cpow_crit_ofReal {nu : ℝ} (hnu : 0 < nu) (t : ℝ) :
    ‖((nu : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ = 1 / Real.sqrt nu := by
  rw [norm_cpow_crit hnu, rpow_neg_half_eq_inv_sqrt hnu]


/-! ## §2 the test-function layer: `Φ` and `Φ̃` -/

/-- `Φ x = smoothTransition (2 - x)` is antitone in `x`. -/
theorem Phi_antitone : Antitone Phi := fun x y hxy => by
  unfold Phi
  exact Real.smoothTransition.monotone (by linarith)

/-- `Φ(x) ∈ [0,1]` — already available as `Phi_nonneg`, `Phi_le_one`; the modulus form. -/
theorem norm_ofReal_Phi (x : ℝ) : ‖(Phi x : ℂ)‖ = Phi x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg x)]

theorem norm_ofReal_Phi_le_one (x : ℝ) : ‖(Phi x : ℂ)‖ ≤ 1 := by
  rw [norm_ofReal_Phi]; exact Phi_le_one x

/-- `Φ̃(x) = 1 - Φ(1/x) ∈ [0,1]`. -/
theorem PhiTilde_nonneg (x : ℝ) : 0 ≤ PhiTilde x := by
  unfold PhiTilde; linarith [Phi_le_one x⁻¹]

theorem PhiTilde_le_one (x : ℝ) : PhiTilde x ≤ 1 := by
  unfold PhiTilde; linarith [Phi_nonneg x⁻¹]

theorem norm_ofReal_PhiTilde (x : ℝ) : ‖(PhiTilde x : ℂ)‖ = PhiTilde x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (PhiTilde_nonneg x)]

theorem norm_ofReal_PhiTilde_le_one (x : ℝ) : ‖(PhiTilde x : ℂ)‖ ≤ 1 := by
  rw [norm_ofReal_PhiTilde]; exact PhiTilde_le_one x

/-- **`Φ̃` vanishes for `x ≥ 1`** (not merely for `x > 2` as the paper's prose says): with
`Φ = smoothTransition (2 - ·)` one has `Φ ≡ 1` on `(-∞,1]`, so `Φ̃ = 1 - Φ(1/x) = 0` there.
This is the support fact that truncates `DualDP`'s double sum at `j₁j₂ ≤ M`. -/
theorem PhiTilde_eq_zero_of_one_le {x : ℝ} (h : 1 ≤ x) : PhiTilde x = 0 := by
  have hinv : x⁻¹ ≤ 1 := by
    have h1 : x⁻¹ ≤ (1 : ℝ)⁻¹ := inv_anti₀ zero_lt_one h
    simpa using h1
  unfold PhiTilde
  rw [Phi_eq_one' hinv]
  ring

/-- **`Φ̃ ≡ 1` on `(0,1/2]`.** So a monotone-comparison hypothesis for `Φ̃` must read
"`φ = 1` on `(0,1/2]` and `φ = 0` on `[1,∞)`", not "`φ = 1` on `(0,1]`, `φ = 0` on `[K,∞)`". -/
theorem PhiTilde_eq_one_of_le_half {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 2) : PhiTilde x = 1 := by
  have h2 : (2 : ℝ) ≤ x⁻¹ := by
    have h3 : (1 : ℝ) / (1 / 2) ≤ 1 / x := one_div_le_one_div_of_le hx h
    norm_num at h3
    linarith
  unfold PhiTilde Phi
  rw [Real.smoothTransition.zero_of_nonpos (show 2 - x⁻¹ ≤ 0 by linarith)]
  ring

/-- `Φ̃` is antitone on `(0,∞)`: the monotonicity used when comparing the smoothed diagonal
with the sharp sum `lem8Sum`. -/
theorem PhiTilde_antitoneOn {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : PhiTilde y ≤ PhiTilde x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hinv : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx hxy
  have h1 : Phi (x⁻¹) ≤ Phi (y⁻¹) := Phi_antitone hinv
  unfold PhiTilde
  linarith

/-! ## §3 the summand modulus, hence the diagonal -/

/-- **The modulus of a `DP` summand is `ν^{-1/2} Φ(ν/X)`.** This is the identity that makes
`(1/T)∫‖B''‖²` reduce to `∑|c(n)|² Φ̃(n/δT)²/n` (Lemma 2 plus Lemma 8). -/
theorem norm_DP_summand {α X t : ℝ} (hα : 0 < α) (n₁ n₂ : ℕ) :
    ‖(((nstar α n₁ * nstar α n₂ : ℝ)) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))
        * (Phi (nstar α n₁ * nstar α n₂ / X) : ℂ)‖
      = (1 / Real.sqrt (nstar α n₁ * nstar α n₂)) * Phi (nstar α n₁ * nstar α n₂ / X) := by
  rw [norm_mul, norm_cpow_crit_ofReal (mul_pos (nstar_pos hα n₁) (nstar_pos hα n₂)),
    norm_ofReal_Phi]

/-- The same for the **paper's** dual summand (`s-1` exponent): `j₁j₂^{-1/2} Φ̃(j₁j₂/M)`. -/
theorem norm_dual_summand {α M t : ℝ} {j₁ j₂ : ℕ} (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    ‖eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
        * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)
        * (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)‖
      = PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M)
          / Real.sqrt ((j₁ : ℝ) * (j₂ : ℝ)) := by
  have hj : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := by
    have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h₁
    have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h₂
    positivity
  rw [norm_mul, norm_mul, norm_eFun, one_mul, norm_cpow_dual hj, rpow_neg_half_eq_inv_sqrt hj,
    norm_ofReal_PhiTilde]
  ring

/-- `‖DP α X t‖` is bounded by the sum of the summand moduli. -/
theorem norm_DP_le {α X t : ℝ} (hα : 0 < α) :
    ‖DP α X t‖ ≤ ∑ n₁ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
        ∑ n₂ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
          (1 / Real.sqrt (nstar α n₁ * nstar α n₂))
            * Phi (nstar α n₁ * nstar α n₂ / X) := by
  unfold DP
  calc ‖∑ n₁ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
          ∑ n₂ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
            ((nstar α n₁ * nstar α n₂ : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))
              * (Phi (nstar α n₁ * nstar α n₂ / X) : ℂ)‖
      ≤ ∑ n₁ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
          ‖∑ n₂ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
            ((nstar α n₁ * nstar α n₂ : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))
              * (Phi (nstar α n₁ * nstar α n₂ / X) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n₁ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
          ∑ n₂ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
            ‖((nstar α n₁ * nstar α n₂ : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))
              * (Phi (nstar α n₁ * nstar α n₂ / X) : ℂ)‖ := by
        refine Finset.sum_le_sum fun n₁ _ => ?_
        exact norm_sum_le _ _
    _ = ∑ n₁ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
          ∑ n₂ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
            (1 / Real.sqrt (nstar α n₁ * nstar α n₂))
              * Phi (nstar α n₁ * nstar α n₂ / X) := by
        refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
        exact norm_DP_summand hα n₁ n₂


/-! ## §5 the audit at the level of `Assumed.DualDP`'s summands -/

/-- `x√c = c·(x/√c)` for `c > 0`: the arithmetic of the `√` in the two summand moduli. -/
theorem mul_sqrt_eq_mul_div_sqrt {c x : ℝ} (hc : 0 < c) :
    x * Real.sqrt c = c * (x / Real.sqrt c) := by
  have hs : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (le_of_lt hc)
  field_simp
  rw [sq, hsq]

/-- **`Assumed.DualDP`'s summand has modulus `Φ̃(j₁j₂/M)·√(j₁j₂)`.** Contrast §3's
`norm_dual_summand`: `Φ̃(j₁j₂/M)/√(j₁j₂)`. The square root points the wrong way round. -/
theorem norm_dual_summand_repo {α M t : ℝ} {j₁ j₂ : ℕ} (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    ‖eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
        * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * Complex.I))
        * (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)‖
      = PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) * Real.sqrt ((j₁ : ℝ) * (j₂ : ℝ)) := by
  have hj : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := by
    have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h₁
    have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h₂
    positivity
  rw [norm_mul, norm_mul, norm_eFun, one_mul, norm_cpow_repo hj, norm_ofReal_PhiTilde,
    Real.sqrt_eq_rpow, mul_comm]

/-- **The audit, summand by summand.** The modulus of the summand that `Assumed.lean:64`
actually sums is exactly `j₁j₂` times the modulus of the paper's `B'` summand, for every pair
`j₁, j₂ ≥ 1` and every `t`. Hence `DualDP`'s diagonal is `∑ n|c(n)|²Φ̃(n/M)²` where the paper
needs `∑ |c(n)|²Φ̃(n/M)²/n`, and Lemma 8 (`lem8Sum`) does not apply to it. -/
theorem norm_dual_summand_repo_eq_mul {α M t : ℝ} {j₁ j₂ : ℕ} (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    ‖eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
        * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * Complex.I))
        * (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)‖
      = ((j₁ : ℝ) * (j₂ : ℝ))
        * ‖eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
            * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)
            * (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)‖ := by
  have hj : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := by
    have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h₁
    have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h₂
    positivity
  rw [norm_dual_summand_repo h₁ h₂, norm_dual_summand h₁ h₂, mul_sqrt_eq_mul_div_sqrt hj]

/-! ## §4 single-term oscillatory integrals -/

/-- The real part of `i λ t` is `0`, so `‖e^{iλt}‖ = 1`. -/
theorem norm_exp_I_mul (lam t : ℝ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * (lam : ℂ) * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

/-- **Exact value** of `∫_T^{2T} e^{iλt}dt` for `λ ≠ 0`. -/
theorem integral_exp_I_mul (lam T : ℝ) (hlam : lam ≠ 0) :
    ∫ t in T..(2 * T), Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))
      = (Complex.exp (Complex.I * (lam : ℂ) * ((2 * T : ℝ) : ℂ))
          - Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ))) / (Complex.I * (lam : ℂ)) := by
  have hlam' : Complex.I * (lam : ℂ) ≠ 0 := by
    simp [Complex.ofReal_eq_zero, hlam]
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (s : ℂ)) / (Complex.I * (lam : ℂ)))
      (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * (lam : ℂ) * (s : ℂ))
        (Complex.I * (lam : ℂ)) t := by
      simpa using h1.const_mul (Complex.I * (lam : ℂ))
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * (Complex.I * (lam : ℂ))) t :=
      h2.cexp
    have h4 := h3.div_const (Complex.I * (lam : ℂ))
    have h5 : Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * (Complex.I * (lam : ℂ))
        / (Complex.I * (lam : ℂ)) = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) :=
      mul_div_cancel_right₀ _ hlam'
    rw [h5] at h4
    exact h4
  have hcont : Continuous fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by
    have h1 : Continuous fun t : ℝ => Complex.I * (lam : ℂ) * (t : ℂ) := by fun_prop
    exact Complex.continuous_exp.comp h1
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      MeasureTheory.volume T (2 * T) := hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T) (b := 2 * T)
    (fun x _ => hderiv x) hint, div_sub_div_same]

/-- The trivial bound `‖∫_T^{2T} e^{iλt}‖ ≤ T` for `T > 0`. -/
theorem norm_integral_exp_I_mul_le_T (lam T : ℝ) (hT : 0 < T) :
    ‖∫ t in T..(2 * T), Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ ≤ T := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) (C := 1)
    (fun x _ => le_of_eq (norm_exp_I_mul lam x)) (a := T) (b := 2 * T)
  rw [one_mul] at h
  have : |2 * T - T| = T := by rw [show 2 * T - T = T by ring, abs_of_pos hT]
  rwa [this] at h

/-- **The oscillation gain**: `‖∫_T^{2T} e^{iλt}‖ ≤ 2/|λ|` for `λ ≠ 0`. -/
theorem norm_integral_exp_I_mul_le (lam T : ℝ) (hlam : lam ≠ 0) :
    ‖∫ t in T..(2 * T), Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ ≤ 2 / |lam| := by
  rw [integral_exp_I_mul lam T hlam, norm_div]
  have hnum : ‖Complex.exp (Complex.I * (lam : ℂ) * ((2 * T : ℝ) : ℂ))
      - Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ))‖ ≤ 2 := by
    have h1 : ‖Complex.exp (Complex.I * (lam : ℂ) * ((2 * T : ℝ) : ℂ))‖ = 1 :=
      norm_exp_I_mul lam (2 * T)
    have h2 : ‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ))‖ = 1 := norm_exp_I_mul lam T
    calc ‖Complex.exp (Complex.I * (lam : ℂ) * ((2 * T : ℝ) : ℂ))
          - Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ))‖
        ≤ ‖Complex.exp (Complex.I * (lam : ℂ) * ((2 * T : ℝ) : ℂ))‖
            + ‖Complex.exp (Complex.I * (lam : ℂ) * (T : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, h2]; norm_num
  have hden : ‖Complex.I * (lam : ℂ)‖ = |lam| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg lam)

/-- Both bounds together, in the form Lemma 2 uses them. -/
theorem norm_integral_exp_I_mul_le_min (lam T : ℝ) (hlam : lam ≠ 0) (hT : 0 < T) :
    ‖∫ t in T..(2 * T), Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖
      ≤ min T (2 / |lam|) :=
  le_min (norm_integral_exp_I_mul_le_T lam T hT) (norm_integral_exp_I_mul_le lam T hlam)

/-- **The single-term diagonal**: `∫_T^{2T} ‖a e^{iλt}‖² dt = T‖a‖²`. The `T` here is what
makes `(1/T)∫‖∑_n a_n n^{it}‖²` equal `∑_n ‖a_n‖²` — the diagonal of the paper's (14). -/
theorem integral_normSq_exp_I_mul (a : ℂ) (lam T : ℝ) :
    ∫ t in T..(2 * T), ‖a * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ ^ 2
      = T * ‖a‖ ^ 2 := by
  have h : ∀ t : ℝ, ‖a * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ ^ 2 = ‖a‖ ^ 2 := by
    intro t
    rw [norm_mul, norm_exp_I_mul, mul_one]
  simp only [h]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

end M1
