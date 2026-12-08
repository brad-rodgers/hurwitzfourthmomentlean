import ZetaCL
import AfeGammaRatio

/-!
# AFE, piece P8 (part 2): `χ(s+w)/χ(s)` on the critical line

For `s = 1/2 + it` with `t ≥ 16`, and `w` with `|Re w| ≤ 1` and
`|Im w| ≤ √t`:

`‖χ(s+w) − χ(s) (t/2π)^{−w}‖ ≤ K (t/2π)^{−Re w} (1 + (Im w)²)/t`  (`chi_ratio_general`),

with an explicit absolute constant `K = chiK`.  `chi_ratio` is the form stated in the plan.

Write `z = 1 − s = 1/2 − it`.  Then
`χ(s+w) = χ(s) · (2π)^w · sin(π(s+w)/2)/sin(πs/2) · Γ(z−w)/Γ(z)`.
* The sin ratio is `e^{−iπw/2}(1−qp)/(1−q)` with `q = e^{iπs}` and `p = e^{iπw}`, where
  `|q| = e^{−πt}` and `|p| ≤ e^{π√t}`.
* The Γ ratio is `e^{−w log z}(1 + O(B e^B))`, by `Gamma_ratio_bound`.
* `log z = log t − iπ/2 + log(1 + i/(2t))`.
The exponentials combine exactly into `(t/2π)^{−w} e^{−w log(1+i/(2t))}`.
-/

open Complex Real

noncomputable section

namespace D4.AFE

/-! ## Algebraic identities -/

/-- `χ(s+w) = χ(s) · 2^w π^w · sin-ratio · Γ-ratio`. -/
lemma chi_add_eq (s w : ℂ) (hsin : Complex.sin (π * s / 2) ≠ 0) (hΓ : Gamma (1 - s) ≠ 0) :
    chi (s + w) = chi s * ((2 : ℂ) ^ w * (π : ℂ) ^ w)
      * (Complex.sin (π * (s + w) / 2) / Complex.sin (π * s / 2))
      * (Gamma (1 - s - w) / Gamma (1 - s)) := by
  have hπ : (π : ℂ) ^ (s + w - 1) = (π : ℂ) ^ (s - 1) * (π : ℂ) ^ w := by
    rw [show s + w - 1 = (s - 1) + w by ring,
      cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
  unfold chi
  rw [cpow_add _ _ two_ne_zero, hπ, show 1 - (s + w) = 1 - s - w by ring]
  generalize Complex.sin (π * s / 2) = A at hsin ⊢
  generalize Gamma (1 - s) = G at hΓ ⊢
  field_simp

lemma two_mul_pi_cpow (w : ℂ) :
    (2 : ℂ) ^ w * (π : ℂ) ^ w = cexp (Real.log (2 * π) * w) := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have : (2 : ℂ) ^ w * (π : ℂ) ^ w = (((2 * π : ℝ)) : ℂ) ^ w := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le, ofReal_ofNat]
  rw [this, cpow_def_of_ne_zero (ofReal_ne_zero.2 h2π), ← ofReal_log (by positivity)]

lemma t_div_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (((t / (2 * π) : ℝ)) : ℂ) ^ (-w) = cexp ((Real.log t - Real.log (2 * π)) * (-w)) := by
  have hpos : 0 < t / (2 * π) := by positivity
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hpos.ne'), ← ofReal_log hpos.le,
    Real.log_div ht.ne' (by positivity)]
  push_cast
  ring_nf

/-- `sin(πs/2) = (e^{−iπs/2} i/2)(1 − e^{iπs})`. -/
lemma sin_eq_mul (s : ℂ) :
    Complex.sin (π * s / 2)
      = (cexp (-(π * s / 2) * I) * I / 2) * (1 - cexp (π * I * s)) := by
  have k1 : cexp (π * s / 2 * I) = cexp (-(π * s / 2) * I) * cexp (π * I * s) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.sin, k1]
  ring

/-- The sin ratio: `sin(π(s+w)/2)/sin(πs/2) = e^{−iπw/2} (1 − qp)/(1 − q)`. -/
lemma sin_ratio (s w : ℂ) :
    Complex.sin (π * (s + w) / 2) / Complex.sin (π * s / 2)
      = cexp (-(π * w / 2) * I)
          * ((1 - cexp (π * I * s) * cexp (π * I * w)) / (1 - cexp (π * I * s))) := by
  have k2 : cexp (π * (s + w) / 2 * I)
      = cexp (-(π * (s + w) / 2) * I) * (cexp (π * I * s) * cexp (π * I * w)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have k3 : cexp (-(π * (s + w) / 2) * I) = cexp (-(π * s / 2) * I) * cexp (-(π * w / 2) * I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have num : Complex.sin (π * (s + w) / 2)
      = (cexp (-(π * s / 2) * I) * I / 2)
          * (cexp (-(π * w / 2) * I) * (1 - cexp (π * I * s) * cexp (π * I * w))) := by
    rw [Complex.sin, k2, k3]
    ring
  have hne : cexp (-(π * s / 2) * I) * I / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero) two_ne_zero
  rw [num, sin_eq_mul, mul_div_mul_left _ _ hne, mul_div_assoc]

/-- `log(1/2 − it) = log t − iπ/2 + log(1 + i/(2t))` for `t > 0`. -/
lemma log_half_sub (t : ℝ) (ht : 0 < t) :
    log (1 - ((1 / 2 : ℂ) + (t : ℂ) * I))
      = Real.log t - π / 2 * I + log (1 + I / (2 * t)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hY : (1 + I / (2 * t)).re = 1 := by simp [Complex.div_re]
  have hYne : 1 + I / (2 * (t : ℂ)) ≠ 0 := by
    intro h
    rw [h, zero_re] at hY
    exact zero_ne_one hY
  have hfac : 1 - ((1 / 2 : ℂ) + (t : ℂ) * I) = (t : ℂ) * (-I * (1 + I / (2 * t))) := by
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hXne : -I * (1 + I / (2 * (t : ℂ))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) hYne
  have harg : arg (-I) + arg (1 + I / (2 * (t : ℂ))) ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I]
    have h2 : |arg (1 + I / (2 * (t : ℂ)))| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hY]; norm_num))
    have := Real.pi_pos
    constructor <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
  rw [hfac, log_ofReal_mul ht hXne, (log_mul_eq_add_log_iff (neg_ne_zero.2 I_ne_zero) hYne).2 harg,
    log_neg_I]
  ring

/-- `‖(1+X)(1+Y)(1+Z) − 1‖ ≤ (‖X‖+‖Y‖+‖Z‖)(1+‖X‖)(1+‖Y‖)`. -/
lemma norm_three_prod_sub_one (X Y Z : ℂ) :
    ‖(1 + X) * (1 + Y) * (1 + Z) - 1‖ ≤ (‖X‖ + ‖Y‖ + ‖Z‖) * (1 + ‖X‖) * (1 + ‖Y‖) := by
  have e : (1 + X) * (1 + Y) * (1 + Z) - 1 = X + Y * (1 + X) + Z * ((1 + X) * (1 + Y)) := by ring
  have h1 : ‖1 + X‖ ≤ 1 + ‖X‖ := by simpa using norm_add_le (1 : ℂ) X
  have h2 : ‖1 + Y‖ ≤ 1 + ‖Y‖ := by simpa using norm_add_le (1 : ℂ) Y
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  have hZ := norm_nonneg Z
  rw [e]
  calc ‖X + Y * (1 + X) + Z * ((1 + X) * (1 + Y))‖
      ≤ ‖X‖ + ‖Y‖ * ‖1 + X‖ + ‖Z‖ * (‖1 + X‖ * ‖1 + Y‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        linarith [norm_add_le X (Y * (1 + X)), norm_mul Y (1 + X)]
    _ ≤ ‖X‖ + ‖Y‖ * (1 + ‖X‖) + ‖Z‖ * ((1 + ‖X‖) * (1 + ‖Y‖)) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hX hY, mul_nonneg (mul_nonneg hX hY) hY]

/-! ## The estimate -/

/-- The absolute constant in `chi_ratio_general`. -/
def chiK : ℝ := 9 * (1 + 2 * Real.exp 2) * (Real.exp 2 + 4 + 8 * Real.exp 16)

/-- **`χ(s+w)/χ(s)` on the critical line.** -/
theorem chi_ratio_general {t : ℝ} (ht : 16 ≤ t) {w : ℂ} (hre : |w.re| ≤ 1)
    (him : |w.im| ≤ Real.sqrt t) :
    ‖chi ((1 / 2 : ℂ) + (t : ℂ) * I + w)
        - chi ((1 / 2 : ℂ) + (t : ℂ) * I) * (((t / (2 * π) : ℝ)) : ℂ) ^ (-w)‖
      ≤ chiK * (t / (2 * π)) ^ (-w.re) * (1 + w.im ^ 2) / t := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hs
  have ht0 : 0 < t := by linarith
  -- elementary facts about `t`
  have hsq := Real.sq_sqrt ht0.le
  have hsqrt4 : 4 ≤ Real.sqrt t := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ht
  have hsqrt_le : Real.sqrt t ≤ t / 4 := by nlinarith
  have hτ2 : w.im ^ 2 ≤ t := by
    have := sq_abs w.im
    nlinarith [abs_nonneg w.im, Real.sqrt_nonneg t]
  set R : ℝ := (1 + w.im ^ 2) / t with hR
  have hR0 : 0 ≤ R := by positivity
  have hR2 : R ≤ 2 := by rw [hR, div_le_iff₀ ht0]; linarith
  have hRt : 1 / t ≤ R := by
    rw [hR]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg w.im]) ht0.le
  -- norms of `w`
  have hw2 : ‖w‖ ^ 2 ≤ 1 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_abs w.re, abs_nonneg w.re]
  have hw1 : ‖w‖ ≤ 1 + w.im ^ 2 := by
    nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  have hwle : ‖w‖ ≤ 1 + Real.sqrt t := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    linarith
  -- the point `z = 1 − s`
  have hz_re : (1 - s).re = 1 / 2 := by simp [hs]; norm_num
  have hz_im : |(1 - s).im| = t := by simp [hs, abs_of_pos ht0]
  have hΓ : Gamma (1 - s) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hz_re]; norm_num)
  -- `q = e^{iπs}` and `p = e^{iπw}`
  have hq : ‖cexp (π * I * s)‖ = Real.exp (-(π * t)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [hs]
  have hp : ‖cexp (π * I * w)‖ ≤ Real.exp (π * Real.sqrt t) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hre' : (↑π * I * w).re = -(π * w.im) := by simp
    rw [hre']
    have := neg_abs_le w.im
    nlinarith [Real.pi_pos]
  have hexp_small : Real.exp (-(π * (t - Real.sqrt t))) ≤ 1 / t := by
    have h1 : t ≤ Real.exp (π * (t - Real.sqrt t)) := by
      have := Real.add_one_le_exp (π * (t - Real.sqrt t))
      nlinarith [Real.pi_gt_three]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le ht0 h1
  have hq_small : Real.exp (-(π * t)) ≤ 1 / t :=
    le_trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, Real.sqrt_nonneg t])) hexp_small
  have hq_half : ‖cexp (π * I * s)‖ ≤ 1 / 2 := by
    rw [hq]
    refine hq_small.trans ?_
    rw [div_le_div_iff₀ ht0 (by norm_num)]
    linarith
  have hq1 : cexp (π * I * s) ≠ 1 := by
    intro h
    rw [h, norm_one] at hq_half
    norm_num at hq_half
  have hsin : Complex.sin (π * s / 2) ≠ 0 := by
    rw [sin_eq_mul]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero) two_ne_zero)
      (sub_ne_zero.2 (Ne.symm hq1))
  -- the Γ ratio
  set D : ℂ := log (1 + I / (2 * t)) with hD
  set Q : ℂ := Gamma (1 - s - w) / Gamma (1 - s) * cexp (w * log (1 - s)) with hQ
  have hGamma := Gamma_ratio_bound (z := 1 - s) (w := w) (by rw [hz_re]; norm_num)
    (by rw [hz_im]; linarith) (by rw [hz_im]; linarith)
  rw [hz_im, ← hQ] at hGamma
  -- the main identity
  set F : ℂ := (1 - cexp (π * I * s) * cexp (π * I * w)) / (1 - cexp (π * I * s)) with hF
  have hlogz : log (1 - s) = Real.log t - π / 2 * I + D := log_half_sub t ht0
  have hexp : cexp (Real.log (2 * π) * w) * cexp (-(π * w / 2) * I)
      = cexp ((Real.log t - Real.log (2 * π)) * (-w)) * cexp (-w * D)
          * cexp (w * log (1 - s)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hlogz]
    congr 1
    ring
  have hΓr : Gamma (1 - s - w) / Gamma (1 - s) = Q * cexp (-(w * log (1 - s))) := by
    rw [hQ, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hmain : chi (s + w) = chi s * (((t / (2 * π) : ℝ)) : ℂ) ^ (-w)
      * (cexp (-w * D) * F * Q) := by
    rw [chi_add_eq s w hsin hΓ, two_mul_pi_cpow, sin_ratio s w, t_div_cpow ht0, hΓr]
    have hcomb : cexp (Real.log (2 * π) * w) * (cexp (-(π * w / 2) * I) * F)
        * (Q * cexp (-(w * log (1 - s))))
        = cexp ((Real.log t - Real.log (2 * π)) * (-w)) * (cexp (-w * D) * F * Q)
            * (cexp (w * log (1 - s)) * cexp (-(w * log (1 - s)))) := by
      rw [← mul_assoc (cexp (Real.log (2 * π) * w)), hexp]
      ring
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one] at hcomb
    rw [mul_assoc (chi s), mul_assoc (chi s), hcomb, ← mul_assoc]
  -- bound each factor
  have hD_le : ‖D‖ ≤ 3 / (4 * t) := by
    have hI : ‖I / (2 * (t : ℂ))‖ = 1 / (2 * t) := by
      rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht0]
    have hhalf : ‖I / (2 * (t : ℂ))‖ ≤ 1 / 2 := by
      rw [hI]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc ‖D‖ ≤ 3 / 2 * ‖I / (2 * (t : ℂ))‖ := norm_log_one_add_half_le_self hhalf
      _ = 3 / (4 * t) := by rw [hI]; ring
  have hwD : ‖-w * D‖ ≤ R := by
    rw [norm_mul, norm_neg]
    calc ‖w‖ * ‖D‖ ≤ (1 + w.im ^ 2) * (3 / (4 * t)) :=
          mul_le_mul hw1 hD_le (norm_nonneg _) (by positivity)
      _ = 3 / 4 * R := by rw [hR]; ring
      _ ≤ R := by linarith
  have hX : ‖cexp (-w * D) - 1‖ ≤ Real.exp 2 * R := by
    calc ‖cexp (-w * D) - 1‖ ≤ ‖-w * D‖ * Real.exp ‖-w * D‖ := norm_cexp_sub_one_le_mul_exp _
      _ ≤ R * Real.exp 2 :=
          mul_le_mul hwD (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hR0
      _ = Real.exp 2 * R := by ring
  have hY : ‖F - 1‖ ≤ 4 * R := by
    have hden : 1 / 2 ≤ ‖1 - cexp (π * I * s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (cexp (π * I * s))
      rw [norm_one] at this
      linarith
    have hden0 : 1 - cexp (π * I * s) ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
    have hFe : F - 1 = cexp (π * I * s) * (1 - cexp (π * I * w)) / (1 - cexp (π * I * s)) := by
      rw [hF]
      field_simp
      ring
    have h1p : ‖1 - cexp (π * I * w)‖ ≤ 2 * Real.exp (π * Real.sqrt t) := by
      have := norm_sub_le (1 : ℂ) (cexp (π * I * w))
      rw [norm_one] at this
      have : 1 ≤ Real.exp (π * Real.sqrt t) :=
        Real.one_le_exp (by positivity)
      linarith
    rw [hFe, norm_div, norm_mul, hq, div_le_iff₀ (by linarith)]
    have hprod : Real.exp (-(π * t)) * Real.exp (π * Real.sqrt t)
        = Real.exp (-(π * (t - Real.sqrt t))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-(π * t)) * ‖1 - cexp (π * I * w)‖
        ≤ Real.exp (-(π * t)) * (2 * Real.exp (π * Real.sqrt t)) :=
          mul_le_mul_of_nonneg_left h1p (Real.exp_pos _).le
      _ = 2 * Real.exp (-(π * (t - Real.sqrt t))) := by rw [← hprod]; ring
      _ ≤ 2 * R := by linarith
      _ ≤ 4 * R * ‖1 - cexp (π * I * s)‖ := by
          have := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 4 * R)
          linarith
  have hZ : ‖Q - 1‖ ≤ 8 * Real.exp 16 * R := by
    have hB : 4 * (‖w‖ ^ 2 + ‖w‖) / t ≤ 8 * R := by
      have e8 : 8 * ((1 + w.im ^ 2) / t) * t = 8 * (1 + w.im ^ 2) := by field_simp
      rw [hR, div_le_iff₀ ht0, e8]
      linarith
    have hB0 : 0 ≤ 4 * (‖w‖ ^ 2 + ‖w‖) / t := by positivity
    calc ‖Q - 1‖ ≤ 4 * (‖w‖ ^ 2 + ‖w‖) / t * Real.exp (4 * (‖w‖ ^ 2 + ‖w‖) / t) := hGamma
      _ ≤ 8 * R * Real.exp 16 :=
          mul_le_mul hB (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = 8 * Real.exp 16 * R := by ring
  -- assemble
  have hM : ‖cexp (-w * D) * F * Q - 1‖ ≤ chiK * R := by
    have e : cexp (-w * D) * F * Q
        = (1 + (cexp (-w * D) - 1)) * (1 + (F - 1)) * (1 + (Q - 1)) := by ring
    rw [e]
    refine (norm_three_prod_sub_one _ _ _).trans ?_
    have he2 : 0 ≤ Real.exp 2 := (Real.exp_pos _).le
    have hXa : ‖cexp (-w * D) - 1‖ ≤ 2 * Real.exp 2 := by
      have := mul_le_mul_of_nonneg_left hR2 he2
      linarith
    have hYa : ‖F - 1‖ ≤ 8 := by linarith
    have hA : 1 + ‖cexp (-w * D) - 1‖ ≤ 1 + 2 * Real.exp 2 := by linarith
    have hB : 1 + ‖F - 1‖ ≤ 9 := by linarith
    have hS : ‖cexp (-w * D) - 1‖ + ‖F - 1‖ + ‖Q - 1‖
        ≤ (Real.exp 2 + 4 + 8 * Real.exp 16) * R := by linarith
    calc (‖cexp (-w * D) - 1‖ + ‖F - 1‖ + ‖Q - 1‖) * (1 + ‖cexp (-w * D) - 1‖) * (1 + ‖F - 1‖)
        ≤ ((Real.exp 2 + 4 + 8 * Real.exp 16) * R) * (1 + 2 * Real.exp 2) * 9 := by
          gcongr
      _ = chiK * R := by rw [chiK]; ring
  rw [hmain, ← mul_sub_one, norm_mul, norm_mul, norm_chi_critical, one_mul,
    norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have hP : 0 ≤ (t / (2 * π)) ^ (-w.re) := by positivity
  calc (t / (2 * π)) ^ (-w.re) * ‖cexp (-w * D) * F * Q - 1‖
      ≤ (t / (2 * π)) ^ (-w.re) * (chiK * R) := mul_le_mul_of_nonneg_left hM hP
    _ = chiK * (t / (2 * π)) ^ (-w.re) * (1 + w.im ^ 2) / t := by rw [hR]; ring

/-- **P8 in the form stated in the plan.** -/
theorem chi_ratio {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c < 0) : ∃ C t₀ : ℝ, 0 < C ∧ ∀ t, t₀ ≤ t →
    ∀ τ : ℝ, |τ| ≤ Real.sqrt t →
      ‖chi (1 / 2 + t * I + (c + τ * I))
          - chi (1 / 2 + t * I) * ((t / (2 * π) : ℝ) : ℂ) ^ (-(c + τ * I))‖
        ≤ C * (t / (2 * π)) ^ (-c) * (1 + τ ^ 2) / t := by
  refine ⟨chiK, 16, by unfold chiK; positivity, fun t ht τ hτ => ?_⟩
  have hre : |((c : ℂ) + τ * I).re| ≤ 1 := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    rw [abs_le]
    constructor <;> linarith
  have him : |((c : ℂ) + τ * I).im| ≤ Real.sqrt t := by simpa using hτ
  have h := chi_ratio_general ht hre him
  simpa using h

end D4.AFE

#print axioms D4.AFE.chi_ratio_general
#print axioms D4.AFE.chi_ratio
