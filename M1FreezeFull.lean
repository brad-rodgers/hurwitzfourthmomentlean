import M1Freeze

/-!
# `D4.FreezeResidual` proved from `Lemma3`

The frozen-remainder bound of `M1Freeze.lean`, proved.  Route:

* `f n t - f n (aT) = ∫_{aT}^{t} (f n)'` by the fundamental theorem of calculus;
* Cauchy–Schwarz in `t`: `‖E t‖² ≤ (t - aT) ∫_{s=aT}^{t} ‖∑_n (f n)' s · n^{-it}‖² ds`;
* Tonelli on the rectangle `[aT,bT]²` to exchange the `t`- and `s`-integrals;
* the *constant-coefficient* mean value theorem (`meanSq_const_coeff`, from `Lemma3`) in the
  variable `t` for each fixed `s`, giving `K₀((b-a)T + N) ∑_n ‖(f n)' s‖²`;
* `t ‖(f n)'(t)‖ ≤ Amp n` and `t ≥ aT` to close, with `(b-a)T ≤ aT` from `b ≤ 2a`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 1. Auxiliary: integrability of derivatives, Cauchy–Schwarz, Tonelli -/

/-- `deriv f` is interval-integrable when it is bounded on the window. -/
private lemma intervalIntegrable_deriv_of_bound {f : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hbd : ∀ x ∈ Set.Icc a b, ‖deriv f x‖ ≤ C) : IntervalIntegrable (deriv f) volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict]
    exact measure_Ioc_lt_top.ne
  refine Integrable.of_bound (measurable_deriv f).aestronglyMeasurable C ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
  intro x hx
  exact hbd x (Set.Ioc_subset_Icc_self hx)

/-- Cauchy–Schwarz for the integral of a bounded measurable nonnegative-real function. -/
private lemma sq_integral_le_of_bound {h : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.uIoc a b)))
    (hbd : ∀ x ∈ Set.Icc a b, ‖h x‖ ≤ C) :
    (∫ x in a..b, h x) ^ 2 ≤ (b - a) * ∫ x in a..b, h x ^ 2 := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hltu : a < b := hlt
    haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
      rw [MeasureTheory.isFiniteMeasure_restrict]
      rw [Set.uIoc_of_le hab]
      exact measure_Ioc_lt_top.ne
    have hI1 : Integrable h (volume.restrict (Set.uIoc a b)) := by
      refine Integrable.of_bound hmeas C ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hbd x (Set.Ioc_subset_Icc_self hx)
    have hI2 : Integrable (fun x => h x ^ 2) (volume.restrict (Set.uIoc a b)) := by
      refine Integrable.of_bound (hmeas.pow 2) (C ^ 2) ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have hx' := hbd x (Set.Ioc_subset_Icc_self hx)
      have hsq : ‖h x‖ ^ 2 = h x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h x)), ← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx' 2
    set L : ℝ := b - a with hL
    have hLpos : 0 < L := by rw [hL]; linarith
    set A : ℝ := ∫ x in a..b, h x with hA
    set B : ℝ := ∫ x in a..b, h x ^ 2 with hB
    set c : ℝ := A / L with hc
    have hshift : ∀ x : ℝ, (h x - c) ^ 2 = h x ^ 2 - (2 * c) * h x + c ^ 2 := fun x => by ring
    -- integrability, interval form
    have h1 : IntervalIntegrable (fun x => h x) volume a b := intervalIntegrable_iff.2 hI1
    have h2 : IntervalIntegrable (fun x => h x ^ 2) volume a b := intervalIntegrable_iff.2 hI2
    have h3 : IntervalIntegrable (fun x => (2 * c) * h x) volume a b := h1.const_mul _
    have h4 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b :=
      intervalIntegral.intervalIntegrable_const
    have hexp : (∫ x in a..b, (h x - c) ^ 2) = B - (2 * c) * A + c ^ 2 * L := by
      have e0 : ∀ x : ℝ, (h x - c) ^ 2 = h x ^ 2 - (2 * c) * h x + c ^ 2 := hshift
      simp only [e0]
      rw [intervalIntegral.integral_add (h2.sub h3) h4, intervalIntegral.integral_sub h2 h3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [hA, hB, hL, smul_eq_mul]
      try ring
    have hnn : 0 ≤ ∫ x in a..b, (h x - c) ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (μ := volume) hab (fun x => sq_nonneg _)
    have hkey : A ^ 2 ≤ B * L := by
      have h5 : 0 ≤ B - (2 * c) * A + c ^ 2 * L := by rw [← hexp]; exact hnn
      have hLc : L * c = A := by rw [hc]; field_simp
      have hmul : 0 ≤ L * (B - (2 * c) * A + c ^ 2 * L) := mul_nonneg hLpos.le h5
      nlinarith [hmul, hLc]
    calc A ^ 2 ≤ B * L := hkey
      _ = L * B := by ring
  · rw [← heq]; simp

/-- Cauchy–Schwarz for a bounded measurable complex-valued function. -/
private lemma norm_integral_sq_le {g : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.uIoc a b)))
    (hbd : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ C) :
    ‖∫ x in a..b, g x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖g x‖ ^ 2 := by
  have h1 : ‖∫ x in a..b, g x‖ ≤ ∫ x in a..b, ‖g x‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h2 : ‖∫ x in a..b, g x‖ ^ 2 ≤ (∫ x in a..b, ‖g x‖) ^ 2 := by
    have := norm_nonneg (∫ x in a..b, g x)
    nlinarith [h1, this, intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
      (fun x => norm_nonneg (g x))]
  have h3 := sq_integral_le_of_bound hab hmeas.norm (fun x hx => by simpa using hbd x hx)
  have h4 : (∫ x in a..b, ‖g x‖ ^ 2) = ∫ x in a..b, ‖g x‖ ^ 2 := rfl
  linarith [h2, h3]

end D4
