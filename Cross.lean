import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff

noncomputable section

/-!
# The mean-square decomposition `A = A1 + A0` and the cross-term bound

`IA α T = ∫_T^{2T} ‖A‖²` with `A = A1 + A0` (`A_eq_A1_add_A0`).  This file proves

* `A1_A0_norm_sq_decomp` : the pointwise identity
  `‖A1 + A0‖² = ‖A1‖² + ‖A0‖² + 2 Re (A1 * conj A0)`;
* `IA_eq_A1_add_A0_add_cross` : `IA = ∫‖A1‖² + ∫‖A0‖² + 2 ∫ Re (A1 conj A0)`;
* `interval_norm_mul_le_sqrt` : the interval Cauchy–Schwarz (Hölder at `p = q = 2`)
  `∫ ‖f‖‖g‖ ≤ √(∫‖f‖²) √(∫‖g‖²)`;
* `cross_mean_square_le` : `|(2/T)∫ Re (A1 conj A0)| ≤ 2 √(MS1) √(MS0)` with `MSi` the mean
  squares;
* `IA_abs_sub_diag_le` : the assembled bound
  `|(1/T) IA − D| ≤ e1 + e0 + 2 √((D + e1) e0)`
  from `|MS1 − D| ≤ e1` and `MS0 ≤ e0`.

Everything is unconditional: no hypothesis of `Assembly*` is used.
-/

namespace D4

/-! ## 1. The pointwise identity -/

theorem A1_A0_norm_sq_decomp (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * (starRingEnd ℂ) b).re := by
  have h := Complex.normSq_add a b
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact h

/-! ## 2. Continuity, hence interval integrability -/

theorem continuous_A1 {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => A1 α T t := by
  unfold A1
  refine continuous_finset_sum _ (fun p _ => ?_)
  exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

theorem continuous_A0 {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => A0 α T t := by
  unfold A0
  refine continuous_finset_sum _ (fun p _ => ?_)
  exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

theorem intervalIntegrable_norm_sq_A1 {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖A1 α T t‖ ^ 2) volume T (2 * T) :=
  ((continuous_A1 hα T).norm.pow 2).intervalIntegrable _ _

theorem intervalIntegrable_norm_sq_A0 {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖A0 α T t‖ ^ 2) volume T (2 * T) :=
  ((continuous_A0 hα T).norm.pow 2).intervalIntegrable _ _

theorem intervalIntegrable_cross {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re)
      volume T (2 * T) :=
  (Complex.continuous_re.comp ((continuous_A1 hα T).mul
    (continuous_star.comp (continuous_A0 hα T)))).intervalIntegrable _ _

/-! ## 3. The decomposition of `IA` -/

theorem IA_eq_A1_add_A0_add_cross {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IA α T = (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2) + (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2)
      + 2 * (∫ t in T..(2 * T), (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re) := by
  have hpt : ∀ t : ℝ, ‖A α T t‖ ^ 2
      = ‖A1 α T t‖ ^ 2 + ‖A0 α T t‖ ^ 2
        + 2 * (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re := by
    intro t
    rw [A_eq_A1_add_A0 hα T t]
    exact A1_A0_norm_sq_decomp _ _
  have h1 := intervalIntegrable_norm_sq_A1 hα T
  have h2 := intervalIntegrable_norm_sq_A0 hα T
  have h3 : IntervalIntegrable
      (fun t : ℝ => 2 * (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re) volume T (2 * T) :=
    (intervalIntegrable_cross hα T).const_mul 2
  simp only [IA]
  rw [intervalIntegral.integral_congr (fun t _ => hpt t),
    intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul]

/-! ## 4. The interval Cauchy–Schwarz inequality -/

theorem interval_norm_mul_le_sqrt {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in T..(2 * T), ‖f t‖ * ‖g t‖)
      ≤ Real.sqrt (∫ t in T..(2 * T), ‖f t‖ ^ 2)
        * Real.sqrt (∫ t in T..(2 * T), ‖g t‖ ^ 2) := by
  have hTle : T ≤ 2 * T := by linarith
  have hsmeas : MeasurableSet (Set.Ioc T (2 * T)) := measurableSet_Ioc
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc T (2 * T))) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hfI : ContinuousOn f (Set.Icc T (2 * T)) := hf.continuousOn.mono (Set.subset_univ _)
  have hgI : ContinuousOn g (Set.Icc T (2 * T)) := hg.continuousOn.mono (Set.subset_univ _)
  obtain ⟨Cf, hCf⟩ := (isCompact_Icc (a := T) (b := 2 * T)).exists_bound_of_continuousOn hfI
  obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := T) (b := 2 * T)).exists_bound_of_continuousOn hgI
  have hbf : ∀ᵐ x ∂(volume.restrict (Set.Ioc T (2 * T))), ‖f x‖ ≤ Cf := by
    rw [ae_restrict_iff' hsmeas]
    exact Filter.Eventually.of_forall fun x hx => hCf x (Set.Ioc_subset_Icc_self hx)
  have hbg : ∀ᵐ x ∂(volume.restrict (Set.Ioc T (2 * T))), ‖g x‖ ≤ Cg := by
    rw [ae_restrict_iff' hsmeas]
    exact Filter.Eventually.of_forall fun x hx => hCg x (Set.Ioc_subset_Icc_self hx)
  have hMemf : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Ioc T (2 * T))) :=
    MemLp.of_bound (μ := volume.restrict (Set.Ioc T (2 * T))) hf.aestronglyMeasurable Cf hbf
  have hMemg : MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc T (2 * T))) :=
    MemLp.of_bound (μ := volume.restrict (Set.Ioc T (2 * T))) hg.aestronglyMeasurable Cg hbg
  have hholder := integral_mul_norm_le_Lp_mul_Lq
    (μ := volume.restrict (Set.Ioc T (2 * T))) (f := f) (g := g) (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hMemf hMemg
  have hconv : ∀ φ : ℝ → ℝ, (∫ t in T..(2 * T), φ t)
      = ∫ t, φ t ∂(volume.restrict (Set.Ioc T (2 * T))) := by
    intro φ
    rw [intervalIntegral.integral_of_le hTle]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    hconv (fun t => ‖f t‖ * ‖g t‖), hconv (fun t => ‖f t‖ ^ 2), hconv (fun t => ‖g t‖ ^ 2)]
  simp only [Real.rpow_ofNat] at hholder ⊢
  exact hholder

/-- The cross term, bounded by Cauchy–Schwarz. -/
theorem abs_cross_integral_le {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    |∫ t in T..(2 * T), (f t * (starRingEnd ℂ) (g t)).re|
      ≤ Real.sqrt (∫ t in T..(2 * T), ‖f t‖ ^ 2)
        * Real.sqrt (∫ t in T..(2 * T), ‖g t‖ ^ 2) := by
  have hTle : T ≤ 2 * T := by linarith
  have hu : Continuous fun t : ℝ => (f t * (starRingEnd ℂ) (g t)).re :=
    Complex.continuous_re.comp (hf.mul (continuous_star.comp hg))
  have hstep1 : |∫ t in T..(2 * T), (f t * (starRingEnd ℂ) (g t)).re|
      ≤ ∫ t in T..(2 * T), |(f t * (starRingEnd ℂ) (g t)).re| :=
    abs_integral_le_integral_abs hTle
  have hstep2 : (∫ t in T..(2 * T), |(f t * (starRingEnd ℂ) (g t)).re|)
      ≤ ∫ t in T..(2 * T), ‖f t‖ * ‖g t‖ := by
    refine integral_mono_on hTle (hu.abs.intervalIntegrable _ _)
      ((hf.norm.mul hg.norm).intervalIntegrable _ _) (fun t _ => ?_)
    calc |(f t * (starRingEnd ℂ) (g t)).re| ≤ ‖f t * (starRingEnd ℂ) (g t)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖f t‖ * ‖g t‖ := by rw [norm_mul, Complex.norm_conj]
  exact le_trans (le_trans hstep1 hstep2) (interval_norm_mul_le_sqrt hT hf hg)

/-! ## 5. The mean-square form of the cross-term bound -/

theorem interval_integral_norm_sq_nonneg {T : ℝ} (hT : 0 < T) (φ : ℝ → ℂ) :
    0 ≤ ∫ t in T..(2 * T), ‖φ t‖ ^ 2 :=
  intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity)

theorem cross_mean_square_le {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 < T) :
    |(2 / T) * ∫ t in T..(2 * T), (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re|
      ≤ 2 * Real.sqrt ((1 / T) * ∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2)
        * Real.sqrt ((1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) := by
  set A₁ := ∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2 with hA1
  set A₀ := ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 with hA0
  have hA1nn : 0 ≤ A₁ := interval_integral_norm_sq_nonneg hT _
  have hA0nn : 0 ≤ A₀ := interval_integral_norm_sq_nonneg hT _
  have hcs := abs_cross_integral_le (T := T) hT (continuous_A1 hα T) (continuous_A0 hα T)
  have h1 : |(2 / T) * ∫ t in T..(2 * T), (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re|
      = (2 / T) * |∫ t in T..(2 * T), (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / T)]
  rw [h1]
  have hTpos : (0 : ℝ) < T := hT
  have hsqrtT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (le_of_lt hT)
  have hkey : 2 * Real.sqrt ((1 / T) * A₁) * Real.sqrt ((1 / T) * A₀)
      = (2 / T) * (Real.sqrt A₁ * Real.sqrt A₀) := by
    rw [show (1 / T) * A₁ = A₁ / T by ring, show (1 / T) * A₀ = A₀ / T by ring,
      Real.sqrt_div hA1nn, Real.sqrt_div hA0nn]
    have hL : 2 * (Real.sqrt A₁ / Real.sqrt T) * (Real.sqrt A₀ / Real.sqrt T)
        = 2 * Real.sqrt A₁ * Real.sqrt A₀ / (Real.sqrt T * Real.sqrt T) := by
      have hs : Real.sqrt T ≠ 0 := by positivity
      field_simp
    rw [hL, hsqrtT]
    field_simp
  rw [hkey]
  exact mul_le_mul_of_nonneg_left hcs (by positivity)

/-! ## 6. The assembled bound -/

theorem IA_abs_sub_diag_le {α : ℝ} (hα : 0 < α) {T D e1 e0 : ℝ} (hT : 0 < T)
    (h1 : |(1 / T) * (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2) - D| ≤ e1)
    (h0 : (1 / T) * (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) ≤ e0) :
    |(1 / T) * IA α T - D| ≤ e1 + e0 + 2 * Real.sqrt ((D + e1) * e0) := by
  set A₁ := ∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2 with hA1
  set A₀ := ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 with hA0
  set J := ∫ t in T..(2 * T), (A1 α T t * (starRingEnd ℂ) (A0 α T t)).re with hJ
  have hA1nn : 0 ≤ A₁ := interval_integral_norm_sq_nonneg hT _
  have hA0nn : 0 ≤ A₀ := interval_integral_norm_sq_nonneg hT _
  have hTpos : (0 : ℝ) < T := hT
  have hMS1nn : 0 ≤ (1 / T) * A₁ := mul_nonneg (by positivity) hA1nn
  have hMS0nn : 0 ≤ (1 / T) * A₀ := mul_nonneg (by positivity) hA0nn
  have he1 : 0 ≤ e1 := le_trans (abs_nonneg _) h1
  have he0 : 0 ≤ e0 := le_trans hMS0nn h0
  have hMS1le : (1 / T) * A₁ ≤ D + e1 := by
    have := (abs_le.1 h1).2
    linarith
  -- the decomposition, scaled
  have hdecomp : (1 / T) * IA α T
      = (1 / T) * A₁ + (1 / T) * A₀ + (2 / T) * J := by
    rw [IA_eq_A1_add_A0_add_cross hα T, hA1, hA0, hJ]
    field_simp
  -- each piece
  have hb1 : |(1 / T) * A₁ - D| ≤ e1 := h1
  have hb0 : |(1 / T) * A₀| ≤ e0 := by
    rw [abs_of_nonneg hMS0nn]; exact h0
  have hbJ : |(2 / T) * J| ≤ 2 * Real.sqrt ((D + e1) * e0) := by
    have hcs := cross_mean_square_le (α := α) hα hT
    refine le_trans hcs ?_
    have h1' : Real.sqrt ((1 / T) * A₁) ≤ Real.sqrt (D + e1) := Real.sqrt_le_sqrt hMS1le
    have h0' : Real.sqrt ((1 / T) * A₀) ≤ Real.sqrt e0 := Real.sqrt_le_sqrt h0
    have hs1 : 0 ≤ Real.sqrt ((1 / T) * A₁) := Real.sqrt_nonneg _
    have hs0 : 0 ≤ Real.sqrt ((1 / T) * A₀) := Real.sqrt_nonneg _
    have hprod : Real.sqrt ((1 / T) * A₁) * Real.sqrt ((1 / T) * A₀)
        ≤ Real.sqrt (D + e1) * Real.sqrt e0 :=
      mul_le_mul h1' h0' hs0 (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (D + e1) * Real.sqrt e0 = Real.sqrt ((D + e1) * e0) :=
      (Real.sqrt_mul (by linarith) e0).symm
    rw [hsq] at hprod
    nlinarith [hprod]
  have hsplit : (1 / T) * IA α T - D
      = ((1 / T) * A₁ - D) + ((1 / T) * A₀) + ((2 / T) * J) := by
    rw [hdecomp]; ring
  rw [hsplit]
  calc |((1 / T) * A₁ - D) + (1 / T) * A₀ + (2 / T) * J|
      ≤ |(1 / T) * A₁ - D| + |(1 / T) * A₀| + |(2 / T) * J| := abs_add_three ..
    _ ≤ e1 + e0 + 2 * Real.sqrt ((D + e1) * e0) := by linarith

end D4
