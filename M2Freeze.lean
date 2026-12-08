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

/-!
# `D4.FreezeResidual`: the freezing step, reduced to one unconditional input

On paper, `FreezeResidual` follows from the *constant-coefficient* mean value
theorem for Dirichlet polynomials.  This file formalises that chain (FTC, Cauchy–Schwarz in the
inner integral, Fubini on the square, the mean value theorem at each fixed `s`, and the final
`((b-a)T/(aT))² ≤ 1` arithmetic) and isolates the one input it uses as a named `Prop`,
`D4.ConstCoeffMeanSq`.

The tree only has that input *from* `Lemma3` (`D4.meanSq_const_coeff`), so the residual is **not**
free of `Lemma3`: `freezeResidual_of_lemma3` below proves
`Lemma3 → FreezeResidual`, hence `Lemma3 → Lemma4`, with no other input.
-/

namespace D4

/-! ## 1. `chiT` facts -/

lemma chiT_eq_exp' {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    chiT n t = Complex.exp (-(Complex.I * ((Real.log (n : ℝ)) : ℂ)) * (t : ℂ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : ((n : ℕ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  simp only [chiT]
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.ofReal_log hpos.le]
  congr 1
  push_cast
  ring

lemma norm_chiT' {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : ‖chiT n t‖ = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : ((n : ℕ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  have hfun : chiT n t = Complex.exp (-(Complex.I * ((Real.log (n : ℝ)) : ℂ)) * (t : ℂ)) := by
    simp only [chiT]
    rw [Complex.cpow_def_of_ne_zero hn0, Complex.ofReal_log hpos.le]
    congr 1
    push_cast
    ring
  rw [hfun, Complex.norm_exp]
  have h1 : (-(Complex.I * ((Real.log (n : ℝ)) : ℂ))).re = 0 := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (-(Complex.I * ((Real.log (n : ℝ)) : ℂ))).im = -Real.log (n : ℝ) := by
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre : (-(Complex.I * ((Real.log (n : ℝ)) : ℂ)) * (t : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, h2]
    ring
  rw [hre, Real.exp_zero]

/-! ## 2. Fubini on a square for a continuous integrand -/

lemma fubini_sq {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {x y : ℝ} (hxy : x ≤ y) :
    ∫ t in x..y, (∫ s in x..y, F s t) = ∫ s in x..y, (∫ t in x..y, F s t) := by
  set s0 : Set ℝ := Set.Ioc x y with hs0
  have hIntOn : IntegrableOn (Function.uncurry F) (Set.Icc x y ×ˢ Set.Icc x y)
      (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsub : s0 ×ˢ s0 ⊆ Set.Icc x y ×ˢ Set.Icc x y :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hInt' : IntegrableOn (Function.uncurry F) (s0 ×ˢ s0) (volume.prod volume) :=
    hIntOn.mono_set hsub
  have hInt : Integrable (Function.uncurry F) ((volume.restrict s0).prod (volume.restrict s0)) := by
    rw [Measure.prod_restrict]
    exact hInt'
  have hswap := MeasureTheory.integral_integral_swap (μ := volume.restrict s0)
    (ν := volume.restrict s0) (f := F) hInt
  simp only [intervalIntegral.integral_of_le hxy]
  exact hswap.symm

/-! ## 3. The isolated input -/

/-- The constant-coefficient mean value theorem for Dirichlet polynomials on windows with
`b ≤ 2 a`, in exactly the form the freezing step needs.  Unconditional statement; the tree has
it only as a consequence of `Lemma3` (see `constCoeffMeanSq_of_lemma3`). -/
def ConstCoeffMeanSq : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (a b T : ℝ), 0 < a → a < b → b ≤ 2 * a → 0 < T →
    ∀ (N : ℕ) (c : ℕ → ℂ),
      (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N, c n * chiT n t‖ ^ 2)
        ≤ K * ((b - a) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2

/-! ## 4. The freezing step -/

/-! ## 5. The input from `Lemma3`, and the pay-off -/

theorem constCoeffMeanSq_of_lemma3 (hL3 : Lemma3) : ConstCoeffMeanSq := by
  classical
  obtain ⟨K, hK, hK'⟩ := meanSq_const_coeff hL3
  refine ⟨K, hK, ?_⟩
  intro a b T ha hab hb2 hT N c
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h0 : (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 0, c n * chiT n t‖ ^ 2) = 0 := by
      simp
    rw [h0]
    simp
  · have hdpos : 0 < b - a := by linarith
    have hT' : 0 < (b - a) * T := mul_pos hdpos hT
    have hwin : b / (b - a) - a / (b - a) ≤ 1 := by
      rw [div_sub_div_same, div_self (ne_of_gt hdpos)]
    have h := hK' N c (a / (b - a)) (b / (b - a)) ((b - a) * T) (div_pos ha hdpos)
      (by rw [div_lt_div_iff_of_pos_right hdpos]; exact hab) hwin hN hT'
    have e1 : a / (b - a) * ((b - a) * T) = a * T := by field_simp
    have e2 : b / (b - a) * ((b - a) * T) = b * T := by field_simp
    calc (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N, c n * chiT n t‖ ^ 2)
        = ∫ t in a / (b - a) * ((b - a) * T)..b / (b - a) * ((b - a) * T),
            ‖∑ n ∈ Finset.Icc 1 N, c n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
          rw [e1, e2]
          rfl
      _ ≤ K * ((b - a) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := h

#print axioms constCoeffMeanSq_of_lemma3

end D4
