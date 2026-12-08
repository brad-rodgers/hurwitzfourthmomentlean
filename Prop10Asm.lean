import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 10: the assembly of the ε-argument

The paper's proof of Proposition 10 (Heap–Rodgers–Sahay, §4) is

1. from (9) at `N = δT`:  `B = χ(1/2+it)² B′ + O_ε((δT)^{-1/2+ε})`;
2. `B′` (cutoff `M(t) = (t/2π)²/(δT)`) is `L²`-close to `B″` (cutoff `δT`), by Lemma 4 plus
   Lemma 8 with its explicit error (equation (13));
3. `(1/T)∫|B″|² = (1+o(1))(log T)²` (equation (14)), by the mean value theorem plus Lemma 8;
4. Minkowski combines 1–3.

This file proves step 4 **completely**, taking 1–3 as hypotheses, in the form the paper's
Lemmas 2/3/4/8 deliver them.  The mathematics is an `ε`-argument plus the pointwise inequality
`|‖u‖² − ‖w‖²| ≤ s‖w‖² + (1+1/s)‖u−w‖²`.

## A defect in the repository, found while writing this

The repository's `DualDP` (`Assumed.lean`) uses the exponent `1 − (1/2+it) = 1/2 − it`, i.e. term
amplitude `n^{+1/2}`.  The paper's `B′` (proof of Proposition 10) is
`∑ e(−α(j₁+j₂)) (j₁j₂)^{−1/2+it} Φ̃(j₁j₂/M)`, i.e. amplitude `n^{−1/2}`.  The two differ by a factor
`n` termwise, so no constant absorbs the difference and **`Theorem5` as stated in `Assumed.lean` is
false**.  The corrected polynomial is `Bdual` below.  Numerically (mpmath, `α = √2−1`, `N = M =
t/(2π)`, 30 digits) the residual `|ζ² − DP − χ²·Dual|` is `0.29` at `t = 100` with the corrected
power and `12.36` with the repository's — larger than the terms themselves.

With the corrected power the diagonal really is the mean square: for fixed `M` and `T = 5000 ≫ M`,
`(1/T)∫_T^{2T}‖B′‖²` equals `∑_n |c(n)|²Φ̃(n/M)²/n` to within `0.2%`, and that sum is `≈ (log M)²`,
which is why `Lemma8Hyp` is the right main term (as R7 says).
-/

namespace D4

/-! ## 1. The corrected dual polynomial -/

/-- One summand of the dual polynomial: `e(−α(j₁+j₂)) (j₁j₂)^{−1/2+it} Φ̃(j₁j₂/M)`. -/
noncomputable def bterm (α M t : ℝ) (j₁ j₂ : ℕ) : ℂ :=
  eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
    ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I) *
    (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)

/-- The second term of the approximate functional equation for `ζ²`, i.e. the paper's `B′` without
its `χ`-factor: `∑_{j₁,j₂≥1} e(−α(j₁+j₂)) (j₁j₂)^{−1/2+it} Φ̃(j₁j₂/M)`.

The index bound `⌊2M⌋` is the natural one: `Φ̃(n/M) = 0` for `n ≥ 2M`, so enlarging the range of
`j₁, j₂` changes nothing.  (This is used below: `DualPol` uses the larger fixed bound `Kb T`.) -/
noncomputable def Bdual (α M t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, bterm α M t j₁ j₂

/-- The cutoff `M(t) = (t/2π)²/(δT)` of the paper. -/
noncomputable def Mfun (T t : ℝ) : ℝ := (t / (2 * Real.pi)) ^ 2 / cutN T

/-- An index bound that dominates `⌊2M(t)⌋` on `t ∈ [T,2T]`.  Used so that `B′` is a finite sum with
a `t`-independent index set; the extra terms vanish since `Φ̃(n/M(t)) = 0` for `n ≥ 2M(t)`. -/
noncomputable def Kb (T : ℝ) : ℕ := ⌊2 * Mfun T (2 * T)⌋₊

/-- `B′`: the dual polynomial at the `t`-dependent cutoff `M(t)`. -/
noncomputable def DualPol (α T t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 (Kb T), ∑ j₂ ∈ Finset.Icc 1 (Kb T), bterm α (Mfun T t) t j₁ j₂

/-- `B″`: the dual polynomial at the fixed cutoff `δT`. -/
noncomputable def DualPolShort (α T t : ℝ) : ℂ := Bdual α (cutN T) t

/-- `χ(1/2+it)²B′`, the object that (9) compares `B` with. -/
noncomputable def Bprime (α T t : ℝ) : ℂ :=
  chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t

lemma Mfun_pos {T t : ℝ} (hT : 1 < T) (ht : 0 < t) : 0 < Mfun T t := by
  unfold Mfun
  have h1 : (0 : ℝ) < cutN T := cutN_pos hT
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h3 : (0 : ℝ) < t / (2 * Real.pi) := by positivity
  positivity

lemma continuousAt_Mfun {T : ℝ} (t : ℝ) :
    ContinuousAt (fun u : ℝ => Mfun T u) t :=
  ((by fun_prop : Continuous fun u : ℝ => (u / (2 * Real.pi)) ^ 2).continuousAt).div_const _

/-! ### 1.1 Continuity -/

lemma p10a_continuous_cpow_dual (z : ℝ) (hz : 0 < z) :
    Continuous fun t : ℝ => (z : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I) := by
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz
  simp only [Complex.cpow_def_of_ne_zero hz0]
  exact Complex.continuous_exp.comp (by fun_prop)

lemma p10a_continuousAt_PhiTilde {x : ℝ} (hx : 0 < x) : ContinuousAt PhiTilde x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h : ContinuousAt (fun y : ℝ => Phi (y⁻¹)) x :=
    contDiff_Phi.continuous.continuousAt.comp (continuousAt_inv₀ hx0)
  unfold PhiTilde
  exact continuousAt_const.sub h

lemma continuousOn_PhiTilde_Ioi : ContinuousOn PhiTilde (Set.Ioi 0) := fun x hx =>
  (p10a_continuousAt_PhiTilde hx).continuousWithinAt

/-- `χ(1/2+it)` is continuous in `t`. -/
lemma continuous_chi_crit : Continuous fun t : ℝ => chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hs : Continuous fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have h1 : ContinuousAt
      (fun t : ℝ => (2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t₀ :=
    hs.continuousAt.const_cpow (Or.inl (by norm_num))
  have h2 : ContinuousAt
      (fun t : ℝ => (Real.pi : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) t₀ := by
    refine (hs.sub continuous_const).continuousAt.const_cpow (Or.inl ?_)
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      simpa using Real.pi_ne_zero
    exact hpi
  have h3 : ContinuousAt
      (fun t : ℝ => Complex.sin (Real.pi * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)) t₀ :=
    Complex.continuous_sin.continuousAt.comp (by fun_prop)
  have h4 : ContinuousAt
      (fun t : ℝ => Complex.Gamma (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) t₀ := by
    have harg : Continuous fun t : ℝ => 1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    refine ContinuousAt.comp ?_ harg.continuousAt
    refine (Complex.differentiableAt_Gamma _ ?_).continuousAt
    intro m hm
    have hre : Complex.re (1 - ((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) = 1 / 2 := by
      norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re]
    have hre2 : Complex.re (-(↑m : ℂ)) = -(m : ℝ) := by simp
    rw [hm, hre2] at hre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  unfold chi
  exact ((h1.mul h2).mul h3).mul h4

/-- A finite sum of `ContinuousOn` functions. -/
lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {u : Set ℝ}
    (h : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun t : ℝ => ∑ i ∈ s, f i t) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const (c := (0 : ℂ)) (s := u)
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `bterm` is continuous in `t` on `(0,∞)`. -/
lemma continuousOn_bterm {α T : ℝ} (hT : 1 < T) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    ContinuousOn (fun t : ℝ => bterm α (Mfun T t) t j₁ j₂) (Set.Ioi 0) := by
  have hj₁' : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hj₁
  have hj₂' : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hj₂
  have hz : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := mul_pos hj₁' hj₂'
  have hw : ContinuousOn
      (fun t : ℝ => (((j₁ : ℝ) * (j₂ : ℝ) : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I))
      (Set.Ioi 0) := (p10a_continuous_cpow_dual _ hz).continuousOn
  have harg : ContinuousOn (fun t : ℝ => (j₁ : ℝ) * (j₂ : ℝ) / Mfun T t) (Set.Ioi 0) := by
    intro t ht
    have hM : 0 < Mfun T t := Mfun_pos hT ht
    exact (ContinuousAt.div continuousAt_const (continuousAt_Mfun t)
      (ne_of_gt hM)).continuousWithinAt
  have hmap : Set.MapsTo (fun t : ℝ => (j₁ : ℝ) * (j₂ : ℝ) / Mfun T t) (Set.Ioi 0) (Set.Ioi 0) :=
    fun t ht => div_pos hz (Mfun_pos hT ht)
  have hu : ContinuousOn (fun t : ℝ => (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / Mfun T t) : ℂ))
      (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_PhiTilde_Ioi.comp harg hmap)
  exact (continuousOn_const.mul hw).mul hu

lemma continuousOn_DualPol {α T : ℝ} (hT : 1 < T) :
    ContinuousOn (fun t : ℝ => DualPol α T t) (Set.Ioi 0) := by
  unfold DualPol
  refine continuousOn_finset_sum _ fun j₁ hj₁ => continuousOn_finset_sum _ fun j₂ hj₂ => ?_
  exact continuousOn_bterm hT (Finset.mem_Icc.1 hj₁).1 (Finset.mem_Icc.1 hj₂).1

lemma continuousOn_Bprime {α T : ℝ} (hT : 1 < T) :
    ContinuousOn (fun t : ℝ => Bprime α T t) (Set.Ioi 0) :=
  (continuous_chi_crit.pow 2).continuousOn.mul (continuousOn_DualPol hT)

/-- `B″` is continuous for every `T` (its coefficients do not depend on `t`). -/
lemma continuous_DualPolShort {α T : ℝ} : Continuous fun t : ℝ => DualPolShort α T t := by
  unfold DualPolShort Bdual
  refine continuous_finset_sum _ fun j₁ hj₁ => continuous_finset_sum _ fun j₂ hj₂ => ?_
  have hj₁' : 1 ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
  have hj₂' : 1 ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
  have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hj₁'
  have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hj₂'
  have hz : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := mul_pos h1 h2
  exact (continuous_const.mul (p10a_continuous_cpow_dual _ hz)).mul continuous_const

lemma intervalIntegrable_of_continuousOn_Ioi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (h : ContinuousOn f (Set.Ioi 0)) :
    IntervalIntegrable f volume T (2 * T) := by
  refine h.mono ?_ |>.intervalIntegrable
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact lt_of_lt_of_le hT hx.1

/-! ## 2. Pointwise and integral comparison lemmas -/

/-- `|‖u‖² − ‖w‖²| ≤ s‖w‖² + (1+1/s)‖u−w‖²` for `s > 0` (Young's inequality). -/
lemma abs_norm_sq_sub_norm_sq_le {u w : ℂ} {s : ℝ} (hs : 0 < s) :
    |‖u‖ ^ 2 - ‖w‖ ^ 2| ≤ s * ‖w‖ ^ 2 + (1 + 1 / s) * ‖u - w‖ ^ 2 := by
  have hd0 : (0 : ℝ) ≤ ‖u - w‖ := norm_nonneg _
  have habs : |‖u‖ - ‖w‖| ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
  have htri : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := by
    have h := norm_add_le w (u - w)
    simpa using h
  have hsum : |‖u‖ + ‖w‖| ≤ 2 * ‖w‖ + ‖u - w‖ := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hfac : ‖u‖ ^ 2 - ‖w‖ ^ 2 = (‖u‖ - ‖w‖) * (‖u‖ + ‖w‖) := by ring
  have h5 : |‖u‖ ^ 2 - ‖w‖ ^ 2| ≤ ‖u - w‖ * (2 * ‖w‖ + ‖u - w‖) := by
    rw [hfac, abs_mul]
    exact mul_le_mul habs hsum (abs_nonneg _) hd0
  have h6 : 2 * ‖u - w‖ * ‖w‖ ≤ s * ‖w‖ ^ 2 + (1 / s) * ‖u - w‖ ^ 2 := by
    have hsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
    have hy : 2 * (Real.sqrt s * ‖w‖) * (‖u - w‖ / Real.sqrt s)
        ≤ (Real.sqrt s * ‖w‖) ^ 2 + (‖u - w‖ / Real.sqrt s) ^ 2 := two_mul_le_add_sq _ _
    rw [mul_pow, hsq, div_pow, hsq] at hy
    have he : 2 * (Real.sqrt s * ‖w‖) * (‖u - w‖ / Real.sqrt s) = 2 * ‖w‖ * ‖u - w‖ := by
      field_simp
    rw [he] at hy
    have hinv : ‖u - w‖ ^ 2 / s = (1 / s) * ‖u - w‖ ^ 2 := by ring
    rw [hinv] at hy
    linarith [hy]
  have hexp : ‖u - w‖ * (2 * ‖w‖ + ‖u - w‖)
      = 2 * ‖u - w‖ * ‖w‖ + ‖u - w‖ ^ 2 := by ring
  linarith [h5, h6, hexp]

/-- The integrated, normalised form of `abs_norm_sq_sub_norm_sq_le`. -/
lemma abs_normalized_norm_sq_sub_le {u w : ℝ → ℂ} {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (hu : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume T (2 * T))
    (hw : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume T (2 * T))
    (hd : IntervalIntegrable (fun t => ‖u t - w t‖ ^ 2) volume T (2 * T)) :
    |(1 / T) * (∫ t in T..(2 * T), ‖u t‖ ^ 2) - (1 / T) * (∫ t in T..(2 * T), ‖w t‖ ^ 2)|
      ≤ s * ((1 / T) * (∫ t in T..(2 * T), ‖w t‖ ^ 2))
        + (1 + 1 / s) * ((1 / T) * (∫ t in T..(2 * T), ‖u t - w t‖ ^ 2)) := by
  have hle : T ≤ 2 * T := by linarith
  have hpt : ∀ t ∈ Set.Icc T (2 * T), |‖u t‖ ^ 2 - ‖w t‖ ^ 2|
      ≤ s * ‖w t‖ ^ 2 + (1 + 1 / s) * ‖u t - w t‖ ^ 2 := fun t _ =>
    abs_norm_sq_sub_norm_sq_le hs
  have hmono : IntervalIntegrable
      (fun t => s * ‖w t‖ ^ 2 + (1 + 1 / s) * ‖u t - w t‖ ^ 2) volume T (2 * T) :=
    (hw.const_mul s).add (hd.const_mul (1 + 1 / s))
  have hAbs : IntervalIntegrable (fun t => |‖u t‖ ^ 2 - ‖w t‖ ^ 2|) volume T (2 * T) :=
    (hu.sub hw).abs
  have hmain : |(∫ t in T..(2 * T), ‖u t‖ ^ 2) - (∫ t in T..(2 * T), ‖w t‖ ^ 2)|
      ≤ s * (∫ t in T..(2 * T), ‖w t‖ ^ 2)
        + (1 + 1 / s) * (∫ t in T..(2 * T), ‖u t - w t‖ ^ 2) := by
    calc |(∫ t in T..(2 * T), ‖u t‖ ^ 2) - (∫ t in T..(2 * T), ‖w t‖ ^ 2)|
        = |∫ t in T..(2 * T), (‖u t‖ ^ 2 - ‖w t‖ ^ 2)| := by
          rw [intervalIntegral.integral_sub hu hw]
      _ ≤ ∫ t in T..(2 * T), |‖u t‖ ^ 2 - ‖w t‖ ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ t in T..(2 * T), (s * ‖w t‖ ^ 2 + (1 + 1 / s) * ‖u t - w t‖ ^ 2) :=
          integral_mono_on hle hAbs hmono hpt
      _ = s * (∫ t in T..(2 * T), ‖w t‖ ^ 2)
            + (1 + 1 / s) * (∫ t in T..(2 * T), ‖u t - w t‖ ^ 2) := by
          rw [intervalIntegral.integral_add (hw.const_mul s) (hd.const_mul (1 + 1 / s)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hTinv : (0 : ℝ) < 1 / T := by positivity
  have hstep : |(1 / T) * (∫ t in T..(2 * T), ‖u t‖ ^ 2)
        - (1 / T) * (∫ t in T..(2 * T), ‖w t‖ ^ 2)|
      = (1 / T) * |(∫ t in T..(2 * T), ‖u t‖ ^ 2) - (∫ t in T..(2 * T), ‖w t‖ ^ 2)| := by
    rw [← mul_sub, abs_mul, abs_of_pos hTinv]
  rw [hstep]
  have h2 := mul_le_mul_of_nonneg_left hmain (le_of_lt hTinv)
  calc (1 / T) * |(∫ t in T..(2 * T), ‖u t‖ ^ 2) - (∫ t in T..(2 * T), ‖w t‖ ^ 2)|
      ≤ (1 / T) * (s * (∫ t in T..(2 * T), ‖w t‖ ^ 2)
          + (1 + 1 / s) * (∫ t in T..(2 * T), ‖u t - w t‖ ^ 2)) := h2
    _ = s * ((1 / T) * (∫ t in T..(2 * T), ‖w t‖ ^ 2))
          + (1 + 1 / s) * ((1 / T) * (∫ t in T..(2 * T), ‖u t - w t‖ ^ 2)) := by ring

/-! ## 3. The three analytic inputs -/

/-- (9) with `N = δT`, in `L²` form. -/
def NineStepL2 (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (1 / T) * (∫ t in T..(2 * T),
        ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      ≤ ε * (Real.log T) ^ 2

/-- (13): `B′` and `B″` are close in `L²`.  This is what Lemma 4 + Lemma 8 give. -/
def CutoffCompare (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
      ≤ ε * (Real.log T) ^ 2

/-- (14): the mean square of `B″`.  This is what the mean value theorem + Lemma 8 give. -/
def ShortMeanSq (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - (Real.log T) ^ 2|
      ≤ ε * (Real.log T) ^ 2

/-! ## 4. The assembly -/

/-- The pure-real heart of the argument. -/
lemma final_arith {P Pd Ps Pc Pe L s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hPs : |Ps - L| ≤ s ^ 2 * L) (hPc : Pc ≤ s ^ 2 * L) (hPe : Pe ≤ s ^ 2 * L)
    (hPdPs : |Pd - Ps| ≤ s * Ps + (1 + 1 / s) * Pc)
    (hPPd : |P - Pd| ≤ s * Pd + (1 + 1 / s) * Pe)
    (hL : 0 ≤ L) :
    |P - L| ≤ 13 * s * L := by
  have hcoef : (1 + 1 / s) * (s ^ 2 * L) = (s ^ 2 + s) * L := by
    field_simp
  have hPs_le : Ps ≤ (1 + s ^ 2) * L := by
    have h := (abs_le.1 hPs).2
    nlinarith
  -- step 1: `|Pd - L|`
  have hA : |Pd - Ps| ≤ (2 * s + s ^ 2 + s ^ 3) * L := by
    have h1 : (1 + 1 / s) * Pc ≤ (1 + 1 / s) * (s ^ 2 * L) :=
      mul_le_mul_of_nonneg_left hPc (by positivity)
    rw [hcoef] at h1
    have h2 : s * Ps ≤ s * ((1 + s ^ 2) * L) := mul_le_mul_of_nonneg_left hPs_le (le_of_lt hs)
    have h3 : s * ((1 + s ^ 2) * L) = (s + s ^ 3) * L := by ring
    rw [h3] at h2
    nlinarith [hPdPs, h1, h2]
  have hAa : |Pd - L| ≤ |Pd - Ps| + |Ps - L| := by
    have := abs_add_le (Pd - Ps) (Ps - L)
    have he : Pd - Ps + (Ps - L) = Pd - L := by ring
    rwa [he] at this
  have hB : |Pd - L| ≤ (2 * s + 2 * s ^ 2 + s ^ 3) * L := by
    have h4 := (abs_le.1 hPs).2
    nlinarith [hAa, hA]
  have hPdu : Pd ≤ (1 + 2 * s + 2 * s ^ 2 + s ^ 3) * L := by
    have h5 := (abs_le.1 hB).2
    nlinarith
  -- step 2: `|P - L|`
  have hC : (1 + 1 / s) * Pe ≤ (s ^ 2 + s) * L := by
    have h1 : (1 + 1 / s) * Pe ≤ (1 + 1 / s) * (s ^ 2 * L) :=
      mul_le_mul_of_nonneg_left hPe (by positivity)
    rwa [hcoef] at h1
  have hD : s * Pd ≤ (s + 2 * s ^ 2 + 2 * s ^ 3 + s ^ 4) * L := by
    have h := mul_le_mul_of_nonneg_left hPdu (le_of_lt hs)
    have he : s * ((1 + 2 * s + 2 * s ^ 2 + s ^ 3) * L)
        = (s + 2 * s ^ 2 + 2 * s ^ 3 + s ^ 4) * L := by ring
    rwa [he] at h
  have hF : |P - Pd| ≤ (2 * s + 3 * s ^ 2 + 2 * s ^ 3 + s ^ 4) * L := by
    nlinarith [hPPd, hD, hC]
  have hG : |P - L| ≤ |P - Pd| + |Pd - L| := by
    have := abs_add_le (P - Pd) (Pd - L)
    have he : P - Pd + (Pd - L) = P - L := by ring
    rwa [he] at this
  have h1 : s ^ 2 ≤ s := by nlinarith
  have h2 : s ^ 3 ≤ s := by nlinarith
  have h3 : s ^ 4 ≤ s := by nlinarith
  nlinarith [hG, hF, hB, h1, h2, h3]

/-- **Proposition 10, from the three analytic inputs.**

`hchi` is the standard identity `‖χ(1/2+it)‖ = 1`; it is used only to replace `‖χ²B′‖` by `‖B′‖`. -/
theorem prop10_of_components {α : ℝ} (hα : 0 < α)
    (hchi : ∀ t : ℝ, ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1)
    (h9 : NineStepL2 α) (hcut : CutoffCompare α) (hs8 : ShortMeanSq α) :
    Prop10 α := by
  intro ε hε
  set ε' : ℝ := min ε (1 / 2) with hε'def
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
  set s : ℝ := ε' / 20 with hsdef
  have hspos : 0 < s := by rw [hsdef]; positivity
  have hs1 : s ≤ 1 := by rw [hsdef]; linarith
  have hslt : 13 * s ≤ ε' := by rw [hsdef]; linarith
  have hslt' : 13 * s ≤ ε := le_trans hslt hε'le
  have hs2pos : 0 < s ^ 2 := by positivity
  obtain ⟨T₁, hT₁⟩ := hs8 (s ^ 2) hs2pos
  obtain ⟨T₂, hT₂⟩ := hcut (s ^ 2) hs2pos
  obtain ⟨T₃, hT₃⟩ := h9 (s ^ 2) hs2pos
  refine ⟨max (max T₁ T₂) (max T₃ 2), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (2 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hTpos : 0 < T := by linarith
  have hT1' : (1 : ℝ) < T := by linarith
  set L : ℝ := (Real.log T) ^ 2 with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  -- integrability of the quadratic functions
  have hIB : IntervalIntegrable (fun t : ℝ => ‖B α T t‖ ^ 2) volume T (2 * T) :=
    intervalIntegrable_of_continuousOn_Ioi hTpos
      (((continuous_B hα T).continuousOn).norm.pow 2)
  have hId : IntervalIntegrable (fun t : ℝ => ‖DualPol α T t‖ ^ 2) volume T (2 * T) :=
    intervalIntegrable_of_continuousOn_Ioi hTpos
      ((continuousOn_DualPol hT1').norm.pow 2)
  have hIs : IntervalIntegrable (fun t : ℝ => ‖DualPolShort α T t‖ ^ 2) volume T (2 * T) :=
    intervalIntegrable_of_continuousOn_Ioi hTpos
      (((continuous_DualPolShort (T := T)).continuousOn).norm.pow 2)
  have hIc : IntervalIntegrable
      (fun t : ℝ => ‖DualPol α T t - DualPolShort α T t‖ ^ 2) volume T (2 * T) :=
    intervalIntegrable_of_continuousOn_Ioi hTpos
      (((continuousOn_DualPol hT1').sub continuous_DualPolShort.continuousOn).norm.pow 2)
  have hIp : IntervalIntegrable
      (fun t : ℝ => ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      volume T (2 * T) :=
    intervalIntegrable_of_continuousOn_Ioi hTpos
      (((continuous_chi_crit.pow 2).continuousOn.mul (continuousOn_DualPol hT1')).norm.pow 2)
  have hIe : IntervalIntegrable
      (fun t : ℝ => ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      volume T (2 * T) :=
    intervalIntegrable_of_continuousOn_Ioi hTpos
      ((((continuous_B hα T).continuousOn).sub (continuousOn_Bprime hT1')).norm.pow 2)
  -- the three inputs
  have hPs : |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - L| ≤ s ^ 2 * L := by
    have h := hT₁ T hT1
    rw [hLdef]
    exact h
  have hPc : (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
      ≤ s ^ 2 * L := by
    have h := hT₂ T hT2
    rw [hLdef]
    exact h
  have hPe : (1 / T) * (∫ t in T..(2 * T),
      ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      ≤ s ^ 2 * L := by
    have h := hT₃ T hT3
    rw [hLdef]
    exact h
  -- `‖χ²·DualPol‖ = ‖DualPol‖`
  have hnorm : ∀ t : ℝ, ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖
      = ‖DualPol α T t‖ := by
    intro t
    rw [norm_mul, norm_pow, hchi t]
    ring
  -- comparison 1
  have hP1 : |(1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t‖ ^ 2)
      - (1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2)|
      ≤ s * ((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2))
        + (1 + 1 / s) * ((1 / T) * (∫ t in T..(2 * T),
            ‖DualPol α T t - DualPolShort α T t‖ ^ 2)) :=
    abs_normalized_norm_sq_sub_le hTpos hspos hId hIs hIc
  -- comparison 2
  have hcongr : (∫ t in T..(2 * T),
        ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      = ∫ t in T..(2 * T), ‖DualPol α T t‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hnorm t]
  have hP2 := abs_normalized_norm_sq_sub_le (u := fun t => B α T t)
    (w := fun t => chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t) hTpos hspos
    hIB hIp hIe
  rw [hcongr] at hP2
  -- assemble
  have hmain := final_arith
    (P := (1 / T) * IB α T)
    (Pd := (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t‖ ^ 2))
    (Ps := (1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2))
    (Pc := (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2))
    (Pe := (1 / T) * (∫ t in T..(2 * T),
      ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2))
    (L := L) (s := s) hspos hs1 hPs hPc hPe hP1 hP2 hL0
  have hfin : |(1 / T) * IB α T - (Real.log T) ^ 2| ≤ 13 * s * L := by
    rw [hLdef]
    exact hmain
  calc |(1 / T) * IB α T - (Real.log T) ^ 2| ≤ 13 * s * L := hfin
    _ = (13 * s) * (Real.log T) ^ 2 := by rw [hLdef]
    _ ≤ ε * (Real.log T) ^ 2 := by
        have hpos : (0 : ℝ) ≤ (Real.log T) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right hslt' hpos

#print axioms D4.prop10_of_components

/-! ## 5. From the pointwise (9) to its `L²` form

The paper's (9) at `N = δT` reads `‖B − χ(1/2+it)²B′‖ ≤ C_ε (δT)^{-1/2} t^ε` (its displayed
`T^{-1/2+ε}` is wrong by `δ^{-1/2}`).  Squaring and integrating gives
`(1/T)∫‖e‖² ≤ C²δ^{-1}T^{2ε-1} = o((log T)²)` — the `δ^{-1} = (log T)^{1/4}` is harmless.
-/

section NineStep

/-- (9) with `N = δT`, pointwise on `[T,2T]`, with the paper's error exponent. -/
def NineStep (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ t ∈ Set.Icc T (2 * T),
      ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖
        ≤ C * (delta T * T) ^ (-(1 / 2 : ℝ)) * t ^ ε

/-- `δ_T⁻¹ = (log T)^{1/4}`. -/
lemma inv_delta {T : ℝ} (hT : 1 < T) : (delta T)⁻¹ = (Real.log T) ^ (1 / 4 : ℝ) := by
  have hx : (0 : ℝ) < Real.log T := Real.log_pos hT
  have h := Real.rpow_neg (le_of_lt hx) (1 / 4 : ℝ)
  have h' : delta T = ((Real.log T) ^ (1 / 4 : ℝ))⁻¹ := h
  rw [h', inv_inv]

/-- (9) implies its `L²` form `NineStepL2`. -/
theorem nineStepL2_of_pointwise {α : ℝ} (hα : 0 < α) (h9 : NineStep α) :
    NineStepL2 α := by
  intro ε hε
  obtain ⟨C, hCpos, T₀, hT₀⟩ := h9 (1 / 4) (by norm_num)
  have hev := eventually_log_rpow_le_const (a := -(7 / 4 : ℝ)) (by norm_num)
    (c := ε / C ^ 2) (by positivity)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max T₀ T₁) 4, fun T hT => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT4 : (4 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hTgt : (1 : ℝ) < T := by linarith
  have hδpos : (0 : ℝ) < delta T := delta_pos hTgt
  have hlog : (0 : ℝ) < Real.log T := Real.log_pos hTgt
  have hmr : (delta T * T) ^ (-(1 / 2) : ℝ) = (delta T) ^ (-(1 / 2) : ℝ) * T ^ (-(1 / 2) : ℝ) :=
    Real.mul_rpow (le_of_lt hδpos) (le_of_lt hTpos)
  have hTinvtot : T ^ (-(1 / 2) : ℝ) * T ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hTpos]
    norm_num
  -- pointwise bound: `‖e t‖ ≤ C (δT)^{-1/2} t^{1/4} ≤ C δ^{-1/2}`
  have hpt : ∀ t ∈ Set.Icc T (2 * T),
      ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖
        ≤ C * (delta T) ^ (-(1 / 2) : ℝ) := by
    intro t ht
    have ht1 : T ≤ t := ht.1
    have ht2 : t ≤ 2 * T := ht.2
    have htpos : (0 : ℝ) < t := by linarith
    have h1 := hT₀ T hT0 t ht
    have hTsq : 2 * T ≤ T ^ 2 := by nlinarith
    have htT2 : t ≤ T ^ 2 := le_trans ht2 hTsq
    have ht14 : t ^ (1 / 4 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      have ha : t ^ (1 / 4 : ℝ) ≤ (T ^ 2 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt htpos) htT2 (by norm_num)
      have hb : (T ^ 2 : ℝ) ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
        have e1 : (T ^ 2 : ℝ) = T ^ (2 : ℝ) := (Real.rpow_natCast T 2).symm
        have e2 : ((T : ℝ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) = T ^ ((2 : ℝ) * (1 / 4 : ℝ)) :=
          (Real.rpow_mul (le_of_lt hTpos) 2 (1 / 4)).symm
        have e3 : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
        rw [e1, e2, e3]
      linarith [ha, hb]
    have hkey : (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ (1 / 4 : ℝ)
        ≤ (delta T) ^ (-(1 / 2) : ℝ) := by
      rw [hmr]
      have hnn : (0 : ℝ) ≤ (delta T) ^ (-(1 / 2) : ℝ) * T ^ (-(1 / 2) : ℝ) := by positivity
      calc (delta T) ^ (-(1 / 2) : ℝ) * T ^ (-(1 / 2) : ℝ) * t ^ (1 / 4 : ℝ)
          ≤ (delta T) ^ (-(1 / 2) : ℝ) * T ^ (-(1 / 2) : ℝ) * T ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left ht14 hnn
        _ = (delta T) ^ (-(1 / 2) : ℝ) := by
            rw [mul_assoc, hTinvtot, mul_one]
    calc ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖
        ≤ C * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ (1 / 4 : ℝ) := h1
      _ = C * ((delta T * T) ^ (-(1 / 2) : ℝ) * t ^ (1 / 4 : ℝ)) := by ring
      _ ≤ C * (delta T) ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left hkey (le_of_lt hCpos)
  -- integrate
  have hle : T ≤ 2 * T := by linarith
  have hIe : IntervalIntegrable
      (fun t : ℝ => ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      volume T (2 * T) :=
    intervalIntegrable_of_continuousOn_Ioi hTpos
      ((((continuous_B hα T).continuousOn).sub (continuousOn_Bprime hTgt)).norm.pow 2)
  have hConst : IntervalIntegrable
      (fun _ : ℝ => (C * (delta T) ^ (-(1 / 2) : ℝ)) ^ 2) volume T (2 * T) :=
    continuous_const.intervalIntegrable _ _
  have hmono : (∫ t in T..(2 * T),
        ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      ≤ ∫ t in T..(2 * T), (C * (delta T) ^ (-(1 / 2) : ℝ)) ^ 2 := by
    refine integral_mono_on hle hIe hConst fun t ht => ?_
    have h0 : (0 : ℝ) ≤ C * (delta T) ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith [norm_nonneg (B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
      DualPol α T t), hpt t ht]
  have hval : (∫ t in T..(2 * T), (C * (delta T) ^ (-(1 / 2) : ℝ)) ^ 2)
      = T * (C * (delta T) ^ (-(1 / 2) : ℝ)) ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hK2 : (C * (delta T) ^ (-(1 / 2) : ℝ)) ^ 2 = C ^ 2 * (delta T)⁻¹ := by
    have h1 : ((delta T) ^ (-(1 / 2) : ℝ)) ^ 2 = (delta T)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδpos)]
      have e : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [e, Real.rpow_neg_one]
    rw [mul_pow, h1]
  -- the arithmetic: `C² δ^{-1} = C² (log T)^{1/4} ≤ ε (log T)²`
  have harbig : C ^ 2 * (delta T)⁻¹ ≤ ε * (Real.log T) ^ 2 := by
    rw [inv_delta hTgt]
    have h1 : C ^ 2 * (Real.log T) ^ (-(7 / 4 : ℝ)) ≤ ε := by
      have h := mul_le_mul_of_nonneg_left (hT₁ T hT1) (by positivity : (0 : ℝ) ≤ C ^ 2)
      have hc : C ^ 2 ≠ 0 := by positivity
      calc C ^ 2 * (Real.log T) ^ (-(7 / 4 : ℝ)) ≤ C ^ 2 * (ε / C ^ 2) := h
        _ = ε := by field_simp
    have h4 : (Real.log T) ^ (-(7 / 4 : ℝ)) * (Real.log T) ^ (7 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hlog]
      norm_num
    have h2 : C ^ 2 * (Real.log T) ^ (-(7 / 4 : ℝ)) * (Real.log T) ^ (7 / 4 : ℝ)
        ≤ ε * (Real.log T) ^ (7 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hlog) _)
    have h5 : C ^ 2 ≤ ε * (Real.log T) ^ (7 / 4 : ℝ) := by
      rw [mul_assoc, h4, mul_one] at h2
      exact h2
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (le_of_lt hlog) (1 / 4 : ℝ))
    calc C ^ 2 * (Real.log T) ^ (1 / 4 : ℝ)
        ≤ (ε * (Real.log T) ^ (7 / 4 : ℝ)) * (Real.log T) ^ (1 / 4 : ℝ) := h6
      _ = ε * (Real.log T) ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add hlog]
          norm_num
  have hmain : (1 / T) * (∫ t in T..(2 * T),
        ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
      ≤ ε * (Real.log T) ^ 2 := by
    have hstep := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / T)
    rw [hval, hK2] at hstep
    have hcalc : (1 / T) * (T * (C ^ 2 * (delta T)⁻¹)) = C ^ 2 * (delta T)⁻¹ := by
      field_simp
    calc (1 / T) * (∫ t in T..(2 * T),
          ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t‖ ^ 2)
        ≤ (1 / T) * (T * (C ^ 2 * (delta T)⁻¹)) := hstep
      _ = C ^ 2 * (delta T)⁻¹ := hcalc
      _ ≤ ε * (Real.log T) ^ 2 := harbig
  exact hmain

/-- **Proposition 10 from the paper's pointwise (9) and the two mean-square estimates.** -/
theorem prop10_of_pointwise {α : ℝ} (hα : 0 < α)
    (hchi : ∀ t : ℝ, ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1)
    (h9 : NineStep α) (hcut : CutoffCompare α) (hs8 : ShortMeanSq α) :
    Prop10 α :=
  prop10_of_components hα hchi (nineStepL2_of_pointwise hα h9) hcut hs8

end NineStep

/-! ## 6. The explicit form of Lemma 8 implies the `∀ε∃U₀` form

The task's `hs8` asks for `|lem8Sum α U − (log U)²| ≤ C(1 + log U)` with a fixed `C` (this is what a
*fixed* `δ = (log T)^{-1/4}` needs).  Here we check that it implies the repository's
`Lemma8Hyp`, so it is a strengthening and not a different statement. -/

/-- The explicit-error form of Lemma 8 implies the `∀ε∃U₀` form `Lemma8Hyp`. -/
theorem lemma8Hyp_of_explicit {α : ℝ}
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    Lemma8Hyp α := by
  intro ε hε
  obtain ⟨C, hC, hCU⟩ := hs8
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.1
    (eventually_one_add_log_le (c := ε / C) (by positivity))
  refine ⟨max U₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun U hU => ?_⟩
  have h1 : Real.log U ^ 2 * (ε / C) = ε * Real.log U ^ 2 / C := by ring
  have h2 : 1 + Real.log U ≤ (ε / C) * Real.log U ^ 2 := hU₁ U (le_trans (le_max_left _ _) hU)
  have h3 : C * (1 + Real.log U) ≤ ε * Real.log U ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hC)
    calc C * (1 + Real.log U) ≤ C * ((ε / C) * Real.log U ^ 2) := this
      _ = ε * Real.log U ^ 2 := by field_simp
  exact (hCU U (le_trans (le_max_right _ _) hU)).trans h3

#print axioms D4.nineStepL2_of_pointwise
#print axioms D4.prop10_of_pointwise
#print axioms D4.lemma8Hyp_of_explicit


/-! ## 7. `‖χ(1/2+it)‖ = 1`

The standard identity: on the critical line `|χ| = 1`.  Mathlib has the reflection formula for `Γ`
and `Γ(conj z) = conj (Γ z)`, so everything reduces to `|Γ(1/2-it)|² = π/cosh(πt)` and the two
trigonometric values `|sin(π/4 + iπt/2)|² = cosh(πt)/2`, `|sin(π/2+iπt)| = cosh(πt)`.
-/

/-- `‖sin(π/2 + iy)‖ = cosh y`. -/
lemma norm_sin_pi_div_two_add {y : ℝ} :
    ‖Complex.sin ((Real.pi / 2 : ℂ) + (y : ℂ) * Complex.I)‖ = Real.cosh y := by
  have e : Complex.sin ((Real.pi / 2 : ℂ) + (y : ℂ) * Complex.I) = ((Real.cosh y : ℝ) : ℂ) := by
    rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    rw [show Complex.sin ((Real.pi : ℂ) / 2) = 1 from Complex.sin_pi_div_two,
      show Complex.cos ((Real.pi : ℂ) / 2) = 0 from Complex.cos_pi_div_two]
    simp
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos y)]

/-- `‖sin(π/4 + iy)‖² = cosh(2y)/2`. -/
lemma norm_sin_pi_div_four_add {y : ℝ} :
    ‖Complex.sin ((Real.pi / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = Real.cosh (2 * y) / 2 := by
  have hpi4 : ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  have e : Complex.sin ((Real.pi / 4 : ℂ) + (y : ℂ) * Complex.I)
      = ((Real.sin (Real.pi / 4) * Real.cosh y : ℝ) : ℂ)
        + ((Real.cos (Real.pi / 4) * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, hpi4, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    push_cast
    ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0)]
    norm_num
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four, Real.cosh_two_mul]
  nlinarith [h2]

/-- `‖Γ(1/2 − it)‖² = π / cosh(πt)`. -/
lemma norm_Gamma_half_sub (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ^ 2
      = Real.pi / Real.cosh (Real.pi * t) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hs
  have h1s : (1 : ℂ) - s = (1 / 2 : ℂ) - (t : ℂ) * Complex.I := by
    rw [hs]; ring
  have hconj : (starRingEnd ℂ) s = 1 - s := by
    rw [h1s]
    apply Complex.ext <;> simp [hs]
  have hsym : ‖Complex.Gamma (1 - s)‖ = ‖Complex.Gamma s‖ := by
    rw [← hconj, Complex.Gamma_conj, Complex.norm_conj]
  have hprod : Complex.Gamma s * Complex.Gamma (1 - s)
      = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) :=
    Complex.Gamma_mul_Gamma_one_sub s
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * s)‖ = Real.cosh (Real.pi * t) := by
    have e : (Real.pi : ℂ) * s = (Real.pi / 2 : ℂ) + ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      rw [hs]; push_cast; ring
    rw [e]
    exact norm_sin_pi_div_two_add
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_div, hpi, hsin] at hnorm
  rw [hsym] at hnorm
  have hsq : ‖Complex.Gamma s‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
    rw [pow_two]; exact hnorm
  rw [← h1s, hsym]
  exact hsq

/-- **`‖χ(1/2+it)‖ = 1`** on the critical line. -/
theorem norm_chi_crit (t : ℝ) : ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1 := by
  have h2 : ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = 1 := by
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hs
    have hsre : s.re = 1 / 2 := by simp [hs]
    have hsre1 : (s - 1).re = -(1 / 2) := by
      simp [hs]
      norm_num
    have hsin2 : ‖Complex.sin ((Real.pi : ℂ) * s / ((2 : ℕ) : ℂ))‖ ^ 2
        = Real.cosh (Real.pi * t) / 2 := by
      have e : (Real.pi : ℂ) * s / ((2 : ℕ) : ℂ)
          = (Real.pi / 4 : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
        rw [hs]; push_cast; ring
      rw [e, norm_sin_pi_div_four_add]
      rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring]
    have hGs : Complex.Gamma (1 - s) = Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
      rw [hs]; ring_nf
    have hG2 : ‖Complex.Gamma (1 - s)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
      rw [hGs]
      exact norm_Gamma_half_sub t
    have ha2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hb2 : ((Real.pi : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = Real.pi⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      rw [show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have key : ∀ S G : ℝ, S = Real.cosh (Real.pi * t) / 2 →
        G = Real.pi / Real.cosh (Real.pi * t) →
        ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * ((Real.pi : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 * S * G = 1 := by
      intro S G hS hG
      rw [ha2, hb2, hS, hG]
      have hc : Real.cosh (Real.pi * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    change ‖(2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2)
      * Complex.Gamma (1 - s)‖ ^ 2 = 1
    rw [h2c, norm_mul, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) s,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos (s - 1), hsre, hsre1,
      mul_pow, mul_pow, mul_pow]
    exact key _ _ hsin2 hG2
  have hnn : (0 : ℝ) ≤ ‖chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := norm_nonneg _
  nlinarith [h2, hnn]


/-- **Proposition 10 from the paper's pointwise (9) and the two mean-square estimates**, with no
extra hypothesis: `‖χ(1/2+it)‖ = 1` is proved in §7. -/
theorem p10a_prop10 {α : ℝ} (hα : 0 < α)
    (h9 : NineStep α) (hcut : CutoffCompare α) (hs8 : ShortMeanSq α) : Prop10 α :=
  prop10_of_components hα norm_chi_crit (nineStepL2_of_pointwise hα h9) hcut hs8

#print axioms D4.norm_chi_crit
#print axioms D4.p10a_prop10


/-! ## 8. The support of `Φ̃`, and `B″` grouped by `n = j₁j₂` -/

/-- `Φ̃(x) = 0` for `x ≥ 1` (the repository's `PhiTilde_eq_zero` only gives `x ≥ 2`). -/
lemma PhiTilde_eq_zero_of_one_le {x : ℝ} (h : 1 ≤ x) : PhiTilde x = 0 := by
  have hx : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one h
  have hinv : x⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    exact h
  unfold PhiTilde
  rw [Phi_eq_one' hinv]
  ring

/-- `Φ̃(x) = 1` for `0 < x ≤ 1/2`. -/
lemma PhiTilde_eq_one_of_le_half {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 2) : PhiTilde x = 1 := by
  have hinv : 2 ≤ x⁻¹ := by
    have h' : ((1 / 2 : ℝ))⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (by norm_num) hx).2 h
    have h2 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rwa [h2] at h'
  unfold PhiTilde
  rw [Phi_eq_zero hinv]
  ring

/-- **`B″` grouped by the product**: `∑_{j₁,j₂} e(−α(j₁+j₂)) (j₁j₂)^{−1/2+it} Φ̃(j₁j₂/M)
= ∑_{n} c(n) n^{−1/2+it} Φ̃(n/M)`.

Only products `n ≤ ⌊M⌋` contribute (`Φ̃(n/M) = 0` for `n ≥ M`), and for such `n` every factorisation
`n = j₁j₂` has both factors `≤ n ≤ ⌊M⌋ ≤ ⌊2M⌋`. -/
theorem DualPolShort_eq_coefSum {α : ℝ} {T t : ℝ} (hT : 1 < T) :
    DualPolShort α T t =
      ∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        cCoef α n * (((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I))
          * (PhiTilde ((n : ℝ) / cutN T) : ℂ) := by
  set M := cutN T with hM
  have hMpos : 0 < M := by rw [hM]; exact cutN_pos hT
  set K : ℕ := ⌊2 * M⌋₊ with hK
  set N : ℕ := ⌊M⌋₊ with hN
  have hNK : N ≤ K := by
    rw [hN, hK]
    exact Nat.floor_mono (by linarith)
  have hNlt : (N : ℝ) ≤ M := Nat.floor_le (le_of_lt hMpos)
  have hNlt' : M < (N : ℝ) + 1 := Nat.lt_floor_add_one M
  -- step 1: as a sum over pairs
  have h1 : DualPolShort α T t
      = ∑ p ∈ (Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K), bterm α M t p.1 p.2 := by
    rw [DualPolShort, Bdual, Finset.sum_product]
  rw [h1]
  -- step 2: drop the terms whose product exceeds `N`
  have h2 : ∑ p ∈ (Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K), bterm α M t p.1 p.2
      = ∑ p ∈ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun p => p.1 * p.2 ≤ N),
          bterm α M t p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hle : p.1 * p.2 ≤ N
    · simp [hle]
    · have h0 : bterm α M t p.1 p.2 = 0 := by
        have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).1).1
        have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
        have hprod : M < (p.1 : ℝ) * (p.2 : ℝ) := by
          have hlt : N + 1 ≤ p.1 * p.2 := Nat.lt_of_not_le hle
          have hcast : ((N : ℝ) + 1) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
            have : ((N + 1 : ℕ) : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hlt
            push_cast at this
            exact this
          linarith
        have hge : 1 ≤ (p.1 : ℝ) * (p.2 : ℝ) / M := by
          rw [le_div_iff₀ hMpos]
          linarith
        unfold bterm
        rw [PhiTilde_eq_zero_of_one_le hge]
        simp
      rw [if_neg hle, h0]
  rw [h2]
  -- step 3: group by the product
  have hmap : ∀ p ∈ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun p => p.1 * p.2 ≤ N),
      p.1 * p.2 ∈ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hle⟩ := hp
    refine Finset.mem_Icc.2 ⟨?_, hle⟩
    have h1' : 1 ≤ p.1 := (Finset.mem_Icc.1 hp1).1
    have h2' : 1 ≤ p.2 := (Finset.mem_Icc.1 hp2).1
    calc 1 = 1 * 1 := by ring
      _ ≤ p.1 * p.2 := Nat.mul_le_mul h1' h2'
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun n hn => ?_
  -- the fibre at `n` is `n.divisorsAntidiagonal`
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
  have hn0 : n ≠ 0 := by omega
  have hfib : (((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter
      (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨⟨hp1, hp2⟩, hle⟩, hpn⟩
      exact ⟨hpn, hn0⟩
    · rintro ⟨hpn, -⟩
      have hp1 : 1 ≤ p.1 := by
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · rw [h, Nat.zero_mul] at hpn; omega
        · exact h
      have hp2 : 1 ≤ p.2 := by
        rcases Nat.eq_zero_or_pos p.2 with h | h
        · rw [h, Nat.mul_zero] at hpn; omega
        · exact h
      have hp1K : p.1 ≤ K := by
        have h1 : p.1 ≤ p.1 * p.2 := by
          calc p.1 = p.1 * 1 := (mul_one _).symm
            _ ≤ p.1 * p.2 := Nat.mul_le_mul_left p.1 hp2
        exact le_trans (le_trans (by rw [← hpn]; exact h1) hnN) hNK
      have hp2K : p.2 ≤ K := by
        have h1 : p.2 ≤ p.1 * p.2 := by
          calc p.2 = 1 * p.2 := (one_mul _).symm
            _ ≤ p.1 * p.2 := Nat.mul_le_mul_right p.2 hp1
        exact le_trans (le_trans (by rw [← hpn]; exact h1) hnN) hNK
      exact ⟨⟨⟨⟨hp1, hp1K⟩, ⟨hp2, hp2K⟩⟩, by rw [hpn]; exact hnN⟩, hpn⟩
  rw [hfib, Nat.sum_divisorsAntidiagonal]
  -- the remaining factors are constant on the fibre
  have hconst : ∀ d ∈ n.divisors, bterm α M t d (n / d)
      = eFun (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))
        * (((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I)) * (PhiTilde ((n : ℝ) / M) : ℂ) := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.1 hd).1
    have hdn : n / d * d = n := Nat.div_mul_cancel hdvd
    have hcast : ((d : ℝ) * ((n / d : ℕ) : ℝ)) = ((n : ℝ)) := by
      have : (d * (n / d) : ℕ) = n := by rw [mul_comm]; exact hdn
      exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) this
    unfold bterm
    rw [show ((d : ℝ) * ((n / d : ℕ) : ℝ)) = (n : ℝ) from hcast]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

#print axioms D4.DualPolShort_eq_coefSum
#print axioms D4.PhiTilde_eq_zero_of_one_le


/-- `Mfun T ·` is monotone on `t ≥ 0`. -/
lemma Mfun_mono {T : ℝ} (hT : 1 < T) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h : t₁ ≤ t₂) :
    Mfun T t₁ ≤ Mfun T t₂ := by
  unfold Mfun
  have hM : (0 : ℝ) < cutN T := cutN_pos hT
  have h1 : t₁ / (2 * Real.pi) ≤ t₂ / (2 * Real.pi) :=
    div_le_div_of_nonneg_right h (by positivity)
  have h1' : (0 : ℝ) ≤ t₁ / (2 * Real.pi) := by positivity
  have h2 : (t₁ / (2 * Real.pi)) ^ 2 ≤ (t₂ / (2 * Real.pi)) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right h2 (le_of_lt hM)

/-- On `[T,2T]` the enlarged index bound `Kb T` gives the same sum as `Bdual` at `M(t)`: the extra
terms vanish because `Φ̃(x) = 0` for `x ≥ 2`. -/
lemma DualPol_eq_Bdual {α T t : ℝ} (hT : 1 < T) (ht : t ∈ Set.Icc T (2 * T)) :
    DualPol α T t = Bdual α (Mfun T t) t := by
  have htpos : 0 < t := by linarith [ht.1]
  have hMpos : 0 < Mfun T t := Mfun_pos hT htpos
  have hMpos2 : 0 < Mfun T (2 * T) := Mfun_pos hT (by linarith [ht.1])
  have hmono : Mfun T t ≤ Mfun T (2 * T) := Mfun_mono hT (le_of_lt htpos) ht.2
  have hNK : ⌊2 * Mfun T t⌋₊ ≤ Kb T := by
    unfold Kb
    exact Nat.floor_mono (by linarith)
  unfold DualPol Bdual
  have hinner : ∀ j₁ ∈ Finset.Icc 1 (Kb T),
      (∑ j₂ ∈ Finset.Icc 1 (Kb T), bterm α (Mfun T t) t j₁ j₂)
        = ∑ j₂ ∈ Finset.Icc 1 ⌊2 * Mfun T t⌋₊, bterm α (Mfun T t) t j₁ j₂ := by
    intro j₁ hj₁
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hNK) ?_).symm
    intro j₂ hj₂ hjnot
    have hj₂1 : 1 ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
    have hj₂big : ⌊2 * Mfun T t⌋₊ < j₂ := by
      by_contra hcon
      push_neg at hcon
      exact hjnot (Finset.mem_Icc.2 ⟨hj₂1, hcon⟩)
    have hgt : 2 * Mfun T t < (j₂ : ℝ) := by
      have h1 : ((⌊2 * Mfun T t⌋₊ : ℕ) : ℝ) + 1 ≤ (j₂ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hj₂big
      have h2 := Nat.lt_floor_add_one (2 * Mfun T t)
      linarith
    have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
    have h1' : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁1
    have hge : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / Mfun T t := by
      rw [le_div_iff₀ hMpos]
      nlinarith
    simp only [bterm]
    rw [PhiTilde_eq_zero hge]
    simp
  rw [Finset.sum_congr rfl hinner]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hNK) ?_).symm
  intro j₁ hj₁ hjnot
  have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
  have hj₁big : ⌊2 * Mfun T t⌋₊ < j₁ := by
    by_contra hcon
    push_neg at hcon
    exact hjnot (Finset.mem_Icc.2 ⟨hj₁1, hcon⟩)
  have hgt : 2 * Mfun T t < (j₁ : ℝ) := by
    have h1 : ((⌊2 * Mfun T t⌋₊ : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hj₁big
    have h2 := Nat.lt_floor_add_one (2 * Mfun T t)
    linarith
  refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
  have hj₂1 : 1 ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
  have h2' : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj₂1
  have hge : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / Mfun T t := by
    rw [le_div_iff₀ hMpos]
    nlinarith
  simp only [bterm]
  rw [PhiTilde_eq_zero hge]
  simp

/-! ## 9. The corrected approximate functional equation and the final reduction -/

/-- The paper's **Theorem 5** (approximate functional equation for `ζ²` on the critical line) with
the **correct** dual polynomial `Bdual` (amplitude `n^{−1/2+it}`).

This is what `Assumed.lean`'s `Theorem5` should say: the repository's version uses `DualDP`, whose
amplitude is `n^{+1/2}`, and the difference between the two dual sums is of size
`≍ M^{3/2}√(log M)` at `N = M` — far bigger than the claimed error `C N^{−1/2}t^ε` — so the
repository's `Theorem5` is false.  The correction:
the paper's `B′` has `(j₁j₂)^{−1/2+it}`. -/
def Theorem5' (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ t ∈ Set.Icc T (2 * T), ∀ N M : ℝ, 0 < N → 0 < M → N * M = (t / (2 * Real.pi)) ^ 2 →
      ‖Zsq α t - DP α N t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * Bdual α M t‖
        ≤ C * N ^ (-(1 / 2) : ℝ) * t ^ ε

lemma delta_le_one_of {T : ℝ} (hT : 1 ≤ Real.log T) : delta T ≤ 1 := by
  have hlog : (0 : ℝ) < Real.log T := by linarith
  have h2 : (1 : ℝ) ≤ (Real.log T) ^ (1 / 4 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have h3 : delta T = ((Real.log T) ^ (1 / 4 : ℝ))⁻¹ :=
    Real.rpow_neg hlog.le (1 / 4 : ℝ)
  rw [h3, ← one_div]
  simpa using one_div_le_one_div_of_le one_pos h2

/-- The paper's (9) step: the pointwise comparison of `B` with `χ(1/2+it)²B′` at `N = δT`, from the
corrected `Theorem 5'` and `Cor6`. -/
theorem nineStep_of_theorem5 {α : ℝ} (hα : 0 < α) (h5 : Theorem5' α)
    (h6 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∀ t ∈ Set.Icc T (2 * T), ‖Zsq α t - DP α (cutX T) t‖ ≤ C * t ^ (-1 + ε)) :
    NineStep α := by
  intro ε hε
  obtain ⟨C, hC, T₀, hT₀⟩ := h5 (ε / 2) (by positivity)
  obtain ⟨C6, hC6, T₀', hT₀'⟩ := h6 (ε / 2) (by positivity)
  refine ⟨C + C6, by positivity, max (max T₀ T₀') (max 3 (Real.exp 1)), fun T hT => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT0' : T₀' ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 1) hTe
    rwa [Real.log_exp] at h
  have hδ1 : delta T ≤ 1 := delta_le_one_of hlog1
  have hδpos : (0 : ℝ) < delta T := delta_pos hT1
  have hNpos : (0 : ℝ) < cutN T := cutN_pos hT1
  refine fun t ht => ?_
  have ht1 : T ≤ t := ht.1
  have ht2 : t ≤ 2 * T := ht.2
  have htpos : (0 : ℝ) < t := by linarith
  have ht2' : (2 : ℝ) ≤ t := by linarith
  have ht1le : (1 : ℝ) ≤ t := by linarith
  -- the Theorem5' side
  have hMpos : (0 : ℝ) < Mfun T t := Mfun_pos hT1 htpos
  have hNM : cutN T * Mfun T t = (t / (2 * Real.pi)) ^ 2 := by
    unfold Mfun
    field_simp
  have hthm5 := hT₀ T hT0 t ht (cutN T) (Mfun T t) hNpos hMpos hNM
  -- combine
  have hsplit : B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualPol α T t
      = (Zsq α t - DP α (cutN T) t
          - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * Bdual α (Mfun T t) t)
        - (Zsq α t - DP α (cutX T) t) := by
    rw [DualPol_eq_Bdual hT1 ht]
    unfold B
    ring
  rw [hsplit]
  have htε1 : t ^ (ε / 2) ≤ t ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t) (by linarith)
  -- the two pieces
  have hA : ‖Zsq α t - DP α (cutN T) t
      - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * Bdual α (Mfun T t) t‖
      ≤ C * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε := by
    refine hthm5.trans ?_
    have h1 : (0 : ℝ) ≤ C := le_of_lt hC
    have h2 : (0 : ℝ) ≤ (delta T * T) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
    have h3 : t ^ (ε / 2) ≤ t ^ ε := htε1
    have h4 : cutN T = delta T * T := rfl
    rw [h4] at *
    calc C * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2)
        ≤ C * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε := by
          apply mul_le_mul_of_nonneg_left h3
          positivity
      _ = C * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε := rfl
  have hB6 : ‖Zsq α t - DP α (cutX T) t‖ ≤ C6 * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε := by
    refine (hT₀' T hT0' t ht).trans ?_
    -- `t^{-1+ε/2} ≤ (δT)^{-1/2} t^ε`
    have hexp : t ^ (-1 + ε / 2) = t ^ (-1 - ε / 2) * t ^ ε := by
      rw [← Real.rpow_add htpos]
      ring_nf
    have hle1 : t ^ (-1 - ε / 2) ≤ T ^ (-1 - ε / 2) :=
      Real.rpow_le_rpow_of_nonpos hTpos ht1 (by linarith)
    have hle2 : T ^ (-1 - ε / 2) ≤ T ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) (by linarith)
    have hle3 : T ^ (-(1 / 2) : ℝ) ≤ (delta T * T) ^ (-(1 / 2) : ℝ) := by
      have hmr : (delta T * T) ^ (-(1 / 2) : ℝ)
          = (delta T) ^ (-(1 / 2) : ℝ) * T ^ (-(1 / 2) : ℝ) :=
        Real.mul_rpow hδpos.le hTpos.le
      rw [hmr]
      have h4 : (1 : ℝ) ≤ (delta T) ^ (-(1 / 2) : ℝ) := by
        have h := Real.rpow_le_rpow_of_nonpos hδpos hδ1 (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
        simpa using h
      nlinarith [h4, Real.rpow_nonneg hTpos.le (-(1/2):ℝ)]
    have hchain : t ^ (-1 - ε / 2) ≤ (delta T * T) ^ (-(1 / 2) : ℝ) := le_trans hle1 (le_trans hle2 hle3)
    calc C6 * t ^ (-1 + ε / 2) = C6 * (t ^ (-1 - ε / 2) * t ^ ε) := by rw [hexp]
      _ ≤ C6 * ((delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC6)
          exact mul_le_mul_of_nonneg_right hchain (Real.rpow_nonneg htpos.le _)
      _ = C6 * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε := by ring
  have hsum : ‖(Zsq α t - DP α (cutN T) t
        - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * Bdual α (Mfun T t) t)
      - (Zsq α t - DP α (cutX T) t)‖
      ≤ (C + C6) * (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε := by
    have := norm_sub_le (Zsq α t - DP α (cutN T) t
      - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * Bdual α (Mfun T t) t)
      (Zsq α t - DP α (cutX T) t)
    have h2 : (0 : ℝ) ≤ (delta T * T) ^ (-(1 / 2) : ℝ) * t ^ ε := by positivity
    nlinarith [hA, hB6, this, h2]
  simpa [DualPol] using hsum



/-- **Proposition 10**, from the corrected approximate functional equation (at the short and the
long cutoff) plus the two mean-square estimates (13) and (14). -/
theorem prop10_of_inputs {α : ℝ} (hα : 0 < α) (h5 : Theorem5' α)
    (h6 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∀ t ∈ Set.Icc T (2 * T), ‖Zsq α t - DP α (cutX T) t‖ ≤ C * t ^ (-1 + ε))
    (hcut : CutoffCompare α) (hs8 : ShortMeanSq α) : Prop10 α :=
  p10a_prop10 hα (nineStep_of_theorem5 hα h5 h6) hcut hs8

set_option linter.unusedVariables false in
/-- **The deliverable in the shape of the target statement.**  `IrrExp`, `Lemma8Hyp` and `Lemma4` are
carried to match the target; the remaining inputs are the corrected AFE (`Theorem5'`), the AFE error
at the long cutoff `X = 10T²` (Corollary 6), and the two mean-square estimates (13), (14) — which are
exactly the paper's Lemma 4 + Lemma 8 and Lemma 2 + Lemma 8. -/
theorem prop10_target {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (mu : ℝ) (hmu : 2 ≤ mu) (hirrExp : IrrExp α mu) (h8 : Lemma8Hyp α) (h4 : Lemma4)
    (h5 : Theorem5' α)
    (h6 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∀ t ∈ Set.Icc T (2 * T), ‖Zsq α t - DP α (cutX T) t‖ ≤ C * t ^ (-1 + ε))
    (hcut : CutoffCompare α) (hs8 : ShortMeanSq α) : Prop10 α :=
  prop10_of_inputs hα h5 h6 hcut hs8

#print axioms D4.DualPol_eq_Bdual
#print axioms D4.Mfun_mono
#print axioms D4.delta_le_one_of
#print axioms D4.nineStep_of_theorem5
#print axioms D4.prop10_of_inputs
#print axioms D4.prop10_target

end D4
