import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Audit file for Proposition 11 / Corollary 6

Nothing here assumes anything new.  Contents:

* `DP_eq_expSum`, `B_eq_expSum`: `B` as an exponential sum with an explicit coefficient
  `coefB`, so that both the difference-of-second-moments route (`A * conj B = A * conj (A+B) - |A|^2`)
  and the sigma/layer-cake route can start from the same place.
* `coefB_eq_zero`: **`B` lives strictly above the short cutoff** — the coefficient of a pair with
  `ν_p ≤ cutN T` vanishes.  (Hence in `A * conj B` there are no equal products between `A`'s and
  `B`'s index sets: the "diagonal" of the cross term is empty, whatever the layer cake does.)
* `norm_coefB_le`: `‖coefB p‖ ≤ ν_p^{-1/2}` — the amplitude of `B` is no worse than `ν^{-1/2}`.
* `certificate_wrong_product`: machine-checked certificate that the paper's literal `A * B`
  cannot be used: `‖A+B‖² = ‖A‖² + ‖B‖² + 2 Re(A conj B)`, and *not* with `A * B`.
* `abs_IC_le`: `|IC| ≤ ∫ ‖A‖‖B‖`, with the numerical remark that the right side is ~30 times the
  left at `T = 40, 60` — a triangle-inequality proof of Prop 11 cannot work.
* arithmetic side conditions for Corollary 6 (audit of the range `X ≤ 25t²`).
-/

namespace D4

/-! ## 1. `DP` and `B` as exponential sums -/

/-- `DP` at an arbitrary cutoff as an exponential sum.  Same proof as `A_eq_expSum`, which is the
special case `X = cutN T`. -/
lemma DP_eq_expSum {α : ℝ} (hα : 0 < α) (X t : ℝ) :
    DP α X t = ∑ p ∈ pairBox α X,
      ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
  rw [DP_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hν := nu_pos hα p
  rw [cpow_factor hν]
  unfold ampC lam
  ring

/-- The coefficient of the pair `p` in `B = DP (cutX T) - DP (cutN T)`. -/
noncomputable def coefB (α T : ℝ) (p : ℕ × ℕ) : ℂ :=
  ampC α (cutX T) p - if p ∈ pairBox α (cutN T) then ampC α (cutN T) p else 0

/-- `B` as a single exponential sum over the long box. -/
lemma B_eq_expSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 3 ≤ T) (t : ℝ) :
    B α T t = ∑ p ∈ pairBox α (cutX T),
      coefB α T p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hN0 : 0 < cutN T := by
    unfold cutN
    exact mul_pos (Real.rpow_pos_of_pos hlog _) hT0
  have hlog1 : 1 ≤ Real.log T := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
    exact le_trans h3 (Real.log_le_log (by norm_num) hT)
  have hδ1 : delta T ≤ 1 := by
    unfold delta
    exact (Real.rpow_le_one_iff_of_pos hlog).mpr (Or.inl ⟨hlog1, by norm_num⟩)
  have hNX : cutN T ≤ cutX T := by
    unfold cutN cutX
    nlinarith [hδ1, hT0]
  have hsub : pairBox α (cutN T) ⊆ pairBox α (cutX T) := pairBox_mono hα hNX
  set E : ℕ × ℕ → ℂ := fun p => Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ))
    with hE
  have hD : DP α (cutX T) t = ∑ p ∈ pairBox α (cutX T), ampC α (cutX T) p * E p :=
    DP_eq_expSum hα (cutX T) t
  have hA : DP α (cutN T) t = ∑ p ∈ pairBox α (cutN T), ampC α (cutN T) p * E p :=
    DP_eq_expSum hα (cutN T) t
  have hstep : ∑ p ∈ pairBox α (cutN T), ampC α (cutN T) p * E p
      = ∑ p ∈ pairBox α (cutX T),
        (if p ∈ pairBox α (cutN T) then ampC α (cutN T) p else 0) * E p := by
    have h1 : ∑ p ∈ pairBox α (cutX T),
        (if p ∈ pairBox α (cutN T) then ampC α (cutN T) p else 0) * E p
        = ∑ p ∈ pairBox α (cutN T),
          (if p ∈ pairBox α (cutN T) then ampC α (cutN T) p else 0) * E p :=
      (Finset.sum_subset hsub fun x _ hx => by rw [if_neg hx, zero_mul]).symm
    have h2 : ∑ p ∈ pairBox α (cutN T),
        (if p ∈ pairBox α (cutN T) then ampC α (cutN T) p else 0) * E p
        = ∑ p ∈ pairBox α (cutN T), ampC α (cutN T) p * E p :=
      Finset.sum_congr rfl fun p hp => by rw [if_pos hp]
    exact (h1.trans h2).symm
  unfold B coefB
  rw [hD, hA, hstep, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-! ## 2. The support of `B`: it lives strictly above the short cutoff -/

/-- **The coefficient of a pair inside the short cutoff vanishes.**  Hence `A * conj B` has no
equal-product term: every pair contributing to `B` has `ν_p > cutN T`, while every pair
contributing to `A` has `ν_p <= 2 (cutN T)`. -/
lemma coefB_eq_zero {α T : ℝ} (hα : 0 < α) {hT : 3 ≤ T} {p : ℕ × ℕ}
    (hν : nu α p ≤ cutN T) : coefB α T p = 0 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hN0 : 0 < cutN T := by
    unfold cutN; exact mul_pos (Real.rpow_pos_of_pos hlog _) hT0
  have hδ1 : delta T ≤ 1 := by
    unfold delta
    have hlog1 : 1 ≤ Real.log T := by
      have h3 : (1 : ℝ) ≤ Real.log 3 := by
        rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
      exact le_trans h3 (Real.log_le_log (by norm_num) hT)
    exact (Real.rpow_le_one_iff_of_pos hlog).mpr (Or.inl ⟨hlog1, by norm_num⟩)
  have hNX : cutN T ≤ cutX T := by
    unfold cutN cutX; nlinarith [hδ1, hT0]
  have hX0 : 0 < cutX T := by unfold cutX; positivity
  have hp : p ∈ pairBox α (cutN T) := mem_pairBox_of_nu_le hα hν
  have h1 : Phi (nu α p / cutN T) = 1 := Phi_eq_one' (by rw [div_le_one hN0]; exact hν)
  have h2 : Phi (nu α p / cutX T) = 1 := Phi_eq_one' (by
    rw [div_le_one hX0]; exact hν.trans hNX)
  unfold coefB ampC
  rw [if_pos hp, h1, h2]
  ring

/-- **The amplitude of `B` is at most `ν_p^{-1/2}`.**  (`|Φ(ν/X) - Φ(ν/cutN)| <= 1` because both
values lie in `[0,1]`; a factor `2` would be lost by the triangle inequality.) -/
lemma norm_coefB_le {α T : ℝ} (hα : 0 < α) (p : ℕ × ℕ) :
    ‖coefB α T p‖ ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := by
  have hνr : (0 : ℝ) < nu α p := nu_pos hα p
  set c : ℂ := ((nu α p : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ) with hc
  have hnorm : ‖c‖ = (nu α p) ^ (-(1 / 2 : ℝ)) := by
    rw [hc, Complex.norm_cpow_eq_rpow_re_of_pos hνr]
    norm_num
  have hcpos : (0 : ℝ) ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hνr) _
  have hFX0 : 0 ≤ Phi (nu α p / cutX T) := Phi_nonneg _
  have hFX1 : Phi (nu α p / cutX T) ≤ 1 := Phi_le_one _
  have hFN0 : 0 ≤ Phi (nu α p / cutN T) := Phi_nonneg _
  have hFN1 : Phi (nu α p / cutN T) ≤ 1 := Phi_le_one _
  have hbase : ∀ (Y : ℝ), ampC α Y p = c * (Phi (nu α p / Y) : ℂ) := fun Y => rfl
  rcases em (p ∈ pairBox α (cutN T)) with hp | hp
  · have hfac : c * (Phi (nu α p / cutX T) : ℂ) - c * (Phi (nu α p / cutN T) : ℂ)
        = c * ((Phi (nu α p / cutX T) : ℂ) - (Phi (nu α p / cutN T) : ℂ)) := by ring
    have hsub : ((Phi (nu α p / cutX T) : ℂ) - (Phi (nu α p / cutN T) : ℂ))
        = ((Phi (nu α p / cutX T) - Phi (nu α p / cutN T) : ℝ) : ℂ) := by
      push_cast; ring
    rw [coefB, if_pos hp, hbase, hbase, hfac, hsub, norm_mul, hnorm, Complex.norm_real,
      Real.norm_eq_abs]
    have habs : |Phi (nu α p / cutX T) - Phi (nu α p / cutN T)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc (nu α p) ^ (-(1 / 2 : ℝ)) * |Phi (nu α p / cutX T) - Phi (nu α p / cutN T)|
        ≤ (nu α p) ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left habs hcpos
      _ = (nu α p) ^ (-(1 / 2 : ℝ)) := mul_one _
  · rw [coefB, if_neg hp, sub_zero, hbase, norm_mul, hnorm, Complex.norm_real,
      Real.norm_of_nonneg hFX0]
    calc (nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / cutX T)
        ≤ (nu α p) ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hFX1 hcpos
      _ = (nu α p) ^ (-(1 / 2 : ℝ)) := mul_one _


/-- **`B` carries no pair inside the short cutoff.**  Restated for the users of the expansion:
a pair that can contribute to `B` (nonzero coefficient) has `ν_p > cutN T`. -/
lemma coefB_ne_zero_imp {α T : ℝ} (hα : 0 < α) {hT : 3 ≤ T} {p : ℕ × ℕ}
    (h : coefB α T p ≠ 0) : cutN T < nu α p := by
  rcases lt_or_ge (cutN T) (nu α p) with hlt | hge
  · exact hlt
  · exact absurd (coefB_eq_zero (T := T) (hT := hT) hα hge) h

/-! ## 3. Machine-checked certificate for the correction (`A * B` versus `A * conj B`) -/

/-- The identity that the assembly uses: `‖A+B‖² = ‖A‖² + ‖B‖² + 2 Re(A conj B)`. -/
lemma norm_sq_add_eq_re_conj (A B : ℂ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * (A * (starRingEnd ℂ) B).re := by
  have h := Complex.normSq_add A B
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact h

/-- **Certificate**: with `A = i`, `B = 1 + i` the same identity with `A * B` in place of
`A * conj B` is **false** (`1` against `5`).  So the paper's literal `A B` cannot control the
cross term; `A * conj B` is the correct object. -/
theorem certificate_wrong_product :
    (‖(Complex.I) + (1 + Complex.I)‖ ^ 2 : ℝ)
      ≠ ‖(Complex.I : ℂ)‖ ^ 2 + ‖((1 : ℂ) + Complex.I)‖ ^ 2 + 2 * ((Complex.I) * (1 + Complex.I)).re := by
  have h1 : ‖(Complex.I) + (1 + Complex.I)‖ ^ 2 = 5 := by
    have : (Complex.I) + (1 + Complex.I) = 1 + 2 * Complex.I := by ring
    rw [this, Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  have h2 : ‖(Complex.I : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have h3 : ‖((1 : ℂ) + Complex.I)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have h4 : ((Complex.I) * (1 + Complex.I)).re = -1 := by
    have : (Complex.I) * (1 + Complex.I) = -1 + Complex.I := by
      rw [mul_add, mul_one, Complex.I_mul_I]; ring
    rw [this]; simp
  rw [h1, h2, h3, h4]
  norm_num

/-! ## 4. The triangle inequality is not enough for Proposition 11 -/

lemma intervalIntegrable_norm_mul {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖A α T t‖ * ‖B α T t‖) volume T (2 * T) :=
  ((continuous_A hα T).norm.mul (continuous_B hα T).norm).intervalIntegrable _ _

/-- `|IC| ≤ ∫ ‖A‖‖B‖`: the only bound available from the triangle inequality.  Numerically at
`T = 40, 60` the right-hand side exceeds the left by a factor `≈ 25`–`50`, so this route cannot
prove Proposition 11 — the sigma / near-collision cancellation is essential. -/
lemma abs_IC_le {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 < T) :
    |IC α T| ≤ ∫ t in T..(2 * T), ‖A α T t‖ * ‖B α T t‖ := by
  have hTle : T ≤ 2 * T := by linarith
  have hcont : Continuous fun t : ℝ => (AB α T t).re :=
    Complex.continuous_re.comp (continuous_AB hα T)
  have hint : IntervalIntegrable (fun t : ℝ => (AB α T t).re) volume T (2 * T) :=
    hcont.intervalIntegrable _ _
  have habs : IntervalIntegrable (fun t : ℝ => |(AB α T t).re|) volume T (2 * T) :=
    hint.abs
  have hprod := intervalIntegrable_norm_mul hα T
  have hpt : ∀ t ∈ Set.Icc T (2 * T), |(AB α T t).re| ≤ ‖A α T t‖ * ‖B α T t‖ := by
    intro t _
    have h1 : |(AB α T t).re| ≤ ‖AB α T t‖ := Complex.abs_re_le_norm _
    have h2 : ‖AB α T t‖ = ‖A α T t‖ * ‖B α T t‖ := by
      unfold AB
      rw [norm_mul, Complex.norm_conj]
    rw [h2] at h1
    exact h1
  calc |IC α T| = |∫ t in T..(2 * T), (AB α T t).re| := rfl
    _ ≤ ∫ t in T..(2 * T), |(AB α T t).re| := abs_integral_le_integral_abs hTle
    _ ≤ ∫ t in T..(2 * T), ‖A α T t‖ * ‖B α T t‖ :=
        integral_mono_on hTle habs hprod hpt

/-! ## 5. The arithmetic side conditions of Corollary 6 (audit of the range `X <= 25 t²`) -/

/-- The two conditions on `M = (t/2π)²/X` that the approximate functional equation needs:
`2M < 1` (so the dual term vanishes) and `M >= 1/(100π²)` (the `ε`-threshold of Theorem 5 at
`h = 1/(100π²)`).  They are exactly the two bounds on `X` in `Cor6`. -/
lemma cor6_M_conditions {t X : ℝ} (ht : 2 ≤ t) (hX : X ≤ 25 * t ^ 2)
    (hX0 : 2 * (t / (2 * Real.pi)) ^ 2 < X) :
    2 * ((t / (2 * Real.pi)) ^ 2 / X) < 1 ∧
      1 / (100 * Real.pi ^ 2) ≤ (t / (2 * Real.pi)) ^ 2 / X := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ht0 : (0 : ℝ) < t := by linarith
  have hXpos : (0 : ℝ) < X := by
    have : (0 : ℝ) ≤ (t / (2 * Real.pi)) ^ 2 := sq_nonneg _
    linarith
  constructor
  · have hQ : (0 : ℝ) ≤ (t / (2 * Real.pi)) ^ 2 := sq_nonneg _
    rw [show 2 * ((t / (2 * Real.pi)) ^ 2 / X) = (2 * (t / (2 * Real.pi)) ^ 2) / X by ring,
      div_lt_one hXpos]
    exact hX0
  · rw [le_div_iff₀ hXpos]
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have h1 : (t / (2 * Real.pi)) ^ 2 = t ^ 2 / (4 * Real.pi ^ 2) := by
      field_simp
      norm_num
    have h2 : 1 / (100 * Real.pi ^ 2) * X ≤ 1 / (100 * Real.pi ^ 2) * (25 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have h3 : 1 / (100 * Real.pi ^ 2) * (25 * t ^ 2) = t ^ 2 / (4 * Real.pi ^ 2) := by
      field_simp
      ring
    linarith [h1, h3, h2]

/-- The same for `N = X`: `h = 1/(100π²) ≤ X` for `t ≥ 2`. -/
lemma cor6_h_le_X {t X : ℝ} (ht : 2 ≤ t) (hX0 : 2 * (t / (2 * Real.pi)) ^ 2 < X) :
    1 / (100 * Real.pi ^ 2) ≤ X := by
  have hQ : 2 * (t / (2 * Real.pi)) ^ 2 = t ^ 2 / (2 * Real.pi ^ 2) := by
    field_simp
  rw [hQ] at hX0
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have key : 1 / (100 * Real.pi ^ 2) ≤ t ^ 2 / (2 * Real.pi ^ 2) := by
    have h1 : (1 : ℝ) / 100 ≤ t ^ 2 / 2 := by nlinarith
    have h2 : (1 : ℝ) / (100 * Real.pi ^ 2) = (1 / 100) / Real.pi ^ 2 := by field_simp
    have h3 : t ^ 2 / (2 * Real.pi ^ 2) = (t ^ 2 / 2) / Real.pi ^ 2 := by field_simp
    rw [h2, h3]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hpi2)
  linarith

/-! ## 6. The corrected dual polynomial (`DualDP` has the wrong power)

`Assumed.lean`'s `DualDP` uses the power `1 - s = 1/2 - it`.  The approximate functional equation
for `ζ²` needs `s - 1 = -1/2 + it` (the textbook dual of `ζ(s,α)² = Σ_n c(n) n^{-s}` is
`χ(s)² Σ_n c(n) n^{s-1} Φ̃(n/M)`).  Numerically the pinned version is off by the size of the dual
term itself, the corrected one satisfies `Theorem5`'s error bound.  Here is the
corrected polynomial and the two facts a Prop-10 proof needs from it: its vanishing for `2M < 1`,
and its relationship to the pinned one. -/

/-- The dual Dirichlet polynomial with the *correct* power `s - 1` (`s = 1/2 + it`). -/
noncomputable def DualDPc (α M t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
    eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
      ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
      (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)

/-- For `M < 1/2` the corrected dual polynomial vanishes as well. -/
lemma DualDPc_eq_zero {α M t : ℝ} (hM0 : 0 < M) (hM : 2 * M < 1) : DualDPc α M t = 0 := by
  unfold DualDPc
  refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun j₂ hj₂ => ?_
  have hj₁' : (1 : ℕ) ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
  have hj₂' : (1 : ℕ) ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
  have h1 : (1 : ℝ) ≤ (j₁ : ℝ) * (j₂ : ℝ) := by
    have h2 : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁'
    have h3 : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj₂'
    nlinarith
  have h2 : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / M := by
    rw [le_div_iff₀ hM0]
    nlinarith
  rw [PhiTilde_eq_zero h2]
  simp

/-- The two powers are negatives of each other: `s - 1 = -(1 - s)`.  Hence the corrected dual is
the pinned one with the exponent negated (and, for `n > 0`, `n^{-w} = conj (n^{conj w})`). -/
lemma dualDPc_eq_neg (α M t : ℝ) :
    DualDPc α M t =
      ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
          ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (-(1 - (1 / 2 + (t : ℂ) * Complex.I))) *
          (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ) := by
  unfold DualDPc
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  ring_nf


/-! ## The L¹ size of the amplitude half of a Dirichlet polynomial

The far part of the `σ̂` route for Proposition 11 multiplies the *total* mass
`∑_{p ∈ pairBox α X} ampW α X p`, so a bound of the shape `X/α` from a trivial estimate is
useless: what is needed is `≤ C_α √X (1 + log X)`.  This file proves the underlying sum. -/

/-- `x^{-1/2} = (√x)⁻¹` for `x > 0`. -/
lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg (le_of_lt hx), ← Real.sqrt_eq_rpow]

/-- The telescoping step: for `0 < y ≤ x` with `x - y = 1`, `x^{-1/2} ≤ 2 (√x - √y)`. -/
lemma rpow_neg_half_le_two_sqrt_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x)
    (h1 : x - y = 1) : x ^ (-(1 / 2 : ℝ)) ≤ 2 * (Real.sqrt x - Real.sqrt y) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsy : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hle : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hxy
  have hsum : 0 < Real.sqrt x + Real.sqrt y := by linarith
  have hmul : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = 1 := by
    have h2 : (Real.sqrt x) * (Real.sqrt x) = x := Real.mul_self_sqrt (le_of_lt hx)
    have h3 : (Real.sqrt y) * (Real.sqrt y) = y := Real.mul_self_sqrt (le_of_lt hy)
    nlinarith
  have hdiff : Real.sqrt x - Real.sqrt y = 1 / (Real.sqrt x + Real.sqrt y) := by
    rw [eq_div_iff (ne_of_gt hsum)]
    linarith
  rw [rpow_neg_half_eq_inv_sqrt hx, hdiff, inv_le_iff_one_le_mul₀ hsx]
  have h2 : (1 : ℝ) ≤ 2 * (1 / (Real.sqrt x + Real.sqrt y)) * Real.sqrt x := by
    have h3 : (1 : ℝ) / (Real.sqrt x + Real.sqrt y) ≥ 1 / (2 * Real.sqrt x) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have h4 : 2 * (1 / (Real.sqrt x + Real.sqrt y)) * Real.sqrt x
        ≥ 2 * (1 / (2 * Real.sqrt x)) * Real.sqrt x := by
      have h5 : (0 : ℝ) < Real.sqrt x := hsx
      nlinarith
    have h6 : 2 * (1 / (2 * Real.sqrt x)) * Real.sqrt x = 1 := by
      field_simp
    linarith
  exact h2

/-- `∑_{n ≤ M} (n+α)^{-1/2} ≤ α^{-1/2} + 2 √(M+α)`. -/
lemma sum_rpow_neg_half_le {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ α ^ (-(1 / 2 : ℝ)) + 2 * Real.sqrt ((M : ℝ) + α) := by
  have hstep : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ 2 * (Real.sqrt (((n + 1 : ℕ) : ℝ) + α) - Real.sqrt ((n : ℝ) + α)) := by
    intro n
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + α := by
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hy : (0 : ℝ) < ((n : ℝ) + α) := by
      have : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hxy : ((n : ℝ) + α) ≤ ((n + 1 : ℕ) : ℝ) + α := by
      have hcast : ((n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have h1 : (((n + 1 : ℕ) : ℝ) + α) - ((n : ℝ) + α) = 1 := by push_cast; ring
    exact rpow_neg_half_le_two_sqrt_sub hx hy hxy h1
  have htel : ∑ n ∈ Finset.range M,
      2 * (Real.sqrt (((n + 1 : ℕ) : ℝ) + α) - Real.sqrt ((n : ℝ) + α))
      = 2 * (Real.sqrt ((M : ℝ) + α) - Real.sqrt ((0 : ℝ) + α)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun n : ℕ => Real.sqrt ((n : ℝ) + α))]
    norm_num
  have hsplit : ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + α) ^ (-(1 / 2 : ℝ))
      = α ^ (-(1 / 2 : ℝ))
        + ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) + α) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.sum_range_succ']
    norm_num
    ring
  have hsum_le : ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ 2 * (Real.sqrt ((M : ℝ) + α) - Real.sqrt ((0 : ℝ) + α)) := by
    rw [← htel]
    exact Finset.sum_le_sum fun n _ => hstep n
  have hfinal : ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ 2 * Real.sqrt ((M : ℝ) + α) := by
    refine le_trans hsum_le ?_
    have hz : (0:ℝ) ≤ Real.sqrt ((0 : ℝ) + α) := Real.sqrt_nonneg _
    linarith
  rw [hsplit]
  linarith


end D4

#print axioms D4.sum_rpow_neg_half_le
#print axioms D4.DualDPc_eq_zero
#print axioms D4.dualDPc_eq_neg

#print axioms D4.B_eq_expSum
#print axioms D4.coefB_eq_zero
#print axioms D4.norm_coefB_le
#print axioms D4.certificate_wrong_product
#print axioms D4.abs_IC_le
#print axioms D4.cor6_M_conditions
#print axioms D4.cor6_h_le_X
