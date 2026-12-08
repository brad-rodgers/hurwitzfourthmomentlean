import TestFunctions_draft
import P11Asm
open MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform

/-!
# Fourier decay of the smooth majorant `σ_θ`

`D4Test.sigma θ` is the `C^∞` bump with `1_{[1,2]} ≤ σ_θ ≤ 1_{[1-θ, 2+θ]}`.  This file proves the
two bounds needed for the §4 assembly of Proposition 11, in the sign convention
`σ̂_θ(ξ) = ∫_ℝ σ_θ(u) e^{i ξ u} du` of `sigmaHat`, and also for `D4.ft`, whose convention is
`∫ h(u) e^{-i ξ u} du` (`ft_eq_sigmaHat`):

* `norm_sigmaHat_le_mass` / `norm_ft_sigma_le_mass` : `‖σ̂_θ(ξ)‖ ≤ 1 + 2θ` for all `ξ`
  (this is `‖σ_θ‖₁`, and it is sharp in the sense that `σ̂_θ(0) = ∫σ_θ = 1 + θ > 1`);
* `norm_sigmaHat_le_two` / `norm_ft_sigma_le_two` : `‖σ̂_θ(ξ)‖ ≤ 2` for all `ξ`, `θ ≤ 1/2`;
* `norm_sigmaHat_le_cubic` / `norm_ft_sigma_le_cubic` :
  `‖σ̂_θ(ξ)‖ ≤ C_σ θ⁻² |ξ|⁻³` for `ξ ≠ 0`, with the explicit
  `C_σ = 8 · (a global bound for smoothTransition⁗)`, `0 < C_σ` (`Csigma`, `Csigma_pos`);
* `norm_sigmaHat_thetaT_le_cubic` / `norm_ft_sigma_thetaT_le_cubic` : the same at
  `θ = θ_T = (log T)^{-1/8}`, in the exact shape `C (log T)^{1/4} |ξ|^{-3}` that
  `D4.smooth_window_bound` consumes (`θ⁻² = (log T)^{1/4}`).

**Caveat for consumers.**  `D4.smooth_window_bound` hard-wires `c₀ = 1`, which `σ̂_θ` does *not*
satisfy (`σ̂_θ(0) = 1 + θ`).  Use `D4.window_split` directly with `c₀ = 1 + 2θ_T ≤ 2` (this is the
same normalisation as `D4.Collar.heta : ‖η̂ ξ‖ ≤ 1 + 2θ`), or rescale.

The cubic decay is three integrations by parts, `‖𝓕 f w‖ (2π|w|)³ ≤ ‖f⁗‖₁`
(`fourier_le_deriv_three`, from Mathlib's `Real.fourier_iteratedDeriv`), plus the sharp `L¹` bound
`‖σ_θ⁗‖₁ ≤ 8 M θ⁻²` (`integral_norm_iD3_sigma_le`): `σ_θ` is the sum of its two rescaled ramps
minus `1` (`sigma_eq_step_sum`), so its third derivative is a sum of two rescaled copies of `τ⁗`,
each of `L¹` norm `θ⁻² ‖τ⁗‖₁`.
-/

namespace SigmaFourier
noncomputable section

def sigmaHat (θ ξ : ℝ) : ℂ :=
  ∫ u : ℝ, (D4Test.sigma θ u : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))

/-- The mass bound: `‖σ̂_θ(ξ)‖ ≤ ‖σ_θ‖₁ ≤ 1 + 2θ` for every `ξ`. -/
lemma norm_sigmaHat_le_mass {θ : ℝ} (hθ : 0 < θ) (ξ : ℝ) :
    ‖sigmaHat θ ξ‖ ≤ 1 + 2 * θ := by
  have hnorm : ∀ u : ℝ,
      ‖(D4Test.sigma θ u : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))‖ =
        D4Test.sigma θ u := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D4Test.sigma_nonneg θ u)]
    have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))‖ = 1 := by
      have hI : Complex.I * (ξ : ℂ) * (u : ℂ) = ((ξ * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hI, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hbound : ‖sigmaHat θ ξ‖ ≤ ∫ u : ℝ, D4Test.sigma θ u := by
    rw [sigmaHat]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [hnorm]
  refine hbound.trans ?_
  have hsupp : ∀ u : ℝ, u ∉ Set.Ioc (1 - θ) (2 + θ) → D4Test.sigma θ u = 0 := by
    intro u hu
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with h | h
    · exact D4Test.sigma_eq_zero_of_le hθ h
    · exact D4Test.sigma_eq_zero_of_ge hθ (le_of_lt h)
  have hmove : ∫ u : ℝ, D4Test.sigma θ u =
      ∫ u : ℝ in Set.Ioc (1 - θ) (2 + θ), D4Test.sigma θ u :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  rw [hmove, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous fun u : ℝ => D4Test.sigma θ u :=
    (D4Test.contDiff_sigma θ).continuous
  have hmono : ∫ u : ℝ in (1 - θ)..(2 + θ), D4Test.sigma θ u ≤
      ∫ u : ℝ in (1 - θ)..(2 + θ), (1 : ℝ) := by
    refine intervalIntegral.integral_mono (by linarith) (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun u => D4Test.sigma_le_one θ u)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  linarith

/-- The sup bound `‖σ̂_θ‖ ≤ 2` for `θ ≤ 1/2`. -/
lemma norm_sigmaHat_le_two {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (ξ : ℝ) :
    ‖sigmaHat θ ξ‖ ≤ 2 :=
  (norm_sigmaHat_le_mass hθ ξ).trans (by linarith)

lemma iteratedDeriv_comp_div_sub_const (n : ℕ) {c a : ℝ} :
    iteratedDeriv n (fun t : ℝ => Real.smoothTransition ((t - a) / c)) =
      fun t => (1 / c) ^ n * iteratedDeriv n Real.smoothTransition ((t - a) / c) := by
  set g : ℝ → ℝ := fun u => Real.smoothTransition (u / c) with hg
  have hgoal : (fun t : ℝ => Real.smoothTransition ((t - a) / c)) = fun z => g (z - a) := by
    funext z; simp only [hg]
  rw [hgoal, iteratedDeriv_comp_sub_const]
  have hgderiv : ∀ x : ℝ, iteratedDeriv n g x
      = (1 / c) ^ n * iteratedDeriv n Real.smoothTransition (x / c) := by
    intro x
    have h2 : g = fun u => Real.smoothTransition ((1 / c) * u) := by
      funext u
      simp only [hg]
      congr 1
      rw [div_eq_inv_mul]; ring
    rw [h2, iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n := n)) (1 / c)]
    simp only []
    congr 1
    rw [div_eq_inv_mul]; ring
  simp only [hgderiv]

lemma iteratedDeriv_comp_sub_div_const (n : ℕ) {c b : ℝ} :
    iteratedDeriv n (fun t : ℝ => Real.smoothTransition ((b - t) / c)) =
      fun t => (-(1 / c)) ^ n * iteratedDeriv n Real.smoothTransition ((b - t) / c) := by
  set g : ℝ → ℝ := fun u => Real.smoothTransition (u / c) with hg
  have hgoal : (fun t : ℝ => Real.smoothTransition ((b - t) / c)) = fun z => g (b - z) := by
    funext z; simp only [hg]
  rw [hgoal, iteratedDeriv_comp_const_sub]
  have hgderiv : ∀ x : ℝ, iteratedDeriv n g x
      = (1 / c) ^ n * iteratedDeriv n Real.smoothTransition (x / c) := by
    intro x
    have h2 : g = fun u => Real.smoothTransition ((1 / c) * u) := by
      funext u
      simp only [hg]
      congr 1
      rw [div_eq_inv_mul]; ring
    rw [h2, iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n := n)) (1 / c)]
    simp only []
    congr 1
    rw [div_eq_inv_mul]; ring
  simp only [hgderiv, smul_eq_mul]
  funext t
  rw [neg_pow]
  ring

lemma sigma_eq_step_sum {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    D4Test.sigma θ t =
      Real.smoothTransition ((t - (1 - θ)) / θ) + Real.smoothTransition (((2 + θ) - t) / θ) - 1 := by
  have hy : ∀ y : ℝ, y ≤ 0 → Real.smoothTransition y = 0 :=
    fun y hy => Real.smoothTransition.zero_of_nonpos hy
  have hz : ∀ x : ℝ, 1 ≤ x → Real.smoothTransition x = 1 :=
    fun x hx => Real.smoothTransition.one_of_one_le hx
  unfold D4Test.sigma
  by_cases h1 : t ≤ 1 - θ
  · have hz1 : Real.smoothTransition ((t - (1 - θ)) / θ) = 0 :=
      hy _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hθ))
    have ho2 : Real.smoothTransition (((2 + θ) - t) / θ) = 1 :=
      hz _ (by rw [le_div_iff₀ hθ]; linarith)
    rw [hz1, ho2]; ring
  have h1' : 1 - θ < t := not_le.mp h1
  by_cases h2 : t ≤ 1
  · have ho2 : Real.smoothTransition (((2 + θ) - t) / θ) = 1 :=
      hz _ (by rw [le_div_iff₀ hθ]; linarith)
    rw [ho2, mul_one]; ring
  have h2' : 1 < t := not_le.mp h2
  by_cases h3 : t ≤ 2
  · have ho1 : Real.smoothTransition ((t - (1 - θ)) / θ) = 1 :=
      hz _ (by rw [le_div_iff₀ hθ]; linarith)
    have ho2 : Real.smoothTransition (((2 + θ) - t) / θ) = 1 :=
      hz _ (by rw [le_div_iff₀ hθ]; linarith)
    rw [ho1, ho2]; ring
  have h3' : 2 < t := not_le.mp h3
  by_cases h4 : t ≤ 2 + θ
  · have ho1 : Real.smoothTransition ((t - (1 - θ)) / θ) = 1 :=
      hz _ (by rw [le_div_iff₀ hθ]; linarith)
    rw [ho1]; ring
  have h4' : 2 + θ < t := not_le.mp h4
  have ho1 : Real.smoothTransition ((t - (1 - θ)) / θ) = 1 :=
    hz _ (by rw [le_div_iff₀ hθ]; linarith)
  have hz2 : Real.smoothTransition (((2 + θ) - t) / θ) = 0 :=
    hy _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hθ))
  rw [ho1, hz2, mul_zero]; ring

/-- `σ_θ⁗` in terms of the two scaled ramps. -/
lemma iteratedDeriv_three_sigma {θ : ℝ} (hθ : 0 < θ) :
    iteratedDeriv 3 (D4Test.sigma θ) = fun t : ℝ =>
        (1 / θ) ^ 3 * iteratedDeriv 3 Real.smoothTransition ((t - (1 - θ)) / θ)
      + (-(1 / θ)) ^ 3 * iteratedDeriv 3 Real.smoothTransition (((2 + θ) - t) / θ) := by
  have hcd1 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t - (1 - θ)) / θ)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const θ)
  have hcd2 : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (((2 + θ) - t) / θ)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const θ)
  have hfun : D4Test.sigma θ = fun t : ℝ => Real.smoothTransition ((t - (1 - θ)) / θ)
      + Real.smoothTransition (((2 + θ) - t) / θ) - 1 := by
    funext t; exact sigma_eq_step_sum hθ t
  rw [hfun]
  funext t
  have hshape : (fun t : ℝ => Real.smoothTransition ((t - (1 - θ)) / θ)
      + Real.smoothTransition (((2 + θ) - t) / θ) - 1)
      = fun t => (-1) + (Real.smoothTransition ((t - (1 - θ)) / θ)
        + Real.smoothTransition (((2 + θ) - t) / θ)) := by
    funext t; ring
  rw [hshape, iteratedDeriv_const_add (n := 3) (by norm_num) (-1)]
  rw [show (fun t : ℝ => Real.smoothTransition ((t - (1 - θ)) / θ)
      + Real.smoothTransition (((2 + θ) - t) / θ))
      = (fun t : ℝ => Real.smoothTransition ((t - (1 - θ)) / θ))
        + (fun t : ℝ => Real.smoothTransition (((2 + θ) - t) / θ)) from rfl]
  rw [iteratedDeriv_add (f := fun t : ℝ => Real.smoothTransition ((t - (1 - θ)) / θ))
    (g := fun t : ℝ => Real.smoothTransition (((2 + θ) - t) / θ)) ?_ ?_]
  · simp only [iteratedDeriv_comp_div_sub_const, iteratedDeriv_comp_sub_div_const]
  · exact hcd1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  · exact hcd2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)


/-! ## 2. Bounds for the third derivative of `τ = smoothTransition` -/

/-- `τ⁗` vanishes off `[0,1]` (all derivatives of order `≥ 1` do). -/
lemma iD3_tau_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∉ Set.Icc 0 1) :
    iteratedDeriv n Real.smoothTransition x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  have hn0 : n ≠ 0 := by omega
  rcases hx with h | h
  · have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev, iteratedDeriv_const]
    simp [hn0]
  · have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev, iteratedDeriv_const]
    simp [hn0]

lemma continuous_iD3_tau : Continuous (iteratedDeriv 3 Real.smoothTransition) :=
  Real.smoothTransition.contDiff.continuous_iteratedDeriv 3 (WithTop.coe_le_coe.mpr le_top)

lemma hasCompactSupport_iD3_tau :
    HasCompactSupport (fun x : ℝ => iteratedDeriv 3 Real.smoothTransition x) := by
  refine (isCompact_Icc (a := (-2:ℝ)) (b := 2)).of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra hmem
  refine hx (iD3_tau_eq_zero (by norm_num) (fun hc => hmem ?_))
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

lemma integrable_iD3_tau :
    Integrable (fun x : ℝ => iteratedDeriv 3 Real.smoothTransition x) :=
  continuous_iD3_tau.integrable_of_hasCompactSupport hasCompactSupport_iD3_tau

/-- A global bound for `τ⁗`. -/
lemma exists_bound_iD3_tau :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2:ℝ) 2) (f := fun x => iteratedDeriv 3 Real.smoothTransition x)
    continuous_iD3_tau.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right (a := C) (b := (1:ℝ))), fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · have hx' : x ∈ Set.Icc (-2:ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hC x hx').trans (le_max_left _ _)
  · rw [iD3_tau_eq_zero (by norm_num) hx, norm_zero]
    exact le_trans zero_le_one (le_max_right (a := C) (b := (1:ℝ)))

/-- `‖τ⁗‖` has integral `≤ 4M`. -/
lemma integral_norm_iD3_tau_le {M : ℝ}
    (hM : ∀ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ ≤ M) :
    (∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖) ≤ 4 * M := by
  have hvan : ∀ x : ℝ, x ∉ Set.Ioc (-2:ℝ) 2 →
      ‖iteratedDeriv 3 Real.smoothTransition x‖ = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hxm : x ∉ Set.Icc (0:ℝ) 1 := by
      simp only [Set.mem_Icc, not_and_or, not_le]
      rcases hx with h | h
      · left; linarith
      · right; linarith
    rw [iD3_tau_eq_zero (by norm_num) hxm, norm_zero]
  rw [(MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hvan).symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2)]
  have hnonneg : (0:ℝ) ≤ ∫ x : ℝ in (-2:ℝ)..2,
      ‖iteratedDeriv 3 Real.smoothTransition x‖ :=
    intervalIntegral.integral_nonneg (μ := volume) (a := (-2:ℝ)) (b := 2) (by norm_num)
      (fun x _ => norm_nonneg _)
  have hnorm : ‖∫ x : ℝ in (-2:ℝ)..2, ‖iteratedDeriv 3 Real.smoothTransition x‖‖
      = ∫ x : ℝ in (-2:ℝ)..2, ‖iteratedDeriv 3 Real.smoothTransition x‖ :=
    by rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [← hnorm]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
    (f := fun x : ℝ => ‖iteratedDeriv 3 Real.smoothTransition x‖) (a := (-2:ℝ)) (b := 2)
    (fun x _ => ?_)).trans ?_
  · simpa using hM x
  · rw [show (2:ℝ) - (-2) = 4 by norm_num, abs_of_pos (by norm_num)]
    linarith

/-- Rescaled version of the previous bound. -/
lemma integral_norm_iD3_tau_comp_div (c b : ℝ) :
    ∫ u : ℝ, ‖iteratedDeriv 3 Real.smoothTransition ((u - b) / c)‖
      = |c| * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ := by
  have e1 : (fun u : ℝ => ‖iteratedDeriv 3 Real.smoothTransition ((u - b) / c)‖)
      = fun u => (fun y => ‖iteratedDeriv 3 Real.smoothTransition (y / c)‖) (u - b) := rfl
  rw [e1, integral_sub_right_eq_self (μ := volume)
    (f := fun y => ‖iteratedDeriv 3 Real.smoothTransition (y / c)‖) (g := b)]
  have h := Measure.integral_comp_div (fun y : ℝ => ‖iteratedDeriv 3 Real.smoothTransition y‖) c
  simp only [] at h
  rw [h]
  simp [smul_eq_mul]

/-- Reflected rescaled version of the previous bound. -/
lemma integral_norm_iD3_tau_comp_div_neg (c b : ℝ) :
    ∫ u : ℝ, ‖iteratedDeriv 3 Real.smoothTransition ((b - u) / c)‖
      = |c| * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ := by
  have e1 : (fun u : ℝ => ‖iteratedDeriv 3 Real.smoothTransition ((b - u) / c)‖)
      = fun u => (fun w => ‖iteratedDeriv 3 Real.smoothTransition ((-w) / c)‖) (u - b) := by
    funext u; congr 2; ring
  rw [e1, integral_sub_right_eq_self (μ := volume) (f := fun w => ‖iteratedDeriv 3 Real.smoothTransition ((-w) / c)‖) (g := b)]
  have e2 : (fun w : ℝ => ‖iteratedDeriv 3 Real.smoothTransition ((-w) / c)‖)
      = fun w => (fun z => ‖iteratedDeriv 3 Real.smoothTransition (z / c)‖) (-1 * w) := by
    funext w; congr 2; ring
  rw [e2]
  have h1 := Measure.integral_comp_mul_left (fun z : ℝ => ‖iteratedDeriv 3 Real.smoothTransition (z / c)‖) (-1)
  simp only [] at h1
  rw [h1]
  have h2 := Measure.integral_comp_div (fun y : ℝ => ‖iteratedDeriv 3 Real.smoothTransition y‖) c
  simp only [] at h2
  rw [h2]
  simp [smul_eq_mul]

/-! ## 3. The `L¹` bound for `σ_θ⁗` -/

/-- `σ_θ⁗` has `L¹` norm `O(θ⁻²)`, with explicit constant `8M`. -/
lemma integral_norm_iD3_sigma_le {θ M : ℝ} (hθ : 0 < θ) (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ ≤ M) :
    (∫ u : ℝ, ‖iteratedDeriv 3 (D4Test.sigma θ) u‖) ≤ (8 * M) * (θ ^ 2)⁻¹ := by
  have hF1 : Integrable
      (fun u : ℝ => ‖iteratedDeriv 3 Real.smoothTransition ((u - (1 - θ)) / θ)‖) :=
    (integrable_iD3_tau.norm).comp_div hθ.ne' |>.comp_sub_right (1 - θ)
  have hF2 : Integrable
      (fun u : ℝ => ‖iteratedDeriv 3 Real.smoothTransition (((2 + θ) - u) / θ)‖) := by
    have h1 : Integrable
        (fun u : ℝ => ‖iteratedDeriv 3 Real.smoothTransition ((u - (2 + θ)) / (-θ))‖) :=
      (integrable_iD3_tau.norm).comp_div (show (-θ) ≠ 0 by linarith) |>.comp_sub_right (2 + θ)
    have heq : (fun u : ℝ => ‖iteratedDeriv 3 Real.smoothTransition (((2 + θ) - u) / θ)‖)
        = fun u => ‖iteratedDeriv 3 Real.smoothTransition ((u - (2 + θ)) / (-θ))‖ := by
      funext u
      congr 1
      congr 1
      field_simp
      ring
    rw [heq]
    exact h1
  have hpt : ∀ u : ℝ, ‖iteratedDeriv 3 (D4Test.sigma θ) u‖ ≤
      (1 / θ) ^ 3 * ‖iteratedDeriv 3 Real.smoothTransition ((u - (1 - θ)) / θ)‖
      + (1 / θ) ^ 3 * ‖iteratedDeriv 3 Real.smoothTransition (((2 + θ) - u) / θ)‖ := by
    intro u
    rw [congrFun (iteratedDeriv_three_sigma hθ) u]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    have ha1 : ‖(1 / θ) ^ 3‖ = (1 / θ) ^ 3 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have ha2 : ‖(-(1 / θ)) ^ 3‖ = (1 / θ) ^ 3 := by
      rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by positivity)]
    rw [norm_mul, norm_mul, ha1, ha2]
  have hupper : Integrable (fun u : ℝ =>
      (1 / θ) ^ 3 * ‖iteratedDeriv 3 Real.smoothTransition ((u - (1 - θ)) / θ)‖
      + (1 / θ) ^ 3 * ‖iteratedDeriv 3 Real.smoothTransition (((2 + θ) - u) / θ)‖) :=
    (hF1.const_mul _).add (hF2.const_mul _)
  have hmain := integral_mono_of_nonneg (ae_of_all _ (fun u => norm_nonneg _)) hupper
    (ae_of_all _ hpt)
  have hval : (∫ u : ℝ, ((1 / θ) ^ 3 * ‖iteratedDeriv 3 Real.smoothTransition ((u - (1 - θ)) / θ)‖
      + (1 / θ) ^ 3 * ‖iteratedDeriv 3 Real.smoothTransition (((2 + θ) - u) / θ)‖))
      = (1 / θ) ^ 3 * (∫ u : ℝ, ‖iteratedDeriv 3 Real.smoothTransition ((u - (1 - θ)) / θ)‖)
        + (1 / θ) ^ 3 * (∫ u : ℝ, ‖iteratedDeriv 3 Real.smoothTransition (((2 + θ) - u) / θ)‖) := by
    rw [MeasureTheory.integral_add (hF1.const_mul _) (hF2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hval, integral_norm_iD3_tau_comp_div θ (1 - θ),
    integral_norm_iD3_tau_comp_div_neg θ (2 + θ), abs_of_pos hθ] at hmain
  refine hmain.trans ?_
  set I : ℝ := ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ with hIdef
  have hI : I ≤ 4 * M := integral_norm_iD3_tau_le hM
  have hkey : (1 / θ) ^ 3 * (θ * I) + (1 / θ) ^ 3 * (θ * I) = 2 * I * (θ ^ 2)⁻¹ := by
    field_simp
    ring
  rw [hkey]
  have hpos : (0:ℝ) < (θ ^ 2)⁻¹ := by positivity
  nlinarith [hI, hpos, hθ, hM0]

/-! ## 4. The complexified bump, its iterated derivatives, and `𝓕` -/

/-- Complexifying an `ℝ`-valued function commutes with `deriv`. -/
lemma deriv_ofReal_comp {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    deriv (fun u => (g u : ℂ)) = fun u => ((deriv g u : ℝ) : ℂ) := by
  funext u
  exact (HasDerivAt.ofReal_comp (hg.differentiableAt.hasDerivAt)).deriv

/-- Complexifying an `ℝ`-valued `C^∞` function commutes with all iterated derivatives. -/
lemma iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun u => ((f u : ℝ) : ℂ)) = fun u => ((iteratedDeriv n f u : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    show deriv (fun u => ((iteratedDeriv n f u : ℝ) : ℂ)) = _
    rw [deriv_ofReal_comp (hf.differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)))]
    funext u
    rw [iteratedDeriv_succ]

lemma contDiff_sigma_complex {θ : ℝ} :
    ContDiff ℝ ∞ (fun u : ℝ => (D4Test.sigma θ u : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (D4Test.contDiff_sigma θ)

/-- All iterated derivatives of the complexified bump vanish off `[1-θ, 2+θ]`. -/
lemma iteratedDeriv_sigma_complex_eq_zero {θ : ℝ} (hθ : 0 < θ) (n : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (1 - θ) (2 + θ)) :
    iteratedDeriv n (fun u : ℝ => (D4Test.sigma θ u : ℂ)) x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  have hev : (fun u : ℝ => (D4Test.sigma θ u : ℂ)) =ᶠ[nhds x] (fun _ => (0:ℂ)) := by
    rcases hx with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy
      simp [D4Test.sigma_eq_zero_of_le hθ (le_of_lt hy)]
    · filter_upwards [Ioi_mem_nhds h] with y hy
      simp [D4Test.sigma_eq_zero_of_ge hθ (le_of_lt hy)]
  rw [Filter.EventuallyEq.iteratedDeriv_eq n hev, iteratedDeriv_const]
  simp

lemma integrable_iteratedDeriv_sigma_complex {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    Integrable (iteratedDeriv n (fun u : ℝ => (D4Test.sigma θ u : ℂ))) := by
  have hcont : Continuous (iteratedDeriv n (fun u : ℝ => (D4Test.sigma θ u : ℂ))) :=
    (contDiff_sigma_complex (θ := θ)).continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
  refine hcont.integrable_of_hasCompactSupport ?_
  refine (isCompact_Icc (a := (1 - θ)) (b := (2 + θ))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra hmem
  exact hx (iteratedDeriv_sigma_complex_eq_zero hθ n hmem)

/-- The complexified iterated derivative is the complexification of the real one. -/
lemma iteratedDeriv_sigma_complex_coe {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => (D4Test.sigma θ u : ℂ))
      = fun u => ((iteratedDeriv n (D4Test.sigma θ) u : ℝ) : ℂ) := by
  rw [iteratedDeriv_ofReal (D4Test.contDiff_sigma θ) n]

/-- The `L¹` norm of the third derivative is the same for the complexification. -/
lemma integral_norm_iD3_sigma_complex {θ : ℝ} (hθ : 0 < θ) :
    (∫ u : ℝ, ‖iteratedDeriv 3 (fun u : ℝ => (D4Test.sigma θ u : ℂ)) u‖)
      = ∫ u : ℝ, ‖iteratedDeriv 3 (D4Test.sigma θ) u‖ := by
  rw [iteratedDeriv_sigma_complex_coe hθ]
  simp only [Complex.norm_real]

/-! ## 5. `σ̂` is `𝓕` at frequency `-ξ/(2π)`, and three integrations by parts -/

lemma sigmaHat_eq_fourier (θ ξ : ℝ) :
    sigmaHat θ ξ = 𝓕 (fun u : ℝ => (D4Test.sigma θ u : ℂ)) (-(ξ / (2 * Real.pi))) := by
  rw [sigmaHat, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have harg : ((-2 * Real.pi * u * (-(ξ / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I
      = Complex.I * (ξ : ℂ) * (u : ℂ) := by
    have hreal : -2 * Real.pi * u * (-(ξ / (2 * Real.pi))) = ξ * u := by
      field_simp
    rw [hreal]; push_cast; ring
  show (D4Test.sigma θ u : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))
      = Complex.exp (((-2 * Real.pi * u * (-(ξ / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I)
        • (D4Test.sigma θ u : ℂ)
  rw [harg, smul_eq_mul, mul_comm]

/-- Three integrations by parts: `‖𝓕 f w‖ (2π|w|)³ ≤ ‖f⁗‖₁`. -/
lemma fourier_norm_mul_cube_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hint : ∀ n : ℕ, Integrable (iteratedDeriv n f)) (w : ℝ) :
    ‖𝓕 f w‖ * (2 * Real.pi * |w|) ^ 3 ≤ ∫ x : ℝ, ‖iteratedDeriv 3 f x‖ := by
  have hfw := Real.fourier_iteratedDeriv (f := f) (N := ⊤) (n := 3) hf (fun n _ => hint n)
    le_top
  have hw3 : 𝓕 (iteratedDeriv 3 f) w = (2 * (Real.pi:ℂ) * Complex.I * (w:ℂ)) ^ 3 * 𝓕 f w := by
    rw [hfw]; simp [smul_eq_mul]
  have hcnorm : ‖(2 * (Real.pi:ℂ) * Complex.I * (w:ℂ)) ^ 3‖ = (2 * Real.pi * |w|) ^ 3 := by
    rw [norm_pow]
    congr 1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    have hpi : ‖(Real.pi:ℂ)‖ = Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hwv : ‖(w:ℂ)‖ = |w| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h2, hpi, hwv]
  have hnorm : ‖𝓕 (iteratedDeriv 3 f) w‖ ≤ ∫ x : ℝ, ‖iteratedDeriv 3 f x‖ := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ‖Complex.exp (((-2 * Real.pi * x * w : ℝ)) * Complex.I) • iteratedDeriv 3 f x‖
      = ‖iteratedDeriv 3 f x‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖𝓕 f w‖ * (2 * Real.pi * |w|) ^ 3
      = ‖𝓕 f w‖ * ‖(2 * (Real.pi:ℂ) * Complex.I * (w:ℂ)) ^ 3‖ := by rw [hcnorm]
    _ = ‖(2 * (Real.pi:ℂ) * Complex.I * (w:ℂ)) ^ 3 * 𝓕 f w‖ := by rw [norm_mul, mul_comm]
    _ = ‖𝓕 (iteratedDeriv 3 f) w‖ := by rw [hw3]
    _ ≤ ∫ x : ℝ, ‖iteratedDeriv 3 f x‖ := hnorm

/-- Divided form of the previous bound. -/
lemma fourier_le_deriv_three {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hint : ∀ n : ℕ, Integrable (iteratedDeriv n f)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 f w‖ ≤ (∫ x : ℝ, ‖iteratedDeriv 3 f x‖) / (2 * Real.pi * |w|) ^ 3 := by
  have hpos : (0:ℝ) < (2 * Real.pi * |w|) ^ 3 := by
    have : 0 < |w| := abs_pos.mpr hw
    positivity
  rw [le_div_iff₀ hpos]
  exact fourier_norm_mul_cube_le hf hint w

/-! ## 6. The two bounds -/

/-- An explicit constant: `8` times a global bound for `τ⁗`. -/
noncomputable def Csigma : ℝ := 8 * Classical.choose exists_bound_iD3_tau

lemma Csigma_pos : 0 < Csigma := by
  have h := (Classical.choose_spec exists_bound_iD3_tau).1
  unfold Csigma
  positivity

lemma Csigma_spec : ∀ x : ℝ,
    ‖iteratedDeriv 3 Real.smoothTransition x‖ ≤ Classical.choose exists_bound_iD3_tau :=
  (Classical.choose_spec exists_bound_iD3_tau).2

/-- **The cubic decay of `σ̂_θ`.**  For `0 < θ < 1/2` and `ξ ≠ 0`,
`‖σ̂_θ(ξ)‖ ≤ C_σ θ⁻² |ξ|⁻³`. -/
theorem norm_sigmaHat_le_cubic {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2) {ξ : ℝ}
    (hξ : ξ ≠ 0) :
    ‖sigmaHat θ ξ‖ ≤ Csigma * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ) := by
  set M : ℝ := Classical.choose exists_bound_iD3_tau with hMdef
  have hM0 : 0 ≤ M := le_of_lt (Classical.choose_spec exists_bound_iD3_tau).1
  have hMspec : ∀ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ ≤ M :=
    (Classical.choose_spec exists_bound_iD3_tau).2
  have hw : (-(ξ / (2 * Real.pi))) ≠ 0 := by
    simp only [neg_div, neg_ne_zero]
    exact div_ne_zero hξ (by positivity)
  have hdiff : ContDiff ℝ ∞ (fun u : ℝ => (D4Test.sigma θ u : ℂ)) := contDiff_sigma_complex
  have hint : ∀ n : ℕ,
      Integrable (iteratedDeriv n (fun u : ℝ => (D4Test.sigma θ u : ℂ))) :=
    fun n => integrable_iteratedDeriv_sigma_complex hθ n
  have h1 : sigmaHat θ ξ = 𝓕 (fun u : ℝ => (D4Test.sigma θ u : ℂ)) (-(ξ / (2 * Real.pi))) :=
    sigmaHat_eq_fourier θ ξ
  have h2 := fourier_le_deriv_three hdiff hint hw
  have h4 : (2 * Real.pi * |(-(ξ / (2 * Real.pi)))|) ^ 3 = |ξ| ^ 3 := by
    rw [abs_neg, abs_div]
    have hpi : (0:ℝ) < 2 * Real.pi := by positivity
    rw [abs_of_pos hpi]
    field_simp
  rw [h4] at h2
  have h3 : (∫ x : ℝ, ‖iteratedDeriv 3 (fun u : ℝ => (D4Test.sigma θ u : ℂ)) x‖)
      ≤ (8 * M) * (θ ^ 2)⁻¹ := by
    rw [integral_norm_iD3_sigma_complex hθ]
    exact integral_norm_iD3_sigma_le hθ hM0 hMspec
  rw [h1]
  refine h2.trans ?_
  have hz : |ξ| ^ (-3 : ℤ) = (|ξ| ^ 3)⁻¹ := by
    have h3 : ((-3:ℤ)) = -((3:ℕ):ℤ) := by norm_num
    rw [h3, zpow_neg, zpow_natCast]
  rw [hz, div_eq_mul_inv]
  have hC : Csigma = 8 * M := by unfold Csigma; rw [← hMdef]
  rw [hC]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-! ## 7. The bounds in the sign convention of `D4.ft`, and at `θ = θ_T` -/

/-- `D4.ft` is `sigmaHat` at the opposite frequency. -/
lemma ft_eq_sigmaHat (θ ξ : ℝ) : D4.ft (D4Test.sigma θ) ξ = sigmaHat θ (-ξ) := by
  rw [D4.ft, sigmaHat]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only []
  have harg : (((-(ξ * u)) : ℝ) : ℂ) * Complex.I = Complex.I * ((-ξ : ℝ) : ℂ) * (u : ℂ) := by
    push_cast; try ring
  rw [harg]

lemma norm_ft_sigma_le_mass {θ : ℝ} (hθ : 0 < θ) (ξ : ℝ) :
    ‖D4.ft (D4Test.sigma θ) ξ‖ ≤ 1 + 2 * θ := by
  rw [ft_eq_sigmaHat]
  exact norm_sigmaHat_le_mass hθ (-ξ)

theorem norm_ft_sigma_le_two {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (ξ : ℝ) :
    ‖D4.ft (D4Test.sigma θ) ξ‖ ≤ 2 := by
  rw [ft_eq_sigmaHat]
  exact norm_sigmaHat_le_two hθ hθ2 (-ξ)

theorem norm_ft_sigma_le_cubic {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖D4.ft (D4Test.sigma θ) ξ‖ ≤ Csigma * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ) := by
  rw [ft_eq_sigmaHat]
  have h := norm_sigmaHat_le_cubic hθ hθ2 (neg_ne_zero.mpr hξ)
  rwa [abs_neg] at h

/-- The cubic bound at `θ = θ_T = (log T)^{-1/8}`, in the exact shape that
`D4.smooth_window_bound` consumes (`θ^{-2} = (log T)^{1/4}`). -/
theorem norm_sigmaHat_thetaT_le_cubic {T : ℝ} (hL : 0 < Real.log T)
    (hθ2 : D4.thetaT T < 1 / 2) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖sigmaHat (D4.thetaT T) ξ‖ ≤ Csigma * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) := by
  have hθ : 0 < D4.thetaT T := by
    rw [D4.thetaT]; exact Real.rpow_pos_of_pos hL _
  have h := norm_sigmaHat_le_cubic hθ hθ2 hξ
  rwa [D4.thetaT_factor hL] at h

theorem norm_ft_sigma_thetaT_le_cubic {T : ℝ} (hL : 0 < Real.log T)
    (hθ2 : D4.thetaT T < 1 / 2) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖D4.ft (D4Test.sigma (D4.thetaT T)) ξ‖ ≤ Csigma * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) := by
  rw [ft_eq_sigmaHat]
  have h := norm_sigmaHat_thetaT_le_cubic hL hθ2 (neg_ne_zero.mpr hξ)
  rwa [abs_neg] at h

/-! ### Axiom certificate -/

#print axioms SigmaFourier.norm_sigmaHat_le_mass
#print axioms SigmaFourier.norm_sigmaHat_le_two
#print axioms SigmaFourier.norm_sigmaHat_le_cubic
#print axioms SigmaFourier.norm_sigmaHat_thetaT_le_cubic
#print axioms SigmaFourier.norm_ft_sigma_le_two
#print axioms SigmaFourier.norm_ft_sigma_le_cubic
#print axioms SigmaFourier.Csigma_pos

end
end SigmaFourier
