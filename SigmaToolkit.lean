import Mathlib
open MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace D4

/-!
# The smooth bump `σ_ε` of Proposition 11, and the Fourier decay of `σ̂_ε`

Proposition 11 of Heap–Rodgers–Sahay needs one analytic input that is independent of every
arithmetic object: for the bump

  `σ_ε(t) = Ψ((t-(1-ε))/ε) · Ψ(((2+ε)-t)/ε)`  (`Ψ = Real.smoothTransition`),

which is `1` on `[1,2]` and `0` off `[1-ε,2+ε]`, the Fourier transform
`σ̂_ε(ξ) = ∫ σ_ε(u) e^{iξu} du` decays faster than any power of `1/|ξ|`.

The decay is proved the way the paper uses it: `k` integrations by parts.  Nothing here mentions
`T`, `ν` or `μ`; the translation of `σ̂_ε(T·log r)` into `1/(1+T|log r|)^k` is the caller's
business.

## Main results

* `D4.sigma_eq_one`, `D4.sigma_eq_zero_of_le`, `D4.sigma_eq_zero_of_ge` — the pointwise shape;
* `D4.sigmaHat` — `σ̂_ε(ξ) = ∫_{1-ε}^{2+ε} σ_ε(u) e^{iξu} du`;
* `D4.exists_sigmaHat_decay` — for every `k` there is `C` with `‖σ̂_ε(ξ)‖ ≤ C / (1+|ξ|)^k`;
* `D4.exists_integral_sigma_mul_osc_bound` — the same decay for the exponentials actually summed in
  Proposition 11, rescaled to the window `[T(1-ε), T(2+ε)]`:
  `‖∫_{T(1-ε)}^{T(2+ε)} σ_ε(t/T) e^{iξt} dt‖ ≤ C·T/(1+|Tξ|)^k`.
-/

/-! ## 1. The bump and its pointwise properties -/

/-- The bump of Proposition 11: `1` on `[1,2]`, `0` off `[1-ε, 2+ε]`, `C^∞`, values in `[0,1]`. -/
noncomputable def sigma (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (1 - ε)) / ε) * Real.smoothTransition (((2 + ε) - t) / ε)

lemma contDiff_sigma (ε : ℝ) : ContDiff ℝ ∞ (sigma ε) := by
  unfold sigma
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

lemma continuous_sigma (ε : ℝ) : Continuous (sigma ε) := (contDiff_sigma ε).continuous

lemma sigma_nonneg (ε t : ℝ) : 0 ≤ sigma ε t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma sigma_le_one (ε t : ℝ) : sigma ε t ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((t - (1 - ε)) / ε)
  have h2 := Real.smoothTransition.le_one (((2 + ε) - t) / ε)
  have h3 := Real.smoothTransition.nonneg (((2 + ε) - t) / ε)
  calc sigma ε t ≤ 1 * 1 := mul_le_mul h1 h2 h3 (by norm_num)
    _ = 1 := by ring

lemma abs_sigma_le_one (ε t : ℝ) : |sigma ε t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sigma_nonneg ε t], sigma_le_one ε t⟩

lemma sigma_eq_one {ε t : ℝ} (hε : 0 < ε) (h1 : 1 ≤ t) (h2 : t ≤ 2) : sigma ε t = 1 := by
  unfold sigma
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith), mul_one]

lemma sigma_eq_zero_of_le {ε t : ℝ} (hε : 0 < ε) (h : t ≤ 1 - ε) : sigma ε t = 0 := by
  have hz : Real.smoothTransition ((t - (1 - ε)) / ε) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε))
  unfold sigma
  rw [hz, zero_mul]

lemma sigma_eq_zero_of_ge {ε t : ℝ} (hε : 0 < ε) (h : 2 + ε ≤ t) : sigma ε t = 0 := by
  have hz : Real.smoothTransition (((2 + ε) - t) / ε) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε))
  unfold sigma
  rw [hz, mul_zero]

/-- The support of `σ_ε` is contained in `[1-ε, 2+ε]`. -/
lemma sigma_eq_zero_of_notMem {ε t : ℝ} (hε : 0 < ε) (h : t ∉ Set.Icc (1 - ε) (2 + ε)) :
    sigma ε t = 0 := by
  have h' : ¬((1 - ε) ≤ t ∧ t ≤ 2 + ε) := by simpa [Set.mem_Icc] using h
  rcases not_and_or.mp h' with h1 | h2
  · exact sigma_eq_zero_of_le hε (by linarith [not_le.mp h1])
  · exact sigma_eq_zero_of_ge hε (by linarith [not_le.mp h2])

/-- `σ_ε = 0` on a neighbourhood of any `t < 1-ε` (so all its derivatives vanish there). -/
lemma sigma_eventuallyEq_zero_of_lt {ε t : ℝ} (hε : 0 < ε) (h : t < 1 - ε) :
    sigma ε =ᶠ[𝓝 t] 0 := by
  filter_upwards [isOpen_Iio.mem_nhds h] with s hs
  exact sigma_eq_zero_of_le hε (le_of_lt hs)

/-- `σ_ε = 0` on a neighbourhood of any `t > 2+ε`. -/
lemma sigma_eventuallyEq_zero_of_gt {ε t : ℝ} (hε : 0 < ε) (h : 2 + ε < t) :
    sigma ε =ᶠ[𝓝 t] 0 := by
  filter_upwards [isOpen_Ioi.mem_nhds h] with s hs
  exact sigma_eq_zero_of_ge hε (le_of_lt hs)

/-! ## 2. The complexified bump, and vanishing of all its iterated derivatives off the support -/

/-- The complexified bump `t ↦ (σ_ε t : ℂ)`: this is the function the Fourier integral sees. -/
noncomputable def sigmaC (ε : ℝ) : ℝ → ℂ := fun t => (sigma ε t : ℂ)

lemma contDiff_sigmaC (ε : ℝ) : ContDiff ℝ ∞ (sigmaC ε) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_sigma ε)

lemma continuous_sigmaC (ε : ℝ) : Continuous (sigmaC ε) := (contDiff_sigmaC ε).continuous

lemma iteratedDeriv_sigmaC_eq_zero_of_lt {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t : ℝ}
    (h : t < 1 - ε) : iteratedDeriv k (sigmaC ε) t = 0 := by
  have hev : sigmaC ε =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
    filter_upwards [isOpen_Iio.mem_nhds h] with s hs
    simp only [sigmaC, sigma_eq_zero_of_le hε (le_of_lt hs), Complex.ofReal_zero]
  rw [hev.iteratedDeriv_eq k]
  simp

lemma iteratedDeriv_sigmaC_eq_zero_of_gt {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t : ℝ}
    (h : 2 + ε < t) : iteratedDeriv k (sigmaC ε) t = 0 := by
  have hev : sigmaC ε =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds h] with s hs
    simp only [sigmaC, sigma_eq_zero_of_ge hε (le_of_lt hs), Complex.ofReal_zero]
  rw [hev.iteratedDeriv_eq k]
  simp

/-! ## 3. The oscillation `e^{iξt}` -/

/-- `e^{iξt}` as a function of `t`. -/
noncomputable def osc (ξ : ℝ) : ℝ → ℂ := fun t => Complex.exp (((ξ : ℂ) * Complex.I) * (t : ℂ))

lemma norm_osc (ξ t : ℝ) : ‖osc ξ t‖ = 1 := by
  have h : ((ξ : ℂ) * Complex.I) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [osc, h]
  exact Complex.norm_exp_ofReal_mul_I (ξ * t)

lemma continuous_osc (ξ : ℝ) : Continuous (osc ξ) := by
  unfold osc
  fun_prop

lemma hasDerivAt_osc (ξ t : ℝ) : HasDerivAt (osc ξ) (((ξ : ℂ) * Complex.I) * osc ξ t) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((ξ : ℂ) * Complex.I) * (s : ℂ)) ((ξ : ℂ) * Complex.I) t := by
    have h2 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    simpa using h2.const_mul ((ξ : ℂ) * Complex.I)
  have h3 : HasDerivAt (fun s : ℝ => Complex.exp (((ξ : ℂ) * Complex.I) * (s : ℂ)))
      (Complex.exp (((ξ : ℂ) * Complex.I) * (t : ℂ)) * ((ξ : ℂ) * Complex.I)) t := h1.cexp
  have hfun : (fun s : ℝ => Complex.exp (((ξ : ℂ) * Complex.I) * (s : ℂ))) = osc ξ := rfl
  rw [hfun] at h3
  convert h3 using 1
  simp [osc]
  ring

/-! ## 4. The Fourier transform of the bump -/

/-- `σ̂_ε(ξ) = ∫ σ_ε(u) e^{iξu} du`, the integral extended over the support `[1-ε, 2+ε]`. -/
noncomputable def sigmaHat (ε ξ : ℝ) : ℂ :=
  ∫ t in (1 - ε)..(2 + ε), sigmaC ε t * osc ξ t

lemma continuous_integrand (ε ξ : ℝ) : Continuous fun t : ℝ => sigmaC ε t * osc ξ t :=
  (continuous_sigmaC ε).mul (continuous_osc ξ)

/-- The same integral over a padded interval `[-ε, 3+ε]`; `σ_ε` vanishes on the padding, so this
is the form on which integration by parts is performed (all derivatives then vanish at both
endpoints). -/
lemma sigmaHat_eq_padded {ε ξ : ℝ} (hε : 0 < ε) :
    sigmaHat ε ξ = ∫ t in (-ε)..(3 + ε), sigmaC ε t * osc ξ t := by
  have hcont := continuous_integrand ε ξ
  have hleft : ∫ t in (-ε)..(1 - ε), sigmaC ε t * osc ξ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    have ht2 : t ≤ 1 - ε := by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact ht.2
    simp [sigmaC, sigma_eq_zero_of_le hε ht2]
  have hright : ∫ t in (2 + ε)..(3 + ε), sigmaC ε t * osc ξ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    have ht1 : 2 + ε ≤ t := by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact ht.1
    simp [sigmaC, sigma_eq_zero_of_ge hε ht1]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun t => sigmaC ε t * osc ξ t)
    (a := -ε) (b := 1 - ε) (c := 2 + ε) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun t => sigmaC ε t * osc ξ t)
    (a := -ε) (b := 2 + ε) (c := 3 + ε) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [hleft, zero_add] at hadj1
  rw [hright, add_zero] at hadj2
  rw [sigmaHat]
  change (∫ x in (1 - ε)..(2 + ε), (fun t => sigmaC ε t * osc ξ t) x)
    = ∫ x in (-ε)..(3 + ε), (fun t => sigmaC ε t * osc ξ t) x
  exact hadj1.trans hadj2

/-! ## 5. Integration by parts for the Fourier integral

One step: if `f` is `C^∞` and `f a = f b = 0`, then

`∫_a^b e^{iξt} f(t) dt = -(iξ)⁻¹ ∫_a^b e^{iξt} f'(t) dt`.

Iterating `k` times and bounding by `∫ ‖f^{(k)}‖` gives the decay used in Proposition 11.
-/

lemma fourier_ibp_step {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b ξ : ℝ}
    (hfa : f a = 0) (hfb : f b = 0) (hξ : ξ ≠ 0) :
    ∫ t in a..b, osc ξ t * f t
      = -(((ξ : ℂ) * Complex.I)⁻¹) * ∫ t in a..b, osc ξ t * deriv f t := by
  have hc : ((ξ : ℂ) * Complex.I) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Complex.I_ne_zero, or_false]
    exact_mod_cast hξ
  have hd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hcf : Continuous f := hf.continuous
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => f s * osc ξ s) (osc ξ t * (deriv f t + ((ξ : ℂ) * Complex.I) * f t)) t := by
    intro t _
    have h1 : HasDerivAt f (deriv f t) t :=
      ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
    have h2 : HasDerivAt (osc ξ) (((ξ : ℂ) * Complex.I) * osc ξ t) t := hasDerivAt_osc ξ t
    have h3 := h1.mul h2
    convert h3 using 1
    ring
  have hcont : Continuous
      (fun t : ℝ => osc ξ t * (deriv f t + ((ξ : ℂ) * Complex.I) * f t)) :=
    (continuous_osc ξ).mul (hd.add (continuous_const.mul hcf))
  have hFTOC : ∫ t in a..b, osc ξ t * (deriv f t + ((ξ : ℂ) * Complex.I) * f t)
      = f b * osc ξ b - f a * osc ξ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  have hzero : f b * osc ξ b - f a * osc ξ a = 0 := by rw [hfa, hfb]; ring
  rw [hzero] at hFTOC
  have hsplit : ∫ t in a..b, osc ξ t * (deriv f t + ((ξ : ℂ) * Complex.I) * f t)
      = (∫ t in a..b, osc ξ t * deriv f t)
        + ((ξ : ℂ) * Complex.I) * ∫ t in a..b, osc ξ t * f t := by
    have hpt : ∀ t : ℝ, osc ξ t * (deriv f t + ((ξ : ℂ) * Complex.I) * f t)
        = osc ξ t * deriv f t + ((ξ : ℂ) * Complex.I) * (osc ξ t * f t) := fun t => by ring
    simp only [hpt]
    have hg1 : IntervalIntegrable (fun t : ℝ => osc ξ t * deriv f t) volume a b :=
      ((continuous_osc ξ).mul hd).intervalIntegrable a b
    have hg2 : IntervalIntegrable (fun t : ℝ => ((ξ : ℂ) * Complex.I) * (osc ξ t * f t))
        volume a b := (continuous_const.mul ((continuous_osc ξ).mul hcf)).intervalIntegrable a b
    rw [intervalIntegral.integral_add hg1 hg2, intervalIntegral.integral_const_mul]
  rw [hsplit] at hFTOC
  have hkey : ((ξ : ℂ) * Complex.I) * ∫ t in a..b, osc ξ t * f t
      = -(∫ t in a..b, osc ξ t * deriv f t) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hFTOC
  calc ∫ t in a..b, osc ξ t * f t
      = ((ξ : ℂ) * Complex.I)⁻¹ * (((ξ : ℂ) * Complex.I) * ∫ t in a..b, osc ξ t * f t) := by
        rw [inv_mul_cancel_left₀ hc]
    _ = ((ξ : ℂ) * Complex.I)⁻¹ * (-(∫ t in a..b, osc ξ t * deriv f t)) := by rw [hkey]
    _ = -(((ξ : ℂ) * Complex.I)⁻¹) * ∫ t in a..b, osc ξ t * deriv f t := by ring

lemma fourier_ibp_step_norm {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b ξ : ℝ}
    (hfa : f a = 0) (hfb : f b = 0) (hξ : ξ ≠ 0) :
    ‖∫ t in a..b, osc ξ t * f t‖ ≤ |ξ|⁻¹ * ‖∫ t in a..b, osc ξ t * deriv f t‖ := by
  rw [fourier_ibp_step hf hfa hfb hξ, norm_mul, norm_neg]
  have hcn : ‖(((ξ : ℂ) * Complex.I))⁻¹‖ = |ξ|⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hcn]

/-- `k`-fold integration by parts: for `C^∞` `f` whose first `k` derivatives all vanish at `a`
and at `b`, the `k`-th Fourier integral is bounded by `∫ ‖f^{(k)}‖ / |ξ|^k`. -/
theorem fourier_decay_aux (k : ℕ) : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {a b ξ : ℝ}, a ≤ b → ξ ≠ 0 →
    (∀ i ≤ k, iteratedDeriv i f a = 0) → (∀ i ≤ k, iteratedDeriv i f b = 0) →
    ‖∫ t in a..b, osc ξ t * f t‖ * |ξ| ^ k ≤ ∫ t in a..b, ‖iteratedDeriv k f t‖ := by
  induction k with
  | zero =>
    intro f _hf a b ξ hab _hξ _ha _hb
    rw [pow_zero, mul_one, iteratedDeriv_zero]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm hab) (le_of_eq ?_)
    simp_rw [norm_mul, norm_osc, one_mul]
  | succ k ih =>
    intro f hf a b ξ hab hξ ha hb
    have hfa : f a = 0 := by
      have := ha 0 (Nat.zero_le (k + 1))
      simpa using this
    have hfb : f b = 0 := by
      have := hb 0 (Nat.zero_le (k + 1))
      simpa using this
    have hstep := fourier_ibp_step_norm hf hfa hfb hξ
    have hfd : ContDiff ℝ ∞ (deriv f) := hf.deriv'
    have ha' : ∀ i ≤ k, iteratedDeriv i (deriv f) a = 0 := by
      intro i hi
      rw [← iteratedDeriv_succ']
      exact ha (i + 1) (Nat.succ_le_succ hi)
    have hb' : ∀ i ≤ k, iteratedDeriv i (deriv f) b = 0 := by
      intro i hi
      rw [← iteratedDeriv_succ']
      exact hb (i + 1) (Nat.succ_le_succ hi)
    have hih := ih hfd hab hξ ha' hb'
    have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ |ξ| ^ (k + 1))
    have heq : (|ξ|⁻¹ * ‖∫ t in a..b, osc ξ t * deriv f t‖) * |ξ| ^ (k + 1)
        = ‖∫ t in a..b, osc ξ t * deriv f t‖ * |ξ| ^ k := by
      rw [pow_succ]
      field_simp
    calc ‖∫ t in a..b, osc ξ t * f t‖ * |ξ| ^ (k + 1)
        ≤ (|ξ|⁻¹ * ‖∫ t in a..b, osc ξ t * deriv f t‖) * |ξ| ^ (k + 1) := hmul
      _ = ‖∫ t in a..b, osc ξ t * deriv f t‖ * |ξ| ^ k := heq
      _ ≤ ∫ t in a..b, ‖iteratedDeriv k (deriv f) t‖ := hih
      _ = ∫ t in a..b, ‖iteratedDeriv (k + 1) f t‖ := by simp only [iteratedDeriv_succ']

/-! ## 6. The decay of `σ̂_ε` -/

/-- **Fourier decay of the bump.** For every `k` there is `C = C(ε,k)` with
`‖σ̂_ε(ξ)‖ ≤ C / (1+|ξ|)^k` for all `ξ`. -/
theorem exists_sigmaHat_decay (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ‖sigmaHat ε ξ‖ ≤ C / (1 + |ξ|) ^ k := by
  set A : ℝ := ∫ t in (-ε)..(3 + ε), ‖sigmaC ε t‖ with hA
  set B : ℝ := ∫ t in (-ε)..(3 + ε), ‖iteratedDeriv k (sigmaC ε) t‖ with hB
  have hA0 : 0 ≤ A := by
    rw [hA]; exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => norm_nonneg _)
  have hB0 : 0 ≤ B := by
    rw [hB]; exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => norm_nonneg _)
  refine ⟨2 ^ k * (max A B + 1), by positivity, ?_⟩
  intro ξ
  have hcomm : (∫ t in (-ε)..(3 + ε), sigmaC ε t * osc ξ t)
      = ∫ t in (-ε)..(3 + ε), osc ξ t * sigmaC ε t :=
    intervalIntegral.integral_congr (fun t _ => by ring)
  have hnorm : ‖sigmaHat ε ξ‖ ≤ max A B := by
    rw [sigmaHat_eq_padded (ε := ε) (ξ := ξ) hε, hcomm]
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith)) ?_
    have hpt : ∀ t : ℝ, ‖osc ξ t * sigmaC ε t‖ = ‖sigmaC ε t‖ := by
      intro t; rw [norm_mul, norm_osc, one_mul]
    simp only [hpt]
    rw [← hA]
    exact le_max_left A B
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt |ξ| 1 with hsmall | hlarge
  · have h2 : (1 + |ξ|) ^ k ≤ 2 ^ k := by
      have h1 : 1 + |ξ| ≤ 2 := by linarith
      exact pow_le_pow_left₀ (by positivity) h1 k
    have hstep1 : ‖sigmaHat ε ξ‖ * (1 + |ξ|) ^ k ≤ max A B * 2 ^ k :=
      mul_le_mul hnorm h2 (by positivity) (le_trans hB0 (le_max_right A B))
    have hstep2 : max A B * 2 ^ k ≤ (max A B + 1) * 2 ^ k :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [hstep1, hstep2]
  · have hξ : ξ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlarge
      linarith
    have hdec : ‖sigmaHat ε ξ‖ * |ξ| ^ k ≤ B := by
      have ha : ∀ i ≤ k, iteratedDeriv i (sigmaC ε) (-ε) = 0 :=
        fun i _ => iteratedDeriv_sigmaC_eq_zero_of_lt hε i (by linarith)
      have hb : ∀ i ≤ k, iteratedDeriv i (sigmaC ε) (3 + ε) = 0 :=
        fun i _ => iteratedDeriv_sigmaC_eq_zero_of_gt hε i (by linarith)
      have h := fourier_decay_aux k (contDiff_sigmaC ε) (a := -ε) (b := 3 + ε) (ξ := ξ)
        (by linarith) hξ ha hb
      have h1 : ‖∫ t in (-ε)..(3 + ε), osc ξ t * sigmaC ε t‖ = ‖sigmaHat ε ξ‖ := by
        rw [← hcomm, ← sigmaHat_eq_padded (ε := ε) (ξ := ξ) hε]
      rw [h1, ← hB] at h
      exact h
    have hpk : (1 + |ξ|) ^ k ≤ 2 ^ k * |ξ| ^ k := by
      have h1 : 1 + |ξ| ≤ 2 * |ξ| := by linarith
      calc (1 + |ξ|) ^ k ≤ (2 * |ξ|) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = 2 ^ k * |ξ| ^ k := mul_pow 2 |ξ| k
    have hstep1 : ‖sigmaHat ε ξ‖ * (1 + |ξ|) ^ k ≤ ‖sigmaHat ε ξ‖ * (2 ^ k * |ξ| ^ k) :=
      mul_le_mul_of_nonneg_left hpk (norm_nonneg _)
    have hstep2 : ‖sigmaHat ε ξ‖ * (2 ^ k * |ξ| ^ k) = 2 ^ k * (‖sigmaHat ε ξ‖ * |ξ| ^ k) := by
      ring
    have hstep3 : 2 ^ k * (‖sigmaHat ε ξ‖ * |ξ| ^ k) ≤ 2 ^ k * B :=
      mul_le_mul_of_nonneg_left hdec (by positivity)
    have hstep4 : 2 ^ k * B ≤ 2 ^ k * (max A B + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_max_right A B]) (by positivity)
    linarith [hstep1, hstep2, hstep3, hstep4]

/-- **The decay in the form Proposition 11 uses it.** With the window `[T(1-ε), T(2+ε)]` and the
frequency `ξ`, the rescaled Fourier transform obeys the same bound with argument `T·ξ`. -/
theorem exists_integral_sigma_mul_osc_bound (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ ξ : ℝ,
      ‖∫ t in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (t / T) * osc ξ t‖
        ≤ C * T / (1 + |T * ξ|) ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_sigmaHat_decay ε hε k
  refine ⟨C, hC0, ?_⟩
  intro T hT ξ
  have hTne : T ≠ 0 := ne_of_gt hT
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hTne
  have hosc : ∀ t : ℝ, osc (T * ξ) (t / T) = osc ξ t := by
    intro t
    simp only [osc]
    congr 1
    push_cast
    field_simp
  have hsub := intervalIntegral.integral_comp_div
    (f := fun u : ℝ => sigmaC ε u * osc (T * ξ) u)
    (a := T * (1 - ε)) (b := T * (2 + ε)) (c := T) hTne
  have h1 : T * (1 - ε) / T = 1 - ε := by field_simp
  have h2 : T * (2 + ε) / T = 2 + ε := by field_simp
  rw [Complex.real_smul, h1, h2] at hsub
  have hlhs : (∫ x in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (x / T) * osc (T * ξ) (x / T))
      = ∫ x in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (x / T) * osc ξ x :=
    intervalIntegral.integral_congr (fun x _ => by rw [hosc])
  rw [hlhs] at hsub
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have hval : (∫ u in (1 - ε)..(2 + ε), sigmaC ε u * osc (T * ξ) u) = sigmaHat ε (T * ξ) := rfl
  rw [hval]
  calc T * ‖sigmaHat ε (T * ξ)‖ ≤ T * (C / (1 + |T * ξ|) ^ k) :=
        mul_le_mul_of_nonneg_left (hC (T * ξ)) (le_of_lt hT)
    _ = C * T / (1 + |T * ξ|) ^ k := by ring

/-- The mean-value form: `‖(1/T)∫_{T(1-ε)}^{T(2+ε)} σ_ε(t/T) e^{iξt} dt‖ ≤ C / (1+|Tξ|)^k`. -/
theorem exists_mean_sigma_mul_osc_bound (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ ξ : ℝ,
      ‖((1 / T : ℝ) : ℂ) * ∫ t in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (t / T) * osc ξ t‖
        ≤ C / (1 + |T * ξ|) ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sigma_mul_osc_bound ε hε k
  refine ⟨C, hC0, ?_⟩
  intro T hT ξ
  have hinv : ‖((1 / T : ℝ) : ℂ)‖ = 1 / T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
  rw [norm_mul, hinv]
  have h := hC T hT ξ
  calc (1 / T) * ‖∫ t in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (t / T) * osc ξ t‖
      ≤ (1 / T) * (C * T / (1 + |T * ξ|) ^ k) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = C / (1 + |T * ξ|) ^ k := by
        field_simp


/-! ## 7. The comparison with the indicator of `[1,2]` (step (15) of Proposition 11) -/

lemma norm_sigmaC_le_one (ε t : ℝ) : ‖sigmaC ε t‖ ≤ 1 := by
  rw [sigmaC, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sigma_le_one ε t

/-- The elementary bound behind the comparison: `‖∫ σ_ε(t/T) f‖ ≤ ∫ ‖f‖`. -/
lemma integral_norm_sigmaC_mul_le {f : ℝ → ℂ} (hf : Continuous f) {ε T a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, sigmaC ε (t / T) * f t‖ ≤ ∫ t in a..b, ‖f t‖ := by
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm hab) ?_
  have hcont : Continuous fun t : ℝ => ‖sigmaC ε (t / T) * f t‖ :=
    (((continuous_sigmaC ε).comp (by fun_prop : Continuous fun t : ℝ => t / T)).mul hf).norm
  refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
    (hf.norm.intervalIntegrable a b) (fun t _ => ?_)
  rw [norm_mul]
  calc ‖sigmaC ε (t / T)‖ * ‖f t‖ ≤ 1 * ‖f t‖ :=
        mul_le_mul_of_nonneg_right (norm_sigmaC_le_one ε (t / T)) (norm_nonneg _)
    _ = ‖f t‖ := one_mul _

/-- **Step (15) of Proposition 11.** `σ_ε = 1` on `[T,2T]`, so the difference between
`∫ σ_ε(t/T) f` (over the support window) and `∫_T^{2T} f` is carried by the two side strips
`[T(1-ε),T]` and `[2T,T(2+ε)]`, where `0 ≤ σ_ε ≤ 1`. -/
theorem integral_sigmaC_mul_sub_le {f : ℝ → ℂ} (hf : Continuous f) {ε T : ℝ}
    (hε0 : 0 < ε) (hT : 0 < T) :
    ‖(∫ t in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (t / T) * f t)
        - (∫ t in T..(2 * T), f t)‖
      ≤ (∫ t in (T * (1 - ε))..T, ‖f t‖) + (∫ t in (2 * T)..(T * (2 + ε)), ‖f t‖) := by
  have hg : Continuous fun t : ℝ => sigmaC ε (t / T) * f t :=
    ((continuous_sigmaC ε).comp (by fun_prop : Continuous fun t : ℝ => t / T)).mul hf
  have hmid : (∫ t in T..(2 * T), sigmaC ε (t / T) * f t) = ∫ t in T..(2 * T), f t := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    have h1 : 1 ≤ t / T := by rw [le_div_iff₀ hT]; linarith [ht.1]
    have h2 : t / T ≤ 2 := by rw [div_le_iff₀ hT]; linarith [ht.2]
    simp [sigmaC, sigma_eq_one hε0 h1 h2]
  have hA := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => sigmaC ε (t / T) * f t) (a := T * (1 - ε)) (b := T) (c := 2 * T)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hB := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => sigmaC ε (t / T) * f t) (a := T * (1 - ε)) (b := 2 * T)
    (c := T * (2 + ε)) (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hdiff : (∫ t in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (t / T) * f t)
      - (∫ t in T..(2 * T), f t)
      = (∫ t in (T * (1 - ε))..T, sigmaC ε (t / T) * f t)
        + (∫ t in (2 * T)..(T * (2 + ε)), sigmaC ε (t / T) * f t) := by
    rw [← hmid, ← hB, ← hA]
    ring
  rw [hdiff]
  refine le_trans (norm_add_le _ _) ?_
  have hleft : ‖∫ t in (T * (1 - ε))..T, sigmaC ε (t / T) * f t‖
      ≤ ∫ t in (T * (1 - ε))..T, ‖f t‖ :=
    integral_norm_sigmaC_mul_le hf (by nlinarith)
  have hright : ‖∫ t in (2 * T)..(T * (2 + ε)), sigmaC ε (t / T) * f t‖
      ≤ ∫ t in (2 * T)..(T * (2 + ε)), ‖f t‖ :=
    integral_norm_sigmaC_mul_le hf (by nlinarith)
  linarith [hleft, hright]

/-! ## 8. `|log r| ≍ |r-1|` on `[1/2,2]`

Proposition 11 evaluates `σ̂_ε` at `ξ = T·log(ν/μ)` and then replaces the logarithm by the
*additive* distance `|ν-μ|/μ`.  The comparison is a two-line calculus fact, recorded here because
it is used at exactly the same place as the `σ̂` decay. -/

/-- For `1 ≤ r ≤ 2`: `(1/2)(r-1) ≤ log r ≤ r-1`. -/
theorem log_bounds_of_one_le {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    (1 / 2) * (r - 1) ≤ Real.log r ∧ Real.log r ≤ r - 1 := by
  have hr : 0 < r := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r⁻¹ by positivity)
    rw [Real.log_inv] at h
    have hkey : 1 - r⁻¹ = (r - 1) / r := by field_simp
    have h3 : (1 / 2 : ℝ) * (r - 1) ≤ (r - 1) / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  · exact Real.log_le_sub_one_of_pos hr

/-- For `1/2 ≤ r ≤ 1`: `(1/2)(1-r) ≤ -log r ≤ 2(1-r)`. -/
theorem log_bounds_of_le_one {r : ℝ} (h1 : (1 : ℝ) / 2 ≤ r) (h2 : r ≤ 1) :
    (1 / 2) * (1 - r) ≤ -Real.log r ∧ -Real.log r ≤ 2 * (1 - r) := by
  have hr : 0 < r := by linarith
  have hinv1 : 1 ≤ r⁻¹ := by
    rw [one_le_inv₀ hr]; exact h2
  have hinv2 : r⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hr (by norm_num : (0 : ℝ) < 2)]
    simpa using h1
  obtain ⟨hlo, hhi⟩ := log_bounds_of_one_le hinv1 hinv2
  rw [Real.log_inv] at hlo hhi
  have hkey : r⁻¹ - 1 = (1 - r) / r := by field_simp
  constructor
  · have h3 : 1 - r ≤ r⁻¹ - 1 := by
      rw [hkey, le_div_iff₀ hr]
      nlinarith
    linarith
  · have h4 : r⁻¹ - 1 ≤ 2 * (1 - r) := by
      rw [hkey, div_le_iff₀ hr]
      nlinarith
    linarith

/-- For `1/2 ≤ r ≤ 2`: `|log r|` and `|r-1|` agree up to a factor `2`. -/
theorem log_abs_sub_one_bounds {r : ℝ} (h1 : (1 : ℝ) / 2 ≤ r) (h2 : r ≤ 2) :
    (1 / 2 : ℝ) * |r - 1| ≤ |Real.log r| ∧ |Real.log r| ≤ 2 * |r - 1| := by
  have hr : 0 < r := by linarith
  rcases le_or_gt 1 r with hge | hlt
  · obtain ⟨hlo, hhi⟩ := log_bounds_of_one_le hge h2
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ r - 1), abs_of_nonneg (Real.log_nonneg hge)]
    constructor
    · exact hlo
    · linarith
  · obtain ⟨hlo, hhi⟩ := log_bounds_of_le_one h1 (le_of_lt hlt)
    rw [abs_of_nonpos (by linarith : r - 1 ≤ 0),
      abs_of_nonpos (Real.log_nonpos (le_of_lt hr) (le_of_lt hlt))]
    constructor
    · linarith
    · linarith

/-- The form used in Proposition 11: for a ratio `ν/μ` in `[1/2,2]`, `T·log(ν/μ)` is comparable
to `T|ν-μ|/μ`. -/
theorem T_mul_log_ratio_bounds {ν μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    (h1 : (1 : ℝ) / 2 ≤ ν / μ) (h2 : ν / μ ≤ 2) :
    (1 / 2) * (T * |ν - μ| / μ) ≤ |T * Real.log (ν / μ)|
      ∧ |T * Real.log (ν / μ)| ≤ 2 * (T * |ν - μ| / μ) := by
  obtain ⟨hlo, hhi⟩ := log_abs_sub_one_bounds h1 h2
  have habs : |ν / μ - 1| = |ν - μ| / μ := by
    rw [show ν / μ - 1 = (ν - μ) / μ by field_simp, abs_div, abs_of_pos hμ]
  rw [habs] at hlo hhi
  have hT' : |T * Real.log (ν / μ)| = T * |Real.log (ν / μ)| := by
    rw [abs_mul, abs_of_pos hT]
  rw [hT']
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo (le_of_lt hT)
    calc (1 / 2) * (T * |ν - μ| / μ) = T * ((1 / 2) * (|ν - μ| / μ)) := by ring
      _ ≤ T * |Real.log (ν / μ)| := h
  · have h := mul_le_mul_of_nonneg_left hhi (le_of_lt hT)
    calc T * |Real.log (ν / μ)| ≤ T * (2 * (|ν - μ| / μ)) := h
      _ = 2 * (T * |ν - μ| / μ) := by ring

/-! ## 9. The two forms of the decay used in the layer cake -/

/-- **Near-diagonal form.** At the argument `T·log(ν/μ)` with `ν/μ ∈ [1/2,2]`, the decay is
governed by the additive distance `T|ν-μ|/μ`: this is the bound to sum over the near-diagonal
pairs of the layer cake. -/
theorem sigmaHat_decay_log_ratio (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν μ T : ℝ}, 0 < μ → 0 < T → (1 : ℝ) / 2 ≤ ν / μ → ν / μ ≤ 2 →
      ‖sigmaHat ε (T * Real.log (ν / μ))‖ ≤ C / (1 + (1 / 2) * (T * |ν - μ| / μ)) ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_sigmaHat_decay ε hε k
  refine ⟨C, hC0, ?_⟩
  intro ν μ T hμ hT h1 h2
  refine le_trans (hC (T * Real.log (ν / μ))) ?_
  have hlow := (T_mul_log_ratio_bounds hμ hT h1 h2).1
  have hnonneg : 0 ≤ (1 / 2) * (T * |ν - μ| / μ) := by
    have h : 0 ≤ T * |ν - μ| / μ := div_nonneg (by positivity) (le_of_lt hμ)
    linarith
  have hmono : (1 + (1 / 2) * (T * |ν - μ| / μ)) ^ k ≤ (1 + |T * Real.log (ν / μ)|) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  exact div_le_div_of_nonneg_left (le_of_lt hC0) (pow_pos (by linarith) k) hmono

/-- **Far form.** When the ratio is bounded away from `1` by more than `1/T`, the decay is
`(T|log(ν/μ)|)^{-k}`: this is what makes the contribution of the non-near-diagonal pairs
`O_A(T^{-A})`. -/
theorem sigmaHat_decay_far (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν μ T : ℝ}, 0 < T → 1 ≤ T * |Real.log (ν / μ)| →
      ‖sigmaHat ε (T * Real.log (ν / μ))‖ ≤ C / (T * |Real.log (ν / μ)|) ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_sigmaHat_decay ε hε k
  refine ⟨C, hC0, ?_⟩
  intro ν μ T hT h1
  have habs : |T * Real.log (ν / μ)| = T * |Real.log (ν / μ)| := by
    rw [abs_mul, abs_of_pos hT]
  refine le_trans (hC (T * Real.log (ν / μ))) ?_
  have hmono : (T * |Real.log (ν / μ)|) ^ k ≤ (1 + |T * Real.log (ν / μ)|) ^ k := by
    rw [habs]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  exact div_le_div_of_nonneg_left (le_of_lt hC0) (by positivity) hmono

/-! ## 10. Axiom certificate -/

#print axioms D4.exists_sigmaHat_decay
#print axioms D4.exists_integral_sigma_mul_osc_bound
#print axioms D4.exists_mean_sigma_mul_osc_bound
#print axioms D4.integral_sigmaC_mul_sub_le
#print axioms D4.T_mul_log_ratio_bounds
#print axioms D4.sigmaHat_decay_log_ratio
#print axioms D4.sigmaHat_decay_far



/-! ## 11. Passing the integral inside the exponential sum (the identity behind (16))

Proposition 11 writes `(1/T)∫ σ(t/T) A conj(B) dt` as a double sum of `σ̂` values.  The identity
that licenses this is `∫_{T(1-ε)}^{T(2+ε)} σ_ε(t/T) e^{iθt} dt = T·σ̂_ε(Tθ)`, together with
linearity over a finite index set. -/

/-- **One term.** `∫_{T(1-ε)}^{T(2+ε)} σ_ε(t/T) e^{iθt} dt = T·σ̂_ε(Tθ)`. -/
theorem integral_sigmaC_mul_osc_eq {ε T ξ : ℝ} (hT : 0 < T) :
    ∫ t in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (t / T) * osc ξ t
      = (T : ℂ) * sigmaHat ε (T * ξ) := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hosc : ∀ t : ℝ, osc (T * ξ) (t / T) = osc ξ t := by
    intro t
    simp only [osc]
    congr 1
    push_cast
    have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hTne
    field_simp
  have hsub := intervalIntegral.integral_comp_div
    (f := fun u : ℝ => sigmaC ε u * osc (T * ξ) u)
    (a := T * (1 - ε)) (b := T * (2 + ε)) (c := T) hTne
  have h1 : T * (1 - ε) / T = 1 - ε := by field_simp
  have h2 : T * (2 + ε) / T = 2 + ε := by field_simp
  rw [Complex.real_smul, h1, h2] at hsub
  have hlhs : (∫ x in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (x / T) * osc (T * ξ) (x / T))
      = ∫ x in (T * (1 - ε))..(T * (2 + ε)), sigmaC ε (x / T) * osc ξ x :=
    intervalIntegral.integral_congr (fun x _ => by rw [hosc])
  rw [hlhs] at hsub
  rw [hsub]
  rfl

/-- **Term by term.** For a finite index set with coefficients `c i` and phases `θ i`, the bump
integral of the exponential sum is the sum of the `σ̂` values. -/
theorem integral_sigmaC_mul_finset {ι : Type*} (s : Finset ι) (c : ι → ℂ) (θ : ι → ℝ)
    {ε T : ℝ} (hT : 0 < T) :
    ∫ t in (T * (1 - ε))..(T * (2 + ε)),
        sigmaC ε (t / T) * (∑ i ∈ s, c i * osc (θ i) t)
      = ∑ i ∈ s, c i * ((T : ℂ) * sigmaHat ε (T * θ i)) := by
  have hpt : ∀ t : ℝ, sigmaC ε (t / T) * (∑ i ∈ s, c i * osc (θ i) t)
      = ∑ i ∈ s, c i * (sigmaC ε (t / T) * osc (θ i) t) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  simp only [hpt]
  have hInt : ∀ i ∈ s, IntervalIntegrable
      (fun t : ℝ => c i * (sigmaC ε (t / T) * osc (θ i) t)) volume
      (T * (1 - ε)) (T * (2 + ε)) := by
    intro i _
    exact (continuous_const.mul
      (((continuous_sigmaC ε).comp (by fun_prop : Continuous fun t : ℝ => t / T)).mul
        (continuous_osc (θ i)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finset_sum hInt]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [intervalIntegral.integral_const_mul, integral_sigmaC_mul_osc_eq hT]

#print axioms D4.integral_sigmaC_mul_osc_eq
#print axioms D4.integral_sigmaC_mul_finset

end D4
