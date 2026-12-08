import Prop10Asm
import Prop10Dual

open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

namespace D4

/-!
# Derivative bounds for the taper `Φ̃`

`Lemma4` (in `Assumed.lean`) asks for amplitudes `Amp n` with

* `‖f n t‖ ≤ Amp n`, and
* `t * ‖deriv (f n) t‖ ≤ Amp n` on `t ∈ [aT, bT]`.

For the two-cutoff difference `Q = DualPol − DualPolShort` the second one needs a bound for
`t·d/dt Φ̃(n/M(t))` with `M(t) = (t/2π)²/(δ_T T)`, i.e. with `x = n/M(t) = 4π²δ_T T n/t²`,

`t·d/dt Φ̃(x(t)) = −2 x Φ̃′(x)`  (because `x′ = −2x/t`).

So the whole hypothesis reduces to `sup_{x>0} |x Φ̃′(x)| < ∞`, which is `‖y Φ′(y)‖_∞` because
`x Φ̃′(x) = y Φ′(y)` at `y = 1/x`.  `Φ′` is supported in `[1,2]` (`Φ ≡ 1` to the left of `1` and
`Φ ≡ 0` to the right of `2`), so it is bounded.

The paper's own prose in `Prop10Dual.lean` records that "a bound on `‖Φ̃′‖`" is missing from the
tree; this file supplies the scale-invariant form actually needed.
-/

/-- `Φ′ = 0` to the left of `1`, where `Φ ≡ 1`. -/
theorem deriv_Phi_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : deriv Phi x = 0 := by
  have h : Phi =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
    exact Phi_eq_one' (le_of_lt hz)
  rw [h.deriv_eq]
  simp

/-- `Φ′ = 0` to the right of `2`, where `Φ ≡ 0`. -/
theorem deriv_Phi_eq_zero_of_two_lt {x : ℝ} (hx : 2 < x) : deriv Phi x = 0 := by
  have h : Phi =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz
    exact Phi_eq_zero (le_of_lt hz)
  rw [h.deriv_eq]
  simp

/-- **`x ↦ x Φ′(x)` is bounded.**  This is the only quantitative fact about `Φ` that the mean-value
theorem of Lemma 4 needs from the taper. -/
theorem exists_abs_mul_deriv_Phi_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x * deriv Phi x| ≤ C := by
  have hcont : Continuous (deriv Phi) := contDiff_Phi.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) 2) hcont.continuousOn
  refine ⟨2 * max M 0, by positivity, fun x => ?_⟩
  rcases lt_or_ge x 1 with hx | hx
  · rw [deriv_Phi_eq_zero_of_lt_one hx, mul_zero, abs_zero]
    positivity
  rcases le_or_gt x 2 with hx2 | hx2
  · have hxabs : |x| ≤ 2 := by
      rw [abs_of_pos (by linarith)]; linarith
    have hd : |deriv Phi x| ≤ max M 0 := by
      have h1 : |deriv Phi x| ≤ M := by
        have := hM x ⟨hx, hx2⟩
        simpa [Real.norm_eq_abs] using this
      exact le_trans h1 (le_max_left _ _)
    rw [abs_mul]
    calc |x| * |deriv Phi x| ≤ 2 * max M 0 :=
          mul_le_mul hxabs hd (abs_nonneg _) (by norm_num)
      _ = 2 * max M 0 := rfl
  · rw [deriv_Phi_eq_zero_of_two_lt hx2, mul_zero, abs_zero]
    positivity

/-- **`x ↦ x Φ̃′(x)` is bounded on `(0,∞)`**, which is the same statement because
`x Φ̃′(x) = y Φ′(y)` at `y = 1/x`. -/
theorem exists_abs_mul_deriv_PhiTilde_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → |x * deriv PhiTilde x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_mul_deriv_Phi_le
  refine ⟨C, hC0, fun x hx => ?_⟩
  have hne : x ≠ 0 := ne_of_gt hx
  -- `deriv Φ̃ x = deriv Φ (x⁻¹) * (x²)⁻¹`
  have hdiff : DifferentiableAt ℝ Phi x⁻¹ :=
    (contDiff_Phi.differentiable (by simp) x⁻¹)
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hne
  have hcomp : HasDerivAt (fun y : ℝ => Phi (y⁻¹)) (deriv Phi x⁻¹ * (-(x ^ 2)⁻¹)) x :=
    hdiff.hasDerivAt.comp x hinv
  have hderiv : deriv PhiTilde x = deriv Phi x⁻¹ * (x ^ 2)⁻¹ := by
    have h1 : PhiTilde = fun y : ℝ => 1 - Phi (y⁻¹) := rfl
    rw [h1, deriv_const_sub, hcomp.deriv]
    ring
  rw [hderiv]
  have hid : x * (deriv Phi x⁻¹ * (x ^ 2)⁻¹) = x⁻¹ * deriv Phi x⁻¹ := by
    field_simp
  rw [hid]
  exact hC x⁻¹

/-- `u ↦ k/u²` (`k > 0`) has derivative `−2k/t³`: the inner function of `Φ̃(n/M(u))`. -/
theorem hasDerivAt_const_div_sq {k t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ => k * (u ^ 2)⁻¹) (-(2 * k) / t ^ 3) t := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun u : ℝ => (u ^ 2)⁻¹) (-(2 * t ^ 1) / (t ^ 2) ^ 2) t :=
    h1.inv (by positivity)
  have h3 := h2.const_mul k
  have hid : k * (-(2 * t ^ 1) / (t ^ 2) ^ 2) = -(2 * k) / t ^ 3 := by
    field_simp
  rwa [hid] at h3

/-- `Φ̃` is differentiable at every `x > 0` (and at every `x ≠ 0`). -/
theorem differentiableAt_PhiTilde {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ PhiTilde x := by
  have h1 : DifferentiableAt ℝ (fun y : ℝ => y⁻¹) x := differentiableAt_inv hx
  have h2 : DifferentiableAt ℝ Phi x⁻¹ := contDiff_Phi.differentiable (by simp) x⁻¹
  have h3 : DifferentiableAt ℝ (fun y : ℝ => Phi (y⁻¹)) x := h2.comp x h1
  have h4 : PhiTilde = fun y : ℝ => 1 - Phi (y⁻¹) := rfl
  rw [h4]
  exact (differentiableAt_const (c := (1 : ℝ))).sub h3

/-- **Lemma 4's amplitude hypothesis for the two-cutoff difference.**
For `M(u) = (u/2π)²/c` (`c > 0`, the shape of `Mfun T · = (·/2π)²/δ_TT`) and any `n > 0`,

`u · |d/du Φ̃(n/M(u))| ≤ C`

with `C` independent of `c, n, u`.  The proof is `t·d/dt Φ̃(k/t²) = −2·x·Φ̃′(x)` at `x = k/t²`, so
this is exactly `2·sup |x Φ̃′(x)| = 2·sup |y Φ′(y)|`. -/
theorem exists_bound_deriv_taper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c n t : ℝ), 0 < c → 0 < n → 0 < t →
      t * |deriv (fun u : ℝ => PhiTilde (n / ((u / (2 * Real.pi)) ^ 2 / c))) t| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_mul_deriv_PhiTilde_le
  refine ⟨2 * C, by positivity, fun c n t hc hn ht => ?_⟩
  set k : ℝ := n * c * (2 * Real.pi) ^ 2 with hkdef
  have hk : 0 < k := by positivity
  have htne : t ≠ 0 := ne_of_gt ht
  -- the inner function is `u ↦ k/u²`
  have hfun : (fun u : ℝ => PhiTilde (n / ((u / (2 * Real.pi)) ^ 2 / c)))
      = fun u : ℝ => PhiTilde (k * (u ^ 2)⁻¹) := by
    funext u
    have : n / ((u / (2 * Real.pi)) ^ 2 / c) = k * (u ^ 2)⁻¹ := by
      rw [hkdef]; field_simp
    rw [this]
  rw [hfun]
  have hinner := hasDerivAt_const_div_sq (k := k) htne
  have hxpos : 0 < k * (t ^ 2)⁻¹ := by positivity
  have houter : DifferentiableAt ℝ PhiTilde (k * (t ^ 2)⁻¹) :=
    differentiableAt_PhiTilde (ne_of_gt hxpos)
  have hdg : DifferentiableAt ℝ (fun u : ℝ => k * (u ^ 2)⁻¹) t := hinner.differentiableAt
  have hcomp : deriv (fun u : ℝ => PhiTilde (k * (u ^ 2)⁻¹)) t
      = deriv PhiTilde (k * (t ^ 2)⁻¹) * deriv (fun u : ℝ => k * (u ^ 2)⁻¹) t := by
    have h := deriv_comp (x := t) houter hdg
    simpa [Function.comp_def] using h
  rw [hcomp, hinner.deriv]
  -- `t·Φ̃′(x)·(−2k/t³) = −2·x·Φ̃′(x)` with `x = k/t²`, and `t > 0`
  have hkey : t * |deriv PhiTilde (k * (t ^ 2)⁻¹) * (-(2 * k) / t ^ 3)|
      = 2 * |(k * (t ^ 2)⁻¹) * deriv PhiTilde (k * (t ^ 2)⁻¹)| := by
    have h1 : t * |deriv PhiTilde (k * (t ^ 2)⁻¹) * (-(2 * k) / t ^ 3)|
        = |t * (deriv PhiTilde (k * (t ^ 2)⁻¹) * (-(2 * k) / t ^ 3))| := by
      have h := abs_mul t (deriv PhiTilde (k * (t ^ 2)⁻¹) * (-(2 * k) / t ^ 3))
      rw [abs_of_pos ht] at h
      exact h.symm
    rw [h1, show t * (deriv PhiTilde (k * (t ^ 2)⁻¹) * (-(2 * k) / t ^ 3))
        = -(2 * ((k * (t ^ 2)⁻¹) * deriv PhiTilde (k * (t ^ 2)⁻¹))) by
      field_simp, abs_neg, abs_mul]
    norm_num
  rw [hkey]
  have hb := hC (k * (t ^ 2)⁻¹) hxpos
  linarith

/-- The same bound for the **two-cutoff difference weight** `Φ̃(n/M(t)) − Φ̃(n/δ_T T)` of the
paper's Proposition 10 (the second term is constant in `t`, so only the first carries a derivative).
This is `D4.Mfun T u = (u/2π)²/δ_TT` with `c = δ_T T`. -/
theorem exists_bound_diffWeight_deriv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T t n : ℝ), 1 < T → 0 < t → 0 < n →
      t * |deriv (fun u : ℝ => PhiTilde (n / Mfun T u) - PhiTilde (n / cutN T)) t| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_taper
  refine ⟨C, hC0, fun T t n hT ht hn => ?_⟩
  have hc : 0 < cutN T := cutN_pos hT
  have hfun : (fun u : ℝ => PhiTilde (n / Mfun T u) - PhiTilde (n / cutN T))
      = fun u : ℝ => PhiTilde (n / ((u / (2 * Real.pi)) ^ 2 / cutN T)) - PhiTilde (n / cutN T) := by
    funext u
    rw [Mfun]
  rw [hfun, deriv_sub_const]
  exact hC (cutN T) n t hc hn ht

/-- **The two hypotheses of `Lemma4`, in packaged form, for the two-cutoff difference.**
There is `C ≥ 0` such that for every `n ≥ 1` and `t > 0` the amplitude
`w_n(t) = Φ̃(n/M(t)) − Φ̃(n/δ_T T)` satisfies `|w_n(t)| ≤ C` and `t·|w_n′(t)| ≤ C`.
(Dividing by `√n` and multiplying by `c(n)` gives Lemma 4's `Amp n = C‖c(n)‖/√n`.) -/
theorem lemma4_amp_hyp_diffWeight :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T t n : ℝ), 1 < T → 0 < t → 0 < n →
      |PhiTilde (n / Mfun T t) - PhiTilde (n / cutN T)| ≤ C ∧
      t * |deriv (fun u : ℝ => PhiTilde (n / Mfun T u) - PhiTilde (n / cutN T)) t| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_diffWeight_deriv
  refine ⟨max C 2, le_trans hC0 (le_max_left _ _), fun T t n hT ht hn => ⟨?_, ?_⟩⟩
  · have h1 := PhiTilde_nonneg (n / Mfun T t)
    have h2 := PhiTilde_le_one (n / Mfun T t)
    have h3 := PhiTilde_nonneg (n / cutN T)
    have h4 := PhiTilde_le_one (n / cutN T)
    have h2le : (2 : ℝ) ≤ max C 2 := le_max_right _ _
    have hneg : -(max C 2) ≤ -2 := neg_le_neg h2le
    have hup : PhiTilde (n / Mfun T t) - PhiTilde (n / cutN T) ≤ max C 2 := by linarith
    have hlo : -(max C 2) ≤ PhiTilde (n / Mfun T t) - PhiTilde (n / cutN T) := by linarith
    exact abs_le.2 ⟨hlo, hup⟩
  · exact le_trans (hC T t n hT ht hn) (le_max_left _ _)

end D4
