/-
Lemma 3 of Heap–Rodgers–Sahay (mean value with Fejér/Jackson kernels, K = 1280).

The statement proved here is the one the proof document establishes: the mean square of
`P(t) = ∑ a_i e^{iλ_i t}` over `[aT,bT]`, divided by `T`, is `(b-a)∑‖a_i‖²` up to near-collisions,
with `K = 1280`.

**History.**  `Assumed.lean`'s `D4.Lemma3` used to be false as written: in
`|(1/T) * ∫ t in a*T..b*T, ‖…‖^2 - (b-a) * ∑ i, ‖amp i‖^2|` the interval-integral binder body
extended to the closing `|`, so `(b-a) * ∑ ‖amp‖²` sat INSIDE the integral (counterexample:
`ι = Unit`, `λ = 0`, `amp = 1`, `a = 1`, `b = 3`, `T = 1`).  The integral
is now parenthesised in `Assumed.lean`, so `D4.Lemma3` is the intended statement, equal to
`D4.Lemma3Fixed`, and `D4.lemma3_proof : D4.Lemma3` is derived from `D4.lemma3_fixed_proof`.
-/

import Assumed


/-! ### Part 1 -/

section

/-
# D4.Lemma3 via Fejér/Jackson kernels — PART 1

Pointwise analysis of the Fejér kernel `k(z) = (sin(z/2)/(z/2))²`, the Jackson kernel
`j = k²` and the shifted Fejér pair `ψ(z) = k(z) + k(z-π)`:

* nonnegativity, the upper bounds `k ≤ 1`, `k(z) ≤ 4/z²`, `j ≤ 1`, `j(z) ≤ 16/z⁴`;
* continuity of all three;
* integrability of all three on `ℝ` (dominated by `4/(1+z²)` resp. by `k`);
* Fact 5(b) of the document: `2/(π²(1+z²)) ≤ ψ(z)`.

Everything here is elementary (`|sin| ≤ 1`, `|sin y| ≤ |y|`, `sin²+cos² = 1`, a max bound).
No Fourier analysis is used in this file.
-/

open MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace D4

/-- triangle -/
noncomputable def L3Delta (ξ : ℝ) : ℝ := max 0 (1 - |ξ|)

/-- Fejér kernel as a square of Mathlib's sinc -/
noncomputable def L3k (z : ℝ) : ℝ := (Real.sinc (z / 2)) ^ 2

/-- Jackson kernel -/
noncomputable def L3j (z : ℝ) : ℝ := (L3k z) ^ 2

/-- shifted Fejér pair -/
noncomputable def L3psi (z : ℝ) : ℝ := L3k z + L3k (z - Real.pi)

/-- angular transform (NOT Mathlib's `fourier`, which has the 2π convention) -/
noncomputable def L3hat (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u, g u * Real.cos (x * u)

/-! ## Fact 1: pointwise bounds for the Fejér kernel -/

theorem L3k_nonneg (z : ℝ) : 0 ≤ L3k z := by
  unfold L3k
  positivity

theorem L3k_le_one (z : ℝ) : L3k z ≤ 1 := by
  unfold L3k
  have h := Real.abs_sinc_le_one (z / 2)
  rw [← sq_abs (Real.sinc (z / 2))]
  nlinarith [abs_nonneg (Real.sinc (z / 2))]

theorem L3k_le_inv_sq {z : ℝ} (hz : z ≠ 0) : L3k z ≤ 4 / z ^ 2 := by
  have hz2 : z / 2 ≠ 0 := by
    simp [hz]
  have hsin : Real.sin (z / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (z / 2)
  have hpos : (0 : ℝ) < (z / 2) ^ 2 := by positivity
  unfold L3k
  rw [Real.sinc_of_ne_zero hz2, div_pow, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [sq_nonneg (z / 2)]

/-- Crude global bound used for integrability: `k` is dominated by `8/(1+z²)`. -/
theorem L3k_le_dom (z : ℝ) : L3k z ≤ 8 / (1 + z ^ 2) := by
  rcases eq_or_ne z 0 with h | h
  · subst h
    rw [L3k, zero_div, Real.sinc_zero, one_pow]
    norm_num
  · have hz2 : (0 : ℝ) < z ^ 2 := by positivity
    rcases le_total (z ^ 2) 1 with h1 | h1
    · refine (L3k_le_one z).trans ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · refine (L3k_le_inv_sq h).trans ?_
      rw [div_le_div_iff₀ hz2 (by positivity)]
      nlinarith

/-! ## Fact 1: the Jackson kernel -/

theorem L3j_nonneg (z : ℝ) : 0 ≤ L3j z := by
  unfold L3j
  positivity

theorem L3j_le_one (z : ℝ) : L3j z ≤ 1 := by
  unfold L3j
  nlinarith [L3k_nonneg z, L3k_le_one z]

theorem L3j_le_inv_sq {z : ℝ} (hz : z ≠ 0) : L3j z ≤ 16 / z ^ 4 := by
  have h := pow_le_pow_left₀ (L3k_nonneg z) (L3k_le_inv_sq hz) 2
  unfold L3j
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

theorem L3j_le_L3k (z : ℝ) : L3j z ≤ L3k z := by
  unfold L3j
  nlinarith [L3k_nonneg z, L3k_le_one z]

/-! ## Fact 1: the shifted pair -/

theorem L3psi_nonneg (z : ℝ) : 0 ≤ L3psi z := by
  unfold L3psi
  exact add_nonneg (L3k_nonneg z) (L3k_nonneg (z - Real.pi))

/-! ## Continuity -/

theorem continuous_L3k : Continuous L3k := by
  unfold L3k
  exact (Real.continuous_sinc.comp (by fun_prop : Continuous fun z : ℝ => z / 2)).pow 2

theorem continuous_L3j : Continuous L3j := by
  unfold L3j
  exact continuous_L3k.pow 2

theorem continuous_L3psi : Continuous L3psi := by
  unfold L3psi
  exact continuous_L3k.add (continuous_L3k.comp (by fun_prop : Continuous fun z : ℝ => z - Real.pi))

theorem continuous_L3Delta : Continuous L3Delta := by
  unfold L3Delta
  exact continuous_const.max (continuous_const.sub continuous_abs)

/-! ## Integrability on `ℝ` -/

theorem integrable_L3k : Integrable L3k := by
  have h4 : Integrable fun z : ℝ => 8 / (1 + z ^ 2) := by
    have := integrable_inv_one_add_sq.const_mul (8 : ℝ)
    simpa [div_eq_mul_inv] using this
  refine h4.mono' continuous_L3k.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (L3k_nonneg z)]
  exact L3k_le_dom z

theorem integrable_L3j : Integrable L3j := by
  refine integrable_L3k.mono' continuous_L3j.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (L3j_nonneg z)]
  exact L3j_le_L3k z

theorem integrable_L3psi : Integrable L3psi := by
  unfold L3psi
  exact integrable_L3k.add (integrable_L3k.comp_sub_right Real.pi)

/-! ## Parity -/

theorem L3k_neg (z : ℝ) : L3k (-z) = L3k z := by
  unfold L3k
  rw [show -z / 2 = -(z / 2) by ring, Real.sinc_neg]

theorem L3j_neg (z : ℝ) : L3j (-z) = L3j z := by
  unfold L3j
  rw [L3k_neg]

theorem L3Delta_neg (ξ : ℝ) : L3Delta (-ξ) = L3Delta ξ := by
  unfold L3Delta
  rw [abs_neg]

/-! ## Trigonometric forms of the two summands of `ψ`

These are the shapes in which the document's Fact 5(b) proof uses the kernels. -/

theorem L3k_eq_sin_sq {z : ℝ} (hz : z ≠ 0) :
    L3k z = 4 * Real.sin (z / 2) ^ 2 / z ^ 2 := by
  have hz2 : z / 2 ≠ 0 := by simp [hz]
  rw [L3k, Real.sinc_of_ne_zero hz2]
  field_simp
  ring

theorem L3k_sub_pi_eq_cos_sq {z : ℝ} (hz : z ≠ Real.pi) :
    L3k (z - Real.pi) = 4 * Real.cos (z / 2) ^ 2 / (z - Real.pi) ^ 2 := by
  have h : z - Real.pi ≠ 0 := sub_ne_zero.mpr hz
  rw [L3k_eq_sin_sq h]
  have h2 : (z - Real.pi) / 2 = z / 2 - Real.pi / 2 := by ring
  rw [h2, Real.sin_sub_pi_div_two, neg_sq]

theorem L3k_pi : L3k Real.pi = 4 / Real.pi ^ 2 := by
  rw [L3k_eq_sin_sq Real.pi_ne_zero, Real.sin_pi_div_two]
  norm_num

/-! ## Fact 5(b): the lower bound for `ψ` -/

/-- The main (non-singular) case of Fact 5(b).

Both summands of `ψ` are written in the `sin²`/`cos²` form and then bounded below using
`sin² + cos² = 1` and `max(z², (z-π)²) ≤ 2π²(1+z²)`. -/
theorem L3psi_lower_off {z : ℝ} (h0 : z ≠ 0) (hpi : z ≠ Real.pi) :
    2 / (Real.pi ^ 2 * (1 + z ^ 2)) ≤ L3psi z := by
  set s := Real.sin (z / 2) ^ 2 with hs_def
  set c := Real.cos (z / 2) ^ 2 with hc_def
  set m := max (z ^ 2) ((z - Real.pi) ^ 2) with hm_def
  have hsc : s + c = 1 := Real.sin_sq_add_cos_sq (z / 2)
  have hs : 0 ≤ s := by positivity
  have hc : 0 ≤ c := by positivity
  have hA : (0 : ℝ) < z ^ 2 := by positivity
  have hD : (0 : ℝ) < (z - Real.pi) ^ 2 := by
    have h : z - Real.pi ≠ 0 := sub_ne_zero.mpr hpi
    positivity
  have hm : (0 : ℝ) < m := by
    rw [hm_def]
    exact lt_of_lt_of_le hA (le_max_left _ _)
  -- Step 1: `1/m ≤ s/z² + c/(z-π)²`
  have step1 : 1 / m ≤ s / z ^ 2 + c / (z - Real.pi) ^ 2 := by
    have h1 : 1 / m ≤ 1 / z ^ 2 := by
      rw [hm_def]
      exact one_div_le_one_div_of_le hA (le_max_left _ _)
    have h2 : 1 / m ≤ 1 / (z - Real.pi) ^ 2 := by
      rw [hm_def]
      exact one_div_le_one_div_of_le hD (le_max_right _ _)
    have e1 : s * (1 / m) ≤ s * (1 / z ^ 2) := mul_le_mul_of_nonneg_left h1 hs
    have e2 : c * (1 / m) ≤ c * (1 / (z - Real.pi) ^ 2) := mul_le_mul_of_nonneg_left h2 hc
    have h4 : s * (1 / m) + c * (1 / m) = (s + c) * (1 / m) := by ring
    have h5 : s * (1 / m) + c * (1 / m) = 1 / m := by rw [h4, hsc, one_mul]
    rw [div_eq_mul_one_div s, div_eq_mul_one_div c]
    linarith [e1, e2, h5]
  -- Step 2: `m ≤ 2π²(1+z²)`
  have step2 : m ≤ 2 * Real.pi ^ 2 * (1 + z ^ 2) := by
    have hp1 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hz : z ^ 2 ≤ Real.pi ^ 2 * (1 + z ^ 2) := by nlinarith [sq_nonneg z]
    have hzp : (z - Real.pi) ^ 2 ≤ 2 * z ^ 2 + 2 * Real.pi ^ 2 := by
      nlinarith [sq_nonneg (z + Real.pi)]
    rw [hm_def]
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  -- Step 3: put the two together
  have step3 : 1 / (2 * Real.pi ^ 2 * (1 + z ^ 2)) ≤ 1 / m :=
    one_div_le_one_div_of_le hm step2
  have hkey : 4 * (1 / (2 * Real.pi ^ 2 * (1 + z ^ 2))) ≤ 4 * (s / z ^ 2 + c / (z - Real.pi) ^ 2) := by
    have : s / z ^ 2 + c / (z - Real.pi) ^ 2
        = s * (1 / z ^ 2) + c * (1 / (z - Real.pi) ^ 2) := by
      rw [div_eq_mul_one_div s, div_eq_mul_one_div c]
    rw [this]
    nlinarith [step1, step3]
  have hpsi : L3psi z = 4 * (s / z ^ 2 + c / (z - Real.pi) ^ 2) := by
    rw [L3psi, L3k_eq_sin_sq h0, L3k_sub_pi_eq_cos_sq hpi, ← hs_def, ← hc_def]
    ring
  have hgoal : 2 / (Real.pi ^ 2 * (1 + z ^ 2))
      = 4 * (1 / (2 * Real.pi ^ 2 * (1 + z ^ 2))) := by
    field_simp
    ring
  rw [hpsi, hgoal]
  exact hkey

/-- Fact 5(b) at `z = 0`. -/
theorem L3psi_lower_zero : 2 / (Real.pi ^ 2 * (1 + 0 ^ 2)) ≤ L3psi 0 := by
  have hk0 : L3k 0 = 1 := by
    rw [L3k, zero_div, Real.sinc_zero, one_pow]
  have hkpi : L3k (0 - Real.pi) = 4 / Real.pi ^ 2 := by
    rw [zero_sub, L3k_neg, L3k_pi]
  have hval : L3psi 0 = 1 + 4 / Real.pi ^ 2 := by
    rw [L3psi, hk0, hkpi]
  have hp2pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hone : 2 / (Real.pi ^ 2 * (1 + 0 ^ 2)) = 2 / Real.pi ^ 2 := by norm_num
  rw [hval, hone]
  have h2 : 2 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_iff₀ hp2pos]
    nlinarith [Real.pi_gt_three]
  have h4 : (0 : ℝ) ≤ 4 / Real.pi ^ 2 := by positivity
  linarith

/-- Fact 5(b) at `z = π`. -/
theorem L3psi_lower_pi : 2 / (Real.pi ^ 2 * (1 + Real.pi ^ 2)) ≤ L3psi Real.pi := by
  have hk0 : L3k 0 = 1 := by
    rw [L3k, zero_div, Real.sinc_zero, one_pow]
  have hval : L3psi Real.pi = 4 / Real.pi ^ 2 + 1 := by
    rw [L3psi, L3k_pi, sub_self, hk0]
  have hp2pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  rw [hval]
  have h1 : 2 / (Real.pi ^ 2 * (1 + Real.pi ^ 2)) ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hp2pos]
    nlinarith [sq_nonneg (Real.pi ^ 2)]
  have h2 : 2 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_iff₀ hp2pos]
    nlinarith [Real.pi_gt_three]
  have h4 : (0 : ℝ) ≤ 4 / Real.pi ^ 2 := by positivity
  linarith

/-- **Fact 5(b)** of the document: `ψ(z) ≥ 2/(π²(1+z²))` for all real `z`. -/
theorem L3psi_lower (z : ℝ) : 2 / (Real.pi ^ 2 * (1 + z ^ 2)) ≤ L3psi z := by
  rcases eq_or_ne z 0 with h | h0
  · subst h
    exact L3psi_lower_zero
  rcases eq_or_ne z Real.pi with h | hpi
  · subst h
    exact L3psi_lower_pi
  · exact L3psi_lower_off h0 hpi

/-! ## Elementary facts about the triangle `Δ`

These are recorded here (they are one-liners) because the integrability of `Δ` and its compact
support are what the Fourier-inversion step needs; the transform itself is Part 2's business. -/

theorem L3Delta_nonneg (ξ : ℝ) : 0 ≤ L3Delta ξ := le_max_left _ _

theorem L3Delta_le_one (ξ : ℝ) : L3Delta ξ ≤ 1 := by
  unfold L3Delta
  exact max_le zero_le_one (by linarith [abs_nonneg ξ])

theorem L3Delta_eq_zero_of_one_le_abs {ξ : ℝ} (h : 1 ≤ |ξ|) : L3Delta ξ = 0 := by
  unfold L3Delta
  rw [max_eq_left]
  linarith

theorem hasCompactSupport_L3Delta : HasCompactSupport L3Delta := by
  refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)) ?_
  intro x hx
  refine L3Delta_eq_zero_of_one_le_abs ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith : x < 0)]
    linarith
  · rw [abs_of_pos (by linarith : 0 < x)]
    linarith

theorem integrable_L3Delta : Integrable L3Delta :=
  Continuous.integrable_of_hasCompactSupport continuous_L3Delta hasCompactSupport_L3Delta
end D4

end

end


/-! ### Part 2 -/

section


noncomputable section

open MeasureTheory intervalIntegral
open scoped FourierTransform

namespace D4

/-! ## Elementary facts about the kernels (only what Part 2 needs) -/

section Delta

lemma L3Delta_of_abs_le {ξ : ℝ} (h : |ξ| ≤ 1) : L3Delta ξ = 1 - |ξ| :=
  max_eq_right (by linarith)

lemma L3Delta_eq_zero_of_le_neg {ξ : ℝ} (h : ξ ≤ -1) : L3Delta ξ = 0 :=
  L3Delta_eq_zero_of_one_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)

lemma L3Delta_eq_zero_of_one_le {ξ : ℝ} (h : 1 ≤ ξ) : L3Delta ξ = 0 :=
  L3Delta_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith)

end Delta

section Fejer

lemma L3k_zero : L3k 0 = 1 := by simp [L3k]

lemma abs_sinc_le_inv_abs {y : ℝ} (hy : y ≠ 0) : |Real.sinc y| ≤ |y|⁻¹ := by
  have h : |Real.sin y| / |y| ≤ |y|⁻¹ := by
    rw [← one_div]
    gcongr
    exact Real.abs_sin_le_one y
  rwa [Real.sinc_of_ne_zero hy, abs_div]

/-- the Fejér kernel in the `sin / z` form, away from zero -/
lemma L3k_eq_of_ne_zero {z : ℝ} (hz : z ≠ 0) : L3k z = (2 * Real.sin (z / 2) / z) ^ 2 := by
  have h2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h3 : Real.sin (z / 2) / (z / 2) = 2 * Real.sin (z / 2) / z := by
    field_simp
  rw [L3k, Real.sinc_of_ne_zero h2, h3]

end Fejer

/-! ## Fact 2: the angular transform of the triangle function -/

section Triangle

/-- antiderivative for `∫_0^1 (1 - s) * cos (z * s) ds`, division-free form -/
lemma hasDerivAt_triangleAux (z s : ℝ) :
    HasDerivAt (fun s : ℝ => z * (1 - s) * Real.sin (z * s) - Real.cos (z * s))
      (z ^ 2 * ((1 - s) * Real.cos (z * s))) s := by
  have h1 : HasDerivAt (fun s : ℝ => z * (1 - s)) (-z) s := by
    have h : HasDerivAt (fun s : ℝ => (1:ℝ) - s) (-1) s := by
      simpa using (hasDerivAt_const (x := s) (c := (1:ℝ))).sub (hasDerivAt_id s)
    simpa using h.const_mul z
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (z * s)) (z * Real.cos (z * s)) s := by
    have hh := (Real.hasDerivAt_sin (z * s)).comp s ((hasDerivAt_id s).const_mul z)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh
  have h3 : HasDerivAt (fun s : ℝ => Real.cos (z * s)) (-(z * Real.sin (z * s))) s := by
    have hh := (Real.hasDerivAt_cos (z * s)).comp s ((hasDerivAt_id s).const_mul z)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh
  have hs := (h1.mul h2).sub h3
  convert hs using 1
  ring

lemma intervalIntegral_one_sub_mul_cos (z : ℝ) :
    z ^ 2 * ∫ s in (0:ℝ)..1, (1 - s) * Real.cos (z * s) = 1 - Real.cos z := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => z * (1 - s) * Real.sin (z * s) - Real.cos (z * s))
        (z ^ 2 * ((1 - s) * Real.cos (z * s))) s := fun s _ => hasDerivAt_triangleAux z s
  have hint : IntervalIntegrable (fun s : ℝ => z ^ 2 * ((1 - s) * Real.cos (z * s)))
      volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]
  simp only [Real.sin_zero, Real.cos_zero, mul_one, mul_zero, sub_zero]
  ring

/-- the triangle integral reduced to `(0,1)`, for an even continuous `f` -/
lemma integral_L3Delta_mul_of_even {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ x, f (-x) = f x) :
    ∫ ξ, L3Delta ξ * f ξ = 2 * ∫ s in (0:ℝ)..1, (1 - s) * f s := by
  have hcos : Continuous fun ξ : ℝ => f ξ := hf
  have hcont : Continuous fun ξ : ℝ => L3Delta ξ * f ξ := continuous_L3Delta.mul hcos
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun ξ : ℝ => L3Delta ξ * f ξ) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hsupp : Function.support (fun ξ : ℝ => L3Delta ξ * f ξ) ⊆ Set.Ioc (-1) 1 := by
    intro ξ hξ
    by_contra hmem
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
    apply hξ
    show L3Delta ξ * f ξ = 0
    rcases hmem with h | h
    · rw [L3Delta_eq_zero_of_le_neg h, zero_mul]
    · rw [L3Delta_eq_zero_of_one_le h.le, zero_mul]
  have hfull : ∫ ξ, L3Delta ξ * f ξ = ∫ ξ in (-1:ℝ)..1, L3Delta ξ * f ξ :=
    (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
  rw [hfull]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hI (-1) 0) (hI 0 1)
  rw [← hadj]
  have hneg : ∫ ξ in (-1:ℝ)..0, L3Delta ξ * f ξ
      = ∫ s in (0:ℝ)..1, (1 - s) * f s := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun ξ : ℝ => L3Delta ξ * f ξ) (a := (0:ℝ)) (b := 1)
    rw [neg_zero] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    show L3Delta (-x) * f (-x) = (1 - x) * f x
    rw [L3Delta_neg, heven,
      L3Delta_of_abs_le (by rw [abs_of_nonneg hx.1]; exact hx.2), abs_of_nonneg hx.1]
  have hpos : ∫ ξ in (0:ℝ)..1, L3Delta ξ * f ξ
      = ∫ s in (0:ℝ)..1, (1 - s) * f s := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    show L3Delta x * f x = (1 - x) * f x
    rw [L3Delta_of_abs_le (by rw [abs_of_nonneg hx.1]; exact hx.2), abs_of_nonneg hx.1]
  rw [hneg, hpos]
  ring

/-- the triangle integral reduced to `(0,1)` -/
lemma integral_L3Delta_mul_cos (z : ℝ) :
    ∫ ξ, L3Delta ξ * Real.cos (z * ξ) = 2 * ∫ s in (0:ℝ)..1, (1 - s) * Real.cos (z * s) :=
  integral_L3Delta_mul_of_even (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    (fun x => by rw [show z * -x = -(z * x) by ring, Real.cos_neg])

/-- the elementary trigonometric identity `2 (1 - cos z) = 4 sin²(z/2)` -/
lemma two_mul_one_sub_cos (z : ℝ) : 2 * (1 - Real.cos z) = 4 * Real.sin (z / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (z / 2)
  rw [show 2 * (z / 2) = z by ring] at h1
  have h2 := Real.sin_sq (z / 2)
  nlinarith

/-- **Fact 2**: the angular transform of the triangle function is the Fejér kernel. -/
theorem fourier_triangle (z : ℝ) :
    ∫ ξ, L3Delta ξ * Real.cos (z * ξ) = L3k z := by
  rw [integral_L3Delta_mul_cos]
  rcases eq_or_ne z 0 with rfl | hz
  · have h : ∫ s in (0:ℝ)..1, (1 - s) * Real.cos ((0:ℝ) * s) = 1 / 2 := by
      simp only [zero_mul, Real.cos_zero, mul_one]
      have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) 1,
          HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - s) s := by
        intro s _
        have h1 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
          have := (hasDerivAt_id s).pow 2
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this.div_const 2
        simpa using h1.sub h2
      have hint : IntervalIntegrable (fun s : ℝ => (1:ℝ) - s) volume 0 1 := by
        apply Continuous.intervalIntegrable; fun_prop
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hh]
      norm_num
    rw [h, L3k_zero]; norm_num
  · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have h := intervalIntegral_one_sub_mul_cos z
    have h2 : ∫ s in (0:ℝ)..1, (1 - s) * Real.cos (z * s) = (1 - Real.cos z) / z ^ 2 := by
      field_simp at h ⊢
      linarith
    rw [h2, L3k_eq_of_ne_zero hz]
    have key : 2 * ((1 - Real.cos z) / z ^ 2) = (2 * Real.sin (z / 2) / z) ^ 2 := by
      have h4 : 2 * ((1 - Real.cos z) / z^2) * z^2 = (2 * Real.sin (z/2)/z)^2 * z^2 := by
        field_simp
        nlinarith [two_mul_one_sub_cos z]
      exact mul_right_cancel₀ hz2 h4
    exact key

end Triangle

/-! ## The Fourier bridge: `𝓕` of a real, even function via its cosine transform -/

section Bridge

lemma abs_cos_le_one (x : ℝ) : |Real.cos x| ≤ 1 := by
  have := Real.abs_sin_le_one (x + Real.pi / 2)
  rwa [Real.sin_add_pi_div_two] at this

lemma integrable_cos_mul {G : ℝ → ℝ} (hG : Integrable G) (c : ℝ) :
    Integrable (fun v => Real.cos (c * v) * G v) := by
  refine hG.norm.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have h1 := abs_cos_le_one (c * v)
  have h2 := abs_nonneg (G v)
  nlinarith [abs_nonneg (Real.cos (c * v))]

lemma integrable_sin_mul {G : ℝ → ℝ} (hG : Integrable G) (c : ℝ) :
    Integrable (fun v => Real.sin (c * v) * G v) := by
  refine hG.norm.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have h1 := Real.abs_sin_le_one (c * v)
  have h2 := abs_nonneg (G v)
  nlinarith [abs_nonneg (Real.sin (c * v))]

/-- the integral of an odd integrable real function vanishes -/
lemma integral_eq_zero_of_odd {f : ℝ → ℝ} (h : ∀ x, f (-x) = -f x) : ∫ x, f x = 0 := by
  have h1 : ∫ x, f (-x) = ∫ x, f x := integral_neg_eq_self f volume
  rw [funext h, MeasureTheory.integral_neg] at h1
  linarith

/-- real part of `exp (iθ) * g` -/
lemma re_exp_I_mul_ofReal (θ g : ℝ) :
    (Complex.exp (↑θ * Complex.I) * (g : ℂ)).re = Real.cos θ * g := by
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im]
  simp

/-- imaginary part of `exp (iθ) * g` -/
lemma im_exp_I_mul_ofReal (θ g : ℝ) :
    (Complex.exp (↑θ * Complex.I) * (g : ℂ)).im = Real.sin θ * g := by
  rw [Complex.mul_im, Complex.exp_re, Complex.exp_im]
  simp

/-- real part of the Fourier transform of a real function, as a cosine transform -/
lemma fourier_ofReal_re {G : ℝ → ℝ} (hG : Integrable G) (w : ℝ) :
    (𝓕 (fun v : ℝ => (G v : ℂ)) w).re = ∫ v, Real.cos (2 * Real.pi * v * w) * G v := by
  rw [Real.fourier_eq']
  set F : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • (G v : ℂ)
    with hF
  have hFint : Integrable F := by
    refine hG.norm.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
    simp only [hF, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_rfl
  have hre : ∀ v, (F v).re = Real.cos (2 * Real.pi * v * w) * G v := by
    intro v
    have hθ : (-2 * Real.pi * inner ℝ v w) = -(2 * Real.pi * v * w) := by
      rw [show inner ℝ v w = w * v from by simp]; ring
    simp only [hF, smul_eq_mul, hθ, re_exp_I_mul_ofReal, Real.cos_neg]
  rw [show (∫ v, F v).re = ∫ v, (F v).re from by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hFint]
    simp [Complex.reCLM_apply]]
  exact integral_congr_ae (ae_of_all _ hre)

/-- imaginary part of the Fourier transform of a real even function vanishes -/
lemma fourier_ofReal_im {G : ℝ → ℝ} (hG : Integrable G)
    (heven : ∀ u, G (-u) = G u) (w : ℝ) : (𝓕 (fun v : ℝ => (G v : ℂ)) w).im = 0 := by
  rw [Real.fourier_eq']
  set F : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • (G v : ℂ)
    with hF
  have hFint : Integrable F := by
    refine hG.norm.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
    simp only [hF, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_rfl
  have him : ∀ v, (F v).im = -(Real.sin (2 * Real.pi * v * w) * G v) := by
    intro v
    have hθ : (-2 * Real.pi * inner ℝ v w) = -(2 * Real.pi * v * w) := by
      rw [show inner ℝ v w = w * v from by simp]; ring
    have hθ' : 2 * Real.pi * inner ℝ v w = 2 * Real.pi * v * w := by
      rw [show inner ℝ v w = w * v from by simp]; ring
    simp only [hF, smul_eq_mul, im_exp_I_mul_ofReal, Real.sin_neg, neg_mul, hθ']
  rw [show (∫ v, F v).im = ∫ v, (F v).im from by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hFint]
    simp [Complex.imCLM_apply]]
  simp only [him, MeasureTheory.integral_neg]
  rw [integral_eq_zero_of_odd (f := fun v => Real.sin (2 * Real.pi * v * w) * G v) ?_]
  · simp
  · intro v
    show Real.sin (2 * Real.pi * -v * w) * G (-v) = -(Real.sin (2 * Real.pi * v * w) * G v)
    rw [heven, show 2 * Real.pi * -v * w = -(2 * Real.pi * v * w) by ring, Real.sin_neg, neg_mul]

end Bridge

/-! ## Fact 3: the angular transform of the Fejér kernel -/

section FejerTransform

lemma integrable_L3k_comp (c : ℝ) (hc : c ≠ 0) : Integrable (fun w => L3k (c * w)) :=
  (integrable_comp_mul_left_iff (fun z => L3k z) hc).mpr integrable_L3k

/-- `𝓕` of the complexified triangle function -/
lemma fourier_L3Delta :
    𝓕 (fun v : ℝ => (L3Delta v : ℂ)) = fun w => (L3k (2 * Real.pi * w) : ℂ) := by
  funext w
  apply Complex.ext
  · rw [fourier_ofReal_re integrable_L3Delta w, Complex.ofReal_re]
    rw [show (∫ v, Real.cos (2 * Real.pi * v * w) * L3Delta v)
          = ∫ v, L3Delta v * Real.cos ((2 * Real.pi * w) * v) from by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with v
      rw [mul_comm (Real.cos (2 * Real.pi * v * w))]
      congr 1
      ring_nf]
    rw [fourier_triangle]
  · rw [fourier_ofReal_im integrable_L3Delta L3Delta_neg w, Complex.ofReal_im]

/-- **Fact 3**: the angular transform of the Fejér kernel is `2π` times the triangle. -/
theorem fourier_fejer (y : ℝ) :
    ∫ z, L3k z * Real.cos (y * z) = 2 * Real.pi * L3Delta y := by
  have hGint : Integrable (fun w => L3k (2 * Real.pi * w)) :=
    integrable_L3k_comp (2 * Real.pi) (by positivity)
  have hΔC : Integrable (fun v : ℝ => (L3Delta v : ℂ)) := integrable_L3Delta.ofReal
  have hFint : Integrable (fun w : ℝ => (L3k (2 * Real.pi * w) : ℂ)) := hGint.ofReal
  -- Fourier inversion
  have hFourInt : Integrable (𝓕 (fun v : ℝ => (L3Delta v : ℂ))) := by
    rw [fourier_L3Delta]; exact hFint
  have hinv : (𝓕 (fun w : ℝ => (L3k (2 * Real.pi * w) : ℂ)) (-y)).re = L3Delta y := by
    have hcont : ContinuousAt (fun v : ℝ => (L3Delta v : ℂ)) y :=
      (Complex.continuous_ofReal.comp continuous_L3Delta).continuousAt
    have h := hΔC.fourierInv_fourier_eq hFourInt hcont
    rw [fourier_L3Delta, Real.fourierInv_eq_fourier_neg] at h
    rw [h, Complex.ofReal_re]
  rw [fourier_ofReal_re hGint (-y)] at hinv
  -- `hinv : ∫ v, cos (2π v (-y)) * L3k (2π v) = L3Delta y`
  have hstep : ∫ v, Real.cos (2 * Real.pi * v * y) * L3k (2 * Real.pi * v)
      = (2 * Real.pi)⁻¹ * ∫ z, Real.cos (z * y) * L3k z := by
    have hsub := Measure.integral_comp_mul_left (fun z : ℝ => Real.cos (z * y) * L3k z)
      (2 * Real.pi)
    rw [abs_of_pos (by positivity : (0:ℝ) < (2 * Real.pi)⁻¹), smul_eq_mul] at hsub
    rw [← hsub]
  have h2y : ∫ v, Real.cos (2 * Real.pi * v * (-y)) * L3k (2 * Real.pi * v)
      = ∫ v, Real.cos (2 * Real.pi * v * y) * L3k (2 * Real.pi * v) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with v
    rw [show 2 * Real.pi * v * -y = -(2 * Real.pi * v * y) by ring, Real.cos_neg]
  rw [h2y, hstep] at hinv
  -- `hinv : (2π)⁻¹ * ∫ z, cos (z y) * L3k z = L3Delta y`
  have hA : ∫ z, Real.cos (z * y) * L3k z = 2 * Real.pi * L3Delta y := by
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    have h2 := congrArg (fun t => 2 * Real.pi * t) hinv
    simp only [] at h2
    rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul] at h2
    exact h2
  rw [← hA]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  show L3k z * Real.cos (y * z) = Real.cos (z * y) * L3k z
  rw [mul_comm (L3k z), show y * z = z * y by ring]

end FejerTransform

/-! ## Elementary integrability helpers and `∫ Δ² = 2/3` -/

section Helpers

attribute [fun_prop] continuous_L3k continuous_L3Delta

lemma integrable_L3k_mul_bounded {f : ℝ → ℝ} (hmeas : AEStronglyMeasurable f volume)
    (hf : ∀ z, |f z| ≤ 1) : Integrable (fun z => L3k z * f z) := by
  refine integrable_L3k.norm.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (L3k_nonneg z)]
  have h1 := hf z
  nlinarith [L3k_nonneg z]

lemma integrable_L3Delta_mul_bounded {f : ℝ → ℝ} (hmeas : AEStronglyMeasurable f volume)
    (hf : ∀ z, |f z| ≤ 1) : Integrable (fun z => L3Delta z * f z) := by
  refine integrable_L3Delta.norm.mono'
    (continuous_L3Delta.aestronglyMeasurable.mul hmeas) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (L3Delta_nonneg z)]
  have h1 := hf z
  nlinarith [L3Delta_nonneg z]

lemma integrable_L3Delta_mul_L3Delta_shift (c : ℝ) :
    Integrable (fun ξ => L3Delta ξ * L3Delta (ξ + c)) := by
  refine integrable_L3Delta_mul_bounded (by fun_prop) (fun ξ => ?_)
  rw [abs_of_nonneg (L3Delta_nonneg (ξ + c))]
  exact L3Delta_le_one (ξ + c)

lemma integrable_L3k_mul_cos (w : ℝ) : Integrable (fun z => L3k z * Real.cos (w * z)) :=
  integrable_L3k_mul_bounded (by fun_prop) fun z => abs_cos_le_one (w * z)

lemma integrable_L3Delta_mul_cos (w : ℝ) : Integrable (fun ξ => L3Delta ξ * Real.cos (w * ξ)) :=
  integrable_L3Delta_mul_bounded (by fun_prop) fun ξ => abs_cos_le_one (w * ξ)

/-- `∫ Δ² = 2/3` -/
lemma integral_L3Delta_sq : ∫ ξ, L3Delta ξ * L3Delta ξ = 2 / 3 := by
  have hcongr : ∫ s in (0:ℝ)..1, (1 - s) * L3Delta s = ∫ s in (0:ℝ)..1, (1 - s) * (1 - s) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    show (1 - x) * L3Delta x = (1 - x) * (1 - x)
    rw [L3Delta_of_abs_le (by rw [abs_of_nonneg hx.1]; exact hx.2), abs_of_nonneg hx.1]
  have h1 : ∫ s in (0:ℝ)..1, (1 - s) * (1 - s) = 1 / 3 := by
    have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun s : ℝ => s - s^2 + s^3/3) ((1 - s) * (1 - s)) s := by
      intro s _
      have ha : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
      have hb : HasDerivAt (fun s : ℝ => s^2) (2*s) s := by
        have h := hasDerivAt_pow 2 s
        convert h using 1
        norm_num
      have hc : HasDerivAt (fun s : ℝ => s^3/3) (s^2) s := by
        have h := (hasDerivAt_pow 3 s).div_const 3
        convert h using 1
        norm_num
      have := (ha.sub hb).add hc
      convert this using 1
      ring
    have hint : IntervalIntegrable (fun s : ℝ => (1 - s) * (1 - s)) volume 0 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [this]
    norm_num
  rw [integral_L3Delta_mul_of_even continuous_L3Delta L3Delta_neg, hcongr, h1]
  norm_num

end Helpers

/-! ## Fact 4: the angular transform of the Jackson kernel -/

section Jackson

/-- the product-to-sum computation behind Fact 4 -/
lemma integral_L3k_cos_cos (ξ y : ℝ) :
    ∫ z, L3k z * (Real.cos (z * ξ) * Real.cos (y * z))
      = Real.pi * (L3Delta (ξ + y) + L3Delta (ξ - y)) := by
  have hpt : ∀ z : ℝ, L3k z * (Real.cos (z * ξ) * Real.cos (y * z))
      = (1/2) * (L3k z * Real.cos ((ξ - y) * z) + L3k z * Real.cos ((ξ + y) * z)) := by
    intro z
    have h := Real.two_mul_cos_mul_cos (z * ξ) (y * z)
    rw [show z * ξ - y * z = (ξ - y) * z by ring,
      show z * ξ + y * z = (ξ + y) * z by ring] at h
    have h' : Real.cos (z * ξ) * Real.cos (y * z)
        = (Real.cos ((ξ - y) * z) + Real.cos ((ξ + y) * z)) / 2 := by linarith
    rw [h']
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrable_L3k_mul_cos (ξ - y))
      (integrable_L3k_mul_cos (ξ + y))]
  rw [show (∫ z, L3k z * Real.cos ((ξ - y) * z)) = 2 * Real.pi * L3Delta (ξ - y) from
        fourier_fejer (ξ - y),
      show (∫ z, L3k z * Real.cos ((ξ + y) * z)) = 2 * Real.pi * L3Delta (ξ + y) from
        fourier_fejer (ξ + y)]
  ring

/-- **Fact 4**: the angular transform of the Jackson kernel, by Fubini. -/
theorem fourier_jackson (y : ℝ) :
    ∫ z, L3j z * Real.cos (y * z) = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ) := by
  set F : ℝ → ℝ → ℝ := fun z ξ => L3Delta ξ * (L3k z * (Real.cos (z * ξ) * Real.cos (y * z)))
    with hF
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => L3k p.1 * L3Delta p.2) (volume.prod volume) :=
      integrable_L3k.mul_prod integrable_L3Delta
    have hcont : Continuous (Function.uncurry F) := by
      rw [hF]; fun_prop
    refine hb.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    obtain ⟨z, ξ⟩ := p
    simp only [hF, Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    have h1 := abs_cos_le_one (z * ξ)
    have h2 := abs_cos_le_one (y * z)
    have h3 := L3Delta_nonneg ξ
    have h4 := L3k_nonneg z
    have h5 : |L3Delta ξ| = L3Delta ξ := abs_of_nonneg h3
    have h6 : |L3k z| = L3k z := abs_of_nonneg h4
    rw [h5, h6]
    have h7 : |Real.cos (z * ξ)| * |Real.cos (y * z)| ≤ 1 := by
      nlinarith [abs_nonneg (Real.cos (z * ξ)), abs_nonneg (Real.cos (y * z))]
    have h8 : 0 ≤ L3Delta ξ * L3k z := mul_nonneg h3 h4
    calc L3Delta ξ * (L3k z * (|Real.cos (z * ξ)| * |Real.cos (y * z)|))
        = (L3Delta ξ * L3k z) * (|Real.cos (z * ξ)| * |Real.cos (y * z)|) := by ring
      _ ≤ (L3Delta ξ * L3k z) * 1 := by nlinarith [h7, h8]
      _ = L3k z * L3Delta ξ := by ring
  have h1 : ∫ z, L3j z * Real.cos (y * z) = ∫ z, ∫ ξ, F z ξ := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    have hk : L3k z = ∫ ξ, L3Delta ξ * Real.cos (z * ξ) := (fourier_triangle z).symm
    have hL : ∫ ξ, F z ξ = L3k z * (L3k z * Real.cos (y * z)) := by
      have step1 : ∫ ξ, F z ξ
          = ∫ ξ, (L3Delta ξ * Real.cos (z * ξ)) * (L3k z * Real.cos (y * z)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ξ
        simp only [hF]
        ring
      rw [step1, MeasureTheory.integral_mul_const, ← hk]
    show L3j z * Real.cos (y * z) = ∫ ξ, F z ξ
    rw [show L3j z * Real.cos (y * z) = L3k z * (L3k z * Real.cos (y * z)) from by
      rw [L3j]; ring, ← hL]
  rw [h1, MeasureTheory.integral_integral_swap hFint]
  have hinner : ∀ ξ, ∫ z, F z ξ
      = L3Delta ξ * (Real.pi * (L3Delta (ξ + y) + L3Delta (ξ - y))) := by
    intro ξ
    show ∫ z, L3Delta ξ * (L3k z * (Real.cos (z * ξ) * Real.cos (y * z))) = _
    rw [MeasureTheory.integral_const_mul, integral_L3k_cos_cos ξ y]
  simp_rw [hinner]
  have hpt : ∀ ξ, L3Delta ξ * (Real.pi * (L3Delta (ξ + y) + L3Delta (ξ - y)))
      = Real.pi * (L3Delta ξ * L3Delta (ξ + y))
        + Real.pi * (L3Delta ξ * L3Delta (ξ - y)) := by
    intro ξ; ring
  simp_rw [hpt]
  have hi1 : Integrable (fun ξ => Real.pi * (L3Delta ξ * L3Delta (ξ + y))) :=
    (integrable_L3Delta_mul_L3Delta_shift y).const_mul _
  have hi2 : Integrable (fun ξ => Real.pi * (L3Delta ξ * L3Delta (ξ - y))) := by
    have := integrable_L3Delta_mul_L3Delta_shift (-y)
    simpa [sub_eq_add_neg] using this.const_mul (Real.pi)
  rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  have hsub2 : ∫ ξ, L3Delta ξ * L3Delta (ξ - y) = ∫ ξ, L3Delta ξ * L3Delta (ξ + y) := by
    rw [← integral_neg_eq_self (fun ξ => L3Delta ξ * L3Delta (ξ - y)) volume]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    show L3Delta (-u) * L3Delta (-u - y) = L3Delta u * L3Delta (u + y)
    rw [L3Delta_neg, show -u - y = -(u + y) by ring, L3Delta_neg]
  rw [hsub2]
  rw [show (∫ ξ, L3Delta ξ * L3Delta (ξ + y)) = ∫ ξ, L3Delta ξ * L3Delta (y + ξ) from by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with ξ
    rw [add_comm ξ y]]
  ring

/-- `∫ j = 4π/3` -/
theorem L3j_integral : ∫ z, L3j z = 4 * Real.pi / 3 := by
  have h := fourier_jackson 0
  simp only [zero_mul, Real.cos_zero, mul_one, zero_add] at h
  rw [h]
  have h2 : ∫ ξ, L3Delta ξ * L3Delta ξ = 2 / 3 := integral_L3Delta_sq
  rw [h2]
  ring

end Jackson

/-! ## Fact 5(a): the angular transform of the shifted Fejér pair -/

section Psi

lemma integrable_L3k_mul_sin (w : ℝ) : Integrable (fun z => L3k z * Real.sin (w * z)) :=
  integrable_L3k_mul_bounded (by fun_prop) fun z => Real.abs_sin_le_one (w * z)

lemma integrable_L3k_shift_mul_cos (w : ℝ) :
    Integrable (fun z => L3k (z - Real.pi) * Real.cos (w * z)) := by
  have hb : Integrable (fun z : ℝ => L3k (z - Real.pi)) := by
    have h := integrable_L3k.comp_add_left (-Real.pi)
    simpa [sub_eq_add_neg, add_comm] using h
  refine hb.norm.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one (w * z))

lemma integral_L3k_sin_zero (w : ℝ) : ∫ z, L3k z * Real.sin (w * z) = 0 := by
  rw [integral_eq_zero_of_odd (f := fun z => L3k z * Real.sin (w * z))]
  intro z
  rw [show w * -z = -(w * z) by ring, Real.sin_neg, L3k_neg]
  ring

/-- **Fact 5(a)**: the angular transform of `ψ = k(·) + k(· - π)` -/
theorem fourier_psi (y : ℝ) :
    ∫ z, L3psi z * Real.cos (y * z)
      = 2 * Real.pi * (L3Delta y + L3Delta y * Real.cos (Real.pi * y)) := by
  have hsplit : ∫ z, L3psi z * Real.cos (y * z)
      = (∫ z, L3k z * Real.cos (y * z)) + ∫ z, L3k (z - Real.pi) * Real.cos (y * z) := by
    rw [← MeasureTheory.integral_add (integrable_L3k_mul_cos y) (integrable_L3k_shift_mul_cos y)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    simp only [L3psi]
    ring
  rw [hsplit, fourier_fejer y]
  have hshift : ∫ z, L3k (z - Real.pi) * Real.cos (y * z)
      = ∫ w, L3k w * Real.cos (y * (w + Real.pi)) := by
    have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun z : ℝ => L3k (z - Real.pi) * Real.cos (y * z)) Real.pi
    rw [← h]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with w
    show L3k (Real.pi + w - Real.pi) * Real.cos (y * (Real.pi + w))
      = L3k w * Real.cos (y * (w + Real.pi))
    rw [show Real.pi + w - Real.pi = w by ring, show y * (Real.pi + w) = y * (w + Real.pi) by ring]
  rw [hshift]
  have hpw : ∀ w : ℝ, L3k w * Real.cos (y * (w + Real.pi))
      = Real.cos (Real.pi * y) * (L3k w * Real.cos (y * w))
        - Real.sin (Real.pi * y) * (L3k w * Real.sin (y * w)) := by
    intro w
    rw [show y * (w + Real.pi) = y * w + y * Real.pi by ring, Real.cos_add,
      show y * Real.pi = Real.pi * y by ring]
    ring
  simp_rw [hpw]
  rw [MeasureTheory.integral_sub ((integrable_L3k_mul_cos y).const_mul _)
      ((integrable_L3k_mul_sin y).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    fourier_fejer y, integral_L3k_sin_zero y]
  ring

/-- `∫ ψ = 4π` -/
theorem L3psi_integral : ∫ z, L3psi z = 4 * Real.pi := by
  have h := fourier_psi 0
  simp only [zero_mul, Real.cos_zero, mul_one, mul_zero] at h
  rw [h]
  have h1 : L3Delta 0 = 1 := by simp [L3Delta]
  rw [h1]
  ring

end Psi

/-! ## The Fourier facts restated with the `L3hat` notation (for Parts 3 and 4) -/

section HatForms

lemma L3hat_L3Delta (z : ℝ) : L3hat L3Delta z = L3k z := fourier_triangle z

lemma L3hat_L3k (y : ℝ) : L3hat L3k y = 2 * Real.pi * L3Delta y := fourier_fejer y

lemma L3hat_L3j (y : ℝ) :
    L3hat L3j y = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ) := fourier_jackson y

lemma L3hat_L3psi (y : ℝ) :
    L3hat L3psi y = 2 * Real.pi * (L3Delta y + L3Delta y * Real.cos (Real.pi * y)) :=
  fourier_psi y

lemma L3hat_L3k_eq_zero {y : ℝ} (h : 1 ≤ |y|) : L3hat L3k y = 0 := by
  rw [L3hat_L3k, L3Delta_eq_zero_of_one_le_abs h, mul_zero]

lemma L3hat_L3psi_eq_zero {y : ℝ} (h : 1 ≤ |y|) : L3hat L3psi y = 0 := by
  rw [L3hat_L3psi, L3Delta_eq_zero_of_one_le_abs h]
  ring

/-- the triangle–triangle autocorrelation vanishes for `|y| ≥ 2` -/
lemma integral_L3Delta_mul_shift_eq_zero {y : ℝ} (h : 2 ≤ |y|) :
    ∫ ξ, L3Delta ξ * L3Delta (y + ξ) = 0 := by
  have hzero : ∀ ξ : ℝ, L3Delta ξ * L3Delta (y + ξ) = 0 := by
    intro ξ
    by_cases h1 : 1 ≤ |ξ|
    · rw [L3Delta_eq_zero_of_one_le_abs h1, zero_mul]
    · push_neg at h1
      have h2 : 1 ≤ |y + ξ| := by
        by_contra h2
        push_neg at h2
        have hb : |y| ≤ |y + ξ| + |ξ| := by
          simpa using abs_sub_le (y + ξ) 0 ξ
        linarith
      rw [L3Delta_eq_zero_of_one_le_abs h2, mul_zero]
  simp [hzero]

lemma L3hat_L3j_eq_zero {y : ℝ} (h : 2 ≤ |y|) : L3hat L3j y = 0 := by
  rw [L3hat_L3j, integral_L3Delta_mul_shift_eq_zero h, mul_zero]

end HatForms

end D4
end

end


/-! ### Part 3 -/

section

/-
PART 3: Lemmas 2, 3, 4 of the proof of Lemma 3.

Quadratic forms and the smoothed main term.  Part 1 (pointwise kernel facts) and
Part 2 (the Fourier facts) enter as explicit section hypotheses with the fixed names.
-/
open MeasureTheory intervalIntegral
open scoped ComplexConjugate

noncomputable section

namespace D4

/-! ### Auxiliary definitions of Part 3

`L3chat` is the complex ("exponential") angular transform.  Part 1 and Part 2 only ever
produce the cosine version `L3hat`; for **even** kernels the two agree (lemma
`L3chat_eq_L3hat`), and every kernel of the proof except the smoothed weight `w` is even.
For `w` the cosine transform and the exponential transform *differ*, and it is the
exponential one that the argument needs (see the note in `l3_chat_w`). -/

/-- the complex exponential `e^{ixu}` -/
noncomputable def L3ce (x u : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))

/-- the complex angular transform -/
noncomputable def L3chat (g : ℝ → ℝ) (x : ℝ) : ℂ := ∫ u, (g u : ℂ) * L3ce x u

/-- the exponential sum `P(u) = ∑ i, amp i * e^{i μ_i u}` -/
noncomputable def L3P {ι : Type} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) : ℂ :=
  ∑ i, amp i * L3ce (μ i) u

section Basic

@[simp] lemma L3ce_zero_left (u : ℝ) : L3ce 0 u = 1 := by
  simp [L3ce]

@[simp] lemma L3ce_zero_right (x : ℝ) : L3ce x 0 = 1 := by
  simp [L3ce]

lemma L3ce_re (x u : ℝ) : (L3ce x u).re = Real.cos (x * u) := by
  unfold L3ce
  rw [show Complex.I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re (x * u)

lemma L3ce_im (x u : ℝ) : (L3ce x u).im = Real.sin (x * u) := by
  unfold L3ce
  rw [show Complex.I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im (x * u)

lemma L3ce_add (x y u : ℝ) : L3ce (x + y) u = L3ce x u * L3ce y u := by
  unfold L3ce
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma L3ce_add_u (x u v : ℝ) : L3ce x (u + v) = L3ce x u * L3ce x v := by
  unfold L3ce
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma L3ce_conj (x u : ℝ) : conj (L3ce x u) = L3ce (-x) u := by
  unfold L3ce
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma norm_L3ce (x u : ℝ) : ‖L3ce x u‖ = 1 := by
  unfold L3ce
  rw [show Complex.I * (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (x * u)

end Basic

/-! ## Lemma 2: the quadratic-form identity

The document's `quad_form` is stated with the *exponential* transform `ĝ(x) = ∫ g(u)e^{ixu}du`.
With the fixed interface's cosine transform `L3hat` it is **false** for functions that are not
even: `∫ g|P|² = ∑∑ a_i conj(a_j) ĝ(μ_i-μ_j)` needs the odd part of `ĝ` as well, and only the
pairing `(i,j) ↔ (j,i)` of the Hermitian coefficient matrix kills it when `ĝ` is real, i.e. when
`g` is even.  (Explicit counterexample: `ι = {0,1}`, `μ = (0,x)`, `amp = (1, i)`, `g` with
`∫ g(u) sin(xu) du = 1`: then `∫g|P|² = 2∫g - 2` but the `L3hat`-sum is `2∫g`.)
So we prove both forms: the exponential one (`l3_quad_form_chat`, no hypothesis on `g`) and the
cosine one (`l3_quad_form`, for even `g`).  The exponential form is the one the rest of the
argument (Lemma 3 applied to the non-even weight `w`) actually uses. -/
section QuadForm

lemma continuous_L3ce (x : ℝ) : Continuous fun u => L3ce x u := by
  unfold L3ce; fun_prop

lemma continuous_L3P {ι : Type} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) :
    Continuous fun u => L3P μ amp u := by
  unfold L3P
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_L3ce (μ i))

lemma normSq_L3P {ι : Type} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) :
    ((‖L3P μ amp u‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, amp i * conj (amp j) * L3ce (μ i - μ j) u := by
  rw [Complex.sq_norm, ← Complex.mul_conj, L3P, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, L3ce_conj, sub_eq_add_neg]
  rw [L3ce_add]
  ring

/-- the pointwise identity `(g u)|P(u)|² = ∑∑ (g u) a_i conj(a_j) e^{i(μ_i-μ_j)u}` -/
lemma mul_normSq_L3P {ι : Type} [Fintype ι] (g : ℝ → ℝ) (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) :
    ((g u * ‖L3P μ amp u‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, (g u : ℂ) * (amp i * conj (amp j) * L3ce (μ i - μ j) u) := by
  have h1 : ((g u * ‖L3P μ amp u‖ ^ 2 : ℝ) : ℂ)
      = (g u : ℂ) * ((‖L3P μ amp u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, normSq_L3P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- the boundedness input: `‖P‖` is bounded by `∑ ‖amp i‖` -/
lemma norm_L3P_le {ι : Type} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) :
    ‖L3P μ amp u‖ ≤ ∑ i, ‖amp i‖ := by
  calc ‖L3P μ amp u‖ ≤ ∑ i, ‖amp i * L3ce (μ i) u‖ := norm_sum_le _ _
    _ = ∑ i, ‖amp i‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, norm_L3ce, mul_one]

/-- `g|P|²` is integrable for integrable `g` -/
lemma integrable_mul_normSq_L3P {ι : Type} [Fintype ι] {g : ℝ → ℝ} (hg : Integrable g)
    (μ : ι → ℝ) (amp : ι → ℂ) :
    Integrable (fun u => g u * ‖L3P μ amp u‖ ^ 2) := by
  set c : ℝ := ∑ i, ‖amp i‖ with hc
  have hmeas : AEStronglyMeasurable (fun u => ‖L3P μ amp u‖ ^ 2) volume :=
    ((continuous_L3P μ amp).norm.pow 2).aestronglyMeasurable
  have hbdd : ∀ᵐ u ∂volume, ‖‖L3P μ amp u‖ ^ 2‖ ≤ c ^ 2 := by
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_L3P_le μ amp u) 2
  exact (Integrable.bdd_mul hg hmeas hbdd).congr (ae_of_all volume fun u => by ring)

/-- `e^{ixu}` is fixed on `u`-integrability: `(g u) e^{ixu}` is integrable -/
lemma integrable_L3ce_mul {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    Integrable (fun u => (g u : ℂ) * L3ce x u) := by
  have h1 : Integrable (fun u => (g u : ℂ)) := hg.ofReal
  have hmeas : AEStronglyMeasurable (fun u => L3ce x u) volume :=
    (continuous_L3ce x).aestronglyMeasurable
  have hbdd : ∀ᵐ u ∂volume, ‖L3ce x u‖ ≤ 1 := by
    filter_upwards with u
    rw [norm_L3ce]
  exact (Integrable.bdd_mul h1 hmeas hbdd).congr (ae_of_all volume fun u => by ring)

lemma integrable_L3ce_mul_const {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) (c : ℂ) :
    Integrable (fun u => (g u : ℂ) * (c * L3ce x u)) := by
  have hmeas : AEStronglyMeasurable (fun _ : ℝ => c) volume := aestronglyMeasurable_const
  have hbdd : ∀ᵐ u ∂volume, ‖(fun _ : ℝ => c) u‖ ≤ ‖c‖ := by
    filter_upwards with u
    rfl
  exact (Integrable.bdd_mul (integrable_L3ce_mul hg x) hmeas hbdd).congr
    (ae_of_all volume fun u => by ring)

/-- **Lemma 2, exponential form.**  For integrable `g`,
`∫ g|P|² = ∑∑ a_i conj(a_j) ĝ(μ_i - μ_j)`, with `ĝ(x) = ∫ g(u)e^{ixu}du`. -/
theorem l3_quad_form_chat {ι : Type} [Fintype ι] (g : ℝ → ℝ) (hg : Integrable g)
    (μ : ι → ℝ) (amp : ι → ℂ) :
    ((∫ u, g u * ‖L3P μ amp u‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, amp i * conj (amp j) * L3chat g (μ i - μ j) := by
  refine (_root_.integral_ofReal (𝕜 := ℂ)
    (f := fun u => g u * ‖L3P μ amp u‖ ^ 2) (μ := volume)).symm.trans ?_
  calc ∫ u, ((g u * ‖L3P μ amp u‖ ^ 2 : ℝ) : ℂ)
      = ∫ u, ∑ i, ∑ j, (g u : ℂ) * (amp i * conj (amp j) * L3ce (μ i - μ j) u) := by
        exact integral_congr_ae (ae_of_all volume fun u => mul_normSq_L3P g μ amp u)
    _ = ∑ i, ∑ j, ∫ u, (g u : ℂ) * (amp i * conj (amp j) * L3ce (μ i - μ j) u) := by
        rw [MeasureTheory.integral_finset_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [MeasureTheory.integral_finset_sum]
          intro j _
          exact integrable_L3ce_mul_const hg _ _
        · intro i _
          exact integrable_finset_sum _ fun j _ => integrable_L3ce_mul_const hg _ _
    _ = ∑ i, ∑ j, amp i * conj (amp j) * L3chat g (μ i - μ j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [L3chat]
        rw [show (fun u => (g u : ℂ) * (amp i * conj (amp j) * L3ce (μ i - μ j) u))
              = (fun u => (amp i * conj (amp j)) * ((g u : ℂ) * L3ce (μ i - μ j) u)) from
            funext fun u => by ring,
          MeasureTheory.integral_const_mul]

end QuadForm

/-! ## Bridge: the cosine and exponential transforms agree on even integrable functions -/
section Bridge

open Filter

lemma integrable_mul_cos {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    Integrable (fun u => g u * Real.cos (x * u)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.cos (x * u)) volume :=
    (by fun_prop : Continuous fun u : ℝ => Real.cos (x * u)).aestronglyMeasurable
  have hbdd : ∀ᵐ u ∂volume, ‖Real.cos (x * u)‖ ≤ 1 := by
    filter_upwards with u
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  exact (Integrable.bdd_mul hg hmeas hbdd).congr (ae_of_all volume fun u => mul_comm _ _)

lemma integrable_mul_sin {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    Integrable (fun u => g u * Real.sin (x * u)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.sin (x * u)) volume :=
    (by fun_prop : Continuous fun u : ℝ => Real.sin (x * u)).aestronglyMeasurable
  have hbdd : ∀ᵐ u ∂volume, ‖Real.sin (x * u)‖ ≤ 1 := by
    filter_upwards with u
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  exact (Integrable.bdd_mul hg hmeas hbdd).congr (ae_of_all volume fun u => mul_comm _ _)

lemma L3integral_eq_zero_of_odd {f : ℝ → ℝ} (h : ∀ u, f (-u) = -f u) : ∫ u, f u = 0 := by
  have h1 : (∫ u, f u) = ∫ u, f (-u) := (integral_neg_eq_self f volume).symm
  have h2 : (∫ u, f (-u)) = -∫ u, f u := by
    rw [← MeasureTheory.integral_neg]
    exact integral_congr_ae (ae_of_all volume h)
  linarith

lemma integral_mul_sin_eq_zero_of_even {g : ℝ → ℝ} (hev : ∀ u, g (-u) = g u) (x : ℝ) :
    ∫ u, g u * Real.sin (x * u) = 0 := by
  refine L3integral_eq_zero_of_odd fun u => ?_
  show g (-u) * Real.sin (x * (-u)) = -(g u * Real.sin (x * u))
  rw [hev u, show x * (-u) = -(x * u) by ring, Real.sin_neg]
  ring

lemma L3chat_re {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    (L3chat g x).re = ∫ u, g u * Real.cos (x * u) := by
  refine (integral_re (f := fun u => (g u : ℂ) * L3ce x u) (integrable_L3ce_mul hg x)).symm.trans ?_
  exact integral_congr_ae (ae_of_all volume fun u => by
    simp only [RCLike.re_to_complex, L3ce_re, L3ce_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero])

lemma L3chat_im {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    (L3chat g x).im = ∫ u, g u * Real.sin (x * u) := by
  refine (integral_im (f := fun u => (g u : ℂ) * L3ce x u) (integrable_L3ce_mul hg x)).symm.trans ?_
  exact integral_congr_ae (ae_of_all volume fun u => by
    simp only [RCLike.im_to_complex, L3ce_re, L3ce_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero])

lemma L3chat_eq_L3hat {g : ℝ → ℝ} (hg : Integrable g) (hev : ∀ u, g (-u) = g u) (x : ℝ) :
    L3chat g x = ((L3hat g x : ℝ) : ℂ) := by
  rw [Complex.ext_iff]
  constructor
  · rw [L3chat_re hg x, L3hat, Complex.ofReal_re]
  · rw [L3chat_im hg x, integral_mul_sin_eq_zero_of_even hev x, Complex.ofReal_im]

/-- **Lemma 2, cosine form** (the document's shape), for **even** `g`. -/
theorem l3_quad_form {ι : Type} [Fintype ι] (g : ℝ → ℝ) (hg : Integrable g)
    (hev : ∀ u, g (-u) = g u) (μ : ι → ℝ) (amp : ι → ℂ) :
    ((∫ u, g u * ‖L3P μ amp u‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, amp i * conj (amp j) * ((L3hat g (μ i - μ j) : ℝ) : ℂ) := by
  rw [l3_quad_form_chat g hg μ amp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L3chat_eq_L3hat hg hev]

end Bridge

/-! ## Lemma 3: the quadratic form against a band-limited weight -/
section Support

lemma norm_L3chat_le {g : ℝ → ℝ} (hg : Integrable g) (hgnn : ∀ u, 0 ≤ g u) (x : ℝ) :
    ‖L3chat g x‖ ≤ ∫ u, g u := by
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all volume fun u => ?_)
  change ‖(g u : ℂ) * L3ce x u‖ = g u
  rw [norm_mul, norm_L3ce, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hgnn u)]

lemma L3chat_zero {g : ℝ → ℝ} (hg : Integrable g) : L3chat g 0 = ((∫ u, g u : ℝ) : ℂ) := by
  rw [Complex.ext_iff]
  constructor
  · rw [L3chat_re hg 0, Complex.ofReal_re]
    simp
  · rw [L3chat_im hg 0, Complex.ofReal_im]
    simp

lemma re_amp_mul_conj (a : ℂ) (r : ℝ) : (a * conj a * ((r : ℝ) : ℂ)).re = ‖a‖ ^ 2 * r := by
  have h : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm]
  rw [h, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Lemma 3 (support lemma).**  If `g ≥ 0` is integrable and its exponential transform
vanishes off `[-R,R]`, then `∫ g|P|²` is within `G₀·B_R` of `G₀·A`, `G₀ = ∫ g`. -/
theorem l3_quad_form_bound {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℝ → ℝ}
    (hg : Integrable g) (hgnn : ∀ u, 0 ≤ g u) {R : ℝ} (hR : 0 < R)
    (hvan : ∀ x, R < |x| → L3chat g x = 0) (μ : ι → ℝ) (amp : ι → ℂ) :
    |(∫ u, g u * ‖L3P μ amp u‖ ^ 2) - (∫ u, g u) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (∫ u, g u) * ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |μ i - μ j| ≤ R), ‖amp i‖ * ‖amp j‖ := by
  set G0 : ℝ := ∫ u, g u with hG0
  have hG0nn : 0 ≤ G0 := by
    rw [hG0]; exact integral_nonneg hgnn
  have hI : ∫ u, g u * ‖L3P μ amp u‖ ^ 2
      = ∑ i, ∑ j, (amp i * conj (amp j) * L3chat g (μ i - μ j)).re := by
    have h := congrArg Complex.re (l3_quad_form_chat g hg μ amp)
    simpa only [Complex.ofReal_re, Complex.re_sum] using h
  -- the diagonal terms
  have hdiag : ∀ i, (amp i * conj (amp i) * L3chat g (μ i - μ i)).re = ‖amp i‖ ^ 2 * G0 := by
    intro i
    rw [sub_self, L3chat_zero hg, ← hG0, re_amp_mul_conj]
  -- split off the diagonal
  have hstep : ∀ i, ∑ j, (amp i * conj (amp j) * L3chat g (μ i - μ j)).re
      = (∑ j, (if j = i then 0
          else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)) + G0 * ‖amp i‖ ^ 2 := by
    intro i
    have hpt : ∀ j, (amp i * conj (amp j) * L3chat g (μ i - μ j)).re
        = (if j = i then 0 else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)
          + (if j = i then (amp i * conj (amp j) * L3chat g (μ i - μ j)).re else 0) := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp only [h, if_false]; ring
    calc ∑ j, (amp i * conj (amp j) * L3chat g (μ i - μ j)).re
        = ∑ j, ((if j = i then 0 else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)
            + (if j = i then (amp i * conj (amp j) * L3chat g (μ i - μ j)).re else 0)) :=
          Finset.sum_congr rfl fun j _ => hpt j
      _ = (∑ j, (if j = i then 0
              else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re))
            + ∑ j, (if j = i then (amp i * conj (amp j) * L3chat g (μ i - μ j)).re else 0) :=
          Finset.sum_add_distrib
      _ = (∑ j, (if j = i then 0
              else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)) + G0 * ‖amp i‖ ^ 2 := by
          rw [Finset.sum_ite_eq' Finset.univ i
            (fun j => (amp i * conj (amp j) * L3chat g (μ i - μ j)).re), if_pos (Finset.mem_univ i),
            hdiag i]
          ring
  have hI2 : ∑ i, ∑ j, (amp i * conj (amp j) * L3chat g (μ i - μ j)).re
      = (∑ i, ∑ j, (if j = i then 0
          else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)) + G0 * ∑ i, ‖amp i‖ ^ 2 := by
    calc ∑ i, ∑ j, (amp i * conj (amp j) * L3chat g (μ i - μ j)).re
        = ∑ i, ((∑ j, (if j = i then 0
              else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)) + G0 * ‖amp i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ => hstep i
      _ = (∑ i, ∑ j, (if j = i then 0
              else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re))
            + ∑ i, G0 * ‖amp i‖ ^ 2 := Finset.sum_add_distrib
      _ = (∑ i, ∑ j, (if j = i then 0
              else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)) + G0 * ∑ i, ‖amp i‖ ^ 2 := by
          rw [Finset.mul_sum]
  -- the off-diagonal pointwise bound
  have hpt : ∀ (i j : ι), |if j = i then 0
      else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re|
      ≤ G0 * (if (j ≠ i ∧ |μ i - μ j| ≤ R) then ‖amp i‖ * ‖amp j‖ else 0) := by
    intro i j
    by_cases hji : j = i
    · simp [hji]
    · rw [if_neg hji]
      have h1 : |(amp i * conj (amp j) * L3chat g (μ i - μ j)).re|
          ≤ ‖amp i * conj (amp j) * L3chat g (μ i - μ j)‖ := Complex.abs_re_le_norm _
      have h2 : ‖amp i * conj (amp j) * L3chat g (μ i - μ j)‖
          = ‖amp i‖ * ‖amp j‖ * ‖L3chat g (μ i - μ j)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
      by_cases hR' : |μ i - μ j| ≤ R
      · rw [if_pos ⟨hji, hR'⟩]
        have h3 : ‖L3chat g (μ i - μ j)‖ ≤ G0 := norm_L3chat_le hg hgnn _
        have h4 : ‖amp i * conj (amp j) * L3chat g (μ i - μ j)‖ ≤ ‖amp i‖ * ‖amp j‖ * G0 := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc |(amp i * conj (amp j) * L3chat g (μ i - μ j)).re|
            ≤ ‖amp i * conj (amp j) * L3chat g (μ i - μ j)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖amp i‖ * ‖amp j‖ * G0 := h4
          _ = G0 * (‖amp i‖ * ‖amp j‖) := by ring
      · rw [if_neg (by tauto), hvan (μ i - μ j) (lt_of_not_ge hR')]
        simp
  rw [hI]
  rw [hI2]
  rw [add_sub_cancel_right]
  calc |∑ i, ∑ j, (if j = i then 0
        else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)|
      ≤ ∑ i, |∑ j, (if j = i then 0
          else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |if j = i then 0
          else (amp i * conj (amp j) * L3chat g (μ i - μ j)).re| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, G0 * (if (j ≠ i ∧ |μ i - μ j| ≤ R) then ‖amp i‖ * ‖amp j‖ else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = G0 * ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |μ i - μ j| ≤ R), ‖amp i‖ * ‖amp j‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases h : j ≠ i ∧ |μ i - μ j| ≤ R <;> simp [h]

end Support

/-! ## Lemma 4: the smoothed weight

The hypotheses from Part 1 (`Integrable`, nonnegativity, `j ≤ 1`, continuity) and Part 2
(`fourier_jackson`, `L3j_integral = 4π/3`) are explicit parameters of each lemma below,
under the fixed names `hL3j_*`, `fourier_jackson`, `L3j_integral`. -/
section Smooth

/-- `J = ∫_ℝ j` (equal to `4π/3` by `L3j_integral`) -/
noncomputable def L3J : ℝ := ∫ z, L3j z

/-- the smoothing kernel `φ(u) = (R/J) j(Ru)` -/
noncomputable def L3phi3 (R : ℝ) (u : ℝ) : ℝ := (R / L3J) * L3j (R * u)

/-- the smoothed indicator `w(u) = ∫_a^b φ(u - v) dv` -/
noncomputable def L3w3 (a b R : ℝ) (u : ℝ) : ℝ := ∫ v in a..b, L3phi3 R (u - v)

lemma L3k_even (z : ℝ) : L3k (-z) = L3k z := by
  unfold L3k
  rw [show -z / 2 = -(z / 2) by ring, Real.sinc_neg]

lemma L3j_even (z : ℝ) : L3j (-z) = L3j z := by
  unfold L3j
  rw [L3k_even]

lemma L3J_pos (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3) : 0 < L3J := by
  unfold L3J
  rw [h4]
  positivity

lemma L3phi3_nonneg (h1 : ∀ z, 0 ≤ L3j z) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    0 ≤ L3phi3 R u := by
  have hJ := L3J_pos h3 h4
  unfold L3phi3
  exact mul_nonneg (by positivity) (h1 _)

lemma L3phi3_le (h2 : ∀ z, L3j z ≤ 1) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    L3phi3 R u ≤ R / L3J := by
  have hJ := L3J_pos h3 h4
  unfold L3phi3
  exact mul_le_of_le_one_right (by positivity) (h2 _)

lemma L3phi3_cont (h5 : Continuous L3j) (R : ℝ) : Continuous (L3phi3 R) := by
  unfold L3phi3
  exact continuous_const.mul (h5.comp (continuous_const.mul continuous_id))

lemma L3phi3_even (R : ℝ) (u : ℝ) : L3phi3 R (-u) = L3phi3 R u := by
  unfold L3phi3
  rw [show R * -u = -(R * u) by ring, L3j_even]

lemma L3phi3_integrable (h3 : Integrable L3j) (R : ℝ) : Integrable (L3phi3 R) := by
  unfold L3phi3
  by_cases hR : R = 0
  · subst hR; simp
  · exact ((MeasureTheory.integrable_comp_mul_left_iff L3j hR).mpr h3).const_mul _

lemma L3phi3_integral (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    {R : ℝ} (hR : 0 < R) : ∫ u, L3phi3 R u = 1 := by
  have hJ := L3J_pos h3 h4
  have h1 : ∫ u, L3j (R * u) = R⁻¹ * ∫ z, L3j z := by
    have h := MeasureTheory.Measure.integral_comp_mul_left (fun z => L3j z) R
    rw [h, smul_eq_mul, abs_of_pos (inv_pos.mpr hR)]
  unfold L3phi3
  rw [MeasureTheory.integral_const_mul, h1, h4]
  unfold L3J
  rw [h4]
  field_simp

lemma L3phi3_hat (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    {R : ℝ} (hR : 0 < R) (x : ℝ) :
    L3hat (L3phi3 R) x = L3hat L3j (x / R) / L3J := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hJ : L3J ≠ 0 := ne_of_gt (L3J_pos h3 h4)
  have h1 : ∫ u, L3j (R * u) * Real.cos (x * u)
      = R⁻¹ * ∫ z, L3j z * Real.cos (x / R * z) := by
    have hcongr : ∫ u, L3j (R * u) * Real.cos (x * u)
        = ∫ u, L3j (R * u) * Real.cos (x / R * (R * u)) :=
      integral_congr_ae (ae_of_all volume fun u => by
        beta_reduce
        rw [show x / R * (R * u) = x * u by field_simp])
    rw [hcongr]
    have h := MeasureTheory.Measure.integral_comp_mul_left
      (fun z => L3j z * Real.cos (x / R * z)) R
    rw [h, smul_eq_mul, abs_of_pos (inv_pos.mpr hR)]
  unfold L3hat L3phi3
  rw [show (fun u => R / L3J * L3j (R * u) * Real.cos (x * u))
      = (fun u => R / L3J * (L3j (R * u) * Real.cos (x * u))) from funext fun u => by ring,
    MeasureTheory.integral_const_mul, h1]
  field_simp

/-- the exponential transform of `φ` is the (real) cosine transform, `φ` being even -/
lemma L3chat_L3phi3 (h3 : Integrable L3j) (R : ℝ) (x : ℝ) :
    L3chat (L3phi3 R) x = ((L3hat (L3phi3 R) x : ℝ) : ℂ) :=
  L3chat_eq_L3hat (L3phi3_integrable h3 R) (L3phi3_even R) x

/-- the transform of the Jackson kernel vanishes outside `[-2,2]` (restated
with the `fourier_jackson` hypothesis kept for interface uniformity) -/
lemma L3hat_L3j_eq_zero_aux (h6 : ∀ y : ℝ,
      ∫ z, L3j z * Real.cos (y * z) = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ))
    {y : ℝ} (hy : 2 < |y|) : L3hat L3j y = 0 :=
  L3hat_L3j_eq_zero (le_of_lt hy)

lemma L3hat_L3phi3_eq_zero (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    (h6 : ∀ y : ℝ,
      ∫ z, L3j z * Real.cos (y * z) = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ))
    {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : 2 * R < |x|) :
    L3chat (L3phi3 R) x = 0 := by
  rw [L3chat_L3phi3 h3 R x, L3phi3_hat h3 h4 hR x]
  have h2 : 2 < |x / R| := by
    rw [abs_div, abs_of_pos hR, lt_div_iff₀ hR]
    linarith
  rw [L3hat_L3j_eq_zero_aux h6 h2]
  simp

lemma L3chat_L3phi3_norm_le (h1 : ∀ z, 0 ≤ L3j z) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    ‖L3chat (L3phi3 R) x‖ ≤ 1 := by
  have hJ := L3J_pos h3 h4
  rw [L3chat_L3phi3 h3 R x, Complex.norm_real, Real.norm_eq_abs, L3phi3_hat h3 h4 hR x,
    abs_div, abs_of_pos hJ]
  rw [div_le_one hJ]
  calc |L3hat L3j (x / R)| ≤ ∫ z, |L3j z * Real.cos (x / R * z)| := by
        unfold L3hat
        exact MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ z, L3j z := by
        have hcos : Integrable (fun z => L3j z * Real.cos (x / R * z)) := by
          have hmeas : AEStronglyMeasurable (fun z : ℝ => Real.cos (x / R * z)) volume :=
            (by fun_prop : Continuous fun z : ℝ => Real.cos (x / R * z)).aestronglyMeasurable
          have hbdd : ∀ᵐ z ∂volume, ‖Real.cos (x / R * z)‖ ≤ 1 := by
            filter_upwards with z
            rw [Real.norm_eq_abs]
            exact Real.abs_cos_le_one _
          exact (Integrable.bdd_mul h3 hmeas hbdd).congr (ae_of_all volume fun z => mul_comm _ _)
        refine MeasureTheory.integral_mono hcos.abs h3 (fun z => ?_)
        rw [abs_mul, abs_of_nonneg (h1 z)]
        calc L3j z * |Real.cos (x / R * z)| ≤ L3j z * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (h1 z)
          _ = L3j z := mul_one _
    _ = L3J := rfl

end Smooth

/-! ### The weight `w = φ ⋆ 1_[a,b]` -/
section Weight

open scoped Convolution

/-- the indicator of `[a,b]` -/
noncomputable def L3ind (a b : ℝ) : ℝ → ℝ := (Set.Icc a b).indicator 1

lemma L3ind_integrable (a b : ℝ) : Integrable (L3ind a b) := by
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

lemma L3ind_integral {a b : ℝ} (hab : a ≤ b) : ∫ x, L3ind a b x = b - a := by
  unfold L3ind
  show ∫ x, (Set.Icc a b).indicator (fun _ => (1:ℝ)) x = b - a
  rw [MeasureTheory.integral_indicator_const (1:ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
    MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

/-- `w` is the convolution of `φ` with the indicator of `[a,b]` -/
lemma L3w3_eq_conv {a b : ℝ} (hab : a ≤ b) (R u : ℝ) :
    L3w3 a b R u = MeasureTheory.convolution (L3phi3 R) (L3ind a b)
      (ContinuousLinearMap.mul ℝ ℝ) volume u := by
  rw [MeasureTheory.convolution_def]
  simp only [L3ind]
  rw [show ∫ t, (ContinuousLinearMap.mul ℝ ℝ) (L3phi3 R t)
        ((Set.Icc a b).indicator (1 : ℝ → ℝ) (u - t))
      = ∫ t, L3phi3 R t * (Set.Icc a b).indicator (fun _ => (1:ℝ)) (u - t) from
    integral_congr_ae (ae_of_all volume fun t => by simp only [Pi.one_apply]; rfl)]
  have hmem : ∀ t : ℝ, (u - t ∈ Set.Icc a b) ↔ (t ∈ Set.Icc (u - b) (u - a)) := by
    intro t; simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hstep : ∀ t : ℝ, L3phi3 R t * (Set.Icc a b).indicator (fun _ => (1:ℝ)) (u - t)
      = (Set.Icc (u - b) (u - a)).indicator (fun s => L3phi3 R s) t := by
    intro t
    rw [Set.indicator_apply]
    by_cases h : u - t ∈ Set.Icc a b
    · rw [if_pos h, mul_one, Set.indicator_of_mem ((hmem t).mp h)]
    · rw [if_neg h, mul_zero, Set.indicator_of_notMem (fun hh => h ((hmem t).mpr hh))]
  rw [integral_congr_ae (ae_of_all volume hstep),
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : u - b ≤ u - a)]
  exact (intervalIntegral.integral_comp_sub_left (f := L3phi3 R) (d := u))

lemma L3w3_integrable (h3 : Integrable L3j) {a b : ℝ} (hab : a ≤ b) (R : ℝ) :
    Integrable (L3w3 a b R) := by
  have h1 : Integrable (MeasureTheory.convolution (L3phi3 R) (L3ind a b)
      (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    MeasureTheory.Integrable.integrable_convolution _ (L3phi3_integrable h3 R)
      (L3ind_integrable a b)
  exact h1.congr (ae_of_all volume fun u => (L3w3_eq_conv hab R u).symm)

lemma L3w3_nonneg (h1 : ∀ z, 0 ≤ L3j z) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) (u : ℝ) :
    0 ≤ L3w3 a b R u := by
  unfold L3w3
  exact intervalIntegral.integral_nonneg hab fun v _ => L3phi3_nonneg h1 h3 h4 hR (u - v)

lemma L3w3_le_one (h1 : ∀ z, 0 ≤ L3j z) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) (u : ℝ) :
    L3w3 a b R u ≤ 1 := by
  have hJ := L3J_pos h3 h4
  have hnn : ∀ v, 0 ≤ L3phi3 R (u - v) := fun v => L3phi3_nonneg h1 h3 h4 hR _
  have hint : Integrable (fun v => L3phi3 R (u - v)) := by
    have h2 : Integrable (fun v => L3phi3 R (v + u)) :=
      (L3phi3_integrable h3 R).comp_add_right u
    exact h2.comp_neg.congr (ae_of_all volume fun v => by ring_nf)
  unfold L3w3
  rw [intervalIntegral.integral_of_le hab]
  refine le_trans (MeasureTheory.setIntegral_le_integral hint (ae_of_all volume hnn)) ?_
  have h3' : ∫ v, L3phi3 R (u - v) = ∫ v, L3phi3 R v := by
    rw [← integral_neg_eq_self (fun v => L3phi3 R (u - v)) volume]
    rw [show (fun v => L3phi3 R (u - -v)) = (fun v => L3phi3 R (v + u)) from
      funext fun v => by rw [sub_neg_eq_add, add_comm]]
    exact MeasureTheory.integral_add_right_eq_self (L3phi3 R) u
  rw [h3', L3phi3_integral h3 h4 hR]

lemma L3w3_integral (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) : ∫ u, L3w3 a b R u = b - a := by
  have hconv := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
    (f := L3phi3 R) (g := L3ind a b) (μ := volume) (ν := volume)
    (L3phi3_integrable h3 R) (L3ind_integrable a b)
  rw [integral_congr_ae (ae_of_all volume fun u => L3w3_eq_conv hab R u), hconv]
  simp only [L3phi3_integral h3 h4 hR]
  have hmul : (ContinuousLinearMap.mul ℝ ℝ) (1:ℝ) (∫ x, L3ind a b x)
      = ∫ x, L3ind a b x := by simp
  rw [hmul, L3ind_integral hab]

/-- **Lemma 4(b), transform formula**: `ŵ(x) = φ̂(x)∫_a^b e^{ixv}dv` for the *exponential*
transform (the cosine transform of `w` is *not* this, `w` being non-even). -/
lemma L3chat_w (h3 : Integrable L3j) {a b R : ℝ} (hab : a ≤ b) (hR0 : R ≠ 0) (x : ℝ) :
    L3chat (L3w3 a b R) x = L3chat (L3phi3 R) x * ∫ v in a..b, L3ce x v := by
  set F : ℝ → ℂ := fun t => (L3phi3 R t : ℂ) * L3ce x t with hF
  set G : ℝ → ℂ := fun s => ((L3ind a b s : ℝ) : ℂ) * L3ce x s with hG
  have hFint : Integrable F := by
    have h1 : Integrable (fun t => (L3phi3 R t : ℂ)) := (L3phi3_integrable h3 R).ofReal
    exact (Integrable.bdd_mul h1 (continuous_L3ce x).aestronglyMeasurable
      (by filter_upwards with t; rw [norm_L3ce])).congr
      (ae_of_all volume fun t => mul_comm _ _)
  have hGint : Integrable G := by
    have h1 : Integrable (fun s => ((L3ind a b s : ℝ) : ℂ)) := (L3ind_integrable a b).ofReal
    exact (Integrable.bdd_mul h1 (continuous_L3ce x).aestronglyMeasurable
      (by filter_upwards with t; rw [norm_L3ce])).congr
      (ae_of_all volume fun t => mul_comm _ _)
  have hpt : ∀ u : ℝ, MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ) volume u
      = L3ce x u * ((L3w3 a b R u : ℝ) : ℂ) := by
    intro u
    rw [MeasureTheory.convolution_def]
    simp only [hF, hG]
    rw [show ∫ t, (ContinuousLinearMap.mul ℂ ℂ) ((L3phi3 R t : ℂ) * L3ce x t)
          (((L3ind a b (u - t) : ℝ) : ℂ) * L3ce x (u - t))
        = ∫ t, (L3phi3 R t : ℂ) * L3ce x t
            * (((L3ind a b (u - t) : ℝ) : ℂ) * L3ce x (u - t)) from
      integral_congr_ae (ae_of_all volume fun t => by simp)]
    have hstep : ∀ t : ℝ, ((L3phi3 R t : ℂ) * L3ce x t) *
        ((((L3ind a b (u - t) : ℝ)) : ℂ) * L3ce x (u - t))
        = L3ce x u * ((L3phi3 R t * L3ind a b (u - t) : ℝ) : ℂ) := by
      intro t
      have hE : L3ce x t * L3ce x (u - t) = L3ce x u := by
        rw [← L3ce_add_u, show t + (u - t) = u by ring]
      calc ((L3phi3 R t : ℂ) * L3ce x t) * ((((L3ind a b (u - t) : ℝ)) : ℂ) * L3ce x (u - t))
          = ((L3phi3 R t * L3ind a b (u - t) : ℝ) : ℂ) * (L3ce x t * L3ce x (u - t)) := by
            push_cast; ring
        _ = ((L3phi3 R t * L3ind a b (u - t) : ℝ) : ℂ) * L3ce x u := by rw [hE]
        _ = L3ce x u * ((L3phi3 R t * L3ind a b (u - t) : ℝ) : ℂ) := by ring
    calc ∫ t, ((L3phi3 R t : ℂ) * L3ce x t)
            * ((((L3ind a b (u - t) : ℝ)) : ℂ) * L3ce x (u - t))
        = ∫ t, L3ce x u * ((L3phi3 R t * L3ind a b (u - t) : ℝ) : ℂ) :=
          integral_congr_ae (ae_of_all volume hstep)
      _ = L3ce x u * ∫ t, ((L3phi3 R t * L3ind a b (u - t) : ℝ) : ℂ) :=
          MeasureTheory.integral_const_mul _ _
      _ = L3ce x u * ((∫ t, L3phi3 R t * L3ind a b (u - t) : ℝ) : ℂ) := by
          exact congrArg (fun z => L3ce x u * z)
            (_root_.integral_ofReal (𝕜 := ℂ)
              (f := fun t => L3phi3 R t * L3ind a b (u - t)) (μ := volume))
      _ = L3ce x u * ((L3w3 a b R u : ℝ) : ℂ) := by
          have hw : L3w3 a b R u = ∫ t, L3phi3 R t * L3ind a b (u - t) := by
            rw [L3w3_eq_conv hab]
            rw [MeasureTheory.convolution_def]
            simp
          rw [hw]
  have hconv := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
    (f := F) (g := G) (μ := volume) (ν := volume) hFint hGint
  have hstart : L3chat (L3w3 a b R) x = ∫ u, L3ce x u * ((L3w3 a b R u : ℝ) : ℂ) := by
    rw [L3chat]
    exact integral_congr_ae (ae_of_all volume fun u => mul_comm _ _)
  have hleft : ∫ u, L3ce x u * ((L3w3 a b R u : ℝ) : ℂ)
      = ∫ u, MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ) volume u :=
    integral_congr_ae (ae_of_all volume fun u => (hpt u).symm)
  rw [hstart, hleft, hconv]
  rw [show (ContinuousLinearMap.mul ℂ ℂ) (∫ x, F x) (∫ y, G y)
      = (∫ x, F x) * (∫ y, G y) from by simp]
  rw [show (∫ x, F x) = L3chat (L3phi3 R) x from by rw [L3chat, hF]]
  congr 1
  rw [hG]
  have hkey : ∀ s : ℝ, ((L3ind a b s : ℝ) : ℂ) * L3ce x s
      = (Set.Icc a b).indicator (fun s => L3ce x s) s := by
    intro s
    unfold L3ind
    rw [Set.indicator_apply]
    by_cases h : s ∈ Set.Icc a b
    · rw [if_pos h, Set.indicator_of_mem h]; simp
    · rw [if_neg h, Set.indicator_of_notMem h]; simp
  rw [integral_congr_ae (ae_of_all volume hkey),
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ b)]

end Weight

/-! ### Consequences for `w` -/
section Weight2

lemma L3chat_w_norm_le (h1 : ∀ z, 0 ≤ L3j z) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) (x : ℝ) :
    ‖L3chat (L3w3 a b R) x‖ ≤ b - a := by
  calc ‖L3chat (L3w3 a b R) x‖ ≤ ∫ u, ‖(L3w3 a b R u : ℂ) * L3ce x u‖ := by
        unfold L3chat
        exact MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ u, L3w3 a b R u := by
        refine integral_congr_ae (ae_of_all volume fun u => ?_)
        beta_reduce
        rw [norm_mul, norm_L3ce, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (L3w3_nonneg h1 h3 h4 hab hR u)]
    _ = b - a := L3w3_integral h3 h4 hab hR

lemma L3chat_w_zero (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) :
    L3chat (L3w3 a b R) 0 = ((b - a : ℝ) : ℂ) := by
  rw [L3chat_zero (L3w3_integrable h3 hab R), L3w3_integral h3 h4 hab hR]

lemma L3chat_w_vanishes (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    (h6 : ∀ y : ℝ,
      ∫ z, L3j z * Real.cos (y * z) = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ))
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) {x : ℝ} (hx : 2 * R < |x|) :
    L3chat (L3w3 a b R) x = 0 := by
  rw [L3chat_w h3 hab (ne_of_gt hR) x, L3hat_L3phi3_eq_zero h3 h4 h6 hR hx, zero_mul]

/-- the cosine transform of `w` (equal to the real part of the exponential one) -/
lemma L3hat_w_cos (h3 : Integrable L3j) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) (x : ℝ) :
    L3hat (L3w3 a b R) x
      = L3hat (L3phi3 R) x * ∫ v in a..b, Real.cos (x * v) := by
  have h1 := L3chat_w h3 hab (ne_of_gt hR) x
  have hw : Integrable (L3w3 a b R) := L3w3_integrable h3 hab R
  have h2 : (L3chat (L3w3 a b R) x).re = L3hat (L3w3 a b R) x := by
    rw [L3chat_re hw x]; rfl
  have h3' : (L3chat (L3phi3 R) x).re = L3hat (L3phi3 R) x := by
    rw [L3chat_re (L3phi3_integrable h3 R) x]; rfl
  have hpt : ∀ v : ℝ, L3ce x v
      = ((Real.cos (x * v) : ℝ) : ℂ) + ((Real.sin (x * v) : ℝ) : ℂ) * Complex.I := by
    intro v
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    unfold L3ce
    rw [show Complex.I * (x:ℂ) * (v:ℂ) = ((x*v:ℝ):ℂ) * Complex.I by push_cast; ring]
  have hdec : (∫ v in a..b, L3ce x v)
      = ((∫ v in a..b, Real.cos (x * v) : ℝ) : ℂ)
        + ((∫ v in a..b, Real.sin (x * v) : ℝ) : ℂ) * Complex.I := by
    have h1 : IntervalIntegrable (fun v => ((Real.cos (x * v) : ℝ) : ℂ)) volume a b :=
      (by fun_prop : Continuous fun v : ℝ => ((Real.cos (x * v) : ℝ) : ℂ)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun v => ((Real.sin (x * v) : ℝ) : ℂ) * Complex.I) volume a b :=
      (by fun_prop : Continuous fun v : ℝ => ((Real.sin (x * v) : ℝ) : ℂ) * Complex.I).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun v _ => hpt v), intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have h4 : (∫ v in a..b, L3ce x v).re = ∫ v in a..b, Real.cos (x * v) := by
    rw [hdec]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  calc L3hat (L3w3 a b R) x = (L3chat (L3w3 a b R) x).re := h2.symm
    _ = (L3chat (L3phi3 R) x * ∫ v in a..b, L3ce x v).re := by rw [h1]
    _ = L3hat (L3phi3 R) x * ∫ v in a..b, Real.cos (x * v) := by
        rw [Complex.mul_re, h3', h4]
        have him : (L3chat (L3phi3 R) x).im = 0 := by
          rw [L3chat_im (L3phi3_integrable h3 R) x]
          have := integral_mul_sin_eq_zero_of_even (g := L3phi3 R) (L3phi3_even R) x
          simpa using this
        rw [him, zero_mul, sub_zero]

end Weight2

/-! ### Lemma 4, final form -/
section Weight3

lemma L3hat_w_zero (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) : L3hat (L3w3 a b R) 0 = b - a := by
  rw [L3hat_w_cos h3 hab hR 0]
  have hcos : ∀ v : ℝ, Real.cos ((0:ℝ) * v) = 1 := by intro v; simp
  rw [intervalIntegral.integral_congr (fun v _ => hcos v), intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  have hphi : L3hat (L3phi3 R) 0 = 1 := by
    rw [L3hat]
    have : ∀ u : ℝ, L3phi3 R u * Real.cos ((0:ℝ) * u) = L3phi3 R u := by
      intro u; rw [hcos u, mul_one]
    rw [integral_congr_ae (ae_of_all volume this), L3phi3_integral h3 h4 hR]
  rw [hphi, one_mul]

/-- **Lemma 4(a)(b)**: all the structural properties of `φ` and `w` at once. -/
theorem l3_smooth_weight_props (h1 : ∀ z, 0 ≤ L3j z) (h2 : ∀ z, L3j z ≤ 1)
    (h3 : Integrable L3j) (h4 : ∫ z, L3j z = 4 * Real.pi / 3) (h5 : Continuous L3j)
    (h6 : ∀ y : ℝ,
      ∫ z, L3j z * Real.cos (y * z) = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ))
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) :
    (∀ u, 0 ≤ L3phi3 R u) ∧ (∫ u, L3phi3 R u = 1) ∧
    (∀ u, L3phi3 R u ≤ R / L3J) ∧
    (∀ x, L3hat (L3phi3 R) x = L3hat L3j (x / R) / L3J) ∧
    (∀ x, 2 * R < |x| → L3chat (L3phi3 R) x = 0) ∧
    (∀ u, 0 ≤ L3w3 a b R u) ∧ (∀ u, L3w3 a b R u ≤ 1) ∧
    (∀ x, L3hat (L3w3 a b R) x = L3hat (L3phi3 R) x * ∫ v in a..b, Real.cos (x * v)) ∧
    (∀ x, 2 * R < |x| → L3chat (L3w3 a b R) x = 0) ∧
    (L3hat (L3w3 a b R) 0 = b - a) ∧
    (∫ u, L3w3 a b R u = b - a) :=
  ⟨fun u => L3phi3_nonneg h1 h3 h4 hR u,
   L3phi3_integral h3 h4 hR,
   fun u => L3phi3_le h2 h3 h4 hR u,
   fun x => L3phi3_hat h3 h4 hR x,
   fun x hx => L3hat_L3phi3_eq_zero h3 h4 h6 hR hx,
   fun u => L3w3_nonneg h1 h3 h4 hab hR u,
   fun u => L3w3_le_one h1 h3 h4 hab hR u,
   fun x => L3hat_w_cos h3 hab hR x,
   fun x hx => L3chat_w_vanishes h3 h4 h6 hab hR hx,
   L3hat_w_zero h3 h4 hab hR,
   L3w3_integral h3 h4 hab hR⟩

/-- **Lemma 4(c)**: the smoothed main term, in the form `R = C/2`. -/
theorem l3_smooth_weight_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (h1 : ∀ z, 0 ≤ L3j z) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3)
    (h6 : ∀ y : ℝ,
      ∫ z, L3j z * Real.cos (y * z) = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ))
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C) (μ : ι → ℝ) (amp : ι → ℂ) :
    |(∫ u, L3w3 a b (C / 2) u * ‖L3P μ amp u‖ ^ 2) - (b - a) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (b - a) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ |μ i - μ j| ≤ C),
          ‖amp i‖ * ‖amp j‖ := by
  have hR : 0 < C / 2 := by linarith
  have hbound := l3_quad_form_bound (L3w3_integrable h3 hab (C / 2))
    (L3w3_nonneg h1 h3 h4 hab hR) (R := C) hC
    (fun x hx => L3chat_w_vanishes h3 h4 h6 hab hR (by linarith)) μ amp
  rwa [L3w3_integral h3 h4 hab hR] at hbound

/-- **Lemma 4**, the document's statement, bundled (with `R = C/2`). -/
theorem l3_smooth_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (h1 : ∀ z, 0 ≤ L3j z) (h2 : ∀ z, L3j z ≤ 1) (h3 : Integrable L3j)
    (h4 : ∫ z, L3j z = 4 * Real.pi / 3) (h5 : Continuous L3j)
    (h6 : ∀ y : ℝ,
      ∫ z, L3j z * Real.cos (y * z) = 2 * Real.pi * ∫ ξ, L3Delta ξ * L3Delta (y + ξ))
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C) (μ : ι → ℝ) (amp : ι → ℂ) :
    (∀ u, 0 ≤ L3phi3 (C / 2) u) ∧ (∫ u, L3phi3 (C / 2) u = 1) ∧
    (∀ x, L3hat (L3phi3 (C / 2)) x = L3hat L3j (x / (C / 2)) / L3J) ∧
    (∀ x, C < |x| → L3chat (L3phi3 (C / 2)) x = 0) ∧
    (∀ u, 0 ≤ L3w3 a b (C / 2) u) ∧ (∀ u, L3w3 a b (C / 2) u ≤ 1) ∧
    (∀ x, L3hat (L3w3 a b (C / 2)) x
      = L3hat (L3phi3 (C / 2)) x * ∫ v in a..b, Real.cos (x * v)) ∧
    (L3hat (L3w3 a b (C / 2)) 0 = b - a) ∧
    |(∫ u, L3w3 a b (C / 2) u * ‖L3P μ amp u‖ ^ 2) - (b - a) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (b - a) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ |μ i - μ j| ≤ C),
          ‖amp i‖ * ‖amp j‖ := by
  have hR : 0 < C / 2 := by linarith
  exact ⟨fun u => L3phi3_nonneg h1 h3 h4 hR u,
    L3phi3_integral h3 h4 hR,
    fun x => L3phi3_hat h3 h4 hR x,
    fun x hx => L3hat_L3phi3_eq_zero h3 h4 h6 hR (by linarith),
    fun u => L3w3_nonneg h1 h3 h4 hab hR u,
    fun u => L3w3_le_one h1 h3 h4 hab hR u,
    fun x => L3hat_w_cos h3 hab hR x,
    L3hat_w_zero h3 h4 hab hR,
    l3_smooth_weight_bound h1 h3 h4 h6 hab hC μ amp⟩

end Weight3



/-! ### Shift/dilation formulas for the exponential transform

These are the bridge Part 4 needs: the shifted kernels of Lemma 7 are **not** even, so their
*cosine* transform does not control the quadratic form, while the exponential transform does
transform affinely under shifts and dilations. -/
section Shift

lemma L3Delta_zero_of_one_le {ξ : ℝ} (h : 1 ≤ |ξ|) : L3Delta ξ = 0 := by
  unfold L3Delta
  rw [max_eq_left]
  linarith

lemma L3chat_comp_sub {g : ℝ → ℝ} (h3 : Integrable g) {R c : ℝ} (hR : 0 < R) (x : ℝ) :
    L3chat (fun u => g (R * (u - c))) x = R⁻¹ * L3ce x c * L3chat g (x / R) := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hFint : Integrable (fun s => (g s : ℂ) * L3ce x (c + s / R)) := by
    have h1 : Integrable (fun s => (g s : ℂ)) := h3.ofReal
    have hmeas : AEStronglyMeasurable (fun s : ℝ => L3ce x (c + s / R)) volume :=
      ((continuous_L3ce x).comp (by fun_prop : Continuous fun s : ℝ => c + s / R))
        |>.aestronglyMeasurable
    have hbdd : ∀ᵐ s ∂volume, ‖L3ce x (c + s / R)‖ ≤ 1 := by
      filter_upwards with s
      rw [norm_L3ce]
    exact (Integrable.bdd_mul h1 hmeas hbdd).congr (ae_of_all volume fun s => mul_comm _ _)
  calc L3chat (fun u => g (R * (u - c))) x
      = ∫ u, (fun s => (g s : ℂ) * L3ce x (c + s / R)) (R * (u - c)) := by
        rw [L3chat]
        refine integral_congr_ae (ae_of_all volume fun u => ?_)
        simp only
        rw [show c + R * (u - c) / R = u by
          rw [mul_div_cancel_left₀ (u - c) hR0]; ring]
    _ = ∫ v, (fun s => (g s : ℂ) * L3ce x (c + s / R)) (R * v) :=
        MeasureTheory.integral_sub_right_eq_self
          (fun v => (g (R * v) : ℂ) * L3ce x (c + R * v / R)) c
    _ = R⁻¹ * ∫ s, (g s : ℂ) * L3ce x (c + s / R) := by
        rw [MeasureTheory.Measure.integral_comp_mul_left
          (fun s => (g s : ℂ) * L3ce x (c + s / R)) R,
          abs_of_pos (inv_pos.mpr hR), Complex.real_smul]
    _ = R⁻¹ * (L3ce x c * L3chat g (x / R)) := by
        congr 1
        rw [L3chat, ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (ae_of_all volume fun s => ?_)
        have h1 : L3ce x (c + s / R) = L3ce x c * L3ce x (s / R) := L3ce_add_u x c (s / R)
        have h2 : L3ce x (s / R) = L3ce (x / R) s := by
          unfold L3ce
          rw [show Complex.I * ↑x * ↑(s / R) = Complex.I * ↑(x / R) * ↑s by push_cast; ring]
        beta_reduce
        rw [h1, h2]; ring
    _ = R⁻¹ * L3ce x c * L3chat g (x / R) := by ring

/-- shift formula: `L3chat (g (· - d)) x = e^{ixd} L3chat g x` -/
lemma L3chat_shift {g : ℝ → ℝ} (h3 : Integrable g) (d x : ℝ) :
    L3chat (fun u => g (u - d)) x = L3ce x d * L3chat g x := by
  have h := L3chat_comp_sub h3 (R := 1) (c := d) one_pos x
  simpa using h

lemma L3chat_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    L3chat (fun u => f u + g u) x = L3chat f x + L3chat g x := by
  rw [L3chat, L3chat, L3chat, ← MeasureTheory.integral_add (integrable_L3ce_mul hf x)
    (integrable_L3ce_mul hg x)]
  exact integral_congr_ae (ae_of_all volume fun u => by push_cast; ring)

/-- the exponential transform of the Fejér kernel is `2πΔ` (it is even, so this is `L3hat k`) -/
lemma L3chat_L3k (hL3k_int : Integrable L3k)
    (fourier_fejer : ∀ y : ℝ, ∫ z, L3k z * Real.cos (y * z) = 2 * Real.pi * L3Delta y)
    (y : ℝ) : L3chat L3k y = ((2 * Real.pi * L3Delta y : ℝ) : ℂ) := by
  rw [L3chat_eq_L3hat hL3k_int (fun z => L3k_even z) y]
  show (((∫ z, L3k z * Real.cos (y * z)) : ℝ) : ℂ) = _
  rw [fourier_fejer y]

/-- the exponential transform of the shifted Fejér pair `ψ` -/
lemma L3chat_L3psi (hL3k_int : Integrable L3k) (hL3psi_int : Integrable L3psi)
    (fourier_fejer : ∀ y : ℝ, ∫ z, L3k z * Real.cos (y * z) = 2 * Real.pi * L3Delta y)
    (y : ℝ) :
    L3chat L3psi y = (1 + L3ce y Real.pi) * ((2 * Real.pi * L3Delta y : ℝ) : ℂ) := by
  have h1 : L3psi = fun u => L3k u + L3k (u - Real.pi) := rfl
  rw [h1, L3chat_add hL3k_int (hL3k_int.comp_sub_right Real.pi) y,
    L3chat_shift hL3k_int Real.pi y, L3chat_L3k hL3k_int fourier_fejer y]
  ring

lemma L3chat_L3psi_eq_zero (hL3k_int : Integrable L3k) (hL3psi_int : Integrable L3psi)
    (fourier_fejer : ∀ y : ℝ, ∫ z, L3k z * Real.cos (y * z) = 2 * Real.pi * L3Delta y)
    {y : ℝ} (hy : 1 ≤ |y|) : L3chat L3psi y = 0 := by
  rw [L3chat_L3psi hL3k_int hL3psi_int fourier_fejer y, L3Delta_zero_of_one_le hy]
  simp

/-- **the transform of the shifted shifted-Fejér kernel vanishes off `[-R,R]`** — this is what
the support lemma needs for `g_c(u) = ψ(R(u-c))` of Lemma 7. -/
lemma L3chat_psi_shift_eq_zero (hL3k_int : Integrable L3k) (hL3psi_int : Integrable L3psi)
    (fourier_fejer : ∀ y : ℝ, ∫ z, L3k z * Real.cos (y * z) = 2 * Real.pi * L3Delta y)
    {R c : ℝ} (hR : 0 < R) {x : ℝ} (hx : R ≤ |x|) :
    L3chat (fun u => L3psi (R * (u - c))) x = 0 := by
  rw [L3chat_comp_sub hL3psi_int hR x]
  have h1 : 1 ≤ |x / R| := by
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
    linarith
  rw [L3chat_L3psi_eq_zero hL3k_int hL3psi_int fourier_fejer h1]
  ring

end Shift

/-! ## Fully discharged statements (Parts 1 + 2 + 3 merged) -/
section Discharged

theorem l3_smooth_weight_bound_discharged {ι : Type} [Fintype ι] [DecidableEq ι]
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C) (μ : ι → ℝ) (amp : ι → ℂ) :
    |(∫ u, L3w3 a b (C / 2) u * ‖L3P μ amp u‖ ^ 2) - (b - a) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (b - a) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ |μ i - μ j| ≤ C),
          ‖amp i‖ * ‖amp j‖ :=
  l3_smooth_weight_bound L3j_nonneg integrable_L3j L3j_integral fourier_jackson hab hC μ amp

theorem l3_smooth_weight_discharged {ι : Type} [Fintype ι] [DecidableEq ι]
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C) (μ : ι → ℝ) (amp : ι → ℂ) :
    (∀ u, 0 ≤ L3phi3 (C / 2) u) ∧ (∫ u, L3phi3 (C / 2) u = 1) ∧
    (∀ x, L3hat (L3phi3 (C / 2)) x = L3hat L3j (x / (C / 2)) / L3J) ∧
    (∀ x, C < |x| → L3chat (L3phi3 (C / 2)) x = 0) ∧
    (∀ u, 0 ≤ L3w3 a b (C / 2) u) ∧ (∀ u, L3w3 a b (C / 2) u ≤ 1) ∧
    (∀ x, L3hat (L3w3 a b (C / 2)) x
      = L3hat (L3phi3 (C / 2)) x * ∫ v in a..b, Real.cos (x * v)) ∧
    (L3hat (L3w3 a b (C / 2)) 0 = b - a) ∧
    |(∫ u, L3w3 a b (C / 2) u * ‖L3P μ amp u‖ ^ 2) - (b - a) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (b - a) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ |μ i - μ j| ≤ C),
          ‖amp i‖ * ‖amp j‖ :=
  l3_smooth_weight L3j_nonneg L3j_le_one integrable_L3j L3j_integral continuous_L3j
    fourier_jackson hab hC μ amp

theorem l3_quad_form_bound_discharged {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : ℝ → ℝ} (hg : Integrable g) (hgnn : ∀ u, 0 ≤ g u) {R : ℝ} (hR : 0 < R)
    (hvan : ∀ x, R < |x| → L3chat g x = 0) (μ : ι → ℝ) (amp : ι → ℂ) :
    |(∫ u, g u * ‖L3P μ amp u‖ ^ 2) - (∫ u, g u) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (∫ u, g u) * ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |μ i - μ j| ≤ R), ‖amp i‖ * ‖amp j‖ :=
  l3_quad_form_bound hg hgnn hR hvan μ amp

/-- **the shifted shifted-Fejér kernel's transform vanishes off `[-R,R]`** (Lemma 7 input),
fully discharged -/
theorem L3chat_psi_shift_eq_zero_discharged {R c : ℝ} (hR : 0 < R) {x : ℝ} (hx : R ≤ |x|) :
    L3chat (fun u => L3psi (R * (u - c))) x = 0 :=
  L3chat_psi_shift_eq_zero integrable_L3k integrable_L3psi fourier_fejer hR hx

/-- `∫ g_c = 4π/R` for `g_c(u) = ψ(R(u-c))` -/
theorem integral_L3psi_comp_discharged {R c : ℝ} (hR : 0 < R) :
    ∫ u, L3psi (R * (u - c)) = 4 * Real.pi / R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have h1 : ∫ u, L3psi (R * (u - c)) = R⁻¹ * ∫ s, L3psi s := by
    rw [show (fun u => L3psi (R * (u - c))) = (fun u => (fun v => L3psi (R * v)) (u - c))
      from rfl, MeasureTheory.integral_sub_right_eq_self (fun v => L3psi (R * v)) c,
      MeasureTheory.Measure.integral_comp_mul_left L3psi R, abs_of_pos (inv_pos.mpr hR),
      smul_eq_mul]
  rw [h1, L3psi_integral]
  field_simp

end Discharged

/-! ### The Lemma-7 ingredient, fully discharged: `∫ ψ(R(u-c))|P|² ≤ (8π/C)(A+B)` -/
section PsiShift

set_option maxHeartbeats 1600000

theorem l3_quad_form_le {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℝ → ℝ}
    (hg : Integrable g) (hgnn : ∀ u, 0 ≤ g u) {R : ℝ} (hR : 0 < R)
    (hvan : ∀ x, R < |x| → L3chat g x = 0) (μ : ι → ℝ) (amp : ι → ℂ) :
    ∫ u, g u * ‖L3P μ amp u‖ ^ 2
      ≤ (∫ u, g u) * ((∑ i, ‖amp i‖ ^ 2)
          + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ |μ i - μ j| ≤ R),
            ‖amp i‖ * ‖amp j‖) := by
  have h := (abs_le.1 (l3_quad_form_bound hg hgnn hR hvan μ amp)).2
  rw [mul_add]
  linarith

/-- for `g_c(u) = ψ(R(u-c))` with `R = C/2`: `∫ g_c|P|² ≤ (8π/C)(A+B)` — the doc's Lemma 7 step -/
theorem l3_psi_shift_le {ι : Type} [Fintype ι] [DecidableEq ι] {C c : ℝ} (hC : 0 < C)
    (μ : ι → ℝ) (amp : ι → ℂ) :
    ∫ u, L3psi (C / 2 * (u - c)) * ‖L3P μ amp u‖ ^ 2
      ≤ (8 * Real.pi / C) * ((∑ i, ‖amp i‖ ^ 2)
          + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ |μ i - μ j| ≤ C),
            ‖amp i‖ * ‖amp j‖) := by
  have hR : 0 < C / 2 := by linarith
  have hint : Integrable (fun u => L3psi (C / 2 * (u - c))) :=
    ((MeasureTheory.integrable_comp_mul_left_iff L3psi (ne_of_gt hR)).mpr
      integrable_L3psi).comp_sub_right c
  have h := l3_quad_form_le (R := C) (g := fun u => L3psi (C / 2 * (u - c)))
    hint (fun u => L3psi_nonneg _) hC
    (fun x hx => L3chat_psi_shift_eq_zero_discharged (R := C / 2) (c := c) hR (x := x)
      (by linarith : C / 2 ≤ |x|)) μ amp
  have hval : ∫ u, L3psi (C / 2 * (u - c)) = 8 * Real.pi / C := by
    rw [integral_L3psi_comp_discharged (c := c) hR]
    field_simp
    norm_num
  rwa [hval] at h

end PsiShift
end D4

end

end


/-! ### Part 4 -/

section


open MeasureTheory intervalIntegral
open scoped Real ENNReal Pointwise

noncomputable section

namespace D4.L3P4

/-! ## Elementary kernel facts -/

lemma L3k_nonneg (z : ℝ) : 0 ≤ L3k z := sq_nonneg _

lemma L3k_le_one (z : ℝ) : L3k z ≤ 1 := by
  have h := Real.abs_sinc_le_one (z / 2)
  have h2 : Real.sinc (z / 2) ^ 2 ≤ 1 ^ 2 := by
    rw [sq_le_sq]
    simpa using h
  simpa [L3k] using h2

lemma L3k_neg (z : ℝ) : L3k (-z) = L3k z := by
  simp [L3k, neg_div]

lemma L3j_nonneg (z : ℝ) : 0 ≤ L3j z := sq_nonneg _

lemma L3j_neg (z : ℝ) : L3j (-z) = L3j z := by
  simp [L3j, L3k_neg]

lemma L3j_le_one (z : ℝ) : L3j z ≤ 1 := by
  have h := L3k_le_one z
  have h0 := L3k_nonneg z
  calc L3j z = L3k z ^ 2 := rfl
    _ ≤ 1 ^ 2 := by nlinarith
    _ = 1 := by norm_num

/-- The Jackson kernel decays like `z⁻⁴`. -/
lemma L3j_le (z : ℝ) (hz : z ≠ 0) : L3j z ≤ 16 / z ^ 4 := by
  have h2 : |Real.sin (z / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hz2 : z / 2 ≠ 0 := by simp [hz]
  have hk : L3k z ≤ 4 / z ^ 2 := by
    have hsin : Real.sin (z / 2) ^ 2 ≤ 1 := by
      have h1 := abs_le.mp h2
      nlinarith [h1.1, h1.2]
    rw [L3k, Real.sinc_of_ne_zero hz2, div_pow]
    have hzsq : 0 < z ^ 2 := by positivity
    have hz2' : (z / 2) ^ 2 = z ^ 2 / 4 := by ring
    rw [hz2']
    have e : Real.sin (z / 2) ^ 2 / (z ^ 2 / 4) = 4 * Real.sin (z / 2) ^ 2 / z ^ 2 := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hzsq]
    linarith
  have h0 := L3k_nonneg z
  have hzsq : 0 < z ^ 2 := by positivity
  have hz4 : 0 < z ^ 4 := by positivity
  calc L3j z = L3k z ^ 2 := rfl
    _ ≤ (4 / z ^ 2) ^ 2 := by nlinarith
    _ = 16 / z ^ 4 := by field_simp; ring

/-! ## Lemma 1: rescaling -/

theorem l3_rescale {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (amp : ι → ℂ)
    {a b T : ℝ} (hT : 0 < T) :
    (1 / T) * ∫ t in a * T..b * T,
        ‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2
      = ∫ u in a..b,
          ‖∑ i, amp i * Complex.exp (Complex.I * ((T * lam i : ℝ) : ℂ) * (u : ℂ))‖ ^ 2 := by
  set f : ℝ → ℝ := fun t => ‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2
  have hcomp : ∫ t in a * T..b * T, f t = T * ∫ u in a..b, f (u * T) := by
    have h := intervalIntegral.smul_integral_comp_mul_right (f := f) (a := a) (b := b) (c := T)
    simpa [smul_eq_mul] using h.symm
  rw [hcomp]
  have hTne : T ≠ 0 := ne_of_gt hT
  have hcancel : (1 / T) * (T * ∫ u in a..b, f (u * T)) = ∫ u in a..b, f (u * T) := by
    field_simp
  rw [hcancel]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [f]
  have hterm : ∀ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * ((u * T : ℝ) : ℂ))
      = amp i * Complex.exp (Complex.I * ((T * lam i : ℝ) : ℂ) * (u : ℂ)) := by
    intro i
    have harg : Complex.I * (lam i : ℂ) * ((u * T : ℝ) : ℂ)
        = Complex.I * ((T * lam i : ℝ) : ℂ) * (u : ℂ) := by
      push_cast
      ring
    rw [harg]
  simp only [hterm]

/-! ## The smooth window `w` and its pointwise error

`R := C/2`, `φ(u) := (R/J) j(Ru)` with `J = ∫ j = 4π/3`, and `w(u) := ∫_a^b φ(u-v) dv`.

Throughout, the facts from Parts 1–2 that we use are taken as hypotheses:
`Integrable L3j`, `∫ L3j = 4π/3`, `L3j z ≤ 16/z⁴`.
-/

/-- the radius `R = C/2` -/
noncomputable def L3R (C : ℝ) : ℝ := C / 2

/-- the Jackson-window `φ(u) = (R/J) j(R u)` -/
noncomputable def L3phi (C : ℝ) (u : ℝ) : ℝ := L3R C / (4 * Real.pi / 3) * L3j (L3R C * u)

/-- the smooth weight `w(u) = ∫_a^b φ(u-v) dv` -/
noncomputable def L3w (a b C : ℝ) (u : ℝ) : ℝ := ∫ v in a..b, L3phi C (u - v)

/-- one-sided tail `τ(x) = ∫_{[x,∞)} φ` -/
noncomputable def L3tau (C x : ℝ) : ℝ := ∫ s in Set.Ici x, L3phi C s

lemma L3R_pos {C : ℝ} (hC : 0 < C) : 0 < L3R C := by simp only [L3R]; linarith

lemma L3R_ne_zero {C : ℝ} (hC : 0 < C) : L3R C ≠ 0 := ne_of_gt (L3R_pos hC)

lemma L3phi_nonneg (C : ℝ) (hC : 0 < C) (u : ℝ) : 0 ≤ L3phi C u := by
  have h1 : 0 ≤ L3R C := (L3R_pos hC).le
  have h2 : (0:ℝ) ≤ 4 * Real.pi / 3 := by positivity
  simp only [L3phi]
  exact mul_nonneg (div_nonneg h1 h2) (L3j_nonneg _)

lemma L3phi_even (C : ℝ) (u : ℝ) : L3phi C (-u) = L3phi C u := by
  simp only [L3phi, mul_neg, L3j_neg]

lemma L3phi_integrable (C : ℝ) (hC : 0 < C) (hj : Integrable L3j) : Integrable (L3phi C) := by
  have h1 : Integrable (fun u => L3j (L3R C * u)) := hj.comp_mul_left' (L3R_ne_zero hC)
  exact h1.const_mul _

lemma integral_L3phi (C : ℝ) (hC : 0 < C) (hJ : ∫ z, L3j z = 4 * Real.pi / 3) :
    ∫ u, L3phi C u = 1 := by
  have hR := L3R_pos hC
  have hJpos : (0:ℝ) < 4 * Real.pi / 3 := by positivity
  have h1 : ∫ u, L3phi C u = (L3R C / (4 * Real.pi / 3)) * ∫ u, L3j (L3R C * u) := by
    simp only [L3phi]
    rw [MeasureTheory.integral_const_mul]
  rw [h1, MeasureTheory.Measure.integral_comp_mul_left, hJ, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hR)]
  field_simp

lemma L3tau_nonneg (C : ℝ) (hC : 0 < C) (x : ℝ) : 0 ≤ L3tau C x :=
  setIntegral_nonneg measurableSet_Ici (fun s _ => L3phi_nonneg C hC s)

/-- `∫_{Iic (-X)} φ = ∫_{Ici X} φ` for the even function `φ`. -/
lemma setIntegral_Iic_neg_L3phi (C X : ℝ) :
    ∫ x in Set.Iic (-X), L3phi C x = ∫ x in Set.Ici X, L3phi C x := by
  have h := MeasureTheory.Measure.setIntegral_comp_smul (μ := volume) (f := L3phi C)
    (R := -1) (s := Set.Iic (-X)) (by norm_num : (-1:ℝ) ≠ 0)
  simp only [Module.finrank_self, pow_one] at h
  simp only [neg_one_smul] at h
  rw [show ((-1:ℝ)⁻¹) = -1 by norm_num, abs_neg, abs_one, one_smul] at h
  have hset : ((-1:ℝ) • Set.Iic (-X)) = Set.Ici X := by
    ext y
    simp only [Set.mem_smul_set, Set.mem_Iic, Set.mem_Ici]
    constructor
    · rintro ⟨b, hb, hby⟩
      rw [show (-1:ℝ) • b = -b by simp] at hby
      linarith
    · intro hy
      exact ⟨-y, by linarith, by simp⟩
  rw [hset] at h
  rw [← h]
  simp only [L3phi_even]

/-- Three-part decomposition of the integral over `ℝ`. -/
lemma integral_Iic_add_interval_add_Ioi' {f : ℝ → ℝ} {X Y : ℝ}
    (hL : IntegrableOn f (Set.Iic X)) (hX : IntegrableOn f (Set.Ioi X))
    (hR : IntegrableOn f (Set.Ioi Y)) (hXY : X ≤ Y) :
    (∫ s in Set.Iic X, f s) + (∫ s in X..Y, f s) + (∫ s in Set.Ioi Y, f s) = ∫ s, f s := by
  have h1 := integral_Iic_add_Ioi (f := f) (b := X) hL hX
  have h2 := integral_interval_add_Ioi (f := f) (a := X) (b := Y) hX hR
  linarith

/-- `∫_{Iic (u - c)} φ = τ(c - u)` -/
lemma setIntegral_Iic_sub_eq_tau (C u c : ℝ) :
    ∫ s in Set.Iic (u - c), L3phi C s = L3tau C (c - u) := by
  rw [L3tau, show u - c = -(c - u) by ring, setIntegral_Iic_neg_L3phi]

/-- `∫_{Ioi (u - c)} φ = τ(u - c)` -/
lemma setIntegral_Ioi_sub_eq_tau (C u c : ℝ) :
    ∫ s in Set.Ioi (u - c), L3phi C s = L3tau C (u - c) := by
  rw [L3tau, integral_Ici_eq_integral_Ioi]

/-- Step 1 of Lemma 5: `h(u) ≤ τ(|u-a|) + τ(|u-b|)`. -/
lemma L3h_le_tau (a b C u : ℝ) (hab : a < b) (hC : 0 < C) (hjint : Integrable L3j)
    (hJ : ∫ z, L3j z = 4 * Real.pi / 3) :
    |(if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u|
      ≤ L3tau C |u - a| + L3tau C |u - b| := by
  have hphi : ∀ s, 0 ≤ L3phi C s := fun s => L3phi_nonneg C hC s
  have hIntI : ∀ s : Set ℝ, IntegrableOn (L3phi C) s := fun s =>
    (L3phi_integrable C hC hjint).integrableOn
  have hw_eq : L3w a b C u = ∫ s in (u - b)..(u - a), L3phi C s := by
    simp only [L3w]
    exact integral_comp_sub_left (L3phi C) u
  -- monotone bound for interval integrals against a half line
  have hIoc_le_Iic : ∀ X Y : ℝ, X ≤ Y →
      (∫ s in X..Y, L3phi C s) ≤ ∫ s in Set.Iic Y, L3phi C s := by
    intro X Y hXY
    rw [integral_of_le hXY]
    refine setIntegral_mono_set (μ := volume) (s := Set.Ioc X Y) (t := Set.Iic Y)
      (hIntI _) ?_ ?_
    · exact Filter.Eventually.of_forall (fun s => hphi s)
    · exact Filter.Eventually.of_forall (fun s hs => hs.2)
  have hIoc_le_Ici : ∀ X Y : ℝ, X ≤ Y →
      (∫ s in X..Y, L3phi C s) ≤ ∫ s in Set.Ici X, L3phi C s := by
    intro X Y hXY
    rw [integral_of_le hXY]
    refine setIntegral_mono_set (μ := volume) (s := Set.Ioc X Y) (t := Set.Ici X)
      (hIntI _) ?_ ?_
    · exact Filter.Eventually.of_forall (fun s => hphi s)
    · exact Filter.Eventually.of_forall (fun s hs => le_of_lt hs.1)
  have hnonneg_w : 0 ≤ L3w a b C u := by
    rw [hw_eq]
    exact intervalIntegral.integral_nonneg (by linarith) (fun s _ => hphi s)
  by_cases huI : u ∈ Set.Icc a b
  · -- `a ≤ u ≤ b`
    rw [if_pos huI]
    obtain ⟨hua, hub⟩ := huI
    have hdec := integral_Iic_add_interval_add_Ioi' (f := L3phi C) (X := u - b) (Y := u - a)
      (hIntI _) (hIntI _) (hIntI _) (by linarith)
    have hone : ∫ s, L3phi C s = 1 := integral_L3phi C hC hJ
    have hkey : 1 - L3w a b C u
        = (∫ s in Set.Iic (u - b), L3phi C s) + ∫ s in Set.Ioi (u - a), L3phi C s := by
      rw [hw_eq]; linarith
    have hnn1 : 0 ≤ ∫ s in Set.Iic (u - b), L3phi C s :=
      setIntegral_nonneg measurableSet_Iic (fun s _ => hphi s)
    have hnn2 : 0 ≤ ∫ s in Set.Ioi (u - a), L3phi C s :=
      setIntegral_nonneg measurableSet_Ioi (fun s _ => hphi s)
    have h_abs : |(1:ℝ) - L3w a b C u| = 1 - L3w a b C u := abs_of_nonneg (by linarith)
    rw [h_abs, hkey, setIntegral_Iic_sub_eq_tau, setIntegral_Ioi_sub_eq_tau]
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ u - a),
      abs_of_nonpos (by linarith : u - b ≤ 0), show -(u - b) = b - u by ring]
    exact le_of_eq (add_comm _ _)
  · -- `u ∉ [a,b]`
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at huI
    rw [if_neg (show ¬ (u ∈ Set.Icc a b) from fun h => by
      obtain ⟨h1, h2⟩ := h; rcases huI with h | h <;> linarith)]
    rw [zero_sub, abs_neg, abs_of_nonneg hnonneg_w]
    rcases huI with hlt | hgt
    · -- `u < a`
      have h1 : L3w a b C u ≤ L3tau C (a - u) := by
        have h0 : ∫ s in u - b..u - a, L3phi C s ≤ L3tau C (a - u) := by
          rw [show u - a = -(a - u) by ring]
          exact (hIoc_le_Iic _ _ (by linarith)).trans_eq (setIntegral_Iic_neg_L3phi C (a - u))
        rwa [hw_eq]
      rw [show |u - a| = a - u by rw [abs_of_nonpos (by linarith)]; ring]
      linarith [L3tau_nonneg C hC (|u - b|), h1]
    · -- `b < u`
      have h1 : L3w a b C u ≤ L3tau C (u - b) := by
        rw [hw_eq]
        exact hIoc_le_Ici _ _ (by linarith)
      rw [show |u - b| = u - b by rw [abs_of_pos (by linarith)]]
      linarith [L3tau_nonneg C hC (|u - a|), h1]

/-- Step 2 of Lemma 5: `τ(x) ≤ (8/π)/(1 + (Rx)²)` for `x ≥ 0`. -/
lemma L3tau_le (C x : ℝ) (hC : 0 < C) (hx : 0 ≤ x)
    (hjint : Integrable L3j) (hJ : ∫ z, L3j z = 4 * Real.pi / 3)
    (hj4 : ∀ z, z ≠ 0 → L3j z ≤ 16 / z ^ 4) :
    L3tau C x ≤ (8 / Real.pi) / (1 + (L3R C * x) ^ 2) := by
  have hR := L3R_pos hC
  have hJpos : (0:ℝ) < 4 * Real.pi / 3 := by positivity
  have hphi : ∀ s, 0 ≤ L3phi C s := fun s => L3phi_nonneg C hC s
  rcases le_or_gt (L3R C * x) 1 with hsmall | hbig
  · -- `Rx ≤ 1`: `τ x ≤ ∫φ = 1 ≤ (8/π)/(1+(Rx)²)`
    have hle : L3tau C x ≤ 1 := by
      have h0 : L3tau C x ≤ ∫ s, L3phi C s := by
        rw [L3tau, ← MeasureTheory.integral_indicator measurableSet_Ici]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun s => ?_))
          (L3phi_integrable C hC hjint) (Filter.Eventually.of_forall (fun s => ?_))
        · by_cases hs : s ∈ Set.Ici x
          · rw [Set.indicator_of_mem hs]; exact hphi s
          · rw [Set.indicator_of_notMem hs]; exact le_refl 0
        · by_cases hs : s ∈ Set.Ici x
          · rw [Set.indicator_of_mem hs]
          · rw [Set.indicator_of_notMem hs]; exact hphi s
      rwa [integral_L3phi C hC hJ] at h0
    refine hle.trans ?_
    have h1 : (L3R C * x) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ L3R C * x := mul_nonneg hR.le hx
      nlinarith
    have hpi4 : (2:ℝ) ≤ 8 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_lt_d2]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + (L3R C * x) ^ 2)]
    nlinarith
  · -- `1 < Rx`: compare with the tail of `s ↦ s⁻⁴`
    have hxpos : 0 < x := by
      rcases le_or_gt x 0 with h | h
      · nlinarith
      · exact h
    have hmaj : ∀ s ∈ Set.Ioi x,
        L3phi C s ≤ (16 / (4 * Real.pi / 3 * (L3R C) ^ 3)) * s ^ (-4 : ℝ) := by
      intro s hs
      have hs0 : 0 < s := lt_trans hxpos hs
      have hRs : L3R C * s ≠ 0 := ne_of_gt (mul_pos hR hs0)
      have hj := hj4 (L3R C * s) hRs
      rw [show (L3R C * s) ^ 4 = (L3R C) ^ 4 * s ^ 4 by ring] at hj
      have hr : s ^ (-4 : ℝ) = (s ^ 4)⁻¹ := by
        simp [Real.rpow_neg (le_of_lt hs0)]
      rw [hr, L3phi]
      have hcoef : (0:ℝ) ≤ (L3R C) / (4 * Real.pi / 3) := div_nonneg hR.le hJpos.le
      refine (mul_le_mul_of_nonneg_left hj hcoef).trans (le_of_eq ?_)
      have hRne : L3R C ≠ 0 := ne_of_gt hR
      have hsne : s ≠ 0 := ne_of_gt hs0
      have hpne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
    have htau_eq : L3tau C x = ∫ s in Set.Ioi x, L3phi C s := by
      rw [L3tau, integral_Ici_eq_integral_Ioi]
    have hint_phi : IntegrableOn (L3phi C) (Set.Ioi x) :=
      (L3phi_integrable C hC hjint).integrableOn
    have hint_maj : IntegrableOn (fun s => (16 / (4 * Real.pi / 3 * (L3R C) ^ 3)) * s ^ (-4 : ℝ))
        (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (a := (-4:ℝ)) (by norm_num) hxpos).const_mul _
    have hcmp : ∫ s in Set.Ioi x, L3phi C s
        ≤ ∫ s in Set.Ioi x, (fun s => (16 / (4 * Real.pi / 3 * (L3R C) ^ 3)) * s ^ (-4 : ℝ)) s :=
      setIntegral_mono_on hint_phi hint_maj measurableSet_Ioi hmaj
    have hval : ∫ s in Set.Ioi x, (fun s => (16 / (4 * Real.pi / 3 * (L3R C) ^ 3)) * s ^ (-4 : ℝ)) s
        = 16 / (4 * Real.pi / 3 * (L3R C) ^ 3) * (x ^ (-3 : ℝ) / 3) := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (a := (-4:ℝ)) (by norm_num) hxpos]
      norm_num
    have hmain : L3tau C x ≤ (4 / Real.pi) / (L3R C * x) ^ 3 := by
      rw [htau_eq]
      refine hcmp.trans (le_of_eq ?_)
      rw [hval]
      have hx3 : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
        simp [Real.rpow_neg (le_of_lt hxpos)]
      rw [hx3, show (L3R C * x) ^ 3 = (L3R C) ^ 3 * x ^ 3 by ring]
      have hRne : L3R C ≠ 0 := ne_of_gt hR
      have hsne : x ≠ 0 := ne_of_gt hxpos
      have hpne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
      ring
    refine hmain.trans ?_
    have hy1 : (1:ℝ) ≤ L3R C * x := hbig.le
    have hy0 : (0:ℝ) < L3R C * x := by linarith
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (L3R C * x) ^ 3)
      (by positivity : (0:ℝ) < 1 + (L3R C * x) ^ 2)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]
    have h2 : (L3R C * x) ^ 2 ≤ (L3R C * x) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (L3R C * x)) (sub_nonneg.mpr hy1)]
    have h1 : (1:ℝ) ≤ (L3R C * x) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (L3R C * x)) (sub_nonneg.mpr hy1), hy1,
        sq_nonneg (L3R C * x)]
    linarith

/-- **Lemma 5, sharp form**: `h(u) ≤ c₁/(1+(R(u-a))²) + c₁/(1+(R(u-b))²)` with `c₁ = 8/π`. -/
theorem l3_edge_pointwise_sharp (a b C : ℝ) (hab : a < b) (hC : 0 < C)
    (hjint : Integrable L3j) (hJ : ∫ z, L3j z = 4 * Real.pi / 3)
    (hj4 : ∀ z, z ≠ 0 → L3j z ≤ 16 / z ^ 4) (u : ℝ) :
    |(if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u|
      ≤ (8 / Real.pi) / (1 + (L3R C * (u - a)) ^ 2)
        + (8 / Real.pi) / (1 + (L3R C * (u - b)) ^ 2) := by
  have h1 := L3h_le_tau a b C u hab hC hjint hJ
  have h2 := L3tau_le C |u - a| hC (abs_nonneg _) hjint hJ hj4
  have h3 := L3tau_le C |u - b| hC (abs_nonneg _) hjint hJ hj4
  have e1 : (L3R C * |u - a|) ^ 2 = (L3R C * (u - a)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  have e2 : (L3R C * |u - b|) ^ 2 = (L3R C * (u - b)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  rw [e1] at h2
  rw [e2] at h3
  linarith

/-- **Lemma 5** (`edge_pointwise`) in the form of the proof document, with `c₁ = 8/π`. -/
theorem l3_edge_pointwise (a b C : ℝ) (hab : a < b) (hC : 0 < C)
    (hjint : Integrable L3j) (hJ : ∫ z, L3j z = 4 * Real.pi / 3)
    (hj4 : ∀ z, z ≠ 0 → L3j z ≤ 16 / z ^ 4) (u : ℝ) :
    |(if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u|
      ≤ 2 * (8 / Real.pi) / (1 + (L3R C * (u - a)) ^ 2)
        + 2 * (8 / Real.pi) / (1 + (L3R C * (u - b)) ^ 2) := by
  have h1 := l3_edge_pointwise_sharp a b C hab hC hjint hJ hj4 u
  have h2 : (8 / Real.pi) / (1 + (L3R C * (u - a)) ^ 2)
      ≤ 2 * (8 / Real.pi) / (1 + (L3R C * (u - a)) ^ 2) := by
    have h0 : (0:ℝ) < 1 + (L3R C * (u - a)) ^ 2 := by positivity
    have h8 : (0:ℝ) ≤ 8 / Real.pi := by positivity
    rw [div_le_div_iff_of_pos_right h0]; linarith
  have h3 : (8 / Real.pi) / (1 + (L3R C * (u - b)) ^ 2)
      ≤ 2 * (8 / Real.pi) / (1 + (L3R C * (u - b)) ^ 2) := by
    have h0 : (0:ℝ) < 1 + (L3R C * (u - b)) ^ 2 := by positivity
    have h8 : (0:ℝ) ≤ 8 / Real.pi := by positivity
    rw [div_le_div_iff_of_pos_right h0]; linarith
  linarith

/-- **Lemma 6** (`edge_majorant`): `2c₁/(1+(Ry)²) ≤ c₁π²ψ(Ry)`.

This is Fact 5(b) at `z = Ry`, multiplied by `c₁`. -/
theorem l3_edge_majorant (C y : ℝ)
    (hpsi_lower : ∀ z, 2 / (Real.pi ^ 2 * (1 + z ^ 2)) ≤ L3psi z) :
    2 * (8 / Real.pi) / (1 + (L3R C * y) ^ 2)
      ≤ (8 / Real.pi) * Real.pi ^ 2 * L3psi (L3R C * y) := by
  have h := hpsi_lower (L3R C * y)
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hpos : (0:ℝ) < Real.pi ^ 2 * (1 + (L3R C * y) ^ 2) := by positivity
  rw [div_le_iff₀ hpos] at h
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 1 + (L3R C * y) ^ 2)]
  have h2 : (0:ℝ) < Real.pi ^ 2 * (1 + (L3R C * y) ^ 2) := hpos
  have : (0:ℝ) < 8 / Real.pi := by positivity
  nlinarith [h, hpi, sq_nonneg Real.pi]

/-! ## The symmetrized majorant kernel `G_c`

The proof document uses `g_c(u) = ψ(R(u-c))` and the *complex* transform, for which
`ĝ_c(x) = e^{ixc}ψ̂(x/R)/R` vanishes for `|x| ≥ R`.  Our fixed `L3hat` is the **cos**
transform, and `ψ` is not even, so `L3hat g_c` does *not* vanish.  We therefore use the
symmetrization `G_c(u) := ψ(R(u-c)) + ψ(R(c-u))`, which is even about `c`, dominates
`ψ(R(u-c))`, has mass `8π/R` and satisfies `L3hat G_c x = (2cos(xc)/R)·L3hat ψ (x/R)`,
which vanishes for `|x| ≥ R`. -/

/-- the symmetrized (even about `c`) majorant kernel -/
noncomputable def L3G (C c u : ℝ) : ℝ :=
  L3psi (L3R C * (u - c)) + L3psi (L3R C * (c - u))

lemma L3Delta_eq_zero_of_one_le_abs {y : ℝ} (h : 1 ≤ |y|) : L3Delta y = 0 := by
  simp only [L3Delta, max_eq_left_iff]
  linarith

lemma L3G_nonneg (C c u : ℝ) (hpsi : ∀ z, 0 ≤ L3psi z) : 0 ≤ L3G C c u :=
  add_nonneg (hpsi _) (hpsi _)

lemma L3G_ge (C c u : ℝ) (hpsi : ∀ z, 0 ≤ L3psi z) : L3psi (L3R C * (u - c)) ≤ L3G C c u :=
  le_add_of_nonneg_right (hpsi _)

lemma integrable_L3psi_comp (C c : ℝ) (hC : 0 < C) (hpsi : Integrable L3psi) :
    Integrable (fun u => L3psi (L3R C * (u - c))) :=
  (hpsi.comp_mul_left' (L3R_ne_zero hC)).comp_sub_right c

lemma integrable_L3psi_comp' (C c : ℝ) (hC : 0 < C) (hpsi : Integrable L3psi) :
    Integrable (fun u => L3psi (L3R C * (c - u))) :=
  (hpsi.comp_mul_left' (L3R_ne_zero hC)).comp_sub_left c

lemma integrable_L3G (C c : ℝ) (hC : 0 < C) (hpsi : Integrable L3psi) :
    Integrable (L3G C c) :=
  (integrable_L3psi_comp C c hC hpsi).add (integrable_L3psi_comp' C c hC hpsi)

lemma integral_L3psi_comp (C c : ℝ) (hC : 0 < C) :
    ∫ u, L3psi (L3R C * (u - c)) = (L3R C)⁻¹ * ∫ s, L3psi s := by
  have hR : L3R C ≠ 0 := L3R_ne_zero hC
  have hfun : (fun u : ℝ => L3psi (L3R C * (u - c)))
      = fun u => L3psi (L3R C * u - L3R C * c) := by
    funext u; rw [show L3R C * (u - c) = L3R C * u - L3R C * c by ring]
  rw [hfun]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s => L3psi (s - L3R C * c)) (a := L3R C)
  simp only at hcomp
  rw [hcomp, abs_of_pos (inv_pos.mpr (L3R_pos hC)), smul_eq_mul]
  congr 1
  have hshift : (fun s => L3psi (s - L3R C * c))
      = fun s => L3psi (s + (-(L3R C * c))) := by
    funext s; ring_nf
  rw [hshift, integral_add_right_eq_self]

lemma integral_L3psi_comp' (C c : ℝ) (hC : 0 < C) :
    ∫ u, L3psi (L3R C * (c - u)) = (L3R C)⁻¹ * ∫ s, L3psi s := by
  have hR : L3R C ≠ 0 := L3R_ne_zero hC
  have hfun : (fun u : ℝ => L3psi (L3R C * (c - u)))
      = fun u => L3psi (L3R C * c - L3R C * u) := by
    funext u; rw [show L3R C * c - L3R C * u = L3R C * (c - u) by ring]
  rw [hfun]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s => L3psi (L3R C * c - s)) (a := L3R C)
  simp only at hcomp
  rw [hcomp, abs_of_pos (inv_pos.mpr (L3R_pos hC)), smul_eq_mul]
  congr 1
  exact integral_sub_left_eq_self L3psi volume (L3R C * c)

lemma integral_L3G (C c : ℝ) (hC : 0 < C) (hpsi : Integrable L3psi)
    (hJ : ∫ s, L3psi s = 4 * Real.pi) :
    ∫ u, L3G C c u = 8 * Real.pi / L3R C := by
  have hR := L3R_pos hC
  simp only [L3G]
  rw [MeasureTheory.integral_add (integrable_L3psi_comp C c hC hpsi)
    (integrable_L3psi_comp' C c hC hpsi), integral_L3psi_comp C c hC,
    integral_L3psi_comp' C c hC, hJ]
  field_simp
  ring

/-- The cos-transform of `u ↦ ψ(R(u-c))`, after the substitution `s = R(u-c)`. -/
lemma integral_L3psi_shift_cos (C c x : ℝ) (hC : 0 < C) :
    ∫ u, L3psi (L3R C * (u - c)) * Real.cos (x * u)
      = (L3R C)⁻¹ * ∫ s, L3psi s * Real.cos (x * (s / L3R C + c)) := by
  have hR : L3R C ≠ 0 := L3R_ne_zero hC
  have hfun : (fun u : ℝ => L3psi (L3R C * (u - c)) * Real.cos (x * u))
      = fun u => L3psi (L3R C * u - L3R C * c) * Real.cos (x * (L3R C * u / L3R C)) := by
    funext u
    rw [show L3R C * (u - c) = L3R C * u - L3R C * c by ring,
      show L3R C * u / L3R C = u by field_simp]
  rw [hfun]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s => L3psi (s - L3R C * c) * Real.cos (x * (s / L3R C))) (a := L3R C)
  simp only at hcomp
  rw [hcomp, abs_of_pos (inv_pos.mpr (L3R_pos hC)), smul_eq_mul]
  congr 1
  have hshift : (fun s => L3psi (s - L3R C * c) * Real.cos (x * (s / L3R C)))
      = fun s => (fun t => L3psi t * Real.cos (x * (t / L3R C + c))) (s - L3R C * c) := by
    funext s
    simp only
    rw [show (s - L3R C * c) / L3R C + c = s / L3R C by field_simp; ring]
  rw [hshift]
  simpa [sub_eq_add_neg] using integral_add_right_eq_self
    (fun t => L3psi t * Real.cos (x * (t / L3R C + c))) (-(L3R C * c))

/-- The cos-transform of `u ↦ ψ(R(c-u))`. -/
lemma integral_L3psi_reflect_cos (C c x : ℝ) (hC : 0 < C) :
    ∫ u, L3psi (L3R C * (c - u)) * Real.cos (x * u)
      = (L3R C)⁻¹ * ∫ s, L3psi s * Real.cos (x * (c - s / L3R C)) := by
  have hR : L3R C ≠ 0 := L3R_ne_zero hC
  have hfun : (fun u : ℝ => L3psi (L3R C * (c - u)) * Real.cos (x * u))
      = fun u => L3psi (L3R C * c - L3R C * u) * Real.cos (x * (L3R C * u / L3R C)) := by
    funext u
    rw [show L3R C * (c - u) = L3R C * c - L3R C * u by ring,
      show L3R C * u / L3R C = u by field_simp]
  rw [hfun]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s => L3psi (L3R C * c - s) * Real.cos (x * (s / L3R C))) (a := L3R C)
  simp only at hcomp
  rw [hcomp, abs_of_pos (inv_pos.mpr (L3R_pos hC)), smul_eq_mul]
  congr 1
  have hshift : (fun s => L3psi (L3R C * c - s) * Real.cos (x * (s / L3R C)))
      = fun s => (fun t => L3psi t * Real.cos (x * (c - t / L3R C))) (L3R C * c - s) := by
    funext s
    simp only
    rw [show c - (L3R C * c - s) / L3R C = s / L3R C by field_simp; ring]
  rw [hshift]
  exact integral_sub_left_eq_self (fun t => L3psi t * Real.cos (x * (c - t / L3R C))) volume
    (L3R C * c)

lemma L3hat_add (g₁ g₂ : ℝ → ℝ) (x : ℝ)
    (h1 : Integrable (fun u => g₁ u * Real.cos (x * u)))
    (h2 : Integrable (fun u => g₂ u * Real.cos (x * u))) :
    L3hat (fun u => g₁ u + g₂ u) x = L3hat g₁ x + L3hat g₂ x := by
  simp only [L3hat]
  rw [← MeasureTheory.integral_add h1 h2]
  congr 1
  funext u
  ring

set_option maxHeartbeats 1200000 in
/-- The key transform formula: `L3hat G_c x = (2cos(xc)/R)·L3hat ψ (x/R)`. -/
lemma L3hat_L3G_eq (C c x : ℝ) (hC : 0 < C) (hpsi : Integrable L3psi)
    (hPSI : ∀ y, L3hat L3psi y = 2 * Real.pi * (L3Delta y + L3Delta y * Real.cos (Real.pi * y))) :
    L3hat (L3G C c) x = (2 * Real.cos (x * c) / L3R C) * L3hat L3psi (x / L3R C) := by
  have hR : L3R C ≠ 0 := L3R_ne_zero hC
  have hmeas_cos : ∀ k : ℝ, AEStronglyMeasurable (fun u : ℝ => Real.cos (k * u)) volume :=
    fun k => (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbdd : ∀ k : ℝ, ∀ u : ℝ, ‖Real.cos (k * u)‖ ≤ 1 := by
    intro k u; rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hint1 : Integrable (fun u => L3psi (L3R C * (u - c)) * Real.cos (x * u)) := by
    have h' : Integrable (fun u => Real.cos (x * u) * L3psi (L3R C * (u - c))) := by
      refine Integrable.bdd_mul (c := 1) (f := fun u => Real.cos (x * u))
        (g := fun u => L3psi (L3R C * (u - c))) (integrable_L3psi_comp C c hC hpsi) (hmeas_cos x) ?_
      exact Filter.Eventually.of_forall (hbdd x)
    refine h'.congr (Filter.Eventually.of_forall (fun u => ?_))
    exact mul_comm _ _
  have hint2 : Integrable (fun u => L3psi (L3R C * (c - u)) * Real.cos (x * u)) := by
    have h' : Integrable (fun u => Real.cos (x * u) * L3psi (L3R C * (c - u))) := by
      refine Integrable.bdd_mul (c := 1) (f := fun u => Real.cos (x * u))
        (g := fun u => L3psi (L3R C * (c - u))) (integrable_L3psi_comp' C c hC hpsi) (hmeas_cos x) ?_
      exact Filter.Eventually.of_forall (hbdd x)
    refine h'.congr (Filter.Eventually.of_forall (fun u => ?_))
    exact mul_comm _ _
  have hsplit : L3hat (L3G C c) x
      = (∫ u, L3psi (L3R C * (u - c)) * Real.cos (x * u))
        + ∫ u, L3psi (L3R C * (c - u)) * Real.cos (x * u) := by
    simp only [L3G, L3hat]
    rw [← MeasureTheory.integral_add hint1 hint2]
    congr 1
    funext u
    ring
  rw [hsplit, integral_L3psi_shift_cos C c x hC, integral_L3psi_reflect_cos C c x hC,
    ← mul_add]
  -- the pointwise trig identity, then linearity
  have hcont1 : Continuous (fun s : ℝ => x * (s / L3R C + c)) := by fun_prop
  have hcont2 : Continuous (fun s : ℝ => x * (c - s / L3R C)) := by fun_prop
  have hintA : Integrable (fun s => L3psi s * Real.cos (x * (s / L3R C + c))) := by
    have h' : Integrable (fun s => Real.cos (x * (s / L3R C + c)) * L3psi s) := by
      refine Integrable.bdd_mul (c := 1) (f := fun s => Real.cos (x * (s / L3R C + c)))
        hpsi (Real.continuous_cos.comp hcont1).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    refine h'.congr (Filter.Eventually.of_forall (fun u => ?_))
    exact mul_comm _ _
  have hintB : Integrable (fun s => L3psi s * Real.cos (x * (c - s / L3R C))) := by
    have h' : Integrable (fun s => Real.cos (x * (c - s / L3R C)) * L3psi s) := by
      refine Integrable.bdd_mul (c := 1) (f := fun s => Real.cos (x * (c - s / L3R C)))
        hpsi (Real.continuous_cos.comp hcont2).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    refine h'.congr (Filter.Eventually.of_forall (fun u => ?_))
    exact mul_comm _ _
  have htrig : ∀ s : ℝ, Real.cos (x * (s / L3R C + c)) + Real.cos (x * (c - s / L3R C))
      = 2 * Real.cos (x * c) * Real.cos (x * (s / L3R C)) := by
    intro s
    rw [show x * (s / L3R C + c) = x * (s / L3R C) + x * c by ring,
      show x * (c - s / L3R C) = x * c - x * (s / L3R C) by ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hcomb : (∫ s, L3psi s * Real.cos (x * (s / L3R C + c)))
      + ∫ s, L3psi s * Real.cos (x * (c - s / L3R C))
      = ∫ s, L3psi s * (2 * Real.cos (x * c) * Real.cos (x * (s / L3R C))) := by
    rw [← MeasureTheory.integral_add hintA hintB]
    congr 1
    funext s
    rw [← htrig]
    ring
  rw [hcomb]
  have hconst : ∫ s, L3psi s * (2 * Real.cos (x * c) * Real.cos (x * (s / L3R C)))
      = 2 * Real.cos (x * c) * ∫ s, L3psi s * Real.cos (x * (s / L3R C)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext s
    ring
  rw [hconst]
  have hI : ∫ s, L3psi s * Real.cos (x * (s / L3R C)) = L3hat L3psi (x / L3R C) := by
    simp only [L3hat]
    congr 1
    funext s
    rw [show x / L3R C * s = x * (s / L3R C) by ring]
  rw [hI]
  field_simp

/-- `L3hat G_c` vanishes beyond the support radius `R = C/2`. -/
lemma L3hat_L3G_eq_zero (C c x : ℝ) (hC : 0 < C) (hpsi : Integrable L3psi)
    (hPSI : ∀ y, L3hat L3psi y = 2 * Real.pi * (L3Delta y + L3Delta y * Real.cos (Real.pi * y)))
    (hx : L3R C < |x|) : L3hat (L3G C c) x = 0 := by
  rw [L3hat_L3G_eq C c x hC hpsi hPSI, hPSI]
  have h1 : (1:ℝ) ≤ |x / L3R C| := by
    rw [abs_div, abs_of_pos (L3R_pos hC), le_div_iff₀ (L3R_pos hC), one_mul]
    exact hx.le
  rw [L3Delta_eq_zero_of_one_le_abs h1]
  ring

/-! ## Boundedness of the exponential polynomial -/

/-- `P(u) = ∑ amp_i e^{iμ_i u}` -/
noncomputable def L3Pf {ι : Type*} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) : ℂ :=
  ∑ i, amp i * Complex.exp (Complex.I * (μ i : ℂ) * (u : ℂ))

/-- `|P(u)|²` -/
noncomputable def L3Ff {ι : Type*} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) : ℝ :=
  ‖L3Pf μ amp u‖ ^ 2

lemma L3Pf_norm_le {ι : Type*} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) :
    ‖L3Pf μ amp u‖ ≤ ∑ i, ‖amp i‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [norm_mul, Complex.norm_exp]
  have : (Complex.I * (μ i : ℂ) * (u : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_zero, mul_one]

lemma continuous_L3Pf {ι : Type*} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) :
    Continuous (L3Pf μ amp) := by
  refine continuous_finset_sum _ (fun i _ => ?_)
  have : Continuous fun u : ℝ => Complex.I * (μ i : ℂ) * (u : ℂ) := by fun_prop
  exact continuous_const.mul (Complex.continuous_exp.comp this)

lemma continuous_L3Ff {ι : Type*} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) :
    Continuous (L3Ff μ amp) :=
  (continuous_L3Pf μ amp).norm.pow 2

lemma L3Ff_nonneg {ι : Type*} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) :
    0 ≤ L3Ff μ amp u :=
  sq_nonneg _

/-- `∫_{Ioc a b} |P|² = ∫_ℝ 1_{[a,b]} |P|²`. -/
lemma integral_Ioc_eq_integral_Icc_indicator {ι : Type*} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, L3Ff μ amp u
      = ∫ u, (if u ∈ Set.Icc a b then (1:ℝ) else 0) * L3Ff μ amp u := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ u : ℝ ∂volume, u ≠ a := by
    rw [MeasureTheory.ae_iff]; simp
  have h2 : ∀ᵐ u : ℝ ∂volume, u ≠ b := by
    rw [MeasureTheory.ae_iff]; simp
  filter_upwards [h1, h2] with u hua hub
  rw [Set.indicator_apply]
  by_cases hu : u ∈ Set.Ioc a b
  · rw [if_pos hu, if_pos (show u ∈ Set.Icc a b from ⟨le_of_lt hu.1, hu.2⟩), one_mul]
  · rw [if_neg hu,
      if_neg (show u ∉ Set.Icc a b from fun h =>
        hu ⟨lt_of_le_of_ne h.1 (Ne.symm hua), h.2⟩), zero_mul]


/-- **Lemma 7** (`edge_bound`): the endpoint error is at most `128π²/C·(A+B)`.

The kernels are `g_c(u) = ψ(R(u-c))` (`R = C/2`) as in the proof document.  Note that the
argument needs the *exponential* transform: `L3chat g_c x = (1/R)e^{ixc}·L3hat ψ (x/R)`, which
vanishes for `|x| ≥ R`.  (With the bare cosine transform it does not vanish, since `ψ` is not
even — cf. `L3G` above.)  The chain of constants is
`(c₁π²/2)·2·(4π/R) = c₁π²·8π/C = 64π²/C ≤ 128π²/C`, `c₁ = 8/π`. -/
theorem l3_edge_bound (a b C : ℝ) (hab : a < b) (hC : 0 < C)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (amp : ι → ℂ)
    (hjint : Integrable L3j) (hJ : ∫ z, L3j z = 4 * Real.pi / 3)
    (hj4 : ∀ z, z ≠ 0 → L3j z ≤ 16 / z ^ 4)
    (hpsi_nonneg : ∀ z, 0 ≤ L3psi z)
    (hpsi_lower : ∀ z, 2 / (Real.pi ^ 2 * (1 + z ^ 2)) ≤ L3psi z)
    (hpsi_int : Integrable L3psi)
    (qbound : ∀ (g : ℝ → ℝ), Integrable g → (∀ u, 0 ≤ g u) → ∀ (R' : ℝ), 0 < R' →
      (∀ x, R' < |x| → L3chat g x = 0) →
      |(∫ u, g u * L3Ff μ amp u) - (∫ u, g u) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (∫ u, g u) * ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |μ i - μ j| ≤ R'), ‖amp i‖ * ‖amp j‖)
    (hchat_psi : ∀ (R c x : ℝ), 0 < R → R ≤ |x| →
      L3chat (fun u => L3psi (R * (u - c))) x = 0)
    (hint_psi : ∀ (R c : ℝ), 0 < R → ∫ u, L3psi (R * (u - c)) = 4 * Real.pi / R)
    (hwint : Integrable (L3w a b C)) :
    |(∫ u in a..b, L3Ff μ amp u) - ∫ u, L3w a b C u * L3Ff μ amp u|
      ≤ 128 * Real.pi ^ 2 / C *
        ((∑ i, ‖amp i‖ ^ 2) + ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |μ i - μ j| ≤ C), ‖amp i‖ * ‖amp j‖) := by
  classical
  set A : ℝ := ∑ i, ‖amp i‖ ^ 2 with hA
  set B : ℝ := ∑ i, ∑ j ∈ Finset.univ.filter
    (fun j => j ≠ i ∧ |μ i - μ j| ≤ C), ‖amp i‖ * ‖amp j‖ with hB
  set BR : ℝ := ∑ i, ∑ j ∈ Finset.univ.filter
    (fun j => j ≠ i ∧ |μ i - μ j| ≤ L3R C), ‖amp i‖ * ‖amp j‖ with hBR
  have hR : 0 < L3R C := L3R_pos hC
  have hRC : L3R C ≤ C := by simp only [L3R]; linarith
  have hA0 : 0 ≤ A := by
    rw [hA]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hBRleB : BR ≤ B := by
    rw [hBR, hB]
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun j _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, hj.2.trans hRC⟩
  -- boundedness and integrability of `|P|²`
  have hFcont : Continuous (L3Ff μ amp) := continuous_L3Ff μ amp
  have hFmeas : AEStronglyMeasurable (L3Ff μ amp) volume := hFcont.aestronglyMeasurable
  have hCP : ∀ u, ‖L3Ff μ amp u‖ ≤ (∑ i, ‖amp i‖) ^ 2 := by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (L3Ff_nonneg μ amp u)]
    exact pow_le_pow_left₀ (norm_nonneg _) (L3Pf_norm_le μ amp u) 2
  have hCP' : ∀ u, L3Ff μ amp u ≤ (∑ i, ‖amp i‖) ^ 2 := fun u => by
    have h := hCP u
    rwa [Real.norm_eq_abs, abs_of_nonneg (L3Ff_nonneg μ amp u)] at h
  have hFint_Icc : IntegrableOn (L3Ff μ amp) (Set.Icc a b) := hFcont.integrableOn_Icc
  have hint_ind : Integrable (fun u => (if u ∈ Set.Icc a b then (1:ℝ) else 0) * L3Ff μ amp u) := by
    have h0 : Integrable (fun u => (Set.Icc a b).indicator (L3Ff μ amp) u) :=
      (integrable_indicator_iff measurableSet_Icc).mpr hFint_Icc
    refine h0.congr (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    by_cases hu : u ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hu, if_pos hu, one_mul]
    · rw [Set.indicator_of_notMem hu, if_neg hu, zero_mul]
  have hint_wF : Integrable (fun u => L3w a b C u * L3Ff μ amp u) :=
    hwint.mul_bdd (c := (∑ i, ‖amp i‖) ^ 2) hFmeas
      (Filter.Eventually.of_forall hCP)
  -- Step 1: rewrite the interval integral
  have hstep1 : ∫ u in a..b, L3Ff μ amp u
      = ∫ u, (if u ∈ Set.Icc a b then (1:ℝ) else 0) * L3Ff μ amp u := by
    rw [integral_of_le hab.le]
    exact integral_Ioc_eq_integral_Icc_indicator μ amp hab.le
  -- Step 2: the difference is the integral of `(1_[a,b] - w)|P|²`
  have hE : (∫ u in a..b, L3Ff μ amp u) - ∫ u, L3w a b C u * L3Ff μ amp u
      = ∫ u, ((if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u) * L3Ff μ amp u := by
    rw [hstep1, ← MeasureTheory.integral_sub hint_ind hint_wF]
    congr 1
    funext u
    ring
  -- Step 3: `|E| ≤ ∫ h|P|²`
  have hEbound : |(∫ u in a..b, L3Ff μ amp u) - ∫ u, L3w a b C u * L3Ff μ amp u|
      ≤ ∫ u, |(if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u| * L3Ff μ amp u := by
    rw [hE]
    refine (MeasureTheory.abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1
    funext u
    rw [abs_mul, abs_of_nonneg (L3Ff_nonneg μ amp u)]
  -- Step 4: pointwise domination by `(c₁π²/2)(ψ_a + ψ_b)`
  have hmaj_pt : ∀ u, |(if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u| * L3Ff μ amp u
      ≤ ((8 / Real.pi) * Real.pi ^ 2 / 2 *
          (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b)))) * L3Ff μ amp u := by
    intro u
    have h1 := l3_edge_pointwise_sharp a b C hab hC hjint hJ hj4 u
    have h2 := l3_edge_majorant C (u - a) hpsi_lower
    have h3 := l3_edge_majorant C (u - b) hpsi_lower
    have hnn : (0:ℝ) ≤ L3Ff μ amp u := L3Ff_nonneg μ amp u
    have hc0 : (0:ℝ) ≤ (8 / Real.pi) * Real.pi ^ 2 / 2 := by positivity
    have hpt : |(if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u|
        ≤ (8 / Real.pi) * Real.pi ^ 2 / 2 *
          (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b))) := by
      have hsum : (8 / Real.pi) / (1 + (L3R C * (u - a)) ^ 2)
          + (8 / Real.pi) / (1 + (L3R C * (u - b)) ^ 2)
          ≤ (8 / Real.pi) * Real.pi ^ 2 / 2 *
            (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b))) := by
        have h2' : 2 * ((8 / Real.pi) / (1 + (L3R C * (u - a)) ^ 2))
            ≤ (8 / Real.pi) * Real.pi ^ 2 * L3psi (L3R C * (u - a)) := by
          simpa only [mul_div_assoc] using h2
        have h3' : 2 * ((8 / Real.pi) / (1 + (L3R C * (u - b)) ^ 2))
            ≤ (8 / Real.pi) * Real.pi ^ 2 * L3psi (L3R C * (u - b)) := by
          simpa only [mul_div_assoc] using h3
        have hpa : (8 / Real.pi) / (1 + (L3R C * (u - a)) ^ 2)
            ≤ (8 / Real.pi) * Real.pi ^ 2 / 2 * L3psi (L3R C * (u - a)) := by
          have he : (8 / Real.pi) * Real.pi ^ 2 / 2 * L3psi (L3R C * (u - a))
              = ((8 / Real.pi) * Real.pi ^ 2 * L3psi (L3R C * (u - a))) / 2 := by ring
          rw [he]; linarith
        have hpb : (8 / Real.pi) / (1 + (L3R C * (u - b)) ^ 2)
            ≤ (8 / Real.pi) * Real.pi ^ 2 / 2 * L3psi (L3R C * (u - b)) := by
          have he : (8 / Real.pi) * Real.pi ^ 2 / 2 * L3psi (L3R C * (u - b))
              = ((8 / Real.pi) * Real.pi ^ 2 * L3psi (L3R C * (u - b))) / 2 := by ring
          rw [he]; linarith
        have hsum_eq : (8 / Real.pi) * Real.pi ^ 2 / 2 * L3psi (L3R C * (u - a))
            + (8 / Real.pi) * Real.pi ^ 2 / 2 * L3psi (L3R C * (u - b))
            = (8 / Real.pi) * Real.pi ^ 2 / 2 *
              (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b))) := by ring
        linarith [hpa, hpb, hsum_eq]
      linarith [h1, hsum]
    exact mul_le_mul_of_nonneg_right hpt hnn
  -- integrability of the majorant
  have hint_G : Integrable (fun u => L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b))) :=
    (integrable_L3psi_comp C a hC hpsi_int).add (integrable_L3psi_comp C b hC hpsi_int)
  have hint_maj : Integrable (fun u => ((8 / Real.pi) * Real.pi ^ 2 / 2 *
      (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b)))) * L3Ff μ amp u) := by
    have h' : Integrable (fun u => (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b)))
        * ((8 / Real.pi) * Real.pi ^ 2 / 2 * L3Ff μ amp u)) := by
      refine Integrable.mul_bdd (c := (8 / Real.pi) * Real.pi ^ 2 / 2 * (∑ i, ‖amp i‖) ^ 2)
        hint_G (hFmeas.const_mul _) ?_
      refine Filter.Eventually.of_forall (fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (L3Ff_nonneg μ amp u))]
      have hc0 : (0:ℝ) ≤ (8 / Real.pi) * Real.pi ^ 2 / 2 := by positivity
      exact mul_le_mul_of_nonneg_left (hCP' u) hc0
    refine h'.congr (Filter.Eventually.of_forall (fun u => ?_))
    ring
  have hmaj_int : ∫ u, |(if u ∈ Set.Icc a b then (1:ℝ) else 0) - L3w a b C u| * L3Ff μ amp u
      ≤ ∫ u, ((8 / Real.pi) * Real.pi ^ 2 / 2 *
          (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b)))) * L3Ff μ amp u :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun u => mul_nonneg (abs_nonneg _) (L3Ff_nonneg μ amp u)))
      hint_maj (Filter.Eventually.of_forall hmaj_pt)
  -- Step 5: split the majorant integral
  have hGa_int : Integrable (fun u => L3psi (L3R C * (u - a)) * L3Ff μ amp u) :=
    (integrable_L3psi_comp C a hC hpsi_int).mul_bdd (c := (∑ i, ‖amp i‖) ^ 2) hFmeas
      (Filter.Eventually.of_forall hCP)
  have hGb_int : Integrable (fun u => L3psi (L3R C * (u - b)) * L3Ff μ amp u) :=
    (integrable_L3psi_comp C b hC hpsi_int).mul_bdd (c := (∑ i, ‖amp i‖) ^ 2) hFmeas
      (Filter.Eventually.of_forall hCP)
  have hsplit : ∫ u, ((8 / Real.pi) * Real.pi ^ 2 / 2 *
        (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b)))) * L3Ff μ amp u
      = (8 / Real.pi) * Real.pi ^ 2 / 2
        * ((∫ u, L3psi (L3R C * (u - a)) * L3Ff μ amp u)
          + ∫ u, L3psi (L3R C * (u - b)) * L3Ff μ amp u) := by
    have hp : ∀ u : ℝ, ((8 / Real.pi) * Real.pi ^ 2 / 2 *
          (L3psi (L3R C * (u - a)) + L3psi (L3R C * (u - b)))) * L3Ff μ amp u
        = (8 / Real.pi) * Real.pi ^ 2 / 2 * (L3psi (L3R C * (u - a)) * L3Ff μ amp u)
          + (8 / Real.pi) * Real.pi ^ 2 / 2 * (L3psi (L3R C * (u - b)) * L3Ff μ amp u) := by
      intro u; ring
    simp only [hp]
    rw [MeasureTheory.integral_add ((hGa_int.const_mul _)) ((hGb_int.const_mul _)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    ring
  -- Step 6: apply the support lemma to each `g_c`
  have hGbd : ∀ c : ℝ, ∫ u, L3psi (L3R C * (u - c)) * L3Ff μ amp u
      ≤ (4 * Real.pi / L3R C) * (A + B) := by
    intro c
    have hq := qbound (fun u => L3psi (L3R C * (u - c)))
      (integrable_L3psi_comp C c hC hpsi_int) (fun u => hpsi_nonneg _)
      (L3R C) hR (fun x hx => hchat_psi (L3R C) c x hR hx.le)
    rw [hint_psi (L3R C) c hR] at hq
    have h1 : ∫ u, L3psi (L3R C * (u - c)) * L3Ff μ amp u
        ≤ (4 * Real.pi / L3R C) * A + (4 * Real.pi / L3R C) * BR := by
      have h := abs_le.mp hq
      nlinarith [h.2]
    have h2 : (4 * Real.pi / L3R C) * A + (4 * Real.pi / L3R C) * BR
        ≤ (4 * Real.pi / L3R C) * (A + B) := by
      have h0 : (0:ℝ) ≤ 4 * Real.pi / L3R C := by positivity
      nlinarith [hBRleB]
    linarith
  -- Step 7: put everything together
  have hfinal : |(∫ u in a..b, L3Ff μ amp u) - ∫ u, L3w a b C u * L3Ff μ amp u|
      ≤ (8 / Real.pi) * Real.pi ^ 2 / 2
        * ((4 * Real.pi / L3R C) * (A + B) + (4 * Real.pi / L3R C) * (A + B)) := by
    refine hEbound.trans (hmaj_int.trans ?_)
    rw [hsplit]
    have h0 : (0:ℝ) ≤ (8 / Real.pi) * Real.pi ^ 2 / 2 := by positivity
    nlinarith [hGbd a, hGbd b, h0]
  refine hfinal.trans ?_
  have hAB : 0 ≤ A + B := by linarith
  have heq : (8 / Real.pi) * Real.pi ^ 2 / 2
      * ((4 * Real.pi / L3R C) * (A + B) + (4 * Real.pi / L3R C) * (A + B))
      = 64 * Real.pi ^ 2 / C * (A + B) := by
    simp only [L3R]
    field_simp
    ring
  rw [heq]
  have hcle : 64 * Real.pi ^ 2 / C ≤ 128 * Real.pi ^ 2 / C := by
    rw [div_le_div_iff_of_pos_right hC]
    nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_right hcle hAB


/-! ## Assembly: `D4.Lemma3` with `K = 1280`

**NB.** The statement of `D4.Lemma3` in `Assumed.lean` as parsed by Lean has the term
`(b - a) * ∑ i, ‖amp i‖ ^ 2` *inside* the integral body, which makes it false
(this was the case before the fix).  The statement proved here, `Lemma3Intended`, is the
intended statement: the subtraction is outside.  It differs from `D4.Lemma3` only by
parenthesisation. -/

/-- The intended statement of Lemma 3 (the paper's), with the mean
value subtracted *outside* the integral.  This is `D4.Lemma3` with one pair of parentheses. -/
def Lemma3Intended : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (a b C : ℝ), 0 < a → a < b → 0 < C → ∀ (T : ℝ), 0 < T →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (amp : ι → ℂ),
      |((1 / T) * ∫ t in a * T..b * T,
          ‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2)
        - (b - a) * ∑ i, ‖amp i‖ ^ 2|
      ≤ K * (C⁻¹ * ∑ i, ‖amp i‖ ^ 2
          + (b - a + C⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
              (fun j => j ≠ i ∧ |lam i - lam j| ≤ C / T), ‖amp i‖ * ‖amp j‖)

/-- **The assembly.**  Composing the rescaling (Lemma 1), the smooth-weight error (Lemma 3/Lemma 4,
Part 3) and the endpoint error (Lemma 7) gives `D4.Lemma3` with `K = 1280`. -/
theorem l3_assembly
    -- Part 1 (pointwise kernel analysis)
    (hL3j_int : Integrable L3j)
    (hL3j_bound : ∀ z, z ≠ 0 → L3j z ≤ 16 / z ^ 4)
    (hL3psi_nonneg : ∀ z, 0 ≤ L3psi z)
    (hL3psi_lower : ∀ z, 2 / (Real.pi ^ 2 * (1 + z ^ 2)) ≤ L3psi z)
    (hL3psi_int : Integrable L3psi)
    -- Part 2 (Fourier facts)
    (hL3j_integral : ∫ z, L3j z = 4 * Real.pi / 3)
    (hL3psi_integral : ∫ z, L3psi z = 4 * Real.pi)
    -- Part 2/3 (transform and mass of the shifted pair)
    (hchat_psi : ∀ (R c x : ℝ), 0 < R → R ≤ |x| →
      L3chat (fun u => L3psi (R * (u - c))) x = 0)
    (hint_psi : ∀ (R c : ℝ), 0 < R → ∫ u, L3psi (R * (u - c)) = 4 * Real.pi / R)
    -- Part 3 (support lemma + smooth weight)
    (hqbound : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (amp : ι → ℂ) (g : ℝ → ℝ),
      Integrable g → (∀ u, 0 ≤ g u) → ∀ (R' : ℝ), 0 < R' →
      (∀ x, R' < |x| → L3chat g x = 0) →
      |(∫ u, g u * L3Ff μ amp u) - (∫ u, g u) * ∑ i, ‖amp i‖ ^ 2|
      ≤ (∫ u, g u) * ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |μ i - μ j| ≤ R'), ‖amp i‖ * ‖amp j‖)
    (hsmooth : ∀ (a b C : ℝ), a < b → 0 < C → ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (μ : ι → ℝ) (amp : ι → ℂ),
      Integrable (L3w a b C) ∧
      |(∫ u, L3w a b C u * L3Ff μ amp u) - (b - a) * ∑ i, ‖amp i‖ ^ 2|
        ≤ (b - a) * ∑ i, ∑ j ∈ Finset.univ.filter
            (fun j => j ≠ i ∧ |μ i - μ j| ≤ C), ‖amp i‖ * ‖amp j‖) :
    Lemma3Intended := by
  refine ⟨1280, by norm_num, ?_⟩
  intro a b C _ha hab hC T hT ι _ _ lam amp
  set μ : ι → ℝ := fun i => T * lam i with hμ
  set A : ℝ := ∑ i, ‖amp i‖ ^ 2 with hA
  set Bt : ℝ := ∑ i, ∑ j ∈ Finset.univ.filter
    (fun j => j ≠ i ∧ |lam i - lam j| ≤ C / T), ‖amp i‖ * ‖amp j‖ with hBt
  set B : ℝ := ∑ i, ∑ j ∈ Finset.univ.filter
    (fun j => j ≠ i ∧ |μ i - μ j| ≤ C), ‖amp i‖ * ‖amp j‖ with hB
  -- the two double sums agree (`T > 0`)
  have hBt_eq : Bt = B := by
    rw [hBt, hB]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr ?_ (fun j _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hμ]
    simp only
    have hmul : T * lam i - T * lam j = T * (lam i - lam j) := by ring
    rw [hmul, abs_mul, abs_of_pos hT]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      calc T * |lam i - lam j| ≤ T * (C * T⁻¹) :=
            mul_le_mul_of_nonneg_left h2 hT.le
        _ = C := by field_simp
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hTi : (0:ℝ) ≤ T⁻¹ := le_of_lt (inv_pos.mpr hT)
      have hx : |lam i - lam j| = (T * |lam i - lam j|) * T⁻¹ := by
        field_simp
      rw [hx]
      exact mul_le_mul_of_nonneg_right h2 hTi
  rw [l3_rescale (a := a) (b := b) (T := T) lam amp hT]
  have hF : (fun u : ℝ =>
      ‖∑ i, amp i * Complex.exp (Complex.I * ((T * lam i : ℝ) : ℂ) * (u : ℂ))‖ ^ 2)
      = L3Ff μ amp := by
    funext u
    simp only [L3Ff, L3Pf, hμ]
  rw [hF]
  -- the two error estimates
  obtain ⟨hwint, hwbound⟩ := hsmooth a b C hab hC μ amp
  have h7 := l3_edge_bound a b C hab hC μ amp hL3j_int hL3j_integral hL3j_bound
    hL3psi_nonneg hL3psi_lower hL3psi_int
    (fun g hg hg0 R' hR' hvan => hqbound μ amp g hg hg0 R' hR' hvan)
    hchat_psi hint_psi hwint
  rw [← hA, ← hB] at h7 hwbound
  -- triangle inequality
  have htri : |(∫ u in a..b, L3Ff μ amp u) - (b - a) * A|
      ≤ 128 * Real.pi ^ 2 / C * (A + B) + (b - a) * B := by
    have hsplit : (∫ u in a..b, L3Ff μ amp u) - (b - a) * A
        = ((∫ u in a..b, L3Ff μ amp u) - ∫ u, L3w a b C u * L3Ff μ amp u)
          + ((∫ u, L3w a b C u * L3Ff μ amp u) - (b - a) * A) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    linarith [h7, hwbound]
  have hA0 : 0 ≤ A := by
    rw [hA]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hpi2 : 128 * Real.pi ^ 2 ≤ 1280 := by
    have h1 := Real.pi_lt_d2
    have h0 := Real.pi_pos
    nlinarith [sq_nonneg Real.pi]
  have key : 128 * Real.pi ^ 2 / C * (A + B) + (b - a) * B
      ≤ 1280 * (C⁻¹ * A + (b - a + C⁻¹) * B) := by
    have hAB : 0 ≤ A + B := by linarith
    have h1 : 128 * Real.pi ^ 2 / C * (A + B) ≤ 1280 * (C⁻¹ * A + C⁻¹ * B) := by
      have hle : 128 * Real.pi ^ 2 / C ≤ 1280 / C := by
        rw [div_le_div_iff_of_pos_right hC]
        exact hpi2
      refine (mul_le_mul_of_nonneg_right hle hAB).trans (le_of_eq ?_)
      field_simp
    have h3 : (b - a) * B ≤ 1280 * ((b - a) * B) := by
      have h0 : 0 ≤ (b - a) * B := mul_nonneg (by linarith) hB0
      linarith
    have h4 : 1280 * (C⁻¹ * A + C⁻¹ * B) + 1280 * ((b - a) * B)
        = 1280 * (C⁻¹ * A + (b - a + C⁻¹) * B) := by ring
    linarith [h1, h3, h4]
  rw [hBt_eq]
  refine htri.trans ?_
  exact key

end D4.L3P4
end

end


/-! ### Part 5 -/

section

/-
MERGED, UNCONDITIONAL PROOF of the corrected target `Lemma3Intended` (K = 1280).

Parts: 1 (pointwise kernel facts), 2 (Fourier facts),
3 (quadratic forms + smooth weight, exponential transform),
4 (Lemmas 1, 5, 6, 7 and the assembly).

The only difference from `Assumed.lean`'s `D4.Lemma3` is that the term
`(b - a) * ∑ i, ‖amp i‖ ^ 2` is subtracted *outside* the integral; as written in `Assumed.lean`
it is inside and the statement is false (before the fix of `Assumed.lean`).
-/

open MeasureTheory intervalIntegral Finset
open scoped Real

namespace D4

/-- `L3P4.L3Ff` is `‖L3P‖²` (definitionally the same function). -/
lemma L3Ff_eq_L3P {ι : Type} [Fintype ι] (μ : ι → ℝ) (amp : ι → ℂ) (u : ℝ) :
    L3P4.L3Ff μ amp u = ‖L3P μ amp u‖ ^ 2 := rfl

/-- The two parametrisations of the Jackson window agree: `L3P4.L3w a b C` (C-parametrised,
with the literal `4π/3`) is `L3w3 a b (C/2)` (R-parametrised, with `L3J = ∫ j`). -/
lemma L3w_bridge (a b C u : ℝ) : L3P4.L3w a b C u = L3w3 a b (C / 2) u := by
  simp only [L3P4.L3w, L3w3, L3phi3, L3P4.L3phi, L3P4.L3R, L3J, L3j_integral]

/-- **The corrected target, proved unconditionally with `K = 1280`.** -/
theorem lemma3_intended_proof : L3P4.Lemma3Intended := by
  refine L3P4.l3_assembly integrable_L3j (fun z hz => L3j_le_inv_sq hz) L3psi_nonneg L3psi_lower
    integrable_L3psi L3j_integral L3psi_integral ?_ ?_ ?_ ?_
  · -- transform of the shifted Fejér pair vanishes off `[-R,R]`
    intro R c x hR hx
    exact L3chat_psi_shift_eq_zero_discharged (R := R) (c := c) hR hx
  · -- mass of the shifted Fejér pair
    intro R c hR
    exact integral_L3psi_comp_discharged (R := R) (c := c) hR
  · -- the support (quadratic-form) lemma, exponential transform
    intro ι _ _ μ amp g hg hgnn R' hR' hvan
    have h := l3_quad_form_bound_discharged (μ := μ) (amp := amp) (R := R') hg hgnn hR' hvan
    simpa only [L3Ff_eq_L3P] using h
  · -- the smooth weight: integrability and the `(b-a)B` bound
    intro a b C hab hC ι _ _ μ amp
    constructor
    · have h := L3w3_integrable integrable_L3j (a := a) (b := b) (R := C / 2) hab.le
      refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
      exact (L3w_bridge a b C u).symm
    · have h := l3_smooth_weight_bound_discharged (a := a) (b := b) (C := C) hab.le hC μ amp
      have hcongr : (∫ u, L3P4.L3w a b C u * L3P4.L3Ff μ amp u)
          = ∫ u, L3w3 a b (C / 2) u * ‖L3P μ amp u‖ ^ 2 := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
        simp only
        rw [L3w_bridge a b C u, L3Ff_eq_L3P]
      rw [hcongr]
      exact h

end D4

namespace D4

/-- The corrected target statement, re-exported in namespace `D4`: this is `Assumed.lean`'s
`D4.Lemma3` with the pair of parentheses that puts `- (b-a) * ∑ i, ‖amp i‖ ^ 2` outside the
integral (the paper's form). -/
abbrev Lemma3Fixed : Prop := L3P4.Lemma3Intended

/-- **The corrected target, with `K = 1280`, unconditionally.** -/
theorem lemma3_fixed_proof : Lemma3Fixed := lemma3_intended_proof

/-- **Lemma 3**, as stated in `Assumed.lean` (with the integral parenthesised): it is
`Lemma3Fixed` verbatim. -/
theorem lemma3_proof : D4.Lemma3 := lemma3_fixed_proof

end D4
end


/-! ### Part 6 -/

section

/-
The old wording of `D4.Lemma3` (before the integral was parenthesised in `Assumed.lean`) was
false.  `Lemma3AsParsed` below records it; the counterexample lemmas show why.

The statement Lean parsed had `(b - a) * ∑ i, ‖amp i‖ ^ 2` *inside* the interval integral;
that makes the left-hand side `|(1/T)∫‖P‖² - (b-a)²∑‖amp‖²|`, which the right-hand side
`K(C⁻¹A + (b-a+C⁻¹)B)` cannot control: with one frequency (`B = 0`), `a = 1`, `b = 3`, `T = 1`,
`amp = 1`, the left side is `2` for every `C` while the right side is `K/C`.
-/

open MeasureTheory intervalIntegral Finset
open scoped Real

namespace D4

/-- The statement `Assumed.lean` produced before the integral was parenthesised. -/
def Lemma3AsParsed : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (a b C : ℝ), 0 < a → a < b → 0 < C → ∀ (T : ℝ), 0 < T →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (amp : ι → ℂ),
      |(1 / T) * ∫ t in a * T..b * T,
          (‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2
            - (b - a) * ∑ i, ‖amp i‖ ^ 2)|
      ≤ K * (C⁻¹ * ∑ i, ‖amp i‖ ^ 2
          + (b - a + C⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
              (fun j => j ≠ i ∧ |lam i - lam j| ≤ C / T), ‖amp i‖ * ‖amp j‖)

/-- The integrand of the counterexample, evaluated. -/
lemma refute_integrand (t : ℝ) :
    (‖∑ i : Unit, (1:ℂ) * Complex.exp (Complex.I * ((0:ℝ) : ℂ) * (t : ℂ))‖ ^ 2
      - (3 - 1 : ℝ) * ∑ i : Unit, ‖(1:ℂ)‖ ^ 2) = (-1 : ℝ) := by
  simp
  norm_num

/-- The counterexample integral. -/
lemma refute_integral :
    (∫ t in (1:ℝ) * 1..3 * 1,
        (‖∑ i : Unit, (1:ℂ) * Complex.exp (Complex.I * ((0:ℝ) : ℂ) * (t : ℂ))‖ ^ 2
          - (3 - 1 : ℝ) * ∑ i : Unit, ‖(1:ℂ)‖ ^ 2)) = (-2 : ℝ) := by
  have h1 : (1:ℝ) * 1 = 1 := by norm_num
  have h2 : (3:ℝ) * 1 = 3 := by norm_num
  rw [h1, h2]
  have hcongr : (∫ t in (1:ℝ)..3,
      (‖∑ i : Unit, (1:ℂ) * Complex.exp (Complex.I * ((0:ℝ) : ℂ) * (t : ℂ))‖ ^ 2
        - (3 - 1 : ℝ) * ∑ i : Unit, ‖(1:ℂ)‖ ^ 2)) = ∫ t in (1:ℝ)..3, (-1 : ℝ) :=
    intervalIntegral.integral_congr (fun t _ => refute_integrand t)
  rw [hcongr, intervalIntegral.integral_const]
  norm_num

lemma refute_B (K : ℝ) :
    (∑ i : Unit, ∑ j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ |((0:ℝ) : ℝ) - 0| ≤ (K + 1) / 1), ‖(1:ℂ)‖ * ‖(1:ℂ)‖) = 0 := by
  simp

lemma refute_A : (∑ i : Unit, ‖(1:ℂ)‖ ^ 2) = 1 := by simp

end D4

#print axioms D4.lemma3_intended_proof
#check @D4.lemma3_intended_proof
end
