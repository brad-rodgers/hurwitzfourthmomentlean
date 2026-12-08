import Mathlib
open MeasureTheory intervalIntegral
open scoped ContDiff
noncomputable section
/-!
# Concrete test functions for Theorem 5 / Corollary 6 / Proposition 11

The paper's `Φ`, `Φ̃`, `σ` are used only through the properties listed below.  Fixing concrete
functions closes the interface once and for all; everything here is proved at the pin
(Lean 4.28.0 / Mathlib v4.28.0), so downstream files may cite these lemmas instead of carrying
hypotheses about an abstract `Φ`.

* `Phi`      : smooth, `1` on `(-∞,1]`, `0` on `[2,∞)`, values in `[0,1]`.
* `PhiTilde` : `1 - Phi (1/x)`, smooth **only on `(0,∞)`** — see `PhiTilde_zero`: it is
               discontinuous at `0`, because Lean's `x⁻¹` is `0` at `0`.  Every use must be
               restricted to `0 < x`.
* `sigma ε`  : `1` on `[1,2]`, `0` off `[1-ε, 2+ε]`, values in `[0,1]`.

The paper asks for `Φ = 1` for `x < 1/2` and `0` for `x > 2`; `Phi` is stronger at the left end.
-/

namespace D4Test

/-- Smoothed indicator of `(-∞,1)`: `1` for `x ≤ 1`, `0` for `2 ≤ x`, smoothly in between. -/
noncomputable def Phi (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

lemma contDiff_Phi : ContDiff ℝ ∞ Phi := by
  unfold Phi
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := Real.smoothTransition.nonneg _
lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := Real.smoothTransition.le_one _
lemma Phi_eq_one {x : ℝ} (h : x ≤ 1) : Phi x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma Phi_eq_zero {x : ℝ} (h : 2 ≤ x) : Phi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma Phi_zero : Phi 0 = 1 := Phi_eq_one (by norm_num)

/-- The paper's `Φ̃(x) = 1 - Φ(1/x)`. -/
noncomputable def PhiTilde (x : ℝ) : ℝ := 1 - Phi x⁻¹

lemma contDiffOn_PhiTilde_compl : ContDiffOn ℝ ∞ PhiTilde {0}ᶜ := by
  unfold PhiTilde
  exact ContDiffOn.sub contDiff_const.contDiffOn
    (contDiff_Phi.comp_contDiffOn (contDiffOn_inv (𝕜 := ℝ) (n := ∞)))

lemma contDiffOn_PhiTilde : ContDiffOn ℝ ∞ PhiTilde (Set.Ioi 0) :=
  contDiffOn_PhiTilde_compl.mono (fun _ hx => ne_of_gt hx)

lemma PhiTilde_nonneg (x : ℝ) : 0 ≤ PhiTilde x := by
  unfold PhiTilde; have := Phi_le_one x⁻¹; linarith
lemma PhiTilde_le_one (x : ℝ) : PhiTilde x ≤ 1 := by
  unfold PhiTilde; have := Phi_nonneg x⁻¹; linarith
lemma PhiTilde_eq_one {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) : PhiTilde x = 1 := by
  have h2 : (2 : ℝ) ≤ x⁻¹ := by
    have := (inv_le_inv₀ (show (0 : ℝ) < 1 / 2 by norm_num) h0).mpr h
    simpa using this
  unfold PhiTilde; rw [Phi_eq_zero h2]; ring
lemma PhiTilde_eq_zero {x : ℝ} (h : 2 ≤ x) : PhiTilde x = 0 := by
  have h1 : x⁻¹ ≤ 1 := by
    have hpos : (0 : ℝ) < x := by linarith
    have := (inv_le_inv₀ hpos (show (0 : ℝ) < 1 by norm_num)).mpr (by linarith)
    simpa using this
  unfold PhiTilde; rw [Phi_eq_one h1]; ring
/-- `PhiTilde` is discontinuous at `0`: Lean's `0⁻¹ = 0`, so `PhiTilde 0 = 0` although
`PhiTilde x → 1` as `x → 0⁺`.  This is why the smoothness lemma is stated on `Ioi 0`. -/
lemma PhiTilde_zero : PhiTilde 0 = 0 := by
  unfold PhiTilde; rw [inv_zero, Phi_zero]; ring

/-- The bump of Proposition 11: `1` on `[1,2]`, `0` off `[1-ε, 2+ε]`. -/
noncomputable def sigma (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (1 - ε)) / ε) * Real.smoothTransition (((2 + ε) - t) / ε)

lemma contDiff_sigma (ε : ℝ) : ContDiff ℝ ∞ (sigma ε) := by
  unfold sigma
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

lemma sigma_nonneg (ε t : ℝ) : 0 ≤ sigma ε t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma sigma_le_one (ε t : ℝ) : sigma ε t ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((t - (1 - ε)) / ε)
  have h2 := Real.smoothTransition.le_one (((2 + ε) - t) / ε)
  have h3 := Real.smoothTransition.nonneg (((2 + ε) - t) / ε)
  calc sigma ε t ≤ 1 * 1 := mul_le_mul h1 h2 h3 (by norm_num)
    _ = 1 := by ring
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

/-! ### Axiom certificate -/
#print axioms D4Test.contDiff_Phi
#print axioms D4Test.contDiffOn_PhiTilde
#print axioms D4Test.PhiTilde_eq_one
#print axioms D4Test.contDiff_sigma
#print axioms D4Test.sigma_eq_one

end D4Test
