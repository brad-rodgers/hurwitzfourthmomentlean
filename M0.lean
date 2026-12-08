import Mathlib
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff

noncomputable section

/-!
# M0 — Theorem 1 from Propositions 9, 10, 11 and Corollary 6

This file does no analysis.  It fixes the objects, states the three propositions and the
approximate functional equation **as hypotheses**, and derives `theorem1_statement` from them.
Its purpose is to decide the assembly before any of the analysis is written: if this compiles,
then Propositions 9/10/11 plus Corollary 6 are sufficient, and each can then be attacked in
isolation.

The only place where the paper's prose hides real content is the choice of `δ`: here it is
fixed once, `δ T = (log T)^{-1/4}`, and every side condition is discharged explicitly.
-/

namespace D4

/-! ## 1. The objects -/

/-- `n⋆ = n + α`.  The paper sums over `n ≥ 0`; `N`-indexed sums below start at `0`. -/
def nstar (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) + α

lemma nstar_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < nstar α n := by
  unfold nstar; positivity

/-- The smoothed indicator `Φ`: `1` for `x ≤ 1`, `0` for `2 ≤ x`, smooth in between.
(The paper asks only for `1` below `1/2` and `0` above `2`; this is stronger at the left end.) -/
def Phi (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := Real.smoothTransition.nonneg _
lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := Real.smoothTransition.le_one _
lemma Phi_eq_zero {x : ℝ} (h : 2 ≤ x) : Phi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma contDiff_Phi : ContDiff ℝ ∞ Phi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The long Dirichlet polynomial `∑_{n₁,n₂≥0} (n₁⋆n₂⋆)^{-s} Φ(n₁⋆n₂⋆/X)` at `s = 1/2 + it`.

The truncation loses nothing: `Φ` vanishes once its argument reaches `2`, and `n⋆ ≥ α > 0`, so any
pair with `n₁ > 2X/α` has `n₁⋆n₂⋆ > 2X` and contributes `0`. -/
def DP (α X t : ℝ) : ℂ :=
  ∑ n₁ ∈ Finset.range (⌊2 * X / α⌋₊ + 1), ∑ n₂ ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
    ((nstar α n₁ * nstar α n₂ : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) *
      (Phi (nstar α n₁ * nstar α n₂ / X) : ℂ)

/-- The parameter `δ(T) = (log T)^{-1/4}`.  It satisfies, for large `T`,
`δ → 0`, `δ ≥ (log T)^{-1/2}` and `δ ≥ (log T)^{-10}`; see §5. -/
def delta (T : ℝ) : ℝ := (Real.log T) ^ (-(1 / 4 : ℝ))

/-- The short cutoff `N = δT`. -/
def cutN (T : ℝ) : ℝ := delta T * T

/-- The long cutoff `X = 10T²` (the paper's `X = 10T²`). -/
def cutX (T : ℝ) : ℝ := 10 * T ^ 2

/-- The paper's `A`, eq. (10). -/
def A (α T t : ℝ) : ℂ := DP α (cutN T) t

/-- The paper's `B`, eq. (11) — the difference of the two cutoffs.  Thus `A + B` is `DP` at `X`. -/
def B (α T t : ℝ) : ℂ := DP α (cutX T) t - DP α (cutN T) t

/-- The cross term `A · conj B`. -/
def AB (α T t : ℝ) : ℂ := A α T t * (starRingEnd ℂ) (B α T t)

/-- `ζ(1/2+it, α)²`. -/
def Zsq (α t : ℝ) : ℂ := hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2

/-- The approximate-functional-equation error `ζ² − (A + B)`. -/
def err (α T t : ℝ) : ℂ := Zsq α t - DP α (cutX T) t

lemma A_add_B (α T t : ℝ) : A α T t + B α T t = DP α (cutX T) t := by
  unfold A B; ring

/-! ## 2. Continuity (needed only to make the integrals well behaved) -/

lemma continuous_cpow_of_pos (z : ℝ) (hz : 0 < z) :
    Continuous fun t : ℝ => (z : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) := by
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz
  simp only [Complex.cpow_def_of_ne_zero hz0]
  exact Complex.continuous_exp.comp (by fun_prop)

lemma continuous_DP {α : ℝ} (hα : 0 < α) (X : ℝ) : Continuous fun t : ℝ => DP α X t := by
  unfold DP
  refine continuous_finset_sum _ fun n₁ _ => continuous_finset_sum _ fun n₂ _ => ?_
  exact (continuous_cpow_of_pos _ (mul_pos (nstar_pos hα n₁) (nstar_pos hα n₂))).mul
    continuous_const

lemma continuous_Zsq (α : ℝ) : Continuous fun t : ℝ => Zsq α t := by
  rw [continuous_iff_continuousAt]
  intro t
  show ContinuousAt (fun t : ℝ => hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2) t
  have harg : ContinuousAt (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t := by fun_prop
  have hne : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have h2 := congrArg Complex.re h
    simp at h2
  have hfun : ContinuousAt (fun s : ℂ => hurwitzZeta (α : UnitAddCircle) s ^ 2)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    ((differentiableAt_hurwitzZeta (α : UnitAddCircle) hne).continuousAt).pow 2
  exact hfun.comp (f := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) harg


/-! ## 3. Two elementary real inequalities

These are the only two facts the assembly uses about the error term: `‖ζ²‖` and `‖A+B‖` differ by
`‖err‖`, and `2uv` is dominated by `u²/T + T v²`. -/

/-- If `‖a‖` is within `v` of `u`, then `a²` is within `2uv + v²` of `u²`. -/
lemma abs_sq_sub_sq_le {a u v : ℝ} (hu : 0 ≤ u) (h : |a - u| ≤ v) :
    |a ^ 2 - u ^ 2| ≤ 2 * u * v + v ^ 2 := by
  have hv : 0 ≤ v := le_trans (abs_nonneg _) h
  have h2 : |a + u| ≤ v + 2 * u := by
    calc |a + u| = |(a - u) + 2 * u| := by ring_nf
      _ ≤ |a - u| + |2 * u| := abs_add_le _ _
      _ = |a - u| + 2 * u := by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * u)]
      _ ≤ v + 2 * u := by linarith
  calc |a ^ 2 - u ^ 2| = |a - u| * |a + u| := by
        rw [show a ^ 2 - u ^ 2 = (a - u) * (a + u) by ring, abs_mul]
    _ ≤ v * (v + 2 * u) := mul_le_mul h h2 (abs_nonneg _) hv
    _ = 2 * u * v + v ^ 2 := by ring

/-- `2uv ≤ u²/T + T v²` for `T > 0` — the arithmetic–geometric mean inequality with the
scaling chosen so that the `u²` piece is divided by `T`. -/
lemma two_mul_le {u v T : ℝ} (hT : 0 < T) : 2 * u * v ≤ u ^ 2 / T + T * v ^ 2 := by
  have h : 0 ≤ (u / T - v) ^ 2 * T := by positivity
  have hT' : T ≠ 0 := ne_of_gt hT
  have expand : (u / T - v) ^ 2 * T = u ^ 2 / T - 2 * u * v + T * v ^ 2 := by
    field_simp
    ring
  linarith [h, expand]

/-! ## 4. The real-valued integral quantities -/

/-- `∫_T^{2T} ‖ζ(1/2+it,α)‖⁴ dt` (written as `‖ζ²‖²`). -/
def IZ (α T : ℝ) : ℝ := ∫ t in T..(2 * T), ‖Zsq α t‖ ^ 2

/-- `∫_T^{2T} ‖A‖²`. -/
def IA (α T : ℝ) : ℝ := ∫ t in T..(2 * T), ‖A α T t‖ ^ 2

/-- `∫_T^{2T} ‖B‖²`. -/
def IB (α T : ℝ) : ℝ := ∫ t in T..(2 * T), ‖B α T t‖ ^ 2

/-- `∫_T^{2T} ‖A+B‖²`. -/
def IAB2 (α T : ℝ) : ℝ := ∫ t in T..(2 * T), ‖A α T t + B α T t‖ ^ 2

/-- `∫_T^{2T} Re(A · conj B)`. -/
def IC (α T : ℝ) : ℝ := ∫ t in T..(2 * T), (AB α T t).re

/-- `∫_T^{2T} ‖err‖²`. -/
def IE (α T : ℝ) : ℝ := ∫ t in T..(2 * T), ‖err α T t‖ ^ 2

lemma continuous_A {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => A α T t :=
  continuous_DP hα _

lemma continuous_B {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => B α T t :=
  (continuous_DP hα (cutX T)).sub (continuous_DP hα (cutN T))

lemma continuous_err {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => err α T t :=
  (continuous_Zsq α).sub (continuous_DP hα (cutX T))

lemma continuous_AB {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => AB α T t :=
  (continuous_A hα T).mul (continuous_star.comp (continuous_B hα T))


lemma norm_Zsq (α t : ℝ) :
    ‖Zsq α t‖ = ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
  unfold Zsq
  rw [norm_pow]

lemma IZ_eq (α T : ℝ) :
    IZ α T = ∫ t in T..(2 * T),
      ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 4 := by
  unfold IZ
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [norm_Zsq]
  ring

/-! ## 5. The exact expansion of `‖A+B‖²` -/

lemma IAB2_eq {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IAB2 α T = IA α T + IB α T + 2 * IC α T := by
  have hpt : ∀ t : ℝ, ‖A α T t + B α T t‖ ^ 2
      = ‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2 + 2 * (AB α T t).re := by
    intro t
    have h := Complex.normSq_add (A α T t) (B α T t)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    unfold AB
    exact h
  have h1 : IntervalIntegrable (fun t : ℝ => ‖A α T t‖ ^ 2) volume T (2 * T) :=
    ((continuous_A hα T).norm.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => ‖B α T t‖ ^ 2) volume T (2 * T) :=
    ((continuous_B hα T).norm.pow 2).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ => 2 * (AB α T t).re) volume T (2 * T) :=
    (continuous_const.mul (Complex.continuous_re.comp (continuous_AB hα T))).intervalIntegrable _ _
  simp only [IAB2, IA, IB, IC, hpt]
  rw [integral_add (h1.add h2) h3, integral_add h1 h2, intervalIntegral.integral_const_mul]

/-! ## 6. The error term, integrated -/

lemma abs_IZ_integrand_le {α T t : ℝ} :
    |‖Zsq α t‖ ^ 2 - ‖A α T t + B α T t‖ ^ 2|
      ≤ 2 * ‖A α T t + B α T t‖ * ‖err α T t‖ + ‖err α T t‖ ^ 2 := by
  have hu : (0 : ℝ) ≤ ‖A α T t + B α T t‖ := norm_nonneg _
  have hab : |‖Zsq α t‖ - ‖A α T t + B α T t‖| ≤ ‖err α T t‖ := by
    have h : err α T t = Zsq α t - (A α T t + B α T t) := by
      unfold err; rw [A_add_B]
    rw [h]
    exact abs_norm_sub_norm_le _ _
  exact abs_sq_sub_sq_le hu hab

/-- The integrated version: `IZ` and `IAB2` differ by at most `T⁻¹ IAB2 + (T+1) IE`. -/
lemma abs_IZ_sub_IAB2 {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 < T) :
    |IZ α T - IAB2 α T| ≤ T⁻¹ * IAB2 α T + (T + 1) * IE α T := by
  have hZ : IntervalIntegrable (fun t : ℝ => ‖Zsq α t‖ ^ 2) volume T (2 * T) :=
    ((continuous_Zsq α).norm.pow 2).intervalIntegrable _ _
  have hAB : IntervalIntegrable (fun t : ℝ => ‖A α T t + B α T t‖ ^ 2) volume T (2 * T) :=
    (((continuous_A hα T).add (continuous_B hα T)).norm.pow 2).intervalIntegrable _ _
  have hE : IntervalIntegrable (fun t : ℝ => ‖err α T t‖ ^ 2) volume T (2 * T) :=
    ((continuous_err hα T).norm.pow 2).intervalIntegrable _ _
  have habsint : IntervalIntegrable
      (fun t : ℝ => |‖Zsq α t‖ ^ 2 - ‖A α T t + B α T t‖ ^ 2|) volume T (2 * T) :=
    (hZ.sub hAB).abs
  have hRHS : IntervalIntegrable
      (fun t : ℝ => T⁻¹ * ‖A α T t + B α T t‖ ^ 2 + T * ‖err α T t‖ ^ 2
        + ‖err α T t‖ ^ 2) volume T (2 * T) :=
    ((hAB.const_mul T⁻¹).add (hE.const_mul T)).add hE
  have hTle : T ≤ 2 * T := by linarith
  have hle : ∀ t ∈ Set.Icc T (2 * T),
      |‖Zsq α t‖ ^ 2 - ‖A α T t + B α T t‖ ^ 2|
        ≤ T⁻¹ * ‖A α T t + B α T t‖ ^ 2 + T * ‖err α T t‖ ^ 2 + ‖err α T t‖ ^ 2 := by
    intro t _
    have h1 := abs_IZ_integrand_le (α := α) (T := T) (t := t)
    have h2 := two_mul_le (u := ‖A α T t + B α T t‖) (v := ‖err α T t‖) hT
    rw [div_eq_inv_mul] at h2
    linarith
  calc |IZ α T - IAB2 α T|
      = |∫ t in T..(2 * T), (‖Zsq α t‖ ^ 2 - ‖A α T t + B α T t‖ ^ 2)| := by
        simp only [IZ, IAB2, integral_sub hZ hAB]
    _ ≤ ∫ t in T..(2 * T), |‖Zsq α t‖ ^ 2 - ‖A α T t + B α T t‖ ^ 2| :=
        abs_integral_le_integral_abs hTle
    _ ≤ ∫ t in T..(2 * T), (T⁻¹ * ‖A α T t + B α T t‖ ^ 2 + T * ‖err α T t‖ ^ 2
          + ‖err α T t‖ ^ 2) := integral_mono_on hTle habsint hRHS hle
    _ = T⁻¹ * IAB2 α T + (T + 1) * IE α T := by
        rw [integral_add ((hAB.const_mul T⁻¹).add (hE.const_mul T)) hE,
          integral_add (hAB.const_mul T⁻¹) (hE.const_mul T),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        simp only [IAB2, IE]
        ring

/-- If `‖err‖ ≤ C T^{-1/2}` on `[T,2T]` then `IE ≤ C²`. -/
lemma IE_le {α : ℝ} (hα : 0 < α) {T C : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Set.Icc T (2 * T), ‖err α T t‖ ≤ C * T ^ (-(1 / 2) : ℝ)) :
    IE α T ≤ C ^ 2 := by
  have hsq : ((T : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = T⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hT)]
    have h2 : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [h2, Real.rpow_neg_one]
  have hpt : ∀ t ∈ Set.Icc T (2 * T), ‖err α T t‖ ^ 2 ≤ C ^ 2 * T⁻¹ := by
    intro t ht
    have h1 := h t ht
    have h0 : (0 : ℝ) ≤ C * T ^ (-(1 / 2) : ℝ) := le_trans (norm_nonneg _) h1
    have h2 : ‖err α T t‖ ^ 2 ≤ (C * T ^ (-(1 / 2) : ℝ)) ^ 2 := by
      have := norm_nonneg (err α T t); nlinarith
    rw [mul_pow, hsq] at h2
    exact h2
  have hint : IntervalIntegrable (fun _ : ℝ => C ^ 2 * T⁻¹) volume T (2 * T) :=
    continuous_const.intervalIntegrable _ _
  have hE : IntervalIntegrable (fun t : ℝ => ‖err α T t‖ ^ 2) volume T (2 * T) :=
    ((continuous_err hα T).norm.pow 2).intervalIntegrable _ _
  calc IE α T = ∫ t in T..(2 * T), ‖err α T t‖ ^ 2 := rfl
    _ ≤ ∫ t in T..(2 * T), C ^ 2 * T⁻¹ := integral_mono_on (by linarith) hE hint hpt
    _ = C ^ 2 := by
        rw [intervalIntegral.integral_const]
        have hTne : T ≠ 0 := ne_of_gt hT
        simp only [smul_eq_mul]
        field_simp
        ring


/-! ## 7. Propositions 9, 10, 11 and Corollary 6, stated for the objects above -/

/-- Proposition 9 of the paper, with `δ` fixed to `delta` and `[a,b] = [1,2]`. -/
def Prop9 (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(1 / T) * IA α T - (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2

/-- Proposition 10 of the paper, same conventions. -/
def Prop10 (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(1 / T) * IB α T - (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2

/-- Proposition 11 of the paper.  The paper states `|(1/T)∫ A B| = o((log T)²)` and proves it by
bounding absolute values; the assembly needs exactly `|(1/T)∫ Re(A conj B)| = o((log T)²)`, which
is weaker, so this is not an extra assumption. -/
def Prop11 (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(1 / T) * IC α T| ≤ ε * (Real.log T) ^ 2

/-- Corollary 6 of the paper on the critical line, with the window
`(t/2π)²/2 < X < 25t²` (the paper's `h` fixed at `1/(100π²)`). -/
def Cor6 (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ X : ℝ,
    2 * (t / (2 * Real.pi)) ^ 2 < X → X ≤ 25 * t ^ 2 →
      ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2 - DP α X t‖
        ≤ C * t ^ (-1 + ε)

/-! ## 8. The final numerical step -/

/-- If `IZ` is within `T⁻¹ IAB2 + (T+1) IE` of `IAB2`, `IE ≤ C²`, and `IAB2 = IA + IB + 2IC` with
`IA`, `IB` within `η L` of `L` and `|IC| ≤ η L`, then `IZ` is within `ε L` of `2 L` — provided
`20 ≤ εT`, `16η ≤ ε` and `4C²(T+1) ≤ εL`.  Here `L` is `T (log T)²`, the true size of `IZ`. -/
lemma final_bound {L IA IB IC IAB2 IZ IE C η T ε : ℝ}
    (hL : 0 < L) (hT : 0 < T) (_hη : 0 ≤ η) (hε : 0 < ε)
    (hIA : |IA - L| ≤ η * L) (hIB : |IB - L| ≤ η * L) (hIC : |IC| ≤ η * L)
    (hIAB2 : IAB2 = IA + IB + 2 * IC)
    (habs : |IZ - IAB2| ≤ T⁻¹ * IAB2 + (T + 1) * IE)
    (hIE : IE ≤ C ^ 2)
    (hη34 : η ≤ 3 / 4) (hT2 : 20 ≤ ε * T) (hT3 : 16 * η ≤ ε)
    (hT4 : 4 * C ^ 2 * (T + 1) ≤ ε * L) :
    |IZ - 2 * L| ≤ ε * L := by
  have hIAB2le : IAB2 ≤ (2 + 4 * η) * L := by
    have h1 : IA ≤ (1 + η) * L := by have := (abs_le.1 hIA).2; nlinarith
    have h2 : IB ≤ (1 + η) * L := by have := (abs_le.1 hIB).2; nlinarith
    have h3 : IC ≤ η * L := by have := (abs_le.1 hIC).2; nlinarith
    rw [hIAB2]; nlinarith
  have hdiff : |IAB2 - 2 * L| ≤ 4 * η * L := by
    have hsub : IAB2 - 2 * L = (IA - L) + (IB - L) + 2 * IC := by rw [hIAB2]; ring
    rw [hsub]
    have h2 : |2 * IC| = 2 * |IC| := by rw [abs_mul]; norm_num
    calc |(IA - L) + (IB - L) + 2 * IC|
        ≤ |(IA - L) + (IB - L)| + |2 * IC| := abs_add_le _ _
      _ ≤ (|IA - L| + |IB - L|) + 2 * |IC| := by
          have h := abs_add_le (IA - L) (IB - L); linarith
      _ ≤ 4 * η * L := by nlinarith [abs_nonneg (IA - L), abs_nonneg (IB - L)]
  have hstep1 : T⁻¹ * IAB2 ≤ ε * L / 4 := by
    have h5 : IAB2 ≤ 5 * L := by nlinarith
    have h6 : T⁻¹ * IAB2 ≤ T⁻¹ * (5 * L) := by
      have : 0 < T⁻¹ := by positivity
      nlinarith
    have h7 : T⁻¹ * (5 * L) = 5 * L / T := by field_simp
    have h8 : 5 * L / T ≤ ε * L / 4 := by
      rw [div_le_iff₀ hT]
      nlinarith
    linarith
  have hstep2 : (T + 1) * IE ≤ ε * L / 4 := by
    have h0 : (0:ℝ) ≤ T + 1 := by linarith
    have h1 : (T + 1) * IE ≤ (T + 1) * C ^ 2 := by nlinarith
    nlinarith
  have hstep3 : 4 * η * L ≤ ε * L / 4 := by nlinarith
  have hpos : 0 < ε * L := mul_pos hε hL
  have h1 : |IZ - IAB2| ≤ ε * L / 2 := by linarith
  have h2 : |IAB2 - 2 * L| ≤ ε * L / 4 := by linarith
  calc |IZ - 2 * L| = |(IZ - IAB2) + (IAB2 - 2 * L)| := by ring_nf
    _ ≤ |IZ - IAB2| + |IAB2 - 2 * L| := abs_add_le _ _
    _ ≤ ε * L := by linarith

/-! ## 9. From the absolute bound to the limit -/

lemma tendsto_one_of_abs_bound {F : ℝ → ℝ}
    (hF : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop,
      |F T - 2 * (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2) :
    Filter.Tendsto (fun T : ℝ => F T / (2 * (Real.log T) ^ 2)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ T : ℝ in atTop, dist (F T / (2 * (Real.log T) ^ 2)) 1 < ε := by
    filter_upwards [hF (ε / 2) (by positivity), eventually_ge_atTop (2 : ℝ)] with T h1 h2
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    have hL : 0 < 2 * (Real.log T) ^ 2 := by positivity
    have hLne : (2 * (Real.log T) ^ 2) ≠ 0 := ne_of_gt hL
    rw [Real.dist_eq]
    have hid : F T / (2 * (Real.log T) ^ 2) - 1
        = (F T - 2 * (Real.log T) ^ 2) / (2 * (Real.log T) ^ 2) := by
      rw [eq_div_iff hLne, sub_mul, div_mul_cancel₀ _ hLne, one_mul]
    rw [hid, abs_div, abs_of_pos hL]
    have h3 : |F T - 2 * (Real.log T) ^ 2| / (2 * (Real.log T) ^ 2)
        ≤ (ε / 2) * (Real.log T) ^ 2 / (2 * (Real.log T) ^ 2) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hL)
    have h4 : (ε / 2) * (Real.log T) ^ 2 / (2 * (Real.log T) ^ 2) = ε / 4 := by
      rw [mul_div_mul_right _ _ (ne_of_gt (by positivity : (0:ℝ) < (Real.log T) ^ 2))]
      ring
    linarith
  exact eventually_atTop.1 hev

/-! ## 10. The assembly for `α ∈ (0,1)` -/

lemma main_case {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h9 : Prop9 α) (h10 : Prop10 α) (h11 : Prop11 α) (h6 : Cor6 α) :
    Filter.Tendsto (fun T : ℝ => ((1 / T) * ∫ t in T..(2 * T),
      ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 4)
        / (2 * (Real.log T) ^ 2)) Filter.atTop (nhds 1) := by
  have hkey : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop,
      |(1 / T) * IZ α T - 2 * (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2 := by
    intro ε hε
    set η : ℝ := min (ε / 16) (3 / 4) with hηdef
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    have hη16 : 16 * η ≤ ε := by
      have h := min_le_left (ε / 16) (3 / 4 : ℝ); rw [hηdef]; linarith
    have hη34 : η ≤ 3 / 4 := by
      have h := min_le_right (ε / 16) (3 / 4 : ℝ); rw [hηdef]; exact h
    obtain ⟨C, hCpos, hC⟩ := h6 (1 / 2) (by norm_num)
    have hlog2 : Filter.Tendsto (fun T : ℝ => (Real.log T) ^ 2) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
    filter_upwards [eventually_atTop.2 (h9 η hη), eventually_atTop.2 (h10 η hη),
      eventually_atTop.2 (h11 η hη), eventually_ge_atTop (2 : ℝ),
      eventually_ge_atTop (20 / ε), hlog2.eventually (eventually_ge_atTop (8 * C ^ 2 / ε))]
      with T h9T h10T h11T hT2 hT20 hlogT
    have hTpos : 0 < T := by linarith
    have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
    set L : ℝ := T * (Real.log T) ^ 2 with hLdef
    have hLpos : 0 < L := by rw [hLdef]; positivity
    have hIA : |IA α T - L| ≤ η * L := by
      have hid : IA α T - L = T * ((1 / T) * IA α T - (Real.log T) ^ 2) := by
        rw [hLdef]; field_simp
      rw [hid, abs_mul, abs_of_pos hTpos]
      calc T * |(1 / T) * IA α T - (Real.log T) ^ 2| ≤ T * (η * (Real.log T) ^ 2) :=
            mul_le_mul_of_nonneg_left h9T (le_of_lt hTpos)
        _ = η * L := by rw [hLdef]; ring
    have hIB : |IB α T - L| ≤ η * L := by
      have hid : IB α T - L = T * ((1 / T) * IB α T - (Real.log T) ^ 2) := by
        rw [hLdef]; field_simp
      rw [hid, abs_mul, abs_of_pos hTpos]
      calc T * |(1 / T) * IB α T - (Real.log T) ^ 2| ≤ T * (η * (Real.log T) ^ 2) :=
            mul_le_mul_of_nonneg_left h10T (le_of_lt hTpos)
        _ = η * L := by rw [hLdef]; ring
    have hIC : |IC α T| ≤ η * L := by
      have hid : IC α T = T * ((1 / T) * IC α T) := by field_simp
      rw [hid, abs_mul, abs_of_pos hTpos]
      calc T * |(1 / T) * IC α T| ≤ T * (η * (Real.log T) ^ 2) :=
            mul_le_mul_of_nonneg_left h11T (le_of_lt hTpos)
        _ = η * L := by rw [hLdef]; ring
    have hpt : ∀ t ∈ Set.Icc T (2 * T), ‖err α T t‖ ≤ C * T ^ (-(1 / 2) : ℝ) := by
      intro t ht
      have ht1 : T ≤ t := ht.1
      have ht2 : t ≤ 2 * T := ht.2
      have ht2' : (2 : ℝ) ≤ t := le_trans hT2 ht1
      have htpos : 0 < t := by linarith
      have hX1 : 2 * (t / (2 * Real.pi)) ^ 2 < cutX T := by
        rw [cutX]
        have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have htT : t ^ 2 ≤ 4 * T ^ 2 := by nlinarith
        have hden : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
        rw [show 2 * (t / (2 * Real.pi)) ^ 2 = t ^ 2 / (2 * Real.pi ^ 2) by
          field_simp]
        rw [div_lt_iff₀ hden]
        nlinarith
      have hX2 : cutX T ≤ 25 * t ^ 2 := by rw [cutX]; nlinarith
      have hb := hC t ht2' (cutX T) hX1 hX2
      have hexp : (-1 + (1 / 2) : ℝ) = -(1 / 2) := by norm_num
      rw [hexp] at hb
      have hmono : t ^ (-(1 / 2) : ℝ) ≤ T ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hTpos ht1 (by norm_num)
      have hCnn : 0 ≤ C := le_of_lt hCpos
      calc ‖err α T t‖ = ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2
            - DP α (cutX T) t‖ := rfl
        _ ≤ C * t ^ (-(1 / 2) : ℝ) := hb
        _ ≤ C * T ^ (-(1 / 2) : ℝ) := by nlinarith
    have hIE : IE α T ≤ C ^ 2 := IE_le hα0 hTpos hpt
    have habs := abs_IZ_sub_IAB2 hα0 hTpos
    have hIAB2 := IAB2_eq hα0 T
    have hT2' : 20 ≤ ε * T :=
      calc (20 : ℝ) = ε * (20 / ε) := by field_simp
        _ ≤ ε * T := mul_le_mul_of_nonneg_left hT20 (le_of_lt hε)
    have hT3 : 16 * η ≤ ε := hη16
    have hT4 : 4 * C ^ 2 * (T + 1) ≤ ε * L := by
      have h1 : 8 * C ^ 2 ≤ ε * (Real.log T) ^ 2 :=
        calc 8 * C ^ 2 = ε * (8 * C ^ 2 / ε) := by field_simp
          _ ≤ ε * (Real.log T) ^ 2 := mul_le_mul_of_nonneg_left hlogT (le_of_lt hε)
      have h2 : T + 1 ≤ 2 * T := by linarith
      rw [hLdef]
      nlinarith [hCpos, hTpos]
    have hfinal := final_bound hLpos hTpos (le_of_lt hη) hε hIA hIB hIC hIAB2 habs hIE hη34 hT2' hT3 hT4
    have hid : (1 / T) * IZ α T - 2 * (Real.log T) ^ 2
        = (1 / T) * (IZ α T - 2 * L) := by
      rw [hLdef]; field_simp
    rw [hid, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / T)]
    calc (1 / T) * |IZ α T - 2 * L| ≤ (1 / T) * (ε * L) :=
          mul_le_mul_of_nonneg_left hfinal (by positivity)
      _ = ε * (Real.log T) ^ 2 := by rw [hLdef]; field_simp
  have hF : ∀ T : ℝ, ∫ t in T..(2 * T),
      ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 4 = IZ α T := by
    intro T; rw [IZ_eq]
  simp only [hF]
  exact tendsto_one_of_abs_bound hkey

/-! ## 11. The pinned target, and the reduction to `α ∈ (0,1)`

`IrrExp` and `theorem1_statement` below are copied verbatim from `Statement.lean` (checked by
`diff` in the build script), because a standalone file cannot import it. -/

/-- Irrationality exponent (verbatim from `Statement.lean`). -/
def IrrExp (x : ℝ) (mu : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c * (q : ℝ) ^ (-mu) ≤ |x - (p : ℝ) / (q : ℝ)|

/-- **Theorem 1** of Heap–Rodgers–Sahay, `α` fixed in `(0,1)` (verbatim from `Statement.lean`). -/
def theorem1_statement : Prop :=
  ∀ (α : ℝ) (mu : ℝ), 0 < α → α < 1 → 2 ≤ mu → IrrExp α mu →
    Filter.Tendsto
      (fun T : ℝ => ((1 / T) * ∫ t in T..(2 * T), ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + t * Complex.I)‖ ^ 4)
        / (2 * (Real.log T) ^ 2))
      Filter.atTop (nhds 1)

/-- `α` and its fractional part have the same image in `UnitAddCircle`. -/
lemma fract_coe (α : ℝ) : ((α : UnitAddCircle)) = ((Int.fract α : ℝ) : UnitAddCircle) := by
  have hz : (((⌊α⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    have h1 : ((⌊α⌋ : ℤ) : ℝ) = (⌊α⌋ : ℤ) • (1 : ℝ) := by simp
    rw [h1, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  calc ((α : UnitAddCircle)) = (((α - (⌊α⌋ : ℤ)) + (⌊α⌋ : ℤ) : ℝ) : UnitAddCircle) := by
        rw [sub_add_cancel]
    _ = _ := by rw [AddCircle.coe_add, Int.self_sub_floor, hz, add_zero]

/-- The irrationality exponent is unchanged by passing to the fractional part. -/
lemma irrExp_fract {α mu : ℝ} (hirr : IrrExp α mu) : IrrExp (Int.fract α) mu := by
  obtain ⟨c, hc, hb⟩ := hirr
  refine ⟨c, hc, fun p q hq => ?_⟩
  have hk : ((p + ⌊α⌋ * (q : ℤ) : ℤ) : ℝ) = (p : ℝ) + (⌊α⌋ : ℝ) * (q : ℝ) := by push_cast; ring
  have h := hb (p + ⌊α⌋ * (q : ℤ)) q hq
  rw [hk] at h
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have heq : α - ((p : ℝ) + (⌊α⌋ : ℝ) * (q : ℝ)) / (q : ℝ)
      = Int.fract α - (p : ℝ) / (q : ℝ) := by
    rw [← Int.self_sub_floor α]
    field_simp
    ring
  rwa [heq] at h

/-- An irrational with finite irrationality exponent has nonzero fractional part. -/
lemma fract_pos {α mu : ℝ} (hirr : IrrExp α mu) : 0 < Int.fract α := by
  rcases lt_or_eq_of_le (Int.fract_nonneg α) with h | h
  · exact h
  · exfalso
    obtain ⟨c, hc, hb⟩ := hirr
    have hmem : α ∈ Set.range (Int.cast : ℤ → ℝ) := Int.fract_eq_zero_iff.1 h.symm
    obtain ⟨k, hk⟩ := hmem
    have h1 := hb k 1 (by norm_num)
    rw [hk] at h1
    simp at h1
    linarith

/-- A finite irrationality exponent forces irrationality (`α = p/q` would give `0 ≥ c q^{-μ}`). -/
lemma irrational_of_irrExp {α mu : ℝ} (hirr : IrrExp α mu) : Irrational α := by
  rintro ⟨q, hq⟩
  obtain ⟨c, hc, hb⟩ := hirr
  have hden : 1 ≤ q.den := q.den_pos
  have h := hb q.num q.den hden
  have hq' : ((q : ℚ) : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [← hq, hq'] at h
  have h0 : (0 : ℝ) < c * (q.den : ℝ) ^ (-mu) := by
    have : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hden
    positivity
  rw [sub_self, abs_zero] at h
  linarith

/-- **M0**: Theorem 1 follows from Propositions 9, 10, 11 and Corollary 6.

`Prop9`, `Prop10` and `Prop11` are required only for `α` with a *finite* irrationality exponent,
which is exactly the Diophantine input their proofs use (Lemma 7's and Lemma 8's `hexp`, supplied by
`IrrExp`); `hexp` is **not** derivable from `Irrational α` alone, so this restriction is necessary,
not cosmetic.  `Cor6` needs only irrationality.  `theorem1_statement` assumes `IrrExp α mu`, so
nothing is lost. -/
theorem theorem1_of_components
    (h9 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop9 α)
    (h10 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop10 α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α)
    (h6 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Cor6 α) :
    theorem1_statement := by
  intro α mu hα0 hα1 _hmu hirr
  have hirr' : Irrational α := irrational_of_irrExp hirr
  exact main_case hα0 hα1 (h9 α hα0 hα1 mu hirr) (h10 α hα0 hα1 mu hirr)
    (h11 α hα0 hα1 mu hirr) (h6 α hα0 hα1 hirr')

#print axioms D4.theorem1_of_components

end D4
