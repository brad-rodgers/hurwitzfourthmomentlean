import Assumed
import CollarSide
import P11MeanValue

/-!
# Lemma 4 from one-step freezing: the `t`-dependence reduced to a single inequality

`Assumed.Lemma4` (corrected form) is

`∫_{aT}^{bT} ‖∑_{n ≤ N} f n t · n^{-it}‖² ≤ K ((b-a)T + N) ∑ Amp n²`

for `‖f n t‖ ≤ Amp n` and `t ‖(f n)'(t)‖ ≤ Amp n` on the window.

This file proves that, for **every** `N`, the corrected Lemma 4 on windows with `b ≤ 2a` follows
from two inputs:

* `D4.meanSq_const_coeff` (already proved in the tree from `Lemma3`, no restriction on `N`), and
* `D4.FreezeResidual`: the *one-step freezing inequality*, i.e. the same estimate for the
  difference polynomial `∑ (f n t - f n (aT)) n^{-it}`.

`FreezeResidual` is not Hilbert's inequality and needs no sharp constant.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-- `χ n t = n^{-it}` for `n ≥ 1`, as a function of `t`. -/
def chiT (n : ℕ) (t : ℝ) : ℂ := (n : ℂ) ^ (-(t : ℂ) * Complex.I)

lemma continuous_chiT {n : ℕ} (hn : 1 ≤ n) : Continuous (chiT n) := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : ((n : ℕ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  have hfun : chiT n = fun t : ℝ =>
      Complex.exp (-(Complex.I * ((Real.log (n : ℝ)) : ℂ)) * (t : ℂ)) := by
    funext t
    simp only [chiT]
    rw [Complex.cpow_def_of_ne_zero hn0]
    rw [Complex.ofReal_log (le_of_lt hpos)]
    congr 1
    push_cast
    ring
  rw [hfun]
  fun_prop

/-- **The one-step freezing inequality.** -/
def FreezeResidual : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 0 < a → a < b → b ≤ 2 * a → ∀ (T : ℝ), 0 < T →
    ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
    ∀ (f : ℕ → ℝ → ℂ),
      (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
      (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
      (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
      (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
      (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
      (∫ t in a * T..b * T,
          ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n (a * T)) * chiT n t‖ ^ 2)
        ≤ K * ((b - a) * T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2

/-- **Lemma 4 (corrected) on windows with `b ≤ 2 a`, every `N`, from the freezing residual.** -/
theorem lemma4_corrected_of_freeze (hL3 : Lemma3) (hF : FreezeResidual) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 1 ≤ a → a < b → b ≤ 2 * a → ∀ (T : ℝ), 0 < T →
      ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
        (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, f n t * chiT n t‖ ^ 2)
          ≤ K * ((b - a) * T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
  classical
  obtain ⟨Kc, hKcpos, hmean⟩ := meanSq_const_coeff hL3
  obtain ⟨Kf, hKfpos, hfreeze⟩ := hF
  refine ⟨2 * Kc + 2 * Kf, by positivity, ?_⟩
  intro a b ha1 hab hb2 T hT N Amp hAmp f hcont hC1 h0diff h1 h2
  have ha : (0 : ℝ) < a := lt_of_lt_of_le one_pos ha1
  have habT : a * T < b * T := by nlinarith
  have hleT : a * T ≤ b * T := habT.le
  set W : ℝ := (b - a) * T with hWdef
  have hWpos : 0 < W := by rw [hWdef]; nlinarith
  have hWne : W ≠ 0 := hWpos.ne'
  set D : ℝ := ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 with hDdef
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
      rw [Finset.Icc_eq_empty_iff]; omega
    have hD0 : D = 0 := by rw [hDdef]; simp
    have hz : (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 0, f n t * chiT n t‖ ^ 2) = 0 := by
      simp
    rw [hz, hD0, mul_zero]
  set P : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, f n (a * T) * chiT n t with hPdef
  set E : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, (f n t - f n (a * T)) * chiT n t with hEdef
  set F : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, f n t * chiT n t with hFdef
  have hFE : ∀ t : ℝ, F t = P t + E t := by
    intro t
    simp only [hPdef, hEdef, hFdef]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hpt : ∀ t : ℝ, ‖F t‖ ^ 2 ≤ 2 * ‖P t‖ ^ 2 + 2 * ‖E t‖ ^ 2 := by
    intro t
    rw [hFE t]
    nlinarith [norm_add_le (P t) (E t), norm_nonneg (P t), norm_nonneg (E t),
      norm_nonneg (P t + E t), sq_nonneg (‖P t‖ - ‖E t‖)]
  have hPcont : Continuous P := by
    refine continuous_finset_sum _ fun n hn =>
      continuous_const.mul (continuous_chiT (Finset.mem_Icc.1 hn).1)
  have hEcont : Continuous E := by
    refine continuous_finset_sum _ fun n hn => ?_
    exact (hcont n hn).sub continuous_const |>.mul (continuous_chiT (Finset.mem_Icc.1 hn).1)
  have hFcont : Continuous F := by
    refine continuous_finset_sum _ fun n hn => ?_
    exact (hcont n hn).mul (continuous_chiT (Finset.mem_Icc.1 hn).1)
  have hPI : IntervalIntegrable (fun t => ‖P t‖ ^ 2) volume (a * T) (b * T) :=
    (hPcont.norm.pow 2).intervalIntegrable (a * T) (b * T)
  have hEI : IntervalIntegrable (fun t => ‖E t‖ ^ 2) volume (a * T) (b * T) :=
    (hEcont.norm.pow 2).intervalIntegrable (a * T) (b * T)
  have hFI : IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume (a * T) (b * T) :=
    (hFcont.norm.pow 2).intervalIntegrable (a * T) (b * T)
  have hstep1 : (∫ t in a * T..b * T, ‖F t‖ ^ 2)
      ≤ ∫ t in a * T..b * T, (2 * ‖P t‖ ^ 2 + 2 * ‖E t‖ ^ 2) :=
    intervalIntegral.integral_mono_on hleT hFI
      ((hPI.const_mul 2).add (hEI.const_mul 2)) (fun t _ => hpt t)
  have hstep2 : (∫ t in a * T..b * T, (2 * ‖P t‖ ^ 2 + 2 * ‖E t‖ ^ 2))
      = 2 * (∫ t in a * T..b * T, ‖P t‖ ^ 2) + 2 * (∫ t in a * T..b * T, ‖E t‖ ^ 2) := by
    rw [intervalIntegral.integral_add (hPI.const_mul 2) (hEI.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have haW : 0 < a * T / W := div_pos (by positivity) hWpos
  have habW : a * T / W < b * T / W := div_lt_div_of_pos_right habT hWpos
  have hwinW : b * T / W - a * T / W = 1 := by
    field_simp
    rw [hWdef]; ring
  have hPbound : (∫ t in a * T..b * T, ‖P t‖ ^ 2) ≤ Kc * (W + N) * D := by
    have hres := hmean N (fun n => f n (a * T)) (a * T / W) (b * T / W) W
      haW habW (le_of_eq hwinW) hN hWpos
    have he1 : a * T / W * W = a * T := by field_simp
    have he2 : b * T / W * W = b * T := by field_simp
    have hcongr : (∫ t in a * T..b * T, ‖P t‖ ^ 2)
        = ∫ t in a * T / W * W..b * T / W * W,
            ‖∑ n ∈ Finset.Icc 1 N, f n (a * T) * ((n : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
      rw [he1, he2]
      simp only [hPdef, chiT]
    rw [hcongr]
    have hle : ∑ n ∈ Finset.Icc 1 N, ‖f n (a * T)‖ ^ 2 ≤ D := by
      rw [hDdef]
      refine Finset.sum_le_sum fun n hn => ?_
      have hb := h1 n hn (a * T) ⟨le_rfl, hleT⟩
      nlinarith [norm_nonneg (f n (a * T)), hAmp n hn]
    refine hres.trans ?_
    have h0 : (0 : ℝ) ≤ Kc * (W + N) := by
      have hWN : (0 : ℝ) ≤ W + N := by positivity
      exact mul_nonneg hKcpos.le hWN
    exact mul_le_mul_of_nonneg_left hle h0
  have hEbound : (∫ t in a * T..b * T, ‖E t‖ ^ 2) ≤ Kf * (W + N) * D := by
    have hres := hfreeze a b ha hab hb2 T hT N Amp hAmp f hcont hC1 h0diff h1 h2
    simp only [hEdef, chiT, hDdef, hWdef] at hres ⊢
    exact hres
  have hfin : (∫ t in a * T..b * T, ‖F t‖ ^ 2)
      ≤ (2 * Kc + 2 * Kf) * (W + N) * D := by
    have hA : 2 * (∫ t in a * T..b * T, ‖P t‖ ^ 2) ≤ 2 * (Kc * (W + N) * D) := by
      have h2 : (0:ℝ) ≤ 2 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hPbound h2]
    have hB : 2 * (∫ t in a * T..b * T, ‖E t‖ ^ 2) ≤ 2 * (Kf * (W + N) * D) := by
      have h2 : (0:ℝ) ≤ 2 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hEbound h2]
    calc (∫ t in a * T..b * T, ‖F t‖ ^ 2)
        ≤ 2 * (∫ t in a * T..b * T, ‖P t‖ ^ 2) + 2 * (∫ t in a * T..b * T, ‖E t‖ ^ 2) := by
          rw [← hstep2]; exact hstep1
      _ ≤ 2 * (Kc * (W + N) * D) + 2 * (Kf * (W + N) * D) := by linarith
      _ = (2 * Kc + 2 * Kf) * (W + N) * D := by ring
  have hgoal : (∫ t in a * T..b * T, ‖F t‖ ^ 2)
      = ∫ t in a * T..b * T,
          ‖∑ n ∈ Finset.Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
    simp only [hFdef, chiT]
  rw [hgoal]
  rw [show (∫ t in a * T..b * T,
        ‖∑ n ∈ Finset.Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
      = ∫ t in a * T..b * T, ‖F t‖ ^ 2 from hgoal.symm]
  refine hfin.trans (le_of_eq ?_)
  rw [hWdef, hDdef]

/-- The pinned `T + N` shape on windows of relative length `≤ 1` with `b ≤ 2a`: the form
`CutoffCompare.cc_lemma4_apply` consumes (there `a = 1`, `b = 2`). -/
theorem lemma4_TN_of_freeze (hL3 : Lemma3) (hF : FreezeResidual) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 1 ≤ a → a < b → b ≤ 2 * a → b - a ≤ 1 →
      ∀ (T : ℝ), 0 < T →
      ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
        (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, f n t * chiT n t‖ ^ 2)
          ≤ K * (T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
  obtain ⟨K, hK, h⟩ := lemma4_corrected_of_freeze hL3 hF
  refine ⟨K, hK, ?_⟩
  intro a b ha1 hab hb2 hwin T hT N Amp hAmp f hcont hC1 h0diff h1 h2
  have hmain := h a b ha1 hab hb2 T hT N Amp hAmp f hcont hC1 h0diff h1 h2
  have hWle : (b - a) * T ≤ T := by nlinarith
  have hDnn : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  refine hmain.trans ?_
  have hWN : (b - a) * T + (N : ℝ) ≤ T + (N : ℝ) := by linarith
  have h0 : (0 : ℝ) ≤ K := hK.le
  have hmono : K * ((b - a) * T + (N:ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2
      ≤ K * (T + (N:ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hDnn
    exact mul_le_mul_of_nonneg_left hWN h0
  simpa [chiT] using hmono

end D4

#print axioms D4.lemma4_corrected_of_freeze
#print axioms D4.lemma4_TN_of_freeze
