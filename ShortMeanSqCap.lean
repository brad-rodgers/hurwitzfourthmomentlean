import AsymBook
import CpowBridge
import Hs8D4

open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Target A, step (14): `Lemma3 → Lemma8Hyp → ShortMeanSq`

This file is the **composition** of the pieces, and it contains no new analysis: every analytic
input is an existing theorem of the tree.

* `DualPolShort_eq_shortForm` (`CpowBridge.lean`): `B″` is the Dirichlet polynomial
  `∑_{n ≤ ⌊δ_T T⌋₊} c(n)·n^{-1/2}Φ̃(n/δ_T T)·e^{it log n}` that `M1.meanSq_shortDirichlet` is
  stated for.
* `M1.meanSq_shortDirichlet (hL3)`: the mean square equals its diagonal up to the relative error
  `K·4N/T`.  **Note**: this needs `Lemma3`.  The hypothesis-free `D4.lemma2_short` is *not* usable
  here — its relative error `(2N/T)(2+2 log N)` is `≍ (log T)^{3/4} → ∞` at `N = ⌊δ_T T⌋`
  (`D4.lemma2_short_relFactor_unbounded`).
* `D4.four_mul_floor_cutN_le`: `4⌊δ_T T⌋ ≤ T` for `log T ≥ 256`.
* `D4.sum_Icc_floor_eq_smoothDiag`: the diagonal *is* `smoothDiag α (δ_T T)`.
* `D4.smoothDiag_cutN_abs_le_of_Lemma8Hyp`: `smoothDiag α (δ_T T) = (1+o(1))(log T)²`.
* `D4.tendsto_delta_zero`: the relative error `4Kδ_T → 0`, which absorbs it.

Signature: `Lemma3 → Lemma8Hyp α → ShortMeanSq α`.  No `Theorem5`, no `Lemma4`, no `IrrExp`,
no `Irrational α`, no `α`-hypotheses at all.
-/

namespace D4

/-- **`(1/T)∫_T^{2T}(f − c) = (1/T)∫_T^{2T} f − c`.**  Needed because the integrand of
`M1.meanSq_short'` / `M1.meanSq_shortDirichlet` is `‖poly‖² − diag` (the integral notation swallows
the `− diag`), while `ShortMeanSq` compares `(1/T)∫‖poly‖²` with the diagonal. -/
theorem div_integral_sub_const {f : ℝ → ℝ} (hf : Continuous f) (c T : ℝ) (hT : T ≠ 0) :
    (1 / T) * (∫ t in T..(2 * T), (f t - c)) = (1 / T) * (∫ t in T..(2 * T), f t) - c := by
  have h1 : IntervalIntegrable f volume T (2 * T) := hf.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ : ℝ => c) volume T (2 * T) :=
    intervalIntegral.intervalIntegrable_const
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const]
  have h3 : (2 : ℝ) * T - T = T := by ring
  rw [h3, smul_eq_mul]
  field_simp

/-- **Step (14) of Proposition 10.**  `(1/T)∫_T^{2T}‖B″‖² = (1+o(1))(log T)²`. -/
theorem shortMeanSq_of_Lemma3_and_Lemma8Hyp {α : ℝ} (h3 : Lemma3) (h8 : Lemma8Hyp α) :
    ShortMeanSq α := by
  obtain ⟨K, hK0, hK⟩ := M1.meanSq_shortDirichlet h3
  intro ε hε
  set ε₁ : ℝ := min ε 1 with hε₁def
  have hε₁pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁le : ε₁ ≤ ε := min_le_left ε 1
  -- the eventual clauses
  have evT : ∀ᶠ T : ℝ in atTop, (1 : ℝ) < T := eventually_gt_atTop 1
  have evL : ∀ᶠ T : ℝ in atTop, 256 ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop 256
  have evD : ∀ᶠ T : ℝ in atTop,
      |smoothDiag α (cutN T) - (Real.log T) ^ 2| ≤ (ε₁ / 2) * (Real.log T) ^ 2 :=
    smoothDiag_cutN_abs_le_of_Lemma8Hyp h8 (ε₁ / 2) (by linarith)
  have evη : ∀ᶠ T : ℝ in atTop, (4 * K * delta T) * (1 + ε₁ / 2) ≤ ε₁ / 2 := by
    have h1 : Tendsto (fun T : ℝ => (1 + ε₁ / 2) * (4 * K * delta T)) atTop (nhds 0) := by
      have h := tendsto_delta_zero.const_mul (4 * K)
      have h2 := h.const_mul (1 + ε₁ / 2)
      simpa using h2
    refine (h1.congr' ?_).eventually (eventually_le_nhds (by linarith : (0 : ℝ) < ε₁ / 2))
    exact Eventually.of_forall fun T => by ring
  have evN : ∀ᶠ T : ℝ in atTop, 1 ≤ ⌊cutN T⌋₊ :=
    (tendsto_cutN_atTop.eventually (eventually_ge_atTop (1 : ℝ))).mono
      fun T hT => Nat.le_floor (by simpa using hT)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (evT.and (evL.and (evD.and (evη.and evN))))
  refine ⟨max T₀ 3, fun T hT => ?_⟩
  have hTT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  obtain ⟨hT1, hL256, hD, hη, hN1⟩ := hT₀ T hTT₀
  have hT0 : (0 : ℝ) < T := by linarith
  have hδpos : 0 < delta T := delta_pos hT1
  have hNpos : 0 < cutN T := cutN_pos hT1
  set Diag : ℝ := ∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
      ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / (delta T * T))) ^ 2 / (n : ℝ) with hDiag
  -- (i) `B″` is the Dirichlet polynomial of the mean value theorem, pointwise in `t`
  have hpoly : ∀ t : ℝ, DualPolShort α T t
      = ∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
          (cCoef α n) * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / (delta T * T)) : ℝ) : ℂ)
            * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) :=
    fun t => DualPolShort_eq_shortForm hT1
  -- (ii) the mean value theorem at `N = ⌊δ_T T⌋₊`
  have hN4 : 4 * ((⌊cutN T⌋₊ : ℕ) : ℝ) ≤ T := four_mul_floor_cutN_le hT1 hL256
  have hms := hK α (delta T) T ⌊cutN T⌋₊ hδpos hN1 hT0 hN4
  -- (iii) `Diag` is nonnegative and equal to `smoothDiag α (δ_T T)`
  have hDiag_nn : 0 ≤ Diag := by
    rw [hDiag]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.1 hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1 : 0 ≤ ‖cCoef α n‖ ^ 2 := by positivity
    have h2 : 0 ≤ (PhiTilde ((n : ℝ) / (delta T * T))) ^ 2 := sq_nonneg _
    exact div_nonneg (mul_nonneg h1 h2) hnpos.le
  have hDiag_smooth : Diag = smoothDiag α (cutN T) := by
    rw [hDiag]
    have h := sum_Icc_floor_eq_smoothDiag (α := α) (M := cutN T) hNpos
    simpa [cutN] using h
  -- (iv) the relative error `K·4N/T` is at most `4Kδ_T`
  have hNT : ((⌊cutN T⌋₊ : ℕ) : ℝ) / T ≤ delta T := by
    rw [div_le_iff₀ hT0]
    calc ((⌊cutN T⌋₊ : ℕ) : ℝ) ≤ cutN T := Nat.floor_le hNpos.le
      _ = delta T * T := rfl
  have hcoefB : K * (4 * ((⌊cutN T⌋₊ : ℕ) : ℝ) / T) ≤ 4 * K * delta T := by
    have h4 : 4 * ((⌊cutN T⌋₊ : ℕ) : ℝ) / T = 4 * (((⌊cutN T⌋₊ : ℕ) : ℝ) / T) := by ring
    rw [h4]
    have h5 : 4 * (((⌊cutN T⌋₊ : ℕ) : ℝ) / T) ≤ 4 * delta T := by linarith
    calc K * (4 * (((⌊cutN T⌋₊ : ℕ) : ℝ) / T)) ≤ K * (4 * delta T) :=
          mul_le_mul_of_nonneg_left h5 hK0.le
      _ = 4 * K * delta T := by ring
  have hrel : |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - Diag|
      ≤ (4 * K * delta T) * Diag := by
    -- the integrand of `hms` is `‖poly‖² − Diag`: move the diagonal out of the integral
    have hA : (1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - Diag
        = (1 / T) * (∫ t in T..(2 * T), (‖DualPolShort α T t‖ ^ 2 - Diag)) := by
      rw [div_integral_sub_const ((continuous_DualPolShort (α := α) (T := T)).norm.pow 2) Diag T (ne_of_gt hT0)]
    rw [hA, hDiag]
    have hint : (∫ t in T..(2 * T), (‖DualPolShort α T t‖ ^ 2 - Diag))
        = ∫ t in T..(2 * T),
            (‖∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
              (cCoef α n) * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / (delta T * T)) : ℝ) : ℂ)
                * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 - Diag) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hpoly t]
    rw [hint]
    exact hms.trans (mul_le_mul_of_nonneg_right hcoefB hDiag_nn)
  -- (v) absorb
  have hLnn : 0 ≤ (Real.log T) ^ 2 := sq_nonneg _
  have hSle : Diag ≤ (1 + ε₁ / 2) * (Real.log T) ^ 2 := by
    rw [hDiag_smooth]
    have h2 := (abs_le.1 hD).2
    linarith
  have hδ0 : 0 ≤ delta T := hδpos.le
  have hstep : (4 * K * delta T) * Diag ≤ (ε₁ / 2) * (Real.log T) ^ 2 := by
    have h4Kδ : 0 ≤ 4 * K * delta T := by positivity
    have hε2 : 0 < ε₁ / 2 := by linarith
    nlinarith [hη, hSle, hLnn, h4Kδ]
  have habs : |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - (Real.log T) ^ 2|
      ≤ |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - Diag|
        + |Diag - (Real.log T) ^ 2| := by
    have h := abs_add_le ((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - Diag)
      (Diag - (Real.log T) ^ 2)
    have he : (1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - Diag
        + (Diag - (Real.log T) ^ 2)
        = (1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - (Real.log T) ^ 2 := by ring
    rwa [he] at h
  have hD' : |Diag - (Real.log T) ^ 2| ≤ (ε₁ / 2) * (Real.log T) ^ 2 := by
    rw [hDiag_smooth]; exact hD
  have hfin : |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - (Real.log T) ^ 2|
      ≤ ε₁ * (Real.log T) ^ 2 := by linarith
  have hε₁ε : ε₁ * (Real.log T) ^ 2 ≤ ε * (Real.log T) ^ 2 :=
    mul_le_mul_of_nonneg_right hε₁le hLnn
  linarith


/-- **Target A from the explicit Lemma 8 error** (the form `D4.hs8_of_vaughan` produces). -/
theorem shortMeanSq_of_Lemma3_of_hs8 {α : ℝ} (h3 : Lemma3)
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ShortMeanSq α :=
  shortMeanSq_of_Lemma3_and_Lemma8Hyp h3 (hs8_implies_lemma8Hyp hs8)

/-- **Target A with no Lemma-8 input at all**: `ShiuTau`-free, `VaughanLemma` + the
irrationality exponent of `α` supply Lemma 8, and `Lemma3` is the only other input. -/
theorem shortMeanSq_of_vaughan {C_V : ℝ}
    (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V) (α : ℝ) (hαirr : Irrational α)
    {mu : ℝ} (hmu : 2 ≤ mu) (hirr : IrrExp α mu) (h3 : Lemma3) :
    ShortMeanSq α :=
  shortMeanSq_of_Lemma3_of_hs8 h3 (hs8_of_vaughan hV α hαirr hmu hirr)


/-- **Proposition 10 with `ShortMeanSq` discharged.**  The only remaining Prop-10 input besides
Lemma 3 and Lemma 8 is the two-cutoff comparison (13). -/
theorem p10a_prop10_of_Lemma8Hyp {α : ℝ} (hα : 0 < α)
    (h9 : NineStep α) (hcut : CutoffCompare α) (h3 : Lemma3) (h8 : Lemma8Hyp α) :
    Prop10 α :=
  p10a_prop10 hα h9 hcut (shortMeanSq_of_Lemma3_and_Lemma8Hyp h3 h8)

/-- The same with the explicit Lemma 8 error form (`D4.hs8_of_vaughan`). -/
theorem p10a_prop10_of_hs8 {α : ℝ} (hα : 0 < α)
    (h9 : NineStep α) (hcut : CutoffCompare α) (h3 : Lemma3)
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    Prop10 α :=
  p10a_prop10 hα h9 hcut (shortMeanSq_of_Lemma3_of_hs8 h3 hs8)

end D4
