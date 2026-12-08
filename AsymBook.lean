import Prop10Asm
import Prop10Dual

open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# `AsymBook`: the log-arithmetic and ε-absorption layer

Standalone real-analysis bookkeeping that the two halves of Proposition 10 need:

* §1 `delta`/`cutN` bounds: `(log T)^{-1/4} ≤ 1/2`, `2⌊cutN T⌋₊ ≤ T`, `√T ≤ cutN T`;
* §2 the support boundary row `∑_{n≤⌊M⌋} Φ̃(n/M)²‖c(n)‖²/n = smoothDiag α M`;
* §3 `(log (cutN T))² = (1+o(1))(log T)²`;
* §4 `smoothDiag α (cutN T) = (1+o(1))(log T)²` from the explicit Lemma 8 error;
* §5 a generic ε-absorption combinator and the `∀ᶠ` forms of `ShortMeanSq`/`CutoffCompare`;
* §6 the certificate that Lemma 2's relative-error factor is *unbounded* at `N = ⌊cutN T⌋`.
-/

namespace D4

/-! ## 1. Elementary bounds on `delta T` and `cutN T` -/

/-- `(log T)^{-1/4} ≤ 1/2` once `log T ≥ 16`. -/
theorem delta_le_half {T : ℝ} (h : 16 ≤ Real.log T) : delta T ≤ 1 / 2 := by
  unfold delta
  have hlog : 0 < Real.log T := by linarith
  have h16 : (16 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc (Real.log T) ^ (-(1 / 4) : ℝ) ≤ (16 : ℝ) ^ (-(1 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h (by norm_num)
    _ = 1 / 2 := h16

/-- `2⌊δ_T T⌋ ≤ T` once `log T ≥ 16`.  This is the hypothesis `2N ≤ T` of
`D4.lemma2_short` at `N = ⌊cutN T⌋₊`. -/
theorem two_mul_floor_cutN_le {T : ℝ} (hT : 1 < T) (h16 : 16 ≤ Real.log T) :
    2 * ((⌊cutN T⌋₊ : ℕ) : ℝ) ≤ T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hN : ((⌊cutN T⌋₊ : ℕ) : ℝ) ≤ cutN T :=
    Nat.floor_le (le_of_lt (cutN_pos hT))
  have hd : delta T ≤ 1 / 2 := delta_le_half h16
  have hd0 : 0 ≤ delta T := le_of_lt (delta_pos hT)
  have hcut : cutN T = delta T * T := rfl
  nlinarith

/-- `4⌊δ_T T⌋ ≤ T` once `log T ≥ 256` (the threshold the plan quotes). -/
theorem four_mul_floor_cutN_le {T : ℝ} (hT : 1 < T) (h256 : 256 ≤ Real.log T) :
    4 * ((⌊cutN T⌋₊ : ℕ) : ℝ) ≤ T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hN : ((⌊cutN T⌋₊ : ℕ) : ℝ) ≤ cutN T :=
    Nat.floor_le (le_of_lt (cutN_pos hT))
  have hlog : 0 < Real.log T := by linarith
  have h16 : (256 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / 4 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← Real.rpow_natCast (2 : ℝ) 8,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hd : delta T ≤ 1 / 4 := by
    unfold delta
    calc (Real.log T) ^ (-(1 / 4) : ℝ) ≤ (256 : ℝ) ^ (-(1 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h256 (by norm_num)
      _ = 1 / 4 := h16
  have hd0 : 0 ≤ delta T := le_of_lt (delta_pos hT)
  have hcut : cutN T = delta T * T := rfl
  nlinarith

/-- `√T ≤ cutN T = δ_T T` for `T ≥ 2`: it suffices that `(log T)^{1/4} ≤ √T = (T²)^{1/4}`, i.e.
`log T ≤ T²`. -/
theorem sqrt_le_cutN {T : ℝ} (hT : 2 ≤ T) : Real.sqrt T ≤ cutN T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog4 : (0 : ℝ) < (Real.log T) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlogpos _
  -- `√T = (T²)^{1/4}`, and `log T ≤ T²`.
  have h1 : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.sqrt T := by
    have hlogle : Real.log T ≤ T ^ 2 := by
      have h2 : Real.log T ≤ T := by
        have := Real.log_le_sub_one_of_pos hT0
        linarith
      nlinarith
    have hmono : (Real.log T) ^ (1 / 4 : ℝ) ≤ (T ^ 2) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hlogpos.le hlogle (by norm_num)
    have hsq : (T ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt T := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT0.le, Real.sqrt_eq_rpow]
      norm_num
    linarith
  have hkey : Real.sqrt T * (Real.log T) ^ (1 / 4 : ℝ) ≤ T := by
    calc Real.sqrt T * (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.sqrt T * Real.sqrt T := by
          nlinarith [Real.sqrt_nonneg T]
      _ = T := Real.mul_self_sqrt hT0.le
  have hcut : cutN T = T / (Real.log T) ^ (1 / 4 : ℝ) := by
    unfold cutN delta
    rw [Real.rpow_neg hlogpos.le]
    field_simp
  rw [hcut, le_div_iff₀ hlog4]
  exact hkey

/-- `cutN T → ∞`. -/
theorem tendsto_cutN_atTop : Tendsto (fun T : ℝ => cutN T) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  exact sqrt_le_cutN hT

/-! ## 2. The support boundary row: `∑_{n ≤ ⌊M⌋} = smoothDiag α M`

`smoothDiag α M` is defined with the harmless upper bound `⌊2M⌋₊`, while the dual polynomial
`DualPolShort` truncates at `⌊M⌋₊`.  They agree because `Φ̃(x) = 0` for `x ≥ 1`, so nothing
between `⌊M⌋₊ + 1` and `⌊2M⌋₊` contributes. -/

/-- **The boundary row.**  `smoothDiag α M` equals the sum truncated at `⌊M⌋₊`. -/
theorem sum_Icc_floor_eq_smoothDiag {α M : ℝ} (hM : 0 < M) :
    ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / M)) ^ 2 / (n : ℝ)
      = smoothDiag α M := by
  unfold smoothDiag
  have hNM : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_mono (by linarith)
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 hNM⟩
  · intro n hn2 hn1
    simp only [Finset.mem_Icc] at hn2 hn1
    have hge : ⌊M⌋₊ < n := by omega
    have hlt : M < (n : ℝ) := by
      have h1 : M < ((⌊M⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one M
      have h2 : ((⌊M⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    have hratio : 1 ≤ (n : ℝ) / M := (le_div_iff₀ hM).2 (by linarith)
    rw [PhiTilde_eq_zero_of_one_le hratio]
    ring

/-! ## 3. `(log (δ_T T))² = (1+o(1))(log T)²` -/

/-- `log (δ_T T) = log T − ¼ log log T`, so `(log (δ_T T))² − (log T)² = −½ log T·log log T
+ (1/16)(log log T)²`, which is `o((log T)²)`. -/
theorem eventually_log_cutN_sq_sub_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      |(Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2 := by
  have ev1 : ∀ᶠ T : ℝ in atTop, (1 : ℝ) < Real.log T :=
    Real.tendsto_log_atTop.eventually_gt_atTop 1
  have ev2 : ∀ᶠ T : ℝ in atTop, (0 : ℝ) < T := eventually_gt_atTop 0
  have ev3 : ∀ᶠ T : ℝ in atTop, Real.log (Real.log T) < ε * Real.log T := by
    have h := tendsto_log_log_div.eventually (eventually_lt_nhds hε)
    filter_upwards [h, ev1] with T hT h1
    have hL : 0 < Real.log T := by linarith
    rw [div_lt_iff₀ hL] at hT
    linarith
  filter_upwards [ev1, ev2, ev3] with T h1 h2 h3
  have hL : 0 < Real.log T := by linarith
  have hw0 : 0 ≤ Real.log (Real.log T) := le_of_lt (Real.log_pos h1)
  have hwL : Real.log (Real.log T) ≤ Real.log T := by
    have h := Real.log_le_sub_one_of_pos hL
    linarith
  have hcut : Real.log (cutN T) = Real.log T - (1 / 4) * Real.log (Real.log T) :=
    log_cutN h2 h1
  rw [hcut]
  have hsq : (Real.log T - (1 / 4) * Real.log (Real.log T)) ^ 2 - (Real.log T) ^ 2
      = -(Real.log (Real.log T) * Real.log T) / 2 + (Real.log (Real.log T)) ^ 2 / 16 := by ring
  rw [hsq, abs_le]
  have hεL : 0 < ε * (Real.log T) ^ 2 := by positivity
  constructor
  · nlinarith [mul_nonneg hL.le hw0, sq_nonneg (Real.log (Real.log T))]
  · nlinarith [mul_nonneg hL.le hw0, mul_nonneg (mul_nonneg hε.le hL.le) hL.le,
      sq_nonneg (Real.log (Real.log T))]

/-! ## 4. `smoothDiag α (δ_T T) = (1+o(1))(log T)²` -/

/-- **The main term of `B″` at the fixed cutoff `δ_T T`**, from the explicit Lemma 8 error
`|lem8Sum α U − (log U)²| ≤ C(1 + log U)`. -/
theorem smoothDiag_cutN_abs_le {α : ℝ}
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      |smoothDiag α (cutN T) - (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2 := by
  intro ε hε
  obtain ⟨C', hC'pos, hC'⟩ := smooth_diag_explicit hs8
  have evA := eventually_log_cutN_sq_sub_le (ε / 2) (by linarith)
  have evB : ∀ᶠ T : ℝ in atTop, C' * (1 + Real.log T) ≤ (ε / 2) * (Real.log T) ^ 2 :=
    eventually_const_mul_one_add_log_le hC'pos.le (show (0 : ℝ) < ε / 2 by linarith)
  have evC : ∀ᶠ T : ℝ in atTop, Real.log (cutN T) ≤ Real.log T := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    refine Real.log_le_log (cutN_pos (by linarith)) ?_
    have hd0 : 0 ≤ delta T := le_of_lt (delta_pos (by linarith))
    have hd : delta T ≤ 1 := delta_le_one hT
    have hcut : cutN T = delta T * T := rfl
    nlinarith
  have evM : ∀ᶠ T : ℝ in atTop, 3 ≤ cutN T :=
    tendsto_cutN_atTop.eventually (eventually_ge_atTop 3)
  filter_upwards [evA, evB, evC, evM] with T hA hB hC hM
  have h1 : |smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2|
      ≤ C' * (1 + Real.log (cutN T)) := hC' _ hM
  have hB' : C' * (1 + Real.log (cutN T)) ≤ (ε / 2) * (Real.log T) ^ 2 := by
    have h1' : C' * (1 + Real.log (cutN T)) ≤ C' * (1 + Real.log T) := by
      have hC'nn : 0 ≤ C' := hC'pos.le
      nlinarith [hC'nn]
    linarith
  have hstep : |smoothDiag α (cutN T) - (Real.log T) ^ 2|
      ≤ |smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2|
        + |(Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2| := by
    have h := abs_add_le (smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2)
      ((Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2)
    have he : smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2
        + ((Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2)
        = smoothDiag α (cutN T) - (Real.log T) ^ 2 := by ring
    rwa [he] at h
  have h2 : |(Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2| ≤ ε / 2 * (Real.log T) ^ 2 := hA
  linarith

/-! ## 5. The ε-absorption combinator and the `∀ᶠ` forms of the two Prop 10 inputs -/

/-- **Relative errors compose.**  If `X` is within a relative `η` of `S`, and `S` of `L`, with
`η ≤ 1`, then `X` is within relative `3η` of `L`.  This is the step that combines a mean-value
theorem (`|X − S| ≤ ηS`, no `ε` in it) with the main-term evaluation (`|S − L| ≤ ηL`). -/
theorem abs_sub_le_three_mul_of_rel {X S L η : ℝ} (hL : 0 ≤ L) (_hS : 0 ≤ S) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (h1 : |X - S| ≤ η * S) (h2 : |S - L| ≤ η * L) :
    |X - L| ≤ 3 * η * L := by
  have hSle : S ≤ (1 + η) * L := by
    have := (abs_le.1 h2).2
    linarith
  have hstep : |X - L| ≤ |X - S| + |S - L| := by
    have h := abs_add_le (X - S) (S - L)
    have he : X - S + (S - L) = X - L := by ring
    rwa [he] at h
  have hsq1 : η * η ≤ η := by
    have h := mul_le_mul_of_nonneg_left hη1 hη
    simpa using h
  have hsq : η * η * L ≤ η * L := mul_le_mul_of_nonneg_right hsq1 hL
  have h3 : η * S ≤ η * ((1 + η) * L) := mul_le_mul_of_nonneg_left hSle hη
  have h4 : η * S ≤ 2 * (η * L) := by nlinarith [h3]
  nlinarith [hstep, h1, h2, h4]

/-- **`(1+o(1))` → `ε`-form.**  If `X`, `S`, `L` are nonnegative and close in the relative sense
with `η T → 0`, then `X = (1+o(1))L` in the `ε`-form used by `ShortMeanSq` and `CutoffCompare`. -/
theorem eventually_abs_sub_le_of_rel {X S L η : ℝ → ℝ}
    (hLnn : ∀ᶠ T : ℝ in atTop, 0 ≤ L T) (hSnn : ∀ᶠ T : ℝ in atTop, 0 ≤ S T)
    (hηnn : ∀ᶠ T : ℝ in atTop, 0 ≤ η T) (hη1 : ∀ᶠ T : ℝ in atTop, η T ≤ 1)
    (h1 : ∀ᶠ T : ℝ in atTop, |X T - S T| ≤ η T * S T)
    (h2 : ∀ᶠ T : ℝ in atTop, |S T - L T| ≤ η T * L T)
    (hη : Tendsto η atTop (nhds 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, |X T - L T| ≤ ε * L T := by
  have h3 : ∀ᶠ T : ℝ in atTop, 3 * η T ≤ ε := by
    have hzero : Tendsto (fun T : ℝ => 3 * η T) atTop (nhds ((3 : ℝ) * 0)) := hη.const_mul 3
    rw [mul_zero] at hzero
    exact hzero.eventually (eventually_le_nhds hε)
  filter_upwards [hLnn, hSnn, hηnn, hη1, h1, h2, h3] with T hL hS hη' hη1' h1' h2' h3'
  have habs := abs_sub_le_three_mul_of_rel (X := X T) (S := S T) (L := L T) (η := η T)
    hL hS hη' hη1' h1' h2'
  nlinarith

/-- `ShortMeanSq` in `∀ᶠ` form (identical content, more convenient for composing
eventually-clauses). -/
theorem shortMeanSq_iff_eventually (α : ℝ) :
    ShortMeanSq α ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - (Real.log T) ^ 2|
          ≤ ε * (Real.log T) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨T₀, hT₀⟩ := h ε hε
    exact eventually_atTop.2 ⟨T₀, fun T hT => hT₀ T hT⟩
  · intro h ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (h ε hε)
    exact ⟨T₀, fun T hT => hT₀ T hT⟩

/-- `CutoffCompare` in `∀ᶠ` form. -/
theorem cutoffCompare_iff_eventually (α : ℝ) :
    CutoffCompare α ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
          ≤ ε * (Real.log T) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨T₀, hT₀⟩ := h ε hε
    exact eventually_atTop.2 ⟨T₀, fun T hT => hT₀ T hT⟩
  · intro h ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (h ε hε)
    exact ⟨T₀, fun T hT => hT₀ T hT⟩

/-- The same absorption with the `∀ε∃U₀` form `Lemma8Hyp` of Lemma 8 instead of the explicit-error
form.  (`smooth_lem8` gives it at `M = δ_T T`; the only remaining step is `log (δ_T T) ≤ log T` and
`(log (δ_T T))² = (1+o(1))(log T)²`.) -/
theorem smoothDiag_cutN_abs_le_of_Lemma8Hyp {α : ℝ} (h8 : Lemma8Hyp α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      |smoothDiag α (cutN T) - (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2 := by
  intro ε hε
  obtain ⟨M₀, hM₀pos, hM₀⟩ := smooth_lem8 h8 (ε / 2) (by linarith)
  have evM : ∀ᶠ T : ℝ in atTop, max M₀ 3 ≤ cutN T :=
    tendsto_cutN_atTop.eventually (eventually_ge_atTop _)
  have evA := eventually_log_cutN_sq_sub_le (ε / 2) (by linarith)
  have evC : ∀ᶠ T : ℝ in atTop, Real.log (cutN T) ≤ Real.log T := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    refine Real.log_le_log (cutN_pos (by linarith)) ?_
    have hd0 : 0 ≤ delta T := le_of_lt (delta_pos (by linarith))
    have hd : delta T ≤ 1 := delta_le_one hT
    have hcut : cutN T = delta T * T := rfl
    nlinarith
  filter_upwards [evM, evA, evC, eventually_ge_atTop (3 : ℝ)] with T hM hA hC hT
  have hM3 : 3 ≤ cutN T := le_trans (le_max_right _ _) hM
  have h1 : |smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2|
      ≤ ε / 2 * (Real.log (cutN T)) ^ 2 := hM₀ _ (le_trans (le_max_left _ _) hM)
  have hsq : (Real.log (cutN T)) ^ 2 ≤ (Real.log T) ^ 2 := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ cutN T)
    nlinarith
  have hstep : |smoothDiag α (cutN T) - (Real.log T) ^ 2|
      ≤ |smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2|
        + |(Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2| := by
    have h := abs_add_le (smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2)
      ((Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2)
    have he : smoothDiag α (cutN T) - (Real.log (cutN T)) ^ 2
        + ((Real.log (cutN T)) ^ 2 - (Real.log T) ^ 2)
        = smoothDiag α (cutN T) - (Real.log T) ^ 2 := by ring
    rwa [he] at h
  have hLnn : 0 ≤ (Real.log T) ^ 2 := sq_nonneg _
  have hεnn : 0 ≤ ε / 2 := by linarith
  have h2 : ε / 2 * (Real.log (cutN T)) ^ 2 ≤ ε / 2 * (Real.log T) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hεnn
  linarith

/-! ## 6. Why `D4.lemma2_short` cannot give `ShortMeanSq` at the cutoff `δ_T`

`D4.lemma2_short` bounds the mean square by its diagonal with relative error
`(2N/T)(2 + 2 log N)`.  At `N = ⌊δ_T T⌋₊` and `δ_T = (log T)^{-1/4}` this factor is
`≍ (log T)^{3/4} → ∞`, so the bound is *vacuous* there (it exceeds the main term by a factor
`(log T)^{3/4}`).  A sharp mean value theorem with relative error `O(N/T)` — which is what
`M1.meanSq_short'` gives from `Lemma3` — is what step (14) actually needs. -/

/-- **The certificate.**  The relative-error factor of `D4.lemma2_short` at `N = ⌊δ_T T⌋₊` is
unbounded: eventually it exceeds any constant `K`. -/
theorem lemma2_short_relFactor_unbounded (K : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      K ≤ (2 * ((⌊cutN T⌋₊ : ℕ) : ℝ) / T)
        * (2 + 2 * Real.log ((⌊cutN T⌋₊ : ℕ) : ℝ)) := by
  -- `(log T)^{3/4} → ∞`
  have h34 : Tendsto (fun T : ℝ => (Real.log T) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp Real.tendsto_log_atTop
  have ev : ∀ᶠ T : ℝ in atTop, K ≤ (Real.log T) ^ (3 / 4 : ℝ) :=
    h34.eventually (eventually_ge_atTop K)
  have evL : ∀ᶠ T : ℝ in atTop, max 256 (max 1 (8 * Real.log 2)) ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have evY : ∀ᶠ T : ℝ in atTop, Real.log (Real.log T) ≤ (1 / 2) * Real.log T := by
    have hdiv : ∀ᶠ T : ℝ in atTop, Real.log (Real.log T) / Real.log T < 1 / 2 :=
      tendsto_log_log_div.eventually (eventually_lt_nhds (by norm_num))
    filter_upwards [hdiv, eventually_gt_atTop (1 : ℝ)] with T h hT
    have hL : 0 < Real.log T := Real.log_pos hT
    rw [div_lt_iff₀ hL] at h
    linarith
  have evT : ∀ᶠ T : ℝ in atTop, (4 : ℝ) ≤ T := eventually_ge_atTop 4
  filter_upwards [ev, evL, evY, evT] with T hK hL hY hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hL16 : 256 ≤ Real.log T := le_trans (le_max_left _ _) hL
  have hL1 : 1 < Real.log T := by linarith
  have hLpos : 0 < Real.log T := by linarith
  have hY0 : 0 ≤ Real.log (Real.log T) := le_of_lt (Real.log_pos hL1)
  set M : ℝ := cutN T with hMdef
  set N : ℕ := ⌊M⌋₊ with hNdef
  have hMpos : 0 < M := hMdef ▸ cutN_pos (by linarith : (1 : ℝ) < T)
  have hM46 : 2 ≤ M := by
    rw [hMdef]
    have h1 := sqrt_le_cutN (by linarith : (2 : ℝ) ≤ T)
    have h2 : (2 : ℝ) ≤ Real.sqrt T := by
      rw [Real.le_sqrt' (by norm_num)]; nlinarith
    linarith
  have hNle : (N : ℝ) ≤ M := Nat.floor_le hMpos.le
  have hNlt : M < (N : ℝ) + 1 := Nat.lt_floor_add_one M
  -- `N ≥ M/2`
  have hNge : M / 2 ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  -- `log M = log T − ¼ log log T`
  have hlogM : Real.log M = Real.log T - (1 / 4) * Real.log (Real.log T) :=
    hMdef ▸ log_cutN hT0 hL1
  -- `log N ≥ log(M/2) = log M − log 2 ≥ log T / 2`
  have hlogN : (1 / 2) * Real.log T ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (M / 2) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hNge
    have h2 : Real.log (M / 2) = Real.log M - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hMpos) (by norm_num)]
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h8 : 8 * Real.log 2 ≤ Real.log T :=
      le_trans (le_trans (le_max_right 1 (8 * Real.log 2))
        (le_max_right 256 (max 1 (8 * Real.log 2)))) hL
    linarith
  -- the two factors
  have hfac1 : (2 * (N : ℝ) / T) ≥ M / T := by
    rw [ge_iff_le, div_le_div_iff_of_pos_right hT0]
    linarith
  have hfac2 : 2 + 2 * Real.log (N : ℝ) ≥ 2 + Real.log T := by linarith
  have hMT : M / T = delta T := by
    rw [hMdef, cutN]
    field_simp
  -- `δ_T·log T = (log T)^{3/4}`
  have hdL : delta T * Real.log T = (Real.log T) ^ (3 / 4 : ℝ) := by
    unfold delta
    have h := Real.rpow_add hLpos (-(1 / 4) : ℝ) 1
    rw [Real.rpow_one] at h
    norm_num at h
    exact h.symm
  have hnonneg1 : 0 ≤ 2 * (N : ℝ) / T := by positivity
  have hnonneg2 : 0 ≤ 2 + 2 * Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    linarith
  have hstep : (2 * (N : ℝ) / T) * (2 + 2 * Real.log (N : ℝ))
      ≥ (M / T) * (2 + Real.log T) := by
    apply mul_le_mul hfac1 hfac2 (by linarith) (by positivity)
  have hstep2 : (M / T) * (2 + Real.log T) ≥ (M / T) * Real.log T := by
    have h : 0 ≤ M / T := by positivity
    nlinarith
  have hfinal : (M / T) * Real.log T = (Real.log T) ^ (3 / 4 : ℝ) := by
    rw [hMT]; exact hdL
  linarith

/-- `ShortMeanSq` as a `Tendsto` statement — the form the final assembly (`theorem1_statement`) is
phrased in.  Note `Real.log T > 0` eventually, so dividing by `(log T)²` is legitimate. -/
theorem shortMeanSq_iff_tendsto_one (α : ℝ) :
    ShortMeanSq α ↔
      Tendsto (fun T : ℝ =>
        ((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2)) / (Real.log T) ^ 2)
        atTop (nhds 1) := by
  have evL : ∀ᶠ T : ℝ in atTop, (0 : ℝ) < (Real.log T) ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have h := Real.log_pos hT
    positivity
  have key : ∀ T : ℝ, 0 < (Real.log T) ^ 2 →
      (((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2)) / (Real.log T) ^ 2 - 1)
        = ((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - (Real.log T) ^ 2)
          / (Real.log T) ^ 2 := by
    intro T h
    have hL : Real.log T ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    field_simp
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (shortMeanSq_iff_eventually α).1 h (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hev.and evL)
    refine ⟨N, fun T hT => ?_⟩
    obtain ⟨h1, h2⟩ := hN T hT
    rw [Real.dist_eq, key T h2, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
    nlinarith
  · intro h
    refine (shortMeanSq_iff_eventually α).2 (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
    refine eventually_atTop.2 ⟨max N 2, fun T hT => ?_⟩
    have h1 := hN T (le_trans (le_max_left _ _) hT)
    have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
    have hL : (0 : ℝ) < (Real.log T) ^ 2 := by
      have := Real.log_pos (by linarith : (1 : ℝ) < T)
      positivity
    rw [Real.dist_eq, key T hL, abs_div, abs_of_pos hL, div_lt_iff₀ hL] at h1
    linarith

/-- `CutoffCompare` as a `Tendsto`-to-`0` statement. -/
theorem cutoffCompare_iff_tendsto_zero (α : ℝ) :
    CutoffCompare α ↔
      Tendsto (fun T : ℝ =>
        ((1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2))
          / (Real.log T) ^ 2) atTop (nhds 0) := by
  have evL : ∀ᶠ T : ℝ in atTop, (0 : ℝ) < (Real.log T) ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have h := Real.log_pos hT
    positivity
  have hnn : ∀ T : ℝ, 0 < T →
      0 ≤ (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2) := by
    intro T hT
    have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by linarith : T ≤ 2 * T)
      (fun u => sq_nonneg ‖DualPol α T u - DualPolShort α T u‖)
    positivity
  have key : ∀ T : ℝ, 0 < (Real.log T) ^ 2 →
      (((1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2))
          / (Real.log T) ^ 2 - 0)
        = ((1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2))
          / (Real.log T) ^ 2 := fun T _ => sub_zero _
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (cutoffCompare_iff_eventually α).1 h (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hev.and (evL.and (eventually_gt_atTop 0)))
    refine ⟨N, fun T hT => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN T hT
    rw [Real.dist_eq, key T h2, abs_of_nonneg (div_nonneg (hnn T h3) h2.le),
      div_lt_iff₀ h2]
    nlinarith
  · intro h
    refine (cutoffCompare_iff_eventually α).2 (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
    refine eventually_atTop.2 ⟨max N 2, fun T hT => ?_⟩
    have h1 := hN T (le_trans (le_max_left _ _) hT)
    have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
    have hT0 : (0 : ℝ) < T := by linarith
    have hL : (0 : ℝ) < (Real.log T) ^ 2 := by
      have := Real.log_pos (by linarith : (1 : ℝ) < T)
      positivity
    rw [Real.dist_eq, key T hL, abs_of_nonneg (div_nonneg (hnn T hT0) hL.le),
      div_lt_iff₀ hL] at h1
    linarith

/-- The absorbed main term (14) as a `Tendsto` statement. -/
theorem tendsto_smoothDiag_cutN_div_log_sq {α : ℝ}
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    Tendsto (fun T : ℝ => smoothDiag α (cutN T) / (Real.log T) ^ 2) atTop (nhds 1) := by
  have evL : ∀ᶠ T : ℝ in atTop, (0 : ℝ) < (Real.log T) ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have h := Real.log_pos hT
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := smoothDiag_cutN_abs_le hs8 (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hev.and evL)
  refine ⟨N, fun T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hN T hT
  rw [Real.dist_eq, show smoothDiag α (cutN T) / (Real.log T) ^ 2 - 1
      = (smoothDiag α (cutN T) - (Real.log T) ^ 2) / (Real.log T) ^ 2 by
        have hL : Real.log T ≠ 0 := by
          intro h0
          rw [h0] at h2
          simp at h2
        field_simp,
    abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  nlinarith

end D4
