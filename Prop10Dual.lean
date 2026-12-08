import All
set_option maxHeartbeats 2000000
open MeasureTheory intervalIntegral HurwitzZeta Filter
noncomputable section

/-!
# Proposition 10 by the dual route: the dual polynomial, its diagonal, and the (9)-step

**The crux of R7 is the *dual* mean square** `(1/T)∫_T^{2T}‖B′‖² = (1+o(1))(log T)²`, where
`B′ = ∑_{j₁,j₂≥1} e(-α(j₁+j₂))(j₁j₂)^{s-1}Φ̃(j₁j₂/M(t))` with `M(t) = (t/2π)²/(δT)`.  This file
proves the steps of that reduction that do not need Lemma 2 or Lemma 4, and exposes one
statement-level bug in the existing development.

## 0. The bug: `D4.DualDP` has the wrong exponent, so `D4.Theorem5` is false

Theorem 5 of the paper writes the dual term as
`∑_{j₁,j₂≥1} e(-αj₁-αj₂)/(j₁j₂)^{1-s} Φ̃(j₁j₂/M)` — `(j₁j₂)^{1-s}` is in the **denominator**, so
each term has modulus `(j₁j₂)^{-1/2}`; Proposition 10's proof prints the same object as
`(j₁j₂)^{-(1/2-it)}`.  `D4.DualDP` (`Assumed.lean`) has the exponent `1 - s` in the **numerator**,
i.e. modulus `(j₁j₂)^{+1/2}`: every term is a factor `n` too large.  Consequences:

* `D4.Theorem5` as stated in `Assumed.lean` is **false** — the residual exceeds the claimed error by
  `≍ M` — so anything derived from a hypothesis `(h5 : Theorem5)` is vacuous.  That includes every
  use of (9), which is where the paper's proof of Proposition 10 begins;
* the diagonal of `DualDP` is `∑_n ‖c(n)‖² n Φ̃(n/M)² ≈ M²(log M)²`, not `(log M)²`, so it cannot be
  compared with `lem8Sum` at all: `dualDP2_eq_sum_cCoef` below is *false* for `DualDP`.

Numerically (mpmath, `α = √2-1`, `t = 100`, `N = M = t/2π ≈ 15.9`, `|χ(1/2+it)| = 1`):
`‖ζ² - DP - χ²B′‖ = 0.0625`, within the claimed `N^{-1/2} = 0.25`; with `DualDP` in place of `B′`
the residual is `12.84`.  `DualDP2` below is the corrected object.  `Assumed.lean` is not edited.

## 1. What is proved here

* `dualDP2_eq_sum_cCoef` — **the regrouping** `(j₁,j₂) ↦ n = j₁j₂`:
  `DualDP2 α M t = ∑_{n≤2M} c(n) n^{s-1} Φ̃(n/M)` with `c(n) = cCoef α n`.  This is the bridge from
  the dual polynomial to `lem8Sum`, and it is exactly where the (correct) amplitude `n^{-1/2}` is used.
* `smooth_lem8` — **Lemma 8 with the smooth cutoff `Φ̃`**, from the sharp `Lemma8Hyp` alone:
  `∑_n ‖c(n)‖²Φ̃(n/M)²/n = (1+o(1))(log M)²`.  (`Φ̃ = 1` on `(0,1/2]`, `Φ̃ = 0` beyond `2`,
  `0 ≤ Φ̃ ≤ 1`, and the summand is `≥ 0`: `smoothDiag_lower` / `smoothDiag_upper`.)  So **the
  `∀ε∃U₀` form of `Lemma8Hyp` suffices for the smooth↔sharp reduction**.
* `smooth_diag_explicit` — the same with the explicit error `C(1 + log M)`, from `hs8`.
  **Only this form telescopes**: with `Lemma8Hyp` alone the relative error at each of the two
  cutoffs `c′δT` and `cδ^{-1}T` survives, and after Lemma 4's `δ^{-1}` it is not `o(log²T)`.
* `log_sq_dualCut` — **`(log M(t))² = (1+o(1))(log T)²` uniformly on `t ∈ [T,2T]`**.  `M(t)` varies by
  a factor `4` across the window, so this is not immediate: `log M(t) - log T` is
  `2log(t/T) - log(4π²) + ¼log log T = O(log log T)`, so the squared logs differ by
  `O(log T · log log T)`.  This is made uniform in the window.
* `smooth_diag_dualCut` — the last two combined: **the diagonal of the dual polynomial at the actual
  `t`-dependent cutoff is `(1+o(1))(log T)²` uniformly on the window**, the `o(log²T)` term the dual
  mean square needs.
* `norm_chi_critical` — **`‖χ(1/2+it)‖ = 1`**, unconditional (it needs only
  `Γ(z)Γ(1-z) = π/sin(πz)` and `Γ(z̄) = conj Γ(z)`, no Stirling asymptotics).  This is what turns
  `‖χ(1/2+it)²B′‖` into `‖B′‖`.
* `B_eq_chi_dualDP2` — the paper's **(9)-step with the correct error term**:
  `B = χ(1/2+it)²B′ + O((δT)^{-1/2}t^ε)`, not `O(T^{-1/2+ε})`.  It is stated for
  a corrected approximate functional equation `hdual` (Theorem 5 with `DualDP2`), which is exactly
  the `(δT)^{-1/2}` that Lemma 4 must then be applied to.

## 2. What is *not* proved here

`Prop10` itself, and the dual mean square `(1/T)∫_T^{2T}‖B′‖²`.  That needs Lemma 4 applied to
`a_n(t) = c(n)n^{-1/2}(Φ̃(n/M(t)) - Φ̃(n/δT))`, i.e. the amplitude bound `|a_n| ≤ A_n` and the
`t|a_n′| ≤ A_n` bound (`M′/M = 2/t`) together with a bound on `‖Φ̃′‖`; neither is in this file.
The **lower** bound for the constant-cutoff `B″` needs a two-sided mean-value theorem (Lemma 2, or
Lemma 3 with `C = δ^{-1/2}`): Lemma 4 is one-sided and cannot supply it.  So `Lemma4 + Lemma8Hyp`
alone cannot yield `Prop10`; `Lemma3` (or Lemma 2) has to be among the hypotheses too.
-/

namespace D4

lemma PhiTilde_nonneg (x : ℝ) : 0 ≤ PhiTilde x := by
  unfold PhiTilde; linarith [Phi_le_one x⁻¹]

lemma PhiTilde_le_one (x : ℝ) : PhiTilde x ≤ 1 := by
  unfold PhiTilde; linarith [Phi_nonneg x⁻¹]

lemma PhiTilde_eq_one {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) : PhiTilde x = 1 := by
  have h2 : (2 : ℝ) ≤ x⁻¹ := by
    have h3 : (1 / 2 : ℝ)⁻¹ ≤ x⁻¹ := inv_anti₀ h0 h
    norm_num at h3; exact h3
  unfold PhiTilde
  rw [Phi_eq_zero h2]; ring

lemma log_sq_mul_close (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ (M c : ℝ), M₀ ≤ M → 1 / 2 ≤ c → c ≤ 2 →
      |(Real.log (c * M)) ^ 2 - (Real.log M) ^ 2| ≤ ε * (Real.log M) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set L₀ : ℝ := max 1 (3 * Real.log 2 / ε) with hL₀def
  have hL₀1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀2 : 3 * Real.log 2 ≤ ε * L₀ := by
    have h := le_max_right (1 : ℝ) (3 * Real.log 2 / ε)
    rw [hL₀def]
    calc 3 * Real.log 2 = ε * (3 * Real.log 2 / ε) := by field_simp
      _ ≤ ε * L₀ := mul_le_mul_of_nonneg_left h (le_of_lt hε)
  refine ⟨Real.exp L₀, Real.one_le_exp (by linarith), ?_⟩
  intro M c hM hc1 hc2
  have hexp1 : Real.exp 1 ≤ Real.exp L₀ := Real.exp_le_exp.2 hL₀1
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by linarith)) hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hL : L₀ ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos L₀) hM
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log M := le_trans hL₀1 hL
  have hLpos : 0 < Real.log M := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hloghalf : Real.log (1 / 2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
  have hclo : -Real.log 2 ≤ Real.log c := by
    have h1 : Real.log (1 / 2) ≤ Real.log c := Real.log_le_log (by norm_num) hc1
    rw [hloghalf] at h1; exact h1
  have hchi : Real.log c ≤ Real.log 2 := Real.log_le_log hcpos hc2
  have hu : |Real.log c| ≤ Real.log 2 := by
    rw [abs_le]; exact ⟨hclo, hchi⟩
  have hu_hi : Real.log c ≤ Real.log M := by linarith
  have hu_lo : -Real.log M ≤ Real.log c := by linarith
  have hsplit : Real.log (c * M) = Real.log c + Real.log M :=
    Real.log_mul (ne_of_gt hcpos) (ne_of_gt hMpos)
  have hkey : |(Real.log (c * M)) ^ 2 - (Real.log M) ^ 2|
      = |Real.log c| * |2 * Real.log M + Real.log c| := by
    rw [hsplit]
    have h : (Real.log c + Real.log M) ^ 2 - (Real.log M) ^ 2
        = Real.log c * (2 * Real.log M + Real.log c) := by ring
    rw [h, abs_mul]
  rw [hkey]
  have h2L : |2 * Real.log M + Real.log c| ≤ 3 * Real.log M := by
    rw [abs_le]; constructor <;> linarith
  calc |Real.log c| * |2 * Real.log M + Real.log c|
      ≤ Real.log 2 * (3 * Real.log M) :=
        mul_le_mul hu h2L (abs_nonneg _) (le_of_lt hlog2)
    _ = 3 * Real.log 2 * Real.log M := by ring
    _ ≤ (ε * L₀) * Real.log M := mul_le_mul_of_nonneg_right hL₀2 (le_of_lt hLpos)
    _ ≤ (ε * Real.log M) * Real.log M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (le_of_lt hε)) (le_of_lt hLpos)
    _ = ε * (Real.log M) ^ 2 := by ring

/-! ## 3. The diagonal of the dual polynomial with the smooth cutoff `Φ̃` -/

/-- `∑_n ‖c(n)‖² Φ̃(n/M)²/n`: the diagonal of the dual Dirichlet polynomial
`∑_n c(n) n^{s-1} Φ̃(n/M)` grouped by `n = j₁j₂` (see `dualDP2_eq_sum_cCoef`). -/
noncomputable def smoothDiag (α M : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / M)) ^ 2 / (n : ℝ)

/-- The smooth diagonal is at least the sharp `lem8Sum` at the smaller cutoff `M/2`, because
`Φ̃ = 1` on `(0,1/2]`. -/
lemma smoothDiag_lower {α M : ℝ} (hM : 0 < M) : lem8Sum α (M / 2) ≤ smoothDiag α M := by
  unfold lem8Sum smoothDiag
  have hhalf : ∀ n ∈ Finset.Icc 1 ⌊M / 2⌋₊, PhiTilde ((n : ℝ) / M) = 1 := by
    intro n hn
    obtain ⟨hn1, hnk⟩ := Finset.mem_Icc.1 hn
    have hn1' : (1 : ℕ) ≤ n := hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1'
    have hk : (n : ℝ) ≤ M / 2 := by
      have h1 : ((⌊M / 2⌋₊ : ℕ) : ℝ) ≤ M / 2 := Nat.floor_le (by linarith)
      have h2 : (n : ℝ) ≤ ((⌊M / 2⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnk
      linarith
    refine PhiTilde_eq_one (by positivity) ?_
    rw [div_le_iff₀ hM]
    linarith
  have hcongr : ∑ n ∈ Finset.Icc 1 ⌊M / 2⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ)
      = ∑ n ∈ Finset.Icc 1 ⌊M / 2⌋₊,
          ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / M)) ^ 2 / (n : ℝ) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hhalf n hn]; ring
  rw [hcongr]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono (by linarith))⟩
  · intro n hn _
    have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.1 hn).1
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1 : 0 ≤ ‖cCoef α n‖ ^ 2 := by positivity
    have h2 : 0 ≤ (PhiTilde ((n : ℝ) / M)) ^ 2 := sq_nonneg _
    exact div_nonneg (mul_nonneg h1 h2) (le_of_lt hpos)

/-- The smooth diagonal is at most the sharp `lem8Sum` at the larger cutoff `2M`, because
`Φ̃ = 0` beyond `2` and `0 ≤ Φ̃ ≤ 1`. -/
lemma smoothDiag_upper {α M : ℝ} : smoothDiag α M ≤ lem8Sum α (2 * M) := by
  unfold smoothDiag lem8Sum
  refine Finset.sum_le_sum (fun n hn => ?_)
  have hn1 : (1 : ℕ) ≤ n := (Finset.mem_Icc.1 hn).1
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq : (PhiTilde ((n : ℝ) / M)) ^ 2 ≤ 1 := by
    have h1 := PhiTilde_nonneg ((n : ℝ) / M)
    have h2 := PhiTilde_le_one ((n : ℝ) / M)
    nlinarith
  have hnn : 0 ≤ ‖cCoef α n‖ ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hpos]
  nlinarith

/-- **Lemma 8 with the smooth cutoff** (the form the dual route uses), from the sharp
`Lemma8Hyp` alone: `∑_{n} ‖c(n)‖²Φ̃(n/M)²/n = (1+o(1))(log M)²`. -/
theorem smooth_lem8 {α : ℝ} (h8 : Lemma8Hyp α) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 3 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      |smoothDiag α M - (Real.log M) ^ 2| ≤ ε * (Real.log M) ^ 2 := by
  intro ε hε
  set ε₁ : ℝ := min ε 1 with hε₁def
  have hε₁pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁le : ε₁ ≤ ε := min_le_left _ _
  have hε₁le1 : ε₁ ≤ 1 := min_le_right _ _
  set δ : ℝ := ε₁ / 4 with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  have hδle : δ ≤ 1 / 2 := by rw [hδdef]; linarith
  obtain ⟨U₀, hU₀pos, hU₀⟩ := h8 δ hδpos
  obtain ⟨M₁, hM₁1, hM₁⟩ := log_sq_mul_close δ hδpos
  refine ⟨max 3 (max (2 * max U₀ 1) M₁), le_max_left _ _, ?_⟩
  intro M hM
  have hM3 : 3 ≤ M := le_trans (le_max_left _ _) hM
  have hM2U : 2 * max U₀ 1 ≤ M := by
    have h : 2 * max U₀ 1 ≤ max 3 (max (2 * max U₀ 1) M₁) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hMM₁ : M₁ ≤ M := by
    have h : M₁ ≤ max 3 (max (2 * max U₀ 1) M₁) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hU₁ : 1 ≤ max U₀ 1 := le_max_right _ _
  have hU₀le : U₀ ≤ max U₀ 1 := le_max_left _ _
  have hMhalf : M / 2 = (1 / 2) * M := by ring
  have hU₀half : U₀ ≤ M / 2 := by linarith
  have hU₀2M : U₀ ≤ 2 * M := by linarith
  -- the sandwich
  have hlo : lem8Sum α (M / 2) ≤ smoothDiag α M := smoothDiag_lower hMpos
  have hhi : smoothDiag α M ≤ lem8Sum α (2 * M) := smoothDiag_upper
  -- the two applications of Lemma 8
  have h1 := abs_le.1 (hU₀ (M / 2) hU₀half)
  have h2 := abs_le.1 (hU₀ (2 * M) hU₀2M)
  -- the log comparisons at c = 1/2 and c = 2
  have hc1 : |(Real.log (M / 2)) ^ 2 - (Real.log M) ^ 2| ≤ δ * (Real.log M) ^ 2 := by
    have h := hM₁ M (1 / 2) hMM₁ (le_refl _) (by norm_num)
    rwa [← hMhalf] at h
  have hc2 : |(Real.log (2 * M)) ^ 2 - (Real.log M) ^ 2| ≤ δ * (Real.log M) ^ 2 :=
    hM₁ M 2 hMM₁ (by norm_num) (le_refl _)
  have hLnn : 0 ≤ (Real.log M) ^ 2 := sq_nonneg _
  have hc1' := abs_le.1 hc1
  have hc2' := abs_le.1 hc2
  have hδnn : (0 : ℝ) ≤ 1 - δ := by linarith
  -- lower bound
  have hAL : (1 - δ) * (Real.log M) ^ 2 ≤ (Real.log (M / 2)) ^ 2 := by linarith [hc1'.1]
  have hSlo1 : (1 - δ) * (Real.log (M / 2)) ^ 2 ≤ lem8Sum α (M / 2) := by linarith [h1.1]
  have hSlo2 : (1 - δ) * ((1 - δ) * (Real.log M) ^ 2) ≤ (1 - δ) * (Real.log (M / 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left hAL hδnn
  have hSlo : (1 - δ) ^ 2 * (Real.log M) ^ 2 ≤ smoothDiag α M := by
    have hring : (1 - δ) * ((1 - δ) * (Real.log M) ^ 2) = (1 - δ) ^ 2 * (Real.log M) ^ 2 := by
      ring
    linarith [hSlo1, hSlo2, hlo, hring]
  -- upper bound
  have hBL : (Real.log (2 * M)) ^ 2 ≤ (1 + δ) * (Real.log M) ^ 2 := by linarith [hc2'.2]
  have hShi1 : lem8Sum α (2 * M) ≤ (1 + δ) * (Real.log (2 * M)) ^ 2 := by linarith [h2.2]
  have hShi2 : (1 + δ) * (Real.log (2 * M)) ^ 2 ≤ (1 + δ) * ((1 + δ) * (Real.log M) ^ 2) :=
    mul_le_mul_of_nonneg_left hBL (by linarith)
  have hShi : smoothDiag α M ≤ (1 + δ) ^ 2 * (Real.log M) ^ 2 := by
    have hring : (1 + δ) * ((1 + δ) * (Real.log M) ^ 2) = (1 + δ) ^ 2 * (Real.log M) ^ 2 := by
      ring
    linarith [hShi1, hShi2, hhi, hring]
  -- arithmetic: (1-δ)² ≥ 1-ε₁ and (1+δ)² ≤ 1+ε₁
  have h1m : 1 - ε₁ ≤ (1 - δ) ^ 2 := by rw [hδdef]; nlinarith
  have h1p : (1 + δ) ^ 2 ≤ 1 + ε₁ := by rw [hδdef]; nlinarith [hε₁le1]
  have hεL : ε₁ * (Real.log M) ^ 2 ≤ ε * (Real.log M) ^ 2 :=
    mul_le_mul_of_nonneg_right hε₁le hLnn
  have hstep1 : (1 - ε₁) * (Real.log M) ^ 2 ≤ (1 - δ) ^ 2 * (Real.log M) ^ 2 :=
    mul_le_mul_of_nonneg_right h1m hLnn
  have hstep2 : (1 + δ) ^ 2 * (Real.log M) ^ 2 ≤ (1 + ε₁) * (Real.log M) ^ 2 :=
    mul_le_mul_of_nonneg_right h1p hLnn
  rw [abs_le]
  constructor <;> linarith [hSlo, hShi, hstep1, hstep2, hεL]

/-- **Lemma 8 with the smooth cutoff, explicit error form** (the hypothesis `hs8`):
`∑_n ‖c(n)‖²Φ̃(n/M)²/n = (log M)² + O(1 + log M)`.  This is the form the
*two-cutoff difference* needs: the `∀ε∃U₀` form of `Lemma8Hyp` does not telescope. -/
theorem smooth_diag_explicit {α : ℝ}
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ M : ℝ, 3 ≤ M →
      |smoothDiag α M - (Real.log M) ^ 2| ≤ C' * (1 + Real.log M) := by
  obtain ⟨C, hCpos, hC⟩ := hs8
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨4 * C + 8, by linarith, ?_⟩
  intro M hM3
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hL1 : 1 ≤ Real.log M := by
    have h3 : 1 < Real.log 3 := by
      have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      rwa [Real.log_exp] at h
    have h4 : Real.log 3 ≤ Real.log M := Real.log_le_log (by norm_num) hM3
    linarith
  have hLpos : 0 < Real.log M := by linarith
  have hLnn : 0 ≤ (Real.log M) ^ 2 := sq_nonneg _
  have hU1 : (1 : ℝ) ≤ M / 2 := by linarith
  have hU2 : (1 : ℝ) ≤ 2 * M := by linarith
  have h1 := abs_le.1 (hC (M / 2) hU1)
  have h2 := abs_le.1 (hC (2 * M) hU2)
  have hlo := smoothDiag_lower (α := α) hMpos
  have hhi := smoothDiag_upper (α := α) (M := M)
  -- logarithms of `M/2` and `2M`
  have hLhalf : Real.log (M / 2) = Real.log M - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hMpos) (by norm_num)]
  have hL2M : Real.log (2 * M) = Real.log 2 + Real.log M := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hMpos)]
  -- the two quadratic bounds
  have hA : (Real.log M) ^ 2 - 2 * Real.log 2 * Real.log M ≤ (Real.log (M / 2)) ^ 2 := by
    rw [hLhalf]; nlinarith [sq_nonneg (Real.log 2)]
  have hB : (Real.log (2 * M)) ^ 2 ≤ (Real.log M) ^ 2 + 3 * Real.log 2 * Real.log M := by
    rw [hL2M]
    nlinarith [hlog2pos, hlog2lt1, hL1, mul_le_mul_of_nonneg_left hL1 (le_of_lt hlog2pos)]
  have hSlo : (Real.log M) ^ 2 - 2 * Real.log 2 * Real.log M - C * (1 + Real.log M)
      ≤ smoothDiag α M := by
    have hh : C * (1 + Real.log (M / 2)) ≤ C * (1 + Real.log M) := by
      have : Real.log (M / 2) ≤ Real.log M := by rw [hLhalf]; linarith [hlog2pos]
      nlinarith [hCpos]
    linarith [h1.1, hlo]
  have hShi : smoothDiag α M ≤ (Real.log M) ^ 2 + 3 * Real.log 2 * Real.log M
      + C * (1 + Real.log (2 * M)) := by linarith [h2.2, hhi]
  have hlog2Mle : C * (1 + Real.log (2 * M)) ≤ 2 * C * (1 + Real.log M) := by
    have hle : 1 + Real.log (2 * M) ≤ 2 * (1 + Real.log M) := by rw [hL2M]; linarith
    nlinarith [hCpos]
  rw [abs_le]
  constructor <;> nlinarith [hSlo, hShi, hlog2Mle, hlog2pos, hlog2lt1, hL1, hCpos]



/-- The summand of the dual Dirichlet polynomial, as a function of the pair `(j₁,j₂)`. -/
noncomputable def dualTerm (α M t : ℝ) (p : ℕ × ℕ) : ℂ :=
  eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ)))) *
    ((((p.1 : ℝ) * (p.2 : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
    (PhiTilde ((p.1 : ℝ) * (p.2 : ℝ) / M) : ℂ)

/-- The **corrected** dual Dirichlet polynomial: the paper's `B′`, i.e. `D4.DualDP` with the
exponent `1 - s` replaced by `s - 1` (so that each term has modulus `n^{-1/2}`, not `n^{1/2}`). -/
noncomputable def DualDP2 (α M t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊, dualTerm α M t (j₁, j₂)

lemma sum_antidiag_eq_sum_divisors (n : ℕ) (hn : n ≠ 0) (g : ℕ → ℕ → ℂ) :
    ∑ p ∈ n.divisorsAntidiagonal, g p.1 p.2 = ∑ d ∈ n.divisors, g d (n / d) := by
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    exact Nat.fst_mem_divisors_of_mem_antidiagonal hp
  · intro p hp q hq hpq
    have hp' : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.1 hp).1
    have hq' : q.1 * q.2 = n := (Nat.mem_divisorsAntidiagonal.1 hq).1
    have hp1 : 0 < p.1 := by
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · rw [h, zero_mul] at hp'; omega
      · exact h
    have hpq' : p.1 = q.1 := hpq
    have h2 : p.2 = q.2 := by
      have heq : p.1 * p.2 = p.1 * q.2 := by
        calc p.1 * p.2 = n := hp'
          _ = q.1 * q.2 := hq'.symm
          _ = p.1 * q.2 := by rw [hpq']
      exact Nat.eq_of_mul_eq_mul_left hp1 heq
    exact Prod.ext hpq h2
  · intro d hd
    refine ⟨(d, n / d), ?_, rfl⟩
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn⟩
  · intro p hp
    have hp' : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.1 hp).1
    have hp1 : 0 < p.1 := by
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · rw [h, zero_mul] at hp'; omega
      · exact h
    have hdiv : n / p.1 = p.2 := by
      rw [← hp', mul_comm p.1 p.2]
      exact Nat.mul_div_left p.2 hp1
    rw [hdiv]

/-- **The regrouping of the dual polynomial**: grouping by `n = j₁j₂` turns the double sum over
pairs into a single sum over `n` with the coefficients `c(n) = ∑_{j₁j₂=n} e(-α(j₁+j₂)) = cCoef α n`
and amplitude `n^{s-1}`.  This is the bridge from the dual polynomial to `lem8Sum`; it fails for
`D4.DualDP`, whose amplitude is `n^{1/2}`. -/
theorem dualDP2_eq_sum_cCoef {α M t : ℝ} (hM : 0 < M) :
    DualDP2 α M t
      = ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          (cCoef α n) * ((n : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
            (PhiTilde ((n : ℝ) / M) : ℂ) := by
  have hKle : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have hKlt : 2 * M < ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (2 * M)
    exact this
  have hstep1 : DualDP2 α M t
      = ∑ p ∈ Finset.Icc 1 ⌊2 * M⌋₊ ×ˢ Finset.Icc 1 ⌊2 * M⌋₊, dualTerm α M t p := by
    unfold DualDP2
    rw [Finset.sum_product]
  have hstep2 : ∑ p ∈ Finset.Icc 1 ⌊2 * M⌋₊ ×ˢ Finset.Icc 1 ⌊2 * M⌋₊, dualTerm α M t p
      = ∑ p ∈ (Finset.Icc 1 ⌊2 * M⌋₊ ×ˢ Finset.Icc 1 ⌊2 * M⌋₊).filter
          (fun p => p.1 * p.2 ≤ ⌊2 * M⌋₊), dualTerm α M t p := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro p hp hne
    by_contra hcon
    push_neg at hcon
    have hcast : ((p.1 * p.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by push_cast; ring
    have hcon' : ⌊2 * M⌋₊ + 1 ≤ p.1 * p.2 := hcon
    have h2M : 2 * M < ((p.1 * p.2 : ℕ) : ℝ) := by
      have hle : ((⌊2 * M⌋₊ + 1 : ℕ) : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hcon'
      push_cast at hle
      linarith
    have hratio : 2 ≤ ((p.1 : ℝ) * (p.2 : ℝ)) / M := by
      rw [le_div_iff₀ hM]
      rw [hcast] at h2M
      linarith
    exact hne (by unfold dualTerm; rw [PhiTilde_eq_zero hratio]; simp)
  have hstep3 : ∑ p ∈ (Finset.Icc 1 ⌊2 * M⌋₊ ×ˢ Finset.Icc 1 ⌊2 * M⌋₊).filter
        (fun p => p.1 * p.2 ≤ ⌊2 * M⌋₊), dualTerm α M t p
      = ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ p ∈ n.divisorsAntidiagonal, dualTerm α M t p := by
    rw [← biUnion_antidiag ⌊2 * M⌋₊]
    rw [Finset.sum_biUnion (fun n _ m _ hnm => disjoint_antidiag hnm)]
  have hstep4 : ∀ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      ∑ p ∈ n.divisorsAntidiagonal, dualTerm α M t p
        = (cCoef α n) * ((n : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
            (PhiTilde ((n : ℝ) / M) : ℂ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn0 : n ≠ 0 := by omega
    have hterm : ∀ p ∈ n.divisorsAntidiagonal, dualTerm α M t p
        = eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ)))) *
          (((n : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1)) *
          (PhiTilde ((n : ℝ) / M) : ℂ) := by
      intro p hp
      have hp' : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.1 hp).1
      unfold dualTerm
      rw [show (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) by rw [← Nat.cast_mul, hp']]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_mul]
    have hcoef : ∑ p ∈ n.divisorsAntidiagonal, eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ))))
        = cCoef α n := by
      rw [sum_antidiag_eq_sum_divisors n hn0 (fun d e => eFun (-(α * ((d : ℝ) + (e : ℝ)))))]
      rfl
    rw [hcoef]
  rw [hstep1, hstep2, hstep3]
  exact Finset.sum_congr rfl hstep4



/-- The dual cutoff of Proposition 10: `M(t) = (t/2π)²/(δT)`. -/
noncomputable def dualCut (T t : ℝ) : ℝ := (t / (2 * Real.pi)) ^ 2 / (delta T * T)

lemma one_lt_log_three : 1 < Real.log 3 := by
  have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  rwa [Real.log_exp] at h

/-- **`log M(t) = log T + (2 log(t/T) − log(4π²) + ¼ log log T)`** on `t ∈ [T,2T]`: the increment
over `log T` is `O(log log T)`, uniformly on the window. -/
lemma dualCut_log {T t : ℝ} (hT : 3 ≤ T) (ht : t ∈ Set.Icc T (2 * T)) :
    Real.log (dualCut T t)
      = Real.log T + (2 * Real.log (t / T) - Real.log (4 * Real.pi ^ 2)
          + (1 / 4) * Real.log (Real.log T)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 < Real.log T := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT
    linarith [one_lt_log_three]
  have ht1 : T ≤ t := ht.1
  have htpos : (0 : ℝ) < t := by linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hbase : (0 : ℝ) < t / (2 * Real.pi) := by positivity
  have hden : (0 : ℝ) < delta T * T := by
    have := delta_pos (by linarith : (1 : ℝ) < T)
    positivity
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold dualCut
  rw [Real.log_div (ne_of_gt (pow_pos hbase 2)) (ne_of_gt hden), Real.log_pow]
  have hcut : Real.log (delta T * T) = Real.log T - (1 / 4) * Real.log (Real.log T) :=
    log_cutN hT0 hL1
  rw [hcut]
  have hlt : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
    Real.log_div (ne_of_gt htpos) (ne_of_gt h2pi)
  rw [hlt]
  have hlogt : Real.log t = Real.log T + Real.log (t / T) := by
    have := Real.log_div (ne_of_gt htpos) (ne_of_gt hT0)
    linarith
  have h2 : 2 * Real.log (2 * Real.pi) = Real.log (4 * Real.pi ^ 2) := by
    have hsq : (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 := by ring
    rw [hsq, Real.log_pow]
    norm_num
  rw [hlogt]
  linarith [h2]

/-- The bound on the increment: `|2log(t/T) − log(4π²) + ¼ log log T| ≤ A + ¼ log log T` with
`A = 2 log 2 + log(4π²)`. -/
lemma dualCut_log_inc {T t : ℝ} (hT : 3 ≤ T) (ht : t ∈ Set.Icc T (2 * T)) :
    |Real.log (dualCut T t) - Real.log T|
      ≤ 2 * Real.log 2 + Real.log (4 * Real.pi ^ 2)
        + (1 / 4) * Real.log (Real.log T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  rw [dualCut_log hT ht]
  have hrat1 : 1 ≤ t / T := by
    rw [le_div_iff₀ hT0]; linarith [ht.1]
  have hrat2 : t / T ≤ 2 := by
    rw [div_le_iff₀ hT0]; linarith [ht.2]
  have hpos : (0 : ℝ) < t / T := by linarith
  have hlo : 0 ≤ Real.log (t / T) := Real.log_nonneg hrat1
  have hhi : Real.log (t / T) ≤ Real.log 2 := Real.log_le_log hpos hrat2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log (4 * Real.pi ^ 2) := by
    apply Real.log_pos; nlinarith [Real.pi_gt_three]
  have hw : 0 ≤ Real.log (Real.log T) := by
    apply Real.log_nonneg
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT
    linarith [one_lt_log_three]
  have hupper : 2 * Real.log (t / T) - Real.log (4 * Real.pi ^ 2) + (1 / 4) * Real.log (Real.log T)
      ≤ 2 * Real.log 2 + Real.log (4 * Real.pi ^ 2) + (1 / 4) * Real.log (Real.log T) := by
    nlinarith [hlo, hhi, hc, hw, Real.pi_gt_three]
  have hlower : -(2 * Real.log 2 + Real.log (4 * Real.pi ^ 2) + (1 / 4) * Real.log (Real.log T))
      ≤ 2 * Real.log (t / T) - Real.log (4 * Real.pi ^ 2) + (1 / 4) * Real.log (Real.log T) := by
    nlinarith [hlo, hhi, hc, hw]
  rw [abs_le]
  constructor
  · have : Real.log T + (2 * Real.log (t / T) - Real.log (4 * Real.pi ^ 2)
        + (1 / 4) * Real.log (Real.log T)) - Real.log T
        = 2 * Real.log (t / T) - Real.log (4 * Real.pi ^ 2) + (1 / 4) * Real.log (Real.log T) := by
      ring
    linarith [hlower, this]
  · have : Real.log T + (2 * Real.log (t / T) - Real.log (4 * Real.pi ^ 2)
        + (1 / 4) * Real.log (Real.log T)) - Real.log T
        = 2 * Real.log (t / T) - Real.log (4 * Real.pi ^ 2) + (1 / 4) * Real.log (Real.log T) := by
      ring
    linarith [hupper, this]

/-- **`(log M(t))² = (1+o(1))(log T)²`, uniformly for `t ∈ [T,2T]`**, where `M(t) = (t/2π)²/(δT)`
is Proposition 10's dual cutoff.  This is the "`log²M ≈ log²T`" step: `log M(t) − log T` is
`2log(t/T) − log(4π²) + ¼ log log T = O(log log T)`, so the squared logs differ by
`O(log T · log log T) = o((log T)²)`. -/
theorem log_sq_dualCut (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ, t ∈ Set.Icc T (2 * T) →
      |(Real.log (dualCut T t)) ^ 2 - (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2 := by
  set ε₁ : ℝ := min ε 1 with hε₁def
  have hε₁pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁le : ε₁ ≤ ε := min_le_left _ _
  have hε₁le1 : ε₁ ≤ 1 := min_le_right _ _
  set A : ℝ := 2 * Real.log 2 + Real.log (4 * Real.pi ^ 2) with hAdef
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcpos : 0 < Real.log (4 * Real.pi ^ 2) := by
    apply Real.log_pos; nlinarith [Real.pi_gt_three]
  have hApos : 0 < A := by rw [hAdef]; linarith
  -- eventual facts
  have ev1 : ∀ᶠ T : ℝ in Filter.atTop, 4 * A ≤ Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (4 * A)
  have ev2 : ∀ᶠ T : ℝ in Filter.atTop, Real.log (Real.log T) ≤ (ε₁ / 2) * Real.log T := by
    have hdiv : ∀ᶠ T : ℝ in Filter.atTop,
        Real.log (Real.log T) / Real.log T < ε₁ / 2 :=
      tendsto_log_log_div.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hdiv, eventually_gt_atTop (1 : ℝ)] with T h hT
    have hL : 0 < Real.log T := Real.log_pos hT
    rw [div_lt_iff₀ hL] at h
    linarith
  have ev3 : ∀ᶠ T : ℝ in Filter.atTop, (3 : ℝ) ≤ T := eventually_ge_atTop 3
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨max T₀ 3, le_max_right _ _, ?_⟩
  intro T hT t ht
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT₀' : T₀ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hw1, hw2, -⟩ := hT₀ T hT₀'
  have hL1 : 1 ≤ Real.log T := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT3
    linarith [one_lt_log_three]
  have hLpos : 0 < Real.log T := by linarith
  set w : ℝ := Real.log (Real.log T) with hwdef
  have hw0 : 0 ≤ w := le_trans (by linarith : (0 : ℝ) ≤ 4 * A) hw1
  -- the increment
  have hinc := dualCut_log hT3 ht
  have hbound := dualCut_log_inc hT3 ht
  rw [← hwdef] at hbound
  have hupper : |Real.log (dualCut T t) - Real.log T| ≤ w / 2 := by
    have : A ≤ w / 4 := by linarith
    linarith [hAdef]
  have hwL : w ≤ Real.log T := by
    have h2 : (ε₁ / 2) * Real.log T ≤ 1 * Real.log T := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hLpos); linarith
    linarith
  have hkey : (Real.log (dualCut T t)) ^ 2 - (Real.log T) ^ 2
      = (Real.log (dualCut T t) - Real.log T)
        * (2 * Real.log T + (Real.log (dualCut T t) - Real.log T)) := by ring
  rw [hkey, abs_mul]
  have h2L : |2 * Real.log T + (Real.log (dualCut T t) - Real.log T)| ≤ 2 * Real.log T + w / 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.1 hupper, neg_abs_le (Real.log (dualCut T t) - Real.log T)]
  have hstep : |Real.log (dualCut T t) - Real.log T|
      * |2 * Real.log T + (Real.log (dualCut T t) - Real.log T)|
      ≤ (w / 2) * (2 * Real.log T + w / 2) := by
    apply mul_le_mul hupper h2L (abs_nonneg _) (by linarith)
  have hwle : w ≤ (ε₁ / 2) * Real.log T := hw2
  have hεL : ε₁ * (Real.log T) ^ 2 ≤ ε * (Real.log T) ^ 2 :=
    mul_le_mul_of_nonneg_right hε₁le (sq_nonneg _)
  nlinarith [hstep, hwle, hw0, hLpos, hεL, hε₁le1, sq_nonneg w]


theorem smooth_diag_dualCut {α : ℝ}
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
      t ∈ Set.Icc T (2 * T) →
      |smoothDiag α (dualCut T t) - (Real.log T) ^ 2| ≤ ε * (Real.log T) ^ 2 := by
  intro ε hε
  obtain ⟨C', hC'pos, hC'⟩ := smooth_diag_explicit hs8
  set A : ℝ := 2 * Real.log 2 + Real.log (4 * Real.pi ^ 2) with hAdef
  have hApos : 0 < A := by
    rw [hAdef]
    have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log (4 * Real.pi ^ 2) := by
      apply Real.log_pos; nlinarith [Real.pi_gt_three]
    linarith
  have ev1 : ∀ᶠ T : ℝ in Filter.atTop, 4 * A ≤ Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (4 * A)
  have ev2 : ∀ᶠ T : ℝ in Filter.atTop, Real.log (Real.log T) ≤ (1 / 2) * Real.log T := by
    have hdiv : ∀ᶠ T : ℝ in Filter.atTop,
        Real.log (Real.log T) / Real.log T < 1 / 2 :=
      tendsto_log_log_div.eventually (eventually_lt_nhds (by norm_num))
    filter_upwards [hdiv, eventually_gt_atTop (1 : ℝ)] with T h hT
    have hL : 0 < Real.log T := Real.log_pos hT
    rw [div_lt_iff₀ hL] at h
    linarith
  have ev3 : ∀ᶠ T : ℝ in Filter.atTop, (3 : ℝ) ≤ T := eventually_ge_atTop 3
  have ev4 : ∀ᶠ T : ℝ in Filter.atTop, max 4 (6 * C' / ε) ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and (ev3.and ev4)))
  obtain ⟨T₁, -, hT₁⟩ := log_sq_dualCut (ε / 2) (by linarith)
  refine ⟨max (max S₀ T₁) 3, le_max_right _ _, ?_⟩
  intro T hT t ht
  have hTS : S₀ ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)
  have hTT₁ : T₁ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  obtain ⟨hw1, hw2, -, hw4⟩ := hS₀ T hTS
  have hL1 : 1 ≤ Real.log T := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT3
    linarith [one_lt_log_three]
  have hLpos : 0 < Real.log T := by linarith
  set w : ℝ := Real.log (Real.log T) with hwdef
  have hw0 : 0 ≤ w := le_trans (by linarith : (0 : ℝ) ≤ 4 * A) hw1
  have hbound := dualCut_log_inc hT3 ht
  rw [← hwdef] at hbound
  rw [← hAdef] at hbound
  obtain ⟨hb1, hb2⟩ := abs_le.1 hbound
  have hL4 : 4 ≤ Real.log T := le_trans (le_max_left _ _) hw4
  have hMpos : 0 < dualCut T t := by
    unfold dualCut
    apply div_pos (pow_pos (div_pos (by linarith [ht.1] : (0 : ℝ) < t) (by positivity)) 2)
    have hd : 0 < delta T := delta_pos (by linarith : (1 : ℝ) < T)
    positivity
  have hlogMlo : 3 ≤ Real.log (dualCut T t) := by nlinarith [hb1, hw1, hw2, hL4]
  have hMc : 3 ≤ dualCut T t := by
    have hexp : Real.exp 3 ≤ dualCut T t := by
      have h := Real.exp_le_exp.2 hlogMlo
      rwa [Real.exp_log hMpos] at h
    have h34 : (3 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hp : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith [h1]
    linarith
  have hlogMhi : Real.log (dualCut T t) ≤ 2 * Real.log T := by nlinarith [hb2, hw1, hw2, hL1]
  have hlogMhi2 : 1 + Real.log (dualCut T t) ≤ 3 * Real.log T := by linarith
  obtain ⟨hA1, hA2⟩ := abs_le.1 (hC' (dualCut T t) hMc)
  obtain ⟨hB1, hB2⟩ := abs_le.1 (hT₁ T hTT₁ t ht)
  have hCb : C' * (1 + Real.log (dualCut T t)) ≤ (ε / 2) * (Real.log T) ^ 2 := by
    have hk1 : 1 + Real.log (dualCut T t) ≤ 3 * Real.log T := hlogMhi2
    have h6 : 6 * C' ≤ ε * Real.log T := by
      have h := (div_le_iff₀ hε).1 (le_trans (le_max_right _ _) hw4)
      linarith [h]
    have hk2 : C' * (3 * Real.log T) ≤ (ε / 2) * (Real.log T) ^ 2 := by
      nlinarith [h6, hLpos, hC'pos, hε]
    linarith [mul_le_mul_of_nonneg_left hk1 (le_of_lt hC'pos), hk2]
  have hid : ε * (Real.log T) ^ 2 = 2 * ((ε / 2) * (Real.log T) ^ 2) := by ring
  rw [abs_le]
  constructor <;> linarith [hA1, hA2, hB1, hB2, hCb, hid]



/-- On the critical line the gamma factor has modulus `1`: `‖χ(1/2+it)‖ = 1`.  (Risk R1's cheap
half: it needs only `Γ(z)Γ(1−z) = π/sin(πz)` and `Γ(z̄) = conj Γ(z)`, both in Mathlib — no Stirling
asymptotics.)  This is what turns `‖χ(1/2+it)² B′‖` into `‖B′‖` in the paper's Proposition 10. -/
theorem norm_chi_critical (t : ℝ) : ‖chi (1 / 2 + (t : ℂ) * Complex.I)‖ = 1 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hsdef
  set x : ℝ := Real.pi * t / 2 with hxdef
  have hsre : s.re = 1 / 2 := by simp [hsdef]
  have hs1re : (s - 1).re = -(1 / 2) := by simp [hsdef]; norm_num
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcosh : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  -- `‖2^s‖² = 2`
  have h2 : ‖(2 : ℂ) ^ s‖ ^ 2 = 2 := by
    have hcast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) s, hsre]
    have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by rw [Real.sqrt_eq_rpow]
    rw [hsqrt, Real.sq_sqrt (by norm_num)]
  -- `‖π^(s-1)‖² = π⁻¹`
  have hpi2 : ‖(Real.pi : ℂ) ^ (s - 1)‖ ^ 2 = (Real.pi)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi (s - 1), hs1re]
    have hs : (Real.pi : ℝ) ^ (-(1 / 2) : ℝ) = (Real.sqrt Real.pi)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hpi), Real.sqrt_eq_rpow]
    rw [hs, inv_pow, Real.sq_sqrt (le_of_lt hpi)]
  -- `‖Γ(1-s)‖² = π/cosh(πt)`
  have hG : ‖Complex.Gamma (1 - s)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
    have h1s : (1 : ℂ) - s = (1 / 2 : ℂ) - (t : ℂ) * Complex.I := by rw [hsdef]; ring
    rw [h1s]
    have harg : (Real.pi : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
        = ((Real.pi / 2 : ℝ) : ℂ) - ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hsin : Complex.sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I))
        = ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
      rw [harg, Complex.sin_sub, Complex.cos_mul_I, Complex.sin_mul_I]
      rw [show Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by
            rw [← Complex.ofReal_sin, Real.sin_pi_div_two]]
      rw [show Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) by
            rw [← Complex.ofReal_cos, Real.cos_pi_div_two]]
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      push_cast
      ring
    have hprod : Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
        * Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
        = ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
      have h := Complex.Gamma_mul_Gamma_one_sub ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
      have h1 : (1 : ℂ) - ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
          = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by ring
      rw [h1, hsin] at h
      rw [h]
      push_cast
      ring
    have hcj : (starRingEnd ℂ) ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
        = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;>
        simp [Complex.conj_re, Complex.conj_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have hconj : (starRingEnd ℂ) (Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I))
        = Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← Complex.Gamma_conj ((1 / 2 : ℂ) - (t : ℂ) * Complex.I), hcj]
    have hsq : ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ^ 2
        = ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)
            * (starRingEnd ℂ) (Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * Complex.I))‖ := by
      rw [Complex.norm_mul, Complex.norm_conj]; ring
    rw [hsq, hconj, hprod]
    simp only [Complex.norm_real]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- `‖sin(πs/2)‖² = cosh(πt)/2`
  have hsin2 : ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖ ^ 2
      = (1 / 2) * Real.cosh (Real.pi * t) := by
    have harg2 : (Real.pi : ℂ) * s / 2
        = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hsdef]; push_cast; ring
    have hsinval : Complex.sin ((Real.pi : ℂ) * s / 2)
        = ((Real.sqrt 2 / 2 * Real.cosh x : ℝ) : ℂ)
          + ((Real.sqrt 2 / 2 * Real.sinh x : ℝ) : ℂ) * Complex.I := by
      rw [harg2, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
      rw [show Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by
            rw [← Complex.ofReal_sin, Real.sin_pi_div_four]]
      rw [show Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by
            rw [← Complex.ofReal_cos, Real.cos_pi_div_four]]
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← hxdef]
      push_cast
      ring
    have habs : ∀ a b : ℝ, ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [hsinval, habs]
    have h2x : 2 * x = Real.pi * t := by rw [hxdef]; ring
    have hsqrt : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hc : Real.cosh (2 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := Real.cosh_two_mul x
    have hc2 : Real.cosh (Real.pi * t) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
      rw [← h2x, hc]
    nlinarith [hsqrt, hc2]
  -- combine
  have hmul : ‖chi s‖ ^ 2 = 1 := by
    have hfac : ‖chi s‖ ^ 2
        = ‖(2 : ℂ) ^ s‖ ^ 2 * ‖(Real.pi : ℂ) ^ (s - 1)‖ ^ 2
          * ‖Complex.sin ((Real.pi : ℂ) * s / 2)‖ ^ 2 * ‖Complex.Gamma (1 - s)‖ ^ 2 := by
      unfold chi
      rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul]
      ring
    rw [hfac, h2, hpi2, hsin2, hG]
    have hc : Real.cosh (Real.pi * t) ≠ 0 := ne_of_gt hcosh
    have hp : (Real.pi : ℝ) ≠ 0 := ne_of_gt hpi
    field_simp
  have hnn : 0 ≤ ‖chi s‖ := norm_nonneg _
  rcases sq_eq_one_iff.1 hmul with h | h
  · exact h
  · rw [h] at hnn; norm_num at hnn

lemma DualDP2_eq_zero {α M t : ℝ} (hM0 : 0 < M) (hM : 2 * M < 1) : DualDP2 α M t = 0 := by
  unfold DualDP2
  refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun j₂ hj₂ => ?_
  have hj₁' : (1 : ℕ) ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
  have hj₂' : (1 : ℕ) ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
  have h1 : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁'
  have h2 : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj₂'
  have hprod : (1 : ℝ) ≤ (j₁ : ℝ) * (j₂ : ℝ) := by nlinarith
  have hratio : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / M := by
    rw [le_div_iff₀ hM0]; nlinarith
  unfold dualTerm
  rw [PhiTilde_eq_zero hratio]
  simp

/-! ## Theorem 5 with the corrected dual polynomial -/

/-- **Proposition 10's (9)-step with the correct error term.**  From the approximate functional
equation with the *correct* dual polynomial (`DualDP2`, modulus `n^{-1/2}`) we get
`B = χ(1/2+it)² B′ + O((δT)^{-1/2} t^ε)`, i.e. the paper's displayed `O_ε(T^{-1/2+ε})` is off by
`δ^{-1/2}`.  `‖χ(1/2+it)‖ = 1` is used via `norm_chi_critical`.

The error is stated as `C(cutN T)^{-1/2}t^ε + C(cutX T)^{-1/2}t^ε`; since `cutX T = 10T² ≫ cutN T`
for large `T`, the second term is absorbed into the first. -/
theorem B_eq_chi_dualDP2 {α : ℝ} {C h ε : ℝ}
    (hdual : ∀ (t : ℝ), 2 ≤ t → ∀ (N M : ℝ), h ≤ N → h ≤ M →
      N * M = (t / (2 * Real.pi)) ^ 2 →
      ‖Zsq α t - DP α N t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP2 α M t‖
        ≤ C * N ^ (-(1 / 2 : ℝ)) * t ^ ε)
    {T t : ℝ} (hT : 1 < T) (ht2 : 2 ≤ t) (hd : 0 < delta T)
    (hN : h ≤ cutN T) (hM : h ≤ dualCut T t)
    (hX : h ≤ (t / (2 * Real.pi)) ^ 2 / cutX T) (hX' : h ≤ cutX T)
    (hM2 : 2 * ((t / (2 * Real.pi)) ^ 2 / cutX T) < 1) :
    ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP2 α (dualCut T t) t‖
      ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε + C * (cutX T) ^ (-(1 / 2 : ℝ)) * t ^ ε := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hcut : (0 : ℝ) < cutN T := cutN_pos hT
  have hcutX : (0 : ℝ) < cutX T := by
    unfold cutX; positivity
  have hdT : delta T * T ≠ 0 := by positivity
  have hprod₁ : cutN T * dualCut T t = (t / (2 * Real.pi)) ^ 2 := by
    unfold dualCut cutN
    field_simp
  have hprod₂ : cutX T * ((t / (2 * Real.pi)) ^ 2 / cutX T) = (t / (2 * Real.pi)) ^ 2 := by
    have hne : cutX T ≠ 0 := ne_of_gt hcutX
    field_simp
  obtain ⟨e₁, he₁⟩ : ∃ e, e = Zsq α t - DP α (cutN T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP2 α (dualCut T t) t := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, e = Zsq α t - DP α (cutX T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2
        * DualDP2 α ((t / (2 * Real.pi)) ^ 2 / cutX T) t := ⟨_, rfl⟩
  have hb₁ : ‖e₁‖ ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε := by
    rw [he₁]; exact hdual t ht2 _ _ hN hM hprod₁
  have hb₂ : ‖e₂‖ ≤ C * (cutX T) ^ (-(1 / 2 : ℝ)) * t ^ ε := by
    rw [he₂]; exact hdual t ht2 _ _ hX' hX hprod₂
  have hzero : DualDP2 α ((t / (2 * Real.pi)) ^ 2 / cutX T) t = 0 := by
    refine DualDP2_eq_zero ?_ hM2
    have : (0 : ℝ) ≤ (t / (2 * Real.pi)) ^ 2 := sq_nonneg _
    positivity
  have hid : B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP2 α (dualCut T t) t
      = e₁ - e₂ - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2
          * DualDP2 α ((t / (2 * Real.pi)) ^ 2 / cutX T) t := by
    rw [he₁, he₂, B]; ring
  rw [hid, hzero, mul_zero, sub_zero]
  refine le_trans (norm_sub_le _ _) ?_
  linarith


/-! ## Axiom check -/

#print axioms D4.smooth_lem8
#print axioms D4.smooth_diag_explicit
#print axioms D4.dualDP2_eq_sum_cCoef
#print axioms D4.log_sq_dualCut
#print axioms D4.smooth_diag_dualCut
#print axioms D4.norm_chi_critical
#print axioms D4.B_eq_chi_dualDP2

end D4

end
