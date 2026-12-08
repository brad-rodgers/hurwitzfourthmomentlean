import All
open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

/-!
# D3 — the smooth form of Lemma 8

The dual mean square of Proposition 10 has diagonal
`∑_n (‖c(n)‖²/n) Φ̃(n/M)²`, i.e. Lemma 8's summand `‖c(n)‖²/n` against the **smooth** weight
`Φ̃(n/M)²`, while `Lemma8Hyp` (proved in `Lemma8.lean`) only delivers the **sharp** sum
`lem8Sum α U = ∑_{n ≤ U} ‖c(n)‖²/n`.  This file transfers the sharp estimate to the smooth one.

The mechanism is monotonicity of the weight, not analysis: `0 ≤ Φ̃ ≤ 1`, `Φ̃ = 1` on `(0, 1/2]` and
`Φ̃ = 0` on `[2, ∞)`, so for any nonnegative summand

`∑_{n ≤ M/2} a n  ≤  ∑_{n ≤ 2M} a n Φ̃(n/M)²  ≤  ∑_{n ≤ 2M} a n`,

and the two sharp sums are `lem8Sum α (M/2)` and `lem8Sum α (2M)`.  Comparing `log²(M/2)`,
`log²M`, `log²(2M)` costs `O(log M)`, which is absorbed by either form of the hypothesis.

Two transfers are proved:

* `smooth_lem8_of_explicit` — from the **explicit-error** form
  `|lem8Sum α U − (log U)²| ≤ C(1 + log U)` (what the fixed
  choice `δ = (log T)^{-1/4}` needs), giving the same shape with a new constant;
* `smooth_lem8_of_Lemma8Hyp` — from `Lemma8Hyp α` as assumed (`∀ε∃U₀`), giving the smoothed
  `∀ε∃M₀` statement (constants change: `ε ↦ ε/16`).

Also proved: `smooth_sum_bounds` (the comparison with an abstract weight `φ`, the only hypotheses
being `0 ≤ φ ≤ 1` and `φ = 1` on `(0,1/2]`) and `lem8SumSmooth_mono` (monotone in the cutoff),
which lets a `t`-dependent cutoff be frozen to a fixed one.

Section 4 pushes the transfer to the cutoff Proposition 10 actually uses,
`M t = (t/2π)²/(δ T)`: `log_cutM_eq` computes `log M t` exactly, `cutM_ge_four` shows `M t ≥ 4` on the
window (so the transfer applies), and `smooth_lem8_cutoff` concludes
`|∑_n (‖c(n)‖²/n) Φ̃(n/M t)² − (log T)²| ≤ ε (log T)²` for all `t ∈ [T,2T]` and all large `T`.

The summand is `‖c(n)‖²/n`, i.e. the diagonal of the paper's dual polynomial (modulus `n^{-1/2}`,
exponent `s-1`).  This does **not** match the repo's `D4.DualDP`, whose exponent is `1-s` (modulus
`n^{+1/2}`); nothing here refers to `DualDP`, so the two are
independent.  Only `M0`/`Assumed` are used, so `import Assumed` suffices if `All` is unavailable.
-/

namespace D4

/-! ## 1. The weight `Φ̃` -/

lemma smooth_PhiTilde_nonneg (x : ℝ) : 0 ≤ PhiTilde x := by
  unfold PhiTilde
  have := Phi_le_one x⁻¹
  linarith

lemma smooth_PhiTilde_le_one (x : ℝ) : PhiTilde x ≤ 1 := by
  unfold PhiTilde
  have := Phi_nonneg x⁻¹
  linarith

lemma PhiTilde_sq_nonneg (x : ℝ) : 0 ≤ PhiTilde x ^ 2 := sq_nonneg _

lemma PhiTilde_sq_le_one (x : ℝ) : PhiTilde x ^ 2 ≤ 1 := by
  have h := pow_le_pow_left₀ (smooth_PhiTilde_nonneg x) (smooth_PhiTilde_le_one x) 2
  simpa using h

/-- `Φ̃ = 1` on `(0, 1/2]` (the paper's hypothesis on `Φ`). -/
lemma smooth_PhiTilde_eq_one {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) : PhiTilde x = 1 := by
  have h2 : (2 : ℝ) ≤ x⁻¹ := by
    have h' := (inv_le_inv₀ (show (0 : ℝ) < 1 / 2 by norm_num) h0).mpr h
    simpa using h'
  unfold PhiTilde
  rw [Phi_eq_zero h2]
  ring

/-- `Φ̃` is nonincreasing on `(0, ∞)` (used by `lem8SumSmooth_mono`). -/
lemma Phi_antitone : Antitone Phi := by
  intro x y hxy
  unfold Phi
  exact Real.smoothTransition.monotone (by linarith)

lemma PhiTilde_antitoneOn : AntitoneOn PhiTilde (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hinv : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hy0 hx0).mpr hxy
  have h := Phi_antitone hinv
  unfold PhiTilde
  linarith

/-! ## 2. The smoothed Lemma-8 sum -/

/-- The diagonal of the dual Dirichlet polynomial, grouped by `n = j₁j₂` and smoothed by
`Φ̃(n/M)²`: `∑_n (‖c(n)‖²/n) Φ̃(n/M)²`, truncated where `Φ̃` vanishes. -/
def lem8SumSmooth (α M : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
    (‖cCoef α n‖ ^ 2 / (n : ℝ)) * (PhiTilde ((n : ℝ) / M)) ^ 2

/-- The diagonal summand is nonnegative. -/
lemma lem8_diag_nonneg (α : ℝ) (n : ℕ) : 0 ≤ ‖cCoef α n‖ ^ 2 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact div_nonneg (by positivity) (by positivity)

/-- **Sharp versus smooth, for an abstract weight.**

Let `φ ≥ 0`, `φ ≤ 1` and `φ = 1` on `(0, 1/2]` (a weight of "`Φ̃`-type": note that monotonicity of
`φ` is *not* used).  For `a ≥ 0` and `M > 0`,

`∑_{n ≤ M/2} a n  ≤  ∑_{n ≤ 2M} a n φ(n/M)  ≤  ∑_{n ≤ 2M} a n`.

Only the value of `φ` at `n/M` enters, so this covers `φ = Φ̃` and `φ = Φ̃²` alike. -/
theorem smooth_sum_bounds {φ : ℝ → ℝ} (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {M : ℝ} (hM : 0 < M)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hφone : ∀ x, 0 < x → x ≤ 1 / 2 → φ x = 1) :
    (∑ n ∈ Finset.Icc 1 ⌊M / 2⌋₊, a n) ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, a n * φ ((n : ℝ) / M)
      ∧ (∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, a n * φ ((n : ℝ) / M))
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, a n := by
  constructor
  · -- below `M/2` the weight is `1`
    have hsub : Finset.Icc 1 ⌊M / 2⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := by
      intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1, le_trans hn.2 (Nat.floor_mono (by linarith))⟩
    have hcongr : ∀ n ∈ Finset.Icc 1 ⌊M / 2⌋₊, a n * φ ((n : ℝ) / M) = a n := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.1
      have hle : (n : ℝ) ≤ (⌊M / 2⌋₊ : ℝ) := by exact_mod_cast hn.2
      have hhalf : (⌊M / 2⌋₊ : ℝ) ≤ M / 2 := Nat.floor_le (by linarith)
      have hnM : (n : ℝ) ≤ M / 2 := le_trans hle hhalf
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn1
      have hx0 : 0 < (n : ℝ) / M := div_pos hnpos hM
      have hx : (n : ℝ) / M ≤ 1 / 2 := by
        rw [div_le_iff₀ hM]
        linarith
      rw [hφone _ hx0 hx, mul_one]
    calc (∑ n ∈ Finset.Icc 1 ⌊M / 2⌋₊, a n)
        = ∑ n ∈ Finset.Icc 1 ⌊M / 2⌋₊, a n * φ ((n : ℝ) / M) :=
            (Finset.sum_congr rfl hcongr).symm
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, a n * φ ((n : ℝ) / M) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun x _ _ => mul_nonneg (ha x) (hφ0 _))
  · -- the weight is at most `1`
    refine Finset.sum_le_sum fun n _ => ?_
    exact mul_le_of_le_one_right (ha n) (hφ1 _)

/-- **Sharp versus smooth, pointwise in the cutoff.**  For `M > 0`,
`∑_{n ≤ M/2} ‖c(n)‖²/n  ≤  ∑_n (‖c(n)‖²/n) Φ̃(n/M)²  ≤  ∑_{n ≤ 2M} ‖c(n)‖²/n`.

No hypothesis on `α` is used: the comparison only needs `0 ≤ Φ̃ ≤ 1` and `Φ̃ = 1` on `(0,1/2]`. -/
theorem lem8SumSmooth_bounds (α : ℝ) {M : ℝ} (hM : 0 < M) :
    lem8Sum α (M / 2) ≤ lem8SumSmooth α M ∧ lem8SumSmooth α M ≤ lem8Sum α (2 * M) :=
  smooth_sum_bounds (φ := fun x => PhiTilde x ^ 2) (a := fun n => ‖cCoef α n‖ ^ 2 / (n : ℝ))
    (lem8_diag_nonneg α) hM (fun x => PhiTilde_sq_nonneg x) (fun x => PhiTilde_sq_le_one x)
    (fun x h0 h1 => by show PhiTilde x ^ 2 = 1; rw [smooth_PhiTilde_eq_one h0 h1]; ring)

/-- The smoothed diagonal is nonnegative. -/
lemma lem8SumSmooth_nonneg (α M : ℝ) : 0 ≤ lem8SumSmooth α M :=
  Finset.sum_nonneg fun n _ => mul_nonneg (lem8_diag_nonneg α n) (PhiTilde_sq_nonneg _)

/-- **The smoothed diagonal is nondecreasing in the cutoff** (the weight `Φ̃(n/M)` increases with
`M`).  This is what lets a `t`-dependent cutoff `M t` be replaced by a fixed one. -/
theorem lem8SumSmooth_mono {α : ℝ} {M M' : ℝ} (hM : 0 < M) (hMM' : M ≤ M') :
    lem8SumSmooth α M ≤ lem8SumSmooth α M' := by
  have hM' : 0 < M' := lt_of_lt_of_le hM hMM'
  have hsub : Finset.Icc 1 ⌊2 * M⌋₊ ⊆ Finset.Icc 1 ⌊2 * M'⌋₊ := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono (by linarith))⟩
  calc lem8SumSmooth α M
      ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
          (‖cCoef α n‖ ^ 2 / (n : ℝ)) * (PhiTilde ((n : ℝ) / M)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x _ _ => mul_nonneg (lem8_diag_nonneg α x) (PhiTilde_sq_nonneg _))
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
          (‖cCoef α n‖ ^ 2 / (n : ℝ)) * (PhiTilde ((n : ℝ) / M')) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn1
        have hxM : (0 : ℝ) < (n : ℝ) / M := div_pos hnpos hM
        have hxM' : (0 : ℝ) < (n : ℝ) / M' := div_pos hnpos hM'
        have hle : (n : ℝ) / M' ≤ (n : ℝ) / M := by
          have h1 : 1 / M' ≤ 1 / M := one_div_le_one_div_of_le hM hMM'
          have h2 := mul_le_mul_of_nonneg_left h1 hnpos.le
          simpa [div_eq_mul_inv] using h2
        have hanti := PhiTilde_antitoneOn (Set.mem_Ioi.2 hxM') (Set.mem_Ioi.2 hxM) hle
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (smooth_PhiTilde_nonneg _) hanti 2) (lem8_diag_nonneg α n)

/-! ## 3. The logarithm bookkeeping -/

lemma log_two_mul (M : ℝ) (hM : 0 < M) : Real.log (2 * M) = Real.log 2 + Real.log M :=
  Real.log_mul (by norm_num) (ne_of_gt hM)

lemma log_div_two (M : ℝ) (hM : 0 < M) : Real.log (M / 2) = Real.log M - Real.log 2 := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [div_eq_mul_inv, Real.log_mul (ne_of_gt hM) (inv_ne_zero h2), Real.log_inv]
  ring

/-- For `M` large: `log M ≥ 1` and `A log M ≤ c log²M` for any fixed `A`, `c > 0`. -/
lemma exists_logM_large {A c : ℝ} (hc : 0 < c) (_hA : 0 ≤ A) :
    ∃ M₀ : ℝ, 4 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      1 ≤ Real.log M ∧ A * Real.log M ≤ c * (Real.log M) ^ 2 := by
  have htend : Tendsto (fun M : ℝ => Real.log M) atTop atTop := Real.tendsto_log_atTop
  have hbig : ∀ᶠ M : ℝ in atTop, max 1 (A / c) ≤ Real.log M :=
    htend.eventually (eventually_ge_atTop (max 1 (A / c)))
  have h4 : ∀ᶠ M : ℝ in atTop, (4 : ℝ) ≤ M := eventually_ge_atTop 4
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hbig.and h4)
  refine ⟨max M₀ 4, le_max_right _ _, fun M hM => ?_⟩
  obtain ⟨h1, h2⟩ := hM₀ M (le_trans (le_max_left _ _) hM)
  have hlog1 : 1 ≤ Real.log M := le_trans (le_max_left _ _) h1
  have hlog2 : A / c ≤ Real.log M := le_trans (le_max_right _ _) h1
  refine ⟨hlog1, ?_⟩
  have hAc : A ≤ c * Real.log M := by
    have := (div_le_iff₀ hc).mp hlog2
    linarith
  have hpos : 0 ≤ Real.log M := le_trans zero_le_one hlog1
  calc A * Real.log M ≤ (c * Real.log M) * Real.log M := by
        exact mul_le_mul_of_nonneg_right hAc hpos
    _ = c * (Real.log M) ^ 2 := by ring

/-- `log M ≥ 1` once `M ≥ 4`. -/
lemma one_le_log_of_four_le {M : ℝ} (hM : 4 ≤ M) : 1 ≤ Real.log M := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpos : (0 : ℝ) < M := by linarith
  have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hM
  rw [h4] at hle
  linarith

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  linarith

lemma log_two_sq_le_one : (Real.log 2) ^ 2 ≤ 1 := by
  have h0 := log_two_pos
  have h1 := log_two_le_one
  nlinarith

/-- The `log²(2M)` bookkeeping, isolated so that `nlinarith` sees only four variables:
with `l = log 2`, `x = log M`, `C(1 + l + x) + ((l+x)² − x²) ≤ (2C+3)(1+x)` for `C > 0`,
`0 ≤ l ≤ 1`, `x ≥ 1`. -/
private lemma arith_up {C l x : ℝ} (hC : 0 < C) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 1 ≤ x) :
    C * (1 + (l + x)) + ((l + x) ^ 2 - x ^ 2) ≤ (2 * C + 3) * (1 + x) := by
  nlinarith [mul_nonneg hC.le (by linarith : (0 : ℝ) ≤ x), sq_nonneg l,
    mul_nonneg hC.le (sq_nonneg x)]

/-- The `log²(M/2)` bookkeeping: `(x² − (x−l)²) + C(1 + x − l) ≤ (2C+3)(1+x)`. -/
private lemma arith_lo {C l x : ℝ} (hC : 0 < C) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 1 ≤ x) :
    (x ^ 2 - (x - l) ^ 2) + C * (1 + (x - l)) ≤ (2 * C + 3) * (1 + x) := by
  nlinarith [mul_nonneg hC.le (by linarith : (0 : ℝ) ≤ x), sq_nonneg l,
    mul_nonneg hC.le (sq_nonneg x), sq_nonneg (x - l)]

/-- Relative-error bookkeeping above: `(ε/16)(l+x)² + ((l+x)² − x²) ≤ ε x²`. -/
private lemma arith_eps_up {e l x : ℝ} (he : 0 < e) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 1 ≤ x)
    (hgap : 2 * l * x + l ^ 2 ≤ (e / 4) * x ^ 2) :
    (e / 16) * (l + x) ^ 2 + ((l + x) ^ 2 - x ^ 2) ≤ e * x ^ 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : l ≤ x := le_trans hl1 hx
  have h4 : (l + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have step1 : (e / 16) * (l + x) ^ 2 ≤ (e / 4) * x ^ 2 := by
    have := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ e / 16)
    linarith
  have step2 : (l + x) ^ 2 - x ^ 2 = 2 * l * x + l ^ 2 := by ring
  nlinarith [step1, hgap, sq_nonneg x]

/-- Relative-error bookkeeping below: `(x² − (x−l)²) + (ε/16)(x−l)² ≤ ε x²`. -/
private lemma arith_eps_lo {e l x : ℝ} (he : 0 < e) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 1 ≤ x)
    (hgap : 2 * l * x ≤ (e / 4) * x ^ 2) :
    (x ^ 2 - (x - l) ^ 2) + (e / 16) * (x - l) ^ 2 ≤ e * x ^ 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : l ≤ x := le_trans hl1 hx
  have h4 : (x - l) ^ 2 ≤ x ^ 2 := by nlinarith
  have step : (e / 16) * (x - l) ^ 2 ≤ (e / 16) * x ^ 2 :=
    mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ e / 16)
  have step2 : x ^ 2 - (x - l) ^ 2 = 2 * l * x - l ^ 2 := by ring
  nlinarith [step, hgap, sq_nonneg l, sq_nonneg x]

/-- **Smooth Lemma 8 from the sharp estimate with an explicit error.**

If `|lem8Sum α U − (log U)²| ≤ C(1 + log U)` for all `U ≥ 1` (the form of Lemma 8 that
the fixed choice `δ = (log T)^{-1/4}` needs), then the `Φ̃²`-smoothed diagonal
satisfies the same shape of bound on `[4, ∞)`, with `C' = 2C + 3`. -/
theorem smooth_lem8_of_explicit {α : ℝ} {C : ℝ} (hC : 0 < C)
    (h8 : ∀ U : ℝ, 1 ≤ U → |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ M : ℝ, 4 ≤ M →
      |lem8SumSmooth α M - (Real.log M) ^ 2| ≤ C' * (1 + Real.log M) := by
  refine ⟨2 * C + 3, by linarith, fun M hM => ?_⟩
  have hMpos : (0 : ℝ) < M := by linarith
  have hlog1 : 1 ≤ Real.log M := one_le_log_of_four_le hM
  have hl0 : 0 ≤ Real.log 2 := log_two_pos.le
  have hl1 : Real.log 2 ≤ 1 := log_two_le_one
  have hMbounds := lem8SumSmooth_bounds (α := α) hMpos
  -- the sharp estimate at the two ends, with the logs expanded
  have hup : lem8Sum α (2 * M) - (Real.log 2 + Real.log M) ^ 2
      ≤ C * (1 + (Real.log 2 + Real.log M)) := by
    have h := (abs_le.1 (h8 (2 * M) (by linarith))).2
    rw [log_two_mul M hMpos] at h
    exact h
  have hlo : -(C * (1 + (Real.log M - Real.log 2)))
      ≤ lem8Sum α (M / 2) - (Real.log M - Real.log 2) ^ 2 := by
    have h := (abs_le.1 (h8 (M / 2) (by linarith))).1
    rw [log_div_two M hMpos] at h
    exact h
  have hub : lem8SumSmooth α M - (Real.log M) ^ 2 ≤ (2 * C + 3) * (1 + Real.log M) := by
    have h3 : lem8SumSmooth α M - (Real.log M) ^ 2
        ≤ C * (1 + (Real.log 2 + Real.log M))
          + ((Real.log 2 + Real.log M) ^ 2 - (Real.log M) ^ 2) := by
      linarith [hMbounds.2, hup]
    exact le_trans h3 (arith_up hC hl0 hl1 hlog1)
  have hlb : (Real.log M) ^ 2 - lem8SumSmooth α M ≤ (2 * C + 3) * (1 + Real.log M) := by
    have h3 : (Real.log M) ^ 2 - lem8SumSmooth α M
        ≤ ((Real.log M) ^ 2 - (Real.log M - Real.log 2) ^ 2)
          + C * (1 + (Real.log M - Real.log 2)) := by
      linarith [hMbounds.1, hlo]
    exact le_trans h3 (arith_lo hC hl0 hl1 hlog1)
  exact abs_le.2 ⟨by linarith, hub⟩

/-- **Smooth Lemma 8 from `Lemma8Hyp`** (the assumed `∀ε∃U₀` form).

For every `ε > 0` there is `M₀ ≥ 4` such that for `M ≥ M₀` the `Φ̃²`-smoothed diagonal is
`(log M)²` up to a relative error `ε`: the sharp hypothesis is applied at `U = M/2` and `U = 2M`,
and the `O(log M)` change in `log²` is absorbed below `ε log²M`. -/
theorem smooth_lem8_of_Lemma8Hyp {α : ℝ} (h8 : Lemma8Hyp α) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 4 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      |lem8SumSmooth α M - (Real.log M) ^ 2| ≤ ε * (Real.log M) ^ 2 := by
  intro ε hε
  obtain ⟨U₀, hU₀pos, hU₀⟩ := h8 (ε / 16) (by linarith)
  obtain ⟨M₁, -, hM₁⟩ :=
    exists_logM_large (A := 2 * Real.log 2 + (Real.log 2) ^ 2) (c := ε / 4) (by linarith) (by
      have h1 : (0 : ℝ) ≤ (Real.log 2) ^ 2 := sq_nonneg _
      have h2 := log_two_pos
      linarith)
  refine ⟨max (max M₁ (2 * U₀)) 4, le_max_right _ _, fun M hM => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  have hM2 : 2 * U₀ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
  have hM4 : (4 : ℝ) ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < M := by linarith
  obtain ⟨hlog1, hloggap⟩ := hM₁ M hM1
  have hl0 : 0 ≤ Real.log 2 := log_two_pos.le
  have hl1 : Real.log 2 ≤ 1 := log_two_le_one
  have hMbounds := lem8SumSmooth_bounds (α := α) hMpos
  have hup : lem8Sum α (2 * M) - (Real.log 2 + Real.log M) ^ 2
      ≤ (ε / 16) * (Real.log 2 + Real.log M) ^ 2 := by
    have h := (abs_le.1 (hU₀ (2 * M) (by linarith))).2
    rw [log_two_mul M hMpos] at h
    exact h
  have hlo : -((ε / 16) * (Real.log M - Real.log 2) ^ 2)
      ≤ lem8Sum α (M / 2) - (Real.log M - Real.log 2) ^ 2 := by
    have h := (abs_le.1 (hU₀ (M / 2) (by linarith))).1
    rw [log_div_two M hMpos] at h
    exact h
  have hgap1 : 2 * Real.log 2 * Real.log M ≤ (ε / 4) * (Real.log M) ^ 2 := by
    have h2 : 2 * Real.log 2 * Real.log M ≤ (2 * Real.log 2 + (Real.log 2) ^ 2) * Real.log M := by
      have := log_two_pos
      have := sq_nonneg (Real.log 2)
      nlinarith
    linarith [hloggap]
  have hgap2 : 2 * Real.log 2 * Real.log M + (Real.log 2) ^ 2 ≤ (ε / 4) * (Real.log M) ^ 2 := by
    have : (2 * Real.log 2 + (Real.log 2) ^ 2) * Real.log M
        = 2 * Real.log 2 * Real.log M + (Real.log 2) ^ 2 * Real.log M := by ring
    have hle : (Real.log 2) ^ 2 ≤ (Real.log 2) ^ 2 * Real.log M := by
      have h1 : (0 : ℝ) ≤ (Real.log 2) ^ 2 := sq_nonneg _
      nlinarith
    linarith [hloggap]
  have hub : lem8SumSmooth α M - (Real.log M) ^ 2 ≤ ε * (Real.log M) ^ 2 := by
    have h3 : lem8SumSmooth α M - (Real.log M) ^ 2
        ≤ (ε / 16) * (Real.log 2 + Real.log M) ^ 2
          + ((Real.log 2 + Real.log M) ^ 2 - (Real.log M) ^ 2) := by
      linarith [hMbounds.2, hup]
    exact le_trans h3 (arith_eps_up hε hl0 hl1 hlog1 hgap2)
  have hlb : (Real.log M) ^ 2 - lem8SumSmooth α M ≤ ε * (Real.log M) ^ 2 := by
    have h3 : (Real.log M) ^ 2 - lem8SumSmooth α M
        ≤ ((Real.log M) ^ 2 - (Real.log M - Real.log 2) ^ 2)
          + (ε / 16) * (Real.log M - Real.log 2) ^ 2 := by
      linarith [hMbounds.1, hlo]
    exact le_trans h3 (arith_eps_lo hε hl0 hl1 hlog1 hgap1)
  exact abs_le.2 ⟨by linarith, hub⟩

/-! ## 4. The diagonal at the cutoff of Proposition 10

`M t = (t/2π)²/(δ T)`: for `t ∈ [T, 2T]` this is `T/(4π²δ)` up to a factor `4`, and
`log M t = log T + O(log log T)`.  So on the whole window the smoothed diagonal is `(log T)²` up to
a relative `ε` — the form in which Proposition 10 consumes Lemma 8. -/

/-- `1 < log M` once `M > 4`. -/
lemma one_lt_log_of_four_lt {M : ℝ} (hM : 4 < M) : 1 < Real.log M := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) hM
  rw [h4] at this
  linarith

/-- **`log` of the dual cutoff.**  `log((t/2π)²/(δT)) = 2log t − 2log(2π) − log T + ¼loglog T`. -/
lemma log_cutM_eq {T t : ℝ} (hT1 : 1 < T) (ht : 0 < t) (hlogT : 1 < Real.log T) :
    Real.log ((t / (2 * Real.pi)) ^ 2 / (cutN T))
      = 2 * Real.log t - 2 * Real.log (2 * Real.pi) - Real.log T
        + (1 / 4) * Real.log (Real.log T) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT0 : (0 : ℝ) < T := by linarith
  have hcutN : 0 < cutN T := cutN_pos hT1
  have htp : 0 < t / (2 * Real.pi) := div_pos ht hpi
  rw [Real.log_div (ne_of_gt (pow_pos htp 2)) (ne_of_gt hcutN), Real.log_pow,
    Real.log_div (ne_of_gt ht) (ne_of_gt hpi), log_cutN hT0 hlogT]
  push_cast
  ring

/-- Upper bound for `log` of the dual cutoff on `t ∈ [T, 2T]`. -/
lemma log_cutM_le {T t : ℝ} (hT : 5 ≤ T) (ht : t ∈ Set.Icc T (2 * T)) :
    Real.log ((t / (2 * Real.pi)) ^ 2 / (cutN T))
      ≤ Real.log T + ((1 / 4) * Real.log (Real.log T) + 2 * Real.log 2) := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hlogT : 1 < Real.log T := one_lt_log_of_four_lt (by linarith)
  have ht0 : 0 < t := by linarith [ht.1]
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogt : Real.log t ≤ Real.log 2 + Real.log T := by
    have h := Real.log_le_log ht0 ht.2
    rwa [Real.log_mul (by norm_num) (ne_of_gt hT0)] at h
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  rw [log_cutM_eq hT1 ht0 hlogT]
  linarith

/-- Lower bound for `log` of the dual cutoff on `t ∈ [T, 2T]`. -/
lemma log_cutM_ge {T t : ℝ} (hT : 5 ≤ T) (ht : t ∈ Set.Icc T (2 * T)) :
    Real.log T - 2 * Real.log (2 * Real.pi)
      ≤ Real.log ((t / (2 * Real.pi)) ^ 2 / (cutN T)) := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hlogT : 1 < Real.log T := one_lt_log_of_four_lt (by linarith)
  have ht0 : 0 < t := by linarith [ht.1]
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogt : Real.log T ≤ Real.log t := Real.log_le_log hT0 ht.1
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (le_of_lt hlogT)
  rw [log_cutM_eq hT1 ht0 hlogT]
  linarith

/-- The dual cutoff is at least `4` on the window, so the transfer of Lemma 8 applies. -/
lemma cutM_ge_four {T t : ℝ} (hT : 16 * Real.pi ^ 2 ≤ T) (ht : t ∈ Set.Icc T (2 * T)) :
    4 ≤ (t / (2 * Real.pi)) ^ 2 / (cutN T) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hT1 : (1 : ℝ) < T := by nlinarith
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd : 0 < cutN T := cutN_pos hT1
  have hlogT : 1 < Real.log T := one_lt_log_of_four_lt (by nlinarith)
  have hdle : cutN T ≤ T := by
    have h1 : delta T ≤ 1 := by
      unfold delta
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hlogT) (by norm_num)
    unfold cutN
    nlinarith
  have hbase : (T / (2 * Real.pi)) ^ 2 ≤ (t / (2 * Real.pi)) ^ 2 := by
    have h : T / (2 * Real.pi) ≤ t / (2 * Real.pi) := by
      have hm := mul_le_mul_of_nonneg_right ht.1 (le_of_lt (one_div_pos.mpr hpi))
      simpa [div_eq_mul_inv] using hm
    exact pow_le_pow_left₀ (by positivity) h 2
  have hsqT : 4 * T ≤ (T / (2 * Real.pi)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]
    nlinarith
  have hmain : 4 * T ≤ (t / (2 * Real.pi)) ^ 2 := le_trans hsqT hbase
  have hcut : 4 * cutN T ≤ 4 * T := by nlinarith
  rw [le_div_iff₀ hd]
  linarith

set_option maxHeartbeats 600000 in
/-- **The smoothed Lemma-8 diagonal at the Proposition 10 cutoff.**

From the explicit-error form of Lemma 8 at the fixed `δ = (log T)^{-1/4}`, for every `ε > 0` and all
large `T`, uniformly in `t ∈ [T, 2T]`,

`|∑_n (‖c(n)‖²/n) Φ̃(n/M t)² − (log T)²| ≤ ε (log T)²`,  `M t = (t/2π)²/(δ T)`.

Together with the off-diagonal estimate this is Proposition 10's main term, stated at the cutoff
actually used rather than at a fixed one. -/
theorem smooth_lem8_cutoff {α : ℝ} {C : ℝ} (hC : 0 < C)
    (h8 : ∀ U : ℝ, 1 ≤ U → |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 5 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
      t ∈ Set.Icc T (2 * T) →
      |lem8SumSmooth α ((t / (2 * Real.pi)) ^ 2 / (cutN T)) - (Real.log T) ^ 2|
        ≤ ε * (Real.log T) ^ 2 := by
  intro ε hε
  -- it is enough to prove the claim with `e = min ε 1 ≤ 1`
  set e := min ε 1 with he_def
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hee : e ≤ ε := min_le_left _ _
  obtain ⟨C', hC'pos, hC'⟩ := smooth_lem8_of_explicit hC h8
  have htend : Tendsto (fun T : ℝ => Real.log T) atTop atTop := Real.tendsto_log_atTop
  have hlog1 : ∀ᶠ T : ℝ in atTop, (1 : ℝ) ≤ Real.log T :=
    htend.eventually (eventually_ge_atTop 1)
  -- `(1/4) log log T + 2 log 2 ≤ (e/8) log T`
  have hsmall : ∀ᶠ T : ℝ in atTop,
      (1 / 4) * Real.log (Real.log T) + 2 * Real.log 2 ≤ (e / 8) * Real.log T := by
    have hdiv : ∀ᶠ T : ℝ in atTop, Real.log (Real.log T) / Real.log T ≤ e / 16 :=
      tendsto_log_log_div.eventually (eventually_le_nhds (by linarith))
    have hbig : ∀ᶠ T : ℝ in atTop, (32 * Real.log 2 / e : ℝ) ≤ Real.log T :=
      htend.eventually (eventually_ge_atTop _)
    filter_upwards [hdiv, hbig, hlog1] with T hd hb hg
    have hpos : 0 < Real.log T := by linarith
    have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
    have h1 : (1 / 4) * Real.log (Real.log T)
        = (1 / 4) * (Real.log (Real.log T) / Real.log T) * Real.log T := by
      field_simp
    have h2 : (1 / 4) * (Real.log (Real.log T) / Real.log T) * Real.log T
        ≤ (1 / 4) * (e / 16) * Real.log T := by
      have hm := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 1 / 4)
      nlinarith
    have h3 : 2 * Real.log 2 ≤ (e / 16) * Real.log T := by
      rw [div_le_iff₀ he0] at hb
      linarith
    linarith
  -- `2 log (2π) ≤ (e/8) log T`
  have hpi_le : ∀ᶠ T : ℝ in atTop,
      2 * Real.log (2 * Real.pi) ≤ (e / 8) * Real.log T := by
    have h := htend.eventually (eventually_ge_atTop (16 * Real.log (2 * Real.pi) / e))
    filter_upwards [h] with T hT
    rw [div_le_iff₀ he0] at hT
    linarith
  -- `C' (1 + (1+e) log T) ≤ (e/8) log²T`
  have herr : ∀ᶠ T : ℝ in atTop,
      C' * (1 + (1 + e) * Real.log T) ≤ (e / 8) * (Real.log T) ^ 2 := by
    have hbase := eventually_const_mul_one_add_log_le (c := C' * (1 + e)) (e := e / 8)
      (by positivity) (by linarith)
    have hT1 : ∀ᶠ T : ℝ in atTop, (1 : ℝ) ≤ T := eventually_ge_atTop 1
    filter_upwards [hbase, hT1] with T hT hT1'
    have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
    nlinarith [hT, hC'pos.le]
  have hall : ∀ᶠ T : ℝ in atTop,
      (1 : ℝ) ≤ Real.log T
        ∧ ((1 / 4) * Real.log (Real.log T) + 2 * Real.log 2 ≤ (e / 8) * Real.log T)
        ∧ (2 * Real.log (2 * Real.pi) ≤ (e / 8) * Real.log T)
        ∧ (C' * (1 + (1 + e) * Real.log T) ≤ (e / 8) * (Real.log T) ^ 2)
        ∧ (16 * Real.pi ^ 2 ≤ T) := by
    filter_upwards [hlog1, hsmall, hpi_le, herr, eventually_ge_atTop (16 * Real.pi ^ 2 : ℝ)]
      with T h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hall
  refine ⟨max T₀ 5, le_max_right _ _, fun T hT t ht => ?_⟩
  have hT5 : (5 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0' : T₀ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hlog1', hsmall', hpi_le', herr', hbig'⟩ := hT₀ T hT0'
  have hlogT0 : (0 : ℝ) < Real.log T := by linarith
  set M := (t / (2 * Real.pi)) ^ 2 / (cutN T) with hM_def
  have hM4 : 4 ≤ M := by rw [hM_def]; exact cutM_ge_four (by linarith) ht
  have htransfer : |lem8SumSmooth α M - (Real.log M) ^ 2| ≤ C' * (1 + Real.log M) := hC' M hM4
  have hle := log_cutM_le hT5 ht
  rw [← hM_def] at hle
  have hge := log_cutM_ge hT5 ht
  rw [← hM_def] at hge
  -- consequences of `e ≤ 1` and `log T > 0`
  have hele : e * Real.log T ≤ Real.log T := by
    have h := mul_le_mul_of_nonneg_right he1 hlogT0.le
    simpa using h
  have h8le : (e / 8) * Real.log T ≤ Real.log T := by nlinarith [hele, hlogT0]
  -- `log M ≤ (1 + e/8) log T ≤ (1 + e) log T`
  have hMu : Real.log M ≤ (1 + e / 8) * Real.log T := by linarith [hle, hsmall']
  have hMu' : Real.log M ≤ (1 + e) * Real.log T := by nlinarith [hMu, hele, hlogT0]
  have hMl : Real.log T - 2 * Real.log (2 * Real.pi) ≤ Real.log M := hge
  have hMpos : (0 : ℝ) < Real.log M := by
    have h8 : (e / 8) * Real.log T ≤ (1 / 8) * Real.log T := by nlinarith [hele, hlogT0]
    linarith [hMl, hpi_le', h8, hlogT0]
  have hsum : Real.log M + Real.log T ≤ 3 * Real.log T := by nlinarith [hMu', hele, hlogT0]
  have hprod : ∀ a : ℝ, a ≤ (e / 8) * Real.log T →
      a * (Real.log M + Real.log T) ≤ (3 * e / 8) * (Real.log T) ^ 2 := by
    intro a ha
    have hb : (0 : ℝ) ≤ (e / 8) * Real.log T := by nlinarith [he0, hlogT0]
    have h1 := mul_le_mul ha hsum (by linarith) hb
    have h2 : ((e / 8) * Real.log T) * (3 * Real.log T) = (3 * e / 8) * (Real.log T) ^ 2 := by
      ring
    linarith [h1, h2]
  have hsq : |(Real.log M) ^ 2 - (Real.log T) ^ 2| ≤ (3 * e / 8) * (Real.log T) ^ 2 := by
    have h1 : Real.log M - Real.log T ≤ (e / 8) * Real.log T := by linarith [hMu]
    have h2 : Real.log T - Real.log M ≤ (e / 8) * Real.log T := by linarith [hMl, hpi_le']
    have e1 : (Real.log M) ^ 2 - (Real.log T) ^ 2
        = (Real.log M - Real.log T) * (Real.log M + Real.log T) := by ring
    have e2 : (Real.log T) ^ 2 - (Real.log M) ^ 2
        = (Real.log T - Real.log M) * (Real.log M + Real.log T) := by ring
    rw [abs_le]
    constructor
    · have h := hprod _ h2
      linarith [h, e2]
    · have h := hprod _ h1
      linarith [h, e1]
  -- the error term
  have herrM : C' * (1 + Real.log M) ≤ (e / 8) * (Real.log T) ^ 2 := by
    have h1 : 1 + Real.log M ≤ 1 + (1 + e) * Real.log T := by linarith [hMu']
    have h2 : C' * (1 + Real.log M) ≤ C' * (1 + (1 + e) * Real.log T) :=
      mul_le_mul_of_nonneg_left h1 hC'pos.le
    linarith [h2, herr']
  have hlogsq : 0 ≤ (Real.log T) ^ 2 := sq_nonneg _
  have hsplit : lem8SumSmooth α M - (Real.log T) ^ 2
      = (lem8SumSmooth α M - (Real.log M) ^ 2) + ((Real.log M) ^ 2 - (Real.log T) ^ 2) := by
    ring
  have hfin : |lem8SumSmooth α M - (Real.log T) ^ 2|
      ≤ |lem8SumSmooth α M - (Real.log M) ^ 2| + |(Real.log M) ^ 2 - (Real.log T) ^ 2| := by
    rw [hsplit]
    exact abs_add_le _ _
  have hfin2 : |lem8SumSmooth α M - (Real.log T) ^ 2|
      ≤ C' * (1 + Real.log M) + (3 * e / 8) * (Real.log T) ^ 2 := by linarith [hfin, htransfer, hsq]
  have heps : e * (Real.log T) ^ 2 ≤ ε * (Real.log T) ^ 2 :=
    mul_le_mul_of_nonneg_right hee hlogsq
  have hnn : 0 ≤ e * (Real.log T) ^ 2 := mul_nonneg he0.le hlogsq
  linarith [hfin2, herrM, heps, hnn]

end D4

/-! ### Axiom certificate -/

#print axioms D4.smooth_sum_bounds
#print axioms D4.lem8SumSmooth_bounds
#print axioms D4.lem8SumSmooth_mono
#print axioms D4.smooth_lem8_of_explicit
#print axioms D4.smooth_lem8_of_Lemma8Hyp
#print axioms D4.smooth_lem8_cutoff
#print axioms D4.log_cutM_eq
#print axioms D4.cutM_ge_four
