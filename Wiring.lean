import Prop10Asm
import P11Asm
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Final wiring: Theorem 1 from the four open targets

`theorem1_of_pieces` (`Theorem1.lean`) takes `Prop10` and `Prop11` as raw hypotheses.  The
repository's Proposition 10 work (`Prop10Asm.p10a_prop10`) instead decomposes `Prop10` into

* `NineStep` — the paper's (9) at `N = δT`, which is *derivable* from the assumed `Theorem5`;
* `CutoffCompare` — the paper's (13) (Target D);
* `ShortMeanSq` — the paper's (14) (Target A).

Nothing in the tree yet feeds them into `theorem1_of_pieces`, and two mechanical bridges were
missing:

1. `Prop10Asm` states the AFE as `Theorem5'`, which uses `Bdual` (exponent `-(1/2) + it`) while
   `Assumed.Theorem5` uses `DualDP` (exponent `(1/2+it) - 1`); and it drops the lower bound
   `h ≤ N, M` that `Theorem5` carries.  `nineStep_of_assumed` below supplies both fixes.
2. `theorem1_of_pieces` wants `Lemma7Hyp` for *every* real `α`, whereas Target B's deliverable is
   `0 < α → α < 1 → Irrational α → Lemma7Hyp α`.  `prop9_all'` / `theorem1_of_pieces'` supply the
   restricted form.

The main deliverable is `theorem1_final`: `theorem1_statement` from `Lemma3`, `Theorem5` and the
deliverables of Targets A, B, D and of the Proposition 11 campaign, with every slot named.
-/

namespace D4

/-! ## 1. The two dual polynomials agree

`Assumed.DualDP` writes the exponent as `(1/2 + it) - 1` and `Prop10Asm.Bdual` writes it as
`-(1/2) + it`.  These are equal by `ring`, but the two definitions are not definitionally equal, so
`Theorem5` (stated with `DualDP`) must be transported to `Bdual` by hand.  Both sums have the same
index set `Icc 1 ⌊2M⌋₊`, so it is a termwise congruence. -/

/-- `z ^ ((1/2+it) - 1) = z ^ (-(1/2) + it)` for `z ≠ 0`. -/
lemma cpow_half_sub_one (z w : ℂ) (hz : z ≠ 0) :
    z ^ ((1 / 2 : ℂ) + w - 1) = z ^ (-(1 / 2 : ℂ) + w) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz]
  congr 1
  ring

/-- `DualDP` and `Bdual` are the same polynomial. -/
theorem DualDP_eq_Bdual (α M t : ℝ) : DualDP α M t = Bdual α M t := by
  unfold DualDP Bdual bterm
  refine Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => ?_
  have hj₁' : 1 ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
  have hj₂' : 1 ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
  have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hj₁'
  have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hj₂'
  have hz : (((j₁ : ℝ) * (j₂ : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := mul_pos h1 h2
    exact_mod_cast ne_of_gt this
  rw [cpow_half_sub_one _ _ hz]

/-! ## 2. The (9)-step from the assumed `Theorem5`

This is `Prop10Err.step9_pointwise_gen` transported to the objects of `Prop10Asm`: the dual cutoff
of `Prop10Err` (`Mf`) is `Prop10Asm.Mfun`, and the dual polynomial is `Bdual`.  The proof is the
paper's: subtract the AFE at `N = δT` from the AFE at the long cutoff `X = 10T²`, where the dual
vanishes.

`Prop10Err` cannot be imported together with `Prop10Asm` (both declare `D4.continuous_cpow_dual`),
so the two small `δ`-bookkeeping lemmas are restated here. -/

/-- `(1 : ℝ) ≤ log 3`. -/
lemma one_le_log_three' : (1 : ℝ) ≤ Real.log 3 := by
  have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
  rwa [Real.log_exp] at h

/-- `δ T ≤ 1` for `T ≥ 3`. -/
lemma delta_le_one' {T : ℝ} (hT : 3 ≤ T) : delta T ≤ 1 := by
  unfold delta
  have h1 : (1 : ℝ) ≤ Real.log T :=
    le_trans one_le_log_three' (Real.log_le_log (by norm_num) hT)
  calc (Real.log T) ^ (-(1 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num)
    _ = 1 := Real.one_rpow _

/-- `δ T * T → ∞`: every fixed `c` lies below `cutN T` eventually. -/
theorem eventually_le_cutN' {c : ℝ} (_hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, c ≤ cutN T := by
  have h1 : ∀ᶠ T : ℝ in atTop, T ^ (3 / 4 : ℝ) ≤ cutN T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : (0 : ℝ) < T := by linarith
    have hlog : 0 < Real.log T := Real.log_pos hT
    have hlogT : Real.log T ≤ T := Real.log_le_self (le_of_lt hT0)
    have hpow : (Real.log T) ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hlog) hlogT (by norm_num)
    have hinv : T ^ (-(1 / 4) : ℝ) ≤ (Real.log T) ^ (-(1 / 4) : ℝ) := by
      rw [Real.rpow_neg (le_of_lt hT0), Real.rpow_neg (le_of_lt hlog)]
      simpa [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog _) hpow
    have hcut : T * T ^ (-(1 / 4) : ℝ) = T ^ (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add hT0, Real.rpow_one]
    show T ^ (3 / 4 : ℝ) ≤ cutN T
    have hfin := mul_le_mul_of_nonneg_left hinv (le_of_lt hT0)
    rw [cutN, delta, ← hcut]
    simpa [mul_comm] using hfin
  have h2 : ∀ᶠ T : ℝ in atTop, c ≤ T ^ (3 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop c
  filter_upwards [h1, h2] with T h1' h2'
  exact le_trans h2' h1'

/-- **The (9)-step, pointwise**, generic in the dual polynomial.  Same statement as
`Prop10Err.step9_pointwise_gen`, with the dual cutoff `Mfun` of `Prop10Asm`. -/
theorem step9_gen' {α : ℝ} {D : ℝ → ℝ → ℂ} {C5 C6 ε : ℝ}
    (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hε : 0 < ε)
    (hAFE : ∀ (t : ℝ), 2 ≤ t → ∀ (N M : ℝ),
      1 / (100 * Real.pi ^ 2) ≤ N → 1 / (100 * Real.pi ^ 2) ≤ M →
      N * M = (t / (2 * Real.pi)) ^ 2 →
      ‖Zsq α t - DP α N t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D M t‖
        ≤ C5 * N ^ (-(1 / 2 : ℝ)) * t ^ (ε / 2))
    (hLong : ∀ (t : ℝ), 2 ≤ t → ∀ (X : ℝ), 2 * (t / (2 * Real.pi)) ^ 2 < X → X ≤ 25 * t ^ 2 →
      ‖Zsq α t - DP α X t‖ ≤ C6 * t ^ (-1 + ε)) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ, T ≤ t → t ≤ 2 * T →
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mfun T t) t‖
        ≤ (C5 + C6) * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε := by
  have hh : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity
  have hev : ∀ᶠ T : ℝ in atTop,
      (2 : ℝ) ≤ T ∧ (1 / (100 * Real.pi ^ 2)) ≤ cutN T ∧ cutN T ≤ T := by
    have h1 : ∀ᶠ T : ℝ in atTop, (1 / (100 * Real.pi ^ 2)) ≤ cutN T := eventually_le_cutN' hh
    have h2 : ∀ᶠ T : ℝ in atTop, cutN T ≤ T := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
      have hd := delta_le_one' hT
      calc cutN T = delta T * T := rfl
        _ ≤ 1 * T := mul_le_mul_of_nonneg_right hd (by linarith)
        _ = T := one_mul T
    filter_upwards [eventually_ge_atTop (2 : ℝ), h1, h2] with T hT h1' h2'
    exact ⟨hT, h1', h2'⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  exact ⟨T₀, fun T hT t ht1 ht2 => by
  obtain ⟨hT2, hNge, hNle⟩ := hT₀ T hT
  have hT0 : (0 : ℝ) < T := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have ht2' : 2 ≤ t := by linarith
  have hNpos : 0 < cutN T := cutN_pos (by linarith)
  have hQpos : (0 : ℝ) < (t / (2 * Real.pi)) ^ 2 := by
    have : (0 : ℝ) < t / (2 * Real.pi) := by positivity
    positivity
  have hNM : cutN T * Mfun T t = (t / (2 * Real.pi)) ^ 2 := by
    rw [Mfun]
    field_simp
  have hQge : T ^ 2 / (4 * Real.pi ^ 2) ≤ (t / (2 * Real.pi)) ^ 2 := by
    have hsq : T ^ 2 / (4 * Real.pi ^ 2) = (T / (2 * Real.pi)) ^ 2 := by
      rw [div_pow, mul_pow]; norm_num
    rw [hsq]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right ht1 (by positivity)
  have hMge : 1 / (100 * Real.pi ^ 2) ≤ Mfun T t := by
    rw [Mfun]
    have hnum : 0 < T ^ 2 / (4 * Real.pi ^ 2) := by positivity
    have hstep : T ^ 2 / (4 * Real.pi ^ 2) / T ≤ (t / (2 * Real.pi)) ^ 2 / cutN T := by
      have hA : T ^ 2 / (4 * Real.pi ^ 2) * cutN T
          ≤ (t / (2 * Real.pi)) ^ 2 * cutN T :=
        mul_le_mul_of_nonneg_right hQge (le_of_lt hNpos)
      have hB : (t / (2 * Real.pi)) ^ 2 * cutN T ≤ (t / (2 * Real.pi)) ^ 2 * T :=
        mul_le_mul_of_nonneg_left hNle (le_of_lt hQpos)
      rw [div_le_div_iff₀ hT0 hNpos]
      exact le_trans hA hB
    have heq : T ^ 2 / (4 * Real.pi ^ 2) / T = T / (4 * Real.pi ^ 2) := by
      have hTne : T ≠ 0 := ne_of_gt hT0
      field_simp
    have hlast : 1 / (100 * Real.pi ^ 2) ≤ T / (4 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have h1 : T / (4 * Real.pi ^ 2) ≤ (t / (2 * Real.pi)) ^ 2 / cutN T := by
      rw [← heq]; exact hstep
    linarith [hlast, h1]
  have hkey5 : ‖Zsq α t - DP α (cutN T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mfun T t) t‖
      ≤ C5 * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ (ε / 2) :=
    hAFE t ht2' (cutN T) (Mfun T t) hNge hMge hNM
  have hX1 : 2 * (t / (2 * Real.pi)) ^ 2 < cutX T := by
    have hle : t / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [ht2, hT0, Real.pi_pos, Real.two_le_pi]
    have h2 : (t / (2 * Real.pi)) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [cutX]
    nlinarith [h2]
  have hX2 : cutX T ≤ 25 * t ^ 2 := by
    rw [cutX]
    nlinarith
  have hkey6 : ‖Zsq α t - DP α (cutX T) t‖ ≤ C6 * t ^ (-1 + ε) :=
    hLong t ht2' (cutX T) hX1 hX2
  have hdecomp : B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mfun T t) t
      = (Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mfun T t) t)
        - (Zsq α t - DP α (cutX T) t) := by
    unfold B
    ring
  rw [hdecomp]
  have htri := norm_sub_le (Zsq α t - DP α (cutN T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mfun T t) t)
    (Zsq α t - DP α (cutX T) t)
  have hNnn : (0 : ℝ) ≤ (cutN T) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (le_of_lt hNpos) _
  have ht1' : (1 : ℝ) ≤ t := by linarith
  have hpow1 : t ^ (ε / 2) ≤ t ^ ε := by
    refine Real.rpow_le_rpow_of_exponent_le ht1' ?_
    linarith
  have hTle : T ≤ t ^ 2 := by nlinarith
  have hNle2 : cutN T ≤ t ^ 2 := le_trans hNle hTle
  have hpow2 : t ^ (-1 : ℝ) ≤ (cutN T) ^ (-(1 / 2) : ℝ) := by
    have hhalf : (cutN T) ^ (1 / 2 : ℝ) ≤ t := by
      have h1 : (cutN T) ^ (1 / 2 : ℝ) ≤ (t ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hNpos) hNle2 (by norm_num)
      have h2 : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
        rw [show (t ^ 2 : ℝ) = t ^ (2 : ℝ) by rw [Real.rpow_two],
          ← Real.rpow_mul (le_of_lt ht0), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.rpow_one]
      linarith [h1, h2]
    have hpos : (0 : ℝ) < (cutN T) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
    rw [Real.rpow_neg_one, Real.rpow_neg (le_of_lt hNpos)]
    simpa [one_div] using one_div_le_one_div_of_le hpos hhalf
  have hsplit : t ^ (-1 + ε) = t ^ (-1 : ℝ) * t ^ ε := Real.rpow_add ht0 _ _
  have hmono : C6 * t ^ (-1 + ε) ≤ C6 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ (hC6)
    exact mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg (le_of_lt ht0) _)
  have hmono1 : C5 * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2)
      ≤ C5 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by
    have hc : (0 : ℝ) ≤ C5 * (cutN T) ^ (-(1 / 2) : ℝ) :=
      mul_nonneg (hC5) hNnn
    calc C5 * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2)
        = (C5 * (cutN T) ^ (-(1 / 2) : ℝ)) * t ^ (ε / 2) := by ring
      _ ≤ (C5 * (cutN T) ^ (-(1 / 2) : ℝ)) * t ^ ε :=
          mul_le_mul_of_nonneg_left hpow1 hc
      _ = C5 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by ring
  calc ‖(Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mfun T t) t)
        - (Zsq α t - DP α (cutX T) t)‖
      ≤ ‖Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mfun T t) t‖
        + ‖Zsq α t - DP α (cutX T) t‖ := htri
    _ ≤ C5 * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2) + C6 * t ^ (-1 + ε) :=
        add_le_add hkey5 hkey6
    _ ≤ C5 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε)
        + C6 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := add_le_add hmono1 hmono
    _ = (C5 + C6) * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε := by ring⟩

/-- **The (9)-step from the assumed `Theorem5`**, with the dual polynomial `DualPol` of
`Prop10Asm`.  `Theorem5` is stated with `DualDP` and with a lower bound `h ≤ N, M`; `h` is chosen
`1/(100π²)` and the exponent is transported by `DualDP_eq_Bdual`. -/
theorem nineStep_of_assumed (h5 : Theorem5) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    NineStep α := by
  intro ε hε
  have hh : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity
  have hh2 : 1 / (100 * Real.pi ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.two_le_pi]
  obtain ⟨C5, hC5, h5'⟩ := h5 (α / 2) (by linarith) (by linarith) (ε / 2) (by linarith)
    (1 / (100 * Real.pi ^ 2)) hh hh2
  obtain ⟨C6, hC6, h6'⟩ := cor6 hα hα1 h5 (ε / 2) (by linarith)
  have hAFE : ∀ (t : ℝ), 2 ≤ t → ∀ (N M : ℝ),
      1 / (100 * Real.pi ^ 2) ≤ N → 1 / (100 * Real.pi ^ 2) ≤ M →
      N * M = (t / (2 * Real.pi)) ^ 2 →
      ‖Zsq α t - DP α N t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * Bdual α M t‖
        ≤ C5 * N ^ (-(1 / 2 : ℝ)) * t ^ (ε / 2) := by
    intro t ht N M hN hM hNM
    have h := h5' α (by linarith) (le_of_lt hα1) t ht N M hN hM hNM
    rwa [DualDP_eq_Bdual] at h
  have hLong : ∀ (t : ℝ), 2 ≤ t → ∀ (X : ℝ), 2 * (t / (2 * Real.pi)) ^ 2 < X →
      X ≤ 25 * t ^ 2 → ‖Zsq α t - DP α X t‖ ≤ C6 * t ^ (-1 + ε) := by
    intro t ht X h1 h2
    have h := h6' t ht X h1 h2
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have hmono : t ^ (-1 + ε / 2) ≤ t ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    calc ‖Zsq α t - DP α X t‖ ≤ C6 * t ^ (-1 + ε / 2) := h
      _ ≤ C6 * t ^ (-1 + ε) := by
          have := hC6
          nlinarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ t) (-1 + ε), hmono]
  obtain ⟨T₀, hT₀⟩ := step9_gen' (α := α) (D := fun M t => Bdual α M t)
    (le_of_lt hC5) (le_of_lt hC6) hε hAFE hLong
  refine ⟨C5 + C6, by positivity, max T₀ 2, fun T hT t ht => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1 : ℝ) < T := by linarith
  have htI : t ∈ Set.Icc T (2 * T) := ⟨ht.1, ht.2⟩
  have h := hT₀ T hT0 t ht.1 ht.2
  rwa [← DualPol_eq_Bdual hT1 htI] at h

/-! ## 3. Proposition 10 from `Theorem5`, Target A and Target D

`Prop10Asm.p10a_prop10` takes `NineStep`, `CutoffCompare` and `ShortMeanSq`.  §2 supplies `NineStep` from
`Theorem5`, so what remains are exactly two targets:

* `CutoffCompare α` = the paper's (13) — Target D (`Lemma4` + `Lemma8`);
* `ShortMeanSq α` = the paper's (14) — Target A (`Lemma2` + `Lemma8`). -/

/-- **Proposition 10** from `Theorem5`, `CutoffCompare` and `ShortMeanSq`. -/
theorem prop10_of_theorem5 (h5 : Theorem5) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hcut : CutoffCompare α) (hs8 : ShortMeanSq α) : Prop10 α :=
  p10a_prop10 hα (nineStep_of_assumed h5 hα hα1) hcut hs8

/-! ### 3b. Adapters: the `∀ᶠ` and `Tendsto` shapes of Targets A and D

`ShortMeanSq` and `CutoffCompare` are stated in the `∀ ε ∃ T₀ ∀ T ≥ T₀` form, because that is what
`p10a_prop10` consumes.  A worker proving either estimate will more likely state it as an eventual bound
or as a `Tendsto` (`= (1+o(1))(log T)²`); both convert. -/

/-- The `∀ᶠ T` form of (14) implies `ShortMeanSq`. -/
theorem shortMeanSq_of_eventually {α : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop,
      |(1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2) - (Real.log T) ^ 2|
        ≤ ε * (Real.log T) ^ 2) :
    ShortMeanSq α := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (h ε hε)
  exact ⟨T₀, fun T hT => hT₀ T hT⟩

/-- The `∀ᶠ T` form of (13) implies `CutoffCompare`. -/
theorem cutoffCompare_of_eventually {α : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop,
      (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
        ≤ ε * (Real.log T) ^ 2) :
    CutoffCompare α := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (h ε hε)
  exact ⟨T₀, fun T hT => hT₀ T hT⟩

/-- The `= (1+o(1))(log T)²` form of (14) implies `ShortMeanSq`. -/
theorem shortMeanSq_of_tendsto {α : ℝ}
    (h : Filter.Tendsto (fun T : ℝ =>
        ((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2)) / (Real.log T) ^ 2)
      Filter.atTop (nhds 1)) :
    ShortMeanSq α := by
  rw [Metric.tendsto_atTop] at h
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨max N 2, fun T hT => ?_⟩
  have hNle : N ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1 : ℝ) < T := by linarith
  have hL : (0 : ℝ) < (Real.log T) ^ 2 := by
    have := Real.log_pos hT1
    positivity
  have hd := hN T hNle
  rw [Real.dist_eq] at hd
  have hid : ((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2)) / (Real.log T) ^ 2 - 1
      = (((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2)) - (Real.log T) ^ 2)
        / (Real.log T) ^ 2 := by
    rw [sub_div, div_self (ne_of_gt hL)]
  rw [hid, abs_div, abs_of_pos hL, div_lt_iff₀ hL] at hd
  have := le_of_lt hd
  linarith

/-- The `= o((log T)²)` form of (13) implies `CutoffCompare`. -/
theorem cutoffCompare_of_tendsto {α : ℝ}
    (h : Filter.Tendsto (fun T : ℝ =>
        ((1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2))
          / (Real.log T) ^ 2)
      Filter.atTop (nhds 0)) :
    CutoffCompare α := by
  rw [Metric.tendsto_atTop] at h
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨max N 2, fun T hT => ?_⟩
  have hNle : N ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1 : ℝ) < T := by linarith
  have hL : (0 : ℝ) < (Real.log T) ^ 2 := by
    have := Real.log_pos hT1
    positivity
  have hd := hN T hNle
  rw [Real.dist_eq, sub_zero] at hd
  have hA : (0 : ℝ) ≤ (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2) := by
    have h1 : (0 : ℝ) ≤ (1 / T) := by positivity
    have h2 : (0 : ℝ) ≤ ∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
    exact mul_nonneg h1 h2
  rw [abs_of_nonneg (div_nonneg hA (le_of_lt hL)), div_lt_iff₀ hL] at hd
  linarith

/-! ## 4. Proposition 9 with the `Lemma7Hyp` shape Target B delivers

`Prop9Final.prop9_all` wants `Lemma7Hyp α` for *every* real `α`, but `Lemma7Hyp` is only available
(and only meaningful, since Lemma 7 needs `c ≤ α`) for `α ∈ (0,1)`.  Target B's deliverable is
`0 < α → α < 1 → Irrational α → Lemma7Hyp α`, so the restriction has to be pushed through. -/

/-- **Proposition 9** for every `α ∈ (0,1)` with a finite irrationality exponent, from `Lemma3` and
Target B's `Lemma7Hyp` shape. -/
theorem prop9_all' (h3 : Lemma3)
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop9 α :=
  fun α hα hα1 _mu hirrExp =>
    prop9_of_irrExp hα hα1 (irrational_of_irrExp hirrExp) h3
      (h7 α hα hα1 (irrational_of_irrExp hirrExp)) hirrExp

/-! ## 5. The final assembly -/

/-- **`theorem1_of_pieces` with Target B's shape**: `Prop9` from `Lemma3` + `Lemma7Hyp`,
`Cor6` from `Theorem5`, `Prop10`/`Prop11` as the remaining slots. -/
theorem theorem1_of_pieces' (h3 : Lemma3) (h5 : Theorem5)
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α)
    (h10 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop10 α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_of_components (prop9_all' h3 h7) h10 h11 (cor6_all h5)

/-- **Theorem 1 from the paper's inputs and the four open targets.**

The slots, in the order they are needed:

* `h3 : Lemma3` — the mean value theorem with Beurling–Selberg majorants (paper input, assumed);
* `h5 : Theorem5` — the approximate functional equation for `ζ²` (paper input, assumed); it yields
  `Cor6` (`cor6_all`), the (9)-step (`nineStep_of_assumed`) and hence `Prop10`;
* `hA` — Target A: `ShortMeanSq`, the paper's (14);
* `hD` — Target D: `CutoffCompare`, the paper's (13) (this is where `Lemma4` and Lemma 8 enter);
* `h7` — Target B: `Lemma7Hyp` from Shiu's bound, in the `0 < α < 1`, irrational shape;
* `h11` — Proposition 11, i.e. the outcome of the §5.1/§5.2 campaign (`P11Asm.prop11_of_rpow`
  turns any `O((log T)^c)` bound with `c < 2` into this; see `theorem1_final_rpow`).

`Lemma8Hyp`, `Lemma4` and `Lemma7Hyp` do **not** appear separately: they are consumed by Targets A,
D and B respectively. -/
theorem theorem1_final (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → ShortMeanSq α)
    (hD : ∀ α : ℝ, 0 < α → α < 1 → CutoffCompare α)
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_of_pieces' h3 h5 h7
    (fun α hα hα1 _ _ => prop10_of_theorem5 h5 hα hα1 (hD α hα hα1) (hA α hα hα1))
    h11

/-- **Theorem 1 with the Proposition 11 slot in the shape the §5.1/§5.2 campaign delivers it**: a
bound `|(1/T)∫_T^{2T} Re(A conj B)| ≤ K (log T)^a` with `a < 2`.  `P11Asm.prop11_of_rpow` is the
`o((log T)²)` conversion. -/
theorem theorem1_final_rpow (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → ShortMeanSq α)
    (hD : ∀ α : ℝ, 0 < α → α < 1 → CutoffCompare α)
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 →
      ∃ c : ℝ, c < 2 ∧ ∃ K : ℝ, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        |(1 / T) * IC α T| ≤ K * (Real.log T) ^ c) :
    theorem1_statement :=
  theorem1_final h3 h5 hA hD h7
    (fun α hα hα1 _ _ => by
      obtain ⟨c, hc, K, T₀, hT⟩ := h11 α hα hα1
      exact prop11_of_rpow hc hT)

/-- **Theorem 1 with Targets A and D in their `Tendsto` shapes** — `(1/T)∫‖B″‖² = (1+o(1))(log T)²`
and `(1/T)∫‖B′ − B″‖² = o((log T)²)`, which is how both are stated in the paper. -/
theorem theorem1_final_tendsto (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → Filter.Tendsto (fun T : ℝ =>
        ((1 / T) * (∫ t in T..(2 * T), ‖DualPolShort α T t‖ ^ 2)) / (Real.log T) ^ 2)
      Filter.atTop (nhds 1))
    (hD : ∀ α : ℝ, 0 < α → α < 1 → Filter.Tendsto (fun T : ℝ =>
        ((1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2))
          / (Real.log T) ^ 2) Filter.atTop (nhds 0))
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_final h3 h5 (fun α hα hα1 => shortMeanSq_of_tendsto (hA α hα hα1))
    (fun α hα hα1 => cutoffCompare_of_tendsto (hD α hα hα1)) h7 h11

/-- **Theorem 1 in the paper's own input list** (`Lemma 3`, `Theorem 5`, `Lemma 4`, Lemma 8 from
Vaughan, Lemma 7 from Shiu, and Proposition 11).

`Lemma4` and `Lemma8Hyp` are consumed only by the paper's (13) — Target D.  The hypothesis
`hDred` is exactly the reduction `Lemma4 → Lemma8Hyp α → CutoffCompare α` that Target D must
supply; when that lands, `hDred := fun α hα hα1 h4 h8 => cutoffCompare_of_lemma4 hα hα1 h4 h8`
makes this the unconditional statement.  (If Target D's proof needs a different input list, use
`theorem1_final` and pass `CutoffCompare` directly.)

`hA` also receives `Lemma8Hyp α`, because the paper's (14) is Lemma 2 **plus** Lemma 8; if Target
A's proof does not need it, ignore the argument. -/
theorem theorem1_from_lemma4 (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → Lemma8Hyp α → ShortMeanSq α)
    (hDred : ∀ α : ℝ, 0 < α → α < 1 → Lemma4 → Lemma8Hyp α → CutoffCompare α)
    (h4 : Lemma4) (h8 : ∀ α : ℝ, 0 < α → α < 1 → Lemma8Hyp α)
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_final h3 h5 (fun α hα hα1 => hA α hα hα1 (h8 α hα hα1))
    (fun α hα hα1 => hDred α hα hα1 h4 (h8 α hα hα1)) h7 h11

set_option linter.unusedVariables false in
/-- **Theorem 1 from `Lemma3`, `Theorem5`, `Lemma4`, `VaughanLemma`, `ShiuTau`** —
with the two not-yet-proved reductions named explicitly:

* `hBred` — Target B: from Shiu's bound to `Lemma7Hyp` (this is where `ShiuTau` enters);
* `hDred` — Target D: from `Lemma4` and Lemma 8 to `CutoffCompare` (this is where `Lemma4` enters).

`Lemma8Hyp` is itself a theorem of `VaughanLemma` (`Hs8.lean`), so `VaughanLemma` is not a
separate hypothesis here: it is consumed inside whatever supplies `h8`. -/
theorem theorem1_from_reductions (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → Lemma8Hyp α → ShortMeanSq α)
    (hDred : ∀ α : ℝ, 0 < α → α < 1 → Lemma4 → Lemma8Hyp α → CutoffCompare α)
    (h4 : Lemma4) (h8 : ∀ α : ℝ, 0 < α → α < 1 → Lemma8Hyp α)
    (hBred : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_from_lemma4 h3 h5 hA hDred h4 h8 hBred h11

end D4

#print axioms D4.DualDP_eq_Bdual
#print axioms D4.step9_gen'
#print axioms D4.nineStep_of_assumed
#print axioms D4.prop10_of_theorem5
#print axioms D4.prop9_all'
#print axioms D4.theorem1_of_pieces'
#print axioms D4.theorem1_final
#print axioms D4.theorem1_final_rpow
#print axioms D4.theorem1_from_lemma4
#print axioms D4.theorem1_from_reductions
#print axioms D4.shortMeanSq_of_eventually
#print axioms D4.cutoffCompare_of_eventually
#print axioms D4.shortMeanSq_of_tendsto
#print axioms D4.cutoffCompare_of_tendsto
#print axioms D4.theorem1_final_tendsto
