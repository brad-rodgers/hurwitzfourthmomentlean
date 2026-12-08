import CollarSideC
import Prop10Err
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-!
# `CollarSideB`, by the AFE at the two cutoffs

The proof of `D4.CollarSideB` used to discharge `D4.collarSideB` in `Theorem1Master.lean`.

This is a copy of `CollarSideD.lean` (which is left untouched and is not built), with its own
declarations renamed `csb_* ↦ cbp_*` (and `cbp_` prefixed to the others), adapted to the
**corrected** `Lemma4` of `Assumed.lean` (windows `1 ≤ a`, `b ≤ 2a`, `b − a ≤ 1`, bound
`K (T + N) ∑ A²`, plus regularity hypotheses).  `CollarSideD` was written against the old, false
form (any `0 < a < b`, bound `K ((b − a) T + N) ∑ A²`).  The changes:

* `cbp_lemma4_win` applies `Lemma4` at `a' = 1`, `b' = b / a`, scale `T' = a T`, so that
  `[a' T', b' T'] = [a T, b T]`; the coefficients `ccF α T · n` keep the original `T`.  It needs
  `b ≤ 2 a`, and its bound is `K (a T + KbBig T) ∑ Aman²`.
* `cbp_lemma4_side` carries the same change.
* In `cbp_collarSideB_quant` only the step `hratio` changes: `(a T + KbBig T) / T ≤ 2 L^{1/4}`
  now uses `a ≤ 5/2 ≤ L^{1/4}` in place of `θ ≤ L^{1/4}`.

The `B′ − B″` term needs no factor `θ`: it is `O((log T)^{5/4} log log T)` on the whole window.
-/

namespace D4

/-- The derivative bound of Lemma 4 with the wider ratio `n/M(t) ≤ 128`:
`t‖d/dt Φ̃(n/M(t))‖ ≤ 1024 C_Φ`.  Verbatim `cc_deriv_PhiTilde_div_bound` with `8 ↦ 128`. -/
lemma cbp_deriv_PhiTilde_div_bound {T : ℝ} (hT : 1 < T) {t : ℝ} (ht : 0 < t) {n : ℝ}
    (hn : 0 < n) (hx : n / Mfun T t ≤ 128) :
    ‖deriv (fun u => PhiTilde (n / Mfun T u)) t‖ ≤ 1024 * ccCPhi / t := by
  rw [(cc_hasDerivAt_PhiTilde_div hT ht n hn).deriv, norm_mul]
  have hx0 : 0 < n / Mfun T t := div_pos hn (Mfun_pos hT ht)
  have hb1 : ‖deriv PhiTilde (n / Mfun T t)‖ ≤ 4 * ccCPhi := cc_deriv_PhiTilde_bound hx0
  have hb2 : ‖(-(2 / t) * (n / Mfun T t) : ℝ)‖ ≤ 256 / t := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have h2t : (0:ℝ) < 2 / t := by positivity
    rw [abs_of_pos h2t, abs_of_pos hx0]
    have hstep : (2 / t) * (n / Mfun T t) ≤ (2 / t) * 128 :=
      mul_le_mul_of_nonneg_left hx (le_of_lt h2t)
    calc (2 / t) * (n / Mfun T t) ≤ (2 / t) * 128 := hstep
      _ = 256 / t := by ring
  have h4 : (0:ℝ) ≤ 4 * ccCPhi := by linarith [ccCPhi_pos]
  calc ‖deriv PhiTilde (n / Mfun T t)‖ * ‖(-(2 / t) * (n / Mfun T t) : ℝ)‖
      ≤ (4 * ccCPhi) * (256 / t) := mul_le_mul hb1 hb2 (norm_nonneg _) h4
    _ = 1024 * ccCPhi / t := by ring

/-- **Lemma 4's second hypothesis** for `B′ − B″`, at the band `2n > cutN T` and with the
`t`-dependent cutoff `Mfun T t`: `t‖d/dt ccF α T · n‖ ≤ Aman α T n`.

Off the band this is `cbp_deriv_PhiTilde_div_bound` (`n/M(t) ≤ 128`); on the band
`2n ≤ cutN T ≤ Mfun T t/2` gives `n/M(t) ≤ 1/4 < 1/2`, where `Φ̃ ≡ 1`, so the derivative
vanishes. -/
lemma cbp_deriv_le_Aman {α T t : ℝ} (hT : 1 < T) (ht0 : 0 < t)
    (hML : 2 * cutN T ≤ Mfun T t) {n : ℕ} (hn1 : 1 ≤ n)
    (hratio : (n : ℝ) / Mfun T t ≤ 128) :
    t * ‖deriv (fun u => ccF α T u n) t‖ ≤ Aman α T n := by
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  have hMpos : 0 < Mfun T t := Mfun_pos hT ht0
  by_cases hband : 2 * (n:ℝ) ≤ cutN T
  · rw [Aman, if_pos hband]
    have hx0 : (0:ℝ) < (n:ℝ) / Mfun T t := div_pos hnpos hMpos
    have hxq : (n:ℝ) / Mfun T t < 1 / 2 := by
      rw [div_lt_iff₀ hMpos]
      nlinarith
    have hzero : deriv PhiTilde ((n:ℝ) / Mfun T t) = 0 := by
      rw [cc_deriv_PhiTilde_val (ne_of_gt hx0)]
      have hinv : (2:ℝ) < ((n:ℝ) / Mfun T t)⁻¹ := by
        rw [show (2:ℝ) = ((1/2:ℝ))⁻¹ by norm_num]
        exact (inv_lt_inv₀ (by norm_num) hx0).mpr hxq
      rw [cc_deriv_Phi_eq_zero_of_gt_two hinv, zero_div]
    rw [(cc_hasDerivAt_ccF hT ht0 hn1).deriv, hzero]
    simp
  · rw [Aman, if_neg hband]
    rw [(cc_hasDerivAt_ccF hT ht0 hn1).deriv,
      ← cc_deriv_PhiTilde_div_val hT ht0 (n:ℝ) hnpos,
      norm_mul, norm_mul, Complex.norm_conj, cc_norm_cpow_half n hn1, Complex.norm_real]
    have hd : ‖deriv (fun u => PhiTilde ((n:ℝ) / Mfun T u)) t‖ ≤ 1024 * ccCPhi / t :=
      cbp_deriv_PhiTilde_div_bound hT ht0 hnpos hratio
    have hnn : (0:ℝ) ≤ (n:ℝ) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (le_of_lt hnpos) _
    have hcn : (0:ℝ) ≤ ‖cCoef α n‖ := norm_nonneg _
    have step : ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ)
        * ‖deriv (fun u => PhiTilde ((n:ℝ) / Mfun T u)) t‖
        ≤ ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) * (1024 * ccCPhi / t) := by
      apply mul_le_mul_of_nonneg_left hd
      exact mul_nonneg hcn hnn
    calc t * (‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ)
          * ‖deriv (fun u => PhiTilde ((n:ℝ) / Mfun T u)) t‖)
        ≤ t * (‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) * (1024 * ccCPhi / t)) :=
          mul_le_mul_of_nonneg_left step (le_of_lt ht0)
      _ = 1024 * ccCPhi * ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) := by
          field_simp

/-! ## 2. Lemma 4 on a general window, applied to `B′ − B″` -/

/-- **Lemma 4 applied to `B′ − B″` on a window `[aT,bT]` with `b ≤ 2a`.**  The corrected `Lemma4`
is applied at `a' = 1`, `b' = b/a` and scale `T' = aT`, so that `[a'T', b'T'] = [aT, bT]`; the
coefficients `ccF α T · n` keep the original `T`.  The two bounds `Lemma4` needs are
`csb_val_le_Aman` and `cbp_deriv_le_Aman`, its regularity hypotheses are `continuous_ccF`,
`continuous_deriv_ccF`, `differentiableAt_ccF`, and the reindexing is `csb_ccF_sum`. -/
theorem cbp_lemma4_win {α : ℝ} (h4 : Lemma4) {T a b : ℝ} (hT : 1 < T)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 5 / 2) (hb2a : b ≤ 2 * a)
    (hδ : delta T ≤ 1 / 2)
    (hML : ∀ t ∈ Set.Icc (a * T) (b * T), 2 * cutN T ≤ Mfun T t)
    (hr : ∀ t ∈ Set.Icc (a * T) (b * T), ∀ n ∈ Finset.Icc 1 (KbBig T),
      (n : ℝ) / Mfun T t ≤ 128) :
    (∫ t in a * T..b * T, ‖DualBig α T t - DualPolShort α T t‖ ^ 2)
      ≤ Classical.choose h4 * (a * T + (KbBig T : ℝ))
        * ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2 := by
  obtain ⟨hKpos, hK4⟩ := Classical.choose_spec h4
  have habT : a * T ≤ b * T := by nlinarith
  have hKb : ⌊cutN T⌋₊ ≤ KbBig T := cutN_floor_le_KbBig hT hδ
  have hT0 : (0 : ℝ) < T := by linarith
  have haT : 0 < a * T := mul_pos ha hT0
  -- the rescaled window
  have hl : (1 : ℝ) * (a * T) = a * T := one_mul _
  have hr' : b / a * (a * T) = b * T := by field_simp
  have hIcc : Set.Icc (1 * (a * T)) (b / a * (a * T)) = Set.Icc (a * T) (b * T) := by
    rw [hl, hr']
  have h1ba : (1 : ℝ) < b / a := (one_lt_div ha).2 hab
  have hba2 : b / a ≤ 2 * 1 := by rw [div_le_iff₀ ha]; linarith
  have hba1 : b / a - 1 ≤ 1 := by
    have : b / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
    linarith
  have hbound := hK4 1 (b / a) le_rfl h1ba hba2 hba1 (a * T) haT (KbBig T) (Aman α T)
    (fun n _ => Aman_nonneg α T n) (fun n u => ccF α T u n)
    (fun n _ => continuous_ccF α T hT n)
    (fun n _ => continuous_deriv_ccF α T hT n)
    (fun n _ t _ => differentiableAt_ccF α T hT n t)
    (fun n hn t ht => by
      rw [hIcc] at ht
      exact csb_val_le_Aman hT (by nlinarith [ht.1, ht.2]) (hML t ht)
        (Finset.mem_Icc.1 hn).1)
    (fun n hn t ht => by
      rw [hIcc] at ht
      have ht0 : 0 < t := by nlinarith [ht.1, ht.2]
      by_cases hb2 : 2 * (n : ℝ) ≤ cutN T
      · rw [Aman, if_pos hb2]
        have hMpos : 0 < Mfun T t := Mfun_pos hT ht0
        have hnpos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.1 hn).1
        have hxq : (n : ℝ) / Mfun T t < 1 / 2 := by
          rw [div_lt_iff₀ hMpos]
          nlinarith [hML t ht, cutN_pos hT]
        have hzero : deriv PhiTilde ((n : ℝ) / Mfun T t) = 0 := by
          rw [cc_deriv_PhiTilde_val (ne_of_gt (div_pos hnpos hMpos))]
          have hinv : (2 : ℝ) < ((n : ℝ) / Mfun T t)⁻¹ := by
            rw [show (2:ℝ) = ((1/2:ℝ))⁻¹ by norm_num]
            exact (inv_lt_inv₀ (by norm_num) (div_pos hnpos hMpos)).mpr hxq
          rw [cc_deriv_Phi_eq_zero_of_gt_two hinv, zero_div]
        rw [(cc_hasDerivAt_ccF hT ht0 (Finset.mem_Icc.1 hn).1).deriv, hzero]
        simp
      · exact cbp_deriv_le_Aman hT ht0 (hML t ht)
          (Finset.mem_Icc.1 hn).1 (hr t ht n hn))
  have hcongr : (∫ t in a * T..b * T, ‖DualBig α T t - DualPolShort α T t‖ ^ 2)
      = ∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 (KbBig T),
          ccF α T t n * (((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le habT] at ht
    have ht0 : 0 < t := by nlinarith [ht.1, ht.2]
    have ht52 : t ≤ 5 * T / 2 := by nlinarith [ht.1, ht.2]
    rw [← csb_ccF_sum hT ht0 ht52 hKb, Complex.norm_conj]
  rw [hl, hr'] at hbound
  rw [hcongr]
  exact hbound

/-! ## 3. The band sum -/

/-- `Aman` is `16·ccAmp` (the constants `1024 = 16·64`). -/
lemma cbp_Aman_eq_sixteen_ccAmp (α T : ℝ) (n : ℕ) : Aman α T n = 16 * ccAmp α T n := by
  unfold Aman ccAmp
  split_ifs <;> ring

/-- **The telescoping** for a general index bound: the band sum of `ccAmp²` is
`lem8Sum α N − lem8Sum α ⌊cutN T/2⌋₊`.  Verbatim `cc_band_sum_eq` with `Kb T ↦ N`. -/
lemma cbp_band_sum_eq_gen {α T : ℝ} (hT : 1 < T) {N : ℕ} (hN : ⌊cutN T / 2⌋₊ ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (ccAmp α T n) ^ 2
      = (64 * ccCPhi) ^ 2 * (lem8Sum α (N : ℝ) - lem8Sum α (⌊cutN T / 2⌋₊)) := by
  set M := ⌊cutN T / 2⌋₊ with hM
  set s := Finset.Icc 1 N with hs
  set t := Finset.Icc 1 M with ht
  set G : ℕ → ℝ := fun n => (64 * ccCPhi) ^ 2 * (‖cCoef α n‖ ^ 2 / (n:ℝ)) with hG
  have hMnonneg : (0:ℝ) ≤ cutN T / 2 := by
    have := cutN_pos hT
    linarith
  have hiff : ∀ n : ℕ, (n ≤ M ↔ 2 * (n:ℝ) ≤ cutN T) := by
    intro n
    rw [hM, Nat.le_floor_iff hMnonneg]
    constructor <;> intro h <;> linarith
  have htsub : t ⊆ s := by
    intro n hn
    rw [hs, ht, Finset.mem_Icc] at *
    exact ⟨hn.1, le_trans hn.2 hN⟩
  have hstep1 : ∑ n ∈ s, (if n ≤ M then 0 else G n) = ∑ n ∈ s \ t, G n := by
    have h1 : ∑ n ∈ s.filter (fun n => ¬ (n ≤ M)), G n
        = ∑ n ∈ s, (if ¬ (n ≤ M) then G n else 0) :=
      Finset.sum_filter (p := fun n => ¬ (n ≤ M)) (f := G)
    have h1b : ∑ n ∈ s, (if n ≤ M then 0 else G n)
        = ∑ n ∈ s, (if ¬ (n ≤ M) then G n else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n ≤ M <;> simp [h]
    have h2 : s.filter (fun n => ¬ (n ≤ M)) = s \ t := by
      rw [ht, Finset.sdiff_eq_filter]
      refine Finset.filter_congr ?_
      intro n hn
      rw [hs, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      tauto
    rw [h1b, ← h1, h2]
  have hsum : ∑ n ∈ s, (ccAmp α T n) ^ 2 = ∑ n ∈ s, (if n ≤ M then 0 else G n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cc_amp_sq_eq α T (Finset.mem_Icc.1 hn).1]
    have hh := hiff n
    by_cases h : n ≤ M
    · simp [h, hh.mp h]
    · simp only [if_neg h, if_neg (fun hc => h (hh.mpr hc))]
      rw [hG]
  rw [hsum, hstep1]
  have hsums : ∑ n ∈ s, G n = (64 * ccCPhi) ^ 2 * lem8Sum α (N : ℝ) := by
    rw [hs, hG, lem8Sum, Finset.mul_sum]
    simp only [Nat.floor_natCast]
  have hsumt : ∑ n ∈ t, G n = (64 * ccCPhi) ^ 2 * lem8Sum α M := by
    rw [ht, hG, lem8Sum, Finset.mul_sum]
    simp only [Nat.floor_natCast]
  have hsd := Finset.sum_sdiff htsub (f := G)
  rw [hsums, hsumt] at hsd
  rw [hM]
  linarith

/-- `Mfun T (3T)` in closed form. -/
lemma cbp_Mfun_three {T : ℝ} (hT : 1 < T) :
    Mfun T (3 * T) = 9 * T / (4 * Real.pi ^ 2 * delta T) := by
  have hd : delta T ≠ 0 := ne_of_gt (delta_pos hT)
  have hTne : T ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < T)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Mfun
  rw [cutN]
  field_simp
  ring

/-- The index bound `KbBig T` against `T`. -/
lemma cbp_KbBig_le {T : ℝ} (hT : 1 < T) :
    (KbBig T : ℝ) ≤ 9 * T / (2 * Real.pi ^ 2 * delta T) := by
  have h0 : (0:ℝ) ≤ 2 * Mfun T (3 * T) := by
    have := Mfun_pos hT (by linarith : (0:ℝ) < 3 * T)
    linarith
  have h1 : ((KbBig T : ℕ) : ℝ) ≤ 2 * Mfun T (3 * T) := Nat.floor_le h0
  rw [cbp_Mfun_three hT] at h1
  have hd : delta T ≠ 0 := ne_of_gt (delta_pos hT)
  have hTne : T ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < T)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hkey : 2 * (9 * T / (4 * Real.pi ^ 2 * delta T))
      = 9 * T / (2 * Real.pi ^ 2 * delta T) := by
    field_simp
    ring
  linarith [h1, hkey.le, hkey.ge]

/-- **The band sum bound**: `∑ Aman² ≪ log T·(2 log log T + 16 + 5C)`, from the explicit Lemma 8. -/
lemma cbp_aman_sum_le {α T C : ℝ} (hC : 0 < C)
    (hCU : ∀ U : ℝ, 1 ≤ U → |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U))
    (hT : 1 < T) (hδ : delta T ≤ 1 / 2) (hL : 2 ≤ Real.log T)
    (hK1 : 1 ≤ (KbBig T : ℝ)) (hU2 : 1 ≤ ((⌊cutN T / 2⌋₊ : ℕ) : ℝ))
    (hK2 : ⌊cutN T / 2⌋₊ ≤ KbBig T) (hKb1 : 1 ≤ KbBig T) :
    ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2
      ≤ (256 * (64 * ccCPhi) ^ 2)
        * ((2 * Real.log (Real.log T) + 16 + 5 * C) * Real.log T) := by
  have hTpos : (0:ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := by linarith
  have hCb2 : (0:ℝ) ≤ (64 * ccCPhi) ^ 2 := by positivity
  have hCn : (0:ℝ) ≤ C := le_of_lt hC
  -- the two Lemma-8 bounds
  have e1 : lem8Sum α (KbBig T) ≤ (Real.log (KbBig T))^2 + C * (1 + Real.log (KbBig T)) := by
    have := (abs_le.1 (hCU (KbBig T) hK1)).2
    linarith
  have e2 : (Real.log (⌊cutN T / 2⌋₊ : ℝ))^2
      - C * (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ)) ≤ lem8Sum α (⌊cutN T / 2⌋₊) := by
    have := (abs_le.1 (hCU (⌊cutN T / 2⌋₊) hU2)).1
    linarith
  -- `log` bounds
  have hKble : (KbBig T : ℝ) ≤ T * (Real.log T) ^ (1/4 : ℝ) := by
    refine le_trans (cbp_KbBig_le hT) ?_
    have hd : (0:ℝ) < delta T := delta_pos hT
    have hdl : (0:ℝ) < (Real.log T) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos (1/4)
    have hrw : 1 / delta T = (Real.log T) ^ (1/4 : ℝ) := by
      rw [show delta T = ((Real.log T) ^ (1/4 : ℝ))⁻¹ by
        rw [delta, Real.rpow_neg (le_of_lt hLpos)]]
      simp
    have h9 : (9:ℝ) / (2 * Real.pi ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hrew : 9 * T / (2 * Real.pi ^ 2 * delta T)
        = (9 / (2 * Real.pi ^ 2)) * (T * (1 / delta T)) := by
      field_simp
    rw [hrew, hrw]
    calc (9 / (2 * Real.pi ^ 2)) * (T * (Real.log T) ^ (1/4 : ℝ))
        ≤ 1 * (T * (Real.log T) ^ (1/4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right h9
          nlinarith [hTpos, hdl]
      _ = T * (Real.log T) ^ (1/4 : ℝ) := one_mul _
  have hlogK : Real.log (KbBig T) ≤ Real.log T + (1/4) * Real.log (Real.log T) := by
    have hKpos : (0:ℝ) < (KbBig T : ℝ) := by exact_mod_cast hKb1
    have hdl : (0:ℝ) < (Real.log T) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos (1/4)
    have h1 : Real.log (KbBig T) ≤ Real.log (T * (Real.log T) ^ (1/4 : ℝ)) :=
      Real.log_le_log hKpos hKble
    have h2 : Real.log (T * (Real.log T) ^ (1/4 : ℝ))
        = Real.log T + (1/4) * Real.log (Real.log T) := by
      rw [Real.log_mul (ne_of_gt hTpos) (ne_of_gt hdl), Real.log_rpow hLpos]
    linarith [h1, h2.le, h2.ge]
  have hU2ge : cutN T / 4 ≤ (⌊cutN T / 2⌋₊ : ℝ) := by
    have h1 : cutN T / 2 < (⌊cutN T / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hlogU : Real.log T - (1/4) * Real.log (Real.log T) - Real.log 4
      ≤ Real.log (⌊cutN T / 2⌋₊ : ℝ) := by
    have h1 : Real.log (cutN T / 4) ≤ Real.log (⌊cutN T / 2⌋₊ : ℝ) :=
      Real.log_le_log (by linarith [cutN_pos hT]) hU2ge
    have h2 : Real.log (cutN T / 4) = Real.log T - (1/4) * Real.log (Real.log T) - Real.log 4 := by
      rw [Real.log_div (ne_of_gt (cutN_pos hT)) (by norm_num), cc_log_cutN hT]
    linarith [h1, h2.le, h2.ge]
  have hU21 : (⌊cutN T / 2⌋₊ : ℝ) ≤ (KbBig T : ℝ) := by
    have h2 : ⌊cutN T / 2⌋₊ ≤ KbBig T := hK2
    exact_mod_cast h2
  have hK0 : (0:ℝ) < (KbBig T : ℝ) := by linarith
  have hu0 : (0:ℝ) < ((⌊cutN T / 2⌋₊ : ℕ) : ℝ) := by linarith
  have hlog21 : Real.log (⌊cutN T / 2⌋₊ : ℝ) ≤ Real.log (KbBig T) :=
    Real.log_le_log (by linarith) hU21
  have hlog40 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hminus : Real.log (KbBig T) - Real.log (⌊cutN T / 2⌋₊ : ℝ)
      ≤ Real.log (Real.log T) + 8 := by
    have hlog4 : Real.log 4 ≤ 8 := by
      have := Real.log_le_self (by norm_num : (0:ℝ) ≤ 4); linarith
    have hm0 : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
    linarith
  have hlogUup : Real.log (⌊cutN T / 2⌋₊ : ℝ)
      ≤ Real.log T - (1/4) * Real.log (Real.log T) := by
    have h1 : (⌊cutN T / 2⌋₊ : ℝ) ≤ cutN T / 2 := by
      have := Nat.floor_le (show (0:ℝ) ≤ cutN T / 2 by linarith [cutN_pos hT])
      linarith
    have h2 : Real.log (⌊cutN T / 2⌋₊ : ℝ) ≤ Real.log (cutN T / 2) :=
      Real.log_le_log (by linarith [cutN_pos hT]) h1
    have h3 : Real.log (cutN T / 2) = Real.log T - (1/4) * Real.log (Real.log T) - Real.log 2 := by
      rw [Real.log_div (ne_of_gt (cutN_pos hT)) (by norm_num), cc_log_cutN hT]
    have h4 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [h2, h3.le, h3.ge, h4]
  have hplus : Real.log (KbBig T) + Real.log (⌊cutN T / 2⌋₊ : ℝ) ≤ 2 * Real.log T := by
    linarith
  have hdiff0 : (0:ℝ) ≤ Real.log (KbBig T) - Real.log (⌊cutN T / 2⌋₊ : ℝ) := by linarith
  have hlogU0 : (0:ℝ) ≤ Real.log (⌊cutN T / 2⌋₊ : ℝ) := Real.log_nonneg hU2
  have hplus0 : (0:ℝ) ≤ Real.log (KbBig T) + Real.log (⌊cutN T / 2⌋₊ : ℝ) := by linarith
  have hsq : (Real.log (KbBig T))^2 - (Real.log (⌊cutN T / 2⌋₊ : ℝ))^2
      = (Real.log (KbBig T) - Real.log (⌊cutN T / 2⌋₊ : ℝ))
        * (Real.log (KbBig T) + Real.log (⌊cutN T / 2⌋₊ : ℝ)) := by ring
  have hdiff : (Real.log (KbBig T))^2 - (Real.log (⌊cutN T / 2⌋₊ : ℝ))^2
      ≤ (2 * Real.log (Real.log T) + 16) * Real.log T := by
    rw [hsq]
    calc (Real.log (KbBig T) - Real.log (⌊cutN T / 2⌋₊ : ℝ))
          * (Real.log (KbBig T) + Real.log (⌊cutN T / 2⌋₊ : ℝ))
        ≤ (Real.log (Real.log T) + 8) * (2 * Real.log T) :=
          mul_le_mul hminus hplus hplus0 (by linarith)
      _ = (2 * Real.log (Real.log T) + 16) * Real.log T := by ring
  have hadd : C * (1 + Real.log (KbBig T)) + C * (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ))
      ≤ 5 * C * Real.log T := by
    have h3 : 1 + Real.log (KbBig T) + (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ))
        ≤ 5 * Real.log T := by linarith
    calc C * (1 + Real.log (KbBig T)) + C * (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ))
        = C * ((1 + Real.log (KbBig T)) + (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ))) := by ring
      _ ≤ C * (5 * Real.log T) := mul_le_mul_of_nonneg_left h3 hCn
      _ = 5 * C * Real.log T := by ring
  have hinner : lem8Sum α (KbBig T) - lem8Sum α (⌊cutN T / 2⌋₊)
      ≤ (2 * Real.log (Real.log T) + 16 + 5 * C) * Real.log T := by
    linarith [e1, e2, hdiff, hadd]
  have hstep : ∑ n ∈ Finset.Icc 1 (KbBig T), (ccAmp α T n) ^ 2
      = (64 * ccCPhi) ^ 2 * (lem8Sum α (KbBig T) - lem8Sum α (⌊cutN T / 2⌋₊)) :=
    cbp_band_sum_eq_gen hT hK2
  have hA : ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2
      = 256 * ∑ n ∈ Finset.Icc 1 (KbBig T), (ccAmp α T n) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cbp_Aman_eq_sixteen_ccAmp]; ring
  rw [hA, hstep]
  have hb : (0:ℝ) ≤ (2 * Real.log (Real.log T) + 16 + 5 * C) * Real.log T := by
    have hm0 : (0:ℝ) ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
    have hc : (0:ℝ) ≤ 5 * C := by linarith
    exact mul_nonneg (by linarith) (le_of_lt hLpos)
  calc 256 * ((64 * ccCPhi) ^ 2 * (lem8Sum α (KbBig T) - lem8Sum α (⌊cutN T / 2⌋₊)))
      ≤ 256 * ((64 * ccCPhi) ^ 2
          * ((2 * Real.log (Real.log T) + 16 + 5 * C) * Real.log T)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hinner hCb2
    _ = (256 * (64 * ccCPhi) ^ 2)
          * ((2 * Real.log (Real.log T) + 16 + 5 * C) * Real.log T) := by ring


/-! ## 4. The AFE error on a general window -/

/-- `DualBig` is continuous on `(0,∞)` (verbatim `continuousOn_DualPol`). -/
lemma cbp_continuousOn_DualBig {α T : ℝ} (hT : 1 < T) :
    ContinuousOn (fun t : ℝ => DualBig α T t) (Set.Ioi 0) := by
  unfold DualBig
  refine continuousOn_finset_sum _ fun j₁ hj₁ => continuousOn_finset_sum _ fun j₂ hj₂ => ?_
  exact continuousOn_bterm hT (Finset.mem_Icc.1 hj₁).1 (Finset.mem_Icc.1 hj₂).1

lemma cbp_intervalIntegrable_of_contOn {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (h : ContinuousOn f (Set.Ioi 0)) :
    IntervalIntegrable f volume c d := by
  refine h.mono ?_ |>.intervalIntegrable
  rcases le_or_gt c d with hcd | hcd
  · rw [Set.uIcc_of_le hcd]; intro x hx; exact lt_of_lt_of_le hc hx.1
  · rw [Set.uIcc_of_ge (le_of_lt hcd)]; intro x hx; exact lt_of_lt_of_le hd hx.1

/-- **The (9)-step error on a general window** `[0.7T, 2.5T]`: Theorem 5 at the cutoff `cutN T`
and Corollary 6 at `cutX T`.  Verbatim `step9_pointwise_gen`'s argument with the window relaxed. -/
theorem cbp_afe_err {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h5 : Theorem5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ,
      7 * T / 10 ≤ t → t ≤ 5 * T / 2 →
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖
        ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε := by
  have hh : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity
  have hhlt : 1 / (100 * Real.pi ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    nlinarith [Real.two_le_pi]
  obtain ⟨K, hKpos, hK⟩ := h5 (α / 2) (by linarith) (by linarith) (ε / 2) (by linarith)
    (1 / (100 * Real.pi ^ 2)) hh hhlt
  obtain ⟨K', hK'pos, hK'⟩ := cor6 hα hα1 h5 (ε / 2) (by linarith)
  refine ⟨K + K', by positivity, Real.exp 16 + 16, ?_⟩
  intro T hT t ht1 ht2
  have hexp : (0:ℝ) < Real.exp 16 := Real.exp_pos 16
  have hTge : (16:ℝ) ≤ T := by linarith
  have hT1 : 1 < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos hT1
  have hL16 : (16:ℝ) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr (by linarith)
  have hLleT : Real.log T ≤ T := Real.log_le_self (le_of_lt hT0)
  have ht0 : (0:ℝ) < t := by nlinarith
  have ht2' : (2:ℝ) ≤ t := by nlinarith
  have hNpos : 0 < cutN T := cutN_pos hT1
  have hNle : cutN T ≤ T := by
    rw [cutN]
    have h1 : delta T ≤ 1 := delta_le_one (by linarith)
    nlinarith
  have hdelta_ge : 1 / Real.log T ≤ delta T := by
    have hq : (Real.log T) ^ (1/4 : ℝ) ≤ Real.log T := by
      calc (Real.log T) ^ (1/4 : ℝ) ≤ (Real.log T) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ Real.log T)
              (by norm_num)
        _ = Real.log T := Real.rpow_one _
    have hqpos : (0:ℝ) < (Real.log T) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hdt : delta T = ((Real.log T) ^ (1/4 : ℝ))⁻¹ := by
      rw [delta, Real.rpow_neg (le_of_lt hLpos)]
    rw [hdt, show (1:ℝ) / Real.log T = (Real.log T)⁻¹ by ring]
    exact (inv_le_inv₀ hLpos hqpos).mpr hq
  have hNge : 1 / (100 * Real.pi ^ 2) ≤ cutN T := by
    have h1 : 1 / Real.log T * T ≤ cutN T := by
      rw [cutN]
      exact mul_le_mul_of_nonneg_right hdelta_ge (le_of_lt hT0)
    have h2 : 1 / (100 * Real.pi ^ 2) ≤ (1 / Real.log T) * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
      have h3 : (1:ℝ) / (100 * Real.pi ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
      nlinarith
    linarith
  have hQpos : (0:ℝ) < (t / (2 * Real.pi)) ^ 2 := by
    have hq : (0:ℝ) < t / (2 * Real.pi) := by positivity
    positivity
  have hMge : 1 / (100 * Real.pi ^ 2) ≤ Mfun T t := by
    rw [Mfun]
    have hq : 49 * T ^ 2 / (400 * Real.pi ^ 2) ≤ (t / (2 * Real.pi)) ^ 2 := by
      have hsq : 49 * T ^ 2 / (400 * Real.pi ^ 2) = (7 * T / 10 / (2 * Real.pi)) ^ 2 := by
        rw [div_pow, mul_pow]; norm_num; ring
      rw [hsq]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact div_le_div_of_nonneg_right ht1 (by positivity)
    have hstep : 49 * T ^ 2 / (400 * Real.pi ^ 2) / T ≤ (t / (2 * Real.pi)) ^ 2 / cutN T := by
      have hA : 49 * T ^ 2 / (400 * Real.pi ^ 2) * cutN T
          ≤ (t / (2 * Real.pi)) ^ 2 * cutN T :=
        mul_le_mul_of_nonneg_right hq (le_of_lt hNpos)
      have hB : (t / (2 * Real.pi)) ^ 2 * cutN T ≤ (t / (2 * Real.pi)) ^ 2 * T :=
        mul_le_mul_of_nonneg_left hNle (le_of_lt hQpos)
      rw [div_le_div_iff₀ hT0 hNpos]
      exact le_trans hA hB
    have heq : 49 * T ^ 2 / (400 * Real.pi ^ 2) / T = 49 * T / (400 * Real.pi ^ 2) := by
      field_simp
    have hlast : 1 / (100 * Real.pi ^ 2) ≤ 49 * T / (400 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hTge, Real.pi_pos]
    linarith [hlast, hstep, heq.le, heq.ge]
  have hNM : cutN T * Mfun T t = (t / (2 * Real.pi)) ^ 2 := by
    rw [Mfun]
    field_simp
  have hkey5 : ‖Zsq α t - DP α (cutN T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mfun T t) t‖
      ≤ K * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ (ε / 2) :=
    hK α (by linarith) (le_of_lt hα1) t ht2' (cutN T) (Mfun T t) hNge hMge hNM
  have htq : t / (2 * Real.pi) ≤ 5 * T / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, hT0]
  have h2sq : (t / (2 * Real.pi)) ^ 2 ≤ (5 * T / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) htq 2
  have hX1 : 2 * (t / (2 * Real.pi)) ^ 2 < cutX T := by
    rw [cutX]; nlinarith
  have htq2 : (7 * T / 10) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht1 2
  have hX2 : cutX T ≤ 25 * t ^ 2 := by
    rw [cutX]; nlinarith
  have hkey6 : ‖Zsq α t - DP α (cutX T) t‖ ≤ K' * t ^ (-1 + ε) := by
    refine le_trans (hK' t ht2' (cutX T) hX1 hX2) ?_
    have h1 : t ^ (-1 + ε / 2) ≤ t ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ t) (by linarith)
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hK'pos)
  have hdecomp : B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t
      = (Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mfun T t) t)
        - (Zsq α t - DP α (cutX T) t) := by
    rw [DualBig_eq_DualDP hT1 ht0 (by linarith : t ≤ 5 * T / 2)]
    unfold B
    ring
  rw [hdecomp]
  have htri := norm_sub_le (Zsq α t - DP α (cutN T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mfun T t) t)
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
  have hmono : K' * t ^ (-1 + ε) ≤ K' * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hK'pos)
    exact mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg (le_of_lt ht0) _)
  have hmono1 : K * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2)
      ≤ K * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by
    have hc : (0 : ℝ) ≤ K * (cutN T) ^ (-(1 / 2) : ℝ) :=
      mul_nonneg (le_of_lt hKpos) hNnn
    calc K * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2)
        = (K * (cutN T) ^ (-(1 / 2) : ℝ)) * t ^ (ε / 2) := by ring
      _ ≤ (K * (cutN T) ^ (-(1 / 2) : ℝ)) * t ^ ε :=
          mul_le_mul_of_nonneg_left hpow1 hc
      _ = K * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by ring
  calc ‖(Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mfun T t) t)
        - (Zsq α t - DP α (cutX T) t)‖
      ≤ ‖Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mfun T t) t‖
        + ‖Zsq α t - DP α (cutX T) t‖ := htri
    _ ≤ K * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2) + K' * t ^ (-1 + ε) :=
        add_le_add hkey5 hkey6
    _ ≤ K * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε)
        + K' * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := add_le_add hmono1 hmono
    _ = (K + K') * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε := by ring

/-- **The error term integrated over a window**: `(1/T)∫‖err‖² ≤ C²(b−a)(cutN T)^{-1}(bT)^{2ε}`. -/
lemma cbp_err_L2 {α T : ℝ} (hα : 0 < α) (hT : 1 < T) {C ε a b : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (herr : ∀ t ∈ Set.Icc (a * T) (b * T),
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖
        ≤ C * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) :
    (1 / T) * (∫ t in a * T..b * T,
        ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖ ^ 2)
      ≤ C ^ 2 * (b - a) * (cutN T) ^ (-(1 : ℝ)) * (b * T) ^ (2 * ε) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hNpos : 0 < cutN T := cutN_pos hT
  have haT : 0 < a * T := mul_pos ha hT0
  have hbT : 0 < b * T := mul_pos hb hT0
  have hcN : (0:ℝ) ≤ (cutN T) ^ (-(1 : ℝ)) := Real.rpow_nonneg (le_of_lt hNpos) _
  have hFcont : ContinuousOn
      (fun t : ℝ => ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖ ^ 2)
      (Set.Ioi 0) :=
    (((continuous_B hα T).continuousOn.sub
      ((continuous_chi_crit.pow 2).continuousOn.mul (cbp_continuousOn_DualBig hT))).norm.pow 2)
  have hsq : ∀ t : ℝ, 0 < t →
      (C * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) ^ 2
        = C ^ 2 * (cutN T) ^ (-(1 : ℝ)) * t ^ (2 * ε) := by
    intro t ht0
    have hx2 : ((cutN T) ^ (-(1 / 2) : ℝ)) ^ 2 = (cutN T) ^ (-(1 : ℝ)) := by
      have h1 : ((cutN T) ^ (-(1 / 2) : ℝ)) ^ 2
          = ((cutN T) ^ (-(1 / 2) : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [h1, ← Real.rpow_mul (le_of_lt hNpos),
        show (-(1 / 2 : ℝ)) * (2:ℝ) = -1 by norm_num]
    have ht2 : (t ^ ε) ^ 2 = t ^ (2 * ε) := by
      have h1 : (t ^ ε) ^ 2 = (t ^ ε) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [h1, ← Real.rpow_mul (le_of_lt ht0), show ε * (2:ℝ) = 2 * ε by ring]
    rw [mul_pow, mul_pow, hx2, ht2]
  have hpt : ∀ t ∈ Set.Icc (a * T) (b * T),
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖ ^ 2
        ≤ C ^ 2 * (cutN T) ^ (-(1 : ℝ)) * (b * T) ^ (2 * ε) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le haT ht.1
    have h1 := herr t ht
    calc ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖ ^ 2
        ≤ (C * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * (cutN T) ^ (-(1 : ℝ)) * t ^ (2 * ε) := hsq t ht0
      _ ≤ C ^ 2 * (cutN T) ^ (-(1 : ℝ)) * (b * T) ^ (2 * ε) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg C) hcN)
          exact Real.rpow_le_rpow (le_of_lt ht0) ht.2 (by linarith)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by nlinarith : a * T ≤ b * T)
    (cbp_intervalIntegrable_of_contOn haT hbT hFcont)
    (cbp_intervalIntegrable_of_contOn haT hbT continuousOn_const)
    (fun x hx => hpt x hx)
  have hconst : (∫ t in a * T..b * T, C ^ 2 * (cutN T) ^ (-(1 : ℝ)) * (b * T) ^ (2 * ε))
      = (b * T - a * T) * (C ^ 2 * (cutN T) ^ (-(1 : ℝ)) * (b * T) ^ (2 * ε)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hstep : (1 / T) * (∫ t in a * T..b * T,
        ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖ ^ 2)
      ≤ (1 / T) * ((b * T - a * T)
          * (C ^ 2 * (cutN T) ^ (-(1 : ℝ)) * (b * T) ^ (2 * ε))) := by
    rw [← hconst]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  have hTne : T ≠ 0 := ne_of_gt hT0
  refine le_trans hstep (le_of_eq ?_)
  field_simp


/-! ## 5. Assembly: `CollarSideB` -/

/-- `Mfun T (3T) = 16 Mfun T (3T/4)`. -/
lemma cbp_Mfun_ratio {T : ℝ} (hT : 1 < T) :
    Mfun T (3 * T) = 16 * Mfun T (3 * T / 4) := by
  have hd : delta T ≠ 0 := ne_of_gt (delta_pos hT)
  have hTne : T ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < T)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Mfun
  rw [cutN]
  field_simp
  ring

/-- `Mfun T (3T/4)` in closed form. -/
lemma cbp_Mfun_34 {T : ℝ} (hT : 1 < T) :
    Mfun T (3 * T / 4) = 9 * T / (64 * Real.pi ^ 2 * delta T) := by
  have hd : delta T ≠ 0 := ne_of_gt (delta_pos hT)
  have hTne : T ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < T)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Mfun
  rw [cutN]
  field_simp
  ring

/-- **Lemma 4 on a side window**, with the two hypotheses of Lemma 4 derived from
`3/4 ≤ a` and `2 cutN T ≤ Mfun T (aT)`.  The window must satisfy `b ≤ 2a` (corrected `Lemma4`). -/
theorem cbp_lemma4_side {α : ℝ} (h4 : Lemma4) {T a b : ℝ} (hT : 1 < T)
    (ha : 3 / 4 ≤ a) (hab : a < b) (hb : b ≤ 5 / 2) (hb2a : b ≤ 2 * a)
    (hδ : delta T ≤ 1 / 2) (hML : 2 * cutN T ≤ Mfun T (a * T)) :
    (∫ t in a * T..b * T, ‖DualBig α T t - DualPolShort α T t‖ ^ 2)
      ≤ Classical.choose h4 * (a * T + (KbBig T : ℝ))
        * ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2 := by
  have hT0 : (0:ℝ) < T := by linarith
  have haT : 0 < a * T := by nlinarith
  have hML' : ∀ t ∈ Set.Icc (a * T) (b * T), 2 * cutN T ≤ Mfun T t := by
    intro t ht
    exact le_trans hML (Mfun_mono hT (by nlinarith) ht.1)
  have hr : ∀ t ∈ Set.Icc (a * T) (b * T), ∀ n ∈ Finset.Icc 1 (KbBig T),
      (n : ℝ) / Mfun T t ≤ 128 := by
    intro t ht n hn
    have ht0 : 0 < t := lt_of_lt_of_le haT ht.1
    have hmt : 0 < Mfun T t := Mfun_pos hT ht0
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnN : n ≤ KbBig T := (Finset.mem_Icc.1 hn).2
    have h1 : ((n : ℝ)) ≤ 2 * Mfun T (3 * T) := by
      have h2 : ((n : ℝ)) ≤ ((KbBig T : ℕ) : ℝ) := by exact_mod_cast hnN
      have h3 : ((KbBig T : ℕ) : ℝ) ≤ 2 * Mfun T (3 * T) :=
        Nat.floor_le (by have := Mfun_pos hT (by linarith : (0:ℝ) < 3 * T); linarith)
      linarith
    have h3T : 3 * T / 4 ≤ a * T := by
      have hq := mul_le_mul_of_nonneg_right ha (le_of_lt hT0)
      calc 3 * T / 4 = (3/4) * T := by ring
        _ ≤ a * T := hq
    have h2 : Mfun T (3 * T / 4) ≤ Mfun T t :=
      Mfun_mono hT (by linarith) (le_trans h3T ht.1)
    have h3 : Mfun T (3 * T) = 16 * Mfun T (3 * T / 4) := cbp_Mfun_ratio hT
    have h4 : 0 < Mfun T (3 * T / 4) := Mfun_pos hT (by linarith)
    rw [div_le_iff₀ hmt]
    nlinarith [h1, h2, h3, h4, hmt]
  exact cbp_lemma4_win h4 hT (by linarith : 0 < a) hab hb hb2a hδ hML' hr

set_option maxHeartbeats 8000000 in
/-- **The collar for `B` with constant `3η`**, from Lemma 3, Lemma 4, Theorem 5 and the explicit
Lemma 8.  This is `CollarSideD`'s `collarSideB_quant` with its conclusion weakened from `η` to
`3η`: each window is bounded by `3·(η/6) + 3·(η/6) + 3·(η/6) = (3/2)η` times `L²` (the original
claimed `η/2`, an arithmetic slip that went unnoticed because `CollarSideD` was never built).
`cbp_collarSideB_quant` below applies it at `η/3`. -/
theorem cbp_collarSideB_aux {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (h3 : Lemma3) (h4 : Lemma4) (h5 : Theorem5)
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ∀ η : ℝ, 0 < η → ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (1 / T) * ((∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2)
          + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2))
        ≤ 3 * η * (Real.log T) ^ 2 := by
  obtain ⟨cS, hcS0, hS⟩ := csb_short_window h3
  obtain ⟨C8, hC8pos, hCU⟩ := hs8
  set K4 : ℝ := Classical.choose h4 with hK4def
  have hK4pos : 0 < K4 := by
    rw [hK4def]; exact (Classical.choose_spec h4).1
  obtain ⟨Caf, hCafpos, Taf, hafe⟩ := cbp_afe_err hα hα1 h5 (ε := 1 / 4) (by norm_num)
  set A2 : ℝ := 512 * K4 * (64 * ccCPhi) ^ 2 with hA2def
  have hCPhi2 : (0:ℝ) < (64 * ccCPhi) ^ 2 := by
    have := ccCPhi_pos; positivity
  have hA2pos : 0 < A2 := by rw [hA2def]; positivity
  intro η hη
  set θ₀ : ℝ := min (1 / 4) (η / (24 * cS)) with hθ0def
  have hθ0pos : 0 < θ₀ := by
    rw [hθ0def]
    exact lt_min (by norm_num) (by positivity)
  have hθ0le : θ₀ ≤ 1 / 4 := by rw [hθ0def]; exact min_le_left _ _
  have hθ0sq : θ₀ ≤ η / (24 * cS) := by rw [hθ0def]; exact min_le_right _ _
  refine ⟨θ₀, hθ0pos, ?_⟩
  intro θ hθ0 hθ
  set L1 : ℝ := max 100000000 (max (2 * (C8 + 1)) (max ((512 * cS / η) ^ 4)
      (max ((8 * A2 * (24 + 5 * C8) / η) ^ 2) (Real.sqrt (16 * Caf ^ 2 / η))))) with hL1def
  refine ⟨max (Real.exp L1 + 16) Taf, ?_⟩
  intro T hT
  have hTafe : Taf ≤ T := le_trans (le_max_right _ _) hT
  have hTbig : Real.exp L1 + 16 ≤ T := le_trans (le_max_left _ _) hT
  have hexp : (0:ℝ) < Real.exp L1 := Real.exp_pos L1
  have hT16 : (16:ℝ) ≤ T := by linarith
  have hT1 : 1 < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hLge : L1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr (by linarith)
  rw [hL1def] at hLge
  have hLa : (100000000:ℝ) ≤ Real.log T := le_trans (le_max_left _ _) hLge
  have hLb : 2 * (C8 + 1) ≤ Real.log T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLge)
  have hLc : (512 * cS / η) ^ 4 ≤ Real.log T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLge))
  have hLd : (8 * A2 * (24 + 5 * C8) / η) ^ 2 ≤ Real.log T :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLge)))
  have hLe : Real.sqrt (16 * Caf ^ 2 / η) ≤ Real.log T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLge)))
  set L := Real.log T with hLdef
  have hL4 : (4:ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hL1r : (1:ℝ) ≤ L := by linarith
  have hLbig : (100:ℝ) ≤ L ^ (1/4 : ℝ) := by
    have h1 : (100:ℝ) = (100000000:ℝ) ^ (1/4 : ℝ) := by norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by norm_num) hLa (by norm_num)
  have hm0 : (0:ℝ) ≤ Real.log L := Real.log_nonneg hL1r
  have hδ : delta T ≤ 1 / 100 := by
    have h1 : delta T = ((Real.log T) ^ (1/4 : ℝ))⁻¹ := by
      rw [delta, Real.rpow_neg (le_of_lt hLpos)]
    rw [h1, ← hLdef, show (1:ℝ) / 100 = (100:ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by linarith : (0:ℝ) < L ^ (1/4:ℝ))
      (by norm_num : (0:ℝ) < 100)).mpr hLbig
  have hδhalf : delta T ≤ 1 / 2 := by linarith
  have hNpos : 0 < cutN T := cutN_pos hT1
  have hNle : cutN T ≤ T := by
    rw [cutN]
    have h1 : delta T ≤ 1 := by linarith
    nlinarith
  have hcut_ge : T ^ (3/4:ℝ) ≤ cutN T := by
    have hLleT : Real.log T ≤ T := Real.log_le_self (le_of_lt hT0)
    have hLq : L ^ (1/4:ℝ) ≤ T ^ (1/4:ℝ) :=
      Real.rpow_le_rpow (le_of_lt hLpos) (by rw [hLdef]; exact hLleT) (by norm_num)
    have hinv : T ^ (-(1/4):ℝ) ≤ L ^ (-(1/4):ℝ) := by
      rw [Real.rpow_neg (le_of_lt hT0), Real.rpow_neg (le_of_lt hLpos)]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hT0 _) (Real.rpow_pos_of_pos hLpos _)).mpr hLq
    have hcut : cutN T = T * L ^ (-(1/4):ℝ) := by rw [cutN, delta, mul_comm]
    calc T ^ (3/4:ℝ) = T ^ (1 - 1/4 : ℝ) := by norm_num
      _ = T ^ (1:ℝ) / T ^ (1/4:ℝ) := by rw [Real.rpow_sub hT0]
      _ = T * T ^ (-(1/4):ℝ) := by
            rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg (le_of_lt hT0)]
      _ ≤ T * L ^ (-(1/4):ℝ) := mul_le_mul_of_nonneg_left hinv (le_of_lt hT0)
      _ = cutN T := hcut.symm
  have hT34 : (8:ℝ) ≤ T ^ (3/4:ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 16) hT16 (by norm_num : (0:ℝ) ≤ 3/4)
    rwa [show (16:ℝ) ^ (3/4:ℝ) = 8 from by norm_num] at h1
  have hcut2 : 2 ≤ cutN T := by linarith
  have hMy : 2 * Mfun T (3 * T / 4) = 9 * T / (32 * Real.pi ^ 2 * delta T) := by
    rw [cbp_Mfun_34 hT1]
    have hd : delta T ≠ 0 := ne_of_gt (delta_pos hT1)
    have hTne : T ≠ 0 := ne_of_gt hT0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hML : 2 * cutN T ≤ Mfun T (3 * T / 4) := by
    have hd : (0:ℝ) < delta T := delta_pos hT1
    have hδ2 : (delta T) ^ 2 ≤ 1 / 10000 := by nlinarith
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    rw [cbp_Mfun_34 hT1, show cutN T = delta T * T from rfl,
      show 2 * (delta T * T) ≤ 9 * T / (64 * Real.pi ^ 2 * delta T)
        ↔ 2 * (delta T * T) * (64 * Real.pi ^ 2 * delta T) ≤ 9 * T by
        rw [le_div_iff₀ (by positivity)]]
    have hkey : 2 * (delta T * T) * (64 * Real.pi ^ 2 * delta T)
        = 128 * Real.pi ^ 2 * T * (delta T) ^ 2 := by ring
    rw [hkey]
    have hb1 : 128 * Real.pi ^ 2 * T * (delta T) ^ 2 ≤ 128 * Real.pi ^ 2 * T * (1/10000) :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    nlinarith [hb1, hT0, hpi2, Real.pi_pos]
  have hN1 : 1 ≤ ⌊cutN T⌋₊ := Nat.floor_pos.mpr (by linarith : (1:ℝ) ≤ cutN T)
  have hN1r : (1:ℝ) ≤ ((⌊cutN T⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN1
  have h4N : 4 * (⌊cutN T⌋₊ : ℝ) ≤ T := by
    have h1 : (⌊cutN T⌋₊ : ℝ) ≤ cutN T := Nat.floor_le (le_of_lt hNpos)
    have h2 : cutN T ≤ T / 100 := by rw [cutN]; nlinarith
    nlinarith
  have hKbge : (1:ℝ) ≤ 2 * Mfun T (3 * T) := by
    rw [cbp_Mfun_three hT1]
    have hd : (0:ℝ) < delta T := delta_pos hT1
    have hδ1 : delta T ≤ 1 := by linarith
    rw [show 2 * (9 * T / (4 * Real.pi ^ 2 * delta T)) = 9 * T / (2 * Real.pi ^ 2 * delta T) by
      field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, hδ1, hT16, Real.pi_gt_three, Real.pi_lt_four]
  have hK1 : 1 ≤ KbBig T := Nat.floor_pos.mpr hKbge
  have hK1r : (1:ℝ) ≤ (KbBig T : ℝ) := by exact_mod_cast hK1
  have hK2 : ⌊cutN T / 2⌋₊ ≤ KbBig T :=
    le_trans (Nat.floor_mono (by linarith : cutN T / 2 ≤ cutN T))
      (cutN_floor_le_KbBig hT1 hδhalf)
  have hU2 : 1 ≤ ((⌊cutN T / 2⌋₊ : ℕ) : ℝ) := by
    have h1 : (1:ℝ) ≤ cutN T / 2 := by linarith
    have h2 : 1 ≤ ⌊cutN T / 2⌋₊ := Nat.floor_pos.mpr h1
    exact_mod_cast h2
  have hKb_le : (KbBig T : ℝ) ≤ 2 * Mfun T (3 * T) :=
    Nat.floor_le (by have := Mfun_pos hT1 (by linarith : (0:ℝ) < 3 * T); linarith)
  have hKbT : (KbBig T : ℝ) ≤ (1 / delta T) * T := by
    refine le_trans (cbp_KbBig_le hT1) ?_
    have h9' : (9:ℝ) / (2 * Real.pi ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have hd : (0:ℝ) < 1 / delta T := by
      apply div_pos one_pos; exact delta_pos hT1
    have heq : 9 * T / (2 * Real.pi ^ 2 * delta T)
        = (9 / (2 * Real.pi ^ 2)) * ((1 / delta T) * T) := by
      field_simp
    rw [heq]
    calc (9 / (2 * Real.pi ^ 2)) * ((1 / delta T) * T) ≤ 1 * ((1 / delta T) * T) := by
          apply mul_le_mul_of_nonneg_right h9'
          exact mul_nonneg (le_of_lt hd) (le_of_lt hT0)
      _ = (1 / delta T) * T := one_mul _
  have hlem8 : lem8Sum α (cutN T) ≤ 2 * L ^ 2 := by
    have h1 : (1:ℝ) ≤ cutN T := by linarith
    have h2 := (abs_le.1 (hCU (cutN T) h1)).2
    have hlog : Real.log (cutN T) ≤ L := by
      rw [hLdef]; exact Real.log_le_log hNpos hNle
    have hlog0 : (0:ℝ) ≤ Real.log (cutN T) := Real.log_nonneg h1
    nlinarith [h2, hlog, hlog0, hLpos, hL1r, hLb]
  have hδinv : (1 / delta T) = L ^ (1/4 : ℝ) := by
    rw [delta, ← hLdef, Real.rpow_neg (le_of_lt hLpos), one_div, inv_inv]
  -- the two log bounds for the band sum
  have hlogL : Real.log L ≤ 4 * L ^ (1/4 : ℝ) := by
    have h1 : (0:ℝ) < L ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have h2 : Real.log (L ^ (1/4 : ℝ)) ≤ L ^ (1/4 : ℝ) := Real.log_le_self (le_of_lt h1)
    rw [Real.log_rpow hLpos] at h2
    linarith
  have hLq1 : (1:ℝ) ≤ L ^ (1/4 : ℝ) := Real.one_le_rpow hL1r (by norm_num)
  -- the pointwise error hypothesis
  -- per-window bound
  have hwin : ∀ (a b : ℝ), 3 / 4 ≤ a → a < b → b ≤ 5 / 2 → b - a = θ →
      2 * cutN T ≤ Mfun T (a * T) →
      (1 / T) * (∫ t in a * T..b * T, ‖B α T t‖ ^ 2) ≤ (3 * η / 2) * L ^ 2 := by
    intro a b ha hab hb hdba hMLw
    have ha0 : (0:ℝ) < a := by linarith
    have hb0 : (0:ℝ) < b := by linarith
    have habT : a * T ≤ b * T := by nlinarith
    have heqθ : b - a = θ := hdba
    -- (i) `B″`
    have hB2 := hS hT1 ha0 hab hN1 h4N
    have hB2' : (1 / T) * (∫ t in a * T..b * T, ‖DualPolShort α T t‖ ^ 2) ≤ η / 6 * L ^ 2 := by
      refine le_trans hB2 ?_
      have hquot : (⌊cutN T⌋₊ : ℝ) / T ≤ delta T := by
        have h1 : (⌊cutN T⌋₊ : ℝ) ≤ delta T * T := by
          have h2 : (⌊cutN T⌋₊ : ℝ) ≤ cutN T := Nat.floor_le (le_of_lt hNpos)
          rwa [cutN] at h2
        rw [div_le_iff₀ hT0]
        exact h1
      have hbase : ((b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) ≤ θ + 4 * delta T := by
        rw [heqθ, mul_div_assoc]
        have h4q : 4 * ((⌊cutN T⌋₊ : ℝ) / T) ≤ 4 * delta T :=
          mul_le_mul_of_nonneg_left hquot (by norm_num)
        linarith [h4q]
      have hmain : cS * ((b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) * lem8Sum α (cutN T)
          ≤ cS * (θ + 4 * delta T) * (2 * L ^ 2) := by
        have h1 : cS * ((b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T)
            ≤ cS * (θ + 4 * delta T) := mul_le_mul_of_nonneg_left hbase (le_of_lt hcS0)
        have hX : (0:ℝ) ≤ (b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T := by
          have : (0:ℝ) ≤ 4 * (⌊cutN T⌋₊ : ℝ) / T := by positivity
          linarith
        have hcX : (0:ℝ) ≤ cS * ((b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) :=
          mul_nonneg (le_of_lt hcS0) hX
        have step1 : cS * ((b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) * lem8Sum α (cutN T)
            ≤ cS * ((b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) * (2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hlem8 hcX
        have step2 : cS * ((b - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) * (2 * L ^ 2)
            ≤ cS * (θ + 4 * delta T) * (2 * L ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        linarith [step1, step2]
      refine le_trans hmain ?_
      -- `cS(θ + 4δ)·2L² ≤ η/6 L²`
      have hθb : cS * θ ≤ η / 24 := by
        have h1 : θ ≤ θ₀ := by nlinarith [hθ0, hθ]
        have h2 : cS * θ ≤ cS * (η / (24 * cS)) := by
          apply mul_le_mul_of_nonneg_left (le_trans h1 hθ0sq) (le_of_lt hcS0)
        calc cS * θ ≤ cS * (η / (24 * cS)) := h2
          _ = η / 24 := by field_simp
      have hδb : 4 * cS * delta T ≤ η / 24 := by
        have hQ : (512 * cS / η) ≤ L ^ (1/4 : ℝ) := by
          have hx0 : (0:ℝ) < 512 * cS / η := by positivity
          have hbase : ((512 * cS / η) ^ 4 : ℝ) = (512 * cS / η) ^ ((4:ℕ) : ℝ) :=
            (Real.rpow_natCast (512 * cS / η) 4).symm
          have h2 : (((512 * cS / η) ^ 4 : ℝ) ^ (1/4:ℝ)) = 512 * cS / η := by
            rw [hbase, ← Real.rpow_mul (le_of_lt hx0),
              show (((4:ℕ):ℝ)) * (1/4) = 1 by norm_num, Real.rpow_one]
          have h1 : (((512 * cS / η) ^ 4 : ℝ) ^ (1/4:ℝ)) ≤ L ^ (1/4:ℝ) :=
            Real.rpow_le_rpow (by positivity) hLc (by norm_num)
          linarith [h1, h2.le, h2.ge]
        have h1 : delta T ≤ η / (512 * cS) := by
          have hdt : delta T = ((Real.log T) ^ (1/4 : ℝ))⁻¹ := by
            rw [delta, Real.rpow_neg (le_of_lt hLpos)]
          rw [hdt, ← hLdef, show η / (512 * cS) = (512 * cS / η)⁻¹ by field_simp]
          exact (inv_le_inv₀ (by linarith : (0:ℝ) < L ^ (1/4:ℝ))
            (by positivity : (0:ℝ) < 512 * cS / η)).mpr hQ
        have hcSne : cS ≠ 0 := ne_of_gt hcS0
        have h2 : 4 * cS * (η / (512 * cS)) = η / 128 := by
          field_simp
          ring
        have h3 : 4 * cS * delta T ≤ 4 * cS * (η / (512 * cS)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith [h2, h3]
      have hsum2 : cS * (θ + 4 * delta T) ≤ η / 12 := by nlinarith [hθb, hδb]
      have hfin : cS * (θ + 4 * delta T) * (2 * L ^ 2) ≤ η / 6 * L ^ 2 := by
        have hL2 : (0:ℝ) < L ^ 2 := by positivity
        nlinarith [hsum2, hL2]
      linarith [hfin]
    -- (ii) `B′ − B″`
    have hb2a : b ≤ 2 * a := by linarith [heqθ, hθ, hθ0le]
    have hB1 := cbp_lemma4_side (α := α) h4 hT1 ha hab hb hb2a hδhalf hMLw
    have hS2 := cbp_aman_sum_le hC8pos hCU hT1 hδhalf (by linarith : 2 ≤ Real.log T)
      hK1r hU2 hK2 hK1
    have hS3 : ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2
        ≤ 256 * (64 * ccCPhi) ^ 2 * ((24 + 5 * C8) * L ^ (1/4 : ℝ) * L) := by
      refine le_trans hS2 ?_
      have h1 : 2 * Real.log L + 16 + 5 * C8 ≤ (24 + 5 * C8) * L ^ (1/4 : ℝ) := by
        nlinarith [hlogL, hLq1, hC8pos]
      have h3 : (2 * Real.log L + 16 + 5 * C8) * Real.log T
          ≤ ((24 + 5 * C8) * L ^ (1/4 : ℝ)) * L := by
        rw [hLdef]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hLpos)
      calc 256 * (64 * ccCPhi) ^ 2 * ((2 * Real.log L + 16 + 5 * C8) * Real.log T)
          ≤ 256 * (64 * ccCPhi) ^ 2 * (((24 + 5 * C8) * L ^ (1/4 : ℝ)) * L) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 256 * (64 * ccCPhi) ^ 2 * ((24 + 5 * C8) * L ^ (1/4 : ℝ) * L) := by ring
    have hratio : (a * T + (KbBig T : ℝ)) / T ≤ 2 * L ^ (1/4 : ℝ) := by
      have hKbT' : ((KbBig T : ℝ)) / T ≤ L ^ (1/4 : ℝ) := by
        have h1 : ((KbBig T : ℝ)) / T ≤ (1 / delta T) := by
          rw [div_le_iff₀ hT0]
          nlinarith [hKbT]
        rwa [hδinv] at h1
      have h2 : (a * T + (KbBig T : ℝ)) / T = a + (KbBig T : ℝ) / T := by
        field_simp
      have h3 : a ≤ L ^ (1/4 : ℝ) := by linarith [hb, hab, hLbig]
      rw [h2]
      linarith [hKbT', h3]
    have hB1' : (1 / T) * (∫ t in a * T..b * T,
        ‖DualBig α T t - DualPolShort α T t‖ ^ 2) ≤ η / 6 * L ^ 2 := by
      have h1 : (1 / T) * (∫ t in a * T..b * T, ‖DualBig α T t - DualPolShort α T t‖ ^ 2)
          ≤ K4 * ((a * T + (KbBig T : ℝ)) / T)
            * ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2 := by
        have h2 : (1 / T) * (∫ t in a * T..b * T, ‖DualBig α T t - DualPolShort α T t‖ ^ 2)
            ≤ (1 / T) * (Classical.choose h4 * (a * T + (KbBig T : ℝ))
              * ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2) :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
        have h3 : (1 / T) * (Classical.choose h4 * (a * T + (KbBig T : ℝ))
              * ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2)
            = K4 * ((a * T + (KbBig T : ℝ)) / T)
              * ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2 := by
          rw [hK4def, div_eq_mul_inv, div_eq_mul_inv]
          ring
        rw [← h3]
        exact h2
      refine le_trans h1 ?_
      have hSnn : (0:ℝ) ≤ ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2 :=
        Finset.sum_nonneg fun n _ => by positivity
      have hbase2 : (0:ℝ) ≤ (a * T + (KbBig T : ℝ)) / T := by
        have h2 : (0:ℝ) ≤ (KbBig T : ℝ) := by positivity
        have h3 : (0:ℝ) ≤ a * T := by
          have h4 : (0:ℝ) ≤ a := by linarith
          positivity
        exact div_nonneg (by linarith) (le_of_lt hT0)
      have step : K4 * ((a * T + (KbBig T : ℝ)) / T)
            * ∑ n ∈ Finset.Icc 1 (KbBig T), (Aman α T n) ^ 2
          ≤ K4 * (2 * L ^ (1/4 : ℝ)) * (256 * (64 * ccCPhi) ^ 2
              * ((24 + 5 * C8) * L ^ (1/4 : ℝ) * L)) := by
        have ha1 : K4 * ((a * T + (KbBig T : ℝ)) / T) ≤ K4 * (2 * L ^ (1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (le_of_lt hK4pos)
        exact mul_le_mul ha1 hS3 hSnn (by positivity)
      refine le_trans step ?_
      have hX : (0:ℝ) ≤ 8 * A2 * (24 + 5 * C8) / η := by positivity
      have hsqrt : 8 * A2 * (24 + 5 * C8) / η ≤ L ^ (1/2 : ℝ) := by
        have h0 : ((8 * A2 * (24 + 5 * C8) / η) ^ 2 : ℝ)
            = (8 * A2 * (24 + 5 * C8) / η) ^ ((2:ℕ) : ℝ) :=
          (Real.rpow_natCast (8 * A2 * (24 + 5 * C8) / η) 2).symm
        have h1 : (((8 * A2 * (24 + 5 * C8) / η) ^ 2 : ℝ) ^ (1/2:ℝ)) ≤ L ^ (1/2:ℝ) :=
          Real.rpow_le_rpow (by positivity) hLd (by norm_num)
        have h2 : (((8 * A2 * (24 + 5 * C8) / η) ^ 2 : ℝ) ^ (1/2:ℝ))
            = 8 * A2 * (24 + 5 * C8) / η := by
          rw [h0, ← Real.rpow_mul hX, show (((2:ℕ):ℝ)) * (1/2) = 1 by norm_num, Real.rpow_one]
        linarith [h1, h2.le, h2.ge]
      have hkey2 : A2 * (24 + 5 * C8) ≤ η / 8 * L ^ (1/2 : ℝ) := by
        have h2 : (8 * A2 * (24 + 5 * C8) / η) * (η / 8)
            ≤ L ^ (1/2 : ℝ) * (η / 8) :=
          mul_le_mul_of_nonneg_right hsqrt (by positivity)
        have h3 : (8 * A2 * (24 + 5 * C8) / η) * (η / 8) = A2 * (24 + 5 * C8) := by
          field_simp
        linarith [h2, h3.le, h3.ge]
      have hLsq : L ^ (1/2 : ℝ) * L ^ (1/2 : ℝ) = L := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hLsq2 : L ^ (1/4 : ℝ) * L ^ (1/4 : ℝ) = L ^ (1/2 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hLeq : K4 * (2 * L ^ (1/4 : ℝ)) * (256 * (64 * ccCPhi) ^ 2
            * ((24 + 5 * C8) * L ^ (1/4 : ℝ) * L))
          = (A2 * (24 + 5 * C8)) * ((L ^ (1/4 : ℝ) * L ^ (1/4 : ℝ)) * L) := by
        rw [hA2def]
        ring
      rw [hLeq, hLsq2]
      have hLp : (0:ℝ) < L ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hLpos _
      have hfin4 : (A2 * (24 + 5 * C8)) * (L ^ (1/2 : ℝ) * L) ≤ η / 6 * L ^ 2 := by
        have h1 : (A2 * (24 + 5 * C8)) * (L ^ (1/2 : ℝ) * L)
            ≤ (η / 8 * L ^ (1/2 : ℝ)) * (L ^ (1/2 : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hkey2 (by positivity)
        have h2 : (η / 8 * L ^ (1/2 : ℝ)) * (L ^ (1/2 : ℝ) * L)
            = η / 8 * (L ^ (1/2 : ℝ) * L ^ (1/2 : ℝ)) * L := by ring
        rw [h2, hLsq] at h1
        nlinarith only [h1, hη, sq_nonneg L]
      exact hfin4
    -- (iii) the AFE error
    have herr : ∀ t ∈ Set.Icc (a * T) (b * T),
        ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖
          ≤ Caf * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (1/4 : ℝ) := by
      intro t ht
      exact hafe T hTafe t (by nlinarith [ht.1, ha, hT0]) (by nlinarith [ht.2, hb, hT0])
    have hB3 := cbp_err_L2 hα hT1 hCafpos (by norm_num : (0:ℝ) < 1/4) ha0 hb0 (le_of_lt hab) herr
    have hB3' : (1 / T) * (∫ t in a * T..b * T,
        ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualBig α T t‖ ^ 2)
        ≤ η / 6 * L ^ 2 := by
      refine le_trans hB3 ?_
      have hbT : b * T ≤ 5 * T / 2 := by nlinarith
      have hbt0 : (0:ℝ) < b * T := by positivity
      have hdTpos : (0:ℝ) < delta T * T := by
        have hd := delta_pos hT1
        positivity
      have hTq1 : (0:ℝ) < T ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hT0 _
      have hLqpos : (0:ℝ) < L ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
      have hc1 : (cutN T) ^ (-(1:ℝ)) = 1 / (delta T * T) := by
        rw [cutN, Real.rpow_neg (le_of_lt hdTpos), Real.rpow_one, one_div]
      have hsq : (b * T) ^ (2 * (1/4 : ℝ)) = (b * T) ^ (1/2 : ℝ) := by norm_num
      have hdt : delta T = (L ^ (1/4 : ℝ))⁻¹ := by
        rw [delta, ← hLdef, Real.rpow_neg (le_of_lt hLpos)]
      have hsqle : (b * T) ^ (1/2 : ℝ) ≤ 2 * T ^ (1/2 : ℝ) := by
        have h1 : (b * T) ^ (1/2 : ℝ) ≤ (5 * T / 2) ^ (1/2 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hbt0) hbT (by norm_num)
        have h2 : (5 * T / 2 : ℝ) ^ (1/2 : ℝ) ≤ 2 * T ^ (1/2 : ℝ) := by
          rw [show (5 * T / 2 : ℝ) = (5/2) * T by ring,
            Real.mul_rpow (by norm_num) (le_of_lt hT0)]
          have h3 : ((5:ℝ)/2) ^ (1/2 : ℝ) ≤ 2 := by
            have h4 : ((5:ℝ)/2) ^ (1/2 : ℝ) ≤ (4:ℝ) ^ (1/2 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            have h5 : ((4:ℝ)) ^ (1/2 : ℝ) = 2 := by
              rw [show (4:ℝ) = 2 ^ 2 by norm_num,
                show ((2:ℝ) ^ 2) = (2:ℝ) ^ ((2:ℕ) : ℝ) by
                  rw [Real.rpow_natCast],
                ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
                show ((2:ℕ):ℝ) * (1/2) = 1 by norm_num, Real.rpow_one]
            linarith [h4, h5]
          nlinarith [h3, hTq1]
        linarith [h1, h2]
      have hTsq : T ^ (1/2 : ℝ) * T ^ (1/2 : ℝ) = T := by
        rw [← Real.rpow_add hT0]; norm_num
      have hLq_le_Tq : L ^ (1/4:ℝ) ≤ T ^ (1/2:ℝ) := by
        have h3 : L ^ (1/4:ℝ) ≤ T ^ (1/4:ℝ) :=
          Real.rpow_le_rpow (le_of_lt hLpos)
            (by rw [hLdef]; exact Real.log_le_self (le_of_lt hT0)) (by norm_num)
        have h4 : T ^ (1/4:ℝ) ≤ T ^ (1/2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith [h3, h4]
      have hqq : (1 / (delta T * T)) * T ^ (1/2 : ℝ) ≤ 1 := by
        have e : (1:ℝ) / (delta T * T) = L ^ (1/4:ℝ) / T := by
          rw [hdt]
          have h1 : L ^ (1/4:ℝ) ≠ 0 := ne_of_gt hLqpos
          have h2 : T ≠ 0 := ne_of_gt hT0
          field_simp
        rw [e, div_mul_eq_mul_div, div_le_one hT0]
        calc L ^ (1/4:ℝ) * T ^ (1/2:ℝ) ≤ T ^ (1/2:ℝ) * T ^ (1/2:ℝ) :=
              mul_le_mul_of_nonneg_right hLq_le_Tq (le_of_lt hTq1)
          _ = T := hTsq
      have hstep : Caf ^ 2 * (b - a) * (1 / (delta T * T)) * (b * T) ^ (1/2 : ℝ)
          ≤ 2 * Caf ^ 2 := by
        rw [heqθ]
        have hb1 : Caf ^ 2 * θ * (1 / (delta T * T)) * (b * T) ^ (1/2 : ℝ)
            ≤ Caf ^ 2 * θ * (1 / (delta T * T)) * (2 * T ^ (1/2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hsqle
          positivity
        have hh1 : Caf ^ 2 * θ * (1 / (delta T * T)) * (2 * T ^ (1/2 : ℝ))
            = 2 * Caf ^ 2 * θ * ((1 / (delta T * T)) * T ^ (1/2 : ℝ)) := by ring
        have hθ1 : θ ≤ 1/4 := le_trans hθ hθ0le
        rw [hh1] at hb1
        have hθX : 2 * Caf ^ 2 * θ * ((1 / (delta T * T)) * T ^ (1/2 : ℝ))
            ≤ 2 * Caf ^ 2 * (1/4) * ((1 / (delta T * T)) * T ^ (1/2 : ℝ)) := by
          have h1 : 2 * Caf ^ 2 * θ ≤ 2 * Caf ^ 2 * (1/4) :=
            mul_le_mul_of_nonneg_left hθ1 (by positivity)
          calc 2 * Caf ^ 2 * θ * ((1 / (delta T * T)) * T ^ (1/2 : ℝ))
              = (2 * Caf ^ 2 * θ) * ((1 / (delta T * T)) * T ^ (1/2 : ℝ)) := by ring
            _ ≤ (2 * Caf ^ 2 * (1/4)) * ((1 / (delta T * T)) * T ^ (1/2 : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
        have hX1 : 2 * Caf ^ 2 * (1/4) * ((1 / (delta T * T)) * T ^ (1/2 : ℝ))
            ≤ 2 * Caf ^ 2 * (1/4) * 1 :=
          mul_le_mul_of_nonneg_left hqq (by positivity)
        have hlast : 2 * Caf ^ 2 * (1/4) * 1 ≤ 2 * Caf ^ 2 := by
          nlinarith only [sq_nonneg Caf]
        linarith [hb1, hθX, hX1, hlast]
      rw [hc1, hsq]
      refine le_trans hstep ?_
      have hLe2 : 16 * Caf ^ 2 / η ≤ L ^ 2 := by
        have h1 : (Real.sqrt (16 * Caf ^ 2 / η)) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hLe 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have h16 : 16 * Caf ^ 2 ≤ L ^ 2 * η := (div_le_iff₀ hη).1 hLe2
      nlinarith [h16, sq_nonneg Caf, hη, sq_nonneg L]

    -- combine the three
    set err : ℝ → ℂ := fun x => B α T x
        - chi (1 / 2 + (x : ℂ) * Complex.I) ^ 2 * DualBig α T x with herrdef
    have hpoint : ∀ x ∈ Set.Icc (a * T) (b * T),
        ‖B α T x‖ ^ 2 ≤ 3 * ‖DualBig α T x - DualPolShort α T x‖ ^ 2
          + 3 * ‖DualPolShort α T x‖ ^ 2 + 3 * ‖err x‖ ^ 2 := by
      intro x _
      have hchi : ‖chi (1 / 2 + (x : ℂ) * Complex.I) ^ 2 * DualBig α T x‖
          = ‖DualBig α T x‖ := norm_chi_sq_mul x _
      have e1 : ‖B α T x‖ ≤ ‖DualBig α T x‖ + ‖err x‖ := by
        have h1 : B α T x = chi (1 / 2 + (x : ℂ) * Complex.I) ^ 2 * DualBig α T x + err x := by
          rw [herrdef]; ring
        calc ‖B α T x‖ = ‖chi (1 / 2 + (x : ℂ) * Complex.I) ^ 2 * DualBig α T x + err x‖ := by
              rw [h1]
          _ ≤ ‖chi (1 / 2 + (x : ℂ) * Complex.I) ^ 2 * DualBig α T x‖ + ‖err x‖ :=
              norm_add_le _ _
          _ = ‖DualBig α T x‖ + ‖err x‖ := by rw [hchi]
      have e2 : ‖DualBig α T x‖ ≤ ‖DualBig α T x - DualPolShort α T x‖
          + ‖DualPolShort α T x‖ := by
        have h1 : DualBig α T x = (DualBig α T x - DualPolShort α T x) + DualPolShort α T x := by
          ring
        calc ‖DualBig α T x‖ = ‖(DualBig α T x - DualPolShort α T x) + DualPolShort α T x‖ := by
              conv_lhs => rw [h1]
          _ ≤ _ := norm_add_le _ _
      have h1 := norm_nonneg (DualBig α T x - DualPolShort α T x)
      have h2 := norm_nonneg (DualPolShort α T x)
      have h3 := norm_nonneg (err x)
      have h4 := norm_nonneg (B α T x)
      have hb1 : ‖B α T x‖ ≤ ‖DualBig α T x - DualPolShort α T x‖
          + ‖DualPolShort α T x‖ + ‖err x‖ := by linarith [e1, e2]
      nlinarith only [hb1, h1, h2, h3, h4,
        sq_nonneg (‖DualBig α T x - DualPolShort α T x‖ - ‖DualPolShort α T x‖),
        sq_nonneg (‖DualPolShort α T x‖ - ‖err x‖),
        sq_nonneg (‖DualBig α T x - DualPolShort α T x‖ - ‖err x‖)]
    have hcont_err : ContinuousOn (fun x : ℝ => ‖err x‖ ^ 2) (Set.Ioi 0) := by
      rw [herrdef]
      exact ((continuous_B hα T).continuousOn.sub
        ((continuous_chi_crit.pow 2).continuousOn.mul (cbp_continuousOn_DualBig hT1))).norm.pow 2
    have hcont1 : ContinuousOn
        (fun x : ℝ => ‖DualBig α T x - DualPolShort α T x‖ ^ 2) (Set.Ioi 0) :=
      ((cbp_continuousOn_DualBig hT1).sub (continuous_DualPolShort (α := α) (T := T)).continuousOn).norm.pow 2
    have hcont2 : ContinuousOn (fun x : ℝ => ‖DualPolShort α T x‖ ^ 2) (Set.Ioi 0) :=
      continuous_DualPolShort.continuousOn.norm.pow 2
    have hcontB : ContinuousOn (fun x : ℝ => ‖B α T x‖ ^ 2) (Set.Ioi 0) :=
      (continuous_B hα T).continuousOn.norm.pow 2
    have hmono := intervalIntegral.integral_mono_on (μ := volume) habT
      (cbp_intervalIntegrable_of_contOn (by positivity : (0:ℝ) < a * T)
        (by positivity : (0:ℝ) < b * T) hcontB)
      ((((cbp_intervalIntegrable_of_contOn (by positivity : (0:ℝ) < a * T)
          (by positivity : (0:ℝ) < b * T) hcont1).const_mul 3).add
        ((cbp_intervalIntegrable_of_contOn (by positivity : (0:ℝ) < a * T)
          (by positivity : (0:ℝ) < b * T) hcont2).const_mul 3)).add
        ((cbp_intervalIntegrable_of_contOn (by positivity : (0:ℝ) < a * T)
          (by positivity : (0:ℝ) < b * T) hcont_err).const_mul 3))
      (fun x hx => hpoint x hx)
    have hlin : (∫ x in a * T..b * T, 3 * ‖DualBig α T x - DualPolShort α T x‖ ^ 2
          + 3 * ‖DualPolShort α T x‖ ^ 2 + 3 * ‖err x‖ ^ 2)
        = 3 * (∫ x in a * T..b * T, ‖DualBig α T x - DualPolShort α T x‖ ^ 2)
          + 3 * (∫ x in a * T..b * T, ‖DualPolShort α T x‖ ^ 2)
          + 3 * (∫ x in a * T..b * T, ‖err x‖ ^ 2) := by
      have i1 := (cbp_intervalIntegrable_of_contOn (by positivity : (0:ℝ) < a * T)
          (by positivity : (0:ℝ) < b * T) hcont1).const_mul 3
      have i2 := (cbp_intervalIntegrable_of_contOn (by positivity : (0:ℝ) < a * T)
          (by positivity : (0:ℝ) < b * T) hcont2).const_mul 3
      have i3 := (cbp_intervalIntegrable_of_contOn (by positivity : (0:ℝ) < a * T)
          (by positivity : (0:ℝ) < b * T) hcont_err).const_mul 3
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      all_goals first
        | exact i1 | exact i2 | exact i3 | exact i1.add i2 | exact i2.add i3
    have hfin : (1 / T) * (∫ x in a * T..b * T, ‖B α T x‖ ^ 2)
        ≤ 3 * ((1 / T) * (∫ x in a * T..b * T,
              ‖DualBig α T x - DualPolShort α T x‖ ^ 2))
          + 3 * ((1 / T) * (∫ x in a * T..b * T, ‖DualPolShort α T x‖ ^ 2))
          + 3 * ((1 / T) * (∫ x in a * T..b * T, ‖err x‖ ^ 2)) := by
      rw [hlin] at hmono
      have h2 := mul_le_mul_of_nonneg_left hmono (le_of_lt (one_div_pos.mpr hT0))
      have h3 : (1 / T) * (3 * (∫ x in a * T..b * T,
              ‖DualBig α T x - DualPolShort α T x‖ ^ 2)
            + 3 * (∫ x in a * T..b * T, ‖DualPolShort α T x‖ ^ 2)
            + 3 * (∫ x in a * T..b * T, ‖err x‖ ^ 2))
          = 3 * ((1 / T) * (∫ x in a * T..b * T,
              ‖DualBig α T x - DualPolShort α T x‖ ^ 2))
            + 3 * ((1 / T) * (∫ x in a * T..b * T, ‖DualPolShort α T x‖ ^ 2))
            + 3 * ((1 / T) * (∫ x in a * T..b * T, ‖err x‖ ^ 2)) := by
        field_simp
      rw [h3] at h2
      exact h2
    have herrEq : (1 / T) * (∫ x in a * T..b * T, ‖err x‖ ^ 2)
        = (1 / T) * (∫ x in a * T..b * T,
            ‖B α T x - chi (1 / 2 + (x : ℂ) * Complex.I) ^ 2 * DualBig α T x‖ ^ 2) := by
      rw [herrdef]
    rw [herrEq] at hfin
    linarith [hfin, hB1', hB2', hB3']
  have hML1 : 2 * cutN T ≤ Mfun T ((1 - θ) * T) := by
    refine le_trans hML (Mfun_mono hT1 (by linarith) (by nlinarith))
  have hML2 : 2 * cutN T ≤ Mfun T (2 * T) := by
    refine le_trans hML (Mfun_mono hT1 (by linarith) (by nlinarith))
  have hw1 := hwin (1 - θ) 1 (by linarith) (by linarith) (by linarith) (by ring) hML1
  have hw2 := hwin 2 (2 + θ) (by norm_num) (by linarith) (by linarith) (by ring) hML2
  have hw1' : (1 / T) * (∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2) ≤ (3 * η / 2) * L ^ 2 := by
    simpa using hw1
  have hkey : (1 / T) * ((∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2)
        + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2))
      = (1 / T) * (∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2)
        + (1 / T) * (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2) := by ring
  rw [hkey]
  linarith [hw1', hw2, hLpos]

/-- **The collar for `B`**, from Lemma 3, Lemma 4, Theorem 5 and the explicit Lemma 8:
`cbp_collarSideB_aux` at `η/3`. -/
theorem cbp_collarSideB_quant {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (h3 : Lemma3) (h4 : Lemma4) (h5 : Theorem5)
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    CollarSideB α := by
  intro η hη
  obtain ⟨θ₀, hθ₀, h⟩ := cbp_collarSideB_aux hα hα1 h3 h4 h5 hs8 (η / 3) (by positivity)
  refine ⟨θ₀, hθ₀, fun θ hθ hθle => ?_⟩
  obtain ⟨T₀, hT₀⟩ := h θ hθ hθle
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 := hT₀ T hT
  have h2 : 3 * (η / 3) * (Real.log T) ^ 2 = η * (Real.log T) ^ 2 := by ring
  rw [h2] at h1
  exact h1

/-- `IrrExp` is monotone in the exponent; used to supply the `2 ≤ mu` that `hs8_of_vaughan`
needs from an arbitrary `IrrExp α mu`. -/
theorem cbp_irrExp_max {α mu : ℝ} (h : IrrExp α mu) : IrrExp α (max mu 2) := by
  obtain ⟨c, hc, hb⟩ := h
  refine ⟨c, hc, fun p q hq => le_trans ?_ (hb p q hq)⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow : (q : ℝ) ^ (-(max mu 2)) ≤ (q : ℝ) ^ (-mu) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (le_max_left _ _))
  exact mul_le_mul_of_nonneg_left hpow hc.le

end D4

