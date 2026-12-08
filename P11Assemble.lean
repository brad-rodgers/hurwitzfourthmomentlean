import NearAbsorb
import P11FarCake

set_option maxHeartbeats 1600000

/-!
# `p11Data` from `FARCAKE`: the far conjunct, wired

The chain for the far conjunct, carried out:

`farMass = ∑ farTerm` (`farMass_eq_sum`) `≤ ∑ farA + ∑ farB` (`farTerm_le_A`, `farTerm_le_B`),
`∑ farA ≤ 1` (`farA_sum_le`, whose explicit numeric hypothesis is discharged here as
`m2_farA_hyp`), and `∑ farB = (2√2/N)·64δ_T³·∑_{z ∈ farSet}|Δ_z|^{-3}`
(`m2_sum_farB`), the last factor bounded by **`FARCAKE`**.

The absorption of `FARCAKE`'s two terms into `C₃ δ_T (log T)²/(sCut T)² + 1`: with
`c₀ = s δ/4`, `c₀^{-2} = 16 s^{-2}δ^{-2}` and `c₀^{-3} = 64 s^{-3}δ^{-3}`, so

* the `c₀^{-2}` term is `2√2·64·(8/3)·4·16·C·δ_T·D²/s² ≤ 32768·C·δ_T (log T)²/s²`;
* the `c₀^{-3}` term is `2√2·65536·Q₄/(N s³) ≤ 3·65536·(40 log T + 1)/s³ ≤ 9000000·δ_T (log T)²/s²`
  (using `Q₄/N ≤ 40 log T + 1` from `m2_Q4_le` and `δ_T s = (log T)^{-1/6}`, `L^{11/6} ≥ L`).

Hence `C₃ = 40000·C + 9000000`, and the `∑ farA ≤ 1` goes into the `+ 1`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 1. `FARCAKE` -/

/-- **`FARCAKE`**.  With `c₀ = sCut T · δ_T / 4`, `N = cutN T`, `U = 4N`,
`Q₄ = #{q ∈ pairBox α (cutX T) : ν_q ≤ U}`,

`∑_{z ∈ farSet α T (sCut T)} |ν_{z.2} − ν_{z.1}|^{-3}
  ≤ (8/3)·C·(4N)·(log 4N)²·c₀^{-2} + Q₄·16·c₀^{-3}`. -/
def FARCAKE (α C : ℝ) : Prop :=
  ∀ T : ℝ, 3 ≤ T →
    (∑ z ∈ farSet α T (sCut T), (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ))
      ≤ (8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
          * (sCut T * delta T / 4) ^ (-2 : ℤ)
        + (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) * 16
            * (sCut T * delta T / 4) ^ (-3 : ℤ)

/-! ## 2. `zpow` bookkeeping -/

lemma m2_zpow_neg_two {c : ℝ} (hc : 0 < c) : c ^ (-2 : ℤ) = 1 / c ^ 2 := by
  rw [zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, one_div]

lemma m2_zpow_neg_three {c : ℝ} (hc : 0 < c) : c ^ (-3 : ℤ) = 1 / c ^ 3 := by
  rw [zpow_neg, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, one_div]

/-! ## 3. Non-negativity of the two majorants -/

lemma m2_farA_nonneg {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    0 ≤ farA α T z := by
  rw [farA]
  have hTl : (0 : ℝ) < T * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith
  have h1 : (0 : ℝ) ≤ (T * Real.log 2) ^ (-3 : ℤ) := le_of_lt (zpow_pos hTl _)
  have h2 : (0 : ℝ) ≤ (nu α z.1) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (le_of_lt (nu_pos hα z.1)) _
  have h3 : (0 : ℝ) ≤ (nu α z.2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (le_of_lt (nu_pos hα z.2)) _
  have h4 : (0 : ℝ) ≤ (if nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2 ∧
      nu α z.2 < 2 * cutX T then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg h1 (mul_nonneg h2 h3)) h4

lemma m2_farB_nonneg {α T s : ℝ} (hα : 0 < α) (hT : 1 < T) (hN0 : 0 < cutN T)
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : 0 ≤ farB α T s z := by
  rw [farB]
  have hd : (0 : ℝ) < delta T := delta_pos hT
  have hcoef : (0 : ℝ) ≤ 2 * Real.sqrt 2 / cutN T * (64 * (delta T) ^ 3) := by positivity
  have h5 : (0 : ℝ) ≤ (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) := zpow_nonneg (abs_nonneg _) _
  have h4 : (0 : ℝ) ≤ (if (1 : ℝ) / 2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
      cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2| then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg hcoef h5) h4

/-! ## 4. `∑ farB` is the far-cake sum -/

theorem m2_sum_farB {α T s : ℝ} :
    (∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farB α T s z)
      = (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3) *
          ∑ z ∈ farSet α T s, (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) := by
  classical
  rw [show (∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farB α T s z)
      = (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3) *
          ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
            (if (1 : ℝ) / 2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
                cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2| then
              (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) else 0) from ?_]
  · rw [← Finset.sum_filter]
    rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [farB]
    split_ifs <;> ring

/-! ## 5. The pointwise split -/

theorem m2_farTerm_le_split {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hs : 0 < s)
    (hTs : s ≤ T * Real.log 2) (hN0 : 0 < cutN T) (hNX : cutN T ≤ cutX T)
    (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    farTerm α T s z ≤ farA α T z + farB α T s z := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  by_cases hr : (1 : ℝ) / 2 ≤ ratio α z ∧ ratio α z ≤ 2
  · have h1 := farTerm_le_B hα hT hs hN0 hNX hr
    have h2 : (0 : ℝ) ≤ farA α T z := m2_farA_nonneg hα hT0 z
    linarith
  · have h1 := farTerm_le_A hα hT hs hTs hN0 hNX hr
    have h2 : (0 : ℝ) ≤ farB α T s z := m2_farB_nonneg hα hT1 hN0 z
    linarith

end D4

namespace D4

/-! ## 6. `FARCAKE`'s two terms absorbed into `C₃ δ_T (log T)²/(sCut T)²` -/

theorem m2_far_absorb {α C T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (hT : 1 < T) (hL : 65536 ≤ Real.log T) (hN1 : 1 ≤ cutN T)
    (hs1 : 1 ≤ sCut T) (hδ1 : delta T ≤ 1)
    (hxL : 1 / α ≤ Real.log T)
    (hFarSum : (∑ z ∈ farSet α T (sCut T), (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ))
        ≤ (8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
            * (sCut T * delta T / 4) ^ (-2 : ℤ)
          + (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) * 16
              * (sCut T * delta T / 4) ^ (-3 : ℤ)) :
    (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3) *
        (∑ z ∈ farSet α T (sCut T), (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ))
      ≤ (40000 * C + 9000000) * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hN0 : (0 : ℝ) < cutN T := cutN_pos hT
  have hL0 : 0 < Real.log T := Real.log_pos hT
  have hL1 : 1 ≤ Real.log T := by linarith
  have hδ0 : (0 : ℝ) < delta T := delta_pos hT
  have hs0 : (0 : ℝ) < sCut T := by linarith
  have hc₀ : (0 : ℝ) < sCut T * delta T / 4 := by positivity
  have hK : (0 : ℝ) ≤ 2 * Real.sqrt 2 / cutN T * (64 * (delta T) ^ 3) := by positivity
  set Q4 : ℝ := (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) with hQ4def
  have hAid : 2 * Real.sqrt 2 / cutN T * (64 * (delta T) ^ 3)
      * ((8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (sCut T * delta T / 4) ^ (-2 : ℤ))
      = (2 * Real.sqrt 2 * (8 / 3) * 4096) * C * (delta T / (sCut T) ^ 2)
          * (Real.log (4 * cutN T)) ^ 2 := by
    rw [m2_zpow_neg_two hc₀]
    have hsq : (sCut T * delta T / 4) ^ 2 = sCut T ^ 2 * delta T ^ 2 / 16 := by ring
    rw [hsq]
    field_simp
    ring
  have hBid : 2 * Real.sqrt 2 / cutN T * (64 * (delta T) ^ 3)
      * (Q4 * 16 * (sCut T * delta T / 4) ^ (-3 : ℤ))
      = (2 * Real.sqrt 2 * 65536) * Q4 * (1 / (cutN T * (sCut T) ^ 3)) := by
    rw [m2_zpow_neg_three hc₀]
    have hcu : (sCut T * delta T / 4) ^ 3 = sCut T ^ 3 * delta T ^ 3 / 64 := by ring
    rw [hcu]
    field_simp
    ring
  have hstep : 2 * Real.sqrt 2 / cutN T * (64 * (delta T) ^ 3)
      * (∑ z ∈ farSet α T (sCut T), (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ))
      ≤ (2 * Real.sqrt 2 * (8 / 3) * 4096) * C * (delta T / (sCut T) ^ 2)
          * (Real.log (4 * cutN T)) ^ 2
        + (2 * Real.sqrt 2 * 65536) * Q4 * (1 / (cutN T * (sCut T) ^ 3)) := by
    have h := mul_le_mul_of_nonneg_left hFarSum hK
    rw [mul_add, hAid, hBid] at h
    exact h
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hD : Real.log (4 * cutN T) ≤ Real.log T := m2_log_four_cutN_le hT (by linarith)
  have hD0 : (0 : ℝ) ≤ Real.log (4 * cutN T) := by
    have := m2_half_log_le_log_four_cutN hT hL1
    linarith
  have hD2 : (Real.log (4 * cutN T)) ^ 2 ≤ (Real.log T) ^ 2 := by
    nlinarith [hD, hD0, hL0, sq_nonneg (Real.log (4 * cutN T)), sq_nonneg (Real.log T)]
  -- the `c₀^{-2}` term
  have hAterm : (2 * Real.sqrt 2 * (8 / 3) * 4096) * C * (delta T / (sCut T) ^ 2)
        * (Real.log (4 * cutN T)) ^ 2
      ≤ 40000 * C * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 := by
    have h1 : 2 * Real.sqrt 2 * (8 / 3) * 4096 ≤ 40000 := by nlinarith
    have h0 : (0 : ℝ) ≤ C * (delta T / (sCut T) ^ 2) * (Real.log (4 * cutN T)) ^ 2 := by positivity
    calc (2 * Real.sqrt 2 * (8 / 3) * 4096) * C * (delta T / (sCut T) ^ 2)
          * (Real.log (4 * cutN T)) ^ 2
        = (2 * Real.sqrt 2 * (8 / 3) * 4096) * (C * (delta T / (sCut T) ^ 2)
            * (Real.log (4 * cutN T)) ^ 2) := by ring
      _ ≤ 40000 * (C * (delta T / (sCut T) ^ 2) * (Real.log (4 * cutN T)) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 h0
      _ ≤ 40000 * (C * (delta T / (sCut T) ^ 2) * (Real.log T) ^ 2) := by
          have h0' : (0 : ℝ) ≤ 40000 * (C * (delta T / (sCut T) ^ 2)) := by positivity
          nlinarith [hD2]
      _ = 40000 * C * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 := by ring
  -- `Q₄/N ≤ 40 log T + 1`
  have hQ4le : Q4 ≤ 24 * cutN T / α + 16 * cutN T * Real.log T + 1 :=
    m2_Q4_le hα hα1 hT hN1 hL
  have hQ4N : Q4 / cutN T ≤ 40 * Real.log T + 1 := by
    have h1 : Q4 / cutN T ≤ (24 * cutN T / α + 16 * cutN T * Real.log T + 1) / cutN T := by
      rw [div_le_div_iff_of_pos_right hN0]
      exact hQ4le
    have h2 : (24 * cutN T / α + 16 * cutN T * Real.log T + 1) / cutN T
        = 24 / α + 16 * Real.log T + 1 / cutN T := by
      field_simp
    have h3 : 24 / α ≤ 24 * Real.log T := by
      have hx1 : (1 : ℝ) ≤ Real.log T * α := (div_le_iff₀ hα).mp hxL
      rw [div_le_iff₀ hα]
      nlinarith
    have h4 : 1 / cutN T ≤ 1 := by
      rw [div_le_one hN0]
      linarith
    linarith
  -- `δ_T · sCut T = (log T)^{-1/6}`, so `δ_T (log T)² sCut T = (log T)^{11/6} ≥ log T`
  have hδs : sCut T * delta T = (Real.log T) ^ (-(1 / 6) : ℝ) := m2_sCut_mul_delta hL0
  have hkey : 196608 * (40 * Real.log T + 1) ≤ 9000000 * delta T * (Real.log T) ^ 2 * sCut T := by
    have hpow : (Real.log T) ^ (-(1 / 6) : ℝ) * (Real.log T) ^ 2 = (Real.log T) ^ (11 / 6 : ℝ) := by
      rw [← Real.rpow_natCast (Real.log T) 2, ← Real.rpow_add hL0]
      norm_num
    have hge : (Real.log T) ^ (1 : ℝ) ≤ (Real.log T) ^ (11 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_one] at hge
    have hval : delta T * (Real.log T) ^ 2 * sCut T = (Real.log T) ^ (11 / 6 : ℝ) := by
      have e : delta T * (Real.log T) ^ 2 * sCut T
          = (Real.log T) ^ (-(1 / 6) : ℝ) * (Real.log T) ^ 2 := by
        rw [← hδs]
        ring
      rw [e, hpow]
    have hgoal2 : 9000000 * delta T * (Real.log T) ^ 2 * sCut T
        = 9000000 * (Real.log T) ^ (11 / 6 : ℝ) := by
      rw [show 9000000 * delta T * (Real.log T) ^ 2 * sCut T
          = 9000000 * (delta T * (Real.log T) ^ 2 * sCut T) by ring, hval]
    rw [hgoal2]
    nlinarith [hge, hL1]
  -- the `c₀^{-3}` term
  have hBterm : (2 * Real.sqrt 2 * 65536) * Q4 * (1 / (cutN T * (sCut T) ^ 3))
      ≤ 9000000 * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 := by
    have h1 : 2 * Real.sqrt 2 * 65536 ≤ 196608 := by nlinarith
    have hQ0 : (0 : ℝ) ≤ Q4 := by positivity
    have h2 : Q4 * (1 / (cutN T * (sCut T) ^ 3)) ≤ (40 * Real.log T + 1) / (sCut T) ^ 3 := by
      have h3 : Q4 ≤ (40 * Real.log T + 1) * cutN T := by
        have h4 := mul_le_mul_of_nonneg_right hQ4N (le_of_lt hN0)
        rwa [div_mul_cancel₀ _ (ne_of_gt hN0)] at h4
      have h5 : (0 : ℝ) < cutN T * (sCut T) ^ 3 := by positivity
      rw [show Q4 * (1 / (cutN T * (sCut T) ^ 3)) = Q4 / (cutN T * (sCut T) ^ 3) by ring]
      have h6 : Q4 / (cutN T * (sCut T) ^ 3) ≤ ((40 * Real.log T + 1) * cutN T)
          / (cutN T * (sCut T) ^ 3) := by
        apply div_le_div_of_nonneg_right h3 (le_of_lt h5)
      have h7 : ((40 * Real.log T + 1) * cutN T) / (cutN T * (sCut T) ^ 3)
          = (40 * Real.log T + 1) / (sCut T) ^ 3 := by
        field_simp
      linarith [h6, h7]
    have h8 : (2 * Real.sqrt 2 * 65536) * Q4 * (1 / (cutN T * (sCut T) ^ 3))
        ≤ 196608 * ((40 * Real.log T + 1) / (sCut T) ^ 3) := by
      have hcoef : (0 : ℝ) ≤ 2 * Real.sqrt 2 * 65536 := by positivity
      calc (2 * Real.sqrt 2 * 65536) * Q4 * (1 / (cutN T * (sCut T) ^ 3))
          = (2 * Real.sqrt 2 * 65536) * (Q4 * (1 / (cutN T * (sCut T) ^ 3))) := by ring
        _ ≤ (2 * Real.sqrt 2 * 65536) * ((40 * Real.log T + 1) / (sCut T) ^ 3) :=
            mul_le_mul_of_nonneg_left h2 hcoef
        _ ≤ 196608 * ((40 * Real.log T + 1) / (sCut T) ^ 3) := by
            have h9 : (0 : ℝ) ≤ (40 * Real.log T + 1) / (sCut T) ^ 3 := by positivity
            exact mul_le_mul_of_nonneg_right h1 h9
    have h10 : 196608 * ((40 * Real.log T + 1) / (sCut T) ^ 3)
        ≤ 9000000 * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 := by
      have hs3 : (0 : ℝ) < (sCut T) ^ 3 := by positivity
      have hmul : 9000000 * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 * (sCut T) ^ 3
          = 9000000 * delta T * (Real.log T) ^ 2 * sCut T := by
        field_simp
      have key2 : 196608 * ((40 * Real.log T + 1) / (sCut T) ^ 3)
          = (196608 * (40 * Real.log T + 1)) / (sCut T) ^ 3 := by ring
      rw [key2, div_le_iff₀ hs3, hmul]
      exact hkey
    linarith
  have esplit : (40000 * C + 9000000) * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2
      = 40000 * C * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2
        + 9000000 * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 := by ring
  rw [esplit]
  linarith [hstep, hAterm, hBterm]

end D4

namespace D4

/-! ## 7. The far conjunct at `s = sCut T`, from `FARCAKE` -/

/-- `farA_sum_le`'s explicit numeric hypothesis, as a named statement (discharged separately). -/
def M2FarAHyp (α T : ℝ) : Prop :=
  (T * Real.log 2) ^ (-3 : ℤ) *
    ((4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
        (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
      (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
        (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))) ≤ 1

theorem m2_farMass_sCut_le {α C T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hT : 3 ≤ T)
    (hN1 : 1 ≤ cutN T) (hNX : cutN T ≤ cutX T) (hs1 : 1 ≤ sCut T)
    (hs2 : sCut T / T ≤ Real.log 2) (hL : 65536 ≤ Real.log T)
    (hxL : 1 / α ≤ Real.log T) (hC : 0 < C) (hδ1 : delta T ≤ 1)
    (hFarSum : (∑ z ∈ farSet α T (sCut T), (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ))
        ≤ (8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
            * (sCut T * delta T / 4) ^ (-2 : ℤ)
          + (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) * 16
              * (sCut T * delta T / 4) ^ (-3 : ℤ))
    (hA : M2FarAHyp α T) :
    farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
      ≤ (40000 * C + 9000000) * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hN0 : (0 : ℝ) < cutN T := cutN_pos hT1
  have hs0 : (0 : ℝ) < sCut T := by linarith
  have hsT : sCut T ≤ T * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hs2 (le_of_lt hT0)
    rw [div_mul_cancel₀ _ (ne_of_gt hT0)] at h
    simpa only [mul_comm] using h
  have hsumA : (∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farA α T z) ≤ 1 :=
    farA_sum_le hα (le_of_lt hα1) hT hN0 hA
  have hsplit : (∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farTerm α T (sCut T) z)
      ≤ 1 + ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farB α T (sCut T) z := by
    have h1 : (∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farTerm α T (sCut T) z)
        ≤ ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
            (farA α T z + farB α T (sCut T) z) :=
      Finset.sum_le_sum fun z _ => m2_farTerm_le_split hα hT hs0 hsT hN0 hNX z
    rw [Finset.sum_add_distrib] at h1
    linarith
  have hBsum : (∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farB α T (sCut T) z)
      = (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3) *
          ∑ z ∈ farSet α T (sCut T), (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) :=
    m2_sum_farB
  have hfarB : (∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farB α T (sCut T) z)
      ≤ (40000 * C + 9000000) * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 := by
    rw [hBsum]
    exact m2_far_absorb hα hα1 hC hT1 hL hN1 hs1 hδ1 hxL hFarSum
  rw [farMass_eq_sum]
  linarith

end D4

namespace D4

/-! ## 8. `p11Data`'s literal type, from `FARCAKE` -/

theorem m2_p11Data_of_FARCAKE_hyp (Cσ : ℝ)
    (hFar : ∀ (α C U₀ : ℝ), 0 < α → α < 1 → 0 < C → 3 ≤ U₀ →
      (∀ U c : ℝ, U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ 2 * U →
        (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2) → FARCAKE α C)
    (hA : ∀ (α T : ℝ), 0 < α → α ≤ 1 → 3 ≤ T → 0 < cutN T → M2FarAHyp α T) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Full α →
      ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ 2 σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) := by
  intro α hα hα1 hirr h7 mu hirrE
  obtain ⟨C, U₀, hC, hU₀, hb⟩ := h7
  have h7est : Lemma7Est α C U₀ := fun U c hU hc _ => hb U c hU hc (by linarith)
  have hFAR : FARCAKE α C := hFar α C U₀ hα hα1 hC hU₀ hb
  obtain ⟨T₁n, hTn⟩ := m2_nearMass_sCut_le hα hα1 hirr hC hU₀ h7est
  obtain ⟨T₀, -, hside⟩ := m2_sCut_side_conditions hα
  refine ⟨1000 * (1 / α + 1), 2000 * C, 40000 * C + 9000000, by positivity, by positivity,
    by positivity, max T₁n (max T₀ (max (Real.exp 65536) (max ((U₀ + 4) ^ 2) 4))), ?_⟩
  intro T hT
  have h1 : T₁n ≤ T := le_trans (le_max_left _ _) hT
  have h2 : max T₀ (max (Real.exp 65536) (max ((U₀ + 4) ^ 2) 4)) ≤ T :=
    le_trans (le_max_right _ _) hT
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) h2
  obtain ⟨hT3, hL1, hs1, hs2, h32, hδ1, hN1, hNX, hlog32, hLδ, hsδL⟩ := hside T hT₀
  have hB : max (Real.exp 65536) (max ((U₀ + 4) ^ 2) 4) ≤ T := le_trans (le_max_right _ _) h2
  have hExp : Real.exp 65536 ≤ T := le_trans (le_max_left _ _) hB
  have hT1 : (1 : ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos hT1
  have hL65536 : 65536 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 65536) hExp
    rwa [Real.log_exp] at h
  have hN0 : (0 : ℝ) < cutN T := cutN_pos hT1
  -- `1/α ≤ log T`, from `32 sCut T · δ_T ≤ α` and `sCut T · δ_T = (log T)^{-1/6}`
  have hxL : 1 / α ≤ Real.log T := by
    have hsδ := m2_sCut_mul_delta hLpos
    have h1' : 32 * (Real.log T) ^ (-(1 / 6) : ℝ) ≤ α := by
      rw [← hsδ]
      linarith
    have h2' : (1 : ℝ) ≤ 32 * ((Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T) := by
      have h3' : (Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T = (Real.log T) ^ (5 / 6 : ℝ) := by
        calc (Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T
            = (Real.log T) ^ (-(1 / 6) : ℝ) * (Real.log T) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log T) ^ (-(1 / 6) + 1 : ℝ) := by rw [← Real.rpow_add hLpos]
          _ = (Real.log T) ^ (5 / 6 : ℝ) := by norm_num
      rw [h3']
      have h4' : (1 : ℝ) ≤ (Real.log T) ^ (5 / 6 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    rw [div_le_iff₀ hα]
    nlinarith [h1', h2', hLpos]
  refine ⟨p11S α T, p11w α T, p11lam α T, p11w_nonneg hα hT3, hTn T h1, ?_,
    fun θ hθ _ σ hsb => p11_reindex hα hT3 hθ hsb⟩
  exact m2_farMass_sCut_le hα hα1 hT3 hN1 hNX hs1 hs2 hL65536 hxL hC hδ1
    (hFAR T hT3) (hA α T hα (le_of_lt hα1) hT3 hN0)

end D4


namespace D4

#print axioms D4.FARCAKE
#print axioms D4.m2_sum_farB
#print axioms D4.m2_farTerm_le_split
#print axioms D4.m2_far_absorb
#print axioms D4.m2_farMass_sCut_le
#print axioms D4.m2_p11Data_of_FARCAKE_hyp

end D4

namespace D4

/-! ## 9. Discharging `farA_sum_le`'s numeric hypothesis (`M2FarAHyp`)

At `T ≥ 10^46`, `1/α ≤ log T`, `δ_T ≤ 1`: with `L = log T`, `x = 1/α`, `N = cutN T`, `X = 10T²`,

* `log(⌊2N/α⌋+α+2) ≤ 3L`, `√(2N/α) ≤ 2T`, giving `P₁ ≤ 312 T L²`;
* `log(⌊2X/α⌋+α+2) ≤ 4L`, `√(2X/α) ≤ 5T^{3/2}`, giving `P₂ ≤ 816 T^{3/2} L²`;
* `(T log 2)^{-3} ≤ 8T^{-3}`, so the product is `≤ 2036736 L⁴/√T`, and `log T ≤ 16T^{1/16}` gives
  `L⁴ ≤ 65536 T^{1/4} ≤ √T/2036736`. -/

theorem m2_M2FarAHyp {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hT : 3 ≤ T)
    (hbig : (10 : ℝ) ^ 46 ≤ T) (hL : 65536 ≤ Real.log T) (hδ1 : delta T ≤ 1)
    (hN1 : 1 ≤ cutN T) (hxL : 1 / α ≤ Real.log T) : M2FarAHyp α T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log T := by linarith
  have hL0 : (0 : ℝ) < Real.log T := by linarith
  have hL2 : (0 : ℝ) ≤ Real.log T := le_of_lt hL0
  have hLleT : Real.log T ≤ T := Real.log_le_self (le_of_lt hT0)
  have hNle : cutN T ≤ T := by
    have h := mul_le_mul_of_nonneg_right hδ1 (le_of_lt hT0)
    rwa [show delta T * T = cutN T from rfl, one_mul] at h
  have hN0 : (0 : ℝ) < cutN T := cutN_pos hT1
  have hx0 : (0 : ℝ) < 1 / α := by positivity
  -- `T^{1/4} ≥ 1.34·10^11`
  have hbig4 : (1.34 * 10 ^ 11 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
    have hstep1 : ((10 : ℝ) ^ 46) ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hbig (by norm_num)
    have hstep2 : ((10 : ℝ) ^ 46) ^ (1 / 4 : ℝ) = (10 : ℝ) ^ (23 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 46, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      congr 1
      norm_num
    have hstep3 : (1.34 * 10 ^ 11 : ℝ) ≤ (10 : ℝ) ^ (23 / 2 : ℝ) := by
      have e : (10 : ℝ) ^ (23 / 2 : ℝ) = Real.sqrt ((10 : ℝ) ^ 23) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (10 : ℝ) 23,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        congr 1
        norm_num
      rw [e, Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1.34 * 10 ^ 11)]
      · norm_num
      · positivity
    rw [hstep2] at hstep1
    linarith
  -- `log T ≤ 16 T^{1/16}`
  have hlog16 : Real.log T ≤ 16 * T ^ (1 / 16 : ℝ) := by
    have h := Real.log_le_rpow_div (le_of_lt hT0) (show (0 : ℝ) < 1 / 16 by norm_num)
    calc Real.log T ≤ T ^ (1 / 16 : ℝ) / (1 / 16) := h
      _ = 16 * T ^ (1 / 16 : ℝ) := by ring
  -- `L⁴ ≤ √T / 2036736`
  have hL4 : (Real.log T) ^ 4 ≤ Real.sqrt T / 2036736 := by
    have h0 : (0 : ℝ) ≤ Real.log T := le_of_lt hL0
    have h1 : (Real.log T) ^ 4 ≤ (16 * T ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ h0 hlog16 4
    have h2 : (16 * T ^ (1 / 16 : ℝ)) ^ 4 = 65536 * T ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / 16 : ℝ)) 4,
        ← Real.rpow_mul (le_of_lt hT0)]
      norm_num
    rw [h2] at h1
    have h4 : T ^ (1 / 4 : ℝ) * (1.34 * 10 ^ 11) ≤ Real.sqrt T := by
      have e : Real.sqrt T = T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num,
          Real.rpow_add hT0]
      rw [e]
      have h5 : (0 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hT0) _
      nlinarith [hbig4, h5]
    have h6 : T ^ (1 / 4 : ℝ) ≤ Real.sqrt T / (1.34 * 10 ^ 11) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1.34 * 10 ^ 11)]
      linarith [h4]
    have h7 : (65536 : ℝ) * T ^ (1 / 4 : ℝ) ≤ Real.sqrt T / 2036736 := by
      have hmul := mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 65536)
      have e3 : (65536 : ℝ) * (Real.sqrt T / (1.34 * 10 ^ 11))
          = Real.sqrt T * (65536 / (1.34 * 10 ^ 11)) := by ring
      rw [e3] at hmul
      have hnum : (65536 : ℝ) / (1.34 * 10 ^ 11) ≤ 1 / 2036736 := by norm_num
      have hs : (0 : ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg T
      have h8 : Real.sqrt T * (65536 / (1.34 * 10 ^ 11)) ≤ Real.sqrt T * (1 / 2036736) :=
        mul_le_mul_of_nonneg_left hnum hs
      have e4 : Real.sqrt T * (1 / 2036736) = Real.sqrt T / 2036736 := by ring
      linarith [hmul, h8, e4.le]
    linarith [h1, h7]
  -- the two factors
  have hP1 : 4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2))
        * (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1) ≤ 312 * T * (Real.log T) ^ 2 := by
    have hu : 2 * cutN T / α ≤ 2 * T ^ 2 := by
      have h2 : 2 * cutN T / α = 2 * cutN T * (1 / α) := by ring
      rw [h2]
      nlinarith [hNle, hxL, hN0, hL1]
    have hlog : Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ 3 * Real.log T := by
      have harg0 : (0 : ℝ) < ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) := by positivity
      have hfl : ((⌊2 * cutN T / α⌋₊ : ℝ)) ≤ 2 * cutN T / α :=
        Nat.floor_le (div_nonneg (by positivity) (le_of_lt hα))
      have harg : ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ 5 * T ^ 2 := by
        have h1 : α ≤ 1 := hα1
        nlinarith [hfl, hu]
      have h5 : (0 : ℝ) < 5 * T ^ 2 := by positivity
      calc Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ Real.log (5 * T ^ 2) :=
            Real.log_le_log harg0 harg
        _ = Real.log 5 + 2 * Real.log T := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            norm_num
        _ ≤ 3 * Real.log T := by
            have h6 : Real.log 5 ≤ Real.log T := by
              have h7 : (5 : ℝ) ≤ T := by linarith
              exact Real.log_le_log (by norm_num) h7
            linarith
    have hsq : Real.sqrt (2 * cutN T / α) ≤ 2 * T := by
      have h1 : 2 * cutN T / α ≤ (2 * T) ^ 2 := by nlinarith [hu]
      calc Real.sqrt (2 * cutN T / α) ≤ Real.sqrt ((2 * T) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * T := Real.sqrt_sq (by linarith)
    have hx1 : 1 / α ≤ Real.log T := hxL
    have hL2 : (0 : ℝ) ≤ Real.log T := le_of_lt hL0
    have hTnn : (0 : ℝ) ≤ T := le_of_lt hT0
    have e1 : 4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2))
          * (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)
        ≤ 4 * (Real.log T + 4 * (3 * Real.log T)) * (Real.log T + 2 * (2 * T) + 1) := by
      have hb1 : (0 : ℝ) ≤ 4 * Real.log T := by linarith
      have hb2 : (0 : ℝ) ≤ Real.log T + 2 * (2 * T) + 1 := by linarith
      have hb3 : (0 : ℝ) ≤ 1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) := by
        have h8 : (0 : ℝ) ≤ Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) := by
          apply Real.log_nonneg
          have : (0 : ℝ) ≤ ((⌊2 * cutN T / α⌋₊ : ℝ)) := by positivity
          linarith
        linarith [hx0]
      have hb4 : (0 : ℝ) ≤ 4 := by norm_num
      have hb5 : (0 : ℝ) ≤ 1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1 := by
        have := Real.sqrt_nonneg (2 * cutN T / α)
        linarith [hx0]
      have i1 : 1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)
          ≤ Real.log T + 4 * (3 * Real.log T) := by linarith
      have i2 : 1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1
          ≤ Real.log T + 2 * (2 * T) + 1 := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left i1 hb4) i2 hb5 (by linarith [hL0])
    have e2 : 4 * (Real.log T + 4 * (3 * Real.log T)) * (Real.log T + 2 * (2 * T) + 1)
        ≤ 312 * T * (Real.log T) ^ 2 := by
      have hLT : Real.log T ≤ T * Real.log T := by
        have h1 := mul_le_mul_of_nonneg_right hLleT hL2
        have h2 : Real.log T ≤ Real.log T * Real.log T := by nlinarith [hL1, hL2]
        linarith
      have h1 : Real.log T + 4 * (3 * Real.log T) = 13 * Real.log T := by ring
      have h2 : Real.log T + 2 * (2 * T) + 1 ≤ 6 * (T * Real.log T) := by nlinarith [hLT]
      have h3 : (0 : ℝ) ≤ 13 * Real.log T := by linarith
      have h4 : 4 * (Real.log T + 4 * (3 * Real.log T)) = 52 * Real.log T := by ring
      rw [h4]
      have h5 : 52 * Real.log T * (Real.log T + 2 * (2 * T) + 1)
          ≤ 52 * Real.log T * (6 * (T * Real.log T)) := by
        have : (0 : ℝ) ≤ 52 * Real.log T := by linarith
        exact mul_le_mul_of_nonneg_left h2 this
      have h6 : (312 : ℝ) * T * (Real.log T) ^ 2 = 52 * Real.log T * (6 * (T * Real.log T)) := by ring
      linarith [h5, h6]
    linarith [e1, e2]
  have hP2 : 4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2))
        * (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1) ≤ 816 * T ^ (3 / 2 : ℝ) * (Real.log T) ^ 2 := by
    have hX : cutX T = 10 * T ^ 2 := rfl
    have hu : 2 * cutX T / α ≤ 20 * T ^ 3 := by
      have h2 : 2 * cutX T / α = 2 * cutX T * (1 / α) := by ring
      rw [h2, hX]
      nlinarith [hxL, hLleT, hT0]
    have hlog : Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) ≤ 4 * Real.log T := by
      have harg0 : (0 : ℝ) < ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) := by positivity
      have hfl : ((⌊2 * cutX T / α⌋₊ : ℝ)) ≤ 2 * cutX T / α :=
        Nat.floor_le (div_nonneg (by rw [hX]; positivity) (le_of_lt hα))
      have harg : ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) ≤ 21 * T ^ 3 := by
        have h1 : α ≤ 1 := hα1
        nlinarith [hfl, hu]
      have h5 : (0 : ℝ) < 21 * T ^ 3 := by positivity
      calc Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) ≤ Real.log (21 * T ^ 3) :=
            Real.log_le_log harg0 harg
        _ = Real.log 21 + 3 * Real.log T := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            norm_num
        _ ≤ 4 * Real.log T := by
            have h6 : Real.log 21 ≤ Real.log T := by
              have h7 : (21 : ℝ) ≤ T := by linarith
              exact Real.log_le_log (by norm_num) h7
            linarith
    have hsq : Real.sqrt (2 * cutX T / α) ≤ 5 * T ^ (3 / 2 : ℝ) := by
      have h1 : 2 * cutX T / α ≤ (5 * T ^ (3 / 2 : ℝ)) ^ 2 := by
        have h2 : (5 * T ^ (3 / 2 : ℝ)) ^ 2 = 25 * T ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast (T ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (le_of_lt hT0)]
          norm_num
        rw [h2]
        nlinarith [hu, pow_pos hT0 3]
      calc Real.sqrt (2 * cutX T / α) ≤ Real.sqrt ((5 * T ^ (3 / 2 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 5 * T ^ (3 / 2 : ℝ) := Real.sqrt_sq (by positivity)
    have hx0' : (0 : ℝ) < 1 / α := by positivity
    have hT32 : (1 : ℝ) ≤ T ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have e1 : 4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2))
          * (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1)
        ≤ 4 * (Real.log T + 4 * (4 * Real.log T))
            * (Real.log T + 2 * (5 * T ^ (3 / 2 : ℝ)) + 1) := by
      have hb1 : (0 : ℝ) ≤ 4 * Real.log T := by linarith
      have hb3 : (0 : ℝ) ≤ 1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) := by
        have h8 : (0 : ℝ) ≤ Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) := by
          apply Real.log_nonneg
          have : (0 : ℝ) ≤ ((⌊2 * cutX T / α⌋₊ : ℝ)) := by positivity
          linarith
        linarith [hx0']
      have hb4 : (0 : ℝ) ≤ 4 := by norm_num
      have hb5 : (0 : ℝ) ≤ 1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1 := by
        have := Real.sqrt_nonneg (2 * cutX T / α)
        linarith [hx0']
      have i1 : 1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)
          ≤ Real.log T + 4 * (4 * Real.log T) := by linarith
      have i2 : 1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1
          ≤ Real.log T + 2 * (5 * T ^ (3 / 2 : ℝ)) + 1 := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left i1 hb4) i2 hb5 (by linarith [hL0])
    have e2 : 4 * (Real.log T + 4 * (4 * Real.log T))
          * (Real.log T + 2 * (5 * T ^ (3 / 2 : ℝ)) + 1)
        ≤ 816 * T ^ (3 / 2 : ℝ) * (Real.log T) ^ 2 := by
      have h4 : 4 * (Real.log T + 4 * (4 * Real.log T)) = 68 * Real.log T := by ring
      have h2 : Real.log T + 2 * (5 * T ^ (3 / 2 : ℝ)) + 1 ≤ 12 * (T ^ (3 / 2 : ℝ) * Real.log T) := by
        have h7 : T ^ (3 / 2 : ℝ) * Real.log T ≥ Real.log T := by
          have := mul_le_mul_of_nonneg_right hT32 hL2
          linarith
        nlinarith [hT32, hL2]
      rw [h4]
      have h5 : 68 * Real.log T * (Real.log T + 2 * (5 * T ^ (3 / 2 : ℝ)) + 1)
          ≤ 68 * Real.log T * (12 * (T ^ (3 / 2 : ℝ) * Real.log T)) := by
        have : (0 : ℝ) ≤ 68 * Real.log T := by linarith
        exact mul_le_mul_of_nonneg_left h2 this
      have h6 : (816 : ℝ) * T ^ (3 / 2 : ℝ) * (Real.log T) ^ 2
          = 68 * Real.log T * (12 * (T ^ (3 / 2 : ℝ) * Real.log T)) := by ring
      linarith [h5, h6]
    linarith [e1, e2]
  -- `(T log 2)^{-3} ≤ 8/T³`
  have hbase : (T * Real.log 2) ^ (-3 : ℤ) ≤ 8 / T ^ 3 := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hT2 : (0 : ℝ) < T * Real.log 2 := by nlinarith
    rw [m2_zpow_neg_three hT2]
    have hge : T ^ 3 / 8 ≤ (T * Real.log 2) ^ 3 := by
      have h1 : (T * Real.log 2) ^ 3 = T ^ 3 * (Real.log 2) ^ 3 := by ring
      rw [h1]
      have h2 : ((1 / 2 : ℝ)) ^ 3 ≤ (Real.log 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog2 3
      have hT3 : (0 : ℝ) ≤ T ^ 3 := by positivity
      have hm := mul_le_mul_of_nonneg_left h2 hT3
      have e1 : ((1 / 2 : ℝ)) ^ 3 = 1 / 8 := by norm_num
      rw [e1] at hm
      have e2 : T ^ 3 / 8 = T ^ 3 * (1 / 8) := by ring
      linarith [hm, e2, e2 ▸ hm]
    have h3 : (0 : ℝ) < T ^ 3 / 8 := by positivity
    calc 1 / (T * Real.log 2) ^ 3 ≤ 1 / (T ^ 3 / 8) := by
          apply one_div_le_one_div_of_le h3 hge
      _ = 8 / T ^ 3 := by field_simp
  have hP1' : (0 : ℝ) ≤ 4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2))
      * (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1) := by
    have hx0'' : (0 : ℝ) ≤ 1 / α := le_of_lt hx0
    have h8 : (0 : ℝ) ≤ Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ ((⌊2 * cutN T / α⌋₊ : ℝ)) := by positivity
      linarith
    have h9 : (0 : ℝ) ≤ Real.sqrt (2 * cutN T / α) := Real.sqrt_nonneg _
    nlinarith
  have hP2' : (0 : ℝ) ≤ 4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2))
      * (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1) := by
    have hx0'' : (0 : ℝ) ≤ 1 / α := le_of_lt hx0
    have h8 : (0 : ℝ) ≤ Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ ((⌊2 * cutX T / α⌋₊ : ℝ)) := by
        positivity
      linarith
    have h9 : (0 : ℝ) ≤ Real.sqrt (2 * cutX T / α) := Real.sqrt_nonneg _
    nlinarith
  -- assemble
  have hprod : (4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2))
        * (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1))
      * (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2))
        * (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))
      ≤ (312 * T * (Real.log T) ^ 2) * (816 * T ^ (3 / 2 : ℝ) * (Real.log T) ^ 2) :=
    mul_le_mul hP1 hP2 hP2' (by positivity)
  have hT3' : (0 : ℝ) < T ^ 3 := by positivity
  have hkey : 8 / T ^ 3 * ((312 * T * (Real.log T) ^ 2) * (816 * T ^ (3 / 2 : ℝ) * (Real.log T) ^ 2))
      = 2036736 * (Real.log T) ^ 4 / Real.sqrt T := by
    have e : T ^ (3 / 2 : ℝ) = T * Real.sqrt T := by
      have h1 : T * Real.sqrt T = T ^ (1 : ℝ) * T ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      rw [h1, ← Real.rpow_add hT0]
      congr 1
      norm_num
    rw [e]
    have hs : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hT0)
    have hTne : T ^ 3 ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < T ^ 3)
    have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt (le_of_lt hT0)
    field_simp
    rw [hsq]
    ring
  have hfin : 2036736 * (Real.log T) ^ 4 / Real.sqrt T ≤ 1 := by
    have hs0 : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hT0
    rw [div_le_one hs0]
    have hm := mul_le_mul_of_nonneg_left hL4 (by norm_num : (0 : ℝ) ≤ 2036736)
    have e : (2036736 : ℝ) * (Real.sqrt T / 2036736) = Real.sqrt T := by field_simp
    linarith [hm, e.le, e.ge]
  rw [M2FarAHyp]
  have hb0 : (0 : ℝ) ≤ (T * Real.log 2) ^ (-3 : ℤ) := le_of_lt (zpow_pos (by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith) _)
  calc (T * Real.log 2) ^ (-3 : ℤ) *
        ((4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
          (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1)))
      ≤ 8 / T ^ 3 * ((312 * T * (Real.log T) ^ 2) * (816 * T ^ (3 / 2 : ℝ) * (Real.log T) ^ 2)) := by
        apply mul_le_mul hbase hprod (mul_nonneg hP1' hP2') (by positivity)
    _ = 2036736 * (Real.log T) ^ 4 / Real.sqrt T := hkey
    _ ≤ 1 := hfin

end D4

namespace D4
#print axioms D4.m2_M2FarAHyp
end D4

namespace D4

/-! ## 10. `FARCAKE` alone gives `p11Data`'s literal type -/

theorem m2_p11Data_of_FARCAKE (Cσ : ℝ)
    (hFar : ∀ (α C U₀ : ℝ), 0 < α → α < 1 → 0 < C → 3 ≤ U₀ →
      (∀ U c : ℝ, U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ 2 * U →
        (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2) → FARCAKE α C) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Full α →
      ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ 2 σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) := by
  intro α hα hα1 hirr h7 mu hirrE
  obtain ⟨C, U₀, hC, hU₀, hb⟩ := h7
  have h7est : Lemma7Est α C U₀ := fun U c hU hc _ => hb U c hU hc (by linarith)
  have hFAR : FARCAKE α C := hFar α C U₀ hα hα1 hC hU₀ hb
  obtain ⟨T₁n, hTn⟩ := m2_nearMass_sCut_le hα hα1 hirr hC hU₀ h7est
  obtain ⟨T₀, -, hside⟩ := m2_sCut_side_conditions hα
  refine ⟨1000 * (1 / α + 1), 2000 * C, 40000 * C + 9000000, by positivity, by positivity,
    by positivity,
    max T₁n (max T₀ (max (Real.exp 65536) (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46))))), ?_⟩
  intro T hT
  have h1 : T₁n ≤ T := le_trans (le_max_left _ _) hT
  have h2 : max T₀ (max (Real.exp 65536) (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46)))) ≤ T :=
    le_trans (le_max_right _ _) hT
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) h2
  obtain ⟨hT3, hL1, hs1, hs2, h32, hδ1, hN1, hNX, hlog32, hLδ, hsδL⟩ := hside T hT₀
  have hB : max (Real.exp 65536) (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46))) ≤ T :=
    le_trans (le_max_right _ _) h2
  have hExp : Real.exp 65536 ≤ T := le_trans (le_max_left _ _) hB
  have hBig : (10 : ℝ) ^ 46 ≤ T := by
    have ha1 : (10 : ℝ) ^ 46 ≤ max 4 ((10 : ℝ) ^ 46) := le_max_right _ _
    have ha2 : max 4 ((10 : ℝ) ^ 46) ≤ max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46)) :=
      le_max_right _ _
    have ha3 : max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46))
        ≤ max (Real.exp 65536) (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46))) := le_max_right _ _
    linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos hT1
  have hL65536 : 65536 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 65536) hExp
    rwa [Real.log_exp] at h
  have hN0 : (0 : ℝ) < cutN T := cutN_pos hT1
  have hxL : 1 / α ≤ Real.log T := by
    have hsδ := m2_sCut_mul_delta hLpos
    have h1' : 32 * (Real.log T) ^ (-(1 / 6) : ℝ) ≤ α := by
      rw [← hsδ]
      linarith
    have h2' : (1 : ℝ) ≤ 32 * ((Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T) := by
      have h3' : (Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T = (Real.log T) ^ (5 / 6 : ℝ) := by
        calc (Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T
            = (Real.log T) ^ (-(1 / 6) : ℝ) * (Real.log T) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log T) ^ (-(1 / 6) + 1 : ℝ) := by rw [← Real.rpow_add hLpos]
          _ = (Real.log T) ^ (5 / 6 : ℝ) := by norm_num
      rw [h3']
      have h4' : (1 : ℝ) ≤ (Real.log T) ^ (5 / 6 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    rw [div_le_iff₀ hα]
    nlinarith [h1', h2', hLpos]
  refine ⟨p11S α T, p11w α T, p11lam α T, p11w_nonneg hα hT3, hTn T h1, ?_,
    fun θ hθ _ σ hsb => p11_reindex hα hT3 hθ hsb⟩
  exact m2_farMass_sCut_le hα hα1 hT3 hN1 hNX hs1 hs2 hL65536 hxL hC hδ1
    (hFAR T hT3) (m2_M2FarAHyp hα (le_of_lt hα1) hT3 hBig hL65536 hδ1 hN1 hxL)

end D4


namespace D4
#print axioms D4.m2_p11Data_of_FARCAKE
#print axioms D4.m2_p11Data_of_FARCAKE_hyp
end D4
