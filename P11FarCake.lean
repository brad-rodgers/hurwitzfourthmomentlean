import P11SqrtNu

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## The far conjunct of `p11Data`, from `Lemma7Full` -/

lemma zpow_neg_three_mono {a b : ℝ} (hb : 0 < b) (h : b ≤ a) : a ^ (-3 : ℤ) ≤ b ^ (-3 : ℤ) := by
  have ha : 0 < a := lt_of_lt_of_le hb h
  have hb3 : (0:ℝ) < b ^ 3 := by positivity
  have h3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb.le h 3
  have hkey : ((a ^ 3))⁻¹ ≤ ((b ^ 3))⁻¹ := inv_anti₀ hb3 h3
  simpa [zpow_neg] using hkey

lemma zpow_neg_three_div {x c : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (x / c) ^ (-3 : ℤ) = c ^ 3 * x ^ (-3 : ℤ) := by
  have hx3 : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by rw [zpow_neg]; rfl
  have hcx : (x / c) ^ (-3 : ℤ) = ((x / c) ^ 3)⁻¹ := by rw [zpow_neg]; rfl
  rw [hx3, hcx]
  field_simp

noncomputable def farTerm (α T s : ℝ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  if s < |T * phase α z.1 z.2| then
    ampAf α T z.1 * ampBf α T z.2 * |T * phase α z.1 z.2| ^ (-3 : ℤ) else 0

lemma farMass_eq_sum {α T s : ℝ} :
    farMass (p11S α T) (p11w α T) (p11lam α T) T s
      = ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farTerm α T s z := by
  classical
  rw [farMass]
  simp only [p11w, p11lam, farTerm]
  rw [sum_p11S α T (fun z1 z2 =>
    if s < |T * phase α z1 z2| then
      ampAf α T z1 * ampBf α T z2 * |T * phase α z1 z2| ^ (-3 : ℤ) else 0)]

/-- The ratio of the two shifted products. -/
noncomputable def ratio (α : ℝ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := nu α z.2 / nu α z.1

lemma nu_sub_eq_of_near {α T s : ℝ} (hα : 0 < α) (hT : 0 < T) (hT1 : 1 < T)
    {z : (ℕ × ℕ) × (ℕ × ℕ)} (hr1 : (1:ℝ)/2 ≤ ratio α z) (hr2 : ratio α z ≤ 2)
    (hN : nu α z.1 < 2 * cutN T) (hq : cutN T / 2 < nu α z.2) :
    |T * phase α z.1 z.2| * (4 * delta T) ≥ |nu α z.2 - nu α z.1| := by
  have hp := nu_pos hα z.1
  have hq' := nu_pos hα z.2
  have hd : 0 < delta T := delta_pos hT1
  have hrle : nu α z.2 ≤ 2 * nu α z.1 := by
    have h := hr2; unfold ratio at h; rw [div_le_iff₀ hp] at h; exact h
  have hmax : max (nu α z.1) (nu α z.2) ≤ 2 * nu α z.1 := by
    rcases le_total (nu α z.1) (nu α z.2) with h | h
    · rw [max_eq_right h]; exact hrle
    · rw [max_eq_left h]; linarith
  have hlow := (log_sub_log_bounds hp hq').1
  have hph : |phase α z.1 z.2| = |Real.log (nu α z.1) - Real.log (nu α z.2)| := by
    rw [phase, abs_sub_comm]
  have hkey : |nu α z.1 - nu α z.2| / (2 * nu α z.1) ≤ |phase α z.1 z.2| := by
    rw [hph]
    refine le_trans ?_ hlow
    have h1 : (0:ℝ) < 2 * nu α z.1 := by linarith
    have h2 : (0:ℝ) < max (nu α z.1) (nu α z.2) := lt_max_of_lt_left hp
    exact div_le_div_of_nonneg_left (abs_nonneg _) h2 hmax
  have hstep : |nu α z.2 - nu α z.1| ≤ |phase α z.1 z.2| * (2 * nu α z.1) := by
    rw [abs_sub_comm]
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * nu α z.1)] at hkey
    linarith
  have hcut : 2 * nu α z.1 < 4 * cutN T := by linarith
  calc |nu α z.2 - nu α z.1| ≤ |phase α z.1 z.2| * (2 * nu α z.1) := hstep
    _ ≤ |phase α z.1 z.2| * (4 * cutN T) := by
        have := abs_nonneg (phase α z.1 z.2); nlinarith
    _ = |T * phase α z.1 z.2| * (4 * delta T) := by
        rw [abs_mul, abs_of_pos hT]; unfold cutN; ring

end D4

namespace D4


/-- The far-ratio majorant of `farTerm`. -/
noncomputable def farA (α T : ℝ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (T * Real.log 2) ^ (-3 : ℤ) * ((nu α z.1) ^ (-(1 / 2 : ℝ)) * (nu α z.2) ^ (-(1 / 2 : ℝ))) *
    (if nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2 ∧ nu α z.2 < 2 * cutX T then (1:ℝ) else 0)

/-- The near-ratio majorant of `farTerm`. -/
noncomputable def farB (α T s : ℝ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3) * ((|nu α z.2 - nu α z.1|) ^ (-3 : ℤ)) *
    (if (1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
        cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2| then (1:ℝ) else 0)

/-- The near-ratio index set of the far conjunct. -/
noncomputable def farSet (α T s : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((pairBox α (cutX T)) ×ˢ (pairBox α (cutX T))).filter
    (fun z => (1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
      cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2|)

/-- The interior part of `farSet`. -/
noncomputable def farSetI (α T s : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (farSet α T s).filter (fun z => 1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2)

/-- The boundary part of `farSet`. -/
noncomputable def farSetB (α T s : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (farSet α T s).filter (fun z => ¬(1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2))

lemma nu_sub_ne_zero_of_mask {α T s : ℝ} (hα : 0 < α) (hT0 : 0 < T) (hs : 0 < s)
    {z : (ℕ × ℕ) × (ℕ × ℕ)} (hm : s < |T * phase α z.1 z.2|) :
    nu α z.2 - nu α z.1 ≠ 0 := by
  intro h0
  have hph : phase α z.1 z.2 = 0 := by
    unfold phase
    have h1 : nu α z.2 = nu α z.1 := by linarith
    rw [h1, sub_self]
  rw [hph, mul_zero, abs_zero] at hm
  linarith

/-- **Far-ratio case**: off the near window, the weight is dominated by `ν_p^{-1/2}ν_q^{-1/2}`
and the decay by `(T log 2)^{-3}`. -/
theorem farTerm_le_A {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hs : 0 < s) (hTs : s ≤ T * Real.log 2)
    (hN0 : 0 < cutN T) (hNX' : cutN T ≤ cutX T)
    {z : (ℕ × ℕ) × (ℕ × ℕ)} (hr : ¬((1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2)) :
    farTerm α T s z ≤ farA α T z := by
  have hT0 : (0:ℝ) < T := by linarith
  have hTl : (0:ℝ) < T * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2); nlinarith
  have hbase : (0:ℝ) < (T * Real.log 2) ^ (-3 : ℤ) := zpow_pos hTl _
  have hAnn : (0:ℝ) ≤ farA α T z := by
    rw [farA]
    have h1' : (0:ℝ) ≤ (nu α z.1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt (nu_pos hα z.1)) _
    have h2' : (0:ℝ) ≤ (nu α z.2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt (nu_pos hα z.2)) _
    have h3' : (0:ℝ) ≤ (if nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2 ∧ nu α z.2 < 2 * cutX T then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (le_of_lt hbase) (mul_nonneg h1' h2')) h3'
  by_cases hm : s < |T * phase α z.1 z.2|
  · rw [farTerm, if_pos hm]
    by_cases hsupp : nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2 ∧ nu α z.2 < 2 * cutX T
    · rw [farA, if_pos hsupp, mul_one]
      have h1 : ampAf α T z.1 ≤ (nu α z.1) ^ (-(1 / 2 : ℝ)) := ampAf_le hα T z.1
      have h2 : |ampBf α T z.2| ≤ (nu α z.2) ^ (-(1 / 2 : ℝ)) := abs_ampBf_le hα T z.2
      have h1p : (0:ℝ) < (nu α z.1) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (nu_pos hα z.1) _
      have hne : ¬((1:ℝ)/2 ≤ nu α z.2 / nu α z.1 ∧ nu α z.2 / nu α z.1 ≤ 2) := hr
      have hlog : Real.log 2 ≤ |Real.log (nu α z.2 / nu α z.1)| :=
        abs_log_ge_of_not_near (nu_pos hα z.2) (nu_pos hα z.1) hne
      have hph : phase α z.1 z.2 = Real.log (ratio α z) := by
        unfold phase ratio
        rw [Real.log_div (ne_of_gt (nu_pos hα z.2)) (ne_of_gt (nu_pos hα z.1))]
      have hfar : |T * phase α z.1 z.2| ^ (-3 : ℤ) ≤ (T * Real.log 2) ^ (-3 : ℤ) := by
        have h1' : T * Real.log 2 ≤ |T * phase α z.1 z.2| := by
          rw [hph, abs_mul, abs_of_pos hT0]
          exact mul_le_mul_of_nonneg_left hlog (le_of_lt hT0)
        exact zpow_neg_three_mono hTl h1'
      have hamp : ampAf α T z.1 * ampBf α T z.2 ≤ (nu α z.1) ^ (-(1 / 2 : ℝ)) * (nu α z.2) ^ (-(1 / 2 : ℝ)) := by
        calc ampAf α T z.1 * ampBf α T z.2 ≤ ampAf α T z.1 * |ampBf α T z.2| := by
              have := le_abs_self (ampBf α T z.2); nlinarith [ampAf_nonneg hα T z.1]
          _ ≤ (nu α z.1) ^ (-(1 / 2 : ℝ)) * (nu α z.2) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (le_of_lt h1p)
      have hfar0 : (0:ℝ) ≤ |T * phase α z.1 z.2| ^ (-3 : ℤ) := zpow_nonneg (abs_nonneg _) _
      calc ampAf α T z.1 * ampBf α T z.2 * |T * phase α z.1 z.2| ^ (-3 : ℤ)
          ≤ ((nu α z.1) ^ (-(1 / 2 : ℝ)) * (nu α z.2) ^ (-(1 / 2 : ℝ))) * |T * phase α z.1 z.2| ^ (-3 : ℤ) := by
            exact mul_le_mul_of_nonneg_right hamp hfar0
        _ ≤ ((nu α z.1) ^ (-(1 / 2 : ℝ)) * (nu α z.2) ^ (-(1 / 2 : ℝ))) * (T * Real.log 2) ^ (-3 : ℤ) := by
            exact mul_le_mul_of_nonneg_left hfar (mul_nonneg (Real.rpow_nonneg (le_of_lt (nu_pos hα z.1)) _)
              (Real.rpow_nonneg (le_of_lt (nu_pos hα z.2)) _))
        _ = (T * Real.log 2) ^ (-3 : ℤ) * ((nu α z.1) ^ (-(1 / 2 : ℝ)) * (nu α z.2) ^ (-(1 / 2 : ℝ))) := by ring
    · rw [farA, if_neg hsupp, mul_zero]
      have hzero : ampAf α T z.1 * ampBf α T z.2 * |T * phase α z.1 z.2| ^ (-3 : ℤ) = 0 := by
        by_cases hN : nu α z.1 < 2 * cutN T
        · by_cases hq : cutN T / 2 < nu α z.2
          · have hX2 : ¬ (nu α z.2 < 2 * cutX T) := by intro h; exact hsupp ⟨hN, hq, h⟩
            rw [ampBf_eq_zero_of_ge hN0 hNX' (not_lt.mp hX2), mul_zero, zero_mul]
          · rw [ampBf_eq_zero_of_le hN0 hNX' (not_lt.mp hq), mul_zero, zero_mul]
        · rw [ampAf_eq_zero_of_support hN0 (not_lt.mp hN), zero_mul, zero_mul]
      rw [hzero]
  · rw [farTerm, if_neg hm]; exact hAnn

end D4

namespace D4

/-- **Near-ratio case**: the weight is `≤ 2√2/N` and the decay is `≤ 64δ_T^3 |Δ|^{-3}`. -/
theorem farTerm_le_B {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hs : 0 < s) (hN0 : 0 < cutN T)
    (hNX' : cutN T ≤ cutX T) {z : (ℕ × ℕ) × (ℕ × ℕ)}
    (hr : (1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2) :
    farTerm α T s z ≤ farB α T s z := by
  have hT0 : (0:ℝ) < T := by linarith
  have hT1 : (1:ℝ) < T := by linarith
  have hd : 0 < delta T := delta_pos hT1
  have hcoef : (0:ℝ) ≤ 2 * Real.sqrt 2 / cutN T * (64 * (delta T) ^ 3) := by
    have := Real.sqrt_nonneg 2; positivity
  have hBnn : (0:ℝ) ≤ farB α T s z := by
    rw [farB]
    have h5 : (0:ℝ) ≤ (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) := zpow_nonneg (abs_nonneg _) _
    have h4 : (0:ℝ) ≤ (if (1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
        cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2| then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg hcoef h5) h4
  by_cases hm : s < |T * phase α z.1 z.2|
  · by_cases hN : nu α z.1 < 2 * cutN T
    · by_cases hq : cutN T / 2 < nu α z.2
      · rw [farTerm, if_pos hm, farB,
          if_pos (by tauto : (1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
            cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2|), mul_one]
        have h1 : ampAf α T z.1 * ampBf α T z.2 ≤ 2 * Real.sqrt 2 / cutN T :=
          near_amplitude_le hα hN0 hq hr.2
        have hne : nu α z.2 - nu α z.1 ≠ 0 := nu_sub_ne_zero_of_mask hα hT0 hs hm
        have hpos : (0:ℝ) < |nu α z.2 - nu α z.1| := abs_pos.mpr hne
        have hle := nu_sub_eq_of_near (α := α) (T := T) (s := s) hα hT0 hT1 hr.1 hr.2 hN hq
        have h2 : |T * phase α z.1 z.2| ^ (-3 : ℤ)
            ≤ 64 * (delta T) ^ 3 * (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) := by
          have hge : |nu α z.2 - nu α z.1| / (4 * delta T) ≤ |T * phase α z.1 z.2| := by
            rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * delta T)]
            linarith
          have hb : (0:ℝ) < |nu α z.2 - nu α z.1| / (4 * delta T) := by positivity
          have hz := zpow_neg_three_mono (a := |T * phase α z.1 z.2|)
            (b := |nu α z.2 - nu α z.1| / (4 * delta T)) hb hge
          have hdz : (|nu α z.2 - nu α z.1| / (4 * delta T)) ^ (-3 : ℤ)
              = (4 * delta T) ^ 3 * (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) :=
            zpow_neg_three_div (by positivity) hpos
          rw [hdz] at hz
          have h4 : (4 * delta T) ^ 3 = 64 * (delta T) ^ 3 := by ring
          linarith [hz, h4 ▸ hz]
        have hpos2 : (0:ℝ) ≤ ampAf α T z.1 * ampBf α T z.2 :=
          mul_nonneg (ampAf_nonneg hα T _) (ampBf_nonneg hα hN0 hNX' _)
        have hxd : (0:ℝ) ≤ |T * phase α z.1 z.2| ^ (-3 : ℤ) := zpow_nonneg (abs_nonneg _) _
        have hkey : ampAf α T z.1 * ampBf α T z.2 * |T * phase α z.1 z.2| ^ (-3 : ℤ)
            ≤ (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3 * (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ)) := by
          nlinarith [h1, h2, hpos2, hxd]
        calc ampAf α T z.1 * ampBf α T z.2 * |T * phase α z.1 z.2| ^ (-3 : ℤ)
            ≤ (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3 * (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ)) := hkey
          _ = (2 * Real.sqrt 2 / cutN T) * (64 * (delta T) ^ 3) * (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ) := by ring
      · rw [farTerm, if_pos hm, farB,
          if_neg (by tauto : ¬((1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
            cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2|)), mul_zero]
        rw [ampBf_eq_zero_of_le hN0 hNX' (not_lt.mp hq), mul_zero, zero_mul]
    · rw [farTerm, if_pos hm, farB,
        if_neg (by tauto : ¬((1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
          cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2|)), mul_zero]
      rw [ampAf_eq_zero_of_support hN0 (not_lt.mp hN), zero_mul, zero_mul]
  · rw [farTerm, if_neg hm]
    exact hBnn

end D4

namespace D4

lemma farA_factor {α T : ℝ} (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    farA α T z = (T * Real.log 2) ^ (-3 : ℤ) *
      (((if nu α z.1 < 2 * cutN T then (1:ℝ) else 0) * (nu α z.1) ^ (-(1 / 2 : ℝ))) *
       ((if cutN T / 2 < nu α z.2 ∧ nu α z.2 < 2 * cutX T then (1:ℝ) else 0) * (nu α z.2) ^ (-(1 / 2 : ℝ)))) := by
  rw [farA]
  by_cases h1 : nu α z.1 < 2 * cutN T <;> by_cases h2 : cutN T / 2 < nu α z.2 <;>
    by_cases h3 : nu α z.2 < 2 * cutX T <;> simp [h1, h2, h3]

/-- **The far-ratio term is `O(1)`.** -/
theorem farA_sum_le {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hT : 3 ≤ T)
    (hN0 : 0 < cutN T)
    (hbound : (T * Real.log 2) ^ (-3 : ℤ) *
      ((4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
        (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))) ≤ 1) :
    ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farA α T z ≤ 1 := by
  classical
  set P1 := 4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
      (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1) with hP1
  set P2 := 4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
      (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1) with hP2
  have hlog1 : (0:ℝ) ≤ Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) :=
    Real.log_nonneg (by linarith [(by positivity : (0:ℝ) ≤ (⌊2 * cutN T / α⌋₊ : ℝ)), hα.le])
  have hlog2 : (0:ℝ) ≤ Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) :=
    Real.log_nonneg (by linarith [(by positivity : (0:ℝ) ≤ (⌊2 * cutX T / α⌋₊ : ℝ)), hα.le])
  have hX0 : (0:ℝ) < cutX T := cutX_pos (by linarith)
  have hP1pos : (0:ℝ) < P1 := by
    rw [hP1]
    have h1 : (0:ℝ) < 1 / α := by positivity
    have h2 : (0:ℝ) < 1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) := by linarith
    have h3 : (0:ℝ) < 1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1 := by
      have := Real.sqrt_nonneg (2 * cutN T / α); linarith
    exact mul_pos (mul_pos (by norm_num) h2) h3
  have hfac : ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farA α T z
      = (T * Real.log 2) ^ (-3 : ℤ) *
        ((∑ p ∈ pairBox α (cutX T), (if nu α p < 2 * cutN T then (1:ℝ) else 0) * (nu α p) ^ (-(1 / 2 : ℝ))) *
         (∑ q ∈ pairBox α (cutX T),
            (if cutN T / 2 < nu α q ∧ nu α q < 2 * cutX T then (1:ℝ) else 0) * (nu α q) ^ (-(1 / 2 : ℝ)))) := by
    rw [Finset.sum_congr rfl (fun z _ => farA_factor z), Finset.sum_product]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hSp : ∑ p ∈ pairBox α (cutX T), (if nu α p < 2 * cutN T then (1:ℝ) else 0) * (nu α p) ^ (-(1 / 2 : ℝ))
      ≤ P1 := by
    have hrw : ∑ p ∈ pairBox α (cutX T), (if nu α p < 2 * cutN T then (1:ℝ) else 0) * (nu α p) ^ (-(1 / 2 : ℝ))
        = ∑ p ∈ (pairBox α (cutX T)).filter (fun p => nu α p < 2 * cutN T), (nu α p) ^ (-(1 / 2 : ℝ)) := by
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : nu α p < 2 * cutN T <;> simp [h]
    rw [hrw, hP1]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => Real.rpow_nonneg (le_of_lt (nu_pos hα x)) _))
      (sum_inv_sqrt_nu_le (X := cutX T) (Y := 2 * cutN T) hα hα1 (by positivity))
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, le_of_lt (Finset.mem_filter.mp hp).2⟩
  have hSq : ∑ q ∈ pairBox α (cutX T),
        (if cutN T / 2 < nu α q ∧ nu α q < 2 * cutX T then (1:ℝ) else 0) * (nu α q) ^ (-(1 / 2 : ℝ))
      ≤ P2 := by
    have hrw : ∑ q ∈ pairBox α (cutX T),
          (if cutN T / 2 < nu α q ∧ nu α q < 2 * cutX T then (1:ℝ) else 0) * (nu α q) ^ (-(1 / 2 : ℝ))
        = ∑ q ∈ (pairBox α (cutX T)).filter (fun q => cutN T / 2 < nu α q ∧ nu α q < 2 * cutX T), (nu α q) ^ (-(1 / 2 : ℝ)) := by
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : cutN T / 2 < nu α q ∧ nu α q < 2 * cutX T <;> simp [h]
    rw [hrw, hP2]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => Real.rpow_nonneg (le_of_lt (nu_pos hα x)) _))
      (sum_inv_sqrt_nu_le (X := cutX T) (Y := 2 * cutX T) hα hα1 (by positivity))
    intro q hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, le_of_lt (Finset.mem_filter.mp hq).2.2⟩
  have hbase : (0:ℝ) ≤ (T * Real.log 2) ^ (-3 : ℤ) :=
    le_of_lt (zpow_pos (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); nlinarith) _)
  have hSp0 : (0:ℝ) ≤ ∑ p ∈ pairBox α (cutX T), (if nu α p < 2 * cutN T then (1:ℝ) else 0) * (nu α p) ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (by split_ifs <;> norm_num) (Real.rpow_nonneg (le_of_lt (nu_pos hα p)) _)
  have hSq0 : (0:ℝ) ≤ ∑ q ∈ pairBox α (cutX T),
      (if cutN T / 2 < nu α q ∧ nu α q < 2 * cutX T then (1:ℝ) else 0) * (nu α q) ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (by split_ifs <;> norm_num) (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
  rw [hfac]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hSp hSq hSq0 (le_of_lt hP1pos)) hbase) ?_
  exact hbound

end D4

namespace D4
#print axioms D4.farMass_eq_sum
#print axioms D4.farTerm_le_A
#print axioms D4.farTerm_le_B
#print axioms D4.farA_sum_le
end D4
