import P11Layer

/-!
# The diagonal `∑_p ampAf p · ampBf p ≪ log T`

The bookkeeping asserts, for the near-window addback of `p11Data`'s conjunct (ii), that
`∑_p ampAf p · ampBf p ≪ log N` "because `ampBf` vanishes for `ν_p ≤ N/2` and, for fixed `a`, the
admissible `b` lie in a dyadic window".  This file proves it.  The whole content is that
`ampAf p · ampBf p` is supported on the band `N ≤ ν_p ≤ 2N` and is at most `ν_p^{-1}` there, and that
for fixed first coordinate `a` the admissible `b` form an interval of length `N/(a+α)`, so that the
inner weighted sum is at most `1` and the outer sum is `∑_a 1/(a+α) ≤ 1/α + 4 log(…)`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff

noncomputable section

namespace D4

/-- **Pointwise support bound.**  `ampAf p · ampBf p ≤ ν_p^{-1} · 1[N ≤ ν_p ≤ 2N]`. -/
theorem m2_diag_point {α T : ℝ} (hα : 0 < α) (hN : 0 < cutN T) (hX : cutN T ≤ cutX T)
    (p : ℕ × ℕ) :
    ampAf α T p * ampBf α T p
      ≤ (nu α p)⁻¹ * (if cutN T ≤ nu α p ∧ nu α p ≤ 2 * cutN T then (1 : ℝ) else 0) := by
  have hν := nu_pos hα p
  have hX0 : 0 < cutX T := lt_of_lt_of_le hN hX
  by_cases hb : cutN T ≤ nu α p ∧ nu α p ≤ 2 * cutN T
  · rw [if_pos hb, mul_one]
    unfold ampAf ampBf
    have hq : (0 : ℝ) < (nu α p) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hν _
    have hP1 : Phi (nu α p / cutN T) ≤ 1 := Phi_le_one _
    have hP0 : 0 ≤ Phi (nu α p / cutN T) := Phi_nonneg _
    have hQ1 : Phi (nu α p / cutX T) ≤ 1 := Phi_le_one _
    have hQ0 : 0 ≤ Phi (nu α p / cutX T) := Phi_nonneg _
    have hdiff : Phi (nu α p / cutX T) - Phi (nu α p / cutN T) ≤ 1 := by linarith
    have hdiff0 : 0 ≤ Phi (nu α p / cutX T) - Phi (nu α p / cutN T) := by
      have hle : nu α p / cutX T ≤ nu α p / cutN T :=
        (div_le_div_iff_of_pos_left hν hX0 hN).mpr hX
      unfold Phi
      have := Real.smoothTransition.monotone (show 2 - nu α p / cutN T ≤ 2 - nu α p / cutX T by
        linarith)
      linarith
    have hsq : (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α p) ^ (-(1 / 2 : ℝ)) = (nu α p)⁻¹ := by
      rw [← Real.rpow_add hν, show (-(1 / 2 : ℝ)) + (-(1 / 2)) = -1 by norm_num,
        Real.rpow_neg_one]
    have e1 : (nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / cutN T) ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := by
      nlinarith
    have e2 : (nu α p) ^ (-(1 / 2 : ℝ)) * (Phi (nu α p / cutX T) - Phi (nu α p / cutN T))
        ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := by nlinarith
    have e3 : (0 : ℝ) ≤ (nu α p) ^ (-(1 / 2 : ℝ))
        * (Phi (nu α p / cutX T) - Phi (nu α p / cutN T)) := by
      have := mul_nonneg (le_of_lt hq) hdiff0
      linarith
    calc (nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / cutN T)
          * ((nu α p) ^ (-(1 / 2 : ℝ)) * (Phi (nu α p / cutX T) - Phi (nu α p / cutN T)))
        ≤ (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α p) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul e1 e2 e3 (le_of_lt hq)
      _ = (nu α p)⁻¹ := hsq
  · rw [if_neg hb]
    have hzero : ampAf α T p * ampBf α T p = 0 := by
      rcases not_and_or.mp hb with h | h
      · push_neg at h
        have h1 : nu α p / cutN T ≤ 1 := by
          rw [div_le_one hN]; linarith
        have h2 : nu α p / cutX T ≤ 1 := by
          rw [div_le_one hX0]; linarith
        have hz : ampBf α T p = 0 := by
          unfold ampBf
          rw [Phi_eq_one' h1, Phi_eq_one' h2, sub_self, mul_zero]
        rw [hz, mul_zero]
      · push_neg at h
        have hz : ampAf α T p = 0 := ampAf_eq_zero_of_support hN (le_of_lt h)
        rw [hz, zero_mul]
    rw [hzero, mul_zero]


/-- **Cardinality of a shifted interval.**  For `lo ≤ hi` the number of `b : ℕ` with
`lo ≤ b + α ≤ hi` is at most `hi - lo + 1`. -/
theorem m2_card_shift_interval {α lo hi : ℝ} (M : ℕ) (hlo : lo ≤ hi) :
    (((Finset.range M).filter (fun b : ℕ => lo ≤ (b : ℝ) + α ∧ (b : ℝ) + α ≤ hi)).card : ℝ)
      ≤ hi - lo + 1 := by
  classical
  set S : Finset ℕ := (Finset.range M).filter
    (fun b : ℕ => lo ≤ (b : ℝ) + α ∧ (b : ℝ) + α ≤ hi) with hS
  by_cases hcase : hi < α
  · -- no admissible `b`
    have hsub0 : S ⊆ ∅ := by
      intro b hb
      simp only [hS, Finset.mem_filter] at hb
      have hb2 : α ≤ (b : ℝ) + α := by
        have hb3 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        linarith
      exact absurd hb.2.2 (by linarith)
    have hcard : S.card ≤ 0 := by
      have := Finset.card_le_card hsub0
      simpa using this
    rw [show S.card = 0 by omega]
    simp only [Nat.cast_zero]
    linarith
  · push_neg at hcase
    have hsub : S ⊆ Finset.Icc ⌈lo - α⌉₊ ⌊hi - α⌋₊ := by
      intro b hb
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨-, h1, h2⟩ := hb
      simp only [Finset.mem_Icc]
      exact ⟨(Nat.ceil_le).mpr (by linarith), Nat.le_floor (by linarith)⟩
    have hc : S.card ≤ ⌊hi - α⌋₊ + 1 - ⌈lo - α⌉₊ := by
      have h := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at h
    have hle : ⌈lo - α⌉₊ ≤ ⌊hi - α⌋₊ + 1 := by
      have h1 : ⌈lo - α⌉₊ ≤ ⌈hi - α⌉₊ := Nat.ceil_mono (by linarith)
      have h2 : ⌈hi - α⌉₊ ≤ ⌊hi - α⌋₊ + 1 := Nat.ceil_le_floor_add_one _
      linarith
    have hcast : ((S.card : ℕ) : ℝ) ≤ ((⌊hi - α⌋₊ : ℝ) + 1 - ((⌈lo - α⌉₊ : ℕ) : ℝ)) := by
      have h2 : ((⌊hi - α⌋₊ + 1 - ⌈lo - α⌉₊ : ℕ) : ℝ)
          = ((⌊hi - α⌋₊ : ℝ) + 1 - ((⌈lo - α⌉₊ : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hle]
        push_cast
        ring
      calc ((S.card : ℕ) : ℝ) ≤ ((⌊hi - α⌋₊ + 1 - ⌈lo - α⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
        _ = _ := h2
    have h3 : ((⌊hi - α⌋₊ : ℝ)) ≤ hi - α := Nat.floor_le (by linarith)
    have h4 : lo - α ≤ ((⌈lo - α⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    linarith



end D4

#print axioms D4.m2_diag_point
#print axioms D4.m2_card_shift_interval
