import CollarSideB
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-!
# `B′ − B″` on a side window (the third term of the collar)

`CollarSideB` reduces to three terms.  This file attacks the second one:
`(1/T)∫_side ‖B′ − B″‖²`, where `B′` is the dual polynomial at the `t`-dependent cutoff
`M(t) = (t/2π)²/(δT)` and `B″` the same at the fixed cutoff `δT`.

`Lemma 4` (which is stated for **arbitrary** `0 < a < b`) gives
`∫_{aT}^{bT}‖∑_n f_n(t)n^{−it}‖² ≤ K(T+N)∑Amp_n²` provided `‖f_n(t)‖ ≤ Amp_n` and
`t‖f_n′(t)‖ ≤ Amp_n`.  The coefficients of `conj(B′ − B″)` are `ccF α T t n` (CutoffCompare.lean),
so the two hypotheses are exactly what has to be proved — `csb_Aman_spec` below — and the band
`2n > cutN T` in `Aman` is what makes the diagonal visible to the telescoping argument.
-/

namespace D4

/-- A dominating index bound for `2M(t)` on `t ≤ 5T/2`. -/
noncomputable def KbBig (T : ℝ) : ℕ := ⌊2 * Mfun T (3 * T)⌋₊

/-- The dual polynomial at the `t`-dependent cutoff, with a `t`-independent index set. -/
noncomputable def DualBig (α T t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 (KbBig T), ∑ j₂ ∈ Finset.Icc 1 (KbBig T), bterm α (Mfun T t) t j₁ j₂

/-- The amplitude of Lemma 4 for `B′ − B″`: `1024 C_Φ ‖c(n)‖ n^{−1/2}` above the band
`2n > ⌊cutN T⌋`, and `0` on the band. -/
noncomputable def Aman (α T : ℝ) (n : ℕ) : ℝ :=
  if 2 * (n : ℝ) ≤ cutN T then 0 else 1024 * ccCPhi * ‖cCoef α n‖ * ((n : ℝ) ^ (-(1 / 2) : ℝ))

lemma Aman_nonneg (α T : ℝ) (n : ℕ) : 0 ≤ Aman α T n := by
  unfold Aman
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt ccCPhi_pos))
      (norm_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma KbBig_ge_floor {T t : ℝ} (hT : 1 < T) (ht0 : 0 < t) (ht : t ≤ 5 * T / 2) :
    ⌊2 * Mfun T t⌋₊ ≤ KbBig T := by
  apply Nat.floor_mono
  have h1 : Mfun T t ≤ Mfun T (3 * T) := Mfun_mono hT (le_of_lt ht0) (by linarith)
  linarith

lemma cutN_floor_le_KbBig {T : ℝ} (hT : 1 < T) (hδ : delta T ≤ 1 / 2) :
    ⌊cutN T⌋₊ ≤ KbBig T := by
  apply Nat.floor_mono
  have hc : 0 < cutN T := cutN_pos hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hM : Mfun T (3 * T) = 9 * T ^ 2 / (4 * Real.pi ^ 2 * cutN T) := by
    unfold Mfun; field_simp; ring
  rw [hM, cutN]
  have h1 : (0 : ℝ) < 4 * Real.pi ^ 2 * (delta T * T) := by positivity
  rw [show (delta T * T) ≤ 2 * (9 * T ^ 2 / (4 * Real.pi ^ 2 * (delta T * T)))
      ↔ (delta T * T) ≤ 18 * T ^ 2 / (4 * Real.pi ^ 2 * (delta T * T)) by
    rw [show 2 * (9 * T ^ 2 / (4 * Real.pi ^ 2 * (delta T * T)))
        = 18 * T ^ 2 / (4 * Real.pi ^ 2 * (delta T * T)) by ring]]
  rw [le_div_iff₀ h1]
  have hd0 : (0 : ℝ) < delta T := p4_delta_pos (T := T) (Real.log_pos hT)
  have hsq : (delta T * T) ^ 2 ≤ T ^ 2 / 4 := by
    have hd2 : (delta T) ^ 2 ≤ 1 / 4 := by nlinarith [hd0, hδ]
    calc (delta T * T) ^ 2 = (delta T) ^ 2 * T ^ 2 := by ring
      _ ≤ (1 / 4) * T ^ 2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg T)
      _ = T ^ 2 / 4 := by ring
  have hpi2 : Real.pi ^ 2 < 18 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hLHS : delta T * T * (4 * Real.pi ^ 2 * (delta T * T))
      = 4 * Real.pi ^ 2 * (delta T * T) ^ 2 := by ring
  rw [hLHS]
  have hstep : 4 * Real.pi ^ 2 * (delta T * T) ^ 2 ≤ 4 * Real.pi ^ 2 * (T ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  nlinarith [hstep, hpi2, sq_nonneg T]

/-- A `bterm` vanishes above the cutoff. -/
lemma bterm_eq_zero_above {α M t : ℝ} (hMpos : 0 < M) {j₁ j₂ : ℕ}
    (h : 2 * M ≤ (j₁ : ℝ) * (j₂ : ℝ)) : bterm α M t j₁ j₂ = 0 := by
  unfold bterm
  have hge : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / M := by
    rw [le_div_iff₀ hMpos]; linarith
  exact PhiTilde_eq_zero_of_one_le (le_trans one_le_two hge) ▸ by simp

lemma DualBig_eq_DualDP {α T t : ℝ} (hT : 1 < T) (ht0 : 0 < t) (ht : t ≤ 5 * T / 2) :
    DualBig α T t = DualDP α (Mfun T t) t := by
  have hMpos : 0 < Mfun T t := Mfun_pos hT ht0
  have hle : ⌊2 * Mfun T t⌋₊ ≤ KbBig T := KbBig_ge_floor hT ht0 ht
  set K1 := ⌊2 * Mfun T t⌋₊ with hK1
  have hzero : ∀ j₁ ∈ Finset.Icc 1 (KbBig T), j₁ ∉ Finset.Icc 1 K1 →
      (∑ j₂ ∈ Finset.Icc 1 (KbBig T), bterm α (Mfun T t) t j₁ j₂) = 0 := by
    intro j₁ hj₁ hj₁'
    refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
    have hj : K1 < j₁ := cc_lt_of_not_mem (Finset.mem_Icc.1 hj₁).1 hj₁'
    have hgt : 2 * Mfun T t < (j₁ : ℝ) := by
      have h1 := Nat.lt_floor_add_one (2 * Mfun T t)
      have h2 : ((K1 : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hj
      linarith
    have hj2 : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj₂).1
    refine bterm_eq_zero_above hMpos (le_of_lt ?_)
    nlinarith
  have hzero2 : ∀ j₂ ∈ Finset.Icc 1 (KbBig T), j₂ ∉ Finset.Icc 1 K1 →
      ∀ j₁ : ℕ, 1 ≤ j₁ → bterm α (Mfun T t) t j₁ j₂ = 0 := by
    intro j₂ hj₂ hj₂' j₁ hj1
    have hj : K1 < j₂ := cc_lt_of_not_mem (Finset.mem_Icc.1 hj₂).1 hj₂'
    have hgt : 2 * Mfun T t < (j₂ : ℝ) := by
      have h1 := Nat.lt_floor_add_one (2 * Mfun T t)
      have h2 : ((K1 : ℕ) : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hj
      linarith
    have hj1 : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj1
    refine bterm_eq_zero_above hMpos (le_of_lt ?_)
    nlinarith
  rw [DualBig, DualDP_eq_Bdual]
  unfold Bdual
  have hA : (∑ j₁ ∈ Finset.Icc 1 (KbBig T), ∑ j₂ ∈ Finset.Icc 1 (KbBig T),
        bterm α (Mfun T t) t j₁ j₂)
      = ∑ j₁ ∈ Finset.Icc 1 K1, ∑ j₂ ∈ Finset.Icc 1 (KbBig T),
        bterm α (Mfun T t) t j₁ j₂ :=
    (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) hzero).symm
  rw [hA]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  exact (Finset.sum_subset (Finset.Icc_subset_Icc_right hle)
    (fun j₂ hj₂ hj₂' => hzero2 j₂ hj₂ hj₂' j₁ (Finset.mem_Icc.1 ‹j₁ ∈ Finset.Icc 1 K1›).1)).symm

/-- **The reindexing**: `conj(B′ − B″)` is a Lemma-4 sum on the window `t ≤ 5T/2`. -/
lemma csb_ccF_sum {α T t : ℝ} (hT : 1 < T) (ht0 : 0 < t) (ht : t ≤ 5 * T / 2)
    (hKb : ⌊cutN T⌋₊ ≤ KbBig T) :
    (starRingEnd ℂ) (DualBig α T t - DualPolShort α T t)
      = ∑ n ∈ Finset.Icc 1 (KbBig T), ccF α T t n * (((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  have hMpos : 0 < Mfun T t := Mfun_pos hT ht0
  have hBig : DualBig α T t = ∑ n ∈ Finset.Icc 1 (KbBig T), ccTerm α t (Mfun T t) n := by
    rw [DualBig_eq_DualDP hT ht0 ht, DualDP_eq_Bdual, cc_Bdual_eq_coefSum hMpos]
    have hfloor : ⌊Mfun T t⌋₊ ≤ KbBig T :=
      le_trans (Nat.floor_mono (by linarith)) (KbBig_ge_floor hT ht0 ht)
    exact Finset.sum_subset (Finset.Icc_subset_Icc_right hfloor)
      (fun n hn hn' => cc_term_eq_zero_of_lt hMpos (cc_lt_of_not_mem (Finset.mem_Icc.1 hn).1 hn'))
  have hShort : DualPolShort α T t = ∑ n ∈ Finset.Icc 1 (KbBig T), ccTerm α t (cutN T) n := by
    rw [DualPolShort, cc_Bdual_eq_coefSum (cutN_pos hT)]
    exact Finset.sum_subset (Finset.Icc_subset_Icc_right hKb)
      (fun n hn hn' => cc_term_eq_zero_of_lt (cutN_pos hT)
        (cc_lt_of_not_mem (Finset.mem_Icc.1 hn).1 hn'))
  rw [hBig, hShort, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  rw [cc_conj_term_eq (α := α) (t := t) (n := n) (M := Mfun T t) hMpos hn1,
    cc_conj_term_eq (α := α) (t := t) (n := n) (M := cutN T) (cutN_pos hT) hn1]
  simp only [ccF]
  ring

/-- **The value bound of Lemma 4.** -/
lemma csb_val_le_Aman {α T t : ℝ} (hT : 1 < T) (ht0 : 0 < t)
    (hML : 2 * cutN T ≤ Mfun T t) {n : ℕ} (hn1 : 1 ≤ n) :
    ‖ccF α T t n‖ ≤ Aman α T n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  by_cases hband : 2 * (n : ℝ) ≤ cutN T
  · have hMpos : 0 < Mfun T t := Mfun_pos hT ht0
    have hcN : 0 < cutN T := cutN_pos hT
    have hx : (n : ℝ) / Mfun T t ≤ 1 / 2 := by
      rw [div_le_iff₀ hMpos]; nlinarith
    have hx2 : (n : ℝ) / cutN T ≤ 1 / 2 := by
      rw [div_le_iff₀ hcN]; linarith
    have h1 : PhiTilde ((n : ℝ) / Mfun T t) = 1 :=
      PhiTilde_eq_one_of_le_half (div_pos hnpos hMpos) hx
    have h2 : PhiTilde ((n : ℝ) / cutN T) = 1 :=
      PhiTilde_eq_one_of_le_half (div_pos hnpos hcN) hx2
    rw [ccF, h1, h2, Complex.ofReal_one, sub_self, mul_zero, norm_zero]
    simp only [Aman, if_pos hband]
    exact le_refl 0
  · rw [Aman, if_neg hband]
    have h3 : ‖((PhiTilde ((n : ℝ) / Mfun T t) : ℂ) - (PhiTilde ((n : ℝ) / cutN T) : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact cc_PhiTilde_abs_sub_le_one _ _
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (le_of_lt hnpos) _
    have hcn : (0 : ℝ) ≤ ‖cCoef α n‖ := norm_nonneg _
    have hC : (1 : ℝ) ≤ 1024 * ccCPhi := by
      have := ccCPhi_ge_one; nlinarith
    rw [ccF, norm_mul, norm_mul, Complex.norm_conj, cc_norm_cpow_half n hn1]
    have hstep : ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ)
        * ‖((PhiTilde ((n : ℝ) / Mfun T t) : ℂ) - (PhiTilde ((n : ℝ) / cutN T) : ℂ))‖
        ≤ ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
      calc ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ)
            * ‖((PhiTilde ((n : ℝ) / Mfun T t) : ℂ) - (PhiTilde ((n : ℝ) / cutN T) : ℂ))‖
          ≤ ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left h3
            exact mul_nonneg hcn hnn
        _ = ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) := by ring
    calc ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ)
          * ‖((PhiTilde ((n : ℝ) / Mfun T t) : ℂ) - (PhiTilde ((n : ℝ) / cutN T) : ℂ))‖
        ≤ ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) := hstep
      _ ≤ 1024 * ccCPhi * ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hC (mul_nonneg hcn hnn)
          calc ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ)
              = 1 * (‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ)) := (one_mul _).symm
            _ ≤ (1024 * ccCPhi) * (‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ)) := h
            _ = 1024 * ccCPhi * ‖cCoef α n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) := by ring


end D4

#print axioms D4.DualBig_eq_DualDP
#print axioms D4.csb_ccF_sum
#print axioms D4.csb_val_le_Aman
