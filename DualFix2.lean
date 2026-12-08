import DualFix
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
namespace D4

/-! ## The corrected AFE and the representation of `B` by the dual polynomial -/

/-- **The corrected approximate functional equation** — paper Theorem 5 / eq. (9): `Theorem5` with
the dual exponent `s - 1`.  With the pinned exponent `1 - s` the statement is false (see
`DualFix.lean`'s module docstring). -/
def Theorem5c : Prop :=
  ∀ (α₀ : ℝ), 0 < α₀ → α₀ < 1 → ∀ (ε : ℝ), 0 < ε → ∀ (h : ℝ), 0 < h → h < 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), α₀ ≤ α → α ≤ 1 → ∀ (t : ℝ), 2 ≤ t →
      ∀ (N M : ℝ), h ≤ N → h ≤ M → N * M = (t / (2 * Real.pi)) ^ 2 →
        ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2
            - DP α N t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDPc α M t‖
          ≤ C * N ^ (-(1 / 2 : ℝ)) * t ^ ε

lemma one_div_hundred_pi_sq_pos : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity

lemma one_div_hundred_pi_sq_le_one : (1 : ℝ) / (100 * Real.pi ^ 2) ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three, Real.pi_pos]

lemma one_div_hundred_pi_sq_lt_half : (1 : ℝ) / (100 * Real.pi ^ 2) < 1 / 2 := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three, Real.pi_pos]

/-- `(x/2π)² = x²/(4π²)`. -/
lemma sq_div_two_pi (x : ℝ) : (x / (2 * Real.pi)) ^ 2 = x ^ 2 / (4 * Real.pi ^ 2) := by
  have h2 : (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 := by ring
  rw [div_pow, h2]

/-- `cutX` dominates `cutN` from `T ≥ 3` on. -/
lemma cutN_le_cutX_aux {T : ℝ} (hT : 3 ≤ T) : cutN T ≤ cutX T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog : (1 : ℝ) ≤ Real.log T := le_of_lt (one_lt_log_of_three_le hT)
  have hd : delta T ≤ 1 := p4_delta_le_one hlog
  unfold cutN cutX
  nlinarith [hT0, hd, sq_nonneg T]

/-- Bookkeeping: the two AFE residuals differ from `(DP_X - DP_N) - χ²·Dual` by `(Z - DP_X) - (Z - DP_N - χ²·Dual)`.
-/
lemma sub_sub_sub_cancel (Z DPX DPN chi2 D : ℂ) :
    (DPX - DPN) - chi2 * D = (Z - DPN - chi2 * D) - (Z - DPX) := by ring

set_option maxHeartbeats 2000000 in
/-- **Prop 10's starting point.**  From the corrected AFE applied at the two cutoffs `cutN T` and
`cutX T` — at the second one the dual cutoff is `(t/2π)²/(10T²) ≤ 1/(40π²) < 1/2`, so the dual term
vanishes — the long polynomial is the dual polynomial at `M = (t/2π)²/(δ_T T)`, up to
`O((δ_T T)^{-1/2} t)`.  This is where the exponent sign matters: the surviving dual has coefficients
of modulus `(j₁j₂)^{-1/2}`, i.e. `c(n)/√n`, whose diagonal is `lem8Sum`. -/
theorem B_eq_dualDPc {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h5 : Theorem5c) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ t : ℝ, T ≤ t → t ≤ 2 * T →
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 *
          DualDPc α ((t / (2 * Real.pi)) ^ 2 / cutN T) t‖
        ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t := by
  have hpos := one_div_hundred_pi_sq_pos
  have hlt := one_div_hundred_pi_sq_lt_half
  obtain ⟨C₁, hC₁, h₁⟩ := h5 (α / 2) (by linarith) (by linarith) 1 one_pos
    (1 / (100 * Real.pi ^ 2)) hpos hlt
  obtain ⟨C₂, hC₂, h₂⟩ := h5 (α / 2) (by linarith) (by linarith) 1 one_pos
    (1 / (100 * Real.pi ^ 2)) hpos hlt
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro T hT3 t hTt ht2T
  -- basic facts
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog : (1 : ℝ) ≤ Real.log T := le_of_lt (one_lt_log_of_three_le hT3)
  have hdelta1 : delta T ≤ 1 := p4_delta_le_one hlog
  have hcutN1 : (1 : ℝ) ≤ cutN T := p4_one_le_cutN hT3
  have hcutN0 : (0 : ℝ) < cutN T := by linarith
  have hcutNleT : cutN T ≤ T := by unfold cutN; nlinarith [hT0, hdelta1]
  have hcutNle : cutN T ≤ cutX T := cutN_le_cutX_aux hT3
  have hcutX0 : (0 : ℝ) < cutX T := lt_of_lt_of_le hcutN0 hcutNle
  have hcutX1 : (1 : ℝ) ≤ cutX T := le_trans hcutN1 hcutNle
  have ht2 : (2 : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- `Q`
  set Q : ℝ := (t / (2 * Real.pi)) ^ 2 with hQ
  have hQ0 : (0 : ℝ) < Q := by rw [hQ]; positivity
  have hQid : Q = t ^ 2 / (4 * Real.pi ^ 2) := by rw [hQ]; exact sq_div_two_pi t
  have hQTid : (T / (2 * Real.pi)) ^ 2 = T ^ 2 / (4 * Real.pi ^ 2) := sq_div_two_pi T
  have hcutXid : cutX T = 10 * T ^ 2 := rfl
  -- ### first application: `N = cutN T`
  have hM1 : 1 / (100 * Real.pi ^ 2) ≤ Q / cutN T := by
    rw [hQid, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 4 * Real.pi ^ 2 * cutN T ≤ 4 * Real.pi ^ 2 * T :=
      mul_le_mul_of_nonneg_left hcutNleT (by positivity)
    have h6 : 4 * T ≤ 100 * t ^ 2 := by nlinarith [hTt, ht2, sq_nonneg t]
    have h7 : 4 * Real.pi ^ 2 * T ≤ 100 * Real.pi ^ 2 * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left h6 (by positivity : (0:ℝ) ≤ Real.pi ^ 2)
      nlinarith [this]
    linarith [h3, h7]
  have hNM1 : cutN T * (Q / cutN T) = Q := by field_simp
  have hafe1 := h₁ α (by linarith) (le_of_lt hα1) t ht2 (cutN T) (Q / cutN T)
    (le_trans one_div_hundred_pi_sq_le_one hcutN1) hM1 hNM1
  -- ### second application: `N = cutX T`, where the dual vanishes
  have hM2 : 1 / (100 * Real.pi ^ 2) ≤ Q / cutX T := by
    rw [hQid, hcutXid, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : T ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hT0.le hTt 2
    have h2 : 40 * Real.pi ^ 2 * T ^ 2 ≤ 40 * Real.pi ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hp2 : (0 : ℝ) ≤ Real.pi ^ 2 * t ^ 2 := by positivity
    linarith [h2, hp2]
  have hNM2 : cutX T * (Q / cutX T) = Q := by field_simp
  have hafe2 := h₂ α (by linarith) (le_of_lt hα1) t ht2 (cutX T) (Q / cutX T)
    (le_trans one_div_hundred_pi_sq_le_one hcutX1) hM2 hNM2
  have hdual2 : DualDPc α (Q / cutX T) t = 0 := by
    apply DualDPc_eq_zero (by positivity)
    rw [hQid, hcutXid, div_div]
    have e1 : 2 * (t ^ 2 / (4 * Real.pi ^ 2 * (10 * T ^ 2)))
        = (2 * t ^ 2) / (4 * Real.pi ^ 2 * (10 * T ^ 2)) := by ring
    rw [e1, div_lt_iff₀ (by positivity)]
    have h1 : t ^ 2 ≤ (2 * T) ^ 2 := pow_le_pow_left₀ ht0.le ht2T 2
    have h2 : (2 * T) ^ 2 = 4 * T ^ 2 := by ring
    have h3 : 2 * t ^ 2 ≤ 8 * T ^ 2 := by nlinarith [h1, h2]
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three, Real.pi_pos]
    have h4 : 8 * T ^ 2 < 40 * Real.pi ^ 2 * T ^ 2 := by
      nlinarith [hpi2, hT0, sq_nonneg T]
    linarith [h3, h4]
  have hafe2' : ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2
      - DP α (cutX T) t‖ ≤ C₂ * (cutX T) ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := by
    have h := hafe2
    rw [hdual2, mul_zero, sub_zero] at h
    exact h
  -- ### combine
  have hsplit : B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDPc α (Q / cutN T) t
      = (hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2
            - DP α (cutN T) t
            - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDPc α (Q / cutN T) t)
        - (hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2 - DP α (cutX T) t) := by
    unfold B
    exact sub_sub_sub_cancel _ _ _ _ _
  have hcutXle : (cutX T) ^ (-(1 / 2 : ℝ)) ≤ (cutN T) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_le_rpow_iff_of_neg hcutX0 hcutN0 (by norm_num)).mpr hcutNle
  have ht1 : t ^ (1 : ℝ) = t := Real.rpow_one t
  have hCf : C₂ * (cutX T) ^ (-(1 / 2 : ℝ)) ≤ C₂ * (cutN T) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hcutXle hC₂.le
  have hposr : 0 ≤ (cutN T) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hcutN0.le _
  calc ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDPc α (Q / cutN T) t‖
      = ‖(hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2
            - DP α (cutN T) t
            - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDPc α (Q / cutN T) t)
        - (hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2 - DP α (cutX T) t)‖ := by
        rw [hsplit]
    _ ≤ ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2
            - DP α (cutN T) t
            - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDPc α (Q / cutN T) t‖
        + ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2 - DP α (cutX T) t‖ :=
        norm_sub_le _ _
    _ ≤ C₁ * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ)
        + C₂ * (cutX T) ^ (-(1 / 2 : ℝ)) * t ^ (1 : ℝ) := add_le_add hafe1 hafe2'
    _ = (C₁ * (cutN T) ^ (-(1 / 2 : ℝ)) + C₂ * (cutX T) ^ (-(1 / 2 : ℝ))) * t := by
        rw [ht1]; ring
    _ ≤ (C₁ * (cutN T) ^ (-(1 / 2 : ℝ)) + C₂ * (cutN T) ^ (-(1 / 2 : ℝ))) * t := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        linarith [hCf]
    _ = (C₁ + C₂) * (cutN T) ^ (-(1 / 2 : ℝ)) * t := by ring

end D4

#print axioms D4.B_eq_dualDPc
