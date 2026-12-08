import P11Asm

/-!
# The arithmetic side conditions of the `s = sCut T` threshold, and the collar's `θ₀`

`NearWindow.near_window_le` needs `1 ≤ s`, `s/T ≤ log 2` and
`32 s δ_T ≤ α` — "all satisfied at `s = sCut T = (log T)^{1/12}`", but nothing in the tree proves
it, and three more of its hypotheses are `T`-arithmetic as well (`log (32 cutN T) ≤ 2 log T`,
`log T ≤ T δ_T`, `1 ≤ s δ_T log T`).  This file discharges all of them at once, with an explicit
threshold `T₀(α)`, plus the `θ₀ = min (1/4) (√(η/16))` selection used by the collar assembly.

Nothing here is new mathematics; the point is that every step is machine-checked, so the `p11Data`
and `CollarSideB` prover can spend its hypotheses on analysis.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff

noncomputable section

namespace D4

/-! ## 1. Elementary bounds for `log` -/

theorem m2_log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

theorem m2_five_log_two_le_log {T : ℝ} (hT : 32 ≤ T) : 5 * Real.log 2 ≤ Real.log T := by
  have h32 : (32 : ℝ) = 2 ^ 5 := by norm_num
  have h : Real.log 32 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  rw [h32, Real.log_pow] at h
  push_cast at h
  linarith

theorem m2_one_le_log {T : ℝ} (hT : 32 ≤ T) : 1 ≤ Real.log T := by
  have h := m2_five_log_two_le_log hT
  have h2 := m2_log_two_ge_half
  linarith

theorem m2_log_le_half {T : ℝ} (hT : 32 ≤ T) : Real.log T ≤ T / 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hs : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hlog : Real.log T = 2 * Real.log (Real.sqrt T) := by
    rw [Real.log_sqrt hT0.le]; ring
  have h1 : Real.log (Real.sqrt T) ≤ Real.sqrt T := by
    have := Real.log_le_sub_one_of_pos hs
    linarith
  have h2 : 2 * Real.sqrt T ≤ T / 2 := by
    have h3 : Real.sqrt T ≤ T / 4 := by nlinarith [Real.sqrt_nonneg T]
    linarith
  linarith

/-! ## 2. `sCut` -/

theorem m2_one_le_sCut {T : ℝ} (hL : 1 ≤ Real.log T) : 1 ≤ sCut T := by
  rw [sCut]
  exact Real.one_le_rpow hL (by norm_num)

theorem m2_sCut_le_log {T : ℝ} (hL : 1 ≤ Real.log T) : sCut T ≤ Real.log T := by
  rw [sCut]
  exact Real.rpow_le_self_of_one_le hL (by norm_num)

/-- `(log T)^{1/12}/T ≤ log 2`: the `hε2` hypothesis of `near_window_le`. -/
theorem m2_sCut_div_le_log_two {T : ℝ} (hT : 32 ≤ T) : sCut T / T ≤ Real.log 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT
  have h1 : sCut T ≤ Real.log T := m2_sCut_le_log hL1
  have h2 : Real.log T ≤ T / 2 := m2_log_le_half hT
  have h3 : T / 2 ≤ T * Real.log 2 := by
    have h4 := m2_log_two_ge_half
    nlinarith
  have h5 : sCut T ≤ T * Real.log 2 := le_trans h1 (le_trans h2 h3)
  rw [div_le_iff₀ hT0, mul_comm]
  exact h5

/-- `sCut T · δ_T = (log T)^{-1/6}`. -/
theorem m2_sCut_mul_delta {T : ℝ} (hL : 0 < Real.log T) :
    sCut T * delta T = (Real.log T) ^ (-(1 / 6) : ℝ) := by
  rw [sCut, delta, ← Real.rpow_add hL]
  congr 1
  norm_num

/-- `32 · (log T)^{1/12} · δ_T ≤ α` once `log T ≥ (32/α)^6`: the `h32` hypothesis of
`near_window_le`. -/
theorem m2_thirtytwo_sCut_delta_le {α T : ℝ} (hα : 0 < α)
    (hT : Real.exp ((32 / α) ^ 6) ≤ T) :
    32 * sCut T * delta T ≤ α := by
  have hpos : (0 : ℝ) < (32 / α) ^ 6 := by positivity
  have hexp : Real.exp 0 < Real.exp ((32 / α) ^ 6) := Real.exp_lt_exp.mpr hpos
  rw [Real.exp_zero] at hexp
  have hT1 : 1 < T := lt_of_lt_of_le hexp hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos hT1
  have hL6 : (32 / α) ^ 6 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hlog_le : 6 * Real.log (32 / α) ≤ Real.log (Real.log T) := by
    have h : Real.log ((32 / α) ^ 6) ≤ Real.log (Real.log T) :=
      Real.log_le_log (by positivity) hL6
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h1 : 32 / α ≤ (Real.log T) ^ (1 / 6 : ℝ) := by
    rw [Real.le_rpow_iff_log_le (by positivity) hLpos]
    linarith
  have h2 : 32 ≤ α * (Real.log T) ^ (1 / 6 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left h1 hα.le
    rwa [mul_div_cancel₀ 32 hα.ne'] at h
  have h3 : 32 * ((Real.log T) ^ (1 / 6 : ℝ))⁻¹ ≤ α := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    linarith
  calc 32 * sCut T * delta T = 32 * (sCut T * delta T) := by ring
    _ = 32 * (Real.log T) ^ (-(1 / 6) : ℝ) := by rw [m2_sCut_mul_delta hLpos]
    _ = 32 * ((Real.log T) ^ (1 / 6 : ℝ))⁻¹ := by rw [Real.rpow_neg hLpos.le]
    _ ≤ α := h3

/-- `δ_T ≤ 1` for `log T ≥ 1`. -/
theorem m2_delta_le_one {T : ℝ} (hL : 1 ≤ Real.log T) : delta T ≤ 1 := by
  rw [delta]
  exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)

/-- `1 ≤ sCut T · δ_T · log T = (log T)^{5/6}`: the `hδlog1` hypothesis of `near_window_le`. -/
theorem m2_one_le_sCut_delta_log {T : ℝ} (hT : 32 ≤ T) :
    1 ≤ sCut T * delta T * Real.log T := by
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT
  have hLpos : 0 < Real.log T := lt_of_lt_of_le one_pos hL1
  have hp : sCut T * delta T * Real.log T = (Real.log T) ^ (5 / 6 : ℝ) := by
    have e : sCut T * delta T * Real.log T
        = (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ (-(1 / 4) : ℝ)
            * (Real.log T) ^ (1 : ℝ) := by
      rw [sCut, delta, Real.rpow_one]
    rw [e, rpow_prod3 hLpos]
    congr 1
    norm_num
  rw [hp]
  exact Real.one_le_rpow hL1 (by norm_num)

/-! ## 3. `cutN`, `cutX` -/

theorem m2_one_le_cutN {T : ℝ} (hT : 32 ≤ T) : 1 ≤ cutN T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT
  have hLpos : 0 < Real.log T := lt_of_lt_of_le one_pos hL1
  have hqpos : 0 < (Real.log T) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hd : delta T = ((Real.log T) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [delta, ← Real.rpow_neg hLpos.le]
  have hq : (Real.log T) ^ (1 / 4 : ℝ) ≤ T := by
    have h1 : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.log T :=
      Real.rpow_le_self_of_one_le hL1 (by norm_num)
    have h2 : Real.log T ≤ T := Real.log_le_self hT0.le
    linarith
  rw [cutN, hd]
  rw [show ((Real.log T) ^ (1 / 4 : ℝ))⁻¹ * T = T / Real.log T ^ (1 / 4 : ℝ) by
    field_simp]
  rw [one_le_div hqpos]
  exact hq

theorem m2_cutN_le_cutX {T : ℝ} (hT : 32 ≤ T) : cutN T ≤ cutX T := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT
  have hδ : delta T ≤ 1 := m2_delta_le_one hL1
  have h2 : delta T * T ≤ 1 * T := mul_le_mul_of_nonneg_right hδ hTpos.le
  have h3 : (1 : ℝ) * T ≤ 10 * T ^ 2 := by nlinarith
  calc cutN T = delta T * T := rfl
    _ ≤ 1 * T := h2
    _ ≤ 10 * T ^ 2 := h3
    _ = cutX T := by rw [cutX]

theorem m2_log_cutN_le {T : ℝ} (hT : 32 ≤ T) : Real.log (32 * cutN T) ≤ 2 * Real.log T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT
  have hLpos : 0 < Real.log T := lt_of_lt_of_le one_pos hL1
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hδpos : 0 < delta T := Real.rpow_pos_of_pos hLpos _
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    have h : (32 : ℝ) = 2 ^ 5 := by norm_num
    rw [h, Real.log_pow]
    push_cast
    ring
  have hlogδ : Real.log (delta T) = -(1 / 4 : ℝ) * Real.log (Real.log T) := by
    rw [delta, Real.log_rpow hLpos]
  have hsplit : 32 * cutN T = 32 * delta T * T := by
    rw [cutN]; ring
  have h5 : 5 * Real.log 2 ≤ Real.log T := m2_five_log_two_le_log hT
  have hlogL : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hL1
  have hcalc : Real.log (32 * cutN T) = 5 * Real.log 2 + Real.log T
      - (1 / 4) * Real.log (Real.log T) := by
    rw [hsplit, Real.log_mul (by positivity) hT0.ne', Real.log_mul h32.ne' hδpos.ne',
      hlog32, hlogδ]
    ring
  rw [hcalc]
  linarith

/-- `(log T)^{5/4} ≤ T` for `T ≥ 32`.  From `log T ≤ 2 T^{1/2}` and `2^{5/4} ≤ T^{3/8}`. -/
theorem m2_five_quarters_log_le_self {T : ℝ} (hT : 32 ≤ T) :
    (Real.log T) ^ (5 / 4 : ℝ) ≤ T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div hT0.le (by norm_num : (0 : ℝ) < 1 / 2)
    have he : T ^ (1 / 2 : ℝ) / (1 / 2) = 2 * T ^ (1 / 2 : ℝ) := by ring
    rwa [he] at h
  have h23 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ T ^ (3 / 8 : ℝ) := by
    rw [Real.le_rpow_iff_log_le (Real.rpow_pos_of_pos (by norm_num) _) hT0]
    have hlog32 : 5 * Real.log 2 ≤ Real.log T := m2_five_log_two_le_log hT
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : Real.log ((2 : ℝ) ^ (5 / 4 : ℝ)) = (5 / 4) * Real.log 2 := Real.log_rpow (by norm_num) _
    rw [h5]
    nlinarith
  have hT12 : (0 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT0.le _
  have hmul : (2 * T ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ)
      = (2 : ℝ) ^ (5 / 4 : ℝ) * (T ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ) :=
    Real.mul_rpow (by norm_num) hT12
  have hpow : (T ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ) = T ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_mul hT0.le]
    congr 1
    norm_num
  have h2 : (2 * T ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ) ≤ T := by
    rw [hmul, hpow]
    have step : (2 : ℝ) ^ (5 / 4 : ℝ) * T ^ (5 / 8 : ℝ) ≤ T ^ (3 / 8 : ℝ) * T ^ (5 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right h23 (Real.rpow_nonneg hT0.le _)
    have hT38 : T ^ (3 / 8 : ℝ) * T ^ (5 / 8 : ℝ) = T := by
      rw [← Real.rpow_add hT0, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num, Real.rpow_one]
    linarith [step, hT38]
  calc (Real.log T) ^ (5 / 4 : ℝ) ≤ (2 * T ^ (1 / 2 : ℝ)) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow hLpos.le hlog (by norm_num)
    _ ≤ T := h2

theorem m2_log_le_mul_delta {T : ℝ} (hT : 32 ≤ T) : Real.log T ≤ T * delta T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hbase := m2_five_quarters_log_le_self hT
  have hneg : (0 : ℝ) ≤ (Real.log T) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hLpos.le _
  have hstep : (Real.log T) ^ (5 / 4 : ℝ) * (Real.log T) ^ (-(1 / 4) : ℝ)
      ≤ T * (Real.log T) ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_right hbase hneg
  have hone : (Real.log T) ^ (5 / 4 : ℝ) * (Real.log T) ^ (-(1 / 4) : ℝ) = Real.log T := by
    rw [← Real.rpow_add hLpos, show (5 / 4 : ℝ) + (-(1 / 4)) = 1 by norm_num, Real.rpow_one]
  have hfinal : Real.log T ≤ T * (Real.log T) ^ (-(1 / 4) : ℝ) :=
    calc Real.log T = (Real.log T) ^ (5 / 4 : ℝ) * (Real.log T) ^ (-(1 / 4) : ℝ) := hone.symm
      _ ≤ T * (Real.log T) ^ (-(1 / 4) : ℝ) := hstep
  simpa [delta] using hfinal

/-! ## 4. The package -/

/-- **All the `T`-arithmetic of `s = sCut T` in one place.**  For `T ≥ max 32 (exp ((32/α)^6))`
the five hypotheses `1 ≤ s`, `s/T ≤ log 2`, `32 s δ_T ≤ α`, `log (32 cutN T) ≤ 2 log T`,
`log T ≤ T δ_T`, `1 ≤ s δ_T log T` of `NearWindow.near_window_le` hold, together with the
`cutN`/`cutX` facts used elsewhere. -/
theorem m2_sCut_side_conditions {α : ℝ} (hα : 0 < α) :
    ∃ T₀ : ℝ, 32 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      3 ≤ T ∧ 1 ≤ Real.log T ∧ 1 ≤ sCut T ∧ sCut T / T ≤ Real.log 2 ∧
      32 * sCut T * delta T ≤ α ∧ delta T ≤ 1 ∧ 1 ≤ cutN T ∧ cutN T ≤ cutX T ∧
      Real.log (32 * cutN T) ≤ 2 * Real.log T ∧ Real.log T ≤ T * delta T ∧
      1 ≤ sCut T * delta T * Real.log T := by
  refine ⟨max 32 (Real.exp ((32 / α) ^ 6)), le_max_left _ _, ?_⟩
  intro T hT
  have hT32 : 32 ≤ T := le_trans (le_max_left _ _) hT
  have hTexp : Real.exp ((32 / α) ^ 6) ≤ T := le_trans (le_max_right _ _) hT
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT32
  exact ⟨by linarith, hL1, m2_one_le_sCut hL1, m2_sCut_div_le_log_two hT32,
    m2_thirtytwo_sCut_delta_le hα hTexp, m2_delta_le_one hL1, m2_one_le_cutN hT32,
    m2_cutN_le_cutX hT32, m2_log_cutN_le hT32, m2_log_le_mul_delta hT32,
    m2_one_le_sCut_delta_log hT32⟩

/-! ## 5. The collar's `θ₀` and the three-term absorption

`Theorem1Master.collarSideB`'s route needs `θ₀` with `θ ≤ θ₀ → θ ≤ 1/4 ∧ θ² ≤ η/16`, and then the
purely numerical step in which the three pieces `θ²(log T)²`, `o((log T)²)` and `θ·T^{-1+2ε}`
are absorbed into `η(log T)²`. -/

/-- `θ₀ = min (1/4) (√(η/16))` does what the collar assembly needs of it. -/
theorem m2_collar_theta0 {η : ℝ} (hη : 0 < η) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → θ ≤ 1 / 4 ∧ 16 * θ ^ 2 ≤ η := by
  refine ⟨min (1 / 4) (Real.sqrt (η / 16)), lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith)),
    ?_⟩
  intro θ _ hθ
  have h1 : θ ≤ 1 / 4 := le_trans hθ (min_le_left _ _)
  have h2 : θ ≤ Real.sqrt (η / 16) := le_trans hθ (min_le_right _ _)
  refine ⟨h1, ?_⟩
  have h3 : θ ^ 2 ≤ η / 16 := by
    have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ η / 16)
    nlinarith [Real.sqrt_nonneg (η / 16), h2]
  linarith

/-- **The absorption step.**  If the three pieces are each at most a third of `η L²`, their sum is.
(Stated so that the `o(·)` and `θ·T^{-1+2ε}` terms enter through their own thresholds.) -/
theorem m2_collar_absorb {η L X Y Z : ℝ} (hX : 3 * X ≤ η * L ^ 2) (hY : 3 * Y ≤ η * L ^ 2)
    (hZ : 3 * Z ≤ η * L ^ 2) : X + Y + Z ≤ η * L ^ 2 := by
  linarith

end D4


namespace D4

/-! ## 6. The dyadic level `J` of `near_window_le` -/

/-- **The dyadic level.**  For `T ≥ 1` and `cutN T ≥ 1` there is `J` with
`2 cutN T ≤ 2^J ≤ 4 cutN T` — the `hJ1`/`hJ2` hypotheses of `NearWindow.near_window_le`, whose
proof needs the two-sided bound. -/
theorem m2_exists_dyadic {T : ℝ} (hN : 1 ≤ cutN T) :
    ∃ J : ℕ, 2 * cutN T ≤ (2 : ℝ) ^ J ∧ (2 : ℝ) ^ J ≤ 4 * cutN T := by
  have hx : (0 : ℝ) < 2 * cutN T := by linarith
  refine ⟨Nat.clog 2 ⌈2 * cutN T⌉₊, ?_, ?_⟩
  · have h1 : 2 * cutN T ≤ ((⌈2 * cutN T⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * cutN T⌉₊ : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈2 * cutN T⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈2 * cutN T⌉₊
    have h3 : ((2 ^ Nat.clog 2 ⌈2 * cutN T⌉₊ : ℕ) : ℝ) = (2 : ℝ) ^ Nat.clog 2 ⌈2 * cutN T⌉₊ := by
      push_cast
      ring
    linarith
  · by_contra hcon
    push_neg at hcon
    have h2n : 1 < ⌈2 * cutN T⌉₊ := by
      rw [Nat.lt_ceil]
      push_cast
      linarith
    have hJpos : 0 < Nat.clog 2 ⌈2 * cutN T⌉₊ :=
      Nat.clog_pos (by norm_num) h2n
    obtain ⟨J', hJ'⟩ : ∃ J', Nat.clog 2 ⌈2 * cutN T⌉₊ = J' + 1 :=
      ⟨Nat.clog 2 ⌈2 * cutN T⌉₊ - 1, by omega⟩
    have hpow : (2 : ℝ) ^ Nat.clog 2 ⌈2 * cutN T⌉₊ = 2 * (2 : ℝ) ^ J' := by
      rw [hJ', pow_succ]
      ring
    rw [hpow] at hcon
    have hlt : 2 * cutN T < (2 : ℝ) ^ J' := by linarith
    have hceil : ⌈2 * cutN T⌉₊ ≤ 2 ^ J' := by
      rw [Nat.ceil_le]
      have hcast : ((2 ^ J' : ℕ) : ℝ) = (2 : ℝ) ^ J' := by
        push_cast
        ring
      rw [hcast]
      exact le_of_lt hlt
    have hpred : 2 ^ J' < ⌈2 * cutN T⌉₊ := by
      have hlt' : J' < Nat.clog 2 ⌈2 * cutN T⌉₊ := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt'
    omega

/-- The third hypothesis of `near_window_le`, `(J : ℝ) + 1 ≤ 4 log T`, from `2^J ≤ 4 cutN T`. -/
theorem m2_dyadic_log_le {T : ℝ} (hT : 32 ≤ T) {J : ℕ} (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T) :
    (J : ℝ) + 1 ≤ 4 * Real.log T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT
  have hδ : delta T ≤ 1 := m2_delta_le_one hL1
  have hNle : cutN T ≤ T := by
    have h : cutN T = delta T * T := rfl
    nlinarith
  have h2 : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hlog : (J : ℝ) * Real.log 2 ≤ Real.log 4 + Real.log T := by
    have h := Real.log_le_log h2 (by linarith : (2:ℝ)^J ≤ 4 * T)
    rw [Real.log_pow, Real.log_mul (by norm_num) hT0.ne'] at h
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ Real.log T := by
    have h5 := m2_five_log_two_le_log hT
    linarith
  nlinarith

end D4

/-! ## Axiom audit -/

#print axioms D4.m2_sCut_side_conditions
#print axioms D4.m2_collar_theta0
#print axioms D4.m2_collar_absorb
#print axioms D4.m2_log_le_mul_delta
#print axioms D4.m2_exists_dyadic
#print axioms D4.m2_dyadic_log_le
