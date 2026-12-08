import P11Asm
import FarAbel
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false

namespace D4

/-! ## 1. `P11Asm.farMass` in terms of the kernel `FarAbel.farK` -/

/-- `|x|^(-3:ℤ) = 1/|x|³` for `x ≠ 0`. -/
lemma abs_zpow_neg_three {x : ℝ} (hx : x ≠ 0) : |x| ^ (-3 : ℤ) = 1 / |x| ^ 3 := by
  have h : (0:ℝ) < |x| := abs_pos.mpr hx
  rw [zpow_neg, show ((3:ℤ)) = ((3:ℕ):ℤ) from rfl, zpow_natCast, one_div]

/-- **`farMass` is the `farK`-weighted sum.** -/
theorem farMass_eq_farK {ι : Type*} (S : Finset ι) (w lam : ι → ℝ) {T s : ℝ} (hs : 0 ≤ s) :
    farMass S w lam T s = ∑ p ∈ S, w p * farK T s (lam p) := by
  unfold farMass farK
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : s < |T * lam p|
  · rw [if_pos h, if_pos h]
    congr 1
    exact abs_zpow_neg_three (by intro h0; rw [h0, abs_zero] at h; linarith)
  · rw [if_neg h, if_neg h, mul_zero]

end D4

namespace D4

/-! ## 2. The far window over the two boxes, in the `s⁻³` form -/

theorem far_window_pair {α T s : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hT : 3 ≤ T)
    (hs : 1 ≤ s) (hsT : s ≤ T) (hs3 : s ^ 3 ≤ 2 * T ^ 2)
    (hN1 : 1 ≤ cutN T) (hNT : cutN T ≤ T) (hNX : cutN T ≤ cutX T) :
    ∑ p ∈ (pairBox α (cutN T)).filter (fun p => nu α p < 2 * cutN T),
      ∑ q ∈ (pairBox α (cutX T)).filter (fun q => nu α q < 2 * cutX T),
        (nu α p) ^ (-(1/2:ℝ)) * (nu α q) ^ (-(1/2:ℝ)) *
          farK T s (Real.log (nu α q) - Real.log (nu α p))
      ≤ 4000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3 := by
  classical
  have hT0 : (0:ℝ) < T := by linarith
  have hlogT : (0:ℝ) ≤ Real.log T := Real.log_nonneg (by linarith)
  have hN0 : (0:ℝ) < cutN T := by linarith
  have hX20 : cutX T = 10 * T ^ 2 := rfl
  have hsp : (0:ℝ) < s ^ 3 := by positivity
  set P' : Finset (ℕ × ℕ) := (pairBox α (cutN T)).filter (fun p => nu α p < 2 * cutN T) with hP
  set Q' : Finset (ℕ × ℕ) := (pairBox α (cutX T)).filter (fun q => nu α q < 2 * cutX T) with hQ'
  have hPmem : ∀ p, p ∈ P' ↔ p ∈ pairBox α (cutN T) ∧ nu α p < 2 * cutN T := by
    intro p; simp only [hP, Finset.mem_filter]
  have hQmem : ∀ q, q ∈ Q' ↔ q ∈ pairBox α (cutX T) ∧ nu α q < 2 * cutX T := by
    intro q; simp only [hQ', Finset.mem_filter]
  have hmassP : ∑ p ∈ P', (nu α p) ^ (-(1/2:ℝ))
      ≤ 128 * α⁻¹ * Real.sqrt (2 * cutN T) * (1 + Real.log (2 * cutN T)) :=
    mass_le hα hα1 (by linarith) P' (fun p hp => by
      have := (hPmem p).mp hp; linarith [this.2])
  -- log bounds
  have hlogN : 1 + Real.log (2 * cutN T) ≤ 3 * (1 + Real.log T) := by
    have h1 : (0:ℝ) < 2 * cutN T := by linarith
    have h2 : 2 * cutN T ≤ 2 * T := by linarith
    have h3 : Real.log (2 * cutN T) ≤ Real.log (2 * T) := Real.log_le_log h1 h2
    have h4 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (ne_of_gt hT0)
    have h5 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    linarith
  -- cardinality of `P'`
  have hcardb : ((P'.card : ℕ) : ℝ) ≤ 768 * α⁻¹ * cutN T * (1 + Real.log T) := by
    have hstep1 : ((P'.card : ℕ) : ℝ) ≤ Real.sqrt (2 * cutN T) * ∑ p ∈ P', (nu α p) ^ (-(1/2:ℝ)) := by
      have h1 : ∀ p ∈ P', (1:ℝ) ≤ Real.sqrt (2 * cutN T) * (nu α p) ^ (-(1/2:ℝ)) := by
        intro p hp
        have hpnu : nu α p < 2 * cutN T := ((hPmem p).mp hp).2
        have hpn : (0:ℝ) < nu α p := nu_pos hα p
        rw [nu_rpow_neg_half α hα p, one_div, ← div_eq_mul_inv,
          le_div_iff₀ (Real.sqrt_pos.mpr hpn), one_mul]
        exact Real.sqrt_le_sqrt (le_of_lt hpnu)
      calc ((P'.card : ℕ) : ℝ) = ∑ p ∈ P', (1:ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P', Real.sqrt (2 * cutN T) * (nu α p) ^ (-(1/2:ℝ)) := Finset.sum_le_sum h1
        _ = Real.sqrt (2 * cutN T) * ∑ p ∈ P', (nu α p) ^ (-(1/2:ℝ)) := by
            rw [Finset.mul_sum]
    calc ((P'.card : ℕ) : ℝ) ≤ Real.sqrt (2 * cutN T) * ∑ p ∈ P', (nu α p) ^ (-(1/2:ℝ)) := hstep1
      _ ≤ Real.sqrt (2 * cutN T) * (128 * α⁻¹ * Real.sqrt (2 * cutN T) * (1 + Real.log (2 * cutN T))) :=
          mul_le_mul_of_nonneg_left hmassP (Real.sqrt_nonneg _)
      _ = 128 * α⁻¹ * (Real.sqrt (2 * cutN T) * Real.sqrt (2 * cutN T)) * (1 + Real.log (2 * cutN T)) := by ring
      _ = 128 * α⁻¹ * (2 * cutN T) * (1 + Real.log (2 * cutN T)) := by
          rw [Real.mul_self_sqrt (by linarith)]
      _ ≤ 128 * α⁻¹ * (2 * cutN T) * (3 * (1 + Real.log T)) := by
          apply mul_le_mul_of_nonneg_left hlogN (by positivity)
      _ = 768 * α⁻¹ * cutN T * (1 + Real.log T) := by ring
  -- per-`p`
  have hper : ∀ p ∈ P', ∑ q ∈ Q', (nu α q) ^ (-(1/2:ℝ)) *
        farK T s (Real.log (nu α q) - Real.log (nu α p))
      ≤ 40000 * α⁻¹ * (Real.sqrt (2 * nu α p + 1) * (1 + Real.log (2 * nu α p + 1)) / s ^ 3
          + Real.sqrt (2 * cutX T) * (1 + Real.log (2 * cutX T)) / T ^ 3) := by
    intro p hp
    have hpnu : nu α p < 2 * cutN T := ((hPmem p).mp hp).2
    have hNle : cutN T ≤ 10 * T ^ 2 := by rw [← hX20]; exact hNX
    exact farK_inner_le hα hα1 (nu_pos hα p) hT0 hs hsT
      (by nlinarith) (by nlinarith)
      Q' (fun q hq => by have := (hQmem q).mp hq; linarith [this.2])
  set Bq : ℝ := Real.sqrt (2 * cutX T) * (1 + Real.log (2 * cutX T)) / T ^ 3 with hBq
  -- step 1: the double sum, with the two `p`-terms separated
  have hstep : ∑ p ∈ P', ∑ q ∈ Q', (nu α p) ^ (-(1/2:ℝ)) * ((nu α q) ^ (-(1/2:ℝ)) *
        farK T s (Real.log (nu α q) - Real.log (nu α p)))
      ≤ ∑ p ∈ P', (40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
            (1 + Real.log (2 * nu α p + 1))) / s ^ 3))
        + ∑ p ∈ P', (40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq)) := by
    have h1 : ∀ p ∈ P', ∑ q ∈ Q', (nu α p) ^ (-(1/2:ℝ)) * ((nu α q) ^ (-(1/2:ℝ)) *
        farK T s (Real.log (nu α q) - Real.log (nu α p)))
        ≤ 40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
            (1 + Real.log (2 * nu α p + 1))) / s ^ 3)
          + 40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq) := by
      intro p hp
      have h2 : ∑ q ∈ Q', (nu α p) ^ (-(1/2:ℝ)) * ((nu α q) ^ (-(1/2:ℝ)) *
          farK T s (Real.log (nu α q) - Real.log (nu α p)))
          = (nu α p) ^ (-(1/2:ℝ)) * ∑ q ∈ Q', ((nu α q) ^ (-(1/2:ℝ)) *
              farK T s (Real.log (nu α q) - Real.log (nu α p))) := by
        rw [Finset.mul_sum]
      rw [h2]
      have h3 := mul_le_mul_of_nonneg_left (hper p hp)
        (Real.rpow_nonneg (le_of_lt (nu_pos hα p)) (-(1/2:ℝ)))
      have h4 : (nu α p) ^ (-(1/2:ℝ)) * (40000 * α⁻¹ * (Real.sqrt (2 * nu α p + 1) *
            (1 + Real.log (2 * nu α p + 1)) / s ^ 3
          + Real.sqrt (2 * cutX T) * (1 + Real.log (2 * cutX T)) / T ^ 3))
          = 40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
            (1 + Real.log (2 * nu α p + 1))) / s ^ 3)
            + 40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq) := by
        rw [hBq]; ring
      linarith [h3, h4]
    calc ∑ p ∈ P', ∑ q ∈ Q', (nu α p) ^ (-(1/2:ℝ)) * ((nu α q) ^ (-(1/2:ℝ)) *
          farK T s (Real.log (nu α q) - Real.log (nu α p)))
        ≤ ∑ p ∈ P', (40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
            (1 + Real.log (2 * nu α p + 1))) / s ^ 3)
          + 40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq)) := Finset.sum_le_sum h1
      _ = ∑ p ∈ P', (40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
            (1 + Real.log (2 * nu α p + 1))) / s ^ 3))
          + ∑ p ∈ P', (40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq)) := Finset.sum_add_distrib
  -- ## the two pieces
  have hpieceA : ∑ p ∈ P', (40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
        (1 + Real.log (2 * nu α p + 1))) / s ^ 3))
      ≤ 1000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3 := by
    have h1 : ∀ p ∈ P', (40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
          (1 + Real.log (2 * nu α p + 1))) / s ^ 3))
        ≤ 40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹) := by
      intro p hp
      have hpnu : nu α p < 2 * cutN T := ((hPmem p).mp hp).2
      have hw : (nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) ≤ 3 * α⁻¹ := by
        have h := nu_weight_mul_sqrt_le hα hα1 p
        rwa [div_eq_mul_inv] at h
      have hw0 : (0:ℝ) ≤ (nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt (nu_pos hα p)) _) (Real.sqrt_nonneg _)
      have hl : 1 + Real.log (2 * nu α p + 1) ≤ 5 * (1 + Real.log T) := by
        have h3 : (0:ℝ) < 2 * nu α p + 1 := by linarith [nu_pos hα p]
        have h4 : 2 * nu α p + 1 < 4 * cutN T + 1 := by linarith
        have h5 : 4 * cutN T + 1 ≤ 8 * cutN T := by linarith
        have h6 : Real.log (2 * nu α p + 1) ≤ Real.log (8 * cutN T) :=
          Real.log_le_log h3 (le_trans (le_of_lt h4) h5)
        have h7 : Real.log (8 * cutN T) = Real.log 8 + Real.log (cutN T) :=
          Real.log_mul (by norm_num) (ne_of_gt hN0)
        have h8 : Real.log (cutN T) ≤ Real.log T := Real.log_le_log hN0 hNT
        have h9 : Real.log 8 ≤ 3 := by
          rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
          have h10 : Real.log 2 ≤ 1 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
          push_cast; linarith
        linarith
      have hl0 : (0:ℝ) ≤ 1 + Real.log (2 * nu α p + 1) := by
        linarith [Real.log_nonneg (by linarith [nu_pos hα p] : (1:ℝ) ≤ 2 * nu α p + 1)]
      have hprod : (nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) * (1 + Real.log (2 * nu α p + 1))
          ≤ (3 * α⁻¹) * (5 * (1 + Real.log T)) :=
            mul_le_mul hw hl hl0 (mul_nonneg (by positivity) (by linarith))
      have hprod0 : (0:ℝ) ≤ (nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) * (1 + Real.log (2 * nu α p + 1)) :=
        mul_nonneg hw0 hl0
      have hspi : (0:ℝ) < (s ^ 3)⁻¹ := by positivity
      calc 40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
            (1 + Real.log (2 * nu α p + 1))) / s ^ 3)
          = 40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
              (1 + Real.log (2 * nu α p + 1))) * (s ^ 3)⁻¹) := by rw [div_eq_mul_inv]
        _ ≤ 40000 * α⁻¹ * (((3 * α⁻¹) * (5 * (1 + Real.log T))) * (s ^ 3)⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hprod (le_of_lt hspi)
        _ = 40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹) := by ring
    have hsum_const : ∑ p ∈ P', (40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹))
        = ((P'.card : ℕ) : ℝ) * (40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hkeyA : (768 * α⁻¹ * cutN T * (1 + Real.log T)) *
        (40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹))
        ≤ 1000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ := by
      have he : (768 * α⁻¹ * cutN T * (1 + Real.log T)) *
          (40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹))
          = (768 * 40000 * 15) * (α⁻¹ * α⁻¹ * α⁻¹) * (cutN T * ((1 + Real.log T) * (1 + Real.log T)) * (s ^ 3)⁻¹) := by
        ring
      rw [he]
      have hR : (α⁻¹ * α⁻¹ * α⁻¹ : ℝ) = (α^3)⁻¹ := by field_simp
      rw [hR]
      have hc : (768 * 40000 * 15 : ℝ) ≤ 1000000000 := by norm_num
      have hpos : (0:ℝ) ≤ (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T)) * (s ^ 3)⁻¹) := by
        positivity
      calc (768 * 40000 * 15 : ℝ) * (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T)) * (s ^ 3)⁻¹)
          = (768 * 40000 * 15 : ℝ) * ((α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T)) * (s ^ 3)⁻¹)) := by ring
        _ ≤ 1000000000 * ((α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T)) * (s ^ 3)⁻¹)) :=
            mul_le_mul_of_nonneg_right hc hpos
        _ = 1000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ := by ring
    calc ∑ p ∈ P', (40000 * α⁻¹ * (((nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) *
          (1 + Real.log (2 * nu α p + 1))) / s ^ 3))
        ≤ ∑ p ∈ P', (40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹)) := Finset.sum_le_sum h1
      _ = ((P'.card : ℕ) : ℝ) * (40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹)) := hsum_const
      _ ≤ (768 * α⁻¹ * cutN T * (1 + Real.log T)) *
            (40000 * α⁻¹ * ((3 * α⁻¹) * (5 * (1 + Real.log T)) * (s ^ 3)⁻¹)) := by
          apply mul_le_mul_of_nonneg_right hcardb (by positivity)
      _ ≤ 1000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ := hkeyA
      _ = 1000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3 := by
          rw [div_eq_mul_inv]
  have hBqle : Bq ≤ 40 * (1 + Real.log T) * (T ^ 2)⁻¹ := by
    rw [hBq, div_eq_mul_inv]
    have h2 : 2 * cutX T = 20 * T ^ 2 := by rw [hX20]; ring
    have hsX : Real.sqrt (2 * cutX T) ≤ 5 * T := by
      rw [h2]
      have h3 : Real.sqrt (20 * T ^ 2) = Real.sqrt 20 * T := by
        rw [show (20:ℝ) * T ^ 2 = (20 * T) * T by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by norm_num)]
        have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (le_of_lt hT0)
        nlinarith [Real.sqrt_nonneg 20, Real.sqrt_nonneg T]
      rw [h3]
      have h4 : Real.sqrt 20 ≤ 5 := by
        have h5 : Real.sqrt 20 * Real.sqrt 20 = 20 := Real.mul_self_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 20]
      nlinarith [Real.sqrt_nonneg 20]
    have hlX : 1 + Real.log (2 * cutX T) ≤ 8 * (1 + Real.log T) := by
      rw [h2]
      have h3 : Real.log (20 * T ^ 2) = Real.log 20 + 2 * Real.log T := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      have h4 : Real.log 20 ≤ 8 := by
        rw [show (20:ℝ) = 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        have h5 : Real.log 4 ≤ 2 := by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          have h10 : Real.log 2 ≤ 1 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
          push_cast; linarith
        have h6 : Real.log 5 ≤ 4 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5); linarith
        linarith
      have hlogT1 : (1:ℝ) ≤ Real.log T := by
        have h1 : Real.exp 1 ≤ (3:ℝ) := le_of_lt Real.exp_one_lt_three
        have hh2 : Real.log (Real.exp 1) ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (le_trans h1 hT)
        rwa [Real.log_exp] at hh2
      linarith
    have hlX0 : (0:ℝ) ≤ 1 + Real.log (2 * cutX T) := by
      have h1 : (1:ℝ) ≤ 2 * cutX T := by linarith
      linarith [Real.log_nonneg h1]
    have key : Real.sqrt (2 * cutX T) * (1 + Real.log (2 * cutX T)) * (T ^ 3)⁻¹
        = (Real.sqrt (2 * cutX T) * (1 + Real.log (2 * cutX T))) * (T ^ 2)⁻¹ * T⁻¹ := by
      rw [show (T:ℝ) ^ 3 = T ^ 2 * T by ring, mul_inv]
      ring
    rw [key]
    have step : (Real.sqrt (2 * cutX T) * (1 + Real.log (2 * cutX T))) * (T ^ 2)⁻¹ * T⁻¹
        ≤ (5 * T * (8 * (1 + Real.log T))) * (T ^ 2)⁻¹ * T⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hsX hlX hlX0 (by linarith)
    refine step.trans (le_of_eq ?_)
    have fin : (5 * T * (8 * (1 + Real.log T))) * (T ^ 2)⁻¹ * T⁻¹
        = 40 * (1 + Real.log T) * (T ^ 2)⁻¹ := by
      field_simp
      ring
    exact fin
  have hpieceB : ∑ p ∈ P', (40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq))
      ≤ 3000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3 := by
    have hBq0 : (0:ℝ) ≤ Bq := by
      rw [hBq]
      have h1 : (1:ℝ) ≤ 2 * cutX T := by linarith
      have h2 : (0:ℝ) ≤ 1 + Real.log (2 * cutX T) := by linarith [Real.log_nonneg h1]
      positivity
    have h1 : ∀ p ∈ P', (40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq))
        ≤ 40000 * α⁻¹ * (α⁻¹ * Bq) := by
      intro p hp
      have hpn : (0:ℝ) < nu α p := nu_pos hα p
      have hαs : α * α ≤ nu α p := alpha_sq_le_nu (le_of_lt hα) p
      have hw : (nu α p) ^ (-(1/2:ℝ)) ≤ α⁻¹ := by
        rw [nu_rpow_neg_half α hα p, one_div, inv_le_inv₀ (Real.sqrt_pos.mpr hpn) hα]
        have hsqα : Real.sqrt (α ^ 2) = α := Real.sqrt_sq (le_of_lt hα)
        have h2 : Real.sqrt (α * α) ≤ Real.sqrt (nu α p) := Real.sqrt_le_sqrt hαs
        rwa [show α * α = α ^ 2 by ring, hsqα] at h2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hBq0) (by positivity)
    have hsum_const : ∑ p ∈ P', (40000 * α⁻¹ * (α⁻¹ * Bq))
        = ((P'.card : ℕ) : ℝ) * (40000 * α⁻¹ * (α⁻¹ * Bq)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hkeyB : (768 * α⁻¹ * cutN T * (1 + Real.log T)) * (40000 * α⁻¹ * (α⁻¹ * (40 * (1 + Real.log T) * (T ^ 2)⁻¹)))
        ≤ 3000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ := by
      have h2 : s ^ 3 ≤ 2 * T ^ 2 := hs3
      have hT2 : (0:ℝ) < T ^ 2 := by positivity
      have hinv : (T ^ 2)⁻¹ ≤ 2 * (s ^ 3)⁻¹ := by
        have h1 : (1:ℝ) ≤ 2 * T ^ 2 * (s ^ 3)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hsp]
          linarith
        calc (T ^ 2)⁻¹ = 1 * (T ^ 2)⁻¹ := (one_mul _).symm
          _ ≤ (2 * T ^ 2 * (s ^ 3)⁻¹) * (T ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * (s ^ 3)⁻¹ := by
              field_simp
      have he : (768 * α⁻¹ * cutN T * (1 + Real.log T)) * (40000 * α⁻¹ * (α⁻¹ * (40 * (1 + Real.log T) * (T ^ 2)⁻¹)))
          = (768 * 40000 * 40) * (α⁻¹ * α⁻¹ * α⁻¹) * (cutN T * ((1 + Real.log T) * (1 + Real.log T)) * (T ^ 2)⁻¹) := by
        ring
      rw [he]
      have hR : (α⁻¹ * α⁻¹ * α⁻¹ : ℝ) = (α^3)⁻¹ := by field_simp
      rw [hR]
      have hbase : (0:ℝ) ≤ (768 * 40000 * 40) * (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T))) := by
        positivity
      have hstep : (768 * 40000 * 40) * (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T))) * (T ^ 2)⁻¹
          ≤ (768 * 40000 * 40) * (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T))) * (2 * (s ^ 3)⁻¹) := by
        apply mul_le_mul_of_nonneg_left hinv hbase
      have hfin : (768 * 40000 * 40 : ℝ) * 2 ≤ 3000000000 := by norm_num
      calc (768 * 40000 * 40 : ℝ) * (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T)) * (T ^ 2)⁻¹)
          = (768 * 40000 * 40) * (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T))) * (T ^ 2)⁻¹ := by ring
        _ ≤ (768 * 40000 * 40) * (α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T))) * (2 * (s ^ 3)⁻¹) := hstep
        _ = ((768 * 40000 * 40) * 2) * ((α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T))) * (s ^ 3)⁻¹) := by ring
        _ ≤ 3000000000 * ((α^3)⁻¹ * (cutN T * ((1 + Real.log T) * (1 + Real.log T))) * (s ^ 3)⁻¹) := by
            apply mul_le_mul_of_nonneg_right hfin (by positivity)
        _ = 3000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ := by ring
    calc ∑ p ∈ P', (40000 * α⁻¹ * ((nu α p) ^ (-(1/2:ℝ)) * Bq))
        ≤ ∑ p ∈ P', (40000 * α⁻¹ * (α⁻¹ * Bq)) := Finset.sum_le_sum h1
      _ = ((P'.card : ℕ) : ℝ) * (40000 * α⁻¹ * (α⁻¹ * Bq)) := hsum_const
      _ ≤ ((P'.card : ℕ) : ℝ) * (40000 * α⁻¹ * (α⁻¹ * (40 * (1 + Real.log T) * (T ^ 2)⁻¹))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hBqle (by positivity)
      _ ≤ (768 * α⁻¹ * cutN T * (1 + Real.log T)) *
            (40000 * α⁻¹ * (α⁻¹ * (40 * (1 + Real.log T) * (T ^ 2)⁻¹))) := by
          apply mul_le_mul_of_nonneg_right hcardb (by positivity)
      _ ≤ 3000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ := hkeyB
      _ = 3000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3 := by
          rw [div_eq_mul_inv]
  have htot : 1000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3
      + 3000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3
      = 4000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3 := by ring
  have hassoc : ∑ p ∈ P', ∑ q ∈ Q', (nu α p) ^ (-(1/2:ℝ)) * (nu α q) ^ (-(1/2:ℝ)) *
        farK T s (Real.log (nu α q) - Real.log (nu α p))
      = ∑ p ∈ P', ∑ q ∈ Q', (nu α p) ^ (-(1/2:ℝ)) * ((nu α q) ^ (-(1/2:ℝ)) *
        farK T s (Real.log (nu α q) - Real.log (nu α p))) := by
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hassoc]
  refine le_trans hstep ?_
  refine le_trans (add_le_add hpieceA hpieceB) ?_
  exact le_of_eq htot


/-! ## 3. The far window in the shape `P11Asm.window_split` consumes

The predicate is `P11Asm.farMass` (`def farMass (S : Finset ι) (w lam : ι → ℝ) (T s : ℝ) :=
∑ p ∈ S, if s < |T * lam p| then w p * |T * lam p| ^ (-3 : ℤ) else 0`), instantiated at
`ι = (ℕ × ℕ) × (ℕ × ℕ)`, `S = P' ×ˢ Q'` (the two cut-off boxes restricted to the support of the
weights), `w (p,q) = ν_p^{-1/2} ν_q^{-1/2} / T` (the `/T` is the `(1/T)` of `|IC|/T`) and
`lam (p,q) = log ν_q − log ν_p`.  This is the `hF` input of `P11Asm.window_split`
(`farMass … ≤ B * (s^2)⁻¹ + η₀`). -/
theorem far_window_farMass {α T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hT : 3 ≤ T)
    (hN1 : 1 ≤ cutN T) (hNT : cutN T ≤ T) (hNX : cutN T ≤ cutX T) :
    ∀ s, 1 ≤ s → s ^ 3 ≤ 2 * T ^ 2 →
      farMass ((pairBox α (cutN T)).filter (fun p => nu α p < 2 * cutN T) ×ˢ
          (pairBox α (cutX T)).filter (fun q => nu α q < 2 * cutX T))
        (fun z => (nu α z.1) ^ (-(1/2:ℝ)) * (nu α z.2) ^ (-(1/2:ℝ)) / T)
        (fun z => Real.log (nu α z.2) - Real.log (nu α z.1)) T s
      ≤ 200000000000 * (α^3)⁻¹ * delta T * (Real.log T) ^ 2 * (s ^ 2)⁻¹ + 1 := by
  intro s hs1 hs3
  have hT0 : (0:ℝ) < T := by linarith
  have hs0 : (0:ℝ) ≤ s := by linarith
  have hlogT1 : (1:ℝ) ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ (3:ℝ) := le_of_lt Real.exp_one_lt_three
    have hh2 : Real.log (Real.exp 1) ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (le_trans h1 hT)
    rwa [Real.log_exp] at hh2
  have hδ0 : (0:ℝ) < delta T := by
    rw [delta]
    exact Real.rpow_pos_of_pos (by linarith) _
  -- `s³ ≤ 2T²` with `T ≥ 3` forces `s ≤ T`
  have hsT : s ≤ T := by
    by_contra h
    push_neg at h
    have h1 : T ^ 3 < s ^ 3 := by
      have h3 : (0:ℝ) < T := hT0
      nlinarith [h, hT0, sq_nonneg (s - T)]
    have h2 : (0:ℝ) < T ^ 2 := by positivity
    nlinarith
  rw [farMass_eq_farK _ _ _ hs0, Finset.sum_product]
  have hfac : ∑ p ∈ (pairBox α (cutN T)).filter (fun p => nu α p < 2 * cutN T),
        ∑ q ∈ (pairBox α (cutX T)).filter (fun q => nu α q < 2 * cutX T),
          ((nu α p) ^ (-(1/2:ℝ)) * (nu α q) ^ (-(1/2:ℝ)) / T) *
            farK T s (Real.log (nu α q) - Real.log (nu α p))
      = T⁻¹ * ∑ p ∈ (pairBox α (cutN T)).filter (fun p => nu α p < 2 * cutN T),
          ∑ q ∈ (pairBox α (cutX T)).filter (fun q => nu α q < 2 * cutX T),
            (nu α p) ^ (-(1/2:ℝ)) * (nu α q) ^ (-(1/2:ℝ)) *
              farK T s (Real.log (nu α q) - Real.log (nu α p)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [div_eq_mul_inv]
    ring
  rw [hfac]
  have hmain := far_window_pair hα (le_of_lt hα1) hT hs1 hsT hs3 hN1 hNT hNX
  refine le_trans (mul_le_mul_of_nonneg_left hmain (by positivity)) ?_
  have hstep : T⁻¹ * (4000000000 * (α^3)⁻¹ * cutN T * (1 + Real.log T) ^ 2 / s ^ 3)
      = 4000000000 * (α^3)⁻¹ * delta T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ := by
    rw [show cutN T = delta T * T from rfl]
    field_simp
  rw [hstep]
  have h4 : (1 + Real.log T) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by nlinarith
  have h5 : (s ^ 3)⁻¹ ≤ (s ^ 2)⁻¹ := by
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h6 : (0:ℝ) ≤ 4 * (Real.log T) ^ 2 := by positivity
  have key : (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹ ≤ 4 * (Real.log T) ^ 2 * (s ^ 2)⁻¹ :=
    mul_le_mul h4 h5 (by positivity) h6
  have h7 : (0:ℝ) ≤ (α^3)⁻¹ * delta T := by positivity
  have h8 : (0:ℝ) ≤ 4 * (Real.log T) ^ 2 * (s ^ 2)⁻¹ := by positivity
  have h9 : 4000000000 * (α^3)⁻¹ * delta T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹
      ≤ 4000000000 * (α^3)⁻¹ * delta T * (4 * (Real.log T) ^ 2 * (s ^ 2)⁻¹) := by
    have hc : (0:ℝ) ≤ 4000000000 * (α^3)⁻¹ * delta T := by positivity
    have hkey2 := mul_le_mul_of_nonneg_left key hc
    calc 4000000000 * (α^3)⁻¹ * delta T * (1 + Real.log T) ^ 2 * (s ^ 3)⁻¹
        = (4000000000 * (α^3)⁻¹ * delta T) * ((1 + Real.log T) ^ 2 * (s ^ 3)⁻¹) := by ring
      _ ≤ (4000000000 * (α^3)⁻¹ * delta T) * (4 * (Real.log T) ^ 2 * (s ^ 2)⁻¹) := hkey2
      _ = 4000000000 * (α^3)⁻¹ * delta T * (4 * (Real.log T) ^ 2 * (s ^ 2)⁻¹) := by ring
  have h10 : 4000000000 * (α^3)⁻¹ * delta T * (4 * (Real.log T) ^ 2 * (s ^ 2)⁻¹)
      = 16000000000 * (α^3)⁻¹ * delta T * (Real.log T) ^ 2 * (s ^ 2)⁻¹ := by ring
  have h11 : (0:ℝ) ≤ (α^3)⁻¹ * delta T * (Real.log T) ^ 2 * (s ^ 2)⁻¹ := by positivity
  nlinarith

end D4
