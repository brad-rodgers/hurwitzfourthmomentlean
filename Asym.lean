import Lemma7Tool
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The asymptotic bookkeeping for Proposition 9

`log δ_T = −¼ log log T` and `log (δ_T T) = log T − ¼ log log T`, so
`(log T)² − (log (δ_T T))² = ½ log T · log log T − (1/16)(log log T)² = o((log T)²)`.
Also `(log T)^a = o((log T)^b)` for `a < b`.
-/

namespace D4

/-- `log δ_T = −(1/4) log log T`. -/
theorem log_delta {T : ℝ} (hT : 1 < Real.log T) :
    Real.log (delta T) = -(1 / 4) * Real.log (Real.log T) := by
  unfold delta
  rw [Real.log_rpow (by linarith)]

/-- `log N = log T − (1/4) log log T` for `N = δ_T T`. -/
theorem log_cutN {T : ℝ} (hT : 0 < T) (hl : 1 < Real.log T) :
    Real.log (cutN T) = Real.log T - (1 / 4) * Real.log (Real.log T) := by
  unfold cutN
  have hgt : (1 : ℝ) < T := by
    have := Real.log_le_self (le_of_lt hT)
    linarith
  have hd : 0 < delta T := delta_pos hgt
  rw [Real.log_mul (ne_of_gt hd) (ne_of_gt hT), log_delta hl]
  ring

/-- **`log log T / log T → 0`.** -/
theorem tendsto_log_log_div : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T)
    atTop (nhds 0) := by
  have h : Tendsto (fun u : ℝ => Real.log u / u) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp Real.tendsto_log_atTop

/-- **`(log T)^a = o((log T)^b)` for `a < b`.** -/
theorem eventually_log_rpow_le {a b : ℝ} (h : a < b) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ a ≤ (Real.log T) ^ b := by
  have hpos : 0 < b - a := by linarith
  have htend : Tendsto (fun u : ℝ => u ^ (b - a)) atTop atTop := tendsto_rpow_atTop hpos
  have hcomp : Tendsto (fun T : ℝ => (Real.log T) ^ (b - a)) atTop atTop :=
    htend.comp Real.tendsto_log_atTop
  filter_upwards [hcomp.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with T h1 h2
  have hlog : 0 < Real.log T := Real.log_pos h2
  have hsplit : (Real.log T) ^ b = (Real.log T) ^ a * (Real.log T) ^ (b - a) := by
    rw [← Real.rpow_add hlog]; ring_nf
  rw [hsplit]
  have ha : 0 ≤ (Real.log T) ^ a := Real.rpow_nonneg (le_of_lt hlog) a
  calc (Real.log T) ^ a = (Real.log T) ^ a * 1 := (mul_one _).symm
    _ ≤ (Real.log T) ^ a * (Real.log T) ^ (b - a) :=
        mul_le_mul_of_nonneg_left h1 ha

set_option maxHeartbeats 1600000 in
/-- **(log T)^a → 0 for `a < 0`.** -/
theorem eventually_log_rpow_le_const {a : ℝ} (ha : a < 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ a ≤ c := by
  have htend : Tendsto (fun u : ℝ => u ^ a) atTop (nhds (0 : ℝ)) := by
    simpa using tendsto_rpow_neg_atTop (y := -a) (by linarith : (0:ℝ) < -a)
  have hcomp : Tendsto (fun T : ℝ => (Real.log T) ^ a) atTop (nhds (0 : ℝ)) :=
    htend.comp Real.tendsto_log_atTop
  exact (hcomp.eventually_lt_const hc).mono fun _ h => le_of_lt h

/-- **`c(1 + log T) ≤ e (log T)²` eventually.** -/
theorem eventually_const_mul_one_add_log_le {c e : ℝ} (hc : 0 ≤ c) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, c * (1 + Real.log T) ≤ e * (Real.log T) ^ 2 := by
  filter_upwards [eventually_ge_atTop (Real.exp (max 1 (2 * c / e + 1)))] with T hT
  have hlog : max 1 (2 * c / e + 1) ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos _) hT
    rwa [Real.log_exp] at h
  have h1 : (1 : ℝ) ≤ Real.log T := le_trans (le_max_left _ _) hlog
  have h2 : 2 * c / e ≤ Real.log T := by
    have h3 : 2 * c / e + 1 ≤ Real.log T := le_trans (le_max_right _ _) hlog
    linarith
  have hL : (0 : ℝ) < Real.log T := by linarith
  have h2' : 2 * c ≤ e * Real.log T := by
    rw [div_le_iff₀ he] at h2; linarith
  nlinarith [sq_nonneg (Real.log T)]

end D4
