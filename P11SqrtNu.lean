import P11SqrtSum

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

lemma rpow_neg_half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx _

/-- **`∑_{ν_p ≤ Y} ν_p^{-1/2}`**, the weighted hyperbola sum. -/
theorem sum_inv_sqrt_nu_le {α X Y : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hY : 0 < Y) :
    ∑ p ∈ (pairBox α X).filter (fun p : ℕ × ℕ => nu α p ≤ Y), (nu α p) ^ (-(1 / 2 : ℝ))
      ≤ 4 * (1 / α + 4 * Real.log ((⌊Y / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (Y / α) + 1) := by
  classical
  set A := ⌊Y / α⌋₊ with hA
  have hApos : 0 < Y / α := by positivity
  have hAle : (A : ℝ) ≤ Y / α := Nat.floor_le (le_of_lt hApos)
  have hYα : Y ≤ Y / α := by
    rw [le_div_iff₀ hα]; nlinarith [hY]
  set B := Finset.range (A + 1) ×ˢ Finset.range (A + 1) with hB
  have hsub : (pairBox α X).filter (fun p : ℕ × ℕ => nu α p ≤ Y) ⊆ B.filter (fun p => nu α p ≤ Y) := by
    intro p hp
    obtain ⟨-, hpY⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := coord_le_of_nu_le hα hpY
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩, hpY⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => rpow_neg_half_nonneg (le_of_lt (nu_pos hα x)))) ?_
  -- fibre decomposition over the first coordinate
  have hdecomp : ∑ p ∈ B.filter (fun p : ℕ × ℕ => nu α p ≤ Y), (nu α p) ^ (-(1 / 2 : ℝ))
      = ∑ a ∈ Finset.range (A + 1),
          ∑ b ∈ Finset.range (A + 1),
            (if nu α (a, b) ≤ Y then (nu α (a, b)) ^ (-(1 / 2 : ℝ)) else 0) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hdecomp]
  -- bound each `a`-fibre
  have hfib : ∀ a ∈ Finset.range (A + 1),
      ∑ b ∈ Finset.range (A + 1), (if nu α (a, b) ≤ Y then (nu α (a, b)) ^ (-(1 / 2 : ℝ)) else 0)
        ≤ ((a : ℝ) + α) ^ (-(1 / 2 : ℝ)) * (α ^ (-(1 / 2 : ℝ)) + 2 * Real.sqrt (Y / ((a : ℝ) + α))) := by
    intro a _
    have hapos : 0 < (a : ℝ) + α := by positivity
    have hfac : ∀ b ∈ Finset.range (A + 1),
        (if nu α (a, b) ≤ Y then (nu α (a, b)) ^ (-(1 / 2 : ℝ)) else 0)
          = ((a : ℝ) + α) ^ (-(1 / 2 : ℝ)) *
              (if ((b : ℝ) + α) ≤ Y / ((a : ℝ) + α) then ((b : ℝ) + α) ^ (-(1 / 2 : ℝ)) else 0) := by
      intro b _
      by_cases hb : ((b : ℝ) + α) ≤ Y / ((a : ℝ) + α)
      · have hnu : nu α (a, b) = ((a : ℝ) + α) * ((b : ℝ) + α) := by
          unfold nu nstar; push_cast; ring
        rw [if_pos hb, if_pos]
        · rw [hnu, Real.mul_rpow (le_of_lt hapos) (by positivity)]
        · rw [hnu]
          rw [le_div_iff₀ hapos] at hb
          nlinarith [hb]
      · have hnu : nu α (a, b) = ((a : ℝ) + α) * ((b : ℝ) + α) := by
          unfold nu nstar; push_cast; ring
        rw [if_neg hb]
        rw [if_neg]
        · ring
        · intro hc
          refine hb (by rw [hnu] at hc; rw [le_div_iff₀ hapos]; nlinarith [hc])
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_neg_half_nonneg (by positivity))
    -- the shifted square-root sum along `b`
    set Bb := ⌊Y / ((a : ℝ) + α)⌋₊ with hBb
    have hBble : (Bb : ℝ) ≤ Y / ((a : ℝ) + α) := Nat.floor_le (by positivity)
    have hsum1 : ∑ b ∈ Finset.range (A + 1),
        (if ((b : ℝ) + α) ≤ Y / ((a : ℝ) + α) then ((b : ℝ) + α) ^ (-(1 / 2 : ℝ)) else 0)
        ≤ ∑ b ∈ Finset.range (Bb + 1), ((b : ℝ) + α) ^ (-(1 / 2 : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => rpow_neg_half_nonneg (by positivity))
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨-, hb2⟩ := hb
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by push_cast; linarith [hb2])))
    refine le_trans hsum1 (le_trans (sum_inv_sqrt_shift_le hα Bb) ?_)
    have hsq : Real.sqrt (Bb : ℝ) ≤ Real.sqrt (Y / ((a : ℝ) + α)) := Real.sqrt_le_sqrt hBble
    linarith
  refine le_trans (Finset.sum_le_sum hfib) ?_
  -- evaluate the two `a`-sums
  have hsplit : ∑ a ∈ Finset.range (A + 1),
      ((a : ℝ) + α) ^ (-(1 / 2 : ℝ)) * (α ^ (-(1 / 2 : ℝ)) + 2 * Real.sqrt (Y / ((a : ℝ) + α)))
      = α ^ (-(1 / 2 : ℝ)) * ∑ a ∈ Finset.range (A + 1), ((a : ℝ) + α) ^ (-(1 / 2 : ℝ))
        + 2 * Real.sqrt Y * ∑ a ∈ Finset.range (A + 1), 1 / ((a : ℝ) + α) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hapos : 0 < (a : ℝ) + α := by positivity
    have hsp : Real.sqrt (Y / ((a : ℝ) + α))
        = Real.sqrt Y / Real.sqrt ((a : ℝ) + α) := Real.sqrt_div hY.le _
    have hsqrt : Real.sqrt ((a : ℝ) + α) * Real.sqrt ((a : ℝ) + α) = ((a : ℝ) + α) :=
      Real.mul_self_sqrt (le_of_lt hapos)
    have hrw : ((a : ℝ) + α) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((a : ℝ) + α) := by
      rw [rpow_neg_half_eq_inv_sqrt hapos, inv_eq_one_div]
    have hs : Real.sqrt ((a:ℝ)+α) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hapos)
    rw [hsp, hrw]
    field_simp
    ring_nf
    rw [pow_two, hsqrt]
    ring
  rw [hsplit]
  set R := 1 / α + 4 * Real.log ((A : ℝ) + α + 2) with hR
  have hlogA : 0 ≤ Real.log ((A : ℝ) + α + 2) := by
    have h1 : (1:ℝ) ≤ (A : ℝ) + α + 2 := by linarith [(by positivity : (0:ℝ) ≤ (A:ℝ)), hα.le]
    exact le_of_lt (Real.log_pos (by linarith))
  have hinv : 0 < 1 / α := by positivity
  have h1α : (1:ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα]; linarith
  have hR1 : 0 < R := by rw [hR]; linarith
  have hsq1 : α ^ (-(1 / 2 : ℝ)) ≤ 1 / α := by
    rw [rpow_neg_half_eq_inv_sqrt hα, inv_eq_one_div]
    exact one_div_le_one_div_of_le hα (Real.le_sqrt_of_sq_le (by nlinarith [hα1, hα]))
  have hS1 : ∑ a ∈ Finset.range (A + 1), ((a : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ α ^ (-(1 / 2 : ℝ)) + 2 * Real.sqrt A := sum_inv_sqrt_shift_le hα A
  have hS2 : ∑ a ∈ Finset.range (A + 1), 1 / ((a : ℝ) + α)
      ≤ 1 / α + 4 * Real.log ((A : ℝ) + α + 2) := sum_inv_shift_le hα A
  have hS1' : ∑ a ∈ Finset.range (A + 1), ((a : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ 1 / α + 2 * Real.sqrt (Y / α) := by
    refine le_trans hS1 ?_
    have h2 : Real.sqrt (A : ℝ) ≤ Real.sqrt (Y / α) := Real.sqrt_le_sqrt hAle
    linarith [hsq1, h2]
  have hpos1 : (0:ℝ) ≤ ∑ a ∈ Finset.range (A + 1), 1 / ((a : ℝ) + α) :=
    Finset.sum_nonneg fun a _ => by positivity
  have hpos2 : (0:ℝ) ≤ ∑ a ∈ Finset.range (A + 1), ((a : ℝ) + α) ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_nonneg fun a _ => rpow_neg_half_nonneg (by positivity)
  have hYsqrt : Real.sqrt Y ≤ Real.sqrt (Y / α) := Real.sqrt_le_sqrt hYα
  have hsqle : α ^ (-(1 / 2 : ℝ)) ≤ R := by
    rw [hR]; linarith
  have hH2 : (0:ℝ) ≤ 1 / α + 2 * Real.sqrt (Y / α) + 1 := by linarith [hinv, Real.sqrt_nonneg (Y / α)]
  have hX1 : α ^ (-(1 / 2 : ℝ)) * ∑ a ∈ Finset.range (A + 1), ((a : ℝ) + α) ^ (-(1 / 2 : ℝ))
      ≤ R * (1 / α + 2 * Real.sqrt (Y / α) + 1) := by
    have step1 := mul_le_mul hsqle hS1' hpos2 (le_of_lt hR1)
    have step2 : R * (1 / α + 2 * Real.sqrt (Y / α))
        ≤ R * (1 / α + 2 * Real.sqrt (Y / α) + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR1)
      linarith
    exact le_trans step1 step2
  have hX2 : 2 * Real.sqrt Y * ∑ a ∈ Finset.range (A + 1), 1 / ((a : ℝ) + α)
      ≤ R * (1 / α + 2 * Real.sqrt (Y / α) + 1) := by
    have hSY : (0:ℝ) ≤ 2 * Real.sqrt Y := by linarith [Real.sqrt_nonneg Y]
    have step1 := mul_le_mul_of_nonneg_left hS2 hSY
    have step2 : 2 * Real.sqrt Y * R ≤ R * (1 / α + 2 * Real.sqrt (Y / α) + 1) := by
      have h : 2 * Real.sqrt Y ≤ 1 / α + 2 * Real.sqrt (Y / α) + 1 := by linarith [hYsqrt, hinv]
      calc 2 * Real.sqrt Y * R = R * (2 * Real.sqrt Y) := by ring
        _ ≤ R * (1 / α + 2 * Real.sqrt (Y / α) + 1) := mul_le_mul_of_nonneg_left h (le_of_lt hR1)
    exact le_trans step1 step2
  have hRH : 0 ≤ R * (1 / α + 2 * Real.sqrt (Y / α) + 1) :=
    mul_nonneg (le_of_lt hR1) (by linarith [hinv, Real.sqrt_nonneg (Y / α)])
  linarith [hX1, hX2, hRH]

end D4
