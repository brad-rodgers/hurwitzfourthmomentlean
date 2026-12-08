import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# P2: the diagonal sum over `nearBox`

`∑_{p ∈ nearBox α Y} ampW α Y p ^ 2 = ½ (log Y)^2 + O_α(1 + log Y)`.

Route: `pairBox = nearBox ⊔ zeroBox`, `ampW ^ 2 = Φ^2 / ν ≤ 1/ν`, the `nearBox` sum is then exactly
the sum in `ShiftedDivisorSum`, and the `zeroBox` sum is a two-strip boundary sum `O_α(1 + log Y)`
(the machinery of `boundary_sum_le'` / `sum_range_add_inv_le`).
-/

namespace D4

/-! ## Small algebraic facts -/

theorem ampC_eq {α X : ℝ} {p : ℕ × ℕ} (hν : 0 < nu α p) :
    ampC α X p = ((ampW α X p : ℝ) : ℂ) := by
  have hcast : ((nu α p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      = ((nu α p : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_cpow (le_of_lt hν)]
    norm_num
  unfold ampC ampW
  rw [← hcast]
  push_cast
  ring

theorem ampW_sq_eq {α : ℝ} (hα : 0 < α) (X : ℝ) (p : ℕ × ℕ) :
    (ampW α X p) ^ 2 = (Phi (nu α p / X)) ^ 2 / nu α p := by
  have hν := nu_pos hα p
  have h1 : (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α p) ^ (-(1 / 2 : ℝ)) = 1 / nu α p :=
    rpow_neg_half_mul_self hν
  calc (ampW α X p) ^ 2
      = ((nu α p) ^ (-(1 / 2 : ℝ))) ^ 2 * (Phi (nu α p / X)) ^ 2 := by
        rw [ampW, mul_pow]
    _ = ((nu α p) ^ (-(1 / 2 : ℝ)) * (nu α p) ^ (-(1 / 2 : ℝ)))
          * (Phi (nu α p / X)) ^ 2 := by rw [sq]
    _ = (1 / nu α p) * (Phi (nu α p / X)) ^ 2 := by rw [h1]
    _ = (Phi (nu α p / X)) ^ 2 / nu α p := by ring

theorem ampNu_nonneg {α X : ℝ} {ν : ℝ} (hν : 0 < ν) : 0 ≤ ampNu α X ν := by
  unfold ampNu
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hν) _) (Phi_nonneg _)

theorem sqNear_le_sqSum {α X : ℝ} (hα : 0 < α) : sqNear α X ≤ sqSum α X := by
  have hsub : (nearBox α X).filter (fun p => p.1 = p.2)
      ⊆ (pairBox α X).filter (fun p => p.1 = p.2) := by
    intro p hp
    simp only [nearBox, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  unfold sqNear sqSum
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => sq_nonneg _

/-! ## The `zeroBox` part of the diagonal sum -/

/-- `zeroBox` as a filtered `pairBox` sum. -/
lemma zeroBox_sum_range {α Y : ℝ} (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ zeroBox α Y, f p = ∑ p ∈ pairBox α Y, (if ¬(1 ≤ p.1 ∧ 1 ≤ p.2) then f p else 0) := by
  unfold zeroBox
  rw [Finset.sum_filter]

lemma zeroBox_one_div_eq {α Y : ℝ} :
    ∑ p ∈ zeroBox α Y, (1 / nu α p)
      = ∑ p ∈ pairBox α Y, (if ¬(1 ≤ p.1 ∧ 1 ≤ p.2) then 1 / nu α p else 0) :=
  zeroBox_sum_range _

/-- On `zeroBox` the amplitude squared is at most `1/ν`. -/
lemma zeroBox_ampW_sq_le_inv {α Y : ℝ} (hα : 0 < α) :
    ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2 ≤ ∑ p ∈ zeroBox α Y, (1 / nu α p) := by
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ampW_sq_eq hα]
  have hν := nu_pos hα p
  have hΦ : (Phi (nu α p / Y)) ^ 2 ≤ 1 := by
    have h1 := Phi_nonneg (nu α p / Y)
    have h2 := Phi_le_one (nu α p / Y)
    nlinarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hΦ (by positivity)

/-- **The strip bound** in the shape produced by `boundary_sum_le'`, with no hypothesis `α < 1`. -/
lemma strips_to_target' {α S Y : ℝ} (hα : 0 < α) (hY : 1 ≤ Y)
    (hS : S ≤ 2 * (α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹)) :
    S ≤ (2 * α⁻¹ * (α⁻¹ + 1 + max (Real.log (2 / α)) 0)) * (1 + Real.log Y) := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hcinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hstep2 := sum_range_add_inv_le hα ⌊2 * Y / α⌋₊
  have h2Y : (0 : ℝ) ≤ 2 * Y / α := by positivity
  have hq0 : (0 : ℝ) < 2 / α := div_pos (by norm_num) hα
  have hlogM : Real.log ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ Real.log Y + max (Real.log (2 / α)) 0 := by
    rcases Nat.eq_zero_or_pos ⌊2 * Y / α⌋₊ with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      have hy' := Real.log_nonneg hY
      have hm1 : (0 : ℝ) ≤ max (Real.log (2 / α)) 0 := le_max_right _ _
      linarith
    · have hposM : (0 : ℝ) < ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) := by exact_mod_cast hpos
      have hfloor : ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ 2 * Y / α := Nat.floor_le h2Y
      have h1 : Real.log ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Y / α) :=
        Real.log_le_log hposM hfloor
      have h2 : Real.log (2 * Y / α) = Real.log Y + Real.log (2 / α) := by
        rw [show 2 * Y / α = Y * (2 / α) by field_simp]
        exact Real.log_mul (ne_of_gt hY0) (ne_of_gt hq0)
      have h3 : Real.log (2 / α) ≤ max (Real.log (2 / α)) 0 := le_max_left _ _
      linarith
  have hy : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hkey : ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹
      ≤ α⁻¹ + 1 + (Real.log Y + max (Real.log (2 / α)) 0) := by linarith
  have hmul : α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹
      ≤ α⁻¹ * (α⁻¹ + 1 + (Real.log Y + max (Real.log (2 / α)) 0)) :=
    mul_le_mul_of_nonneg_left hkey hcinv.le
  have hm0 : 0 ≤ max (Real.log (2 / α)) 0 := le_max_right _ _
  have hy1 : (0 : ℝ) ≤ 1 + Real.log Y := by linarith
  have hbase : 0 ≤ α⁻¹ + 1 + max (Real.log (2 / α)) 0 := by linarith
  have hfin : 2 * (α⁻¹ * (α⁻¹ + 1 + (Real.log Y + max (Real.log (2 / α)) 0)))
      ≤ (2 * α⁻¹ * (α⁻¹ + 1 + max (Real.log (2 / α)) 0)) * (1 + Real.log Y) := by
    nlinarith [hcinv, hy, hy1, hbase, hm0, mul_nonneg hcinv.le hy,
      mul_nonneg hcinv.le hm0, mul_nonneg (mul_nonneg hcinv.le hcinv.le) hy,
      mul_nonneg (mul_nonneg hcinv.le hcinv.le) hm0,
      mul_nonneg hcinv.le (mul_nonneg hy hm0)]
  linarith

/-- **The zero-coordinate diagonal is `O_α(1 + log Y)`**, explicit constant. -/
theorem zeroBox_ampW_sq_le_C {α Y : ℝ} (hα : 0 < α) (hY : 1 ≤ Y) :
    ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2
      ≤ (2 * α⁻¹ * (α⁻¹ + 1 + max (Real.log (2 / α)) 0)) * (1 + Real.log Y) :=
  strips_to_target' hα hY (le_trans (zeroBox_ampW_sq_le_inv hα) (by
    rw [zeroBox_one_div_eq]
    exact boundary_sum_le' hα))

/-- **The zero-coordinate diagonal is `O_α(1 + log Y)`**, existential shape. -/
theorem zeroBox_ampW_sq_bound {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2 ≤ C * (1 + Real.log Y) := by
  have hcinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hm0 : (0 : ℝ) ≤ max (Real.log (2 / α)) 0 := le_max_right _ _
  refine ⟨2 * α⁻¹ * (α⁻¹ + 1 + max (Real.log (2 / α)) 0) + 1, by nlinarith, fun Y hY => ?_⟩
  have h := zeroBox_ampW_sq_le_C hα hY
  have hy : (0 : ℝ) ≤ 1 + Real.log Y := by
    have := Real.log_nonneg hY; linarith
  nlinarith

/-! ## The main target -/

/-- **P2.** The diagonal sum over `nearBox` is `½(log Y)^2 + O_α(1 + log Y)`. -/
theorem nearBox_ampW_sq {α : ℝ} (hα : 0 < α) (hsd : ShiftedDivisorSum α) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ p ∈ nearBox α Y, (ampW α Y p) ^ 2 - (Real.log Y) ^ 2 / 2| ≤ C * (1 + Real.log Y) := by
  obtain ⟨Csd, hCsd, hsd'⟩ := hsd
  obtain ⟨Cz, hCz, hz⟩ := zeroBox_ampW_sq_bound hα
  refine ⟨Csd + Cz + 1, by linarith, fun Y hY => ?_⟩
  have hy : (0 : ℝ) ≤ 1 + Real.log Y := by
    have := Real.log_nonneg hY; linarith
  -- split `pairBox` into `nearBox ⊔ zeroBox`
  have hunion : ∑ p ∈ pairBox α Y, (ampW α Y p) ^ 2
      = ∑ p ∈ nearBox α Y, (ampW α Y p) ^ 2 + ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2 := by
    rw [pairBox_eq_union, Finset.sum_union (disjoint_nearBox_zeroBox α Y)]
  -- `ampW ^ 2 = Φ^2 / ν` on the whole box
  have hpair : ∑ p ∈ pairBox α Y, (ampW α Y p) ^ 2
      = ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p :=
    Finset.sum_congr rfl fun p _ => ampW_sq_eq hα Y p
  have hZ0 : (0 : ℝ) ≤ ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  have hZ : ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2 ≤ Cz * (1 + Real.log Y) := hz Y hY
  have hA := hsd' Y hY
  have hmain : ∑ p ∈ nearBox α Y, (ampW α Y p) ^ 2 - (Real.log Y) ^ 2 / 2
      = (∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p - (Real.log Y) ^ 2 / 2)
        - ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2 := by
    rw [← hpair, hunion]; ring
  rw [hmain, abs_le] at *
  constructor <;> nlinarith [hA.1, hA.2, hZ0, hZ, hy, hCsd, hCz]

end D4
