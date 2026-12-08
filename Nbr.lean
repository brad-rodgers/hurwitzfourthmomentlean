import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
namespace D4

/-- The union of the three dyadic windows around level `k`. -/
noncomputable def dyadNbr (α X : ℝ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (suppBox α X).filter (fun p' => (2 : ℝ) ^ k / 2 ≤ nu α p' ∧ nu α p' < (2 : ℝ) ^ (k + 3))

/-- On `nearBox`, `nu` exceeds `1`. -/
theorem one_lt_nu {α X : ℝ} (hα : 0 < α) {p : ℕ × ℕ} (hp : p ∈ nearBox α X) :
    1 < nu α p := by
  obtain ⟨-, h1, h2⟩ := mem_nearBox.mp hp
  have hA : (1 : ℝ) < nstar α p.1 := by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
    unfold nstar; linarith
  have hB : (1 : ℝ) ≤ nstar α p.2 := one_le_nstar hα h2
  have hB0 : (0 : ℝ) < nstar α p.2 := nstar_pos hα p.2
  have hnu : nstar α p.1 * nstar α p.2 = nu α p := rfl
  nlinarith

/-- A log-neighbourhood of width `log 2` doubles at most. -/
theorem nu_le_two_mul {α : ℝ} (hα : 0 < α) {p p' : ℕ × ℕ}
    (h : Real.log (nu α p') - Real.log (nu α p) ≤ Real.log 2) :
    nu α p' ≤ 2 * nu α p := by
  have hpos : (0 : ℝ) < nu α p := nu_pos hα p
  have hpos' : (0 : ℝ) < nu α p' := nu_pos hα p'
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < nu α p' / nu α p)
    (le_of_eq rfl : nu α p' / nu α p ≤ nu α p' / nu α p)
  have h2 : Real.log (nu α p' / nu α p) ≤ Real.log 2 := by
    rw [Real.log_div (ne_of_gt hpos') (ne_of_gt hpos)]; linarith
  have hexp : nu α p' / nu α p ≤ 2 := by
    calc nu α p' / nu α p = Real.exp (Real.log (nu α p' / nu α p)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h2
      _ = 2 := Real.exp_log (by norm_num)
  calc nu α p' = (nu α p' / nu α p) * nu α p := by field_simp
    _ ≤ 2 * nu α p := mul_le_mul_of_nonneg_right hexp (le_of_lt hpos)

/-- A log-neighbourhood of width `log 2` halves at most. -/
theorem half_le_nu {α : ℝ} (hα : 0 < α) {p p' : ℕ × ℕ}
    (h : Real.log (nu α p) - Real.log (nu α p') ≤ Real.log 2) :
    nu α p / 2 ≤ nu α p' := by
  have hpos : (0 : ℝ) < nu α p := nu_pos hα p
  have hpos' : (0 : ℝ) < nu α p' := nu_pos hα p'
  have h2 : Real.log (nu α p / nu α p') ≤ Real.log 2 := by
    rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hpos')]; linarith
  have hexp : nu α p / nu α p' ≤ 2 := by
    calc nu α p / nu α p' = Real.exp (Real.log (nu α p / nu α p')) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h2
      _ = 2 := Real.exp_log (by norm_num)
  have hmul : nu α p ≤ 2 * nu α p' := by
    rw [div_le_iff₀ hpos'] at hexp
    linarith
  linarith

/-- **A near-collision partner of a level-`k` element lies in the neighbourhood.** -/
theorem nearC_mem_dyadNbr {α X C₀ T : ℝ} (hα : 0 < α) (hlog2 : C₀ / T ≤ Real.log 2)
    {k : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ dyadWin α X k) (hp' : p' ∈ suppBox α X)
    (h : |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T) : p' ∈ dyadNbr α X k := by
  have hle := abs_le.mp h
  have h1 : nu α p' ≤ 2 * nu α p := nu_le_two_mul hα (by linarith [hle.2])
  have h2 : nu α p / 2 ≤ nu α p' := half_le_nu hα (by linarith [hle.1])
  have hlt : nu α p < (2 : ℝ) ^ (k + 2) := dyadWin_nu_lt_pow hp
  have hge : (2 : ℝ) ^ k ≤ nu α p := dyadWin_nu_ge hα hp
  rw [dyadNbr, Finset.mem_filter]
  refine ⟨hp', ?_, ?_⟩
  · have : (2 : ℝ) ^ k / 2 ≤ nu α p / 2 := by linarith
    linarith
  · have h2' : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 from rfl, pow_succ]; ring
    rw [h2']; linarith

end D4
