import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## `sqSum` bound: the diagonal contribution `∑_{n₁=n₂} Φ(ν/N)²/ν ≤ 1/α² + 2` -/

/-- The diagonal amplitude is at most `1/(n+α)²`. -/
lemma ampW_diag_le {α X : ℝ} (hα : 0 < α) (n : ℕ) :
    (ampW α X (n, n)) ^ 2 ≤ 1 / ((n : ℝ) + α) ^ 2 := by
  have hnu : nu α (n, n) = ((n : ℝ) + α) ^ 2 := by
    unfold nu nstar; ring
  have hpos : 0 < nu α (n, n) := nu_pos hα _
  have h0 : 0 ≤ ampW α X (n, n) := ampW_nonneg hα X _
  have hA : 0 ≤ (nu α (n, n)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hpos) _
  have hle : ampW α X (n, n) ≤ (nu α (n, n)) ^ (-(1 / 2 : ℝ)) := ampW_le_inv_sqrt hα (n, n)
  have h2 : ampW α X (n, n) * ampW α X (n, n)
      ≤ (nu α (n, n)) ^ (-(1 / 2 : ℝ)) * (nu α (n, n)) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul hle hle h0 hA
  rw [rpow_neg_half_mul_self hpos, hnu] at h2
  calc (ampW α X (n, n)) ^ 2 = ampW α X (n, n) * ampW α X (n, n) := sq _
    _ ≤ 1 / ((n : ℝ) + α) ^ 2 := h2

/-- Reindexing the diagonal of the box onto `range (⌊2N/α⌋₊+1)`. -/
lemma diag_eq_image {α N : ℝ} :
    (pairBox α N).filter (fun p => p.1 = p.2)
      = (Finset.range (⌊2 * N / α⌋₊ + 1)).image (fun n => (n, n)) := by
  ext p
  obtain ⟨a, b⟩ := p
  simp only [Finset.mem_filter, pairBox, Finset.mem_product, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, rfl, rfl⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨⟨hx, hx⟩, rfl⟩

/-- The shifted geometric-type comparison `1/(n+1+α)² ≤ 2(1/(n+1) - 1/(n+2))`. -/
lemma diag_term_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + α) ^ 2
      ≤ 2 * ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [h1]
  have hd1 : (0 : ℝ) < ((n : ℝ) + 1 + α) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have hsub : (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
      = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    field_simp
    ring
  rw [hsub]
  have h2 : (2 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by ring
  rw [h2]
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg ((n : ℝ) + 1 + α), sq_nonneg ((n : ℝ) + 1)]

theorem sqSum_le {α N : ℝ} (hα : 0 < α) (hN : 1 ≤ N) : sqSum α N ≤ 1 / α ^ 2 + 2 := by
  have hsq : sqSum α N
      = ∑ n ∈ Finset.range (⌊2 * N / α⌋₊ + 1), (ampW α N (n, n)) ^ 2 := by
    unfold sqSum
    rw [diag_eq_image]
    exact Finset.sum_image (fun x _ y _ h => by simpa using h)
  rw [hsq]
  refine le_trans (Finset.sum_le_sum fun n _ => ampW_diag_le hα n) ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add]
  have htail : ∑ n ∈ Finset.range (⌊2 * N / α⌋₊), (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + α) ^ 2 ≤ 2 := by
    refine le_trans (Finset.sum_le_sum fun n _ => diag_term_le hα n) ?_
    rw [← Finset.mul_sum]
    have htel : ∑ i ∈ Finset.range (⌊2 * N / α⌋₊),
          ((1 : ℝ) / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))
        = (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) - 1 / (((⌊2 * N / α⌋₊ : ℕ) : ℝ) + 1) := by
      rw [← Finset.sum_range_sub' (f := fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [htel]
    have hb : (0 : ℝ) ≤ 1 / (((⌊2 * N / α⌋₊ : ℕ) : ℝ) + 1) := by positivity
    have hb2 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) - 1 / (((⌊2 * N / α⌋₊ : ℕ) : ℝ) + 1) ≤ 1 := by
      norm_num
      linarith
    linarith
  linarith

end D4
