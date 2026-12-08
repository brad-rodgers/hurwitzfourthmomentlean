import Prop9
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Assembling Proposition 9

Proposition 9 follows from the assumed Lemma 3 together with the two arithmetic inputs
(`ShiftedDivisorSum`, `NearCollisionSum`).  This file writes the epsilon argument, taking those
three as *arguments* (not assumptions) so that it can be instantiated once they are proved.
-/

namespace D4

/-- Lemma 3's diagonal sum, in pair language. -/
lemma sum_norm_ampC {α : ℝ} (hα : 0 < α) (N : ℝ) :
    ∑ i : {p : ℕ × ℕ // p ∈ pairBox α N}, ‖ampC α N i.1‖ ^ 2
      = ∑ p ∈ pairBox α N, (ampW α N p) ^ 2 := by
  rw [Finset.sum_coe_sort (pairBox α N) (fun p => ‖ampC α N p‖ ^ 2)]
  exact Finset.sum_congr rfl fun p hp => by rw [norm_ampC _ _ (nu_pos hα p)]

/-- `A` as a sum over the subtype of the box. -/
lemma A_eq_expSum' {α : ℝ} (hα : 0 < α) (T t : ℝ) :
    A α T t = ∑ i : {p : ℕ × ℕ // p ∈ pairBox α (cutN T)},
      ampC α (cutN T) i.1 * Complex.exp (Complex.I * ((lam α i.1 : ℝ) : ℂ) * (t : ℂ)) := by
  rw [A_eq_expSum hα T t,
    Finset.sum_coe_sort (pairBox α (cutN T))
      (fun p => ampC α (cutN T) p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)))]

/-- **The main term.** `∑_ν r(ν)² Φ²/ν = 2∑_p Φ²/ν − sqSum`. -/
lemma mainTerm_eq {α : ℝ} (hirr : Irrational α) (N : ℝ) :
    ∑ p ∈ pairBox α N, ampW α N p * (∑ p' ∈ (pairBox α N).filter
        (fun p' => nu α p' = nu α p), ampW α N p')
      = 2 * ∑ p ∈ pairBox α N, (ampW α N p) ^ 2 - sqSum α N := by
  have h := main_term_eq (α := α) hirr N (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * Phi (x / N))
  simpa only [ampW] using h

/-- The diagonal plus the equal-product cross terms is the main term. -/
lemma diag_add_eq {α : ℝ} (hirr : Irrational α) (N : ℝ) :
    (∑ p ∈ pairBox α N, (ampW α N p) ^ 2) + eqSum α N
      = 2 * ∑ p ∈ pairBox α N, (ampW α N p) ^ 2 - sqSum α N := by
  rw [← mainTerm_eq hirr N, eqSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsplit : (pairBox α N).filter (fun p' => nu α p' = nu α p)
      = insert p ((pairBox α N).filter (fun p' => p' ≠ p ∧ nu α p' = nu α p)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro hq
      by_cases hqp : q = p
      · exact Or.inl hqp
      · exact Or.inr ⟨hq.1, hqp, hq.2⟩
    · rintro (rfl | ⟨hq, -, hν⟩)
      · exact ⟨hp, rfl⟩
      · exact ⟨hq, hν⟩
  have hmem : p ∉ (pairBox α N).filter (fun p' => p' ≠ p ∧ nu α p' = nu α p) := by
    simp
  rw [hsplit, Finset.sum_insert hmem, mul_add, Finset.mul_sum]
  ring

end D4

end
