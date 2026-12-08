import Window2
import Dyad
import Lemma7Tool
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The corrected dyadic assembly of the near-collision sum

`nearCollisionSum_reindex` partitions the outer index of the near-collision double sum into dyadic
windows (`dyad_partition`) and pushes the inner index into the three-window neighbourhood
`dyadNbr` (`nearC_mem_dyadNbr`).  `window_budget'` then bounds it window by window.

The point of the correction: the inner index must *not* be restricted to the same window as the
outer one — a log-neighbourhood of width `C₀/T` has multiplicative width `e^{C₀/T} ≤ 2`, not `1`.
-/

namespace D4

/-- Dropping the part of the inner index outside the support does not change the inner sum. -/
theorem inner_reduce {α X C₀ T : ℝ} (hα : 0 < α) (hX : 0 < X) {p : ℕ × ℕ}
    (_hp : p ∈ suppBox α X) :
    ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p), ampW α X p * ampW α X p'
      = ∑ p' ∈ (suppBox α X).filter (nearC α C₀ T p), ampW α X p * ampW α X p' := by
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    exact Finset.mem_filter.mpr ⟨suppBox_subset_nearBox (Finset.mem_filter.mp hx).1,
      (Finset.mem_filter.mp hx).2⟩
  · intro x hx hxnot
    have hbox : x ∈ nearBox α X := (Finset.mem_filter.mp hx).1
    have hc : nearC α C₀ T p x := (Finset.mem_filter.mp hx).2
    have hns : x ∉ suppBox α X := by
      intro h
      exact hxnot (Finset.mem_filter.mpr ⟨h, hc⟩)
    have hge : 2 * X ≤ nu α x := by
      by_contra h
      push_neg at h
      exact hns (mem_suppBox.mpr ⟨hbox, h⟩)
    have hz : ampW α X x = 0 := ampW_eq_zero hX x hge
    show ampW α X p * ampW α X x = 0
    rw [hz, mul_zero]

/-- On the support, the inner index can be pushed into the three-window neighbourhood. -/
theorem inner_nbr {α X C₀ T : ℝ} (hα : 0 < α) (hlog2 : C₀ / T ≤ Real.log 2)
    {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadWin α X k) :
    ∑ p' ∈ (suppBox α X).filter (nearC α C₀ T p), ampW α X p * ampW α X p'
      = ∑ p' ∈ (dyadNbr α X k).filter (nearC α C₀ T p), ampW α X p * ampW α X p' := by
  have h1 : (suppBox α X).filter (nearC α C₀ T p) ⊆ (dyadNbr α X k).filter (nearC α C₀ T p) := by
    intro x hx
    obtain ⟨hxs, hxc⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨nearC_mem_dyadNbr hα hlog2 hp hxs hxc.2.2, hxc⟩
  have h2 : (dyadNbr α X k).filter (nearC α C₀ T p) ⊆ (suppBox α X).filter (nearC α C₀ T p) :=
    Finset.filter_subset_filter _ (dyadNbr_subset_suppBox k)
  rw [Finset.Subset.antisymm h1 h2]

/-- Partitioning the outer index into dyadic windows. -/
theorem outer_partition {α X : ℝ} (hα : 0 < α) {J : ℕ} (hJ : 2 * X ≤ (2 : ℝ) ^ J)
    (F : ℕ × ℕ → ℝ) :
    ∑ p ∈ suppBox α X, F p
      = ∑ k ∈ Finset.range (J + 1), ∑ p ∈ dyadWin α X k, F p := by
  conv_lhs => rw [dyad_partition hα hJ]
  rw [Finset.sum_biUnion]
  intro k _ k' _ hkk'
  exact dyadWin_disjoint hkk'

/-- **The corrected reindexing of the near-collision double sum.** -/
theorem nearCollisionSum_reindex {α X C₀ T : ℝ} (hα : 0 < α) (hX : 0 < X)
    (hlog2 : C₀ / T ≤ Real.log 2) {J : ℕ} (hJ : 2 * X ≤ (2 : ℝ) ^ J) :
    ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p'
      = ∑ k ∈ Finset.range (J + 1),
          ∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadNbr α X k).filter (nearC α C₀ T p),
            ampW α X p * ampW α X p' := by
  -- step 1: restrict the outer index to the support
  rw [supp_reduce hα hX]
  -- step 2: partition the outer index, then push each inner index into the neighbourhood
  rw [outer_partition hα hJ (fun p => ∑ p' ∈ (suppBox α X).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p')]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
  exact inner_nbr hα hlog2 hp

end D4
