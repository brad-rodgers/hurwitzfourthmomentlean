import Prop9

/-!
# The `ν`-fibre: `ν_p = ν_q` forces `q = p` or `q = swap p` (for irrational `α`)

The bookkeeping needs, for the near-window addback of `p11Data`'s conjunct (ii), the fact that the
pairs with `ν_q = ν_p` and `q ≠ p` are at most the swap `(p.2, p.1)`: `(n₁+α)(n₂+α) = (m₁+α)(m₂+α)`
with `α` irrational forces `n₁+n₂ = m₁+m₂` and `n₁n₂ = m₁m₂`.  That is asserted there and (as far
as I can find) not proved anywhere in the tree; this file proves it.

The arithmetic input is the two-term rational independence of an irrational number
(`m2_int_add_int_mul_eq_zero`): `a + b α = 0` with `a b : ℤ` gives `a = b = 0`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff

noncomputable section

namespace D4

/-- **Two-term rational independence.**  For irrational `α` and integers `a`, `b`,
`a + b α = 0` forces `a = b = 0`. -/
theorem m2_int_add_int_mul_eq_zero {α : ℝ} (hirr : Irrational α) {a b : ℤ}
    (h : (a : ℝ) + (b : ℝ) * α = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hbR : (b : ℝ) ≠ 0 := by
      intro h0
      exact hb (by exact_mod_cast h0)
    have hα : α = -((a : ℝ) / (b : ℝ)) := by
      field_simp at h ⊢
      linarith
    refine hirr ⟨(-a : ℚ) / (b : ℚ), ?_⟩
    have hcast : (((-a : ℚ) / (b : ℚ) : ℚ) : ℝ) = -((a : ℝ) / (b : ℝ)) := by
      push_cast
      ring
    rw [hcast]
    exact hα.symm

/-- **The fibre of `p ↦ (p.1+α)(p.2+α)`.**  For irrational `α`, the shifted product determines the
unordered pair. -/
theorem m2_nstar_mul_eq_swap {α : ℝ} (hirr : Irrational α) {p q : ℕ × ℕ}
    (h : nstar α p.1 * nstar α p.2 = nstar α q.1 * nstar α q.2) :
    q = p ∨ q = (p.2, p.1) := by
  unfold nstar at h
  -- the two integral coefficients
  have key : (((p.1 : ℤ) * (p.2 : ℤ) - (q.1 : ℤ) * (q.2 : ℤ) : ℤ) : ℝ)
      + ((((p.1 : ℤ) + (p.2 : ℤ) - ((q.1 : ℤ) + (q.2 : ℤ)) : ℤ)) : ℝ) * α = 0 := by
    push_cast
    nlinarith [h]
  obtain ⟨hA, hB⟩ := m2_int_add_int_mul_eq_zero hirr key
  have hsum : p.1 + p.2 = q.1 + q.2 := by
    have : ((p.1 : ℤ) + (p.2 : ℤ)) = ((q.1 : ℤ) + (q.2 : ℤ)) := by linarith
    exact_mod_cast this
  have hprod : p.1 * p.2 = q.1 * q.2 := by
    have : (p.1 : ℤ) * (p.2 : ℤ) = (q.1 : ℤ) * (q.2 : ℤ) := by linarith
    exact_mod_cast this
  -- `q.1` is a root of `X² − (p.1+p.2) X + p.1 p.2`
  have hroot : ((q.1 : ℤ) - (p.1 : ℤ)) * ((q.1 : ℤ) - (p.2 : ℤ)) = 0 := by
    have hs : (q.1 : ℤ) + (q.2 : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) := by exact_mod_cast hsum.symm
    have hp : (q.1 : ℤ) * (q.2 : ℤ) = (p.1 : ℤ) * (p.2 : ℤ) := by exact_mod_cast hprod.symm
    nlinarith [hs, hp]
  rcases mul_eq_zero.mp hroot with h1 | h1
  · left
    have hq1 : q.1 = p.1 := by omega
    have hq2 : q.2 = p.2 := by omega
    rw [Prod.ext_iff]
    exact ⟨hq1, hq2⟩
  · right
    have hq1 : q.1 = p.2 := by omega
    have hq2 : q.2 = p.1 := by omega
    rw [Prod.ext_iff]
    exact ⟨hq1, hq2⟩

/-- **The fibre of `ν`.**  For irrational `α`, `ν_p = ν_q` only for `q = p` or `q = (p.2, p.1)`. -/
theorem m2_nu_eq_swap {α : ℝ} (hirr : Irrational α) {p q : ℕ × ℕ} (h0 : nu α p = nu α q) :
    q = p ∨ q = (p.2, p.1) := by
  have h : nstar α p.1 * nstar α p.2 = nstar α q.1 * nstar α q.2 := by
    simpa only [nu] using h0
  exact m2_nstar_mul_eq_swap hirr h

end D4

#print axioms D4.m2_int_add_int_mul_eq_zero
#print axioms D4.m2_nstar_mul_eq_swap
#print axioms D4.m2_nu_eq_swap
