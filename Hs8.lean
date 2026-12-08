import Lemma8

set_option maxHeartbeats 2000000

open scoped BigOperators
noncomputable section

/-!
# `hs8`: Lemma 8 with an explicit error term

The project's `Dirichlet4.lemma8` (`Lemma8.lean`, final theorem) is in the
`(1+o(1))` form: for every `ε > 0` there is `U₀` with `|lem8Sum α U − (log U)²| ≤ ε (log U)²`
for `U ≥ U₀`.  Proposition 10 with the *fixed* `δ = (log T)^{-1/4}` is often said to need the
explicit-error form `|lem8Sum α U − (log U)²| ≤ C (1 + log U)`.  This file shows
that this stronger form is *not* an extra assumption: it is already implicit in the proof of
Lemma 8, whose two halves are

* the divisor-sum asymptotic `∑_{n ≤ N} τ(n)/n = ½ (log N)² + O(1 + log N)` —
  `DivSum.divisor_sum_asymptotic` with the explicit constant `3`;
* the weighted off-diagonal bound `|∑_{n ≤ U} b(n)/n| ≤ C₁`, a genuine *constant* (not merely
  `o((log U)²)`) — `Dirichlet4.Bridge.offDiagonal_weighted_bound_Icc`;

plus the split identity `Split8.lem8Sum_split`.

Nothing here is new analysis: it is the same proof with the `o(log²)` hypothesis replaced by the
constant bound the proof actually produces, and hence the result is `C (1 + log U)`.
-/

namespace Dirichlet4

/-- **Lemma 8 with an explicit error term.**  For `α` with finite irrationality exponent,
`|∑_{n ≤ U} |c(n)|²/n − (log U)²| ≤ C (1 + log U)` for all `U ≥ 1`, with `C` depending only on
`α, μ` (and on Vaughan's `C_V`). -/
theorem lem8_explicit {C_V : ℝ} (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V)
    (α : ℝ) (hαirr : Irrational α) {mu : ℝ} (hmu : 2 ≤ mu)
    (hirr : Hurwitz.IrrExp α mu) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U) := by
  have hprop : Hurwitz.prop1_statement := Hurwitz.prop1_of_vaughan hV
  obtain ⟨K, hK, hKbound⟩ := Bridge.hurwitzSum_power_bound α hmu hirr hprop
  obtain ⟨Kb, hKb, hKbpt⟩ := Bridge.offDiag_pointwise_bound (α := α) hmu
  -- the two off-diagonals agree at `n ≥ 1`
  have hbridge : ∀ n : ℕ, 1 ≤ n → Bridge.offDiag α n = (Split8.offDiag α n).re := by
    intro n hn
    simp only [Bridge.offDiag, Split8.offDiag_re_eq α n hn]
    rfl
  -- a single constant controls both the shell sums and the pointwise size
  obtain ⟨K', hK', hshell, hpt⟩ : ∃ K' : ℝ, 0 < K' ∧
      (∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Icc M (2 * M - 1), Bridge.offDiag α n|
        ≤ K' * (M : ℝ) ^ (1 - 1 / (4 * mu))) ∧
      (∀ n : ℕ, 1 ≤ n → |Bridge.offDiag α n| ≤ K' * (n : ℝ) ^ (1 - 1 / (4 * mu))) := by
    refine ⟨max K Kb, lt_of_lt_of_le hK (le_max_left K Kb), ?_, ?_⟩
    · intro M hM
      have hsum : (∑ n ∈ Finset.Icc M (2 * M - 1), Bridge.offDiag α n)
          = ∑ n ∈ Finset.Icc M (2 * M - 1), (Split8.offDiag α n).re := by
        exact Finset.sum_congr rfl fun n hn => hbridge n (le_trans hM (Finset.mem_Icc.mp hn).1)
      rw [hsum]
      refine le_trans (Split8.abs_shell_sum_le M hM α) ?_
      have hEq : ‖Split8.hurwitzSum' M α‖ = ‖Hurwitz.hurwitzSum M α‖ := rfl
      rw [hEq]
      exact le_trans (hKbound M hM)
        (mul_le_mul_of_nonneg_right (le_max_left K Kb) (Real.rpow_nonneg (by positivity) _))
    · intro n hn
      exact le_trans (hKbpt n hn)
        (mul_le_mul_of_nonneg_right (le_max_right K Kb) (Real.rpow_nonneg (by positivity) _))
  -- the weighted off-diagonal sum is bounded by a constant
  obtain ⟨C₁, hC₁, hC₁U⟩ := Bridge.offDiagonal_weighted_bound_Icc α hmu hirr hprop
    (Bridge.offDiag α) hK' hshell hpt
  obtain ⟨C, hCpos, hC⟩ := DivSum.divisor_sum_asymptotic
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨2 * C + C₁ + 1 + 2 * Real.log 2, by positivity, ?_⟩
  intro U hU1
  have hUpos : (0 : ℝ) < U := by linarith
  set N := ⌊U⌋₊ with hNdef
  have hN1 : 1 ≤ N := by
    rw [hNdef]
    exact Nat.le_floor (by exact_mod_cast hU1)
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNU : (N : ℝ) ≤ U := by rw [hNdef]; exact Nat.floor_le (by linarith)
  have hNU2 : U < (N : ℝ) + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one U
  set L := Real.log U with hLdef
  set LN := Real.log (N : ℝ) with hLNdef
  have hLnn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLNnn : 0 ≤ LN := Real.log_nonneg hNR
  have hLNle : LN ≤ L := Real.log_le_log hNpos hNU
  have hLle : L ≤ LN + Real.log 2 := by
    have h1 : (N : ℝ) + 1 ≤ (N : ℝ) + (N : ℝ) := by linarith
    have h2 : Real.log U ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hUpos (le_of_lt hNU2)
    have h3 : Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + (N : ℝ)) :=
      Real.log_le_log (by linarith) h1
    have h4 : Real.log ((N : ℝ) + (N : ℝ)) = LN + Real.log 2 := by
      rw [hLNdef, show (N : ℝ) + (N : ℝ) = (N : ℝ) * 2 by ring,
        Real.log_mul (by linarith) (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  -- the pieces
  have hsplit := Split8.lem8Sum_split α N hN1
  have hD := hC N hN1
  rw [show Real.log ((N : ℕ) : ℝ) = LN from hLNdef.symm] at hD
  set D := ∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) / (n : ℝ) with hDdef
  set SQ := ∑ n ∈ Finset.Icc 1 N, ((Split8.sqSet n).card : ℝ) / (n : ℝ) with hSQdef
  set OFF := ∑ n ∈ Finset.Icc 1 N, (Split8.offDiag α n).re / (n : ℝ) with hOFFdef
  set S := ∑ n ∈ Finset.Icc 1 N, ‖Split8.cCoef α n‖ ^ 2 / (n : ℝ) with hSdef
  have hSQ1 : 0 ≤ SQ := by
    rw [hSQdef]
    refine Finset.sum_nonneg ?_
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℝ) ≤ ((Split8.sqSet n).card : ℝ) := by positivity
    positivity
  have hSQ2 : SQ ≤ 1 + LN :=
    le_trans (Split8.sqSum_le_Hv N hN1) (DivSum.Hv_le_one_add_log N hN1)
  have hOFF : |OFF| ≤ C₁ := by
    have hconv : OFF = ∑ n ∈ Finset.Icc 1 N, Bridge.offDiag α n / (n : ℝ) := by
      rw [hOFFdef]
      exact Finset.sum_congr rfl fun n hn =>
        congrArg (fun z => z / (n : ℝ)) (hbridge n (Finset.mem_Icc.mp hn).1).symm
    rw [hconv]
    have h := hC₁U U (by linarith)
    rw [show ⌊U⌋₊ = N from hNdef.symm] at h
    exact h
  have hL2 : |LN ^ 2 - L ^ 2| ≤ 2 * Real.log 2 * L := by
    have hab : |LN ^ 2 - L ^ 2| = |LN - L| * |LN + L| := by
      rw [← abs_mul]; ring_nf
    have h2 : |LN - L| ≤ Real.log 2 := by
      rw [abs_le]; constructor <;> linarith
    have h3 : |LN + L| ≤ 2 * L := by
      rw [abs_le]; constructor <;> linarith
    rw [hab]
    calc |LN - L| * |LN + L| ≤ Real.log 2 * (2 * L) :=
          mul_le_mul h2 h3 (abs_nonneg _) hlog2pos.le
      _ = 2 * Real.log 2 * L := by ring
  have hkey : S - L ^ 2 = (2 * D - LN ^ 2) - SQ + OFF + (LN ^ 2 - L ^ 2) := by
    rw [hsplit]; ring
  have hDa := abs_le.mp hD
  have hOFFa := abs_le.mp hOFF
  have hL2a := abs_le.mp hL2
  have hCnonneg : (0 : ℝ) ≤ 2 * C := by linarith
  have h5 : 2 * C * (LN + 1) ≤ 2 * C * (L + 1) := by nlinarith [hLNle, hCnonneg]
  have hub : S - L ^ 2 ≤ (2 * C + C₁ + 1 + 2 * Real.log 2) * (1 + L) := by
    have h1 : 2 * D - LN ^ 2 ≤ 2 * C * (LN + 1) := by linarith [hDa.2]
    have h3 : OFF ≤ C₁ := hOFFa.2
    have h4 : LN ^ 2 - L ^ 2 ≤ 2 * Real.log 2 * L := hL2a.2
    nlinarith [h1, hSQ1, h3, h4, h5, hLnn]
  have hlb : -((2 * C + C₁ + 1 + 2 * Real.log 2) * (1 + L)) ≤ S - L ^ 2 := by
    have h1 : -(2 * C * (LN + 1)) ≤ 2 * D - LN ^ 2 := by linarith [hDa.1]
    have h3 : -C₁ ≤ OFF := hOFFa.1
    have h4 : -(2 * Real.log 2 * L) ≤ LN ^ 2 - L ^ 2 := hL2a.1
    have h8 : -(2 * C * (L + 1)) ≤ -(2 * C * (LN + 1)) := by linarith [h5]
    have hSQ2' : SQ ≤ 1 + L := by linarith
    nlinarith [h1, h8, hSQ1, hSQ2', h3, h4, hLnn]
  have hmain : |S - L ^ 2| ≤ (2 * C + C₁ + 1 + 2 * Real.log 2) * (1 + L) := by
    rw [abs_le]; exact ⟨hlb, hub⟩
  have hSU : lem8Sum α U = S := by
    rw [hSdef, hNdef]
    rfl
  rw [hSU]
  exact hmain

end Dirichlet4

#print axioms Dirichlet4.lem8_explicit
