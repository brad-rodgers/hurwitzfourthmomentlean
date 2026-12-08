import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
noncomputable section
namespace M6
open D4

/-- The weighted partial sum `∑_{n ≤ N} ‖c(n)‖²/n`, i.e. `lem8Sum α N`. -/
private noncomputable def wt (α : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ‖cCoef α n‖ ^ 2 / (n : ℝ)

private lemma lem8Sum_eq_sum' (α U : ℝ) :
    lem8Sum α U = ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ) := rfl

private lemma wt_eq_lem8Sum (α : ℝ) (N : ℕ) : wt α N = lem8Sum α (N : ℝ) := by
  unfold wt
  rw [lem8Sum_eq_sum']
  congr 1
  simp

/-- **Abel summation.**  `∑_{n ≤ N} ‖c(n)‖² = (N+1)·wt N − ∑_{j ≤ N} wt j`. -/
private lemma abel (α : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖cCoef α n‖ ^ 2)
      = ((N : ℝ) + 1) * wt α N - ∑ j ∈ Finset.range (N + 1), wt α j := by
  induction N with
  | zero => simp [wt]
  | succ m ih =>
    have hsplit : (∑ n ∈ Finset.Icc 1 (m + 1), ‖cCoef α n‖ ^ 2)
        = (∑ n ∈ Finset.Icc 1 m, ‖cCoef α n‖ ^ 2) + ‖cCoef α (m + 1)‖ ^ 2 := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hwt : wt α (m + 1) = wt α m + ‖cCoef α (m + 1)‖ ^ 2 / ((m : ℝ) + 1) := by
      unfold wt
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      push_cast
      ring
    have hrange : (∑ j ∈ Finset.range (m + 1 + 1), wt α j)
        = (∑ j ∈ Finset.range (m + 1), wt α j) + wt α (m + 1) := Finset.sum_range_succ _ _
    have hmpos : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hsplit, ih, hwt, hrange, hwt]
    push_cast
    field_simp
    ring

/-- `∑_{j=1}^N log j = log N!`. -/
private lemma sum_log_eq (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, Real.log (j : ℝ)) = Real.log ((N.factorial : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring

/-- `∑_{j=1}^N log(N/j) ≤ N`, the Stirling lower bound for `log N!`. -/
private lemma sum_log_div_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (j : ℝ))) ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hstep : (∑ j ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (j : ℝ)))
      = ∑ j ∈ Finset.Icc 1 N, (Real.log N - Real.log (j : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj1)
    rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hjpos)]
  have hrewrite : (∑ j ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (j : ℝ)))
      = (N : ℝ) * Real.log N - Real.log ((N.factorial : ℕ) : ℝ) := by
    rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, ← sum_log_eq, Nat.card_Icc]
    simp
  rw [hrewrite]
  have hst := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith

/-- `∑_{j=1}^N (log j)² ≥ N (log N)² − 2 N log N`. -/
private lemma sum_log_sq_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * (Real.log N) ^ 2 - 2 * (N : ℝ) * Real.log N
      ≤ ∑ j ∈ Finset.Icc 1 N, (Real.log (j : ℝ)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      (Real.log N) ^ 2 - 2 * Real.log N * Real.log ((N : ℝ) / (j : ℝ))
        ≤ (Real.log (j : ℝ)) ^ 2 := by
    intro j hj
    have hj1 : (1 : ℕ) ≤ j := (Finset.mem_Icc.1 hj).1
    have hjN : j ≤ N := (Finset.mem_Icc.1 hj).2
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hjN' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
    have hdiv : Real.log ((N : ℝ) / (j : ℝ)) = Real.log N - Real.log (j : ℝ) :=
      Real.log_div (ne_of_gt hNpos) (ne_of_gt hjpos)
    have hy : 0 ≤ Real.log ((N : ℝ) / (j : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hjpos]; linarith
    rw [hdiv]
    nlinarith [sq_nonneg (Real.log (j : ℝ))]
  have hsum : (∑ j ∈ Finset.Icc 1 N,
        ((Real.log N) ^ 2 - 2 * Real.log N * Real.log ((N : ℝ) / (j : ℝ))))
      = (N : ℝ) * (Real.log N) ^ 2
        - 2 * Real.log N * (∑ j ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (j : ℝ))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
    simp
  have hbound : (N : ℝ) * (Real.log N) ^ 2 - 2 * (N : ℝ) * Real.log N
      ≤ ∑ j ∈ Finset.Icc 1 N,
          ((Real.log N) ^ 2 - 2 * Real.log N * Real.log ((N : ℝ) / (j : ℝ))) := by
    rw [hsum]
    have := sum_log_div_le N hN
    nlinarith [hlogN]
  exact le_trans hbound (Finset.sum_le_sum hterm)

/-- **The unweighted coefficient bound.**  From the *explicit* Lemma-8 error
`|lem8Sum α U - (log U)²| ≤ C(1 + log U)` (the `hs8` form), the *unweighted* sum satisfies
`∑_{n ≤ N} ‖c(n)‖² ≤ C'·N·(1 + log N)`.  This is the input the near-diagonal part of the dual
mean square needs; the `∀ε∃U₀` form of `Lemma8Hyp` does **not** suffice (it loses a factor
`log N`). -/
theorem sum_sq_le {α : ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs8 : ∀ U : ℝ, 1 ≤ U → |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, ‖cCoef α n‖ ^ 2) ≤ C' * (N : ℝ) * (1 + Real.log N) := by
  refine ⟨4 + 3 * C, by linarith, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  -- upper bound for `wt N`
  have hAup : wt α N ≤ (Real.log N) ^ 2 + C * (1 + Real.log N) := by
    rw [wt_eq_lem8Sum]
    have h := (abs_le.1 (hs8 (N : ℝ) hN1)).2
    linarith
  -- lower bound for each `wt j`, j ≥ 1
  have hAlow : ∀ j ∈ Finset.Icc 1 N,
      (Real.log (j : ℝ)) ^ 2 - C * (1 + Real.log (j : ℝ)) ≤ wt α j := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj).1
    rw [wt_eq_lem8Sum]
    have h := (abs_le.1 (hs8 (j : ℝ) hj1)).1
    linarith
  -- `∑_{j ≤ N} wt j = ∑_{j ∈ Icc 1 N} wt j` (the `j = 0` term vanishes)
  have hrange : (∑ j ∈ Finset.range (N + 1), wt α j) = ∑ j ∈ Finset.Icc 1 N, wt α j := by
    have h0 : wt α 0 = 0 := by simp [wt]
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
    have hins : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnot, h0, zero_add]
  -- the `1 + log j` mass
  have hconemass : (∑ j ∈ Finset.Icc 1 N, (1 + Real.log (j : ℝ)))
      ≤ (N : ℝ) * (1 + Real.log N) := by
    have hterm : ∀ j ∈ Finset.Icc 1 N, (1 + Real.log (j : ℝ)) ≤ 1 + Real.log N := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj).1
      have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj).2
      have := Real.log_le_log (by linarith) hjN
      linarith
    calc (∑ j ∈ Finset.Icc 1 N, (1 + Real.log (j : ℝ)))
        ≤ ∑ _j ∈ Finset.Icc 1 N, (1 + Real.log N) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (1 + Real.log N) := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp
          ring
  have hlogsq := sum_log_sq_ge N hN
  -- lower bound for the `j`-sum
  have hlow : (N : ℝ) * (Real.log N) ^ 2 - 2 * (N : ℝ) * Real.log N
        - C * ((N : ℝ) * (1 + Real.log N))
      ≤ ∑ j ∈ Finset.Icc 1 N, wt α j := by
    have h1 : (∑ j ∈ Finset.Icc 1 N,
        ((Real.log (j : ℝ)) ^ 2 - C * (1 + Real.log (j : ℝ))))
        = (∑ j ∈ Finset.Icc 1 N, (Real.log (j : ℝ)) ^ 2)
          - C * (∑ j ∈ Finset.Icc 1 N, (1 + Real.log (j : ℝ))) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : (∑ j ∈ Finset.Icc 1 N,
        ((Real.log (j : ℝ)) ^ 2 - C * (1 + Real.log (j : ℝ))))
        ≤ ∑ j ∈ Finset.Icc 1 N, wt α j := Finset.sum_le_sum hAlow
    have h3 : (N : ℝ) * (Real.log N) ^ 2 - 2 * (N : ℝ) * Real.log N
          - C * ((N : ℝ) * (1 + Real.log N))
        ≤ ∑ j ∈ Finset.Icc 1 N,
            ((Real.log (j : ℝ)) ^ 2 - C * (1 + Real.log (j : ℝ))) := by
      rw [h1]
      have := mul_le_mul_of_nonneg_left hconemass hC
      linarith
    linarith
  -- assemble
  have key : (∑ n ∈ Finset.Icc 1 N, ‖cCoef α n‖ ^ 2)
      ≤ (4 + 3 * C) * (N : ℝ) * (1 + Real.log N) := by
    rw [abel α N, hrange]
    have h1 : ((N : ℝ) + 1) * wt α N
        ≤ ((N : ℝ) + 1) * ((Real.log N) ^ 2 + C * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left hAup (by linarith)
    have hnumsq : (Real.log N) ^ 2 ≤ (N : ℝ) * (1 + Real.log N) := by
      have hlog_le : Real.log N ≤ (N : ℝ) := by
        calc Real.log N ≤ Real.log (Real.exp (N : ℝ)) := by
              rw [Real.log_exp]; linarith [Real.log_le_self (le_of_lt hNpos)]
          _ = (N : ℝ) := Real.log_exp (N : ℝ)
      nlinarith [hlogN, hlog_le, hN1]
    have hC2N : C * (2 * (N : ℝ) + 1) * (1 + Real.log N)
        ≤ C * (3 * (N : ℝ)) * (1 + Real.log N) := by
      have hpos : (0 : ℝ) ≤ 1 + Real.log N := by linarith
      have hle : C * (2 * (N : ℝ) + 1) ≤ C * (3 * (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        linarith
      exact mul_le_mul_of_nonneg_right hle hpos
    nlinarith [h1, hlow, hnumsq, hC2N, hlogN, hN1, hC]
  exact key

/-! ## Axiom check -/
#print axioms M6.sum_sq_le
#print axioms M6.abel

end M6
