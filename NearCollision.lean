import Assemble
import P0
import BudgetShift
import DyadicBudget
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# `NearCollisionSum`, from Lemma 7 and the dyadic budget

Everything is in place except the purely arithmetic summation `dyadic_budget_sum'`, which enters as
the hypothesis `hbud`.  The chain is

`nearCollisionSum_reindex` → `window_budget'` per window → `hbud`.

`hdioph` is the homogeneous Diophantine lower bound that `Lemma7Hyp` needs; `Lemma7Tool.lean` builds
it from the target's `IrrExp`.
-/

namespace D4

/-- `cutN T ≥ 1` for `T ≥ 3`. -/
theorem one_le_cutN {T : ℝ} (hT : 3 ≤ T) : 1 ≤ cutN T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogT : Real.log T ≤ T := Real.log_le_self (le_of_lt hT0)
  have hmono : T ^ (-(1 / 4 : ℝ)) ≤ (Real.log T) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlogpos hlogT (by norm_num)
  have hpow : T * T ^ (-(1 / 4 : ℝ)) = T ^ (3 / 4 : ℝ) := by
    have h := Real.rpow_add hT0 (1 : ℝ) (-(1 / 4 : ℝ))
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hge1 : (1 : ℝ) ≤ T ^ (3 / 4 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (3 / 4 : ℝ) := (Real.one_rpow _).symm
      _ ≤ T ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hT1 (by norm_num)
  unfold cutN delta
  calc (1 : ℝ) ≤ T ^ (3 / 4 : ℝ) := hge1
    _ = T * T ^ (-(1 / 4 : ℝ)) := hpow.symm
    _ ≤ T * (Real.log T) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hT0)
    _ = (Real.log T) ^ (-(1 / 4 : ℝ)) * T := mul_comm _ _

/-- **`NearCollisionSum` from Lemma 7 and the dyadic budget.** -/
theorem nearCollisionSum_of_budget {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h7 : Lemma7Hyp α)
    (hd : ∃ ρ c1 : ℝ, 1 < ρ ∧ 0 < c1 ∧
      ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|)
    (hbud : ∀ {T C₀ U₀ C : ℝ}, 3 ≤ T → 1 ≤ C₀ → 6 * C₀ * delta T ≤ α → 3 ≤ U₀ →
      (Real.log U₀) ^ (-(10 : ℝ)) ≤ α → 0 < C → ∀ J : ℕ,
      2 * cutN T ≤ (2 : ℝ) ^ J → (2 : ℝ) ^ J ≤ 4 * cutN T →
      ∑ k ∈ Finset.range (J + 1),
          (2 / (2 : ℝ) ^ k) *
            (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T))
                ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))))
              * (max U₀ ((2 : ℝ) ^ (k + 2))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2)
        ≤ 4096 * C * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2)) :
    NearCollisionSum α := by
  obtain ⟨ρ, c1, hρ, hc1, hexp⟩ := hd
  obtain ⟨C, hC, U₀, hU₀3, hU₀α, hU₀est⟩ := lemma7_budget hα h7 hρ hc1 hexp
  refine ⟨65536 * C * (1 + U₀ * (Real.log U₀) ^ 2), ?_, ?_⟩
  · have hlogU₀ : (0 : ℝ) < Real.log U₀ := Real.log_pos (by linarith)
    have h1 : (0 : ℝ) < 1 + U₀ * (Real.log U₀) ^ 2 := by nlinarith [sq_nonneg (Real.log U₀)]
    exact mul_pos (mul_pos (by norm_num) hC) h1
  intro T C₀ hT hC₀ h6
  have hT0 : (0 : ℝ) < T := by linarith
  have hXpos : 0 < cutN T := cutN_pos (by linarith)
  have hX1 : 1 ≤ cutN T := one_le_cutN hT
  -- `C₀/T ≤ log 2`
  have hC₀T : C₀ / T ≤ Real.log 2 := by
    have hdpos : 0 < delta T := by
      unfold delta
      exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
    have h6' : C₀ ≤ α / (6 * delta T) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hstep : C₀ / T ≤ (α / (6 * delta T)) / T :=
      div_le_div_of_nonneg_right h6' (le_of_lt hT0)
    have heq : (α / (6 * delta T)) / T = α / (6 * cutN T) := by
      unfold cutN
      field_simp
    have hle : α / (6 * cutN T) ≤ α / 6 := by
      apply div_le_div_of_nonneg_left (le_of_lt hα) (by norm_num)
      nlinarith [one_le_cutN hT]
    have hle2 : α / 6 ≤ (1 : ℝ) / 6 := by
      apply div_le_div_of_nonneg_right (le_of_lt hα1) (by norm_num)
    have hlog2 : (1 : ℝ) / 6 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    linarith
  obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic_J hX1
  change (∑ p ∈ nearBox α (cutN T), ∑ p' ∈ (nearBox α (cutN T)).filter (nearC α C₀ T p),
      ampW α (cutN T) p * ampW α (cutN T) p')
    ≤ 65536 * C * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2)
  rw [nearCollisionSum_reindex hα hXpos hC₀T hJ1]
  calc ∑ k ∈ Finset.range (J + 1),
        ∑ p ∈ dyadWin α (cutN T) k,
          ∑ p' ∈ (dyadNbr α (cutN T) k).filter (nearC α C₀ T p),
            ampW α (cutN T) p * ampW α (cutN T) p'
      ≤ ∑ k ∈ Finset.range (J + 1),
          (2 / (2 : ℝ) ^ k) *
            (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * cutN T))
                ((Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ (-(10 : ℝ))))
              * (max U₀ ((2 : ℝ) ^ (k + 3))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact window_budget' hα (le_of_lt hα1) hXpos le_rfl hT hC₀ h6 hC hU₀3 hU₀α
          (fun U c hU hc hcα => hU₀est U c hU hc hcα) k
    _ ≤ ∑ k ∈ Finset.range (J + 1),
          (2 / (2 : ℝ) ^ k) *
            ((16 * C) * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T))
                ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))))
              * (max U₀ ((2 : ℝ) ^ (k + 2))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2) := by
        refine Finset.sum_le_sum fun k _ => budget_term_shift (C₀ := C₀) (T := T) (U₀ := U₀)
          (C := C) (by positivity) hU₀3 (by linarith) (by linarith) k
    _ ≤ 4096 * (16 * C) * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2) :=
        hbud hT hC₀ h6 hU₀3 hU₀α (by linarith) J hJ1 hJ2
    _ = 65536 * C * (1 + U₀ * (Real.log U₀) ^ 2) *
          (1 + C₀ * delta T * (Real.log T) ^ 2) := by ring

/-- **`NearCollisionSum`, proved.**  From the assumed Lemma 7 and the target's irrationality
exponent (via the homogeneous Diophantine bound `hd`). -/
theorem nearCollisionSum {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h7 : Lemma7Hyp α)
    (hd : ∃ ρ c1 : ℝ, 1 < ρ ∧ 0 < c1 ∧
      ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    NearCollisionSum α :=
  nearCollisionSum_of_budget hα hα1 h7 hd
    (fun hT hC₀ h6 hU₀ hU₀α hC J hJ1 hJ2 =>
      dyadic_budget_sum hα (le_of_lt hα1) hT hC₀ h6 hU₀ hU₀α hC J hJ1 hJ2)

/-- **`NearCollisionSum` from the target's own Diophantine hypothesis.**  `IrrExp α mu` supplies
the homogeneous bound `hd` with `ρ = max mu 2 > 1` (`exists_hexp_of_irrExp`), so no separate
irrationality exponent is needed. -/
theorem nearCollisionSum_of_irrExp {α mu : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (h7 : Lemma7Hyp α) (hirr : IrrExp α mu) : NearCollisionSum α :=
  nearCollisionSum hα hα1 h7 (exists_hexp_of_irrExp hirr)

end D4
