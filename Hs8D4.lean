import Hs8
import All

/-!
# `hs8` is a theorem, not an assumption

With the *fixed*
`δ = (log T)^{-1/4}` the proof needs the explicit-error form

`hs8 : ∃ C > 0, ∀ U ≥ 1, |lem8Sum α U − (log U)²| ≤ C (1 + log U)`,

because the assumed `Lemma8Hyp α` is only the `∀ε ∃U₀` form.  This file removes the extra
assumption:

* `Dirichlet4.lem8_explicit` (file `Hs8.lean`, over `Lemma8.lean`) is the
  project's own Lemma 8 proof with the `o(log²)` hypothesis replaced by the *constant* bound
  `|∑_{n ≤ U} b(n)/n| ≤ C₁` that its off-diagonal half actually produces; the conclusion is
  exactly `C (1 + log U)`;
* `D4.hs8_of_vaughan` restates it for the `D4` objects (`D4.lem8Sum`,
  `D4.IrrExp`), which are verbatim copies of the `Dirichlet4` ones;
* `D4.hs8_implies_lemma8Hyp` checks that `hs8` implies the assumed `Lemma8Hyp` (so `hs8` can
  replace it, and no statement gets weaker).

So `Prop10 α` may take `hs8` as a hypothesis *derived* from Vaughan's lemma — the one analytic
input `Lemma8Hyp` itself already depends on — rather than as a new assumption.
-/

namespace D4

/-- The `Dirichlet4` and `D4` irrationality-exponent predicates agree (the bodies are identical). -/
theorem irrExp_bridge {α mu : ℝ} (h : IrrExp α mu) : Hurwitz.IrrExp α mu := h

/-- **`hs8` for the `D4` objects**, from the project's Lemma 8 proof. -/
theorem hs8_of_vaughan {C_V : ℝ} (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V)
    (α : ℝ) (hαirr : Irrational α) {mu : ℝ} (hmu : 2 ≤ mu) (hirr : IrrExp α mu) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U) := by
  obtain ⟨C, hC, hCU⟩ := Dirichlet4.lem8_explicit hV α hαirr hmu (irrExp_bridge hirr)
  refine ⟨C, hC, fun U hU => ?_⟩
  exact hCU U hU

/-- **`hs8` implies the assumed `Lemma8Hyp`**: the explicit error `C (1 + log U)` is `o(log²U)`. -/
theorem hs8_implies_lemma8Hyp {α : ℝ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    Lemma8Hyp α := by
  obtain ⟨C, hC, hCU⟩ := h
  intro ε hε
  refine ⟨max 3 (Real.exp (max 1 (4 * C / ε))) + 1, by positivity, ?_⟩
  intro U hU
  have hmax3 : (3 : ℝ) ≤ max 3 (Real.exp (max 1 (4 * C / ε))) := le_max_left _ _
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hUpos : (0 : ℝ) < U := by linarith
  have hexp : Real.exp (max 1 (4 * C / ε)) ≤ U := by
    have h2 : Real.exp (max 1 (4 * C / ε)) ≤ max 3 (Real.exp (max 1 (4 * C / ε))) :=
      le_max_right _ _
    linarith
  have hlogC : 4 * C / ε ≤ Real.log U := by
    have h1 : max 1 (4 * C / ε) ≤ Real.log U := (Real.le_log_iff_exp_le hUpos).mpr hexp
    exact le_trans (le_max_right _ _) h1
  have hexp1 : Real.exp 1 ≤ U := by
    have h1 : Real.exp 1 ≤ Real.exp (max 1 (4 * C / ε)) :=
      Real.exp_le_exp.mpr (le_max_left _ _)
    linarith
  have hlog1 : 1 ≤ Real.log U := (Real.le_log_iff_exp_le hUpos).mpr hexp1
  have hlogpos : 0 < Real.log U := by linarith
  -- `C (1 + log U) ≤ (ε/2) log²U ≤ ε log²U`
  have hCsq : C ≤ (ε / 2) * Real.log U := by
    rw [div_le_iff₀ hε] at hlogC
    nlinarith
  have h1log : 1 + Real.log U ≤ 2 * Real.log U := by linarith
  have hstep : C * (1 + Real.log U) ≤ ε * (Real.log U) ^ 2 := by
    have h2 : C * (1 + Real.log U) ≤ C * (2 * Real.log U) := by
      have := mul_le_mul_of_nonneg_left h1log (le_of_lt hC)
      linarith
    have h3 : C * (2 * Real.log U) = 2 * C * Real.log U := by ring
    have h4 : 2 * C * Real.log U ≤ ε * (Real.log U) ^ 2 := by
      nlinarith [hCsq, hlogpos]
    linarith
  have hbound := abs_le.mp (hCU U hU1)
  have hlog2pos : 0 < (Real.log U) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · linarith [hbound.1, hstep]
  · linarith [hbound.2, hstep]

end D4

#print axioms D4.hs8_of_vaughan
#print axioms D4.hs8_implies_lemma8Hyp
