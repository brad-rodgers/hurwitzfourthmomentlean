import P11WireM2
import SingleThreshold

/-!
# The endgame for Proposition 11, with the minimal remaining interface

`Prop11Asm`'s assembly wants the near/far bounds for every `s > 0` (impossible), and
`Theorem1Master.p11Data` wants them at `s = sCut T` for the canonical data but is phrased with the
six hypotheses of the master file.  This file removes everything that is not needed: **`Prop11 α`
follows from the collar, the bump, and the two mass bounds at `s = sCut T` alone** (plus `Lemma7Hyp`,
which the canonical-data route needs to produce its near bound, and which is itself an input of the
master file).  No `sorry`-tainted declaration is used, so the axiom list is the ordinary one.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff

noncomputable section

namespace D4

/-- **`Prop11` from the collar plus the two mass bounds at `s = sCut T`.**  This is the shortest
path from the remaining `p11Data` work to the master file: no `∀ s` form, no `p11Data` at the level
of the master theorem. -/
theorem m2_prop11_of_threshold_mass_bounds {α : ℝ} {Cσ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hCσ : 0 < Cσ)
    (hBump : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∃ σ : ℝ → ℝ, Prop11Asm.SmoothBump θ Cσ 2 σ)
    (hCollar : Prop11Asm.CollarSide α) (_h7 : Lemma7Hyp α)
    (hmass : ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        nearMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
        farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1) :
    Prop11 α := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, T₁, hT₁⟩ := hmass
  refine prop11_of_single_threshold hα hCσ h1 h2 h3 hCollar hBump ⟨max T₁ 3, ?_⟩
  intro T hT
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hN, hF⟩ := hT₁ T hT1
  exact ⟨p11S α T, p11w α T, p11lam α T, p11w_nonneg hα hT3, hN, hF,
    fun θ hθ _ σ hsb => p11_reindex hα hT3 hθ hsb⟩

end D4

#print axioms D4.m2_prop11_of_threshold_mass_bounds
