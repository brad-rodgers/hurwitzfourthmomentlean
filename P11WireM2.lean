import P11Data

/-!
# `p11Data` from the two mass bounds at the **single** threshold `s = sCut T`

`D4.p11Data_of_mass_bounds` (`P11Data.lean` §5) needs the near and far bounds for **every** `s > 0`
and concludes the correspondingly stronger `∀ s` statement.  That form is false
— and the assembly never uses it: `SingleThreshold.
prop11_of_single_threshold` consumes the two conjuncts only at `s = sCut T`, which is also what
`p11Data` as stated in `Theorem1Master.lean` asks for.

So the wiring from "the two mass bounds at `sCut T`" to `p11Data`'s own type was missing: this file
supplies it.  `m2_p11Data_from_mass_bounds_sCut` below has *literally* `D4.p11Data Cσ`'s type, so a
prover of the two conjuncts can replace the `sorry` by
`m2_p11Data_from_mass_bounds_sCut Cσ ⟨C₁, C₂, C₃, h1, h2, h3, T₁, h⟩`.

Nothing analytic happens here: the proof is `p11Data`'s three already-proved conjuncts
(`p11w_nonneg`, `p11_reindex`, and the `∃ S w lam` witnesses) applied at the given bounds.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff

noncomputable section

namespace D4

/-- **`p11Data` from the two mass bounds at `s = sCut T` only.**

`hmass` is `p11Data`'s conjuncts (ii) and (iii) for the canonical data `(p11S, p11w, p11lam)`,
required only at the single threshold `s = sCut T`, with constants independent of `T`.  The
conclusion is `p11Data`'s conclusion with a general `C₀` in `SmoothBump`. -/
theorem p11Data_of_threshold_mass_bounds (Cσ C₀ : ℝ)
    (hmass : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        nearMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
        farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α →
      ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ C₀ σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) := by
  intro α hα hα1 _hirr _h7 mu hirrE
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, T₁, hT₁⟩ := hmass α hα hα1 mu hirrE
  refine ⟨C₁, C₂, C₃, h1, h2, h3, max T₁ 3, ?_⟩
  intro T hT
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTT : T₁ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hN, hF⟩ := hT₁ T hTT
  exact ⟨p11S α T, p11w α T, p11lam α T, p11w_nonneg hα hT3, hN, hF,
    fun θ hθ _ σ hsb => p11_reindex hα hT3 hθ hsb⟩

/-- **The same theorem at `C₀ = 2`**, i.e. with literally `Theorem1Master.p11Data`'s type: the
`SmoothBump` there is `Prop11Asm.SmoothBump θ Cσ 2 σ`. -/
theorem m2_p11Data_from_mass_bounds_sCut (Cσ : ℝ)
    (hmass : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        nearMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
        farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α →
      ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ 2 σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) :=
  p11Data_of_threshold_mass_bounds Cσ 2 hmass

end D4

#print axioms D4.p11Data_of_threshold_mass_bounds
#print axioms D4.m2_p11Data_from_mass_bounds_sCut
