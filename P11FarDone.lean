import P11FarWire
import FarCakeProof

/-!
# `p11Far` — the far conjunct of Proposition 11, **proved**

The last `sorry` of `Theorem1Master.lean`.  Two halves, both now machine-checked:

* `FarCakeProof.lean` (TARGET A): `D4.farCake` — the dyadic shelling
  `∑_{z ∈ farSet}|ν_{z.2} − ν_{z.1}|^{-3} ≤ (8/3)C(4N)(log 4N)²c₀^{-2} + Q₄·16c₀^{-3}`
  from `Lemma7Full α`, with `C` the `Lemma7Full` constant alone;
* `P11FarWire.lean` (TARGET B): `D4.p11Far_of_farCake` — from that inequality,
  `farMass (p11S)(p11w)(p11lam) T (sCut T) ≤ C₃ δ_T (log T)²/(sCut T)² + 1` with
  `C₃ = 2√2·64·(8/3)·4·16·C + 2√2·64·16·64·(24/α+17) + 1`, free of `T`.

`D4.p11Far_proved` below is the exact statement of `Theorem1Master.p11Far`, so the `sorry` there is
replaced by the one line `:= p11Far_proved`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-- `D4.farCake` in the interface shape of `p11Far_of_farCake`: the witness `C` is carried along, so
that the same constant appears in the cake and in `C₃`. -/
theorem farCake_hyp : ∀ α : ℝ, 0 < α → α < 1 → Lemma7Full α → ∃ C : ℝ, 0 < C ∧ FarCake α C := by
  intro α hα hα1 h7
  obtain ⟨C, hC, T₁, hT₁, hb⟩ := farCake hα hα1.le h7
  exact ⟨C, hC, T₁, fun T hT => hb T hT⟩

/-- **`p11Far`**: the far conjunct of `p11Data`.  The statement is literally
`Theorem1Master.p11Far`'s. -/
theorem p11Far_proved : ∀ α : ℝ, 0 < α → α < 1 → Lemma7Full α → ∀ mu : ℝ, IrrExp α mu →
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
        ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 :=
  p11Far_of_farCake farCake_hyp

#print axioms D4.farCake_hyp
#print axioms D4.p11Far_proved

end D4
