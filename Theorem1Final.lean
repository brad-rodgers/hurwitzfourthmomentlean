import Theorem1Master
import Theorem1General

/-!
# Theorem 1, conditional on Shiu's bound only

* `theorem1_of_shiu`: `ShiuTau → theorem1_statement` (`α ∈ (0,1)`, Mathlib's `hurwitzZeta`).
* `theorem1_general_of_shiu`: `ShiuTau → theorem1_general_statement` (every `α > 0`, the paper's
  non-periodic `ζ(s,α)`).

Both have axioms `[propext, Classical.choice, Quot.sound]`: Shiu's bound is a hypothesis, not a
`sorry`.  These are the theorems that `Solution.lean` hands to the comparator.
-/

namespace D4

/-- `prop11` of `Theorem1Master`, with the sorried `shiuTau` replaced by a hypothesis.  The proof is
that of `prop11`, `lemma7Full` and `collarSide` there, verbatim. -/
theorem prop11_of_shiu (hshiu : BilinearDivisor.ShiuTau) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α := by
  intro α hα hα1 mu hirr
  obtain ⟨Cσ, hCσ, hBump⟩ := smoothBump
  have hirr' : Irrational α := irrational_of_irrExp hirr
  have h7 : Lemma7Hyp α := lemma7_from_shiu hshiu α hα hα1 hirr'
  exact prop11_of_lemma7Full hα hα1 hCσ hirr' hirr
    (L7FP.lemma7Full_of_shiu hshiu hα (le_of_lt hα1) hirr)
    (collarSide_of_parts (collarSideA_quant hα hα1 hirr' lemma3 h7 hirr)
      (collarSideB α hα hα1 hirr' lemma3 h7 mu hirr)) hBump

theorem theorem1_of_shiu (hshiu : BilinearDivisor.ShiuTau) : theorem1_statement := by
  obtain ⟨C_V, hV⟩ := vaughanLemma
  exact theorem1_reduction hshiu hV lemma3 afe lemma4 (prop11_of_shiu hshiu)

theorem theorem1_general_of_shiu (hshiu : BilinearDivisor.ShiuTau) :
    theorem1_general_statement :=
  theorem1_general_of_restricted (theorem1_of_shiu hshiu)

end D4

/-- info: 'D4.theorem1_of_shiu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms D4.theorem1_of_shiu

/-- info: 'D4.theorem1_general_of_shiu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms D4.theorem1_general_of_shiu
