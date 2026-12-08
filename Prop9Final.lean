import Prop9Components
import NearCollision
import Diag
import ZeroBox
import NuReindex
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 9, proved

`prop9_of_components` (`Prop9Components.lean`) is the ε-argument.  Everything it takes as
a hypothesis is a theorem here:

* `NearCollisionSum α` — `nearCollisionSum_of_irrExp`, from Lemma 7 and the target's `IrrExp`;
* `∑_{nearBox} ampW² = ½(log Y)² + O(1+log Y)` — `nearBox_ampW_sq`, from `ShiftedDivisorSum`;
* `sqNear α Y ≤ 1/α² + 2` — `sqNear_le_alpha`;
* `(1/T)∫‖A0‖² = O_α(log T)` — `A0_mean_square`;
* `A1` as a sum over distinct `ν` — `A1_eq_nuSum`;
* the diagonal over distinct `ν` — `nuDiag_eq`;
* the value/index near-collision identity — `nuNear_eq_pairNear'`.

So Proposition 9 holds for every `α ∈ (0,1)` with a finite irrationality exponent.
-/

namespace D4

/-- **Proposition 9**, from the assumed Lemma 3 and Lemma 7 and the target's irrationality exponent. -/
theorem prop9_of_irrExp {α mu : ℝ} (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (h3 : Lemma3) (h7 : Lemma7Hyp α) (hirrExp : IrrExp α mu) : Prop9 α :=
  prop9_of_components hα hα1 hirr h3
    (nearCollisionSum_of_irrExp hα hα1 h7 hirrExp)
    (nearBox_ampW_sq hα (shiftedDivisorSum hα hα1))
    (fun Y hY => sqNear_le_alpha hα Y hY)
    (A0_mean_square hα hα1 h3)
    (fun T t => A1_eq_nuSum hα hirr T t)
    (fun X => nuDiag_eq hα hirr X)
    (fun X C₀ T hX => nuNear_eq_pairNear' hα hirr hX)

/-- **Proposition 9 for every `α` with a finite irrationality exponent**, with Lemma 7 a global
assumption (it is proved in `Lemma7.lean`). -/
theorem prop9_all (h3 : Lemma3) (h7 : ∀ α : ℝ, Lemma7Hyp α) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop9 α :=
  fun α hα hα1 mu hirrExp =>
    prop9_of_irrExp hα hα1 (irrational_of_irrExp hirrExp) h3 (h7 α) hirrExp

end D4

#print axioms D4.prop9_of_irrExp
#print axioms D4.prop9_all
