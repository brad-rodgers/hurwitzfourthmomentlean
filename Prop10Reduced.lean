import Prop10Err
import Cor6

/-!
# Proposition 10, reduced to the dual mean square

`Prop10Err.prop10_of_dualMS'` proves `Prop10 α` from `Theorem5`, `Cor6 α` and `DualMS α`.  Since
`Cor6` is itself proved (`Cor6.lean`, from `Theorem5` alone), the `Cor6` hypothesis is discharged
here: Proposition 10 depends on `Theorem5` and `DualMS α` and nothing else.

`DualMS α` is the remaining gap — the mean square of the dual Dirichlet polynomial at the
`t`-dependent cutoff `Mf T t = (t/2π)²/(δ_T T)`:
`(1/T)∫_T^{2T}‖DualDP α (Mf T t) t‖² = (log T)²(1+o(1))`.  It must be two-sided, because
`‖DualDP‖` is not monotone in the cutoff.  Its diagonal is governed by `lem8Sum` (`smoothDiag`),
whose `(1+o(1))(log M)²` form is proved (`Prop10Dual.smooth_diag_dualCut`,
`SmoothLem8.smooth_lem8_cutoff`); what is missing is the off-diagonal identification.
-/

namespace D4

theorem prop10_of_DualMS (h5 : Theorem5) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hD : DualMS α) : Prop10 α :=
  prop10_of_dualMS' h5 hα hα1 (cor6 hα hα1 h5) hD

end D4

#print axioms D4.prop10_of_DualMS
