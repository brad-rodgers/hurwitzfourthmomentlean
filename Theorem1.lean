import All
import Hs8D4
import SmoothLem8
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Theorem 1, closed up to Theorem 5, Lemma 3 and Lemma 4

`(1/T) * integral_T^{2T} ||zeta(1/2+it,α)||^4 dt ~ 2 (log T)^2` for `α` fixed in `(0,1)` with a
finite irrationality exponent.

**What is proved here.** `Prop9` is proved (`Prop9Final.prop9_all`) and `Cor6` is proved
(`Cor6.cor6`, from `Theorem5`).  So Theorem 1 depends only on the paper's three analytic inputs
`Theorem5`, `Lemma3`, `Lemma4`, plus `Lemma7Hyp` and `Lemma8Hyp`, which are themselves *proved* in
`Lemma7.lean` and `Lemma8.lean` from Shiu's bound and Vaughan's bound respectively.

`theorem1_of_pieces` is the final assembly with `Prop10` and `Prop11` as the two remaining slots;
They are filled in later in the development (see `Theorem1Master.lean`).
-/

namespace D4

/-- **Theorem 1** from `Theorem5`, `Lemma3`, `Lemma4`, `Lemma7Hyp`, `Lemma8Hyp`, `Prop10`, `Prop11`.
`Prop9` and `Cor6` are supplied here. -/
theorem theorem1_of_pieces
    (h3 : Lemma3) (h5 : Theorem5) (h7 : ∀ α : ℝ, Lemma7Hyp α)
    (h10 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop10 α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_of_components (prop9_all h3 h7) h10 h11
    (fun α hα hα1 _ => cor6 hα hα1 h5)

end D4


