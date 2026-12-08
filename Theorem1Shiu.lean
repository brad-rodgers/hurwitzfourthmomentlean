import Theorem1
import Lemma7FromShiu

/-!
# Theorem 1 with `Lemma7Hyp` discharged by Shiu's theorem

`Theorem1.theorem1_of_pieces` takes `(h7 : ∀ α : ℝ, Lemma7Hyp α)` — the paper's Lemma 7 as a
*global assumption*.  `Lemma7FromShiu.lemma7_from_shiu` proves `Lemma7Hyp α` from Shiu's bound for
every `α ∈ (0,1)` irrational, and that is the only place `h7` is used:
`Prop9Final.prop9_all` applies `h7` at `(α, mu, IrrExp α mu)`.

Two rewrites of the assembly, both with axioms `[propext, Classical.choice, Quot.sound]`:

* `D4.prop9_all_h7weak` / `D4.theorem1_of_pieces_h7weak` — `theorem1_of_pieces` with `h7`
  weakened to `∀ α, 0 < α → α < 1 → Irrational α → Lemma7Hyp α`.  Nothing else changes, so this
  is the minimal edit to the existing interface.
* `D4.prop9_all_shiu` / `D4.theorem1_of_pieces_shiu` — the same, with `ShiuTau` in place of
  `h7` entirely, using `lemma7_from_shiu`.

The remaining slots are the paper's other inputs: `Lemma3`, `Theorem5` (feeding `Cor6`), plus
`Prop10` and `Prop11`.  `Lemma8Hyp` is already discharged from Vaughan's lemma
(`Hs8D4.hs8_of_vaughan`).
-/

namespace D4

/-! ## `theorem1_of_pieces` with the weakened `h7` -/

/-- **Proposition 9** from `Lemma3` and Lemma 7 at the `α` actually used. -/
theorem prop9_all_h7weak (h3 : Lemma3)
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop9 α :=
  fun α hα hα1 _mu hirrExp =>
    prop9_of_irrExp hα hα1 (irrational_of_irrExp hirrExp) h3
      (h7 α hα hα1 (irrational_of_irrExp hirrExp)) hirrExp

/-- **Theorem 1** from `Lemma3`, `Theorem5`, Lemma 7 (at `(0,1)` irrationals only), `Prop10`,
`Prop11`. -/
theorem theorem1_of_pieces_h7weak
    (h3 : Lemma3) (h5 : Theorem5)
    (h7 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Hyp α)
    (h10 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop10 α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_of_components (prop9_all_h7weak h3 h7) h10 h11
    (fun _α hα hα1 _ => cor6 hα hα1 h5)

/-! ## Lemma 7 replaced by Shiu's theorem -/

/-- **Proposition 9** with Lemma 7 replaced by Shiu's theorem. -/
theorem prop9_all_shiu (hshiu : BilinearDivisor.ShiuTau) (h3 : Lemma3) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop9 α :=
  prop9_all_h7weak h3 (lemma7_from_shiu hshiu)

/-- **Theorem 1** from `ShiuTau`, `Lemma3`, `Theorem5`, `Prop10`, `Prop11`.

This is `D4.theorem1_of_pieces` with its `(h7 : ∀ α, Lemma7Hyp α)` hypothesis — the paper's
Lemma 7 — replaced by the theorem it is proved from, `BilinearDivisor.ShiuTau`. -/
theorem theorem1_of_pieces_shiu (hshiu : BilinearDivisor.ShiuTau)
    (h3 : Lemma3) (h5 : Theorem5)
    (h10 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop10 α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_of_pieces_h7weak h3 h5 (lemma7_from_shiu hshiu) h10 h11

end D4
