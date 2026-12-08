import Wiring
import Lemma7FromShiu
import Hs8D4

/-!
# Theorem 1 in the paper's own input list

`Wiring.lean` fixes the final shape as

`Lemma3 → Theorem5 → ShortMeanSq → CutoffCompare → Lemma7Hyp → Prop11 → theorem1_statement`.

Two of those slots are now *theorems of the tree*, not assumptions:

* `Lemma7Hyp` — Target B landed: `Lemma7FromShiu.lemma7_from_shiu : BilinearDivisor.ShiuTau →
  ∀ α, 0 < α → α < 1 → Irrational α → Lemma7Hyp α`;
* `Lemma8Hyp` — `Hs8D4.hs8_of_vaughan` + `hs8_implies_lemma8Hyp` give `Lemma8Hyp α` from
  `VaughanLemma C_V`, `Irrational α`, `2 ≤ mu` and `IrrExp α mu`.  `Lemma8Hyp` enters the proof
  only through the paper's (13), i.e. through Target D, so it is discharged *inside* the
  `CutoffCompare` slot here rather than carried as a hypothesis.

What remains is exactly: `Lemma3`, `Theorem5`, `Lemma4`, `VaughanLemma C_V`, `ShiuTau` (the paper's
inputs) plus the three open targets — Target A (`ShortMeanSq`), Target D (`CutoffCompare`) and
Proposition 11.
-/

namespace D4

/-! ## 1. `theorem1_of_components` with the `mu`-hypothesis `2 ≤ mu`

`Statement.theorem1_statement` quantifies `2 ≤ mu`, but `M0.theorem1_of_components` passes an
arbitrary `mu` with `IrrExp α mu` to `Prop10`.  The Vaughan route to Lemma 8 needs `2 ≤ mu`, so the
`Prop10` slot has to carry it.  Nothing else changes. -/

/-- `M0.theorem1_of_components` with `2 ≤ mu` exposed on the `Prop10` slot. -/
theorem theorem1_of_components' 
    (h9 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop9 α)
    (h10 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, 2 ≤ mu → IrrExp α mu → Prop10 α)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α)
    (h6 : ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Cor6 α) :
    theorem1_statement := by
  intro α mu hα0 hα1 hmu hirr
  exact main_case hα0 hα1 (h9 α hα0 hα1 mu hirr) (h10 α hα0 hα1 mu hmu hirr)
    (h11 α hα0 hα1 mu hirr) (h6 α hα0 hα1 (irrational_of_irrExp hirr))

/-! ## 2. Prop11 from a `(log T)^c` bound, `c < 2`, uniformly in `α` -/

/-- `P11Asm.prop11_of_rpow` in the `∀ α` shape the final assembly consumes. -/
theorem prop11_of_rpow_all
    (h : ∀ α : ℝ, 0 < α → α < 1 →
      ∃ c : ℝ, c < 2 ∧ ∃ K : ℝ, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        |(1 / T) * IC α T| ≤ K * (Real.log T) ^ c) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α := by
  intro α hα hα1 _ _
  obtain ⟨c, hc, K, T₀, hT⟩ := h α hα hα1
  exact prop11_of_rpow hc hT

/-! ## 3. The headline: Theorem 1 from the paper's inputs -/

/-- **Theorem 1 from `Lemma3`, `Theorem5`, `Lemma4`, `VaughanLemma` and `ShiuTau`**, with the three
remaining targets as slots.

* `hA` — Target A, the paper's (14) `ShortMeanSq` (Lemma 2 + Lemma 8; the `mu`/`IrrExp` arguments
  are there only so that a proof which needs Lemma 8's Diophantine shape has them, and can be
  ignored otherwise — `Lemma8Hyp α` itself is supplied);
* `hDred` — Target D, the paper's (13): `CutoffCompare` from `Lemma4` and `Lemma8Hyp` (the latter
  is supplied here from Vaughan's bound);
* `h11` — Proposition 11 (`prop11_of_rpow_all` turns a `(log T)^c`, `c < 2`, bound into it; see
  `theorem1_from_paper_inputs_rpow`).

Every other input is discharged: `Prop9` from `Lemma3` + `lemma7_from_shiu` (`ShiuTau`), `Cor6` from
`Theorem5` (`cor6_all`), `Lemma8Hyp` from `VaughanLemma C_V` (`hs8_of_vaughan`,
`hs8_implies_lemma8Hyp`), and the (9)-step from `Theorem5` (`nineStep_of_assumed`). -/
theorem theorem1_from_paper_inputs (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, 2 ≤ mu → IrrExp α mu → Lemma8Hyp α → ShortMeanSq α)
    (hDred : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, 2 ≤ mu → IrrExp α mu →
      Lemma4 → Lemma8Hyp α → CutoffCompare α)
    (h4 : Lemma4) {C_V : ℝ} (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V)
    (hshiu : BilinearDivisor.ShiuTau)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement := by
  refine theorem1_of_components' (prop9_all' h3 (lemma7_from_shiu hshiu))
    (fun α hα hα1 mu hmu hirr => ?_) h11 (cor6_all h5)
  have h8 : Lemma8Hyp α :=
    hs8_implies_lemma8Hyp (hs8_of_vaughan hV α (irrational_of_irrExp hirr) hmu hirr)
  exact prop10_of_theorem5 h5 hα hα1 (hDred α hα hα1 mu hmu hirr h4 h8)
    (hA α hα hα1 mu hmu hirr h8)

/-- **The same with the Proposition 11 slot in the shape §5.1/§5.2 delivers it**: a bound
`|(1/T)∫_T^{2T} Re(A conj B)| ≤ K (log T)^c` with `c < 2`. -/
theorem theorem1_from_paper_inputs_rpow (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, 2 ≤ mu → IrrExp α mu → Lemma8Hyp α → ShortMeanSq α)
    (hDred : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, 2 ≤ mu → IrrExp α mu →
      Lemma4 → Lemma8Hyp α → CutoffCompare α)
    (h4 : Lemma4) {C_V : ℝ} (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V)
    (hshiu : BilinearDivisor.ShiuTau)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 →
      ∃ c : ℝ, c < 2 ∧ ∃ K : ℝ, ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        |(1 / T) * IC α T| ≤ K * (Real.log T) ^ c) :
    theorem1_statement :=
  theorem1_from_paper_inputs h3 h5 hA hDred h4 hV hshiu (prop11_of_rpow_all h11)

/-- **Theorem 1 with `ShiuTau` in place of `Lemma7Hyp` and Lemma 8 still a free slot.**

This is `theorem1_from_paper_inputs` without Vaughan's bound: `Lemma8Hyp α` is a hypothesis of the
`CutoffCompare` reduction.  Use it if Target D's proof wants a form of Lemma 8 other than the one
`Hs8.hs8_of_vaughan` produces. -/
theorem theorem1_from_shiu (h3 : Lemma3) (h5 : Theorem5)
    (hA : ∀ α : ℝ, 0 < α → α < 1 → Lemma8Hyp α → ShortMeanSq α)
    (hDred : ∀ α : ℝ, 0 < α → α < 1 → Lemma4 → Lemma8Hyp α → CutoffCompare α)
    (h4 : Lemma4) (h8 : ∀ α : ℝ, 0 < α → α < 1 → Lemma8Hyp α)
    (hshiu : BilinearDivisor.ShiuTau)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_from_reductions h3 h5 hA hDred h4 h8 (lemma7_from_shiu hshiu) h11

end D4

#print axioms D4.theorem1_of_components'
#print axioms D4.prop11_of_rpow_all
#print axioms D4.theorem1_from_paper_inputs
#print axioms D4.theorem1_from_paper_inputs_rpow
#print axioms D4.theorem1_from_shiu
