import Assumed
import Lemma7

/-!
# Lemma 7 is a theorem, not an assumption

`Lemma7.lean` proves the paper's **Lemma 7** (the near-collision count for
shifted divisor products) as `Dirichlet4.lemma7`, with Shiu's bound `BilinearDivisor.ShiuTau` as
its only analytic input, and is importable next to the rest of the tree.

`Assumed.lean` carries the same statement as `D4.Lemma7Hyp`, because a standalone
file could not import the `Dirichlet4` development.  Its count `D4.lem7Count` is written with `D4.nstar`
where the original uses `Dirichlet4.nStar`; the two definitions are verbatim identical otherwise.
This file proves the bridge

* `D4.lem7Count_eq` — `D4.lem7Count α U c = Dirichlet4.lem7Count α U c` (by `rfl`),

and then discharges the assumption:

* `D4.lemma7_from_shiu` — `BilinearDivisor.ShiuTau → ∀ α, 0 < α → α < 1 → Irrational α →
  Lemma7Hyp α`.

`D4.lemma7_hyp_elim` is the converse transport, for users who import `Lemma7` directly.

Hypotheses used: exactly `ShiuTau`, `0 < α`, `α < 1`, `Irrational α`.  No `IrrExp`, no
`VaughanLemma`; the Diophantine premise on `α` stays where `Lemma7Hyp` puts it (a premise), and
`IrrExp α mu` supplies it at `ρ = max mu 2` (`Lemma7Tool.hexp_of_irrExp`).

No declaration of `Lemma7.lean` clashes with the tree: scanning every
`theorem`/`lemma`/`def`/`instance` of the other files under namespace tracking, the
intersection with `Lemma7.lean`'s 215 declarations is **empty**; and the decisive check is that
`Theorem1Shiu.lean` imports `Theorem1` (hence `All`, hence `Lemma8.lean`) *together with* this
file.
-/

namespace D4

/-! ## The count is the same -/

/-- `D4.lem7Count` and `Dirichlet4.lem7Count` are the same function: the definitions differ only
in the name of the shift `n ↦ n + α` (`D4.nstar` vs `Dirichlet4.nStar`), and both bodies are
identical after unfolding. -/
theorem lem7Count_eq (α U c : ℝ) : lem7Count α U c = Dirichlet4.lem7Count α U c := rfl

/-- The same, as an equality of functions (handy for `rw`). -/
theorem lem7Count_funext : (lem7Count : ℝ → ℝ → ℝ → ℕ) = Dirichlet4.lem7Count := rfl

/-! ## Lemma 7 from Shiu's bound -/

/-- **Lemma 7** (`Lemma7Hyp`) from Shiu's theorem.

`Dirichlet4.lemma7` proves exactly the statement of `D4.Lemma7Hyp` for
`Dirichlet4.lem7Count`; `lem7Count_eq` transports it. -/
theorem lemma7_from_shiu (hshiu : BilinearDivisor.ShiuTau) :
    ∀ (α : ℝ), 0 < α → α < 1 → Irrational α → Lemma7Hyp α := by
  intro α hα hα1 hirr ρ c1 hρ hc1 hexp
  obtain ⟨C, hC, U₀, hU₀, hU⟩ :=
    Dirichlet4.lemma7 hshiu α hα hα1 hirr ρ c1 hρ hc1 hexp
  exact ⟨C, hC, U₀, hU₀, fun U c hU' hc hcα => by
    rw [lem7Count_eq]
    exact hU U c hU' hc hcα⟩

/-- The same at a single `α`, with the hypotheses as named arguments. -/
theorem lemma7_hyp_of_shiu (hshiu : BilinearDivisor.ShiuTau) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α) : Lemma7Hyp α :=
  lemma7_from_shiu hshiu α hα hα1 hirr

/-- **Elimination**: `Lemma7Hyp α`, spelled out for the original `Dirichlet4.lem7Count`, so that a
file importing `Lemma7` rather than `Assumed` can consume it. -/
theorem lemma7_hyp_elim {α : ℝ} (h : Lemma7Hyp α) (ρ c1 : ℝ) (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
      (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
        (Dirichlet4.lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2 := by
  obtain ⟨C, hC, U₀, hU₀, hU⟩ := h ρ c1 hρ hc1 hexp
  exact ⟨C, hC, U₀, hU₀, fun U c hU' hc hcα => by
    rw [← lem7Count_eq]
    exact hU U c hU' hc hcα⟩

end D4

#print axioms D4.lemma7_from_shiu
#print axioms D4.lem7Count_eq
#print axioms D4.lemma7_hyp_elim
