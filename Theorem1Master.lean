import WiringShiu
import ShortMeanSqCap
import CutoffCompare
import SingleThreshold
import CollarSide
import P11Layer
import NearAbsorb
import P11Assemble
import FarCakeProof
import P11FarWire
import M1FreezeResidual
import FarCakeClose
import Prop11Asm
import SigmaFourier
import SigmaToolkit
import CollarSideBProof
import Lemma7FullProof
import VaughanProof
import Lemma3Proof
import AfeAssembly

/-!
# Theorem 1 of Heap–Rodgers–Sahay: the whole proof in one file

**Theorem 1.** For a fixed irrational `α` with finite irrationality exponent,
`(1/T)∫_T^{2T} ‖ζ(1/2+it,α)‖⁴ dt ∼ 2(log T)²`.

The statement here is `D4.theorem1_statement` (`Statement.lean`), with `α` in `(0,1)`.  The paper's
statement for every `α > 0` is `D4.theorem1_general_statement` (`Theorem1General.lean`), derived
from this one by `theorem1_general_of_restricted`.

## Status (December 2026)

Every input below is **proved** except `shiuTau` (Shiu's divisor bound in short progressions), which
is kept as a documented assumption.  So the one `sorry` in this file is `shiuTau`.

* `theorem1_reduction` proves `theorem1_statement` from the inputs, taken as arguments.  Its axioms
  are `[propext, Classical.choice, Quot.sound]`, guarded by `#guard_msgs`.
* `theorem1_unconditional` plugs in the theorems of §1, so its only `sorry` is `shiuTau`.
* The **sorry-free** form, with Shiu's bound as a hypothesis, is in `Theorem1Final.lean`:
  `D4.theorem1_of_shiu` and `D4.theorem1_general_of_shiu`.  `Challenge.lean` and `Solution.lean`
  package these for the comparator.

## The inputs

| # | name here | what it is | status |
|---|---|---|---|
| 1 | `shiuTau` | Shiu's divisor bound in short progressions | **assumed** (`sorry`) |
| 2 | `vaughanLemma` | Vaughan's upper-bound lemma | proved, `VaughanProof.lean` |
| 3 | `afe` | Theorem 5, the approximate functional equation for `ζ²` | proved, `AfeAssembly.lean` (modules `Afe*`) |
| 4 | `lemma3` | mean value with Beurling–Selberg majorants | proved, `Lemma3Proof.lean` |
| 5 | `lemma4` | mean value with `t`-dependent coefficients, corrected form | proved from `lemma3` |
| 5b | `lemma7Full` | the paper's Lemma 7 without the `c ≤ α` cap | proved from `shiuTau`, `Lemma7FullProof.lean` |
| 7a | `collarSideB` | the `B`-half of Prop 11's collar | proved, `CollarSideBProof.lean` |

Prop 10's (13) is `CutoffCompare.cutoffCompare`, and Prop 11's bump is `smoothBump` below.  Both
are proved.

## Dependency graph

```
   (4) Lemma3 ─┬─> Prop9 ─────────────────┐
               └─> ShortMeanSq (14) ───────┤
                                           ├─> Prop10 ─┐
   (5) Lemma4 ──> (6) CutoffCompare (13) ──┘           │
   (2) Vaughan ──> Lemma8 ──> (14), (13)               ├─> Theorem 1
   (3) AFE ──────> Cor6, (9)-step ──> Prop10 ──────────┤
   (1) Shiu ─────> Lemma7 ──> Prop9 ───────────────────┤
                                        (7) Prop11 ───┘
```

`Lemma7` and `Lemma8` are proved here from (1) and (2) (`Lemma7FromShiu.lemma7_from_shiu`,
`Hs8D4.hs8_of_vaughan`).  `ShortMeanSq` (14) is proved from (4) plus `Lemma8`
(`ShortMeanSqCap.shortMeanSq_of_Lemma3_and_Lemma8Hyp`).

Some docstrings below predate the proofs of the inputs.  The status lines above are current.
-/

open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 1. The nine inputs -/

/-! ### (1) Shiu's bilinear divisor bound -/

/-- **Input 1 — `BilinearDivisor.ShiuTau`.**  Shiu's bound for bilinear forms in the divisor
problem, as used for Lemma 7.  Its statement is formalised (`BilinearDivisor`), so
this is a `sorry` only in the sense that the statement is carried as a hypothesis here rather than
imported as a theorem.

Used at: `lemma7_from_shiu`.  Nothing else in this file touches it. -/
theorem shiuTau : BilinearDivisor.ShiuTau := by sorry

/-! ### (2) Vaughan's upper-bound lemma -/

/-- **Input 2 — `VaughanLemma C_V`** for some `C_V > 0`.  Vaughan's upper-bound estimate
(Vaughan, *The Hardy–Littlewood method*, Lemma 2.2), the only
input to Lemma 8.

**Proved** in `VaughanProof.lean` (`D4.vaughanLemma_proof`, with explicit constant `C_V = 24`): a
block bound over blocks of `q` consecutive `n` via the residue bijection (namespace `Vaughan`), and
the two cases `q ≤ 2X`, `q > 2X` (namespace `VaughanPartC`).

Used at: `hs8_of_vaughan`, hence Lemma 8, hence `ShortMeanSq` (14) and `CutoffCompare` (13), and
`collarSideB`. -/
theorem vaughanLemma : ∃ C_V : ℝ, _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V :=
  vaughanLemma_proof

/-! ### (3) Theorem 5 — the approximate functional equation -/

/-- **Input 3 — `Theorem5`**, the paper's approximate functional equation for `ζ(s,α)²` on the
critical line, uniform on `α ∈ [α₀,1]`, error `O_ε(N^{-1/2+ε})` for any `N M = (t/2π)²`.

Provenance: paper §2.2 (via Mellin inversion and a contour shift); textbook Titchmarsh Ch. 4 /
Iwaniec–Kowalski Thm 5.3.  **This is the largest single piece of analysis in the project**: the pin
has `Γ` but no Stirling asymptotics in vertical strips, no Euler–Maclaurin, and no residue theorem
(`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` requires `ContinuousOn`
on the whole closed rectangle, so it cannot cross a pole).

**Proved** in `AfeAssembly.lean` (`D4.AFE.afe_proof`), through the modules `AfeMellin` …
`AfeLine` (pieces P1–P10).  Route: Mellin inversion of `DP` and `DualDP`
(P4, P5); shift of the `DP` integral to `Re w = c < −1/2` past both poles (P9); and on that line the
functional equation (P7) with `χ(s+w) ≈ χ(s)(t/2π)^{−w}` (P8) matches it with the `DualDP` integral.

Used at: `cor6_all` (Corollary 6), `nineStep_of_assumed` (the (9)-step), hence `Prop10`. -/
theorem afe : Theorem5 := AFE.afe_proof

/-! ### (4) Lemma 3 — mean value via Fejér and Jackson kernels -/

/-- **Input 4 — `Lemma3`.**  The mean-value theorem for `∑ a_i e^{iλ_i t}` over `[aT,bT]`.
**Proved** in `Lemma3Proof.lean` (`D4.lemma3_proof`, with `K = 1280`), so no `sorry` here.

The proof does not use Beurling–Selberg/Vaaler majorants.  It sandwiches `1_{[a,b]}` between
explicit, compactly Fourier-supported weights built from the **Fejér** (triangle) and **Jackson**
kernels: the diagonal terms give `(b − a)∑|a_i|²` up to an error `O(C⁻¹∑|a_i|²)`, and the
off-diagonal terms survive only for `|λ_i − λ_j| ≤ C/T`.  The statement in `Assumed.lean` is
general: frequencies need **not** be distinct, and the constant is quantified inside (`∃ K`).

History: until the integral in `Assumed.lean`'s `Lemma3` was parenthesised, `- (b − a)∑‖a_i‖²`
was parsed *inside* `∫`, and that wording is false; so before the fix
`theorem1_reduction` held vacuously.

Used at: `Prop9`, `ShortMeanSq` (14) — via `M1.meanSq_shortDirichlet`, the sharp form; the
hypothesis-free `lemma2_short` is *not* usable at `N = δ_T T` (`ShortMeanSqCap`'s
`lemma2_short_relFactor_unbounded`) — and `CutoffCompare` (13) through `Lemma8Hyp`'s diagonal. -/
theorem lemma3 : Lemma3 := lemma3_proof

/-! ### (5) Lemma 4 — mean value with `t`-dependent coefficients -/

/-- **Input 5 — `Lemma4`**, in the restricted form in which it is **provable from `lemma3`**.

`M1FreezeResidual.lemma4_TN_of_lemma3` proves this statement outright from `Lemma3` alone — the
freezing argument: freeze at `t = aT`, use the constant-coefficient mean value theorem on the frozen
part, and `FreezeResidual` (FTC + Cauchy–Schwarz + Tonelli) on the remainder.  Neither Iwaniec's
Cor. 13.3 nor Hilbert's inequality is needed.  So this is no longer a cited input: it is `lemma3` in
disguise.

The statement is restricted to `1 ≤ a`, `b ≤ 2a`, `b − a ≤ 1` with the regularity the freezing proof
needs; that covers the only use (`CutoffCompare.cc_lemma4_apply` at `(a,b) = (1,2)`).  See
`Assumed.lean`'s docstring for why the old unrestricted `(T+N)` form was false. -/
theorem lemma4 : Lemma4 := lemma4_TN_of_lemma3 lemma3


/-! ### (5b) Lemma 7 without the `c ≤ α` cap -/

/-- **Input 5b — the paper's Lemma 7 as stated**, with no upper bound on `c`: for `α ∈ (0,1]` with a
finite irrationality exponent and every width `c ∈ [(log U)^{-10}, 2U]`,
`lem7Count α U c ≤ C c U (log U)²`.

**Proved** in `Lemma7FullProof.lean` (`D4.L7FP.lemma7Full_of_shiu`) from `shiuTau`, so this theorem
carries no `sorry` of its own but depends on that documented assumption.  The two ranges are glued by
`Uncapped.lemma7_full_of_dioph`:
* `c ≤ α` is `Lemma7Hyp α`, from `lemma7_from_shiu`;
* `α ≤ c ≤ 2U` is `Uncapped.Lemma7Mid α`, proved as `L7FP.lemma7Mid_of_shiu`: quadruples whose
  smaller plain product is below `P = A·c` are counted crudely (`Uncapped.card_pairs_le`), and the
  rest lie in net windows `(b, 2b]` with `b > P/4`, where Theorem 1.1
  (`NearCollisions.main_theorem_of_shiu`) applies with `δ = c`.
The cap `c ≤ α` of `Dirichlet4.lemma7` is an artefact of its windowing, not of the mathematics.
(The route through `ShiftedNearColl C`, `Lemma7.lean:4452`, is unusable: that proposition is false
for every `C`, e.g. at `M = 1`, where its right-hand side is `0`.)

This is the paper's own Lemma 7, not an extra
hypothesis.  `Lemma7Full` is this statement; `lemma7Hyp_of_full` shows it implies the capped form. -/
theorem lemma7Full :
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ mu : ℝ, IrrExp α mu → Lemma7Full α := by
  intro α hα hα1 mu hmu
  exact L7FP.lemma7Full_of_shiu shiuTau hα hα1 hmu

/-! ### (6) Proposition 10, equation (13) — **DONE, proved in `CutoffCompare.lean`**

`(1/T)∫_T^{2T} ‖DualPol α T t − DualPolShort α T t‖² ≤ ε(log T)²`.  Proved twice, independently:

* `CutoffCompare.cutoffCompare` (`CutoffCompare.lean`) — from `Lemma4` and
  Vaughan's lemma, in the exact shape `theorem1_reduction` consumes;

The argument, in one line: the coefficients of `DualPol − DualPolShort` live in the band
`δ_T T/2 < n ≤ Kb T`, so Lemma 4 costs `1 + N/T = O((log T)^{1/4})` while the diagonal is a
**difference** `C_d²(lem8Sum α (Kb T) − lem8Sum α (δ_T T/2))`, which telescopes to
`O(log T log log T)`.  The explicit form of Lemma 8 is essential: the `∀ε∃U₀` form of `Lemma8Hyp`
gives no control of the difference.  (This replaces the route through `sum_sq_le` and a near-pair
count, which is both unnecessary and false.)

So `Lemma4` remains an input, but (13) does not.
-/

/-! ### (7) Proposition 11

Prop 11 is the one item that decomposes into pieces worth farming out separately.  The assembly is
already proved — `Prop11Asm.prop11_of_components_v2` (`Prop11Asm.lean`, axiom-clean)
derives `Prop11 α` from exactly three things, which are the three `sorry`s below:

* **(7a) the collar** — the mean squares of `A` and `B` on the two side intervals are `o((log T)²)`.
  `collarSide` itself is **proved** (`CollarSide.collarSide_of_parts`) from its `A`-half, also
  proved (`collarSideA_quant`), and its `B`-half, which is the remaining `sorry` `collarSideB`;
* **(7b) the bump** — a smooth `1_[1,2] ≤ σ_θ ≤ 1_[1−θ,2+θ]` with both Fourier bounds — **proved
  below** (`theorem smoothBump`), so it is no longer an input;
* **(7c) the near/far data** — the two counting estimates §5.1, §5.2 and the reindexing (15) → (16).

The assembly used is `D4.prop11_of_single_threshold` (`SingleThreshold.lean`, proved, axiom-clean)
rather than `Prop11Asm.prop11_of_components_v2`.  The difference is one word: the near/far bounds are
required **only at `s = sCut T = (log T)^{1/12}`**, not for all `s > 0`.  See `p11Data`'s docstring —
the `∀ s` form is *false*.
-/

/-- **Input 7a — the `B`-half of Prop 11's collar.**  On the two side windows,
`(1/T)( ∫_{(1−θ)T}^{T}‖B‖² + ∫_{2T}^{(2+θ)T}‖B‖² ) ≤ η(log T)²` for `θ ≤ θ₀(η)`, with `θ₀`
permitted to depend on `η` (the caller fixes `θ := min θ₀ (1/4)`).

The `A`-half is **proved** (`CollarSide.collarSideA_quant`), and `D4.collarSide` below is proved from
the two halves by `collarSide_of_parts`.

**Proved** in `CollarSideBProof.lean` (`D4.cbp_collarSideB_quant`), from `Lemma3`, the corrected
`Lemma4`, `Theorem5` and the explicit Lemma 8.  Here those are supplied by `lemma3`, `lemma4`
(itself from `lemma3`), `afe` and `hs8_of_vaughan vaughanLemma`, so this theorem carries no `sorry`
of its own but still depends on those inputs.  The `Lemma7Hyp α` premise is not used.

Route: `lemma3` on `B` directly **cannot** work (`B`'s band reaches `ν ≍ 20T²`, so its near sum is
`Θ(T(log T)²)`).  Instead `B = χ(1/2+it)²B′ + err` by the AFE, `‖B‖² ≤ 2‖B′‖² + 2‖err‖²` and
`‖B′‖² ≤ 2‖B′−B″‖² + 2‖B″‖²`; on a side window `(1/T)∫‖B″‖² ≪ θ(log T)²` (`csb_short_window`),
`(1/T)∫‖B′−B″‖² = O((log T)^{5/4}log log T)` (Lemma 4, `cbp_lemma4_side`), and the AFE error is
negligible (`cbp_err_L2`). -/
theorem collarSideB :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma3 → Lemma7Hyp α →
      ∀ mu : ℝ, IrrExp α mu → CollarSideB α := by
  intro α hα hα1 hirr h3 _h7 mu hmu
  obtain ⟨C_V, hV⟩ := vaughanLemma
  exact cbp_collarSideB_quant hα hα1 h3 lemma4 afe
    (hs8_of_vaughan hV α hirr (le_max_right mu 2) (cbp_irrExp_max hmu))

/-- **The collar**, from its two halves.  The `A`-half is **proved** in
`CollarSide.lean` (`D4.collarSideA_quant`); the `B`-half is `collarSideB` above.  No `sorry` here. -/
theorem collarSide :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11Asm.CollarSide α := by
  intro α hα hα1 mu hirr
  have hirr' : Irrational α := irrational_of_irrExp hirr
  have h7 : Lemma7Hyp α := lemma7_from_shiu shiuTau α hα hα1 hirr'
  exact collarSide_of_parts (collarSideA_quant hα hα1 hirr' lemma3 h7 hirr)
    (collarSideB α hα hα1 hirr' lemma3 h7 mu hirr)

/-- **Input 7b — the bump.**  For every `θ ∈ (0,1/2)` there is a smooth `σ_θ` which is `1` on
`[1,2]`, `0` off `[1−θ,2+θ]`, in `[0,1]`, with `‖σ̂_θ ξ‖ ≤ C₀` everywhere and
`‖σ̂_θ ξ‖ ≤ C_σ θ^{-2}|ξ|^{-3}` for `ξ ≠ 0`, the constants `C₀, C_σ` being **independent of `θ`**.

Proved, not assumed: `σ_θ := D4.sigma θ` (the product of two `Real.smoothTransition`s), `C₀ := 2`,
`C_σ := SigmaFourier.Csigma`.  The pointwise properties are `SigmaToolkit`'s
(`sigma_eq_one`, `sigma_eq_zero_of_notMem`, `sigma_nonneg`, `sigma_le_one`, `continuous_sigma`), the
two Fourier bounds are `SigmaFourier.norm_sigmaHat_le_two` and `SigmaFourier.norm_sigmaHat_le_cubic`,
and the two conventions `Prop11Asm.sigmaHat` (integral over `ℝ`, argument a function) and
`SigmaFourier.sigmaHat` (argument `θ`) agree **definitionally** on `D4.sigma θ`
(`D4Test.sigma` and `D4.sigma` have the same body), so the transfer is `rfl`.

`C₀ = 2` and not `1`: `σ̂_θ(0) = ∫σ_θ > 1`, since `σ_θ ≡ 1` on an interval of length `1`; this is why
`P11Asm.smooth_window_bound`'s `‖k ξ‖ ≤ 1` cannot be met by `σ̂` and `window_split` /
`Prop11Asm.smooth_window_bound_gen` (whose hypothesis is only `0 ≤ C₀`) is the right entry point. -/
theorem smoothBump :
    ∃ Cσ : ℝ, 0 < Cσ ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∃ σ : ℝ → ℝ, Prop11Asm.SmoothBump θ Cσ 2 σ := by
  refine ⟨SigmaFourier.Csigma, SigmaFourier.Csigma_pos, ?_⟩
  intro θ hθ hθ2
  refine ⟨D4.sigma θ, continuous_sigma θ, ?_, sigma_nonneg θ, sigma_le_one θ, ?_, ?_, ?_⟩
  · intro u hu
    exact sigma_eq_one hθ hu.1 hu.2
  · intro u hu
    by_contra hmem
    exact hu (sigma_eq_zero_of_notMem hθ hmem)
  · intro ξ
    have h : Prop11Asm.sigmaHat (D4.sigma θ) ξ = SigmaFourier.sigmaHat θ ξ := rfl
    rw [h]
    exact SigmaFourier.norm_sigmaHat_le_two hθ (le_of_lt hθ2) ξ
  · intro ξ hξ
    have h : Prop11Asm.sigmaHat (D4.sigma θ) ξ = SigmaFourier.sigmaHat θ ξ := rfl
    rw [h]
    exact SigmaFourier.norm_sigmaHat_le_cubic hθ hθ2 hξ

/-! ### Prop 11's data, and why it is no longer an input

Proposition 11's cross-term estimate needs the §5.1/§5.2 data for the pair-indexed weights
`p11S`/`p11w`/`p11lam`.  **All of it is proved**, in stages that are worth naming because each was an
open item at some point:

* the near conjunct: `NearAbsorb.m2_nearMass_sCut_le`;
* the reindexing (15) → (16): `P11Data.p11_reindex`, `abs_integral_sigma_AB_le`;
* the far conjunct: `FarCakeProof.farCake` (the dyadic shelling, with `C` = `lemma7Full`'s constant
  alone) plus `P11FarWire.p11Far_of_farCake` and `P11FarWire.farA_bound`;
* the assembly: `FarCakeClose.m2_p11Data_of_lemma7Full`, which produces `p11Data`'s statement from
  `Lemma7Full α` **alone** — the intermediate `FARCAKE`/`FarCake` hypotheses are absorbed by raising
  the threshold, since `farCake` holds for `T ≥ T_f ≥ 32` and the conclusion is `∃ T₁, ∀ T ≥ T₁`.

So none of this is a hypothesis of Theorem 1 any more.  `FarCakeClose.prop11_of_lemma7Full` packages
the whole of Proposition 11 as: `Lemma7Full α` + the collar + the bump ⇒ `Prop11 α`.
-/

/-- **Proposition 11**, from item 6 (`lemma7Full`), item 7 (`collarSide`) and the proved bump.
No `sorry` in this proof. -/
theorem prop11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α := by
  intro α hα hα1 mu hirr
  obtain ⟨Cσ, hCσ, hBump⟩ := smoothBump
  exact prop11_of_lemma7Full hα hα1 hCσ (irrational_of_irrExp hirr) hirr
    (lemma7Full α hα (le_of_lt hα1) mu hirr) (collarSide α hα hα1 mu hirr) hBump

/-! ## 2. The reduction, proved

`theorem1_reduction` takes the eight inputs as *arguments*, so its proof is closed and its axiom
list is the ordinary one.  This is the machine-checked content of "Theorem 1 reduces to (1)–(7)". -/

/-- **Theorem 1 from the eight inputs.**  No `sorry` in this proof.

`ShortMeanSq` (14) is not an input: it is `shortMeanSq_of_Lemma3_and_Lemma8Hyp` applied to `h3` and
to the `Lemma8Hyp α` that `theorem1_from_paper_inputs` builds from Vaughan's lemma.  Likewise
`Prop9` comes from `h3` and `lemma7_from_shiu hshiu`, and `Cor6` and the (9)-step from `h5`.

Two notes for whoever edits this.

* The `#guard_msgs` at the end asserts that this theorem's axiom list is **exactly**
  `[propext, Classical.choice, Quot.sound]`.  Since the proof's import closure is the whole
  assembly (`theorem1_from_paper_inputs`, `prop9_all'`, `cor6_all`, `lemma7_from_shiu`,
  `shortMeanSq_of_Lemma3_and_Lemma8Hyp`, `p10a_prop10`, `nineStep_of_assumed`,
  `hs8_of_vaughan`, …), a passing guard is a machine-checked statement that **nothing anywhere in
  the imported tree carries a `sorry` or a non-standard axiom**.  If a `sorry` ever creeps into an
  imported file, this file stops compiling.
* `h4 : Lemma4` is here because the known route to (13) uses it.  A proof of
  `cutoffCompare_of` that does not use `Lemma4` should have it removed from both signatures, so
  that the dependency graph stays honest rather than merely conservative. -/
theorem theorem1_reduction (hshiu : BilinearDivisor.ShiuTau)
    {C_V : ℝ} (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V)
    (h3 : Lemma3) (h5 : Theorem5) (h4 : Lemma4)
    (h11 : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → Prop11 α) :
    theorem1_statement :=
  theorem1_from_paper_inputs h3 h5
    (fun _α _hα _hα1 _mu _hmu _hirr h8 => shortMeanSq_of_Lemma3_and_Lemma8Hyp h3 h8)
    (fun α hα hα1 mu hmu hirr _h4 _h8 =>
      cutoffCompare hV hα hα1 (irrational_of_irrExp hirr) hmu hirr h4)
    h4 hV hshiu h11

/-- **The same with the eight inputs read off from §1.**  Its only unproved ingredient is the eight
theorems of §1, so `#print axioms` below reports `sorryAx` — that is the intended meaning: the
`sorry`s are exactly §1's, and §2 supplies everything else. -/
theorem theorem1_unconditional : theorem1_statement := by
  obtain ⟨C_V, hV⟩ := vaughanLemma
  exact theorem1_reduction shiuTau hV lemma3 afe lemma4 prop11

/-! ## 3. Axiom certificates -/

/-- info: 'D4.theorem1_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms D4.theorem1_reduction

#print axioms D4.theorem1_unconditional

end D4
