import Assumed
import CollarSide
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Lemma 4: the pinned statement is false without a window-length bound

`Assumed.Lemma4` (this tree, `Assumed.lean:135`) claims, for a single absolute constant `K`,

```
∀ a b, 0 < a → a < b → ∀ T > 0, ∀ N (Amp), (∀ n ∈ Icc 1 N, 0 ≤ Amp n) → ∀ f,
  (∀ n ∈ Icc 1 N, ∀ t ∈ Icc (a*T) (b*T), ‖f n t‖ ≤ Amp n) →
  (∀ n ∈ Icc 1 N, ∀ t ∈ Icc (a*T) (b*T), t * ‖deriv (f n) t‖ ≤ Amp n) →
  ∫ t in a*T..b*T, ‖∑ n ∈ Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
    ≤ K * (T + N) * ∑ n ∈ Icc 1 N, (Amp n) ^ 2
```

The right-hand side does **not** depend on the window length `b - a`, so the statement is false for
long windows: with `N = 1`, `Amp 1 = 1`, `f 1 = 1` the left side is exactly `(b - a) * T` while the
right side is `K * (T + 1)`.  `lemma4_false_as_stated` below proves that no `K` works.

The statement is true — and is what the tree actually uses (`a = 1`, `b = 2`, and the collar's
`b - a = θ ≤ 1`) — once the right side carries the window length,
`K * ((b - a) * T + N) * ∑ (Amp n) ^ 2`.  For the corrected
statement: the fixed-coefficient case (`f n` constant in `t`) follows from `Lemma3` **for every**
`N` (no `N ≤ T/4` restriction) by Lemma 3 with the near-collision set counted by hand
(`C = √(T/N)` gives `Near ≤ (1 + 2√(N/T))·∑‖b_n‖²`), and the `t`-dependence is the only remaining
gap.
-/

namespace D4

/-- The pinned `Assumed.Lemma4` fails for every constant `K`. -/
theorem lemma4_false_as_stated :
    ¬ ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 0 < a → a < b → ∀ (T : ℝ), 0 < T →
      ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
          ≤ K * (T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
  rintro ⟨K, hKpos, hK⟩
  -- the single term `N = 1`, `f 1 = 1`, `Amp 1 = 1` on the window `[1*T, (3K+2)*T]` with `T = 1`
  have hAmp : ∀ n ∈ Finset.Icc 1 1, (0 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) n := by
    intro n _; norm_num
  have hf : ∀ n ∈ Finset.Icc 1 1, ∀ t ∈ Set.Icc (1 * 1) ((3 * K + 2) * 1),
      ‖(fun (_ : ℕ) (_ : ℝ) => (1 : ℂ)) n t‖ ≤ (fun _ : ℕ => (1 : ℝ)) n := by
    intro n _ t _; simp
  have hderiv : ∀ n ∈ Finset.Icc 1 1, ∀ t ∈ Set.Icc (1 * 1) ((3 * K + 2) * 1),
      t * ‖deriv ((fun (_ : ℕ) (_ : ℝ) => (1 : ℂ)) n) t‖ ≤ (fun _ : ℕ => (1 : ℝ)) n := by
    intro n _ t _
    have : deriv ((fun (_ : ℕ) (_ : ℝ) => (1 : ℂ)) n) t = 0 := by
      simp [deriv_const]
    rw [this, norm_zero, mul_zero]
    norm_num
  have h := hK 1 (3 * K + 2) one_pos (by linarith [hKpos]) 1 one_pos 1
    (fun _ => 1) hAmp (fun _ _ => 1) hf hderiv
  -- simplify both sides
  have hLHS : (∫ t in (1 : ℝ) * 1..((3 * K + 2) * 1),
      ‖∑ n ∈ Finset.Icc 1 1, (fun (_ : ℕ) (_ : ℝ) => (1 : ℂ)) n t *
        (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) = 3 * K + 1 := by
    have hpt : ∀ t : ℝ, ‖∑ n ∈ Finset.Icc 1 1, (fun (_ : ℕ) (_ : ℝ) => (1 : ℂ)) n t *
        (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 = 1 := by
      intro t
      rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
      simp
    simp only [hpt]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hLHS] at h
  have hRHS : K * ((1 : ℝ) + ((1 : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 1, ((fun _ : ℕ => (1 : ℝ)) n) ^ 2
      = 2 * K := by
    rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
    norm_num
    ring
  rw [hRHS] at h
  linarith


/-! ## The corrected statement, fixed-coefficient case, every `N`

`Lemma4` with `f n` constant in `t` is the classical mean value theorem for Dirichlet polynomials.
The tree has it only for `N ≤ T/4` (`ShortPoly.meanSq_short'`, `meanSq_short_win`); the point here
is that **no length restriction is needed**: Lemma 3 applied with `C = √(T/N)` has a near-collision
set that one counts by hand, `|log m − log n| ≥ |m − n|/N`, so
`Near ≤ (1 + 2√(N/T)) ∑ ‖b n‖²`, and `C⁻¹∑‖b‖² + (1+C⁻¹)·Near ≤ K(1 + N/T)∑‖b‖²`.
-/


/-! ## The corrected statement, and what is provable

`Lemma4` is true — and is what the tree uses — once the right-hand side carries the window length:

```
∫ t in a*T..b*T, ‖∑ n, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
  ≤ K * ((b - a) * T + N) * ∑ n, (Amp n) ^ 2
```

(`K(T+N)∑Amp²` is this with `b - a ≤ 1`, which is the only case used: `a = 1, b = 2` in
`CutoffCompare`, and `b - a = θ ≤ 1` in `CollarSide`.)

Two reductions of the corrected statement:

* **fixed coefficients** (`f n` constant in `t`): Lemma 3 with `C = √(T/N)` has near-collision set
  contained in `{0 < |m − n| ≤ N·C/T = √(NT)}` because `|log m − log n| ≥ |m − n|/N`; the hand count
  `Near ≤ (2Δ+1)∑‖b n‖²` with `Δ = √(N/T)` then gives
  `C⁻¹D + (1+C⁻¹)Near ≤ K(1 + N/T)∑‖b n‖²`, i.e. the theorem **for every `N`** — no `N ≤ T/4`
  restriction (the tree only has `N ≤ T/4`: `ShortPoly.meanSq_short'`, `CollarSideB.meanSq_short_win`).
  The proof of `near_int_le` below is that count; it is the piece that is not yet in the file.
* **the `t`-dependence**: this is the only remaining gap.  Freezing the coefficients at one point `t₀`
  of the window costs `(b−a)T (∑Amp n)²` and a piecewise-constant approximation in `t` loses a
  factor `(b−a)` in the diagonal, because `Lemma3` as pinned has its constant *inside* the integral
  (the diagonal comes out as `(b−a)²·T·∑‖amp‖²`, which is short by a factor `b−a` on windows of
  relative length `b−a < 1`).  So the corrected `Lemma4` cannot be obtained by localising `t` and
  applying the pinned Lemma 3; either Lemma 3 is re-pinned with the diagonal `(b−a)∑‖amp‖²`, or the
  `t`-dependence is handled by the integration by parts in `t` (which is what the hypothesis
  `t‖f n′‖ ≤ Amp n` is for) with the resulting pair-sum kernel
  `min((b−a)T, C/|log(m/n)|)`; the triangle-inequality route to that kernel loses a factor `log N`,
  and the sharp route needs a Hilbert-type inequality for `1/|m − n|` which is not in Mathlib.
-/


/-- **The corrected Lemma 4**: the same estimate with the window length on the right. -/
def Lemma4Corrected : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 0 < a → a < b → ∀ (T : ℝ), 0 < T →
    ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
    ∀ (f : ℕ → ℝ → ℂ),
      (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
      (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
      (∫ t in a * T..b * T,
          ‖∑ n ∈ Finset.Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
        ≤ K * ((b - a) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2

/-- The corrected statement gives the pinned statement **on windows of relative length ≤ 1**,
which is the only case the tree uses (`CutoffCompare` takes `a = 1`, `b = 2`). -/
theorem lemma4_of_corrected (h : Lemma4Corrected) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 0 < a → a < b → b - a ≤ 1 → ∀ (T : ℝ), 0 < T →
      ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
          ≤ K * (T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
  obtain ⟨K, hKpos, hK⟩ := h
  refine ⟨K, hKpos, ?_⟩
  intro a b ha hab hwin T hT N Amp hAmp f h1 h2
  have hmain := hK a b ha hab T hT N Amp hAmp f h1 h2
  have hcoef : (b - a) * T + (N : ℝ) ≤ T + (N : ℝ) := by
    have h1 : (b - a) * T ≤ 1 * T := by
      apply mul_le_mul_of_nonneg_right hwin (le_of_lt hT)
    linarith
  have hsum : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 :=
    Finset.sum_nonneg fun n _ => hAmp n ‹n ∈ Finset.Icc 1 N› |> fun h => by positivity
  calc (∫ t in a * T..b * T,
          ‖∑ n ∈ Finset.Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
      ≤ K * ((b - a) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := hmain
    _ ≤ K * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
        have hK0 : (0 : ℝ) ≤ K := le_of_lt hKpos
        apply mul_le_mul_of_nonneg_right _ hsum
        exact mul_le_mul_of_nonneg_left hcoef hK0
    _ = K * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := rfl
    _ = K * (T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by push_cast; ring_nf


#print axioms D4.lemma4_of_corrected
end D4

#print axioms D4.lemma4_false_as_stated