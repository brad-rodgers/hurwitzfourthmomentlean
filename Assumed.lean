import M0
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The assumed inputs, with hypotheses pinned

This file states exactly the inputs from which Theorem 1 will be proved, as `Prop`-valued
definitions with every constant, quantifier and parameter dependence explicit.

**Assumed (published, standard):**
* `Theorem5` — the paper's Theorem 5 (approximate functional equation for `ζ²`), critical line,
  with the `α ∈ [α₀,1]` uniformity the paper states and the error `O_ε(N^{-1/2}t^ε)` its proof
  gives. Titchmarsh Ch. 4; Iwaniec–Kowalski Thm 5.3.
* `Lemma3` — the paper's Lemma 3 via the Beurling–Selberg majorants. Vaaler, *Some extremal
  functions in Fourier analysis*, Bull. AMS **12** (1985) 183–216.
* `Lemma4` — the paper's Lemma 4. Iwaniec, *Lectures on the Riemann zeta function*, Cor. 13.3.

**Proved in this project, restated here** (a standalone file cannot import the `Dirichlet4` development):
* `Lemma7Hyp α` = `Dirichlet4.lemma7` (`Lemma7.lean`), its `ShiuTau`
  hypothesis discharged there and hence dropped here; `lem7Count` copied verbatim.
* `Lemma8Hyp α` = `Dirichlet4.lemma8` (`Lemma8.lean`), its
  `VaughanLemma C_V` hypothesis discharged there and hence dropped here; `cCoef`/`lem8Sum` copied
  verbatim.

Two deliberate choices in `Lemma3`:
* frequencies are **not** required distinct — the `S±` argument does not use injectivity, and
  equal frequencies simply fall in the near-collision sum where the bound stays valid;
* the implicit constant is quantified **inside** (`∃ K`), because the paper's `O(·)` has an
  absolute constant; pinning a specific numeral would risk asserting a false strengthening.
-/

namespace D4

/-! ## 1. Characters, the gamma factor, the dual polynomial -/

/-- The additive character `e(x) = exp(2πix)`, the same definition as `Hurwitz.e`. -/
noncomputable def eFun (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The gamma factor `χ(s) = 2^s π^{s-1} sin(πs/2) Γ(1−s)`. -/
noncomputable def chi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s)

/-- The paper's `Φ̃(x) = 1 − Φ(1/x)`. -/
noncomputable def PhiTilde (x : ℝ) : ℝ := 1 - Phi x⁻¹

lemma Phi_eq_one' {x : ℝ} (h : x ≤ 1) : Phi x = 1 := by
  unfold Phi
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma PhiTilde_eq_zero {x : ℝ} (h : 2 ≤ x) : PhiTilde x = 0 := by
  have h1 : x⁻¹ ≤ 1 := by
    have hpos : (0 : ℝ) < x := by linarith
    have h2 := (inv_le_inv₀ hpos (show (0 : ℝ) < 1 by norm_num)).mpr (by linarith :
      (1 : ℝ) ≤ x)
    simpa using h2
  unfold PhiTilde
  rw [Phi_eq_one' h1]
  simp

/-- The dual (reflected) Dirichlet polynomial of Theorem 5, eq. (6): the second term on the right
of the approximate functional equation, with cutoff `M`.

**The exponent is `s - 1`, not `1 - s`.**  `ζ(s)² = χ(s)²ζ(1-s)²` and
`ζ(1-s,-α)² = ∑ (n₁n₂)^{s-1}`, so each dual term has modulus `(j₁j₂)^{-1/2}`, and grouping by
`n = j₁j₂` gives the diagonal `∑_n |c(n)|²/n`, which is exactly `lem8Sum` — the input Proposition 10
needs.  With `1 - s` the modulus would be `(j₁j₂)^{+1/2}` and the diagonal `∑|c(n)|²·n`, which is
`≍ M²(log M)³` and contradicts Proposition 10's `(log T)²`.  (Corrected
here.) -/
noncomputable def DualDP (α M t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
    eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
      ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
      (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)

/-- For `M < 1/2` the dual polynomial vanishes: every product `j₁j₂ ≥ 1 > 2M`, so `Φ̃ = 0`. -/
lemma DualDP_eq_zero {α M t : ℝ} (hM0 : 0 < M) (hM : 2 * M < 1) : DualDP α M t = 0 := by
  unfold DualDP
  refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun j₂ hj₂ => ?_
  have hj₁' : (1 : ℕ) ≤ j₁ := (Finset.mem_Icc.1 hj₁).1
  have hj₂' : (1 : ℕ) ≤ j₂ := (Finset.mem_Icc.1 hj₂).1
  have h1 : (1 : ℝ) ≤ (j₁ : ℝ) * (j₂ : ℝ) := by
    have : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁'
    have : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj₂'
    nlinarith
  have : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / M := by
    rw [le_div_iff₀ hM0]
    nlinarith
  rw [PhiTilde_eq_zero this]
  simp

/-! ## 2. Theorem 5 (assumed) -/

/-- **Assumed — Theorem 5** (approximate functional equation for `ζ²`, critical line).

For `α₀ ∈ (0,1)`, `ε > 0` and `h ∈ (0,1/2)` there is `C` such that for `α ∈ [α₀,1]`, `t ≥ 2` and
any `N, M ≥ h` with `NM = (t/2π)²`,

`‖ζ(1/2+it,α)² − P_N − χ(1/2+it)² Q_M‖ ≤ C N^{-1/2} t^ε`,

where `P_N = ∑_{n₁,n₂≥0} (n₁⋆n₂⋆)^{-1/2-it} Φ(n₁⋆n₂⋆/N)` is `DP α N t` and `Q_M` is the dual
polynomial `DualDP α M t`. -/
def Theorem5 : Prop :=
  ∀ (α₀ : ℝ), 0 < α₀ → α₀ < 1 → ∀ (ε : ℝ), 0 < ε → ∀ (h : ℝ), 0 < h → h < 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), α₀ ≤ α → α ≤ 1 → ∀ (t : ℝ), 2 ≤ t →
      ∀ (N M : ℝ), h ≤ N → h ≤ M → N * M = (t / (2 * Real.pi)) ^ 2 →
        ‖hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I) ^ 2
            - DP α N t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α M t‖
          ≤ C * N ^ (-(1 / 2 : ℝ)) * t ^ ε

/-! ## 3. Lemma 3 (assumed) — mean value with Beurling–Selberg majorants -/

/-- **Assumed — Lemma 3.** For `0 < a < b`, `C > 0`, any finite family of frequencies `λ` and
amplitudes `amp`,

`|(1/T)∫_{aT}^{bT} ‖∑ amp_i e^{iλ_i t}‖² − (b−a)∑‖amp_i‖²|`
`  ≤ K (C^{-1}∑‖amp_i‖² + (b−a+C^{-1})∑_{i≠j, |λ_i−λ_j|≤C/T} ‖amp_i‖‖amp_j‖)`.

Frequencies are not assumed distinct (see the module docstring). -/
def Lemma3 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (a b C : ℝ), 0 < a → a < b → 0 < C → ∀ (T : ℝ), 0 < T →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (amp : ι → ℂ),
      |((1 / T) * ∫ t in a * T..b * T,
          ‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2)
        - (b - a) * ∑ i, ‖amp i‖ ^ 2|
      ≤ K * (C⁻¹ * ∑ i, ‖amp i‖ ^ 2
          + (b - a + C⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
              (fun j => j ≠ i ∧ |lam i - lam j| ≤ C / T), ‖amp i‖ * ‖amp j‖)

/-! ## 4. Lemma 4 (assumed) — mean value with `t`-dependent coefficients -/

/-- **Assumed — Lemma 4**, in the form in which it is *provable from `Lemma3`* (see
`M1FreezeResidual.lemma4_TN_of_lemma3`, which proves this outright — so this is no longer a separate
input of Theorem 1 in principle, only in the interface).

The statement is `∫_{aT}^{bT}‖∑_{n≤N}a_n(t)n^{-it}‖² ≤ K (T + N) ∑ A_n²` on windows with
`1 ≤ a`, `b ≤ 2a`, `b − a ≤ 1`, under `‖a_n(t)‖ ≤ A_n`, `t‖a_n′(t)‖ ≤ A_n` and the regularity
`Continuous (f n)`, `Continuous (deriv (f n))`, `DifferentiableAt` that the freezing proof needs.

Two corrections are folded in.  The old shape `K (T + N) ∑A_n²` for *all* `0 < a < b` is **false**:
`Lemma4Proof.lemma4_false_as_stated`, on `N = 1`, `Amp 1 = 1`, `f 1 = 1` (constant), where the left
side is `(b−a)T` and the right `K(T+1)`; at `T = 1`, `a = 1`, `b = 3K+2` that reads `3K+1 ≤ 2K`.
The window length must appear, or the window must be restricted as here.  And the `t`-dependence is
handled by freezing at `t = aT`, whose only inputs are `Lemma3` and the elementary frozen-remainder
bound `FreezeResidual` — *not* Hilbert's inequality (`HilbertAbsLog.no_absolute_constant` shows no
absolute-value argument can work). -/
def Lemma4 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 1 ≤ a → a < b → b ≤ 2 * a → b - a ≤ 1 →
    ∀ (T : ℝ), 0 < T →
    ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
        (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, f n t * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
          ≤ K * (T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2

/-! ## 5. Lemma 7 (proved elsewhere) — near-collisions of shifted products -/

/-- The near-collision count of the paper's Lemma 7: quadruples of positive integers with both
shifted products at most `U` and `0 < ‖n₁⋆n₂⋆ − m₁⋆m₂⋆‖ < c`.  Copied verbatim from
`Lemma7.lean`. -/
noncomputable def lem7Count (α U c : ℝ) : ℕ :=
  let box : Finset ℕ := Finset.Icc 1 ⌊U / α⌋₊
  (((box ×ˢ box) ×ˢ (box ×ˢ box)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      nstar α q.1.1 * nstar α q.1.2 ≤ U ∧
      nstar α q.2.1 * nstar α q.2.2 ≤ U ∧
      0 < |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| ∧
      |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| < c)).card

/-- **Proved elsewhere — Lemma 7** (`Dirichlet4.lemma7`). -/
def Lemma7Hyp (α : ℝ) : Prop :=
  ∀ (ρ c1 : ℝ), 1 < ρ → 0 < c1 →
    (∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) →
      ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 3 ≤ U₀ ∧ ∀ (U c : ℝ), U₀ ≤ U →
        (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
          (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2

/-! ## 6. Lemma 8 (proved elsewhere) — fourth-moment Diophantine average -/

/-- `c(n) = ∑_{j₁j₂=n} e(−α(j₁+j₂))`.  Copied from `Lemma8.lean`. -/
noncomputable def cCoef (α : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, eFun (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))

/-- The left-hand side of Lemma 8, `∑_{n≤U} ‖c(n)‖²/n`. -/
noncomputable def lem8Sum (α U : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ)

/-- **Proved elsewhere — Lemma 8** (`Dirichlet4.lemma8`). -/
def Lemma8Hyp (α : ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
    |lem8Sum α U - (Real.log U) ^ 2| ≤ ε * (Real.log U) ^ 2

/-! ## 7. The divisor-sum asymptotic (proved elsewhere) -/

/-- **Proved elsewhere — the divisor-sum asymptotic**, `∑_{n ≤ K} τ(n)/n = ½(log K)² + O(log K)`.
Copied from the `Dirichlet4` development (`divisor_asymptotic`), where
`τ(n)` is `n.divisorsAntidiagonal.card`. -/
def DivisorSumHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
    |(∑ n ∈ Finset.Icc 1 K, ((n.divisorsAntidiagonal.card : ℝ)) / (n : ℝ))
      - (Real.log (K : ℝ)) ^ 2 / 2| ≤ C * (1 + Real.log (K : ℝ))

end D4


end
