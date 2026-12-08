import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
noncomputable section

/-!
# The dual polynomial of the approximate functional equation: exponent repair

`D4.DualDP` (the second term of the paper's approximate functional equation (9)) is defined with
the exponent `1 - s` at `s = 1/2 + it`, i.e. `n^{1/2 - it}`; each of its terms has modulus
`n^{1/2}`.  The paper's Theorem 5 — and the diagonal computation on which Proposition 10 rests
(`∑_n ‖c(n)‖² Φ̃(n/M)²/n`, which `D4.Lemma8Hyp` controls) — needs the exponent `s - 1`, i.e.
`n^{-1/2 + it}`, whose modulus is `n^{-1/2}`.  This file records the discrepancy exactly and
supplies the corrected object.
-/

namespace M6
open D4

/-! ## 1. The modulus of the two conventions on the critical line -/

/-- On the critical line `s = 1/2 + it`, the exponent `1 - s` has real part `+1/2`. -/
theorem norm_cpow_one_sub {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖((n : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = (n : ℝ) ^ (1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  norm_num

/-- On the critical line, the exponent `s - 1` has real part `-1/2`. -/
theorem norm_cpow_sub_one {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖((n : ℝ) : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)‖ = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  norm_num

/-- The exponent `-s` also has real part `-1/2`. -/
theorem norm_cpow_neg {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖((n : ℝ) : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  norm_num

/-- The character `e(x) = exp(2πix)` has unit modulus. -/
theorem norm_eFun (x : ℝ) : ‖eFun x‖ = 1 := by
  unfold eFun
  rw [Complex.norm_exp]
  simp

/-- The modulus of a term of `D4.DualDP` at the product `n = j₁j₂` is `n^{1/2}·|Φ̃(n/M)|`:
the dual terms do **not** decay. -/
theorem norm_term_of_DualDP {α : ℝ} {j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h2 : 1 ≤ j₂)
    {M t : ℝ} :
    ‖eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
        * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
        * ((PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℝ) : ℂ)‖ =
      ((j₁ : ℝ) * (j₂ : ℝ)) ^ (1 / 2 : ℝ) * |PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M)| := by
  have hn : 1 ≤ j₁ * j₂ := by simpa using Nat.mul_le_mul h1 h2
  have hcast : (((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) = ((j₁ * j₂ : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, norm_mul, norm_mul, norm_eFun, one_mul, norm_cpow_one_sub hn]
  congr 1
  exact Complex.norm_real _

/-- The same term with the exponent `s - 1`: modulus `n^{-1/2}·|Φ̃(n/M)|`. -/
theorem norm_term_of_DualDP' {α : ℝ} {j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h2 : 1 ≤ j₂)
    {M t : ℝ} :
    ‖eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
        * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)
        * ((PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℝ) : ℂ)‖ =
      ((j₁ : ℝ) * (j₂ : ℝ)) ^ (-(1 / 2) : ℝ) * |PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M)| := by
  have hn : 1 ≤ j₁ * j₂ := by simpa using Nat.mul_le_mul h1 h2
  have hcast : (((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) = ((j₁ * j₂ : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, norm_mul, norm_mul, norm_eFun, one_mul, norm_cpow_sub_one hn]
  congr 1
  exact Complex.norm_real _

/-- The two conventions differ by exactly the factor `n` in modulus: the repo's `1 - s` term is
`n` times as large as the paper's `s - 1` term. -/
theorem norm_ratio {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖((n : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖
      = (n : ℝ) * ‖((n : ℝ) : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)‖ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac : (n : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    nth_rewrite 1 [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) from (Real.rpow_one (n : ℝ)).symm]
    rw [← Real.rpow_add hnpos]
    norm_num
  rw [norm_cpow_one_sub hn, norm_cpow_sub_one hn, hfac]

/-! ## 2. The divisor grouping of the dual polynomial -/

/-- A term with `j₁j₂ > K = ⌊2M⌋₊` vanishes, because `j₁j₂ > 2M` forces `Φ̃(j₁j₂/M) = 0`. -/
private lemma dual_term_eq_zero {α : ℝ} {M : ℝ} (hM : 0 < M) {K : ℕ} (hK : K = ⌊2 * M⌋₊)
    {w : ℂ} {p : ℕ × ℕ} (hp : K < p.1 * p.2) :
    eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ))))
        * ((((p.1 : ℝ) * (p.2 : ℝ)) : ℝ) : ℂ) ^ w
        * ((PhiTilde ((p.1 : ℝ) * (p.2 : ℝ) / M) : ℝ) : ℂ) = 0 := by
  have h2M : (0 : ℝ) ≤ 2 * M := by linarith
  have hle : ((K : ℝ)) ≤ 2 * M := hK ▸ Nat.floor_le h2M
  have hlt : 2 * M < ((K : ℝ)) + 1 := hK ▸ Nat.lt_floor_add_one (2 * M)
  have hp' : (K : ℝ) + 1 ≤ ((p.1 * p.2 : ℕ) : ℝ) := by
    have h : K + 1 ≤ p.1 * p.2 := by omega
    exact_mod_cast h
  have hcast : (((p.1 : ℝ) * (p.2 : ℝ)) : ℝ) = ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; ring
  have hge : 2 ≤ ((p.1 : ℝ) * (p.2 : ℝ)) / M := by
    rw [hcast, le_div_iff₀ hM]
    linarith
  rw [PhiTilde_eq_zero hge]
  simp

/-- The antidiagonal sum over pairs with product `n` collapses to `cCoef α n` times the
`n`-dependent factors. -/
lemma sum_divisorsAntidiagonal {α M : ℝ} {w : ℂ} {n : ℕ} :
    (∑ p ∈ n.divisorsAntidiagonal,
        eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ))))
          * ((((p.1 : ℝ) * (p.2 : ℝ)) : ℝ) : ℂ) ^ w
          * ((PhiTilde ((p.1 : ℝ) * (p.2 : ℝ) / M) : ℝ) : ℂ))
      = cCoef α n * (((n : ℝ)) : ℂ) ^ w * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ) := by
  rw [← Nat.map_div_right_divisors, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ d ∈ n.divisors,
      eFun (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))
          * ((((d : ℝ) * (((n / d : ℕ)) : ℝ)) : ℝ) : ℂ) ^ w
          * ((PhiTilde (((d : ℝ) * (((n / d : ℕ)) : ℝ)) / M) : ℝ) : ℂ)
        = eFun (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))
          * (((n : ℝ)) : ℂ) ^ w * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ) := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    simp only [← Nat.cast_mul, hmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

/-- Reindexing a double sum over pairs into a double sum over products and divisors: valid
whenever the summand vanishes for products exceeding `K`. -/
lemma sum_pairs_grouped (K : ℕ) (g : ℕ → ℕ → ℂ)
    (h0 : ∀ p : ℕ × ℕ, K < p.1 * p.2 → g p.1 p.2 = 0) :
    (∑ j₁ ∈ Finset.Icc 1 K, ∑ j₂ ∈ Finset.Icc 1 K, g j₁ j₂)
      = ∑ n ∈ Finset.Icc 1 K, ∑ p ∈ n.divisorsAntidiagonal, g p.1 p.2 := by
  rw [← Finset.sum_product (s := Finset.Icc 1 K) (t := Finset.Icc 1 K)
    (f := fun p : ℕ × ℕ => g p.1 p.2)]
  rw [← Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ => p.1 * p.2 ≤ K) _)
    (fun p _ hpnot => by
      have hle : ¬ (p.1 * p.2 ≤ K) := fun hle => hpnot (Finset.mem_filter.2 ⟨‹p ∈ _›, hle⟩)
      exact h0 p (by omega))]
  rw [← biUnion_antidiag K, Finset.sum_biUnion (fun n _ m _ hnm => disjoint_antidiag hnm)]

/-- **The divisor grouping.**  A dual double sum over pairs is a Dirichlet polynomial in the
products `n = j₁j₂`, with the coefficient `c(n) = ∑_{j₁j₂=n} e(-α(j₁+j₂))` of `D4.cCoef`. -/
theorem dualDP_grouped (α : ℝ) {M : ℝ} (hM : 0 < M) (w : ℂ) :
    (∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
          * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ w
          * ((PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℝ) : ℂ))
      = ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
          cCoef α n * (((n : ℝ)) : ℂ) ^ w * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ) := by
  set K := ⌊2 * M⌋₊ with hK
  refine (sum_pairs_grouped K (fun j₁ j₂ => eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ))))
          * ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ w
          * ((PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℝ) : ℂ)) ?_).trans ?_
  · intro p hp
    exact dual_term_eq_zero hM hK hp
  · exact Finset.sum_congr rfl fun n _ => sum_divisorsAntidiagonal

/-! ## 3. The two conventions, side by side

The two dual polynomials are defined *here*, locally, so that this file is independent of the
current state of `D4.DualDP` in `Assumed.lean`.

* `DualDPs` — the paper's `Q_M`, exponent `s - 1` (Titchmarsh Thm 4.11, Iwaniec–Kowalski
  Thm 5.3), each term of modulus `n^{-1/2}`.  This is the object the approximate functional
  equation (9)/Theorem 5 needs, and the one whose mean-square diagonal is `Lemma8Hyp`.
* `DualDPa` — the exponent `1 - s`, each term of modulus `n^{+1/2}`.
-/

/-- The dual polynomial with the exponent `s - 1` (the paper's). -/
noncomputable def DualDPs (α M t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
    eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
      ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
      (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)

/-- The dual polynomial with the exponent `1 - s`. -/
noncomputable def DualDPa (α M t : ℝ) : ℂ :=
  ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
    eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
      ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
      (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)

/-- **Grouping, paper's convention.**  The dual double sum is a Dirichlet polynomial in the
products `n = j₁j₂` with the coefficients `c(n) = ∑_{j₁j₂=n} e(-α(j₁+j₂))` of `D4.cCoef`. -/
theorem DualDPs_eq_grouped {α : ℝ} {M : ℝ} (hM : 0 < M) (t : ℝ) :
    DualDPs α M t = ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      cCoef α n * (((n : ℝ)) : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)
        * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ) := by
  unfold DualDPs
  exact dualDP_grouped α hM _

/-- **Grouping, the other convention.** -/
theorem DualDPa_eq_grouped {α : ℝ} {M : ℝ} (hM : 0 < M) (t : ℝ) :
    DualDPa α M t = ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      cCoef α n * (((n : ℝ)) : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
        * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ) := by
  unfold DualDPa
  exact dualDP_grouped α hM _

/-- The squared modulus of the `n`-th grouped term, paper's convention: `‖c(n)‖²/n · Φ̃(n/M)²`,
which is `D4.lem8Sum`'s summand times `Φ̃²`. -/
theorem norm_sq_term_S {α : ℝ} {n : ℕ} (hn : 1 ≤ n) {M t : ℝ} :
    ‖cCoef α n * (((n : ℝ)) : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)
        * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ)‖ ^ 2
      = ‖cCoef α n‖ ^ 2 / (n : ℝ) * (PhiTilde ((n : ℝ) / M)) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    have h2 : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [h2, Real.rpow_neg_one]
  have hnorm : ‖cCoef α n * (((n : ℝ)) : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)
      * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ)‖
      = ‖cCoef α n‖ * ((n : ℝ) ^ (-(1 / 2) : ℝ)) * |PhiTilde ((n : ℝ) / M)| := by
    rw [norm_mul, norm_mul, norm_cpow_sub_one hn, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, mul_pow, mul_pow, hsq, sq_abs, div_eq_mul_inv]
  try ring

/-- The squared modulus of the `n`-th grouped term, the other convention: `‖c(n)‖²·n·Φ̃²`, i.e.
`n²` times the `lem8Sum` summand. -/
theorem norm_sq_term_A {α : ℝ} {n : ℕ} (hn : 1 ≤ n) {M t : ℝ} :
    ‖cCoef α n * (((n : ℝ)) : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
        * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ)‖ ^ 2
      = ‖cCoef α n‖ ^ 2 * (n : ℝ) * (PhiTilde ((n : ℝ) / M)) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
    norm_num
  have hnorm : ‖cCoef α n * (((n : ℝ)) : ℂ) ^ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
      * ((PhiTilde ((n : ℝ) / M) : ℝ) : ℂ)‖
      = ‖cCoef α n‖ * ((n : ℝ) ^ (1 / 2 : ℝ)) * |PhiTilde ((n : ℝ) / M)| := by
    rw [norm_mul, norm_mul, norm_cpow_one_sub hn, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, mul_pow, mul_pow, hsq, sq_abs]
  try ring

/-- `Φ̃ = 1` on `(0, 1/2]`: the paper's normalisation of the dual test function. -/
theorem PhiTilde_eq_one {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 2) : PhiTilde x = 1 := by
  have h2 : 2 ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hx]
    linarith
  unfold PhiTilde
  rw [Phi_eq_zero h2]
  simp

/-- The diagonal of the dual mean square, paper's convention: `∑_n ‖c(n)‖² Φ̃(n/M)²/n`. -/
noncomputable def diagCorr (α M : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ) * (PhiTilde ((n : ℝ) / M)) ^ 2

/-- The diagonal under the other convention: `∑_n ‖c(n)‖² n Φ̃(n/M)²`, which is *not* the object
`D4.Lemma8Hyp` controls. -/
noncomputable def diagRepo (α M : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖cCoef α n‖ ^ 2 * (n : ℝ) * (PhiTilde ((n : ℝ) / M)) ^ 2

/-- `D4.lem8Sum α U` is `∑_{n ≤ ⌊U⌋₊} ‖c(n)‖²/n`: the diagonal summand of the paper's
convention with `Φ̃ = 1`. -/
theorem lem8Sum_eq_sum (α U : ℝ) :
    lem8Sum α U = ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ) := rfl

/-- **The paper's diagonal dominates `lem8Sum` at half the cutoff.**  Since `Φ̃ = 1` on `(0,1/2]`
and every summand is non-negative, the diagonal at cutoff `M` is at least `lem8Sum α (M/2)`; so
`D4.Lemma8Hyp` at `U = M/2` gives the diagonal `(1+o(1))(log M)²`. -/
theorem lem8Sum_le_diagCorr {α : ℝ} {M : ℝ} (hM : 0 < M) :
    lem8Sum α (M / 2) ≤ diagCorr α M := by
  rw [lem8Sum_eq_sum]
  have hleft : (∑ n ∈ Finset.Icc 1 ⌊M / 2⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ))
      = ∑ n ∈ Finset.Icc 1 ⌊M / 2⌋₊,
          ‖cCoef α n‖ ^ 2 / (n : ℝ) * (PhiTilde ((n : ℝ) / M)) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnle : (n : ℝ) ≤ M / 2 := by
      have h1 : ((⌊M / 2⌋₊ : ℕ) : ℝ) ≤ M / 2 := Nat.floor_le (by linarith)
      exact le_trans (by exact_mod_cast (Finset.mem_Icc.1 hn).2) h1
    have h1 : PhiTilde ((n : ℝ) / M) = 1 := by
      refine PhiTilde_eq_one (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hn).1
        positivity) ?_
      rw [div_le_iff₀ hM]; linarith
    rw [h1]; ring
  rw [hleft]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    have hK : ⌊M / 2⌋₊ ≤ ⌊2 * M⌋₊ := by
      apply Nat.floor_mono
      linarith
    exact ⟨hn.1, le_trans hn.2 hK⟩
  · intro n _ _
    have h1 : (0 : ℝ) ≤ ‖cCoef α n‖ ^ 2 / (n : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (PhiTilde ((n : ℝ) / M)) ^ 2 := by positivity
    exact mul_nonneg h1 h2

/-- Each summand of the paper's diagonal is at most the other convention's, since `n ≥ 1`. -/
theorem diagCorr_le_diagRepo {α : ℝ} {M : ℝ} :
    diagCorr α M ≤ diagRepo α M := by
  unfold diagCorr diagRepo
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / M)) ^ 2 := by positivity
  have hle1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hinv : (n : ℝ)⁻¹ ≤ (n : ℝ) := by linarith
  rw [div_eq_mul_inv]
  calc ‖cCoef α n‖ ^ 2 * (n : ℝ)⁻¹ * (PhiTilde ((n : ℝ) / M)) ^ 2
      = (‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / M)) ^ 2) * (n : ℝ)⁻¹ := by ring
    _ ≤ (‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / M)) ^ 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hinv h2
    _ = ‖cCoef α n‖ ^ 2 * (n : ℝ) * (PhiTilde ((n : ℝ) / M)) ^ 2 := by ring

/-- `diagCorr` is non-negative (sum of non-negative terms). -/
theorem diagCorr_nonneg (α M : ℝ) : 0 ≤ diagCorr α M := by
  unfold diagCorr
  refine Finset.sum_nonneg fun n _ => ?_
  have h1 : (0 : ℝ) ≤ ‖cCoef α n‖ ^ 2 / (n : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (PhiTilde ((n : ℝ) / M)) ^ 2 := by positivity
  exact mul_nonneg h1 h2

/-- `(log M - log 2)² ≥ (1 - ε/2)(log M)²` once `log M ≥ 4 log 2 / ε`. -/
private lemma log_half_sq {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (hbig : 4 * Real.log 2 / ε ≤ x) :
    (1 - ε / 2) * x ^ 2 ≤ (x - Real.log 2) ^ 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h2 : 2 ≤ ε
  · have : 1 - ε / 2 ≤ 0 := by linarith
    have hsq : (0:ℝ) ≤ (x - Real.log 2) ^ 2 := sq_nonneg _
    nlinarith
  · -- ε < 2: from `4 log 2 ≤ ε x`
    have hx' : 4 * Real.log 2 ≤ ε * x := by
      rw [div_le_iff₀ hε] at hbig
      linarith
    have hprod : 2 * Real.log 2 * x ≤ (ε / 2) * x ^ 2 := by nlinarith
    have hexp : (x - Real.log 2) ^ 2 = x ^ 2 - 2 * x * Real.log 2 + (Real.log 2) ^ 2 := by ring
    rw [hexp]
    nlinarith [sq_nonneg (Real.log 2)]

/-- **From Lemma 8 to the diagonal of the paper's dual mean square.**  `D4.Lemma8Hyp α` gives
`diagCorr α M ≥ (1-ε)(log M)²` for all large `M` — the main term of Proposition 10, under the
paper's convention. -/
theorem eventually_diagCorr_lower {α : ℝ} (h8 : Lemma8Hyp α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℝ in Filter.atTop, (1 - ε) * (Real.log M) ^ 2 ≤ diagCorr α M := by
  obtain ⟨U₀, hU₀, h8U⟩ := h8 (ε / 2) (by linarith)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Filter.eventually_atTop.2
    ⟨max (max (2 * max U₀ 1) (Real.exp (4 * Real.log 2 / ε))) (Real.exp 4), fun M hM => ?_⟩
  have hM0 : max (2 * max U₀ 1) (Real.exp (4 * Real.log 2 / ε)) ≤ M :=
    le_trans (le_max_left _ _) hM
  have hM3 : Real.exp 4 ≤ M := le_trans (le_max_right _ _) hM
  have hM1 : 2 * max U₀ 1 ≤ M := le_trans (le_max_left _ _) hM0
  have hM2 : Real.exp (4 * Real.log 2 / ε) ≤ M := le_trans (le_max_right _ _) hM0
  have hlog4 : (4 : ℝ) ≤ Real.log M := by
    have h := Real.log_le_log (Real.exp_pos 4) hM3
    rwa [Real.log_exp] at h
  have hMpos : (0 : ℝ) < M := by
    have : (0:ℝ) < 2 * max U₀ 1 := by
      have : (0:ℝ) < max U₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      linarith
    linarith
  have hUU : U₀ ≤ max U₀ 1 := le_max_left _ _
  have hhalf : U₀ ≤ M / 2 := by linarith
  have hhalfpos : (0 : ℝ) < M / 2 := by linarith
  have hlogM : 4 * Real.log 2 / ε ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos _) hM2
    rwa [Real.log_exp] at this
  have hlog0 : (0 : ℝ) ≤ Real.log M := by
    have : 0 < 4 * Real.log 2 / ε := by positivity
    linarith
  -- Lemma 8 at `U = M/2`
  have h8' : (1 - ε / 2) * (Real.log (M / 2)) ^ 2 ≤ lem8Sum α (M / 2) := by
    have h := (abs_le.1 (h8U (M / 2) hhalf)).1
    linarith
  -- `(log (M/2))² = (log M - log 2)²`
  have hlogsplit : Real.log (M / 2) = Real.log M - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hMpos) (by norm_num)]
  rw [hlogsplit] at h8'
  have hstep : (1 - ε) * (Real.log M) ^ 2 ≤ (1 - ε / 2) * (Real.log M - Real.log 2) ^ 2 := by
    have h1 := log_half_sq (x := Real.log M) (ε := ε) hlog0 hε hlogM
    by_cases h2 : 2 ≤ ε
    · have hc : 1 - ε / 2 ≤ 0 := by linarith
      have hlog2le : Real.log 2 ≤ Real.log M := by
        have h2' : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have hy0 : (0 : ℝ) ≤ Real.log M - Real.log 2 := by linarith
      have hyx : (Real.log M - Real.log 2) ^ 2 ≤ (Real.log M) ^ 2 := by nlinarith
      have h1' : (1 - ε) ≤ 1 - ε / 2 := by linarith
      have hx2 : (0 : ℝ) ≤ (Real.log M) ^ 2 := sq_nonneg _
      calc (1 - ε) * (Real.log M) ^ 2 ≤ (1 - ε / 2) * (Real.log M) ^ 2 :=
            mul_le_mul_of_nonneg_right h1' hx2
        _ ≤ (1 - ε / 2) * (Real.log M - Real.log 2) ^ 2 :=
            mul_le_mul_of_nonpos_left hyx hc
    · have hcoef : (0 : ℝ) < 1 - ε / 2 := by linarith
      have h2' : (1 - ε / 2) * ((1 - ε / 2) * (Real.log M) ^ 2)
          ≤ (1 - ε / 2) * (Real.log M - Real.log 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hcoef)
      have hkey : (1 - ε) ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith
      have hx2 : (0 : ℝ) ≤ (Real.log M) ^ 2 := sq_nonneg _
      have h3 : (1 - ε) * (Real.log M) ^ 2
          ≤ (1 - ε / 2) * ((1 - ε / 2) * (Real.log M) ^ 2) := by
        refine le_trans (mul_le_mul_of_nonneg_right hkey hx2) (le_of_eq ?_)
        ring
      linarith [h3, h2']
  calc (1 - ε) * (Real.log M) ^ 2
      ≤ (1 - ε / 2) * (Real.log M - Real.log 2) ^ 2 := hstep
    _ ≤ lem8Sum α (M / 2) := h8'
    _ ≤ diagCorr α M := lem8Sum_le_diagCorr hMpos

/-- **With the explicit Lemma-8 error** `|lem8Sum α U - (log U)^2| ≤ C(1 + log U)` (the `hs8`
form the fixed `δ = (log T)^{-1/4}` route needs), the diagonal of the paper's dual mean
square at cutoff `M` is `(log M)² - O(log M)`. -/
theorem diagCorr_ge_log_sq_sub {α : ℝ} {C : ℝ}
    (hs8 : ∀ U : ℝ, 1 ≤ U → |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U))
    (hC : 0 ≤ C) {M : ℝ} (hM : 2 ≤ M) :
    (Real.log M) ^ 2 - (C + 2 * Real.log 2) * (1 + Real.log M) ≤ diagCorr α M := by
  have hM0 : (0 : ℝ) < M := by linarith
  have hhalf1 : (1 : ℝ) ≤ M / 2 := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by linarith)
  have hlogsplit : Real.log (M / 2) = Real.log M - Real.log 2 :=
    Real.log_div (ne_of_gt hM0) (by norm_num)
  -- Lemma 8 at `U = M/2`
  have hlow : (Real.log (M / 2)) ^ 2 - C * (1 + Real.log (M / 2)) ≤ lem8Sum α (M / 2) := by
    have h := (abs_le.1 (hs8 (M / 2) hhalf1)).1
    linarith
  -- `log (M/2)` is at most `log M`
  have hle : Real.log (M / 2) ≤ Real.log M := by
    rw [hlogsplit]; linarith
  have h1le : (1 : ℝ) + Real.log (M / 2) ≤ 1 + Real.log M := by linarith
  have hbound : C * (1 + Real.log (M / 2)) ≤ C * (1 + Real.log M) :=
    mul_le_mul_of_nonneg_left h1le hC
  -- the square comparison
  have hsq : (Real.log M) ^ 2 - 2 * Real.log 2 * (1 + Real.log M)
      ≤ (Real.log (M / 2)) ^ 2 := by
    rw [hlogsplit]
    nlinarith [sq_nonneg (Real.log 2), hlog2, hlogM]
  have hstep : (Real.log M) ^ 2 - (C + 2 * Real.log 2) * (1 + Real.log M)
      ≤ lem8Sum α (M / 2) := by
    have := hlow
    nlinarith [hsq, hbound]
  calc (Real.log M) ^ 2 - (C + 2 * Real.log 2) * (1 + Real.log M)
      ≤ lem8Sum α (M / 2) := hstep
    _ ≤ diagCorr α M := lem8Sum_le_diagCorr hM0

/-! ## 4. Bridge to the repo's current `D4.DualDP` -/

/-- At the time of writing, the repo's `D4.DualDP` carries the exponent `s - 1` (it
originally carried `1 - s`).  Recorded here so a
later reader sees which convention the hypotheses of `Assumed.lean` are stated in. -/
theorem DualDP_eq_DualDPs (α M t : ℝ) : DualDP α M t = DualDPs α M t := rfl

/-! ## 5. Axiom check -/

#print axioms M6.norm_term_of_DualDP
#print axioms M6.DualDP_eq_DualDPs
#print axioms M6.DualDPs_eq_grouped
#print axioms M6.DualDPa_eq_grouped
#print axioms M6.norm_sq_term_S
#print axioms M6.norm_sq_term_A
#print axioms M6.lem8Sum_le_diagCorr
#print axioms M6.diagCorr_le_diagRepo
#print axioms M6.diagCorr_nonneg
#print axioms M6.eventually_diagCorr_lower
#print axioms M6.log_half_sq
#print axioms M6.diagCorr_ge_log_sq_sub

end M6
