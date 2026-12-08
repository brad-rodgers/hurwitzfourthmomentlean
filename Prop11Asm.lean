import P11Asm

/-!
# Proposition 11, replacement assembly: one-sided smooth majorant + statistical collar

The theorem is `D4.Prop11Asm.prop11_of_components_v2`; every name added here is inside
`namespace D4.Prop11Asm`, so this file can be imported together with `CollarSide.lean` and
`SigmaFourier.lean` without duplicate-declaration clashes.

`P11Asm.prop11_of_components` is dead: its hypothesis `hCollar` asks for a decomposition
`1_[1,2] = η − ρ`, which `Collar.no_continuous_collar_decomposition` proves impossible.  The paper's
Proposition 11 never uses such a decomposition.  It uses a **one-sided smooth
majorant** `1_[1,2] ≤ σ ≤ 1_[1−θ,2+θ]` and charges the collar `σ − 1_[1,2]` to the mean squares of
`A` and `B` on the two side intervals.  This file is the replacement: it derives `Prop11 α` from

* the collar `CollarSide α` (the four side mean squares are `o((log T)²)`);
* a smooth bump `σ_θ` with `1_[1,2] ≤ σ_θ ≤ 1_[1−θ,2+θ]` and the two Fourier bounds
  `‖σ̂_θ ξ‖ ≤ C₀` and `‖σ̂_θ ξ‖ ≤ C_σ θ^{-2} |ξ|^{-3}`;
* the two counting estimates §5.1/§5.2 in the `nearMass`/`farMass` form of `P11Asm`;
* the reindexing identity (the paper's (15) → (16)).

The analytic content is `collar_split` (the exact identity
`∫_T^{2T} Re(A conj B) = ∫_{(1−θ)T}^{(2+θ)T} σ(t/T) Re(A conj B) − (side integrals)`, plus
`|Re(A conj B)| ≤ (‖A‖² + ‖B‖²)/2`), and `smooth_window_bound_gen` (the kernel split
`window_split` at `c₀ = C₀`, `c₁ = C_σ θ^{-2}`, with the §6 budget in the form
`(2 C₀ C₁ + C₀ C₂ + C C₃ + C)(log T)^{11/6}`, which is `o((log T)²)`).

Everything constant-heavy in `P11Asm` (`window_split`, `eta_budget`, `sCut`, `delta`, the
`11/6 < 2` exponent budget of `D8Near.lean`) survives; only the final line changes:
`‖η̂‖ + ‖ρ̂‖ ≥ |b1|` is replaced by the collar inequality.

## The hypotheses of `prop11_of_components_v2`, exactly

```
{α : ℝ} {Cσ C₀ C₁ C₂ C₃ : ℝ}
(hα : 0 < α)
(hCσ : 0 < Cσ) (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
(hCollar : CollarSide α)
(hBump : ∀ θ, 0 < θ → θ < 1/2 → ∃ σ : ℝ → ℝ, SmoothBump θ Cσ C₀ σ)
(hData : ∃ T₁, ∀ T ≥ T₁, ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
    (∀ p ∈ S, 0 ≤ w p) ∧
    (∀ s > 0, nearMass S w lam T s ≤ C₁(1 + log T) + C₂ δ_T s (log T)²) ∧
    (∀ s > 0, farMass S w lam T s ≤ C₃ δ_T (log T)² / s² + 1) ∧
    (∀ θ, 0 < θ → θ < 1/2 → ∀ σ, SmoothBump θ Cσ C₀ σ →
       |(1/T) ∫_{t=(1−θ)T}^{(2+θ)T} σ(t/T) Re(A α T t · conj B α T t)|
         ≤ ∑_{p∈S} w p ‖σ̂_θ(T λ_p)‖))
⊢ Prop11 α
```

`SmoothBump θ Cσ C₀ σ` is the record

```
hcont    : Continuous σ
hone     : ∀ u ∈ [1,2], σ u = 1
hnonneg  : ∀ u, 0 ≤ σ u
hle_one  : ∀ u, σ u ≤ 1
hsupp    : ∀ u, σ u ≠ 0 → u ∈ [1−θ, 2+θ]
hL1      : ∀ ξ, ‖σ̂_θ ξ‖ ≤ C₀
hdecay   : ∀ ξ ≠ 0, ‖σ̂_θ ξ‖ ≤ C_σ θ^{-2} |ξ|^{-3}
```

where `σ̂_θ ξ = ∫_ℝ (σ_θ u : ℂ) * exp(I ξ u) du` (`sigmaHat`), the convention of the target
`SigmaFourier.lean`.  `norm_ft_eq_norm_sigmaHat` records that this has the same modulus as
`P11Asm.ft` (`e^{-iξu}`), so either convention may be used for the reindexing.

Taking `C₀ = 2` recovers the bound `‖σ̂‖ ≤ 2`; the general `C₀` is free because the
budget `(2 C₀ C₁ + C₀ C₂ + C C₃ + C)(log T)^{11/6}` is `o((log T)²)` for any fixed constants.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff

noncomputable section

namespace D4

/-! Every new name of this file lives in `D4.Prop11Asm`, so that this file can be imported
together with `CollarSide.lean` / `SigmaFourier.lean` (which define `D4.CollarSide` etc.). -/
namespace Prop11Asm

/-! ## 0. The bump data -/

/-- Fourier transform of a real bump in the sign convention of `SigmaFourier.lean`:
`σ̂ ξ = ∫_ℝ σ(u) e^{iξu} du`. -/
def sigmaHat (σ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ u : ℝ, (σ u : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))

/-- `‖ft σ ξ‖ = ‖sigmaHat σ ξ‖`: the two sign conventions agree in modulus (complex conjugation
followed by `u ↦ u`).  So a bound proved for `sigmaHat` transfers to `P11Asm.ft`. -/
theorem norm_ft_eq_norm_sigmaHat (σ : ℝ → ℝ) (ξ : ℝ) : ‖ft σ ξ‖ = ‖sigmaHat σ ξ‖ := by
  have hconj : sigmaHat σ ξ = starRingEnd ℂ (ft σ ξ) := by
    rw [sigmaHat, ft, ← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    rw [Complex.conj_I]
    push_cast
    ring_nf
  rw [hconj, RCLike.norm_conj]

/-- The data of a smooth one-sided majorant of `1_[1,2]`, in the form §4 of the paper uses:
`σ = 1` on `[1,2]`, `0 ≤ σ ≤ 1`, `supp σ ⊆ [1−θ, 2+θ]`, `‖σ̂‖ ≤ C₀` and
`‖σ̂ ξ‖ ≤ C_σ θ^{-2} |ξ|^{-3}`. -/
structure SmoothBump (θ Cσ C₀ : ℝ) (σ : ℝ → ℝ) : Prop where
  hcont : Continuous σ
  hone : ∀ u ∈ Set.Icc (1 : ℝ) 2, σ u = 1
  hnonneg : ∀ u, 0 ≤ σ u
  hle_one : ∀ u, σ u ≤ 1
  hsupp : ∀ u, σ u ≠ 0 → u ∈ Set.Icc (1 - θ) (2 + θ)
  hL1 : ∀ ξ : ℝ, ‖sigmaHat σ ξ‖ ≤ C₀
  hdecay : ∀ ξ : ℝ, ξ ≠ 0 → ‖sigmaHat σ ξ‖ ≤ Cσ * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ)

/-! ## 1. The collar predicate and the collar split -/

/-- The four side integrals of the collar. -/
def CollarQuant (α T θ : ℝ) : ℝ :=
  (∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2) + (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2)
    + (∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2) + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2)

/-- The collar: on the two side windows the mean squares of `A` and `B` are `o(1)·(log T)²`,
uniformly for `θ` below some `θ₀(η)`.  (`CollarSide`; restated here because
`CollarSide.lean` may not be in the tree yet.) -/
def CollarSide (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (1 / T) * CollarQuant α T θ ≤ η * (Real.log T) ^ 2

/-- `|Re(A · conj B)| ≤ (‖A‖² + ‖B‖²)/2`. -/
theorem re_AB_le (α T t : ℝ) :
    |(AB α T t).re| ≤ (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2 := by
  have h1 : |(AB α T t).re| ≤ ‖AB α T t‖ := Complex.abs_re_le_norm _
  have h2 : ‖AB α T t‖ = ‖A α T t‖ * ‖B α T t‖ := by simp [AB]
  have h3 : 0 ≤ ‖A α T t‖ := norm_nonneg _
  have h4 : 0 ≤ ‖B α T t‖ := norm_nonneg _
  have h5 : 2 * ‖A α T t‖ * ‖B α T t‖ ≤ ‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A α T t‖ - ‖B α T t‖)]
  linarith

theorem continuous_normA_sq {α : ℝ} (hα : 0 < α) (T : ℝ) :
    Continuous fun t : ℝ => ‖A α T t‖ ^ 2 :=
  ((continuous_A hα T).norm).pow 2

theorem continuous_normB_sq {α : ℝ} (hα : 0 < α) (T : ℝ) :
    Continuous fun t : ℝ => ‖B α T t‖ ^ 2 :=
  ((continuous_B hα T).norm).pow 2

/-- **The collar split.**  For a majorant `σ` of `1_[1,2]` (`0 ≤ σ ≤ 1`, `σ = 1` on `[1,2]`) the
sharp integral `∫_T^{2T} Re(A conj B)` differs from the smooth one
`∫_{(1−θ)T}^{(2+θ)T} σ(t/T) Re(A conj B)` by at most half the four side mean squares.  This is the
paper's `∫σAB − ∫_T^{2T}AB ≤ (2ε + o(1))(log T)²`, with the collar charged to `‖A‖², ‖B‖²`. -/
theorem collar_split {α T θ : ℝ} (hα : 0 < α) (hT : 0 < T) (hθ : 0 < θ)
    {σ : ℝ → ℝ} (hσc : Continuous σ)
    (hσ1 : ∀ u ∈ Set.Icc (1 : ℝ) 2, σ u = 1)
    (hσ0 : ∀ u, 0 ≤ σ u) (hσm : ∀ u, σ u ≤ 1) :
    |IC α T| ≤
      |∫ t in ((1 - θ) * T)..((2 + θ) * T), (σ (t / T) : ℝ) * (AB α T t).re|
        + (1 / 2) * CollarQuant α T θ := by
  set a := (1 - θ) * T with ha
  set b := T with hb
  set c := 2 * T with hc
  set d := (2 + θ) * T with hd
  have hab : a ≤ b := by rw [ha, hb]; nlinarith
  have hbc : b ≤ c := by rw [hb, hc]; linarith
  have hcd : c ≤ d := by rw [hc, hd]; nlinarith
  set f : ℝ → ℝ := fun t => (σ (t / T) : ℝ) * (AB α T t).re with hf
  have hfc : Continuous f := by
    rw [hf]
    exact (hσc.comp (continuous_id.div_const T)).mul
      (Complex.continuous_re.comp (continuous_AB hα T))
  have hfi : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y =>
    hfc.intervalIntegrable _ _
  -- `f = Re(A conj B)` on `[T, 2T]`
  have hmid : ∫ t in b..c, f t = IC α T := by
    have hcongr : ∫ t in b..c, f t = ∫ t in b..c, (AB α T t).re := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hbc] at ht
      obtain ⟨ht1, ht2⟩ := ht
      have hdiv : t / T ∈ Set.Icc (1 : ℝ) 2 := by
        constructor
        · rw [le_div_iff₀ hT]; linarith [hb ▸ ht1]
        · rw [div_le_iff₀ hT]; linarith [hc ▸ ht2]
      simp only [hf, hσ1 _ hdiv, one_mul]
    rw [hcongr, hb, hc]
    rfl
  have h1 : ∫ t in a..c, f t = (∫ t in a..b, f t) + ∫ t in b..c, f t :=
    (integral_add_adjacent_intervals (hfi a b) (hfi b c)).symm
  have h2 : ∫ t in a..d, f t = (∫ t in a..c, f t) + ∫ t in c..d, f t :=
    (integral_add_adjacent_intervals (hfi a c) (hfi c d)).symm
  have hJ : ∫ t in a..d, f t = (∫ t in a..b, f t) + IC α T + ∫ t in c..d, f t := by
    rw [h2, h1, hmid]
  -- the two side bounds
  have hgcont : Continuous fun t : ℝ => (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2 :=
    ((continuous_normA_sq hα T).add (continuous_normB_sq hα T)).div_const 2
  have hside : ∀ x y : ℝ, x ≤ y → |∫ t in x..y, f t| ≤
      (1 / 2) * (∫ t in x..y, ‖A α T t‖ ^ 2) + (1 / 2) * (∫ t in x..y, ‖B α T t‖ ^ 2) := by
    intro x y hxy
    have hpt : ∀ t : ℝ, ‖f t‖ ≤ (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2 := by
      intro t
      have hp1 : ‖f t‖ = |σ (t / T)| * |(AB α T t).re| := by
        rw [hf]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ0 _)]
      have hp2 : |σ (t / T)| ≤ 1 := by
        rw [abs_of_nonneg (hσ0 _)]; exact hσm _
      have hp3 : |(AB α T t).re| ≤ (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2 := re_AB_le α T t
      have hp4 : 0 ≤ |(AB α T t).re| := abs_nonneg _
      calc ‖f t‖ = |σ (t / T)| * |(AB α T t).re| := hp1
        _ ≤ 1 * |(AB α T t).re| := mul_le_mul_of_nonneg_right hp2 hp4
        _ = |(AB α T t).re| := one_mul _
        _ ≤ (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2 := hp3
    have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := x) (b := y)
      (f := f) (g := fun t => (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2) hxy
      (ae_of_all _ fun t _ => hpt t) (hgcont.intervalIntegrable _ _)
    rw [Real.norm_eq_abs] at hbound
    have hAs : IntervalIntegrable (fun t : ℝ => (1 / 2) * ‖A α T t‖ ^ 2) volume x y :=
      (continuous_const.mul (continuous_normA_sq hα T)).intervalIntegrable _ _
    have hBs : IntervalIntegrable (fun t : ℝ => (1 / 2) * ‖B α T t‖ ^ 2) volume x y :=
      (continuous_const.mul (continuous_normB_sq hα T)).intervalIntegrable _ _
    have hsplit : ∫ t in x..y, (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2
        = (1 / 2) * (∫ t in x..y, ‖A α T t‖ ^ 2) + (1 / 2) * (∫ t in x..y, ‖B α T t‖ ^ 2) := by
      rw [show ∫ t in x..y, (‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2) / 2
          = ∫ t in x..y, ((1 / 2) * ‖A α T t‖ ^ 2 + (1 / 2) * ‖B α T t‖ ^ 2) from
        intervalIntegral.integral_congr fun t _ => by ring]
      rw [integral_add hAs hBs, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hsplit] at hbound
    exact hbound
  have hleft := hside a b hab
  have hright := hside c d hcd
  have hICeq : IC α T = (∫ t in a..d, f t) - (∫ t in a..b, f t) - ∫ t in c..d, f t := by
    linarith [hJ]
  rw [hICeq, CollarQuant]
  have h1' : |(∫ t in a..d, f t) - (∫ t in a..b, f t) - ∫ t in c..d, f t|
      ≤ |∫ t in a..d, f t| + |∫ t in a..b, f t| + |∫ t in c..d, f t| := by
    have h2' : |(∫ t in a..d, f t) - (∫ t in a..b, f t) - ∫ t in c..d, f t|
        ≤ |(∫ t in a..d, f t) - (∫ t in a..b, f t)| + |∫ t in c..d, f t| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((∫ t in a..d, f t) - (∫ t in a..b, f t)) (-(∫ t in c..d, f t))
    have h3 : |(∫ t in a..d, f t) - (∫ t in a..b, f t)|
        ≤ |∫ t in a..d, f t| + |∫ t in a..b, f t| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∫ t in a..d, f t) (-(∫ t in a..b, f t))
    linarith
  have hsum : (∫ t in a..b, ‖A α T t‖ ^ 2) + (∫ t in c..d, ‖A α T t‖ ^ 2)
      + ((∫ t in a..b, ‖B α T t‖ ^ 2) + (∫ t in c..d, ‖B α T t‖ ^ 2))
      = (∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2) + (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2)
        + (∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2) + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2) := by
    rw [ha, hb, hc, hd]
    ring
  linarith [h1', hleft, hright, hsum]

/-! ## 2. The final `o((log T)²)` step -/

/-- **Absorbing a power into `(log T)²`.**  If `c < 2` and `ε > 0` then `K (log T)^c ≤ ε (log T)²`
for all large `T`.  (The body of `prop11_of_rpow`, isolated.) -/
theorem exists_rpow_le_mul_sq {K c ε : ℝ} (hc : c < 2) (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → K * (Real.log T) ^ c ≤ ε * (Real.log T) ^ 2 := by
  set A := max (K / ε) 0 with hA
  have hKA : K ≤ ε * A := by
    have h1 : K / ε ≤ A := le_max_left _ _
    have h2 : ε * (K / ε) = K := by field_simp
    calc K = ε * (K / ε) := h2.symm
      _ ≤ ε * A := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
  have hpos : (0 : ℝ) < 2 - c := by linarith
  obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop hpos) A
  refine ⟨Real.exp (max m 1), fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlog : max m 1 ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hT
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_right _ _) hlog
  have hLpos : 0 < Real.log T := lt_of_lt_of_le one_pos hL1
  have hLm : m ≤ Real.log T := le_trans (le_max_left _ _) hlog
  have hpow : A ≤ (Real.log T) ^ (2 - c) := hm _ hLm
  have hKe : K ≤ ε * (Real.log T) ^ (2 - c) :=
    le_trans hKA (mul_le_mul_of_nonneg_left hpow (le_of_lt hε))
  have hcpos : (0 : ℝ) ≤ (Real.log T) ^ c := Real.rpow_nonneg (le_of_lt hLpos) c
  calc K * (Real.log T) ^ c ≤ (ε * (Real.log T) ^ (2 - c)) * (Real.log T) ^ c :=
        mul_le_mul_of_nonneg_right hKe hcpos
    _ = ε * ((Real.log T) ^ (2 - c) * (Real.log T) ^ c) := by ring
    _ = ε * (Real.log T) ^ ((2 - c) + c) := by rw [Real.rpow_add hLpos]
    _ = ε * (Real.log T) ^ 2 := by
        rw [show (2 - c) + c = (2 : ℝ) by ring, Real.rpow_two]

/-! ## 3. The smooth window at a general mass constant -/

/-- **The smooth window.**  For weights `w ≥ 0`, phases `lam` satisfying §5.1 and §5.2 at `T`, and
a kernel `k` with `‖k ξ‖ ≤ C₀` and `‖k ξ‖ ≤ C (log T)^{1/4} |ξ|^{-3}`, the weighted sum is
`≤ (2 C₀ C₁ + C₀ C₂ + C C₃ + C)(log T)^{11/6} = o((log T)²)`.

This is `window_split` at `c₀ = C₀`, `c₁ = C (log T)^{1/4}` and `s = sCut T`, followed by the §6
budget of `eta_budget` with the factor `2` replaced by the general `C₀`. -/
theorem smooth_window_bound_gen {ι : Type*} {C C₀ C₁ C₂ C₃ : ℝ}
    (hC : 0 < C) (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (_h2 : 0 ≤ C₂) (_h3 : 0 ≤ C₃)
    {S : Finset ι} {w lam : ι → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) {T : ℝ}
    (hL : 1 ≤ Real.log T)
    (hN : ∀ s : ℝ, 0 < s →
      nearMass S w lam T s ≤ C₁ * (1 + Real.log T) + C₂ * delta T * s * (Real.log T) ^ 2)
    (hF : ∀ s : ℝ, 0 < s →
      farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 / s ^ 2 + 1)
    (k : ℝ → ℂ) (hk₀ : ∀ ξ : ℝ, ‖k ξ‖ ≤ C₀)
    (hk₃ : ∀ ξ : ℝ, ξ ≠ 0 → ‖k ξ‖ ≤ C * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ)) :
    ∑ p ∈ S, w p * ‖k (T * lam p)‖
      ≤ (2 * C₀ * C₁ + C₀ * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
  have hLpos : 0 < Real.log T := by linarith
  have hsS : 0 < sCut T := by rw [sCut]; exact Real.rpow_pos_of_pos hLpos _
  have hc1 : 0 ≤ C * (Real.log T) ^ (1 / 4 : ℝ) := by
    have := Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ)
    positivity
  have hNear' : ∀ s : ℝ, 0 < s →
      nearMass S w lam T s ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * s := by
    intro s hs
    have h := hN s hs
    rwa [show C₂ * delta T * s * (Real.log T) ^ 2 = C₂ * delta T * (Real.log T) ^ 2 * s by ring]
      at h
  have hFar' : ∀ s : ℝ, 0 < s →
      farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 * (s ^ 2)⁻¹ + 1 := by
    intro s hs
    have h := hF s hs
    rwa [div_eq_mul_inv] at h
  have hsplit := window_split (T := T) (c₀ := C₀) (c₁ := C * (Real.log T) ^ (1 / 4 : ℝ))
    (s := sCut T) (A₀ := C₁ * (1 + Real.log T)) (A₁ := C₂ * delta T * (Real.log T) ^ 2)
    (B := C₃ * delta T * (Real.log T) ^ 2) (η₀ := 1)
    S w lam hw h0 hc1 k hk₀ hk₃ hsS (hNear' (sCut T) hsS) (hFar' (sCut T) hsS)
  have hconv : C₀ * (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
        + (C * (Real.log T) ^ (1 / 4 : ℝ)) *
          (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1)
      = C₀ * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
            * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
        + C * (Real.log T) ^ (1 / 4 : ℝ) *
          (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
            * (Real.log T) ^ (-(1 / 6) : ℝ) + 1) := by
    rw [sCut_inv_sq hLpos]
    simp only [delta, sCut]
    ring
  rw [hconv] at hsplit
  -- the §6 budget
  have hdist : C₀ * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
        * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
      = C₀ * (C₁ * (1 + Real.log T))
        + C₀ * (C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ (1 / 12 : ℝ)
            * (Real.log T) ^ 2)) := by ring
  rw [← Real.rpow_two] at hsplit hdist
  rw [hdist, key_near hLpos] at hsplit
  have hfar_split : C * (Real.log T) ^ (1 / 4 : ℝ) *
        (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
          * (Real.log T) ^ (-(1 / 6) : ℝ) + 1)
      = C * (Real.log T) ^ (1 / 4 : ℝ) *
          (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
            * (Real.log T) ^ (-(1 / 6) : ℝ))
        + C * (Real.log T) ^ (1 / 4 : ℝ) := by ring
  rw [← Real.rpow_two] at hfar_split
  rw [hfar_split, key_far hLpos] at hsplit
  have hPpos : (0 : ℝ) < (Real.log T) ^ (11 / 6 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hPle : Real.log T ≤ (Real.log T) ^ (11 / 6 : ℝ) := le_rpow_116 hL
  have h4le : (Real.log T) ^ (1 / 4 : ℝ) ≤ (Real.log T) ^ (11 / 6 : ℝ) :=
    rpow_le_rpow' hL (show (1 : ℝ) / 4 ≤ 11 / 6 by norm_num)
  -- `C₀ C₁ (1 + L) ≤ 2 C₀ C₁ L^{11/6}`
  have hA : C₀ * (C₁ * (1 + Real.log T)) ≤ 2 * C₀ * C₁ * (Real.log T) ^ (11 / 6 : ℝ) := by
    have h2L : 1 + Real.log T ≤ 2 * Real.log T := by linarith
    have hstep1 : C₀ * (C₁ * (1 + Real.log T)) ≤ C₀ * (C₁ * (2 * Real.log T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2L h1) h0
    have hstep2 : C₀ * (C₁ * (2 * Real.log T)) = 2 * C₀ * C₁ * Real.log T := by ring
    have hstep3 : 2 * C₀ * C₁ * Real.log T ≤ 2 * C₀ * C₁ * (Real.log T) ^ (11 / 6 : ℝ) := by
      have hnn : (0 : ℝ) ≤ 2 * C₀ * C₁ := by positivity
      exact mul_le_mul_of_nonneg_left hPle hnn
    linarith
  -- the remaining terms
  have hD : C * (Real.log T) ^ (1 / 4 : ℝ) ≤ C * (Real.log T) ^ (11 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_left h4le (le_of_lt hC)
  have hgoal : (2 * C₀ * C₁ + C₀ * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ)
      = 2 * C₀ * C₁ * (Real.log T) ^ (11 / 6 : ℝ) + C₀ * C₂ * (Real.log T) ^ (11 / 6 : ℝ)
        + C * C₃ * (Real.log T) ^ (11 / 6 : ℝ) + C * (Real.log T) ^ (11 / 6 : ℝ) := by ring
  rw [hgoal]
  linarith [hsplit, hA, hD]

/-! ## 4. The assembly: `CollarSide` + the smooth window `⇒ Prop11` -/

/-- **Proposition 11, assembled from the one-sided majorant and the statistical collar.**
See the module docstring for the exact shape of every hypothesis. -/
theorem prop11_of_components_v2 {α : ℝ} {Cσ C₀ C₁ C₂ C₃ : ℝ}
    (hα : 0 < α) (hCσ : 0 < Cσ) (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hCollar : CollarSide α)
    (hBump : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∃ σ : ℝ → ℝ, SmoothBump θ Cσ C₀ σ)
    (hData : ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          (∀ s : ℝ, 0 < s →
            nearMass S w lam T s ≤ C₁ * (1 + Real.log T) + C₂ * delta T * s * (Real.log T) ^ 2) ∧
          (∀ s : ℝ, 0 < s →
            farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 / s ^ 2 + 1) ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), SmoothBump θ Cσ C₀ σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖sigmaHat σ (T * lam p)‖)) :
    Prop11 α := by
  intro ε hε
  obtain ⟨θ₀, hθ₀pos, hθ₀⟩ := hCollar ε hε
  obtain ⟨Td, hTd⟩ := hData
  set θ : ℝ := min θ₀ (1 / 4) with hθdef
  have hθpos : 0 < θ := lt_min hθ₀pos (by norm_num)
  have hθle : θ ≤ θ₀ := min_le_left _ _
  have hθhalf : θ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨σ, hσ⟩ := hBump θ hθpos hθhalf
  obtain ⟨Tc, hTc⟩ := hθ₀ θ hθpos hθle
  have hθ2pos : 0 < θ ^ 2 := pow_pos hθpos 2
  have hCpos : 0 < Cσ * (θ ^ 2)⁻¹ := mul_pos hCσ (inv_pos.mpr hθ2pos)
  have hε2 : 0 < ε / 2 := by linarith
  set K : ℝ := 2 * C₀ * C₁ + C₀ * C₂ + Cσ * (θ ^ 2)⁻¹ * C₃ + Cσ * (θ ^ 2)⁻¹ with hK
  obtain ⟨Tε, hTε⟩ := exists_rpow_le_mul_sq (K := K) (c := 11 / 6) (ε := ε / 2) (by norm_num) hε2
  refine ⟨max (max Td Tc) (max Tε (Real.exp 257)), fun T hT => ?_⟩
  obtain ⟨hTa, hTb⟩ := max_le_iff.mp hT
  obtain ⟨hTd', hTc'⟩ := max_le_iff.mp hTa
  obtain ⟨hTε', hTexp⟩ := max_le_iff.mp hTb
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 257) hTexp
  have hLgt : 256 < Real.log T := by
    refine (Real.lt_log_iff_exp_lt hTpos).mpr ?_
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hTexp
  have hL1 : 1 ≤ Real.log T := by linarith
  obtain ⟨S, w, lam, hw, hNear, hFar, hReindex⟩ := hTd T hTd'
  -- (a) the decay of `σ̂` in the form the kernel split needs
  have hdecay' : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖sigmaHat σ ξ‖ ≤ Cσ * (θ ^ 2)⁻¹ * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) := by
    intro ξ hξ
    have h := hσ.hdecay ξ hξ
    have hz : (0 : ℝ) ≤ |ξ| ^ (-3 : ℤ) := zpow_nonneg (abs_nonneg ξ) _
    have hM : (1 : ℝ) ≤ (Real.log T) ^ (1 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hnn : (0 : ℝ) ≤ Cσ * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ) := by positivity
    have h2' : Cσ * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ)
        ≤ Cσ * (θ ^ 2)⁻¹ * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) := by
      nlinarith [hnn, hM]
    linarith
  -- (b) the smooth window
  have hsm : ∑ p ∈ S, w p * ‖sigmaHat σ (T * lam p)‖
      ≤ K * (Real.log T) ^ (11 / 6 : ℝ) := by
    have h := smooth_window_bound_gen (C := Cσ * (θ ^ 2)⁻¹) (C₀ := C₀) (C₁ := C₁) (C₂ := C₂)
      (C₃ := C₃) hCpos h0 h1 h2 h3 hw hL1 hNear hFar (k := sigmaHat σ) hσ.hL1 hdecay'
    rw [hK]
    exact h
  -- (c) the reindexing and the collar
  set J : ℝ := ∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re with hJ
  have hRe : |(1 / T) * J| ≤ ∑ p ∈ S, w p * ‖sigmaHat σ (T * lam p)‖ :=
    hReindex θ hθpos hθhalf σ hσ
  have hCol : (1 / T) * CollarQuant α T θ ≤ ε * (Real.log T) ^ 2 := hTc T hTc'
  -- (d) the collar split
  have hsplit := collar_split hα hTpos hθpos hσ.hcont hσ.hone hσ.hnonneg hσ.hle_one
  rw [← hJ] at hsplit
  have hTinv_pos : (0 : ℝ) < 1 / T := div_pos one_pos hTpos
  have habsJ : |(1 / T) * J| = (1 / T) * |J| := by
    rw [abs_mul, abs_of_pos hTinv_pos]
  have habsIC : |(1 / T) * IC α T| = (1 / T) * |IC α T| := by
    rw [abs_mul, abs_of_pos hTinv_pos]
  have hcore : (1 / T) * |IC α T| ≤ |(1 / T) * J| + (1 / 2) * ((1 / T) * CollarQuant α T θ) := by
    rw [habsJ]
    have h := mul_le_mul_of_nonneg_left hsplit (le_of_lt hTinv_pos)
    calc (1 / T) * |IC α T| ≤ (1 / T) * (|J| + (1 / 2) * CollarQuant α T θ) := h
      _ = (1 / T) * |J| + (1 / 2) * ((1 / T) * CollarQuant α T θ) := by ring
  rw [habsIC]
  have hstep : (1 / T) * |IC α T|
      ≤ K * (Real.log T) ^ (11 / 6 : ℝ) + (1 / 2) * (ε * (Real.log T) ^ 2) := by
    have h2' : (1 / 2) * ((1 / T) * CollarQuant α T θ) ≤ (1 / 2) * (ε * (Real.log T) ^ 2) := by
      linarith
    have h1' : |(1 / T) * J| ≤ K * (Real.log T) ^ (11 / 6 : ℝ) := le_trans hRe hsm
    linarith
  have hfin := hTε T hTε'
  linarith

end Prop11Asm

end D4

/-! ## 5. Axiom check -/

#print axioms D4.Prop11Asm.norm_ft_eq_norm_sigmaHat
#print axioms D4.Prop11Asm.collar_split
#print axioms D4.Prop11Asm.smooth_window_bound_gen
#print axioms D4.Prop11Asm.prop11_of_components_v2
