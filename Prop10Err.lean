import M0
import Assumed
import Asym
import Lemma7Tool
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 10, the (9)-step: the `χ` factor and the error term

**Part A.** The gamma factor `χ` of the functional equation satisfies `‖χ(1/2 + it)‖ = 1` on
the critical line.  Proof: `χ s * χ (1-s) = 1` (Euler's reflection formula plus
`2 sin x cos x = sin 2x`), `conj (χ s) = χ (conj s)`, and `conj s = 1 - s` at `s = 1/2 + it`,
so `‖χ s‖² = χ s * conj (χ s) = 1`.
-/

namespace D4

#check @Complex.arg_ofReal_of_nonneg
#check @Complex.ofReal_ne_zero
#check @Complex.conj_ofReal
#check @Complex.cpow_neg_one
#check @Complex.conj_cpow
#check @Complex.sin_conj
#check @Complex.sin_pi_div_two_sub
#check @Complex.sin_pi_sub
#check @Complex.cpow_add
#check @Complex.cpow_one

/-! ## A. The conjugate of `χ` -/

theorem chi_conj (s : ℂ) : (starRingEnd ℂ) (chi s) = chi ((starRingEnd ℂ) s) := by
  have harg2 : Complex.arg (2 : ℂ) ≠ Real.pi := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.arg_ofReal_of_nonneg (by norm_num)]
    exact fun hc => absurd hc.symm (ne_of_gt Real.pi_pos)
  have h2 : (starRingEnd ℂ) ((2 : ℂ) ^ s) = (2 : ℂ) ^ ((starRingEnd ℂ) s) := by
    have h := Complex.conj_cpow (2 : ℂ) ((starRingEnd ℂ) s) harg2
    have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      simp [Complex.ext_iff]
    rw [h2c] at h
    simpa using h.symm
  have hargpi : Complex.arg (↑Real.pi : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt Real.pi_pos)]
    exact fun hc => absurd hc.symm (ne_of_gt Real.pi_pos)
  have hp : (starRingEnd ℂ) ((↑Real.pi : ℂ) ^ (s - 1)) =
      (↑Real.pi : ℂ) ^ ((starRingEnd ℂ) s - 1) := by
    have h := Complex.conj_cpow (↑Real.pi : ℂ) ((starRingEnd ℂ) (s - 1)) hargpi
    simp only [map_sub, map_one, Complex.conj_ofReal] at h
    simpa using h.symm
  have hs : (starRingEnd ℂ) (Complex.sin (↑Real.pi * s / 2)) =
      Complex.sin (↑Real.pi * ((starRingEnd ℂ) s) / 2) := by
    rw [← Complex.sin_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  have hg : (starRingEnd ℂ) (Complex.Gamma (1 - s)) =
      Complex.Gamma (1 - (starRingEnd ℂ) s) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp
  unfold chi
  rw [map_mul, map_mul, map_mul, h2, hp, hs, hg]

/-! ## B. `χ s * χ (1 - s) = 1` -/

theorem chi_mul_chi_one_sub {s : ℂ} (hs : Complex.sin (↑Real.pi * s) ≠ 0) :
    chi s * chi (1 - s) = 1 := by
  have hne2 : (2 : ℂ) ≠ 0 := by norm_num
  have hnepi : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (2 : ℂ) ^ s * (2 : ℂ) ^ (1 - s) = 2 := by
    rw [← Complex.cpow_add s (1 - s) hne2]
    rw [show s + (1 - s) = (1 : ℂ) by ring, Complex.cpow_one]
  have hp : (↑Real.pi : ℂ) ^ (s - 1) * (↑Real.pi : ℂ) ^ ((1 - s) - 1) =
      (↑Real.pi : ℂ)⁻¹ := by
    rw [← Complex.cpow_add (s - 1) ((1 - s) - 1) hnepi]
    rw [show (s - 1) + ((1 - s) - 1) = (-1 : ℂ) by ring, Complex.cpow_neg_one]
  have hsin2 : Complex.sin (↑Real.pi * (1 - s) / 2) = Complex.cos (↑Real.pi * s / 2) := by
    have h : ↑Real.pi * (1 - s) / 2 = ↑Real.pi / 2 - ↑Real.pi * s / 2 := by ring
    rw [h, Complex.sin_pi_div_two_sub]
  have hsin : Complex.sin (↑Real.pi * s / 2) * Complex.sin (↑Real.pi * (1 - s) / 2)
      = (1 / 2 : ℂ) * Complex.sin (↑Real.pi * s) := by
    rw [hsin2]
    have hd : Complex.sin (↑Real.pi * s)
        = 2 * (Complex.sin (↑Real.pi * s / 2) * Complex.cos (↑Real.pi * s / 2)) := by
      have h := Complex.sin_add (↑Real.pi * s / 2) (↑Real.pi * s / 2)
      rw [show ↑Real.pi * s / 2 + ↑Real.pi * s / 2 = ↑Real.pi * s by ring] at h
      rw [h]; ring
    rw [hd]; ring
  have h1ms : (1 : ℂ) - (1 - s) = s := by ring
  have hgamma : Complex.Gamma (1 - s) * Complex.Gamma (1 - (1 - s)) =
      ↑Real.pi / Complex.sin (↑Real.pi * s) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (1 - s)
    have hsin' : Complex.sin (↑Real.pi * (1 - s)) = Complex.sin (↑Real.pi * s) := by
      have h2' : ↑Real.pi * (1 - s) = ↑Real.pi - ↑Real.pi * s := by ring
      rw [h2', Complex.sin_pi_sub]
    rw [hsin'] at h
    exact h
  have hfac : chi s * chi (1 - s) = ((2 : ℂ) ^ s * (2 : ℂ) ^ (1 - s))
      * ((↑Real.pi : ℂ) ^ (s - 1) * (↑Real.pi : ℂ) ^ ((1 - s) - 1))
      * (Complex.sin (↑Real.pi * s / 2) * Complex.sin (↑Real.pi * (1 - s) / 2))
      * (Complex.Gamma (1 - s) * Complex.Gamma (1 - (1 - s))) := by
    unfold chi
    ring
  rw [hfac, h2, hp, hsin, hgamma]
  field_simp

/-! ## C. `sin (π (1/2 + it)) ≠ 0` and `‖χ(1/2+it)‖ = 1` -/

theorem sin_pi_mul_critical_ne_zero (t : ℝ) :
    Complex.sin (↑Real.pi * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 := by
  have harg : ↑Real.pi * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      = ↑Real.pi / 2 - (-(((Real.pi * t : ℝ) : ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [harg, Complex.sin_pi_div_two_sub, Complex.cos_neg]
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.cosh_pos _))

theorem norm_chi_critical (t : ℝ) : ‖chi (1 / 2 + (t : ℂ) * Complex.I)‖ = 1 := by
  have hconj : (starRingEnd ℂ) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      = 1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext
    · norm_num
    · simp [Complex.conj_im]
  have hsin : Complex.sin (↑Real.pi * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 :=
    sin_pi_mul_critical_ne_zero t
  have hprod : chi (1 / 2 + (t : ℂ) * Complex.I) *
      (starRingEnd ℂ) (chi (1 / 2 + (t : ℂ) * Complex.I)) = 1 := by
    rw [chi_conj, hconj, chi_mul_chi_one_sub hsin]
  have hns : Complex.normSq (chi (1 / 2 + (t : ℂ) * Complex.I)) = 1 := by
    have h := hprod
    rw [Complex.mul_conj] at h
    have h' : ((Complex.normSq (chi (1 / 2 + (t : ℂ) * Complex.I)) : ℝ) : ℂ) =
        ((1 : ℝ) : ℂ) := by simpa using h
    exact_mod_cast h'
  have h2 : ‖chi (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hns
  rcases sq_eq_one_iff.mp h2 with h | h
  · exact h
  · have := norm_nonneg (chi (1 / 2 + (t : ℂ) * Complex.I))
    linarith

/-- On the critical line the `χ²` factor has modulus `1`, so it drops out of every norm. -/
theorem norm_chi_sq_mul (t : ℝ) (z : ℂ) :
    ‖chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, norm_chi_critical t]
  simp

/-! ## D. The dual cutoff of (9), and the pointwise error bound -/

/-- With the short cutoff chosen at `N = δ T`, equation (9) forces the dual cutoff
`M = (t/2π)² / N`.  This is the `M` of Proposition 10. -/
def Mf (T t : ℝ) : ℝ := (t / (2 * Real.pi)) ^ 2 / cutN T

lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
  rwa [Real.log_exp] at h

lemma delta_le_one {T : ℝ} (hT : 3 ≤ T) : delta T ≤ 1 := by
  unfold delta
  have h1 : (1 : ℝ) ≤ Real.log T :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) hT)
  calc (Real.log T) ^ (-(1 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num)
    _ = 1 := Real.one_rpow _

/-- `δ T * T → ∞`: every fixed `c` lies below `cutN T` eventually. -/
theorem eventually_le_cutN {c : ℝ} (_hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, c ≤ cutN T := by
  have h1 : ∀ᶠ T : ℝ in atTop, T ^ (3 / 4 : ℝ) ≤ cutN T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : (0 : ℝ) < T := by linarith
    have hlog : 0 < Real.log T := Real.log_pos hT
    have hlogT : Real.log T ≤ T := Real.log_le_self (le_of_lt hT0)
    have hpow : (Real.log T) ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hlog) hlogT (by norm_num)
    have hinv : T ^ (-(1 / 4) : ℝ) ≤ (Real.log T) ^ (-(1 / 4) : ℝ) := by
      rw [Real.rpow_neg (le_of_lt hT0), Real.rpow_neg (le_of_lt hlog)]
      simpa [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog _) hpow
    have hcut : T * T ^ (-(1 / 4) : ℝ) = T ^ (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add hT0, Real.rpow_one]
    show T ^ (3 / 4 : ℝ) ≤ cutN T
    have hfin := mul_le_mul_of_nonneg_left hinv (le_of_lt hT0)
    rw [cutN, delta, ← hcut]
    simpa [mul_comm] using hfin
  have h2 : ∀ᶠ T : ℝ in atTop, c ≤ T ^ (3 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop c
  filter_upwards [h1, h2] with T h1' h2'
  exact le_trans h2' h1'

/-- **The (9)-step, pointwise (generic in the dual polynomial).**

If the approximate functional equation holds with *some* dual polynomial `D` (i.e.
`ζ(1/2+it,α)² = DP α N t + χ²·D M t + O(N^{-1/2}t^ε)` for `NM = (t/2π)²`) and the long-cutoff
error at `X = 10T²` is `O(t^{-1+ε})`, then `B` differs from `χ²·D` at the forced dual cutoff
`M = (t/2π)²/(δT)` by `O((δT)^{-1/2}t^ε)` on `[T,2T]`.

Nothing about `D` is used except this one bound, so the statement is invariant under the
normalisation convention of the dual sum (the repo's `DualDP` uses exponent `1-s`, the paper's
AFE uses `s-1`; both fit). -/
theorem step9_pointwise_gen {α : ℝ} {D : ℝ → ℝ → ℂ} {C5 C6 ε : ℝ}
    (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hε : 0 < ε)
    (hAFE : ∀ (t : ℝ), 2 ≤ t → ∀ (N M : ℝ),
      1 / (100 * Real.pi ^ 2) ≤ N → 1 / (100 * Real.pi ^ 2) ≤ M →
      N * M = (t / (2 * Real.pi)) ^ 2 →
      ‖Zsq α t - DP α N t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D M t‖
        ≤ C5 * N ^ (-(1 / 2 : ℝ)) * t ^ (ε / 2))
    (hLong : ∀ (t : ℝ), 2 ≤ t → ∀ (X : ℝ), 2 * (t / (2 * Real.pi)) ^ 2 < X → X ≤ 25 * t ^ 2 →
      ‖Zsq α t - DP α X t‖ ≤ C6 * t ^ (-1 + ε)) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ, T ≤ t → t ≤ 2 * T →
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t‖
        ≤ (C5 + C6) * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε := by
  have hh : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity
  have hev : ∀ᶠ T : ℝ in atTop,
      (2 : ℝ) ≤ T ∧ (1 / (100 * Real.pi ^ 2)) ≤ cutN T ∧ cutN T ≤ T := by
    have h1 : ∀ᶠ T : ℝ in atTop, (1 / (100 * Real.pi ^ 2)) ≤ cutN T := eventually_le_cutN hh
    have h2 : ∀ᶠ T : ℝ in atTop, cutN T ≤ T := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
      have hd := delta_le_one hT
      calc cutN T = delta T * T := rfl
        _ ≤ 1 * T := mul_le_mul_of_nonneg_right hd (by linarith)
        _ = T := one_mul T
    filter_upwards [eventually_ge_atTop (2 : ℝ), h1, h2] with T hT h1' h2'
    exact ⟨hT, h1', h2'⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  exact ⟨T₀, fun T hT t ht1 ht2 => by
  obtain ⟨hT2, hNge, hNle⟩ := hT₀ T hT
  have hT0 : (0 : ℝ) < T := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have ht2' : 2 ≤ t := by linarith
  have hNpos : 0 < cutN T := cutN_pos (by linarith)
  have hQpos : 0 < (t / (2 * Real.pi)) ^ 2 := by
    have : (0 : ℝ) < t / (2 * Real.pi) := by positivity
    positivity
  have hNM : cutN T * Mf T t = (t / (2 * Real.pi)) ^ 2 := by
    rw [Mf]
    field_simp
  -- `M` is above `h`
  have hQge : T ^ 2 / (4 * Real.pi ^ 2) ≤ (t / (2 * Real.pi)) ^ 2 := by
    have hsq : T ^ 2 / (4 * Real.pi ^ 2) = (T / (2 * Real.pi)) ^ 2 := by
      rw [div_pow, mul_pow]; norm_num
    rw [hsq]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right ht1 (by positivity)
  have hMge : 1 / (100 * Real.pi ^ 2) ≤ Mf T t := by
    rw [Mf]
    have hnum : 0 < T ^ 2 / (4 * Real.pi ^ 2) := by positivity
    have hstep : T ^ 2 / (4 * Real.pi ^ 2) / T ≤ (t / (2 * Real.pi)) ^ 2 / cutN T := by
      have hA : T ^ 2 / (4 * Real.pi ^ 2) * cutN T
          ≤ (t / (2 * Real.pi)) ^ 2 * cutN T :=
        mul_le_mul_of_nonneg_right hQge (le_of_lt hNpos)
      have hB : (t / (2 * Real.pi)) ^ 2 * cutN T ≤ (t / (2 * Real.pi)) ^ 2 * T :=
        mul_le_mul_of_nonneg_left hNle (le_of_lt hQpos)
      rw [div_le_div_iff₀ hT0 hNpos]
      exact le_trans hA hB
    have heq : T ^ 2 / (4 * Real.pi ^ 2) / T = T / (4 * Real.pi ^ 2) := by
      have hTne : T ≠ 0 := ne_of_gt hT0
      field_simp
    have hlast : 1 / (100 * Real.pi ^ 2) ≤ T / (4 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have h1 : T / (4 * Real.pi ^ 2) ≤ (t / (2 * Real.pi)) ^ 2 / cutN T := by
      rw [← heq]; exact hstep
    linarith [hlast, h1]
  -- the two hypotheses of Theorem 5
  have hkey5 : ‖Zsq α t - DP α (cutN T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t‖
      ≤ C5 * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ (ε / 2) :=
    hAFE t ht2' (cutN T) (Mf T t) hNge hMge hNM
  -- the Corollary 6 bound at the long cutoff
  have hX1 : 2 * (t / (2 * Real.pi)) ^ 2 < cutX T := by
    have hle : t / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [ht2, hT0, Real.pi_pos, Real.two_le_pi]
    have h2 : (t / (2 * Real.pi)) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [cutX]
    nlinarith [h2]
  have hX2 : cutX T ≤ 25 * t ^ 2 := by
    rw [cutX]
    nlinarith
  have hkey6 : ‖Zsq α t - DP α (cutX T) t‖ ≤ C6 * t ^ (-1 + ε) :=
    hLong t ht2' (cutX T) hX1 hX2
  -- assemble
  have hdecomp : B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t
      = (Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t)
        - (Zsq α t - DP α (cutX T) t) := by
    unfold B
    ring
  rw [hdecomp]
  have htri := norm_sub_le (Zsq α t - DP α (cutN T) t
      - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t)
    (Zsq α t - DP α (cutX T) t)
  have hNnn : (0 : ℝ) ≤ (cutN T) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (le_of_lt hNpos) _
  have ht1' : (1 : ℝ) ≤ t := by linarith
  -- `t^(ε/2) ≤ t^ε`
  have hpow1 : t ^ (ε / 2) ≤ t ^ ε := by
    refine Real.rpow_le_rpow_of_exponent_le ht1' ?_
    linarith
  -- `t^{-1+ε} ≤ (δT)^{-1/2} t^ε`
  have hTle : T ≤ t ^ 2 := by nlinarith
  have hNle2 : cutN T ≤ t ^ 2 := le_trans hNle hTle
  have hpow2 : t ^ (-1 : ℝ) ≤ (cutN T) ^ (-(1 / 2) : ℝ) := by
    have hhalf : (cutN T) ^ (1 / 2 : ℝ) ≤ t := by
      have h1 : (cutN T) ^ (1 / 2 : ℝ) ≤ (t ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hNpos) hNle2 (by norm_num)
      have h2 : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
        rw [show (t ^ 2 : ℝ) = t ^ (2 : ℝ) by rw [Real.rpow_two],
          ← Real.rpow_mul (le_of_lt ht0), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.rpow_one]
      linarith [h1, h2]
    have hpos : (0 : ℝ) < (cutN T) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
    rw [Real.rpow_neg_one, Real.rpow_neg (le_of_lt hNpos)]
    simpa [one_div] using one_div_le_one_div_of_le hpos hhalf
  have hsplit : t ^ (-1 + ε) = t ^ (-1 : ℝ) * t ^ ε := Real.rpow_add ht0 _ _
  have hmono : C6 * t ^ (-1 + ε) ≤ C6 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ (hC6)
    exact mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg (le_of_lt ht0) _)
  have hmono1 : C5 * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2)
      ≤ C5 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by
    have hc : (0 : ℝ) ≤ C5 * (cutN T) ^ (-(1 / 2) : ℝ) :=
      mul_nonneg (hC5) hNnn
    calc C5 * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2)
        = (C5 * (cutN T) ^ (-(1 / 2) : ℝ)) * t ^ (ε / 2) := by ring
      _ ≤ (C5 * (cutN T) ^ (-(1 / 2) : ℝ)) * t ^ ε :=
          mul_le_mul_of_nonneg_left hpow1 hc
      _ = C5 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := by ring
  calc ‖(Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t)
        - (Zsq α t - DP α (cutX T) t)‖
      ≤ ‖Zsq α t - DP α (cutN T) t
          - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t‖
        + ‖Zsq α t - DP α (cutX T) t‖ := htri
    _ ≤ C5 * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ (ε / 2) + C6 * t ^ (-1 + ε) :=
        add_le_add hkey5 hkey6
    _ ≤ C5 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε)
        + C6 * ((cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε) := add_le_add hmono1 hmono
    _ = (C5 + C6) * (cutN T) ^ (-(1 / 2) : ℝ) * t ^ ε := by ring⟩

/-- **The (9)-step, pointwise** for the repo's `DualDP`, from the assumed `Theorem5` (and
`Cor6`).  This is the paper's displayed step with the corrected `δ^{-1/2}`: the paper writes
`O_ε(T^{-1/2+ε})`, Theorem 5 gives `O_ε(N^{-1/2}t^ε)` at `N = δT`. -/
theorem step9_pointwise (h5 : Theorem5) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h6 : Cor6 α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ t : ℝ, T ≤ t → t ≤ 2 * T →
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mf T t) t‖
        ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε := by
  have hh : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity
  have hh2 : 1 / (100 * Real.pi ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.two_le_pi]
  obtain ⟨C5, hC5, h5'⟩ := h5 (α / 2) (by linarith) (by linarith) (ε / 2) (by linarith)
    (1 / (100 * Real.pi ^ 2)) hh hh2
  obtain ⟨C6, hC6, h6'⟩ := h6 ε hε
  obtain ⟨T₀, hT₀⟩ := step9_pointwise_gen (α := α) (D := fun M t => DualDP α M t)
    (le_of_lt hC5) (le_of_lt hC6) hε
    (fun t ht N M hN hM hNM => h5' α (by linarith) (le_of_lt hα1) t ht N M hN hM hNM) h6'
  exact ⟨C5 + C6, by positivity, T₀, hT₀⟩

/-! ## E. Plumbing for the dual sum: modulus, monotonicity in the cutoff, continuity -/

lemma PhiTilde_nonneg (x : ℝ) : 0 ≤ PhiTilde x := by
  unfold PhiTilde
  have h := Phi_le_one x⁻¹
  linarith

/-- `Φ̃` is antitone: on `(0,∞)` it falls from `1` (near `0`) to `0` (beyond `2`). -/
lemma PhiTilde_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : PhiTilde b ≤ PhiTilde a := by
  have hinv : b⁻¹ ≤ a⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le ha hab
  have hmono : Phi a⁻¹ ≤ Phi b⁻¹ := by
    simp only [Phi]
    exact Real.smoothTransition.monotone (by linarith)
  unfold PhiTilde
  linarith

lemma norm_eFun (x : ℝ) : ‖eFun x‖ = 1 := by
  unfold eFun
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

/-- The modulus of the `(j₁,j₂)` term of `DualDP` — independent of `t`.

With the corrected exponent `s-1` (`s = 1/2+it`) each dual term has modulus
`(j₁j₂)^{-1/2} = 1/√(j₁j₂)`, so grouping by `n = j₁j₂` gives the diagonal `∑_n ‖c(n)‖²/n`, i.e.
`lem8Sum`. -/
lemma norm_DualDP_term (α M t : ℝ) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    ‖eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
        ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
        (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)‖
      = PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) / Real.sqrt ((j₁ : ℝ) * (j₂ : ℝ)) := by
  have hpos : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := by
    have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast hj₁
    have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast hj₂
    positivity
  rw [norm_mul, norm_mul, norm_eFun, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (PhiTilde_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hexp : ((1 / 2 + (t : ℂ) * Complex.I) - 1).re = -(1 / 2 : ℝ) := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
    norm_num
  rw [hexp, Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  ring

/-- `‖DualDP‖` is at most the sum of the moduli of its terms. -/
lemma norm_DualDP_le_modSum (α M t : ℝ) :
    ‖DualDP α M t‖ ≤ ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
      PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) / Real.sqrt ((j₁ : ℝ) * (j₂ : ℝ)) := by
  unfold DualDP
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j₁ hj₁ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j₂ hj₂ => ?_)
  exact le_of_eq (norm_DualDP_term α M t (Finset.mem_Icc.mp hj₁).1 (Finset.mem_Icc.mp hj₂).1)

/-- Continuity of the dual term in `t`. -/
lemma continuous_cpow_dual (z : ℝ) (hz : 0 < z) :
    Continuous fun t : ℝ => (z : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) := by
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz
  simp only [Complex.cpow_def_of_ne_zero hz0]
  exact Complex.continuous_exp.comp (by fun_prop)

/-- `t ↦ DualDP α M t` is continuous (as a finite sum of continuous terms). -/
theorem continuous_DualDP (α M : ℝ) : Continuous fun t : ℝ => DualDP α M t := by
  unfold DualDP
  refine continuous_finset_sum _ fun j₁ hj₁ => continuous_finset_sum _ fun j₂ hj₂ => ?_
  have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
  have hj₂1 : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
  have hpos : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := by
    have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast hj₁1
    have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast hj₂1
    positivity
  exact (continuous_const.mul (continuous_cpow_dual _ hpos)).mul continuous_const

/-! ## F. The `L²` comparison: from a pointwise bound to a mean-square bound

Part (c) of the (9)-step.  It uses only `|∫h| ≤ ∫|h|`, monotonicity of the integral and
Young's inequality `2uv ≤ λu² + v²/λ`, so it is stated for arbitrary functions — and therefore
applies to any normalisation of the dual sum. -/

/-- Young's inequality in the form used below. -/
lemma young_abs {u v lam : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hlam : 0 < lam) :
    2 * u * v ≤ lam * u ^ 2 + (1 / lam) * v ^ 2 := by
  have h : 0 ≤ (lam * u - v) ^ 2 * (1 / lam) := by positivity
  have h2 : (lam * u - v) ^ 2 * (1 / lam) = lam * u ^ 2 - 2 * u * v + (1 / lam) * v ^ 2 := by
    field_simp
    ring
  linarith [h, h2]

/-- **The `L²` bridge.**  If `f` and `g` differ pointwise by at most `e` on `[a,b]` and
`0 ≤ e`, then  `|∫f² − ∫g²| ≤ λ∫g² + (1+1/λ)∫e²`.

`f` will be `t ↦ ‖B α T t‖` and `g` the dual sum at the cutoff `(t/2π)²/(δT)`; the pointwise
input is `step9_pointwise`, and the `λ∫g²` term on the right is what the dual mean square
(Proposition 9 in dual form) has to bound. -/
theorem l2_bridge {a b : ℝ} (hab : a ≤ b) {f g e : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hIf : IntervalIntegrable (fun t => f t ^ 2) volume a b)
    (hIg : IntervalIntegrable (fun t => g t ^ 2) volume a b)
    (hIe : IntervalIntegrable (fun t => e t ^ 2) volume a b)
    (hpt : ∀ t ∈ Set.Icc a b, |f t - g t| ≤ e t)
    (he : ∀ t ∈ Set.Icc a b, 0 ≤ e t) :
    |(∫ t in a..b, f t ^ 2) - (∫ t in a..b, g t ^ 2)|
      ≤ lam * (∫ t in a..b, g t ^ 2) + (1 + 1 / lam) * (∫ t in a..b, e t ^ 2) := by
  have hIabs : IntervalIntegrable (fun t => |f t ^ 2 - g t ^ 2|) volume a b :=
    (hIf.sub hIg).abs
  have hmaj : IntervalIntegrable (fun t => lam * g t ^ 2 + (1 + 1 / lam) * e t ^ 2) volume a b :=
    (hIg.const_mul lam).add (hIe.const_mul (1 + 1 / lam))
  have hpoint : ∀ t ∈ Set.Icc a b, |f t ^ 2 - g t ^ 2|
      ≤ lam * g t ^ 2 + (1 + 1 / lam) * e t ^ 2 := by
    intro t ht
    have h1 : |f t - g t| ≤ e t := hpt t ht
    have he0 : 0 ≤ e t := he t ht
    have hfg : |f t + g t| ≤ e t + 2 * |g t| := by
      have hsum : f t + g t = (f t - g t) + 2 * g t := by ring
      rw [hsum]
      calc |(f t - g t) + 2 * g t| ≤ |f t - g t| + |2 * g t| := abs_add_le _ _
        _ ≤ e t + 2 * |g t| := by rw [abs_mul]; norm_num; linarith
    have hfac : f t ^ 2 - g t ^ 2 = (f t - g t) * (f t + g t) := by ring
    rw [hfac, abs_mul]
    have hmul : |f t - g t| * |f t + g t| ≤ e t * (e t + 2 * |g t|) :=
      mul_le_mul h1 hfg (abs_nonneg _) he0
    have hy := young_abs (abs_nonneg (g t)) he0 hlam
    have hgg : |g t| ^ 2 = g t ^ 2 := sq_abs _
    nlinarith [hmul, hy, hgg, he0, abs_nonneg (g t)]
  have hsub : (∫ t in a..b, f t ^ 2) - (∫ t in a..b, g t ^ 2)
      = ∫ t in a..b, (f t ^ 2 - g t ^ 2) :=
    (intervalIntegral.integral_sub hIf hIg).symm
  have hsub' : (∫ t in a..b, g t ^ 2) - (∫ t in a..b, f t ^ 2)
      = ∫ t in a..b, (g t ^ 2 - f t ^ 2) :=
    (intervalIntegral.integral_sub hIg hIf).symm
  have hmaj_eq : (∫ t in a..b, (lam * g t ^ 2 + (1 + 1 / lam) * e t ^ 2))
      = lam * (∫ t in a..b, g t ^ 2) + (1 + 1 / lam) * (∫ t in a..b, e t ^ 2) := by
    rw [intervalIntegral.integral_add (hIg.const_mul lam) (hIe.const_mul (1 + 1 / lam)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hupper : (∫ t in a..b, f t ^ 2) - (∫ t in a..b, g t ^ 2)
      ≤ lam * (∫ t in a..b, g t ^ 2) + (1 + 1 / lam) * (∫ t in a..b, e t ^ 2) := by
    rw [hsub, ← hmaj_eq]
    refine le_trans (intervalIntegral.integral_mono_on hab (hIf.sub hIg) hIabs
      (fun t _ => le_abs_self _)) ?_
    exact intervalIntegral.integral_mono_on hab hIabs hmaj hpoint
  have hlower : -(lam * (∫ t in a..b, g t ^ 2) + (1 + 1 / lam) * (∫ t in a..b, e t ^ 2))
      ≤ (∫ t in a..b, f t ^ 2) - (∫ t in a..b, g t ^ 2) := by
    have h1 : (∫ t in a..b, g t ^ 2) - (∫ t in a..b, f t ^ 2)
        ≤ lam * (∫ t in a..b, g t ^ 2) + (1 + 1 / lam) * (∫ t in a..b, e t ^ 2) := by
      rw [hsub', ← hmaj_eq]
      refine le_trans (intervalIntegral.integral_mono_on hab (hIg.sub hIf) hIabs
        (fun t _ => ?_)) ?_
      · have hneg : g t ^ 2 - f t ^ 2 = -(f t ^ 2 - g t ^ 2) := by ring
        rw [hneg]; exact neg_le_abs _
      · exact intervalIntegral.integral_mono_on hab hIabs hmaj hpoint
    linarith [h1]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **The `L²` consequence of the (9)-step.**  For `f = ‖B α T ·‖`, any dual polynomial `D` whose
cutoff is forced to `Mf T t = (t/2π)²/(δT)`, and the pointwise error bound of `step9_pointwise`
(constant `C`, exponent `ε₀`):
`|(1/T)IB − (1/T)∫‖D‖²| ≤ λ(1/T)∫‖D‖² + (1+1/λ)(1/T)∫e²`,
`e t = C(δT)^{-1/2}t^{ε₀}`.  The right side is exactly what the dual mean-square estimate
controls: `O(λ log²T)` plus `(1+1/λ)(δT)^{-1}T^{2ε₀}C² = o(log²T)`. -/
theorem l2_consequence {α T C ε₀ lam : ℝ} (hα : 0 < α) (hT1 : 1 < T) (hC : 0 ≤ C)
    (hε₀ : 0 ≤ ε₀) (hlam : 0 < lam) {D : ℝ → ℝ → ℂ}
    (hIg : IntervalIntegrable (fun t => ‖D (Mf T t) t‖ ^ 2) volume T (2 * T))
    (hpt : ∀ t ∈ Set.Icc T (2 * T),
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t‖
        ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) :
    |(1 / T) * (∫ t in T..(2 * T), ‖B α T t‖ ^ 2)
        - (1 / T) * (∫ t in T..(2 * T), ‖D (Mf T t) t‖ ^ 2)|
      ≤ lam * ((1 / T) * (∫ t in T..(2 * T), ‖D (Mf T t) t‖ ^ 2))
        + (1 + 1 / lam) * ((1 / T) * (∫ t in T..(2 * T),
            (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)) := by
  have hab : T ≤ 2 * T := by linarith
  have hT : (0 : ℝ) < T := by linarith
  have hIf : IntervalIntegrable (fun t => ‖B α T t‖ ^ 2) volume T (2 * T) :=
    ((continuous_B hα T).norm.pow 2).intervalIntegrable T (2 * T)
  have hIe : IntervalIntegrable
      (fun t => (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2) volume T (2 * T) := by
    have hc : Continuous fun t : ℝ => C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀ :=
      continuous_const.mul (Real.continuous_rpow_const hε₀)
    exact (hc.pow 2).intervalIntegrable T (2 * T)
  have hpt' : ∀ t ∈ Set.Icc T (2 * T), |‖B α T t‖ - ‖D (Mf T t) t‖|
      ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀ := by
    intro t ht
    have h3 : ‖chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t‖ = ‖D (Mf T t) t‖ :=
      norm_chi_sq_mul t _
    calc |‖B α T t‖ - ‖D (Mf T t) t‖|
        = |‖B α T t‖ - ‖chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t‖| := by rw [h3]
      _ ≤ ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * D (Mf T t) t‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀ := hpt t ht
  have he : ∀ t ∈ Set.Icc T (2 * T), 0 ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀ := by
    intro t ht
    have h1 : (0 : ℝ) ≤ (cutN T) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_nonneg (le_of_lt (cutN_pos hT1)) _
    have h2 : (0 : ℝ) ≤ t ^ ε₀ := Real.rpow_nonneg (by linarith [ht.1, hT1]) _
    exact mul_nonneg (mul_nonneg hC h1) h2
  have hmain := l2_bridge hab hlam hIf hIg hIe hpt' he
  have hTpos : (0 : ℝ) < 1 / T := by positivity
  have hkey : (1 / T) * ((∫ t in T..(2 * T), ‖B α T t‖ ^ 2))
        - (1 / T) * ((∫ t in T..(2 * T), ‖D (Mf T t) t‖ ^ 2))
      = (1 / T) * ((∫ t in T..(2 * T), ‖B α T t‖ ^ 2)
        - (∫ t in T..(2 * T), ‖D (Mf T t) t‖ ^ 2)) := by ring
  rw [hkey, abs_mul, abs_of_pos hTpos]
  calc (1 / T) * |(∫ t in T..(2 * T), ‖B α T t‖ ^ 2)
        - (∫ t in T..(2 * T), ‖D (Mf T t) t‖ ^ 2)|
      ≤ (1 / T) * (lam * (∫ t in T..(2 * T), ‖D (Mf T t) t‖ ^ 2)
          + (1 + 1 / lam) * (∫ t in T..(2 * T),
              (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmain (le_of_lt hTpos)
    _ = lam * ((1 / T) * (∫ t in T..(2 * T), ‖D (Mf T t) t‖ ^ 2))
        + (1 + 1 / lam) * ((1 / T) * (∫ t in T..(2 * T),
            (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)) := by ring
/-! ## G. The error term is `o((log T)²)`

`(1/T)∫_T^{2T} (C (δT)^{-1/2} t^{ε₀})² dt ≤ C²(δT)^{-1}(2T)^{2ε₀}
 = C² 2^{2ε₀} (log T)^{1/4} T^{-1+2ε₀}`,
which is `o((log T)²)` as soon as `ε₀ < 1/2`. -/

theorem eventually_err_sq_le {C ε₀ ε' : ℝ} (hC : 0 < C) (hε₀ : 0 < ε₀) (hε₀2 : ε₀ < 1 / 2)
    (hε' : 0 < ε') :
    ∀ᶠ T : ℝ in atTop,
      C ^ 2 * (cutN T) ^ (-1 : ℝ) * (2 * T) ^ (2 * ε₀) ≤ ε' * (Real.log T) ^ 2 := by
  set d : ℝ := ε' / (2 * (C ^ 2 * 2 ^ (2 * ε₀))) with hd
  have hCpos : (0 : ℝ) < C ^ 2 * 2 ^ (2 * ε₀) := by positivity
  have hdpos : 0 < d := by simp only [hd]; positivity
  have hdecay : ∀ᶠ T : ℝ in atTop, T ^ (-(1 - 2 * ε₀)) ≤ d := by
    have ht := tendsto_rpow_neg_atTop (y := 1 - 2 * ε₀) (by linarith)
    exact (ht.eventually_lt_const hdpos).mono fun T hT => le_of_lt hT
  filter_upwards [hdecay, eventually_ge_atTop (3 : ℝ)] with T hdec hT3
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log T :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) hT3)
  have hlog0 : (0 : ℝ) < Real.log T := by linarith
  -- `(δT)^{-1} = (log T)^{1/4} T^{-1}`
  have hd1 : delta T = (Real.log T) ^ (-(1 / 4) : ℝ) := rfl
  have hcut : (cutN T) ^ (-1 : ℝ) = (Real.log T) ^ (1 / 4 : ℝ) * T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, cutN, hd1, mul_inv]
    have h4 : ((Real.log T) ^ (-(1 / 4) : ℝ))⁻¹ = (Real.log T) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_neg (le_of_lt hlog0)]
      norm_num
    rw [h4, Real.rpow_neg_one]
  -- `(2T)^{2ε₀} = 2^{2ε₀} T^{2ε₀}`
  have h2T : (2 * T) ^ (2 * ε₀) = 2 ^ (2 * ε₀) * T ^ (2 * ε₀) :=
    Real.mul_rpow (by norm_num) (le_of_lt hT0)
  have hTpow : T ^ (-1 : ℝ) * T ^ (2 * ε₀) = T ^ (-(1 - 2 * ε₀)) := by
    rw [← Real.rpow_add hT0]
    congr 1
    ring
  have hlog14 : (Real.log T) ^ (1 / 4 : ℝ) ≤ (Real.log T) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hlog1 (show (1 / 4 : ℝ) ≤ 2 by norm_num)
    rwa [Real.rpow_two] at h
  have hlogpow : (0 : ℝ) ≤ (Real.log T) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hlog0) _
  have hstep : C ^ 2 * (cutN T) ^ (-1 : ℝ) * (2 * T) ^ (2 * ε₀)
      ≤ (C ^ 2 * 2 ^ (2 * ε₀) * d) * (Real.log T) ^ 2 := by
    rw [hcut, h2T]
    have h1 : C ^ 2 * ((Real.log T) ^ (1 / 4 : ℝ) * T ^ (-1 : ℝ))
        * (2 ^ (2 * ε₀) * T ^ (2 * ε₀))
        = (C ^ 2 * 2 ^ (2 * ε₀)) * ((Real.log T) ^ (1 / 4 : ℝ) * (T ^ (-1 : ℝ) * T ^ (2 * ε₀))) := by
      ring
    rw [h1, hTpow]
    have hTpow0 : (0 : ℝ) ≤ T ^ (-(1 - 2 * ε₀)) := Real.rpow_nonneg (le_of_lt hT0) _
    have hCnn : (0 : ℝ) ≤ C ^ 2 * 2 ^ (2 * ε₀) := le_of_lt hCpos
    calc (C ^ 2 * 2 ^ (2 * ε₀)) * ((Real.log T) ^ (1 / 4 : ℝ) * T ^ (-(1 - 2 * ε₀)))
        ≤ (C ^ 2 * 2 ^ (2 * ε₀)) * (d * (Real.log T) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hCnn
          calc (Real.log T) ^ (1 / 4 : ℝ) * T ^ (-(1 - 2 * ε₀))
              ≤ (Real.log T) ^ 2 * d :=
                mul_le_mul hlog14 hdec hTpow0 (by positivity)
            _ = d * (Real.log T) ^ 2 := by ring_nf
      _ = (C ^ 2 * 2 ^ (2 * ε₀) * d) * (Real.log T) ^ 2 := by ring_nf
  have hCd : C ^ 2 * 2 ^ (2 * ε₀) * d = ε' / 2 := by
    rw [hd, mul_assoc]
    field_simp
  rw [hCd] at hstep
  calc C ^ 2 * (cutN T) ^ (-1 : ℝ) * (2 * T) ^ (2 * ε₀)
      ≤ (ε' / 2) * (Real.log T) ^ 2 := hstep
    _ ≤ ε' * (Real.log T) ^ 2 := by
        have hL : (0 : ℝ) ≤ (Real.log T) ^ 2 := by positivity
        nlinarith [hstep, hL, hε']

/-! ## H. Proposition 10 from the dual mean-square estimate

The remaining input is exactly the paper's dual form of Proposition 9: at the cutoff
`M(t) = (t/2π)²/(δT)` forced by (9), `(1/T)∫_T^{2T}‖DualDP α M(t) t‖² = (1+o(1))(log T)²`.
Given that, the (9)-step together with `l2_bridge` gives Proposition 10. -/

/-- The dual mean-square estimate (Proposition 9 for the dual sum, at the cutoff of (9)). -/
def DualMS (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2) - (Real.log T) ^ 2|
      ≤ ε * (Real.log T) ^ 2

set_option maxHeartbeats 4000000 in
/-- **Proposition 10** from the assumed approximate functional equation (`Theorem5`, `Cor6`) and
the dual mean-square estimate `DualMS`.

Every `ε > 0` is handled; the smallness of the (9)-error enters through
`eventually_err_sq_le` with `ε₀ = min (ε/10) (1/4)`, and `λ = ε/8`. -/
theorem prop10_of_dualMS (h5 : Theorem5) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h6 : Cor6 α)
    (hMS : DualMS α)
    (hIg : ∀ T : ℝ, 3 ≤ T →
      IntervalIntegrable (fun t => ‖DualDP α (Mf T t) t‖ ^ 2) volume T (2 * T)) :
    Prop10 α := by
  intro ε hε
  set e1 : ℝ := min ε 1 with he1
  have he1pos : 0 < e1 := lt_min hε zero_lt_one
  have he1le : e1 ≤ ε := min_le_left _ _
  have he1le1 : e1 ≤ 1 := min_le_right _ _
  set ε₀ : ℝ := min (e1 / 10) (1 / 4) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀half : ε₀ < 1 / 2 := by
    have h : ε₀ ≤ 1 / 4 := min_le_right _ _
    linarith
  set lam : ℝ := e1 / 8 with hlam
  have hlampos : 0 < lam := by rw [hlam]; linarith
  have hlamle : lam ≤ 1 := by rw [hlam]; linarith
  obtain ⟨C, hC, Tstep, hstep⟩ := step9_pointwise h5 hα hα1 h6 (ε := ε₀) hε₀pos
  obtain ⟨Tms, hms⟩ := hMS lam hlampos
  obtain ⟨Tsm, hsm⟩ := Filter.eventually_atTop.1
    (eventually_err_sq_le (C := C) hC hε₀pos hε₀half
      (show (0 : ℝ) < (e1 / 2) / (1 + 1 / lam) by positivity))
  refine ⟨max (max Tstep Tms) (max Tsm 3), fun T hT => ?_⟩
  have hA1 : max Tstep Tms ≤ T := le_trans (le_max_left _ _) hT
  have hB1 : max Tsm 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTstep : Tstep ≤ T := le_trans (le_max_left _ _) hA1
  have hTms : Tms ≤ T := le_trans (le_max_right _ _) hA1
  have hTsm : Tsm ≤ T := le_trans (le_max_left _ _) hB1
  have h3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hB1
  have hT1 : (1 : ℝ) < T := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log T :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) h3)
  have hlog0 : (0 : ℝ) < Real.log T := by linarith
  set L : ℝ := (Real.log T) ^ 2 with hL
  have hLpos : 0 < L := by rw [hL]; positivity
  -- the pointwise (9)-bound
  have hpt : ∀ t ∈ Set.Icc T (2 * T),
      ‖B α T t - chi (1 / 2 + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mf T t) t‖
        ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀ :=
    fun t ht => hstep T hTstep t ht.1 ht.2
  have hI := hIg T h3
  have hbridge := l2_consequence (α := α) (T := T) (C := C) (ε₀ := ε₀) (lam := lam)
    hα hT1 (le_of_lt hC) (le_of_lt hε₀pos) hlampos
    (D := fun M t => DualDP α M t) hI hpt
  have hbridge' : |(1 / T) * (∫ t in T..(2 * T), ‖B α T t‖ ^ 2)
        - (1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2)|
      ≤ lam * ((1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2))
        + (1 + 1 / lam) * ((1 / T) * (∫ t in T..(2 * T),
            (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)) := by
    simpa using hbridge
  -- bound `(1/T)∫e²` by the explicit `E`
  have he2 : (1 / T) * (∫ t in T..(2 * T), (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)
      ≤ C ^ 2 * (cutN T) ^ (-1 : ℝ) * (2 * T) ^ (2 * ε₀) := by
    have hNpos : 0 < cutN T := cutN_pos hT1
    set E : ℝ := C ^ 2 * (cutN T) ^ (-1 : ℝ) * (2 * T) ^ (2 * ε₀) with hE
    have hEpos : 0 < E := by
      have h2 : (0 : ℝ) < (2 * T) ^ (2 * ε₀) := Real.rpow_pos_of_pos (by linarith) _
      have h1 : (0 : ℝ) < (cutN T) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hNpos _
      rw [hE]; positivity
    have hpoint : ∀ t ∈ Set.Icc T (2 * T),
        (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2 ≤ E := by
      intro t ht
      obtain ⟨htT, ht2T⟩ := ht
      have ht0 : (0 : ℝ) < t := by linarith
      have hsq : ((cutN T) ^ (-(1 / 2 : ℝ))) ^ 2 = (cutN T) ^ (-1 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hNpos),
          show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num]
      have hsq2 : (t ^ ε₀) ^ 2 = t ^ (2 * ε₀) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt ht0),
          show ε₀ * 2 = 2 * ε₀ by ring]
      have hle : t ^ (2 * ε₀) ≤ (2 * T) ^ (2 * ε₀) :=
        Real.rpow_le_rpow (le_of_lt ht0) ht2T (by positivity)
      have hnn : (0 : ℝ) ≤ (cutN T) ^ (-(1 / 2 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos hNpos _)
      have hmono : ((cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2
          ≤ ((cutN T) ^ (-(1 / 2 : ℝ))) ^ 2 * (2 * T) ^ (2 * ε₀) := by
        rw [mul_pow, hsq2]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      calc (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2
          = C ^ 2 * ((cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2 := by ring
        _ ≤ C ^ 2 * (((cutN T) ^ (-(1 / 2 : ℝ))) ^ 2 * (2 * T) ^ (2 * ε₀)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = E := by rw [hE, hsq]; ring
    have hIe : IntervalIntegrable
        (fun t => (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2) volume T (2 * T) := by
      have hc : Continuous fun t : ℝ => C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀ :=
        continuous_const.mul (Real.continuous_rpow_const (le_of_lt hε₀pos))
      exact (hc.pow 2).intervalIntegrable T (2 * T)
    have hmono_int : (∫ t in T..(2 * T), (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)
        ≤ ∫ _t in T..(2 * T), E :=
      intervalIntegral.integral_mono_on (by linarith) hIe intervalIntegral.intervalIntegrable_const hpoint
    have hconst : (∫ _t in T..(2 * T), E) = E * T := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst] at hmono_int
    have hTne : T ≠ 0 := ne_of_gt (by linarith)
    calc (1 / T) * (∫ t in T..(2 * T),
          (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)
        ≤ (1 / T) * (E * T) := mul_le_mul_of_nonneg_left hmono_int (by positivity)
      _ = E := by field_simp
  -- the dual mean square at this `T`
  have hms' : |(1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2) - L| ≤ lam * L := by
    have := hms T hTms
    rw [hL]
    exact this
  have hBup : (1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2) ≤ (1 + lam) * L := by
    have h := (abs_le.mp hms').2
    nlinarith [h, hLpos]
  have hBlo : (1 - lam) * L ≤ (1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2) := by
    have h := (abs_le.mp hms').1
    nlinarith [h, hLpos]
  have hEsmall : (1 + 1 / lam) * (C ^ 2 * (cutN T) ^ (-1 : ℝ) * (2 * T) ^ (2 * ε₀))
      ≤ (e1 / 2) * L := by
    have h := hsm T hTsm
    have hpos : (0 : ℝ) < 1 + 1 / lam := by positivity
    have h1 : (1 + 1 / lam) * (C ^ 2 * (cutN T) ^ (-1 : ℝ) * (2 * T) ^ (2 * ε₀))
        ≤ (1 + 1 / lam) * (((e1 / 2) / (1 + 1 / lam)) * (Real.log T) ^ 2) :=
      mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    have h2 : (1 + 1 / lam) * (((e1 / 2) / (1 + 1 / lam)) * (Real.log T) ^ 2)
        = (e1 / 2) * (Real.log T) ^ 2 := by
      have hne : (1 + 1 / lam) ≠ 0 := ne_of_gt hpos
      field_simp
    rw [hL]
    linarith [h1, h2]
  have hEsmall' : (1 + 1 / lam)
      * ((1 / T) * (∫ t in T..(2 * T), (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2))
      ≤ (e1 / 2) * L := by
    have hpos : (0 : ℝ) ≤ 1 + 1 / lam := le_of_lt (by positivity : (0 : ℝ) < 1 + 1 / lam)
    nlinarith [mul_le_mul_of_nonneg_left he2 hpos, hEsmall]
  -- assemble
  set A : ℝ := (1 / T) * (∫ t in T..(2 * T), ‖B α T t‖ ^ 2) with hA
  set Dv : ℝ := (1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2) with hDv
  have hAD : |A - Dv| ≤ lam * Dv
      + (1 + 1 / lam) * ((1 / T) * (∫ t in T..(2 * T),
          (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)) := hbridge'
  have hupper : A - L ≤ e1 * L := by
    have h1 := (abs_le.mp hAD).2
    nlinarith [h1, hBup, hEsmall', hLpos]
  have hlower : -(e1 * L) ≤ A - L := by
    have h1 := (abs_le.mp hAD).1
    nlinarith [h1, hBlo, hEsmall', hLpos, hlamle]
  have hfin : |A - L| ≤ e1 * L := abs_le.mpr ⟨hlower, hupper⟩
  have : |A - L| ≤ ε * L := le_trans hfin (by nlinarith [hLpos, he1le])
  simpa [A, L, IB] using this

/-! ## I. The integrability of the `t`-dependent dual sum

`Mf T t = (t/2π)²/(δT)` depends on `t`, so `t ↦ ‖DualDP α (Mf T t) t‖²` is not obviously
continuous (the summation range `⌊2 Mf T t⌋` jumps).  But the range is *redundant*: terms with
`j₁j₂ > 2Mf` carry `Φ̃ = 0`.  Hence on `(0,2T]` the sum may be taken over the fixed range
`⌊2M₂⌋`, `M₂ = T/(π²δ) = max_{t≤2T} Mf T t`, and it is a finite sum of continuous functions. -/

lemma continuousAt_PhiTilde {x : ℝ} (hx : 0 < x) : ContinuousAt PhiTilde x := by
  have h1 : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x := continuousAt_const
  have h2 : ContinuousAt (fun y : ℝ => y⁻¹) x := continuousAt_inv₀ hx.ne'
  have h3 : ContinuousAt (fun y : ℝ => Phi y⁻¹) x :=
    ((contDiff_Phi.continuous).continuousAt).comp h2
  exact h1.sub h3

/-- Extending the summation range of `DualDP` does not change its value. -/
lemma DualDP_eq_sum_Icc {α M M' t : ℝ} (hM : 0 < M) (hMM : M ≤ M') :
    DualDP α M t =
      ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M'⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
        (eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
          ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
          (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)) := by
  unfold DualDP
  have hsub : Finset.Icc 1 ⌊2 * M⌋₊ ⊆ Finset.Icc 1 ⌊2 * M'⌋₊ := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,
      le_trans (Finset.mem_Icc.mp hx).2 (Nat.floor_mono (by linarith))⟩
  have hzero : ∀ (j₁ j₂ : ℕ), 1 ≤ j₁ → 1 ≤ j₂ → (⌊2 * M⌋₊ < j₁ ∨ ⌊2 * M⌋₊ < j₂) →
      (eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
          ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
          (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)) = 0 := by
    intro j₁ j₂ hj₁ hj₂ hgt
    have hj1ge : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁
    have hj2ge : (1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj₂
    have hfl : 2 * M < ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
    have hprod : 2 * M < (j₁ : ℝ) * (j₂ : ℝ) := by
      rcases hgt with hgt | hgt
      · have h1 : ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) := by
          have h2 : ⌊2 * M⌋₊ + 1 ≤ j₁ := Nat.succ_le_of_lt hgt
          exact_mod_cast h2
        have hmul : ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) * (j₂ : ℝ) := by
          calc ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 = (((⌊2 * M⌋₊ : ℕ) : ℝ) + 1) * 1 := by ring
            _ ≤ (j₁ : ℝ) * (j₂ : ℝ) := mul_le_mul h1 hj2ge (by norm_num) (by positivity)
        linarith
      · have h1 : ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 ≤ (j₂ : ℝ) := by
          have h2 : ⌊2 * M⌋₊ + 1 ≤ j₂ := Nat.succ_le_of_lt hgt
          exact_mod_cast h2
        have hmul : ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 ≤ (j₁ : ℝ) * (j₂ : ℝ) := by
          calc ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 = 1 * (((⌊2 * M⌋₊ : ℕ) : ℝ) + 1) := by ring
            _ ≤ (j₁ : ℝ) * (j₂ : ℝ) := mul_le_mul hj1ge h1 (by positivity) (by positivity)
        linarith
    have hdiv : 2 ≤ (j₁ : ℝ) * (j₂ : ℝ) / M := by
      rw [le_div_iff₀ hM]
      linarith
    rw [PhiTilde_eq_zero hdiv]
    simp
  calc ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        (eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
          ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
          (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ))
      = ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M'⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        (eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
          ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
          (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)) := by
        refine Finset.sum_subset hsub ?_
        intro j₁ hj₁ hj₁'
        refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
        have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
        have hgt : ⌊2 * M⌋₊ < j₁ := by
          rcases lt_or_ge (⌊2 * M⌋₊) j₁ with h | h
          · exact h
          · exact absurd (Finset.mem_Icc.mpr ⟨hj₁1, h⟩) hj₁'
        exact hzero j₁ j₂ hj₁1 (Finset.mem_Icc.mp hj₂).1 (Or.inl hgt)
    _ = ∑ j₁ ∈ Finset.Icc 1 ⌊2 * M'⌋₊, ∑ j₂ ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
        (eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
          ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
          (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / M) : ℂ)) := by
        refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
        refine Finset.sum_subset hsub ?_
        intro j₂ hj₂ hj₂'
        have hgt : ⌊2 * M⌋₊ < j₂ := by
          rcases lt_or_ge (⌊2 * M⌋₊) j₂ with h | h
          · exact h
          · exact absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₂).1, h⟩) hj₂'
        exact hzero j₁ j₂ (Finset.mem_Icc.mp hj₁).1 (Finset.mem_Icc.mp hj₂).1 (Or.inr hgt)

/-- On `(0,2T]` the `t`-dependent dual sum is continuous. -/
theorem continuousOn_dualMf {α T : ℝ} (hT : 1 < T) :
    ContinuousOn (fun t : ℝ => ‖DualDP α (Mf T t) t‖) (Set.Ioc 0 (2 * T)) := by
  set s : Set ℝ := Set.Ioc 0 (2 * T) with hs
  have hδ : 0 < delta T := delta_pos hT
  have hNpos : 0 < cutN T := cutN_pos hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hMfpos : ∀ t ∈ s, 0 < Mf T t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht.1
    rw [Mf]
    have h1 : (0 : ℝ) < (t / (2 * Real.pi)) ^ 2 := by
      have h2 : (0 : ℝ) < t / (2 * Real.pi) := by positivity
      positivity
    exact div_pos h1 hNpos
  have hMfle : ∀ t ∈ s, Mf T t ≤ T / (Real.pi ^ 2 * delta T) := by
    intro t ht
    have ht2 : t ≤ 2 * T := ht.2
    rw [Mf, cutN]
    have h2 : (t / (2 * Real.pi)) ^ 2 ≤ (2 * T / (2 * Real.pi)) ^ 2 := by
      have hbase : (0 : ℝ) ≤ t / (2 * Real.pi) := by
        have ht0 : (0 : ℝ) < t := ht.1
        positivity
      apply pow_le_pow_left₀ hbase
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right ht2 (by positivity)
    have hstep : (2 * T / (2 * Real.pi)) ^ 2 / (delta T * T) = T / (Real.pi ^ 2 * delta T) := by
      field_simp
    have hden : 0 < delta T * T := mul_pos hδ hT0
    calc (t / (2 * Real.pi)) ^ 2 / (delta T * T)
        ≤ (2 * T / (2 * Real.pi)) ^ 2 / (delta T * T) :=
          div_le_div_of_nonneg_right h2 (le_of_lt hden)
      _ = T / (Real.pi ^ 2 * delta T) := hstep
  have hcont_Mf : ContinuousOn (fun t : ℝ => Mf T t) s := by
    have hc : Continuous fun t : ℝ => Mf T t := by
      have hfun : (fun t : ℝ => Mf T t) = fun t : ℝ => (t / (2 * Real.pi)) ^ 2 / cutN T := rfl
      rw [hfun]
      exact ((continuous_id.div_const (2 * Real.pi)).pow 2).div_const (cutN T)
    exact hc.continuousOn
  have hPhi : ContinuousOn PhiTilde (Set.Ioi (0 : ℝ)) :=
    fun x hx => (continuousAt_PhiTilde hx).continuousWithinAt
  have hfixed : ContinuousOn
      (fun t : ℝ => ‖∑ j₁ ∈ Finset.Icc 1 ⌊2 * (T / (Real.pi ^ 2 * delta T))⌋₊,
        ∑ j₂ ∈ Finset.Icc 1 ⌊2 * (T / (Real.pi ^ 2 * delta T))⌋₊,
        (eFun (-(α * ((j₁ : ℝ) + (j₂ : ℝ)))) *
          ((((j₁ : ℝ) * (j₂ : ℝ)) : ℝ) : ℂ) ^ ((1 / 2 + (t : ℂ) * Complex.I) - 1) *
          (PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / Mf T t) : ℂ))‖) s := by
    refine ContinuousOn.norm (continuousOn_finset_sum _ ?_)
    intro j₁ hj₁
    refine continuousOn_finset_sum _ fun j₂ hj₂ => ?_
    have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
    have hj₂1 : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
    have hnn : (0 : ℝ) < (j₁ : ℝ) * (j₂ : ℝ) := by
      have h1 : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast hj₁1
      have h2 : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast hj₂1
      positivity
    have hdiv : ContinuousOn (fun t : ℝ => (j₁ : ℝ) * (j₂ : ℝ) / Mf T t) s :=
      ContinuousOn.div continuousOn_const hcont_Mf (fun t ht => ne_of_gt (hMfpos t ht))
    have hmaps : Set.MapsTo (fun t : ℝ => (j₁ : ℝ) * (j₂ : ℝ) / Mf T t) s (Set.Ioi 0) :=
      fun t ht => div_pos hnn (hMfpos t ht)
    have hPhiT : ContinuousOn (fun t : ℝ => PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / Mf T t)) s :=
      hPhi.comp hdiv hmaps
    have hPhiC : ContinuousOn (fun t : ℝ => ((PhiTilde ((j₁ : ℝ) * (j₂ : ℝ) / Mf T t)) : ℂ)) s :=
      Complex.continuous_ofReal.comp_continuousOn hPhiT
    exact ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (continuous_cpow_dual _ hnn).continuousOn) hPhiC
  refine hfixed.congr ?_
  intro t ht
  simp only [DualDP_eq_sum_Icc (hM := hMfpos t ht) (hMM := hMfle t ht)]

/-- Hence `t ↦ ‖DualDP α (Mf T t) t‖²` is interval-integrable on `[T,2T]`. -/
theorem intervalIntegrable_dualMf {α : ℝ} {T : ℝ} (hT : 3 ≤ T) :
    IntervalIntegrable (fun t => ‖DualDP α (Mf T t) t‖ ^ 2) volume T (2 * T) := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hle : T ≤ 2 * T := by linarith
  have hsub : Set.uIcc T (2 * T) ⊆ Set.Ioc (0 : ℝ) (2 * T) := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    exact ⟨lt_of_lt_of_le (by linarith : (0 : ℝ) < T) ht.1, ht.2⟩
  have hcont : ContinuousOn (fun t : ℝ => ‖DualDP α (Mf T t) t‖ ^ 2) (Set.uIcc T (2 * T)) := by
    have h1 : ContinuousOn (fun t : ℝ => ‖DualDP α (Mf T t) t‖) (Set.uIcc T (2 * T)) :=
      (continuousOn_dualMf (α := α) hT1).mono hsub
    simpa using h1.norm.pow 2
  exact hcont.intervalIntegrable

/-- **Proposition 10** from the assumed approximate functional equation (`Theorem5` and its
corollary `Cor6`) together with the dual mean-square estimate `DualMS` — no further hypotheses. -/
theorem prop10_of_dualMS' (h5 : Theorem5) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h6 : Cor6 α)
    (hMS : DualMS α) : Prop10 α :=
  prop10_of_dualMS h5 hα hα1 h6 hMS (fun T hT => intervalIntegrable_dualMf (α := α) hT)

set_option linter.unusedVariables false in
/-- **The deliverable in the shape of the target statement.**  The hypotheses `IrrExp α mu`,
`Lemma8Hyp α` and `Lemma4` are carried to match the target; they are not consumed here because the
dual mean-square estimate `DualMS α` (their purpose) is taken as the remaining input together with
the approximate functional equation `Theorem5` and its corollary `Cor6`. -/
theorem prop10 {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (mu : ℝ) (h2 : 2 ≤ mu) (hirrExp : IrrExp α mu) (h8 : Lemma8Hyp α) (h4 : Lemma4)
    (h5 : Theorem5) (h6 : Cor6 α) (hMS : DualMS α) : Prop10 α :=
  prop10_of_dualMS' h5 hα hα1 h6 hMS

/-! ## Axiom audit -/

#print axioms D4.chi_conj
#print axioms D4.chi_mul_chi_one_sub
#print axioms D4.norm_chi_critical
#print axioms D4.norm_chi_sq_mul
#print axioms D4.eventually_le_cutN
#print axioms D4.step9_pointwise_gen
#print axioms D4.step9_pointwise
#print axioms D4.PhiTilde_anti
#print axioms D4.norm_DualDP_le_modSum
#print axioms D4.continuous_DualDP
#print axioms D4.l2_bridge
#print axioms D4.l2_consequence
#print axioms D4.eventually_err_sq_le
#print axioms D4.continuousAt_PhiTilde
#print axioms D4.DualDP_eq_sum_Icc
#print axioms D4.continuousOn_dualMf
#print axioms D4.intervalIntegrable_dualMf
#print axioms D4.prop10_of_dualMS
#print axioms D4.prop10_of_dualMS'
#print axioms D4.prop10
