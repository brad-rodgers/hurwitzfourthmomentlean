import P11FarCake
import NearAbsorb

/-!
# `FARCAKE ⟹ p11Far`: the wiring

Target B: from the single residual inequality `FARCAKE`
(`FarCake`, below) derive `D4.p11Far`'s statement, with an explicit `T`-free `C₃`.

Chain (everything except `FARCAKE` is proved in the imported tree):

* `farMass_eq_sum` : `farMass = ∑_{box×box} farTerm`;
* split the box by the ratio `ν_q/ν_p ∈ [1/2,2]`; the far-ratio part is `≤ ∑ farA ≤ 1`
  (`farTerm_le_A`, `farA_sum_le`, whose numeric hypothesis is discharged in §3), the
  near-ratio part is `≤ ∑ farB = (2√2/N)·64δ_T³·∑_{farSet}|Δ|^{-3}` (`farTerm_le_B`);
* substitute `c₀ = sCut T·δ_T/4` into `FARCAKE` and cancel `N`, `δ_T`: the first term becomes
  `K₁·C·(log 4N)²·δ_T/s²` and the second `K₂·Q₄/(N s² s)`; then
  `Q₄ ≤ 24N/α + 16N log T + 1` (`m2_Q4_le`), `log 4N ≤ log T` and `s ≥ 1` finish it, with
  `C₃ = K₁C + K₂(24/α+17) + 1`, `K₁ = 2√2·64·(8/3)·4·16`, `K₂ = 2√2·64·16·64`.
-/

set_option maxHeartbeats 2000000

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 0. `FARCAKE` as a named hypothesis -/

/-- `c₀ = sCut T · δ_T / 4`, the scale of the far window. -/
noncomputable def c0 (T : ℝ) : ℝ := sCut T * delta T / 4

/-- `Q₄ = #{q ∈ pairBox α (cutX T) : ν_q ≤ 4 cutN T}`. -/
noncomputable def Q4 (α T : ℝ) : ℝ :=
  (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)

/-- **`FARCAKE` at one `T`**: the dyadic shelling of `∑_{farSet}|Δ|^{-3}`. -/
def FarCakeAt (α C T : ℝ) : Prop :=
  ∑ z ∈ farSet α T (sCut T), |nu α z.2 - nu α z.1| ^ (-3 : ℤ)
    ≤ (8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (c0 T) ^ (-2 : ℤ)
      + Q4 α T * 16 * (c0 T) ^ (-3 : ℤ)

/-- **`FARCAKE`** (target A): for large `T`, `∑_{z ∈ farSet}|ν_{z.2} − ν_{z.1}|^{-3}` is bounded by
the `Lemma7Full` cake plus the `|Δ| = 0`/boundary term.  `C` is `Lemma7Full`'s constant. -/
def FarCake (α C : ℝ) : Prop := ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → FarCakeAt α C T

/-! ## 1. Nonnegativity of the two majorants -/

lemma farA_nonneg {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    (0 : ℝ) ≤ farA α T z := by
  rw [farA]
  refine mul_nonneg (mul_nonneg ?_ (mul_nonneg ?_ ?_)) ?_
  · exact zpow_nonneg (mul_nonneg hT (le_of_lt (Real.log_pos (by norm_num : (1:ℝ) < 2)))) _
  · exact Real.rpow_nonneg (le_of_lt (nu_pos hα z.1)) _
  · exact Real.rpow_nonneg (le_of_lt (nu_pos hα z.2)) _
  · split_ifs <;> norm_num

lemma farB_nonneg {α T s : ℝ} (hN : 0 ≤ cutN T) (hδ : 0 ≤ delta T)
    (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    (0 : ℝ) ≤ farB α T s z := by
  have h1 : (0 : ℝ) ≤ 2 * Real.sqrt 2 / cutN T :=
    div_nonneg (by have := Real.sqrt_nonneg 2; linarith) hN
  have h2 : (0 : ℝ) ≤ 64 * delta T ^ 3 := by
    have := pow_nonneg hδ 3; linarith
  have h3 : (0 : ℝ) ≤ |nu α z.2 - nu α z.1| ^ (-3 : ℤ) := zpow_nonneg (abs_nonneg _) _
  have h4 : (0 : ℝ) ≤ (if (1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
      cutN T / 2 < nu α z.2 ∧ s < |T * phase α z.1 z.2| then (1:ℝ) else 0) := by
    split_ifs <;> norm_num
  rw [farB]
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-! ## 2. `∑ farB` is the coefficient times the `farSet` sum -/

lemma sum_farB_eq {α T : ℝ} :
    ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farB α T (sCut T) z
      = (2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3) *
        ∑ z ∈ farSet α T (sCut T), |nu α z.2 - nu α z.1| ^ (-3 : ℤ) := by
  classical
  have hmask : ∀ z : (ℕ × ℕ) × (ℕ × ℕ),
      farB α T (sCut T) z = ((2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3)) *
        (if ((1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
            cutN T / 2 < nu α z.2 ∧ sCut T < |T * phase α z.1 z.2|)
          then |nu α z.2 - nu α z.1| ^ (-3 : ℤ) else 0) := by
    intro z
    rw [farB]
    by_cases h : ((1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧
            cutN T / 2 < nu α z.2 ∧ sCut T < |T * phase α z.1 z.2|)
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun z _ => hmask z), ← Finset.mul_sum]
  simp only [farSet]
  rw [Finset.sum_filter]

/-! ## 3. The far-ratio mass is `O(1)`: the numeric hypothesis of `farA_sum_le` -/

/-- `log T ≤ 2√T`, hence `(log T)² ≤ 4T`. -/
theorem m2_sq_log_le_four_mul {T : ℝ} (hT : 1 ≤ T) :
    (Real.log T) ^ 2 ≤ 4 * T := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hlog : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div hT0 (by norm_num : (0 : ℝ) < 1 / 2)
    have he : T ^ (1 / 2 : ℝ) / (1 / 2) = 2 * T ^ (1 / 2 : ℝ) := by ring
    rwa [he] at h
  have hnn : (0 : ℝ) ≤ Real.log T := Real.log_nonneg hT
  have h4 : (2 * T ^ (1 / 2 : ℝ)) ^ 2 = 4 * T := by
    rw [mul_pow]
    have h2 : ((T : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = T := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sq_sqrt hT0
    rw [h2]
    norm_num
  nlinarith [hlog, hnn, h4]

end D4

namespace D4

/-! ## 4. The split of `farMass` into the two majorants -/

theorem farMass_le_one_add {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hT : 3 ≤ T)
    (hs : 0 < sCut T) (hTs : sCut T ≤ T * Real.log 2) (hN0 : 0 < cutN T)
    (hNX : cutN T ≤ cutX T)
    (hbound : (T * Real.log 2) ^ (-3 : ℤ) *
      ((4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
        (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))) ≤ 1)
    {B : ℝ}
    (hcake : ∑ z ∈ farSet α T (sCut T), |nu α z.2 - nu α z.1| ^ (-3 : ℤ) ≤ B) :
    farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
      ≤ 1 + ((2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3)) * B := by
  classical
  have hT1 : (1 : ℝ) < T := by linarith
  have hδ0 : 0 < delta T := delta_pos hT1
  have hcoef0 : (0 : ℝ) ≤ (2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3) :=
    mul_nonneg (div_nonneg (by have := Real.sqrt_nonneg 2; linarith) hN0.le)
      (by have := pow_nonneg hδ0.le 3; linarith)
  rw [farMass_eq_sum]
  have hpoint : ∀ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
      farTerm α T (sCut T) z ≤ farA α T z + farB α T (sCut T) z := by
    intro z _
    by_cases hr : ((1:ℝ)/2 ≤ ratio α z ∧ ratio α z ≤ 2)
    · exact le_trans (farTerm_le_B hα hT hs hN0 hNX hr)
        (le_add_of_nonneg_left (farA_nonneg hα (by linarith) z))
    · exact le_trans (farTerm_le_A hα hT hs hTs hN0 hNX hr)
        (le_add_of_nonneg_right (farB_nonneg hN0.le hδ0.le z))
  have h1 : ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farTerm α T (sCut T) z
      ≤ ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
          (farA α T z + farB α T (sCut T) z) := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farA α T z ≤ 1 :=
    farA_sum_le hα hα1 hT hN0 hbound
  have h3 : ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), farB α T (sCut T) z
      ≤ ((2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3)) * B := by
    rw [sum_farB_eq]
    exact mul_le_mul_of_nonneg_left hcake hcoef0
  linarith

/-! ## 5. The coefficient arithmetic: `c₀ = s δ/4` out of `FARCAKE` -/

/-- The abstract numerical core: from `log 4N ≤ L`, `Q₄ ≤ 24N/α + 16NL + 1`, `L, s ≥ 1`,
`1/(sδ) ≤ L`, `K₁C + K₂(24/α+17) ≤ C₃`, conclude `K₁C(log 4N)² + K₂ Q₄/(Nsδ) ≤ C₃L²`. -/
theorem wire_key {α L s δ N Q4 C K1 K2 C3 : ℝ}
    (hα : 0 < α) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hC : 0 ≤ C)
    (hL1 : 1 ≤ L) (hs1 : 1 ≤ s) (hN1 : 1 ≤ N) (hQ4 : 0 ≤ Q4) (hδ : 0 < δ)
    (hlogN0 : 0 ≤ Real.log (4 * N)) (hlogNL : Real.log (4 * N) ≤ L)
    (hQ4b : Q4 ≤ 24 * N / α + 16 * N * L + 1)
    (hinv : 1 / (s * δ) ≤ L)
    (hC3 : K1 * C + K2 * (24 / α + 17) ≤ C3) :
    K1 * C * (Real.log (4 * N)) ^ 2 + K2 * (Q4 / (N * s * δ)) ≤ C3 * L ^ 2 := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hsq : (Real.log (4 * N)) ^ 2 ≤ L ^ 2 := by
    have h3 : (0 : ℝ) ≤ L := by linarith
    nlinarith [hlogN0, hlogNL,
      mul_nonneg (by linarith : (0:ℝ) ≤ L - Real.log (4 * N))
        (by linarith : (0:ℝ) ≤ L + Real.log (4 * N))]
  have hb : (0 : ℝ) ≤ 24 / α + 16 * L + 1 := by positivity
  have hQN : Q4 ≤ (24 / α + 16 * L + 1) * N := by
    have he : (24 / α + 16 * L + 1) * N = 24 * N / α + 16 * N * L + N := by ring
    rw [he]
    linarith [hQ4b, hN1]
  have hstep1 : Q4 / (N * s * δ) ≤ ((24 / α + 16 * L + 1) * N) / (N * s * δ) :=
    div_le_div_of_nonneg_right hQN (le_of_lt (mul_pos (mul_pos hN0 hs0) hδ))
  have hstep2 : ((24 / α + 16 * L + 1) * N) / (N * s * δ) = (24 / α + 16 * L + 1) * (1 / (s * δ)) := by
    field_simp
  have hstep3 : (24 / α + 16 * L + 1) * (1 / (s * δ)) ≤ (24 / α + 16 * L + 1) * L := by
    have := hinv
    nlinarith [hb, hinv]
  have hQle : Q4 / (N * s * δ) ≤ (24 / α + 16 * L + 1) * L := by
    linarith [hstep1, hstep2, hstep3]
  have h1 : K1 * C * (Real.log (4 * N)) ^ 2 ≤ K1 * C * L ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 : K2 * (Q4 / (N * s * δ)) ≤ K2 * ((24 / α + 16 * L + 1) * L) :=
    mul_le_mul_of_nonneg_left hQle (by positivity)
  have hLL : L ≤ L ^ 2 := by nlinarith [hL1]
  have hA : (0 : ℝ) < 24 / α + 1 := by positivity
  have h3 : K2 * ((24 / α + 16 * L + 1) * L) ≤ K2 * ((24 / α + 17) * L ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hLL hA.le]
  calc K1 * C * (Real.log (4 * N)) ^ 2 + K2 * (Q4 / (N * s * δ))
      ≤ K1 * C * L ^ 2 + K2 * ((24 / α + 17) * L ^ 2) := by linarith [h1, h2, h3]
    _ = (K1 * C + K2 * (24 / α + 17)) * L ^ 2 := by ring
    _ ≤ C3 * L ^ 2 := mul_le_mul_of_nonneg_right hC3 (by positivity)

theorem wire_coeff {α L δ s N Q4 C C3 : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) (hL1 : 1 ≤ L) (hδ : 0 < δ) (hs1 : 1 ≤ s) (hN1 : 1 ≤ N)
    (hQ4 : 0 ≤ Q4) (hlogN0 : 0 ≤ Real.log (4 * N)) (hlogNL : Real.log (4 * N) ≤ L)
    (hQ4b : Q4 ≤ 24 * N / α + 16 * N * L + 1)
    (hinv : 1 / (s * δ) ≤ L)
    (hC3 : (2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16) * C
      + (2 * Real.sqrt 2 * 64 * 16 * 64) * (24 / α + 17) ≤ C3) :
    (2 * Real.sqrt 2 / N) * (64 * δ ^ 3) *
        ((8 / 3) * C * (4 * N) * (Real.log (4 * N)) ^ 2 * ((s * δ / 4) ^ (-2 : ℤ)))
      + (2 * Real.sqrt 2 / N) * (64 * δ ^ 3) * (Q4 * 16 * ((s * δ / 4) ^ (-3 : ℤ)))
      ≤ C3 * δ * L ^ 2 / s ^ 2 := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hsδ : s * δ ≠ 0 := ne_of_gt (mul_pos hs0 hδ)
  have h2 : (s * δ / 4) ^ (-2 : ℤ) = 16 / (s * δ) ^ 2 := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg]
    field_simp
    ring
  have h3 : (s * δ / 4) ^ (-3 : ℤ) = 64 / (s * δ) ^ 3 := by
    rw [show (-3 : ℤ) = -(3 : ℤ) by norm_num, zpow_neg]
    field_simp
    ring
  have hT1 : (2 * Real.sqrt 2 / N) * (64 * δ ^ 3) *
      ((8 / 3) * C * (4 * N) * (Real.log (4 * N)) ^ 2 * ((s * δ / 4) ^ (-2 : ℤ)))
      = (2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16) * C * (Real.log (4 * N)) ^ 2 *
          (δ / s ^ 2) := by
    rw [h2]
    field_simp
  have hT2 : (2 * Real.sqrt 2 / N) * (64 * δ ^ 3) * (Q4 * 16 * ((s * δ / 4) ^ (-3 : ℤ)))
      = (2 * Real.sqrt 2 * 64 * 16 * 64) * (Q4 / (N * s * δ)) * (δ / s ^ 2) := by
    rw [h3]
    field_simp
  have hkey := wire_key (K1 := 2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16)
    (K2 := 2 * Real.sqrt 2 * 64 * 16 * 64) hα (by positivity) (by positivity) hC hL1 hs1
    hN1 hQ4 hδ hlogN0 hlogNL hQ4b hinv hC3
  have hδs2 : (0 : ℝ) ≤ δ / s ^ 2 := by positivity
  calc (2 * Real.sqrt 2 / N) * (64 * δ ^ 3) *
        ((8 / 3) * C * (4 * N) * (Real.log (4 * N)) ^ 2 * ((s * δ / 4) ^ (-2 : ℤ)))
      + (2 * Real.sqrt 2 / N) * (64 * δ ^ 3) * (Q4 * 16 * ((s * δ / 4) ^ (-3 : ℤ)))
      = (δ / s ^ 2) * ((2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16) * C *
            (Real.log (4 * N)) ^ 2 + (2 * Real.sqrt 2 * 64 * 16 * 64) * (Q4 / (N * s * δ))) := by
        rw [hT1, hT2]; ring
    _ ≤ (δ / s ^ 2) * (C3 * L ^ 2) := mul_le_mul_of_nonneg_left hkey hδs2
    _ = C3 * δ * L ^ 2 / s ^ 2 := by ring

end D4

namespace D4

/-! ## 6. The threshold for `farA_sum_le`: `T^{3/2} ≳ (1/α + log T)² √(log T)` -/

/-- `(log T)² ≤ 4T` and `1 ≤ √(cutN T)`; the far-ratio mass hypothesis of `farA_sum_le`, for
`T` beyond an explicit `α`-dependent threshold.

The estimate: with `Λ = 1/α + 4log(2/α+3) + 4log 10 + 8` and `κ = 1/α + 1 + 2√(2/α)`,
`P₁ ≤ 4Λκ·log T·√(cutN T)`, `P₂ ≤ 4Λκ·log T·√(cutX T)`, `√(cutX T) = √10·T`,
`√(cutN T) ≤ √T` and `(log T)² ≤ 4T`, so `P₁P₂ ≤ 4(4Λκ)²√10·T²√T`, and
`4(4Λκ)²√10 ≤ √T (log 2)³` gives the claim. -/
theorem farA_bound {α T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hT : 32 ≤ T)
    (hbig : 4 * (4 * (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10 + 8)
        * (1 / α + 1 + 2 * Real.sqrt (2 / α))) ^ 2 * Real.sqrt 10
      ≤ Real.sqrt T * (Real.log 2) ^ 3) :
    (T * Real.log 2) ^ (-3 : ℤ) *
      ((4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
        (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))) ≤ 1 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := m2_one_le_log hT
  have hLpos : 0 < Real.log T := Real.log_pos hT1
  have hL0 : (0 : ℝ) ≤ Real.log T := le_of_lt hLpos
  have hN1 : 1 ≤ cutN T := m2_one_le_cutN hT
  have hN0 : (0 : ℝ) < cutN T := by linarith
  have hδ1 : delta T ≤ 1 := m2_delta_le_one hL1
  have hNleT : cutN T ≤ T := by
    have h := hδ1
    rw [cutN]
    nlinarith
  have hX1 : 1 ≤ cutX T := by rw [cutX]; nlinarith
  have hX0 : (0 : ℝ) < cutX T := by linarith
  have hlogN : Real.log (cutN T) ≤ Real.log T := Real.log_le_log hN0 hNleT
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogX : Real.log (cutX T) = Real.log 10 + 2 * Real.log T := by
    rw [cutX, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have hpos2a : 0 < 2 / α + 3 := by positivity
  have hone_lt : (1 : ℝ) < 2 / α + 3 := by
    have h2 : (2 : ℝ) ≤ 2 / α := by
      rw [le_div_iff₀ hα]
      nlinarith
    linarith
  have hlog2a3 : 0 < Real.log (2 / α + 3) := Real.log_pos hone_lt
  -- the two constants
  set Lam := 1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10 + 8 with hLam
  set kap := 1 / α + 1 + 2 * Real.sqrt (2 / α) with hkap
  have hLam0 : 0 < Lam := by
    rw [hLam]
    have h1 : (0:ℝ) < 1 / α := by positivity
    linarith
  have hkap0 : 0 < kap := by
    rw [hkap]
    have := Real.sqrt_nonneg (2 / α)
    have : (0:ℝ) < 1 / α := by positivity
    linarith
  -- the `A` factor at `cutN`
  have hA1 : 1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ Lam * Real.log T := by
    have hfl : ((⌊2 * cutN T / α⌋₊ : ℝ)) ≤ 2 * cutN T / α := Nat.floor_le (by positivity)
    have harg : (0 : ℝ) < (⌊2 * cutN T / α⌋₊ : ℝ) + α + 2 := by positivity
    have hstep1 : Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ Real.log (2 * cutN T / α + 3) := by
      apply Real.log_le_log harg
      linarith [hfl, hα1.le]
    have hstep2 : 2 * cutN T / α + 3 ≤ (2 / α + 3) * cutN T := by
      have h3 : (3 : ℝ) ≤ 3 * cutN T := by linarith
      have he : 2 * cutN T / α = (2 / α) * cutN T := by ring
      linarith [h3, he]
    have hstep3 : Real.log (2 * cutN T / α + 3) ≤ Real.log (2 / α + 3) + Real.log T := by
      have hpos : (0 : ℝ) < 2 * cutN T / α + 3 := by positivity
      have h1 := Real.log_le_log hpos hstep2
      rw [Real.log_mul (ne_of_gt hpos2a) (ne_of_gt hN0)] at h1
      linarith [h1, hlogN]
    have hall : Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ Real.log (2 / α + 3) + Real.log T :=
      le_trans hstep1 hstep3
    have hA : 1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)
        ≤ (1 / α + 4 * Real.log (2 / α + 3)) + 4 * Real.log T := by linarith [hall]
    have hu0 : (0:ℝ) ≤ 1 / α + 4 * Real.log (2 / α + 3) := by
      have h1 : (0:ℝ) < 1 / α := by positivity
      linarith
    have hs1 : (1 / α + 4 * Real.log (2 / α + 3)) * 1
        ≤ (1 / α + 4 * Real.log (2 / α + 3)) * Real.log T :=
      mul_le_mul_of_nonneg_left hL1 hu0
    have h4L : 4 * Real.log T ≤ (4 * Real.log 10 + 8) * Real.log T := by
      have hpos : (0:ℝ) ≤ 4 * Real.log 10 + 4 := by linarith
      nlinarith [mul_nonneg hpos hL0]
    rw [hLam]
    have hcalc : (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10 + 8) * Real.log T
        = (1 / α + 4 * Real.log (2 / α + 3)) * Real.log T
          + (4 * Real.log 10 + 8) * Real.log T := by ring
    rw [hcalc]
    linarith [hA, hs1, h4L]
  -- the `B` factor at `cutN`
  have hB1 : 1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1 ≤ kap * Real.sqrt (cutN T) := by
    have hsN1 : (1 : ℝ) ≤ Real.sqrt (cutN T) := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hN1
    have hsq : Real.sqrt (2 * cutN T / α) = Real.sqrt (2 / α) * Real.sqrt (cutN T) := by
      rw [show 2 * cutN T / α = (2 / α) * cutN T by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 / α)]
    have hinvα : 1 / α ≤ (1 / α) * Real.sqrt (cutN T) := by
      have h := mul_le_mul_of_nonneg_left hsN1 (le_of_lt (by positivity : (0:ℝ) < 1 / α))
      simpa using h
    have h1 : (1:ℝ) ≤ 1 * Real.sqrt (cutN T) := by simpa using hsN1
    rw [hkap, hsq]
    linarith [hinvα, h1]
  -- the `A` factor at `cutX`
  have hA2 : 1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) ≤ Lam * Real.log T := by
    have hfl : ((⌊2 * cutX T / α⌋₊ : ℝ)) ≤ 2 * cutX T / α := Nat.floor_le (by positivity)
    have harg : (0 : ℝ) < (⌊2 * cutX T / α⌋₊ : ℝ) + α + 2 := by positivity
    have hstep1 : Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) ≤ Real.log (2 * cutX T / α + 3) := by
      apply Real.log_le_log harg
      linarith [hfl, hα1.le]
    have hstep2 : 2 * cutX T / α + 3 ≤ (2 / α + 3) * cutX T := by
      have h3 : (3 : ℝ) ≤ 3 * cutX T := by linarith
      have he : 2 * cutX T / α = (2 / α) * cutX T := by ring
      linarith [h3, he]
    have hstep3 : Real.log (2 * cutX T / α + 3) ≤ (Real.log (2 / α + 3) + Real.log 10)
        + 2 * Real.log T := by
      have hpos : (0 : ℝ) < 2 * cutX T / α + 3 := by positivity
      have h1 := Real.log_le_log hpos hstep2
      rw [Real.log_mul (ne_of_gt hpos2a) (ne_of_gt hX0)] at h1
      linarith [h1, hlogX]
    have hall : Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)
        ≤ (Real.log (2 / α + 3) + Real.log 10) + 2 * Real.log T := le_trans hstep1 hstep3
    have hA : 1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)
        ≤ (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10) + 8 * Real.log T := by
      linarith [hall]
    have hu0 : (0:ℝ) ≤ 1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10 := by
      have h1 : (0:ℝ) < 1 / α := by positivity
      linarith
    have hs1 : (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10) * 1
        ≤ (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10) * Real.log T :=
      mul_le_mul_of_nonneg_left hL1 hu0
    rw [hLam]
    have hcalc : (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10 + 8) * Real.log T
        = (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10) * Real.log T
          + 8 * Real.log T := by ring
    rw [hcalc]
    linarith [hA, hs1]
  -- the `B` factor at `cutX`
  have hB2 : 1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1 ≤ kap * Real.sqrt (cutX T) := by
    have hsX1 : (1 : ℝ) ≤ Real.sqrt (cutX T) := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hX1
    have hsq : Real.sqrt (2 * cutX T / α) = Real.sqrt (2 / α) * Real.sqrt (cutX T) := by
      rw [show 2 * cutX T / α = (2 / α) * cutX T by ring,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 / α)]
    have hinvα : 1 / α ≤ (1 / α) * Real.sqrt (cutX T) := by
      have h := mul_le_mul_of_nonneg_left hsX1 (le_of_lt (by positivity : (0:ℝ) < 1 / α))
      simpa using h
    have h1 : (1:ℝ) ≤ 1 * Real.sqrt (cutX T) := by simpa using hsX1
    rw [hkap, hsq]
    linarith [hinvα, h1]
  -- combine
  have hB1nn : (0:ℝ) ≤ 1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1 := by
    have h1 : (0:ℝ) < 1 / α := by positivity
    have h2 := Real.sqrt_nonneg (2 * cutN T / α)
    linarith
  have hB2nn : (0:ℝ) ≤ 1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1 := by
    have h1 : (0:ℝ) < 1 / α := by positivity
    have h2 := Real.sqrt_nonneg (2 * cutX T / α)
    linarith
  have hLamL : (0:ℝ) ≤ Lam * Real.log T := le_of_lt (mul_pos hLam0 hLpos)
  have hK0 : (0:ℝ) ≤ 4 * Lam * kap :=
    le_of_lt (mul_pos (mul_pos (by norm_num) hLam0) hkap0)
  have hP1 : 4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
      (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)
      ≤ (4 * Lam * kap) * Real.log T * Real.sqrt (cutN T) := by
    have h := mul_le_mul hA1 hB1 hB1nn hLamL
    have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)
    calc 4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)
        = 4 * ((1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) := by ring
      _ ≤ 4 * ((Lam * Real.log T) * (kap * Real.sqrt (cutN T))) := h4
      _ = (4 * Lam * kap) * Real.log T * Real.sqrt (cutN T) := by ring
  have hP2 : 4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
      (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1)
      ≤ (4 * Lam * kap) * Real.log T * Real.sqrt (cutX T) := by
    have h := mul_le_mul hA2 hB2 hB2nn hLamL
    have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)
    calc 4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1)
        = 4 * ((1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1)) := by ring
      _ ≤ 4 * ((Lam * Real.log T) * (kap * Real.sqrt (cutX T))) := h4
      _ = (4 * Lam * kap) * Real.log T * Real.sqrt (cutX T) := by ring
  have hsqrtX : Real.sqrt (cutX T) = Real.sqrt 10 * T := by
    rw [cutX, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_sq hT0.le]
  have hsqrtN : Real.sqrt (cutN T) ≤ Real.sqrt T := Real.sqrt_le_sqrt hNleT
  have hKL : (0:ℝ) ≤ (4 * Lam * kap) * Real.log T * Real.sqrt (cutN T) :=
    mul_nonneg (mul_nonneg hK0 hL0) (Real.sqrt_nonneg _)
  have hA2nn : (0:ℝ) ≤ 1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) := by
    have h1 : (0:ℝ) < 1 / α := by positivity
    have hc : (0:ℝ) ≤ ((⌊2 * cutX T / α⌋₊ : ℝ)) := Nat.cast_nonneg _
    have h2 : (0:ℝ) < Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2) :=
      Real.log_pos (by linarith)
    linarith
  have hP2nn : (0:ℝ) ≤ 4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
      (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1) := by positivity
  have hlog4 : Real.log T ^ 2 ≤ 4 * T := m2_sq_log_le_four_mul (by linarith : (1:ℝ) ≤ T)
  have hprod : (4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
        (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
      (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
        (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))
      ≤ 4 * (4 * Lam * kap) ^ 2 * Real.sqrt 10 * T ^ 2 * Real.sqrt T := by
    have h1 : (4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
        (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))
        ≤ ((4 * Lam * kap) * Real.log T * Real.sqrt (cutN T)) *
            ((4 * Lam * kap) * Real.log T * Real.sqrt (cutX T)) :=
      mul_le_mul hP1 hP2 hP2nn hKL
    have h2 : ((4 * Lam * kap) * Real.log T * Real.sqrt (cutN T)) *
        ((4 * Lam * kap) * Real.log T * Real.sqrt (cutX T))
        = (4 * Lam * kap) ^ 2 * Real.log T ^ 2 *
            (Real.sqrt (cutN T) * Real.sqrt (cutX T)) := by ring
    have h3 : Real.sqrt (cutN T) * Real.sqrt (cutX T) ≤ Real.sqrt T * (Real.sqrt 10 * T) := by
      rw [hsqrtX]
      exact mul_le_mul_of_nonneg_right hsqrtN (by positivity)
    have h3' : (4 * Lam * kap) ^ 2 * Real.log T ^ 2 *
          (Real.sqrt (cutN T) * Real.sqrt (cutX T))
        ≤ (4 * Lam * kap) ^ 2 * Real.log T ^ 2 * (Real.sqrt T * (Real.sqrt 10 * T)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : (4 * Lam * kap) ^ 2 * Real.log T ^ 2 * (Real.sqrt T * (Real.sqrt 10 * T))
        ≤ (4 * Lam * kap) ^ 2 * (4 * T) * (Real.sqrt T * (Real.sqrt 10 * T)) := by
      have hK2 : (0:ℝ) ≤ (4 * Lam * kap) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 hK2) (by positivity)
    have h5 : (4 * Lam * kap) ^ 2 * (4 * T) * (Real.sqrt T * (Real.sqrt 10 * T))
        = 4 * (4 * Lam * kap) ^ 2 * Real.sqrt 10 * T ^ 2 * Real.sqrt T := by ring
    calc (4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
        (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
          (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))
        ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h3'
      _ ≤ _ := h4
      _ = 4 * (4 * Lam * kap) ^ 2 * Real.sqrt 10 * T ^ 2 * Real.sqrt T := h5
  have hfinal : (4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
        (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
      (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
        (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1)) ≤ (T * Real.log 2) ^ 3 := by
    have hstep : 4 * (4 * Lam * kap) ^ 2 * Real.sqrt 10 * T ^ 2 * Real.sqrt T
        ≤ (Real.log 2) ^ 3 * T ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hbig (by positivity : (0:ℝ) ≤ T ^ 2 * Real.sqrt T)
      have he : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
      have hT3 : Real.sqrt T * ((Real.log 2) ^ 3 * (T ^ 2 * Real.sqrt T))
          = (Real.log 2) ^ 3 * T ^ 3 := by
        rw [show Real.sqrt T * ((Real.log 2) ^ 3 * (T ^ 2 * Real.sqrt T))
            = (Real.log 2) ^ 3 * T ^ 2 * (Real.sqrt T * Real.sqrt T) by ring, he]
        ring
      linarith [h, hT3]
    have hcube : (T * Real.log 2) ^ 3 = (Real.log 2) ^ 3 * T ^ 3 := by ring
    linarith [hprod, hstep, hcube]
  have hz : (T * Real.log 2) ^ (-3 : ℤ) = ((T * Real.log 2) ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -(3 : ℤ) by norm_num, zpow_neg, zpow_ofNat]
  have hpos3 : (0:ℝ) < (T * Real.log 2) ^ 3 := by positivity
  calc (T * Real.log 2) ^ (-3 : ℤ) *
        ((4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
          (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1)))
      = ((T * Real.log 2) ^ 3)⁻¹ *
        ((4 * (1 / α + 4 * Real.log ((⌊2 * cutN T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutN T / α) + 1)) *
          (4 * (1 / α + 4 * Real.log ((⌊2 * cutX T / α⌋₊ : ℝ) + α + 2)) *
            (1 / α + 2 * Real.sqrt (2 * cutX T / α) + 1))) := by rw [hz]
    _ ≤ ((T * Real.log 2) ^ 3)⁻¹ * (T * Real.log 2) ^ 3 :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 1 := by rw [inv_mul_cancel₀ (ne_of_gt hpos3)]

end D4

namespace D4

/-! ## 7. The wiring: `FARCAKE ⟹ p11Far` -/

/-- **`FARCAKE` implies `p11Far`** (the far conjunct of `p11Data`), with
`C₃ = 2√2·64·(8/3)·4·16·C + 2√2·64·16·64·(24/α+17) + 1` — no `T` in `C₃`.

`hFC` is `FARCAKE` (target A): for every `α ∈ (0,1)` and `Lemma7Full α` there is `C > 0` for which the
dyadic-cake inequality holds eventually — exactly `D4.farCake` of `FarCakeProof.lean`.  Everything else is proved:
`farMass_eq_sum`, `farTerm_le_A/B`, `farA_sum_le` (with its numeric hypothesis discharged by
`farA_bound`), `farMass_le_one_add`, `wire_coeff`, `m2_Q4_le`, `m2_log_four_cutN_le`,
`m2_sCut_side_conditions`, `m2_sCut_mul_delta`. -/
theorem p11Far_of_farCake
    (hFC : ∀ α : ℝ, 0 < α → α < 1 → Lemma7Full α → ∃ C : ℝ, 0 < C ∧ FarCake α C) :
    ∀ α : ℝ, 0 < α → α < 1 → Lemma7Full α → ∀ mu : ℝ, IrrExp α mu → ∃ C₃ : ℝ,
      0 ≤ C₃ ∧ ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
          ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 := by
  intro α hα hα1 h7 mu hmu
  obtain ⟨C, hCpos, Tfc, hTfc⟩ := hFC α hα hα1 h7
  obtain ⟨Tside, hTside32, hTside⟩ := m2_sCut_side_conditions hα
  -- the `α`-constant of `farA_bound`, and its threshold
  set Kc := 4 * (1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10 + 8)
    * (1 / α + 1 + 2 * Real.sqrt (2 / α)) with hKc
  have hKc0 : (0:ℝ) ≤ Kc := by
    rw [hKc]
    have h1 : (0:ℝ) < 1 / α + 4 * Real.log (2 / α + 3) + 4 * Real.log 10 + 8 := by
      have h2 : (0:ℝ) < 1 / α := by positivity
      have h3 : (0:ℝ) < Real.log 10 := Real.log_pos (by norm_num)
      have h4 : (0:ℝ) ≤ Real.log (2 / α + 3) := by
        have h5 : (1:ℝ) ≤ 2 / α + 3 := by
          have h6 : (2:ℝ) ≤ 2 / α := by
            rw [le_div_iff₀ hα]; nlinarith
          linarith
        exact Real.log_nonneg h5
      linarith
    have h2 : (0:ℝ) < 1 / α + 1 + 2 * Real.sqrt (2 / α) := by
      have h3 : (0:ℝ) < 1 / α := by positivity
      have h4 := Real.sqrt_nonneg (2 / α)
      linarith
    nlinarith [h1.le, h2.le]
  set Sb := 4 * Kc ^ 2 * Real.sqrt 10 / (Real.log 2) ^ 3 with hSb
  refine ⟨(2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16) * C
      + (2 * Real.sqrt 2 * 64 * 16 * 64) * (24 / α + 17) + 1, ?_, ?_⟩
  · -- `0 ≤ C₃`
    have h1 : (0:ℝ) < 2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16 := by
      have h : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have h2 : (0:ℝ) < 2 * Real.sqrt 2 * 64 * 16 * 64 := by
      have h : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have h3 : (0:ℝ) < 24 / α + 17 := by positivity
    nlinarith [mul_nonneg h1.le hCpos.le, mul_nonneg h2.le h3.le]
  refine ⟨max (max Tfc Tside) (max (Real.exp 65536) (max 32 (Sb ^ 2 + 1))), ?_⟩
  intro T hT
  have hTfc_le : Tfc ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTside_le : Tside ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hexp_le : Real.exp 65536 ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have h32 : (32 : ℝ) ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) hT)
  have hSb_le : Sb ^ 2 + 1 ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) hT)
  have hT0 : (0:ℝ) < T := by linarith
  have hT1 : (1:ℝ) < T := by linarith
  have hT3 : (3:ℝ) ≤ T := by linarith
  -- side conditions
  obtain ⟨-, hL1, hsCut1, hsTdiv, -, hδ1, hN1, hNX, -, -, -⟩ := hTside T hTside_le
  have hLpos : 0 < Real.log T := Real.log_pos hT1
  have hlog : 65536 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hexp_le
  have hsCut_pos : (0:ℝ) < sCut T := by linarith
  have hN0 : (0:ℝ) < cutN T := by linarith
  have hsT : sCut T ≤ T * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hsTdiv hT0.le
    rw [div_mul_cancel₀ (sCut T) (ne_of_gt hT0)] at h
    rw [mul_comm T (Real.log 2)]
    exact h
  -- the numeric hypothesis of `farA_sum_le`
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2cube : (0:ℝ) < (Real.log 2) ^ 3 := by positivity
  have hSb0 : (0:ℝ) ≤ Sb := by
    rw [hSb]
    have h1 : (0:ℝ) < (Real.log 2) ^ 3 := hlog2cube
    have h2 : (0:ℝ) ≤ 4 * Kc ^ 2 * Real.sqrt 10 := by positivity
    positivity
  have hsqrt_ge : Sb ≤ Real.sqrt T := by
    have h := Real.sqrt_le_sqrt (by linarith : Sb ^ 2 ≤ T)
    rwa [Real.sqrt_sq hSb0] at h
  have hbig : 4 * Kc ^ 2 * Real.sqrt 10 ≤ Real.sqrt T * (Real.log 2) ^ 3 := by
    have hSbdef : Sb * (Real.log 2) ^ 3 = 4 * Kc ^ 2 * Real.sqrt 10 := by
      rw [hSb]
      field_simp
    rw [← hSbdef]
    exact mul_le_mul_of_nonneg_right hsqrt_ge hlog2cube.le
  have hbound := farA_bound hα hα1 h32 (by rw [← hKc]; exact hbig)
  -- `Q₄`
  have hQ4 : Q4 α T ≤ 24 * cutN T / α + 16 * cutN T * Real.log T + 1 :=
    m2_Q4_le hα hα1 hT1 hN1 hlog
  have hQ4nn : (0:ℝ) ≤ Q4 α T := Nat.cast_nonneg _
  have hlog4 : Real.log (4 * cutN T) ≤ Real.log T :=
    m2_log_four_cutN_le hT1 (by linarith)
  have hlog4nn : (0:ℝ) ≤ Real.log (4 * cutN T) :=
    Real.log_nonneg (by linarith)
  have hδpos : 0 < delta T := delta_pos hT1
  -- `1/(s δ) ≤ log T`
  have hsδinv : 1 / (sCut T * delta T) ≤ Real.log T := by
    have hprod : sCut T * delta T = (Real.log T) ^ (-(1 / 6) : ℝ) := m2_sCut_mul_delta hLpos
    rw [hprod, Real.rpow_neg hLpos.le, one_div, inv_inv]
    calc (Real.log T) ^ (1 / 6 : ℝ) ≤ (Real.log T) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = Real.log T := Real.rpow_one _
  -- the coefficient arithmetic
  have hcoef0 : (0:ℝ) ≤ (2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3) :=
    mul_nonneg (div_nonneg (by have := Real.sqrt_nonneg 2; linarith) hN0.le)
      (by have := pow_nonneg hδpos.le 3; linarith)
  have hcoef := wire_coeff (α := α) (L := Real.log T) (δ := delta T) (s := sCut T)
    (N := cutN T) (Q4 := Q4 α T) (C := C)
    (C3 := (2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16) * C
      + (2 * Real.sqrt 2 * 64 * 16 * 64) * (24 / α + 17) + 1)
    hα hCpos.le hL1 hδpos hsCut1 hN1 hQ4nn hlog4nn hlog4 hQ4 hsδinv (by linarith)
  -- `FARCAKE` at `T`
  set FCB := (8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
      * (sCut T * delta T / 4) ^ (-2 : ℤ)
    + Q4 α T * 16 * (sCut T * delta T / 4) ^ (-3 : ℤ) with hFCB
  have hcake : ∑ z ∈ farSet α T (sCut T), |nu α z.2 - nu α z.1| ^ (-3 : ℤ) ≤ FCB :=
    hTfc T hTfc_le
  have hsum : ((2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3)) *
        ∑ z ∈ farSet α T (sCut T), |nu α z.2 - nu α z.1| ^ (-3 : ℤ)
      ≤ ((2 * Real.sqrt 2 * 64 * (8 / 3) * 4 * 16) * C
          + (2 * Real.sqrt 2 * 64 * 16 * 64) * (24 / α + 17) + 1) * delta T
            * (Real.log T) ^ 2 / (sCut T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcake hcoef0
    have h1' : ((2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3)) * FCB
        = (2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3) *
            ((8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
              * (sCut T * delta T / 4) ^ (-2 : ℤ))
          + (2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3) *
            (Q4 α T * 16 * (sCut T * delta T / 4) ^ (-3 : ℤ)) := by
      rw [hFCB]; ring
    rw [h1'] at h1
    linarith [h1, hcoef]
  have hmain : farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
      ≤ 1 + ((2 * Real.sqrt 2 / cutN T) * (64 * delta T ^ 3)) *
        ∑ z ∈ farSet α T (sCut T), |nu α z.2 - nu α z.1| ^ (-3 : ℤ) :=
    farMass_le_one_add (B := ∑ z ∈ farSet α T (sCut T), |nu α z.2 - nu α z.1| ^ (-3 : ℤ))
      hα hα1.le hT3 hsCut_pos hsT hN0 hNX hbound (le_refl _)
  linarith [hmain, hsum]

end D4

namespace D4

#print axioms D4.farA_nonneg
#print axioms D4.sum_farB_eq
#print axioms D4.m2_sq_log_le_four_mul
#print axioms D4.farMass_le_one_add
#print axioms D4.wire_key
#print axioms D4.wire_coeff
#print axioms D4.farA_bound
#print axioms D4.p11Far_of_farCake

end D4
