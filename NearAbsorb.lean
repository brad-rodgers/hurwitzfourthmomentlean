import P11Solid
import P11SideM2

/-!
# The near conjunct of `p11Data` at `s = sCut T`: the absorption of `nearMass_bound`

`P11Solid.nearMass_bound` bounds the near mass by

`(2√2/cutN T) · [ C(8sδ_T)(4cutN T)(log(4cutN T))² + 2Q₄ + 4k Q₄ + 4k Q₂ ]`,  `k = ⌊32sδ_T/α⌋+1`,

with `Q_Y = #{q ∈ pairBox α (cutX T) : ν_q ≤ Y}`.  What was missing is the arithmetic
absorption of that bracket into `C₁(1 + log T) + C₂ δ_T (sCut T)(log T)²`.

The estimates used, all machine-checked here:

* `log (64 cutN T) ≤ log T`-type bounds: `log (c·cutN T) = log c - (1/4)log log T + log T`,
  so `log (4 cutN T) ≤ log T` once `log T ≥ 256`, and `log (16 cutN T) ≤ log T` once
  `log T ≥ 65536`;
* `Q₄ ≤ 24 cutN T / α + 16 cutN T log T + 1` from `card_nu_le` (via
  `log(⌊4N/α⌋+α+2) ≤ log(16N/α) = log(16N) + log(1/α)` and `log x ≤ x`);
* `k ≤ 2` at `s = sCut T` from `32 s δ_T ≤ α`, and `Q₂ ≤ Q₄`;
* the numerical endgame `3·(32Csδ D² + 18Q₄/N) ≤ 1000(1+1/α)(1+L) + 2000CδsL²`
  (multiply by `α`, everything is then polynomial).

Constants: `C₁ = 1000(1/α+1)` and `C₂ = 2000C`; `C` is `Lemma7Full`'s constant and is the only
`T`-free constant in the bound; `c₀^{-2} = 16 L^{1/3}` and `c₀^{-3} = 64L^{1/2}` are absorbed into
the coefficients `8/3` and `16` of `FARCAKE`, never into `C`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 1. `log` of `c · cutN T` -/

theorem m2_log_cutN_eq {T : ℝ} (hT : 1 < T) :
    Real.log (cutN T) = -(1 / 4) * Real.log (Real.log T) + Real.log T := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hδ : (0 : ℝ) < (Real.log T) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hL _
  rw [cutN, delta, Real.log_mul (ne_of_gt hδ) (ne_of_gt hT0), Real.log_rpow hL]

theorem m2_log_mul_cutN_eq {c T : ℝ} (hc : 0 < c) (hT : 1 < T) :
    Real.log (c * cutN T) = Real.log c + (-(1 / 4) * Real.log (Real.log T) + Real.log T) := by
  have hN : 0 < cutN T := cutN_pos hT
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hN), m2_log_cutN_eq hT]

theorem m2_log_four_cutN_le {T : ℝ} (hT : 1 < T) (hL : 256 ≤ Real.log T) :
    Real.log (4 * cutN T) ≤ Real.log T := by
  have h256 : Real.log 256 ≤ Real.log (Real.log T) := Real.log_le_log (by norm_num) hL
  have hlog : Real.log 256 = 4 * Real.log 4 := by
    rw [show (256 : ℝ) = 4 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [m2_log_mul_cutN_eq (by norm_num) hT]
  linarith

theorem m2_log_sixteen_cutN_le {T : ℝ} (hT : 1 < T) (hL : 65536 ≤ Real.log T) :
    Real.log (16 * cutN T) ≤ Real.log T := by
  have h : Real.log 65536 ≤ Real.log (Real.log T) := Real.log_le_log (by norm_num) hL
  have hlog : Real.log 65536 = 4 * Real.log 16 := by
    rw [show (65536 : ℝ) = 16 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [m2_log_mul_cutN_eq (by norm_num) hT]
  linarith

theorem m2_half_log_le_log_four_cutN {T : ℝ} (hT : 1 < T) (hL1 : 1 ≤ Real.log T) :
    Real.log T / 2 ≤ Real.log (4 * cutN T) := by
  have hlogL : Real.log (Real.log T) ≤ Real.log T := Real.log_le_self (by linarith)
  have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  rw [m2_log_mul_cutN_eq (by norm_num) hT]
  linarith

/-! ## 3. The floor hypothesis of `nearMass_bound` -/

theorem m2_floor_le {T : ℝ} (hT : 1 < T) (hL : 128 ≤ Real.log T) :
    (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ 8 * sCut T * delta T := by
  have hL0 : 0 < Real.log T := Real.log_pos hT
  have hL1 : 1 ≤ Real.log T := by linarith
  have hhalf : Real.log T / 2 ≤ Real.log (4 * cutN T) := m2_half_log_le_log_four_cutN hT hL1
  have hpos : (0 : ℝ) < Real.log T / 2 := by linarith
  have step1 : (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ (Real.log T / 2) ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos hhalf (by norm_num)
  have hbase : Real.log T / 2 = Real.log T * (1 / 2) := by ring
  rw [hbase, Real.mul_rpow (le_of_lt hL0) (by norm_num : (0 : ℝ) ≤ 1 / 2)] at step1
  have hhalf10 : ((1 / 2 : ℝ)) ^ (-(10 : ℝ)) = 1024 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hhalf10] at step1
  have h59 : (Real.log T) ^ (-(59 / 6) : ℝ) ≤ (Real.log T) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hinv : (Real.log T) ^ (-(1 : ℝ)) ≤ (128 : ℝ) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hL (by norm_num)
  have hinv2 : (128 : ℝ) ^ (-(1 : ℝ)) = 1 / 128 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 128), Real.rpow_one]
    norm_num
  have hb : (0 : ℝ) ≤ (Real.log T) ^ (-(1 / 6) : ℝ) := Real.rpow_nonneg (le_of_lt hL0) _
  have key : (Real.log T) ^ (-(10 : ℝ)) * 1024 ≤ 8 * (Real.log T) ^ (-(1 / 6) : ℝ) := by
    have hsplit : (Real.log T) ^ (-(10 : ℝ))
        = (Real.log T) ^ (-(1 / 6) : ℝ) * (Real.log T) ^ (-(59 / 6) : ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    rw [hsplit]
    have hsmall : (Real.log T) ^ (-(59 / 6) : ℝ) * 1024 ≤ 8 := by
      have h2 : (Real.log T) ^ (-(59 / 6) : ℝ) ≤ 1 / 128 :=
        le_trans h59 (le_trans hinv (le_of_eq hinv2))
      nlinarith
    calc (Real.log T) ^ (-(1 / 6) : ℝ) * (Real.log T) ^ (-(59 / 6) : ℝ) * 1024
        = (Real.log T) ^ (-(1 / 6) : ℝ) * ((Real.log T) ^ (-(59 / 6) : ℝ) * 1024) := by ring
      _ ≤ (Real.log T) ^ (-(1 / 6) : ℝ) * 8 := mul_le_mul_of_nonneg_left hsmall hb
      _ = 8 * (Real.log T) ^ (-(1 / 6) : ℝ) := by ring
  have hsδ : sCut T * delta T = (Real.log T) ^ (-(1 / 6) : ℝ) := m2_sCut_mul_delta hL0
  rw [show 8 * sCut T * delta T = 8 * (sCut T * delta T) by ring, hsδ]
  exact le_trans step1 key

/-! ## 4. `Q₄ ≤ 24 cutN T / α + 16 cutN T log T + 1` -/

theorem m2_Q4_le {α T : ℝ} (hα : 0 < α) (hα1 : α < 1) (hT : 1 < T)
    (hN : 1 ≤ cutN T) (hL : 65536 ≤ Real.log T) :
    (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
      ≤ 24 * cutN T / α + 16 * cutN T * Real.log T + 1 := by
  have hN0 : 0 < cutN T := cutN_pos hT
  have hcard := card_nu_le (α := α) (Y := 4 * cutN T) (X := cutX T) hα
    (show (0 : ℝ) ≤ 4 * cutN T by positivity)
  have hfl : ((⌊4 * cutN T / α⌋₊ : ℝ)) ≤ 4 * cutN T / α :=
    Nat.floor_le (show (0 : ℝ) ≤ 4 * cutN T / α by positivity)
  have hx0 : (0 : ℝ) < 1 / α := by positivity
  have h2 : (1 : ℝ) ≤ cutN T * (1 / α) := by
    have hx : (1 : ℝ) ≤ 1 / α := by
      rw [le_div_iff₀ hα]
      linarith
    nlinarith [hN, hx, hN0]
  have h3 : (3 : ℝ) ≤ 12 * cutN T / α := by
    have h4 : 12 * cutN T / α = 12 * (cutN T * (1 / α)) := by ring
    rw [h4]
    linarith
  have h6 : 16 * cutN T / α = 12 * cutN T / α + 4 * cutN T / α := by ring
  have h4 : 4 * cutN T / α + 3 ≤ 16 * cutN T / α := by
    have h5 : (0 : ℝ) ≤ 4 * cutN T / α := by positivity
    linarith
  have h1 : ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ 16 * cutN T / α := by
    linarith [hfl, h3, h4, hα1]
  have hlog : Real.log ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ Real.log T + Real.log (1 / α) := by
    have hpos : (0 : ℝ) < ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2) := by positivity
    calc Real.log ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2) ≤ Real.log (16 * cutN T / α) :=
          Real.log_le_log hpos h1
      _ = Real.log (16 * cutN T) + Real.log (1 / α) := by
          have h16 : (0 : ℝ) < 16 * cutN T := by positivity
          have e1 : 16 * cutN T / α = (16 * cutN T) * (1 / α) := by ring
          rw [e1, Real.log_mul (ne_of_gt h16) (ne_of_gt hx0)]
      _ ≤ Real.log T + Real.log (1 / α) := by linarith [m2_log_sixteen_cutN_le hT hL]
  have hlogx : Real.log (1 / α) ≤ 1 / α := Real.log_le_self (le_of_lt hx0)
  have hNlog : cutN T * Real.log (1 / α) ≤ cutN T * (1 / α) :=
    mul_le_mul_of_nonneg_left hlogx (le_of_lt hN0)
  have hstep : 4 * cutN T * (1 / α + 4 * Real.log ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2))
      + (4 * cutN T / α + 1)
      ≤ 4 * cutN T * (1 / α + 4 * (Real.log T + Real.log (1 / α))) + (4 * cutN T / α + 1) := by
    have hb : (0 : ℝ) ≤ 4 * cutN T := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : (1 / α + 4 * Real.log ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2))
      ≤ (1 / α + 4 * (Real.log T + Real.log (1 / α)))) hb
    linarith
  have hcast : ((⌊4 * cutN T / α⌋₊ : ℝ)) + 1 ≤ 4 * cutN T / α + 1 := by linarith
  calc (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
      ≤ 4 * cutN T * (1 / α + 4 * Real.log ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2))
          + ((⌊4 * cutN T / α⌋₊ : ℝ) + 1) := hcard
    _ ≤ 4 * cutN T * (1 / α + 4 * Real.log ((⌊4 * cutN T / α⌋₊ : ℝ) + α + 2))
          + (4 * cutN T / α + 1) := by linarith
    _ ≤ 4 * cutN T * (1 / α + 4 * (Real.log T + Real.log (1 / α))) + (4 * cutN T / α + 1) := hstep
    _ = 24 * cutN T / α + 16 * cutN T * Real.log T + 1
          + 16 * (cutN T * Real.log (1 / α) - cutN T * (1 / α)) := by ring
    _ ≤ 24 * cutN T / α + 16 * cutN T * Real.log T + 1 := by linarith [hNlog]

end D4

namespace D4

/-! ## 5. The numerical endgame

`3·(32 C s δ D² + 18 Q₄/N) ≤ 1000(1 + 1/α)(1+L) + 2000 C δ s L²`, split into the
`C`-part (no `α`-division: `64√2 ≤ 2000`) and the `Q₄`-part (`Q₄/N ≤ 24/α + 16L + 1/N`,
whose `α`-division costs only `296 ≤ 1000L`). -/

theorem m2_sqrt_two_le {x : ℝ} (hx : x ≤ 3 / 2) : Real.sqrt 2 ≤ 3 / 2 :=
  le_trans (Real.sqrt_le_sqrt (by linarith : (2:ℝ) ≤ 9/4)) (by
    rw [show (9/4:ℝ) = (3/2)^2 by norm_num, Real.sqrt_sq (by norm_num)])

theorem m2_core {α C s δ L D Q4 N : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hsδ : 0 ≤ s * δ) (hL : 3 ≤ L) (hN : 1 ≤ N) (hD : D ≤ L) (hD0 : 0 ≤ D)
    (hQ4 : 0 ≤ Q4) (hQ : Q4 ≤ 24 * N / α + 16 * N * L + 1) :
    2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2 + 18 * Q4)
      ≤ 1000 * (1 / α + 1) * (1 + L) + 2000 * C * δ * s * L ^ 2 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hK : (0 : ℝ) ≤ C * s * δ := by
    have := mul_nonneg hC hsδ
    nlinarith
  have hD2 : D ^ 2 ≤ L ^ 2 := by nlinarith
  -- the `C`-part
  have hA : 2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2)
      ≤ 2000 * C * δ * s * L ^ 2 := by
    have e : 2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2)
        = 64 * Real.sqrt 2 * (C * s * δ) * D ^ 2 := by
      field_simp
      ring
    rw [e]
    have h1 : 64 * Real.sqrt 2 * (C * s * δ) * D ^ 2 ≤ 96 * (C * s * δ) * D ^ 2 := by
      have h96 : 64 * Real.sqrt 2 ≤ 96 := by linarith
      have h0 : (0 : ℝ) ≤ C * s * δ * D ^ 2 := by positivity
      calc 64 * Real.sqrt 2 * (C * s * δ) * D ^ 2
          = (64 * Real.sqrt 2) * (C * s * δ * D ^ 2) := by ring
        _ ≤ 96 * (C * s * δ * D ^ 2) := mul_le_mul_of_nonneg_right h96 h0
        _ = 96 * (C * s * δ) * D ^ 2 := by ring
    have h2 : 96 * (C * s * δ) * D ^ 2 ≤ 96 * (C * s * δ) * L ^ 2 := by
      have h0 : (0 : ℝ) ≤ 96 * (C * s * δ) := by linarith
      calc 96 * (C * s * δ) * D ^ 2 = (96 * (C * s * δ)) * D ^ 2 := by ring
        _ ≤ (96 * (C * s * δ)) * L ^ 2 := mul_le_mul_of_nonneg_left hD2 h0
        _ = 96 * (C * s * δ) * L ^ 2 := by ring
    have h3 : 96 * (C * s * δ) * L ^ 2 ≤ 2000 * C * δ * s * L ^ 2 := by
      have hP : (0 : ℝ) ≤ C * s * δ * L ^ 2 := by positivity
      have e1 : 96 * (C * s * δ) * L ^ 2 = 96 * (C * s * δ * L ^ 2) := by ring
      have e2 : 2000 * C * δ * s * L ^ 2 = 2000 * (C * s * δ * L ^ 2) := by ring
      rw [e1, e2]
      linarith
    linarith
  -- the `Q₄`-part
  have hB : 2 * Real.sqrt 2 / N * (18 * Q4) ≤ 1000 * (1 / α + 1) * (1 + L) := by
    have hQN : Q4 / N ≤ 24 / α + 16 * L + 1 / N := by
      have h1 : Q4 / N ≤ (24 * N / α + 16 * N * L + 1) / N := by
        rw [div_le_div_iff_of_pos_right hN0]
        exact hQ
      have h2 : (24 * N / α + 16 * N * L + 1) / N = 24 / α + 16 * L + 1 / N := by
        field_simp
      linarith
    have e : 2 * Real.sqrt 2 / N * (18 * Q4) = 36 * Real.sqrt 2 * (Q4 / N) := by
      field_simp
      ring
    rw [e]
    have h1 : 36 * Real.sqrt 2 * (Q4 / N) ≤ 54 * (Q4 / N) := by
      have h0 : (0 : ℝ) ≤ Q4 / N := by positivity
      have h54 : 36 * Real.sqrt 2 ≤ 54 := by linarith
      calc 36 * Real.sqrt 2 * (Q4 / N) = (36 * Real.sqrt 2) * (Q4 / N) := by ring
        _ ≤ 54 * (Q4 / N) := mul_le_mul_of_nonneg_right h54 h0
    have h2 : 54 * (Q4 / N) ≤ 54 * (24 / α + 16 * L + 1 / N) := by linarith [hQN]
    have h3 : 54 * (24 / α + 16 * L + 1 / N) = 1296 / α + 864 * L + 54 * (1 / N) := by ring
    have h4 : 54 * (1 / N) ≤ 54 := by
      have hN1 : 1 / N ≤ 1 := by
        rw [div_le_one hN0]
        linarith
      linarith
    have h5 : 1296 / α ≤ 1000 / α + 1000 * L / α := by
      have h : (1296 : ℝ) ≤ 1000 + 1000 * L := by linarith
      have h1 : 1296 / α ≤ (1000 + 1000 * L) / α := by gcongr
      have h2 : (1000 + 1000 * L) / α = 1000 / α + 1000 * L / α := by ring
      linarith
    have h6 : 864 * L + 54 * (1 / N) ≤ 1000 + 1000 * L := by linarith
    have h7 : 1000 * (1 / α + 1) * (1 + L) = 1000 / α + 1000 * L / α + 1000 + 1000 * L := by
      field_simp
      ring
    linarith
  have hsplit : 2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2 + 18 * Q4)
      = 2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2)
        + 2 * Real.sqrt 2 / N * (18 * Q4) := by ring
  linarith

end D4

namespace D4

/-! ## 6. The near conjunct at `s = sCut T` -/

/-- **The absorbed near-window bound at `s = sCut T`.**

`C₁ = 1000(1/α+1)`, `C₂ = 2000C` with `C` the constant of `Lemma7Est`/`Lemma7Full`; the threshold
`T₁` depends on `α` and on `U₀` (the threshold of `Lemma7Est`), which is allowed — only `C₁, C₂` must
be `T`-free. -/
theorem m2_nearMass_sCut_le {α C U₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (hC : 0 < C) (hU₀ : 3 ≤ U₀) (h7 : Lemma7Est α C U₀) :
    ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      nearMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
        ≤ 1000 * (1 / α + 1) * (1 + Real.log T)
            + 2000 * C * delta T * sCut T * (Real.log T) ^ 2 := by
  obtain ⟨T₀, -, hside⟩ := m2_sCut_side_conditions hα
  refine ⟨max T₀ (max (Real.exp 65536) (max ((U₀ + 4) ^ 2) 4)), ?_⟩
  intro T hT
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hT3, hL1, hs1, hs2, h32, hδ1, hN1, hNX, hlog32, hLδ, hsδL⟩ := hside T hT₀
  have hB : max (Real.exp 65536) (max ((U₀ + 4) ^ 2) 4) ≤ T := le_trans (le_max_right _ _) hT
  have hExp : Real.exp 65536 ≤ T := le_trans (le_max_left _ _) hB
  have hC2 : max ((U₀ + 4) ^ 2) 4 ≤ T := le_trans (le_max_right _ _) hB
  have hUsq : (U₀ + 4) ^ 2 ≤ T := le_trans (le_max_left _ _) hC2
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) hC2
  have hL65536 : 65536 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 65536) hExp
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hT1 : 1 < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hN0 : 0 < cutN T := cutN_pos hT1
  have hsδpos : (0 : ℝ) < sCut T * delta T := by
    rw [m2_sCut_mul_delta hLpos]
    exact Real.rpow_pos_of_pos hLpos _
  -- `U₀ ≤ 4 cutN T`
  have hU4 : U₀ ≤ 4 * cutN T := by
    have hLe : Real.log T ≤ T := Real.log_le_self (by linarith)
    have hp1 : T ^ (-(1 / 4) : ℝ) ≤ (Real.log T) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hLpos hLe (by norm_num)
    have h34 : T ^ (-(1 / 4) : ℝ) * T = T ^ (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 + (-(1 / 4)) by norm_num, Real.rpow_add hT0, Real.rpow_one]
      ring
    have hsq : Real.sqrt T ≤ T ^ (3 / 4 : ℝ) := by
      have hsplit : T ^ (3 / 4 : ℝ) = T ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) := by
        rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add hT0]
      rw [hsplit]
      have h1 : T ^ (1 / 2 : ℝ) = Real.sqrt T := by rw [Real.sqrt_eq_rpow]
      have h2 : (1 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h3 : (0 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_of_lt hT0) _
      calc Real.sqrt T = T ^ (1 / 2 : ℝ) * 1 := by rw [h1, mul_one]
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left h2 h3
    have hsqrt : U₀ + 4 ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ U₀ + 4)]
      exact Real.sqrt_le_sqrt hUsq
    have hmono : T ^ (-(1 / 4) : ℝ) * T ≤ (Real.log T) ^ (-(1 / 4) : ℝ) * T :=
      mul_le_mul_of_nonneg_right hp1 (le_of_lt hT0)
    have hcut : delta T * T = cutN T := rfl
    calc U₀ ≤ U₀ + 4 := by linarith
      _ ≤ Real.sqrt T := hsqrt
      _ ≤ T ^ (3 / 4 : ℝ) := hsq
      _ = T ^ (-(1 / 4) : ℝ) * T := by rw [← h34]
      _ ≤ (Real.log T) ^ (-(1 / 4) : ℝ) * T := hmono
      _ = cutN T := by rw [← hcut]; rfl
      _ ≤ 4 * cutN T := by linarith
  -- the floor hypothesis
  have hfloor : (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ 8 * sCut T * delta T :=
    m2_floor_le hT1 (by linarith)
  -- the number `k` of the small-difference window is `≤ 2` fibres
  have hk : ((⌊32 * sCut T * delta T / α⌋₊ : ℝ)) + 1 ≤ 2 := by
    have hle : 32 * sCut T * delta T / α ≤ 1 := by
      rw [div_le_one hα]
      linarith
    have hfl : ((⌊32 * sCut T * delta T / α⌋₊ : ℝ)) ≤ 32 * sCut T * delta T / α :=
      Nat.floor_le (div_nonneg (by linarith [hsδpos]) (le_of_lt hα))
    linarith
  -- `Q₂ ≤ Q₄`
  have hQ24 : (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ)
      ≤ (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
    have hsub : (pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)
        ⊆ (pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hq1, by linarith⟩
    exact_mod_cast Finset.card_le_card hsub
  have hQ4 := m2_Q4_le hα hα1 hT1 hN1 hL65536
  have hsδ : (0 : ℝ) ≤ sCut T * delta T := le_of_lt hsδpos
  have h8 : 8 * sCut T * delta T ≤ α := by
    have : (0 : ℝ) ≤ 24 * sCut T * delta T := by linarith
    linarith
  have hbound := nearMass_bound (α := α) (T := T) (s := sCut T) (C := C) (U₀ := U₀)
    hα (le_of_lt hα1) hirr hT3 (by linarith) hs2 h8 h7 hU₀ hU4 hfloor
  -- replace the bracket by `C·(8sδ)(4N)D² + 18Q₄`
  have hbr : C * (8 * sCut T * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
        + 2 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
        + 2 * (2 * ((⌊32 * sCut T * delta T / α⌋₊ : ℝ) + 1)) *
            (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
        + 2 * (2 * ((⌊32 * sCut T * delta T / α⌋₊ : ℝ) + 1)) *
            (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ)
      ≤ C * (8 * sCut T * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
        + 18 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
    have hQ4nn : (0 : ℝ) ≤ (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) :=
      Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ ((⌊32 * sCut T * delta T / α⌋₊ : ℝ)) + 1 := by positivity
    nlinarith [hk, hQ24, hQ4nn, hk0]
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 2 / cutN T := by positivity
  have hD : Real.log (4 * cutN T) ≤ Real.log T := m2_log_four_cutN_le hT1 (by linarith)
  have hD0 : (0 : ℝ) ≤ Real.log (4 * cutN T) := by
    have := m2_half_log_le_log_four_cutN hT1 hL1
    linarith
  have hcore := m2_core (α := α) (C := C) (s := sCut T) (δ := delta T) (L := Real.log T)
    (D := Real.log (4 * cutN T)) (Q4 := ((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card)
    (N := cutN T) hα (le_of_lt hα1) (le_of_lt hC) hsδ (by linarith) hN1 hD hD0
    (Nat.cast_nonneg _) hQ4
  have hstep : nearMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
      ≤ 2 * Real.sqrt 2 / cutN T *
          (C * (8 * sCut T * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
            + 18 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)) := by
    refine le_trans hbound ?_
    exact mul_le_mul_of_nonneg_left hbr hpos
  refine le_trans hstep ?_
  linarith [hcore]

end D4

namespace D4

/-! ## 7. `Lemma7Full` gives `Lemma7Est` (uncapped)

`Lemma7Full`'s estimate has no `c ≤ α` cap, so it specialises to `Lemma7Est`: on `c ≤ α < 1 ≤ 2U`
the cap of `Lemma7Full` is automatic. -/

theorem m2_lemma7Est_of_full {α : ℝ} (hα1 : α < 1) (h : Lemma7Full α) :
    ∃ C U₀ : ℝ, 0 < C ∧ 3 ≤ U₀ ∧ Lemma7Est α C U₀ := by
  obtain ⟨C, U₀, hC, hU₀, hb⟩ := h
  refine ⟨C, U₀, hC, hU₀, ?_⟩
  intro U c hU hc hcα
  exact hb U c hU hc (by linarith)

/-! ## 8. The assembly: `p11Data`'s literal type from the near bound and the far bound

`Theorem1Master.p11Data`'s statement is *literally* `m2_p11Data_of_far_bound Cσ hfar`'s conclusion,
so the `sorry` there can be replaced by
`m2_p11Data_of_far_bound Cσ ⟨...far bound...⟩`.  The near conjunct is discharged here
(`m2_nearMass_sCut_le`), so the only remaining input is the far conjunct at `s = sCut T`.

Note the `hmass`-style interfaces that forget `Lemma7Full α` cannot be discharged: `C₂ = 2000C` and
`Q₄ ≤ ...` need `Lemma7Est α C U₀` from `Lemma7Full α`.  Hence `hfar` takes `Lemma7Full α`. -/

theorem m2_p11Data_of_far_bound (Cσ : ℝ)
    (hfar : ∀ α : ℝ, 0 < α → α < 1 → Lemma7Full α → ∀ mu : ℝ, IrrExp α mu →
      ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        farMass (p11S α T) (p11w α T) (p11lam α T) T (sCut T)
          ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Full α →
      ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ 2 σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) := by
  intro α hα hα1 hirr h7 mu hirrE
  obtain ⟨C, U₀, hC, hU₀, h7est⟩ := m2_lemma7Est_of_full hα1 h7
  obtain ⟨T₁n, hTn⟩ := m2_nearMass_sCut_le hα hα1 hirr hC hU₀ h7est
  obtain ⟨C₃, hC₃, T₁f, hTf⟩ := hfar α hα hα1 h7 mu hirrE
  refine ⟨1000 * (1 / α + 1), 2000 * C, C₃, by positivity, by positivity, hC₃,
    max T₁n (max T₁f 3), ?_⟩
  intro T hT
  have h1 : T₁n ≤ T := le_trans (le_max_left _ _) hT
  have h2 : max T₁f 3 ≤ T := le_trans (le_max_right _ _) hT
  have h3 : T₁f ≤ T := le_trans (le_max_left _ _) h2
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) h2
  exact ⟨p11S α T, p11w α T, p11lam α T, p11w_nonneg hα hT3, hTn T h1, hTf T h3,
    fun θ hθ _ σ hsb => p11_reindex hα hT3 hθ hsb⟩

end D4


namespace D4

#print axioms D4.m2_log_cutN_eq
#print axioms D4.m2_log_four_cutN_le
#print axioms D4.m2_log_sixteen_cutN_le
#print axioms D4.m2_half_log_le_log_four_cutN
#print axioms D4.m2_floor_le
#print axioms D4.m2_Q4_le
#print axioms D4.m2_core
#print axioms D4.m2_nearMass_sCut_le
#print axioms D4.m2_lemma7Est_of_full
#print axioms D4.m2_p11Data_of_far_bound

end D4
