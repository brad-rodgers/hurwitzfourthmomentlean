import NearAbsorb

set_option maxHeartbeats 1600000

/-!
# The near-conjunct bound **uniformly in the threshold `s`**

`NearAbsorb.m2_nearMass_sCut_le` absorbs `nearMass_bound` at the single threshold
`s = sCut T`, giving `C₁ = 1000(1/α+1)`.  `nearMass` is monotone in `s`, so that says nothing
about other `s`; this file does the absorption once for **every** `s` in `nearMass_bound`'s
admissible window,

`s > 0`, `s/T ≤ log 2`, `8 s δ_T ≤ α`, `(log (4 cutN T))^{-10} ≤ 8 s δ_T`, `U₀ ≤ 4 cutN T`,

with the cost of uniformity being one factor `4` in `C₁`:

`nearMass … T s ≤ 4000(1/α+1)(1+log T) + 2000·C·δ_T·s·(log T)²`.

The only new terms are the `4(k+1)Q_Y` of `nearMass_bound` with `k = ⌊32 s δ_T/α⌋₊`; uniformity
gives only `k+1 ≤ 32 s δ_T/α + 2 ≤ 4 + 2`, so the bracket grows by `256 s δ_T/α · Q₄`, and
`s δ_T/α ≤ 1/8` turns `sδ/α²`, `sδ L/α`, `sδ/(αN)` into `3/α`, `2L`, `1/8`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

theorem m2_core_uniform {α C s δ L D Q4 N : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hsδ : 0 ≤ s * δ)
    (h8 : s * δ ≤ α / 8) (hL : 3 ≤ L) (hN : 1 ≤ N) (hD : D ≤ L) (hD0 : 0 ≤ D)
    (hQ4 : 0 ≤ Q4) (hQ : Q4 ≤ 24 * N / α + 16 * N * L + 1) :
    2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2 + (18 + 256 * (s * δ / α)) * Q4)
      ≤ 4000 * (1 / α + 1) * (1 + L) + 2000 * C * δ * s * L ^ 2 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hD2 : D ^ 2 ≤ L ^ 2 := by nlinarith
  have hy0 : (0 : ℝ) ≤ s * δ / α := div_nonneg hsδ (le_of_lt hα)
  have hy8 : s * δ / α ≤ 1 / 8 := by
    rw [div_le_iff₀ hα]
    linarith
  have hK : (0 : ℝ) ≤ C * s * δ := by
    have h := mul_nonneg hC hsδ
    nlinarith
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
      have h0 : (0 : ℝ) ≤ C * s * δ * D ^ 2 := by
        have h2 : (0 : ℝ) ≤ D ^ 2 := sq_nonneg D
        nlinarith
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
      have hL2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
      have hP : (0 : ℝ) ≤ C * s * δ * L ^ 2 := by nlinarith
      have e1 : 96 * (C * s * δ) * L ^ 2 = 96 * (C * s * δ * L ^ 2) := by ring
      have e2 : 2000 * C * δ * s * L ^ 2 = 2000 * (C * s * δ * L ^ 2) := by ring
      rw [e1, e2]
      linarith
    linarith
  -- the `Q₄`-part
  have hB : 2 * Real.sqrt 2 / N * ((18 + 256 * (s * δ / α)) * Q4)
      ≤ 4000 * (1 / α + 1) * (1 + L) := by
    have hQN : Q4 / N ≤ 24 / α + 16 * L + 1 / N := by
      have h1 : Q4 / N ≤ (24 * N / α + 16 * N * L + 1) / N := by
        rw [div_le_div_iff_of_pos_right hN0]
        exact hQ
      have h2 : (24 * N / α + 16 * N * L + 1) / N = 24 / α + 16 * L + 1 / N := by
        field_simp
      linarith
    have e : 2 * Real.sqrt 2 / N * ((18 + 256 * (s * δ / α)) * Q4)
        = 36 * Real.sqrt 2 * (Q4 / N) + 512 * Real.sqrt 2 * (s * δ / α) * (Q4 / N) := by
      field_simp
      ring
    rw [e]
    have hQN' : (0 : ℝ) ≤ Q4 / N := by positivity
    have h1 : 36 * Real.sqrt 2 * (Q4 / N) ≤ 54 * (Q4 / N) := by
      have h54 : 36 * Real.sqrt 2 ≤ 54 := by linarith
      exact mul_le_mul_of_nonneg_right h54 hQN'
    have h1' : 54 * (Q4 / N) ≤ 54 * (24 / α + 16 * L + 1 / N) := by linarith [hQN]
    have h2 : 512 * Real.sqrt 2 * (s * δ / α) * (Q4 / N)
        ≤ 768 * (s * δ / α) * (Q4 / N) := by
      have h768 : 512 * Real.sqrt 2 ≤ 768 := by linarith
      have h0 : (0 : ℝ) ≤ (s * δ / α) * (Q4 / N) := mul_nonneg hy0 hQN'
      calc 512 * Real.sqrt 2 * (s * δ / α) * (Q4 / N)
          = (512 * Real.sqrt 2) * ((s * δ / α) * (Q4 / N)) := by ring
        _ ≤ 768 * ((s * δ / α) * (Q4 / N)) := mul_le_mul_of_nonneg_right h768 h0
        _ = 768 * (s * δ / α) * (Q4 / N) := by ring
    have h2' : 768 * (s * δ / α) * (Q4 / N) ≤ 768 * (s * δ / α) * (24 / α + 16 * L + 1 / N) :=
      mul_le_mul_of_nonneg_left hQN (by linarith : (0 : ℝ) ≤ 768 * (s * δ / α))
    have h7 : 54 * (24 / α + 16 * L + 1 / N) = 1296 / α + 864 * L + 54 * (1 / N) := by ring
    have h3 : 768 * (s * δ / α) * (24 / α + 16 * L + 1 / N)
        = 18432 * (s * δ / α) / α + 12288 * (s * δ / α) * L + 768 * (s * δ / α) / N := by ring
    have h4 : 18432 * (s * δ / α) / α ≤ 2304 / α := by
      have h : 18432 * (s * δ / α) ≤ 2304 := by linarith
      gcongr
    have h5 : 12288 * (s * δ / α) * L ≤ 1536 * L := by
      have h : 12288 * (s * δ / α) ≤ 1536 := by linarith
      nlinarith [h, hL, hy0]
    have h6 : 768 * (s * δ / α) / N ≤ 96 := by
      rw [div_le_iff₀ hN0]
      nlinarith [hy0, hN]
    have h9 : 1296 / α + 864 * L + 54 * (1 / N) + (18432 * (s * δ / α) / α
        + 12288 * (s * δ / α) * L + 768 * (s * δ / α) / N)
        ≤ 4000 * (1 / α + 1) * (1 + L) := by
      have e2 : 4000 * (1 / α + 1) * (1 + L)
          = 4000 / α + 4000 * L / α + 4000 + 4000 * L := by
        field_simp
        ring
      rw [e2]
      have hN1 : 1 / N ≤ 1 := by
        rw [div_le_one hN0]
        linarith
      have kα : (1296 : ℝ) / α + 2304 / α ≤ 4000 / α + 4000 * L / α := by
        have h2 : (4000 + 4000 * L) / α = 4000 / α + 4000 * L / α := by ring
        have h3 : (1296 : ℝ) / α + 2304 / α = 3600 / α := by ring
        have h4 : (3600 : ℝ) ≤ 4000 + 4000 * L := by linarith
        rw [h3, ← h2]
        gcongr
      have kL : (864 : ℝ) * L + 54 * (1 / N) + 1536 * L + 96 ≤ 4000 + 4000 * L := by nlinarith
      linarith [h4, h5, h6, kα, kL]
    calc 36 * Real.sqrt 2 * (Q4 / N) + 512 * Real.sqrt 2 * (s * δ / α) * (Q4 / N)
        ≤ 54 * (Q4 / N) + 768 * (s * δ / α) * (Q4 / N) := by linarith [h1, h2]
      _ ≤ 54 * (24 / α + 16 * L + 1 / N) + 768 * (s * δ / α) * (24 / α + 16 * L + 1 / N) := by
          linarith [h1', h2']
      _ = (1296 / α + 864 * L + 54 * (1 / N))
            + (18432 * (s * δ / α) / α + 12288 * (s * δ / α) * L + 768 * (s * δ / α) / N) := by
          rw [h7, h3]
      _ ≤ 4000 * (1 / α + 1) * (1 + L) := h9
  have hsplit : 2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2 + (18 + 256 * (s * δ / α)) * Q4)
      = 2 * Real.sqrt 2 / N * (C * (8 * s * δ) * (4 * N) * D ^ 2)
        + 2 * Real.sqrt 2 / N * ((18 + 256 * (s * δ / α)) * Q4) := by ring
  linarith

/-- **The uniform-in-`s` near bound.**  For every `s` in `nearMass_bound`'s admissible window, the
near mass is at most `C₁(1+log T) + C₂ δ_T s (log T)²` with `C₁ = 4000(1/α+1)`, `C₂ = 2000C`.
At the single threshold `s = sCut T`, `NearAbsorb.m2_nearMass_sCut_le` gives `C₁ = 1000(1/α+1)`. -/
theorem m2_nearMass_uniform {α C U₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (hC : 0 < C) (hU₀ : 3 ≤ U₀) (h7 : Lemma7Est α C U₀) :
    ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → ∀ s : ℝ, 0 < s → s / T ≤ Real.log 2 →
      8 * s * delta T ≤ α → U₀ ≤ 4 * cutN T →
      (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ 8 * s * delta T →
      nearMass (p11S α T) (p11w α T) (p11lam α T) T s
        ≤ 4000 * (1 / α + 1) * (1 + Real.log T)
            + 2000 * C * delta T * s * (Real.log T) ^ 2 := by
  obtain ⟨T₀, -, hside⟩ := m2_sCut_side_conditions hα
  refine ⟨max T₀ (max (Real.exp 65536) (max ((U₀ + 4) ^ 2) 4)), ?_⟩
  intro T hT s hs hs2 h8 hU4 hfloor
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hT3, hL1, hs1, hs2', h32, hδ1, hN1, hNX, hlog32, hLδ, hsδL⟩ := hside T hT₀
  have hB : max (Real.exp 65536) (max ((U₀ + 4) ^ 2) 4) ≤ T := le_trans (le_max_right _ _) hT
  have hExp : Real.exp 65536 ≤ T := le_trans (le_max_left _ _) hB
  have hL65536 : 65536 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 65536) hExp
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hT1 : 1 < T := by linarith
  have hQ4 := m2_Q4_le hα hα1 hT1 hN1 hL65536
  have hδpos : (0 : ℝ) < delta T := delta_pos hT1
  have hsδ : (0 : ℝ) ≤ s * delta T := mul_nonneg (le_of_lt hs) (le_of_lt hδpos)
  have hsδ8 : s * delta T ≤ α / 8 := by linarith
  have hk : (2 : ℝ) + 8 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1) ≤ 18 + 256 * (s * delta T / α) := by
    have hx0 : (0 : ℝ) ≤ 32 * s * delta T / α := div_nonneg (by linarith) (le_of_lt hα)
    have hfl : ((⌊32 * s * delta T / α⌋₊ : ℝ)) ≤ 32 * s * delta T / α := Nat.floor_le hx0
    have e : 32 * s * delta T / α = 32 * (s * delta T / α) := by ring
    linarith [hfl, e]
  have hQ24 : (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ)
      ≤ (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
    have hsub : (pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)
        ⊆ (pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hq1, by linarith⟩
    exact_mod_cast Finset.card_le_card hsub
  have hbound := nearMass_bound (α := α) (T := T) (s := s) (C := C) (U₀ := U₀)
    hα (le_of_lt hα1) hirr hT3 hs hs2 h8 h7 hU₀ hU4 hfloor
  have hbr : C * (8 * s * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
        + 2 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
        + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
            (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
        + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
            (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ)
      ≤ C * (8 * s * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
        + (18 + 256 * (s * delta T / α))
            * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
    have hQ4nn : (0 : ℝ) ≤ (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) :=
      Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ ((⌊32 * s * delta T / α⌋₊ : ℝ)) + 1 := by positivity
    nlinarith [hk, hQ24, hQ4nn, hk0]
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 2 / cutN T := by positivity
  have hD : Real.log (4 * cutN T) ≤ Real.log T := m2_log_four_cutN_le hT1 (by linarith)
  have hD0 : (0 : ℝ) ≤ Real.log (4 * cutN T) := by
    have := m2_half_log_le_log_four_cutN hT1 hL1
    linarith
  have hcore := m2_core_uniform (α := α) (C := C) (s := s) (δ := delta T) (L := Real.log T)
    (D := Real.log (4 * cutN T))
    (Q4 := ((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card)
    (N := cutN T) hα (le_of_lt hC) hsδ hsδ8 (by linarith) hN1 hD hD0
    (Nat.cast_nonneg _) hQ4
  have hstep : nearMass (p11S α T) (p11w α T) (p11lam α T) T s
      ≤ 2 * Real.sqrt 2 / cutN T *
          (C * (8 * s * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
            + (18 + 256 * (s * delta T / α))
              * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)) := by
    refine le_trans hbound ?_
    exact mul_le_mul_of_nonneg_left hbr hpos
  refine le_trans hstep ?_
  linarith [hcore]

end D4

namespace D4

#print axioms D4.m2_core_uniform
#print axioms D4.m2_nearMass_uniform

end D4
