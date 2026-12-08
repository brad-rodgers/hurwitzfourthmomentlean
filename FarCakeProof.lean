import P11FarCake

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

/-!
# `FARCAKE`: the far-conjunct layer cake of Proposition 11

The last input of `D4.p11Far`.  With `N = cutN T`, `c₀ = sCut T · δ_T / 4` and
`Q₄ = #{q ∈ pairBox α (cutX T) : ν_q ≤ 4N}`,

```
∑ z ∈ farSet α T (sCut T), |ν_{z.2} − ν_{z.1}|^{-3}
  ≤ (8/3) C (4N) (log 4N)^2 c₀^{-2} + Q₄ · 16 c₀^{-3}
```

proved by the dyadic shelling lemma `P11Solid.sum_inv_cube_le_layers`, with `Lemma7Full α` at the
scale `c = 2^{k+1}c₀` for the interior (`farSetI`) and `P11Solid.card_int_window` on the boundary
(`farSetB`, fibre by fibre).
-/

namespace D4

/-! ## 0. The two constants and the gap function -/

/-- `c₀ = sCut T · δ_T / 4 = (log T)^{-1/6}/4`. -/
noncomputable def cakeC (T : ℝ) : ℝ := sCut T * delta T / 4

/-- `Q₄ = #{q ∈ pairBox α (cutX T) : ν_q ≤ 4 cutN T}`. -/
noncomputable def cakeQ4 (α T : ℝ) : ℕ :=
  ((pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T)).card

/-- The gap `x(z) = |ν_{z.2} − ν_{z.1}|` of a pair of pairs. -/
noncomputable def nuGap (α : ℝ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := |nu α z.2 - nu α z.1|

lemma cakeC_eq {T : ℝ} (hT : 1 < T) : cakeC T = (Real.log T) ^ (-(1 / 6) : ℝ) / 4 := by
  have hL : 0 < Real.log T := Real.log_pos hT
  rw [cakeC, sCut, delta, ← Real.rpow_add hL]
  norm_num

lemma cakeC_pos {T : ℝ} (hT : 1 < T) : 0 < cakeC T := by
  rw [cakeC]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (Real.log_pos hT) _)
    (Real.rpow_pos_of_pos (Real.log_pos hT) _)) (by norm_num)

lemma cakeC_nonneg {T : ℝ} (hT : 1 < T) : 0 ≤ cakeC T := (cakeC_pos hT).le

lemma cakeQ4_cast_nonneg (α T : ℝ) : (0 : ℝ) ≤ (cakeQ4 α T : ℝ) := Nat.cast_nonneg _

/-! ## 1. The gap on `farSet` -/

lemma mem_farSet {α T s : ℝ} {z : (ℕ × ℕ) × (ℕ × ℕ)} :
    z ∈ farSet α T s ↔
      (z.1 ∈ pairBox α (cutX T) ∧ z.2 ∈ pairBox α (cutX T) ∧ (1:ℝ)/2 ≤ ratio α z ∧
        ratio α z ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2 ∧
        s < |T * phase α z.1 z.2|) := by
  simp only [farSet, Finset.mem_filter, Finset.mem_product]
  tauto

/-- On `farSet` both shifted products are comparable: `N/4 < ν_p < 2N`, `N/2 < ν_q < 4N`. -/
theorem nu_bounds_of_farSet {α T s : ℝ} (hα : 0 < α) {z : (ℕ × ℕ) × (ℕ × ℕ)}
    (hz : z ∈ farSet α T s) :
    cutN T / 4 < nu α z.1 ∧ nu α z.1 < 2 * cutN T ∧
      cutN T / 2 < nu α z.2 ∧ nu α z.2 < 4 * cutN T := by
  obtain ⟨-, -, hr1, hr2, hN, hq, -⟩ := mem_farSet.mp hz
  have hp : 0 < nu α z.1 := nu_pos hα z.1
  have hpq : nu α z.2 ≤ 2 * nu α z.1 := by
    rw [ratio, div_le_iff₀ hp] at hr2; exact hr2
  have hqp : nu α z.1 / 2 ≤ nu α z.2 := by
    rw [ratio, le_div_iff₀ hp] at hr1; linarith
  refine ⟨by linarith, hN, hq, by linarith⟩

/-- On `farSet`, `c₀ ≤ |ν_q − ν_p|`: from `|log x − log y| ≤ |x−y|/min` and the mask. -/
theorem cakeC_le_gap {α T : ℝ} (hα : 0 < α) (hT : 1 < T)
    {z : (ℕ × ℕ) × (ℕ × ℕ)} (hz : z ∈ farSet α T (sCut T)) :
    cakeC T ≤ nuGap α z := by
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  have hs : 0 < sCut T := Real.rpow_pos_of_pos hL _
  obtain ⟨-, -, -, -, -, hq, hmask⟩ := mem_farSet.mp hz
  obtain ⟨hb1, -, -, -⟩ := nu_bounds_of_farSet hα hz
  have hp : 0 < nu α z.1 := nu_pos hα z.1
  have hq' : 0 < nu α z.2 := nu_pos hα z.2
  have hmin : cutN T / 4 ≤ min (nu α z.1) (nu α z.2) := le_min (by linarith) (by linarith)
  have hminpos : 0 < min (nu α z.1) (nu α z.2) := lt_min hp hq'
  -- the log-difference dominates
  have hlog : |Real.log (nu α z.1) - Real.log (nu α z.2)|
      ≤ nuGap α z / min (nu α z.1) (nu α z.2) := by
    have h := (log_sub_log_bounds hp hq').2
    have h2 : |nu α z.1 - nu α z.2| = nuGap α z := by rw [nuGap, abs_sub_comm]
    rwa [h2] at h
  have hph : |phase α z.1 z.2| = |Real.log (nu α z.1) - Real.log (nu α z.2)| := by
    rw [phase, abs_sub_comm]
  have hmask' : sCut T < T * |phase α z.1 z.2| := by
    rw [abs_mul, abs_of_pos hT0] at hmask; exact hmask
  have hphase : sCut T / T < |phase α z.1 z.2| := by
    rw [div_lt_iff₀ hT0]; linarith
  have hgap : nuGap α z / min (nu α z.1) (nu α z.2) ≥ sCut T / T := by
    rw [ge_iff_le]
    calc sCut T / T ≤ |phase α z.1 z.2| := hphase.le
      _ = |Real.log (nu α z.1) - Real.log (nu α z.2)| := hph
      _ ≤ nuGap α z / min (nu α z.1) (nu α z.2) := hlog
  have hstep : (cutN T / 4) * (sCut T / T) ≤ nuGap α z := by
    have hmm1 : (cutN T / 4) * (sCut T / T) ≤ min (nu α z.1) (nu α z.2) * (sCut T / T) :=
      mul_le_mul_of_nonneg_right hmin (le_of_lt (div_pos hs hT0))
    have h2 : min (nu α z.1) (nu α z.2) * (sCut T / T) ≤
        min (nu α z.1) (nu α z.2) * (nuGap α z / min (nu α z.1) (nu α z.2)) :=
      mul_le_mul_of_nonneg_left hgap hminpos.le
    have h3 : min (nu α z.1) (nu α z.2) * (nuGap α z / min (nu α z.1) (nu α z.2))
        = nuGap α z := by
      rw [mul_div_cancel₀ _ hminpos.ne']
    linarith [h2, h3]
  have hcalc : cakeC T = cutN T / 4 * (sCut T / T) := by
    rw [cakeC, cutN]; field_simp
  linarith [hstep, hcalc]

/-- On `farSet`, `|ν_q − ν_p| < 4N`. -/
theorem gap_lt_fourN {α T s : ℝ} (hα : 0 < α) (hT : 1 < T)
    {z : (ℕ × ℕ) × (ℕ × ℕ)} (hz : z ∈ farSet α T s) : nuGap α z < 4 * cutN T := by
  obtain ⟨-, hN, -, hq⟩ := nu_bounds_of_farSet hα hz
  have hN0 : 0 < cutN T := cutN_pos hT
  have hp1 : 0 < nu α z.1 := nu_pos hα z.1
  have hp2 : 0 < nu α z.2 := nu_pos hα z.2
  rw [nuGap, abs_lt]
  constructor <;> linarith

/-! ## 2. The interior: `farSetI` injects into the set counted by `lem7Count` -/

lemma mem_farSetI {α T s : ℝ} {z : (ℕ × ℕ) × (ℕ × ℕ)} :
    z ∈ farSetI α T s ↔
      (z ∈ farSet α T s ∧ 1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2) := by
  simp only [farSetI, Finset.mem_filter]

/-- `D4.Uncapped.nu` is `D4.nu`. -/
@[simp] lemma uncapped_nu_eq (α : ℝ) (p : ℕ × ℕ) : Uncapped.nu α p = nu α p := rfl

/-- A layer of the interior is a subset of the near-collision set counted by `lem7Count`, at
`U = 4 cutN T` and width `c`. -/
theorem interior_subset_nearSet {α T : ℝ} (hα : 0 < α) (hT : 1 < T) {c : ℝ} (hc : 0 < c) :
    (farSetI α T (sCut T)).filter (fun z => nuGap α z < c) ⊆
      Uncapped.nearSet α (4 * cutN T) c ⌊4 * cutN T / α⌋₊ := by
  intro z hz
  rw [Finset.mem_filter] at hz
  obtain ⟨hzI, hzc⟩ := hz
  obtain ⟨hzF, h11, h12, h21, h22⟩ := mem_farSetI.mp hzI
  obtain ⟨-, -, -, -, -, -, hmask⟩ := mem_farSet.mp hzF
  obtain ⟨-, h2N, -, h4N⟩ := nu_bounds_of_farSet hα hzF
  have hNpos : 0 < cutN T := cutN_pos hT
  have hs : 0 < sCut T := Real.rpow_pos_of_pos (Real.log_pos hT) _
  have hne := nu_sub_ne_zero_of_mask hα (by linarith : (0:ℝ) < T) hs hmask
  have hc1 := coord_le_of_nu_le hα (Y := 4 * cutN T) (p := z.1) (by linarith)
  have hc2 := coord_le_of_nu_le hα (Y := 4 * cutN T) (p := z.2) (by linarith)
  rw [Uncapped.mem_nearSet]
  simp only [uncapped_nu_eq]
  refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_⟩
  · rw [Uncapped.mem_boxPairs_iff]; exact ⟨h11, hc1.1, h12, hc1.2⟩
  · rw [Uncapped.mem_boxPairs_iff]; exact ⟨h21, hc2.1, h22, hc2.2⟩
  · rw [abs_pos]
    intro h0
    exact hne (by linarith)
  · rwa [abs_sub_comm (nu α z.1) (nu α z.2)]

/-- The cardinality of a layer of the interior is at most `lem7Count α (4 cutN T) c`. -/
theorem card_layer_interior {α T : ℝ} (hα : 0 < α) (hT : 1 < T) {c : ℝ} (hc : 0 < c) :
    ((farSetI α T (sCut T)).filter (fun z => nuGap α z < c)).card
      ≤ lem7Count α (4 * cutN T) c := by
  rw [Uncapped.lem7Count_eq_nearSet]
  exact Finset.card_le_card (interior_subset_nearSet hα hT hc)

/-! ## 3. The layer cake of the interior -/

/-- The weight identity `(2^k c)^{-3} · 2^{k+1} c = 2 c^{-2} (4^{-1})^k`. -/
lemma layer_weight {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ((2:ℝ)^k * c) ^ (-3:ℤ) * ((2:ℝ)^(k+1) * c) = 2 * c^(-2:ℤ) * ((4:ℝ)⁻¹)^k := by
  rw [mul_zpow, pow_succ]
  have h2 : (((2:ℝ)^k) ^ (-3:ℤ)) = ((8:ℝ)⁻¹)^k := by
    have h : (((2:ℝ)^k) ^ (-3:ℤ)) = ((((2:ℝ)^k)^3))⁻¹ := by rw [zpow_neg]; rfl
    rw [h, ← pow_mul, ← inv_pow, Nat.mul_comm k 3, pow_mul]
    congr 1
    norm_num
  have hc2 : c ^ (-3:ℤ) * c = c ^ (-2:ℤ) := by
    rw [show ((-3:ℤ)) = -(3:ℤ) by norm_num, show ((-2:ℤ)) = -(2:ℤ) by norm_num,
      zpow_neg, zpow_neg]
    field_simp
  have h8 : ((8:ℝ)⁻¹)^k = ((4:ℝ)⁻¹)^k * ((2:ℝ)⁻¹)^k := by
    rw [← mul_pow]; norm_num
  rw [h2, h8]
  have hq : ((2:ℝ)^k) * ((2:ℝ)⁻¹)^k = 1 := by rw [← mul_pow]; norm_num
  have key : ((4:ℝ)⁻¹)^k * ((2:ℝ)⁻¹)^k * c ^ (-3:ℤ) * ((2:ℝ)^k * 2 * c)
      = 2 * (((2:ℝ)^k) * ((2:ℝ)⁻¹)^k) * (c ^ (-3:ℤ) * c) * ((4:ℝ)⁻¹)^k := by ring
  rw [key, hc2, hq, mul_one]

/-- The geometric bound `∑_{k<n} 4^{-k} ≤ 4/3`. -/
lemma sum_inv_four_pow_le (n : ℕ) : ∑ k ∈ Finset.range n, ((4:ℝ)⁻¹)^k ≤ 4/3 := by
  have hsum : Summable (fun k : ℕ => ((4:ℝ)⁻¹)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := hsum.sum_le_tsum (Finset.range n) (fun i hi => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4⁻¹)
    (by norm_num : (4:ℝ)⁻¹ < 1)] at h
  norm_num at h ⊢
  linarith

/-! ## 4. The layer cake of the interior -/

theorem sum_interior_le {α C U₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 < C) (hU₀ : 3 ≤ U₀)
    (h7 : ∀ U c : ℝ, U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ 2 * U →
      (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2)
    {T : ℝ} (hT : 32 ≤ T)
    (hcα : cakeC T ≤ α / 8)
    (hc10 : (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ cakeC T)
    (hUN : U₀ ≤ 4 * cutN T) :
    ∑ z ∈ farSetI α T (sCut T), nuGap α z ^ (-3 : ℤ) ≤
      (8/3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (cakeC T) ^ (-2 : ℤ) := by
  classical
  have hT1 : (1:ℝ) < T := by linarith
  have hc0 : 0 < cakeC T := cakeC_pos hT1
  have hN : 0 < cutN T := cutN_pos hT1
  have hN1 : 1 ≤ cutN T := m2_one_le_cutN hT
  -- the dyadic level
  have hex : ∃ k : ℕ, 4 * cutN T ≤ (2:ℝ) ^ (k + 1) * cakeC T := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 * cutN T / cakeC T) (by norm_num : (1:ℝ) < 2)
    refine ⟨n, ?_⟩
    have h2n : (0:ℝ) < (2:ℝ)^n := by positivity
    have hle : (2:ℝ)^n ≤ (2:ℝ)^(n+1) := by
      rw [pow_succ]; nlinarith
    have h := (div_lt_iff₀ hc0).mp (lt_of_lt_of_le hn hle)
    linarith
  set J := Nat.find hex with hJdef
  have hJspec : 4 * cutN T ≤ (2:ℝ) ^ (J + 1) * cakeC T := Nat.find_spec hex
  have hJlt : (2:ℝ) ^ (J + 1) * cakeC T < 8 * cutN T := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · rw [h0]
      norm_num
      nlinarith [hcα, hN1, hα1, hc0]
    · obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      have hmin : ¬ (4 * cutN T ≤ (2:ℝ) ^ (J' + 1) * cakeC T) := by
        have h := Nat.find_min hex (show J' < J by omega)
        exact h
      have hmin' : (2:ℝ) ^ (J' + 1) * cakeC T < 4 * cutN T := not_le.mp hmin
      rw [hJ']
      have hpoweq : (2:ℝ) ^ (J' + 1 + 1) * cakeC T = 2 * ((2:ℝ) ^ (J' + 1) * cakeC T) := by
        rw [pow_succ]; ring
      rw [hpoweq]
      linarith
  -- the shelling
  have hx1 : ∀ z ∈ farSetI α T (sCut T), cakeC T ≤ nuGap α z :=
    fun z hz => cakeC_le_gap hα hT1 (mem_farSetI.mp hz).1
  have hx2 : ∀ z ∈ farSetI α T (sCut T), nuGap α z < (2:ℝ) ^ (J + 1) * cakeC T := by
    intro z hz
    have h1 := gap_lt_fourN hα hT1 (mem_farSetI.mp hz).1
    linarith
  have hcake := sum_inv_cube_le_layers (farSetI α T (sCut T)) (nuGap α) hc0 hx1 hx2
  -- the per-term bounds
  have hterm : ∀ k ∈ Finset.range (J + 1),
      ((2:ℝ) ^ k * cakeC T) ^ (-3 : ℤ) *
        ((((farSetI α T (sCut T)).filter
          (fun z => nuGap α z < (2:ℝ) ^ (k + 1) * cakeC T)).card : ℕ) : ℝ)
      ≤ ((2:ℝ) ^ k * cakeC T) ^ (-3 : ℤ) *
          (C * ((2:ℝ) ^ (k + 1) * cakeC T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hck : (0:ℝ) < (2:ℝ) ^ (k + 1) * cakeC T := by positivity
    have h2k : (2:ℝ) ^ (k+1) ≤ (2:ℝ) ^ (J+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcle : (2:ℝ) ^ (k+1) * cakeC T ≤ 2 * (4 * cutN T) := by
      have := mul_le_mul_of_nonneg_right h2k hc0.le
      linarith [hJlt]
    have hclow : (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ (2:ℝ) ^ (k+1) * cakeC T := by
      have h1 : (1:ℝ) ≤ (2:ℝ) ^ (k+1) := one_le_pow₀ (by norm_num)
      nlinarith [hc0, h1]
    have hcard := card_layer_interior (α := α) (T := T) hα hT1 hck
    have hlem := h7 (4 * cutN T) ((2:ℝ) ^ (k+1) * cakeC T) hUN hclow hcle
    have h0 : (0:ℝ) ≤ ((2:ℝ) ^ k * cakeC T) ^ (-3 : ℤ) := zpow_nonneg (by positivity) _
    refine mul_le_mul_of_nonneg_left ?_ h0
    exact le_trans (by exact_mod_cast hcard) hlem
  -- the closed form of the sum
  have hfac : ∑ k ∈ Finset.range (J + 1),
        ((2:ℝ) ^ k * cakeC T) ^ (-3 : ℤ) *
          (C * ((2:ℝ) ^ (k + 1) * cakeC T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2)
      = (2 * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (cakeC T) ^ (-2 : ℤ)) *
          ∑ k ∈ Finset.range (J + 1), ((4:ℝ)⁻¹)^k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hw := layer_weight hc0 k
    calc ((2:ℝ) ^ k * cakeC T) ^ (-3 : ℤ) *
          (C * ((2:ℝ) ^ (k + 1) * cakeC T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2)
        = (C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2) *
            (((2:ℝ) ^ k * cakeC T) ^ (-3 : ℤ) * ((2:ℝ) ^ (k + 1) * cakeC T)) := by ring
      _ = (C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2) *
            (2 * (cakeC T) ^ (-2 : ℤ) * ((4:ℝ)⁻¹)^k) := by rw [hw]
      _ = 2 * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (cakeC T) ^ (-2 : ℤ) *
            ((4:ℝ)⁻¹)^k := by ring
  have hgeo : ∑ k ∈ Finset.range (J + 1), ((4:ℝ)⁻¹)^k ≤ 4/3 := sum_inv_four_pow_le (J+1)
  have hnonneg : (0:ℝ) ≤ 2 * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (cakeC T) ^ (-2 : ℤ) := by
    have h1 : (0:ℝ) ≤ (cakeC T) ^ (-2 : ℤ) := zpow_nonneg hc0.le _
    have h2 : (0:ℝ) ≤ (Real.log (4 * cutN T)) ^ 2 := sq_nonneg _
    have h3 : (0:ℝ) ≤ 4 * cutN T := by linarith
    have h2C : (0:ℝ) ≤ 2 * C := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg h2C h3) h2) h1
  refine le_trans hcake (le_trans (Finset.sum_le_sum hterm) ?_)
  rw [hfac]
  refine le_trans (mul_le_mul_of_nonneg_left hgeo hnonneg) (le_of_eq ?_)
  ring

/-! ## 5. The boundary: fibres over the interior side -/

/-- `ν` on the line `p.1 = 0`. -/
lemma nu_of_fst_eq_zero {α : ℝ} {p : ℕ × ℕ} (h : p.1 = 0) :
    nu α p = α * ((p.2 : ℝ) + α) := by
  simp [nu, nstar, h]

/-- `ν` on the line `p.2 = 0`. -/
lemma nu_of_snd_eq_zero {α : ℝ} {p : ℕ × ℕ} (h : p.2 = 0) :
    nu α p = α * ((p.1 : ℝ) + α) := by
  simp [nu, nstar, h]
  ring

/-- The line `p.1 = 0` meets each window `|ν_p − μ| < c` in at most `⌊2c/α⌋₊+1` points. -/
theorem card_line_fst {α c μ : ℝ} (hα : 0 < α) (A : ℕ) :
    (((Finset.range A) ×ˢ (Finset.range A)).filter
        (fun p : ℕ × ℕ => p.1 = 0 ∧ |nu α p - μ| < c)).card ≤ ⌊2 * c / α⌋₊ + 1 := by
  classical
  set K := (Finset.range A).filter (fun k : ℕ => |α * ((k : ℝ) + α) - μ| < c) with hK
  have hsub : (((Finset.range A) ×ˢ (Finset.range A)).filter
        (fun p : ℕ × ℕ => p.1 = 0 ∧ |nu α p - μ| < c))
      ⊆ K.image (fun k : ℕ => (0, k)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨-, hp2mem⟩, hp1, hpc⟩ := hp
    refine Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩
    · rw [hK, Finset.mem_filter]
      refine ⟨hp2mem, ?_⟩
      rw [nu_of_fst_eq_zero hp1] at hpc
      exact hpc
    · rw [← hp1]
  calc _ ≤ (K.image (fun k : ℕ => (0, k))).card := Finset.card_le_card hsub
    _ ≤ K.card := Finset.card_image_le
    _ ≤ ⌊2 * c / α⌋₊ + 1 := card_int_window hα A

/-- The line `p.2 = 0` meets each window `|ν_p − μ| < c` in at most `⌊2c/α⌋₊+1` points. -/
theorem card_line_snd {α c μ : ℝ} (hα : 0 < α) (A : ℕ) :
    (((Finset.range A) ×ˢ (Finset.range A)).filter
        (fun p : ℕ × ℕ => p.2 = 0 ∧ |nu α p - μ| < c)).card ≤ ⌊2 * c / α⌋₊ + 1 := by
  classical
  set K := (Finset.range A).filter (fun k : ℕ => |α * ((k : ℝ) + α) - μ| < c) with hK
  have hsub : (((Finset.range A) ×ˢ (Finset.range A)).filter
        (fun p : ℕ × ℕ => p.2 = 0 ∧ |nu α p - μ| < c))
      ⊆ K.image (fun k : ℕ => (k, 0)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1mem, -⟩, hp2, hpc⟩ := hp
    refine Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩
    · rw [hK, Finset.mem_filter]
      refine ⟨hp1mem, ?_⟩
      rw [nu_of_snd_eq_zero hp2] at hpc
      exact hpc
    · rw [← hp2]
  calc _ ≤ (K.image (fun k : ℕ => (k, 0))).card := Finset.card_le_card hsub
    _ ≤ K.card := Finset.card_image_le
    _ ≤ ⌊2 * c / α⌋₊ + 1 := card_int_window hα A

/-- The `p`-boundary part of `farSet`: one of the coordinates of `p` is `0`. -/
noncomputable def bdP (α T s : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (farSet α T s).filter (fun z => z.1.1 = 0 ∨ z.1.2 = 0)

/-- The `q`-boundary part of `farSet`: one of the coordinates of `q` is `0`. -/
noncomputable def bdQ (α T s : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (farSet α T s).filter (fun z => z.2.1 = 0 ∨ z.2.2 = 0)

lemma farSetB_subset_bd {α T s : ℝ} : farSetB α T s ⊆ bdP α T s ∪ bdQ α T s := by
  intro z hz
  rw [farSetB, Finset.mem_filter] at hz
  obtain ⟨hzF, hz'⟩ := hz
  by_cases h1 : z.1.1 = 0
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzF, Or.inl h1⟩)
  by_cases h2 : z.1.2 = 0
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzF, Or.inr h2⟩)
  by_cases h3 : z.2.1 = 0
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzF, Or.inl h3⟩)
  by_cases h4 : z.2.2 = 0
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzF, Or.inr h4⟩)
  · exfalso
    apply hz'
    exact ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2,
      Nat.pos_of_ne_zero h3, Nat.pos_of_ne_zero h4⟩

/-- A layer of the `p`-boundary: at most `Q₄ · 2(⌊2c/α⌋₊+1)`. -/
theorem card_layer_bdP {α T : ℝ} (hα : 0 < α) (hT : 1 < T) {c : ℝ} :
    ((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).card
      ≤ cakeQ4 α T * (2 * (⌊2 * c / α⌋₊ + 1)) := by
  classical
  let A : ℕ := ⌊2 * cutX T / α⌋₊ + 1
  have hQcard : ((pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T)).card
      = cakeQ4 α T := rfl
  have hmap : ∀ z ∈ (bdP α T (sCut T)).filter (fun z => nuGap α z < c),
      z.2 ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzb, hzc⟩ := hz
    rw [bdP, Finset.mem_filter] at hzb
    obtain ⟨hzF, hline⟩ := hzb
    obtain ⟨-, hqbox, -, -, -, -, -⟩ := mem_farSet.mp hzF
    have hq4 := (nu_bounds_of_farSet hα hzF).2.2.2
    exact Finset.mem_filter.mpr ⟨hqbox, le_of_lt hq4⟩
  have hdecomp : ((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).card
      = ∑ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
          (((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).filter
            (fun z => z.2 = q)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hfib : ∀ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
      (((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).filter
            (fun z => z.2 = q)).card ≤ 2 * (⌊2 * c / α⌋₊ + 1) := by
    intro q hq
    have hsub : ((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).filter (fun z => z.2 = q)
        ⊆ ((((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.1 = 0 ∧ |nu α p - nu α q| < c))
           ∪ (((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.2 = 0 ∧ |nu α p - nu α q| < c))) ×ˢ {q} := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzS, hz2⟩ := hz
      rw [Finset.mem_filter] at hzS
      obtain ⟨hzb, hzc⟩ := hzS
      rw [bdP, Finset.mem_filter] at hzb
      obtain ⟨hzF, hline⟩ := hzb
      obtain ⟨hpbox, -, -, -, -, -, -⟩ := mem_farSet.mp hzF
      have hgap : |nu α z.1 - nu α q| < c := by
        rw [nuGap] at hzc
        rw [hz2] at hzc
        rwa [abs_sub_comm] at hzc
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_union]
        rcases hline with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨hpbox, h, hgap⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hpbox, h, hgap⟩)
      · rw [Finset.mem_singleton]; exact hz2
    have h1 := card_line_fst (α := α) (c := c) (μ := nu α q) hα A
    have h2 := card_line_snd (α := α) (c := c) (μ := nu α q) hα A
    calc (((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).filter (fun z => z.2 = q)).card
        ≤ (((((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.1 = 0 ∧ |nu α p - nu α q| < c))
           ∪ (((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.2 = 0 ∧ |nu α p - nu α q| < c))) ×ˢ {q}).card :=
          Finset.card_le_card hsub
      _ = ((((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.1 = 0 ∧ |nu α p - nu α q| < c))
           ∪ (((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.2 = 0 ∧ |nu α p - nu α q| < c))).card := by
          rw [Finset.card_product, Finset.card_singleton, Nat.mul_one]
      _ ≤ (((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.1 = 0 ∧ |nu α p - nu α q| < c)).card
          + (((Finset.range A) ×ˢ (Finset.range A)).filter
              (fun p : ℕ × ℕ => p.2 = 0 ∧ |nu α p - nu α q| < c)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * (⌊2 * c / α⌋₊ + 1) := by omega
  calc ((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).card
      = ∑ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
          (((bdP α T (sCut T)).filter (fun z => nuGap α z < c)).filter
            (fun z => z.2 = q)).card := hdecomp
    _ ≤ ∑ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
          2 * (⌊2 * c / α⌋₊ + 1) := Finset.sum_le_sum hfib
    _ = cakeQ4 α T * (2 * (⌊2 * c / α⌋₊ + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hQcard, Nat.cast_id]

/-- A layer of the `q`-boundary: at most `Q₄ · 2(⌊2c/α⌋₊+1)`. -/
theorem card_layer_bdQ {α T : ℝ} (hα : 0 < α) (hT : 1 < T) {c : ℝ} :
    ((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).card
      ≤ cakeQ4 α T * (2 * (⌊2 * c / α⌋₊ + 1)) := by
  classical
  let A : ℕ := ⌊2 * cutX T / α⌋₊ + 1
  have hN0 : 0 < cutN T := cutN_pos hT
  have hQcard : ((pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T)).card
      = cakeQ4 α T := rfl
  have hmap : ∀ z ∈ (bdQ α T (sCut T)).filter (fun z => nuGap α z < c),
      z.1 ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzb, hzc⟩ := hz
    rw [bdQ, Finset.mem_filter] at hzb
    obtain ⟨hzF, hline⟩ := hzb
    obtain ⟨hpbox, -, -, -, -, -, -⟩ := mem_farSet.mp hzF
    have hp2 := (nu_bounds_of_farSet hα hzF).2.1
    exact Finset.mem_filter.mpr ⟨hpbox, by linarith⟩
  have hdecomp : ((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).card
      = ∑ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
          (((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).filter
            (fun z => z.1 = q)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hfib : ∀ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
      (((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).filter
            (fun z => z.1 = q)).card ≤ 2 * (⌊2 * c / α⌋₊ + 1) := by
    intro q hq
    set W1 := ((Finset.range A) ×ˢ (Finset.range A)).filter
      (fun p : ℕ × ℕ => p.1 = 0 ∧ |nu α p - nu α q| < c) with hW1
    set W2 := ((Finset.range A) ×ˢ (Finset.range A)).filter
      (fun p : ℕ × ℕ => p.2 = 0 ∧ |nu α p - nu α q| < c) with hW2
    have hsub : ((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).filter (fun z => z.1 = q)
        ⊆ {q} ×ˢ (W1 ∪ W2) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzS, hz1⟩ := hz
      rw [Finset.mem_filter] at hzS
      obtain ⟨hzb, hzc⟩ := hzS
      rw [bdQ, Finset.mem_filter] at hzb
      obtain ⟨hzF, hline⟩ := hzb
      obtain ⟨-, hqbox, -, -, -, -, -⟩ := mem_farSet.mp hzF
      have hgap : |nu α z.2 - nu α q| < c := by
        rw [nuGap] at hzc
        rw [hz1] at hzc
        exact hzc
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_singleton]; exact hz1
      · rw [Finset.mem_union]
        rcases hline with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨hqbox, h, hgap⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hqbox, h, hgap⟩)
    have h1 : W1.card ≤ ⌊2 * c / α⌋₊ + 1 := by
      rw [hW1]; exact card_line_fst (α := α) (c := c) (μ := nu α q) hα A
    have h2 : W2.card ≤ ⌊2 * c / α⌋₊ + 1 := by
      rw [hW2]; exact card_line_snd (α := α) (c := c) (μ := nu α q) hα A
    calc (((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).filter (fun z => z.1 = q)).card
        ≤ ({q} ×ˢ (W1 ∪ W2)).card := Finset.card_le_card hsub
      _ = (W1 ∪ W2).card := by rw [Finset.card_product, Finset.card_singleton, Nat.one_mul]
      _ ≤ W1.card + W2.card := Finset.card_union_le _ _
      _ ≤ 2 * (⌊2 * c / α⌋₊ + 1) := by omega
  calc ((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).card
      = ∑ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
          (((bdQ α T (sCut T)).filter (fun z => nuGap α z < c)).filter
            (fun z => z.1 = q)).card := hdecomp
    _ ≤ ∑ q ∈ (pairBox α (cutX T)).filter (fun q : ℕ × ℕ => nu α q ≤ 4 * cutN T),
          2 * (⌊2 * c / α⌋₊ + 1) := Finset.sum_le_sum hfib
    _ = cakeQ4 α T * (2 * (⌊2 * c / α⌋₊ + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hQcard, Nat.cast_id]

/-! ## 6. The geometric layer cake of the boundary -/

lemma zpow_neg_three_mul_self {c : ℝ} (hc : 0 < c) : c ^ (-3:ℤ) * c = c ^ (-2:ℤ) := by
  rw [show ((-3:ℤ)) = -(3:ℤ) by norm_num, show ((-2:ℤ)) = -(2:ℤ) by norm_num,
    zpow_neg, zpow_neg]
  field_simp

lemma layer_weight_zpow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ((2:ℝ)^k * c) ^ (-3:ℤ) = ((8:ℝ)⁻¹)^k * c^(-3:ℤ) := by
  rw [mul_zpow]
  have h2 : (((2:ℝ)^k) ^ (-3:ℤ)) = ((8:ℝ)⁻¹)^k := by
    have h : (((2:ℝ)^k) ^ (-3:ℤ)) = ((((2:ℝ)^k)^3))⁻¹ := by rw [zpow_neg]; rfl
    rw [h, ← pow_mul, ← inv_pow, Nat.mul_comm k 3, pow_mul]
    congr 1
    norm_num
  rw [h2]

lemma eight_inv_pow_mul_two (k : ℕ) :
    ((8:ℝ)⁻¹)^k * (2:ℝ)^(k+3) = 8 * ((4:ℝ)⁻¹)^k := by
  have h1 : ((8:ℝ)⁻¹)^k * (2:ℝ)^k = ((4:ℝ)⁻¹)^k := by
    rw [← mul_pow]; norm_num
  rw [pow_add]
  have h3 : (2:ℝ)^3 = 8 := by norm_num
  rw [h3]
  calc ((8:ℝ)⁻¹)^k * ((2:ℝ)^k * 8) = (((8:ℝ)⁻¹)^k * (2:ℝ)^k) * 8 := by ring
    _ = ((4:ℝ)⁻¹)^k * 8 := by rw [h1]
    _ = 8 * ((4:ℝ)⁻¹)^k := by ring

lemma layer_term_a {c α : ℝ} (hα : α ≠ 0) (hc : 0 < c) (k : ℕ) :
    ((2:ℝ)^k * c) ^ (-3:ℤ) * ((2:ℝ)^(k+3) * c / α)
      = (8 / α) * (c^(-2:ℤ) * ((4:ℝ)⁻¹)^k) := by
  have key : ((2:ℝ)^k * c) ^ (-3:ℤ) * ((2:ℝ)^(k+3) * c / α)
      = (((8:ℝ)⁻¹)^k * (2:ℝ)^(k+3)) * (c^(-3:ℤ) * c) / α := by
    rw [layer_weight_zpow hc k]; ring
  rw [key, eight_inv_pow_mul_two k, zpow_neg_three_mul_self hc]
  field_simp

lemma layer_term_b {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ((2:ℝ)^k * c) ^ (-3:ℤ) * 2 = 2 * c^(-3:ℤ) * ((8:ℝ)⁻¹)^k := by
  rw [layer_weight_zpow hc k]; ring

lemma sum_inv_eight_pow_le (n : ℕ) : ∑ k ∈ Finset.range n, ((8:ℝ)⁻¹)^k ≤ 8/7 := by
  have hsum : Summable (fun k : ℕ => ((8:ℝ)⁻¹)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := hsum.sum_le_tsum (Finset.range n) (fun i hi => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 8⁻¹)
    (by norm_num : (8:ℝ)⁻¹ < 1)] at h
  norm_num at h ⊢
  linarith

/-- **Layer cake with a linear-plus-constant layer bound**: if each layer has at most
`X (2^{k+3} c / α + 2)` elements then the whole sum is at most `4 X c^{-3}`, provided `c ≤ α/8`. -/
theorem layer_cake_geom {ι : Type*} (S : Finset ι) (x : ι → ℝ) {α c X : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hcα : c ≤ α / 8) (hX : 0 ≤ X) {K : ℕ}
    (hx1 : ∀ p ∈ S, c ≤ x p) (hx2 : ∀ p ∈ S, x p < (2:ℝ) ^ (K+1) * c)
    (hcard : ∀ k, k ≤ K → (((S.filter (fun p => x p < (2:ℝ) ^ (k+1) * c)).card : ℕ) : ℝ)
        ≤ X * ((2:ℝ) ^ (k+3) * c / α + 2)) :
    ∑ p ∈ S, (x p) ^ (-3 : ℤ) ≤ 4 * X * c ^ (-3 : ℤ) := by
  classical
  have hαne : α ≠ 0 := hα.ne'
  have hc2 : (0:ℝ) < c^(-2:ℤ) := zpow_pos hc _
  have hc3 : (0:ℝ) < c^(-3:ℤ) := zpow_pos hc _
  have hcake := sum_inv_cube_le_layers S x hc hx1 hx2
  -- per-term bound
  have hterm : ∀ k ∈ Finset.range (K+1),
      ((2:ℝ) ^ k * c) ^ (-3 : ℤ) *
        (((S.filter (fun p => x p < (2:ℝ) ^ (k + 1) * c)).card : ℕ) : ℝ)
      ≤ ((2:ℝ) ^ k * c) ^ (-3 : ℤ) * (X * ((2:ℝ) ^ (k+3) * c / α + 2)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h0 : (0:ℝ) ≤ ((2:ℝ) ^ k * c) ^ (-3 : ℤ) := zpow_nonneg (by positivity) _
    exact mul_le_mul_of_nonneg_left (hcard k (by omega)) h0
  -- closed form of the majorant sum
  have hfac : ∑ k ∈ Finset.range (K + 1),
        ((2:ℝ) ^ k * c) ^ (-3 : ℤ) * (X * ((2:ℝ) ^ (k+3) * c / α + 2))
      = X * ((8 / α) * c^(-2:ℤ) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k)
          + 2 * c^(-3:ℤ) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k)) := by
    have step : ∀ k : ℕ, ((2:ℝ) ^ k * c) ^ (-3 : ℤ) * (X * ((2:ℝ) ^ (k+3) * c / α + 2))
        = X * (((8 / α) * c^(-2:ℤ)) * ((4:ℝ)⁻¹)^k)
          + X * ((2 * c^(-3:ℤ)) * ((8:ℝ)⁻¹)^k) := by
      intro k
      have h1 := layer_term_a hαne hc k
      have h2 := layer_term_b hc k
      calc ((2:ℝ) ^ k * c) ^ (-3 : ℤ) * (X * ((2:ℝ) ^ (k+3) * c / α + 2))
          = X * (((2:ℝ) ^ k * c) ^ (-3 : ℤ) * ((2:ℝ) ^ (k+3) * c / α))
            + X * (((2:ℝ) ^ k * c) ^ (-3 : ℤ) * 2) := by ring
        _ = X * ((8 / α) * (c^(-2:ℤ) * ((4:ℝ)⁻¹)^k))
            + X * (2 * c^(-3:ℤ) * ((8:ℝ)⁻¹)^k) := by rw [h1, h2]
        _ = X * (((8 / α) * c^(-2:ℤ)) * ((4:ℝ)⁻¹)^k)
            + X * ((2 * c^(-3:ℤ)) * ((8:ℝ)⁻¹)^k) := by ring
    calc ∑ k ∈ Finset.range (K + 1),
          ((2:ℝ) ^ k * c) ^ (-3 : ℤ) * (X * ((2:ℝ) ^ (k+3) * c / α + 2))
        = ∑ k ∈ Finset.range (K + 1),
            (X * (((8 / α) * c^(-2:ℤ)) * ((4:ℝ)⁻¹)^k)
              + X * ((2 * c^(-3:ℤ)) * ((8:ℝ)⁻¹)^k)) := Finset.sum_congr rfl (fun k _ => step k)
      _ = (∑ k ∈ Finset.range (K + 1), X * (((8 / α) * c^(-2:ℤ)) * ((4:ℝ)⁻¹)^k))
            + ∑ k ∈ Finset.range (K + 1), X * ((2 * c^(-3:ℤ)) * ((8:ℝ)⁻¹)^k) :=
          Finset.sum_add_distrib
      _ = X * (∑ k ∈ Finset.range (K + 1), ((8 / α) * c^(-2:ℤ)) * ((4:ℝ)⁻¹)^k)
            + X * (∑ k ∈ Finset.range (K + 1), (2 * c^(-3:ℤ)) * ((8:ℝ)⁻¹)^k) := by
          simp only [← Finset.mul_sum]
      _ = X * (((8 / α) * c^(-2:ℤ)) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k))
            + X * ((2 * c^(-3:ℤ)) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k)) := by
          simp only [← Finset.mul_sum]
      _ = X * ((8 / α) * c^(-2:ℤ) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k)
          + 2 * c^(-3:ℤ) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k)) := by ring
  -- the two numerical pieces
  have hS4 : (0:ℝ) ≤ ∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hS8 : (0:ℝ) ≤ ∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hb1 : (8 / α) * c^(-2:ℤ) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k)
      ≤ (4/3) * c^(-3:ℤ) := by
    have h1 : (8 / α) * c^(-2:ℤ) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k)
        ≤ (8 / α) * c^(-2:ℤ) * (4/3) := by
      refine mul_le_mul_of_nonneg_left (sum_inv_four_pow_le (K+1)) ?_
      have h8 : (0:ℝ) < 8 / α := by positivity
      exact (mul_pos h8 hc2).le
    have hcα' : c / α ≤ 1/8 := by
      rw [div_le_iff₀ hα]; linarith
    have h2 : (8 / α) * c^(-2:ℤ) * (4/3) = (32/3) * (c/α) * c^(-3:ℤ) := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : (32/3 : ℝ) * (c/α) * c^(-3:ℤ) ≤ (32/3) * (1/8) * c^(-3:ℤ) := by
      refine mul_le_mul_of_nonneg_right ?_ hc3.le
      exact mul_le_mul_of_nonneg_left hcα' (by norm_num)
    have h4 : (32/3 : ℝ) * (1/8) * c^(-3:ℤ) = (4/3) * c^(-3:ℤ) := by norm_num
    linarith
  have hb2 : 2 * c^(-3:ℤ) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k)
      ≤ (16/7) * c^(-3:ℤ) := by
    have h1 : 2 * c^(-3:ℤ) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k)
        ≤ 2 * c^(-3:ℤ) * (8/7) := by
      refine mul_le_mul_of_nonneg_left (sum_inv_eight_pow_le (K+1)) ?_
      linarith
    have h2 : 2 * c^(-3:ℤ) * (8/7) = (16/7) * c^(-3:ℤ) := by ring
    linarith
  refine le_trans hcake (le_trans (Finset.sum_le_sum hterm) ?_)
  rw [hfac]
  have hX1 : X * ((8 / α) * c^(-2:ℤ) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k))
      ≤ X * ((4/3) * c^(-3:ℤ)) := mul_le_mul_of_nonneg_left hb1 hX
  have hX2 : X * (2 * c^(-3:ℤ) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k))
      ≤ X * ((16/7) * c^(-3:ℤ)) := mul_le_mul_of_nonneg_left hb2 hX
  have hsplit : X * ((8 / α) * c^(-2:ℤ) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k)
        + 2 * c^(-3:ℤ) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k))
      = X * ((8 / α) * c^(-2:ℤ) * (∑ k ∈ Finset.range (K+1), ((4:ℝ)⁻¹)^k))
        + X * (2 * c^(-3:ℤ) * (∑ k ∈ Finset.range (K+1), ((8:ℝ)⁻¹)^k)) := by ring
  rw [hsplit]
  have hsum2 : X * ((4/3) * c^(-3:ℤ)) + X * ((16/7) * c^(-3:ℤ)) = (76/21) * X * c^(-3:ℤ) := by ring
  have hfin : (76/21 : ℝ) * X * c^(-3:ℤ) ≤ 4 * X * c^(-3:ℤ) := by
    have h1 : (76/21 : ℝ) * X ≤ 4 * X := by linarith
    exact mul_le_mul_of_nonneg_right h1 hc3.le
  linarith [hX1, hX2, hsum2, hfin]

/-! ## 7. The dyadic level, and the two boundary sums -/

theorem exists_dyadic_level {α T : ℝ} (hα1 : α ≤ 1) (hT : 1 < T) (hN1 : 1 ≤ cutN T)
    (hcα : cakeC T ≤ α / 8) :
    ∃ J : ℕ, 4 * cutN T ≤ (2:ℝ) ^ (J+1) * cakeC T ∧
      (2:ℝ) ^ (J+1) * cakeC T < 8 * cutN T := by
  have hc0 : 0 < cakeC T := cakeC_pos hT
  have hN : 0 < cutN T := cutN_pos hT
  have hex : ∃ k : ℕ, 4 * cutN T ≤ (2:ℝ) ^ (k + 1) * cakeC T := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 * cutN T / cakeC T) (by norm_num : (1:ℝ) < 2)
    refine ⟨n, ?_⟩
    have h2n : (0:ℝ) < (2:ℝ)^n := by positivity
    have hle : (2:ℝ)^n ≤ (2:ℝ)^(n+1) := by rw [pow_succ]; nlinarith
    have h := (div_lt_iff₀ hc0).mp (lt_of_lt_of_le hn hle)
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    norm_num
    nlinarith [hcα, hN1, hα1, hc0]
  · obtain ⟨J', hJ'⟩ : ∃ J', Nat.find hex = J' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ (4 * cutN T ≤ (2:ℝ) ^ (J' + 1) * cakeC T) :=
      Nat.find_min hex (show J' < Nat.find hex by omega)
    have hmin' : (2:ℝ) ^ (J' + 1) * cakeC T < 4 * cutN T := not_le.mp hmin
    rw [hJ']
    have hpoweq : (2:ℝ) ^ (J' + 1 + 1) * cakeC T = 2 * ((2:ℝ) ^ (J' + 1) * cakeC T) := by
      rw [pow_succ]; ring
    rw [hpoweq]
    linarith

theorem sum_bdP_le {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hT : 32 ≤ T)
    (hcα : cakeC T ≤ α / 8) :
    ∑ z ∈ bdP α T (sCut T), nuGap α z ^ (-3:ℤ) ≤
      4 * (cakeQ4 α T : ℝ) * (cakeC T)^(-3:ℤ) := by
  have hT1 : (1:ℝ) < T := by linarith
  have hN1 : 1 ≤ cutN T := m2_one_le_cutN hT
  obtain ⟨J, hJ, hJlt⟩ := exists_dyadic_level hα1 hT1 hN1 hcα
  refine layer_cake_geom (K := J) (bdP α T (sCut T)) (nuGap α) hα (cakeC_pos hT1) hcα
    (cakeQ4_cast_nonneg α T) ?_ ?_ ?_
  · intro z hz
    exact cakeC_le_gap hα hT1 (Finset.mem_filter.mp hz).1
  · intro z hz
    have h1 := gap_lt_fourN hα hT1 (Finset.mem_filter.mp hz).1
    linarith
  · intro k hk
    have hk' : (2:ℝ) ^ (k+1) * cakeC T ≤ (2:ℝ) ^ (J+1) * cakeC T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (cakeC_pos hT1).le
    have hpos : (0:ℝ) < (2:ℝ) ^ (k+1) * cakeC T :=
      mul_pos (pow_pos (by norm_num) _) (cakeC_pos hT1)
    have hfl : ((⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ : ℕ) : ℝ) ≤ 2 * ((2:ℝ) ^ (k+1) * cakeC T) / α :=
      Nat.floor_le (div_nonneg (by linarith [hpos]) hα.le)
    have hcard := card_layer_bdP (α := α) (T := T) hα hT1 (c := (2:ℝ) ^ (k+1) * cakeC T)
    have hcast : (((((bdP α T (sCut T)).filter
        (fun z => nuGap α z < (2:ℝ) ^ (k+1) * cakeC T)).card : ℕ)) : ℝ)
        ≤ (cakeQ4 α T : ℝ) * (2 * (⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ + 1)) := by
      exact_mod_cast hcard
    have hq0 : (0:ℝ) ≤ (cakeQ4 α T : ℝ) := cakeQ4_cast_nonneg α T
    have hstep : (2 * (⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ + 1) : ℝ)
        ≤ (2:ℝ) ^ (k+3) * cakeC T / α + 2 := by
      have h3 : 2 * (2 * ((2:ℝ)^(k+1) * cakeC T) / α) = 4 * (2:ℝ)^(k+1) * cakeC T / α := by ring
      have h2 : (2:ℝ) * ((⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ : ℕ) : ℝ)
          ≤ 4 * (2:ℝ)^(k+1) * cakeC T / α := by linarith [hfl, h3]
      have hpow : (2:ℝ) ^ (k+3) = 4 * (2:ℝ) ^ (k+1) := by
        rw [pow_add, pow_add]; norm_num; ring
      rw [hpow]
      push_cast
      linarith [h2]
    calc (((((bdP α T (sCut T)).filter
          (fun z => nuGap α z < (2:ℝ) ^ (k+1) * cakeC T)).card : ℕ)) : ℝ)
        ≤ (cakeQ4 α T : ℝ) * (2 * (⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ + 1)) := hcast
      _ ≤ (cakeQ4 α T : ℝ) * ((2:ℝ) ^ (k+3) * cakeC T / α + 2) :=
          mul_le_mul_of_nonneg_left hstep hq0

theorem sum_bdQ_le {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hT : 32 ≤ T)
    (hcα : cakeC T ≤ α / 8) :
    ∑ z ∈ bdQ α T (sCut T), nuGap α z ^ (-3:ℤ) ≤
      4 * (cakeQ4 α T : ℝ) * (cakeC T)^(-3:ℤ) := by
  have hT1 : (1:ℝ) < T := by linarith
  have hN1 : 1 ≤ cutN T := m2_one_le_cutN hT
  obtain ⟨J, hJ, hJlt⟩ := exists_dyadic_level hα1 hT1 hN1 hcα
  refine layer_cake_geom (K := J) (bdQ α T (sCut T)) (nuGap α) hα (cakeC_pos hT1) hcα
    (cakeQ4_cast_nonneg α T) ?_ ?_ ?_
  · intro z hz
    exact cakeC_le_gap hα hT1 (Finset.mem_filter.mp hz).1
  · intro z hz
    have h1 := gap_lt_fourN hα hT1 (Finset.mem_filter.mp hz).1
    linarith
  · intro k hk
    have hk' : (2:ℝ) ^ (k+1) * cakeC T ≤ (2:ℝ) ^ (J+1) * cakeC T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (cakeC_pos hT1).le
    have hpos : (0:ℝ) < (2:ℝ) ^ (k+1) * cakeC T :=
      mul_pos (pow_pos (by norm_num) _) (cakeC_pos hT1)
    have hfl : ((⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ : ℕ) : ℝ) ≤ 2 * ((2:ℝ) ^ (k+1) * cakeC T) / α :=
      Nat.floor_le (div_nonneg (by linarith [hpos]) hα.le)
    have hcard := card_layer_bdQ (α := α) (T := T) hα hT1 (c := (2:ℝ) ^ (k+1) * cakeC T)
    have hcast : (((((bdQ α T (sCut T)).filter
        (fun z => nuGap α z < (2:ℝ) ^ (k+1) * cakeC T)).card : ℕ)) : ℝ)
        ≤ (cakeQ4 α T : ℝ) * (2 * (⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ + 1)) := by
      exact_mod_cast hcard
    have hq0 : (0:ℝ) ≤ (cakeQ4 α T : ℝ) := cakeQ4_cast_nonneg α T
    have hstep : (2 * (⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ + 1) : ℝ)
        ≤ (2:ℝ) ^ (k+3) * cakeC T / α + 2 := by
      have h3 : 2 * (2 * ((2:ℝ)^(k+1) * cakeC T) / α) = 4 * (2:ℝ)^(k+1) * cakeC T / α := by ring
      have h2 : (2:ℝ) * ((⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ : ℕ) : ℝ)
          ≤ 4 * (2:ℝ)^(k+1) * cakeC T / α := by linarith [hfl, h3]
      have hpow : (2:ℝ) ^ (k+3) = 4 * (2:ℝ) ^ (k+1) := by
        rw [pow_add, pow_add]; norm_num; ring
      rw [hpow]
      push_cast
      linarith [h2]
    calc (((((bdQ α T (sCut T)).filter
          (fun z => nuGap α z < (2:ℝ) ^ (k+1) * cakeC T)).card : ℕ)) : ℝ)
        ≤ (cakeQ4 α T : ℝ) * (2 * (⌊2 * ((2:ℝ) ^ (k+1) * cakeC T) / α⌋₊ + 1)) := hcast
      _ ≤ (cakeQ4 α T : ℝ) * ((2:ℝ) ^ (k+3) * cakeC T / α + 2) :=
          mul_le_mul_of_nonneg_left hstep hq0

/-! ## 8. `FARCAKE` -/

/-- **`FARCAKE`**, with `Lemma7Full` supplied in destructured form. -/
theorem farCake_core {α C U₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 < C) (hU₀ : 3 ≤ U₀)
    (h7 : ∀ U c : ℝ, U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ 2 * U →
      (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2)
    {T : ℝ} (hT : 32 ≤ T)
    (hcα : cakeC T ≤ α / 8)
    (hc10 : (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ cakeC T)
    (hUN : U₀ ≤ 4 * cutN T) :
    ∑ z ∈ farSet α T (sCut T), nuGap α z ^ (-3 : ℤ) ≤
      (8/3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (cakeC T) ^ (-2 : ℤ) +
      (cakeQ4 α T : ℝ) * 16 * (cakeC T) ^ (-3 : ℤ) := by
  classical
  have hT1 : (1:ℝ) < T := by linarith
  have hc0 : 0 < cakeC T := cakeC_pos hT1
  have hc3 : (0:ℝ) ≤ (cakeC T) ^ (-3 : ℤ) := zpow_nonneg hc0.le _
  have hq4 : (0:ℝ) ≤ (cakeQ4 α T : ℝ) := cakeQ4_cast_nonneg α T
  -- the split into interior and boundary
  have hsplit : ∑ z ∈ farSetI α T (sCut T), nuGap α z ^ (-3 : ℤ) +
        ∑ z ∈ farSetB α T (sCut T), nuGap α z ^ (-3 : ℤ)
      = ∑ z ∈ farSet α T (sCut T), nuGap α z ^ (-3 : ℤ) :=
    Finset.sum_filter_add_sum_filter_not (farSet α T (sCut T))
      (fun z => 1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2)
      (fun z => nuGap α z ^ (-3 : ℤ))
  -- the boundary is covered by the two line sets
  have hB : ∑ z ∈ farSetB α T (sCut T), nuGap α z ^ (-3 : ℤ)
      ≤ ∑ z ∈ bdP α T (sCut T), nuGap α z ^ (-3 : ℤ)
        + ∑ z ∈ bdQ α T (sCut T), nuGap α z ^ (-3 : ℤ) := by
    have hnn : ∀ z : (ℕ × ℕ) × (ℕ × ℕ), (0:ℝ) ≤ nuGap α z ^ (-3 : ℤ) :=
      fun z => zpow_nonneg (abs_nonneg _) _
    have h1 : ∑ z ∈ farSetB α T (sCut T), nuGap α z ^ (-3 : ℤ)
        ≤ ∑ z ∈ (bdP α T (sCut T) ∪ bdQ α T (sCut T)), nuGap α z ^ (-3 : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg farSetB_subset_bd (fun z _ _ => hnn z)
    have h2 : ∑ z ∈ (bdP α T (sCut T) ∪ bdQ α T (sCut T)), nuGap α z ^ (-3 : ℤ)
        ≤ ∑ z ∈ bdP α T (sCut T), nuGap α z ^ (-3 : ℤ)
          + ∑ z ∈ bdQ α T (sCut T), nuGap α z ^ (-3 : ℤ) := by
      have hunion : (bdP α T (sCut T)) ∪ (bdQ α T (sCut T))
          = bdP α T (sCut T) ∪ (bdQ α T (sCut T) \ bdP α T (sCut T)) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (bdP α T (sCut T)) (bdQ α T (sCut T) \ bdP α T (sCut T)) :=
        Finset.disjoint_sdiff
      have h3 : ∑ z ∈ (bdQ α T (sCut T)) \ (bdP α T (sCut T)), nuGap α z ^ (-3 : ℤ)
          ≤ ∑ z ∈ bdQ α T (sCut T), nuGap α z ^ (-3 : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun z _ _ => hnn z)
      rw [hunion, Finset.sum_union hdisj]
      linarith
    linarith
  have hI := sum_interior_le (α := α) (C := C) (U₀ := U₀) (T := T) hα hα1 hC hU₀ h7 hT hcα hc10 hUN
  have hP := sum_bdP_le (α := α) (T := T) hα hα1 hT hcα
  have hQ := sum_bdQ_le (α := α) (T := T) hα hα1 hT hcα
  have hfin : (cakeQ4 α T : ℝ) * 4 * (cakeC T) ^ (-3 : ℤ)
      + (cakeQ4 α T : ℝ) * 4 * (cakeC T) ^ (-3 : ℤ)
      = (cakeQ4 α T : ℝ) * 8 * (cakeC T) ^ (-3 : ℤ) := by ring
  have hsq : (0:ℝ) ≤ (cakeQ4 α T : ℝ) * 8 * (cakeC T) ^ (-3 : ℤ) := by positivity
  rw [← hsplit]
  nlinarith [hI, hP, hQ, hB, hfin, hsq, hc3, hq4]

/-! ## Axiom audit -/

#print axioms D4.farCake_core
#print axioms D4.sum_interior_le
#print axioms D4.sum_bdP_le
#print axioms D4.sum_bdQ_le
#print axioms D4.card_layer_bdP
#print axioms D4.card_layer_bdQ
#print axioms D4.layer_cake_geom

/-! ## 9. The side conditions of `FARCAKE`, from a threshold on `T` -/

/-- `log (4 cutN T) ≥ (log T)/2`: from `log (4δT) = log 4 + log T − ¼ log log T`. -/
theorem log_fourN_ge_half {T : ℝ} (hT : 1 < T) (hL : 8 ≤ Real.log T) :
    Real.log T / 2 ≤ Real.log (4 * cutN T) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos hT
  have hδpos : 0 < delta T := Real.rpow_pos_of_pos hLpos _
  have hlogδ : Real.log (delta T) = -(1/4 : ℝ) * Real.log (Real.log T) := by
    rw [delta, Real.log_rpow hLpos]
  have hsplit : 4 * cutN T = 4 * delta T * T := by rw [cutN]; ring
  have hlog4 : Real.log (4 * cutN T) = Real.log 4 + Real.log T
      - (1/4) * Real.log (Real.log T) := by
    rw [hsplit, show (4:ℝ) * delta T * T = (4 * delta T) * T by ring,
      Real.log_mul (mul_pos (by norm_num) hδpos).ne' hT0.ne',
      Real.log_mul (by norm_num) hδpos.ne', hlogδ]
    ring
  have hloglog : Real.log (Real.log T) ≤ Real.log T := Real.log_le_self hLpos.le
  have hlog4nn : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [hlog4]
  linarith

/-- `(log (4 cutN T))^{-10} ≤ (log T)^{-1/6}/4` for `log T ≥ 8`. -/
theorem inv_log4N_pow_le {T : ℝ} (hT : 1 < T) (hL : 8 ≤ Real.log T) :
    (Real.log (4 * cutN T)) ^ (-(10:ℝ)) ≤ (Real.log T) ^ (-(1/6:ℝ)) / 4 := by
  have hLpos : 0 < Real.log T := by linarith
  have h4N : Real.log T / 2 ≤ Real.log (4 * cutN T) := log_fourN_ge_half hT hL
  have hstep : (Real.log (4 * cutN T)) ^ (-(10:ℝ)) ≤ (Real.log T / 2) ^ (-(10:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith : (0:ℝ) < Real.log T / 2) h4N (by norm_num)
  refine le_trans hstep ?_
  set L := Real.log T with hLdef
  have hL0 : (0:ℝ) < L := hLpos
  have hL8 : (8:ℝ) ≤ L := hL
  have h4096 : (4096:ℝ) ≤ L ^ (59/6:ℝ) := by
    have h1 : L ^ (9:ℕ) ≤ L ^ (59/6:ℝ) := by
      rw [← Real.rpow_natCast L 9]
      exact (Real.rpow_le_rpow_left_iff (by linarith : (1:ℝ) < L)).mpr (by norm_num)
    have h2 : (8:ℝ) ^ (9:ℕ) ≤ L ^ (9:ℕ) := pow_le_pow_left₀ (by norm_num) hL8 9
    have h3 : (4096:ℝ) ≤ (8:ℝ) ^ (9:ℕ) := by norm_num
    linarith
  have hdiv : (L/2) ^ (-(10:ℝ)) = 1024 * L ^ (-(10:ℝ)) := by
    rw [show L/2 = L * (1/2) by ring, Real.mul_rpow hL0.le (by norm_num : (0:ℝ) ≤ 1/2)]
    have h12 : ((1:ℝ)/2) ^ (-(10:ℝ)) = 1024 := by
      rw [show ((-(10:ℝ))) = -((10:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/2),
        Real.rpow_natCast]
      norm_num
    rw [h12]; ring
  rw [hdiv]
  have hL10 : (0:ℝ) < L ^ (10:ℝ) := Real.rpow_pos_of_pos hL0 10
  have hL16 : (0:ℝ) < L ^ (1/6:ℝ) := Real.rpow_pos_of_pos hL0 _
  have e1 : L ^ (-(10:ℝ)) = (L ^ (10:ℝ))⁻¹ := Real.rpow_neg hL0.le 10
  have e2 : L ^ (-(1/6:ℝ)) = (L ^ (1/6:ℝ))⁻¹ := Real.rpow_neg hL0.le (1/6)
  rw [e1, e2]
  have hkey : (L ^ (10:ℝ)) = L ^ (59/6:ℝ) * L ^ (1/6:ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  rw [hkey, mul_inv]
  have h2 : (0:ℝ) < (L ^ (1/6:ℝ))⁻¹ := by positivity
  have h3 : (0:ℝ) < L ^ (59/6:ℝ) := Real.rpow_pos_of_pos hL0 _
  have h4 : (L ^ (59/6:ℝ))⁻¹ ≤ (4096:ℝ)⁻¹ := inv_anti₀ (by norm_num) h4096
  have h5 : (1024:ℝ) * (L ^ (59/6:ℝ))⁻¹ ≤ 1/4 := by
    have h6 := mul_le_mul_of_nonneg_right h4 (by norm_num : (0:ℝ) ≤ 1024)
    have h7 : (1024:ℝ) * (4096:ℝ)⁻¹ = 1/4 := by norm_num
    linarith [h6, h7]
  calc 1024 * ((L ^ (59/6:ℝ))⁻¹ * (L ^ (1/6:ℝ))⁻¹)
      = (1024 * (L ^ (59/6:ℝ))⁻¹) * (L ^ (1/6:ℝ))⁻¹ := by ring
    _ ≤ (1/4) * (L ^ (1/6:ℝ))⁻¹ := mul_le_mul_of_nonneg_right h5 h2.le
    _ = (L ^ (1/6:ℝ))⁻¹ / 4 := by ring

/-- **The three side conditions of `farCake_core` hold for all large `T`.** -/
theorem cakeC_side_conditions {α U₀ : ℝ} (hα : 0 < α) (hU₀ : 0 < U₀) :
    ∃ T₁ : ℝ, 32 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      cakeC T ≤ α / 8 ∧ (Real.log (4 * cutN T)) ^ (-(10:ℝ)) ≤ cakeC T ∧ U₀ ≤ 4 * cutN T := by
  obtain ⟨T₀, hT₀32, hside⟩ := m2_sCut_side_conditions hα
  refine ⟨max (max T₀ (Real.exp (U₀ / 4))) (Real.exp 64), ?_, ?_⟩
  · exact le_trans hT₀32 (le_trans (le_max_left _ _) (le_max_left _ _))
  intro T hT
  have hT₀' : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hexpU : Real.exp (U₀ / 4) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hexp64 : Real.exp 64 ≤ T := le_trans (le_max_right _ _) hT
  obtain ⟨h3, hL1, hs1, hsT, h32, hδ1, hN1, hNX, hlogN, hlogδ, hsd⟩ := hside T hT₀'
  have hT0 : (0:ℝ) < T := by linarith
  have hT1 : (1:ℝ) < T := by linarith
  have hL64 : 64 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hexp64
  refine ⟨?_, ?_, ?_⟩
  · rw [cakeC]
    have h : 32 * sCut T * delta T = 32 * (sCut T * delta T) := by ring
    linarith [h]
  · rw [cakeC_eq hT1]
    exact inv_log4N_pow_le hT1 (by linarith)
  · have h1 : U₀ / 4 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hexpU
    have h2 : cutN T = T * delta T := by rw [cutN]; ring
    linarith [h1, hlogδ, h2]

/-- **`FARCAKE`**, in the form the wiring consumes: one constant `C` and one threshold `T₁`. -/
theorem farCake {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (h7 : Lemma7Full α) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₁ : ℝ, 32 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      ∑ z ∈ farSet α T (sCut T), nuGap α z ^ (-3 : ℤ) ≤
        (8/3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (cakeC T) ^ (-2 : ℤ) +
        (cakeQ4 α T : ℝ) * 16 * (cakeC T) ^ (-3 : ℤ) := by
  obtain ⟨C, U₀, hC, hU₀, h7'⟩ := h7
  obtain ⟨T₁, hT₁, hside⟩ :=
    cakeC_side_conditions hα (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hU₀)
  refine ⟨C, hC, T₁, hT₁, ?_⟩
  intro T hT
  obtain ⟨hcα, hc10, hUN⟩ := hside T hT
  exact farCake_core hα hα1 hC hU₀ h7' (le_trans hT₁ hT) hcα hc10 hUN

#print axioms D4.cakeC_side_conditions
#print axioms D4.farCake
#print axioms D4.inv_log4N_pow_le
#print axioms D4.log_fourN_ge_half
