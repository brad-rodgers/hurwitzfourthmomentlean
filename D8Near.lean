import Assumed
import Prop11Components
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Supporting lemmas for an independent route through Prop 11's counting gap
-/

namespace D8

open D4

/-! ## 1. The window-to-distance inequality -/

/-- **The window inequality.**  If `x, y > 0` and `|log(y/x)| ≤ u ≤ 1/2`, then
`|y − x| ≤ 2 x u`.  With `u = s/T` this is `|ν' − ν| ≤ 2νs/T` on the near window. -/
theorem abs_sub_le_two_mul_of_abs_log_le {x y u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : |Real.log (y / x)| ≤ u) (hu2 : u ≤ 1 / 2) : |y - x| ≤ 2 * x * u := by
  have hq : 0 < y / x := div_pos hy hx
  have hu0 : 0 ≤ u := le_trans (abs_nonneg _) hu
  have hlu : Real.log (y / x) ≤ u := (abs_le.mp hu).2
  have hlv : -u ≤ Real.log (y / x) := (abs_le.mp hu).1
  have hlow : 1 - u ≤ y / x := by
    have h := Real.log_le_sub_one_of_pos hq
    linarith
  have hup : y / x ≤ 1 + 2 * u := by
    have hqinv : 0 < (y / x)⁻¹ := inv_pos.mpr hq
    have h := Real.log_le_sub_one_of_pos hqinv
    rw [Real.log_inv] at h
    have h2 : 1 - u ≤ (y / x)⁻¹ := by linarith
    have hpos1 : 0 < 1 - u := by linarith
    have h3 : y / x ≤ (1 - u)⁻¹ := by
      simpa using (inv_le_inv₀ hqinv hpos1).mpr h2
    have h4 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
      rw [inv_le_iff_one_le_mul₀ hpos1]
      nlinarith
    linarith
  have hkey : |y / x - 1| ≤ 2 * u := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  have hrew : y - x = x * (y / x - 1) := by
    rw [mul_sub, mul_div_cancel₀ y (ne_of_gt hx)]
    ring
  rw [hrew, abs_mul, abs_of_pos hx]
  nlinarith [hkey, hx, hu0]

/-! ## 2. Uniform weight on the near window -/

/-- Arithmetic core: if `N > 0`, `ν ≥ N/2`, `ν' ≥ N` then `1/√(νν') ≤ 2/N`. -/
theorem inv_sqrt_mul_le {N ν ν' : ℝ} (hN : 0 < N) (h1 : N / 2 ≤ ν) (h2 : N ≤ ν') :
    1 / Real.sqrt (ν * ν') ≤ 2 / N := by
  have h4 : (N / 2) ^ 2 ≤ ν * ν' := by
    have hm := mul_le_mul h1 h2 (le_of_lt hN) (by linarith : (0:ℝ) ≤ ν)
    nlinarith [hm]
  have h4' : 0 < ν * ν' := lt_of_lt_of_le (by positivity : (0:ℝ) < (N/2)^2) h4
  have hsq : N / 2 ≤ Real.sqrt (ν * ν') := by
    calc N / 2 = Real.sqrt ((N / 2) ^ 2) := by rw [Real.sqrt_sq (by linarith)]
      _ ≤ Real.sqrt (ν * ν') := Real.sqrt_le_sqrt h4
  rw [div_le_iff₀ (Real.sqrt_pos.2 h4'), div_mul_eq_mul_div, le_div_iff₀ hN]
  nlinarith [hsq]

/-- On the near window both products are at least `N/2`. -/
theorem half_le_of_window {N T s ν ν' : ℝ} (hN : 0 < N) (hν : 0 < ν) (hT : 0 < T)
    (hsT : s / T ≤ 1 / 2) (hNν' : N ≤ ν')
    (hwin : |T * Real.log (ν' / ν)| ≤ s) : N / 2 ≤ ν := by
  have hlog : |Real.log (ν' / ν)| ≤ s / T := by
    have h1 : |T * Real.log (ν' / ν)| = T * |Real.log (ν' / ν)| := by
      rw [abs_mul, abs_of_pos hT]
    rw [h1] at hwin
    rw [le_div_iff₀ hT]
    linarith
  have hdist : |ν' - ν| ≤ 2 * ν * (s / T) :=
    abs_sub_le_two_mul_of_abs_log_le hν (by linarith) hlog hsT
  have hss : 2 * ν * (s / T) ≤ ν := by nlinarith [hν, hsT]
  have h2 : ν' - ν ≤ |ν' - ν| := le_abs_self _
  have : ν' ≤ 2 * ν := by linarith
  linarith

/-- **The uniform weight bound** (both steps combined): on the near window the pairing weight is
at most `2/N`.  This is the single inequality that replaces a dyadic-layer bound
`a_νb_ν' ≤ 4/K` and lets `Lemma7Hyp` be applied once at `U = 2·cutN T`. -/
theorem near_weight_le {N T s ν ν' : ℝ} (hN : 0 < N) (hν : 0 < ν) (hT : 0 < T)
    (hsT : s / T ≤ 1 / 2) (hNν' : N ≤ ν')
    (hwin : |T * Real.log (ν' / ν)| ≤ s) :
    1 / Real.sqrt (ν * ν') ≤ 2 / N :=
  inv_sqrt_mul_le hN (half_le_of_window hN hν hT hsT hNν' hwin) hNν'

/-! ## 5. From `pairBox` near-collisions to `lem7Count`

`Lemma7Hyp`'s `lem7Count α U c` counts quadruples of indices in `Icc 1 ⌊U/α⌋` with both
products `≤ U`.  Our pairs live in `pairBox α X` (indices from `0`) and are only known to have
`ν ≤ U`.  The lemmas here say: **any index with `ν_p ≤ U` and `p.1 ≥ 1` already lies in
`Icc 1 ⌊U/α⌋`**, so the interior part of a near-collision set is literally a subset of
`lem7Count`'s set. -/

lemma fst_le_floor {α U : ℝ} (hα : 0 < α) (hU : 0 ≤ U) {p : ℕ × ℕ} (hle : nu α p ≤ U) :
    p.1 ≤ ⌊U/α⌋₊ := by
  have h2 : 0 < nstar α p.2 := nstar_pos hα p.2
  have hxα : α ≤ nstar α p.2 := by simp [nstar]
  have h3 : nstar α p.1 ≤ U / nstar α p.2 := (le_div_iff₀ h2).mpr hle
  have h4 : U / nstar α p.2 ≤ U / α := by
    rcases eq_or_lt_of_le hU with h | h
    · rw [← h]; simp
    · exact div_le_div_of_nonneg_left h.le hα hxα
  have h5 : (p.1 : ℝ) + α ≤ U / α := by
    have := h3.trans h4
    simpa [nstar] using this
  refine Nat.le_floor ?_
  linarith

lemma snd_le_floor {α U : ℝ} (hα : 0 < α) (hU : 0 ≤ U) {p : ℕ × ℕ} (hle : nu α p ≤ U) :
    p.2 ≤ ⌊U/α⌋₊ :=
  fst_le_floor hα hU (p := (p.2, p.1)) (by simpa [nu, mul_comm] using hle)

/-- **Containment.**  An interior pair-of-pairs with both products `≤ U` and a near collision
`0 < |ν − ν'| < c` is an element of `lem7Count`'s set. -/
theorem mem_lem7Count_set {α U c X : ℝ} (hα : 0 < α) (hU : 0 ≤ U) {p q : ℕ × ℕ}
    (hp : p ∈ pairBox α X) (hq : q ∈ pairBox α X)
    (h1p : 1 ≤ p.1) (h2p : 1 ≤ p.2) (h1q : 1 ≤ q.1) (h2q : 1 ≤ q.2)
    (hnu : nu α p ≤ U) (hnuq : nu α q ≤ U)
    (hd : 0 < |nu α p - nu α q|) (hdc : |nu α p - nu α q| < c) :
    (p, q) ∈ ((Finset.Icc 1 ⌊U/α⌋₊ ×ˢ Finset.Icc 1 ⌊U/α⌋₊) ×ˢ
        (Finset.Icc 1 ⌊U/α⌋₊ ×ˢ Finset.Icc 1 ⌊U/α⌋₊)).filter
      (fun r : (ℕ × ℕ) × (ℕ × ℕ) =>
        nstar α r.1.1 * nstar α r.1.2 ≤ U ∧
        nstar α r.2.1 * nstar α r.2.2 ≤ U ∧
        0 < |nstar α r.1.1 * nstar α r.1.2 - nstar α r.2.1 * nstar α r.2.2| ∧
        |nstar α r.1.1 * nstar α r.1.2 - nstar α r.2.1 * nstar α r.2.2| < c) := by
  have hpf : p.1 ≤ ⌊U/α⌋₊ := fst_le_floor hα hU hnu
  have hps : p.2 ≤ ⌊U/α⌋₊ := snd_le_floor hα hU hnu
  have hqf : q.1 ≤ ⌊U/α⌋₊ := fst_le_floor hα hU hnuq
  have hqs : q.2 ≤ ⌊U/α⌋₊ := snd_le_floor hα hU hnuq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, nu] at *
  exact ⟨⟨⟨⟨h1p, hpf⟩, h2p, hps⟩, ⟨h1q, hqf⟩, h2q, hqs⟩, hnu, hnuq, hd, hdc⟩

/-- **The counting reduction.**  For any finite set `S` of interior pair-of-pairs with products
`≤ U` and near collisions of size `< c`, `S.card ≤ lem7Count α U c`.  Hence `Lemma7Hyp`'s bound
`C c U (log U)²` applies verbatim. -/
theorem card_le_lem7Count {α U c X : ℝ} (hα : 0 < α) (hU : 0 ≤ U)
    (S : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS : ∀ r ∈ S, r.1 ∈ pairBox α X ∧ r.2 ∈ pairBox α X ∧
      1 ≤ r.1.1 ∧ 1 ≤ r.1.2 ∧ 1 ≤ r.2.1 ∧ 1 ≤ r.2.2 ∧
      nu α r.1 ≤ U ∧ nu α r.2 ≤ U ∧
      0 < |nu α r.1 - nu α r.2| ∧ |nu α r.1 - nu α r.2| < c) :
    S.card ≤ D4.lem7Count α U c := by
  unfold D4.lem7Count
  refine Finset.card_le_card ?_
  intro r hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hS r hr
  exact mem_lem7Count_set hα hU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-! ## 6. The near window: from the counting hypothesis to the weighted sum

These two lemmas assemble the near-window count: on the near window the weight is `≤ 2/N`
(`near_weight_le`), the interior collisions are counted by `lem7Count` (`card_le_lem7Count`), so
the weighted near-window sum is `≤ (2/N)·C·c·U·(log U)²`.  With `U = 2·cutN T` and
`c = max (8sδ_T) ((log U)^{-10})` this is `32 C δ_T s (log T)² + O(1)`. -/

/-- **Weighted near-window sum, abstract form.** -/
theorem near_window_sum_le {α N T s : ℝ} (hN : 0 < N) (hT : 0 < T) (hs : 0 < s)
    (hsT : s / T ≤ 1 / 2) (W : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (Q : ℝ)
    (hW : ∀ r ∈ W, 0 < nu α r.1 ∧ N ≤ nu α r.2 ∧
      0 < |T * Real.log (nu α r.2 / nu α r.1)| ∧ |T * Real.log (nu α r.2 / nu α r.1)| ≤ s)
    (hQ : (W.card : ℝ) ≤ Q) :
    ∑ r ∈ W, 1 / Real.sqrt (nu α r.1 * nu α r.2) ≤ (2 / N) * Q := by
  have hterm : ∀ r ∈ W, 1 / Real.sqrt (nu α r.1 * nu α r.2) ≤ 2 / N := by
    intro r hr
    obtain ⟨h1, h2, _, h4⟩ := hW r hr
    exact near_weight_le hN h1 hT hsT h2 h4
  have hsum : ∑ r ∈ W, 1 / Real.sqrt (nu α r.1 * nu α r.2) ≤ ∑ _r ∈ W, (2 / N : ℝ) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have h2N : (0:ℝ) ≤ 2 / N := by positivity
  calc ∑ r ∈ W, 1 / Real.sqrt (nu α r.1 * nu α r.2) ≤ (W.card : ℝ) * (2 / N) := hsum
    _ ≤ Q * (2 / N) := by
        apply mul_le_mul_of_nonneg_right hQ h2N
    _ = (2 / N) * Q := by ring

/-- **The near-window bound from an explicit Lemma 7 count.**  `hcnt` is what `Lemma7Hyp α`
supplies once its Diophantine hypothesis is instantiated: `lem7Count α U c ≤ C c U (log U)²`. -/
theorem near_window_bound {α N T s U c C : ℝ} (hα : 0 < α) (hN : 0 < N) (hT : 0 < T)
    (hs : 0 < s) (hsT : s / T ≤ 1 / 2) (hC : 0 ≤ C) (hU : 0 ≤ U) (hc : 0 ≤ c)
    (W : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hW : ∀ r ∈ W, 0 < nu α r.1 ∧ N ≤ nu α r.2 ∧
      0 < |T * Real.log (nu α r.2 / nu α r.1)| ∧ |T * Real.log (nu α r.2 / nu α r.1)| ≤ s)
    (hint : ∀ r ∈ W, r.1 ∈ pairBox α U ∧ r.2 ∈ pairBox α U ∧
      1 ≤ r.1.1 ∧ 1 ≤ r.1.2 ∧ 1 ≤ r.2.1 ∧ 1 ≤ r.2.2 ∧
      nu α r.1 ≤ U ∧ nu α r.2 ≤ U ∧ |nu α r.1 - nu α r.2| < c)
    (hcnt : (D4.lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2) :
    ∑ r ∈ W, 1 / Real.sqrt (nu α r.1 * nu α r.2)
      ≤ (2 / N) * (C * c * U * (Real.log U) ^ 2) := by
  have hcard : W.card ≤ D4.lem7Count α U c := by
    refine card_le_lem7Count (X := U) hα hU W ?_
    intro r hr
    obtain ⟨m1, m2, i1, i2, i3, i4, q1, q2, hd⟩ := hint r hr
    have hpos := (hW r hr).2.2.1
    have hne : 0 < |nu α r.1 - nu α r.2| := by
      have hne' : nu α r.1 ≠ nu α r.2 := by
        intro heq
        have hz : Real.log (nu α r.2 / nu α r.1) = 0 := by rw [heq]; simp
        rw [hz] at hpos
        simp at hpos
      exact abs_pos.mpr (sub_ne_zero.mpr hne')
    exact ⟨m1, m2, i1, i2, i3, i4, q1, q2, hne, hd⟩
  have hcardR : (W.card : ℝ) ≤ C * c * U * (Real.log U) ^ 2 :=
    le_trans (by exact_mod_cast hcard) hcnt
  exact near_window_sum_le hN hT hs hsT W _ hW hcardR

/-! ## 3. The §6 crossover arithmetic, in terms of `L = log T`

Collar bounds: `|η̂(ξ)| ≤ min(1, Cθ^{-2}|ξ|^{-3})`, `|ρ̂(ξ)| ≤ min(2θ, Cθ^{-2}|ξ|^{-3})`,
with `θ = δ^{1/2} = L^{-1/8}`, `δ = L^{-1/4}`.  Crossovers:

* `s_η = C^{1/3}θ^{-2/3} = C^{1/3}L^{1/12}`, so `Cθ^{-2} = C L^{1/4} = s_η³`;
* `s_ρ = (C/2)^{1/3}θ^{-1} = (C/2)^{1/3}L^{1/8}`, so `C L^{1/4} = 2θ s_ρ³`.
-/

/-- `s_η = C^{1/3} L^{1/12}` (the crossover `1 = Cθ^{-2}s^{-3}`). -/
noncomputable def sEta (C L : ℝ) : ℝ := C ^ ((1/3 : ℝ)) * L ^ ((1/12 : ℝ))

/-- `s_ρ = (C/2)^{1/3} L^{1/8}` (the crossover `2θ = Cθ^{-2}s^{-3}`). -/
noncomputable def sRho (C L : ℝ) : ℝ := (C/2) ^ ((1/3 : ℝ)) * L ^ ((1/8 : ℝ))

/-- `s_η³ = Cθ^{-2} = C L^{1/4}`. -/
theorem sEta_cube {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    sEta C L ^ 3 = C * L ^ ((1/4 : ℝ)) := by
  have h1 : (C ^ ((1/3 : ℝ))) ^ 3 = C ^ ((1/3 : ℝ) * 3) := by
    have h := (Real.rpow_mul hC.le (1/3 : ℝ) (3 : ℝ)).symm
    simpa using h
  have h2 : (L ^ ((1/12 : ℝ))) ^ 3 = L ^ ((1/12 : ℝ) * 3) := by
    have h := (Real.rpow_mul hL.le (1/12 : ℝ) (3 : ℝ)).symm
    simpa using h
  unfold sEta
  rw [mul_pow, h1, h2]
  have e1 : (1/3 : ℝ) * 3 = 1 := by norm_num
  have e2 : (1/12 : ℝ) * 3 = 1/4 := by norm_num
  rw [e1, e2, Real.rpow_one]

/-- `2θ s_ρ³ = Cθ^{-2} = C L^{1/4}`. -/
theorem two_theta_mul_sRho_cube {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    2 * L ^ (-(1/8 : ℝ)) * sRho C L ^ 3 = C * L ^ ((1/4 : ℝ)) := by
  have hC2 : (0:ℝ) < C/2 := by linarith
  have h1 : (((C/2) ^ ((1/3 : ℝ)))) ^ 3 = (C/2) ^ ((1/3 : ℝ) * 3) := by
    have h := (Real.rpow_mul hC2.le (1/3 : ℝ) (3 : ℝ)).symm
    simpa using h
  have h2 : (L ^ ((1/8 : ℝ))) ^ 3 = L ^ ((1/8 : ℝ) * 3) := by
    have h := (Real.rpow_mul hL.le (1/8 : ℝ) (3 : ℝ)).symm
    simpa using h
  unfold sRho
  rw [mul_pow, h1, h2]
  have e1 : (1/3 : ℝ) * 3 = 1 := by norm_num
  have e2 : (1/8 : ℝ) * 3 = 3/8 := by norm_num
  rw [e1, e2, Real.rpow_one]
  -- `2 * L^{-1/8} * (C/2 * L^{3/8}) = C * L^{1/4}`
  rw [show (2:ℝ) * L ^ (-(1/8 : ℝ)) * ((C/2) * L ^ ((3/8 : ℝ)))
      = C * (L ^ (-(1/8 : ℝ)) * L ^ ((3/8 : ℝ))) by ring]
  rw [← Real.rpow_add hL (-(1/8)) (3/8)]
  norm_num

/-- Budget row `C₂δs_ηL² = C₂C^{1/3}L^{11/6}`: `δ s_η = C^{1/3}L^{-1/6}`. -/
theorem delta_mul_sEta {C L : ℝ} (hL : 0 < L) :
    L ^ (-(1/4 : ℝ)) * sEta C L = C ^ ((1/3 : ℝ)) * L ^ (-(1/6 : ℝ)) := by
  unfold sEta
  rw [show L ^ (-(1/4:ℝ)) * (C ^ ((1/3 : ℝ)) * L ^ ((1/12 : ℝ)))
      = C ^ ((1/3 : ℝ)) * (L ^ (-(1/4:ℝ)) * L ^ ((1/12:ℝ))) by ring]
  rw [← Real.rpow_add hL (-(1/4)) (1/12)]
  norm_num

/-- Budget row `2θC₂δs_ρL² = 2C₂(C/2)^{1/3}δL²`: `θ δ s_ρ = (C/2)^{1/3}δ`. -/
theorem theta_mul_delta_mul_sRho {C L : ℝ} (hL : 0 < L) :
    L ^ (-(1/8 : ℝ)) * (L ^ (-(1/4 : ℝ)) * sRho C L)
      = (C/2) ^ ((1/3 : ℝ)) * L ^ (-(1/4 : ℝ)) := by
  unfold sRho
  rw [show L ^ (-(1/8:ℝ)) * (L ^ (-(1/4:ℝ)) * ((C/2) ^ ((1/3:ℝ)) * L ^ ((1/8:ℝ))))
      = (C/2) ^ ((1/3:ℝ)) * (L ^ (-(1/8:ℝ)) * (L ^ (-(1/4:ℝ)) * L ^ ((1/8:ℝ)))) by ring]
  rw [← Real.rpow_add hL (-(1/4)) (1/8)]
  norm_num
  rw [← Real.rpow_add hL (-(1/8)) (-(1/8))]
  norm_num

/-! ## 4. The final `ε`-step -/

/-- Pointwise form: if `L ≥ 1`, `L ≥ (K/ε)^{1/(2−a)}` and `a < 2` then `K L^a ≤ ε L²`. -/
theorem rpow_mul_le_of_le {K ε L a : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (ha : a < 2)
    (hL : 1 ≤ L) (h4 : (K/ε) ^ (1 / (2 - a)) ≤ L) :
    K * L ^ a ≤ ε * L ^ 2 := by
  have hL0 : (0:ℝ) < L := by linarith
  have hpos : (0:ℝ) ≤ K/ε := by positivity
  have hd : (0:ℝ) < 2 - a := by linarith
  have hbase : (K/ε) ≤ L ^ (2 - a) := by
    have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h4 hd.le
    have hcalc : ((K/ε) ^ (1 / (2 - a))) ^ (2 - a) = K/ε := by
      rw [← Real.rpow_mul hpos]
      have : 1 / (2 - a) * (2 - a) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hcalc] at hmono
  have hKr : K ≤ ε * L ^ (2 - a) := by
    rw [div_le_iff₀ hε] at hbase
    linarith
  have hLa : (0:ℝ) ≤ L ^ a := Real.rpow_nonneg hL0.le _
  have hmul : K * L ^ a ≤ (ε * L ^ (2 - a)) * L ^ a :=
    mul_le_mul_of_nonneg_right hKr hLa
  have heq : (ε * L ^ (2 - a)) * L ^ a = ε * L ^ ((2:ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add hL0 (2 - a) a]
    norm_num
  rw [heq] at hmul
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hmul
  exact hmul

/-- `K(log T)^{7/4} ≤ ε(log T)²` eventually. -/
theorem eventually_rpow_seven_fourths_mul_le {K ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∀ᶠ T : ℝ in Filter.atTop, K * (Real.log T) ^ ((7/4 : ℝ)) ≤ ε * (Real.log T) ^ 2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (Filter.eventually_ge_atTop (max 1 ((K/ε) ^ ((1:ℝ) / (2 - 7/4)))))] with T hlog
  refine rpow_mul_le_of_le hε hK (by norm_num) (le_trans (le_max_left _ _) hlog) ?_
  exact le_trans (le_max_right _ _) hlog

/-- **`Prop11` from a `(log T)^a` bound with `a < 2`.**  This is the shape the collar
argument delivers (with `a = 11/6`, the largest exponent in the budget table). -/
theorem prop11_of_rpow_bound {α a : ℝ} (ha : a < 2)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |(1/T) * D4.IC α T| ≤ K * (Real.log T) ^ a) :
    D4.Prop11 α := by
  obtain ⟨K, hK, T₁, hT₁⟩ := h
  intro ε hε
  refine ⟨max T₁ (Real.exp (max 1 ((K/ε) ^ (1 / (2 - a))))), fun T hT => ?_⟩
  have hTT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTbig : max 1 ((K/ε) ^ (1 / (2 - a))) ≤ Real.log T := by
    have h2 : Real.exp (max 1 ((K/ε) ^ (1 / (2 - a)))) ≤ T := le_trans (le_max_right _ _) hT
    calc max 1 ((K/ε) ^ (1 / (2 - a)))
        = Real.log (Real.exp (max 1 ((K/ε) ^ (1 / (2 - a))))) := by rw [Real.log_exp]
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) h2
  exact le_trans (hT₁ T hTT1)
    (rpow_mul_le_of_le hε hK ha (le_trans (le_max_left _ _) hTbig)
      (le_trans (le_max_right _ _) hTbig))

end D8