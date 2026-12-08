import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 11: the cross term `A·conj B`, its diagonal, and the scale of its near collisions

`Prop 11` says `(1/T)∫_T^{2T} Re(A conj B) = o((log T)²)`.  This file isolates the parts of it
that hold with **no** mean-value input and no near-collision count, so that any route can use
them.

## 1. The exact reduction

`2 Re(A conj B) = ‖A+B‖² − ‖A‖² − ‖B‖²` pointwise, so (`IC_eq`)
`IC = (IAB2 − IA − IB)/2`.  Hence Prop 11 is *equivalent* to
`IAB2/T = IA/T + IB/T + o((log T)²)`: the mean square of the long polynomial at cutoff `10T²`
equals the sum of the mean squares at cutoff `δT` and of `B`.  Each of the three is `≍ (log T)²`,
so no argument that bounds `|IC|` by a sum of same-sign absolute values at the level of the long
polynomial can conclude — Cauchy–Schwarz in particular gives exactly `√(IA·IB)/T ≍ (log T)²`,
too weak by one power of `log`.  The `o((log T)²)` has to come from an exact cancellation.

## 2. The diagonal of the cross term

With `ampW α X p = ν_p^{-1/2}Φ(ν_p/X)` and `λ_p = −log ν_p`, the coefficient of
`e^{i(λ_p−λ_{p'})t}` in `2 Re(A conj B)` is `α_p β_{p'} + β_p α_{p'}` where `α = ampW α (cutN T)`
and `β = ampW α (cutX T) − ampW α (cutN T)`.  There is **no** `ββ` term.  The `p = p'` part of
any kernel expansion is therefore `∑_p 2 α_p β_p` (the *diagonal*), and:

* `2α_pβ_p = 2ν_p^{-1}Φ(ν_p/cutN T)(Φ(ν_p/cutX T) − Φ(ν_p/cutN T))`;
* `Φ(y) = 1` for `y ≤ 1` and `Φ(y) = 0` for `2 ≤ y`, while `ν_p/cutX T ≤ ν_p/cutN T` because
  `cutN T ≤ cutX T` for `T ≥ 3`.  Hence the diagonal weight **vanishes outside the band
  `cutN T < ν_p < 2 cutN T`** (`crossW_zero_of_le`, `crossW_zero_of_ge`);
* on the band, `2α_pβ_p ≤ ν_p^{-1}/2` (`crossW_le`), and the weight is nonnegative
  (`crossW_nonneg`);
* so the diagonal is `≤ ½(sharpShift α (2·cutN T) − sharpShift α (cutN T)) = O_α(1 + log T)`
  (`cross_diag_le`), one full power of `log` below `(log T)²`.

That is where the whole saving of Proposition 11 comes from, and it needs no near-collision input.

## 3. Near collisions of the cross term live at scale `δT`, not up to `10T²`

A near collision needs `α_p ≠ 0` (so `ν_p < 2 cutN T`) and `β_{p'} ≠ 0` (so `cutN T < ν_{p'}`);
together with `|log(ν_p/ν_{p'})| ≤ C₀/T` this forces `ν_{p'} ≤ 2 cutN T·e^{C₀/T}`
(`crossW_near_scale`).  So Lemma 7 is only ever needed at scale `≍ cutN T = δ_T T`, and its
side condition `c ≤ α`, which bites a layer cake at `c = Kδ` for
large `K`, is discharged for Proposition 11 by `6C₀δ_T ≤ α` exactly as in Proposition 9 —
no layer cake over the scales up to `10T²` is required.
-/

namespace D4

/-! ## 1. The exact reduction -/

/-- Pointwise form of `IAB2 = IA + IB + 2 IC`. -/
theorem two_re_AB (α T t : ℝ) :
    2 * (AB α T t).re = ‖DP α (cutX T) t‖ ^ 2 - ‖A α T t‖ ^ 2 - ‖B α T t‖ ^ 2 := by
  have h := Complex.normSq_add (A α T t) (B α T t)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have hAB : ‖A α T t + B α T t‖ ^ 2 = ‖DP α (cutX T) t‖ ^ 2 := by rw [A_add_B]
  have h2 : (AB α T t).re = (A α T t * starRingEnd ℂ (B α T t)).re := rfl
  rw [h2]
  linarith [h]

/-- **The cross term is half the difference of three second moments.** -/
theorem IC_eq {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IC α T = (IAB2 α T - IA α T - IB α T) / 2 := by
  have h := IAB2_eq hα T
  linarith

/-! ## 2. `Φ` is antitone, so the amplitudes increase with the cutoff -/

theorem antitone_Phi : Antitone Phi := by
  intro x y hxy
  have h : 2 - y ≤ 2 - x := by linarith
  simpa only [Phi] using Real.smoothTransition.monotone h

/-- `cutX T > 0` for `T > 0`. -/
theorem cutX_pos {T : ℝ} (hT : 0 < T) : 0 < cutX T := by
  unfold cutX; positivity

/-- `cutN T ≤ cutX T` for `T ≥ 3`. -/
theorem cutN_le_cutX {T : ℝ} (hT : 3 ≤ T) : cutN T ≤ cutX T := by
  have h1 : cutN T ≤ T := cutN_le_self hT
  have h2 : T ≤ 10 * T ^ 2 := by nlinarith
  unfold cutX
  linarith

/-- `ampW` is monotone in the cutoff. -/
theorem ampW_mono {α : ℝ} (hα : 0 < α) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y)
    (p : ℕ × ℕ) : ampW α X p ≤ ampW α Y p := by
  have hν := nu_pos hα p
  have hle : nu α p / Y ≤ nu α p / X := div_le_div_of_nonneg_left (le_of_lt hν) hX hXY
  have hPhi : Phi (nu α p / X) ≤ Phi (nu α p / Y) := antitone_Phi hle
  unfold ampW
  exact mul_le_mul_of_nonneg_left hPhi (Real.rpow_nonneg (le_of_lt hν) _)

/-- The `B`-amplitude is nonnegative. -/
theorem beta_nonneg {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 3 ≤ T) (p : ℕ × ℕ) :
    0 ≤ ampW α (cutX T) p - ampW α (cutN T) p := by
  have h := ampW_mono hα (cutN_pos (by linarith : (1:ℝ) < T)) (cutN_le_cutX hT) p
  linarith

/-! ## 2b. `B` as an exponential sum (needed by any `Lemma3`-based route) -/

/-- A pair outside `pairBox α Y` has `ν_p > 2Y`, so its `Φ(ν_p/Y)` vanishes. -/
theorem nu_gt_two_mul_of_not_mem {α : ℝ} (hα : 0 < α) {Y : ℝ} (hY : 0 < Y) {p : ℕ × ℕ}
    (hp : p ∉ pairBox α Y) : 2 * Y < nu α p := by
  have hpos : 0 < nstar α p.1 := nstar_pos hα p.1
  have hαle : α ≤ nstar α p.2 := by unfold nstar; linarith [Nat.cast_nonneg (α := ℝ) p.2]
  simp only [pairBox, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with h1 | h2
  · have h1' : 2 * Y / α < (p.1 : ℝ) := by
      by_contra hc
      have hc' : (p.1 : ℝ) ≤ 2 * Y / α := not_lt.1 hc
      have hle : p.1 ≤ ⌊2 * Y / α⌋₊ := Nat.le_floor hc'
      omega
    have h3 : 2 * Y < nstar α p.1 * α := by
      rw [div_lt_iff₀ hα] at h1'
      have : nstar α p.1 * α = ((p.1 : ℝ) + α) * α := rfl
      rw [this]; nlinarith
    have hν : nu α p = nstar α p.1 * nstar α p.2 := rfl
    rw [hν]
    nlinarith [h3, hαle, hpos, hα]
  · have h2' : 2 * Y / α < (p.2 : ℝ) := by
      by_contra hc
      have hc' : (p.2 : ℝ) ≤ 2 * Y / α := not_lt.1 hc
      have hle : p.2 ≤ ⌊2 * Y / α⌋₊ := Nat.le_floor hc'
      omega
    have h3 : 2 * Y < α * nstar α p.2 := by
      rw [div_lt_iff₀ hα] at h2'
      have : α * nstar α p.2 = α * ((p.2 : ℝ) + α) := rfl
      rw [this]; nlinarith
    have hν : nu α p = nstar α p.1 * nstar α p.2 := rfl
    rw [hν]
    have hnn : 0 < nstar α p.1 := hpos
    have hαle1 : α ≤ nstar α p.1 := by unfold nstar; linarith [Nat.cast_nonneg (α := ℝ) p.1]
    nlinarith [h3, hαle1, hnn, hα]

/-- `ampC` vanishes off `pairBox`. -/
theorem ampC_eq_zero_of_not_mem {α : ℝ} (hα : 0 < α) {Y : ℝ} (hY : 0 < Y) {p : ℕ × ℕ}
    (hp : p ∉ pairBox α Y) : ampC α Y p = 0 := by
  have h : 2 * Y < nu α p := nu_gt_two_mul_of_not_mem hα hY hp
  have h2 : 2 ≤ nu α p / Y := by rw [le_div_iff₀ hY]; linarith
  unfold ampC
  rw [Phi_eq_zero h2, Complex.ofReal_zero, mul_zero]

/-- **`DP` is an exponential sum** for every cutoff: `DP α X t = ∑_p ampC α X p · e^{i λ_p t}`. -/
theorem DP_eq_expSum {α : ℝ} (hα : 0 < α) (X t : ℝ) :
    DP α X t = ∑ p ∈ pairBox α X,
      ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
  rw [DP_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hν := nu_pos hα p
  rw [cpow_factor hν]
  unfold ampC lam
  ring

/-- **`B` is an exponential sum** with complex amplitudes `ampC α (cutX T) − ampC α (cutN T)`. -/
theorem B_eq_expSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 3 ≤ T) (t : ℝ) :
    B α T t = ∑ p ∈ pairBox α (cutX T),
      (ampC α (cutX T) p - ampC α (cutN T) p) *
        Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
  have hNpos : 0 < cutN T := cutN_pos (by linarith : (1:ℝ) < T)
  have hXpos : 0 < cutX T := cutX_pos (by linarith : (0:ℝ) < T)
  have hsub : pairBox α (cutN T) ⊆ pairBox α (cutX T) := pairBox_mono hα (cutN_le_cutX hT)
  have hA := A_eq_expSum hα T t
  have hX := DP_eq_sum α (cutX T) t
  have hN := DP_eq_sum α (cutN T) t
  -- promote the `cutN` sum to `pairBox α (cutX T)`
  have hprom : ∑ p ∈ pairBox α (cutN T),
        (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / cutN T) : ℂ))
      = ∑ p ∈ pairBox α (cutX T),
        (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / cutN T) : ℂ)) := by
    refine Finset.sum_subset hsub ?_
    intro p _ hpN
    have h : 2 * cutN T < nu α p := nu_gt_two_mul_of_not_mem hα hNpos hpN
    have h2 : 2 ≤ nu α p / cutN T := by rw [le_div_iff₀ hNpos]; linarith
    rw [Phi_eq_zero h2, Complex.ofReal_zero, mul_zero]
  -- rewrite both `DP`s as exponential sums on the common index set
  have hXe : DP α (cutX T) t = ∑ p ∈ pairBox α (cutX T),
      ampC α (cutX T) p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
    rw [hX]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hν := nu_pos hα p
    rw [cpow_factor hν]
    unfold ampC lam
    ring
  have hNe : ∑ p ∈ pairBox α (cutX T),
        (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / cutN T) : ℂ))
      = ∑ p ∈ pairBox α (cutX T),
        ampC α (cutN T) p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hν := nu_pos hα p
    rw [cpow_factor hν]
    unfold ampC lam
    ring
  unfold B
  rw [hXe, hN, hprom, hNe]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-! ## 3. The diagonal weight: support and size -/

/-- The diagonal weight `2 α_p β_p` of the cross term. -/
def crossW (α T : ℝ) (p : ℕ × ℕ) : ℝ :=
  2 * ampW α (cutN T) p * (ampW α (cutX T) p - ampW α (cutN T) p)

theorem crossW_eq' {α : ℝ} (hα : 0 < α) (T : ℝ) (p : ℕ × ℕ) :
    crossW α T p = 2 * (nu α p)⁻¹ *
      (Phi (nu α p / cutN T) * (Phi (nu α p / cutX T) - Phi (nu α p / cutN T))) := by
  have hν := nu_pos hα p
  have hsq : (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α p) ^ (-(1 / 2 : ℝ)) = (nu α p)⁻¹ := by
    rw [← Real.rpow_add hν, ← Real.rpow_neg_one]
    norm_num
  unfold crossW ampW
  rw [← hsq]; ring

/-- The diagonal weight vanishes below the band. -/
theorem crossW_zero_of_le {α : ℝ} (_hα : 0 < α) {T : ℝ} (hT : 3 ≤ T) {p : ℕ × ℕ}
    (h : nu α p ≤ cutN T) : crossW α T p = 0 := by
  have hN0 := cutN_pos (by linarith : (1:ℝ) < T)
  have hX := cutN_le_cutX hT
  have h1 : Phi (nu α p / cutN T) = 1 := Phi_eq_one' (by rw [div_le_one hN0]; exact h)
  have h2 : Phi (nu α p / cutX T) = 1 := by
    apply Phi_eq_one'
    rw [div_le_one (cutX_pos (by linarith : (0:ℝ) < T))]
    exact le_trans h hX
  unfold crossW ampW
  rw [h1, h2]
  ring

/-- The diagonal weight vanishes above the band. -/
theorem crossW_zero_of_ge {α : ℝ} {T : ℝ} {p : ℕ × ℕ}
    (hN0 : 0 < cutN T) (h : 2 * cutN T ≤ nu α p) : crossW α T p = 0 := by
  have h2 : 2 ≤ nu α p / cutN T := by rw [le_div_iff₀ hN0]; linarith
  have hone : ampW α (cutN T) p = 0 := by
    unfold ampW
    rw [Phi_eq_zero h2, mul_zero]
  unfold crossW
  rw [hone, mul_zero, zero_mul]

/-- **The diagonal weight is `≤ ν_p⁻¹/2`.** -/
theorem crossW_le {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 3 ≤ T) (p : ℕ × ℕ) :
    crossW α T p ≤ (nu α p)⁻¹ / 2 := by
  have hN0 := cutN_pos (by linarith : (1:ℝ) < T)
  have hν := nu_pos hα p
  have hX := cutN_le_cutX hT
  have hle : nu α p / cutX T ≤ nu α p / cutN T :=
    div_le_div_of_nonneg_left (le_of_lt hν) hN0 hX
  have hanti : Phi (nu α p / cutN T) ≤ Phi (nu α p / cutX T) := antitone_Phi hle
  have ha0 : 0 ≤ Phi (nu α p / cutN T) := Phi_nonneg _
  have ha1 : Phi (nu α p / cutN T) ≤ 1 := Phi_le_one _
  have hb1 : Phi (nu α p / cutX T) ≤ 1 := Phi_le_one _
  have hstep : Phi (nu α p / cutN T) * (Phi (nu α p / cutX T) - Phi (nu α p / cutN T))
      ≤ Phi (nu α p / cutN T) * (1 - Phi (nu α p / cutN T)) := by
    apply mul_le_mul_of_nonneg_left _ ha0
    linarith
  have hstep2 : Phi (nu α p / cutN T) * (1 - Phi (nu α p / cutN T)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Phi (nu α p / cutN T) - 1 / 2), ha0, ha1]
  have hkey : Phi (nu α p / cutN T) * (Phi (nu α p / cutX T) - Phi (nu α p / cutN T))
      ≤ 1 / 4 := le_trans hstep hstep2
  have hinv : 0 < (nu α p)⁻¹ := inv_pos.2 hν
  rw [crossW_eq' hα T p]
  nlinarith [hkey, hinv]

theorem crossW_nonneg {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 3 ≤ T) (p : ℕ × ℕ) :
    0 ≤ crossW α T p := by
  have h := beta_nonneg hα hT p
  have ha : 0 ≤ ampW α (cutN T) p := ampW_nonneg hα _ p
  unfold crossW
  nlinarith

/-! ## 4. The band sum is `O_α(log T)` -/

/-- The sharp band count: `sharpShift α (2N) − sharpShift α N` is the sum of `ν_p⁻¹` over the
band `N < ν_p ≤ 2N`. -/
theorem sharpShift_sub_eq {α : ℝ} (hα : 0 < α) {N : ℝ} (hN : 0 < N) :
    sharpShift α (2 * N) - sharpShift α N
      = ∑ p ∈ pairBox α (2 * N),
          (if N < nu α p ∧ nu α p ≤ 2 * N then 1 / nu α p else 0) := by
  have hN2 : N < 2 * N := by linarith
  have hsub := pairBox_mono hα (le_of_lt hN2)
  have h1 : ∑ p ∈ pairBox α N, (if nu α p ≤ N then 1 / nu α p else 0)
      = ∑ p ∈ pairBox α (2 * N), (if nu α p ≤ N then 1 / nu α p else 0) := by
    refine Finset.sum_subset hsub ?_
    intro p _ hpN
    have hgt : N < nu α p := by
      rcases lt_or_ge N (nu α p) with h | h
      · exact h
      · exact absurd (mem_pairBox_of_nu_le hα h) hpN
    rw [if_neg (by linarith)]
  unfold sharpShift
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : nu α p ≤ 2 * N
  · by_cases hd : nu α p ≤ N
    · rw [if_pos hc, if_pos hd, if_neg (by intro h; linarith [h.1])]; ring
    · rw [if_pos hc, if_neg hd, if_pos ⟨by linarith, hc⟩]; ring
  · rw [if_neg hc, if_neg (by linarith), if_neg (by intro h; exact hc h.2)]; ring

/-- Upper bound for `sharpShift` from `ShiftedDivisorSum`. -/
theorem sharpShift_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      sharpShift α Y ≤ (Real.log Y) ^ 2 / 2 + C * (1 + Real.log Y) := by
  obtain ⟨C, hC, hCs⟩ := shiftedDivisorSum hα hα1
  refine ⟨C, hC, fun Y hY => ?_⟩
  have hYpos : (0:ℝ) < Y := by linarith
  have h1 : sharpShift α Y ≤ ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p :=
    sharp_le_S1 hα hYpos
  have h2 := hCs Y hY
  rw [abs_le] at h2
  linarith [h2.2]

/-- Lower bound for `sharpShift` at `2Y`, via the sandwich at `Y`. -/
theorem sharpShift_ge {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (Real.log Y) ^ 2 / 2 - C * (1 + Real.log Y) ≤ sharpShift α (2 * Y) := by
  obtain ⟨C, hC, hCs⟩ := shiftedDivisorSum hα hα1
  refine ⟨C, hC, fun Y hY => ?_⟩
  have hYpos : (0:ℝ) < Y := by linarith
  have h1 : ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p ≤ sharpShift α (2 * Y) :=
    S1_le_sharp_two hα hYpos
  have h2 := hCs Y hY
  rw [abs_le] at h2
  linarith [h2.1]

/-- **The band sum is `≤ C_α (1 + log N)`.** -/
theorem band_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      ∑ p ∈ pairBox α (2 * N),
          (if N < nu α p ∧ nu α p ≤ 2 * N then 1 / nu α p else 0)
        ≤ C * (1 + Real.log N) := by
  obtain ⟨C1, hC1, h1⟩ := sharpShift_le hα hα1
  obtain ⟨C2, hC2, h2⟩ := sharpShift_ge hα hα1
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2 * C1 + 2 * C2 + 2 + ((Real.log 4) ^ 2 / 2 + C1 * (1 + Real.log 4)),
    by nlinarith [hlog4pos, hlog2, hC1, hC2], fun N hN => ?_⟩
  have hNpos : (0:ℝ) < N := by linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN
  have hone : (0:ℝ) < 1 + Real.log N := by linarith
  rw [← sharpShift_sub_eq hα hNpos]
  rcases le_or_gt 2 N with hN2 | hN2
  · have ha := h1 (2 * N) (by linarith)
    have hbq := h2 (N / 2) (by linarith)
    have hhalf : 2 * (N / 2) = N := by ring
    rw [hhalf] at hbq
    have hlogN : Real.log (2 * N) = Real.log 2 + Real.log N :=
      Real.log_mul (by norm_num) (ne_of_gt hNpos)
    have hlogH : Real.log (N / 2) = Real.log N - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hNpos) (by norm_num : (2:ℝ) ≠ 0)]
    rw [hlogN] at ha
    rw [hlogH] at hbq
    nlinarith [ha, hbq, hlogN0, hlog2, hlog2pos, hC1, hC2, hone,
      mul_nonneg (le_of_lt hC1) hlogN0, mul_nonneg (le_of_lt hC2) hlogN0]
  · have ha := h1 (2 * N) (by linarith)
    have hlogN : Real.log (2 * N) = Real.log 2 + Real.log N :=
      Real.log_mul (by norm_num) (ne_of_gt hNpos)
    have hlog4 : Real.log (2 * N) ≤ Real.log 4 := by
      apply Real.log_le_log (by linarith); linarith
    have hshift : sharpShift α (2 * N) - sharpShift α N ≤ sharpShift α (2 * N) := by
      have hnn : 0 ≤ sharpShift α N := by
        unfold sharpShift
        refine Finset.sum_nonneg fun p _ => ?_
        by_cases h : nu α p ≤ N
        · rw [if_pos h]
          have hν := nu_pos hα p
          positivity
        · rw [if_neg h]
      linarith
    have hbdd : sharpShift α (2 * N) ≤ (Real.log 4) ^ 2 / 2 + C1 * (1 + Real.log 4) := by
      have h2' := ha
      rw [hlogN] at h2'
      have h4 : (Real.log (2 * N)) ^ 2 ≤ (Real.log 4) ^ 2 := by
        nlinarith [hlog4, Real.log_pos (by norm_num : (1:ℝ) < 2), hlogN0]
      have h5 : 1 + (Real.log 2 + Real.log N) ≤ 1 + Real.log 4 := by linarith
      nlinarith [h2', h4, h5, hC1]
    have hK : (0:ℝ) ≤ (Real.log 4) ^ 2 / 2 + C1 * (1 + Real.log 4) := by
      nlinarith [hlog4pos, hC1]
    have hle1 : (Real.log 4) ^ 2 / 2 + C1 * (1 + Real.log 4)
        ≤ (Real.log 4) ^ 2 / 2 + C1 * (1 + Real.log 4)
          + (2 * C1 + 2 * C2 + 2) := by nlinarith [hC1, hC2]
    have hle2 : (Real.log 4) ^ 2 / 2 + C1 * (1 + Real.log 4)
        ≤ ((Real.log 4) ^ 2 / 2 + C1 * (1 + Real.log 4)) * (1 + Real.log N) := by
      nlinarith [hK, hone, mul_nonneg hK (le_of_lt hone)]
    nlinarith [hshift, hbdd, hle1, hle2, hK, hone]

/-! ## 3b. The amplitude norm `∑ γ_p² ≪ (log Y)²` (the `S₊+S₋` bound of the polarization) -/

/-- `∑_p ampW α Y p² ≤ C_α (1 + log Y)²`.  This is the `S₊ + S₋` estimate of the polarization
form `(1/T)IC = (1/4)[Q(γ₊) − Q(γ₋)]`: `S₊+S₋ = 2(S_α+S_β) ≤ 4∑_p ampW α (cutX T) p²`. -/
theorem sum_ampW_sq_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ p ∈ pairBox α Y, (ampW α Y p) ^ 2 ≤ C * (1 + Real.log Y) ^ 2 := by
  obtain ⟨C1, hC1, h1⟩ := sharpShift_le hα hα1
  refine ⟨2 * C1 + 2, by linarith, fun Y hY => ?_⟩
  have hYpos : (0:ℝ) < Y := by linarith
  have hstep : ∑ p ∈ pairBox α Y, (ampW α Y p) ^ 2
      = ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hν := nu_pos hα p
    have hsq : (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α p) ^ (-(1 / 2 : ℝ)) = (nu α p)⁻¹ := by
      rw [← Real.rpow_add hν, ← Real.rpow_neg_one]
      norm_num
    unfold ampW
    rw [mul_pow]
    have h2 : (nu α p ^ (-(1 / 2 : ℝ))) ^ 2 = (nu α p)⁻¹ := by rw [pow_two, hsq]
    rw [h2]; ring
  rw [hstep]
  have h2 : ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p ≤ sharpShift α (2 * Y) :=
    S1_le_sharp_two hα hYpos
  have h3 : sharpShift α (2 * Y) ≤ (Real.log (2 * Y)) ^ 2 / 2 + C1 * (1 + Real.log (2 * Y)) :=
    h1 (2 * Y) (by linarith)
  have hlog2Y : Real.log (2 * Y) = Real.log 2 + Real.log Y :=
    Real.log_mul (by norm_num) (ne_of_gt hYpos)
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  rw [hlog2Y] at h3
  have hsq1 : (1 + Real.log Y) ^ 2 = 1 + 2 * Real.log Y + (Real.log Y) ^ 2 := by ring
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : Real.log 2 + Real.log Y ≤ 1 + Real.log Y := by linarith
  have hA2 : (0:ℝ) ≤ Real.log 2 + Real.log Y := by linarith
  have hA : (Real.log 2 + Real.log Y) ^ 2 / 2 ≤ (1 + Real.log Y) ^ 2 := by
    have hsq : (Real.log 2 + Real.log Y) ^ 2 ≤ (1 + Real.log Y) ^ 2 := by
      nlinarith [hA1, hA2, hlog0]
    linarith [sq_nonneg (Real.log 2 + Real.log Y)]
  have hB : 1 + (Real.log 2 + Real.log Y) ≤ 2 * (1 + Real.log Y) ^ 2 := by
    nlinarith [hlog0, hl2, sq_nonneg (Real.log Y), sq_nonneg (1 + Real.log Y)]
  have hC : C1 * (1 + (Real.log 2 + Real.log Y)) ≤ C1 * (2 * (1 + Real.log Y) ^ 2) :=
    mul_le_mul_of_nonneg_left hB (le_of_lt hC1)
  nlinarith [h2, h3, hA, hB, hC, hC1, hlog0]

/-- **The diagonal of the cross term is `O_α(1 + log T)`.** -/
theorem cross_diag_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 3 ≤ T) :
    ∃ C : ℝ, 0 < C ∧
      ∑ p ∈ pairBox α (cutX T), crossW α T p ≤ C * (1 + Real.log T) := by
  have hT1 : 1 ≤ T := by linarith
  have hN0 : 0 < cutN T := cutN_pos (by linarith : (1:ℝ) < T)
  have hN1 : 1 ≤ cutN T := one_le_cutN hT
  obtain ⟨C, hC, hb⟩ := band_le hα hα1
  have hX : cutN T ≤ cutX T := cutN_le_cutX hT
  refine ⟨C + 1, by linarith, ?_⟩
  -- termwise: the weight is supported on the band `cutN T < ν_p < 2 cutN T`
  have hsupp : ∀ p ∈ pairBox α (cutX T), crossW α T p
      ≤ (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0) / 2 := by
    intro p _
    by_cases h : cutN T < nu α p ∧ nu α p ≤ 2 * cutN T
    · rw [if_pos h]
      have hle := crossW_le hα hT p
      rw [one_div]
      linarith
    · rw [if_neg h, zero_div]
      have hz : crossW α T p = 0 := by
        rcases lt_or_ge (nu α p) (cutN T) with h1 | h1
        · exact crossW_zero_of_le hα hT (le_of_lt h1)
        · rcases lt_or_ge (nu α p) (2 * cutN T) with h2 | h2
          · have hle : nu α p ≤ cutN T := by
              by_contra hc
              exact h ⟨not_le.1 hc, le_of_lt h2⟩
            exact crossW_zero_of_le hα hT hle
          · exact crossW_zero_of_ge hN0 h2
      rw [hz]
  have hstep1 : ∑ p ∈ pairBox α (cutX T), crossW α T p
      ≤ (1 / 2) * ∑ p ∈ pairBox α (cutX T),
          (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0) := by
    calc ∑ p ∈ pairBox α (cutX T), crossW α T p
        ≤ ∑ p ∈ pairBox α (cutX T),
            (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0) / 2 :=
          Finset.sum_le_sum hsupp
      _ = (1 / 2) * ∑ p ∈ pairBox α (cutX T),
            (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0) := by
          rw [Finset.mul_sum]; simp [div_eq_mul_inv, mul_comm]
  -- the band lies in `pairBox α (2 cutN T)`
  have hreduce : ∑ p ∈ pairBox α (2 * cutN T),
        (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0)
      = ∑ p ∈ pairBox α (cutX T),
        (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0) := by
    have h2X : 2 * cutN T ≤ cutX T := by
      have h1 : cutN T ≤ T := cutN_le_self hT
      have h2 : T ≤ 5 * T ^ 2 := by nlinarith
      unfold cutX; linarith
    refine Finset.sum_subset (pairBox_mono hα h2X) ?_
    intro p _ hp2
    have hgt : 2 * cutN T < nu α p := by
      by_contra hc
      exact hp2 (mem_pairBox_of_nu_le hα (not_lt.1 hc))
    rw [if_neg (by intro h; linarith [h.2, hgt])]
  refine le_trans hstep1 ?_
  rw [← hreduce]
  have hb2 : ∑ p ∈ pairBox α (2 * cutN T),
      (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0)
        ≤ C * (1 + Real.log (cutN T)) := hb (cutN T) hN1
  have hlog : Real.log (cutN T) ≤ Real.log T := Real.log_le_log hN0 (cutN_le_self hT)
  have hnn : 0 ≤ (1 : ℝ) + Real.log T := by
    have : 0 ≤ Real.log T := Real.log_nonneg hT1
    linarith
  have hstep2 : (1 / 2) * ∑ p ∈ pairBox α (2 * cutN T),
      (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0)
      ≤ (C + 1) * (1 + Real.log T) := by
    have h1 : (1 / 2 : ℝ) * ∑ p ∈ pairBox α (2 * cutN T),
        (if cutN T < nu α p ∧ nu α p ≤ 2 * cutN T then 1 / nu α p else 0)
        ≤ (1 / 2) * (C * (1 + Real.log (cutN T))) :=
      mul_le_mul_of_nonneg_left hb2 (by norm_num)
    have h2 : (1 / 2 : ℝ) * (C * (1 + Real.log (cutN T)))
        ≤ (1 / 2) * (C * (1 + Real.log T)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC)
    have h3 : (1 / 2 : ℝ) * (C * (1 + Real.log T)) ≤ (C + 1) * (1 + Real.log T) := by
      nlinarith [hnn, hC]
    linarith [h1, h2, h3]
  exact hstep2

/-- **Near collisions of the cross term live at scale `δT`.**  If `α_p ≠ 0`, `β_{p'} ≠ 0` and
`|log(ν_p/ν_{p'})| ≤ C₀/T`, then `ν_{p'} ≤ 2 cutN T · e^{C₀/T}`. -/
theorem crossW_near_scale {α : ℝ} (hα : 0 < α) {T C₀ : ℝ} (hT : 3 ≤ T) {p p' : ℕ × ℕ}
    (hp : ampW α (cutN T) p ≠ 0)
    (hp' : ampW α (cutX T) p' - ampW α (cutN T) p' ≠ 0)
    (hnear : |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T) :
    nu α p' ≤ 2 * cutN T * Real.exp (C₀ / T) := by
  have hN0 : 0 < cutN T := cutN_pos (by linarith : (1:ℝ) < T)
  have hT1 : 1 ≤ T := by linarith
  have hν := nu_pos hα p
  have h1 : nu α p < 2 * cutN T := by
    by_contra hc
    exact hp (by
      unfold ampW
      have h2 : 2 ≤ nu α p / cutN T := by rw [le_div_iff₀ hN0]; linarith
      rw [Phi_eq_zero h2, mul_zero])
  have h2 : cutN T < nu α p' := by
    by_contra hc
    apply hp'
    have h3 : nu α p' ≤ cutN T := not_lt.1 hc
    have e1 : Phi (nu α p' / cutN T) = 1 := Phi_eq_one' (by rw [div_le_one hN0]; exact h3)
    have e2 : Phi (nu α p' / cutX T) = 1 := by
      apply Phi_eq_one'
      rw [div_le_one (cutX_pos (by linarith : (0:ℝ) < T))]
      exact le_trans h3 (cutN_le_cutX hT)
    unfold ampW
    rw [e1, e2]; ring
  have hν' := nu_pos hα p'
  have hlog : Real.log (nu α p') - Real.log (nu α p) ≤ C₀ / T := by
    have h := abs_le.1 hnear
    linarith [h.2]
  have hexp : Real.log (nu α p' / nu α p) ≤ C₀ / T := by
    rw [Real.log_div (ne_of_gt hν') (ne_of_gt hν)]; linarith
  have h5 : nu α p' / nu α p ≤ Real.exp (C₀ / T) := by
    calc nu α p' / nu α p = Real.exp (Real.log (nu α p' / nu α p)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (C₀ / T) := Real.exp_le_exp.2 hexp
  have h6 : (0:ℝ) < Real.exp (C₀ / T) := Real.exp_pos _
  have heq : nu α p' = (nu α p' / nu α p) * nu α p := by field_simp
  have hfin : (nu α p' / nu α p) * nu α p ≤ Real.exp (C₀ / T) * (2 * cutN T) :=
    mul_le_mul h5 (le_of_lt h1) (le_of_lt hν) (le_of_lt h6)
  rw [heq]
  nlinarith [hfin]

/-! ## 4b. The polarization form: `IC` as a difference of two single-polynomial mean squares -/

/-- `∫_T^{2T} ‖A − B‖²`. -/
def IABm (α T : ℝ) : ℝ := ∫ t in T..(2 * T), ‖A α T t - B α T t‖ ^ 2

/-- **`IC` is a quarter of a difference of two mean squares.**  This is the form in which
`Lemma3` (a *single*-polynomial mean value) applies to Proposition 11: with
`γ₊ = ampW α (cutX T) = α + β` and `γ₋ = 2 ampW α (cutN T) − ampW α (cutX T) = α − β`, one has
`(1/T) IC = (1/4)[Q(γ₊) − Q(γ₋)]` where `Q(γ) = (1/T)∫_T^{2T} ‖∑_p γ_p e^{iλ_p t}‖²`; and the
difference of the *diagonal* terms is `S₊ − S₋ = 4∑_p α_p β_p = 2∑_p crossW α T p`, which is
`O_α(1 + log T)` by `cross_diag_le`. -/
theorem IC_eq_polarization {α : ℝ} (hα : 0 < α) (T : ℝ) :
    IC α T = (IAB2 α T - IABm α T) / 4 := by
  have hpt : ∀ t : ℝ, ‖A α T t - B α T t‖ ^ 2
      = ‖A α T t‖ ^ 2 + ‖B α T t‖ ^ 2 - 2 * (AB α T t).re := by
    intro t
    have h := Complex.normSq_sub (A α T t) (B α T t)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    have h2 : (AB α T t).re = (A α T t * starRingEnd ℂ (B α T t)).re := rfl
    rw [h2]
    exact h
  have h1 : IntervalIntegrable (fun t : ℝ => ‖A α T t‖ ^ 2) volume T (2 * T) :=
    ((continuous_A hα T).norm.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => ‖B α T t‖ ^ 2) volume T (2 * T) :=
    ((continuous_B hα T).norm.pow 2).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ => 2 * (AB α T t).re) volume T (2 * T) :=
    (continuous_const.mul (Complex.continuous_re.comp (continuous_AB hα T))).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun t : ℝ => ‖A α T t - B α T t‖ ^ 2) volume T (2 * T) :=
    (((continuous_A hα T).sub (continuous_B hα T)).norm.pow 2).intervalIntegrable _ _
  have e1 : IAB2 α T = IA α T + IB α T + 2 * IC α T := IAB2_eq hα T
  have e2 : IABm α T = IA α T + IB α T - 2 * IC α T := by
    simp only [IABm, IA, IB, IC, hpt]
    rw [intervalIntegral.integral_sub (h1.add h2) h3, integral_add h1 h2,
      intervalIntegral.integral_const_mul]
  linarith

/-- The per-pair polarization identity: `(α+β)² − (α−β)² = 4αβ = 2·crossW`. -/
theorem polarization_amp (α T : ℝ) (p : ℕ × ℕ) :
    (ampW α (cutX T) p) ^ 2 - (2 * ampW α (cutN T) p - ampW α (cutX T) p) ^ 2
      = 2 * crossW α T p := by
  unfold crossW; ring

/-- Summed form: the diagonal of the polarization equals `2∑ crossW`, hence `O_α(1 + log T)`. -/
theorem polarization_sum {α : ℝ} (_hα : 0 < α) (_hα1 : α < 1) {T : ℝ} (_hT : 3 ≤ T) :
    ∑ p ∈ pairBox α (cutX T),
        ((ampW α (cutX T) p) ^ 2 - (2 * ampW α (cutN T) p - ampW α (cutX T) p) ^ 2)
      = 2 * ∑ p ∈ pairBox α (cutX T), crossW α T p := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => polarization_amp α T p


end D4

/-! ## 5. Axiom audit -/

#print axioms D4.two_re_AB
#print axioms D4.IC_eq
#print axioms D4.beta_nonneg
#print axioms D4.crossW_eq'
#print axioms D4.crossW_zero_of_le
#print axioms D4.crossW_zero_of_ge
#print axioms D4.crossW_le
#print axioms D4.crossW_nonneg
#print axioms D4.sharpShift_sub_eq
#print axioms D4.sharpShift_le
#print axioms D4.sharpShift_ge
#print axioms D4.band_le
#print axioms D4.cross_diag_le
#print axioms D4.crossW_near_scale
#print axioms D4.IC_eq_polarization
#print axioms D4.polarization_amp
#print axioms D4.polarization_sum
#print axioms D4.sum_ampW_sq_le
#print axioms D4.B_eq_expSum
#print axioms D4.nu_gt_two_mul_of_not_mem
#print axioms D4.ampC_eq_zero_of_not_mem
#print axioms D4.DP_eq_expSum
