import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 11: components

`Prop11 α` is `|(1/T)∫_T^{2T} Re(A·conj B)| = o((log T)²)` with `A = DP(cutN)`,
`B = DP(cutX) − DP(cutN)`.

Decomposition used here (no `σ` bump, no Lemma 3): `A` and `B` are sums over the *same* shifted
lattice `ν(p) = (p.1+α)(p.2+α)`, so

* `AB = ∑_{p,q} amp_p conj(b_q) e^{i(lam p − lam q)t}` — a double exponential sum (`AB_eq_expSum`);
* `|∫_T^{2T} e^{iθt}| ≤ min(T, 2/|θ|)`, hence `(1/T)|IC|` is bounded by a weighted near-collision
  sum;
* splitting at `|θ| ≤ c` leaves a near-collision sum, which Lemma 7 controls on the same lattice,
  plus a Cauchy–Schwarz far term.
-/

namespace D4

/-! ## 1. `DP` as an exponential sum, at an arbitrary cutoff -/

lemma DP_eq_expSum' {α : ℝ} (hα : 0 < α) (X t : ℝ) :
    DP α X t = ∑ p ∈ pairBox α X, ampC α X p *
      Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
  rw [DP_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cpow_factor (nu_pos hα p)]
  unfold ampC lam
  ring

/-- Outside `pairBox α X` the shifted product is at least `2X`. -/
lemma nu_ge_of_not_mem {α X : ℝ} (hα : 0 < α) (hX : 0 < X) {q : ℕ × ℕ}
    (hq : q ∉ pairBox α X) : 2 * X ≤ nu α q := by
  have hq' : ¬ (q.1 ≤ ⌊2 * X / α⌋₊ ∧ q.2 ≤ ⌊2 * X / α⌋₊) := by
    intro h; exact hq (mem_pairBox.mpr h)
  have hlt' : ∀ m : ℕ, ⌊2 * X / α⌋₊ < m → 2 * X < (m : ℝ) * α := by
    intro m hm
    have h1 : 2 * X / α < (⌊2 * X / α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((⌊2 * X / α⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      have : ⌊2 * X / α⌋₊ + 1 ≤ m := hm
      exact_mod_cast this
    rw [div_lt_iff₀ hα] at h1
    nlinarith
  have key : ∀ m n : ℕ, ⌊2 * X / α⌋₊ < m → 2 * X ≤ nstar α m * nstar α n := by
    intro m n hm
    have h1 : 2 * X < (m : ℝ) * α := hlt' m hm
    have hb : α ≤ nstar α n := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      unfold nstar; linarith
    have hp : 0 < nstar α m := nstar_pos hα m
    have h2 : (m : ℝ) * α ≤ nstar α m * nstar α n := by
      calc (m : ℝ) * α ≤ nstar α m * α := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hα); unfold nstar; linarith
        _ ≤ nstar α m * nstar α n := mul_le_mul_of_nonneg_left hb (le_of_lt hp)
    linarith
  rcases Nat.lt_or_ge (⌊2 * X / α⌋₊) q.1 with h | h
  · exact key q.1 q.2 h
  · have h2 : ⌊2 * X / α⌋₊ < q.2 := by omega
    have h3 := key q.2 q.1 h2
    simp only [nu]
    rw [mul_comm (nstar α q.1) (nstar α q.2)]
    exact h3

lemma ampC_eq_zero {α X : ℝ} (hα : 0 < α) (hX : 0 < X) {q : ℕ × ℕ}
    (h : 2 * X ≤ nu α q) : ampC α X q = 0 := by
  have h2 : ‖ampC α X q‖ = 0 := by
    rw [norm_ampC X q (nu_pos hα q)]; exact ampW_eq_zero hX q h
  exact norm_eq_zero.mp h2

/-- `DP α X ·` written as a sum over the *larger* box of pairs `pairBox α Y`, `Y ≥ X`. -/
lemma DP_eq_expSum_of_le {α X Y : ℝ} (hα : 0 < α) (hX : 0 < X) (hXY : X ≤ Y) (t : ℝ) :
    DP α X t = ∑ q ∈ pairBox α Y, ampC α X q *
      Complex.exp (Complex.I * ((lam α q : ℝ) : ℂ) * (t : ℂ)) := by
  rw [DP_eq_expSum' hα]
  refine Finset.sum_subset (pairBox_mono hα hXY) (fun q hqY hqX => ?_)
  have hge := nu_ge_of_not_mem hα hX hqX
  rw [ampC_eq_zero hα hX hge, zero_mul]

/-! ## 2. `B` and `AB` as exponential sums -/

lemma B_eq_expSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T)
    (t : ℝ) :
    B α T t = ∑ q ∈ pairBox α (cutX T), (ampC α (cutX T) q - ampC α (cutN T) q) *
      Complex.exp (Complex.I * ((lam α q : ℝ) : ℂ) * (t : ℂ)) := by
  unfold B
  rw [DP_eq_expSum' hα (X := cutX T), DP_eq_expSum_of_le hα hN hNX t]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma conj_exp_I {θ t : ℝ} :
    (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ)))
      = Complex.exp (-(Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- **`AB` is a double exponential sum**, with frequency `lam p − lam q = log(ν_q/ν_p)`. -/
lemma AB_eq_expSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T)
    (t : ℝ) :
    AB α T t = ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
      (ampC α (cutN T) p * (starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q)) *
        Complex.exp (Complex.I * (((lam α p - lam α q) : ℝ) : ℂ) * (t : ℂ)) := by
  unfold AB
  rw [A_eq_expSum hα, B_eq_expSum hα hN hNX]
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have h1 : (starRingEnd ℂ) ((ampC α (cutX T) q - ampC α (cutN T) q) *
      Complex.exp (Complex.I * ((lam α q : ℝ) : ℂ) * (t : ℂ)))
      = (starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q) *
        Complex.exp (-(Complex.I * ((lam α q : ℝ) : ℂ) * (t : ℂ))) := by
    rw [map_mul, conj_exp_I]
  rw [h1]
  have h2 : Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) *
      Complex.exp (-(Complex.I * ((lam α q : ℝ) : ℂ) * (t : ℂ)))
      = Complex.exp (Complex.I * (((lam α p - lam α q) : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc ampC α (cutN T) p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) *
        ((starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q) *
          Complex.exp (-(Complex.I * ((lam α q : ℝ) : ℂ) * (t : ℂ))))
      = (ampC α (cutN T) p * (starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q)) *
        (Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-(Complex.I * ((lam α q : ℝ) : ℂ) * (t : ℂ)))) := by ring
    _ = (ampC α (cutN T) p * (starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q)) *
        Complex.exp (Complex.I * (((lam α p - lam α q) : ℝ) : ℂ) * (t : ℂ)) := by rw [h2]

/-! ## 3. The elementary integral bound `|∫_T^{2T} e^{iθt}| ≤ min(T, 2/|θ|)` -/

lemma hasDerivAt_exp_I_mul (θ : ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (u : ℂ)))
      (Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (s : ℂ)) * (Complex.I * ((θ : ℝ) : ℂ))) s := by
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := (hasDerivAt_id (s : ℂ)).comp_ofReal
  have hlin : HasDerivAt (fun u : ℝ => Complex.I * ((θ : ℝ) : ℂ) * (u : ℂ))
      (Complex.I * ((θ : ℝ) : ℂ)) s := by
    have h := hid.const_mul (Complex.I * ((θ : ℝ) : ℂ))
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have h3 := (Complex.hasDerivAt_exp (Complex.I * ((θ : ℝ) : ℂ) * (s : ℂ))).comp s hlin
  simpa [mul_assoc] using h3

lemma integral_exp_I_mul (θ T : ℝ) (hθ : θ ≠ 0) :
    ∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))
      = (Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (T : ℂ))) / (Complex.I * ((θ : ℝ) : ℂ)) := by
  have hI : Complex.I * ((θ : ℝ) : ℂ) ≠ 0 := by
    simp [hθ]
  set F : ℝ → ℂ := fun u => Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (u : ℂ)) /
    (Complex.I * ((θ : ℝ) : ℂ)) with hFdef
  have hderiv : ∀ x ∈ Set.uIcc T (2 * T), HasDerivAt F
      (Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ))) x := by
    intro x _
    have h := (hasDerivAt_exp_I_mul θ x).div_const (Complex.I * ((θ : ℝ) : ℂ))
    have h4 : Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ)) * (Complex.I * ((θ : ℝ) : ℂ)) /
        (Complex.I * ((θ : ℝ) : ℂ)) = Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ)) := by
      rw [mul_div_assoc, div_self hI, mul_one]
    rw [h4] at h
    exact h
  have hcont : IntervalIntegrable
      (fun x : ℝ => Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ))) volume T (2 * T) := by
    have hc : Continuous fun x : ℝ => Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ)) := by
      fun_prop
    exact hc.intervalIntegrable _ _
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  rw [this]
  simp only [hFdef]
  rw [sub_div]

lemma norm_integral_exp_I_mul_le_div {θ T : ℝ} (hθ : θ ≠ 0) :
    ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖ ≤ 2 / |θ| := by
  rw [integral_exp_I_mul θ T hθ, norm_div]
  have h1 : ∀ x : ℝ, ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ))‖ = 1 := by
    intro x
    have h2 : Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ) = ((θ * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, Complex.norm_exp_ofReal_mul_I]
  have h3 : ‖Complex.I * ((θ : ℝ) : ℂ)‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [h3]
  have hnum : ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((T : ℝ) : ℂ))‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((T : ℝ) : ℂ))‖
        ≤ ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ))‖ +
          ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((T : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, h1]; norm_num
  exact div_le_div_of_nonneg_right hnum (abs_nonneg _)


/-! ## 5. The amplitude of the coefficients of `B` -/

/-- The modulus of the coefficient of `B = DP(cutX) − DP(cutN)` at the pair `q`:
`ν^{-1/2}‖Φ(ν/cutX) − Φ(ν/cutN)‖`.  It vanishes for `ν_q ≤ cutN`, which is what kills the exact
collisions in the cross term. -/
noncomputable def bW (α T : ℝ) (q : ℕ × ℕ) : ℝ :=
  (nu α q) ^ (-(1 / 2 : ℝ)) * |Phi (nu α q / cutX T) - Phi (nu α q / cutN T)|

lemma ampC_sub_eq {α T : ℝ} (q : ℕ × ℕ) :
    ampC α (cutX T) q - ampC α (cutN T) q
      = (((nu α q : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ)) *
        ((Phi (nu α q / cutX T) - Phi (nu α q / cutN T) : ℝ) : ℂ) := by
  unfold ampC
  push_cast
  ring

lemma norm_bAmpC {α T : ℝ} {q : ℕ × ℕ} (hν : 0 < nu α q) :
    ‖ampC α (cutX T) q - ampC α (cutN T) q‖ = bW α T q := by
  rw [ampC_sub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hν]
  unfold bW
  norm_num

lemma bW_nonneg {α T : ℝ} (hα : 0 < α) (q : ℕ × ℕ) : 0 ≤ bW α T q := by
  unfold bW
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _) (abs_nonneg _)

lemma bW_le_rpow {α T : ℝ} (hα : 0 < α) (q : ℕ × ℕ) :
    bW α T q ≤ (nu α q) ^ (-(1 / 2 : ℝ)) := by
  have hA0 := Phi_nonneg (nu α q / cutX T)
  have hA1 := Phi_le_one (nu α q / cutX T)
  have hB0 := Phi_nonneg (nu α q / cutN T)
  have hB1 := Phi_le_one (nu α q / cutN T)
  have h1 : |Phi (nu α q / cutX T) - Phi (nu α q / cutN T)| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  calc (nu α q) ^ (-(1 / 2 : ℝ)) * |Phi (nu α q / cutX T) - Phi (nu α q / cutN T)|
      ≤ (nu α q) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
    _ = (nu α q) ^ (-(1 / 2 : ℝ)) := mul_one _

/-- **`bW` vanishes below the short cutoff.**  This is the mechanism that kills exact collisions
`ν_p = ν_q` in the cross term: `B`'s coefficient at `ν` is `ν^{-1/2}(Φ(ν/cutX) − Φ(ν/cutN))`, and
both `Φ`'s equal `1` for `ν ≤ cutN`. -/
lemma bW_eq_zero {α T : ℝ} {q : ℕ × ℕ} (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T)
    (h : nu α q ≤ cutN T) : bW α T q = 0 := by
  have h1 : Phi (nu α q / cutN T) = 1 := by
    apply Phi_eq_one'
    rw [div_le_one hN]; exact h
  have h2 : Phi (nu α q / cutX T) = 1 := by
    apply Phi_eq_one'
    rw [div_le_one (lt_of_lt_of_le hN hNX)]
    exact le_trans h hNX
  unfold bW
  rw [h2, h1, sub_self, abs_zero, mul_zero]

/-! ## 3b. Band lemmas for the near-collision layer cake -/

/-- **A log-neighbourhood is a multiplicative neighbourhood of width `4`.**  This is step 1 of the
near-collision layer cake: `|log(ν_q/ν_p)| ≤ c ≤ 1` forces `ν_q/ν_p ∈ [1/4, 4]`. -/
lemma ratio_le_four {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : c ≤ 1)
    (h : |Real.log (y / x)| ≤ c) : y / x ≤ 4 ∧ 1 / 4 ≤ y / x := by
  have hz : 0 < y / x := div_pos hy hx
  have h1 : Real.log (y / x) ≤ 1 := by have := (abs_le.mp h).2; linarith
  have h2 : -1 ≤ Real.log (y / x) := by have := (abs_le.mp h).1; linarith
  constructor
  · have h3 : y / x ≤ Real.exp 1 := (Real.log_le_iff_le_exp hz).mp h1
    have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    linarith
  · have h3 : Real.exp (-1) ≤ y / x := (Real.le_log_iff_exp_le hz).mp h2
    have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h6 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have h5 : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
      have hpe : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt he)
      have hip : (0 : ℝ) < (Real.exp 1)⁻¹ := inv_pos.mpr he
      nlinarith
    rw [h6] at h3
    linarith

/-- On the level-`k` window, `ampW α X p ≤ 2^{-k/2}`. -/
lemma ampW_le_two_pow {α X : ℝ} (hα : 0 < α) {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ dyadWin α X k) : ampW α X p ≤ ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) :=
  ampW_le_rpow_of_le hα (by positivity) p (dyadWin_nu_ge hα hp)

/-- `4^{-1/2} = 1/2`. -/
lemma four_rpow_neg_half : ((4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
  have hprod : ((4 : ℝ)) ^ (-(1 / 2 : ℝ)) * ((4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [← Real.rpow_add (by norm_num),
      show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_one]
    norm_num
  have hpos : (0 : ℝ) < ((4 : ℝ)) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

/-- **`bW` is `≍ 2^{-k/2}` on the band around the level-`k` window**: if `ν_p ≤ 4ν_q` and
`p ∈ dyadWin α (cutN T) k`, then `bW α T q ≤ 2·2^{-k/2}`.  (The other half of step 3 of the near
-collision layer cake.) -/
lemma bW_le_two_pow {α T : ℝ} (hα : 0 < α) {k : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ dyadWin α (cutN T) k) (hband : nu α p ≤ 4 * nu α q) :
    bW α T q ≤ 2 * ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := by
  have hq : 0 < nu α q := nu_pos hα q
  have h1 : bW α T q ≤ (nu α q) ^ (-(1 / 2 : ℝ)) := bW_le_rpow hα q
  have h2 : (2 : ℝ) ^ k / 4 ≤ nu α q := by
    have h3 := dyadWin_nu_ge hα hp
    linarith
  have hK : (0 : ℝ) < (2 : ℝ) ^ k / 4 := by positivity
  have h3 : (nu α q) ^ (-(1 / 2 : ℝ)) ≤ ((2 : ℝ) ^ k / 4) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hK h2 (by norm_num)
  have h4 : ((2 : ℝ) ^ k / 4) ^ (-(1 / 2 : ℝ)) = 2 * ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by norm_num), four_rpow_neg_half]
    field_simp
  linarith

/-! ## 4. `(1/T)|IC|` bounded by the weighted collision sum -/

/-- The weight `4/(1+T|θ|)`, which dominates `(1/T)‖∫_T^{2T}e^{iθt}‖` uniformly, including `θ = 0`. -/
lemma div_norm_integral_exp_I_mul_le {θ T : ℝ} (hT : 0 < T) :
    (1 / T) * ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
      ≤ 4 / (1 + T * |θ|) := by
  have hT0 : (0 : ℝ) < T := hT
  have hle : T ≤ 2 * T := by linarith
  rcases eq_or_ne θ 0 with h0 | hθ
  · subst h0
    have hzero : ∫ t in T..(2 * T), Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ))
        = ((2 * T - T : ℝ) : ℂ) := by
      simp
    rw [hzero]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 2 * T - T),
      abs_zero, mul_zero, add_zero]
    have h1 : (1 / T) * (2 * T - T) = 1 := by field_simp; norm_num
    rw [h1]; norm_num
  · have hb2 : (1 / T) * ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
        ≤ 2 / (T * |θ|) := by
      have h := norm_integral_exp_I_mul_le_div (T := T) hθ
      calc (1 / T) * ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
          ≤ (1 / T) * (2 / |θ|) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = 2 / (T * |θ|) := by field_simp
    have hb1 : (1 / T) * ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
        ≤ 1 := by
      have hnorm : ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
          ≤ 2 * T - T := by
        have hc : Continuous fun t : ℝ => Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ)) := by
          fun_prop
        calc ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
            ≤ ∫ t in T..(2 * T), ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖ :=
              intervalIntegral.norm_integral_le_integral_norm hle
          _ = ∫ t in T..(2 * T), (1 : ℝ) := by
              refine intervalIntegral.integral_congr fun t _ => ?_
              have h2 : Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ) = ((θ * t : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [h2, Complex.norm_exp_ofReal_mul_I]
          _ = 2 * T - T := by simp
      have h2 : (1 / T) * ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
          ≤ (1 / T) * (2 * T - T) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      have h3 : (1 / T) * (2 * T - T) = 1 := by field_simp; norm_num
      linarith [h2, h3 ▸ h2]
    rcases le_or_gt (T * |θ|) 1 with hsmall | hbig
    · have h1 : (1 : ℝ) ≤ 4 / (1 + T * |θ|) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    · have h2 : 2 / (T * |θ|) ≤ 4 / (1 + T * |θ|) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [hbig, abs_nonneg θ]
      linarith

/-- **(1/T)|IC| ≤ weighted double collision sum.** -/
theorem norm_IC_le_weighted {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 < T)
    (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T) :
    |(1 / T) * IC α T| ≤ ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
      ampW α (cutN T) p * bW α T q *
        (4 / (1 + T * |lam α p - lam α q|)) := by
  have hTle : T ≤ 2 * T := by linarith
  set F : ℕ × ℕ → ℕ × ℕ → ℝ → ℂ := fun p q t =>
    (ampC α (cutN T) p * (starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q)) *
      Complex.exp (Complex.I * (((lam α p - lam α q) : ℝ) : ℂ) * (t : ℂ)) with hF
  have hcontF : ∀ p q : ℕ × ℕ, Continuous fun t : ℝ => F p q t := by
    intro p q; rw [hF]; fun_prop
  have hABcont : Continuous fun t : ℝ => AB α T t := continuous_AB hα T
  have hstep1 : IC α T = (∫ t in T..(2 * T), AB α T t).re := by
    unfold IC
    rw [intervalIntegral.integral_of_le hTle, intervalIntegral.integral_of_le hTle]
    exact integral_re (hABcont.integrableOn_Ioc)
  have hstep2 : ∫ t in T..(2 * T), AB α T t
      = ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T), ∫ t in T..(2 * T), F p q t := by
    have hpt : ∀ t : ℝ, AB α T t = ∑ p ∈ pairBox α (cutN T),
        ∑ q ∈ pairBox α (cutX T), F p q t := by
      intro t; rw [AB_eq_expSum hα hN hNX]
    simp only [hpt]
    rw [intervalIntegral.integral_finset_sum (fun i _ =>
      (continuous_finset_sum _ fun q _ => hcontF i q).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finset_sum (fun q _ => (hcontF p q).intervalIntegrable _ _)]
  have hterm : ∀ p ∈ pairBox α (cutN T), ∀ q ∈ pairBox α (cutX T),
      (1 / T) * ‖∫ t in T..(2 * T), F p q t‖ ≤
        ampW α (cutN T) p * bW α T q *
          (4 / (1 + T * |lam α p - lam α q|)) := by
    intro p _ q _
    have h1 : ∫ t in T..(2 * T), F p q t
        = (ampC α (cutN T) p * (starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q)) *
            ∫ t in T..(2 * T),
              Complex.exp (Complex.I * (((lam α p - lam α q) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [hF]
      exact intervalIntegral.integral_const_mul _ _
    have h2 : ‖ampC α (cutN T) p * (starRingEnd ℂ) (ampC α (cutX T) q - ampC α (cutN T) q)‖
        = ampW α (cutN T) p * ‖ampC α (cutX T) q - ampC α (cutN T) q‖ := by
      rw [norm_mul, norm_ampC _ _ (nu_pos hα p), Complex.norm_conj]
    have h3 : ‖ampC α (cutX T) q - ampC α (cutN T) q‖ = bW α T q :=
      norm_bAmpC (nu_pos hα q)
    have h4 := div_norm_integral_exp_I_mul_le (θ := lam α p - lam α q) hT
    have hw : (0 : ℝ) ≤ 4 / (1 + T * |lam α p - lam α q|) := by positivity
    have ha : (0 : ℝ) ≤ ampW α (cutN T) p := ampW_nonneg hα _ p
    have hb : (0 : ℝ) ≤ bW α T q := bW_nonneg hα q
    rw [h1, norm_mul, h2]
    calc (1 / T) * (ampW α (cutN T) p * ‖ampC α (cutX T) q - ampC α (cutN T) q‖ *
          ‖∫ t in T..(2 * T),
            Complex.exp (Complex.I * (((lam α p - lam α q) : ℝ) : ℂ) * (t : ℂ))‖)
        = ampW α (cutN T) p * ‖ampC α (cutX T) q - ampC α (cutN T) q‖ *
            ((1 / T) * ‖∫ t in T..(2 * T),
              Complex.exp (Complex.I * (((lam α p - lam α q) : ℝ) : ℂ) * (t : ℂ))‖) := by
          field_simp
      _ ≤ ampW α (cutN T) p * bW α T q *
            (4 / (1 + T * |lam α p - lam α q|)) := by
          have hs : ampW α (cutN T) p * ‖ampC α (cutX T) q - ampC α (cutN T) q‖
              ≤ ampW α (cutN T) p * bW α T q := by
            rw [h3]
          refine le_trans (mul_le_mul_of_nonneg_right hs (mul_nonneg (by positivity)
            (norm_nonneg _))) ?_
          exact mul_le_mul_of_nonneg_left h4 (mul_nonneg ha hb)
  have hmain : (1 / T) * |IC α T| ≤
      ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
        ampW α (cutN T) p * bW α T q *
          (4 / (1 + T * |lam α p - lam α q|)) := by
    have h1 : |IC α T| ≤ ‖∫ t in T..(2 * T), AB α T t‖ := by
      rw [hstep1]
      exact Complex.abs_re_le_norm _
    have h2 : ‖∫ t in T..(2 * T), AB α T t‖
        ≤ ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T), ‖∫ t in T..(2 * T), F p q t‖ := by
      rw [hstep2]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ => ?_)
      exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => le_rfl)
    calc (1 / T) * |IC α T| ≤ (1 / T) * ‖∫ t in T..(2 * T), AB α T t‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 / T) * (∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
            ‖∫ t in T..(2 * T), F p q t‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
            (1 / T) * ‖∫ t in T..(2 * T), F p q t‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / T)]
  exact hmain


/-! ## 6. The near/far split -/

theorem norm_IC_le_split {α : ℝ} (hα : 0 < α) {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T) :
    |(1 / T) * IC α T| ≤
      4 * (∑ p ∈ pairBox α (cutN T), ∑ q ∈ (pairBox α (cutX T)).filter
            (fun q => |lam α p - lam α q| ≤ c), ampW α (cutN T) p * bW α T q)
      + 4 / (T * c) * (∑ p ∈ pairBox α (cutN T),
          ∑ q ∈ (pairBox α (cutX T)).filter (fun q => ¬ (|lam α p - lam α q| ≤ c)),
            ampW α (cutN T) p * bW α T q) := by
  have hw := norm_IC_le_weighted hα hT hN hNX
  have hTc : (0:ℝ) < T * c := by positivity
  -- replace the weight by the near/far split, pointwise in `q`
  have key : ∀ p ∈ pairBox α (cutN T), ∀ q ∈ pairBox α (cutX T),
      ampW α (cutN T) p * bW α T q * (4 / (1 + T * |lam α p - lam α q|)) ≤
        (if |lam α p - lam α q| ≤ c then 4 * (ampW α (cutN T) p * bW α T q)
          else 4 / (T * c) * (ampW α (cutN T) p * bW α T q)) := by
    intro p _ q _
    have hab : 0 ≤ ampW α (cutN T) p * bW α T q :=
      mul_nonneg (ampW_nonneg hα _ p) (bW_nonneg hα q)
    have hw4 : 4 / (1 + T * |lam α p - lam α q|) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg (lam α p - lam α q)]
    by_cases hc' : |lam α p - lam α q| ≤ c
    · rw [if_pos hc']
      have h1 : ampW α (cutN T) p * bW α T q * (4 / (1 + T * |lam α p - lam α q|))
          ≤ ampW α (cutN T) p * bW α T q * 4 := mul_le_mul_of_nonneg_left hw4 hab
      have h2 : (0:ℝ) ≤ 4 / (T * c) * (ampW α (cutN T) p * bW α T q) :=
        mul_nonneg (by positivity) hab
      linarith
    · rw [if_neg hc']
      have hgt : c < |lam α p - lam α q| := lt_of_not_ge hc'
      have h2 : 4 / (1 + T * |lam α p - lam α q|) ≤ 4 / (T * c) := by
        rw [div_le_div_iff₀ (by positivity) hTc]
        nlinarith [hT, hgt]
      nlinarith [hab, h2]
  have hstep1 : ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
      ampW α (cutN T) p * bW α T q * (4 / (1 + T * |lam α p - lam α q|))
      ≤ ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
        (if |lam α p - lam α q| ≤ c then 4 * (ampW α (cutN T) p * bW α T q)
          else 4 / (T * c) * (ampW α (cutN T) p * bW α T q)) :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => key p hp q hq
  have hsum_ite : ∀ p : ℕ × ℕ, (∑ q ∈ pairBox α (cutX T),
        (if |lam α p - lam α q| ≤ c then 4 * (ampW α (cutN T) p * bW α T q)
          else 4 / (T * c) * (ampW α (cutN T) p * bW α T q)))
      = 4 * (∑ q ∈ (pairBox α (cutX T)).filter (fun q => |lam α p - lam α q| ≤ c),
            ampW α (cutN T) p * bW α T q)
        + 4 / (T * c) * (∑ q ∈ (pairBox α (cutX T)).filter
            (fun q => ¬ (|lam α p - lam α q| ≤ c)), ampW α (cutN T) p * bW α T q) := by
    intro p
    rw [Finset.sum_ite, Finset.mul_sum, Finset.mul_sum]
  have hstep2 : ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
        (if |lam α p - lam α q| ≤ c then 4 * (ampW α (cutN T) p * bW α T q)
          else 4 / (T * c) * (ampW α (cutN T) p * bW α T q))
      = 4 * (∑ p ∈ pairBox α (cutN T), ∑ q ∈ (pairBox α (cutX T)).filter
            (fun q => |lam α p - lam α q| ≤ c), ampW α (cutN T) p * bW α T q)
        + 4 / (T * c) * (∑ p ∈ pairBox α (cutN T),
            ∑ q ∈ (pairBox α (cutX T)).filter (fun q => ¬ (|lam α p - lam α q| ≤ c)),
              ampW α (cutN T) p * bW α T q) := by
    rw [Finset.sum_congr rfl (fun p _ => hsum_ite p), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  calc |(1 / T) * IC α T| ≤ _ := hw
    _ ≤ _ := hstep1
    _ = _ := hstep2


/-! ## 7. Bookkeeping: `δ ≤ 1` and `cutN ≤ cutX` for large `T` -/

lemma cutN_le_cutX_of_three {T : ℝ} (hT : 3 ≤ T) : cutN T ≤ cutX T := by
  have hδ : delta T ≤ 1 := delta_le_one hT
  have hδ0 : 0 < delta T := delta_pos (by linarith)
  have hT1 : (1 : ℝ) ≤ T := by linarith
  unfold cutN cutX
  nlinarith [hδ, hδ0, hT1, sq_nonneg (T - 1)]

/-! ## 8. Proposition 11 from the two explicit inputs -/

/-- **Proposition 11, reduced to two explicit quantitative inputs.**

The two inputs are the near-collision estimate and the far-part estimate.  Both are statements
about *discrete* sums over the shifted lattice `ν(p) = (p.1+α)(p.2+α)` with the sharp kernel
`min (1) (2/(T|log(ν_q/ν_p)|))`; neither involves the integral, `ζ`, `χ` or Lemma 3.

* `hnear`: for every fixed `C₀`, the pairs with `|log(ν_q/ν_p)| ≤ C₀/T` contribute `o(log²T)`.
  This is Lemma 7 on a dyadic layer `ν ≍ 2^k`: the condition is `|ν_q − ν_p| ≤ 2C₀2^k/T`, i.e.
  `lem7Count α (2^(k+2)) (4C₀2^k/T)`, bounded by `h7` at `max (4C₀2^k/T) (log 2^(k+2))^{-10}`;
  the amplitudes are `≍ 2^{-k}` each, so the layer contributes `≍ C C₀ 2^k log²(2^k)/T`, and the
  dyadic sum is `≍ C C₀ δ_T log²T = o(log²T)` because `δ_T = (log T)^{-1/4} → 0`.
  (Exact collisions `ν_p = ν_q` are `O(log T)`: `bW` vanishes for `ν ≤ cutN`, and `r(ν) ≤ 2`.)
* `hfar`: the pairs with `|log(ν_q/ν_p)| > c` contribute `o(log²T)` uniformly in `c ≥ 1/T`.
  This is the same dyadic layer cake over `θ`-layers `2^j/T`, using `min 1 (2/(T|θ|)) ≤ 2^{-j}`
  on the layer `|θ| ≥ 2^{j-1}/T`; the count saturates at `2^j ≍ Tδ`, giving
  `O(δ_T log²T · log log T)`.

No `σ` bump, no Fourier decay, no Lemma 3, no Lemma 4 is used. -/
theorem prop11_of_components {α : ℝ} (hα : 0 < α)
    (hnear : ∀ C₀ : ℝ, 0 < C₀ → ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      4 * (∑ p ∈ pairBox α (cutN T), ∑ q ∈ (pairBox α (cutX T)).filter
        (fun q => |lam α p - lam α q| ≤ C₀ / T), ampW α (cutN T) p * bW α T q)
        ≤ ε * (Real.log T) ^ 2)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ c : ℝ, 1 / T ≤ c → c ≤ 1 →
      4 / (T * c) * (∑ p ∈ pairBox α (cutN T),
          ∑ q ∈ (pairBox α (cutX T)).filter (fun q => ¬ (|lam α p - lam α q| ≤ c)),
            ampW α (cutN T) p * bW α T q) ≤ ε * (Real.log T) ^ 2) :
    Prop11 α := by
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hnear 1 one_pos (ε / 2) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hfar (ε / 2) (by linarith)
  refine ⟨max (max T₁ T₂) 4, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT4 : (4 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT3 : (3 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hc1 : 1 / T ≤ 1 / T := le_rfl
  have hc2 : 1 / T ≤ 1 := by
    rw [div_le_one hT0]; linarith
  have hN : 0 < cutN T := cutN_pos (by linarith)
  have hNX : cutN T ≤ cutX T := cutN_le_cutX_of_three hT3
  have hsplit := norm_IC_le_split hα (T := T) (c := 1 / T) hT0 (by positivity) hN hNX
  have h1 : 4 * (∑ p ∈ pairBox α (cutN T), ∑ q ∈ (pairBox α (cutX T)).filter
      (fun q => |lam α p - lam α q| ≤ 1 / T), ampW α (cutN T) p * bW α T q)
      ≤ ε / 2 * (Real.log T) ^ 2 := hT₁ T hT1
  have h2 : 4 / (T * (1 / T)) * (∑ p ∈ pairBox α (cutN T),
      ∑ q ∈ (pairBox α (cutX T)).filter (fun q => ¬ (|lam α p - lam α q| ≤ 1 / T)),
        ampW α (cutN T) p * bW α T q) ≤ ε / 2 * (Real.log T) ^ 2 := hT₂ T hT2 (1 / T) hc1 hc2
  calc |(1 / T) * IC α T| ≤ 4 * (∑ p ∈ pairBox α (cutN T),
        ∑ q ∈ (pairBox α (cutX T)).filter (fun q => |lam α p - lam α q| ≤ 1 / T),
          ampW α (cutN T) p * bW α T q)
      + 4 / (T * (1 / T)) * (∑ p ∈ pairBox α (cutN T),
          ∑ q ∈ (pairBox α (cutX T)).filter (fun q => ¬ (|lam α p - lam α q| ≤ 1 / T)),
            ampW α (cutN T) p * bW α T q) := hsplit
    _ ≤ ε / 2 * (Real.log T) ^ 2 + ε / 2 * (Real.log T) ^ 2 := by linarith
    _ = ε * (Real.log T) ^ 2 := by ring


/-- **Proposition 11 from the single weighted collision sum.**  This is the sharpest reduction:
the hypothesis is exactly the double sum that `norm_IC_le_weighted` produces. -/
theorem prop11_of_weighted {α : ℝ} (hα : 0 < α)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
        ampW α (cutN T) p * bW α T q * (4 / (1 + T * |lam α p - lam α q|))
        ≤ ε * (Real.log T) ^ 2) : Prop11 α := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := h ε hε
  refine ⟨max T₀ 3, fun T hT => ?_⟩
  have h1 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have h3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : (0 : ℝ) < T := by linarith
  exact le_trans (norm_IC_le_weighted hα hT0 (cutN_pos (by linarith))
    (cutN_le_cutX_of_three h3)) (hT₀ T h1)
end D4

#print axioms D4.prop11_of_components
#print axioms D4.prop11_of_weighted
#print axioms D4.bW_eq_zero
#print axioms D4.ratio_le_four
#print axioms D4.bW_le_two_pow
#print axioms D4.norm_IC_le_split
#print axioms D4.norm_IC_le_weighted
#print axioms D4.AB_eq_expSum
#check @D4.prop11_of_components
#check @D4.norm_IC_le_split
