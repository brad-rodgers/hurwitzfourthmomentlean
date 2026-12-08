import AfeDirichlet

/-!
# AFE, piece P4: `DP` as a vertical integral

* `tsum_mellinInv_eq_vertical` (shared with P5) swaps a sum and an integral for a smoothed Dirichlet
  series. For `Re u > 0`, `σ > 0`, coefficients `‖c_p‖ ≤ 1` and `m_p ≥ 0` with
  `∑ m_p^{−(Re u + σ)} < ∞`:
  `∑_p c_p m_p^{−u} (mellinInv σ Ψ)(m_p/X) = (1/2π) ∫ (∑_p c_p m_p^{−(u+w)}) X^w Ψ(w) dτ`, where
  `w = σ + iτ`.
* `DP_eq_vertical`: for `σ > 1/2`,
  `DP α X t = (1/2π) ∫ ζ(s+w,α)² X^w MΦ(w) dτ` with `s = 1/2 + it`.
-/

open Complex HurwitzZeta Real MeasureTheory

noncomputable section

namespace D4.AFE

lemma ofReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (y : ℂ) :
    (x : ℂ) ^ y = cexp (Real.log x * y) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ← ofReal_log hx.le]

/-- `m^{−u} (m/X)^{−w} = m^{−(u+w)} X^w` for `m ≥ 0 < X`, `u ≠ 0`, `u + w ≠ 0`. -/
lemma cpow_mul_div_cpow {m X : ℝ} (hm : 0 ≤ m) (hX : 0 < X) {u w : ℂ} (hu : u ≠ 0)
    (huw : u + w ≠ 0) :
    (m : ℂ) ^ (-u) * (((m / X : ℝ)) : ℂ) ^ (-w) = (m : ℂ) ^ (-(u + w)) * (X : ℂ) ^ w := by
  rcases hm.eq_or_lt with h | h
  · subst h
    rw [ofReal_zero, zero_cpow (neg_ne_zero.2 hu), zero_cpow (neg_ne_zero.2 huw), zero_mul,
      zero_mul]
  · rw [ofReal_cpow_eq_exp h, ofReal_cpow_eq_exp (div_pos h hX), ofReal_cpow_eq_exp h,
      ofReal_cpow_eq_exp hX, ← Complex.exp_add, ← Complex.exp_add,
      Real.log_div h.ne' hX.ne']
    congr 1
    push_cast
    ring

/-- **Swapping a smoothed Dirichlet series with a vertical integral.** -/
theorem tsum_mellinInv_eq_vertical {σ : ℝ} (hσ : 0 < σ) {Ψ : ℂ → ℂ}
    (hΨ : Integrable fun τ : ℝ => Ψ (σ + τ * I)) {u : ℂ} (hu : 0 < u.re)
    {c : ℕ × ℕ → ℂ} (hc : ∀ p, ‖c p‖ ≤ 1) {m : ℕ × ℕ → ℝ} (hm : ∀ p, 0 ≤ m p)
    (hsum : Summable fun p => m p ^ (-(u.re + σ))) {X : ℝ} (hX : 0 < X) :
    ∑' p, c p * (m p : ℂ) ^ (-u) * mellinInv σ Ψ (m p / X)
      = 1 / (2 * π) * ∫ τ : ℝ, (∑' p, c p * (m p : ℂ) ^ (-(u + (σ + τ * I))))
          * (X : ℂ) ^ ((σ : ℂ) + τ * I) * Ψ (σ + τ * I) := by
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at hu; exact lt_irrefl _ hu
  have huw : ∀ τ : ℝ, u + (σ + τ * I) ≠ 0 := by
    intro τ h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hre : ∀ τ : ℝ, (-(u + (σ + τ * I))).re = -(u.re + σ) := by intro τ; simp
  set F : ℕ × ℕ → ℝ → ℂ := fun p τ =>
    c p * (m p : ℂ) ^ (-(u + (σ + τ * I))) * ((X : ℂ) ^ ((σ : ℂ) + τ * I) * Ψ (σ + τ * I))
    with hF
  -- each term
  have hterm : ∀ p, c p * (m p : ℂ) ^ (-u) * mellinInv σ Ψ (m p / X)
      = 1 / (2 * π) * ∫ τ : ℝ, F p τ := by
    intro p
    unfold mellinInv
    rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext τ
    rw [smul_eq_mul, hF]
    have h := cpow_mul_div_cpow (hm p) hX hu0 (huw τ)
    push_cast at h ⊢
    linear_combination (c p * Ψ (↑σ + ↑τ * I) / (2 * ↑π)) * h
  -- norms
  have hXnorm : ∀ τ : ℝ, ‖(X : ℂ) ^ ((σ : ℂ) + τ * I)‖ = X ^ σ := by
    intro τ
    rw [norm_cpow_eq_rpow_re_of_pos hX]
    simp
  have hmnorm : ∀ p (τ : ℝ), ‖(m p : ℂ) ^ (-(u + (σ + τ * I)))‖ = m p ^ (-(u.re + σ)) := by
    intro p τ
    rw [norm_cpow_eq_rpow_re_of_nonneg (hm p) (by rw [hre]; linarith), hre]
  have hFnorm : ∀ p (τ : ℝ), ‖F p τ‖ ≤ m p ^ (-(u.re + σ)) * X ^ σ * ‖Ψ (σ + τ * I)‖ := by
    intro p τ
    simp only [hF, norm_mul, hmnorm, hXnorm]
    have h1 := hc p
    have h2 : 0 ≤ m p ^ (-(u.re + σ)) := Real.rpow_nonneg (hm p) _
    have h3 : 0 ≤ X ^ σ := Real.rpow_nonneg hX.le _
    have h4 := norm_nonneg (Ψ (σ + τ * I))
    calc ‖c p‖ * m p ^ (-(u.re + σ)) * (X ^ σ * ‖Ψ (σ + τ * I)‖)
        ≤ 1 * m p ^ (-(u.re + σ)) * (X ^ σ * ‖Ψ (σ + τ * I)‖) := by gcongr
      _ = _ := by ring
  have hmeas : ∀ p, AEStronglyMeasurable (F p) volume := by
    intro p
    have hcont : Continuous fun τ : ℝ => ((σ : ℂ) + τ * I) := by fun_prop
    have h1 : Measurable fun τ : ℝ => (m p : ℂ) ^ (-(u + (σ + τ * I))) :=
      measurable_const.pow (by fun_prop)
    have h2 : Measurable fun τ : ℝ => (X : ℂ) ^ ((σ : ℂ) + τ * I) :=
      measurable_const.pow (by fun_prop)
    exact ((measurable_const.mul h1).aestronglyMeasurable).mul
      (h2.aestronglyMeasurable.mul hΨ.aestronglyMeasurable)
  have hint : ∀ p, Integrable (F p) := by
    intro p
    refine (hΨ.norm.const_mul (m p ^ (-(u.re + σ)) * X ^ σ)).mono' (hmeas p) ?_
    exact Filter.Eventually.of_forall fun τ => hFnorm p τ
  have hsumint : Summable fun p => ∫ τ : ℝ, ‖F p τ‖ := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun τ => norm_nonneg _)
      (fun p => ?_) (hsum.mul_right (X ^ σ * ∫ τ : ℝ, ‖Ψ (σ + τ * I)‖))
    calc ∫ τ : ℝ, ‖F p τ‖ ≤ ∫ τ : ℝ, m p ^ (-(u.re + σ)) * X ^ σ * ‖Ψ (σ + τ * I)‖ :=
          integral_mono (hint p).norm (hΨ.norm.const_mul _) (fun τ => hFnorm p τ)
      _ = m p ^ (-(u.re + σ)) * (X ^ σ * ∫ τ : ℝ, ‖Ψ (σ + τ * I)‖) := by
          rw [integral_const_mul]
          ring
  -- assemble
  simp_rw [hterm]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hint hsumint]
  congr 1
  congr 1
  funext τ
  simp only [hF]
  rw [tsum_mul_right, mul_assoc]

/-! ## P4 -/

lemma summable_nstar_mul_rpow {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 1 < r) :
    Summable fun p : ℕ × ℕ => (nstar α p.1 * nstar α p.2) ^ (-r) := by
  have hs : Summable fun n : ℕ => ‖(nstar α n) ^ (-r)‖ := by
    have h := (Real.summable_one_div_nat_add_rpow α r).2 hr
    refine h.congr fun n => ?_
    have hpos : 0 < nstar α n := nstar_pos hα n
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _), Real.rpow_neg hpos.le,
      inv_eq_one_div, nstar, abs_of_pos (by positivity : (0 : ℝ) < n + α)]
  refine (hs.mul_norm hs).congr fun p => ?_
  have h1 : 0 < nstar α p.1 := nstar_pos hα _
  have h2 : 0 < nstar α p.2 := nstar_pos hα _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.mul_rpow h1.le h2.le]

/-- **P4: `DP` as a vertical integral.** -/
theorem DP_eq_vertical {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {X : ℝ} (hX : 0 < X) (t : ℝ)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    DP α X t = (1 / (2 * π)) * ∫ τ : ℝ,
      hurwitzZeta α (1/2 + t*I + (σ + τ*I)) ^ 2 * (X : ℂ) ^ (σ + τ*I) * MPhi (σ + τ*I) := by
  have hσ0 : 0 < σ := by linarith
  set u : ℂ := 1 / 2 + t * I with hu
  have hure : u.re = 1 / 2 := by simp [hu]
  set m : ℕ × ℕ → ℝ := fun p => nstar α p.1 * nstar α p.2 with hm
  have hmpos : ∀ p, 0 < m p := fun p => mul_pos (nstar_pos hα _) (nstar_pos hα _)
  set K : ℕ := ⌊2 * X / α⌋₊ + 1 with hK
  -- `DP` is the full series
  have hDP : DP α X t = ∑' p : ℕ × ℕ, 1 * (m p : ℂ) ^ (-u) * mellinInv σ MPhi (m p / X) := by
    have hcongr : ∀ p : ℕ × ℕ, 1 * (m p : ℂ) ^ (-u) * mellinInv σ MPhi (m p / X)
        = (m p : ℂ) ^ (-u) * (Phi (m p / X) : ℂ) := by
      intro p
      rw [mellinInv_MPhi_pos hσ0 (div_pos (hmpos p) hX), one_mul]
    simp_rw [hcongr]
    rw [tsum_eq_sum (s := Finset.range K ×ˢ Finset.range K)]
    · unfold DP
      rw [Finset.sum_product]
    · intro p hp
      have hbig : 2 * X ≤ m p := by
        rw [Finset.mem_product, not_and_or, Finset.mem_range, Finset.mem_range, not_lt,
          not_lt] at hp
        have hfl : 2 * X / α < (K : ℝ) := by
          rw [hK]
          push_cast
          exact Nat.lt_floor_add_one _
        have key : ∀ a b : ℕ, K ≤ a → 2 * X ≤ nstar α a * nstar α b := by
          intro a b hab
          have ha : 2 * X / α < nstar α a := by
            unfold nstar
            have : (K : ℝ) ≤ a := by exact_mod_cast hab
            linarith
          have hb : α ≤ nstar α b := by
            unfold nstar
            have : (0 : ℝ) ≤ b := b.cast_nonneg
            linarith
          have h2X : 2 * X = 2 * X / α * α := by field_simp
          rw [h2X]
          exact mul_le_mul ha.le hb hα.le (nstar_pos hα _).le
        rcases hp with h | h
        · exact key _ _ h
        · have := key p.2 p.1 h
          show 2 * X ≤ nstar α p.1 * nstar α p.2
          rw [mul_comm (nstar α p.1)]
          exact this
      rw [Phi_eq_zero (by rw [le_div_iff₀ hX]; linarith), Complex.ofReal_zero, mul_zero]
  rw [hDP, tsum_mellinInv_eq_vertical hσ0 (integrable_MPhi_vertical hσ0.ne')
    (by rw [hure]; norm_num) (c := fun _ => 1) (fun _ => by simp) (fun p => (hmpos p).le)
    (by rw [hure]; exact summable_nstar_mul_rpow hα (by linarith)) hX]
  congr 1
  congr 1
  funext τ
  have hz : 1 < (u + (σ + τ * I)).re := by simp [hu]; linarith
  rw [(by simpa [hm] using (hasSum_hurwitzZeta_sq hα hα1 hz).tsum_eq :
    ∑' p : ℕ × ℕ, 1 * (m p : ℂ) ^ (-(u + (σ + τ * I))) = hurwitzZeta α (u + (σ + τ * I)) ^ 2)]

end D4.AFE

#print axioms D4.AFE.tsum_mellinInv_eq_vertical
#print axioms D4.AFE.DP_eq_vertical
