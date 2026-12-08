import AfeVertical

/-!
# AFE, piece P5: `DualDP` as a vertical integral

* `mellinInv_PhiTilde`: for `σ, y > 0`, `mellinInv σ (w ↦ −MΦ(−w)) y = Φ̃(y)`.  This follows from
  P2's left-of-pole inversion at `1/y` and the substitution `τ ↦ −τ`.
* `DualDP_eq_vertical`: for `σ > 1/2`,
  `DualDP α M t = (1/2π) ∫ P(1/2 − it + w, −α)² M^w (−MΦ(−w)) dτ`, where `w = σ + iτ` and
  `P(z,a) = expZeta a z`.
-/

open Complex HurwitzZeta Real MeasureTheory

noncomputable section

namespace D4.AFE

lemma norm_eFun_eq_one (x : ℝ) : ‖eFun x‖ = 1 := by
  unfold eFun
  rw [show (2 * (π : ℂ) * I * x) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `τ ↦ −MΦ(−(σ+iτ))` is integrable for `σ ≠ 0`. -/
lemma integrable_negMPhi_vertical {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable fun τ : ℝ => -MPhi (-((σ : ℂ) + τ * I)) := by
  have e : (fun τ : ℝ => -MPhi (-((σ : ℂ) + τ * I)))
      = fun τ : ℝ => -MPhi (((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I) := by
    funext τ
    rw [show -((σ : ℂ) + τ * I) = ((-σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I by push_cast; ring]
  rw [e]
  exact (integrable_MPhi_vertical (σ := -σ) (neg_ne_zero.2 hσ)).comp_neg.neg

/-- **Mellin inversion for `Φ̃`**: `mellinInv σ (w ↦ −MΦ(−w)) y = Φ̃(y)` for `σ, y > 0`. -/
theorem mellinInv_PhiTilde {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    mellinInv σ (fun w => -MPhi (-w)) y = (PhiTilde y : ℂ) := by
  have h := mellinInv_MPhi_neg (c := -σ) (by linarith) (inv_pos.2 hy)
  have hT : (PhiTilde y : ℂ) = -((Phi y⁻¹ : ℂ) - 1) := by
    simp [PhiTilde]
  rw [hT, ← h]
  unfold mellinInv
  have hsub : ∫ τ : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-(((-σ : ℝ) : ℂ) + τ * I)) • MPhi (((-σ : ℝ) : ℂ) + τ * I)
      = ∫ τ : ℝ, (y : ℂ) ^ (-((σ : ℂ) + τ * I)) * MPhi (-((σ : ℂ) + τ * I)) := by
    rw [← integral_neg_eq_self]
    congr 1
    funext τ
    rw [smul_eq_mul, ofReal_cpow_eq_exp (inv_pos.2 hy), ofReal_cpow_eq_exp hy, Real.log_inv]
    push_cast
    ring_nf
  rw [hsub]
  simp only [smul_eq_mul, mul_neg, integral_neg, smul_neg]

lemma summable_nat_mul_rpow {r : ℝ} (hr : 1 < r) :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-r) := by
  have hs : Summable fun n : ℕ => ‖(n : ℝ) ^ (-r)‖ := by
    have h := Real.summable_nat_rpow.2 (show -r < -1 by linarith)
    refine h.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]
  refine (hs.mul_norm hs).congr fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.mul_rpow p.1.cast_nonneg p.2.cast_nonneg]

/-- **P5: `DualDP` as a vertical integral.** -/
theorem DualDP_eq_vertical (α : ℝ) {M : ℝ} (hM : 0 < M) (t : ℝ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    DualDP α M t = (1 / (2 * π)) * ∫ τ : ℝ,
      expZeta (-α : ℝ) (1/2 - t*I + (σ + τ*I)) ^ 2 * (M : ℂ) ^ (σ + τ*I) * (-MPhi (-(σ + τ*I))) := by
  have hσ0 : 0 < σ := by linarith
  set u : ℂ := 1 / 2 - t * I with hu
  have hure : u.re = 1 / 2 := by simp [hu]
  have hu0 : -u ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [neg_re, hure, zero_re] at this
    norm_num at this
  set m : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) * (p.2 : ℝ) with hm
  have hm0 : ∀ p, 0 ≤ m p := fun p => mul_nonneg p.1.cast_nonneg p.2.cast_nonneg
  set c : ℕ × ℕ → ℂ := fun p => eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ)))) with hc
  set K : ℕ := ⌊2 * M⌋₊ with hK
  have hDual : DualDP α M t
      = ∑' p : ℕ × ℕ, c p * (m p : ℂ) ^ (-u) * mellinInv σ (fun w => -MPhi (-w)) (m p / M) := by
    have hcongr : ∀ p : ℕ × ℕ,
        c p * (m p : ℂ) ^ (-u) * mellinInv σ (fun w => -MPhi (-w)) (m p / M)
          = c p * (m p : ℂ) ^ (-u) * (PhiTilde (m p / M) : ℂ) := by
      intro p
      rcases (hm0 p).eq_or_lt with h | h
      · rw [← h, ofReal_zero, zero_cpow hu0, mul_zero, zero_mul, zero_mul]
      · rw [mellinInv_PhiTilde hσ0 (div_pos h hM)]
    simp_rw [hcongr]
    rw [tsum_eq_sum (s := Finset.Icc 1 K ×ˢ Finset.Icc 1 K)]
    · unfold DualDP
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      simp only [hc, hm, hu]
      congr 3
      ring
    · intro p hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      by_cases h0 : p.1 = 0 ∨ p.2 = 0
      · have : m p = 0 := by
          rcases h0 with h | h <;> simp [hm, h]
        rw [this, ofReal_zero, zero_cpow hu0, mul_zero, zero_mul]
      · push_neg at h0
        have h1 : 1 ≤ p.1 := Nat.one_le_iff_ne_zero.2 h0.1
        have h2 : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.2 h0.2
        have hbig : 2 * M ≤ m p := by
          have hfl : 2 * M < (K : ℝ) + 1 := by rw [hK]; exact Nat.lt_floor_add_one _
          have key : ∀ a b : ℕ, K + 1 ≤ a → 1 ≤ b → 2 * M ≤ (a : ℝ) * b := by
            intro a b ha hb
            have ha' : (K : ℝ) + 1 ≤ a := by exact_mod_cast ha
            have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
            nlinarith
          by_cases hp1 : p.1 ≤ K
          · have hp2 : K + 1 ≤ p.2 := by
              by_contra hcon
              exact hp ⟨⟨h1, hp1⟩, ⟨h2, by omega⟩⟩
            have := key p.2 p.1 hp2 h1
            show 2 * M ≤ (p.1 : ℝ) * p.2
            linarith [mul_comm (p.1 : ℝ) (p.2 : ℝ)]
          · exact key p.1 p.2 (by omega) h2
        rw [PhiTilde_eq_zero (by rw [le_div_iff₀ hM]; linarith), ofReal_zero, mul_zero]
  rw [hDual, tsum_mellinInv_eq_vertical hσ0 (integrable_negMPhi_vertical hσ0.ne')
    (by rw [hure]; norm_num) (fun p => by simp only [hc]; rw [norm_eFun_eq_one]) hm0
    (by rw [hure]; exact summable_nat_mul_rpow (by linarith)) hM]
  congr 1
  congr 1
  funext τ
  have hz : 1 < (u + (σ + τ * I)).re := by simp [hu]; linarith
  rw [(hasSum_expZeta_neg_sq α hz).tsum_eq]

end D4.AFE

#print axioms D4.AFE.mellinInv_PhiTilde
#print axioms D4.AFE.DualDP_eq_vertical
