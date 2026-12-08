import Prop11Asm
import SigmaToolkit
open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section
namespace D4

/-- Single-threshold version of the Prop-11 data: the near/far bounds are required only at
`s = sCut T`, which is the only place `P11Asm.window_split` uses them. -/
theorem prop11_of_single_threshold {α : ℝ} {Cσ C₁ C₂ C₃ : ℝ}
    (hα : 0 < α) (hCσ : 0 < Cσ) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hCollar : Prop11Asm.CollarSide α)
    (hBump : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∃ σ : ℝ → ℝ, Prop11Asm.SmoothBump θ Cσ 2 σ)
    (hData : ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ 2 σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖)) :
    Prop11 α := by
  intro ε hε
  obtain ⟨θ₀, hθ₀pos, hθ₀⟩ := hCollar ε hε
  obtain ⟨Td, hTd⟩ := hData
  set θ : ℝ := min θ₀ (1 / 4) with hθdef
  have hθpos : 0 < θ := lt_min hθ₀pos (by norm_num)
  have hθle : θ ≤ θ₀ := min_le_left _ _
  have hθhalf : θ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨σ, hσ⟩ := hBump θ hθpos hθhalf
  obtain ⟨Tc, hTc⟩ := hθ₀ θ hθpos hθle
  have hθ2pos : 0 < θ ^ 2 := pow_pos hθpos 2
  have hCpos : 0 < Cσ * (θ ^ 2)⁻¹ := mul_pos hCσ (inv_pos.mpr hθ2pos)
  have hε2 : 0 < ε / 2 := by linarith
  set K : ℝ := 4 * C₁ + 2 * C₂ + (Cσ * (θ ^ 2)⁻¹) * C₃ + (Cσ * (θ ^ 2)⁻¹) with hK
  obtain ⟨Tε, hTε⟩ := Prop11Asm.exists_rpow_le_mul_sq (K := K) (c := 11 / 6) (ε := ε / 2) (by norm_num) hε2
  refine ⟨max (max Td Tc) (max Tε (Real.exp 257)), fun T hT => ?_⟩
  obtain ⟨hTa, hTb⟩ := max_le_iff.mp hT
  obtain ⟨hTd', hTc'⟩ := max_le_iff.mp hTa
  obtain ⟨hTε', hTexp⟩ := max_le_iff.mp hTb
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 257) hTexp
  have hLgt : 256 < Real.log T := by
    refine (Real.lt_log_iff_exp_lt hTpos).mpr ?_
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hTexp
  have hL1 : 1 ≤ Real.log T := by linarith
  obtain ⟨S, w, lam, hw, hNear, hFar, hReindex⟩ := hTd T hTd'
  have hdecay' : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖Prop11Asm.sigmaHat σ ξ‖ ≤ Cσ * (θ ^ 2)⁻¹ * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) := by
    intro ξ hξ
    have h := hσ.hdecay ξ hξ
    have hz : (0 : ℝ) ≤ |ξ| ^ (-3 : ℤ) := zpow_nonneg (abs_nonneg ξ) _
    have hM : (1 : ℝ) ≤ (Real.log T) ^ (1 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hnn : (0 : ℝ) ≤ Cσ * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ) := by positivity
    have h2' : Cσ * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ)
        ≤ Cσ * (θ ^ 2)⁻¹ * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) := by
      nlinarith [hnn, hM]
    linarith
  have hsm : ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖
      ≤ K * (Real.log T) ^ (11 / 6 : ℝ) := by
    have hsS : 0 < sCut T := by
      rw [sCut]; exact Real.rpow_pos_of_pos (by linarith : (0:ℝ) < Real.log T) _
    have hc1 : 0 ≤ Cσ * (θ ^ 2)⁻¹ * (Real.log T) ^ (1 / 4 : ℝ) := by positivity
    have hNearST : nearMass S w lam T (sCut T)
        ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T := by
      have h := hNear
      rw [show C₂ * delta T * (sCut T) * (Real.log T) ^ 2
            = C₂ * delta T * (Real.log T) ^ 2 * sCut T by ring] at h
      exact h
    have hFarST : farMass S w lam T (sCut T)
        ≤ C₃ * delta T * (Real.log T) ^ 2 * (sCut T ^ 2)⁻¹ + 1 := by
      have h := hFar
      rwa [div_eq_mul_inv] at h
    have hsplit := window_split (T := T) (c₀ := 2) (c₁ := Cσ * (θ ^ 2)⁻¹ * (Real.log T) ^ (1 / 4 : ℝ))
      (s := sCut T) (A₀ := C₁ * (1 + Real.log T)) (A₁ := C₂ * delta T * (Real.log T) ^ 2)
      (B := C₃ * delta T * (Real.log T) ^ 2) (η₀ := 1)
      S w lam hw (by norm_num) hc1 (Prop11Asm.sigmaHat σ) hσ.hL1 hdecay' hsS hNearST hFarST
    have hkey := eta_budget (L := Real.log T) (C := Cσ * (θ ^ 2)⁻¹) (C₁ := C₁) (C₂ := C₂)
      (C₃ := C₃) hL1 hCpos h1 h2 h3
    have hkey' : 2 * (C₁ * (1 + Real.log T)
          + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
        + (Cσ * (θ ^ 2)⁻¹) * (Real.log T) ^ (1 / 4 : ℝ) *
          (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2) * (Real.log T) ^ (-(1 / 6) : ℝ) + 1)
        ≤ (4 * C₁ + 2 * C₂ + (Cσ * (θ ^ 2)⁻¹) * C₃ + (Cσ * (θ ^ 2)⁻¹))
            * (Real.log T) ^ (11 / 6 : ℝ) := by
      simpa only [Real.rpow_two] using hkey
    have hconv : 2 * (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
        + (Cσ * (θ ^ 2)⁻¹ * (Real.log T) ^ (1 / 4 : ℝ)) *
          (C₃ * delta T * (Real.log T) ^ 2 * (sCut T ^ 2)⁻¹ + 1)
        = 2 * (C₁ * (1 + Real.log T)
            + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
          + (Cσ * (θ ^ 2)⁻¹) * (Real.log T) ^ (1 / 4 : ℝ) *
            (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2) * (Real.log T) ^ (-(1 / 6) : ℝ) + 1) := by
      have hLp : 0 < Real.log T := by linarith
      rw [sCut_inv_sq hLp]
      simp only [sCut, delta]
      ring
    refine le_trans hsplit ?_
    rw [hconv, hK]
    exact hkey'

  set J : ℝ := ∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re with hJ
  have hRe : |(1 / T) * J| ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖ :=
    hReindex θ hθpos hθhalf σ hσ
  have hCol : (1 / T) * Prop11Asm.CollarQuant α T θ ≤ ε * (Real.log T) ^ 2 := hTc T hTc'
  have hsplit' := Prop11Asm.collar_split hα hTpos hθpos hσ.hcont hσ.hone hσ.hnonneg hσ.hle_one
  rw [← hJ] at hsplit'
  have hTinv_pos : (0 : ℝ) < 1 / T := div_pos one_pos hTpos
  have habsJ : |(1 / T) * J| = (1 / T) * |J| := by rw [abs_mul, abs_of_pos hTinv_pos]
  have habsIC : |(1 / T) * IC α T| = (1 / T) * |IC α T| := by rw [abs_mul, abs_of_pos hTinv_pos]
  have hcore : (1 / T) * |IC α T| ≤ |(1 / T) * J| + (1 / 2) * ((1 / T) * Prop11Asm.CollarQuant α T θ) := by
    rw [habsJ]
    have h := mul_le_mul_of_nonneg_left hsplit' (le_of_lt hTinv_pos)
    calc (1 / T) * |IC α T| ≤ (1 / T) * (|J| + (1 / 2) * Prop11Asm.CollarQuant α T θ) := h
      _ = (1 / T) * |J| + (1 / 2) * ((1 / T) * Prop11Asm.CollarQuant α T θ) := by ring
  rw [habsIC]
  have hstep : (1 / T) * |IC α T|
      ≤ K * (Real.log T) ^ (11 / 6 : ℝ) + (1 / 2) * (ε * (Real.log T) ^ 2) := by
    have h2' : (1 / 2) * ((1 / T) * Prop11Asm.CollarQuant α T θ) ≤ (1 / 2) * (ε * (Real.log T) ^ 2) := by
      linarith
    have h1' : |(1 / T) * J| ≤ K * (Real.log T) ^ (11 / 6 : ℝ) := le_trans hRe hsm
    linarith
  have hfin := hTε T hTε'
  linarith

end D4
