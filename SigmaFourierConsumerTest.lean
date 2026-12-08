import SigmaFourier
open MeasureTheory intervalIntegral
open scoped ContDiff

/-- Consumer test: the two bounds of `SigmaFourier` give exactly the hypotheses of `D4.window_split`
with `c₀ = 1 + 2θ_T` and `c₁ = C_σ (log T)^{1/4}`. -/
example {ι : Type*} (S : Finset ι) (w lam : ι → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) {T s : ℝ}
    (hL : 0 < Real.log T) (hθ2 : D4.thetaT T < 1 / 2) (hs : 0 < s)
    {A₀ A₁ B η₀ : ℝ}
    (hN : D4.nearMass S w lam T s ≤ A₀ + A₁ * s)
    (hF : D4.farMass S w lam T s ≤ B * (s ^ 2)⁻¹ + η₀) :
    ∑ p ∈ S, w p * ‖D4.ft (D4Test.sigma (D4.thetaT T)) (T * lam p)‖
      ≤ (1 + 2 * D4.thetaT T) * (A₀ + A₁ * s)
        + (SigmaFourier.Csigma * (Real.log T) ^ (1 / 4 : ℝ)) * (B * (s ^ 2)⁻¹ + η₀) := by
  have hθ : 0 < D4.thetaT T := by rw [D4.thetaT]; exact Real.rpow_pos_of_pos hL _
  refine D4.window_split S w lam hw ?_ ?_ (fun ξ => D4.ft (D4Test.sigma (D4.thetaT T)) ξ) ?_ ?_ hs hN hF
  · linarith
  · exact mul_nonneg (le_of_lt SigmaFourier.Csigma_pos) (le_of_lt (Real.rpow_pos_of_pos hL _))
  · intro ξ; exact SigmaFourier.norm_ft_sigma_le_mass hθ ξ
  · intro ξ hξ
    calc ‖D4.ft (D4Test.sigma (D4.thetaT T)) ξ‖
        ≤ SigmaFourier.Csigma * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) :=
          SigmaFourier.norm_ft_sigma_thetaT_le_cubic hL hθ2 hξ
      _ = SigmaFourier.Csigma * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ) := rfl
