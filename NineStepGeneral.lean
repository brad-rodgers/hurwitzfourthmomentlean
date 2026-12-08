import Prop10Err
import Cor6
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The (9)-step with a general exponent `ε < 1/2`

`Prop10Err.step9_pointwise_gen` was already stated with a general `ε`; what was missing is the
instantiation.  (The version in `DualFix2.lean` fixed `ε = 1`, which is too weak: squared and
integrated it gives `C²δ^{-1}T^{-1+2} = C²δ^{-1}T`, which diverges, whereas the `L²` step needs
`ε < 1/2` to get `C²δ^{-1}T^{-1+2ε} → 0`.)

The AFE instance is `Assumed.Theorem5` at `ε₀/2` (with the corrected dual), and the long-cutoff
instance is `Cor 6` at `ε₀/2`, applied at `X = 10T²` on `[T,2T]`.
-/

namespace D4

theorem nineStep_general {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h5 : Theorem5)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → ∀ t : ℝ, T ≤ t → t ≤ 2 * T →
      ‖B α T t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualDP α (Mf T t) t‖
        ≤ C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀ := by
  classical
  have hh : (0 : ℝ) < 1 / (100 * Real.pi ^ 2) := by positivity
  have hhlt : 1 / (100 * Real.pi ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    nlinarith [Real.two_le_pi]
  obtain ⟨K, hKpos, hK⟩ := h5 (α / 2) (by linarith) (by linarith) (ε₀ / 2) (by linarith)
    (1 / (100 * Real.pi ^ 2)) hh hhlt
  obtain ⟨K', hK'pos, hK'⟩ := cor6 hα hα1 h5 (ε₀ / 2) (by linarith)
  have hAFE : ∀ (t : ℝ), 2 ≤ t → ∀ (N M : ℝ),
      1 / (100 * Real.pi ^ 2) ≤ N → 1 / (100 * Real.pi ^ 2) ≤ M →
      N * M = (t / (2 * Real.pi)) ^ 2 →
      ‖Zsq α t - DP α N t - chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 * DualDP α M t‖
        ≤ K * N ^ (-(1 / 2 : ℝ)) * t ^ (ε₀ / 2) :=
    fun t ht N M hN hM hNM => hK α (by linarith) (le_of_lt hα1) t ht N M hN hM hNM
  have hLong : ∀ (t : ℝ), 2 ≤ t → ∀ (X : ℝ), 2 * (t / (2 * Real.pi)) ^ 2 < X →
      X ≤ 25 * t ^ 2 → ‖Zsq α t - DP α X t‖ ≤ K' * t ^ (-1 + ε₀) := by
    intro t ht X h1 h2
    have h := hK' t ht X h1 h2
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have hmono : t ^ (-1 + ε₀ / 2) ≤ t ^ (-1 + ε₀) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    calc ‖Zsq α t - DP α X t‖ ≤ K' * t ^ (-1 + ε₀ / 2) := h
      _ ≤ K' * t ^ (-1 + ε₀) := by
          have := hK'pos
          nlinarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ t) (-1 + ε₀), hmono]
  obtain ⟨T₀, hT₀⟩ := step9_pointwise_gen (α := α) (D := fun M t => DualDP α M t)
    (le_of_lt hKpos) (le_of_lt hK'pos) hε₀ hAFE hLong
  exact ⟨K + K', by positivity, T₀, hT₀⟩

/-- **The (9)-step composed with the Young `L²` bridge**, with a general `ε₀ < 1/2`.  This is the
shape `Prop10Err.prop10_of_components` consumes. -/
theorem l2_of_nineStep {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h5 : Theorem5)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀2 : ε₀ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → ∀ lam : ℝ, 0 < lam →
      |(1 / T) * (∫ t in T..(2 * T), ‖B α T t‖ ^ 2)
          - (1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2)|
        ≤ lam * ((1 / T) * (∫ t in T..(2 * T), ‖DualDP α (Mf T t) t‖ ^ 2))
          + (1 + 1 / lam) * ((1 / T) * (∫ t in T..(2 * T),
              (C * (cutN T) ^ (-(1 / 2 : ℝ)) * t ^ ε₀) ^ 2)) := by
  obtain ⟨C, hCpos, T₁, hT₁⟩ := nineStep_general hα hα1 h5 hε₀
  refine ⟨C, hCpos, max T₁ 3, fun T hT lam hlam => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right T₁ 3) hT
  have hT1 : T₁ ≤ T := le_trans (le_max_left T₁ 3) hT
  have hT1' : (1 : ℝ) < T := by linarith
  exact l2_consequence hα hT1' (le_of_lt hCpos) (le_of_lt hε₀) hlam
    (intervalIntegrable_dualMf (α := α) hT3)
    (fun t ht => hT₁ T hT1 t ht.1 ht.2)

end D4

#print axioms D4.nineStep_general
#print axioms D4.l2_of_nineStep
