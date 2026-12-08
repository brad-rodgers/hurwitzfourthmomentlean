import P11Assemble
import FarCakeProof
import SingleThreshold

/-!
# `FARCAKE` is not needed at small `T`: the far conjunct of Proposition 11 from `Lemma7Full` alone

`P11Assemble.FARCAKE α C` demands the far-sum bound for **all** `T ≥ 3`, but
`FarCakeProof.farCake` proves it only for `T ≥ T₁` (`T₁ ≥ 32`, depending on `α` and on
`Lemma7Full`'s threshold `U₀`).  The consumer `Prop11Asm.prop11_of_components_v2` however takes
`p11Data` with a **free threshold** (`∃ T₁, ∀ T ≥ T₁, …`), and `P11Assemble.m2_p11Data_of_FARCAKE`
uses `FARCAKE` at exactly one place: the pointwise hypothesis `hFarSum` of
`P11Assemble.m2_farMass_sCut_le`.  So the small-`T` range is not needed at all.

This file proves that:

* `D4.FARSUM α C T` — `FARCAKE`'s inequality at a single `T`;
* `D4.m2_p11Data_of_farCake_large` — `p11Data`'s literal type from a *large-`T*` far-sum bound;
* `D4.m2_p11Data_of_lemma7Full` — the same from `Lemma7Full α` alone, via `FarCakeProof.farCake`.

This removes `FARCAKE` from the inputs of `p11Data`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-- `FARCAKE`'s inequality at a single `T`, in the normal form used by `FarCakeProof.farCake`. -/
noncomputable def FARSUM (α C T : ℝ) : Prop :=
  ∑ z ∈ farSet α T (sCut T), nuGap α z ^ (-3 : ℤ) ≤
    (8 / 3) * C * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 * (cakeC T) ^ (-2 : ℤ) +
      (cakeQ4 α T : ℝ) * 16 * (cakeC T) ^ (-3 : ℤ)

/-- `FARCAKE` at each `T` is `FARSUM`. -/
lemma farSum_iff_farcake {α C T : ℝ} : FARCAKE α C → (3 ≤ T → FARSUM α C T) := by
  intro h hT
  have h' := h T hT
  simpa only [FARSUM, cakeC, cakeQ4, nuGap] using h'

/-- **`p11Data`'s literal type from a far-sum bound that holds for large `T`.** -/
theorem m2_p11Data_of_farCake_large (Cσ : ℝ)
    (hFar : ∀ (α : ℝ), 0 < α → α ≤ 1 → Lemma7Full α →
      ∃ C : ℝ, 0 < C ∧ ∃ Tf : ℝ, 3 ≤ Tf ∧ ∀ T : ℝ, Tf ≤ T → FARSUM α C T) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Full α →
      ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ 2 σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) := by
  intro α hα hα1 hirr h7 mu hirrE
  obtain ⟨Cf, hCf, Tf, -, hTfb⟩ := hFar α hα (le_of_lt hα1) h7
  obtain ⟨C, U₀, hC, hU₀, hb⟩ := h7
  have h7est : Lemma7Est α C U₀ := fun U c hU hc _ => hb U c hU hc (by linarith)
  obtain ⟨T₁n, hTn⟩ := m2_nearMass_sCut_le hα hα1 hirr hC hU₀ h7est
  obtain ⟨T₀, -, hside⟩ := m2_sCut_side_conditions hα
  refine ⟨1000 * (1 / α + 1), 2000 * C, 40000 * Cf + 9000000, by positivity, by positivity,
    by positivity,
    max Tf (max T₁n (max T₀ (max (Real.exp 65536)
      (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46)))))), ?_⟩
  intro T hT
  have hTf : Tf ≤ T := le_trans (le_max_left _ _) hT
  have h1 : T₁n ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have h2 : max T₀ (max (Real.exp 65536)
      (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46)))) ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) h2
  obtain ⟨hT3, hL1, hs1, hs2, h32, hδ1, hN1, hNX, hlog32, hLδ, hsδL⟩ := hside T hT₀
  have hB : max (Real.exp 65536) (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46))) ≤ T :=
    le_trans (le_max_right _ _) h2
  have hExp : Real.exp 65536 ≤ T := le_trans (le_max_left _ _) hB
  have hBig : (10 : ℝ) ^ 46 ≤ T := by
    have ha1 : (10 : ℝ) ^ 46 ≤ max 4 ((10 : ℝ) ^ 46) := le_max_right _ _
    have ha2 : max 4 ((10 : ℝ) ^ 46)
        ≤ max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46)) := le_max_right _ _
    have ha3 : max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46))
        ≤ max (Real.exp 65536) (max ((U₀ + 4) ^ 2) (max 4 ((10 : ℝ) ^ 46))) := le_max_right _ _
    linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos hT1
  have hL65536 : 65536 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 65536) hExp
    rwa [Real.log_exp] at h
  have hN0 : (0 : ℝ) < cutN T := cutN_pos hT1
  have hxL : 1 / α ≤ Real.log T := by
    have hsδ := m2_sCut_mul_delta hLpos
    have h1' : 32 * (Real.log T) ^ (-(1 / 6) : ℝ) ≤ α := by
      rw [← hsδ]
      linarith
    have h2' : (1 : ℝ) ≤ 32 * ((Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T) := by
      have h3' : (Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T = (Real.log T) ^ (5 / 6 : ℝ) := by
        calc (Real.log T) ^ (-(1 / 6) : ℝ) * Real.log T
            = (Real.log T) ^ (-(1 / 6) : ℝ) * (Real.log T) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log T) ^ (-(1 / 6) + 1 : ℝ) := by rw [← Real.rpow_add hLpos]
          _ = (Real.log T) ^ (5 / 6 : ℝ) := by norm_num
      rw [h3']
      have h4' : (1 : ℝ) ≤ (Real.log T) ^ (5 / 6 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    rw [div_le_iff₀ hα]
    nlinarith [h1', h2', hLpos]
  have hFARSUM : (∑ z ∈ farSet α T (sCut T), (|nu α z.2 - nu α z.1|) ^ (-3 : ℤ))
      ≤ (8 / 3) * Cf * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
          * (sCut T * delta T / 4) ^ (-2 : ℤ)
        + (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) * 16
            * (sCut T * delta T / 4) ^ (-3 : ℤ) := by
    have := hTfb T hTf
    simpa only [FARSUM, cakeC, cakeQ4, nuGap] using this
  refine ⟨p11S α T, p11w α T, p11lam α T, p11w_nonneg hα hT3, hTn T h1, ?_,
    fun θ hθ _ σ hsb => p11_reindex hα hT3 hθ hsb⟩
  exact m2_farMass_sCut_le hα hα1 hT3 hN1 hNX hs1 hs2 hL65536 hxL hCf hδ1
    hFARSUM (m2_M2FarAHyp hα (le_of_lt hα1) hT3 hBig hL65536 hδ1 hN1 hxL)

/-- **Work item 7c closed**: `p11Data`'s literal type follows from `Lemma7Full` alone. -/
theorem m2_p11Data_of_lemma7Full (Cσ : ℝ) :
    ∀ α : ℝ, 0 < α → α < 1 → Irrational α → Lemma7Full α →
      ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          nearMass S w lam T (sCut T)
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (sCut T) * (Real.log T) ^ 2 ∧
          farMass S w lam T (sCut T)
            ≤ C₃ * delta T * (Real.log T) ^ 2 / (sCut T) ^ 2 + 1 ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ 2 σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) := by
  refine m2_p11Data_of_farCake_large Cσ ?_
  intro α hα hα1 h7
  obtain ⟨C, hC, Tf, hTf, hb⟩ := farCake hα hα1 h7
  exact ⟨C, hC, Tf, le_trans (by norm_num : (3:ℝ) ≤ 32) hTf,
    fun T hT => by simpa only [FARSUM] using hb T hT⟩

/-- **`Prop11` from `Lemma7Full`, the collar and the bump**, i.e. without `FARCAKE`. -/
theorem prop11_of_lemma7Full {α Cσ mu : ℝ} (hα : 0 < α) (hα1 : α < 1) (hCσ : 0 < Cσ)
    (hirr : Irrational α) (hirrE : IrrExp α mu) (h7 : Lemma7Full α)
    (hCollar : Prop11Asm.CollarSide α)
    (hBump : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∃ σ : ℝ → ℝ, Prop11Asm.SmoothBump θ Cσ 2 σ) :
    Prop11 α := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, hData⟩ :=
    m2_p11Data_of_lemma7Full Cσ α hα hα1 hirr h7 mu hirrE
  exact prop11_of_single_threshold hα hCσ h1 h2 h3 hCollar hBump hData

end D4

#print axioms D4.prop11_of_lemma7Full
#print axioms D4.m2_p11Data_of_farCake_large
#print axioms D4.m2_p11Data_of_lemma7Full
