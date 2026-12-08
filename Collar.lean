import SigmaToolkit

/-!
# The collar of Proposition 11 — what exists and what does not

One might try to write the sharp window of Proposition 11 as

`1_[1,2] = η − ρ`,  `ρ` a `C^∞` bump on the collars `[1−θ,1] ∪ [2,2+θ]` and flat at `1, 2`,

with `η = 1_[1,2] + ρ`, hoping for `|η̂(ξ)| ≤ C θ⁻² |ξ|⁻³` by three integrations by parts (§3.1)
and for a small collar term `ρ̂` (§4).

**That decomposition does not exist.**  `η` as defined in §3 is not even continuous: `φ₁ = 1` at
`u = 1 − θ/2` while `φ₁ → 0` as `u → 1⁻`, so `η(1⁻) = 0 ≠ 1 = η(1)`.  More generally no pair of
continuous functions has difference `1_[1,2]`, because the difference of continuous functions is
continuous (`no_continuous_collar_decomposition` below, resting on `not_continuousAt_win`).  So
`|η̂(ξ)| ≤ C θ⁻² |ξ|⁻³` is false: the jump at `u = 1` forces `η̂(ξ) ≍ 1/|ξ|`.

What *is* available is the exact split for the smooth bump `σ_θ` of `SigmaToolkit.lean`.  With

* `b1 S = ∫_1^2 e^{iSu} du` (the transform of the sharp window), and
* `ĉ_θ S = ∫_[1−θ,1]∪[2,2+θ] σ_θ(u) e^{iSu} du` (the collar transform),

one has the identity `σ̂_θ = b1 + ĉ_θ` (`sigmaHat_eq_b1_add_collar`), the trivial collar bound
`‖ĉ_θ‖ ≤ 2θ` (`norm_collar_le`, `norm_collar_le_right`, `norm_collar_pair_le`), the sharp-window
bounds `‖b1 S‖ ≤ min 1 (2/|S|)` (`norm_b1_le_two`, `norm_b1_le`), and the rescaled `[T,2T]` form
`∫_T^{2T} e^{iSt} dt = T·b1(TS) = T·(σ̂_θ(TS) − ĉ_θ(TS))` (`windowIntegral_eq`,
`windowIntegral_split`).

Because `b1 = σ̂_θ − ĉ_θ` and §5.1+§5.2 bound `∑ a b σ̂_θ(T log(ν'/ν))` by `O(L^{11/6})`, bounding
the collar sum `∑ a b ĉ_θ(T log(ν'/ν))` is *equivalent* to bounding `(1/T)·IC`.  The collar is not an error term.
-/

open MeasureTheory intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace D4

/-! ## 1. The indicator of `[1,2]` is not continuous, so no continuous split exists -/

/-- The sharp window of Proposition 11 as a function of the dilation variable `u = t/T`. -/
def win (u : ℝ) : ℝ := Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ => (1 : ℝ)) u

lemma win_of_mem {u : ℝ} (h : u ∈ Set.Icc (1 : ℝ) 2) : win u = 1 :=
  Set.indicator_of_mem h _

lemma win_of_notMem {u : ℝ} (h : u ∉ Set.Icc (1 : ℝ) 2) : win u = 0 :=
  Set.indicator_of_notMem h _

lemma win_one : win 1 = 1 := win_of_mem (by constructor <;> norm_num)

lemma win_eq_zero_left : win =ᶠ[𝓝[<] (1 : ℝ)] 0 := by
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact win_of_notMem (fun h => absurd h.1 (not_le.mpr hu))

/-- `1_[1,2]` is discontinuous at `1`. -/
theorem not_continuousAt_win : ¬ ContinuousAt win (1 : ℝ) := by
  intro h
  have hmono : Filter.Tendsto win (𝓝[<] (1 : ℝ)) (𝓝 (win 1)) :=
    h.mono_left nhdsWithin_le_nhds
  have h0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (win 1)) :=
    hmono.congr' win_eq_zero_left
  have hz : (0 : ℝ) = win 1 := tendsto_nhds_unique tendsto_const_nhds h0
  rw [win_one] at hz
  norm_num at hz

/-- **Such a collar does not exist.**  No pair of continuous functions has difference
`1_[1,2]`; in particular any `η = 1_[1,2] + ρ` is discontinuous at `1`, so
the Fourier bound `|η̂(ξ)| ≤ C θ⁻² |ξ|⁻³` does not hold for it. -/
theorem no_continuous_collar_decomposition :
    ¬ ∃ η ρ : ℝ → ℝ, Continuous η ∧ Continuous ρ ∧ ∀ u : ℝ, win u = η u - ρ u := by
  rintro ⟨η, ρ, hη, hρ, hEq⟩
  have hwin : win = fun u => η u - ρ u := funext hEq
  have hcont : Continuous win := by
    rw [hwin]
    exact hη.sub hρ
  exact not_continuousAt_win hcont.continuousAt

/-! ## 2. The transform of the sharp window `[1,2]` -/

/-- `b1 S = ∫_1^2 e^{iSu} du`, the Fourier transform of the sharp window. -/
noncomputable def b1 (S : ℝ) : ℂ := ∫ u in (1 : ℝ)..2, osc S u

/-- The exponential has the explicit primitive `e^{iSu}/(iS)`. -/
theorem integral_osc {S : ℝ} (hS : S ≠ 0) (a b : ℝ) :
    ∫ t in a..b, osc S t = (osc S b - osc S a) / ((S : ℂ) * Complex.I) := by
  have hc : ((S : ℂ) * Complex.I) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Complex.I_ne_zero, or_false]
    exact_mod_cast hS
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => osc S s / ((S : ℂ) * Complex.I)) (osc S t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => osc S s) (((S : ℂ) * Complex.I) * osc S t) t :=
      hasDerivAt_osc S t
    have h2 : HasDerivAt (fun s => osc S s / ((S : ℂ) * Complex.I))
        ((((S : ℂ) * Complex.I) * osc S t) / ((S : ℂ) * Complex.I)) t := h1.div_const _
    have h3 : ((((S : ℂ) * Complex.I) * osc S t) / ((S : ℂ) * Complex.I)) = osc S t :=
      mul_div_cancel_left₀ (osc S t) hc
    rw [h3] at h2
    exact h2
  have hcont : Continuous fun t => osc S t := continuous_osc S
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)
  rw [h, div_sub_div_same]

theorem b1_eq {S : ℝ} (hS : S ≠ 0) : b1 S = (osc S 2 - osc S 1) / ((S : ℂ) * Complex.I) :=
  integral_osc hS 1 2

/-- The trivial sharp-window bound `‖b1 S‖ ≤ 1`. -/
theorem norm_b1_le_one (S : ℝ) : ‖b1 S‖ ≤ 1 := by
  have h1 : ‖b1 S‖ ≤ ∫ u in (1 : ℝ)..2, ‖osc S u‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have h2 : (∫ u in (1 : ℝ)..2, ‖osc S u‖) = 1 := by
    simp only [norm_osc]
    norm_num
  linarith [h1, h2.le, h2.ge]

/-- The same bound in the weaker form `‖b1 S‖ ≤ 2`. -/
theorem norm_b1_le_two (S : ℝ) : ‖b1 S‖ ≤ 2 :=
  le_trans (norm_b1_le_one S) (by norm_num)

/-- The sharp-window bound `‖b1 S‖ ≤ 2/|S|` (one integration by parts). -/
theorem norm_b1_le {S : ℝ} (hS : S ≠ 0) : ‖b1 S‖ ≤ 2 / |S| := by
  have habs : (0 : ℝ) < |S| := abs_pos.mpr hS
  have hc : ‖((S : ℂ) * Complex.I)‖ = |S| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnum : ‖osc S 2 - osc S 1‖ ≤ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_osc, norm_osc]
    norm_num
  rw [le_div_iff₀ habs, b1_eq hS, norm_div, hc, div_mul_cancel₀ _ (ne_of_gt habs)]
  exact hnum

/-! ## 3. The exact split `σ̂_θ = b1 + ĉ_θ` for the smooth bump -/

/-- **§4 done correctly.**  Since `σ_θ ≡ 1` on `[1,2]`, the transform of `σ_θ` is the transform of
the sharp window plus the two collar integrals. -/
theorem sigmaHat_eq_b1_add_collar {θ S : ℝ} (hθ : 0 < θ) :
    sigmaHat θ S = b1 S
      + (∫ u in (1 - θ)..1, sigmaC θ u * osc S u)
      + (∫ u in (2 : ℝ)..(2 + θ), sigmaC θ u * osc S u) := by
  have hcont : Continuous fun u : ℝ => sigmaC θ u * osc S u := continuous_integrand θ S
  have hmid : (∫ u in (1 : ℝ)..2, sigmaC θ u * osc S u) = b1 S := by
    rw [b1]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Set.Icc (1 : ℝ) 2 := by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact hu
    simp only [sigmaC, sigma_eq_one hθ hu'.1 hu'.2, Complex.ofReal_one, one_mul]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (f := fun u : ℝ => sigmaC θ u * osc S u) (a := 1 - θ) (b := 1) (c := 2)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hadj3 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (f := fun u : ℝ => sigmaC θ u * osc S u) (a := 1 - θ) (b := 2) (c := 2 + θ)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  simp only [sigmaHat]
  rw [← hadj3, ← hadj1, hmid]
  ring

/-- The left collar integral has modulus at most `θ`. -/
theorem norm_collar_le {θ S : ℝ} (hθ : 0 < θ) :
    ‖∫ u in (1 - θ)..1, sigmaC θ u * osc S u‖ ≤ θ := by
  have h : ‖∫ u in (1 - θ)..1, sigmaC θ u * osc S u‖ ≤ 1 * |1 - (1 - θ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => by
      rw [norm_mul, norm_osc, mul_one]
      exact norm_sigmaC_le_one θ u)
  rw [one_mul, show (1 : ℝ) - (1 - θ) = θ by ring, abs_of_pos hθ] at h
  exact h

/-- The right collar integral has modulus at most `θ`. -/
theorem norm_collar_le_right {θ S : ℝ} (hθ : 0 < θ) :
    ‖∫ u in (2 : ℝ)..(2 + θ), sigmaC θ u * osc S u‖ ≤ θ := by
  have h : ‖∫ u in (2 : ℝ)..(2 + θ), sigmaC θ u * osc S u‖ ≤ 1 * |2 + θ - 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => by
      rw [norm_mul, norm_osc, mul_one]
      exact norm_sigmaC_le_one θ u)
  rw [one_mul, show (2 : ℝ) + θ - 2 = θ by ring, abs_of_pos hθ] at h
  exact h

/-- Both collar integrals together have modulus at most `2θ`. -/
theorem norm_collar_pair_le {θ S : ℝ} (hθ : 0 < θ) :
    ‖(∫ u in (1 - θ)..1, sigmaC θ u * osc S u)
      + (∫ u in (2 : ℝ)..(2 + θ), sigmaC θ u * osc S u)‖ ≤ 2 * θ := by
  refine le_trans (norm_add_le _ _) ?_
  have h1 := norm_collar_le (S := S) hθ
  have h2 := norm_collar_le_right (S := S) hθ
  linarith

/-! ## 4. The rescaled `[T,2T]` window -/

lemma osc_mul (S T t : ℝ) : osc S (T * t) = osc (T * S) t := by
  simp only [osc]
  congr 1
  push_cast
  ring

lemma b1_zero : b1 0 = 1 := by
  have h : b1 0 = ∫ u in (1 : ℝ)..2, (1 : ℂ) := by
    rw [b1]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp [osc]
  rw [h, intervalIntegral.integral_const]
  norm_num

/-- **The window integral over `[T,2T]` is `T` times the transform of the sharp window.** -/
theorem windowIntegral_eq {T S : ℝ} (hT : 0 < T) :
    ∫ t in T..(2 * T), osc S t = (T : ℂ) * b1 (T * S) := by
  rcases eq_or_ne S 0 with rfl | hS
  · have hfun : (fun t : ℝ => osc (0 : ℝ) t) = fun _ => (1 : ℂ) := by
      funext t
      simp [osc]
    have h1 : (∫ t in T..(2 * T), osc 0 t) = (T : ℂ) := by
      rw [hfun, intervalIntegral.integral_const]
      have h2T : (2 * T - T : ℝ) = T := by ring
      rw [h2T]
      simp
    rw [h1, mul_zero, b1_zero, mul_one]
  · have hTS : T * S ≠ 0 := mul_ne_zero (ne_of_gt hT) hS
    have e1 : osc S (2 * T) = osc (T * S) 2 := by
      rw [mul_comm (2 : ℝ) T]
      exact osc_mul S T 2
    have e2 : osc S T = osc (T * S) 1 := by
      simpa using osc_mul S T 1
    rw [integral_osc hS T (2 * T), b1_eq hTS, e1, e2]
    have hTS' : ((T * S : ℝ) : ℂ) = (T : ℂ) * (S : ℂ) := by push_cast; ring
    rw [hTS']
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hT
    have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS
    field_simp

/-- The sharp-window bound `‖∫_T^{2T} e^{iSt} dt‖ ≤ T` (trivial). -/
theorem norm_windowIntegral_le {T S : ℝ} (hT : 0 < T) :
    ‖∫ t in T..(2 * T), osc S t‖ ≤ T := by
  rw [windowIntegral_eq hT, norm_mul]
  have hTnorm : ‖(T : ℂ)‖ = T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [hTnorm]
  nlinarith [norm_b1_le_one (T * S), hT]

/-- The sharp-window bound `‖∫_T^{2T} e^{iSt} dt‖ ≤ 2/|S|` (one integration by parts). -/
theorem norm_windowIntegral_le' {T S : ℝ} (hT : 0 < T) (hS : S ≠ 0) :
    ‖∫ t in T..(2 * T), osc S t‖ ≤ 2 / |S| := by
  rw [windowIntegral_eq hT, norm_mul]
  have hTnorm : ‖(T : ℂ)‖ = T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [hTnorm]
  have hTS : T * S ≠ 0 := mul_ne_zero (ne_of_gt hT) hS
  have h2 : T * (2 / |T * S|) = 2 / |S| := by
    rw [abs_mul, abs_of_pos hT]
    field_simp
  rw [← h2]
  exact mul_le_mul_of_nonneg_left (norm_b1_le hTS) (le_of_lt hT)

/-- **§4 as an identity, with the collar kept explicit.** -/
theorem windowIntegral_split {θ T S : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
    ∫ t in T..(2 * T), osc S t = (T : ℂ) * (sigmaHat θ (T * S)
      - (∫ u in (1 - θ)..1, sigmaC θ u * osc (T * S) u)
      - (∫ u in (2 : ℝ)..(2 + θ), sigmaC θ u * osc (T * S) u)) := by
  rw [windowIntegral_eq hT]
  have hsplit := sigmaHat_eq_b1_add_collar (θ := θ) (S := T * S) hθ
  rw [hsplit]
  ring


/-! ## 5. The specific `η`, evaluated: it jumps at `u = 1`

The attempted construction is

`φ₁(u) = Ψ((u−1+θ)/(θ/2))·(1 − Ψ((u−1+θ/2)/(θ/2)))`,  `φ₂(u) = φ₁(3−u)`,  `ρ = φ₁ + φ₂`,
`η = 1_[1,2] + ρ`.

`φ₁` is supported on `[1−θ,1]` and returns to `0` at `u = 1`, so `η` tends to `0` as `u → 1⁻`
while `η(1) = 1`; `η` is therefore not `C^∞`, and the bound `|η̂(ξ)| ≤ Cθ⁻²|ξ|⁻³` fails (the jump
by itself makes `η̂(ξ) ≍ 1/|ξ|`).  The lemma below evaluates both sides exactly. -/

/-- `φ₁`. -/
def phi1 (θ u : ℝ) : ℝ :=
  Real.smoothTransition ((u - 1 + θ) / (θ / 2)) *
    (1 - Real.smoothTransition ((u - 1 + θ / 2) / (θ / 2)))

/-- `ρ = φ₁ + φ₂`, `φ₂(u) = φ₁(3−u)`. -/
def rhoN (θ u : ℝ) : ℝ := phi1 θ u + phi1 θ (3 - u)

/-- `η = 1_[1,2] + ρ`. -/
def etaN (θ u : ℝ) : ℝ := win u + rhoN θ u

/-- `φ₁` vanishes at the right end `u = 1` of its collar. -/
lemma phi1_eq_zero_of_arg {θ u : ℝ} (h : 1 ≤ (u - 1 + θ / 2) / (θ / 2)) : phi1 θ u = 0 := by
  unfold phi1
  rw [Real.smoothTransition.one_of_one_le h]
  ring

/-- **The jump of `η` at `u = 1`.**  For `0 < θ`,
`η(1 − θ/4) = 1 − Ψ(1/2) < 1 = η(1)`, so `η` is not continuous at `1`. -/
theorem etaN_jump {θ : ℝ} (hθ : 0 < θ) : etaN θ (1 - θ / 4) < etaN θ 1 := by
  have hθ2 : (0:ℝ) < θ / 2 := by linarith
  have hw0 : win (1 - θ / 4) = 0 := by
    refine win_of_notMem ?_
    intro h
    have h1 : (1:ℝ) ≤ 1 - θ / 4 := h.1
    linarith
  have hA : phi1 θ (1 - θ / 4) = 1 - Real.smoothTransition (1 / 2 : ℝ) := by
    unfold phi1
    have e1 : ((1 - θ / 4) - 1 + θ) / (θ / 2) = 3 / 2 := by field_simp; ring
    have e2 : ((1 - θ / 4) - 1 + θ / 2) / (θ / 2) = 1 / 2 := by field_simp; ring
    rw [e1, e2, Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 3 / 2)]
    ring
  have hB : phi1 θ (3 - (1 - θ / 4)) = 0 := by
    refine phi1_eq_zero_of_arg ?_
    rw [le_div_iff₀ hθ2]
    linarith
  have hC : phi1 θ 1 = 0 := by
    refine phi1_eq_zero_of_arg ?_
    rw [le_div_iff₀ hθ2]
    linarith
  have hD : phi1 θ (3 - 1) = 0 := by
    refine phi1_eq_zero_of_arg ?_
    rw [le_div_iff₀ hθ2]
    linarith
  have hlt : Real.smoothTransition (1 / 2 : ℝ) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  have hpos : (0:ℝ) < Real.smoothTransition (1 / 2 : ℝ) :=
    Real.smoothTransition.pos_of_pos (by norm_num)
  unfold etaN rhoN
  rw [hw0, win_one, hA, hB, hC, hD]
  have h1 : (0:ℝ) + (1 - Real.smoothTransition (1 / 2 : ℝ) + 0) = 1 - Real.smoothTransition (1/2) := by
    ring
  have h2 : (1:ℝ) + (0 + 0) = 1 := by ring
  rw [h1, h2]
  linarith [hlt, hpos]

end D4
