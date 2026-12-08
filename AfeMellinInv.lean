import AfeMellin

/-!
# AFE, piece P2: Mellin inversion of `Φ` on both sides of the pole

With `MΦ = D4.AFE.MPhi` (P1, `AfeMellin.lean`):

* `mellinInv_MPhi_pos`: for `σ > 0` and `y > 0`, `mellinInv σ MΦ y = Φ(y)`;
* `mellinInv_MPhi_neg`: for `c < 0` and `y > 0`, `mellinInv c MΦ y = Φ(y) − 1`.

At `y = 1` the two vertical integrals differ by `1`.  That is the "residue" of `MΦ` at `0`, obtained
here with no contour argument.  Along the way, `MPhi_vertical_bound` gives
`‖MΦ(σ+iτ)‖ (1+τ²)^k ≤ C` on every vertical line `σ ≠ 0`, and `integrable_MPhi_vertical` follows.
-/

open MeasureTheory Set Filter Topology Asymptotics Complex

noncomputable section

namespace D4.AFE

lemma vertical_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) : (σ : ℂ) + τ * I ≠ 0 := by
  intro h
  apply hσ
  have := congrArg Complex.re h
  simpa using this

lemma vertical_im (σ τ : ℝ) : ((σ : ℂ) + τ * I).im = τ := by simp

lemma vertical_re (σ τ : ℝ) : ((σ : ℂ) + τ * I).re = σ := by simp

lemma continuous_MPhi_vertical {σ : ℝ} (hσ : σ ≠ 0) :
    Continuous fun τ : ℝ => MPhi (σ + τ * I) := by
  rw [continuous_iff_continuousAt]
  intro τ
  exact ContinuousAt.comp (g := MPhi) (f := fun τ : ℝ => (σ : ℂ) + τ * I)
    (differentiableAt_MPhi (vertical_ne_zero hσ τ)).continuousAt (by fun_prop)

/-- **`MΦ` on a vertical line decays faster than any power**: for `σ ≠ 0` and `k : ℕ`,
`‖MΦ(σ+iτ)‖ (1+τ²)^k` is bounded. -/
theorem MPhi_vertical_bound {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, ‖MPhi (σ + τ * I)‖ * (1 + τ ^ 2) ^ k ≤ C := by
  obtain ⟨C₀, hC₀, hdec⟩ := MPhi_decay (2 * k) σ
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_MPhi_vertical hσ).continuousOn
  refine ⟨max (2 ^ k * C₀) (max B 0 * 2 ^ k), by positivity, fun τ => ?_⟩
  rcases le_or_gt |τ| 1 with h | h
  · have hτ : τ ∈ Icc (-1 : ℝ) 1 := abs_le.1 h
    have h1 : ‖MPhi (σ + τ * I)‖ ≤ max B 0 := le_trans (hB τ hτ) (le_max_left _ _)
    have hsq : τ ^ 2 ≤ 1 := by
      have := sq_abs τ
      nlinarith [abs_nonneg τ]
    have h2 : (1 + τ ^ 2) ^ k ≤ 2 ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc ‖MPhi (σ + τ * I)‖ * (1 + τ ^ 2) ^ k ≤ max B 0 * 2 ^ k :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ _ := le_max_right _ _
  · have him : 1 ≤ |((σ : ℂ) + τ * I).im| := by rw [vertical_im]; linarith
    have hd := hdec _ (le_of_eq (vertical_re σ τ)) him
    rw [vertical_im] at hd
    have hτpos : 0 < |τ| ^ (2 * k) := by positivity
    have hsq : 1 ≤ τ ^ 2 := by
      have := sq_abs τ
      nlinarith [abs_nonneg τ]
    have h2 : (1 + τ ^ 2) ^ k ≤ 2 ^ k * |τ| ^ (2 * k) := by
      rw [pow_mul, sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    calc ‖MPhi (σ + τ * I)‖ * (1 + τ ^ 2) ^ k
        ≤ C₀ / |τ| ^ (2 * k) * (2 ^ k * |τ| ^ (2 * k)) :=
          mul_le_mul hd h2 (by positivity) (by positivity)
      _ = 2 ^ k * C₀ := by field_simp
      _ ≤ _ := le_max_left _ _

/-- `τ ↦ MΦ(σ+iτ)` is integrable for `σ ≠ 0`. -/
theorem integrable_MPhi_vertical {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable fun τ : ℝ => MPhi (σ + τ * I) := by
  obtain ⟨C, _, hC⟩ := MPhi_vertical_bound hσ 1
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_MPhi_vertical hσ).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  have h := hC τ
  rw [pow_one] at h
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  exact h

/-! ## Mellin convergence -/

lemma mellinConvergent_Phi {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent (fun x : ℝ => (Phi x : ℂ)) σ := by
  refine mellinConvergent_of_isBigO_rpow (a := σ + 1) (b := 0)
    (PhiC_continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi) ?_
    (by rw [Complex.ofReal_re]; linarith) ?_ (by rw [Complex.ofReal_re]; linarith)
  · have : (fun x : ℝ => (Phi x : ℂ)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      simp [Phi_eq_zero hx]
    exact this.trans_isBigO (isBigO_zero _ _)
  · have : (fun x : ℝ => (Phi x : ℂ)) =ᶠ[𝓝[>] 0] fun _ => (1 : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with x hx
      simp [Phi_eq_one_of_le (le_of_lt (show x < 1 from hx))]
    refine this.trans_isBigO ?_
    simp only [neg_zero, Real.rpow_zero]
    exact isBigO_const_const (1 : ℂ) one_ne_zero _

lemma mellinConvergent_Phi_sub_one {c : ℝ} (hc : c < 0) :
    MellinConvergent (fun x : ℝ => (Phi x : ℂ) - 1) c := by
  refine mellinConvergent_of_isBigO_rpow (a := 0) (b := c - 1)
    ((PhiC_continuous.sub continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    ?_ (by rw [Complex.ofReal_re]; linarith) ?_ (by rw [Complex.ofReal_re]; linarith)
  · have : (fun x : ℝ => (Phi x : ℂ) - 1) =ᶠ[atTop] fun _ => (-1 : ℂ) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      simp [Phi_eq_zero hx]
    refine this.trans_isBigO ?_
    simp only [neg_zero, Real.rpow_zero]
    exact isBigO_const_const (-1 : ℂ) one_ne_zero _
  · have : (fun x : ℝ => (Phi x : ℂ) - 1) =ᶠ[𝓝[>] 0] fun _ => (0 : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with x hx
      simp [Phi_eq_one_of_le (le_of_lt (show x < 1 from hx))]
    exact this.trans_isBigO (isBigO_zero _ _)

/-! ## Two-sided Mellin inversion -/

/-- **Mellin inversion on the right of the pole**: `mellinInv σ MΦ y = Φ(y)` for `σ, y > 0`. -/
theorem mellinInv_MPhi_pos {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    mellinInv σ MPhi y = (Phi y : ℂ) := by
  have hline : ∀ τ : ℝ, mellin (fun x : ℝ => (Phi x : ℂ)) (σ + τ * I) = MPhi (σ + τ * I) :=
    fun τ => mellin_Phi (by rw [vertical_re]; exact hσ)
  have heq : mellinInv σ MPhi y = mellinInv σ (mellin fun x : ℝ => (Phi x : ℂ)) y := by
    unfold mellinInv
    simp_rw [hline]
  rw [heq]
  refine mellinInv_mellin_eq σ _ hy (mellinConvergent_Phi hσ) ?_ PhiC_continuous.continuousAt
  unfold VerticalIntegrable
  simp_rw [hline]
  exact integrable_MPhi_vertical hσ.ne'

/-- **Mellin inversion on the left of the pole**: `mellinInv c MΦ y = Φ(y) − 1` for `c < 0 < y`. -/
theorem mellinInv_MPhi_neg {c : ℝ} (hc : c < 0) {y : ℝ} (hy : 0 < y) :
    mellinInv c MPhi y = (Phi y : ℂ) - 1 := by
  have hline : ∀ τ : ℝ,
      mellin (fun x : ℝ => (Phi x : ℂ) - 1) (c + τ * I) = MPhi (c + τ * I) :=
    fun τ => mellin_Phi_sub_one (by rw [vertical_re]; exact hc)
  have heq : mellinInv c MPhi y = mellinInv c (mellin fun x : ℝ => (Phi x : ℂ) - 1) y := by
    unfold mellinInv
    simp_rw [hline]
  rw [heq]
  refine mellinInv_mellin_eq c _ hy (mellinConvergent_Phi_sub_one hc) ?_
    (PhiC_continuous.sub continuous_const).continuousAt
  unfold VerticalIntegrable
  simp_rw [hline]
  exact integrable_MPhi_vertical hc.ne

end D4.AFE

#print axioms D4.AFE.MPhi_vertical_bound
#print axioms D4.AFE.integrable_MPhi_vertical
#print axioms D4.AFE.mellinInv_MPhi_pos
#print axioms D4.AFE.mellinInv_MPhi_neg
