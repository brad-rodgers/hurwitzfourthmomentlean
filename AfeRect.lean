import Mathlib

/-!
# AFE, piece P9 (part 1): a contour shift with one excluded box

Let `g` be holomorphic on the closed strip `c ≤ Re w ≤ σ`, except
possibly inside the open box `(c,σ) × (y₁,y₂)`.  Suppose `g` is integrable on the two boundary lines,
uniformly small on far horizontal segments, and bounded by `K` on the boundary of the box.  Then

`‖∫ g(σ+iτ) dτ − ∫ g(c+iτ) dτ‖ ≤ K (2(σ−c) + 2(y₂−y₁))`   (`vertical_diff_bound`).

Proof: Mathlib's rectangle Cauchy theorem on the two bands above and below the box, the additivity
of the boundary integral, and the limit of tall rectangles.  No residue theorem is used.
-/

open Complex MeasureTheory Filter Topology Set

noncomputable section

namespace D4.AFE

/-- The boundary integral of the rectangle `[c,σ] × [ya,yb]`, in Mathlib's orientation. -/
def rectBd (g : ℂ → ℂ) (c σ ya yb : ℝ) : ℂ :=
  (∫ x in c..σ, g (x + ya * I)) - (∫ x in c..σ, g (x + yb * I))
    + I * (∫ y in ya..yb, g (σ + y * I)) - I * (∫ y in ya..yb, g (c + y * I))

lemma rectBd_eq_zero {g : ℂ → ℂ} {c σ ya yb : ℝ} (hcσ : c ≤ σ) (hy : ya ≤ yb)
    (hd : ∀ w : ℂ, c ≤ w.re → w.re ≤ σ → ya ≤ w.im → w.im ≤ yb → DifferentiableAt ℂ g w) :
    rectBd g c σ ya yb = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((c : ℂ) + ya * I) ((σ : ℂ) + yb * I) ?_
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
    simpa [rectBd] using h
  · intro w hw
    rw [mem_reProdIm] at hw
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, uIcc_of_le hcσ, uIcc_of_le hy, mem_Icc] at hw
    exact (hd w hw.1.1 hw.1.2 hw.2.1 hw.2.2).differentiableWithinAt

lemma rectBd_add {g : ℂ → ℂ} {c σ : ℝ} (hσ : Continuous fun y : ℝ => g (σ + y * I))
    (hc : Continuous fun y : ℝ => g (c + y * I)) (ya yb yc : ℝ) :
    rectBd g c σ ya yb + rectBd g c σ yb yc = rectBd g c σ ya yc := by
  unfold rectBd
  rw [← intervalIntegral.integral_add_adjacent_intervals (hσ.intervalIntegrable ya yb)
      (hσ.intervalIntegrable yb yc),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ya yb)
      (hc.intervalIntegrable yb yc)]
  ring

/-- **Contour shift past an excluded box.** -/
theorem vertical_diff_bound {g : ℂ → ℂ} {c σ y₁ y₂ K T₀ : ℝ} (hcσ : c ≤ σ) (hy : y₁ ≤ y₂)
    (hd : ∀ w : ℂ, c ≤ w.re → w.re ≤ σ → (w.re = c ∨ w.re = σ ∨ w.im ≤ y₁ ∨ y₂ ≤ w.im) →
      DifferentiableAt ℂ g w)
    (hiσ : Integrable fun τ : ℝ => g (σ + τ * I)) (hic : Integrable fun τ : ℝ => g (c + τ * I))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hgB : ∀ T, T₀ ≤ T → ∀ x : ℝ, c ≤ x → x ≤ σ →
      ‖g (x + T * I)‖ ≤ B T ∧ ‖g (x + (-T) * I)‖ ≤ B T)
    (hK : ∀ w : ℂ, c ≤ w.re → w.re ≤ σ → y₁ ≤ w.im → w.im ≤ y₂ →
      (w.re = c ∨ w.re = σ ∨ w.im = y₁ ∨ w.im = y₂) → ‖g w‖ ≤ K) :
    ‖(∫ τ : ℝ, g (σ + τ * I)) - ∫ τ : ℝ, g (c + τ * I)‖ ≤ K * (2 * (σ - c) + 2 * (y₂ - y₁)) := by
  have hline : ∀ x : ℝ, (x = c ∨ x = σ) → Continuous fun y : ℝ => g (x + y * I) := by
    intro x hx
    rw [continuous_iff_continuousAt]
    intro y
    have hre : ((x : ℂ) + y * I).re = x := by simp
    refine ContinuousAt.comp (g := g) (f := fun y : ℝ => (x : ℂ) + y * I) ?_ (by fun_prop)
    refine (hd _ ?_ ?_ ?_).continuousAt
    · rw [hre]; rcases hx with h | h <;> linarith
    · rw [hre]; rcases hx with h | h <;> linarith
    · rw [hre]; rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hcσc := hline σ (Or.inr rfl)
  have hccc := hline c (Or.inl rfl)
  -- tall rectangles reduce to the box
  have hR : ∀ T, max |y₁| |y₂| + 1 ≤ T → rectBd g c σ (-T) T = rectBd g c σ y₁ y₂ := by
    intro T hT
    have h1 : -T ≤ y₁ := by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|]
    have h2 : y₂ ≤ T := by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|]
    have hlow : rectBd g c σ (-T) y₁ = 0 :=
      rectBd_eq_zero hcσ h1 fun w h1 h2 _ h4 => hd w h1 h2 (Or.inr (Or.inr (Or.inl h4)))
    have hhigh : rectBd g c σ y₂ T = 0 :=
      rectBd_eq_zero hcσ h2 fun w h1 h2 h3 _ => hd w h1 h2 (Or.inr (Or.inr (Or.inr h3)))
    rw [← rectBd_add hcσc hccc (-T) y₁ T, ← rectBd_add hcσc hccc y₁ y₂ T, hlow, hhigh]
    ring
  -- the limit of tall rectangles
  have hH1 : Tendsto (fun T : ℝ => ∫ x in c..σ, g (x + (-T) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hB.mul_const |σ - c|)
    filter_upwards [eventually_ge_atTop T₀] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hcσ] at hx
    exact (hgB T hT x hx.1.le hx.2).2
  have hH2 : Tendsto (fun T : ℝ => ∫ x in c..σ, g (x + T * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hB.mul_const |σ - c|)
    filter_upwards [eventually_ge_atTop T₀] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hcσ] at hx
    exact (hgB T hT x hx.1.le hx.2).1
  have hVσ := intervalIntegral_tendsto_integral hiσ tendsto_neg_atTop_atBot tendsto_id
  have hVc := intervalIntegral_tendsto_integral hic tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun T : ℝ => rectBd g c σ (-T) T) atTop
      (𝓝 (0 - 0 + I * (∫ τ : ℝ, g (σ + τ * I)) - I * ∫ τ : ℝ, g (c + τ * I))) := by
    unfold rectBd
    push_cast
    exact ((hH1.sub hH2).add (hVσ.const_mul I)).sub (hVc.const_mul I)
  have hconst : Tendsto (fun T : ℝ => rectBd g c σ (-T) T) atTop (𝓝 (rectBd g c σ y₁ y₂)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max |y₁| |y₂| + 1)] with T hT
    exact (hR T hT).symm
  have heq := tendsto_nhds_unique hlim hconst
  -- bound the box
  have hb1 : ‖∫ x in c..σ, g (x + y₁ * I)‖ ≤ K * |σ - c| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hcσ] at hx
    exact hK _ (by simp; linarith [hx.1]) (by simp; linarith [hx.2]) (by simp) (by simp; linarith)
      (Or.inr (Or.inr (Or.inl (by simp))))
  have hb2 : ‖∫ x in c..σ, g (x + y₂ * I)‖ ≤ K * |σ - c| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hcσ] at hx
    exact hK _ (by simp; linarith [hx.1]) (by simp; linarith [hx.2]) (by simp; linarith) (by simp)
      (Or.inr (Or.inr (Or.inr (by simp))))
  have hb3 : ‖∫ y in y₁..y₂, g (σ + y * I)‖ ≤ K * |y₂ - y₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy' => ?_
    rw [uIoc_of_le hy] at hy'
    exact hK _ (by simp; linarith) (by simp) (by simp; linarith [hy'.1]) (by simp; linarith [hy'.2])
      (Or.inr (Or.inl (by simp)))
  have hb4 : ‖∫ y in y₁..y₂, g (c + y * I)‖ ≤ K * |y₂ - y₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy' => ?_
    rw [uIoc_of_le hy] at hy'
    exact hK _ (by simp) (by simp; linarith) (by simp; linarith [hy'.1]) (by simp; linarith [hy'.2])
      (Or.inl (by simp))
  have hbox : ‖rectBd g c σ y₁ y₂‖ ≤ K * (2 * (σ - c) + 2 * (y₂ - y₁)) := by
    unfold rectBd
    have e1 := norm_sub_le ((∫ x in c..σ, g (x + y₁ * I)) - (∫ x in c..σ, g (x + y₂ * I))
      + I * (∫ y in y₁..y₂, g (σ + y * I))) (I * (∫ y in y₁..y₂, g (c + y * I)))
    have e2 := norm_add_le ((∫ x in c..σ, g (x + y₁ * I)) - (∫ x in c..σ, g (x + y₂ * I)))
      (I * (∫ y in y₁..y₂, g (σ + y * I)))
    have e3 := norm_sub_le (∫ x in c..σ, g (x + y₁ * I)) (∫ x in c..σ, g (x + y₂ * I))
    rw [norm_mul, norm_I, one_mul] at e1 e2
    rw [abs_of_nonneg (by linarith)] at hb1 hb2
    rw [abs_of_nonneg (by linarith)] at hb3 hb4
    linarith
  have hfin : ‖(∫ τ : ℝ, g (σ + τ * I)) - ∫ τ : ℝ, g (c + τ * I)‖ = ‖rectBd g c σ y₁ y₂‖ := by
    rw [← heq, show (0 : ℂ) - 0 + I * (∫ τ : ℝ, g (σ + τ * I)) - I * (∫ τ : ℝ, g (c + τ * I))
        = I * ((∫ τ : ℝ, g (σ + τ * I)) - ∫ τ : ℝ, g (c + τ * I)) by ring,
      norm_mul, norm_I, one_mul]
  rw [hfin]
  exact hbox

end D4.AFE

#print axioms D4.AFE.vertical_diff_bound
