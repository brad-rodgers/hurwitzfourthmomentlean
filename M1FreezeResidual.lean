import M1Freeze

set_option maxHeartbeats 1000000

/-!
# `D4.FreezeResidual` from `Lemma3`

The one-step freezing inequality of `M1Freeze.lean`, proved from the tree's assumed `Lemma3`
(via `D4.meanSq_const_coeff`, the constant-coefficient mean value theorem for every `N`).

Route: *without* any Tonelli on a rectangle in the form that defeated the
previous attempt — the swap used is `MeasureTheory.intervalIntegral_integral_swap` for a
continuous integrand with an explicit constant bound:

* `f n t - f n (aT) = ∫_{aT}^{t} (f n)'` by the fundamental theorem of calculus;
* Cauchy–Schwarz in the integral: `‖E t‖² ≤ (t - aT) ∫_{s=aT}^{t} ‖H(s,t)‖² ds`;
* `integral_mono_interval` enlarges `∫_{aT}^{t}` to `∫_{aT}^{bT}`, so the bound is independent
  of `t` up to the factor `(t - aT) ≤ (b-a)T`;
* the `t`-integral and the `s`-integral are swapped;
* for fixed `s` the inner integral in `t` is a constant-coefficient Dirichlet polynomial with
  coefficients `(f n)' s`, bounded by `Amp n / (aT)`: the mean value theorem gives
  `K₀((b-a)T + N) ∑_n ‖(f n)' s‖²`;
* `∫_{aT}^{bT} ‖(f n)' s‖² ≤ (b-a)T (Amp n / (aT))²`, and `(b-a)T ≤ aT` because `b ≤ 2a`.

No `sorry`, no new axiom.  The only hypothesis of the main theorem is `Lemma3`, which
`M1Freeze.lean` already takes as a hypothesis in `lemma4_corrected_of_freeze`.
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 1. `‖n^{-it}‖ = 1` -/

lemma norm_chiT_eq_one {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : ‖chiT n t‖ = 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n : ℂ)) = ((n : ℝ) : ℂ) := by push_cast; ring
  rw [chiT, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
  simp

/-! ## 2. Cauchy–Schwarz for the integral (restated from `M1FreezeFull.lean`, where it is
`private`, so it cannot be imported) -/

private lemma sq_integral_le_of_bound {h : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.uIoc a b)))
    (hbd : ∀ x ∈ Set.Icc a b, ‖h x‖ ≤ C) :
    (∫ x in a..b, h x) ^ 2 ≤ (b - a) * ∫ x in a..b, h x ^ 2 := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hltu : a < b := hlt
    haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
      rw [MeasureTheory.isFiniteMeasure_restrict]
      rw [Set.uIoc_of_le hab]
      exact measure_Ioc_lt_top.ne
    have hI1 : Integrable h (volume.restrict (Set.uIoc a b)) := by
      refine Integrable.of_bound hmeas C ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hbd x (Set.Ioc_subset_Icc_self hx)
    have hI2 : Integrable (fun x => h x ^ 2) (volume.restrict (Set.uIoc a b)) := by
      refine Integrable.of_bound (hmeas.pow 2) (C ^ 2) ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have hx' := hbd x (Set.Ioc_subset_Icc_self hx)
      have hsq : ‖h x‖ ^ 2 = h x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h x)), ← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx' 2
    set L : ℝ := b - a with hL
    have hLpos : 0 < L := by rw [hL]; linarith
    set A : ℝ := ∫ x in a..b, h x with hA
    set B : ℝ := ∫ x in a..b, h x ^ 2 with hB
    set c : ℝ := A / L with hc
    have hshift : ∀ x : ℝ, (h x - c) ^ 2 = h x ^ 2 - (2 * c) * h x + c ^ 2 := fun x => by ring
    have h1 : IntervalIntegrable (fun x => h x) volume a b := intervalIntegrable_iff.2 hI1
    have h2 : IntervalIntegrable (fun x => h x ^ 2) volume a b := intervalIntegrable_iff.2 hI2
    have h3 : IntervalIntegrable (fun x => (2 * c) * h x) volume a b := h1.const_mul _
    have h4 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b :=
      intervalIntegral.intervalIntegrable_const
    have hexp : (∫ x in a..b, (h x - c) ^ 2) = B - (2 * c) * A + c ^ 2 * L := by
      have e0 : ∀ x : ℝ, (h x - c) ^ 2 = h x ^ 2 - (2 * c) * h x + c ^ 2 := hshift
      simp only [e0]
      rw [intervalIntegral.integral_add (h2.sub h3) h4, intervalIntegral.integral_sub h2 h3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [hA, hB, hL, smul_eq_mul]
      try ring
    have hnn : 0 ≤ ∫ x in a..b, (h x - c) ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (μ := volume) hab (fun x => sq_nonneg _)
    have hkey : A ^ 2 ≤ B * L := by
      have h5 : 0 ≤ B - (2 * c) * A + c ^ 2 * L := by rw [← hexp]; exact hnn
      have hLc : L * c = A := by rw [hc]; field_simp
      have hmul : 0 ≤ L * (B - (2 * c) * A + c ^ 2 * L) := mul_nonneg hLpos.le h5
      nlinarith [hmul, hLc]
    calc A ^ 2 ≤ B * L := hkey
      _ = L * B := by ring
  · rw [← heq]; simp

private lemma norm_integral_sq_le {g : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.uIoc a b)))
    (hbd : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ C) :
    ‖∫ x in a..b, g x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖g x‖ ^ 2 := by
  have h1 : ‖∫ x in a..b, g x‖ ≤ ∫ x in a..b, ‖g x‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h2 : ‖∫ x in a..b, g x‖ ^ 2 ≤ (∫ x in a..b, ‖g x‖) ^ 2 := by
    have := norm_nonneg (∫ x in a..b, g x)
    nlinarith [h1, this, intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
      (fun x => norm_nonneg (g x))]
  have h3 := sq_integral_le_of_bound hab hmeas.norm (fun x hx => by simpa using hbd x hx)
  linarith [h2, h3]

/-! ## 3. Swapping the two interval integrals of a continuous bounded integrand -/

private lemma integral_integral_swap_cont {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    {A B C : ℝ} (hbd : ∀ s t, s ∈ Set.Icc A B → t ∈ Set.Icc A B → ‖F s t‖ ≤ C)
    (hAB : A ≤ B) :
    ∫ t in A..B, ∫ s in A..B, F s t = ∫ s in A..B, ∫ t in A..B, F s t := by
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc A B)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict]
    rw [Set.uIoc_of_le hAB]
    exact measure_Ioc_lt_top.ne
  haveI : IsFiniteMeasure ((volume.restrict (Set.uIoc A B)).prod
      (volume.restrict (Set.uIoc A B))) := inferInstance
  have hcont : Continuous (Function.uncurry fun t s => F s t) := by
    have hswap : Continuous fun p : ℝ × ℝ => (p.2, p.1) := by fun_prop
    exact hF.comp hswap
  have hint : Integrable (Function.uncurry fun t s => F s t)
      ((volume.restrict (Set.uIoc A B)).prod (volume.restrict (Set.uIoc A B))) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_uIoc)).2
      (Eventually.of_forall ?_)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simpa only [Function.uncurry_apply_pair] using hbd y x
      (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hAB] using hy))
      (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hAB] using hx))
  have h := MeasureTheory.intervalIntegral_integral_swap (μ := volume.restrict (Set.uIoc A B))
    (a := A) (b := B) (f := fun t s => F s t) hint
  simpa [Set.uIoc_of_le hAB, intervalIntegral.integral_of_le hAB] using h

/-! ## 4. Continuity in the parameter of an interval integral of a bounded continuous function -/

private lemma continuousOn_param_integral {F : ℝ → ℝ → ℝ} {A B C : ℝ} (hAB : A ≤ B)
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hbd : ∀ s t, s ∈ Set.Icc A B → t ∈ Set.Icc A B → ‖F s t‖ ≤ C) :
    ContinuousOn (fun t => ∫ s in A..B, F s t) (Set.Icc A B) := by
  rw [continuousOn_iff_continuous_restrict]
  have hFmeas : ∀ x : Set.Icc A B,
      AEStronglyMeasurable (fun s => F s (x : ℝ)) (volume.restrict (Set.uIoc A B)) := by
    intro x
    exact (hF.comp (by fun_prop : Continuous fun s : ℝ => (s, (x : ℝ)))).aestronglyMeasurable
  have hFbound : ∀ x : Set.Icc A B, ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ Set.uIoc A B → ‖F s (x : ℝ)‖ ≤ (fun _ : ℝ => C) s := by
    intro x
    refine Filter.Eventually.of_forall fun s hs => ?_
    exact hbd s (x : ℝ) (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hAB] using hs)) x.2
  have hInt : IntervalIntegrable (fun _ : ℝ => C) volume A B :=
    intervalIntegral.intervalIntegrable_const
  have hcont : ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ Set.uIoc A B → Continuous fun x : Set.Icc A B => F s (x : ℝ) := by
    refine Filter.Eventually.of_forall fun s _ => ?_
    exact hF.comp (continuous_const.prodMk continuous_subtype_val)
  simpa using intervalIntegral.continuous_of_dominated_interval hFmeas hFbound hInt hcont

end D4
namespace D4

/-! ## 5. The one-step freezing inequality, from `Lemma3` -/

theorem freezeResidual_of_lemma3 (hL3 : Lemma3) : FreezeResidual := by
  obtain ⟨K₀, hK₀pos, hMVT⟩ := meanSq_const_coeff hL3
  refine ⟨K₀, hK₀pos, ?_⟩
  intro a b ha hab hb2 T hT N Amp hAmp f hcont hC1 h0diff h1 h2
  set A : ℝ := a * T with hA
  set B : ℝ := b * T with hB
  set W : ℝ := (b - a) * T with hW
  have hApos : 0 < A := by rw [hA]; exact mul_pos ha hT
  have hAB : A < B := by rw [hA, hB]; exact mul_lt_mul_of_pos_right hab hT
  have hAleB : A ≤ B := hAB.le
  have hWpos : 0 < W := by rw [hW]; nlinarith
  have hWB : W = B - A := by rw [hW, hA, hB]; ring
  have hWA : W ≤ A := by rw [hW, hA]; nlinarith
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    simp
  -- derivative bound on the window
  have hgbd : ∀ n ∈ Finset.Icc 1 N, ∀ s ∈ Set.Icc A B, ‖deriv (f n) s‖ ≤ Amp n / A := by
    intro n hn s hs
    have hAn : 0 ≤ Amp n := hAmp n hn
    have hs0 : 0 < s := lt_of_lt_of_le hApos hs.1
    have h2s : s * ‖deriv (f n) s‖ ≤ Amp n := h2 n hn s (by simpa [hA, hB] using hs)
    have hle : ‖deriv (f n) s‖ ≤ Amp n / s := by
      rw [le_div_iff₀ hs0]
      calc ‖deriv (f n) s‖ * s = s * ‖deriv (f n) s‖ := by ring
        _ ≤ Amp n := h2s
    exact hle.trans (div_le_div_of_nonneg_left hAn hApos hs.1)
  -- the derivative polynomial and the frozen remainder
  set H : ℝ → ℝ → ℂ := fun s t => ∑ n ∈ Finset.Icc 1 N, deriv (f n) s * chiT n t with hH
  set E : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t with hE
  have hHcont2 : Continuous fun p : ℝ × ℝ => H p.1 p.2 := by
    rw [hH]
    refine continuous_finset_sum _ fun n hn => ?_
    exact ((hC1 n hn).comp continuous_fst).mul
      ((continuous_chiT (Finset.mem_Icc.1 hn).1).comp continuous_snd)
  have hHcont_s : ∀ t : ℝ, Continuous fun s : ℝ => H s t := by
    intro t
    rw [hH]
    refine continuous_finset_sum _ fun n hn => ?_
    exact (hC1 n hn).mul continuous_const
  have hEcont : Continuous E := by
    rw [hE]
    refine continuous_finset_sum _ fun n hn => ?_
    exact ((hcont n hn).sub continuous_const).mul (continuous_chiT (Finset.mem_Icc.1 hn).1)
  have hsumA : 0 ≤ ∑ n ∈ Finset.Icc 1 N, Amp n / A :=
    Finset.sum_nonneg fun n hn => div_nonneg (hAmp n hn) hApos.le
  have hHbd : ∀ s ∈ Set.Icc A B, ∀ t ∈ Set.Icc A B,
      ‖H s t‖ ≤ ∑ n ∈ Finset.Icc 1 N, Amp n / A := by
    intro s hs t ht
    rw [hH]
    calc ‖∑ n ∈ Finset.Icc 1 N, deriv (f n) s * chiT n t‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖deriv (f n) s * chiT n t‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, ‖deriv (f n) s‖ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [norm_mul, norm_chiT_eq_one (Finset.mem_Icc.1 hn).1, mul_one]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Amp n / A := Finset.sum_le_sum fun n hn => hgbd n hn s hs
  -- FTC: the increment is the integral of the derivative
  have hG : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc A B,
      f n t - f n A = ∫ s in A..t, deriv (f n) s := by
    intro n hn t ht
    have hderiv : ∀ x ∈ Set.uIcc A t, DifferentiableAt ℝ (f n) x := by
      intro x hx
      rw [Set.uIcc_of_le ht.1] at hx
      exact h0diff n hn x (by simpa [hA, hB] using Set.Icc_subset_Icc le_rfl ht.2 hx)
    have hint : IntervalIntegrable (deriv (f n)) volume A t := (hC1 n hn).intervalIntegrable A t
    exact (intervalIntegral.integral_deriv_eq_sub (a := A) (b := t) hderiv hint).symm
  have hEeq : ∀ t ∈ Set.Icc A B, E t = ∫ s in A..t, H s t := by
    intro t ht
    calc E t = ∑ n ∈ Finset.Icc 1 N, ∫ s in A..t, deriv (f n) s * chiT n t := by
          rw [hE]
          exact Finset.sum_congr rfl fun n hn => by
            rw [hG n hn t ht, intervalIntegral.integral_mul_const]
      _ = ∫ s in A..t, ∑ n ∈ Finset.Icc 1 N, deriv (f n) s * chiT n t := by
          rw [intervalIntegral.integral_finset_sum]
          exact fun n hn => ((hC1 n hn).mul continuous_const).intervalIntegrable A t
      _ = ∫ s in A..t, H s t := by rw [hH]
  -- Cauchy–Schwarz in the integral
  have hCS : ∀ t ∈ Set.Icc A B, ‖E t‖ ^ 2 ≤ (t - A) * ∫ s in A..t, ‖H s t‖ ^ 2 := by
    intro t ht
    have h := norm_integral_sq_le (g := fun s => H s t)
      (C := ∑ n ∈ Finset.Icc 1 N, Amp n / A) ht.1 (hHcont_s t).aestronglyMeasurable
      (fun s hs => hHbd s (Set.Icc_subset_Icc le_rfl ht.2 hs) t ht)
    rw [hEeq t ht]
    exact h
  -- enlarge the inner integral to the whole window
  have hmono_t : ∀ t ∈ Set.Icc A B, (∫ s in A..t, ‖H s t‖ ^ 2) ≤ ∫ s in A..B, ‖H s t‖ ^ 2 := by
    intro t ht
    refine intervalIntegral.integral_mono_interval (c := A) (d := B) le_rfl ht.1 ht.2 ?_ ?_
    · exact Filter.Eventually.of_forall fun x => by positivity
    · exact ((hHcont_s t).norm.pow 2).intervalIntegrable A B
  have hpt : ∀ t ∈ Set.Icc A B, ‖E t‖ ^ 2 ≤ W * ∫ s in A..B, ‖H s t‖ ^ 2 := by
    intro t ht
    have h1' : t - A ≤ W := by rw [hWB]; linarith [ht.2]
    have h2' : 0 ≤ ∫ s in A..t, ‖H s t‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall ht.1 fun x => by positivity
    exact (hCS t ht).trans (mul_le_mul h1' (hmono_t t ht) h2' hWpos.le)
  -- continuity of the two parametric integrals
  have hbnd2 : ∀ s t : ℝ, s ∈ Set.Icc A B → t ∈ Set.Icc A B →
      ‖‖H s t‖ ^ 2‖ ≤ (∑ n ∈ Finset.Icc 1 N, Amp n / A) ^ 2 := by
    intro s t hs ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hHbd s hs t ht) 2
  have hsqcont : Continuous fun p : ℝ × ℝ => ‖H p.1 p.2‖ ^ 2 := hHcont2.norm.pow 2
  have hPsiCont : ContinuousOn (fun t : ℝ => ∫ s in A..B, ‖H s t‖ ^ 2) (Set.Icc A B) :=
    continuousOn_param_integral (F := fun s t => ‖H s t‖ ^ 2) hAleB hsqcont hbnd2
  have hHcont2' : Continuous fun p : ℝ × ℝ => H p.2 p.1 := by
    rw [hH]
    refine continuous_finset_sum _ fun n hn => ?_
    exact ((hC1 n hn).comp continuous_snd).mul
      ((continuous_chiT (Finset.mem_Icc.1 hn).1).comp continuous_fst)
  have hsqcont' : Continuous fun p : ℝ × ℝ => ‖H p.2 p.1‖ ^ 2 := hHcont2'.norm.pow 2
  have hXiCont : ContinuousOn (fun s : ℝ => ∫ t in A..B, ‖H s t‖ ^ 2) (Set.Icc A B) := by
    exact continuousOn_param_integral (F := fun t s => ‖H s t‖ ^ 2) hAleB hsqcont' (by
      intro s t hs ht
      exact hbnd2 t s ht hs)
  have hPsiCont' : ContinuousOn (fun t : ℝ => ∫ s in A..B, ‖H s t‖ ^ 2) (Set.uIcc A B) := by
    rwa [Set.uIcc_of_le hAleB]
  have hXiCont' : ContinuousOn (fun s : ℝ => ∫ t in A..B, ‖H s t‖ ^ 2) (Set.uIcc A B) := by
    rwa [Set.uIcc_of_le hAleB]
  -- integrate the pointwise bound in t
  have hstep1 : (∫ t in A..B, ‖E t‖ ^ 2) ≤ ∫ t in A..B, W * ∫ s in A..B, ‖H s t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hAleB ?_ ?_ hpt
    · exact (hEcont.norm.pow 2).intervalIntegrable A B
    · exact (hPsiCont'.intervalIntegrable (μ := volume) (a := A) (b := B)).const_mul W
  -- swap the two integrals
  have hswap : (∫ t in A..B, ∫ s in A..B, ‖H s t‖ ^ 2)
      = ∫ s in A..B, ∫ t in A..B, ‖H s t‖ ^ 2 :=
    integral_integral_swap_cont (F := fun s t => ‖H s t‖ ^ 2) hsqcont hbnd2 hAleB
  -- the constant-coefficient mean value theorem, for every fixed s
  have hMVT_s : ∀ s ∈ Set.Icc A B, (∫ t in A..B, ‖H s t‖ ^ 2)
      ≤ K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖deriv (f n) s‖ ^ 2 := by
    intro s hs
    have hwin : B / W - A / W ≤ 1 := by
      have h1' : B / W - A / W = 1 := by
        field_simp
        linarith [hWB]
      linarith
    have hres := hMVT N (fun n => deriv (f n) s) (A / W) (B / W) W
      (div_pos hApos hWpos) (div_lt_div_of_pos_right hAB hWpos) hwin hN hWpos
    have e1 : A / W * W = A := by field_simp
    have e2 : B / W * W = B := by field_simp
    rw [e1, e2] at hres
    simpa [hH, chiT] using hres
  -- integrate the mean value bound in s
  have hJdef : (∫ s in A..B, ∫ t in A..B, ‖H s t‖ ^ 2)
      ≤ K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ∫ s in A..B, ‖deriv (f n) s‖ ^ 2 := by
    have hcontg : Continuous fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, ‖deriv (f n) s‖ ^ 2 :=
      continuous_finset_sum _ fun n hn => (hC1 n hn).norm.pow 2
    have hmono : (∫ s in A..B, ∫ t in A..B, ‖H s t‖ ^ 2)
        ≤ ∫ s in A..B, K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖deriv (f n) s‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hAleB ?_ ?_ hMVT_s
      · exact hXiCont'.intervalIntegrable (μ := volume) (a := A) (b := B)
      · exact (continuous_const.mul hcontg).intervalIntegrable A B
    refine hmono.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finset_sum]
    intro n hn
    exact ((hC1 n hn).norm.pow 2).intervalIntegrable A B
  -- the derivative is bounded by Amp n / (aT)
  have hJn : ∀ n ∈ Finset.Icc 1 N, (∫ s in A..B, ‖deriv (f n) s‖ ^ 2) ≤ W * (Amp n / A) ^ 2 := by
    intro n hn
    have hpt' : ∀ s ∈ Set.Icc A B, ‖deriv (f n) s‖ ^ 2 ≤ (Amp n / A) ^ 2 :=
      fun s hs => pow_le_pow_left₀ (norm_nonneg _) (hgbd n hn s hs) 2
    have h := intervalIntegral.integral_mono_on (μ := volume) hAleB
      (((hC1 n hn).norm.pow 2).intervalIntegrable (μ := volume) A B)
      (intervalIntegral.intervalIntegrable_const (c := (Amp n / A) ^ 2)) hpt'
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hWB]
  have hJsum : (∑ n ∈ Finset.Icc 1 N, W * (Amp n / A) ^ 2)
      = W * ((∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2) / A ^ 2) := by
    have h1' : ∀ n ∈ Finset.Icc 1 N, W * (Amp n / A) ^ 2 = W * ((Amp n) ^ 2 / A ^ 2) :=
      fun n _ => by rw [div_pow]
    rw [Finset.sum_congr rfl h1', ← Finset.mul_sum, ← Finset.sum_div]
  -- final arithmetic
  have hDnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hKWN : 0 ≤ K₀ * (W + (N : ℝ)) := by
    have h : (0 : ℝ) ≤ W + (N : ℝ) := by positivity
    exact mul_nonneg hK₀pos.le h
  have hWD : (W / A) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ W / A := div_nonneg hWpos.le hApos.le
    have h1' : W / A ≤ 1 := by
      rw [div_le_one hApos]
      exact hWA
    nlinarith
  have hfinal : (∫ t in A..B, ‖E t‖ ^ 2)
      ≤ K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
    have hchain : (∫ t in A..B, ‖E t‖ ^ 2)
        ≤ W * (K₀ * (W + (N : ℝ)) * (W * ((∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2) / A ^ 2))) := by
      calc (∫ t in A..B, ‖E t‖ ^ 2)
          ≤ ∫ t in A..B, W * ∫ s in A..B, ‖H s t‖ ^ 2 := hstep1
        _ = W * ∫ t in A..B, ∫ s in A..B, ‖H s t‖ ^ 2 := by
            rw [intervalIntegral.integral_const_mul]
        _ = W * ∫ s in A..B, ∫ t in A..B, ‖H s t‖ ^ 2 := by rw [hswap]
        _ ≤ W * (K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
              ∫ s in A..B, ‖deriv (f n) s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hJdef hWpos.le
        _ ≤ W * (K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, W * (Amp n / A) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hWpos.le
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hJn) hKWN
        _ = W * (K₀ * (W + (N : ℝ)) * (W * ((∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2) / A ^ 2))) := by
            rw [hJsum]
    refine hchain.trans ?_
    have heq : W * (K₀ * (W + (N : ℝ)) * (W * ((∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2) / A ^ 2)))
        = (K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2) * ((W / A) ^ 2) := by
      field_simp
      try ring
    rw [heq]
    calc (K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2) * ((W / A) ^ 2)
        ≤ (K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hWD (mul_nonneg hKWN hDnn)
      _ = K₀ * (W + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by ring
  simpa [hA, hB, hW, hE] using hfinal

end D4

#print axioms D4.freezeResidual_of_lemma3
namespace D4

/-- **Lemma 4 (corrected) on windows with `b ≤ 2a`, every `N` — from `Lemma3` alone.** -/
theorem lemma4_corrected_of_lemma3 (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 1 ≤ a → a < b → b ≤ 2 * a → ∀ (T : ℝ), 0 < T →
      ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
        (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, f n t * chiT n t‖ ^ 2)
          ≤ K * ((b - a) * T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 :=
  lemma4_corrected_of_freeze hL3 (freezeResidual_of_lemma3 hL3)

/-- **The pinned `T + N` shape** on windows of relative length `≤ 1` with `b ≤ 2a` — from
`Lemma3` alone.  This is the form `CutoffCompare.cc_lemma4_apply` consumes (`a = 1`, `b = 2`). -/
theorem lemma4_TN_of_lemma3 (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 1 ≤ a → a < b → b ≤ 2 * a → b - a ≤ 1 →
      ∀ (T : ℝ), 0 < T →
      ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
        (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, f n t * chiT n t‖ ^ 2)
          ≤ K * (T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 :=
  lemma4_TN_of_freeze hL3 (freezeResidual_of_lemma3 hL3)

end D4

#print axioms D4.freezeResidual_of_lemma3
#print axioms D4.lemma4_corrected_of_lemma3
#print axioms D4.lemma4_TN_of_lemma3
namespace D4

/-! ## 6. What the recipe's steps 1–8 give *without* `Lemma3`

No mean value theorem is used here: the increment is bounded by `Amp n · (b−a)T / (aT)` and the
`n`-sum by Cauchy–Schwarz with the *cardinality* `N`, which costs one factor `N`.  The resulting
bound `N · (b−a)T · ∑ Amp n²` is exactly the shape the recipe's step 8 produces, and it does not
imply the `((b−a)T + N)` shape of `FreezeResidual` when `N` and `(b−a)T` are both large
(take `Amp ≡ 1`, `N = (b−a)T = m`: `m³` against `2m²`). -/

theorem freezeResidual_crude :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 0 < a → a < b → b ≤ 2 * a → ∀ (T : ℝ), 0 < T →
      ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
        (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n (a * T)) * chiT n t‖ ^ 2)
          ≤ 1 * ((N : ℝ) * ((b - a) * T)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
  refine ⟨1, one_pos, ?_⟩
  intro a b ha hab hb2 T hT N Amp hAmp f hcont hC1 h0diff h1 h2
  set A : ℝ := a * T with hA
  set B : ℝ := b * T with hB
  set W : ℝ := (b - a) * T with hW
  set D : ℝ := ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 with hD
  have hApos : 0 < A := by rw [hA]; exact mul_pos ha hT
  have hAB : A < B := by rw [hA, hB]; exact mul_lt_mul_of_pos_right hab hT
  have hAleB : A ≤ B := hAB.le
  have hWpos : 0 < W := by rw [hW]; nlinarith
  have hWB : W = B - A := by rw [hW, hA, hB]; ring
  have hWA : W ≤ A := by rw [hW, hA]; nlinarith
  have hDnn : 0 ≤ D := by rw [hD]; exact Finset.sum_nonneg fun n _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have hD0 : D = 0 := by rw [hD]; simp
    simp [hD0]
  -- the increment is at most `Amp n · W / A`
  have hGbd : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc A B, ‖f n t - f n A‖ ≤ Amp n * W / A := by
    intro n hn t ht
    have hAn : 0 ≤ Amp n := hAmp n hn
    have hderiv : ∀ x ∈ Set.uIcc A t, DifferentiableAt ℝ (f n) x := by
      intro x hx
      rw [Set.uIcc_of_le ht.1] at hx
      exact h0diff n hn x (by simpa [hA, hB] using Set.Icc_subset_Icc le_rfl ht.2 hx)
    have hint : IntervalIntegrable (deriv (f n)) volume A t := (hC1 n hn).intervalIntegrable A t
    have hftc : f n t - f n A = ∫ s in A..t, deriv (f n) s :=
      (intervalIntegral.integral_deriv_eq_sub (a := A) (b := t) hderiv hint).symm
    rw [hftc]
    calc ‖∫ s in A..t, deriv (f n) s‖ ≤ ∫ s in A..t, ‖deriv (f n) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in A..t, Amp n / A := by
          refine intervalIntegral.integral_mono_on (μ := volume) ht.1
            ((hC1 n hn).norm.intervalIntegrable (μ := volume) A t)
            (intervalIntegral.intervalIntegrable_const) ?_
          intro s hs
          have h2s : s * ‖deriv (f n) s‖ ≤ Amp n := h2 n hn s (by simpa [hA, hB] using
            (Set.Icc_subset_Icc le_rfl ht.2 hs))
          rw [le_div_iff₀ hApos]
          calc ‖deriv (f n) s‖ * A ≤ ‖deriv (f n) s‖ * s := by
                have h0 : (0 : ℝ) ≤ ‖deriv (f n) s‖ := norm_nonneg _
                nlinarith [hs.1]
            _ = s * ‖deriv (f n) s‖ := by ring
            _ ≤ Amp n := h2s
      _ = Amp n / A * (t - A) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ Amp n * W / A := by
          have h0 : 0 ≤ Amp n / A := div_nonneg hAn hApos.le
          have htA : t - A ≤ W := by rw [hWB]; linarith [ht.2]
          calc Amp n / A * (t - A) ≤ Amp n / A * W := mul_le_mul_of_nonneg_left htA h0
            _ = Amp n * W / A := by ring
  -- Cauchy–Schwarz over `n`, with the cardinality `N`
  have hEbd : ∀ t ∈ Set.Icc A B,
      ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t‖ ^ 2
        ≤ (N : ℝ) * (D * (W / A) ^ 2) := by
    intro t ht
    have hstep1 : ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t‖
        ≤ ∑ n ∈ Finset.Icc 1 N, Amp n * W / A := by
      calc ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖(f n t - f n A) * chiT n t‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 N, ‖f n t - f n A‖ := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [norm_mul, norm_chiT_eq_one (Finset.mem_Icc.1 hn).1, mul_one]
        _ ≤ ∑ n ∈ Finset.Icc 1 N, Amp n * W / A := Finset.sum_le_sum fun n hn => hGbd n hn t ht
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
      (fun n => Amp n * W / A) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      have h : (Finset.Icc 1 N).card = N + 1 - 1 := by simp
      rw [h, Nat.add_sub_cancel]
    have hsum2 : (∑ n ∈ Finset.Icc 1 N, (Amp n * W / A) ^ 2) = D * (W / A) ^ 2 := by
      have h1' : ∀ n ∈ Finset.Icc 1 N, (Amp n * W / A) ^ 2 = (Amp n) ^ 2 * (W / A) ^ 2 :=
        fun n _ => by ring
      rw [Finset.sum_congr rfl h1', hD, Finset.sum_mul]
    calc ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t‖ ^ 2
        ≤ (∑ n ∈ Finset.Icc 1 N, Amp n * W / A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep1 2
      _ ≤ (∑ n ∈ Finset.Icc 1 N, (Amp n * W / A) ^ 2) * ((Finset.Icc 1 N).card : ℝ) := hcs
      _ = (N : ℝ) * (D * (W / A) ^ 2) := by rw [hsum2, hcard]; ring
  -- integrate the constant
  have hEcont : Continuous fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t‖ ^ 2 := by
    refine Continuous.norm ?_ |>.pow 2
    refine continuous_finset_sum _ fun n hn => ?_
    exact ((hcont n hn).sub continuous_const).mul (continuous_chiT (Finset.mem_Icc.1 hn).1)
  have hmain : (∫ t in A..B, ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t‖ ^ 2)
      ≤ (N : ℝ) * W * D := by
    have hmono : (∫ t in A..B, ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n A) * chiT n t‖ ^ 2)
        ≤ ∫ t in A..B, (N : ℝ) * (D * (W / A) ^ 2) := by
      refine intervalIntegral.integral_mono_on (μ := volume) hAleB
        (hEcont.intervalIntegrable (μ := volume) A B)
        (intervalIntegral.intervalIntegrable_const) hEbd
    have hconst : (∫ t in A..B, (N : ℝ) * (D * (W / A) ^ 2))
        = W * ((N : ℝ) * (D * (W / A) ^ 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ← hWB]
    rw [hconst] at hmono
    have hWD : (W / A) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ W / A := div_nonneg hWpos.le hApos.le
      have h1' : W / A ≤ 1 := by
        rw [div_le_one hApos]
        exact hWA
      nlinarith
    have hNW : (0 : ℝ) ≤ (N : ℝ) * W := by
      have : (0 : ℝ) ≤ (N : ℝ) := by positivity
      exact mul_nonneg this hWpos.le
    refine hmono.trans ?_
    have heq : W * ((N : ℝ) * (D * (W / A) ^ 2)) = ((N : ℝ) * W * D) * ((W / A) ^ 2) := by ring
    rw [heq]
    calc ((N : ℝ) * W * D) * ((W / A) ^ 2) ≤ ((N : ℝ) * W * D) * 1 :=
          mul_le_mul_of_nonneg_left hWD (mul_nonneg hNW hDnn)
      _ = (N : ℝ) * W * D := by ring
  simpa [hA, hB, hW, hD] using hmain

end D4

#print axioms D4.freezeResidual_crude
namespace D4

/-- **`FreezeResidual` is true, unconditionally, for windows with `(b-a)T ≤ 1`.**  This is the
regime in which the crude bound `N · (b-a)T · ∑ Amp²` does imply `K ((b-a)T + N) ∑ Amp²`; the
content of `FreezeResidual` is therefore concentrated in `(b-a)T > 1`. -/
theorem freezeResidual_crude_small :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℝ), 0 < a → a < b → b ≤ 2 * a → ∀ (T : ℝ), 0 < T →
      (b - a) * T ≤ 1 → ∀ (N : ℕ) (Amp : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, 0 ≤ Amp n) →
      ∀ (f : ℕ → ℝ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, Continuous (f n)) →
        (∀ n ∈ Finset.Icc 1 N, Continuous (deriv (f n))) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), DifferentiableAt ℝ (f n) t) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), ‖f n t‖ ≤ Amp n) →
        (∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc (a * T) (b * T), t * ‖deriv (f n) t‖ ≤ Amp n) →
        (∫ t in a * T..b * T,
            ‖∑ n ∈ Finset.Icc 1 N, (f n t - f n (a * T)) * chiT n t‖ ^ 2)
          ≤ K * ((b - a) * T + N) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
  obtain ⟨Kc, hKcpos, hc⟩ := freezeResidual_crude
  refine ⟨max Kc 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro a b ha hab hb2 T hT hwin N Amp hAmp f hcont hC1 h0diff h1 h2
  have hmain := hc a b ha hab hb2 T hT N Amp hAmp f hcont hC1 h0diff h1 h2
  refine hmain.trans ?_
  have hDnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hNW : (N : ℝ) * ((b - a) * T) ≤ (b - a) * T + N := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hW0 : (0 : ℝ) ≤ (b - a) * T := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hwin hN0]
  have h1' : (1 : ℝ) ≤ max Kc 1 := le_max_right _ _
  have hWN : (0 : ℝ) ≤ (b - a) * T + N := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hW0 : (0 : ℝ) ≤ (b - a) * T := by nlinarith
    linarith
  calc 1 * ((N : ℝ) * ((b - a) * T)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2
      = ((N : ℝ) * ((b - a) * T)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by ring
    _ ≤ (((b - a) * T) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 :=
        mul_le_mul_of_nonneg_right hNW hDnn
    _ ≤ max Kc 1 * (((b - a) * T) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hDnn
        calc (((b - a) * T) + (N : ℝ)) = 1 * (((b - a) * T) + (N : ℝ)) := by ring
          _ ≤ max Kc 1 * (((b - a) * T) + (N : ℝ)) :=
              mul_le_mul_of_nonneg_right h1' hWN
    _ = max Kc 1 * ((b - a) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Amp n) ^ 2 := by ring

end D4

#print axioms D4.freezeResidual_crude_small
