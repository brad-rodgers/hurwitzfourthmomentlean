import P11Layer
import Prop11Asm
import FarWindowFinal
import SmoothLem8

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## 1. The general-σ Fourier identity behind conjunct (iv) -/

theorem integral_sigma_mul_osc_eq_gen {σ : ℝ → ℝ} {θ T lam : ℝ} (hθ : 0 < θ) (hT : 0 < T)
    (hsupp : ∀ u, σ u ≠ 0 → u ∈ Set.Icc (1 - θ) (2 + θ)) :
    ∫ t in (T * (1 - θ))..(T * (2 + θ)), (((σ (t / T)) : ℝ) : ℂ) * osc lam t
      = (T : ℂ) * Prop11Asm.sigmaHat σ (T * lam) := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hTc : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTne
  have hosc : ∀ t : ℝ, osc (T * lam) (t / T) = osc lam t := by
    intro t
    simp only [osc]
    congr 1
    push_cast
    field_simp
  have hsub := intervalIntegral.integral_comp_div
    (f := fun u : ℝ => (((σ u) : ℝ) : ℂ) * osc (T * lam) u)
    (a := T * (1 - θ)) (b := T * (2 + θ)) (c := T) hTne
  have h1 : T * (1 - θ) / T = 1 - θ := by
    rw [div_eq_iff hTne]; ring
  have h2 : T * (2 + θ) / T = 2 + θ := by
    rw [div_eq_iff hTne]; ring
  rw [Complex.real_smul, h1, h2] at hsub
  have key : ∫ u in (1 - θ)..(2 + θ), (((σ u) : ℝ) : ℂ) * osc (T * lam) u
      = Prop11Asm.sigmaHat σ (T * lam) := by
    rw [Prop11Asm.sigmaHat]
    have h1 : ∫ u in (1 - θ)..(2 + θ), (((σ u) : ℝ) : ℂ) * osc (T * lam) u
        = ∫ u in Set.Icc (1 - θ) (2 + θ), (((σ u) : ℝ) : ℂ) * osc (T * lam) u := by
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [h1, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (1 - θ) (2 + θ)) ?_]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [osc]
      congr 2
      ring
    · intro u hu
      have hσ : σ u = 0 := by
        by_contra hcon
        obtain ⟨hlo, hhi⟩ := hsupp u hcon
        exact hu (Set.mem_Icc.mpr ⟨hlo, hhi⟩)
      rw [hσ]
      simp
  have hgoal : (∫ t in (T * (1 - θ))..(T * (2 + θ)), (((σ (t / T)) : ℝ) : ℂ) * osc lam t)
      = ∫ t in (T * (1 - θ))..(T * (2 + θ)),
          (((σ (t / T)) : ℝ) : ℂ) * osc (T * lam) (t / T) :=
    intervalIntegral.integral_congr (fun x _ => by rw [hosc])
  rw [hgoal, hsub, key]

end D4

namespace D4

/-! ## 2. `osc`, the real expansion of `AB`, and `∫ σ(t/T)cos` -/

lemma osc_re (ξ t : ℝ) : (osc ξ t).re = Real.cos (ξ * t) := by
  rw [osc, show ((ξ : ℂ) * Complex.I * (t : ℂ)) = ((ξ * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- The real part of `AB` as a sum of cosines. -/
theorem AB_re_eq_sum {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (t : ℝ) :
    (AB α T t).re = ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
      ampAf α T z.1 * ampBf α T z.2 * Real.cos (phase α z.1 z.2 * t) := by
  rw [AB_eq_prod_sum hα hT t, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, osc_re]
  ring

/-- For interval integrals of continuous `ℂ`-valued functions, `re` passes inside. -/
lemma intervalIntegral_re_eq {f : ℝ → ℂ} {a b : ℝ} (hf : Continuous f) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re := by
  rcases le_or_gt a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact (integral_re (hf.intervalIntegrable a b).1).symm
  · rw [intervalIntegral.integral_of_ge (le_of_lt hba),
      intervalIntegral.integral_of_ge (le_of_lt hba), Complex.neg_re, neg_inj]
    exact (integral_re (hf.intervalIntegrable b a).1).symm

/-- `∫ σ(t/T) cos(λt) = Re ∫ σ(t/T) e^{iλt}` — the only place where the real and complex
integrals are compared. -/
theorem integral_sigma_cos_eq {σ : ℝ → ℝ} (hcont : Continuous σ) (a b lam : ℝ) :
    ∫ t in a..b, σ (t / T) * Real.cos (lam * t)
      = (∫ t in a..b, (((σ (t / T)) : ℝ) : ℂ) * osc lam t).re := by
  have hre : ∀ t : ℝ, ((((σ (t / T)) : ℝ) : ℂ) * osc lam t).re
      = σ (t / T) * Real.cos (lam * t) := by
    intro t
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, osc_re]
    ring
  rw [show (∫ t in a..b, σ (t / T) * Real.cos (lam * t))
      = ∫ t in a..b, ((((σ (t / T)) : ℝ) : ℂ) * osc lam t).re from
    intervalIntegral.integral_congr (fun t _ => (hre t).symm)]
  have hc' : Continuous fun t : ℝ => (((σ (t / T)) : ℝ) : ℂ) * osc lam t :=
    (Complex.continuous_ofReal.comp
      (hcont.comp (by fun_prop : Continuous fun t : ℝ => t / T))).mul (continuous_osc lam)
  exact (intervalIntegral_re_eq hc').symm

end D4

namespace D4

/-! ## 3. Conjunct (iv): the reindexing of the σ-smoothed cross term -/

lemma ampBf_nonneg {α T : ℝ} (hα : 0 < α) (hN : 0 < cutN T) (hX : cutN T ≤ cutX T)
    (p : ℕ × ℕ) : 0 ≤ ampBf α T p := by
  unfold ampBf
  have h1 : nu α p / cutX T ≤ nu α p / cutN T :=
    div_le_div_of_nonneg_left (le_of_lt (nu_pos hα p)) hN hX
  have h2 : Phi (nu α p / cutN T) ≤ Phi (nu α p / cutX T) := M1.Phi_antitone h1
  have h3 : 0 < (nu α p) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (nu_pos hα p) _
  nlinarith

/-- The (iv) inequality: the σ-smoothed cross term is dominated by the σ̂-weighted sum, with the
**unnormalised** weights `ampAf · ampBf`. -/
theorem abs_integral_sigma_AB_le {α Cσ C₀ T θ : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hθ : 0 < θ)
    {σ : ℝ → ℝ} (hsb : Prop11Asm.SmoothBump θ Cσ C₀ σ) :
    |(1 / T) * ∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re|
      ≤ ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
          (ampAf α T z.1 * ampBf α T z.2) * ‖Prop11Asm.sigmaHat σ (T * phase α z.1 z.2)‖ := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have hN0 : (0 : ℝ) < cutN T := cutN_pos (by linarith)
  have hNX : cutN T ≤ cutX T := cutN_le_cutX' hT
  set P := (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)) with hP
  -- pointwise expansion
  have hexp : ∀ t : ℝ, (σ (t / T) : ℝ) * (AB α T t).re
      = ∑ z ∈ P, (ampAf α T z.1 * ampBf α T z.2) *
          (σ (t / T) * Real.cos (phase α z.1 z.2 * t)) := by
    intro t
    rw [AB_re_eq_sum hα hT t, Finset.mul_sum, hP]
    exact Finset.sum_congr rfl fun z _ => by ring
  -- the integral, termwise
  have hcont : ∀ z ∈ P, Continuous fun t : ℝ =>
      (ampAf α T z.1 * ampBf α T z.2) *
        (σ (t / T) * Real.cos (phase α z.1 z.2 * t)) := by
    intro z _
    exact continuous_const.mul ((hsb.hcont.comp (by fun_prop : Continuous fun t : ℝ => t / T)).mul
      (Real.continuous_cos.comp (by fun_prop)))
  have hint : ∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re
      = ∑ z ∈ P, (ampAf α T z.1 * ampBf α T z.2) *
          ∫ t in (1 - θ) * T..(2 + θ) * T, σ (t / T) * Real.cos (phase α z.1 z.2 * t) := by
    simp only [hexp]
    rw [intervalIntegral.integral_finset_sum (fun z hz => (hcont z hz).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl fun z _ => by rw [intervalIntegral.integral_const_mul]
  -- each term is `(T σ̂(Tλ)).re`
  have hterm : ∀ z ∈ P, ∫ t in (1 - θ) * T..(2 + θ) * T,
        σ (t / T) * Real.cos (phase α z.1 z.2 * t)
      = (T * Prop11Asm.sigmaHat σ (T * phase α z.1 z.2)).re := by
    intro z _
    rw [show (1 - θ) * T = T * (1 - θ) by ring, show (2 + θ) * T = T * (2 + θ) by ring]
    rw [integral_sigma_cos_eq hsb.hcont]
    rw [integral_sigma_mul_osc_eq_gen hθ hT0 hsb.hsupp]
  have hIv : ∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re
      = ∑ z ∈ P, (ampAf α T z.1 * ampBf α T z.2) *
          (T * Prop11Asm.sigmaHat σ (T * phase α z.1 z.2)).re := by
    rw [hint]
    exact Finset.sum_congr rfl fun z hz => by rw [hterm z hz]
  have hstep : (1 / T) * ∑ z ∈ P, (ampAf α T z.1 * ampBf α T z.2) *
        (T * Prop11Asm.sigmaHat σ (T * phase α z.1 z.2)).re
      = ∑ z ∈ P, (ampAf α T z.1 * ampBf α T z.2) *
          (Prop11Asm.sigmaHat σ (T * phase α z.1 z.2)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  rw [hIv, hstep]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun z _ => ?_
  have hc0 : 0 ≤ ampAf α T z.1 * ampBf α T z.2 :=
    mul_nonneg (ampAf_nonneg hα T _) (ampBf_nonneg hα hN0 hNX _)
  rw [abs_mul, abs_of_nonneg hc0]
  have h1 : |(Prop11Asm.sigmaHat σ (T * phase α z.1 z.2)).re|
      ≤ ‖Prop11Asm.sigmaHat σ (T * phase α z.1 z.2)‖ := Complex.abs_re_le_norm _
  nlinarith [hc0]

end D4


namespace D4

/-! ## 4. The data `S`, `w`, `lam` of `p11Data` -/

/-- The index set: the box `pairBox α (cutX T) × pairBox α (cutX T)` transported to
`(ℝ × ℝ) × (ℝ × ℝ)`. -/
noncomputable def p11S (α T : ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((pairBox α (cutX T)) ×ˢ (pairBox α (cutX T))).image
    (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((((z.1.1 : ℕ) : ℝ), ((z.1.2 : ℕ) : ℝ)), (((z.2.1 : ℕ) : ℝ), ((z.2.2 : ℕ) : ℝ))))

/-- The weights: `w z = ampAf z.1 · ampBf z.2`, read back through `⌊·⌋₊` (exact on the image). -/
noncomputable def p11w (α T : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ampAf α T (⌊p.1.1⌋₊, ⌊p.1.2⌋₊) * ampBf α T (⌊p.2.1⌋₊, ⌊p.2.2⌋₊)

/-- The frequencies: `lam z = phase z.1 z.2`, read back the same way. -/
noncomputable def p11lam (α T : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  phase α (⌊p.1.1⌋₊, ⌊p.1.2⌋₊) (⌊p.2.1⌋₊, ⌊p.2.2⌋₊)

lemma p11_image_inj : Set.InjOn
    (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((((z.1.1 : ℕ) : ℝ), ((z.1.2 : ℕ) : ℝ)), (((z.2.1 : ℕ) : ℝ), ((z.2.2 : ℕ) : ℝ))))
    ↑((pairBox α (cutX T)) ×ˢ (pairBox α (cutX T))) := by
  intro z _ z' _ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h11, h12⟩, h21, h22⟩ := h
  have e11 : z.1.1 = z'.1.1 := Nat.cast_injective h11
  have e12 : z.1.2 = z'.1.2 := Nat.cast_injective h12
  have e21 : z.2.1 = z'.2.1 := Nat.cast_injective h21
  have e22 : z.2.2 = z'.2.2 := Nat.cast_injective h22
  rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
  exact ⟨⟨e11, e12⟩, e21, e22⟩

/-- **The reindexing lemma**: a sum over `p11S α T` of the read-back data equals the sum over the
`ℕ`-indexed box. -/
theorem sum_p11S {M : Type*} [AddCommMonoid M] (α T : ℝ)
    (f : ℕ × ℕ → ℕ × ℕ → M) :
    ∑ p ∈ p11S α T, f (⌊p.1.1⌋₊, ⌊p.1.2⌋₊) (⌊p.2.1⌋₊, ⌊p.2.2⌋₊)
      = ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)), f z.1 z.2 := by
  rw [p11S, Finset.sum_image p11_image_inj]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : (⌊(((z.1.1 : ℕ)) : ℝ)⌋₊ : ℕ) = z.1.1 := Nat.floor_natCast _
  have h2 : (⌊(((z.1.2 : ℕ)) : ℝ)⌋₊ : ℕ) = z.1.2 := Nat.floor_natCast _
  have h3 : (⌊(((z.2.1 : ℕ)) : ℝ)⌋₊ : ℕ) = z.2.1 := Nat.floor_natCast _
  have h4 : (⌊(((z.2.2 : ℕ)) : ℝ)⌋₊ : ℕ) = z.2.2 := Nat.floor_natCast _
  rw [h1, h2, h3, h4]

/-- **Conjunct (i)**: the weights are non-negative on `S`. -/
theorem p11w_nonneg {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) :
    ∀ p ∈ p11S α T, 0 ≤ p11w α T p := by
  intro p hp
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
  have h1 : (⌊(((z.1.1 : ℕ)) : ℝ)⌋₊ : ℕ) = z.1.1 := Nat.floor_natCast _
  have h2 : (⌊(((z.1.2 : ℕ)) : ℝ)⌋₊ : ℕ) = z.1.2 := Nat.floor_natCast _
  have h3 : (⌊(((z.2.1 : ℕ)) : ℝ)⌋₊ : ℕ) = z.2.1 := Nat.floor_natCast _
  have h4 : (⌊(((z.2.2 : ℕ)) : ℝ)⌋₊ : ℕ) = z.2.2 := Nat.floor_natCast _
  simp only [p11w, h1, h2, h3, h4]
  exact mul_nonneg (ampAf_nonneg hα T _)
    (ampBf_nonneg hα (cutN_pos (by linarith)) (cutN_le_cutX' hT) _)

/-- **Conjunct (iv)**, stated for the data `(p11S, p11w, p11lam)`. -/
theorem p11_reindex {α Cσ C₀ T θ : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hθ : 0 < θ)
    {σ : ℝ → ℝ} (hsb : Prop11Asm.SmoothBump θ Cσ C₀ σ) :
    |(1 / T) * ∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re|
      ≤ ∑ p ∈ p11S α T, p11w α T p * ‖Prop11Asm.sigmaHat σ (T * p11lam α T p)‖ := by
  refine le_trans (abs_integral_sigma_AB_le hα hT hθ hsb) ?_
  rw [← sum_p11S α T
    (fun z1 z2 => ampAf α T z1 * ampBf α T z2 * ‖Prop11Asm.sigmaHat σ (T * phase α z1 z2)‖)]
  exact le_of_eq (Finset.sum_congr rfl fun p _ => by simp only [p11w, p11lam])

end D4

namespace D4

/-! ## 5. `p11Data` from the two mass bounds, and the factor-`T` gap in the far window

`p11Data` needs the mass bounds (ii) and (iii) for the *same* weights `p11w` that (i) and (iv)
force, namely `w = ampAf · ampBf` **without** a factor `1/T`: (iv) is the inequality
`|(1/T)∫ σ(t/T)(AB).re| ≤ ∑_p w_p ‖σ̂(Tλ_p)‖`, and `(1/T)∫` is exactly `∑ ampAf·ampBf σ̂` by
`P11Layer.integral_AB_eq_sum`, so `w` cannot be scaled down by `T`.

`FarWindowFinal.far_window_farMass` proves the far bound for the weights **divided by `T`**
(`… * (nu α z.2)^(-1/2) / T`).  Since `farMass` is homogeneous, that gives for the weights
`p11w` only the `T`-fold weaker bound recorded in `far_window_gives_T_mul` below.  This is the
precise gap; the corrected conjunct is `hFar` in `p11Data_of_mass_bounds`. -/

lemma farMass_smul {ι : Type*} (S : Finset ι) (w lam : ι → ℝ) (c T s : ℝ) :
    farMass S (fun p => c * w p) lam T s = c * farMass S w lam T s := by
  unfold farMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring

/-- The far window of `FarWindowFinal`, transported to the **unnormalised** weights
`(ν_p ν_q)^{-1/2}`: the tree's theorem controls the weights divided by `T`, so it controls the
unnormalised ones only up to a factor `T`. -/
theorem far_window_gives_T_mul {α T s : ℝ} (hα : 0 < α) (hα1 : α < 1) (hT : 3 ≤ T)
    (hN1 : 1 ≤ cutN T) (hNT : cutN T ≤ T) (hNX : cutN T ≤ cutX T)
    (hs : 1 ≤ s) (hs3 : s ^ 3 ≤ 2 * T ^ 2) :
    farMass ((pairBox α (cutN T)).filter (fun p => nu α p < 2 * cutN T) ×ˢ
        (pairBox α (cutX T)).filter (fun q => nu α q < 2 * cutX T))
      (fun z => (nu α z.1) ^ (-(1/2:ℝ)) * (nu α z.2) ^ (-(1/2:ℝ)))
      (fun z => Real.log (nu α z.2) - Real.log (nu α z.1)) T s
    ≤ T * (200000000000 * (α^3)⁻¹ * delta T * (Real.log T) ^ 2 * (s ^ 2)⁻¹ + 1) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have htree := far_window_farMass hα hα1 hT hN1 hNT hNX s hs hs3
  have hsplit : (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        (nu α z.1) ^ (-(1/2:ℝ)) * (nu α z.2) ^ (-(1/2:ℝ)))
      = fun z => T * ((nu α z.1) ^ (-(1/2:ℝ)) * (nu α z.2) ^ (-(1/2:ℝ)) / T) := by
    funext z; field_simp
  rw [hsplit, farMass_smul]
  exact mul_le_mul_of_nonneg_left htree (le_of_lt hT0)

/-! ### The reduction: `p11Data` modulo the two mass bounds at the canonical weights -/

/-- **`p11Data` from the two mass bounds.**  The data `(p11S α T, p11w α T, p11lam α T)` satisfy
(i) (`p11w_nonneg`) and (iv) (`p11_reindex`).  What is missing from `p11Data` is exactly (ii) and
(iii) for these weights; given them, `p11Data` follows. -/
theorem p11Data_of_mass_bounds (Cσ C₀ : ℝ)
    (hmass : ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        (∀ s : ℝ, 0 < s →
          nearMass (p11S α T) (p11w α T) (p11lam α T) T s
            ≤ C₁ * (1 + Real.log T) + C₂ * delta T * s * (Real.log T) ^ 2) ∧
        (∀ s : ℝ, 0 < s →
          farMass (p11S α T) (p11w α T) (p11lam α T) T s
            ≤ C₃ * delta T * (Real.log T) ^ 2 / s ^ 2 + 1)) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ mu : ℝ, IrrExp α mu → ∃ C₁ C₂ C₃ : ℝ,
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (w lam : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          (∀ s : ℝ, 0 < s →
            nearMass S w lam T s ≤ C₁ * (1 + Real.log T) + C₂ * delta T * s * (Real.log T) ^ 2) ∧
          (∀ s : ℝ, 0 < s →
            farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 / s ^ 2 + 1) ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 / 2 → ∀ (σ : ℝ → ℝ), Prop11Asm.SmoothBump θ Cσ C₀ σ →
            |(1 / T) * (∫ t in (1 - θ) * T..(2 + θ) * T, (σ (t / T) : ℝ) * (AB α T t).re)|
              ≤ ∑ p ∈ S, w p * ‖Prop11Asm.sigmaHat σ (T * lam p)‖) := by
  intro α hα hα1 mu hirr
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, T₁, hT₁⟩ := hmass α hα hα1 mu hirr
  refine ⟨C₁, C₂, C₃, h1, h2, h3, max T₁ 3, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTT : T₁ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hN, hF⟩ := hT₁ T hTT
  exact ⟨p11S α T, p11w α T, p11lam α T, p11w_nonneg hα hT3, hN, hF,
    fun θ hθ _ σ hsb => p11_reindex hα hT3 hθ hsb⟩

end D4

namespace D4

/-! ## 6. Conjunct (iii) at the canonical weights is the unnormalised statement -/

lemma farMass_mono {ι : Type*} (S : Finset ι) {w w' lam : ι → ℝ} {T s : ℝ}
    (h : ∀ p ∈ S, w p ≤ w' p) :
    farMass S w lam T s ≤ farMass S w' lam T s := by
  unfold farMass
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with hp
  · exact mul_le_mul_of_nonneg_right (h p ‹p ∈ S›) (zpow_nonneg (abs_nonneg _) _)
  · simp

lemma p11w_le_inv {α T : ℝ} (hα : 0 < α) (hN : 0 < cutN T) (hX : cutN T ≤ cutX T)
    (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    ampAf α T z.1 * ampBf α T z.2
      ≤ (nu α z.1) ^ (-(1 / 2 : ℝ)) * (nu α z.2) ^ (-(1 / 2 : ℝ)) := by
  have h1 : ampAf α T z.1 ≤ (nu α z.1) ^ (-(1 / 2 : ℝ)) := ampAf_le hα T z.1
  have h2 : ampBf α T z.2 ≤ (nu α z.2) ^ (-(1 / 2 : ℝ)) :=
    le_trans (le_abs_self _) (abs_ampBf_le hα T z.2)
  have h3 : 0 ≤ ampBf α T z.2 := ampBf_nonneg hα hN hX z.2
  have h4 : 0 < (nu α z.1) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (nu_pos hα z.1) _
  exact mul_le_mul h1 h2 h3 (le_of_lt h4)

/-- **Conjunct (iii) for the canonical weights reduces to the unnormalised statement.**  The far
mass of `(p11S, p11w, p11lam)` is at most the `(νν')^{-1/2}`-weighted far mass over the two long
boxes — the quantity of `FarWindowFinal.far_window_farMass`, but there with the weights divided by
`T` (`far_window_gives_T_mul`). -/
theorem p11w_farMass_le {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T) :
    farMass (p11S α T) (p11w α T) (p11lam α T) T s
      ≤ farMass ((pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)))
        (fun z => (nu α z.1) ^ (-(1/2:ℝ)) * (nu α z.2) ^ (-(1/2:ℝ)))
        (fun z => Real.log (nu α z.2) - Real.log (nu α z.1)) T s := by
  classical
  have hN0 : 0 < cutN T := cutN_pos (by linarith)
  have hNX : cutN T ≤ cutX T := cutN_le_cutX' hT
  refine le_trans (farMass_mono (S := p11S α T)
    (w' := fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      (nu α (⌊x.1.1⌋₊, ⌊x.1.2⌋₊)) ^ (-(1/2:ℝ)) *
        (nu α (⌊x.2.1⌋₊, ⌊x.2.2⌋₊)) ^ (-(1/2:ℝ))) ?_) ?_
  · intro p hp
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    have h1 : (⌊(((z.1.1 : ℕ)) : ℝ)⌋₊ : ℕ) = z.1.1 := Nat.floor_natCast _
    have h2 : (⌊(((z.1.2 : ℕ)) : ℝ)⌋₊ : ℕ) = z.1.2 := Nat.floor_natCast _
    have h3 : (⌊(((z.2.1 : ℕ)) : ℝ)⌋₊ : ℕ) = z.2.1 := Nat.floor_natCast _
    have h4 : (⌊(((z.2.2 : ℕ)) : ℝ)⌋₊ : ℕ) = z.2.2 := Nat.floor_natCast _
    simp only [p11w, h1, h2, h3, h4]
    exact p11w_le_inv hα hN0 hNX z
  · unfold farMass
    simp only [p11lam, phase]
    rw [sum_p11S α T (fun z1 z2 =>
      if s < |T * (Real.log (nu α z2) - Real.log (nu α z1))| then
        (nu α z1) ^ (-(1/2:ℝ)) * (nu α z2) ^ (-(1/2:ℝ)) *
          |T * (Real.log (nu α z2) - Real.log (nu α z1))| ^ (-3 : ℤ) else 0)]

end D4

#print axioms D4.intervalIntegral_re_eq
#print axioms D4.integral_sigma_cos_eq
#print axioms D4.ampBf_nonneg
#print axioms D4.abs_integral_sigma_AB_le
#print axioms D4.p11w_nonneg
#print axioms D4.p11_reindex
#print axioms D4.farMass_smul
#print axioms D4.far_window_gives_T_mul
#print axioms D4.p11Data_of_mass_bounds
#print axioms D4.farMass_mono
#print axioms D4.p11w_farMass_le
