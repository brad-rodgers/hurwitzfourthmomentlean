import Assumed

/-!
# AFE, piece P1: the Mellin transform of `Φ` and its decay

With `Φ = D4.Phi` (`1` on `x ≤ 1`, `0` on `x ≥ 2`, smooth), set

  `MPhiNum w = ∫₁² Φ'(x) x^w dx`,   `MPhi w = −w⁻¹ · MPhiNum w`.

`MPhiNum` is entire, `MPhiNum 0 = −1` (so `MPhi` has a simple pole at `0` with residue `1`), and
`MPhiNum` decays faster than any power of `|Im w|` on every half-plane `Re w ≤ b`.  This file
proves those facts. The identification with `mellin Φ` (for `Re w > 0`) and `mellin (Φ − 1)` (for
`Re w < 0`) comes next.

The decay is by iterated integration by parts over the class `Bump12` of smooth functions
vanishing off `(1,2)`, which is closed under `deriv`.
-/

open MeasureTheory intervalIntegral Set Filter Topology
open scoped ContDiff Interval

noncomputable section

namespace D4.AFE

/-! ## 1. Smooth functions vanishing off `(1,2)` -/

/-- Smooth real functions vanishing outside the open interval `(1,2)`. -/
def Bump12 (g : ℝ → ℝ) : Prop := ContDiff ℝ ∞ g ∧ ∀ x : ℝ, x ∉ Ioo (1 : ℝ) 2 → g x = 0

/-- A continuous function that vanishes on `(-∞,1)` and on `(2,∞)` vanishes off `(1,2)`. -/
lemma vanish_off_Ioo {f : ℝ → ℝ} (hc : Continuous f) (h1 : ∀ x < 1, f x = 0)
    (h2 : ∀ x, 2 < x → f x = 0) : ∀ x : ℝ, x ∉ Ioo (1 : ℝ) 2 → f x = 0 := by
  have hclosed : IsClosed {x : ℝ | f x = 0} := isClosed_eq hc continuous_const
  have hL : Iic (1 : ℝ) ⊆ {x : ℝ | f x = 0} := by
    rw [← closure_Iio' (show (Iio (1 : ℝ)).Nonempty from ⟨0, by norm_num⟩)]
    exact hclosed.closure_subset_iff.2 fun x hx => h1 x hx
  have hR : Ici (2 : ℝ) ⊆ {x : ℝ | f x = 0} := by
    rw [← closure_Ioi' (show (Ioi (2 : ℝ)).Nonempty from ⟨3, by norm_num⟩)]
    exact hclosed.closure_subset_iff.2 fun x hx => h2 x hx
  intro x hx
  rcases le_or_gt x 1 with h | h
  · exact hL h
  · have : 2 ≤ x := by
      by_contra h'
      exact hx ⟨h, lt_of_not_ge h'⟩
    exact hR this

/-- `deriv` of a function that is locally constant on `(-∞,1)` and on `(2,∞)` and is `C¹` vanishes
off `(1,2)`. -/
lemma deriv_vanish_off_Ioo {f : ℝ → ℝ} (hc : Continuous (deriv f)) (c₁ c₂ : ℝ)
    (h1 : ∀ x < 1, f x = c₁) (h2 : ∀ x, 2 < x → f x = c₂) :
    ∀ x : ℝ, x ∉ Ioo (1 : ℝ) 2 → deriv f x = 0 := by
  refine vanish_off_Ioo hc (fun x hx => ?_) (fun x hx => ?_)
  · have hev : f =ᶠ[𝓝 x] fun _ => c₁ :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => h1 y hy
    rw [hev.deriv_eq]
    exact deriv_const x c₁
  · have hev : f =ᶠ[𝓝 x] fun _ => c₂ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => h2 y hy
    rw [hev.deriv_eq]
    exact deriv_const x c₂

lemma Bump12.deriv {g : ℝ → ℝ} (hg : Bump12 g) : Bump12 (deriv g) := by
  have hd := (contDiff_infty_iff_deriv.1 hg.1)
  refine ⟨hd.2, deriv_vanish_off_Ioo hd.2.continuous 0 0 (fun x hx => ?_) (fun x hx => ?_)⟩
  · exact hg.2 x fun h => by linarith [h.1]
  · exact hg.2 x fun h => by linarith [h.2]

lemma Bump12.continuous {g : ℝ → ℝ} (hg : Bump12 g) : Continuous g := hg.1.continuous

lemma Bump12.differentiable {g : ℝ → ℝ} (hg : Bump12 g) : Differentiable ℝ g :=
  (contDiff_infty_iff_deriv.1 hg.1).1

lemma Phi_eq_one_of_le {x : ℝ} (h : x ≤ 1) : Phi x = 1 := Phi_eq_one' h

/-- `Φ'` is in `Bump12`. -/
lemma bump12_deriv_Phi : Bump12 (deriv Phi) := by
  have hd := contDiff_infty_iff_deriv.1 contDiff_Phi
  exact ⟨hd.2, deriv_vanish_off_Ioo hd.2.continuous 1 0 (fun x hx => Phi_eq_one_of_le hx.le)
    (fun x hx => Phi_eq_zero hx.le)⟩

/-! ## 2. One integration by parts -/

/-- `I g w = ∫₁² g(x) x^w dx`. -/
def I12 (g : ℝ → ℝ) (w : ℂ) : ℂ := ∫ x in (1 : ℝ)..2, (g x : ℂ) * (x : ℂ) ^ w

lemma intervalIntegrable_cpow12 (w : ℂ) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ w) volume 1 2 :=
  intervalIntegrable_cpow (Or.inr (by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    intro h
    exact absurd h.1 (by norm_num)))

/-- One integration by parts: `I g w = −(w+1)⁻¹ · I g' (w+1)`. -/
lemma I12_ibp {g : ℝ → ℝ} (hg : Bump12 g) {w : ℂ} (hw : w + 1 ≠ 0) :
    I12 g w = -(1 / (w + 1)) * I12 (deriv g) (w + 1) := by
  have hw' : w ≠ -1 := by
    intro h; apply hw; rw [h]; ring
  have hmem : ∀ x ∈ [[(1 : ℝ), 2]], x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    exact ne_of_gt (by linarith [hx.1])
  have hu : ∀ x ∈ [[(1 : ℝ), 2]], HasDerivAt (fun y : ℝ => (g y : ℂ)) ((deriv g x : ℝ) : ℂ) x :=
    fun x _ => (hg.differentiable x).hasDerivAt.ofReal_comp
  have hv : ∀ x ∈ [[(1 : ℝ), 2]],
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (w + 1) / (w + 1)) ((x : ℂ) ^ w) x :=
    fun x hx => hasDerivAt_ofReal_cpow_const' (hmem x hx) hw'
  have hu' : IntervalIntegrable (fun x : ℝ => ((deriv g x : ℝ) : ℂ)) volume 1 2 :=
    (Complex.continuous_ofReal.comp hg.deriv.continuous).intervalIntegrable _ _
  have h := integral_mul_deriv_eq_deriv_mul hu hv hu' (intervalIntegrable_cpow12 w)
  have h1 : g 1 = 0 := hg.2 1 fun h => by linarith [h.1]
  have h2 : g 2 = 0 := hg.2 2 fun h => by linarith [h.2]
  unfold I12
  rw [h, h1, h2]
  have hfun : (fun x : ℝ => ((deriv g x : ℝ) : ℂ) * ((x : ℂ) ^ (w + 1) / (w + 1)))
      = fun x : ℝ => (((deriv g x : ℝ) : ℂ) * (x : ℂ) ^ (w + 1)) / (w + 1) := by
    funext x; ring
  rw [hfun, intervalIntegral.integral_div]
  push_cast
  ring

/-! ## 3. Decay by iteration -/

/-- The trivial bound: `‖I g w‖ ≤ B · 2^{max b 0}` when `|g| ≤ B` on `[1,2]` and `Re w ≤ b`. -/
lemma norm_I12_le {g : ℝ → ℝ} {B b : ℝ} (hB : ∀ x ∈ Icc (1 : ℝ) 2, |g x| ≤ B) {w : ℂ}
    (hw : w.re ≤ b) : ‖I12 g w‖ ≤ B * 2 ^ max b 0 := by
  unfold I12
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2)
    (C := B * 2 ^ max b 0) (f := fun x : ℝ => (g x : ℂ) * (x : ℂ) ^ w) ?_
  · norm_num at h
    exact h
  intro x hx
  rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  have hx1 : 1 ≤ x := hx.1.le
  have hx0 : 0 < x := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hpow : x ^ w.re ≤ 2 ^ max b 0 := by
    calc x ^ w.re ≤ x ^ max b 0 :=
          Real.rpow_le_rpow_of_exponent_le hx1 (le_trans hw (le_max_left _ _))
      _ ≤ 2 ^ max b 0 := Real.rpow_le_rpow hx0.le hx.2 (le_max_right _ _)
  have hBx := hB x ⟨hx1, hx.2⟩
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hBx
  exact mul_le_mul hBx hpow (by positivity) hB0

/-- **Iterated integration by parts.**  For `g ∈ Bump12`, `k : ℕ` and `b : ℝ` there is `C` with
`‖I g w‖ · ∏_{j<k} ‖w + j + 1‖ ≤ C` whenever `Re w ≤ b` and none of the factors vanishes. -/
theorem I12_decay (k : ℕ) : ∀ g : ℝ → ℝ, Bump12 g → ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : ℂ, w.re ≤ b → (∀ j < k, w + ((j + 1 : ℕ) : ℂ) ≠ 0) →
      ‖I12 g w‖ * ∏ j ∈ Finset.range k, ‖w + ((j + 1 : ℕ) : ℂ)‖ ≤ C := by
  induction k with
  | zero =>
    intro g hg b
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    refine ⟨max B 0 * 2 ^ max b 0, by positivity, fun w hw _ => ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    refine norm_I12_le (fun x hx => ?_) hw
    exact le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left _ _)
  | succ k ih =>
    intro g hg b
    obtain ⟨C, hC0, hC⟩ := ih (deriv g) hg.deriv (b + 1)
    refine ⟨C, hC0, fun w hw hne => ?_⟩
    have hw1 : w + 1 ≠ 0 := by
      have := hne 0 (Nat.succ_pos k)
      simpa using this
    rw [I12_ibp hg hw1, Finset.prod_range_succ']
    have hre : (w + 1).re ≤ b + 1 := by simp; linarith
    have hne' : ∀ j < k, (w + 1) + ((j + 1 : ℕ) : ℂ) ≠ 0 := by
      intro j hj
      have := hne (j + 1) (by omega)
      convert this using 1
      push_cast; ring
    have key := hC (w + 1) hre hne'
    have hprod : ∏ j ∈ Finset.range k, ‖w + ((j + 1 + 1 : ℕ) : ℂ)‖
        = ∏ j ∈ Finset.range k, ‖(w + 1) + ((j + 1 : ℕ) : ℂ)‖ := by
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
    have h0 : ‖w + ((0 + 1 : ℕ) : ℂ)‖ = ‖w + 1‖ := by simp
    rw [hprod, h0, norm_mul, norm_neg, norm_div, norm_one]
    have hn : ‖w + 1‖ ≠ 0 := norm_ne_zero_iff.2 hw1
    calc 1 / ‖w + 1‖ * ‖I12 (deriv g) (w + 1)‖
          * ((∏ j ∈ Finset.range k, ‖(w + 1) + ((j + 1 : ℕ) : ℂ)‖) * ‖w + 1‖)
        = ‖I12 (deriv g) (w + 1)‖ * ∏ j ∈ Finset.range k, ‖(w + 1) + ((j + 1 : ℕ) : ℂ)‖ := by
          field_simp
      _ ≤ C := key

/-! ## 4. The Mellin transform of `Φ` -/

/-- `MPhiNum w = ∫₁² Φ'(x) x^w dx` (entire in `w`). -/
def MPhiNum (w : ℂ) : ℂ := I12 (deriv Phi) w

/-- The (continued) Mellin transform of `Φ`: `MΦ(w) = −w⁻¹ ∫₁² Φ'(x) x^w dx`. -/
def MPhi (w : ℂ) : ℂ := -(1 / w) * MPhiNum w

/-- `MPhiNum 0 = Φ(2) − Φ(1) = −1`: the residue of `MΦ` at `0` is `1`. -/
theorem MPhiNum_zero : MPhiNum 0 = -1 := by
  have hd := contDiff_infty_iff_deriv.1 contDiff_Phi
  unfold MPhiNum I12
  simp only [Complex.cpow_zero, mul_one]
  rw [intervalIntegral.integral_ofReal,
    integral_deriv_eq_sub (fun x _ => hd.1 x) (hd.2.continuous.intervalIntegrable _ _),
    Phi_eq_zero (le_refl 2), Phi_eq_one_of_le (le_refl 1)]
  norm_num

/-- **Rapid decay of `MPhiNum`** on half-planes: for every `k` and `b` there is `C` with
`‖MPhiNum w‖ ≤ C / |Im w|^k` for `Re w ≤ b`, `Im w ≠ 0`. -/
theorem MPhiNum_decay (k : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ b → w.im ≠ 0 →
    ‖MPhiNum w‖ ≤ C / |w.im| ^ k := by
  obtain ⟨C, hC0, hC⟩ := I12_decay k (deriv Phi) bump12_deriv_Phi b
  refine ⟨C, hC0, fun w hw him => ?_⟩
  have hne : ∀ j < k, w + ((j + 1 : ℕ) : ℂ) ≠ 0 := by
    intro j _ h
    apply him
    have := congrArg Complex.im h
    simpa using this
  have key := hC w hw hne
  have him0 : 0 < |w.im| := abs_pos.2 him
  have hprod : |w.im| ^ k ≤ ∏ j ∈ Finset.range k, ‖w + ((j + 1 : ℕ) : ℂ)‖ := by
    have hc : |w.im| ^ k = ∏ _j ∈ Finset.range k, |w.im| := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hc]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg w.im) fun j _ => ?_
    have h1 := Complex.abs_im_le_norm (w + ((j + 1 : ℕ) : ℂ))
    simpa using h1
  rw [le_div_iff₀ (by positivity)]
  calc ‖MPhiNum w‖ * |w.im| ^ k
      ≤ ‖MPhiNum w‖ * ∏ j ∈ Finset.range k, ‖w + ((j + 1 : ℕ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ C := key

/-- **Rapid decay of `MΦ`**: `‖MΦ(w)‖ ≤ C / |Im w|^k` for `Re w ≤ b`, `|Im w| ≥ 1`. -/
theorem MPhi_decay (k : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ b → 1 ≤ |w.im| →
    ‖MPhi w‖ ≤ C / |w.im| ^ k := by
  obtain ⟨C, hC0, hC⟩ := MPhiNum_decay k b
  refine ⟨C, hC0, fun w hw him => ?_⟩
  have him0 : w.im ≠ 0 := fun h => by rw [h, abs_zero] at him; linarith
  have hw1 : 1 ≤ ‖w‖ := le_trans him (Complex.abs_im_le_norm w)
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; linarith
  unfold MPhi
  rw [norm_mul, norm_neg, norm_div, norm_one]
  calc 1 / ‖w‖ * ‖MPhiNum w‖ ≤ 1 * ‖MPhiNum w‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_one (by positivity)]
        exact hw1
    _ = ‖MPhiNum w‖ := one_mul _
    _ ≤ C / |w.im| ^ k := hC w hw him0

/-! ## 5. Identification with Mellin transforms -/

lemma PhiC_continuous : Continuous fun x : ℝ => (Phi x : ℂ) :=
  Complex.continuous_ofReal.comp contDiff_Phi.continuous

/-- Integration by parts on `[1,2]` for `(Φ − c) x^{w−1}`. -/
lemma integral12_Phi_sub (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ∫ x in (1 : ℝ)..2, ((Phi x : ℂ) - c) * (x : ℂ) ^ (w - 1)
      = -c * (2 : ℂ) ^ w / w - (1 - c) / w - (1 / w) * MPhiNum w := by
  have hw' : w - 1 ≠ -1 := by
    intro h; apply hw; linear_combination h
  have hmem : ∀ x ∈ [[(1 : ℝ), 2]], x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    exact ne_of_gt (by linarith [hx.1])
  have hd := contDiff_infty_iff_deriv.1 contDiff_Phi
  have hu : ∀ x ∈ [[(1 : ℝ), 2]],
      HasDerivAt (fun y : ℝ => (Phi y : ℂ) - c) ((deriv Phi x : ℝ) : ℂ) x :=
    fun x _ => ((hd.1 x).hasDerivAt.ofReal_comp).sub_const c
  have hv : ∀ x ∈ [[(1 : ℝ), 2]],
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (w - 1 + 1) / (w - 1 + 1)) ((x : ℂ) ^ (w - 1)) x :=
    fun x hx => hasDerivAt_ofReal_cpow_const' (hmem x hx) hw'
  have hu' : IntervalIntegrable (fun x : ℝ => ((deriv Phi x : ℝ) : ℂ)) volume 1 2 :=
    (Complex.continuous_ofReal.comp hd.2.continuous).intervalIntegrable _ _
  have h := integral_mul_deriv_eq_deriv_mul hu hv hu' (intervalIntegrable_cpow12 (w - 1))
  rw [h]
  simp only [sub_add_cancel]
  rw [Phi_eq_zero (le_refl 2), Phi_eq_one_of_le (le_refl 1)]
  have hfun : (fun x : ℝ => ((deriv Phi x : ℝ) : ℂ) * ((x : ℂ) ^ w / w))
      = fun x : ℝ => (((deriv Phi x : ℝ) : ℂ) * (x : ℂ) ^ w) / w := by
    funext x; ring
  rw [hfun, intervalIntegral.integral_div]
  unfold MPhiNum I12
  push_cast
  rw [Complex.one_cpow]
  field_simp
  ring

/-- **`MΦ` is the Mellin transform of `Φ`** on `Re w > 0`. -/
theorem mellin_Phi {w : ℂ} (hw : 0 < w.re) : mellin (fun x => (Phi x : ℂ)) w = MPhi w := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  unfold mellin
  simp only [smul_eq_mul]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (s := Ioc (0 : ℝ) 2) measurableSet_Ioi
    Ioc_subset_Ioi_self ?_]
  swap
  · rintro x ⟨hx0, hx2⟩
    have : 2 ≤ x := by
      by_contra h
      exact hx2 ⟨hx0, (not_le.1 h).le⟩
    simp [Phi_eq_zero this]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hi01 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (w - 1) * (Phi x : ℂ)) volume 0 1 :=
    (intervalIntegrable_cpow' (by simp; linarith)).mul_continuousOn PhiC_continuous.continuousOn
  have hi12 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (w - 1) * (Phi x : ℂ)) volume 1 2 :=
    (intervalIntegrable_cpow12 _).mul_continuousOn PhiC_continuous.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi12]
  have h01 : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (Phi x : ℂ)
      = ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simp [Phi_eq_one_of_le hx.2]
  have h12 : ∫ x in (1 : ℝ)..2, (x : ℂ) ^ (w - 1) * (Phi x : ℂ)
      = ∫ x in (1 : ℝ)..2, ((Phi x : ℂ) - 0) * (x : ℂ) ^ (w - 1) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [h01, h12, integral12_Phi_sub 0 hw0, integral_cpow (Or.inl (by simp; linarith))]
  simp only [sub_add_cancel]
  push_cast
  rw [Complex.zero_cpow hw0, Complex.one_cpow]
  unfold MPhi
  field_simp
  ring

/-- **`MΦ` is the Mellin transform of `Φ − 1`** on `Re w < 0`. -/
theorem mellin_Phi_sub_one {w : ℂ} (hw : w.re < 0) :
    mellin (fun x => (Phi x : ℂ) - 1) w = MPhi w := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  unfold mellin
  simp only [smul_eq_mul]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (s := Ioi (1 : ℝ)) measurableSet_Ioi
    (Ioi_subset_Ioi zero_le_one) ?_]
  swap
  · rintro x ⟨_, hx1⟩
    have : x ≤ 1 := not_lt.1 hx1
    simp [Phi_eq_one_of_le this]
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  have hint2 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (w - 1) * ((Phi x : ℂ) - 1)) (Ioi 2) := by
    have h : IntegrableOn (fun x : ℝ => -((x : ℂ) ^ (w - 1))) (Ioi 2) :=
      (integrableOn_Ioi_cpow_of_lt (a := w - 1) (by simp; linarith)
        (by norm_num : (0 : ℝ) < 2)).neg
    refine MeasureTheory.IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    simp [Phi_eq_zero (le_of_lt (show (2:ℝ) < x from hx))]
  have hint12 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (w - 1) * ((Phi x : ℂ) - 1)) (Ioc 1 2) := by
    have : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (w - 1) * ((Phi x : ℂ) - 1)) volume 1 2 :=
      (intervalIntegrable_cpow12 (w - 1)).mul_continuousOn
        (PhiC_continuous.sub (continuous_const (y := (1 : ℂ)))).continuousOn
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 this
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint12 hint2]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have h2 : ∫ x in Ioi (2 : ℝ), (x : ℂ) ^ (w - 1) * ((Phi x : ℂ) - 1)
      = -∫ x in Ioi (2 : ℝ), (x : ℂ) ^ (w - 1) := by
    rw [← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp [Phi_eq_zero (le_of_lt hx)]
  have h12 : ∫ x in (1 : ℝ)..2, (x : ℂ) ^ (w - 1) * ((Phi x : ℂ) - 1)
      = ∫ x in (1 : ℝ)..2, ((Phi x : ℂ) - 1) * (x : ℂ) ^ (w - 1) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [h2, h12, integral12_Phi_sub 1 hw0,
    integral_Ioi_cpow_of_lt (by simp; linarith) (by norm_num)]
  simp only [sub_add_cancel]
  unfold MPhi
  push_cast
  field_simp
  ring

/-- **The Mellin transform of `Φ̃(x) = 1 − Φ(1/x)`** is `−MΦ(−w)` on `Re w > 0`. -/
theorem mellin_PhiTilde {w : ℂ} (hw : 0 < w.re) :
    mellin (fun x => (PhiTilde x : ℂ)) w = -MPhi (-w) := by
  have h1 : (fun x : ℝ => (PhiTilde x : ℂ)) = fun x => (fun y : ℝ => -((Phi y : ℂ) - 1)) x⁻¹ := by
    funext x; simp [PhiTilde]
  rw [h1, mellin_comp_inv (fun y : ℝ => -((Phi y : ℂ) - 1)) w]
  have h2 : mellin (fun y : ℝ => -((Phi y : ℂ) - 1)) (-w)
      = -mellin (fun y : ℝ => (Phi y : ℂ) - 1) (-w) := by
    unfold mellin
    simp only [smul_neg]
    exact MeasureTheory.integral_neg _
  rw [h2, mellin_Phi_sub_one (by simp; linarith)]

/-! ## 6. `MPhiNum` is entire -/

/-- `MPhiNum` as a Mellin transform of the compactly supported `x ↦ x Φ'(x)`. -/
lemma MPhiNum_eq_mellin (w : ℂ) :
    MPhiNum w = mellin (fun x : ℝ => ((x * deriv Phi x : ℝ) : ℂ)) w := by
  have hv := bump12_deriv_Phi.2
  unfold mellin
  simp only [smul_eq_mul]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (s := Ioc (1 : ℝ) 2) measurableSet_Ioi
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)) ?_]
  swap
  · rintro x ⟨_, hx⟩
    have : deriv Phi x = 0 := hv x fun h => hx ⟨h.1, h.2.le⟩
    simp [this]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  unfold MPhiNum I12
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hx.1])
  rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
  push_cast
  field_simp

/-- **`MPhiNum` is entire.** -/
theorem differentiable_MPhiNum : Differentiable ℂ MPhiNum := by
  intro w
  have hv := bump12_deriv_Phi.2
  have hcont : Continuous fun x : ℝ => ((x * deriv Phi x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_id.mul (contDiff_infty_iff_deriv.1 contDiff_Phi).2.continuous)
  have htop : (fun x : ℝ => ((x * deriv Phi x : ℝ) : ℂ)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have : deriv Phi x = 0 := hv x fun h => by linarith [h.2]
    simp [this]
  have hbot : (fun x : ℝ => ((x * deriv Phi x : ℝ) : ℂ)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    have : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [this] with x hx
    have : deriv Phi x = 0 := hv x fun h => by linarith [h.1, (show x < 1 from hx)]
    simp [this]
  have hfun : MPhiNum = mellin (fun x : ℝ => ((x * deriv Phi x : ℝ) : ℂ)) :=
    funext MPhiNum_eq_mellin
  rw [hfun]
  exact mellin_differentiableAt_of_isBigO_rpow (a := w.re + 1) (b := w.re - 1)
    (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (htop.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith)
    (hbot.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith)

/-- `MΦ` is holomorphic away from `0`. -/
theorem differentiableAt_MPhi {w : ℂ} (hw : w ≠ 0) : DifferentiableAt ℂ MPhi w := by
  unfold MPhi
  exact ((differentiableAt_const _).div differentiableAt_id hw).neg.mul
    (differentiable_MPhiNum w)

end D4.AFE

#print axioms D4.AFE.I12_decay
#print axioms D4.AFE.MPhiNum_zero
#print axioms D4.AFE.MPhiNum_decay
#print axioms D4.AFE.MPhi_decay
#print axioms D4.AFE.mellin_Phi
#print axioms D4.AFE.mellin_Phi_sub_one
#print axioms D4.AFE.mellin_PhiTilde
#print axioms D4.AFE.differentiable_MPhiNum
#print axioms D4.AFE.differentiableAt_MPhi
