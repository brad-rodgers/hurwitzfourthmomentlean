import AfeVertical
import AfeZetaBound
import AfeRect

/-!
# AFE, piece P9 (part 2): shifting the `DP` integral past both poles

With `s = 1/2 + it` and
`Fint α t N w = ζ(s+w,α)² N^w MΦ(w)` (the integrand of P4):

`contour_shift`: for `c ∈ [−3/4, −1/2]` there is `C` such that, for `α ∈ [α₀,1]`, `t ≥ 2`, `N > 0`,
`‖(1/2π)∫ Fint(1+iτ) dτ − (1/2π)∫ Fint(c+iτ) dτ − ζ(s,α)²‖ ≤ C (N + N^c + t⁴)/t⁵`.

The pole at `w = 0` is removed exactly. On `w ≠ 0`,
`g(w) := −MΦnum(w) · dslope f 0 w = Fint(w) − ζ(s)² MΦ(w)`, where `f(w) = ζ(s+w)² N^w`, and the
vertical integrals of `MΦ` differ by exactly `2π` (P2 at `y = 1`).  The pole at `w = 1 − s` lies in a
unit box at height `−t`, where `MΦ` is `O(t^{−5})`.  `vertical_diff_bound` (P9 part 1) bounds its
contribution.

Also exported for P10: `norm_zeta_line`, `norm_Fint_line`, `integrable_Fint_line`.
-/

open Complex HurwitzZeta Real MeasureTheory Filter Topology

noncomputable section

namespace D4.AFE

/-- The integrand of P4: `ζ(s+w,α)² N^w MΦ(w)`, `s = 1/2 + it`. -/
def Fint (α t N : ℝ) (w : ℂ) : ℂ :=
  hurwitzZeta α (1 / 2 + t * I + w) ^ 2 * (N : ℂ) ^ w * MPhi w

/-- The P6 bound in the range used here. -/
def ZetaBd (α₀ Cζ : ℝ) : Prop :=
  ∀ α, α₀ ≤ α → α ≤ 1 → ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 3 / 2 → 1 / 2 ≤ ‖z - 1‖ →
    ‖hurwitzZeta α z‖ ≤ Cζ * (1 + ‖z‖) ^ 2

lemma exists_zetaBd {α₀ : ℝ} (hα₀ : 0 < α₀) : ∃ Cζ, 0 < Cζ ∧ ZetaBd α₀ Cζ :=
  hurwitzZeta_strip_bound hα₀ (a := -1 / 4) (b := 3 / 2) (by norm_num)

lemma rpow_le_add_of_mem {N x c : ℝ} (hN : 0 < N) (hcx : c ≤ x) (hx1 : x ≤ 1) :
    N ^ x ≤ N + N ^ c := by
  have := rpow_neg_le_add hN (show -1 ≤ -x by linarith) (show -x ≤ -c by linarith)
  simp only [neg_neg, Real.rpow_one] at this
  linarith

/-- `ζ(s + x + iτ)` on a vertical line `x ∈ [−3/4, 0] ∪ {1}`. -/
lemma norm_zeta_line {α₀ Cζ : ℝ} (hζ : ZetaBd α₀ Cζ) (hCζ : 0 ≤ Cζ) {α : ℝ} (h1 : α₀ ≤ α)
    (h2 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) {x τ : ℝ} (hx1 : -3 / 4 ≤ x) (hx2 : x ≤ 1)
    (hx3 : x ≤ 0 ∨ 1 ≤ x) :
    ‖hurwitzZeta α (1 / 2 + t * I + (x + τ * I))‖ ≤ 2 * Cζ * (3 + t) ^ 2 * (1 + τ ^ 2) := by
  set z : ℂ := 1 / 2 + t * I + (x + τ * I) with hz
  have hre : z.re = 1 / 2 + x := by simp [hz]
  have him : z.im = t + τ := by simp [hz]
  have hz1 : 1 / 2 ≤ ‖z - 1‖ := by
    have := Complex.abs_re_le_norm (z - 1)
    rw [sub_re, hre, one_re] at this
    rcases hx3 with h | h
    · rw [abs_of_nonpos (by linarith)] at this; linarith
    · rw [abs_of_nonneg (by linarith)] at this; linarith
  have hnorm : ‖z‖ ≤ 3 / 2 + t + |τ| := by
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [hre, him] at this
    have h1 : |1 / 2 + x| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |t + τ| ≤ t + |τ| := (abs_add_le t τ).trans (by rw [abs_of_nonneg ht])
    linarith
  have hb := hζ α h1 h2 z (by rw [hre]; linarith) (by rw [hre]; linarith) hz1
  have hsq : (1 + ‖z‖) ^ 2 ≤ 2 * (3 + t) ^ 2 * (1 + τ ^ 2) := by
    have h0 : 0 ≤ 1 + ‖z‖ := by positivity
    have h3 : 1 + ‖z‖ ≤ (3 + t) * (1 + |τ|) := by
      nlinarith [abs_nonneg τ, mul_nonneg ht (abs_nonneg τ)]
    have h4 : (1 + |τ|) ^ 2 ≤ 2 * (1 + τ ^ 2) := by
      nlinarith [sq_abs τ, abs_nonneg τ, sq_nonneg (|τ| - 1)]
    calc (1 + ‖z‖) ^ 2 ≤ ((3 + t) * (1 + |τ|)) ^ 2 := pow_le_pow_left₀ h0 h3 2
      _ = (3 + t) ^ 2 * (1 + |τ|) ^ 2 := by ring
      _ ≤ (3 + t) ^ 2 * (2 * (1 + τ ^ 2)) := by gcongr
      _ = _ := by ring
  calc _ ≤ Cζ * (1 + ‖z‖) ^ 2 := hb
    _ ≤ Cζ * (2 * (3 + t) ^ 2 * (1 + τ ^ 2)) := mul_le_mul_of_nonneg_left hsq hCζ
    _ = _ := by ring

lemma norm_Fint_line {α₀ Cζ : ℝ} (hζ : ZetaBd α₀ Cζ) (hCζ : 0 ≤ Cζ) {α : ℝ} (h1 : α₀ ≤ α)
    (h2 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) {N : ℝ} (hN : 0 < N) {x τ : ℝ} (hx1 : -3 / 4 ≤ x)
    (hx2 : x ≤ 1) (hx3 : x ≤ 0 ∨ 1 ≤ x) :
    ‖Fint α t N (x + τ * I)‖
      ≤ 4 * Cζ ^ 2 * (3 + t) ^ 4 * N ^ x * ((1 + τ ^ 2) ^ 2 * ‖MPhi (x + τ * I)‖) := by
  have hz := norm_zeta_line hζ hCζ h1 h2 ht (τ := τ) hx1 hx2 hx3
  unfold Fint
  rw [norm_mul, norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos hN]
  have hre : ((x : ℂ) + τ * I).re = x := by simp
  rw [hre]
  have hz0 := norm_nonneg (hurwitzZeta α (1 / 2 + t * I + (x + τ * I)))
  have hsq : ‖hurwitzZeta α (1 / 2 + t * I + (x + τ * I))‖ ^ 2
      ≤ (2 * Cζ * (3 + t) ^ 2 * (1 + τ ^ 2)) ^ 2 := pow_le_pow_left₀ hz0 hz 2
  have hNx := Real.rpow_nonneg hN.le x
  have hM := norm_nonneg (MPhi (x + τ * I))
  calc ‖hurwitzZeta α (1 / 2 + t * I + (x + τ * I))‖ ^ 2 * N ^ x * ‖MPhi (x + τ * I)‖
      ≤ (2 * Cζ * (3 + t) ^ 2 * (1 + τ ^ 2)) ^ 2 * N ^ x * ‖MPhi (x + τ * I)‖ := by gcongr
    _ = _ := by ring

lemma continuous_zeta_line (α t : ℝ) {x : ℝ} (hx : x ≠ 1 / 2) :
    Continuous fun τ : ℝ => hurwitzZeta α (1 / 2 + t * I + (x + τ * I)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  have hne : (1 / 2 + t * I + (x + τ * I) : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    apply hx
    linarith
  exact ContinuousAt.comp (g := hurwitzZeta α) (f := fun τ : ℝ => (1 / 2 + t * I + (x + τ * I) : ℂ))
    (differentiableAt_hurwitzZeta _ hne).continuousAt (by fun_prop)

lemma integrable_Fint_line {α₀ Cζ : ℝ} (hζ : ZetaBd α₀ Cζ) (hCζ : 0 ≤ Cζ) {α : ℝ} (h1 : α₀ ≤ α)
    (h2 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) {N : ℝ} (hN : 0 < N) {x : ℝ} (hx1 : -3 / 4 ≤ x)
    (hx2 : x ≤ 1) (hx3 : x < 0 ∨ 1 ≤ x) :
    Integrable fun τ : ℝ => Fint α t N (x + τ * I) := by
  have hx0 : x ≠ 0 := by rcases hx3 with h | h <;> intro h' <;> linarith
  have hx3' : x ≤ 0 ∨ 1 ≤ x := hx3.imp le_of_lt id
  obtain ⟨C₃, hC₃0, hC₃⟩ := MPhi_vertical_bound hx0 3
  set D : ℝ := 4 * Cζ ^ 2 * (3 + t) ^ 4 * N ^ x * C₃ with hD
  have hcont : Continuous fun τ : ℝ => Fint α t N (x + τ * I) := by
    unfold Fint
    have hN' : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
    refine (((continuous_zeta_line α t (by rcases hx3 with h | h <;> intro h' <;> linarith)).pow
      2).mul ?_).mul (continuous_MPhi_vertical hx0)
    exact Continuous.const_cpow (by fun_prop) (Or.inl hN')
  refine (integrable_inv_one_add_sq.const_mul D).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  have hb := norm_Fint_line hζ hCζ h1 h2 ht hN (τ := τ) hx1 hx2 hx3'
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  have hM : (1 + τ ^ 2) ^ 2 * ‖MPhi (x + τ * I)‖ ≤ C₃ * (1 + τ ^ 2)⁻¹ := by
    have := hC₃ τ
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (1 + τ ^ 2) ^ 2 * ‖MPhi (x + τ * I)‖ * (1 + τ ^ 2)
        = ‖MPhi (x + τ * I)‖ * (1 + τ ^ 2) ^ 3 := by ring
      _ ≤ C₃ := this
  have hpre : 0 ≤ 4 * Cζ ^ 2 * (3 + t) ^ 4 * N ^ x := by
    have := Real.rpow_nonneg hN.le x
    positivity
  calc ‖Fint α t N (x + τ * I)‖
      ≤ 4 * Cζ ^ 2 * (3 + t) ^ 4 * N ^ x * ((1 + τ ^ 2) ^ 2 * ‖MPhi (x + τ * I)‖) := hb
    _ ≤ 4 * Cζ ^ 2 * (3 + t) ^ 4 * N ^ x * (C₃ * (1 + τ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hM hpre
    _ = D * (1 + τ ^ 2)⁻¹ := by rw [hD]; ring

lemma mellinInv_MPhi_one (σ : ℝ) :
    mellinInv σ MPhi 1 = 1 / (2 * π) * ∫ τ : ℝ, MPhi (σ + τ * I) := by
  unfold mellinInv
  simp only [ofReal_one, one_cpow, one_smul, Complex.real_smul]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **P9: the contour shift for the `DP` integral.** -/
theorem contour_shift {α₀ : ℝ} (hα₀ : 0 < α₀) {c : ℝ} (hc1 : -3 / 4 ≤ c) (hc2 : c ≤ -1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ α, α₀ ≤ α → α ≤ 1 → ∀ t : ℝ, 2 ≤ t → ∀ N : ℝ, 0 < N →
      ‖1 / (2 * π) * (∫ τ : ℝ, Fint α t N ((1 : ℝ) + τ * I))
          - 1 / (2 * π) * (∫ τ : ℝ, Fint α t N (c + τ * I))
          - hurwitzZeta α (1 / 2 + t * I) ^ 2‖ ≤ C * (N + N ^ c + t ^ 4) / t ^ 5 := by
  obtain ⟨Cζ, hCζ, hζ⟩ := exists_zetaBd hα₀
  obtain ⟨C₅, hC₅0, hC₅⟩ := MPhi_decay 5 1
  refine ⟨32 * 97 * C₅ * Cζ ^ 2 + 1, by positivity, fun α h1 h2 t ht N hN => ?_⟩
  have ht0 : 0 < t := by linarith
  have hN' : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  set s : ℂ := 1 / 2 + t * I with hs
  set f : ℂ → ℂ := fun w => hurwitzZeta α (s + w) ^ 2 * (N : ℂ) ^ w with hf
  set g : ℂ → ℂ := fun w => -MPhiNum w * dslope f 0 w with hg
  have hNc : 0 ≤ N + N ^ c := by have := Real.rpow_nonneg hN.le c; positivity
  -- `g = Fint − ζ(s)² MΦ` off `0`
  have hgF : ∀ w : ℂ, w ≠ 0 → g w = Fint α t N w - hurwitzZeta α s ^ 2 * MPhi w := by
    intro w hw
    simp only [hg, hf, Fint, dslope_of_ne _ hw, slope_def_module, smul_eq_mul, MPhi, add_zero,
      cpow_zero, mul_one, sub_zero, hs]
    field_simp
    ring
  -- holomorphy of `g` off `1 − s`
  have hfd : ∀ w : ℂ, s + w ≠ 1 → DifferentiableAt ℂ f w := by
    intro w hw
    have hz : DifferentiableAt ℂ (fun w => hurwitzZeta α (s + w)) w :=
      (differentiableAt_hurwitzZeta _ hw).comp w ((differentiableAt_const s).add differentiableAt_id)
    exact (hz.pow 2).mul (differentiableAt_id.const_cpow (Or.inl hN'))
  have hUo : IsOpen {w : ℂ | s + w ≠ 1} :=
    isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
  have hU : {w : ℂ | s + w ≠ 1} ∈ 𝓝 (0 : ℂ) := by
    refine hUo.mem_nhds ?_
    show s + 0 ≠ 1
    intro h
    have := congrArg Complex.im h
    simp [hs] at this
    linarith
  have hdsl : DifferentiableOn ℂ (dslope f 0) {w | s + w ≠ 1} :=
    (differentiableOn_dslope hU).2 fun w hw => (hfd w hw).differentiableWithinAt
  have hgd : ∀ w : ℂ, s + w ≠ 1 → DifferentiableAt ℂ g w := fun w hw =>
    (differentiable_MPhiNum w).neg.mul ((hdsl w hw).differentiableAt (hUo.mem_nhds hw))
  have hsw : ∀ w : ℂ, s + w = 1 → w.re = 1 / 2 ∧ w.im = -t := by
    intro w h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [hs] at h1 h2
    constructor <;> linarith
  -- bounds for `ζ(s)`
  have hζs : ‖hurwitzZeta α s‖ ^ 2 ≤ 16 * Cζ ^ 2 * t ^ 4 := by
    have hs1 : 1 / 2 ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simp [hs, abs_of_pos ht0] at this
      linarith
    have hb := hζ α h1 h2 s (by simp [hs]; norm_num) (by simp [hs]; norm_num) hs1
    have hsn : ‖s‖ ≤ 1 / 2 + t := by
      have := Complex.norm_le_abs_re_add_abs_im s
      simp [hs, abs_of_pos ht0] at this
      linarith
    have h0 := norm_nonneg (hurwitzZeta α s)
    have hb2 : ‖hurwitzZeta α s‖ ≤ Cζ * (2 * t) ^ 2 :=
      hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        hCζ.le)
    calc ‖hurwitzZeta α s‖ ^ 2 ≤ (Cζ * (2 * t) ^ 2) ^ 2 := pow_le_pow_left₀ h0 hb2 2
      _ = 16 * Cζ ^ 2 * t ^ 4 := by ring
  -- a general bound for `g`
  have hgbound : ∀ w : ℂ, w ≠ 0 → c ≤ w.re → w.re ≤ 1 → 1 ≤ |w.im| → 1 / 2 ≤ ‖s + w - 1‖ →
      ‖g w‖ ≤ (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 * (N + N ^ c) * (C₅ / |w.im| ^ 5)
        + 16 * Cζ ^ 2 * t ^ 4 * (C₅ / |w.im| ^ 5) := by
    intro w hw0 hwc hw1 him hsw1
    rw [hgF w hw0]
    have hz := hζ α h1 h2 (s + w) (by simp [hs]; linarith) (by simp [hs]; linarith) hsw1
    have hMP := hC₅ w hw1 him
    have hNw : ‖(N : ℂ) ^ w‖ ≤ N + N ^ c := by
      rw [norm_cpow_eq_rpow_re_of_pos hN]
      exact rpow_le_add_of_mem hN hwc hw1
    have hz2 : ‖hurwitzZeta α (s + w)‖ ^ 2 ≤ (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hFw : ‖Fint α t N w‖ ≤ (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 * (N + N ^ c) * (C₅ / |w.im| ^ 5) := by
      unfold Fint
      rw [norm_mul, norm_mul, norm_pow]
      have : (1 / 2 + t * I + w : ℂ) = s + w := by rw [hs]
      rw [this]
      gcongr
    have hG : ‖hurwitzZeta α s ^ 2 * MPhi w‖ ≤ 16 * Cζ ^ 2 * t ^ 4 * (C₅ / |w.im| ^ 5) := by
      rw [norm_mul, norm_pow]
      gcongr
    exact (norm_sub_le _ _).trans (add_le_add hFw hG)
  -- the box and the horizontal decay
  set K : ℝ := 32 * C₅ * Cζ ^ 2 * (81 * (N + N ^ c) + 16 * t ^ 4) / t ^ 5 with hK
  set D : ℝ := (625 * Cζ ^ 2 * (N + N ^ c) + 16 * Cζ ^ 2) * C₅ with hD
  have hkey := vertical_diff_bound (g := g) (c := c) (σ := 1) (y₁ := -t - 1 / 2)
    (y₂ := -t + 1 / 2) (K := K) (T₀ := t + 1) (B := fun T => D / T) (by linarith) (by linarith)
    ?hd ?hiσ ?hic (tendsto_const_nhds.div_atTop tendsto_id) ?hgB ?hK
  case hd =>
    intro w hc1' hc2' hor
    apply hgd
    intro h
    obtain ⟨hr, hi⟩ := hsw w h
    rcases hor with h' | h' | h' | h' <;> linarith
  case hiσ =>
    refine ((integrable_Fint_line hζ hCζ.le h1 h2 ht0.le hN (x := 1) (by norm_num) le_rfl
      (Or.inr le_rfl)).sub ((integrable_MPhi_vertical one_ne_zero).const_mul
        (hurwitzZeta α s ^ 2))).congr (Eventually.of_forall fun τ => ?_)
    have hw0 : ((1 : ℝ) : ℂ) + τ * I ≠ 0 := vertical_ne_zero one_ne_zero τ
    simp only [Pi.sub_apply]
    rw [hgF _ hw0]
  case hic =>
    have hc0 : c ≠ 0 := by intro h; linarith
    refine ((integrable_Fint_line hζ hCζ.le h1 h2 ht0.le hN (x := c) hc1 (by linarith)
      (Or.inl (by linarith))).sub ((integrable_MPhi_vertical hc0).const_mul
        (hurwitzZeta α s ^ 2))).congr (Eventually.of_forall fun τ => ?_)
    have hw0 : (c : ℂ) + τ * I ≠ 0 := vertical_ne_zero hc0 τ
    simp only [Pi.sub_apply]
    rw [hgF _ hw0]
  case hgB =>
    intro T hT x hx1 hx2
    have hT1 : 1 ≤ T := by linarith
    have hside : ∀ y : ℝ, |y| = T → ‖g (x + y * I)‖ ≤ D / T := by
      intro y hy
      set w : ℂ := x + y * I with hw
      have hwre : w.re = x := by simp [hw]
      have hwim : w.im = y := by simp [hw]
      have hw0 : w ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        rw [hwim, zero_im] at this
        rw [this, abs_zero] at hy
        linarith
      have him : 1 ≤ |w.im| := by rw [hwim, hy]; exact hT1
      have hsw1 : 1 / 2 ≤ ‖s + w - 1‖ := by
        have := Complex.abs_im_le_norm (s + w - 1)
        have hti : (s + w - 1).im = t + y := by simp [hs, hwim]
        rw [hti] at this
        have : T - t ≤ |t + y| := by
          have := abs_sub_abs_le_abs_sub y (-t)
          rw [abs_neg, abs_of_pos ht0, sub_neg_eq_add, add_comm] at this
          linarith
        linarith
      have hb := hgbound w hw0 (by rw [hwre]; exact hx1) (by rw [hwre]; exact hx2) him hsw1
      rw [hwim, hy] at hb
      have hsn : 1 + ‖s + w‖ ≤ 5 * T := by
        have := Complex.norm_le_abs_re_add_abs_im (s + w)
        have hre' : (s + w).re = 1 / 2 + x := by simp [hs, hwre]
        have him' : (s + w).im = t + y := by simp [hs, hwim]
        rw [hre', him'] at this
        have h1' : |1 / 2 + x| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        have h2' : |t + y| ≤ t + T := by
          have := abs_add_le t y
          rw [abs_of_pos ht0, hy] at this
          exact this
        linarith
      have hT0 : 0 < T := by linarith
      have hsq : (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 ≤ 625 * Cζ ^ 2 * T ^ 4 := by
        have h0 : 0 ≤ 1 + ‖s + w‖ := by positivity
        have h4 := pow_le_pow_left₀ h0 hsn 4
        calc (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 = Cζ ^ 2 * (1 + ‖s + w‖) ^ 4 := by ring
          _ ≤ Cζ ^ 2 * (5 * T) ^ 4 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          _ = 625 * Cζ ^ 2 * T ^ 4 := by ring
      have ht4 : t ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ ht0.le (by linarith) 4
      have hC5T : 0 ≤ C₅ / T ^ 5 := by positivity
      calc ‖g w‖ ≤ (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 * (N + N ^ c) * (C₅ / T ^ 5)
            + 16 * Cζ ^ 2 * t ^ 4 * (C₅ / T ^ 5) := hb
        _ ≤ 625 * Cζ ^ 2 * T ^ 4 * (N + N ^ c) * (C₅ / T ^ 5)
            + 16 * Cζ ^ 2 * T ^ 4 * (C₅ / T ^ 5) := by gcongr
        _ = D / T := by rw [hD]; field_simp
    refine ⟨hside T (abs_of_pos (by linarith)), ?_⟩
    have := hside (-T) (by rw [abs_neg, abs_of_pos (by linarith)])
    simpa using this
  case hK =>
    intro w hwc hw1 hy1 hy2 hedge
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, zero_im] at hy2
      linarith
    have him : t / 2 ≤ |w.im| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have him1 : 1 ≤ |w.im| := by linarith
    have hti : (s + w - 1).im = t + w.im := by simp [hs]
    have htr : (s + w - 1).re = w.re - 1 / 2 := by simp [hs]; ring
    have hsw1 : 1 / 2 ≤ ‖s + w - 1‖ := by
      rcases hedge with h | h | h | h
      · have := Complex.abs_re_le_norm (s + w - 1)
        rw [htr, h, abs_of_neg (by linarith)] at this
        linarith
      · have := Complex.abs_re_le_norm (s + w - 1)
        rw [htr, h] at this
        norm_num at this
        linarith
      · have := Complex.abs_im_le_norm (s + w - 1)
        rw [hti, h, show t + (-t - 1 / 2) = -(1 / 2) by ring, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
        exact this
      · have := Complex.abs_im_le_norm (s + w - 1)
        rw [hti, h, show t + (-t + 1 / 2) = 1 / 2 by ring,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
        exact this
    have hb := hgbound w hw0 hwc hw1 him1 hsw1
    have hsn : 1 + ‖s + w‖ ≤ 3 := by
      have := Complex.norm_le_abs_re_add_abs_im (s + w)
      have hre' : (s + w).re = 1 / 2 + w.re := by simp [hs]
      have him' : (s + w).im = t + w.im := by simp [hs]
      rw [hre', him'] at this
      have h1' : |1 / 2 + w.re| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2' : |t + w.im| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have hsq : (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 ≤ 81 * Cζ ^ 2 := by
      have h0 : 0 ≤ 1 + ‖s + w‖ := by positivity
      have h4 := pow_le_pow_left₀ h0 hsn 4
      calc (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 = Cζ ^ 2 * (1 + ‖s + w‖) ^ 4 := by ring
        _ ≤ Cζ ^ 2 * 3 ^ 4 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 81 * Cζ ^ 2 := by ring
    have hM : C₅ / |w.im| ^ 5 ≤ 32 * C₅ / t ^ 5 := by
      calc C₅ / |w.im| ^ 5 ≤ C₅ / (t / 2) ^ 5 :=
            div_le_div_of_nonneg_left hC₅0 (by positivity) (pow_le_pow_left₀ (by positivity) him 5)
        _ = 32 * C₅ / t ^ 5 := by field_simp; ring
    have hM0 : 0 ≤ C₅ / |w.im| ^ 5 := by positivity
    calc ‖g w‖ ≤ (Cζ * (1 + ‖s + w‖) ^ 2) ^ 2 * (N + N ^ c) * (C₅ / |w.im| ^ 5)
          + 16 * Cζ ^ 2 * t ^ 4 * (C₅ / |w.im| ^ 5) := hb
      _ ≤ 81 * Cζ ^ 2 * (N + N ^ c) * (32 * C₅ / t ^ 5)
          + 16 * Cζ ^ 2 * t ^ 4 * (32 * C₅ / t ^ 5) := by gcongr
      _ = K := by rw [hK]; field_simp
  -- assemble
  have hc0 : c ≠ 0 := by intro h; linarith
  have hMσ := integrable_MPhi_vertical (σ := 1) one_ne_zero
  have hMc := integrable_MPhi_vertical hc0
  have hFσ := integrable_Fint_line hζ hCζ.le h1 h2 ht0.le hN (x := 1) (by norm_num) le_rfl
    (Or.inr le_rfl)
  have hFc := integrable_Fint_line hζ hCζ.le h1 h2 ht0.le hN (x := c) hc1 (by linarith)
    (Or.inl (by linarith))
  have hsplit : ∀ x : ℝ, x ≠ 0 → Integrable (fun τ : ℝ => Fint α t N (x + τ * I)) →
      (∫ τ : ℝ, Fint α t N (x + τ * I))
        = (∫ τ : ℝ, g (x + τ * I)) + hurwitzZeta α s ^ 2 * ∫ τ : ℝ, MPhi (x + τ * I) := by
    intro x hx hF
    rw [← integral_const_mul, ← integral_add _ ((integrable_MPhi_vertical hx).const_mul _)]
    · congr 1
      funext τ
      rw [hgF _ (vertical_ne_zero hx τ)]
      ring
    · refine (hF.sub ((integrable_MPhi_vertical hx).const_mul (hurwitzZeta α s ^ 2))).congr
        (Eventually.of_forall fun τ => ?_)
      simp only [Pi.sub_apply]
      rw [hgF _ (vertical_ne_zero hx τ)]
  have hm1 := mellinInv_MPhi_pos (σ := 1) one_pos one_pos
  have hmc := mellinInv_MPhi_neg (c := c) (by linarith) one_pos
  rw [mellinInv_MPhi_one] at hm1 hmc
  rw [hsplit 1 one_ne_zero hFσ, hsplit c hc0 hFc]
  have hid : 1 / (2 * π) * ((∫ τ : ℝ, g ((1 : ℝ) + τ * I))
        + hurwitzZeta α s ^ 2 * ∫ τ : ℝ, MPhi ((1 : ℝ) + τ * I))
      - 1 / (2 * π) * ((∫ τ : ℝ, g (c + τ * I)) + hurwitzZeta α s ^ 2 * ∫ τ : ℝ, MPhi (c + τ * I))
      - hurwitzZeta α (1 / 2 + t * I) ^ 2
      = 1 / (2 * π) * ((∫ τ : ℝ, g ((1 : ℝ) + τ * I)) - ∫ τ : ℝ, g (c + τ * I))
        + hurwitzZeta α s ^ 2 * (1 / (2 * π) * (∫ τ : ℝ, MPhi ((1 : ℝ) + τ * I))
          - 1 / (2 * π) * (∫ τ : ℝ, MPhi (c + τ * I)) - 1) := by
    rw [hs]; ring
  rw [hid, hm1, hmc, show ((Phi 1 : ℝ) : ℂ) - (((Phi 1 : ℝ) : ℂ) - 1) - 1 = 0 by ring, mul_zero,
    add_zero, norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * π)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hpi]
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hper : K * (2 * (1 - c) + 2 * (-t + 1 / 2 - (-t - 1 / 2))) ≤ K * (2 * π) := by
    apply mul_le_mul_of_nonneg_left _ hK0
    linarith [Real.pi_gt_three]
  have hKC : K ≤ (32 * 97 * C₅ * Cζ ^ 2 + 1) * (N + N ^ c + t ^ 4) / t ^ 5 := by
    rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have key : ∀ P X Y : ℝ, 0 ≤ P → 0 ≤ X → 0 ≤ Y →
        32 * P * (81 * X + 16 * Y) ≤ (32 * 97 * P + 1) * (X + Y) := by
      intro P X Y hP hX hY
      nlinarith [mul_nonneg hP hX, mul_nonneg hP hY]
    have := key (C₅ * Cζ ^ 2) (N + N ^ c) (t ^ 4) (by positivity) hNc (by positivity)
    linarith
  calc 1 / (2 * π) * ‖(∫ τ : ℝ, g ((1 : ℝ) + τ * I)) - ∫ τ : ℝ, g (c + τ * I)‖
      ≤ 1 / (2 * π) * (K * (2 * (1 - c) + 2 * (-t + 1 / 2 - (-t - 1 / 2)))) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ ≤ 1 / (2 * π) * (K * (2 * π)) := mul_le_mul_of_nonneg_left hper (by positivity)
    _ = K := by field_simp
    _ ≤ _ := hKC

end D4.AFE

#print axioms D4.AFE.contour_shift
#print axioms D4.AFE.integrable_Fint_line
