import Mathlib

/-!
# AFE, piece P6 (part 1): trapezoid terms for the Hurwitz zeta function

For `α > 0` and `z ≠ 1` put (with `f(x) = (x+α)^{−z}`)

`trapT α n z = ∫_n^{n+1} f − (f(n) + f(n+1))/2
            = ((n+1+α)^{1−z} − (n+α)^{1−z})/(1−z) − ((n+α)^{−z} + (n+1+α)^{−z})/2`.

* `trapT_eq_integral`: `trapT α n z = ∫_n^{n+1} q(x) f''(x) dx`, where `q(x) = ((x−n)² − (x−n))/2`.
  This is one FTC with antiderivative `q f' − q' f + (x+α)^{1−z}/(1−z)`.
* `norm_trapT_le`: `‖trapT α n z‖ ≤ ‖z‖‖z+1‖/8 · (n+α)^{−Re z − 2}` for `Re z ≥ −2`.
* `hurwitzZeta_eq_trap`: for `Re z > 1` and `α ∈ (0,1]`,
  `ζ(z,α) = α^{−z}/2 + α^{1−z}/(z−1) − ∑ₙ trapT α n z`.  This is second-order Euler–Maclaurin.
* `differentiableAt_trapSum`: the sum is holomorphic on `Re z > −1`, `z ≠ 1`.
-/

open Complex Real Filter Topology Finset MeasureTheory HurwitzZeta

noncomputable section

namespace D4.AFE

/-- The trapezoid error term on `[n, n+1]` for `f(x) = (x+α)^{−z}`. -/
def trapT (α : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (((n : ℂ) + 1 + α) ^ (1 - z) - ((n : ℂ) + α) ^ (1 - z)) / (1 - z)
    - (((n : ℂ) + α) ^ (-z) + ((n : ℂ) + 1 + α) ^ (-z)) / 2

lemma hasDerivAt_cpow_shift {α x : ℝ} (hx : 0 < x + α) (e : ℂ) :
    HasDerivAt (fun y : ℝ => ((y : ℂ) + α) ^ e) (e * ((x : ℂ) + α) ^ (e - 1)) x := by
  have hslit : (x : ℂ) + α ∈ slitPlane := by
    rw [show (x : ℂ) + α = ((x + α : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.2 hx
  have h := ((hasDerivAt_id (x : ℂ)).add_const (α : ℂ)).cpow_const (c := e) hslit
  simp only [id, mul_one] at h
  exact h.comp_ofReal

lemma norm_cpow_shift {α x : ℝ} (hx : 0 < x + α) (e : ℂ) :
    ‖((x : ℂ) + α) ^ e‖ = (x + α) ^ e.re := by
  rw [show (x : ℂ) + α = ((x + α : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hx]

/-- **The trapezoid term as an integral.** -/
theorem trapT_eq_integral {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : z ≠ 1) :
    trapT α n z = ∫ x in (n : ℝ)..(n + 1 : ℝ),
      ((((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2) * ((-z) * (-z - 1) * ((x : ℂ) + α) ^ (-z - 1 - 1)) := by
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  set Φ : ℝ → ℂ := fun x =>
    ((((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2) * ((-z) * ((x : ℂ) + α) ^ (-z - 1))
      - ((x : ℂ) - n - 1 / 2) * ((x : ℂ) + α) ^ (-z)
      + ((x : ℂ) + α) ^ (1 - z) / (1 - z) with hΦ
  have hpos : ∀ x : ℝ, (n : ℝ) ≤ x → 0 < x + α := fun x hx => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hderiv : ∀ x : ℝ, (n : ℝ) ≤ x → HasDerivAt Φ
      (((((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2) * ((-z) * (-z - 1) * ((x : ℂ) + α) ^ (-z - 1 - 1)))
      x := by
    intro x hx
    have hp := hpos x hx
    have h1 := hasDerivAt_cpow_shift hp (-z - 1)
    have h2 := hasDerivAt_cpow_shift hp (-z)
    have h3 := hasDerivAt_cpow_shift hp (1 - z)
    have hq : HasDerivAt (fun y : ℝ => (((y : ℂ) - n) ^ 2 - ((y : ℂ) - n)) / 2)
        ((x : ℂ) - n - 1 / 2) x := by
      have := ((((hasDerivAt_id x).ofReal_comp).sub_const (n : ℂ)).pow 2).sub
        (((hasDerivAt_id x).ofReal_comp).sub_const (n : ℂ))
      convert this.div_const 2 using 1
      simp only [id]
      push_cast
      ring
    have hq' : HasDerivAt (fun y : ℝ => (y : ℂ) - n - 1 / 2) 1 x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).sub_const (n : ℂ)).sub_const (1 / 2 : ℂ)
    have hsum := ((hq.mul (h1.const_mul (-z))).sub (hq'.mul h2)).add (h3.div_const (1 - z))
    convert hsum using 1
    rw [show (1 : ℂ) - z - 1 = -z by ring]
    field_simp
    ring
  have hcont : ContinuousOn (fun x : ℝ =>
      ((((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2) * ((-z) * (-z - 1) * ((x : ℂ) + α) ^ (-z - 1 - 1)))
      (Set.uIcc (n : ℝ) (n + 1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hp := hpos x hx.1
    have hc := (hasDerivAt_cpow_shift hp (-z - 1 - 1)).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    exact (by fun_prop : Continuous fun y : ℝ => (((y : ℂ) - n) ^ 2 - ((y : ℂ) - n)) / 2)
      |>.continuousAt.mul (continuousAt_const.mul hc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ)
    (fun x hx => hderiv x (by rw [Set.uIcc_of_le (by linarith)] at hx; exact hx.1))
    (hcont.intervalIntegrable)]
  simp only [hΦ, trapT]
  push_cast
  field_simp
  ring

/-- **Bound for the trapezoid term.** -/
theorem norm_trapT_le {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : z ≠ 1) (hre : -2 ≤ z.re) :
    ‖trapT α n z‖ ≤ ‖z‖ * ‖z + 1‖ / 8 * ((n : ℝ) + α) ^ (-z.re - 2) := by
  rw [trapT_eq_integral hα n hz]
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb : ∀ x ∈ Set.uIoc (n : ℝ) (n + 1), ‖((((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2)
      * ((-z) * (-z - 1) * ((x : ℂ) + α) ^ (-z - 1 - 1))‖
      ≤ ‖z‖ * ‖z + 1‖ / 8 * ((n : ℝ) + α) ^ (-z.re - 2) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hp : 0 < x + α := by linarith
    have hq : ‖(((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2‖ ≤ 1 / 8 := by
      rw [show (((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2 = (((((x - n) ^ 2 - (x - n)) / 2 : ℝ)) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x - n - 1 / 2), mul_nonneg (sub_nonneg.2 hx1.le) (sub_nonneg.2 hx2)]
    have hz2 : ‖(-z) * (-z - 1)‖ = ‖z‖ * ‖z + 1‖ := by
      rw [norm_mul, norm_neg, show -z - 1 = -(z + 1) by ring, norm_neg]
    have hcp : ‖((x : ℂ) + α) ^ (-z - 1 - 1)‖ ≤ ((n : ℝ) + α) ^ (-z.re - 2) := by
      rw [norm_cpow_shift hp]
      have : (-z - 1 - 1).re = -z.re - 2 := by simp; ring
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    rw [norm_mul, norm_mul, hz2]
    calc ‖(((x : ℂ) - n) ^ 2 - ((x : ℂ) - n)) / 2‖ * (‖z‖ * ‖z + 1‖ * ‖((x : ℂ) + α) ^ (-z - 1 - 1)‖)
        ≤ 1 / 8 * (‖z‖ * ‖z + 1‖ * ((n : ℝ) + α) ^ (-z.re - 2)) := by gcongr
      _ = _ := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rwa [show (n : ℝ) + 1 - n = 1 by ring, abs_one, mul_one] at h

/-! ## The identity for `Re z > 1` -/

lemma tendsto_cpow_shift_zero {α : ℝ} (hα : 0 < α) {e : ℂ} (he : e.re < 0) :
    Tendsto (fun K : ℕ => ((K : ℂ) + α) ^ e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℕ => ((K : ℝ) + α)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop (y := -e.re) (by linarith)).comp h1
  rw [neg_neg] at h2
  refine squeeze_zero_norm (fun K => le_of_eq ?_) h2
  rw [show ((K : ℂ) + α) = (((K : ℝ) : ℂ) + α) by push_cast; ring,
    norm_cpow_shift (by positivity)]
  rfl

lemma summable_trapT {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ≠ 1) (hre : -1 < z.re) :
    Summable fun n : ℕ => ‖trapT α n z‖ := by
  have hs := (Real.summable_one_div_nat_add_rpow α (z.re + 2)).2 (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_trapT_le hα n hz
    (by linarith)) ((hs.mul_left (‖z‖ * ‖z + 1‖ / 8)).congr fun n => ?_)
  have hp : 0 < (n : ℝ) + α := by positivity
  rw [show -(z.re) - 2 = -(z.re + 2) by ring, Real.rpow_neg hp.le, one_div]
  simp [abs_of_pos hp]

/-- **Second-order Euler–Maclaurin for `ζ(z,α)`, `Re z > 1`.** -/
theorem hurwitzZeta_eq_trap {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {z : ℂ} (hz : 1 < z.re) :
    hurwitzZeta α z = (α : ℂ) ^ (-z) / 2 + (α : ℂ) ^ (1 - z) / (z - 1)
      - ∑' n : ℕ, trapT α n z := by
  have hz1 : z ≠ 1 := by intro h; rw [h, one_re] at hz; exact lt_irrefl _ hz
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hz'' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  -- closed form of the partial sums
  have hpartial : ∀ K : ℕ, ∑ n ∈ range K, trapT α n z
      = ((K : ℂ) + α) ^ (1 - z) / (1 - z) - (α : ℂ) ^ (1 - z) / (1 - z)
        - ∑ n ∈ range K, ((n : ℂ) + α) ^ (-z)
        - (((K : ℂ) + α) ^ (-z) - (α : ℂ) ^ (-z)) / 2 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, sum_range_succ, trapT]
      push_cast
      ring
  have hS := (summable_trapT hα hz1 (by linarith)).of_norm
  have hlim1 := hS.hasSum.tendsto_sum_nat
  have hζ := (hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα.le, hα1⟩ hz).tendsto_sum_nat
  have hfeq : ∀ n : ℕ, 1 / ((n : ℂ) + α) ^ z = ((n : ℂ) + α) ^ (-z) := by
    intro n
    rw [cpow_neg, one_div]
  simp_rw [hfeq] at hζ
  have hA := tendsto_cpow_shift_zero hα (e := 1 - z) (by simp; linarith)
  have hB := tendsto_cpow_shift_zero hα (e := -z) (by simp; linarith)
  have hlim2 : Tendsto (fun K : ℕ => ∑ n ∈ range K, trapT α n z) atTop
      (𝓝 (0 / (1 - z) - (α : ℂ) ^ (1 - z) / (1 - z) - hurwitzZeta α z
        - (0 - (α : ℂ) ^ (-z)) / 2)) := by
    simp_rw [hpartial]
    exact (((hA.div_const _).sub tendsto_const_nhds).sub hζ).sub
      ((hB.sub tendsto_const_nhds).div_const _)
  have huniq := tendsto_nhds_unique hlim1 hlim2
  rw [huniq]
  field_simp
  ring

/-! ## Holomorphy of the trapezoid sum -/

lemma differentiableAt_trapT {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (trapT α n) z := by
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have h1 : ((n : ℂ) + 1 + α) ≠ 0 := by
    rw [show (n : ℂ) + 1 + α = ((n + 1 + α : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  have h2 : ((n : ℂ) + α) ≠ 0 := by
    rw [show (n : ℂ) + α = ((n + α : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  unfold trapT
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (by fun_prop) hz'
    exact ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl h1)).sub
      ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl h2))
  · apply DifferentiableAt.div_const
    exact (differentiableAt_id.neg.const_cpow (Or.inl h2)).add
      (differentiableAt_id.neg.const_cpow (Or.inl h1))

/-- `b^{−x} ≤ b^{−p} + b^{−q}` for `b > 0` and `p ≤ x ≤ q`. -/
lemma rpow_neg_le_add {b p q x : ℝ} (hb : 0 < b) (hpx : p ≤ x) (hxq : x ≤ q) :
    b ^ (-x) ≤ b ^ (-p) + b ^ (-q) := by
  have h1 := Real.rpow_nonneg hb.le (-p)
  have h2 := Real.rpow_nonneg hb.le (-q)
  rcases le_total 1 b with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (show -x ≤ -p by linarith)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hb h (show -q ≤ -x by linarith)
    linarith

/-- **The trapezoid sum is holomorphic on `Re z > −1`, `z ≠ 1`.** -/
theorem differentiableAt_trapSum {α : ℝ} (hα : 0 < α) {z₀ : ℂ} (hz₀ : z₀ ≠ 1)
    (hre : -1 < z₀.re) : DifferentiableAt ℂ (fun z => ∑' n : ℕ, trapT α n z) z₀ := by
  have hd1 : 0 < ‖z₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz₀)
  set δ : ℝ := min ((z₀.re + 1) / 2) (‖z₀ - 1‖ / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  set a' : ℝ := z₀.re - δ with ha'
  set R : ℝ := ‖z₀‖ + δ with hR
  have ha'1 : -1 < a' := by
    have := min_le_left ((z₀.re + 1) / 2) (‖z₀ - 1‖ / 2)
    linarith
  have hball : ∀ z ∈ Metric.ball z₀ δ, z ≠ 1 ∧ a' ≤ z.re ∧ z.re ≤ R ∧ ‖z‖ ≤ R := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [h, norm_sub_rev] at hz
      have := min_le_right ((z₀.re + 1) / 2) (‖z₀ - 1‖ / 2)
      linarith
    · have := Complex.abs_re_le_norm (z - z₀)
      rw [sub_re] at this
      linarith [(abs_le.1 this).1]
    · have := Complex.re_le_norm z
      have := norm_le_norm_add_norm_sub' z z₀
      linarith [norm_sub_rev z z₀]
    · have := norm_le_norm_add_norm_sub' z z₀
      linarith [norm_sub_rev z z₀]
  set u : ℕ → ℝ := fun n => R * (R + 1) / 8 *
    (((n : ℝ) + α) ^ (-(a' + 2)) + ((n : ℝ) + α) ^ (-(R + 2))) with hu
  have hR0 : 0 ≤ R := by positivity
  have hsu : Summable u := by
    have hR2 : 1 < R + 2 := by linarith
    have s1 := (Real.summable_one_div_nat_add_rpow α (a' + 2)).2 (by linarith)
    have s2 := (Real.summable_one_div_nat_add_rpow α (R + 2)).2 hR2
    refine ((s1.add s2).mul_left (R * (R + 1) / 8)).congr fun n => ?_
    have hp : 0 < (n : ℝ) + α := by positivity
    simp only [hu, abs_of_pos hp, Real.rpow_neg hp.le, one_div]
  have hon : DifferentiableOn ℂ (fun z => ∑' n : ℕ, trapT α n z) (Metric.ball z₀ δ) := by
    refine differentiableOn_tsum_of_summable_norm hsu
      (fun n z hz => (differentiableAt_trapT hα n (hball z hz).1).differentiableWithinAt)
      Metric.isOpen_ball (fun n z hz => ?_)
    obtain ⟨hz1, hza, hzR, hnR⟩ := hball z hz
    have hp : 0 < (n : ℝ) + α := by positivity
    refine (norm_trapT_le hα n hz1 (by linarith)).trans ?_
    have hzz : ‖z‖ * ‖z + 1‖ ≤ R * (R + 1) := by
      have : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
      exact mul_le_mul hnR (by linarith) (norm_nonneg _) hR0
    have hrp : ((n : ℝ) + α) ^ (-z.re - 2)
        ≤ ((n : ℝ) + α) ^ (-(a' + 2)) + ((n : ℝ) + α) ^ (-(R + 2)) := by
      rw [show -z.re - 2 = -(z.re + 2) by ring]
      exact rpow_neg_le_add hp (by linarith) (by linarith)
    simp only [hu]
    gcongr
  exact hon.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))

end D4.AFE

#print axioms D4.AFE.norm_trapT_le
#print axioms D4.AFE.hurwitzZeta_eq_trap
#print axioms D4.AFE.differentiableAt_trapSum
