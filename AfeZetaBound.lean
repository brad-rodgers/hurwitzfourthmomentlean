import AfeTrap

/-!
# AFE, piece P6 (part 2): polynomial bound for `ζ(z,α)` on `Re z > −1`, uniform in `α`

* `hurwitzZeta_eq_trapRHS`: for `Re z > −1` and `z ≠ 1`,
  `ζ(z,α) = α^{−z}/2 + α^{1−z}/(z−1) − ∑ₙ trapT α n z`.  The proof uses the identity theorem from
  `Re z > 1` on the two convex half-planes `{Re z > −1, Re z − 1 < Im z}` and
  `{Re z > −1, Im z < 1 − Re z}`, which together with `Re z > 1` cover `{Re z > −1} \ {1}`.
* `hurwitzZeta_strip_bound`: `‖ζ(z,α)‖ ≤ C(1+‖z‖)²` for `α ∈ [α₀,1]`, `a ≤ Re z ≤ b` (`a > −1`) and
  `‖z − 1‖ ≥ 1/2`.
-/

open Complex Real Filter Topology HurwitzZeta

noncomputable section

namespace D4.AFE

/-- The right-hand side of the second-order Euler–Maclaurin formula. -/
def trapRHS (α : ℝ) (z : ℂ) : ℂ :=
  (α : ℂ) ^ (-z) / 2 + (α : ℂ) ^ (1 - z) / (z - 1) - ∑' n : ℕ, trapT α n z

lemma differentiableAt_trapRHS {α : ℝ} (hα : 0 < α) {z : ℂ} (hz1 : z ≠ 1) (hre : -1 < z.re) :
    DifferentiableAt ℂ (trapRHS α) z := by
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  unfold trapRHS
  refine ((differentiableAt_id.neg.const_cpow (Or.inl hα')).div_const 2 |>.add ?_).sub
    (differentiableAt_trapSum hα hz1 hre)
  exact (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hα')).div
    (differentiableAt_id.sub_const 1) (sub_ne_zero.2 hz1)

lemma convex_lin_lt (f : ℂ → ℝ) (hf : IsLinearMap ℝ f) (r : ℝ) :
    Convex ℝ {w : ℂ | f w < r} := convex_halfSpace_lt hf r

/-- **Analytic continuation of the Euler–Maclaurin identity.** -/
theorem hurwitzZeta_eq_trapRHS {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {z : ℂ} (hre : -1 < z.re)
    (hz1 : z ≠ 1) : hurwitzZeta α z = trapRHS α z := by
  have key : ∀ U : Set ℂ, IsOpen U → Convex ℝ U → (∀ w ∈ U, -1 < w.re ∧ w ≠ 1) →
      ∀ z₀ ∈ U, 1 < z₀.re → Set.EqOn (fun w => hurwitzZeta α w) (trapRHS α) U := by
    intro U hU hconv hsub z₀ hz₀ hz₀re
    have hf : AnalyticOnNhd ℂ (fun w => hurwitzZeta α w) U :=
      DifferentiableOn.analyticOnNhd (fun w hw =>
        (differentiableAt_hurwitzZeta _ (hsub w hw).2).differentiableWithinAt) hU
    have hg : AnalyticOnNhd ℂ (trapRHS α) U :=
      DifferentiableOn.analyticOnNhd (fun w hw =>
        (differentiableAt_trapRHS hα (hsub w hw).2 (hsub w hw).1).differentiableWithinAt) hU
    refine hf.eqOn_of_preconnected_of_eventuallyEq hg hconv.isPreconnected hz₀ ?_
    have : {w : ℂ | 1 < w.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const continuous_re).mem_nhds hz₀re
    filter_upwards [this] with w hw
    exact hurwitzZeta_eq_trap hα hα1 hw
  have hlin1 : IsLinearMap ℝ (fun w : ℂ => w.re - w.im) :=
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
  have hlin2 : IsLinearMap ℝ (fun w : ℂ => w.re + w.im) :=
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
  have hlin3 : IsLinearMap ℝ (fun w : ℂ => -w.re) :=
    ⟨fun x y => by simp; ring, fun c x => by simp⟩
  by_cases h1 : 1 < z.re
  · exact hurwitzZeta_eq_trap hα hα1 h1
  by_cases h2 : z.re - 1 < z.im
  · set U : Set ℂ := {w | -w.re < 1} ∩ {w | w.re - w.im < 1} with hU
    refine key U ?_ ?_ ?_ (2 + 2 * I) ?_ (by simp) (show z ∈ U from ⟨?_, ?_⟩)
    · exact (isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
    · exact (convex_lin_lt _ hlin3 1).inter (convex_lin_lt _ hlin1 1)
    · rintro w ⟨hw1, hw2⟩
      simp only [Set.mem_setOf_eq] at hw1 hw2
      refine ⟨by linarith, fun h => ?_⟩
      rw [h] at hw2
      simp at hw2
    · constructor <;> simp; norm_num
    · simp only [Set.mem_setOf_eq]; linarith
    · simp only [Set.mem_setOf_eq]; linarith
  · have h3 : z.im < 1 - z.re := by
      push_neg at h1 h2
      by_contra h
      push_neg at h
      apply hz1
      apply Complex.ext <;> simp <;> linarith
    set U : Set ℂ := {w | -w.re < 1} ∩ {w | w.re + w.im < 1} with hU
    refine key U ?_ ?_ ?_ (2 - 2 * I) ?_ (by simp) (show z ∈ U from ⟨?_, ?_⟩)
    · exact (isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
    · exact (convex_lin_lt _ hlin3 1).inter (convex_lin_lt _ hlin2 1)
    · rintro w ⟨hw1, hw2⟩
      simp only [Set.mem_setOf_eq] at hw1 hw2
      refine ⟨by linarith, fun h => ?_⟩
      rw [h] at hw2
      simp at hw2
    · constructor <;> simp; norm_num
    · simp only [Set.mem_setOf_eq]; linarith
    · simp only [Set.mem_setOf_eq]; linarith

lemma rpow_le_of_mem {α₀ α : ℝ} (h0 : 0 < α₀) (h1 : α₀ ≤ α) (h2 : α ≤ 1) (y : ℝ) :
    α ^ y ≤ α₀ ^ y + 1 := by
  have hp := Real.rpow_nonneg h0.le y
  rcases le_total y 0 with hy | hy
  · have := Real.rpow_le_rpow_of_nonpos h0 h1 hy
    linarith
  · have := Real.rpow_le_one (by linarith) h2 hy
    linarith

/-- **P6: polynomial bound for `ζ(z,α)` on `Re z > −1`, uniform in `α ∈ [α₀,1]`.** -/
theorem hurwitzZeta_strip_bound {α₀ : ℝ} (hα₀ : 0 < α₀) {a b : ℝ} (ha : -1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ α, α₀ ≤ α → α ≤ 1 → ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 / 2 ≤ ‖z - 1‖ →
      ‖hurwitzZeta α z‖ ≤ C * (1 + ‖z‖) ^ 2 := by
  set b' := max a b with hb'
  have hab' : a ≤ b' := le_max_left _ _
  set A₀ : ℝ := α₀ ^ (-a) + α₀ ^ (-b') + 1 with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  set g₀ : ℕ → ℝ := fun n => ((n : ℝ) + α₀) ^ (-(a + 2)) + ((n : ℝ) + α₀) ^ (-(b' + 2)) with hg₀
  have hg₀s : Summable g₀ := by
    have s1 := (Real.summable_one_div_nat_add_rpow α₀ (a + 2)).2 (by linarith)
    have s2 := (Real.summable_one_div_nat_add_rpow α₀ (b' + 2)).2 (by linarith)
    refine (s1.add s2).congr fun n => ?_
    have hp : 0 < (n : ℝ) + α₀ := by positivity
    simp only [hg₀, abs_of_pos hp, Real.rpow_neg hp.le, one_div]
  set S₀ : ℝ := ∑' n, g₀ n with hS₀
  have hS₀0 : 0 ≤ S₀ := tsum_nonneg fun n => by simp only [hg₀]; positivity
  refine ⟨3 * A₀ + S₀ + 1, by positivity, fun α hα1 hα2 z hza hzb hz1 => ?_⟩
  have hα : 0 < α := lt_of_lt_of_le hα₀ hα1
  have hzne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hz1
    norm_num at hz1
  have hzb' : z.re ≤ b' := le_trans hzb (le_max_right _ _)
  rw [hurwitzZeta_eq_trapRHS hα hα2 (by linarith) hzne]
  unfold trapRHS
  -- the power terms
  have hpow : α ^ (-z.re) ≤ A₀ := by
    have h1 := rpow_le_of_mem hα₀ hα1 hα2 (-z.re)
    have h2 := rpow_neg_le_add hα₀ hza hzb'
    linarith
  have hT1 : ‖(α : ℂ) ^ (-z) / 2‖ ≤ A₀ / 2 := by
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hα, neg_re, Complex.norm_ofNat]
    linarith
  have hT2 : ‖(α : ℂ) ^ (1 - z) / (z - 1)‖ ≤ 2 * A₀ := by
    have hpos : 0 < ‖z - 1‖ := by linarith
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hα, div_le_iff₀ hpos]
    have hre : (1 - z).re = 1 + -z.re := by simp; ring
    rw [hre, Real.rpow_add hα, Real.rpow_one]
    have hn := Real.rpow_nonneg hα.le (-z.re)
    have : α * α ^ (-z.re) ≤ α ^ (-z.re) := by nlinarith
    nlinarith
  -- the trapezoid sum
  have hz2 : -1 < z.re := by linarith
  have hsum := summable_trapT hα hzne hz2
  have hbound : ∀ n : ℕ, ‖trapT α n z‖ ≤ ‖z‖ * ‖z + 1‖ / 8 * g₀ n := by
    intro n
    refine (norm_trapT_le hα n hzne (by linarith)).trans ?_
    have hp : 0 < (n : ℝ) + α := by positivity
    have hp0 : 0 < (n : ℝ) + α₀ := by positivity
    have hle : (n : ℝ) + α₀ ≤ n + α := by linarith
    have h1 : ((n : ℝ) + α) ^ (-z.re - 2)
        ≤ ((n : ℝ) + α) ^ (-(a + 2)) + ((n : ℝ) + α) ^ (-(b' + 2)) := by
      rw [show -z.re - 2 = -(z.re + 2) by ring]
      exact rpow_neg_le_add hp (by linarith) (by linarith)
    have h2 := Real.rpow_le_rpow_of_nonpos hp0 hle (show -(a + 2) ≤ 0 by linarith)
    have h3 := Real.rpow_le_rpow_of_nonpos hp0 hle (show -(b' + 2) ≤ 0 by linarith)
    have hzz : 0 ≤ ‖z‖ * ‖z + 1‖ / 8 := by positivity
    simp only [hg₀]
    exact mul_le_mul_of_nonneg_left (by linarith) hzz
  have hT3 : ‖∑' n : ℕ, trapT α n z‖ ≤ ‖z‖ * ‖z + 1‖ / 8 * S₀ := by
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    rw [hS₀, ← tsum_mul_left]
    exact hsum.tsum_le_tsum hbound (hg₀s.mul_left _)
  -- combine
  have hzz : ‖z‖ * ‖z + 1‖ ≤ (1 + ‖z‖) ^ 2 := by
    have : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
    nlinarith [norm_nonneg z]
  have h1z : 1 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  have hn1 := norm_sub_le ((α : ℂ) ^ (-z) / 2 + (α : ℂ) ^ (1 - z) / (z - 1))
    (∑' n : ℕ, trapT α n z)
  have hn2 := norm_add_le ((α : ℂ) ^ (-z) / 2) ((α : ℂ) ^ (1 - z) / (z - 1))
  have hfin : A₀ / 2 + 2 * A₀ + ‖z‖ * ‖z + 1‖ / 8 * S₀ ≤ (3 * A₀ + S₀ + 1) * (1 + ‖z‖) ^ 2 := by
    nlinarith
  linarith

end D4.AFE

#print axioms D4.AFE.hurwitzZeta_eq_trapRHS
#print axioms D4.AFE.hurwitzZeta_strip_bound
