import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-!
# P4: the epsilon argument for Proposition 9

`prop9_of_components` takes the four arithmetic/analytic inputs
(`nearBox` diagonal `hM`, `sqNear` bound `hSq`, the zero-coordinate mean square `hMs0`,
the distinct-value reindexing `hA1`/`hDiag`/`hNear`), Lemma 3 and `NearCollisionSum` as
hypotheses and derives `Prop9 α`.
-/

namespace D4

open Classical

set_option maxHeartbeats 4000000

/-! ## 0. Elementary facts about `ampNu`, `A1`, `A0` -/

lemma p4_ampNu_nonneg {α X : ℝ} {ν : ℝ} (hν : 0 < ν) : 0 ≤ ampNu α X ν :=
  mul_nonneg (Real.rpow_nonneg (le_of_lt hν) _) (Phi_nonneg _)

lemma norm_ampNuC {α X : ℝ} {ν : ℝ} (hν : 0 < ν) : ‖ampNuC α X ν‖ = ampNu α X ν := by
  unfold ampNuC
  rw [Complex.norm_real, Real.norm_of_nonneg (p4_ampNu_nonneg hν)]

lemma norm_ampNuC_mul {α X : ℝ} {ν : ℝ} (hν : 0 < ν) (r : ℕ) :
    ‖ampNuC α X ν * (r : ℂ)‖ = (r : ℝ) * ampNu α X ν := by
  rw [norm_mul, norm_ampNuC hν, norm_natCast]
  ring

/-- Every value in `nuImg` of a set of positive `ν`'s is positive. -/
lemma p4_nuImg_pos {α : ℝ} (hα : 0 < α) {s : Finset (ℕ × ℕ)} {ν : ℝ}
    (hν : ν ∈ nuImg α s) : 0 < ν := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hν
  exact nu_pos hα p

lemma p4_continuous_A1 {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => A1 α T t := by
  unfold A1
  refine continuous_finset_sum _ fun p _ => ?_
  exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

lemma p4_continuous_A0 {α : ℝ} (hα : 0 < α) (T : ℝ) : Continuous fun t : ℝ => A0 α T t := by
  unfold A0
  refine continuous_finset_sum _ fun p _ => ?_
  exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-! ## 1. The mean-square quantities -/

/-- The mean square of `A1`. -/
noncomputable def MS1 (α T : ℝ) : ℝ := (1 / T) * ∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2

/-- The mean square of `A0`. -/
noncomputable def MS0 (α T : ℝ) : ℝ := (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2

/-- The mean of the cross term `‖A1‖‖A0‖`. -/
noncomputable def MSX (α T : ℝ) : ℝ := (1 / T) * ∫ t in T..(2 * T), ‖A1 α T t‖ * ‖A0 α T t‖

/-! ## 2. Facts about `delta` and `cutN` -/

lemma p4_delta_pos {T : ℝ} (hT : 0 < Real.log T) : 0 < delta T :=
  Real.rpow_pos_of_pos hT _

lemma p4_delta_nonneg {T : ℝ} (hT : 0 ≤ Real.log T) : 0 ≤ delta T :=
  Real.rpow_nonneg hT _

lemma p4_delta_le_one {T : ℝ} (hT : 1 ≤ Real.log T) : delta T ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)

lemma one_lt_log_of_three_le {T : ℝ} (hT : 3 ≤ T) : 1 < Real.log T := by
  have hT0 : (0 : ℝ) < T := by linarith
  rw [Real.lt_log_iff_exp_lt hT0]
  linarith [Real.exp_one_lt_d9]

lemma p4_cutN_pos {T : ℝ} (hT : 0 < T) (hl : 0 < Real.log T) : 0 < cutN T :=
  mul_pos (p4_delta_pos hl) hT

lemma p4_log_delta {T : ℝ} (hT : 0 < Real.log T) :
    Real.log (delta T) = -(1 / 4) * Real.log (Real.log T) := by
  unfold delta
  rw [Real.log_rpow hT]

lemma p4_log_cutN {T : ℝ} (hT : 0 < T) (hl : 0 < Real.log T) :
    Real.log (cutN T) = Real.log T - 1 / 4 * Real.log (Real.log T) := by
  unfold cutN
  rw [Real.log_mul (ne_of_gt (p4_delta_pos hl)) (ne_of_gt hT), p4_log_delta hl]
  ring

/-- `cutN T ≥ 1` for `T` large. -/
lemma p4_one_le_cutN {T : ℝ} (hT : 3 ≤ T) : 1 ≤ cutN T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hl1 : (1 : ℝ) ≤ Real.log T := le_of_lt (one_lt_log_of_three_le hT)
  have hl0 : (0 : ℝ) < Real.log T := by linarith
  have hd : (Real.log T)⁻¹ ≤ delta T := by
    unfold delta
    have h := Real.rpow_le_rpow_of_exponent_le hl1 (show (-(1 : ℝ)) ≤ -(1 / 4) by norm_num)
    rwa [Real.rpow_neg_one] at h
  have h1 : Real.log T ≤ T := Real.log_le_self (le_of_lt hT0)
  have h2 : 1 ≤ T / Real.log T := by
    rw [le_div_iff₀ hl0]; linarith
  have : delta T * T = T * delta T := by ring
  rw [cutN, this]
  calc (1 : ℝ) ≤ T / Real.log T := h2
    _ = T * (Real.log T)⁻¹ := by ring
    _ ≤ T * delta T := by
        exact mul_le_mul_of_nonneg_left hd (le_of_lt hT0)

/-- The small quantity `δ^{1/2}`, written as `δ^{-1/2}·δ`. -/
lemma C₀_mul_delta {T : ℝ} (hT : 0 < Real.log T) :
    delta T ^ (-(1 / 2 : ℝ)) * delta T = (Real.log T) ^ (-(1 / 8) : ℝ) := by
  have hu : 0 < Real.log T := hT
  have h1 : ((Real.log T) ^ (-(1 / 4 : ℝ))) ^ (-(1 / 2) : ℝ)
      = (Real.log T) ^ ((1 / 8 : ℝ)) := by
    rw [← Real.rpow_mul (le_of_lt hu)]
    norm_num
  unfold delta
  rw [h1, ← Real.rpow_add hu]
  norm_num

lemma one_le_C₀ {T : ℝ} (hT : 1 ≤ Real.log T) : 1 ≤ delta T ^ (-(1 / 2 : ℝ)) := by
  have hu : (0 : ℝ) ≤ Real.log T := by linarith
  have h1 : delta T ^ (-(1 / 2 : ℝ)) = (Real.log T) ^ ((1 / 8 : ℝ)) := by
    unfold delta
    rw [← Real.rpow_mul hu]
    norm_num
  rw [h1]
  exact Real.one_le_rpow hT (by norm_num)

/-! ## 3. Eventual bounds for `log` -/

lemma eventually_log_ge {c : ℝ} : ∀ᶠ T : ℝ in atTop, c ≤ Real.log T :=
  Real.tendsto_log_atTop.eventually (eventually_ge_atTop c)

lemma eventually_log_le_mul_self {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ c * u := by
  filter_upwards [eventually_ge_atTop (max 1 (4 / c ^ 2))] with u hu
  have hu1 : (1 : ℝ) ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hs0 : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu0)
  have hcs : 2 ≤ c * Real.sqrt u := by
    have h4 : 4 / c ^ 2 ≤ u := le_trans (le_max_right _ _) hu
    have h5 : 4 ≤ u * c ^ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 2)] at h4
      linarith
    have h6 : 4 ≤ (c * Real.sqrt u) ^ 2 := by
      rw [mul_pow, hsq]; linarith
    nlinarith [mul_pos hc hs0, sq_nonneg (c * Real.sqrt u - 2)]
  have hlog : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [Real.log_sqrt (le_of_lt hu0)]; ring
  have hbound : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
    Real.log_le_sub_one_of_pos hs0
  have h2s : 2 * Real.sqrt u ≤ c * u := by
    have h1 := mul_le_mul_of_nonneg_right hcs (le_of_lt hs0)
    nlinarith [hsq]
  linarith

lemma eventually_log_log_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, Real.log (Real.log T) ≤ c * Real.log T :=
  Real.tendsto_log_atTop.eventually (eventually_log_le_mul_self hc)

lemma eventually_one_add_log_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, 1 + Real.log T ≤ c * (Real.log T) ^ 2 := by
  filter_upwards [eventually_log_ge (c := max 1 (2 / c))] with T hT
  have h1 : (1 : ℝ) ≤ Real.log T := le_trans (le_max_left _ _) hT
  have h2 : 2 / c ≤ Real.log T := le_trans (le_max_right _ _) hT
  have hc2 : 2 ≤ c * Real.log T := by
    rw [div_le_iff₀ hc] at h2; linarith
  nlinarith [mul_nonneg hc.le (by linarith : (0:ℝ) ≤ Real.log T),
    sq_nonneg (Real.log T), hc2, h1, hc]

lemma eventually_rpow_neg_eighth_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, (Real.log T) ^ (-(1 / 8) : ℝ) ≤ c := by
  have h : Tendsto (fun u : ℝ => u ^ (-(1 / 8) : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  exact Real.tendsto_log_atTop.eventually (h.eventually (eventually_le_nhds hc))

lemma eventually_log_log_sq_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, (Real.log (Real.log T)) ^ 2 ≤ c * (Real.log T) ^ 2 := by
  have h1 : ∀ᶠ T : ℝ in atTop, Real.log (Real.log T) ≤ Real.sqrt c * Real.log T :=
    eventually_log_log_le_mul (Real.sqrt_pos.2 hc)
  filter_upwards [h1, eventually_log_ge (c := (1 : ℝ))] with T hT hL
  have hlog0 : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hL
  have hs : (0:ℝ) ≤ Real.sqrt c * Real.log T := by
    have : (0:ℝ) ≤ Real.log T := by linarith
    positivity
  calc (Real.log (Real.log T)) ^ 2 ≤ (Real.sqrt c * Real.log T) ^ 2 :=
        pow_le_pow_left₀ hlog0 hT 2
    _ = c * (Real.log T) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hc)]

lemma eventually_log_le_one {T : ℝ} (hT : 1 ≤ Real.log T) : 0 ≤ Real.log (Real.log T) :=
  Real.log_nonneg hT

/-! ## 4. The diagonal and near-collision sums over distinct values -/

/-- The diagonal sum over distinct values `ν` (the left side of `hDiag`). -/
noncomputable def Dsum (α T : ℝ) : ℝ :=
  ∑ ν ∈ nuImg α (nearBox α (cutN T)),
    (((multν α (nearBox α (cutN T)) ν : ℕ) : ℝ) * ampNu α (cutN T) ν) ^ 2

/-- The near-collision sum over distinct values `ν` (the left side of `hNear`). -/
noncomputable def NSsum (α C₀ T : ℝ) : ℝ :=
  ∑ ν ∈ nuImg α (nearBox α (cutN T)),
    ∑ ν' ∈ (nuImg α (nearBox α (cutN T))).filter
        (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
      (((multν α (nearBox α (cutN T)) ν : ℕ) : ℝ) * ampNu α (cutN T) ν) *
        (((multν α (nearBox α (cutN T)) ν' : ℕ) : ℝ) * ampNu α (cutN T) ν')

lemma abs_neg_log_sub (x y : ℝ) :
    |(-Real.log x) - (-Real.log y)| = |Real.log x - Real.log y| := by
  rw [show (-Real.log x) - (-Real.log y) = -(Real.log x - Real.log y) by ring, abs_neg]

/-- Converting a filtered sum over the subtype `↥s` into a filtered sum over `s`. -/
lemma sum_filter_univ_coe {β M : Type*} [AddCommMonoid M] (s : Finset β) (P : β → Prop)
    [DecidablePred P] (f : β → M) :
    (∑ j ∈ Finset.univ.filter (fun j : ↥s => P j.1), f j.1) = ∑ j ∈ s.filter P, f j := by
  rw [Finset.sum_filter, Finset.sum_coe_sort s (fun x => if P x then f x else 0),
    ← Finset.sum_filter]

/-- The diagonal sum in `Lemma3` language is `Dsum`. -/
lemma sum_norm_amp_subtype {α T : ℝ} (hα : 0 < α) :
    (∑ i : ↥(nuImg α (nearBox α (cutN T))),
        ‖ampNuC α (cutN T) (i : ℝ) *
          ((multν α (nearBox α (cutN T)) (i : ℝ) : ℕ) : ℂ)‖ ^ 2)
      = Dsum α T := by
  rw [Finset.sum_coe_sort (s := nuImg α (nearBox α (cutN T)))
    (f := fun ν : ℝ => ‖ampNuC α (cutN T) ν *
          ((multν α (nearBox α (cutN T)) ν : ℕ) : ℂ)‖ ^ 2)]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [norm_ampNuC_mul (p4_nuImg_pos hα hν)]

/-- The near-collision sum in `Lemma3` language is `NSsum`. -/
lemma near_sum_subtype {α C₀ T : ℝ} (hα : 0 < α) :
    (∑ i : ↥(nuImg α (nearBox α (cutN T))),
        ∑ j ∈ Finset.univ.filter (fun j : ↥(nuImg α (nearBox α (cutN T))) =>
            (j : ℝ) ≠ (i : ℝ) ∧ |(-Real.log (i : ℝ)) - (-Real.log (j : ℝ))| ≤ C₀ / T),
          ‖ampNuC α (cutN T) (i : ℝ) *
            ((multν α (nearBox α (cutN T)) (i : ℝ) : ℕ) : ℂ)‖ *
          ‖ampNuC α (cutN T) (j : ℝ) *
            ((multν α (nearBox α (cutN T)) (j : ℝ) : ℕ) : ℂ)‖)
      = NSsum α C₀ T := by
  rw [Finset.sum_coe_sort (s := nuImg α (nearBox α (cutN T)))
    (f := fun ν : ℝ => ∑ j ∈ Finset.univ.filter (fun j : ↥(nuImg α (nearBox α (cutN T))) =>
            (j : ℝ) ≠ ν ∧ |(-Real.log ν) - (-Real.log (j : ℝ))| ≤ C₀ / T),
          ‖ampNuC α (cutN T) ν * ((multν α (nearBox α (cutN T)) ν : ℕ) : ℂ)‖ *
          ‖ampNuC α (cutN T) (j : ℝ) * ((multν α (nearBox α (cutN T)) (j : ℝ) : ℕ) : ℂ)‖)]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν0 : 0 < ν := p4_nuImg_pos hα hν
  rw [show Finset.univ.filter (fun j : ↥(nuImg α (nearBox α (cutN T))) =>
        (j : ℝ) ≠ ν ∧ |(-Real.log ν) - (-Real.log (j : ℝ))| ≤ C₀ / T)
      = Finset.univ.filter (fun j : ↥(nuImg α (nearBox α (cutN T))) =>
        (j : ℝ) ≠ ν ∧ |Real.log ν - Real.log (j : ℝ)| ≤ C₀ / T) from by
    refine Finset.filter_congr fun j _ => ?_
    rw [abs_neg_log_sub]]
  trans ∑ j ∈ Finset.univ.filter (fun j : ↥(nuImg α (nearBox α (cutN T))) =>
        (j : ℝ) ≠ ν ∧ |Real.log ν - Real.log (j : ℝ)| ≤ C₀ / T),
      (((multν α (nearBox α (cutN T)) ν : ℕ) : ℝ) * ampNu α (cutN T) ν) *
        (((multν α (nearBox α (cutN T)) (j : ℝ) : ℕ) : ℝ) * ampNu α (cutN T) (j : ℝ))
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_ampNuC_mul hν0, norm_ampNuC_mul (p4_nuImg_pos hα j.2)]
  · exact sum_filter_univ_coe (nuImg α (nearBox α (cutN T)))
      (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T)
      (fun ν' => (((multν α (nearBox α (cutN T)) ν : ℕ) : ℝ) * ampNu α (cutN T) ν) *
        (((multν α (nearBox α (cutN T)) ν' : ℕ) : ℝ) * ampNu α (cutN T) ν'))

/-! ## 5. Applying Lemma 3 to `A1` -/

/-- In Lemma 3 the subtracted diagonal sits *inside* the integral (Lean's `∫ x in a..b, f`
notation extends the body to the right), but it does not depend on `t`, so it can be pulled out. -/
lemma one_div_mul_sub_mul {x y T : ℝ} (hT : T ≠ 0) :
    (1 / T) * (x - y * T) = (1 / T) * x - y := by
  field_simp

/-- Lemma 3 as written in `Assumed.lean` has the diagonal *inside* the integral (Lean's
`∫ x in a..b, f` swallows everything to the right).  For the window `[1,2]` (where `b - a = 1`)
this is the intended statement: the constant can be pulled out. -/
lemma integral_sub_const_normalize (f : ℝ → ℝ) (hf : Continuous f) (C T : ℝ) (hT : 0 < T) :
    (1 / T) * (∫ t in 1 * T..2 * T, (f t - (2 - 1) * C))
      = (1 / T) * (∫ t in 1 * T..2 * T, f t) - (2 - 1) * C := by
  have hif : IntervalIntegrable f volume (1 * T) (2 * T) := hf.intervalIntegrable _ _
  have hic : IntervalIntegrable (fun _ : ℝ => (2 - 1) * C) volume (1 * T) (2 * T) :=
    intervalIntegral.intervalIntegrable_const
  have h1 : ∫ t in 1 * T..2 * T, (f t - (2 - 1) * C)
      = (∫ t in 1 * T..2 * T, f t) - (2 * T - 1 * T) • ((2 - 1) * C) := by
    rw [intervalIntegral.integral_sub hif hic, intervalIntegral.integral_const]
  rw [h1, smul_eq_mul, show (2 * T - 1 * T) * ((2 - 1) * C) = ((2 - 1) * C) * T by ring]
  exact one_div_mul_sub_mul (x := ∫ t in 1 * T..2 * T, f t) (y := (2 - 1) * C) (ne_of_gt hT)

lemma lemma3_A1 {α K : ℝ} (hα : 0 < α)
    (hK : ∀ (a b C : ℝ), 0 < a → a < b → 0 < C → ∀ (T : ℝ), 0 < T →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (amp : ι → ℂ),
        |((1 / T) * ∫ t in a * T..b * T,
            ‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2)
          - (b - a) * ∑ i, ‖amp i‖ ^ 2|
          ≤ K * (C⁻¹ * ∑ i, ‖amp i‖ ^ 2
              + (b - a + C⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
                  (fun j => j ≠ i ∧ |lam i - lam j| ≤ C / T), ‖amp i‖ * ‖amp j‖))
    (hA1 : ∀ (T t : ℝ), A1 α T t = ∑ ν ∈ nuImg α (nearBox α (cutN T)),
      (ampNuC α (cutN T) ν * (multν α (nearBox α (cutN T)) ν : ℂ))
        * Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)))
    (hNear : ∀ (X C₀ T : ℝ), 0 < X →
      ∑ ν ∈ nuImg α (nearBox α X),
        ∑ ν' ∈ (nuImg α (nearBox α X)).filter
            (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
          ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν)
            * ((multν α (nearBox α X) ν' : ℝ) * ampNu α X ν')
        = ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
            ampW α X p * ampW α X p')
    {T C₀ : ℝ} (hT : 0 < T) (hX : 0 < cutN T) (hC₀ : 0 < C₀) :
    |MS1 α T - Dsum α T| ≤ K * (C₀⁻¹ * Dsum α T + (1 + C₀⁻¹) * NSsum α C₀ T) := by
  set lam : ↥(nuImg α (nearBox α (cutN T))) → ℝ := fun i => -Real.log (i : ℝ) with hlam
  set amp : ↥(nuImg α (nearBox α (cutN T))) → ℂ :=
    fun i => ampNuC α (cutN T) (i : ℝ) * ((multν α (nearBox α (cutN T)) (i : ℝ) : ℕ) : ℂ)
    with hamp
  have hsum : ∀ t : ℝ,
      (∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))) = A1 α T t := by
    intro t
    rw [hA1 T t, Finset.sum_coe_sort (s := nuImg α (nearBox α (cutN T)))
      (f := fun ν : ℝ => (ampNuC α (cutN T) ν *
        ((multν α (nearBox α (cutN T)) ν : ℕ) : ℂ)) *
        Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)))]
  have hcont : Continuous fun t : ℝ =>
      ‖∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    refine Continuous.pow (Continuous.norm ?_) 2
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  -- Lemma 3 (diagonal outside the integral) at the window `[1,2]`
  have key0 := hK 1 2 C₀ one_pos (by norm_num) hC₀ T hT
    ↥(nuImg α (nearBox α (cutN T))) lam amp
  have hnorm : (1 / T) * (∫ t in 1 * T..2 * T,
        ((‖∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
          - (2 - 1) * ∑ i, ‖amp i‖ ^ 2))
      = (1 / T) * (∫ t in 1 * T..2 * T,
          (‖∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2))
        - (2 - 1) * ∑ i, ‖amp i‖ ^ 2 :=
    integral_sub_const_normalize _ hcont (∑ i, ‖amp i‖ ^ 2) T hT
  have key : |(1 / T) * (∫ t in 1 * T..2 * T,
          (‖∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2))
        - (2 - 1) * ∑ i, ‖amp i‖ ^ 2|
      ≤ K * (C₀⁻¹ * ∑ i, ‖amp i‖ ^ 2
        + (2 - 1 + C₀⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |lam i - lam j| ≤ C₀ / T), ‖amp i‖ * ‖amp j‖) := by
    exact key0
  have hint : (1 / T) * (∫ t in 1 * T..2 * T,
          (‖∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2))
      = MS1 α T := by
    unfold MS1
    rw [one_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hsum t]
  have hdiag : (∑ i, ‖amp i‖ ^ 2) = Dsum α T := by
    simpa only [hamp] using sum_norm_amp_subtype (α := α) (T := T) hα
  have hnear : (∑ i, ∑ j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ |lam i - lam j| ≤ C₀ / T), ‖amp i‖ * ‖amp j‖)
      = NSsum α C₀ T := by
    simp only [hlam, hamp]
    rw [← near_sum_subtype (α := α) (C₀ := C₀) (T := T) hα]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr ?_ fun j _ => rfl
    refine Finset.filter_congr fun j _ => ?_
    rw [ne_eq, ne_eq, Subtype.coe_inj]
  rw [hint, hdiag, hnear] at key
  norm_num at key
  exact key

/-! ## 6. Nonnegativity of `sqNear` and the bound on the diagonal `Dsum` -/

lemma sqNear_nonneg {α X : ℝ} (hα : 0 < α) : 0 ≤ sqNear α X :=
  Finset.sum_nonneg fun p _ => sq_nonneg _

/-- `Φ(x)^2` is at most `1`. -/
lemma Dsum_bound {α C₂ : ℝ} (hα : 0 < α)
    (hM : ∀ Y : ℝ, 1 ≤ Y →
      |∑ p ∈ nearBox α Y, (ampW α Y p) ^ 2 - (Real.log Y) ^ 2 / 2| ≤ C₂ * (1 + Real.log Y))
    (hSq : ∀ Y : ℝ, 1 ≤ Y → sqNear α Y ≤ 1 / α ^ 2 + 2)
    (hDiag : ∀ X : ℝ, (∑ ν ∈ nuImg α (nearBox α X),
        ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν) ^ 2)
        = 2 * ∑ p ∈ nearBox α X, (ampW α X p) ^ 2 - sqNear α X)
    {T : ℝ} (hX1 : 1 ≤ cutN T) :
    |Dsum α T - (Real.log (cutN T)) ^ 2|
      ≤ 2 * C₂ * (1 + Real.log (cutN T)) + (1 / α ^ 2 + 2) := by
  have hD : Dsum α T
      = 2 * ∑ p ∈ nearBox α (cutN T), (ampW α (cutN T) p) ^ 2 - sqNear α (cutN T) :=
    hDiag (cutN T)
  have hM' := hM (cutN T) hX1
  have hS' := hSq (cutN T) hX1
  have hSq0 : 0 ≤ sqNear α (cutN T) := sqNear_nonneg hα
  set S := ∑ p ∈ nearBox α (cutN T), (ampW α (cutN T) p) ^ 2 with hS
  set Q := sqNear α (cutN T) with hQ
  set L := Real.log (cutN T) with hL
  have hkey : 2 * S - Q - L ^ 2 = 2 * (S - L ^ 2 / 2) - Q := by ring
  rw [hD, hkey]
  have h1 : |2 * (S - L ^ 2 / 2) - Q| ≤ |2 * (S - L ^ 2 / 2)| + |Q| := abs_sub _ _
  have h2 : |2 * (S - L ^ 2 / 2)| = 2 * |S - L ^ 2 / 2| := by
    rw [abs_mul]; norm_num
  have h3 : |Q| = Q := abs_of_nonneg hSq0
  rw [h2, h3] at h1
  have h4 : |S - L ^ 2 / 2| ≤ C₂ * (1 + L) := by rw [hS, hL]; exact hM'
  have h5 : Q ≤ 1 / α ^ 2 + 2 := by rw [hQ]; exact hS'
  nlinarith [h1, h4, h5, hSq0]

/-! ## 7. The bound on the near-collision sum `NSsum` -/

lemma NSsum_bound {α C₀ T C₁ : ℝ}
    (hNear : ∀ (X C₀ T : ℝ), 0 < X →
      ∑ ν ∈ nuImg α (nearBox α X),
        ∑ ν' ∈ (nuImg α (nearBox α X)).filter
            (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
          ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν)
            * ((multν α (nearBox α X) ν' : ℝ) * ampNu α X ν')
        = ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
            ampW α X p * ampW α X p')
    (hnc : ∀ (T C₀ : ℝ), 3 ≤ T → 1 ≤ C₀ → 6 * C₀ * delta T ≤ α →
      ∑ p ∈ nearBox α (cutN T), ∑ p' ∈ (nearBox α (cutN T)).filter (nearC α C₀ T p),
          ampW α (cutN T) p * ampW α (cutN T) p'
        ≤ C₁ * (1 + C₀ * delta T * (Real.log T) ^ 2))
    {T : ℝ} (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀) (h6 : 6 * C₀ * delta T ≤ α) (hX : 0 < cutN T) :
    NSsum α C₀ T ≤ C₁ * (1 + C₀ * delta T * (Real.log T) ^ 2) := by
  have h := hNear (cutN T) C₀ T hX
  unfold NSsum
  rw [h]
  exact hnc T C₀ hT hC₀ h6

lemma NSsum_nonneg {α C₀ T : ℝ} (hα : 0 < α) : 0 ≤ NSsum α C₀ T := by
  unfold NSsum
  refine Finset.sum_nonneg fun ν hν => Finset.sum_nonneg fun ν' hν' => ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (p4_ampNu_nonneg (p4_nuImg_pos hα hν)))
    (mul_nonneg (Nat.cast_nonneg _)
      (p4_ampNu_nonneg (p4_nuImg_pos hα (Finset.mem_filter.1 hν').1)))

/-! ## 8. The norms of a sum -/

lemma norm_add_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [h, norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ + ‖b‖), sq_nonneg (‖a‖ - ‖b‖)]

lemma norm_add_sq_ge (a b : ℂ) :
    ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have h1 : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
    have h := abs_norm_sub_norm_le (a + b) a
    rw [add_sub_cancel_left] at h
    have := (abs_le.1 h).1
    linarith
  have h2 : ‖b‖ - ‖a‖ ≤ ‖a + b‖ := by
    have h := abs_norm_sub_norm_le (a + b) b
    rw [add_sub_cancel_right] at h
    have := (abs_le.1 h).1
    linarith
  have h3 : |‖a‖ - ‖b‖| ≤ ‖a + b‖ := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : |‖a‖ - ‖b‖| ^ 2 ≤ ‖a + b‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4
  nlinarith [h4]

/-! ## 9. The inverse of `C₀` and `δ^{1/2}` -/

lemma inv_C₀_eq {T : ℝ} (hT : 0 < Real.log T) :
    (delta T ^ (-(1 / 2 : ℝ)))⁻¹ = (Real.log T) ^ (-(1 / 8) : ℝ) := by
  have hd : 0 < delta T := p4_delta_pos hT
  have h1 : delta T ^ (-(1 / 2 : ℝ)) = (delta T ^ ((1 / 2 : ℝ)))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hd)]
  have h2 : delta T ^ ((1 / 2 : ℝ)) = (Real.log T) ^ (-(1 / 8) : ℝ) := by
    unfold delta
    rw [← Real.rpow_mul (le_of_lt hT)]
    norm_num
  rw [h1, inv_inv, h2]

lemma rpow_neg_eighth_nonneg {T : ℝ} (hT : 0 ≤ Real.log T) :
    0 ≤ (Real.log T) ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg hT _

lemma rpow_neg_eighth_le_one {T : ℝ} (hT : 1 ≤ Real.log T) :
    (Real.log T) ^ (-(1 / 8) : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)

/-! ## 10. The asymptotic bound for `MS1` -/



lemma div_mul_cancel_helper {a ε : ℝ} (hε : ε ≠ 0) : ε / 20 * (40 * a / ε) = 2 * a := by
  field_simp
  ring

lemma MS1_bound {α : ℝ} (hα : 0 < α) (h3 : Lemma3) (hnc : NearCollisionSum α)
    (hM : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ p ∈ nearBox α Y, (ampW α Y p) ^ 2 - (Real.log Y) ^ 2 / 2| ≤ C * (1 + Real.log Y))
    (hSq : ∀ Y : ℝ, 1 ≤ Y → sqNear α Y ≤ 1 / α ^ 2 + 2)
    (hA1 : ∀ (T t : ℝ), A1 α T t = ∑ ν ∈ nuImg α (nearBox α (cutN T)),
      (ampNuC α (cutN T) ν * (multν α (nearBox α (cutN T)) ν : ℂ))
        * Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)))
    (hDiag : ∀ X : ℝ, (∑ ν ∈ nuImg α (nearBox α X),
        ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν) ^ 2)
        = 2 * ∑ p ∈ nearBox α X, (ampW α X p) ^ 2 - sqNear α X)
    (hNear : ∀ (X C₀ T : ℝ), 0 < X →
      ∑ ν ∈ nuImg α (nearBox α X),
        ∑ ν' ∈ (nuImg α (nearBox α X)).filter
            (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
          ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν)
            * ((multν α (nearBox α X) ν' : ℝ) * ampNu α X ν')
        = ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
            ampW α X p * ampW α X p')
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, |MS1 α T - (Real.log T) ^ 2| ≤ ε / 4 * (Real.log T) ^ 2 := by
  obtain ⟨K, hKpos, hK⟩ := h3
  obtain ⟨C₁, hC₁pos, hnc'⟩ := nearCollisionSum_iff.2 hnc
  obtain ⟨C₂, hC₂pos, hM'⟩ := hM
  set B : ℝ := 1 / α ^ 2 + 2 with hBdef
  set C₄ : ℝ := 2 * C₂ + B with hC₄def
  set A₁ : ℝ := K + 2 * K * C₁ with hA₁def
  set A₂ : ℝ := K * C₄ + 2 * C₂ with hA₂def
  set A₃ : ℝ := 2 * K * C₁ + B with hA₃def
  have hBpos : 0 < B := by rw [hBdef]; positivity
  have hC₄pos : 0 < C₄ := by rw [hC₄def]; positivity
  have hA₁pos : 0 < A₁ := by rw [hA₁def]; positivity
  have hA₂pos : 0 < A₂ := by rw [hA₂def]; positivity
  have hA₃pos : 0 < A₃ := by rw [hA₃def]; positivity
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_log_ge (c := (1 : ℝ)),
    eventually_log_ge (c := 40 * A₂ / ε), eventually_log_ge (c := Real.sqrt (20 * A₃ / ε)),
    eventually_rpow_neg_eighth_le (c := ε / (20 * A₁)) (by positivity),
    eventually_rpow_neg_eighth_le (c := α / 6) (by positivity),
    eventually_log_log_le_mul (c := ε / 10) (by positivity),
    eventually_log_log_sq_le (c := 4 * ε / 5) (by positivity)] with T hT3 hL1 hL2 hL3 he he6 hloglog hloglog2
  set L : ℝ := Real.log T with hLdef
  set e : ℝ := (Real.log T) ^ (-(1 / 8) : ℝ) with hedef
  -- basic positivity
  have hL0 : (0 : ℝ) < L := Real.log_pos (by linarith)
  have hT0 : (0 : ℝ) < T := by linarith
  have hX1 : 1 ≤ cutN T := p4_one_le_cutN hT3
  have hX0 : 0 < cutN T := lt_of_lt_of_le one_pos hX1
  have hlogX : Real.log (cutN T) = L - 1 / 4 * Real.log L := p4_log_cutN hT0 hL0
  have hlogXle : Real.log (cutN T) ≤ L := by rw [hlogX]; nlinarith [Real.log_nonneg hL1]
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have he0 : 0 ≤ e := rpow_neg_eighth_nonneg (le_of_lt hL0)
  have he1 : e ≤ 1 := rpow_neg_eighth_le_one hL1
  have hC₀1 : 1 ≤ delta T ^ (-(1 / 2) : ℝ) := one_le_C₀ hL1
  have hC₀0 : 0 < delta T ^ (-(1 / 2) : ℝ) := lt_of_lt_of_le one_pos hC₀1
  have hinv : (delta T ^ (-(1 / 2) : ℝ))⁻¹ = e := inv_C₀_eq hL0
  have h6 : 6 * delta T ^ (-(1 / 2) : ℝ) * delta T ≤ α := by
    rw [mul_assoc, C₀_mul_delta hL0]
    linarith
  -- the diagonal `Dsum`
  have hD := Dsum_bound (α := α) (C₂ := C₂) hα hM' hSq hDiag hX1
  have hDle : Dsum α T ≤ L ^ 2 + C₄ * (1 + L) := by
    have h1 : (Real.log (cutN T)) ^ 2 ≤ L ^ 2 := by
      have h2 : (0 : ℝ) ≤ Real.log (cutN T) := Real.log_nonneg hX1
      nlinarith [hlogXle, hL0]
    have h3 : 2 * C₂ * (1 + Real.log (cutN T)) ≤ 2 * C₂ * (1 + L) := by nlinarith [hlogXle]
    have h4 : 2 * C₂ * (1 + L) + B ≤ C₄ * (1 + L) := by
      rw [hC₄def]
      have h5 : (0 : ℝ) ≤ 1 + L := by linarith
      nlinarith
    have h5 := (abs_le.1 hD).2
    linarith [h1, h3, h4, h5]
  -- the near-collision sum
  have hNS : NSsum α (delta T ^ (-(1 / 2) : ℝ)) T ≤ C₁ * (1 + e * L ^ 2) := by
    have h := NSsum_bound (α := α) (C₀ := delta T ^ (-(1 / 2) : ℝ)) (T := T) (C₁ := C₁)
      hNear hnc' hT3 hC₀1 h6 hX0
    rw [C₀_mul_delta hL0] at h
    exact h
  -- Lemma 3, normalised
  have hraw : |MS1 α T - Dsum α T|
      ≤ K * (e * Dsum α T + (1 + e) * NSsum α (delta T ^ (-(1 / 2) : ℝ)) T) := by
    have h := lemma3_A1 (α := α) (K := K) hα hK hA1 hNear hT0 hX0 hC₀0
    rw [hinv] at h
    exact h
  -- the three bounds on the pieces
  have hstep1 : e * Dsum α T ≤ e * L ^ 2 + C₄ * (1 + L) := by
    have h := mul_le_mul_of_nonneg_left hDle he0
    have hC₄1L : (0 : ℝ) ≤ C₄ * (1 + L) := mul_nonneg (le_of_lt hC₄pos) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left he1 hC₄1L
    nlinarith [h, h2]
  have hstep2 : (1 + e) * NSsum α (delta T ^ (-(1 / 2) : ℝ)) T ≤ 2 * C₁ * (1 + e * L ^ 2) := by
    have h2 : 1 + e ≤ 2 := by linarith
    have h3 : (0 : ℝ) ≤ NSsum α (delta T ^ (-(1 / 2) : ℝ)) T := NSsum_nonneg hα
    have h4 : (0 : ℝ) ≤ C₁ * (1 + e * L ^ 2) := by
      have h5 : (0 : ℝ) ≤ 1 + e * L ^ 2 := by
        have := mul_nonneg he0 (sq_nonneg L); linarith
      exact mul_nonneg (le_of_lt hC₁pos) h5
    nlinarith [hNS, h2, h3, h4]
  have hmain : |MS1 α T - Dsum α T| ≤ A₁ * e * L ^ 2 + K * C₄ * (1 + L) + 2 * K * C₁ := by
    have h2 : K * (e * Dsum α T) ≤ K * (e * L ^ 2 + C₄ * (1 + L)) :=
      mul_le_mul_of_nonneg_left hstep1 (le_of_lt hKpos)
    have h3 : K * ((1 + e) * NSsum α (delta T ^ (-(1 / 2) : ℝ)) T)
        ≤ K * (2 * C₁ * (1 + e * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hstep2 (le_of_lt hKpos)
    rw [hA₁def]
    nlinarith [hraw, h2, h3]
  -- `|Dsum - L^2|`
  have hDabs : |Dsum α T - L ^ 2|
      ≤ 2 * C₂ * (1 + L) + B + (1 / 2 * L * Real.log L + 1 / 16 * (Real.log L) ^ 2) := by
    have hsq : (Real.log (cutN T)) ^ 2 - L ^ 2
        = -(1 / 2) * L * Real.log L + 1 / 16 * (Real.log L) ^ 2 := by
      rw [hlogX]; ring
    have habs : |(Real.log (cutN T)) ^ 2 - L ^ 2|
        ≤ 1 / 2 * L * Real.log L + 1 / 16 * (Real.log L) ^ 2 := by
      rw [hsq, abs_le]
      constructor <;> nlinarith [hlogL0, hL0, mul_nonneg hL0.le hlogL0,
        sq_nonneg (Real.log L), mul_nonneg hlogL0 hlogL0]
    have h1 : 2 * C₂ * (1 + Real.log (cutN T)) ≤ 2 * C₂ * (1 + L) := by nlinarith [hlogXle]
    have h2 := (abs_le.1 hD).2
    calc |Dsum α T - L ^ 2|
        = |(Dsum α T - (Real.log (cutN T)) ^ 2) + ((Real.log (cutN T)) ^ 2 - L ^ 2)| := by
          ring_nf
      _ ≤ |Dsum α T - (Real.log (cutN T)) ^ 2| + |(Real.log (cutN T)) ^ 2 - L ^ 2| := abs_add_le _ _
      _ ≤ 2 * C₂ * (1 + L) + B + (1 / 2 * L * Real.log L + 1 / 16 * (Real.log L) ^ 2) := by
          linarith [h2, h1, habs]
  -- the five smallness conditions
  have hb1 : A₁ * e * L ^ 2 ≤ ε / 20 * L ^ 2 := by
    have h1 : A₁ * e ≤ ε / 20 := by
      have h := mul_le_mul_of_nonneg_left he (le_of_lt hA₁pos)
      have h2 : A₁ * (ε / (20 * A₁)) = ε / 20 := by field_simp
      linarith [h, h2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
  have hb2 : A₂ * (1 + L) ≤ ε / 20 * L ^ 2 := by
    have h1 : A₂ * (1 + L) ≤ A₂ * (2 * L) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hA₂pos)
      linarith
    have h3 : 2 * A₂ ≤ ε / 20 * L := by
      have h := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ ε / 20)
      have h4 : ε / 20 * (40 * A₂ / ε) = 2 * A₂ :=
        div_mul_cancel_helper (ne_of_gt hε)
      linarith [h, h4]
    have h5 : A₂ * (2 * L) = L * (2 * A₂) := by ring
    have h6 : L * (2 * A₂) ≤ L * (ε / 20 * L) := mul_le_mul_of_nonneg_left h3 (le_of_lt hL0)
    nlinarith [h1, h5, h6]
  have hb3 : A₃ ≤ ε / 20 * L ^ 2 := by
    have hsq : Real.sqrt (20 * A₃ / ε) ^ 2 = 20 * A₃ / ε := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ Real.sqrt (20 * A₃ / ε) := Real.sqrt_nonneg _
    have h1 : 20 * A₃ / ε ≤ L ^ 2 := by nlinarith [hL3, hsq, hnn, hL0]
    have h2 : ε / 20 * (20 * A₃ / ε) = A₃ := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 20)
    linarith [h2, h3]
  have hb4 : 1 / 2 * L * Real.log L ≤ ε / 20 * L ^ 2 := by
    have h1 : L / 2 * Real.log L ≤ L / 2 * (ε / 10 * L) :=
      mul_le_mul_of_nonneg_left hloglog (by linarith)
    nlinarith [h1]
  have hb5 : 1 / 16 * (Real.log L) ^ 2 ≤ ε / 20 * L ^ 2 := by
    have h1 : 1 / 16 * (Real.log L) ^ 2 ≤ 1 / 16 * (4 * ε / 5 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hloglog2 (by norm_num)
    nlinarith [h1]
  -- combine
  have hcomb : |MS1 α T - L ^ 2| ≤ A₁ * e * L ^ 2 + A₂ * (1 + L) + A₃
      + (1 / 2 * L * Real.log L + 1 / 16 * (Real.log L) ^ 2) := by
    have h1 := abs_add_le (MS1 α T - Dsum α T) (Dsum α T - L ^ 2)
    rw [show MS1 α T - Dsum α T + (Dsum α T - L ^ 2) = MS1 α T - L ^ 2 by ring] at h1
    have h2 : K * C₄ * (1 + L) + 2 * K * C₁ + (2 * C₂ * (1 + L) + B) = A₂ * (1 + L) + A₃ := by
      rw [hA₂def, hA₃def]; ring
    linarith [h1, hmain, hDabs, h2]
  linarith [hcomb, hb1, hb2, hb3, hb4, hb5]

/-! ## 11. The decomposition `IA = MS1 + cross + MS0` -/

lemma MS_decomp {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 < T) :
    |(1 / T) * IA α T - MS1 α T| ≤ 2 * MSX α T + MS0 α T := by
  have hpt : ∀ t : ℝ, |‖A α T t‖ ^ 2 - ‖A1 α T t‖ ^ 2|
      ≤ 2 * (‖A1 α T t‖ * ‖A0 α T t‖) + ‖A0 α T t‖ ^ 2 := by
    intro t
    rw [A_eq_A1_add_A0 hα T t]
    have hub := norm_add_sq_le (A1 α T t) (A0 α T t)
    have hlb := norm_add_sq_ge (A1 α T t) (A0 α T t)
    rw [abs_le]
    constructor <;> nlinarith [hub, hlb]
  have hcontf : Continuous fun t : ℝ => ‖A α T t‖ ^ 2 := (continuous_A hα T).norm.pow 2
  have hcont1 : Continuous fun t : ℝ => ‖A1 α T t‖ ^ 2 := (p4_continuous_A1 hα T).norm.pow 2
  have hcontx : Continuous fun t : ℝ => 2 * (‖A1 α T t‖ * ‖A0 α T t‖) + ‖A0 α T t‖ ^ 2 :=
    (continuous_const.mul ((p4_continuous_A1 hα T).norm.mul (p4_continuous_A0 hα T).norm)).add
      ((p4_continuous_A0 hα T).norm.pow 2)
  have hint : |(∫ t in T..(2 * T), ‖A α T t‖ ^ 2) - (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2)|
      ≤ ∫ t in T..(2 * T), (2 * (‖A1 α T t‖ * ‖A0 α T t‖) + ‖A0 α T t‖ ^ 2) := by
    rw [← intervalIntegral.integral_sub (hcontf.intervalIntegrable T (2 * T))
      (hcont1.intervalIntegrable T (2 * T))]
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by linarith)) ?_
    refine intervalIntegral.integral_mono (μ := volume) (by linarith)
      ((hcontf.sub hcont1).abs.intervalIntegrable T (2 * T)) (hcontx.intervalIntegrable T (2 * T))
      (fun t => hpt t)
  have hsplit : (∫ t in T..(2 * T), (2 * (‖A1 α T t‖ * ‖A0 α T t‖) + ‖A0 α T t‖ ^ 2))
      = 2 * (∫ t in T..(2 * T), ‖A1 α T t‖ * ‖A0 α T t‖)
        + ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 := by
    have i1 : IntervalIntegrable (fun t : ℝ => 2 * (‖A1 α T t‖ * ‖A0 α T t‖)) volume T (2 * T) :=
      (continuous_const.mul ((p4_continuous_A1 hα T).norm.mul (p4_continuous_A0 hα T).norm)).intervalIntegrable
        T (2 * T)
    have i2 : IntervalIntegrable (fun t : ℝ => ‖A0 α T t‖ ^ 2) volume T (2 * T) :=
      ((p4_continuous_A0 hα T).norm.pow 2).intervalIntegrable T (2 * T)
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
  have hTpos : (0 : ℝ) < 1 / T := by positivity
  have hstep : (1 / T) * |(∫ t in T..(2 * T), ‖A α T t‖ ^ 2) - (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2)|
      ≤ 2 * ((1 / T) * ∫ t in T..(2 * T), ‖A1 α T t‖ * ‖A0 α T t‖)
        + (1 / T) * (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hint hTpos.le
    rw [hsplit] at h
    calc (1 / T) * |(∫ t in T..(2 * T), ‖A α T t‖ ^ 2) - (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2)|
        ≤ (1 / T) * (2 * (∫ t in T..(2 * T), ‖A1 α T t‖ * ‖A0 α T t‖)
            + ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) := h
      _ = 2 * ((1 / T) * ∫ t in T..(2 * T), ‖A1 α T t‖ * ‖A0 α T t‖)
            + (1 / T) * (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) := by ring
  calc |(1 / T) * IA α T - MS1 α T|
      = (1 / T) * |(∫ t in T..(2 * T), ‖A α T t‖ ^ 2) - (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2)| := by
        unfold MS1 IA
        rw [← mul_sub, abs_mul, abs_of_pos hTpos]
    _ ≤ 2 * ((1 / T) * ∫ t in T..(2 * T), ‖A1 α T t‖ * ‖A0 α T t‖)
          + (1 / T) * (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) := hstep
    _ = 2 * MSX α T + MS0 α T := by unfold MSX MS0; ring

/-! ## 12. The cross term by AM-GM -/

lemma MSX_le {α : ℝ} (hα : 0 < α) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    2 * MSX α T ≤ η * MS1 α T + (1 / η) * MS0 α T := by
  have hpt : ∀ t : ℝ, 2 * (‖A1 α T t‖ * ‖A0 α T t‖)
      ≤ η * ‖A1 α T t‖ ^ 2 + (1 / η) * ‖A0 α T t‖ ^ 2 := by
    intro t
    have h := two_mul_le (u := ‖A1 α T t‖) (v := ‖A0 α T t‖) (T := 1 / η) (by positivity)
    have h1 : ‖A1 α T t‖ ^ 2 / (1 / η) = η * ‖A1 α T t‖ ^ 2 := by
      field_simp
    rw [h1] at h
    calc 2 * (‖A1 α T t‖ * ‖A0 α T t‖) = 2 * ‖A1 α T t‖ * ‖A0 α T t‖ := by ring
      _ ≤ η * ‖A1 α T t‖ ^ 2 + 1 / η * ‖A0 α T t‖ ^ 2 := h
  have hcontl : Continuous fun t : ℝ => 2 * (‖A1 α T t‖ * ‖A0 α T t‖) :=
    continuous_const.mul ((p4_continuous_A1 hα T).norm.mul (p4_continuous_A0 hα T).norm)
  have hcontr : Continuous fun t : ℝ =>
      η * ‖A1 α T t‖ ^ 2 + (1 / η) * ‖A0 α T t‖ ^ 2 :=
    (continuous_const.mul ((p4_continuous_A1 hα T).norm.pow 2)).add
      (continuous_const.mul ((p4_continuous_A0 hα T).norm.pow 2))
  have hint := intervalIntegral.integral_mono (μ := volume) (by linarith)
    (hcontl.intervalIntegrable T (2 * T))
    (hcontr.intervalIntegrable T (2 * T)) (fun t => hpt t)
  have hsplit : (∫ t in T..(2 * T), (η * ‖A1 α T t‖ ^ 2 + (1 / η) * ‖A0 α T t‖ ^ 2))
      = η * (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2)
        + (1 / η) * (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) := by
    have i1 : IntervalIntegrable (fun t : ℝ => η * ‖A1 α T t‖ ^ 2) volume T (2 * T) :=
      (continuous_const.mul ((p4_continuous_A1 hα T).norm.pow 2)).intervalIntegrable T (2 * T)
    have i2 : IntervalIntegrable (fun t : ℝ => (1 / η) * ‖A0 α T t‖ ^ 2) volume T (2 * T) :=
      (continuous_const.mul ((p4_continuous_A0 hα T).norm.pow 2)).intervalIntegrable T (2 * T)
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hTpos : (0 : ℝ) < 1 / T := by positivity
  have hstep : (1 / T) * (∫ t in T..(2 * T), 2 * (‖A1 α T t‖ * ‖A0 α T t‖))
      ≤ (1 / T) * (∫ t in T..(2 * T), (η * ‖A1 α T t‖ ^ 2 + (1 / η) * ‖A0 α T t‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hint hTpos.le
  rw [hsplit] at hstep
  have h2 : 2 * MSX α T
      = (1 / T) * (∫ t in T..(2 * T), 2 * (‖A1 α T t‖ * ‖A0 α T t‖)) := by
    unfold MSX
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [h2]
  calc (1 / T) * (∫ t in T..(2 * T), 2 * (‖A1 α T t‖ * ‖A0 α T t‖))
      ≤ (1 / T) * (η * (∫ t in T..(2 * T), ‖A1 α T t‖ ^ 2)
          + (1 / η) * (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2)) := hstep
    _ = η * MS1 α T + (1 / η) * MS0 α T := by
        simp only [MS1, MS0]
        ring

/-! ## 13. The epsilon argument -/

lemma eta_mul_one_add {ε : ℝ} (hε : 0 < ε) : ε / (8 + ε) * (1 + ε / 8) = ε / 8 := by
  have h8 : (8 + ε) ≠ 0 := by positivity
  field_simp

lemma inv_eta_eq {ε : ℝ} (hε : 0 < ε) : 1 / (ε / (8 + ε)) = (8 + ε) / ε := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  field_simp

lemma key_arith {ε C : ℝ} (hε : 0 < ε) : ε / 8 * (8 * (8 + ε) * C / ε ^ 2) = (8 + ε) * C / ε := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  field_simp

theorem prop9_of_components {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (h3 : Lemma3) (hnc : NearCollisionSum α)
    (hM : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ p ∈ nearBox α Y, (ampW α Y p) ^ 2 - (Real.log Y) ^ 2 / 2| ≤ C * (1 + Real.log Y))
    (hSq : ∀ Y : ℝ, 1 ≤ Y → sqNear α Y ≤ 1 / α ^ 2 + 2)
    (hMs0 : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T →
      (1 / T) * (∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2) ≤ C * Real.log T)
    (hA1 : ∀ (T t : ℝ), A1 α T t = ∑ ν ∈ nuImg α (nearBox α (cutN T)),
      (ampNuC α (cutN T) ν * (multν α (nearBox α (cutN T)) ν : ℂ))
        * Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)))
    (hDiag : ∀ X : ℝ, (∑ ν ∈ nuImg α (nearBox α X),
        ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν) ^ 2)
        = 2 * ∑ p ∈ nearBox α X, (ampW α X p) ^ 2 - sqNear α X)
    (hNear : ∀ (X C₀ T : ℝ), 0 < X →
      ∑ ν ∈ nuImg α (nearBox α X),
        ∑ ν' ∈ (nuImg α (nearBox α X)).filter
            (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
          ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν)
            * ((multν α (nearBox α X) ν' : ℝ) * ampNu α X ν')
        = ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
            ampW α X p * ampW α X p') :
    Prop9 α := by
  intro ε hε
  obtain ⟨C₃, hC₃pos, hMs0'⟩ := hMs0
  refine eventually_atTop.1 ?_
  filter_upwards [MS1_bound hα h3 hnc hM hSq hA1 hDiag hNear (ε / 8) (by positivity),
    eventually_ge_atTop (3 : ℝ), eventually_log_ge (c := (1 : ℝ)),
    eventually_log_ge (c := 8 * C₃ / ε),
    eventually_log_ge (c := 8 * (8 + ε) * C₃ / ε ^ 2)] with T hMS1T hT3 hL1 hLc hLc2
  set L : ℝ := Real.log T with hLdef
  have hT0 : (0 : ℝ) < T := by linarith
  have hL0 : (0 : ℝ) < L := Real.log_pos (by linarith)
  set η : ℝ := ε / (8 + ε) with hηdef
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hMS1up : MS1 α T ≤ (1 + ε / 8) * L ^ 2 := by
    have h := (abs_le.1 hMS1T).2
    have h2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
    nlinarith [h, h2]
  have hMS0b : MS0 α T ≤ C₃ * L := by
    have h := hMs0' T hT3
    unfold MS0
    rw [hLdef]
    exact h
  have hcross : 2 * MSX α T ≤ ε / 8 * L ^ 2 + ε / 8 * L ^ 2 := by
    have h0 := MSX_le hα hT0 hη0
    have h1 : η * MS1 α T ≤ ε / 8 * L ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hMS1up hη0.le
      have he : η * (1 + ε / 8) = ε / 8 := by rw [hηdef]; exact eta_mul_one_add hε
      nlinarith [hm, he]
    have h2 : (1 / η) * MS0 α T ≤ ε / 8 * L ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hMS0b (by positivity : (0 : ℝ) ≤ 1 / η)
      have he : 1 / η = (8 + ε) / ε := by rw [hηdef]; exact inv_eta_eq hε
      have h3 : (8 + ε) / ε * (C₃ * L) = ((8 + ε) * C₃ / ε) * L := by ring
      have h4 : ((8 + ε) * C₃ / ε) ≤ ε / 8 * L := by
        have hm2 := mul_le_mul_of_nonneg_left hLc2 (by positivity : (0 : ℝ) ≤ ε / 8)
        have he2 : ε / 8 * (8 * (8 + ε) * C₃ / ε ^ 2) = (8 + ε) * C₃ / ε := key_arith hε
        linarith [hm2, he2]
      have h5 : ((8 + ε) * C₃ / ε) * L ≤ ε / 8 * L ^ 2 := by
        have hm3 := mul_le_mul_of_nonneg_left h4 hL0.le
        nlinarith [hm3, hL0]
      rw [he] at hm ⊢
      linarith [hm, h3, h5]
    linarith [h0, h1, h2]
  have hMS0small : MS0 α T ≤ ε / 8 * L ^ 2 := by
    have h4 : C₃ ≤ ε / 8 * L := by
      have hm2 := mul_le_mul_of_nonneg_left hLc (by positivity : (0 : ℝ) ≤ ε / 8)
      have he2 : ε / 8 * (8 * C₃ / ε) = C₃ := by
        field_simp
      linarith [hm2, he2]
    have h5 := mul_le_mul_of_nonneg_left h4 hL0.le
    nlinarith [hMS0b, h5, hL0]
  -- assemble
  have hdec := MS_decomp hα hT0
  have htri : |(1 / T) * IA α T - L ^ 2|
      ≤ |(1 / T) * IA α T - MS1 α T| + |MS1 α T - L ^ 2| := by
    have h := abs_add_le ((1 / T) * IA α T - MS1 α T) (MS1 α T - L ^ 2)
    rwa [show (1 / T) * IA α T - MS1 α T + (MS1 α T - L ^ 2) = (1 / T) * IA α T - L ^ 2 by ring]
      at h
  have hL2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
  have hfin : |(1 / T) * IA α T - L ^ 2| ≤ ε * L ^ 2 := by
    nlinarith [htri, hdec, hMS1T, hcross, hMS0small, hε, hL2]
  rw [hLdef]
  exact hfin

end D4

#print axioms D4.prop9_of_components
#print axioms D4.MS1_bound
#print axioms D4.lemma3_A1
