import Prop9Final
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-!
# The collar of Proposition 11 — the `A` half on a general window

The paper's Proposition 11 charges the collar `σ − 1_{[1,2]}` to the mean
squares of `A` and `B` on the two side windows `[1−ε,1]T` and `[2,2+ε]T`, and asserts that
"Propositions 9 and 10 can be applied with `[a,b]` equal to `[1−ε,1]` and `[2,2+ε]`".

A general window `[aT,bT]` contains one extra factor: `Lemma3` as pinned in `Assumed.lean` has the
diagonal *inside* the integral, so the diagonal comes out as `(b−a)²∑‖amp‖²` rather than
`(b−a)∑‖amp‖²`.  Since `b−a ≤ 1` in every application below, `(b−a)² ≤ (b−a)` and the conclusion is
only stronger than the paper's.  This file re-proves the two mean-square bounds (`A1` and `A0`) for a
general window and assembles the collar for `A`.

The collar for `B` is **not** proved here, for a quantitative reason (the `B`
of `M0` has band `ν ≤ 2X = 20T²`, so its Lemma-3 near-collision sum is `≍ T(log T)²`, not
`O((log T)²)`), and for the correct route (the paper's `B` is the *dual* polynomial with band
`≍ δ^{-1}T`, for which the same count is `≍ δ^{-1}(log T)² = o((log T)²)`).
-/

namespace D4

/-! ## 0. Window-general bookkeeping -/

/-- Pull the (constant) diagonal out of an integral over `[aT,bT]`, where it contributes
`(bT − aT)·(b−a)·C = T(b−a)²C`. -/
lemma integral_sub_const_normalize_gen (f : ℝ → ℝ) (hf : Continuous f) (C a b T : ℝ) (hT : 0 < T) :
    (1 / T) * (∫ t in a * T..b * T, (f t - (b - a) * C))
      = (1 / T) * (∫ t in a * T..b * T, f t) - (b - a) ^ 2 * C := by
  have hif : IntervalIntegrable f volume (a * T) (b * T) := hf.intervalIntegrable _ _
  have hic : IntervalIntegrable (fun _ : ℝ => (b - a) * C) volume (a * T) (b * T) :=
    intervalIntegral.intervalIntegrable_const
  rw [intervalIntegral.integral_sub hif hic, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  rw [show b * T - a * T = (b - a) * T by ring]
  rw [show ((b - a) * T) * ((b - a) * C) = ((b - a) ^ 2 * C) * T by ring]
  exact one_div_mul_sub_mul (x := ∫ t in a * T..b * T, f t) (y := (b - a) ^ 2 * C) (ne_of_gt hT)

/-! ## 1. Lemma 3 on a general window, applied to `A1` reindexed by distinct values -/

/-- **Lemma 3 at an arbitrary window `[aT,bT]`**, applied to `A1` reindexed by its distinct
frequencies `ν`.  Identical to `lemma3_A1` of `Prop9Components.lean` except that `(1,2)` is
replaced by `(a,b)`; the diagonal is `(b−a)·Dsum`, as in the paper's Lemma 3.  (Before the
integral in `Lemma3` was parenthesised, this lemma carried `(b−a)²Dsum`.) -/
lemma lemma3_A1_win {α K : ℝ} (hα : 0 < α)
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
    {a b T C₀ : ℝ} (ha : 0 < a) (hab : a < b) (hT : 0 < T) (hX : 0 < cutN T) (hC₀ : 0 < C₀) :
    |(1 / T) * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2) - (b - a) * Dsum α T|
      ≤ K * (C₀⁻¹ * Dsum α T + (b - a + C₀⁻¹) * NSsum α C₀ T) := by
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
  have key0 := hK a b C₀ ha hab hC₀ T hT
    ↥(nuImg α (nearBox α (cutN T))) lam amp
  have key : |(1 / T) * (∫ t in a * T..b * T,
        (‖∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2))
        - (b - a) * ∑ i, ‖amp i‖ ^ 2|
      ≤ K * (C₀⁻¹ * ∑ i, ‖amp i‖ ^ 2
        + (b - a + C₀⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ |lam i - lam j| ≤ C₀ / T), ‖amp i‖ * ‖amp j‖) := by
    exact key0
  have hint : (1 / T) * (∫ t in a * T..b * T,
          (‖∑ i, amp i * Complex.exp (Complex.I * ((lam i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2))
      = (1 / T) * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2) := by
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by rw [hsum t]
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
  exact key


/-! ## 2. The zero-coordinate part `A0` on a general window -/

/-- **The near-collision sum of `A0` is empty** at threshold `C/T` when `4Cδ_T < α`: distinct `m`
give `nu`-values at least `α` apart, while logarithmic closeness `C/T` forces them within
`2·(2·cutN T)·(C/T) = 4Cδ_T`.  (`ZeroBox.A0_near_eq_zero` is the case `C = 1`.) -/
lemma A0_near_eq_zero_gen {α T C : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hC : 0 < C)
    (hδ : 2 * C * delta T < α) :
    ∀ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
      ∀ j ∈ (Finset.univ : Finset ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1))).filter
        (fun j => j ≠ i ∧ |lam α (0, (i : ℕ)) - lam α (0, (j : ℕ))| ≤ C / T),
      ‖(if (i : ℕ) = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, (i : ℕ))‖
        * ‖(if (j : ℕ) = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, (j : ℕ))‖ = 0 := by
  intro i j hj
  rw [Finset.mem_filter] at hj
  obtain ⟨-, hjne, hjlog⟩ := hj
  have hX0 : (0 : ℝ) < cutN T := zb_cutN_pos hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hmm : (i : ℕ) ≠ (j : ℕ) := by
    intro h
    exact hjne (Subtype.ext h.symm)
  have hapart : α ≤ |nu α (0, (i : ℕ)) - nu α (0, (j : ℕ))| := zero_coord_apart hα hmm
  have hlog : |Real.log (nu α (0, (i : ℕ))) - Real.log (nu α (0, (j : ℕ)))| ≤ C / T := by
    have h1 : lam α (0, (i : ℕ)) - lam α (0, (j : ℕ))
        = -(Real.log (nu α (0, (i : ℕ))) - Real.log (nu α (0, (j : ℕ)))) := by
      simp only [lam]; ring
    rw [h1, abs_neg] at hjlog
    exact hjlog
  rw [norm_if_mul_ampC hα, norm_if_mul_ampC hα]
  by_cases h1 : 2 * cutN T ≤ nu α (0, (i : ℕ))
  · rw [ampW_eq_zero hX0 _ h1]; ring
  · by_cases h2 : 2 * cutN T ≤ nu α (0, (j : ℕ))
    · rw [ampW_eq_zero hX0 _ h2]; ring
    · push_neg at h1 h2
      exfalso
      have hsub := abs_sub_le_two_mul (nu_pos hα (0, (i : ℕ))) (nu_pos hα (0, (j : ℕ)))
        hlog (by positivity) (le_of_lt h1) (le_of_lt h2)
      have hXT : 2 * cutN T * (C / T) = 2 * C * delta T := by
        rw [cutN]; field_simp
      rw [hXT] at hsub
      linarith

/-- **Lemma 3 applied to `A0` on an arbitrary window `[aT,bT]`**, at a general threshold `C/T`
whose near-collision set is empty.  The result is `(b−a)D + K C⁻¹D`, and with
`C⁻¹ = √(b−a)` this is `(θ+K√θ)D`. -/
lemma A0_win_bound {α K : ℝ} (hα : 0 < α) (hKpos : 0 < K)
    (hK : ∀ (a b C : ℝ), 0 < a → a < b → 0 < C → ∀ (T : ℝ), 0 < T →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (amp : ι → ℂ),
        |((1 / T) * ∫ t in a * T..b * T,
            ‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2)
          - (b - a) * ∑ i, ‖amp i‖ ^ 2|
          ≤ K * (C⁻¹ * ∑ i, ‖amp i‖ ^ 2
              + (b - a + C⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
                  (fun j => j ≠ i ∧ |lam i - lam j| ≤ C / T), ‖amp i‖ * ‖amp j‖))
    {a b C T : ℝ} (ha : 0 < a) (hab : a < b) (hC : 0 < C) (hT : 3 ≤ T)
    (hδ : 2 * C * delta T < α) :
    (1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)
      ≤ ((b - a) + K * C⁻¹) * ((4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  set ampr : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)) → ℂ :=
    fun i => (if (i : ℕ) = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, (i : ℕ)) with hamp
  set lamr : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)) → ℝ :=
    fun i => lam α (0, (i : ℕ)) with hlam
  have hA0eq : ∀ t : ℝ,
      (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))) = A0 α T t := by
    intro t
    rw [A0_eq_range]
    have hcoe := Finset.sum_coe_sort (Finset.range (⌊2 * cutN T / α⌋₊ + 1))
      (fun m : ℕ => (if m = 0 then (1 : ℂ) else 2) * (ampC α (cutN T) (0, m) *
        Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))))
    rw [← hcoe]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ampr, lamr]
    split_ifs <;> ring
  have hint : (1 / T) * ∫ t in a * T..b * T,
      ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
      = (1 / T) * ∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2 := by
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by rw [hA0eq t]
  have hkey := hK a b C ha hab hC T hT0
    ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)) lamr ampr
  have hD : ∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2
      ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T) := A0_diag_le hα hT
  have hNEAR : (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
      ∑ j ∈ (Finset.univ : Finset ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1))).filter
        (fun j => j ≠ i ∧ |lamr i - lamr j| ≤ C / T), ‖ampr i‖ * ‖ampr j‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    exact A0_near_eq_zero_gen hα hT hC hδ i j (by simpa [hlam] using hj)
  have hfcont : Continuous fun t : ℝ =>
      ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    have heq : (fun t : ℝ => ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
        = fun t => ‖A0 α T t‖ ^ 2 := by
      funext t; rw [hA0eq t]
    rw [heq]
    exact (zb_continuous_A0 α T).norm.pow 2
  rw [hNEAR] at hkey
  rw [hint] at hkey
  have h1 := (abs_le.1 hkey).2
  have h1' : (1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)
      ≤ (b - a) * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2)
        + K * C⁻¹ * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by
    have h2 : K * (C⁻¹ * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2)
        + (b - a + C⁻¹) * 0) = K * C⁻¹ * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by
      ring
    linarith
  have hb0 : (0 : ℝ) ≤ (b - a) + K * C⁻¹ := by
    have : (0 : ℝ) < C⁻¹ := inv_pos.mpr hC
    nlinarith [sq_nonneg (b - a)]
  calc (1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)
      ≤ ((b - a) + K * C⁻¹) * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by
        have : ((b - a) + K * C⁻¹) * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2)
            = (b - a) * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2)
              + K * C⁻¹ * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by ring
        linarith
    _ ≤ ((b - a) + K * C⁻¹) * ((4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)) := by
        apply mul_le_mul_of_nonneg_left hD hb0


/-! ## 3. The `A1` part on a general window -/

/-- Lemma 3 on `[aT,bT]` for `A1`, in the "peeled" form used below: the diagonal is `(θ+KC⁻¹)D`
and the near term `K(θ+C⁻¹)·NS`. -/
lemma A1_win_bound {α K : ℝ} (hα : 0 < α) (hKpos : 0 < K)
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
    {a b C T : ℝ} (ha : 0 < a) (hab : a < b) (hC : 0 < C) (hT : 0 < T) (hX : 0 < cutN T) :
    (1 / T) * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2)
      ≤ ((b - a) + K * C⁻¹) * Dsum α T + K * (b - a + C⁻¹) * NSsum α C T := by
  have h := lemma3_A1_win hα hK hA1 hNear ha hab hT hX hC
  have h2 := (abs_le.1 h).2
  have hadd := mul_add K (C⁻¹ * Dsum α T) ((b - a + C⁻¹) * NSsum α C T)
  linarith [h2, hadd]

/-! ## 4. The `A` mean square on one window, with explicit constants -/

/-- **The `A`-mean-square on a window `[aT,bT]` of relative length `θ ≤ 1`.**  All the analytic
inputs are hypotheses here; `collarSideA_quant` discharges them from `Lemma3`, `Lemma7Hyp`,
`IrrExp` and the proved arithmetic of Proposition 9.

The constant is
`2·((1+K)·cD + K·cN + (1+K)·cO)` with `cD = ½ + 2C₂ + (1/α²+2)` (diagonal of `A1`),
`cN = 2c₁` (near collisions of `A1`) and `cO = (4/α)(2/α+1)` (diagonal of `A0`). -/
lemma A_win_bound {α K C₂ c₁ : ℝ} (hα : 0 < α) (hKpos : 0 < K) (hC₂ : 0 < C₂) (hc₁ : 0 < c₁)
    (hKu : ∀ (a b C : ℝ), 0 < a → a < b → 0 < C → ∀ (T : ℝ), 0 < T →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (amp : ι → ℂ),
        |((1 / T) * ∫ t in a * T..b * T,
            ‖∑ i, amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2)
          - (b - a) * ∑ i, ‖amp i‖ ^ 2|
          ≤ K * (C⁻¹ * ∑ i, ‖amp i‖ ^ 2
              + (b - a + C⁻¹) * ∑ i, ∑ j ∈ Finset.univ.filter
                  (fun j => j ≠ i ∧ |lam i - lam j| ≤ C / T), ‖amp i‖ * ‖amp j‖))
    (hM : ∀ Y : ℝ, 1 ≤ Y →
      |∑ p ∈ nearBox α Y, (ampW α Y p) ^ 2 - (Real.log Y) ^ 2 / 2| ≤ C₂ * (1 + Real.log Y))
    (hnc : ∀ (T C₀ : ℝ), 3 ≤ T → 1 ≤ C₀ → 6 * C₀ * delta T ≤ α →
      ∑ p ∈ nearBox α (cutN T), ∑ p' ∈ (nearBox α (cutN T)).filter (nearC α C₀ T p),
          ampW α (cutN T) p * ampW α (cutN T) p' ≤ c₁ * (1 + C₀ * delta T * (Real.log T) ^ 2))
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
    (hDiag : ∀ X : ℝ, (∑ ν ∈ nuImg α (nearBox α X),
        ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν) ^ 2)
        = 2 * ∑ p ∈ nearBox α X, (ampW α X p) ^ 2 - sqNear α X)
    {a b θ T : ℝ} (ha : 0 < a) (hab : a < b) (hθdef : b - a = θ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hT3 : 3 ≤ T) (h6 : 6 * (Real.sqrt θ)⁻¹ * delta T ≤ α)
    (h2δ : 2 * (Real.sqrt θ)⁻¹ * delta T < α) (hδ1 : (Real.sqrt θ)⁻¹ * delta T ≤ 1) :
    (1 / T) * (∫ t in a * T..b * T, ‖A α T t‖ ^ 2)
      ≤ (2 * ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁)
          + (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1)))) * (θ + Real.sqrt θ)
        * (1 + Real.log T) ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hTne : T ≠ 0 := ne_of_gt hT0
  have hX : (0 : ℝ) < cutN T := zb_cutN_pos hT3
  have hX1 : (1 : ℝ) ≤ cutN T := one_le_cutN hT3
  have hL1 : (1 : ℝ) ≤ Real.log T := log_ge_one hT3
  have hL0 : (0 : ℝ) < Real.log T := by linarith
  have hLC : Real.log (cutN T) ≤ Real.log T := Real.log_le_log (by linarith) (cutN_le_self hT3)
  have hLC0 : (0 : ℝ) ≤ Real.log (cutN T) := Real.log_nonneg hX1
  set L := Real.log T with hLdef
  set C : ℝ := (Real.sqrt θ)⁻¹ with hCdef
  have hCpos : 0 < C := by rw [hCdef]; positivity
  have hCinv : C⁻¹ = Real.sqrt θ := by rw [hCdef, inv_inv]
  have hC1 : (1 : ℝ) ≤ C := by
    rw [hCdef, show (1 : ℝ) = (Real.sqrt 1)⁻¹ by rw [Real.sqrt_one, inv_one]]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hθ1)
  have hs0 : (0 : ℝ) ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  -- ## the diagonal of `A1`
  have hDabs := Dsum_bound hα hM (fun Y hY => sqNear_le_alpha hα Y hY) hDiag hX1
  have hD : Dsum α T ≤ (1 + 2 * C₂ + (1 / α ^ 2 + 2)) * (1 + L) ^ 2 := by
    have h1 : Dsum α T ≤ (Real.log (cutN T)) ^ 2 + (2 * C₂ * (1 + Real.log (cutN T)) + (1 / α ^ 2 + 2)) := by
      have := (abs_le.1 hDabs).2; linarith
    have e0 : (Real.log (cutN T)) ^ 2 ≤ L ^ 2 := by nlinarith [hLC, hLC0, hL0]
    have e2 : L ^ 2 ≤ (1 + L) ^ 2 := by nlinarith
    have hsq : (1 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
    have h4 : 1 + L ≤ (1 + L) ^ 2 := by nlinarith
    have e1 : 2 * C₂ * (1 + Real.log (cutN T)) ≤ 2 * C₂ * (1 + L) ^ 2 := by
      have h3' : 1 + Real.log (cutN T) ≤ 1 + L := by linarith
      calc 2 * C₂ * (1 + Real.log (cutN T)) ≤ 2 * C₂ * (1 + L) := by
            apply mul_le_mul_of_nonneg_left h3'; linarith
        _ ≤ 2 * C₂ * (1 + L) ^ 2 := by
            apply mul_le_mul_of_nonneg_left h4; linarith
    have e3 : (1 / α ^ 2 + 2) ≤ (1 / α ^ 2 + 2) * (1 + L) ^ 2 := by
      have h5 : (0 : ℝ) ≤ 1 / α ^ 2 + 2 := by positivity
      calc (1 / α ^ 2 + 2) = (1 / α ^ 2 + 2) * 1 := by ring
        _ ≤ (1 / α ^ 2 + 2) * (1 + L) ^ 2 := by
            apply mul_le_mul_of_nonneg_left hsq h5
    nlinarith [h1, e0, e2, e1, e3]
  -- ## the near-collision sum of `A1`
  have hNS := NSsum_bound (α := α) (C₀ := C) (C₁ := c₁) (T := T) hNear hnc hT3 hC1 h6 hX
  have hNS : NSsum α C T ≤ (2 * c₁) * (1 + L) ^ 2 := by
    have hcd : C * delta T ≤ 1 := by rw [hCdef]; exact hδ1
    have hL2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
    have h1 : NSsum α C T ≤ c₁ * (1 + L ^ 2) := by
      refine le_trans hNS ?_
      have : C * delta T * L ^ 2 ≤ 1 * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right hcd hL2
      nlinarith [this, hc₁]
    have h2 : (1 : ℝ) + L ^ 2 ≤ (1 + L) ^ 2 := by nlinarith
    have h3 : c₁ * (1 + L ^ 2) ≤ c₁ * (1 + L) ^ 2 := by
      apply mul_le_mul_of_nonneg_left h2; linarith
    have h4 : c₁ * (1 + L) ^ 2 ≤ (2 * c₁) * (1 + L) ^ 2 := by
      have h5 : (0 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
      nlinarith [hc₁, h5]
    linarith [h1, h3, h4]
  -- ## Lemma 3 for `A1` and `A0` on this window
  have hA1b := A1_win_bound hα hKpos hKu hA1 hNear ha hab hCpos hT0 hX
  rw [hθdef, hCinv] at hA1b
  have hA0b := A0_win_bound hα hKpos hKu ha hab hCpos hT3 h2δ
  have hCinv2 : C⁻¹ = Real.sqrt θ := hCinv
  rw [hθdef, hCinv2] at hA0b
  have hD0 : (0 : ℝ) ≤ Dsum α T := Finset.sum_nonneg fun ν _ => sq_nonneg _
  have hNS0 : (0 : ℝ) ≤ NSsum α C T := NSsum_nonneg hα
  have hK0 : (0 : ℝ) ≤ K := le_of_lt hKpos
  have hcD0 : (0 : ℝ) ≤ 1 + 2 * C₂ + (1 / α ^ 2 + 2) := by positivity
  have hcO0 : (0 : ℝ) ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1) := by positivity
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  -- ## bound for `A1`
  have hA1le : (1 / T) * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2)
      ≤ ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁))
        * (θ + Real.sqrt θ) * (1 + L) ^ 2 := by
    have hstep : (1 / T) * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2)
        ≤ (θ + K * Real.sqrt θ) * Dsum α T + K * (θ + Real.sqrt θ) * NSsum α C T := hA1b
    have hsq : (0 : ℝ) ≤ (θ + Real.sqrt θ) * (1 + L) ^ 2 := by
      have h1 : (0 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
      have h2 : (0 : ℝ) ≤ θ + Real.sqrt θ := by linarith
      exact mul_nonneg h2 h1
    have hcoef : θ + K * Real.sqrt θ ≤ (θ + Real.sqrt θ) * (1 + K) := by nlinarith
    have h1 : (θ + K * Real.sqrt θ) * Dsum α T
        ≤ ((θ + Real.sqrt θ) * (1 + K)) * ((1 + 2 * C₂ + (1 / α ^ 2 + 2)) * (1 + L) ^ 2) := by
      apply mul_le_mul hcoef hD hD0 (by positivity)
    have h2 : K * (θ + Real.sqrt θ) * NSsum α C T
        ≤ K * (θ + Real.sqrt θ) * ((2 * c₁) * (1 + L) ^ 2) := by
      apply mul_le_mul_of_nonneg_left hNS
      have h1 : (0 : ℝ) ≤ θ + Real.sqrt θ := by linarith
      positivity
    have h3 : (θ + K * Real.sqrt θ) * Dsum α T + K * (θ + Real.sqrt θ) * NSsum α C T
        ≤ ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁))
          * (θ + Real.sqrt θ) * (1 + L) ^ 2 := by
      nlinarith [h1, h2, hsq, hθ0, hs0, hK0, hc₁]
    linarith [hstep, h3]
  -- ## bound for `A0`
  have hA0le : (1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)
      ≤ ((1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1))) * (θ + Real.sqrt θ) * (1 + L) ^ 2 := by
    have hstep : (1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)
        ≤ (θ + K * Real.sqrt θ) * ((4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)) := hA0b
    have hcoef : θ + K * Real.sqrt θ ≤ (θ + Real.sqrt θ) * (1 + K) := by nlinarith
    have hlog : (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)
        ≤ ((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) := by
      have h1 : (0 : ℝ) ≤ 4 * α⁻¹ := by positivity
      have h2 : (0 : ℝ) ≤ Real.log T := le_of_lt hL0
      have h3 : Real.log T ≤ (2 * α⁻¹ + 1) * Real.log T := by
        have h4 : (1 : ℝ) ≤ 2 * α⁻¹ + 1 := by
          have h5 : (0 : ℝ) < α⁻¹ := by positivity
          linarith
        nlinarith
      nlinarith [h1, h2, h3]
    have hlog2 : ((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L)
        ≤ ((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) ^ 2 := by
      have h1 : (0 : ℝ) ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1) := hcO0
      have h2 : (1 + L) ≤ (1 + L) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left h2 h1
    have hstep2 : (1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)
        ≤ (θ + K * Real.sqrt θ) * (((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) ^ 2) := by
      have hnn : (0 : ℝ) ≤ θ + K * Real.sqrt θ := by nlinarith
      calc (1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)
          ≤ (θ + K * Real.sqrt θ) * ((4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)) := hstep
        _ ≤ (θ + K * Real.sqrt θ) * (((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hnn
            calc (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)
                ≤ ((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) := hlog
              _ ≤ ((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) ^ 2 := hlog2
    have hcoef2 : (θ + K * Real.sqrt θ) * (((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) ^ 2)
        ≤ ((1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1))) * (θ + Real.sqrt θ) * (1 + L) ^ 2 := by
      have h1 : (0 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
      have h2 : (θ + K * Real.sqrt θ) ≤ (θ + Real.sqrt θ) * (1 + K) := hcoef
      calc (θ + K * Real.sqrt θ) * (((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) ^ 2)
          ≤ ((θ + Real.sqrt θ) * (1 + K)) * (((4 * α⁻¹) * (2 * α⁻¹ + 1)) * (1 + L) ^ 2) := by
            apply mul_le_mul_of_nonneg_right h2
            positivity
        _ = ((1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1))) * (θ + Real.sqrt θ) * (1 + L) ^ 2 := by ring
    linarith [hstep2, hcoef2]
  -- ## `A = A1 + A0`
  have hsplit : (1 / T) * (∫ t in a * T..b * T, ‖A α T t‖ ^ 2)
      ≤ 2 * ((1 / T) * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2))
        + 2 * ((1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)) := by
    have habT : a * T ≤ b * T := by nlinarith
    have hpt : ∀ t : ℝ, ‖A α T t‖ ^ 2 ≤ 2 * ‖A1 α T t‖ ^ 2 + 2 * ‖A0 α T t‖ ^ 2 := by
      intro t
      have h := norm_add_le (A1 α T t) (A0 α T t)
      rw [A_eq_A1_add_A0 hα T t]
      have h1 : (0 : ℝ) ≤ ‖A1 α T t‖ := norm_nonneg _
      have h2 : (0 : ℝ) ≤ ‖A0 α T t‖ := norm_nonneg _
      have h3 : (0 : ℝ) ≤ ‖A1 α T t + A0 α T t‖ := norm_nonneg _
      nlinarith [h, sq_nonneg (‖A1 α T t‖ - ‖A0 α T t‖), h1, h2, h3]
    have hcont : Continuous fun t : ℝ => ‖A α T t‖ ^ 2 := (continuous_A hα T).norm.pow 2
    have hcont1 : Continuous fun t : ℝ => 2 * ‖A1 α T t‖ ^ 2 + 2 * ‖A0 α T t‖ ^ 2 := by
      have c1 : Continuous fun t : ℝ => ‖A1 α T t‖ ^ 2 :=
        (p4_continuous_A1 hα T).norm.pow 2
      have c0 : Continuous fun t : ℝ => ‖A0 α T t‖ ^ 2 :=
        (p4_continuous_A0 hα T).norm.pow 2
      exact continuous_const.mul c1 |> fun h => h.add (continuous_const.mul c0)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) habT
      (hcont.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _) (fun x _ => hpt x)
    have hIi1 : IntervalIntegrable (fun t : ℝ => ‖A1 α T t‖ ^ 2) volume (a * T) (b * T) :=
      ((p4_continuous_A1 hα T).norm.pow 2).intervalIntegrable _ _
    have hIi0 : IntervalIntegrable (fun t : ℝ => ‖A0 α T t‖ ^ 2) volume (a * T) (b * T) :=
      ((p4_continuous_A0 hα T).norm.pow 2).intervalIntegrable _ _
    have hexp : (∫ t in a * T..b * T, (2 * ‖A1 α T t‖ ^ 2 + 2 * ‖A0 α T t‖ ^ 2))
        = 2 * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2)
          + 2 * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2) := by
      rw [intervalIntegral.integral_add (hIi1.const_mul 2) (hIi0.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hexp] at hmono
    have h2 := mul_le_mul_of_nonneg_left hmono (le_of_lt (one_div_pos.mpr hT0))
    have hkey : (1 / T) * (2 * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2)
          + 2 * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2))
        = 2 * ((1 / T) * (∫ t in a * T..b * T, ‖A1 α T t‖ ^ 2))
          + 2 * ((1 / T) * (∫ t in a * T..b * T, ‖A0 α T t‖ ^ 2)) := by
      field_simp
    rw [hkey] at h2
    exact h2
  -- ## assemble
  have h1 := mul_le_mul_of_nonneg_left hA1le (by norm_num : (0:ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left hA0le (by norm_num : (0:ℝ) ≤ 2)
  have hkey : 2 * (((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁))
        * (θ + Real.sqrt θ) * (1 + Real.log T) ^ 2)
      + 2 * (((1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1)))
        * (θ + Real.sqrt θ) * (1 + Real.log T) ^ 2)
      = (2 * ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁)
          + (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1)))) * (θ + Real.sqrt θ)
        * (1 + Real.log T) ^ 2 := by ring
  linarith [hsplit, h1, h2, hkey]

/-! ## 5. The collar: definitions and the `A` half -/

/-- The `A` half of the collar: on the two side windows the mean square of
`A` is `o((log T)²)`, uniformly for `θ` below a threshold that may depend on `η`. -/
def CollarSideA (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (1 / T) * ((∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2)
        + (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2))
      ≤ η * (Real.log T) ^ 2

/-- The `B` half of the collar — **the open part**.  The `B` of `M0` has band
`ν ≤ 2X = 20T²`, so the Lemma-3 near-collision sum that this definition would need is
`≍ T(log T)²` and the method of Lemma 3 cannot reach it; the paper's `B` is the dual polynomial with
band `≍ δ^{-1}T`, whose near-collision sum is `δ^{-1}(log T)² = o((log T)²)`. -/
def CollarSideB (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (1 / T) * ((∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2)
        + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2))
      ≤ η * (Real.log T) ^ 2

/-- The collar. -/
def CollarSide (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (1 / T) * ((∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2) + (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2)
           + (∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2) + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2))
      ≤ η * (Real.log T) ^ 2

/-- `CollarSide` follows from its two halves. -/
theorem collarSide_of_parts {α : ℝ} (hA : CollarSideA α) (hB : CollarSideB α) : CollarSide α := by
  intro η hη
  obtain ⟨θ₀, hθ₀, hA'⟩ := hA (η / 2) (by linarith)
  obtain ⟨θ₁, hθ₁, hB'⟩ := hB (η / 2) (by linarith)
  refine ⟨min θ₀ θ₁, lt_min hθ₀ hθ₁, ?_⟩
  intro θ hθ0 hθ
  have h1 : θ ≤ θ₀ := le_trans hθ (min_le_left _ _)
  have h2 : θ ≤ θ₁ := le_trans hθ (min_le_right _ _)
  obtain ⟨T₀, hT₀⟩ := hA' θ hθ0 h1
  obtain ⟨T₁, hT₁⟩ := hB' θ hθ0 h2
  refine ⟨max T₀ T₁, ?_⟩
  intro T hT
  have hTA := hT₀ T (le_trans (le_max_left _ _) hT)
  have hTB := hT₁ T (le_trans (le_max_right _ _) hT)
  have hkey : (1 / T) * ((∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2)
        + (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2)
        + (∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2)
        + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2))
      = (1 / T) * ((∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2)
          + (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2))
        + (1 / T) * ((∫ t in (1 - θ) * T..T, ‖B α T t‖ ^ 2)
          + (∫ t in 2 * T..(2 + θ) * T, ‖B α T t‖ ^ 2)) := by ring
  rw [hkey]
  linarith [hTA, hTB]

/-- `c·δ_T → 0`, so `c·δ_T ≤ e` eventually. -/
lemma eventually_const_mul_delta_le {c e : ℝ} (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, c * delta T ≤ e := by
  have h : Tendsto (fun T : ℝ => c * delta T) atTop (nhds 0) := by
    simpa using tendsto_delta_zero.const_mul c
  exact (tendsto_order.1 h).2 e he |>.mono (fun x hx => le_of_lt hx)

/-- `c·δ_T → 0`, so `c·δ_T < e` eventually. -/
lemma eventually_const_mul_delta_lt {c e : ℝ} (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, c * delta T < e := by
  have h : Tendsto (fun T : ℝ => c * delta T) atTop (nhds 0) := by
    simpa using tendsto_delta_zero.const_mul c
  exact (tendsto_order.1 h).2 e he

/-- **The collar for `A`.**  `0 < α < 1` with a finite irrationality exponent. -/
theorem collarSideA_quant {α mu : ℝ} (hα : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (h3 : Lemma3) (h7 : Lemma7Hyp α) (hirrExp : IrrExp α mu) : CollarSideA α := by
  obtain ⟨K, hKpos, hKu⟩ := h3
  obtain ⟨C₂, hC₂, hM⟩ := nearBox_ampW_sq hα (shiftedDivisorSum hα hα1)
  obtain ⟨c₁, hc₁, hnc⟩ := nearCollisionSum_of_irrExp hα hα1 h7 hirrExp
  intro η hη
  set Cα : ℝ := 2 * ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁)
      + (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1))) with hCαdef
  have hCα0 : 0 < Cα := by
    have h1 : (0 : ℝ) < 1 + 2 * C₂ + (1 / α ^ 2 + 2) := by positivity
    have h2 : (0 : ℝ) < (4 * α⁻¹) * (2 * α⁻¹ + 1) := by
      have := inv_pos.mpr hα
      positivity
    have h3' : (0 : ℝ) < 1 + K := by linarith
    rw [hCαdef]
    have h4 : 0 < (1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) := mul_pos h3' h1
    have h5 : 0 < K * (2 * c₁) := by
      have : (0 : ℝ) < 2 * c₁ := by linarith
      exact mul_pos hKpos this
    have h6 : 0 < (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1)) := mul_pos h3' h2
    linarith
  have hCαne : Cα ≠ 0 := ne_of_gt hCα0
  refine ⟨min (1 / 2) ((η / (16 * Cα)) ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro θ hθ0 hθle
  have hθhalf : θ ≤ 1 / 2 := le_trans hθle (min_le_left _ _)
  have hθ1 : θ ≤ 1 := by linarith
  have hθsmall : Real.sqrt θ ≤ η / (16 * Cα) := by
    have h1 : θ ≤ (η / (16 * Cα)) ^ 2 := le_trans hθle (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ η / (16 * Cα) := by positivity
    calc Real.sqrt θ ≤ Real.sqrt ((η / (16 * Cα)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = η / (16 * Cα) := Real.sqrt_sq h2
  have hs0 : (0 : ℝ) ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  have hev : ∀ᶠ T : ℝ in atTop, 3 ≤ T ∧ 6 * (Real.sqrt θ)⁻¹ * delta T ≤ α
      ∧ 2 * (Real.sqrt θ)⁻¹ * delta T < α ∧ (Real.sqrt θ)⁻¹ * delta T ≤ 1 := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      eventually_const_mul_delta_le (c := 6 * (Real.sqrt θ)⁻¹) (e := α) hα,
      eventually_const_mul_delta_lt (c := 2 * (Real.sqrt θ)⁻¹) (e := α) hα,
      eventually_const_mul_delta_le (c := (Real.sqrt θ)⁻¹) (e := 1) one_pos] with T hT h1 h2 h3''
    exact ⟨hT, h1, h2, h3''⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  refine ⟨max T₀ 3, ?_⟩
  intro T hT
  have hT'' := hT₀ T (le_trans (le_max_left _ _) hT)
  obtain ⟨hT3, h6, h2δ, hδ1⟩ := hT''
  have hL1 : (1 : ℝ) ≤ Real.log T := log_ge_one hT3
  have hw1 := A_win_bound hα hKpos hC₂ hc₁ hKu hM hnc
    (fun T t => A1_eq_nuSum hα hirr T t)
    (fun X C₀ T hX => nuNear_eq_pairNear' hα hirr hX)
    (fun X => nuDiag_eq hα hirr X)
    (a := 1 - θ) (b := 1) (θ := θ) (T := T) (by linarith) (by linarith)
    (by ring) hθ0 hθ1 hT3 h6 h2δ hδ1
  have hw2 := A_win_bound hα hKpos hC₂ hc₁ hKu hM hnc
    (fun T t => A1_eq_nuSum hα hirr T t)
    (fun X C₀ T hX => nuNear_eq_pairNear' hα hirr hX)
    (fun X => nuDiag_eq hα hirr X)
    (a := 2) (b := 2 + θ) (θ := θ) (T := T) (by norm_num) (by linarith)
    (by ring) hθ0 hθ1 hT3 h6 h2δ hδ1
  have hsum : (1 / T) * ((∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2)
        + (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2))
      = (1 / T) * (∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2)
        + (1 / T) * (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2) := by ring
  rw [hsum]
  have hw1' : (1 / T) * (∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2)
      ≤ 2 * ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁)
          + (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1))) * (θ + Real.sqrt θ)
        * (1 + Real.log T) ^ 2 := by
    simpa only [one_mul] using hw1
  have hfin : (1 / T) * (∫ t in (1 - θ) * T..T, ‖A α T t‖ ^ 2)
      + (1 / T) * (∫ t in 2 * T..(2 + θ) * T, ‖A α T t‖ ^ 2)
      ≤ 2 * Cα * (θ + Real.sqrt θ) * (1 + Real.log T) ^ 2 := by
    have h := add_le_add hw1' hw2
    have hgoal : 2 * Cα * (θ + Real.sqrt θ) * (1 + Real.log T) ^ 2
        = 2 * ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁)
            + (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1))) * (θ + Real.sqrt θ) * (1 + Real.log T) ^ 2
          + 2 * ((1 + K) * (1 + 2 * C₂ + (1 / α ^ 2 + 2)) + K * (2 * c₁)
            + (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1))) * (θ + Real.sqrt θ) * (1 + Real.log T) ^ 2 := by
      rw [hCαdef]; ring
    linarith [h, hgoal]
  have hstep1 : θ + Real.sqrt θ ≤ 2 * Real.sqrt θ := by
    have hs : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt (le_of_lt hθ0)
    nlinarith
  have hstep2 : (1 + Real.log T) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by nlinarith
  have hstep3 : (0 : ℝ) ≤ (1 + Real.log T) ^ 2 := by nlinarith
  have hstep4 : (0 : ℝ) ≤ 2 * Cα * (2 * Real.sqrt θ) := by positivity
  have hbig : 2 * Cα * (θ + Real.sqrt θ) * (1 + Real.log T) ^ 2
      ≤ 2 * Cα * (2 * Real.sqrt θ) * (4 * (Real.log T) ^ 2) := by
    have ha : 2 * Cα * (θ + Real.sqrt θ) ≤ 2 * Cα * (2 * Real.sqrt θ) := by
      apply mul_le_mul_of_nonneg_left hstep1 (by positivity)
    exact mul_le_mul ha hstep2 (by positivity) hstep4
  have htail : 2 * Cα * (2 * Real.sqrt θ) * (4 * (Real.log T) ^ 2)
      ≤ η * (Real.log T) ^ 2 := by
    have hL2 : (0 : ℝ) ≤ (Real.log T) ^ 2 := sq_nonneg _
    have h1 : 2 * Cα * (2 * Real.sqrt θ) * (4 * (Real.log T) ^ 2)
        = 16 * Cα * Real.sqrt θ * (Real.log T) ^ 2 := by ring
    have h2 : 16 * Cα * Real.sqrt θ * (Real.log T) ^ 2
        ≤ 16 * Cα * (η / (16 * Cα)) * (Real.log T) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hL2
      apply mul_le_mul_of_nonneg_left hθsmall
      positivity
    have h3 : 16 * Cα * (η / (16 * Cα)) * (Real.log T) ^ 2 = η * (Real.log T) ^ 2 := by
      field_simp
    linarith [h1, h2, h3]
  linarith [hfin, hbig, htail]


/-! ## 6. The diagonal of `B` — the one part of the `B` obligation table that is cheap -/

/-- The modulus of the `p`-th coefficient of `B = DP (cutX T) − DP (cutN T)`. -/
noncomputable def ampB (α X N : ℝ) (p : ℕ × ℕ) : ℝ :=
  (nu α p) ^ (-(1 / 2 : ℝ)) * |Phi (nu α p / X) - Phi (nu α p / N)|

lemma nu_pair (α : ℝ) (a b : ℕ) : nu α (a, b) = ((a : ℝ) + α) * ((b : ℝ) + α) := rfl

/-- `∑_{p ∈ pairBox α X} 1/ν_p` is `O((log X)²)`: the crude diagonal of `B`.  (`pairBox` runs over
`0 ≤ a,b ≤ ⌊2X/α⌋`; the coordinate `0` is harmless because `1/(a+α) ≤ 1/α`.) -/
lemma pairBox_inv_nu_sum_le {α X : ℝ} (hα : 0 < α) :
    ∑ p ∈ pairBox α X, 1 / nu α p
      ≤ (α⁻¹ + 1 + Real.log ((⌊2 * X / α⌋₊ : ℕ) : ℝ)) ^ 2 := by
  set K := ⌊2 * X / α⌋₊ with hK
  have hterm : ∀ a b : ℕ, 1 / nu α (a, b) = ((a : ℝ) + α)⁻¹ * ((b : ℝ) + α)⁻¹ := by
    intro a b
    rw [nu_pair]
    have ha : (0 : ℝ) < (a : ℝ) + α := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + α := by positivity
    field_simp
  have hsplit : ∑ p ∈ pairBox α X, 1 / nu α p
      = (∑ a ∈ Finset.range (K + 1), ((a : ℝ) + α)⁻¹)
        * (∑ b ∈ Finset.range (K + 1), ((b : ℝ) + α)⁻¹) := by
    rw [pairBox, Finset.sum_product]
    have hstep : ∀ a ∈ Finset.range (K + 1),
        ∑ b ∈ Finset.range (K + 1), 1 / nu α (a, b)
          = ((a : ℝ) + α)⁻¹ * (∑ b ∈ Finset.range (K + 1), ((b : ℝ) + α)⁻¹) := by
      intro a _
      rw [Finset.sum_congr rfl (fun b _ => hterm a b), Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_mul]
  have hsingle : ∑ a ∈ Finset.range (K + 1), ((a : ℝ) + α)⁻¹
      ≤ α⁻¹ + 1 + Real.log ((K : ℕ) : ℝ) := sum_range_add_inv_le hα K
  have hnn : (0 : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((a : ℝ) + α)⁻¹ :=
    Finset.sum_nonneg fun a _ => by positivity
  have hb : (0 : ℝ) ≤ α⁻¹ + 1 + Real.log ((K : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) ≤ Real.log ((K : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h]; simp
      · have h2 : (1 : ℝ) ≤ ((K : ℕ) : ℝ) := by exact_mod_cast h
        exact Real.log_nonneg h2
    have h3 : (0 : ℝ) < α⁻¹ := by positivity
    linarith
  rw [hsplit]
  calc (∑ a ∈ Finset.range (K + 1), ((a : ℝ) + α)⁻¹)
        * (∑ b ∈ Finset.range (K + 1), ((b : ℝ) + α)⁻¹)
      ≤ (α⁻¹ + 1 + Real.log ((K : ℕ) : ℝ)) * (α⁻¹ + 1 + Real.log ((K : ℕ) : ℝ)) :=
        mul_le_mul hsingle hsingle hnn hb
    _ = (α⁻¹ + 1 + Real.log ((K : ℕ) : ℝ)) ^ 2 := by ring

/-- **The diagonal of `B`**: `∑_p ampB_p² ≤ (α⁻¹ + 1 + log(2X/α))² = O_α((log X)²)`. -/
theorem ampB_sq_sum_le {α X N : ℝ} (hα : 0 < α) :
    ∑ p ∈ pairBox α X, (ampB α X N p) ^ 2
      ≤ (α⁻¹ + 1 + Real.log ((⌊2 * X / α⌋₊ : ℕ) : ℝ)) ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (pairBox_inv_nu_sum_le (X := X) hα)
  · have hν : (0 : ℝ) < nu α p := nu_pos hα p
    have hdiff : |Phi (nu α p / X) - Phi (nu α p / N)| ≤ 1 := by
      have h1 := Phi_nonneg (nu α p / X)
      have h2 := Phi_le_one (nu α p / X)
      have h3 := Phi_nonneg (nu α p / N)
      have h4 := Phi_le_one (nu α p / N)
      rw [abs_le]
      constructor <;> linarith
    have hrw : (ampB α X N p) ^ 2
        = ((nu α p) ^ (-(1 / 2 : ℝ))) ^ 2 * |Phi (nu α p / X) - Phi (nu α p / N)| ^ 2 := by
      unfold ampB; ring
    rw [hrw]
    have hsq : ((nu α p) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / nu α p := by
      rw [pow_two]; exact rpow_neg_half_mul_self hν
    have h2 : |Phi (nu α p / X) - Phi (nu α p / N)| ^ 2 ≤ 1 := by
      have := abs_nonneg (Phi (nu α p / X) - Phi (nu α p / N))
      nlinarith [hdiff]
    rw [hsq]
    calc 1 / nu α p * |Phi (nu α p / X) - Phi (nu α p / N)| ^ 2
        ≤ 1 / nu α p * 1 := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / nu α p := by ring

/-- At `X = cutX T = 10T²`: the diagonal of `B` is `≤ (2 + α⁻¹ + 20/α + 2log T)² = O_α((log T)²)`. -/
theorem ampB_sq_sum_le_logT {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) :
    ∑ p ∈ pairBox α (cutX T), (ampB α (cutX T) (cutN T) p) ^ 2
      ≤ (2 + α⁻¹ + 20 / α + 2 * Real.log T) ^ 2 := by
  refine le_trans (ampB_sq_sum_le (X := cutX T) (N := cutN T) hα) ?_
  have hpos2 : (0 : ℝ) < 2 * cutX T / α := by rw [cutX]; positivity
  have hKle : ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ) ≤ 2 * cutX T / α := Nat.floor_le (le_of_lt hpos2)
  have h0 : (0 : ℝ) ≤ α⁻¹ + 1 + Real.log ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) ≤ Real.log ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos ⌊2 * cutX T / α⌋₊ with h | h
      · rw [h]; simp
      · have h2 : (1 : ℝ) ≤ ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
        exact Real.log_nonneg h2
    have h3 : (0 : ℝ) < α⁻¹ := by positivity
    linarith
  have hlog_le : α⁻¹ + 1 + Real.log ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ)
      ≤ 2 + α⁻¹ + 20 / α + 2 * Real.log T := by
    rcases Nat.eq_zero_or_pos ⌊2 * cutX T / α⌋₊ with h | h
    · rw [h]; simp
      have h1 : (0 : ℝ) ≤ Real.log T := by have := log_ge_one hT; linarith
      have h2 : (0 : ℝ) < α⁻¹ := by positivity
      have h3 : (0 : ℝ) < 20 / α := by positivity
      linarith
    · have hp : (0 : ℝ) < ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
      have h1 : Real.log ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * cutX T / α) :=
        Real.log_le_log hp hKle
      have h2 : Real.log (2 * cutX T / α) = Real.log (20 / α) + 2 * Real.log T := by
        rw [cutX, show 2 * (10 * T ^ 2) / α = (20 / α) * T ^ 2 by field_simp; ring]
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have h3 : Real.log (20 / α) ≤ 20 / α - 1 := Real.log_le_sub_one_of_pos (by positivity)
      linarith
  have h2 : (0 : ℝ) ≤ 2 + α⁻¹ + 20 / α + 2 * Real.log T := by linarith
  calc (α⁻¹ + 1 + Real.log ((⌊2 * cutX T / α⌋₊ : ℕ) : ℝ)) ^ 2
      ≤ (2 + α⁻¹ + 20 / α + 2 * Real.log T) ^ 2 := pow_le_pow_left₀ h0 hlog_le 2


end D4


/-! ## 6. Axiom check -/

#print axioms D4.collarSideA_quant
#print axioms D4.collarSide_of_parts
#print axioms D4.A_win_bound
#print axioms D4.ampB_sq_sum_le_logT
#print axioms D4.pairBox_inv_nu_sum_le
#print axioms D4.A0_win_bound
