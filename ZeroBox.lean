import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

namespace D4

/-! ## P3, part 1: the zero-coordinate diagonal sum -/

/-- Pointwise: `ampW² ≤ 1/ν` (drop `Φ² ≤ 1`). -/
lemma ampW_sq_le_inv {α : ℝ} (hα : 0 < α) (X : ℝ) (p : ℕ × ℕ) :
    (ampW α X p) ^ 2 ≤ 1 / nu α p := by
  have hν : (0 : ℝ) < nu α p := nu_pos hα p
  have hr : 0 ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hν) _
  have hΦ := Phi_le_one (nu α p / X)
  have hΦ0 := Phi_nonneg (nu α p / X)
  have hsq := rpow_neg_half_mul_self hν
  have h2 : ((nu α p) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / nu α p := by
    rw [pow_two]; exact hsq
  unfold ampW
  calc ((nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / X)) ^ 2
      = ((nu α p) ^ (-(1 / 2 : ℝ))) ^ 2 * (Phi (nu α p / X)) ^ 2 := by ring
    _ ≤ ((nu α p) ^ (-(1 / 2 : ℝ))) ^ 2 * 1 ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (Phi (nu α p / X))]
    _ = 1 / nu α p := by rw [h2]; ring

/-- `log (2/α) ≤ 1/α` for `α > 0`: the slack `log 2 ≤ 1` absorbs `log (1/α) ≤ 1/α − 1`. -/
lemma log_two_div_le {α : ℝ} (hα : 0 < α) : Real.log (2 / α) ≤ α⁻¹ := by
  have hsplit : Real.log (2 / α) = Real.log 2 + Real.log α⁻¹ := by
    rw [show (2 / α : ℝ) = 2 * α⁻¹ by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have h3 : Real.log α⁻¹ ≤ α⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  linarith

/-- The zero-coordinate part of the diagonal, exactly as targeted. -/
theorem zeroBox_ampW_sq_le {α Y : ℝ} (hα : 0 < α) (hY : 1 ≤ Y) :
    ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2
      ≤ 2 * ((1 / α) * (1 / α + 1 + Real.log Y)) + 2 / α ^ 2 := by
  have hY0 : (0 : ℝ) < Y := lt_of_lt_of_le zero_lt_one hY
  have hy : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  -- Step 1: replace `ampW²` by `1/ν` on the zero box
  have step1 : ∑ p ∈ zeroBox α Y, (ampW α Y p) ^ 2
      ≤ ∑ p ∈ pairBox α Y, (if ¬ (1 ≤ p.1 ∧ 1 ≤ p.2) then 1 / nu α p else 0) := by
    rw [zeroBox, Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hc : ¬ (1 ≤ p.1 ∧ 1 ≤ p.2)
    · rw [if_pos hc, if_pos hc]
      exact ampW_sq_le_inv hα Y p
    · rw [if_neg hc, if_neg hc]
  -- Step 2: the two-strip bound
  have step2 := boundary_sum_le' hα (Y := Y)
  -- Step 3: the harmonic bound
  have step3 : ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹
      ≤ α⁻¹ + 1 + Real.log ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) :=
    sum_range_add_inv_le (α := α) hα ⌊2 * Y / α⌋₊
  -- Step 4: `log ⌊2Y/α⌋₊ ≤ log Y + 1/α`
  have hlogfloor : Real.log ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ Real.log Y + α⁻¹ := by
    rcases Nat.eq_zero_or_pos ⌊2 * Y / α⌋₊ with h0 | h1
    · rw [h0]; simp; linarith
    · have hposM : (0 : ℝ) < ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have h2Y : (0 : ℝ) ≤ 2 * Y / α := by positivity
      have hfl : ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ 2 * Y / α := Nat.floor_le h2Y
      have hpos2 : (0 : ℝ) < 2 / α := by positivity
      calc Real.log ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Y / α) :=
            Real.log_le_log hposM hfl
        _ = Real.log Y + Real.log (2 / α) := by
            rw [show (2 * Y / α : ℝ) = Y * (2 / α) by field_simp,
              Real.log_mul (ne_of_gt hY0) (ne_of_gt hpos2)]
        _ ≤ Real.log Y + α⁻¹ := by linarith [log_two_div_le hα]
  -- Step 5: assemble
  have hS : ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹
      ≤ α⁻¹ + 1 + Real.log Y + α⁻¹ := by linarith
  have hinv1 : (1 : ℝ) / α = α⁻¹ := by ring
  have hgoal : 2 * (α⁻¹ * (α⁻¹ + 1 + Real.log Y + α⁻¹))
      = 2 * ((1 / α) * (1 / α + 1 + Real.log Y)) + 2 / α ^ 2 := by
    rw [hinv1]; field_simp; try ring
  have hmono : 2 * (α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹)
      ≤ 2 * (α⁻¹ * (α⁻¹ + 1 + Real.log Y + α⁻¹)) := by
    have h : α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹
        ≤ α⁻¹ * (α⁻¹ + 1 + Real.log Y + α⁻¹) :=
      mul_le_mul_of_nonneg_left hS (le_of_lt hinv)
    linarith
  linarith [step1, step2, hmono, hgoal]


/-! ## P3, part 2: the mean square of the zero-coordinate part -/


/-- `nu (m,0) = nu (0,m)`. -/
lemma nu_zero_symm (α : ℝ) (m : ℕ) : nu α (m, 0) = nu α (0, m) := by
  simp only [nu, nstar, Nat.cast_zero, zero_add]; ring

/-- `A0` reindexed over `m : ℕ`: each `m ≥ 1` occurs twice (`(0,m)` and `(m,0)`), `m = 0` once. -/
theorem A0_eq_range {α T t : ℝ} :
    A0 α T t = ∑ m ∈ Finset.range (⌊2 * cutN T / α⌋₊ + 1),
      ((if m = 0 then (1 : ℂ) else 2) * (ampC α (cutN T) (0, m) *
        Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ)))) := by
  set X := cutN T with hX
  set M := ⌊2 * X / α⌋₊ with hM
  have hA0 : A0 α T t = ∑ p ∈ zeroBox α X,
      (ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ))) := rfl
  have hZ : zeroBox α X =
      (({0} : Finset ℕ) ×ˢ Finset.range (M + 1))
        ∪ (Finset.range (M + 1) ×ˢ ({0} : Finset ℕ)) := by
    ext p
    simp only [zeroBox, pairBox, hM, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · refine Or.inr ⟨h1, ?_⟩
        rcases Nat.eq_zero_or_pos p.2 with h' | h'
        · exact h'
        · exact absurd ⟨h, h'⟩ h3
    · rintro (⟨h, h2⟩ | ⟨h1, h⟩)
      · exact ⟨⟨by omega, h2⟩, by omega⟩
      · exact ⟨⟨h1, by omega⟩, by omega⟩
  have hI : (({0} : Finset ℕ) ×ˢ Finset.range (M + 1))
      ∩ (Finset.range (M + 1) ×ˢ ({0} : Finset ℕ)) = {(0, 0)} := by
    ext p
    obtain ⟨a, b⟩ := p
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨h1, h4⟩
    · rintro ⟨h1, h4⟩
      subst h1; subst h4
      exact ⟨⟨rfl, Nat.succ_pos _⟩, ⟨Nat.succ_pos _, rfl⟩⟩
  have hA : ∑ p ∈ ({0} : Finset ℕ) ×ˢ Finset.range (M + 1),
      (ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)))
      = ∑ m ∈ Finset.range (M + 1),
        (ampC α X (0, m) * Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))) := by
    rw [Finset.sum_product, Finset.sum_singleton]
  have hB : ∑ p ∈ Finset.range (M + 1) ×ˢ ({0} : Finset ℕ),
      (ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)))
      = ∑ m ∈ Finset.range (M + 1),
        (ampC α X (m, 0) * Complex.exp (Complex.I * ((lam α (m, 0) : ℝ) : ℂ) * (t : ℂ))) := by
    rw [Finset.sum_product]
    simp
  have hsym : ∀ m, (ampC α X (m, 0) * Complex.exp (Complex.I * ((lam α (m, 0) : ℝ) : ℂ) * (t : ℂ)))
      = (ampC α X (0, m) * Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))) := by
    intro m
    simp only [ampC, lam, nu_zero_symm]
  have hmain : A0 α T t = 2 * (∑ m ∈ Finset.range (M + 1),
      (ampC α X (0, m) * Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))))
      - (ampC α X (0, 0) * Complex.exp (Complex.I * ((lam α (0, 0) : ℝ) : ℂ) * (t : ℂ))) := by
    rw [hA0, hZ]
    rw [show ∑ p ∈ (({0} : Finset ℕ) ×ˢ Finset.range (M + 1))
          ∪ (Finset.range (M + 1) ×ˢ ({0} : Finset ℕ)),
          (ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)))
        = ∑ p ∈ (({0} : Finset ℕ) ×ˢ Finset.range (M + 1)),
            (ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)))
          + ∑ p ∈ (Finset.range (M + 1) ×ˢ ({0} : Finset ℕ)),
            (ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)))
          - ∑ p ∈ ((({0} : Finset ℕ) ×ˢ Finset.range (M + 1))
              ∩ (Finset.range (M + 1) ×ˢ ({0} : Finset ℕ))),
            (ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ))) from by
      rw [eq_sub_iff_add_eq]
      exact Finset.sum_union_inter]
    rw [hI, Finset.sum_singleton, hA, hB,
      Finset.sum_congr rfl (fun m (_ : m ∈ Finset.range (M+1)) => hsym m)]
    ring
  rw [hmain]
  have hpt : ∀ m : ℕ, ((if m = 0 then (1 : ℂ) else 2) * (ampC α X (0, m) *
      Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))))
      = 2 * (ampC α X (0, m) * Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ)))
        - (if m = 0 then (ampC α X (0, m) *
            Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))) else 0) := by
    intro m
    by_cases h : m = 0
    · simp only [if_pos h]; ring
    · simp only [if_neg h]; ring
  rw [Finset.sum_congr rfl (fun m (_ : m ∈ Finset.range (⌊2 * X / α⌋₊ + 1)) => hpt m),
    Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' (Finset.range (⌊2 * X / α⌋₊ + 1)) 0
      (fun m => ampC α X (0, m) * Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))),
    hM, hX]
  simp



/-! ## Auxiliary estimates for the mean square of `A0` -/

/-- `(α²)^{-1/2} = 1/α`. -/
lemma rpow_neg_half_sq {α : ℝ} (hα : 0 < α) : (α * α) ^ (-(1 / 2 : ℝ)) = 1 / α := by
  rw [show (α * α : ℝ) = α ^ 2 by ring, ← Real.rpow_natCast α 2,
    ← Real.rpow_mul (le_of_lt hα)]
  norm_num
  rw [Real.rpow_neg_one]

/-- Each zero-coordinate amplitude is at most `1/α`. -/
lemma ampW_zero_le {α X : ℝ} (hα : 0 < α) (m : ℕ) : ampW α X (0, m) ≤ 1 / α := by
  have hν : (0 : ℝ) < nu α (0, m) := nu_pos hα _
  have hle : α * α ≤ nu α (0, m) := by
    rw [nu_zero_left]
    have hm : α ≤ (m : ℝ) + α := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    nlinarith [hα]
  have h1 : (nu α (0, m)) ^ (-(1 / 2 : ℝ)) ≤ (α * α) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  rw [rpow_neg_half_sq hα] at h1
  calc ampW α X (0, m)
      ≤ (nu α (0, m)) ^ (-(1 / 2 : ℝ)) := ampW_le_rpow hα X (0, m)
    _ ≤ 1 / α := h1


/-- Norm of the exponential factor. -/
lemma norm_exp_lam (α : ℝ) (p : ℕ × ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- Continuity of `A0` in `t` (it is a finite exponential sum). -/
lemma zb_continuous_A0 (α T : ℝ) : Continuous fun t => A0 α T t := by
  have hfun : (fun t => A0 α T t) = fun t : ℝ =>
      ∑ m ∈ Finset.range (⌊2 * cutN T / α⌋₊ + 1),
        ((if m = 0 then (1 : ℂ) else 2) * (ampC α (cutN T) (0, m) *
          Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ)))) := by
    funext t; exact A0_eq_range
  rw [hfun]
  exact continuous_finset_sum _ fun m _ =>
    continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop)))

/-- Sup bound for `A0`. -/
lemma A0_norm_le {α T t : ℝ} (hα : 0 < α) :
    ‖A0 α T t‖ ≤ 2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α := by
  set X := cutN T with hX
  set M := ⌊2 * X / α⌋₊ with hM
  have hsq : ∀ m : ℕ, ‖(if m = 0 then (1 : ℂ) else 2)‖ = (if m = 0 then (1 : ℝ) else 2) := by
    intro m
    by_cases h : m = 0 <;> simp [h]
  have hstep : ∀ m : ℕ,
      ‖(if m = 0 then (1 : ℂ) else 2) * (ampC α X (0, m) *
        Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ)))‖
      = (if m = 0 then (1 : ℝ) else 2) * ampW α X (0, m) := by
    intro m
    rw [norm_mul, norm_mul, hsq m, norm_exp_lam, mul_one,
      norm_ampC (α := α) X (0, m) (nu_pos hα (0, m))]
  rw [A0_eq_range, ← hX]
  calc ‖∑ m ∈ Finset.range (M + 1), ((if m = 0 then (1 : ℂ) else 2) * (ampC α X (0, m) *
        Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ))))‖
      ≤ ∑ m ∈ Finset.range (M + 1), ‖(if m = 0 then (1 : ℂ) else 2) * (ampC α X (0, m) *
        Complex.exp (Complex.I * ((lam α (0, m) : ℝ) : ℂ) * (t : ℂ)))‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (M + 1), (if m = 0 then (1 : ℝ) else 2) * ampW α X (0, m) :=
        Finset.sum_congr rfl fun m _ => hstep m
    _ ≤ ∑ m ∈ Finset.range (M + 1), 2 * (1 / α) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h1 : (if m = 0 then (1 : ℝ) else 2) ≤ 2 := by
          by_cases h : m = 0 <;> simp [h]
        have h2 := ampW_zero_le hα (X := X) m
        have h3 : 0 ≤ ampW α X (0, m) := ampW_nonneg hα X (0, m)
        have h4 : 0 < (1 : ℝ) / α := by positivity
        nlinarith
    _ = 2 * ((M : ℝ) + 1) / α := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
    _ = 2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α := by rw [hM, hX]

/-- The mean square of `A0` is bounded by the sup bound. -/
lemma A0_integral_le {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2
      ≤ T * (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α) ^ 2 := by
  set c := 2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α with hc
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) < α := hα
    rw [hc]; positivity
  have hi1 : IntervalIntegrable (fun t => ‖A0 α T t‖ ^ 2) volume T (2 * T) :=
    ((zb_continuous_A0 α T).norm.pow 2).intervalIntegrable T (2*T)
  have hi2 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume T (2 * T) :=
    intervalIntegral.intervalIntegrable_const
  have hmono : ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 ≤ ∫ t in T..(2 * T), c ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) hi1 hi2 ?_
    intro x _
    have h1 := A0_norm_le (α := α) (T := T) (t := x) hα
    have h2 : (0 : ℝ) ≤ ‖A0 α T x‖ := norm_nonneg _
    rw [hc]
    nlinarith
  calc ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 ≤ ∫ t in T..(2 * T), c ^ 2 := hmono
    _ = T * c ^ 2 := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
    _ = T * (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α) ^ 2 := by rw [hc]



/-! ## Basic facts about `delta` and `cutN` -/

lemma log_ge_one {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact le_of_lt Real.exp_one_lt_three
  have h : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  linarith

lemma zb_delta_le_one {T : ℝ} (hT : 3 ≤ T) : delta T ≤ 1 := by
  unfold delta
  exact Real.rpow_le_one_of_one_le_of_nonpos (log_ge_one hT) (by norm_num)

lemma cutN_le_self {T : ℝ} (hT : 3 ≤ T) : cutN T ≤ T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hδ := zb_delta_le_one hT
  rw [cutN]
  nlinarith

lemma zb_cutN_pos {T : ℝ} (hT : 3 ≤ T) : 0 < cutN T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hδ0 : 0 < delta T := by
    unfold delta
    exact Real.rpow_pos_of_pos (by have := log_ge_one hT; linarith) _
  rw [cutN]; positivity

lemma delta_half {α T : ℝ} (hα : 0 < α) (hT : (2 / α) ^ 4 < Real.log T) :
    delta T < α / 2 := by
  have hL : 0 < Real.log T := by
    have h2 : (0 : ℝ) < (2 / α) ^ 4 := by positivity
    linarith
  have hlt : ((2 / α) ^ 4 : ℝ) ^ (1 / 4 : ℝ) < (Real.log T) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hT (by norm_num)
  have hval : ((2 / α) ^ 4 : ℝ) ^ (1 / 4 : ℝ) = 2 / α := by
    rw [← Real.rpow_natCast (2 / α) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hval] at hlt
  have hδ : delta T = ((Real.log T) ^ (1 / 4 : ℝ))⁻¹ := by
    unfold delta
    rw [Real.rpow_neg (le_of_lt hL), one_div]
  rw [hδ]
  rw [show α / 2 = (2 / α)⁻¹ by field_simp, ← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) hlt

/-! ## The diagonal over the reindexed zero part -/

lemma norm_if_mul_ampC {α X : ℝ} (hα : 0 < α) (m : ℕ) :
    ‖(if m = 0 then (1 : ℂ) else 2) * ampC α X (0, m)‖
      = (if m = 0 then (1 : ℝ) else 2) * ampW α X (0, m) := by
  have hsq : ‖(if m = 0 then (1 : ℂ) else 2)‖ = (if m = 0 then (1 : ℝ) else 2) := by
    by_cases h : m = 0 <;> simp [h]
  rw [norm_mul, hsq, norm_ampC (α := α) X (0, m) (nu_pos hα (0, m))]


/-- The diagonal of the reindexed zero part. -/
lemma A0_diag_le {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) :
    ∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
      ‖(if (i : ℕ) = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, (i : ℕ))‖ ^ 2
      ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T) := by
  have hlogT : 1 ≤ Real.log T := log_ge_one hT
  have hMlog : Real.log ((⌊2 * cutN T / α⌋₊ : ℝ)) ≤ Real.log T + α⁻¹ := by
    rcases Nat.eq_zero_or_pos ⌊2 * cutN T / α⌋₊ with h0 | h1
    · rw [h0]; simp
      have h1' : (0 : ℝ) ≤ Real.log T := le_trans zero_le_one hlogT
      have hαinv : (0 : ℝ) < α⁻¹ := inv_pos.mpr hα
      linarith
    · have hposM : (0 : ℝ) < ((⌊2 * cutN T / α⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have hfl : ((⌊2 * cutN T / α⌋₊ : ℕ) : ℝ) ≤ 2 * cutN T / α :=
        Nat.floor_le (by have hc := zb_cutN_pos hT; positivity)
      have hXT : 2 * cutN T ≤ 2 * T := by linarith [cutN_le_self hT]
      have hle : ((⌊2 * cutN T / α⌋₊ : ℕ) : ℝ) ≤ 2 * T / α := by
        calc ((⌊2 * cutN T / α⌋₊ : ℕ) : ℝ) ≤ 2 * cutN T / α := hfl
          _ ≤ 2 * T / α := by
              rw [div_le_div_iff_of_pos_right hα]; linarith
      have hlogle : Real.log ((⌊2 * cutN T / α⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * T / α) :=
        Real.log_le_log hposM hle
      have hsplit : Real.log (2 * T / α) = Real.log T + Real.log (2 / α) := by
        rw [show 2 * T / α = T * (2 / α) by field_simp,
          Real.log_mul (ne_of_gt (by linarith : (0:ℝ) < T)) (by positivity)]
      have h2 : Real.log (2 / α) ≤ α⁻¹ := log_two_div_le hα
      linarith
  have hpt : ∀ m ∈ Finset.range (⌊2 * cutN T / α⌋₊ + 1),
      ‖(if m = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, m)‖ ^ 2
        ≤ (4 * α⁻¹) * ((m : ℝ) + α)⁻¹ := by
    intro m _
    rw [norm_if_mul_ampC hα m]
    have hb : (if m = 0 then (1 : ℝ) else 2) ≤ 2 := by
      by_cases h : m = 0 <;> simp [h]
    have hb0 : (0 : ℝ) ≤ (if m = 0 then (1 : ℝ) else 2) := by
      by_cases h : m = 0 <;> simp [h]
    have ha : 0 ≤ ampW α (cutN T) (0, m) := ampW_nonneg hα (cutN T) (0, m)
    have h3 : (ampW α (cutN T) (0, m)) ^ 2 ≤ 1 / nu α (0, m) :=
      ampW_sq_le_inv hα (cutN T) (0, m)
    have h4 : nu α (0, m) = α * ((m : ℝ) + α) := nu_zero_left α m
    have h5 : ((if m = 0 then (1 : ℝ) else 2) * ampW α (cutN T) (0, m)) ^ 2
        ≤ 4 * (1 / nu α (0, m)) := by
      rw [mul_pow]
      have hb2 : (if m = 0 then (1 : ℝ) else 2) ^ 2 ≤ 4 := by nlinarith [hb, hb0]
      calc (if m = 0 then (1 : ℝ) else 2) ^ 2 * ampW α (cutN T) (0, m) ^ 2
          ≤ 4 * ampW α (cutN T) (0, m) ^ 2 :=
            mul_le_mul_of_nonneg_right hb2 (by positivity)
        _ ≤ 4 * (1 / nu α (0, m)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    have h6 : (4 : ℝ) * (1 / nu α (0, m)) = (4 * α⁻¹) * ((m : ℝ) + α)⁻¹ := by
      rw [h4]; field_simp
    linarith [h5, h6]
  have hrange : ∑ m ∈ Finset.range (⌊2 * cutN T / α⌋₊ + 1),
      ‖(if m = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, m)‖ ^ 2
      ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T) := by
    calc ∑ m ∈ Finset.range (⌊2 * cutN T / α⌋₊ + 1),
          ‖(if m = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, m)‖ ^ 2
        ≤ ∑ m ∈ Finset.range (⌊2 * cutN T / α⌋₊ + 1), (4 * α⁻¹) * ((m : ℝ) + α)⁻¹ :=
          Finset.sum_le_sum hpt
      _ = (4 * α⁻¹) * ∑ m ∈ Finset.range (⌊2 * cutN T / α⌋₊ + 1), ((m : ℝ) + α)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ (4 * α⁻¹) * (α⁻¹ + 1 + Real.log ((⌊2 * cutN T / α⌋₊ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_range_add_inv_le hα ⌊2 * cutN T / α⌋₊) (by positivity)
      _ ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hMlog]
  have hcoe := Finset.sum_coe_sort (Finset.range (⌊2 * cutN T / α⌋₊ + 1))
    (fun m : ℕ => ‖(if m = 0 then (1 : ℂ) else 2) * ampC α (cutN T) (0, m)‖ ^ 2)
  rw [hcoe]
  exact hrange

/-- **The near-collision sum of `A0` is empty** when `delta T < α/2`: distinct `m` give
`nu`-values at least `α` apart, while logarithmic closeness `1/T` forces them within
`2·cutN T/T = 2 δ_T`. -/
lemma A0_near_eq_zero {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hδ : delta T < α / 2) :
    ∀ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
      ∀ j ∈ (Finset.univ : Finset ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1))).filter
        (fun j => j ≠ i ∧ |lam α (0, (i : ℕ)) - lam α (0, (j : ℕ))| ≤ 1 / T),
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
  have hlog : |Real.log (nu α (0, (i : ℕ))) - Real.log (nu α (0, (j : ℕ)))| ≤ 1 / T := by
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
      have hXT : 2 * cutN T * (1 / T) = 2 * delta T := by
        rw [cutN]; field_simp; try ring
      rw [hXT] at hsub
      have h3 : 2 * delta T < α := by linarith
      linarith [hapart]


/-- Lemma 3 applied to the reindexed zero part, in the regime `delta T < α/2`. -/
lemma A0_ms_sharp {α : ℝ} (hα : 0 < α) (h3 : Lemma3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → delta T < α / 2 →
      (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 ≤ C * (1 + Real.log T) := by
  obtain ⟨K, hKpos, hK⟩ := h3
  have hαinv : (0 : ℝ) < α⁻¹ := inv_pos.mpr hα
  refine ⟨(1 + K) * (4 * α⁻¹) * (2 * α⁻¹ + 1), by positivity, ?_⟩
  intro T hT hδ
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
  have hint : (1 / T) * ∫ t in (1 * T)..(2 * T),
      ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
      = (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 := by
    rw [one_mul]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by rw [hA0eq t]
  have hkey := hK 1 2 1 (by norm_num) (by norm_num) (by norm_num) T hT0
    ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)) lamr ampr
  rw [← hint]
  have hD : ∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2
      ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T) := A0_diag_le hα hT
  have hNEAR : (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
      ∑ j ∈ (Finset.univ : Finset ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1))).filter
        (fun j => j ≠ i ∧ |lamr i - lamr j| ≤ 1 / T), ‖ampr i‖ * ‖ampr j‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    exact A0_near_eq_zero hα hT hδ i j (by simpa [hlam] using hj)
  have hfcont : Continuous fun t : ℝ =>
      ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    have heq : (fun t : ℝ => ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
        = fun t => ‖A0 α T t‖ ^ 2 := by
      funext t; rw [hA0eq t]
    rw [heq]
    exact (zb_continuous_A0 α T).norm.pow 2
  have hIntSub : (1 / T) * ∫ t in (1 * T)..(2 * T),
        (‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
          ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
          - (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2))
      = ((1 / T) * ∫ t in (1 * T)..(2 * T),
          ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
            ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
        - (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by
    rw [intervalIntegral.integral_sub (hfcont.intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_const), intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hTne : T ≠ 0 := ne_of_gt hT0
    field_simp
    ring
  have hX : (1 / T) * ∫ t in (1 * T)..(2 * T),
      ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
        ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
      ≤ ∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2
        + K * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by
    have h2 := (abs_le.1 hkey).2
    rw [hNEAR, mul_zero, add_zero] at h2
    -- h2 : (1/T)*∫f - (2-1)*D ≤ K*(1⁻¹*D)
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have hR : K * (1⁻¹ * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2))
        = K * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by
      rw [inv_one, one_mul]
    rw [hR] at h2
    have hL : (1 / T) * ∫ t in (1 * T)..(2 * T),
        (‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
          ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
          - (2 - 1) * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2))
        = ((1 / T) * ∫ t in (1 * T)..(2 * T),
          ‖∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)),
            ampr i * Complex.exp (Complex.I * ((lamr i : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
          - (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by
      rw [h21, one_mul]
      exact hIntSub
    rw [h21] at h2
    linarith [h2]
  have hlog0 : 0 ≤ Real.log T := by linarith [log_ge_one hT]
  have hD' : (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)
      ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1) * (1 + Real.log T) := by
    have h1 : (0 : ℝ) ≤ 4 * α⁻¹ := by positivity
    have h2 : (1 : ℝ) ≤ 2 * α⁻¹ + 1 := by linarith
    have h3 : Real.log T ≤ (2 * α⁻¹ + 1) * Real.log T := by nlinarith [h2, hlog0]
    have h4 : (4 * α⁻¹) * Real.log T ≤ (4 * α⁻¹) * ((2 * α⁻¹ + 1) * Real.log T) :=
      mul_le_mul_of_nonneg_left h3 h1
    nlinarith [h4]
  have hDK : (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2)
        + K * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2)
      = (1 + K) * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2) := by ring
  rw [hDK] at hX
  refine le_trans hX ?_
  calc (1 + K) * (∑ i : ↥(Finset.range (⌊2 * cutN T / α⌋₊ + 1)), ‖ampr i‖ ^ 2)
      ≤ (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)) := by
        apply mul_le_mul_of_nonneg_left hD
        linarith
    _ ≤ (1 + K) * ((4 * α⁻¹) * (2 * α⁻¹ + 1) * (1 + Real.log T)) := by
        apply mul_le_mul_of_nonneg_left
        · calc (4 * α⁻¹) * (2 * α⁻¹ + 1 + Real.log T)
              ≤ (4 * α⁻¹) * (2 * α⁻¹ + 1) * (1 + Real.log T) := hD'
            _ = (4 * α⁻¹) * (2 * α⁻¹ + 1) * (1 + Real.log T) := rfl
        · linarith
    _ = (1 + K) * (4 * α⁻¹) * (2 * α⁻¹ + 1) * (1 + Real.log T) := by ring


/-- **P3, main statement**: the mean square of the zero-coordinate part of `A` is `O_α(log T)`. -/
theorem A0_mean_square {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (h3 : Lemma3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T →
      (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 ≤ C * Real.log T := by
  obtain ⟨C1, hC1pos, hC1⟩ := A0_ms_sharp hα h3
  set T₀ := Real.exp ((2 / α) ^ 4) + 3 with hT₀def
  have hexp : (0 : ℝ) < Real.exp ((2 / α) ^ 4) := Real.exp_pos _
  have hT₀3 : 3 ≤ T₀ := by rw [hT₀def]; linarith
  have hlogT₀ : (2 / α) ^ 4 < Real.log T₀ := by
    rw [hT₀def]
    have h1 : Real.exp ((2 / α) ^ 4) < Real.exp ((2 / α) ^ 4) + 3 := by linarith
    have h2 : Real.log (Real.exp ((2 / α) ^ 4)) = (2 / α) ^ 4 := Real.log_exp _
    have h3 := Real.log_lt_log hexp h1
    rw [h2] at h3
    exact h3
  have hApos : 0 < 2 * ((2 * T₀ / α) + 1) / α := by positivity
  refine ⟨(2 * ((2 * T₀ / α) + 1) / α) ^ 2 + 2 * C1, by positivity, ?_⟩
  intro T hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog1 : 1 ≤ Real.log T := log_ge_one hT
  have hlog0 : 0 ≤ Real.log T := by linarith
  rcases le_or_gt T T₀ with hle | hgt
  · -- small `T`: the sup bound
    have hc := A0_integral_le hα (le_of_lt hT0)
    have hbound : (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2
        ≤ (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α) ^ 2 := by
      have h1 : (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2
          ≤ (1 / T) * (T * (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α) ^ 2) := by
        apply mul_le_mul_of_nonneg_left hc (by positivity)
      have h2 : (1 / T) * (T * (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α) ^ 2)
          = (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α) ^ 2 := by
        field_simp
      linarith [h1, h2]
    have hMle : (⌊2 * cutN T / α⌋₊ : ℝ) ≤ 2 * T₀ / α := by
      have h1 : (⌊2 * cutN T / α⌋₊ : ℝ) ≤ 2 * cutN T / α :=
        Nat.floor_le (by have hc := zb_cutN_pos hT; positivity)
      have h2 : cutN T ≤ T₀ := le_trans (cutN_le_self hT) hle
      have h3 : 2 * cutN T / α ≤ 2 * T₀ / α := by
        rw [div_le_div_iff_of_pos_right hα]; linarith
      linarith
    have hcrad : (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α)
        ≤ 2 * ((2 * T₀ / α) + 1) / α := by
      rw [div_le_div_iff_of_pos_right hα]
      linarith
    have hcle : (2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α) ^ 2
        ≤ (2 * ((2 * T₀ / α) + 1) / α) ^ 2 := by
      have h0 : (0 : ℝ) ≤ 2 * ((⌊2 * cutN T / α⌋₊ : ℝ) + 1) / α := by positivity
      nlinarith [hcrad, h0, hApos]
    have hmain : (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2
        ≤ ((2 * ((2 * T₀ / α) + 1) / α) ^ 2 + 2 * C1) * Real.log T := by
      have h1 : (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2
          ≤ (2 * ((2 * T₀ / α) + 1) / α) ^ 2 := le_trans hbound hcle
      have h2 : (2 * ((2 * T₀ / α) + 1) / α) ^ 2
          ≤ ((2 * ((2 * T₀ / α) + 1) / α) ^ 2 + 2 * C1) * Real.log T := by
        have h3 : (0 : ℝ) ≤ 2 * C1 := by linarith
        nlinarith [h1, hlog1, sq_nonneg (2 * ((2 * T₀ / α) + 1) / α)]
      linarith [h1, h2]
    exact hmain
  · -- large `T`: Lemma 3
    have hδ : delta T < α / 2 := by
      apply delta_half hα
      have : Real.log T₀ ≤ Real.log T := Real.log_le_log (by linarith) (le_of_lt hgt)
      linarith
    have h1 : (1 / T) * ∫ t in T..(2 * T), ‖A0 α T t‖ ^ 2 ≤ C1 * (1 + Real.log T) :=
      hC1 T (le_trans hT₀3 (le_of_lt hgt)) hδ
    have h2 : C1 * (1 + Real.log T) ≤ (2 * C1) * Real.log T := by nlinarith [hC1pos, hlog1]
    have h3 : (2 * C1) * Real.log T
        ≤ ((2 * ((2 * T₀ / α) + 1) / α) ^ 2 + 2 * C1) * Real.log T := by
      nlinarith [hlog0, sq_nonneg (2 * ((2 * T₀ / α) + 1) / α)]
    linarith [h1, h2, h3]

end D4
