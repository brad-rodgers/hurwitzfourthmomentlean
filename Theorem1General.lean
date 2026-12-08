import M0

/-!
# Theorem 1 for every positive `α` (the general-`α` reduction)

`theorem1_statement` (in `M0.lean`, copied from `Statement.lean`) is stated with Mathlib's
`hurwitzZeta (α : UnitAddCircle)`.  That function is 1-periodic in `α`, so it equals the paper's
`ζ(s,α) = ∑_{n≥0} (n+α)^{-s}` only for `α ∈ (0,1)`, which is why that statement assumes `0 < α < 1`.

The paper's theorem is for every (positive) irrational `α`.  We state it here without defining a new
zeta function.  `theorem1_general_statement` takes **any** `Z : ℂ → ℂ` that is holomorphic on
`ℂ ∖ {1}` and equals `∑_{n≥0} (n+α)^{-s}` for `Re s > 1`.  By the identity theorem there is exactly
one such `Z`, the analytic continuation of the series.  `exists_paperZeta` shows one exists, so the
hypotheses are not vacuous.

`theorem1_general_of_restricted : theorem1_statement → theorem1_general_statement` is the paper's
last paragraph ([HRS] p. 12).  With `β = {α}` and `k = ⌊α⌋`, the identity theorem gives
`Z(s) = ζ(s,β) − ∑_{m<k} (m+β)^{-s}` off `s = 1`.  The finite sum is bounded on the critical line,
and `fourth_moment_transfer` shows that a bounded perturbation does not change
`(1/T)∫_T^{2T} |·|⁴ ∼ 2(log T)²`.  Instead of Hölder it uses `y³ ≤ λy⁴ + λ^{-3}` with
`λ = (log T)^{-1/2}`.
-/

open MeasureTheory intervalIntegral HurwitzZeta Filter Topology Complex

noncomputable section

namespace D4

/-- **Theorem 1 of Heap–Rodgers–Sahay, for every positive `α`.**  Here `Z` is any function that is
holomorphic on `ℂ ∖ {1}` and equals `∑_{n≥0} (n+α)^{-s}` for `Re s > 1`, that is, the paper's
`ζ(s,α)`.  Such a `Z` exists (`exists_paperZeta`) and is unique (identity theorem). -/
def theorem1_general_statement : Prop :=
  ∀ (α mu : ℝ) (Z : ℂ → ℂ), 0 < α → 2 ≤ mu → IrrExp α mu →
    DifferentiableOn ℂ Z {s | s ≠ 1} →
    (∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => ((n : ℂ) + α) ^ (-s)) (Z s)) →
    Tendsto
      (fun T : ℝ => ((1 / T) * ∫ t in T..(2 * T), ‖Z (1 / 2 + t * Complex.I)‖ ^ 4)
        / (2 * (Real.log T) ^ 2))
      atTop (nhds 1)

/-! ## 1. The paper's `ζ(s,α)` through Mathlib's `hurwitzZeta` -/

/-- `ζ(s,{α}) − ∑_{m<⌊α⌋} (m+{α})^{-s}`. -/
def paperZeta (α : ℝ) (s : ℂ) : ℂ :=
  hurwitzZeta (Int.fract α : ℝ) s
    - ∑ m ∈ Finset.range ⌊α⌋₊, ((m : ℂ) + (Int.fract α : ℝ)) ^ (-s)

lemma floor_add_fract_nat {α : ℝ} (hα : 0 ≤ α) : (⌊α⌋₊ : ℝ) + Int.fract α = α := by
  have h := Int.floor_add_fract α
  have hk : ((⌊α⌋₊ : ℤ) : ℝ) = (⌊α⌋ : ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor hα
  push_cast at hk
  rw [hk]; exact h

lemma hasSum_paperZeta {α : ℝ} (hα : 0 ≤ α) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) + α) ^ (-s)) (paperZeta α s) := by
  set β := Int.fract α with hβ
  set k := ⌊α⌋₊ with hk
  have h := hasSum_hurwitzZeta_of_one_lt_re (a := β) ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩ hs
  have h' : HasSum (fun n : ℕ => ((n : ℂ) + β) ^ (-s)) (hurwitzZeta β s) := by
    refine h.congr_fun fun n => ?_
    rw [cpow_neg, one_div]
  have h2 := (hasSum_nat_add_iff' k).2 h'
  refine h2.congr_fun fun n => ?_
  congr 1
  have := floor_add_fract_nat hα
  rw [← hβ, ← hk] at this
  push_cast
  rw [← this]; push_cast; ring

lemma differentiableOn_paperZeta {α : ℝ} (hβ : 0 < Int.fract α) :
    DifferentiableOn ℂ (paperZeta α) {s | s ≠ 1} := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold paperZeta
  refine (differentiableAt_hurwitzZeta _ hs).sub ?_
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl ?_)
  have : (0 : ℝ) < m + Int.fract α := by positivity
  exact_mod_cast this.ne'

/-- The hypotheses of `theorem1_general_statement` are satisfiable. -/
theorem exists_paperZeta {α : ℝ} (hα : 0 < α) (hirr : Irrational α) :
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s | s ≠ 1} ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => ((n : ℂ) + α) ^ (-s)) (Z s) := by
  have hβ : 0 < Int.fract α := by
    rcases (Int.fract_nonneg α).lt_or_eq with h | h
    · exact h
    · exfalso
      have hmem : α ∈ Set.range (Int.cast : ℤ → ℝ) := Int.fract_eq_zero_iff.1 h.symm
      obtain ⟨k, hk⟩ := hmem
      exact hirr ⟨k, by rw [← hk]; push_cast; rfl⟩
  exact ⟨paperZeta α, differentiableOn_paperZeta hβ, fun s hs => hasSum_paperZeta hα.le hs⟩

lemma isPreconnected_ne_one : IsPreconnected {s : ℂ | s ≠ 1} :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) (1 : ℂ)).isPreconnected

lemma isOpen_ne_one : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne

/-- **Uniqueness**: any `Z` as in `theorem1_general_statement` is `paperZeta α` off `s = 1`. -/
theorem eq_paperZeta {α : ℝ} (hα : 0 < α) (hβ : 0 < Int.fract α) {Z : ℂ → ℂ}
    (hZd : DifferentiableOn ℂ Z {s | s ≠ 1})
    (hZs : ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => ((n : ℂ) + α) ^ (-s)) (Z s))
    {s : ℂ} (hs : s ≠ 1) : Z s = paperZeta α s := by
  have hA := hZd.analyticOnNhd isOpen_ne_one
  have hB := (differentiableOn_paperZeta hβ).analyticOnNhd isOpen_ne_one
  have hev : Z =ᶠ[𝓝 (2 : ℂ)] paperZeta α := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    exact (hZs w hw).unique (hasSum_paperZeta hα.le hw)
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_ne_one
    (show (2 : ℂ) ≠ 1 by norm_num) hev hs

/-! ## 2. A bounded perturbation does not change the fourth moment -/

/-- The normalized fourth moment `((1/T)∫_T^{2T} ‖F‖⁴) / (2 (log T)²)`. -/
def R4 (F : ℝ → ℂ) (T : ℝ) : ℝ :=
  ((1 / T) * ∫ t in T..(2 * T), ‖F t‖ ^ 4) / (2 * (Real.log T) ^ 2)

lemma pow4_sub_le {x y B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hB : 0 ≤ B) (hxy : |x - y| ≤ B) :
    |x ^ 4 - y ^ 4| ≤ 16 * B * (y ^ 3 + B ^ 3) := by
  set m := y + B with hm
  have hxm : x ≤ m := by rw [hm]; linarith [(abs_le.1 hxy).2]
  have hym : y ≤ m := by rw [hm]; linarith
  have hm0 : 0 ≤ m := by linarith
  set S := x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 with hS
  have hS0 : 0 ≤ S := by positivity
  have h3 : x ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hx hxm 3
  have hx2 : x ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hx hxm 2
  have hy2 : y ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hy hym 2
  have hy3 : y ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hy hym 3
  have ha : x ^ 2 * y ≤ m ^ 2 * m := mul_le_mul hx2 hym hy (by positivity)
  have hb : x * y ^ 2 ≤ m * m ^ 2 := mul_le_mul hxm hy2 (by positivity) hm0
  have hS4 : S ≤ 4 * m ^ 3 := by
    rw [hS]; nlinarith
  have hm3 : m ^ 3 ≤ 4 * (y ^ 3 + B ^ 3) := by
    have : 4 * (y ^ 3 + B ^ 3) - m ^ 3 = 3 * (y + B) * (y - B) ^ 2 := by rw [hm]; ring
    have : 0 ≤ 3 * (y + B) * (y - B) ^ 2 := by positivity
    linarith
  have hid : x ^ 4 - y ^ 4 = (x - y) * S := by rw [hS]; ring
  rw [hid, abs_mul, abs_of_nonneg hS0]
  calc |x - y| * S ≤ B * (4 * m ^ 3) := mul_le_mul hxy hS4 hS0 hB
    _ ≤ B * (4 * (4 * (y ^ 3 + B ^ 3))) := by gcongr
    _ = 16 * B * (y ^ 3 + B ^ 3) := by ring

lemma cube_le {y l : ℝ} (hy : 0 ≤ y) (hl : 0 < l) : y ^ 3 ≤ l * y ^ 4 + (1 / l) ^ 3 := by
  rcases le_or_gt y (1 / l) with h | h
  · have := pow_le_pow_left₀ hy h 3
    have : 0 ≤ l * y ^ 4 := by positivity
    linarith
  · have h1 : 1 ≤ l * y := by
      rw [div_lt_iff₀ hl] at h; linarith
    have : y ^ 3 ≤ l * y ^ 4 := by
      calc y ^ 3 = 1 * y ^ 3 := (one_mul _).symm
        _ ≤ (l * y) * y ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = l * y ^ 4 := by ring
    have : 0 ≤ (1 / l) ^ 3 := by positivity
    linarith

/-- **Fourth-moment transfer.** If `‖f − P‖ ≤ B` everywhere and `R4 P → 1`, then `R4 f → 1`. -/
theorem fourth_moment_transfer {f P : ℝ → ℂ} (hf : Continuous f) (hP : Continuous P) {B : ℝ}
    (hB : 0 ≤ B) (hfP : ∀ t, ‖f t - P t‖ ≤ B) (hlim : Tendsto (R4 P) atTop (𝓝 1)) :
    Tendsto (R4 f) atTop (𝓝 1) := by
  set u : ℝ → ℝ := fun T => (Real.sqrt (Real.log T))⁻¹ with hu
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  set g : ℝ → ℝ := fun T => 16 * B * (R4 P T * u T + u T / 2 + B ^ 3 * u T ^ 4 / 2) with hg
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have := ((((hlim.mul hu0).add (hu0.div_const 2)).add
      (((hu0.pow 4).const_mul (B ^ 3)).div_const 2))).const_mul (16 * B)
    convert this using 2
    simp
  have key : ∀ᶠ T in atTop, ‖R4 f T - R4 P T‖ ≤ g T := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    have hT0 : 0 < T := by linarith
    have hT2 : T ≤ 2 * T := by linarith
    have hL : 0 < Real.log T := Real.log_pos (by linarith)
    set L := Real.log T with hLdef
    set sL := Real.sqrt L with hsL
    have hs0 : 0 < sL := Real.sqrt_pos.2 hL
    have hsq : sL ^ 2 = L := Real.sq_sqrt hL.le
    set l := u T with hl
    have hl' : l = 1 / sL := by rw [hl, hu, one_div]
    have hl0 : 0 < l := by rw [hl']; positivity
    set IF := ∫ t in T..(2 * T), ‖f t‖ ^ 4 with hIF
    set IP := ∫ t in T..(2 * T), ‖P t‖ ^ 4 with hIP
    have hiF : IntervalIntegrable (fun t => ‖f t‖ ^ 4) volume T (2 * T) :=
      (hf.norm.pow 4).intervalIntegrable _ _
    have hiP : IntervalIntegrable (fun t => ‖P t‖ ^ 4) volume T (2 * T) :=
      (hP.norm.pow 4).intervalIntegrable _ _
    -- the integral estimate
    have hpt : ∀ t, |‖f t‖ ^ 4 - ‖P t‖ ^ 4|
        ≤ 16 * B * l * ‖P t‖ ^ 4 + 16 * B * ((1 / l) ^ 3 + B ^ 3) := by
      intro t
      have h1 := pow4_sub_le (norm_nonneg (f t)) (norm_nonneg (P t)) hB
        ((abs_norm_sub_norm_le _ _).trans (hfP t))
      have h2 := cube_le (norm_nonneg (P t)) hl0
      have h3 : 16 * B * (‖P t‖ ^ 3 + B ^ 3)
          ≤ 16 * B * ((l * ‖P t‖ ^ 4 + (1 / l) ^ 3) + B ^ 3) := by gcongr
      linarith
    have hdiff : |IF - IP| ≤ 16 * B * l * IP + 16 * B * ((1 / l) ^ 3 + B ^ 3) * T := by
      rw [hIF, hIP, ← intervalIntegral.integral_sub hiF hiP]
      refine (intervalIntegral.abs_integral_le_integral_abs hT2).trans ?_
      have hcont : Continuous fun t => 16 * B * l * ‖P t‖ ^ 4 + 16 * B * ((1 / l) ^ 3 + B ^ 3) :=
        by fun_prop
      refine (intervalIntegral.integral_mono_on hT2
        ((hiF.sub hiP).abs) (hcont.intervalIntegrable _ _) (fun t _ => hpt t)).trans_eq ?_
      rw [intervalIntegral.integral_add (hiP.const_mul _) intervalIntegral.intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    -- normalize
    have hden : 0 < 2 * T * L ^ 2 := by positivity
    have hR : R4 f T - R4 P T = (IF - IP) / (2 * T * L ^ 2) := by
      simp only [R4]
      rw [← hIF, ← hIP, ← hLdef]
      field_simp
    have hRP : R4 P T = IP / (2 * T * L ^ 2) := by
      simp only [R4]
      rw [← hIP, ← hLdef]
      field_simp
    rw [Real.norm_eq_abs, hR, abs_div, abs_of_pos hden]
    calc |IF - IP| / (2 * T * L ^ 2)
        ≤ (16 * B * l * IP + 16 * B * ((1 / l) ^ 3 + B ^ 3) * T) / (2 * T * L ^ 2) :=
          div_le_div_of_nonneg_right hdiff hden.le
      _ = g T := by
          rw [hg]
          simp only
          rw [hRP, ← hl, hl', ← hsq]
          field_simp
          ring
  have hsub : Tendsto (fun T => R4 f T - R4 P T) atTop (𝓝 0) := squeeze_zero_norm' key hg0
  have := hlim.add hsub
  simp only [add_zero, add_sub_cancel] at this
  exact this

/-! ## 3. The reduction -/

lemma continuous_critical {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | s ≠ 1}) :
    Continuous fun t : ℝ => F (1 / 2 + t * Complex.I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne : (1 / 2 + t * Complex.I : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hd := (hF _ hne).differentiableAt (isOpen_ne_one.mem_nhds hne)
  exact hd.continuousAt.comp (f := fun t : ℝ => (1 / 2 + t * Complex.I : ℂ)) (by fun_prop)

/-- **The general-`α` reduction** (the paper's last paragraph). -/
theorem theorem1_general_of_restricted (h : theorem1_statement) :
    theorem1_general_statement := by
  intro α mu Z hα hmu hirr hZd hZs
  set β := Int.fract α with hβ
  have hβ0 : 0 < β := fract_pos hirr
  have hR := h β mu hβ0 (Int.fract_lt_one α) hmu (irrExp_fract hirr)
  set B : ℝ := ∑ m ∈ Finset.range ⌊α⌋₊, ((m : ℝ) + β) ^ (-(1 / 2 : ℝ)) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun m _ => Real.rpow_nonneg (by positivity) _
  have hP : DifferentiableOn ℂ (hurwitzZeta (β : UnitAddCircle)) {s | s ≠ 1} :=
    fun s hs => (differentiableAt_hurwitzZeta _ hs).differentiableWithinAt
  have hfP : ∀ t : ℝ, ‖Z (1 / 2 + t * Complex.I) - hurwitzZeta (β : UnitAddCircle)
      (1 / 2 + t * Complex.I)‖ ≤ B := by
    intro t
    have hne : (1 / 2 + t * Complex.I : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    rw [eq_paperZeta hα hβ0 hZd hZs hne, paperZeta, ← hβ, sub_sub_cancel_left, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hpos : (0 : ℝ) < m + β := by positivity
    rw [show ((m : ℂ) + (β : ℂ)) = (((m : ℝ) + β : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hpos]
    apply le_of_eq
    congr 1
    simp
  have := fourth_moment_transfer (f := fun t : ℝ => Z (1 / 2 + t * Complex.I))
    (P := fun t : ℝ => hurwitzZeta (β : UnitAddCircle) (1 / 2 + t * Complex.I))
    (continuous_critical hZd) (continuous_critical hP) hB0 hfP hR
  exact this

end D4

#print axioms D4.exists_paperZeta
#print axioms D4.eq_paperZeta
#print axioms D4.theorem1_general_of_restricted
