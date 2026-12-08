import NuPair
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false

/-!
# Proposition 11 §5.2: the far window by mass summation (no Lemma 7)

Target: `∑_{ν,ν'} a_ν b_ν' |T log(ν'/ν)|^{-3} 1_{|T log(ν'/ν)| > s} ≤ C₃ · cutN T · (log T)²{s}⁻³`.

The route is Abel-style summation against the *elementary hyperbola mass*
`B(Y) = ∑_{ν_p ≤ Y} ν_p^{-1/2} ≤ (C/α) √Y (1 + log Y)`, discretised as a dyadic shell
decomposition in the separation `h = |ν' − ν|` (no integration by parts, no `Lemma7Hyp`).

Layout:
* §1 `exp`/`log` versus additive separation, two-sided;
* §2 the pointwise dyadic shell bound `1/h³ ≤ ∑_j (2^j h₁)⁻³ 1{h < 2^{j+1}h₁}`;
* §3 the hyperbola mass bound;
* §4 the single-`p` far-window bound;
* §5 the sum over `p` and the final statement for the amplitudes `aNu`, `bNu`.
-/

namespace D4

/-! ## 1. `exp`/`log` versus additive separation -/

/-- `|t|/2 ≤ |exp t − 1|` for `|t| ≤ 1`. -/
lemma abs_exp_sub_one_ge_half (t : ℝ) (ht : |t| ≤ 1) : |t| / 2 ≤ |Real.exp t - 1| := by
  rcases le_or_gt 0 t with h | h
  · have h' : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    linarith
  · have hexp : Real.exp t ≤ (1 + (-t))⁻¹ := by
      have h1 : 1 + (-t) ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have h3 : Real.exp t = (Real.exp (-t))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h3]
      exact (inv_le_inv₀ (Real.exp_pos (-t)) (by linarith)).mpr h1
    have h4 : (1 + (-t))⁻¹ ≤ 1 - (-t) / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : (0:ℝ) < 1 + (-t))]
      nlinarith [(abs_le.mp ht).1]
    have h5 : |Real.exp t - 1| = 1 - Real.exp t := by
      rw [abs_of_neg (by have := Real.exp_le_one_iff.mpr (le_of_lt h); linarith)]
      ring
    rw [abs_of_neg h, h5]
    linarith

/-- `|exp t − 1| ≤ 3|t|` for `|t| ≤ 1`. -/
lemma abs_exp_sub_one_le_three (t : ℝ) (ht : |t| ≤ 1) : |Real.exp t - 1| ≤ 3 * |t| := by
  rcases le_or_gt 0 t with h | h
  · have hexp : (0:ℝ) ≤ Real.exp t - 1 := by have := Real.one_le_exp h; linarith
    have e1 : |Real.exp t - 1| = Real.exp t - 1 := abs_of_nonneg hexp
    have e2 : |t| = t := abs_of_nonneg h
    rw [e1, e2]
    have h1 : Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
      rw [Real.exp_neg]; field_simp
    have h2 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have h3 : Real.exp t ≤ 3 :=
      le_trans (Real.exp_le_exp.mpr ((abs_le.mp ht).2)) Real.exp_one_lt_three.le
    rw [h1]
    calc Real.exp t * (1 - Real.exp (-t)) ≤ Real.exp t * t :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le
      _ ≤ 3 * t := by nlinarith [Real.exp_pos t]
  · have hexp : Real.exp t - 1 ≤ 0 := by
      have := Real.exp_le_one_iff.mpr (le_of_lt h); linarith
    have e1 : |Real.exp t - 1| = -(Real.exp t - 1) := abs_of_nonpos hexp
    have e2 : |t| = -t := abs_of_neg h
    rw [e1, e2]
    nlinarith [Real.add_one_le_exp t]

/-- **Lower bound.** `0 < x, y`, `|log(y/x)| ≤ 1` ⟹ `x·|log(y/x)|/2 ≤ |y − x|`. -/
lemma half_mul_abs_log_le_abs_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |Real.log y - Real.log x| ≤ 1) :
    x * |Real.log y - Real.log x| / 2 ≤ |y - x| := by
  set t := Real.log y - Real.log x with ht
  have hyx : y = x * Real.exp t := by
    have h2 : Real.log y = Real.log x + t := by rw [ht]; ring
    have h3 : y = Real.exp (Real.log y) := (Real.exp_log hy).symm
    rw [h3, h2, Real.exp_add, Real.exp_log hx]
  have habs : |t| ≤ 1 := by rw [ht]; exact h
  have hkey := abs_exp_sub_one_ge_half t habs
  rw [hyx, show x * Real.exp t - x = x * (Real.exp t - 1) by ring, abs_mul, abs_of_pos hx]
  nlinarith

/-- **Upper bound.** `0 < x, y`, `|log(y/x)| ≤ 1` ⟹ `|y − x| ≤ 3·x·|log(y/x)|`. -/
lemma abs_sub_le_three_mul_abs_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |Real.log y - Real.log x| ≤ 1) :
    |y - x| ≤ 3 * x * |Real.log y - Real.log x| := by
  set t := Real.log y - Real.log x with ht
  have hyx : y = x * Real.exp t := by
    have h2 : Real.log y = Real.log x + t := by rw [ht]; ring
    have h3 : y = Real.exp (Real.log y) := (Real.exp_log hy).symm
    rw [h3, h2, Real.exp_add, Real.exp_log hx]
  have habs : |t| ≤ 1 := by rw [ht]; exact h
  have hkey := abs_exp_sub_one_le_three t habs
  rw [hyx, show x * Real.exp t - x = x * (Real.exp t - 1) by ring, abs_mul, abs_of_pos hx]
  nlinarith


/-! ## 2. The pointwise dyadic shell bound -/

/-- **Dyadic shelling.** If `0 < h₁ ≤ h` and `h / h₁ < 2^J` then
`1/h³ ≤ ∑_{j<J} (2^j h₁)⁻³ · 1{h < 2^{j+1} h₁}`. -/
lemma inv_cube_le_dyadic_sum {h h₁ : ℝ} (hh₁ : 0 < h₁) (hh : h₁ ≤ h) (J : ℕ)
    (hJ : h / h₁ < 2 ^ J) :
    1 / h ^ 3 ≤
      ∑ j ∈ Finset.range J, (1 / ((2 : ℝ) ^ j * h₁) ^ 3) *
        (if h < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0) := by
  have hh0 : 0 < h := lt_of_lt_of_le hh₁ hh
  have hr1 : (1 : ℝ) ≤ h / h₁ := by rw [le_div_iff₀ hh₁]; linarith
  set n : ℕ := ⌊h / h₁⌋₊ with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact ne_of_gt (Nat.floor_pos.mpr hr1)
  set j : ℕ := Nat.log 2 n with hj
  have h2J : (n : ℝ) < 2 ^ J := by
    have h1 : (n : ℝ) ≤ h / h₁ := by rw [hn]; exact Nat.floor_le (by positivity)
    linarith
  have hnlt : n < 2 ^ J := by exact_mod_cast h2J
  have hjJ : j < J := by
    rw [hj]
    rw [Nat.log_lt_iff_lt_pow (by norm_num) hn0]
    exact hnlt
  have hlow : (2 : ℝ) ^ j * h₁ ≤ h := by
    have h1 : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0
    have h2 : ((2 : ℝ) ^ j) ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : (n : ℝ) ≤ h / h₁ := by rw [hn]; exact Nat.floor_le (by positivity)
    rw [le_div_iff₀ hh₁] at h3
    calc (2 : ℝ) ^ j * h₁ ≤ (n : ℝ) * h₁ := mul_le_mul_of_nonneg_right h2 (le_of_lt hh₁)
      _ ≤ h := h3
  have hup : h < (2 : ℝ) ^ (j + 1) * h₁ := by
    have h1 : n < 2 ^ (j + 1) := by
      rw [hj]; exact Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
      have : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h1
      push_cast at this ⊢
      linarith
    have h3 : h / h₁ < (n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (h / h₁)
      rw [← hn] at this; exact this
    have h4 : h < ((n : ℝ) + 1) * h₁ := by
      rw [div_lt_iff₀ hh₁] at h3; linarith
    have h5 : ((n : ℝ) + 1) * h₁ ≤ (2 : ℝ) ^ (j + 1) * h₁ := by
      apply mul_le_mul_of_nonneg_right h2 (le_of_lt hh₁)
    linarith
  have hterm : (1 / ((2 : ℝ) ^ j * h₁) ^ 3) * (if h < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0)
      = 1 / ((2 : ℝ) ^ j * h₁) ^ 3 := by
    rw [if_pos hup, mul_one]
  have hsingle : 1 / ((2 : ℝ) ^ j * h₁) ^ 3 ≤
      ∑ j' ∈ Finset.range J, (1 / ((2 : ℝ) ^ j' * h₁) ^ 3) *
        (if h < (2 : ℝ) ^ (j' + 1) * h₁ then 1 else 0) := by
    have hnn : ∀ j' ∈ Finset.range J, (0 : ℝ) ≤ (1 / ((2 : ℝ) ^ j' * h₁) ^ 3) *
        (if h < (2 : ℝ) ^ (j' + 1) * h₁ then 1 else 0) := by
      intro j' _
      by_cases hc : h < (2 : ℝ) ^ (j' + 1) * h₁
      · rw [if_pos hc, mul_one]; positivity
      · rw [if_neg hc, mul_zero]
    have := Finset.single_le_sum hnn (Finset.mem_range.mpr hjJ)
    rw [hterm] at this
    exact this
  refine le_trans ?_ hsingle
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) hlow 3

/-- The far-window kernel `|Tθ|^{-3} 1{|Tθ| > s}`. -/
noncomputable def farK (T s θ : ℝ) : ℝ := if s < |T * θ| then 1 / |T * θ| ^ 3 else 0


/-! ## 3. The elementary hyperbola mass `∑_{ν_p ≤ Y} ν_p^{-1/2} ≲ (√Y/α)(1 + log Y)` -/

/-- The `p.2`-mass of a fibre `p.1 = n` is at most the harmonic mass at height `Y/(n+α)`. -/
lemma fibre_mass_le {α Y : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hY : 0 < Y) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, nu α p ≤ Y) (n : ℕ) :
    ∑ p ∈ (S.filter (fun p => p.1 = n)), (nstar α p.2) ^ (-(1/2 : ℝ)) ≤
      1 / Real.sqrt α + 2 * (Real.sqrt (Y / nstar α n) + 1) := by
  classical
  set T : Finset (ℕ × ℕ) := S.filter (fun p => p.1 = n) with hT
  set M : ℕ := ⌊Y / nstar α n⌋₊ with hM
  have hTsub : T ⊆ S := by rw [hT]; exact Finset.filter_subset _ _
  have hpos : (0 : ℝ) < nstar α n := nstar_pos hα n
  have hmem : ∀ p ∈ T, p.2 ≤ M := by
    intro p hp
    have h1 : nu α p ≤ Y := hS p (hTsub hp)
    have hp1 : p.1 = n := (Finset.mem_filter.mp hp).2
    have h2 : nstar α n * nstar α p.2 ≤ Y := by
      have h3 : nu α p = nstar α p.1 * nstar α p.2 := rfl
      rw [h3, hp1] at h1; exact h1
    have h4 : nstar α p.2 ≤ Y / nstar α n := by
      rw [le_div_iff₀ hpos]; linarith
    have h5 : (p.2 : ℝ) ≤ nstar α p.2 := by unfold nstar; linarith
    rw [hM]
    exact Nat.le_floor (le_trans h5 h4)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2) ↑T := by
    intro p hp q hq hpq
    have hp1 : p.1 = n := by
      have hp' : p ∈ S.filter (fun p => p.1 = n) := hp
      exact (Finset.mem_filter.mp hp').2
    have hq1 : q.1 = n := by
      have hq' : q ∈ S.filter (fun p => p.1 = n) := hq
      exact (Finset.mem_filter.mp hq').2
    exact Prod.ext (by rw [hp1, hq1]) hpq
  have himg : ∑ p ∈ T, (nstar α p.2) ^ (-(1/2 : ℝ))
      = ∑ m ∈ T.image (fun p => p.2), (nstar α m) ^ (-(1/2 : ℝ)) :=
    (Finset.sum_image (f := fun m => (nstar α m) ^ (-(1/2 : ℝ))) hinj).symm
  rw [himg]
  have hsub : T.image (fun p => p.2) ⊆ Finset.range (M + 1) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmem p hp))
  have h3 : (0:ℝ) ≤ Y / nstar α n := le_of_lt (div_pos hY hpos)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => Real.rpow_nonneg (le_of_lt (nstar_pos hα i)) _)) ?_
  refine le_trans (sum_nstar_rpow_neg_half_le hα M) ?_
  have h1 : ((M : ℝ) + α) ≤ (Real.sqrt (Y / nstar α n) + 1) ^ 2 := by
    have h2 : (M : ℝ) ≤ Y / nstar α n := Nat.floor_le h3
    nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg (Y / nstar α n)]
  have h4 : Real.sqrt ((M : ℝ) + α) ≤ Real.sqrt (Y / nstar α n) + 1 := by
    have h5 : Real.sqrt ((Real.sqrt (Y / nstar α n) + 1) ^ 2) = Real.sqrt (Y / nstar α n) + 1 := by
      rw [Real.sqrt_sq (by positivity)]
    rw [← h5]
    exact Real.sqrt_le_sqrt h1
  linarith

/-- `∑_{n ∈ range (K+1)} (n+α)^{-1/2} ≤ 1/√α + 2√(√Y+1)` when `K = ⌊√Y⌋`. -/
lemma sum_A_le {α Y : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.range (⌊Real.sqrt Y⌋₊ + 1), (nstar α n) ^ (-(1/2 : ℝ)) ≤
      1 / Real.sqrt α + 2 * Real.sqrt (Real.sqrt Y + 1) := by
  refine le_trans (sum_nstar_rpow_neg_half_le hα ⌊Real.sqrt Y⌋₊) ?_
  have h1 : ((⌊Real.sqrt Y⌋₊ : ℝ) + α) ≤ Real.sqrt Y + 1 := by
    have h2 : (⌊Real.sqrt Y⌋₊ : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg Y)
    linarith
  have := Real.sqrt_le_sqrt h1
  linarith

/-- `∑_{n ∈ range (K+1)} (n+α)^{-1} ≤ (1/α+1)(1+log(√Y+2))` when `K = ⌊√Y⌋`. -/
lemma sum_B_le {α Y : ℝ} (hα : 0 < α) (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.range (⌊Real.sqrt Y⌋₊ + 1), (nstar α n)⁻¹ ≤
      (α⁻¹ + 1) * (1 + Real.log (Real.sqrt Y + 2)) := by
  have hidx : Finset.range (⌊Real.sqrt Y⌋₊ + 1) = Finset.Icc 0 ⌊Real.sqrt Y⌋₊ := by
    ext n; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hidx]
  refine le_trans (sum_Icc_add_inv_le hα ⌊Real.sqrt Y⌋₊) ?_
  have h1 : ((⌊Real.sqrt Y⌋₊ : ℝ) + 2) ≤ Real.sqrt Y + 2 := by
    have h2 : (⌊Real.sqrt Y⌋₊ : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg Y)
    linarith
  have h3 : (0:ℝ) < (⌊Real.sqrt Y⌋₊ : ℝ) + 2 := by positivity
  have h4 : Real.log ((⌊Real.sqrt Y⌋₊ : ℝ) + 2) ≤ Real.log (Real.sqrt Y + 2) :=
    Real.log_le_log h3 h1
  have h5 : (0:ℝ) ≤ α⁻¹ + 1 := by positivity
  nlinarith [h4]


/-- The hyperbola mass, `p.1`-side bounded: if every `p ∈ S` has `ν_p ≤ Y` **and**
`p.1 + α ≤ √Y`, then `∑_{p∈S} ν_p^{-1/2} ≤ (24/α)√Y(1+log Y)`. -/
lemma mass_le_fst {α Y : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hY : 1 ≤ Y)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, nu α p ≤ Y) (hS1 : ∀ p ∈ S, nstar α p.1 ≤ Real.sqrt Y) :
    ∑ p ∈ S, (nu α p) ^ (-(1/2 : ℝ)) ≤ 64 * α⁻¹ * Real.sqrt Y * (1 + Real.log Y) := by
  classical
  have hY0 : (0:ℝ) < Y := lt_of_lt_of_le one_pos hY
  set K : ℕ := ⌊Real.sqrt Y⌋₊ with hK
  have hsplit : ∀ p ∈ S, (nu α p) ^ (-(1/2 : ℝ))
      = (nstar α p.1) ^ (-(1/2 : ℝ)) * (nstar α p.2) ^ (-(1/2 : ℝ)) := by
    intro p _
    rw [show nu α p = nstar α p.1 * nstar α p.2 from rfl,
      Real.mul_rpow (le_of_lt (nstar_pos hα p.1)) (le_of_lt (nstar_pos hα p.2))]
  rw [Finset.sum_congr rfl hsplit]
  have hfst : ∀ p ∈ S, p.1 ∈ Finset.range (K + 1) := by
    intro p hp
    have h1 : (p.1 : ℝ) ≤ Real.sqrt Y := by
      have h2 := hS1 p hp
      have h3 : (p.1 : ℝ) ≤ nstar α p.1 := by unfold nstar; linarith
      linarith
    have h4 : p.1 ≤ K := by rw [hK]; exact Nat.le_floor h1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h4)
  rw [← Finset.sum_fiberwise_of_maps_to hfst
    (fun p => (nstar α p.1) ^ (-(1/2 : ℝ)) * (nstar α p.2) ^ (-(1/2 : ℝ)))]
  have hinner : ∀ n ∈ Finset.range (K + 1),
      ∑ p ∈ S.filter (fun p => p.1 = n),
          (nstar α p.1) ^ (-(1/2 : ℝ)) * (nstar α p.2) ^ (-(1/2 : ℝ)) ≤
        (nstar α n) ^ (-(1/2 : ℝ)) * (1 / Real.sqrt α + 2 * (Real.sqrt (Y / nstar α n) + 1)) := by
    intro n _
    have h1 : ∑ p ∈ S.filter (fun p => p.1 = n),
          (nstar α p.1) ^ (-(1/2 : ℝ)) * (nstar α p.2) ^ (-(1/2 : ℝ))
        = (nstar α n) ^ (-(1/2 : ℝ)) *
            ∑ p ∈ S.filter (fun p => p.1 = n), (nstar α p.2) ^ (-(1/2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (fibre_mass_le hα hα1 hY0 S hS n)
      (Real.rpow_nonneg (le_of_lt (nstar_pos hα n)) _)
  refine le_trans (Finset.sum_le_sum hinner) ?_
  -- the term identity
  have hterm : ∀ n : ℕ, (nstar α n) ^ (-(1/2 : ℝ)) * (1 / Real.sqrt α + 2 * (Real.sqrt (Y / nstar α n) + 1))
      = (1 / Real.sqrt α + 2) * (nstar α n) ^ (-(1/2 : ℝ)) + 2 * Real.sqrt Y * (nstar α n)⁻¹ := by
    intro n
    have hp := nstar_pos hα n
    have hsq : Real.sqrt (nstar α n) * Real.sqrt (nstar α n) = nstar α n := Real.mul_self_sqrt (le_of_lt hp)
    have hdiv : Real.sqrt (Y / nstar α n) = Real.sqrt Y / Real.sqrt (nstar α n) :=
      Real.sqrt_div' Y (le_of_lt hp)
    have hrp : (nstar α n) ^ (-(1/2 : ℝ)) = 1 / Real.sqrt (nstar α n) := nstar_rpow_neg_half α hα n
    have key : (nstar α n) ^ (-(1/2 : ℝ)) * 2 * Real.sqrt (Y / nstar α n)
        = 2 * Real.sqrt Y * (nstar α n)⁻¹ := by
      rw [hdiv, hrp]
      field_simp
      nlinarith [hsq]
    calc (nstar α n) ^ (-(1/2 : ℝ)) * (1 / Real.sqrt α + 2 * (Real.sqrt (Y / nstar α n) + 1))
        = (1 / Real.sqrt α + 2) * (nstar α n) ^ (-(1/2 : ℝ))
            + (nstar α n) ^ (-(1/2 : ℝ)) * 2 * Real.sqrt (Y / nstar α n) := by ring
      _ = (1 / Real.sqrt α + 2) * (nstar α n) ^ (-(1/2 : ℝ)) + 2 * Real.sqrt Y * (nstar α n)⁻¹ := by
            rw [key]
  rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_add_distrib]
  set A : ℝ := ∑ n ∈ Finset.range (K + 1), (nstar α n) ^ (-(1/2 : ℝ)) with hA
  set B : ℝ := ∑ n ∈ Finset.range (K + 1), (nstar α n)⁻¹ with hB
  have hAB : ∑ x ∈ Finset.range (K + 1), (1 / Real.sqrt α + 2) * (nstar α x) ^ (-(1/2 : ℝ))
      + ∑ x ∈ Finset.range (K + 1), 2 * Real.sqrt Y * (nstar α x)⁻¹
      = (1 / Real.sqrt α + 2) * A + 2 * Real.sqrt Y * B := by
    rw [hA, hB, Finset.mul_sum, Finset.mul_sum]
  rw [hAB]
  have hKsqrt : (K : ℝ) ≤ Real.sqrt Y := by rw [hK]; exact Nat.floor_le (Real.sqrt_nonneg Y)
  have hAub : A ≤ 1 / Real.sqrt α + 2 * Real.sqrt (Real.sqrt Y + 1) := sum_A_le hα hα1 hY
  have hBub : B ≤ (α⁻¹ + 1) * (1 + Real.log (Real.sqrt Y + 2)) := sum_B_le hα hY
  -- elementary size facts
  have hsqY : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY0)
  have hsY1 : 1 ≤ Real.sqrt Y := (Real.one_le_sqrt).mpr hY
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hαn : 0 < α⁻¹ := by positivity
  have hsq1 : (0:ℝ) < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun n _ => Real.rpow_nonneg (le_of_lt (nstar_pos hα n)) _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun n _ => le_of_lt (inv_pos.mpr (nstar_pos hα n))
  have hcoef : (0:ℝ) ≤ 1 / Real.sqrt α + 2 := by positivity
  have hsqrtα1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1
  have hcoef2 : 1 / Real.sqrt α + 2 ≤ 3 / Real.sqrt α := by
    have h1 : (1:ℝ) ≤ 1 / Real.sqrt α := by
      have h2 := one_div_le_one_div_of_le hsq1 hsqrtα1
      simpa using h2
    have h4 : 3 / Real.sqrt α = 3 * (1 / Real.sqrt α) := by ring
    linarith
  have h121 : 2 * Real.sqrt (Real.sqrt Y + 1) ≤ 3 * Real.sqrt Y := by
    have h1 : Real.sqrt Y + 1 ≤ 2 * Real.sqrt Y := by linarith
    have h2 : Real.sqrt (Real.sqrt Y + 1) ≤ Real.sqrt (2 * Real.sqrt Y) := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (2 * Real.sqrt Y) = Real.sqrt 2 * Real.sqrt (Real.sqrt Y) :=
      Real.sqrt_mul (by norm_num) _
    have h4 : Real.sqrt (Real.sqrt Y) * Real.sqrt (Real.sqrt Y) = Real.sqrt Y :=
      Real.mul_self_sqrt (Real.sqrt_nonneg Y)
    have h5 : Real.sqrt 2 ≤ 2 := by
      have h5a : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have h6 : Real.sqrt (Real.sqrt Y) ≤ Real.sqrt Y := by
      nlinarith [hsY1, Real.sqrt_nonneg (Real.sqrt Y), Real.sqrt_nonneg Y]
    have h2' : Real.sqrt (Real.sqrt Y + 1) ≤ Real.sqrt 2 * Real.sqrt (Real.sqrt Y) := by
      rw [← h3]; exact h2
    have h8 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    nlinarith [h2', h6, h8, Real.sqrt_nonneg (Real.sqrt Y), Real.sqrt_nonneg Y,
      Real.sqrt_nonneg (Real.sqrt Y + 1), Real.sqrt_nonneg 2]
  have hAc : A ≤ 3 / Real.sqrt α + 3 * Real.sqrt Y := by
    have h8 : 1 / Real.sqrt α ≤ 3 / Real.sqrt α :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsq1)
    linarith
  have h1st : (1 / Real.sqrt α + 2) * A ≤ (32 / α) * Real.sqrt Y * (1 + Real.log Y) := by
    have hstep : (1 / Real.sqrt α + 2) * A ≤ (3 / Real.sqrt α) * (3 / Real.sqrt α + 3 * Real.sqrt Y) :=
      mul_le_mul hcoef2 hAc hA0 (by positivity)
    have hexp : (3 / Real.sqrt α) * (3 / Real.sqrt α + 3 * Real.sqrt Y) = 9 / α + 9 * Real.sqrt Y / Real.sqrt α := by
      have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (le_of_lt hα)
      field_simp
      nlinarith [hsqα]
    refine le_trans hstep ?_
    rw [hexp]
    have hαs : α ≤ Real.sqrt α := by
      have h1 : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (le_of_lt hα)
      nlinarith [hsqrtα1, Real.sqrt_nonneg α]
    have h9 : 9 / Real.sqrt α ≤ 9 / α :=
      div_le_div_of_nonneg_left (by norm_num) hα hαs
    have hq : (9:ℝ) * Real.sqrt Y / Real.sqrt α ≤ 9 * Real.sqrt Y / α :=
      div_le_div_of_nonneg_left (by positivity) hα hαs
    have h18 : (9:ℝ) / α + 9 * Real.sqrt Y / α ≤ (18 / α) * Real.sqrt Y := by
      have e1 : (9:ℝ) / α + 9 * Real.sqrt Y / α = (9 / α) * (1 + Real.sqrt Y) := by
        field_simp
      rw [e1]
      have e2 : (18:ℝ) / α * Real.sqrt Y = (9 / α) * (2 * Real.sqrt Y) := by
        field_simp
        ring
      rw [e2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hbig : (18 / α) * Real.sqrt Y ≤ (32 / α) * Real.sqrt Y * (1 + Real.log Y) := by
      have h1 : (1:ℝ) ≤ 1 + Real.log Y := by linarith
      have h2 : (18:ℝ) / α ≤ 32 / α := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hα)
      have h3 : (0:ℝ) ≤ Real.sqrt Y := Real.sqrt_nonneg Y
      calc (18 / α) * Real.sqrt Y ≤ (32 / α) * Real.sqrt Y := mul_le_mul_of_nonneg_right h2 h3
        _ = (32 / α) * Real.sqrt Y * 1 := by ring
        _ ≤ (32 / α) * Real.sqrt Y * (1 + Real.log Y) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h2nd : 2 * Real.sqrt Y * B ≤ (32 / α) * Real.sqrt Y * (1 + Real.log Y) := by
    have hb : B ≤ (2 / α) * (1 + Real.log (Real.sqrt Y + 2)) := by
      have h1 : α⁻¹ + 1 ≤ 2 / α := by
        have h1a : 1 ≤ α⁻¹ := by
          have := (inv_le_inv₀ one_pos hα).mpr hα1
          simpa using this
        have h1b : (2:ℝ) / α = 2 * α⁻¹ := by ring
        linarith
      have h2 : (0:ℝ) ≤ 1 + Real.log (Real.sqrt Y + 2) := by
        have h3 : (1:ℝ) ≤ Real.sqrt Y + 2 := by linarith
        linarith [Real.log_nonneg h3]
      exact le_trans hBub (mul_le_mul_of_nonneg_right h1 h2)
    have hlog : 1 + Real.log (Real.sqrt Y + 2) ≤ 3 * (1 + Real.log Y) := by
      have h1 : Real.sqrt Y + 2 ≤ 4 * Y := by nlinarith
      have h2 : Real.log (Real.sqrt Y + 2) ≤ Real.log (4 * Y) :=
        Real.log_le_log (by linarith) h1
      have h3 : Real.log (4 * Y) = Real.log 4 + Real.log Y := Real.log_mul (by norm_num) (ne_of_gt hY0)
      have h4 : Real.log 4 ≤ 2 := by
        have h5 : Real.log 4 = Real.log 2 + Real.log 2 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        have h6 : Real.log 2 ≤ 1 := by
          have h7 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
          linarith
        linarith
      linarith
    have h7 : B ≤ (2 / α) * (3 * (1 + Real.log Y)) := by
      have hnn : (0:ℝ) ≤ 2 / α := by positivity
      calc B ≤ 2 / α * (1 + Real.log (Real.sqrt Y + 2)) := hb
        _ ≤ 2 / α * (3 * (1 + Real.log Y)) := mul_le_mul_of_nonneg_left hlog hnn
    have h7' : B ≤ 6 / α * (1 + Real.log Y) := by
      have he : (2:ℝ) / α * (3 * (1 + Real.log Y)) = 6 / α * (1 + Real.log Y) := by
        field_simp
        norm_num
      linarith [h7, he]
    have h8 : (0:ℝ) ≤ 2 * Real.sqrt Y := by positivity
    have h9 := mul_le_mul_of_nonneg_left h7' h8
    have he2 : (2 * Real.sqrt Y) * (6 / α * (1 + Real.log Y)) = 12 / α * Real.sqrt Y * (1 + Real.log Y) := by
      field_simp
      ring
    rw [he2] at h9
    have hbig : (12:ℝ) / α * Real.sqrt Y * (1 + Real.log Y) ≤ (32 / α) * Real.sqrt Y * (1 + Real.log Y) := by
      have h1 : (0:ℝ) ≤ Real.sqrt Y * (1 + Real.log Y) := by positivity
      have h2 : (12:ℝ) / α ≤ 32 / α :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hα)
      calc (12:ℝ) / α * Real.sqrt Y * (1 + Real.log Y)
          = (12 / α) * (Real.sqrt Y * (1 + Real.log Y)) := by ring
        _ ≤ (32 / α) * (Real.sqrt Y * (1 + Real.log Y)) := mul_le_mul_of_nonneg_right h2 h1
        _ = (32 / α) * Real.sqrt Y * (1 + Real.log Y) := by ring
    linarith
  have hsum : (1 / Real.sqrt α + 2) * A + 2 * Real.sqrt Y * B
      ≤ 64 * α⁻¹ * Real.sqrt Y * (1 + Real.log Y) := by
    have h64 : (64:ℝ) * α⁻¹ * Real.sqrt Y * (1 + Real.log Y)
        = (32 / α) * Real.sqrt Y * (1 + Real.log Y) + (32 / α) * Real.sqrt Y * (1 + Real.log Y) := by
      field_simp
      norm_num
    linarith
  linarith


/-- **The elementary hyperbola mass bound.**  For any finite set of index pairs with `ν_p ≤ Y`,
`∑_{p∈S} ν_p^{-1/2} ≤ (128/α)·√Y·(1 + log Y)` (both halves of the hyperbola). -/
theorem mass_le {α Y : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hY : 1 ≤ Y)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, nu α p ≤ Y) :
    ∑ p ∈ S, (nu α p) ^ (-(1/2 : ℝ)) ≤ 128 * α⁻¹ * Real.sqrt Y * (1 + Real.log Y) := by
  classical
  have hY0 : (0:ℝ) < Y := lt_of_lt_of_le one_pos hY
  set S1 : Finset (ℕ × ℕ) := S.filter (fun p => nstar α p.1 ≤ Real.sqrt Y) with hS1def
  set S2 : Finset (ℕ × ℕ) := S.filter (fun p => ¬ nstar α p.1 ≤ Real.sqrt Y) with hS2def
  have hpart : ∑ p ∈ S1, (nu α p) ^ (-(1/2:ℝ)) + ∑ p ∈ S2, (nu α p) ^ (-(1/2:ℝ))
      = ∑ p ∈ S, (nu α p) ^ (-(1/2:ℝ)) := by
    rw [hS1def, hS2def]
    exact Finset.sum_filter_add_sum_filter_not S (fun p => nstar α p.1 ≤ Real.sqrt Y) _
  rw [← hpart]
  have hA : ∑ p ∈ S1, (nu α p) ^ (-(1/2:ℝ)) ≤ 64 * α⁻¹ * Real.sqrt Y * (1 + Real.log Y) := by
    refine mass_le_fst hα hα1 hY S1 ?_ ?_
    · intro p hp
      rw [hS1def] at hp
      exact hS p (Finset.mem_filter.mp hp).1
    · intro p hp
      rw [hS1def] at hp
      exact (Finset.mem_filter.mp hp).2
  have hB : ∑ p ∈ S2, (nu α p) ^ (-(1/2:ℝ)) ≤ 64 * α⁻¹ * Real.sqrt Y * (1 + Real.log Y) := by
    have hinj : Set.InjOn Prod.swap (↑S2 : Set (ℕ × ℕ)) := fun p _ q _ hpq => Prod.swap_injective hpq
    have h1 : ∑ q ∈ S2.image Prod.swap, (nu α q) ^ (-(1/2:ℝ))
        = ∑ p ∈ S2, (nu α (Prod.swap p)) ^ (-(1/2:ℝ)) :=
      Finset.sum_image (f := fun q => (nu α q) ^ (-(1/2:ℝ))) hinj
    have h2 : ∑ p ∈ S2, (nu α (Prod.swap p)) ^ (-(1/2:ℝ))
        = ∑ p ∈ S2, (nu α p) ^ (-(1/2:ℝ)) :=
      Finset.sum_congr rfl (fun p _ => by
        rw [show Prod.swap p = (p.2, p.1) from rfl, nu_swap])
    have himg : ∑ p ∈ S2, (nu α p) ^ (-(1/2:ℝ))
        = ∑ q ∈ S2.image Prod.swap, (nu α q) ^ (-(1/2:ℝ)) := (h1.trans h2).symm
    rw [himg]
    refine mass_le_fst hα hα1 hY (S2.image Prod.swap) ?_ ?_
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have h1 : nu α p ≤ Y := by
        rw [hS2def] at hp; exact hS p (Finset.mem_filter.mp hp).1
      show nu α (p.2, p.1) ≤ Y
      rw [nu_swap]
      exact h1
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hp2 : ¬ (nstar α p.1 ≤ Real.sqrt Y) := by
        rw [hS2def] at hp; exact (Finset.mem_filter.mp hp).2
      have hnu : nu α p ≤ Y := by
        rw [hS2def] at hp; exact hS p (Finset.mem_filter.mp hp).1
      show nstar α p.2 ≤ Real.sqrt Y
      have h3 : Real.sqrt Y < nstar α p.1 := not_le.mp hp2
      have h1 : nstar α p.2 ≤ Y / nstar α p.1 := by
        rw [le_div_iff₀ (nstar_pos hα p.1)]
        calc nstar α p.2 * nstar α p.1 = nu α p := by rw [nu]; ring
          _ ≤ Y := hnu
      have h2 : Y / nstar α p.1 < Real.sqrt Y := by
        rw [div_lt_iff₀ (nstar_pos hα p.1)]
        calc Y = Real.sqrt Y * Real.sqrt Y := (Real.mul_self_sqrt (le_of_lt hY0)).symm
          _ < Real.sqrt Y * nstar α p.1 := mul_lt_mul_of_pos_left h3 (Real.sqrt_pos.mpr hY0)
      linarith
  have h128 : (128:ℝ) * α⁻¹ * Real.sqrt Y * (1 + Real.log Y)
      = 64 * α⁻¹ * Real.sqrt Y * (1 + Real.log Y) + 64 * α⁻¹ * Real.sqrt Y * (1 + Real.log Y) := by
    ring
  linarith


/-! ## 4. The far window at a single `p` -/

/-- The shelling with the indicator, valid whether or not `h ≥ h₁`. -/
lemma inv_cube_indicator_le {h h₁ : ℝ} (hh₁ : 0 < h₁) (M : ℕ) (hM : h / h₁ < 2 ^ M) :
    1 / h ^ 3 * (if h₁ ≤ h then 1 else 0) ≤
      ∑ j ∈ Finset.range M, (1 / ((2 : ℝ) ^ j * h₁) ^ 3) *
        (if h < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0) := by
  by_cases hle : h₁ ≤ h
  · rw [if_pos hle, mul_one]
    exact inv_cube_le_dyadic_sum hh₁ hle M hM
  · rw [if_neg hle, mul_zero]
    exact Finset.sum_nonneg (fun j _ => by
      by_cases hc : h < (2 : ℝ) ^ (j + 1) * h₁
      · rw [if_pos hc, mul_one]; positivity
      · rw [if_neg hc, mul_zero])

/-- The far-window kernel in the "far ratio" regime `|θ| ≥ 1`. -/
lemma farK_le_far {T s θ : ℝ} (hT : 0 < T) (h1 : 1 ≤ |θ|) : farK T s θ ≤ 1 / T ^ 3 := by
  unfold farK
  by_cases hc : s < |T * θ|
  · rw [if_pos hc]
    have habs : |T * θ| = T * |θ| := by rw [abs_mul, abs_of_pos hT]
    have h2 : T ≤ |T * θ| := by rw [habs]; nlinarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h2 3)
  · rw [if_neg hc]; positivity

/-- The far-window kernel in the "near ratio" regime `|θ| < 1`: it is at most `(3x/T)³/h³`, and
the far condition forces `h ≥ xs/(2T)`. -/
lemma farK_le_near {α T s x : ℝ} (hα : 0 < α) (hx : 0 < x) (hT : 0 < T) (hs : 0 ≤ s) {q : ℕ × ℕ}
    (hθ : |Real.log (nu α q) - Real.log x| < 1) :
    farK T s (Real.log (nu α q) - Real.log x) ≤
      (3 * x / T) ^ 3 * (1 / |nu α q - x| ^ 3) *
        (if x * s / (2 * T) ≤ |nu α q - x| then 1 else 0) := by
  set θ : ℝ := Real.log (nu α q) - Real.log x with hθdef
  set h : ℝ := |nu α q - x| with hhdef
  have hqpos : (0:ℝ) < nu α q := nu_pos hα q
  have hθ1 : |θ| ≤ 1 := le_of_lt hθ
  have hlow := half_mul_abs_log_le_abs_sub hx hqpos hθ1
  have hup := abs_sub_le_three_mul_abs_log hx hqpos hθ1
  unfold farK
  by_cases hc : s < |T * θ|
  · rw [if_pos hc]
    have habs : |T * θ| = T * |θ| := by rw [abs_mul, abs_of_pos hT]
    have hθpos : 0 < |θ| := by
      have h1 : (0:ℝ) < |T * θ| := lt_of_le_of_lt hs hc
      rw [habs, mul_pos_iff_of_pos_left hT] at h1
      exact h1
    have hhpos : 0 < h := by
      rw [hhdef, abs_pos]
      intro hzero
      have hx' : nu α q = x := by linarith
      have h2 : θ = 0 := by rw [hθdef, hx']; ring
      rw [h2] at hθpos
      simp at hθpos
    have hh₁ : x * s / (2 * T) ≤ h := by
      have h2 : s / T < |θ| := by
        rw [div_lt_iff₀ hT]
        rw [habs] at hc
        linarith
      have h3 : x * (s / T) < x * |θ| := by nlinarith
      have h4 : x * s / (2 * T) = x * (s / T) / 2 := by
        field_simp
      have h5 : x * |θ| / 2 ≤ h := by rw [hhdef]; exact hlow
      rw [h4]; linarith
    rw [if_pos hh₁, mul_one]
    have hgoal : 1 / (T * |θ|) ^ 3 ≤ (3 * x / T) ^ 3 * (1 / h ^ 3) := by
      have hT3 : (0:ℝ) < (T * |θ|) ^ 3 := by positivity
      rw [div_le_iff₀ hT3]
      have hrw : (3 * x / T) ^ 3 * (1 / h ^ 3) * (T * |θ|) ^ 3 = (3 * x * |θ| / h) ^ 3 := by
        field_simp
      rw [hrw]
      have h1 : (1:ℝ) ≤ 3 * x * |θ| / h := by
        rw [le_div_iff₀ hhpos]; linarith
      calc (1:ℝ) = 1 ^ 3 := by ring
        _ ≤ (3 * x * |θ| / h) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    rw [habs]
    exact hgoal
  · rw [if_neg hc]
    have h1 : (0:ℝ) ≤ (3 * x / T) ^ 3 := by positivity
    have h2 : (0:ℝ) ≤ 1 / h ^ 3 := by positivity
    have h3 : (0:ℝ) ≤ (if x * s / (2 * T) ≤ h then 1 else 0) := by
      by_cases h4 : x * s / (2 * T) ≤ h <;> simp [h4]
    exact mul_nonneg (mul_nonneg h1 h2) h3


/-! ## 5. The single-`p` far-window bound -/

lemma geom_eighth_le (M : ℕ) : ∑ j ∈ Finset.range M, ((1:ℝ)/8)^j ≤ 8/7 := by
  have h : ∀ M : ℕ, ∑ j ∈ Finset.range M, ((1:ℝ)/8)^j = 8/7 - (8/7)*((1:ℝ)/8)^M := by
    intro M
    induction M with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h M]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) M]

lemma inv_cube_factor (j : ℕ) (a : ℝ) (ha : 0 < a) :
    1 / ((2:ℝ)^j * a)^3 = (1/a^3) * ((1:ℝ)/8)^j := by
  have h2 : ((2:ℝ)^j)^3 = 8^j := by
    rw [← pow_mul]
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, Nat.mul_comm]
  rw [mul_pow, h2]
  have h8 : ((8:ℝ))^j ≠ 0 := by positivity
  have ha3 : a^3 ≠ 0 := by positivity
  rw [one_div_pow]
  field_simp

/-- **The far window at a single `p`.** -/
theorem farK_inner_le {α T s x Z : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hx : 0 < x) (hT : 0 < T)
    (hs : 1 ≤ s) (hsT : s ≤ T) (hZ : 1 ≤ Z) (hxZ : x ≤ Z)
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ q ∈ Q, nu α q ≤ Z) :
    ∑ q ∈ Q, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      ≤ 40000 * α⁻¹ * (Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)) / s^3
                        + Real.sqrt Z * (1 + Real.log Z) / T^3) := by
  classical
  have hs0 : (0:ℝ) ≤ s := by linarith
  have hlogZ : (0:ℝ) ≤ Real.log Z := Real.log_nonneg hZ
  have hlog2x : (0:ℝ) ≤ Real.log (2*x+1) := Real.log_nonneg (by linarith)
  set h₁ : ℝ := x * s / (2 * T) with hh₁
  have hh₁pos : 0 < h₁ := by rw [hh₁]; positivity
  have hmassZ : ∑ q ∈ Q, (nu α q) ^ (-(1/2:ℝ)) ≤ 128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z) :=
    mass_le hα hα1 hZ Q hQ
  set Qf : Finset (ℕ × ℕ) := Q.filter (fun q => ¬ |Real.log (nu α q) - Real.log x| < 1) with hQf
  set Qn : Finset (ℕ × ℕ) := Q.filter (fun q => |Real.log (nu α q) - Real.log x| < 1) with hQn
  have hpart : ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      + ∑ q ∈ Qn, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      = ∑ q ∈ Q, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x) := by
    rw [hQf, hQn, add_comm]
    exact Finset.sum_filter_add_sum_filter_not Q (fun q => |Real.log (nu α q) - Real.log x| < 1) _
  rw [← hpart]
  -- ## (a) the far-ratio part
  have hfar : ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      ≤ (1/T^3) * (128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z)) := by
    have h1 : ∀ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
        ≤ (nu α q) ^ (-(1/2:ℝ)) * (1/T^3) := by
      intro q hq
      have hθ : 1 ≤ |Real.log (nu α q) - Real.log x| := by
        have h2 : q ∈ Q.filter (fun q => ¬ |Real.log (nu α q) - Real.log x| < 1) := by rwa [← hQf]
        exact not_lt.mp (Finset.mem_filter.mp h2).2
      exact mul_le_mul_of_nonneg_left (farK_le_far hT hθ)
        (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
    have h2 : ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) * (1/T^3)
        = (1/T^3) * ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    have h3 : ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) ≤ 128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun i _ _ => Real.rpow_nonneg (le_of_lt (nu_pos hα i)) _)) hmassZ
      rw [hQf]; exact Finset.filter_subset _ _
    calc ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
        ≤ ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) * (1/T^3) := Finset.sum_le_sum h1
      _ = (1/T^3) * ∑ q ∈ Qf, (nu α q) ^ (-(1/2:ℝ)) := h2
      _ ≤ (1/T^3) * (128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  -- ## (b) the near-ratio part, split at `h ≥ x`
  set Qnh : Finset (ℕ × ℕ) := Qn.filter (fun q => x ≤ |nu α q - x|) with hQnh
  set Qnl : Finset (ℕ × ℕ) := Qn.filter (fun q => ¬ x ≤ |nu α q - x|) with hQnl
  have hpart2 : ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      + ∑ q ∈ Qnl, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      = ∑ q ∈ Qn, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x) := by
    rw [hQnh, hQnl]
    exact Finset.sum_filter_add_sum_filter_not Qn (fun q => x ≤ |nu α q - x|) _
  rw [← hpart2]
  -- membership conversions
  have hQfmem : ∀ q, q ∈ Qf ↔ q ∈ Q ∧ ¬ |Real.log (nu α q) - Real.log x| < 1 := by
    intro q; rw [hQf, Finset.mem_filter]
  have hQnmem : ∀ q, q ∈ Qn ↔ q ∈ Q ∧ |Real.log (nu α q) - Real.log x| < 1 := by
    intro q; rw [hQn, Finset.mem_filter]
  have hQnhmem : ∀ q, q ∈ Qnh ↔ q ∈ Q ∧ |Real.log (nu α q) - Real.log x| < 1 ∧ x ≤ |nu α q - x| := by
    intro q; simp only [hQnh, hQn, Finset.mem_filter, and_assoc]
  have hQnlmem : ∀ q, q ∈ Qnl ↔ q ∈ Q ∧ |Real.log (nu α q) - Real.log x| < 1 ∧ ¬ x ≤ |nu α q - x| := by
    intro q; simp only [hQnl, hQn, Finset.mem_filter, and_assoc]
  -- (b1) `h ≥ x`
  have hnh : ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      ≤ (27/T^3) * (128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z)) := by
    have hkey1 : (3*x/T)^3 * (1/x^3) = 27 / T^3 := by
      field_simp
      ring
    have h1 : ∀ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
        ≤ (nu α q) ^ (-(1/2:ℝ)) * (27/T^3) := by
      intro q hq
      obtain ⟨hqQ, hθ, hhx⟩ := hQnhmem q |>.mp hq
      have hθ' : |Real.log (nu α q) - Real.log x| < 1 := hθ
      have hpt := farK_le_near hα hx hT hs0 hθ'
      rw [← hh₁] at hpt
      have hind : (if x * s / (2 * T) ≤ |nu α q - x| then (1:ℝ) else 0) ≤ 1 := by
        by_cases h4 : x * s / (2 * T) ≤ |nu α q - x| <;> simp [h4]
      have hx3 : (0:ℝ) < x^3 := by positivity
      have hinv : 1 / |nu α q - x| ^ 3 ≤ 1 / x^3 :=
        one_div_le_one_div_of_le hx3 (pow_le_pow_left₀ (le_of_lt hx) hhx 3)
      have hA : (0:ℝ) ≤ (3*x/T)^3 := by positivity
      have hu : (0:ℝ) ≤ 1 / |nu α q - x| ^ 3 := by positivity
      calc (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
          ≤ (nu α q) ^ (-(1/2:ℝ)) * ((3*x/T)^3 * (1 / |nu α q - x| ^ 3)
              * (if x * s / (2*T) ≤ |nu α q - x| then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
        _ ≤ (nu α q) ^ (-(1/2:ℝ)) * ((3*x/T)^3 * (1 / |nu α q - x| ^ 3)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
            calc (3*x/T)^3 * (1 / |nu α q - x| ^ 3) * (if x * s / (2*T) ≤ |nu α q - x| then 1 else 0)
                ≤ (3*x/T)^3 * (1 / |nu α q - x| ^ 3) * 1 := by
                  apply mul_le_mul_of_nonneg_left hind (by positivity)
              _ = (3*x/T)^3 * (1 / |nu α q - x| ^ 3) := by ring
        _ ≤ (nu α q) ^ (-(1/2:ℝ)) * ((3*x/T)^3 * (1 / x^3)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
            exact mul_le_mul_of_nonneg_left hinv hA
        _ = (nu α q) ^ (-(1/2:ℝ)) * (27/T^3) := by rw [hkey1]
    have h2 : ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) * (27/T^3)
        = (27/T^3) * ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    have h3 : ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) ≤ 128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun i _ _ => Real.rpow_nonneg (le_of_lt (nu_pos hα i)) _)) hmassZ
      intro q hq
      exact (hQnhmem q).mp hq |>.1
    calc ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
        ≤ ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) * (27/T^3) := Finset.sum_le_sum h1
      _ = (27/T^3) * ∑ q ∈ Qnh, (nu α q) ^ (-(1/2:ℝ)) := h2
      _ ≤ (27/T^3) * (128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  -- (b2) `h < x`: dyadic shelling
  set n : ℕ := ⌈2 * T / s⌉₊ with hn
  set M : ℕ := Nat.log 2 n + 1 with hMdef
  have hnge : 2 * T / s ≤ (n : ℝ) := Nat.le_ceil _
  have hMbig : 2 * T / s < (2:ℝ) ^ M := by
    have h1 : n < 2 ^ (Nat.log 2 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : ((n : ℝ)) < ((2:ℕ) ^ (Nat.log 2 n).succ : ℕ) := by exact_mod_cast h1
    have h3 : (((2:ℕ) ^ (Nat.log 2 n).succ : ℕ) : ℝ) = (2:ℝ) ^ M := by
      rw [hMdef, show Nat.log 2 n + 1 = (Nat.log 2 n).succ from rfl]
      push_cast
      ring
    rw [h3] at h2
    linarith
  have hxM : x / h₁ < 2 ^ M := by
    have h2 : x / h₁ = 2 * T / s := by
      rw [hh₁]; field_simp
    rw [h2]; exact hMbig
  have hnl : ∑ q ∈ Qnl, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
      ≤ (216/s^3) * (128 * α⁻¹ * Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)) * (8/7)) := by
    have hpt : ∀ q ∈ Qnl, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
        ≤ (3*x/T)^3 * ((nu α q) ^ (-(1/2:ℝ)) *
            (1 / |nu α q - x| ^ 3 * (if h₁ ≤ |nu α q - x| then 1 else 0))) := by
      intro q hq
      obtain ⟨-, hθ, -⟩ := hQnlmem q |>.mp hq
      have hptn := farK_le_near hα hx hT hs0 hθ
      rw [← hh₁] at hptn
      calc (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
          ≤ (nu α q) ^ (-(1/2:ℝ)) * ((3*x/T)^3 * (1 / |nu α q - x| ^ 3)
              * (if h₁ ≤ |nu α q - x| then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hptn (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
        _ = (3*x/T)^3 * ((nu α q) ^ (-(1/2:ℝ)) *
              (1 / |nu α q - x| ^ 3 * (if h₁ ≤ |nu α q - x| then 1 else 0))) := by ring
    have hshell : ∀ q ∈ Qnl, (nu α q) ^ (-(1/2:ℝ)) *
          (1 / |nu α q - x| ^ 3 * (if h₁ ≤ |nu α q - x| then 1 else 0))
        ≤ (nu α q) ^ (-(1/2:ℝ)) *
          ∑ j ∈ Finset.range M, (1 / ((2 : ℝ) ^ j * h₁) ^ 3) *
            (if |nu α q - x| < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0) := by
      intro q hq
      obtain ⟨-, -, hlt⟩ := hQnlmem q |>.mp hq
      have hqx : |nu α q - x| < x := lt_of_not_ge hlt
      have hqM : |nu α q - x| / h₁ < 2 ^ M := by
        have h1 : |nu α q - x| / h₁ < x / h₁ := div_lt_div_of_pos_right hqx hh₁pos
        linarith
      exact mul_le_mul_of_nonneg_left (inv_cube_indicator_le hh₁pos M hqM)
        (Real.rpow_nonneg (le_of_lt (nu_pos hα q)) _)
    have hswap : ∑ q ∈ Qnl, (nu α q) ^ (-(1/2:ℝ)) *
          ∑ j ∈ Finset.range M, (1 / ((2 : ℝ) ^ j * h₁) ^ 3) *
            (if |nu α q - x| < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0)
        = ∑ j ∈ Finset.range M, (1/h₁^3) * ((1:ℝ)/8)^j *
            ∑ q ∈ Qnl.filter (fun q => |nu α q - x| < (2:ℝ)^(j+1) * h₁),
              (nu α q) ^ (-(1/2:ℝ)) := by
      have s0 : ∀ q : ℕ × ℕ, (nu α q) ^ (-(1/2:ℝ)) *
            ∑ j ∈ Finset.range M, (1 / ((2 : ℝ) ^ j * h₁) ^ 3) *
              (if |nu α q - x| < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0)
          = ∑ j ∈ Finset.range M, (1 / ((2 : ℝ) ^ j * h₁) ^ 3) *
              ((nu α q) ^ (-(1/2:ℝ)) *
                (if |nu α q - x| < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0)) := by
        intro q
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      simp only [s0]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      simp only [Finset.sum_filter]
      rw [inv_cube_factor j h₁ hh₁pos]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hc : |nu α q - x| < (2:ℝ)^(j+1) * h₁
      · rw [if_pos hc, if_pos hc]; ring
      · rw [if_neg hc, if_neg hc]; ring
    have hshellmass : ∀ j ∈ Finset.range M,
        ∑ q ∈ Qnl.filter (fun q => |nu α q - x| < (2:ℝ)^(j+1) * h₁), (nu α q) ^ (-(1/2:ℝ))
          ≤ 128 * α⁻¹ * Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)) := by
      intro j hj
      apply mass_le hα hα1 (by linarith : (1:ℝ) ≤ 2*x+1)
      intro q hq
      have hq1 := (Finset.mem_filter.mp hq)
      obtain ⟨hqQ, -, hlt⟩ := hQnlmem q |>.mp hq1.1
      have hZq : nu α q ≤ Z := hQ q hqQ
      have hqx : |nu α q - x| < x := lt_of_not_ge hlt
      have h2 : nu α q - x ≤ |nu α q - x| := le_abs_self _
      nlinarith
    calc ∑ q ∈ Qnl, (nu α q) ^ (-(1/2:ℝ)) * farK T s (Real.log (nu α q) - Real.log x)
        ≤ ∑ q ∈ Qnl, (3*x/T)^3 * ((nu α q) ^ (-(1/2:ℝ)) *
            (1 / |nu α q - x| ^ 3 * (if h₁ ≤ |nu α q - x| then 1 else 0))) :=
          Finset.sum_le_sum hpt
      _ = (3*x/T)^3 * ∑ q ∈ Qnl, ((nu α q) ^ (-(1/2:ℝ)) *
            (1 / |nu α q - x| ^ 3 * (if h₁ ≤ |nu α q - x| then 1 else 0))) := by
          rw [Finset.mul_sum]
      _ ≤ (3*x/T)^3 * ∑ q ∈ Qnl, (nu α q) ^ (-(1/2:ℝ)) *
            ∑ j ∈ Finset.range M, (1 / ((2 : ℝ) ^ j * h₁) ^ 3) *
              (if |nu α q - x| < (2 : ℝ) ^ (j + 1) * h₁ then 1 else 0) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell) (by positivity)
      _ = (3*x/T)^3 * ∑ j ∈ Finset.range M, (1/h₁^3) * ((1:ℝ)/8)^j *
            ∑ q ∈ Qnl.filter (fun q => |nu α q - x| < (2:ℝ)^(j+1) * h₁),
              (nu α q) ^ (-(1/2:ℝ)) := by rw [hswap]
      _ ≤ (3*x/T)^3 * ∑ j ∈ Finset.range M, (1/h₁^3) * ((1:ℝ)/8)^j *
            (128 * α⁻¹ * Real.sqrt (2*x+1) * (1 + Real.log (2*x+1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left (hshellmass j hj)
          positivity
      _ = (3*x/T)^3 * ((1/h₁^3) * (128 * α⁻¹ * Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)))
            * ∑ j ∈ Finset.range M, ((1:ℝ)/8)^j) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
      _ ≤ (3*x/T)^3 * ((1/h₁^3) * (128 * α⁻¹ * Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)))
            * (8/7)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left (geom_eighth_le M)
          positivity
      _ = (216/s^3) * (128 * α⁻¹ * Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)) * (8/7)) := by
          have hk : (3*x/T)^3 * (1/h₁^3) = 216/s^3 := by
            rw [hh₁]; field_simp; ring
          rw [← hk]; ring
  -- ## (c) the arithmetic
  set NZ : ℝ := α⁻¹ * (Real.sqrt Z * (1 + Real.log Z)) / T^3 with hNZ
  set NX : ℝ := α⁻¹ * (Real.sqrt (2*x+1) * (1 + Real.log (2*x+1))) / s^3 with hNX
  have hZS : (0:ℝ) ≤ Real.sqrt Z * (1 + Real.log Z) :=
    mul_nonneg (Real.sqrt_nonneg Z) (by linarith)
  have hXS : (0:ℝ) ≤ Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hNZ0 : 0 ≤ NZ := by
    rw [hNZ]
    exact div_nonneg (mul_nonneg (by positivity) hZS) (by positivity)
  have hNX0 : 0 ≤ NX := by
    rw [hNX]
    exact div_nonneg (mul_nonneg (by positivity) hXS) (by positivity)
  have eZ : (1/T^3) * (128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z)) = 128 * NZ := by
    rw [hNZ]; field_simp
  have eZ2 : (27/T^3) * (128 * α⁻¹ * Real.sqrt Z * (1 + Real.log Z)) = 3456 * NZ := by
    rw [hNZ]; field_simp; norm_num
  have eX : (216/s^3) * (128 * α⁻¹ * Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)) * (8/7))
      = (216 * (8/7) * 128) * NX := by
    rw [hNX]; field_simp
  have hfin : (216:ℝ) * (8/7) * 128 ≤ 40000 := by norm_num
  have hZcoef : (128:ℝ) + 3456 ≤ 40000 := by norm_num
  have hgoal : 40000 * α⁻¹ * (Real.sqrt (2*x+1) * (1 + Real.log (2*x+1)) / s^3
      + Real.sqrt Z * (1 + Real.log Z) / T^3) = 40000 * (NX + NZ) := by
    rw [hNX, hNZ]; field_simp
  rw [eZ] at hfar
  rw [eZ2] at hnh
  rw [eX] at hnl
  rw [hgoal]
  nlinarith [hfar, hnh, hnl, hNZ0, hNX0, hfin, hZcoef]

/-! ## 6. The far window as a double sum over the two boxes -/

lemma nu_rpow_neg_half (α : ℝ) (hα : 0 < α) (p : ℕ × ℕ) :
    (nu α p) ^ (-(1/2:ℝ)) = 1 / Real.sqrt (nu α p) := by
  rw [show nu α p = nstar α p.1 * nstar α p.2 from rfl,
    Real.mul_rpow (le_of_lt (nstar_pos hα p.1)) (le_of_lt (nstar_pos hα p.2)),
    nstar_rpow_neg_half α hα p.1, nstar_rpow_neg_half α hα p.2, one_div, one_div,
    ← mul_inv, ← Real.sqrt_mul (le_of_lt (nstar_pos hα p.1)), one_div]

/-- `ν_p^{-1/2}·√(2ν_p+1) ≤ 3/α`. -/
lemma nu_weight_mul_sqrt_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (p : ℕ × ℕ) :
    (nu α p) ^ (-(1/2:ℝ)) * Real.sqrt (2 * nu α p + 1) ≤ 3 / α := by
  have hpn : (0:ℝ) < nu α p := nu_pos hα p
  have hαs : α * α ≤ nu α p := alpha_sq_le_nu (le_of_lt hα) p
  have hspos : (0:ℝ) < Real.sqrt (nu α p) := Real.sqrt_pos.mpr hpn
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  have hsq : α ^ 2 * (2 * nu α p + 1) ≤ 9 * nu α p := by
    have h1 : α ^ 2 * nu α p ≤ 1 * nu α p := mul_le_mul_of_nonneg_right hα2 (le_of_lt hpn)
    have h2 : α ^ 2 ≤ nu α p := by linarith [hαs, sq_nonneg α]
    nlinarith
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hkey : Real.sqrt (2 * nu α p + 1) ≤ (3 / α) * Real.sqrt (nu α p) := by
    have h1 : Real.sqrt (α ^ 2 * (2 * nu α p + 1)) ≤ Real.sqrt (9 * nu α p) :=
      Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq (le_of_lt hα), Real.sqrt_mul (by norm_num), h9] at h1
    rw [show (3 / α) * Real.sqrt (nu α p) = 3 * Real.sqrt (nu α p) / α by ring, le_div_iff₀ hα]
    calc Real.sqrt (2 * nu α p + 1) * α = α * Real.sqrt (2 * nu α p + 1) := by ring
      _ ≤ 3 * Real.sqrt (nu α p) := h1
  rw [nu_rpow_neg_half α hα p, one_div, mul_comm (Real.sqrt (nu α p))⁻¹, ← div_eq_mul_inv,
    div_le_iff₀ hspos]
  calc Real.sqrt (2 * nu α p + 1) ≤ (3 / α) * Real.sqrt (nu α p) := hkey
    _ = 3 / α * Real.sqrt (nu α p) := rfl

end D4
