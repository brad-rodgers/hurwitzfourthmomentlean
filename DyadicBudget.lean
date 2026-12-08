import Dyadic
import Lemma7Tool
open Real
set_option linter.unusedVariables false

namespace D4

/-!
# T4 — the dyadic budget summation

`dyadic_budget_sum` is the purely arithmetic/logarithmic summation estimate of the
`NearCollisionSum` campaign: the sum over the dyadic windows of the per-window
Lemma 7 cost is dominated by `4096 * C * (1 + U₀ (log U₀)^2) * (1 + C₀ δ_T (log T)^2)`.

The proof splits the per-window cost into four pieces using
`max (xₖ) (yₖ) * max (P) (Qₖ) ≤ (xₖ + yₖ) * (P + Qₖ)`, and bounds the four
resulting sums by
`8 P C₀ δ_T`, `1024 C₀ δ_T (log T)^2`, `4 P` and `160` respectively.
-/

/-! ## Basic numeric facts about `delta T` and `cutN T` -/

lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
  rwa [Real.log_exp] at h

lemma one_le_log_of_three_le {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T :=
  le_trans one_le_log_three (Real.log_le_log (by norm_num) hT)

lemma delta_nonneg {T : ℝ} (hT : 3 ≤ T) : 0 ≤ delta T := le_of_lt (delta_pos (by linarith : (1:ℝ) < T))

lemma delta_le_one {T : ℝ} (hT : 3 ≤ T) : delta T ≤ 1 := by
  unfold delta
  have h1 : (1 : ℝ) ≤ Real.log T := one_le_log_of_three_le hT
  calc (Real.log T) ^ (-(1 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num)
    _ = 1 := Real.one_rpow _

lemma delta_le_sixth {α T C₀ : ℝ} (hT : 3 ≤ T) (hα1 : α ≤ 1) (hC₀ : 1 ≤ C₀)
    (h6 : 6 * C₀ * delta T ≤ α) : delta T ≤ 1 / 6 := by
  have h0 := delta_nonneg hT
  have h1 : 6 * delta T ≤ 6 * C₀ * delta T := by nlinarith
  linarith

lemma six_rpow_four : (6 : ℝ) ^ (4 : ℝ) = 1296 := by
  norm_num

lemma log_ge_of_delta_le {T : ℝ} (hT : 3 ≤ T) (h : delta T ≤ 1 / 6) :
    1296 ≤ Real.log T := by
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hδ : delta T = ((Real.log T) ^ (1 / 4 : ℝ))⁻¹ := by
    unfold delta
    rw [← Real.rpow_neg (le_of_lt hL)]
  have h2 : ((Real.log T) ^ (1 / 4 : ℝ))⁻¹ ≤ (6 : ℝ)⁻¹ := by
    have h' := h
    rw [hδ] at h'
    simpa using h'
  have h3 : (6 : ℝ) ≤ (Real.log T) ^ (1 / 4 : ℝ) :=
    (inv_le_inv₀ (Real.rpow_pos_of_pos hL _) (by norm_num : (0 : ℝ) < 6)).mp h2
  have h5 : (6 : ℝ) ^ (4 : ℝ) ≤ ((Real.log T) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
  have h6 : ((Real.log T) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = Real.log T := by
    rw [← Real.rpow_mul (le_of_lt hL), show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  have h7 := six_rpow_four
  linarith [h5, h6, h7]

lemma log_cutN_le_log {T : ℝ} (hT : 3 ≤ T) : Real.log (cutN T) ≤ Real.log T := by
  have h1 : Real.log (cutN T) = Real.log (delta T) + Real.log T := by
    unfold cutN
    exact Real.log_mul (ne_of_gt (delta_pos (by linarith : (1:ℝ) < T))) (by linarith)
  have h2 : Real.log (delta T) ≤ 0 :=
    Real.log_nonpos (le_of_lt (delta_pos (by linarith : (1:ℝ) < T))) (delta_le_one hT)
  linarith

/-- From `2^J ≤ 4 · cutN T` and `log T ≥ 4`: `((J : ℝ) + 2) · log 2 ≤ 2 log T`. -/
lemma J_add_two_mul_log_two_le {T : ℝ} (hT : 3 ≤ T) (hL : 4 ≤ Real.log T) {J : ℕ}
    (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T) :
    ((J : ℝ) + 2) * Real.log 2 ≤ 2 * Real.log T := by
  have hN := cutN_pos (by linarith : (1:ℝ) < T)
  have h1 : Real.log ((2 : ℝ) ^ J) ≤ Real.log (4 * cutN T) :=
    Real.log_le_log (by positivity) hJ2
  rw [Real.log_pow] at h1
  have h2 : Real.log (4 * cutN T) = 2 * Real.log 2 + Real.log (cutN T) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hN), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  have h3 : Real.log (cutN T) ≤ Real.log T := log_cutN_le_log hT
  have h4 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h5 : ((J : ℝ) + 2) * Real.log 2 = (J : ℝ) * Real.log 2 + 2 * Real.log 2 := by ring
  have h6 : 2 * Real.log 2 ≤ 2 := by linarith
  linarith


/-! ## The three dyadic sums used in the budget -/

/-- `∑_{k ≤ J} 2 / 2^k ≤ 4`. -/
lemma sum_two_div_two_pow (J : ℕ) : ∑ k ∈ Finset.range (J + 1), (2 / (2 : ℝ) ^ k) ≤ 4 := by
  have h1 : ∀ k : ℕ, (2 / (2 : ℝ) ^ k) = 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [one_div_pow, one_div, div_eq_mul_inv]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.mul_sum]
  have hg : ∑ i ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2) ^ (J + 1)) := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    field_simp
    ring
  rw [hg]
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ (J + 1) := by positivity
  nlinarith

/-- `∑_{k ≤ J} 2^k (k+2)^2 ≤ 2^{J+1} (J+2)^2` (the sum is dominated by its top term). -/
lemma two_pow_mul_sq_sum (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), (2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2
      ≤ (2 : ℝ) ^ (J + 1) * ((J : ℝ) + 2) ^ 2 := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hcast : (((n + 1 : ℕ)) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
    rw [hcast]
    have h2 : (2 : ℝ) ^ ((n + 1) + 1) = 2 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    rw [h2]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
    have e1 : (2 : ℝ) ^ (n + 1) * (((n : ℝ) + 2) ^ 2 + ((n : ℝ) + 3) ^ 2)
        ≤ (2 : ℝ) ^ (n + 1) * (2 * ((n : ℝ) + 3) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hpos
      nlinarith
    nlinarith [ih, e1, hpos]

/-- Telescoping: `∑_{k<n} (1/(k+1) - 1/(k+2)) = 1 - 1/(n+1)`. -/
lemma telesc_inv (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
      = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `∑_{k ≤ J} (k+2)^{-8} ≤ 1`. -/
lemma sum_inv_eight_le_one (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), (1 / ((k : ℝ) + 2) ^ 8) ≤ 1 := by
  have key : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 8
      ≤ (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro k
    have hstep : (1 : ℝ) / ((k : ℝ) + 2) ^ 8 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hA : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) ^ 8 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have heq : (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
        = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      field_simp
      ring
    rw [heq] at hstep
    exact hstep
  calc ∑ k ∈ Finset.range (J + 1), (1 : ℝ) / ((k : ℝ) + 2) ^ 8
      ≤ ∑ k ∈ Finset.range (J + 1), ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum (fun k _ => key k)
    _ = 1 - 1 / ((J : ℝ) + 2) := by
        rw [telesc_inv (J + 1)]
        push_cast
        ring_nf
    _ ≤ 1 := by
        have h : (0 : ℝ) ≤ 1 / ((J : ℝ) + 2) := by positivity
        linarith

/-- `1 / (log 2)^8 ≤ 20`. -/
lemma inv_log_two_pow_eight_le_twenty : 1 / (Real.log 2) ^ 8 ≤ 20 := by
  have h2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : (1 / 20 : ℝ) ≤ (0.693 : ℝ) ^ 8 := by norm_num
  have h4 : (0.693 : ℝ) ^ 8 ≤ (Real.log 2) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
  have h5 : (0 : ℝ) < (Real.log 2) ^ 8 := pow_pos (Real.log_pos (by norm_num)) 8
  rw [div_le_iff₀ h5]
  nlinarith [h3, h4]


/-! ## The per-window cost and its four pieces -/

/-- The per-window cost of the dyadic budget sum. -/
noncomputable def budgetTerm (T C₀ U₀ C : ℝ) (k : ℕ) : ℝ :=
  (2 / (2 : ℝ) ^ k) *
    (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T))
        ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))))
      * (max U₀ ((2 : ℝ) ^ (k + 2))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2)

/-- First piece: the `min` weight times `U₀ (log U₀)^2`. -/
noncomputable def bt1 (T C₀ U₀ : ℝ) (k : ℕ) : ℝ :=
  (2 / (2 : ℝ) ^ k) *
    (((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T)) * (U₀ * (Real.log U₀) ^ 2))

/-- Second piece: the `min` weight times `2^(k+2) (log 2^(k+2))^2`. -/
noncomputable def bt2 (T C₀ U₀ : ℝ) (k : ℕ) : ℝ :=
  (2 / (2 : ℝ) ^ k) *
    (((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T)) *
      ((2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2))

/-- Third piece: the `(log)^{-10}` weight times `U₀ (log U₀)^2`. -/
noncomputable def bt3 (T C₀ U₀ : ℝ) (k : ℕ) : ℝ :=
  (2 / (2 : ℝ) ^ k) *
    ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) * (U₀ * (Real.log U₀) ^ 2))

/-- Fourth piece: the `(log)^{-10}` weight times `2^(k+2) (log 2^(k+2))^2`. -/
noncomputable def bt4 (T C₀ U₀ : ℝ) (k : ℕ) : ℝ :=
  (2 / (2 : ℝ) ^ k) *
    ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) *
      ((2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2))

/-- `max x y * (M (log M)^2) ≤ x P + x Q + y P + y Q` when `M (log M)^2 ≤ P + Q`. -/
lemma term_le_four {a C x y M P Q : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hM : 0 ≤ M) (hMQ : M * (Real.log M) ^ 2 ≤ P + Q) :
    a * (C * max x y * M * (Real.log M) ^ 2)
      ≤ C * (a * (x * P) + a * (x * Q) + a * (y * P) + a * (y * Q)) := by
  have hmain : max x y * (M * (Real.log M) ^ 2) ≤ x * P + x * Q + y * P + y * Q := by
    have h1 : max x y ≤ x + y := max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hx)
    have h2 : 0 ≤ M * (Real.log M) ^ 2 := mul_nonneg hM (sq_nonneg _)
    have h3 : (0 : ℝ) ≤ x + y := by linarith
    have h4 : max x y * (M * (Real.log M) ^ 2) ≤ (x + y) * (P + Q) := mul_le_mul h1 hMQ h2 h3
    nlinarith [h4]
  have hstep : a * (C * (max x y * (M * (Real.log M) ^ 2)))
      ≤ a * (C * (x * P + x * Q + y * P + y * Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain hC) ha
  have e1 : a * (C * max x y * M * (Real.log M) ^ 2)
      = a * (C * (max x y * (M * (Real.log M) ^ 2))) := by ring
  have e2 : C * (a * (x * P) + a * (x * Q) + a * (y * P) + a * (y * Q))
      = a * (C * (x * P + x * Q + y * P + y * Q)) := by ring
  rw [e1, e2]
  exact hstep

/-- The pointwise bound `budgetTerm ≤ C * (bt1 + bt2 + bt3 + bt4)`. -/
lemma budgetTerm_le {T C₀ U₀ C : ℝ} (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀) (hU₀ : 3 ≤ U₀)
    (hC : 0 ≤ C) (k : ℕ) :
    budgetTerm T C₀ U₀ C k
      ≤ C * (bt1 T C₀ U₀ k + bt2 T C₀ U₀ k + bt3 T C₀ U₀ k + bt4 T C₀ U₀ k) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hU₀0 : (0 : ℝ) ≤ U₀ := by linarith
  have hx : 0 ≤ (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T) :=
    mul_nonneg (div_nonneg (by linarith) (le_of_lt hT0))
      (le_min (by positivity) (le_of_lt (by have h := cutN_pos (by linarith : (1:ℝ) < T); linarith)))
  have hM0 : (0 : ℝ) < max U₀ ((2 : ℝ) ^ (k + 2)) :=
    lt_of_lt_of_le (by linarith : (0 : ℝ) < U₀) (le_max_left _ _)
  have hM : (0 : ℝ) ≤ max U₀ ((2 : ℝ) ^ (k + 2)) := le_of_lt hM0
  have hM1 : (1 : ℝ) < max U₀ ((2 : ℝ) ^ (k + 2)) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_trans hU₀ (le_max_left _ _))
  have hy : 0 ≤ (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) :=
    Real.rpow_nonneg (le_of_lt (Real.log_pos hM1)) _
  have hP0 : (0 : ℝ) ≤ U₀ * (Real.log U₀) ^ 2 := mul_nonneg hU₀0 (sq_nonneg _)
  have hQ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hMQ : max U₀ ((2 : ℝ) ^ (k + 2)) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2
      ≤ U₀ * (Real.log U₀) ^ 2
        + (2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2 := by
    rcases max_cases U₀ ((2 : ℝ) ^ (k + 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; linarith
    · rw [h1]; linarith
  have h := term_le_four (a := 2 / (2 : ℝ) ^ k) (C := C)
    (x := (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T))
    (y := (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)))
    (M := max U₀ ((2 : ℝ) ^ (k + 2)))
    (P := U₀ * (Real.log U₀) ^ 2)
    (Q := (2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2)
    (by positivity) hC hx hy hM hMQ
  simpa only [budgetTerm, bt1, bt2, bt3, bt4] using h


/-! ## Elementary algebra for powers of `2` and logarithms -/

lemma two_pow_shift (k : ℕ) : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
  rw [pow_add]; norm_num; ring

lemma two_div_pow_mul_shift (k : ℕ) : (2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k + 2) = 8 := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [two_pow_shift]
  field_simp
  ring

lemma two_div_pow_mul_sq_shift (k : ℕ) :
    (2 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2)) = 32 * (2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [two_pow_shift]
  field_simp
  ring

lemma log_two_pow_sq (k : ℕ) :
    (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2 = ((k : ℝ) + 2) ^ 2 * (Real.log 2) ^ 2 := by
  rw [Real.log_pow]; push_cast; ring

lemma log_two_pow_pos (k : ℕ) : 0 < Real.log ((2 : ℝ) ^ (k + 2)) := by
  apply Real.log_pos
  have h : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := two_pow_shift k
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [h]; nlinarith

lemma log_two_pow_eq (k : ℕ) : Real.log ((2 : ℝ) ^ (k + 2)) = ((k : ℝ) + 2) * Real.log 2 := by
  rw [Real.log_pow]; push_cast; ring

lemma rpow_neg_ten_mul_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-(10 : ℝ)) * x ^ 2 = x ^ (-(8 : ℝ)) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
  norm_num

lemma rpow_neg_eight_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x * y) ^ (-(8 : ℝ)) = (1 / x ^ 8) * (1 / y ^ 8) := by
  have hxy : (0 : ℝ) < x * y := mul_pos hx hy
  have h1 : (x * y) ^ (-(8 : ℝ)) = ((x * y) ^ (8 : ℝ))⁻¹ := Real.rpow_neg (le_of_lt hxy) 8
  have h2 : (x * y) ^ (8 : ℝ) = (x * y) ^ 8 := Real.rpow_natCast (x * y) 8
  rw [h1, h2, mul_pow, mul_inv]
  ring

lemma bt2_algebra (k : ℕ) (c : ℝ) :
    (2 / (2 : ℝ) ^ k) * ((c * (2 : ℝ) ^ (k + 2)) *
        ((2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2))
      = c * (32 * (Real.log 2) ^ 2) * ((2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2) := by
  rw [log_two_pow_sq]
  have hA : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := two_pow_shift k
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hA]
  field_simp
  ring

/-- `∑ bt1 ≤ 8 (U₀ (log U₀)^2) C₀ delta T`. -/
lemma sum_bt1_le {T C₀ U₀ : ℝ} (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀) (hU₀ : 3 ≤ U₀) (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), bt1 T C₀ U₀ k
      ≤ 8 * (U₀ * (Real.log U₀) ^ 2) * C₀ * delta T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hcoef : (0 : ℝ) ≤ C₀ / T := div_nonneg (by linarith) (le_of_lt hT0)
  have hP0 : (0 : ℝ) ≤ U₀ * (Real.log U₀) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hN0 : (0 : ℝ) ≤ 2 * cutN T := by have h := cutN_pos (by linarith : (1:ℝ) < T); linarith
  have hK0 : (0 : ℝ) ≤ (C₀ / T) * (2 * cutN T) * (U₀ * (Real.log U₀) ^ 2) :=
    mul_nonneg (mul_nonneg hcoef hN0) hP0
  have hk : ∀ k ∈ Finset.range (J + 1), bt1 T C₀ U₀ k
      ≤ (2 / (2 : ℝ) ^ k) * ((C₀ / T) * (2 * cutN T) * (U₀ * (Real.log U₀) ^ 2)) := by
    intro k _
    have h1 : (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T) ≤ (C₀ / T) * (2 * cutN T) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hcoef
    have h2 : (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T) * (U₀ * (Real.log U₀) ^ 2)
        ≤ ((C₀ / T) * (2 * cutN T)) * (U₀ * (Real.log U₀) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 hP0
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k by positivity)
    simpa only [bt1] using h3
  calc ∑ k ∈ Finset.range (J + 1), bt1 T C₀ U₀ k
      ≤ ∑ k ∈ Finset.range (J + 1),
          (2 / (2 : ℝ) ^ k) * ((C₀ / T) * (2 * cutN T) * (U₀ * (Real.log U₀) ^ 2)) :=
        Finset.sum_le_sum hk
    _ = (∑ k ∈ Finset.range (J + 1), (2 / (2 : ℝ) ^ k)) *
          ((C₀ / T) * (2 * cutN T) * (U₀ * (Real.log U₀) ^ 2)) := by
        rw [Finset.sum_mul]
    _ ≤ 4 * ((C₀ / T) * (2 * cutN T) * (U₀ * (Real.log U₀) ^ 2)) :=
        mul_le_mul_of_nonneg_right (sum_two_div_two_pow J) hK0
    _ = 8 * (U₀ * (Real.log U₀) ^ 2) * C₀ * delta T := by
        unfold cutN
        field_simp
        ring

/-- `∑ bt2 ≤ 1024 C₀ delta T (log T)^2`. -/
lemma sum_bt2_le {T C₀ U₀ : ℝ} (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀) {J : ℕ}
    (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T) (hL : ((J : ℝ) + 2) * Real.log 2 ≤ 2 * Real.log T) :
    ∑ k ∈ Finset.range (J + 1), bt2 T C₀ U₀ k
      ≤ 1024 * C₀ * delta T * (Real.log T) ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hcoef : (0 : ℝ) ≤ C₀ / T := div_nonneg (by linarith) (le_of_lt hT0)
  have hL2 : (0 : ℝ) ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hk : ∀ k ∈ Finset.range (J + 1), bt2 T C₀ U₀ k
      ≤ (C₀ / T) * (32 * (Real.log 2) ^ 2) * ((2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2) := by
    intro k _
    have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by positivity
    have h1 : (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T) ≤ (C₀ / T) * (2 : ℝ) ^ (k + 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hcoef
    have hQ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2 :=
      mul_nonneg hA0 (sq_nonneg _)
    have h2 : (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T) *
          ((2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2)
        ≤ ((C₀ / T) * (2 : ℝ) ^ (k + 2)) *
          ((2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 hQ0
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k by positivity)
    have h4 : bt2 T C₀ U₀ k
        ≤ (2 / (2 : ℝ) ^ k) * (((C₀ / T) * (2 : ℝ) ^ (k + 2)) *
          ((2 : ℝ) ^ (k + 2) * (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2)) := by
      simpa only [bt2] using h3
    rw [bt2_algebra] at h4
    exact h4
  have hsq : (((J : ℝ) + 2) * Real.log 2) ^ 2 ≤ (2 * Real.log T) ^ 2 :=
    pow_le_pow_left₀ (show (0 : ℝ) ≤ ((J : ℝ) + 2) * Real.log 2 by
      have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
      nlinarith [hJ0, hL2]) hL 2
  have hT1 : (0 : ℝ) < 2 * Real.log T := by
    have h := one_le_log_of_three_le hT
    linarith
  calc ∑ k ∈ Finset.range (J + 1), bt2 T C₀ U₀ k
      ≤ ∑ k ∈ Finset.range (J + 1),
          (C₀ / T) * (32 * (Real.log 2) ^ 2) * ((2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2) :=
        Finset.sum_le_sum hk
    _ = (C₀ / T) * (32 * (Real.log 2) ^ 2) *
          ∑ k ∈ Finset.range (J + 1), ((2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (C₀ / T) * (32 * (Real.log 2) ^ 2) *
          ((2 : ℝ) ^ (J + 1) * ((J : ℝ) + 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left (two_pow_mul_sq_sum J)
        positivity
    _ = (C₀ / T) * 64 * ((2 : ℝ) ^ J * (((J : ℝ) + 2) * Real.log 2) ^ 2) := by
        rw [pow_succ]; ring
    _ ≤ (C₀ / T) * 64 * ((2 : ℝ) ^ J * (2 * Real.log T) ^ 2) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (C₀ / T) * 64)
        apply mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ (C₀ / T) * 64 * ((4 * cutN T) * (2 * Real.log T) ^ 2) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (C₀ / T) * 64)
        exact mul_le_mul_of_nonneg_right hJ2 (by positivity)
    _ = 1024 * C₀ * delta T * (Real.log T) ^ 2 := by
        unfold cutN
        field_simp
        ring

/-- `∑ bt3 ≤ 4 U₀ (log U₀)^2`. -/
lemma sum_bt3_le {T U₀ C₀ : ℝ} (hT : 3 ≤ T) (hU₀ : 3 ≤ U₀) (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), bt3 T C₀ U₀ k ≤ 4 * (U₀ * (Real.log U₀) ^ 2) := by
  have hU₀0 : (0 : ℝ) ≤ U₀ := by linarith
  have hP0 : (0 : ℝ) ≤ U₀ * (Real.log U₀) ^ 2 := mul_nonneg hU₀0 (sq_nonneg _)
  have hL₀1 : 1 ≤ Real.log U₀ := one_le_log_of_three_le hU₀
  have hkey : ∀ k : ℕ, bt3 T C₀ U₀ k
      ≤ (2 / (2 : ℝ) ^ k) * (U₀ * (Real.log U₀) ^ 2) := by
    intro k
    have hpos : (1 : ℝ) ≤ Real.log (max U₀ ((2 : ℝ) ^ (k + 2))) := by
      have h1 : Real.log U₀ ≤ Real.log (max U₀ ((2 : ℝ) ^ (k + 2))) :=
        Real.log_le_log (by linarith) (le_max_left _ _)
      linarith
    have hy1 : (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) ≤ 1 := by
      calc (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))
          ≤ (1 : ℝ) ^ (-(10 : ℝ)) := Real.rpow_le_rpow_of_nonpos zero_lt_one hpos (by norm_num)
        _ = 1 := Real.one_rpow _
    have h1 : (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) * (U₀ * (Real.log U₀) ^ 2)
        ≤ (U₀ * (Real.log U₀) ^ 2) := by
      simpa using mul_le_mul_of_nonneg_right hy1 hP0
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k by positivity)
    simpa only [bt3] using h2
  calc ∑ k ∈ Finset.range (J + 1), bt3 T C₀ U₀ k
      ≤ ∑ k ∈ Finset.range (J + 1), (2 / (2 : ℝ) ^ k) * (U₀ * (Real.log U₀) ^ 2) :=
        Finset.sum_le_sum (fun k _ => hkey k)
    _ = (∑ k ∈ Finset.range (J + 1), (2 / (2 : ℝ) ^ k)) * (U₀ * (Real.log U₀) ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ 4 * (U₀ * (Real.log U₀) ^ 2) :=
        mul_le_mul_of_nonneg_right (sum_two_div_two_pow J) hP0

/-- `∑ bt4 ≤ 160`. -/
lemma sum_bt4_le {T U₀ C₀ : ℝ} (hT : 3 ≤ T) (hU₀ : 3 ≤ U₀) (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), bt4 T C₀ U₀ k ≤ 160 := by
  have hkey : ∀ k : ℕ, bt4 T C₀ U₀ k
      ≤ 8 * ((1 / ((k : ℝ) + 2) ^ 8) * (1 / (Real.log 2) ^ 8)) := by
    intro k
    have hA : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := two_pow_shift k
    have hlogA : 0 < Real.log ((2 : ℝ) ^ (k + 2)) := log_two_pow_pos k
    have hAk0 : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    have hlogM : Real.log ((2 : ℝ) ^ (k + 2)) ≤ Real.log (max U₀ ((2 : ℝ) ^ (k + 2))) :=
      Real.log_le_log hAk0 (le_max_right _ _)
    have step2 : (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) *
          (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2
        ≤ (Real.log ((2 : ℝ) ^ (k + 2))) ^ (-(8 : ℝ)) := by
      have h1 : (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))
          ≤ (Real.log ((2 : ℝ) ^ (k + 2))) ^ (-(10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hlogA hlogM (by norm_num)
      have h3 : (0 : ℝ) ≤ (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2 := sq_nonneg _
      calc (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) *
            (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2
          ≤ (Real.log ((2 : ℝ) ^ (k + 2))) ^ (-(10 : ℝ)) *
            (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2 := mul_le_mul_of_nonneg_right h1 h3
        _ = (Real.log ((2 : ℝ) ^ (k + 2))) ^ (-(8 : ℝ)) := rpow_neg_ten_mul_sq hlogA
    have hb : bt4 T C₀ U₀ k
        = 8 * ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ)) *
            (Real.log ((2 : ℝ) ^ (k + 2))) ^ 2) := by
      simp only [bt4]
      have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hA]
      field_simp
      ring
    have step3 : bt4 T C₀ U₀ k ≤ 8 * (Real.log ((2 : ℝ) ^ (k + 2))) ^ (-(8 : ℝ)) := by
      rw [hb]
      exact mul_le_mul_of_nonneg_left step2 (by norm_num)
    have step4 : (Real.log ((2 : ℝ) ^ (k + 2))) ^ (-(8 : ℝ))
        = (1 / ((k : ℝ) + 2) ^ 8) * (1 / (Real.log 2) ^ 8) := by
      rw [log_two_pow_eq]
      exact rpow_neg_eight_mul (by positivity : (0 : ℝ) < (k : ℝ) + 2)
        (Real.log_pos (by norm_num) : (0 : ℝ) < Real.log 2)
    calc bt4 T C₀ U₀ k ≤ 8 * (Real.log ((2 : ℝ) ^ (k + 2))) ^ (-(8 : ℝ)) := step3
      _ = 8 * ((1 / ((k : ℝ) + 2) ^ 8) * (1 / (Real.log 2) ^ 8)) := by rw [step4]
  calc ∑ k ∈ Finset.range (J + 1), bt4 T C₀ U₀ k
      ≤ ∑ k ∈ Finset.range (J + 1), 8 * ((1 / ((k : ℝ) + 2) ^ 8) * (1 / (Real.log 2) ^ 8)) :=
        Finset.sum_le_sum (fun k _ => hkey k)
    _ = (∑ k ∈ Finset.range (J + 1), (1 / ((k : ℝ) + 2) ^ 8)) *
          (8 * (1 / (Real.log 2) ^ 8)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ ≤ 1 * (8 * (1 / (Real.log 2) ^ 8)) := by
        apply mul_le_mul_of_nonneg_right (sum_inv_eight_le_one J)
        have h := inv_log_two_pow_eight_le_twenty
        have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have h3 : (0 : ℝ) < 1 / (Real.log 2) ^ 8 := by positivity
        nlinarith
    _ ≤ 160 := by
        have h := inv_log_two_pow_eight_le_twenty
        have h3 : (0 : ℝ) < 1 / (Real.log 2) ^ 8 := by
          have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        nlinarith


/-! ## The summation theorem -/

theorem budget_sum_aux {α T C₀ U₀ C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀) (h6 : 6 * C₀ * delta T ≤ α)
    (hU₀ : 3 ≤ U₀) (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α) (hC : 0 < C)
    (J : ℕ) (hJ1 : 2 * cutN T ≤ (2 : ℝ) ^ J) (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T) :
    ∑ k ∈ Finset.range (J + 1), budgetTerm T C₀ U₀ C k
      ≤ 4096 * C * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hL4 : 4 ≤ Real.log T :=
    le_trans (by norm_num) (log_ge_of_delta_le hT (delta_le_sixth hT hα1 hC₀ h6))
  have hU₀0 : (0 : ℝ) ≤ U₀ := by linarith
  have hC0 : (0 : ℝ) ≤ C := le_of_lt hC
  have hδ0 : (0 : ℝ) ≤ delta T := delta_nonneg hT
  have hP0 : (0 : ℝ) ≤ U₀ * (Real.log U₀) ^ 2 := mul_nonneg hU₀0 (sq_nonneg _)
  have hX0 : (0 : ℝ) ≤ C₀ * delta T * (Real.log T) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hδ0) (sq_nonneg _)
  -- termwise reduction
  have hstep1 : ∑ k ∈ Finset.range (J + 1), budgetTerm T C₀ U₀ C k
      ≤ C * (∑ k ∈ Finset.range (J + 1), bt1 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt2 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt3 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt4 T C₀ U₀ k) := by
    calc ∑ k ∈ Finset.range (J + 1), budgetTerm T C₀ U₀ C k
        ≤ ∑ k ∈ Finset.range (J + 1),
            C * (bt1 T C₀ U₀ k + bt2 T C₀ U₀ k + bt3 T C₀ U₀ k + bt4 T C₀ U₀ k) :=
          Finset.sum_le_sum (fun k _ => budgetTerm_le hT hC₀ hU₀ hC0 k)
      _ = C * ∑ k ∈ Finset.range (J + 1),
            (bt1 T C₀ U₀ k + bt2 T C₀ U₀ k + bt3 T C₀ U₀ k + bt4 T C₀ U₀ k) := by
          rw [Finset.mul_sum]
      _ = C * (∑ k ∈ Finset.range (J + 1), bt1 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt2 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt3 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt4 T C₀ U₀ k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the four bounds
  have s1 := sum_bt1_le (T := T) (C₀ := C₀) (U₀ := U₀) hT hC₀ hU₀ J
  have s2 := sum_bt2_le (T := T) (C₀ := C₀) (U₀ := U₀) hT hC₀ hJ2
    (J_add_two_mul_log_two_le hT hL4 hJ2)
  have s3 := sum_bt3_le (T := T) (U₀ := U₀) (C₀ := C₀) hT hU₀ J
  have s4 := sum_bt4_le (T := T) (U₀ := U₀) (C₀ := C₀) hT hU₀ J
  have hcomb : C * (∑ k ∈ Finset.range (J + 1), bt1 T C₀ U₀ k
        + ∑ k ∈ Finset.range (J + 1), bt2 T C₀ U₀ k
        + ∑ k ∈ Finset.range (J + 1), bt3 T C₀ U₀ k
        + ∑ k ∈ Finset.range (J + 1), bt4 T C₀ U₀ k)
      ≤ C * (8 * (U₀ * (Real.log U₀) ^ 2) * C₀ * delta T
          + 1024 * C₀ * delta T * (Real.log T) ^ 2
          + 4 * (U₀ * (Real.log U₀) ^ 2) + 160) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    linarith
  -- the final constant chase
  have hLsq : (1 : ℝ) ≤ (Real.log T) ^ 2 := by nlinarith [hL4]
  have hcd : C₀ * delta T ≤ C₀ * delta T * (Real.log T) ^ 2 := by
    have h0 : (0 : ℝ) ≤ C₀ * delta T := mul_nonneg (by linarith) hδ0
    nlinarith [h0, hLsq]
  have hPX0 : (0 : ℝ) ≤ (U₀ * (Real.log U₀) ^ 2) * (C₀ * delta T * (Real.log T) ^ 2) :=
    mul_nonneg hP0 hX0
  have hmain : 8 * (U₀ * (Real.log U₀) ^ 2) * C₀ * delta T
        + 1024 * C₀ * delta T * (Real.log T) ^ 2
        + 4 * (U₀ * (Real.log U₀) ^ 2) + 160
      ≤ 4096 * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2) := by
    have h8 : 8 * (U₀ * (Real.log U₀) ^ 2) * C₀ * delta T
        ≤ 8 * ((U₀ * (Real.log U₀) ^ 2) * (C₀ * delta T * (Real.log T) ^ 2)) := by
      nlinarith [hcd, hP0]
    have h1p : (0 : ℝ) ≤ U₀ * (Real.log U₀) ^ 2 := hP0
    nlinarith [h8, hP0, hX0, hPX0]
  calc ∑ k ∈ Finset.range (J + 1), budgetTerm T C₀ U₀ C k
      ≤ C * (∑ k ∈ Finset.range (J + 1), bt1 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt2 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt3 T C₀ U₀ k
          + ∑ k ∈ Finset.range (J + 1), bt4 T C₀ U₀ k) := hstep1
    _ ≤ C * (8 * (U₀ * (Real.log U₀) ^ 2) * C₀ * delta T
          + 1024 * C₀ * delta T * (Real.log T) ^ 2
          + 4 * (U₀ * (Real.log U₀) ^ 2) + 160) := hcomb
    _ ≤ C * (4096 * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmain hC0
    _ = 4096 * C * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2) := by
        ring

/-- **T4 — `dyadic_budget_sum`**: the sum over the dyadic windows of the per-window
Lemma 7 cost is at most `4096 C (1 + U₀ (log U₀)^2) (1 + C₀ δ_T (log T)^2)`. -/
theorem dyadic_budget_sum {α T C₀ U₀ C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀) (h6 : 6 * C₀ * delta T ≤ α)
    (hU₀ : 3 ≤ U₀) (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α) (hC : 0 < C)
    (J : ℕ) (hJ1 : 2 * cutN T ≤ (2 : ℝ) ^ J) (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T) :
    ∑ k ∈ Finset.range (J + 1),
        (2 / (2 : ℝ) ^ k) *
          (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * cutN T))
              ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))))
            * (max U₀ ((2 : ℝ) ^ (k + 2))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2)
      ≤ 4096 * C * (1 + U₀ * (Real.log U₀) ^ 2) * (1 + C₀ * delta T * (Real.log T) ^ 2) :=
  budget_sum_aux hα hα1 hT hC₀ h6 hU₀ hU₀α hC J hJ1 hJ2

end D4
