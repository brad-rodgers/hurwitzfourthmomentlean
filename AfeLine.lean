import AfeShift
import AfeDualVertical
import AfeFE
import AfeChiRatio

/-!
# AFE, piece P10 (part 1): the two integrals on the line `Re w = c`

Let `s = 1/2 + it` and `c < −1/2`.

* `Dint α t M w = χ(s)² P(1−s−w,−α)² M^{−w} MΦ(w)`, where `P(z,a) = expZeta a z`.
* `chi_sq_DualDP_eq`: `χ(s)² DualDP α M t = −(1/2π) ∫ Dint(c+iτ) dτ`.  This is P5 with
  `σ = −c` and the substitution `τ ↦ −τ`.
* `norm_Fint_sub_Dint`: for `c ∈ [−3/4, −1/2)`, `t ≥ 2` and `NM = (t/2π)²`,
  `‖Fint(c+iτ) − Dint(c+iτ)‖ ≤ K (N^c + M^{−c}) (1+τ²)⁷ ‖MΦ(c+iτ)‖ / t`.

  In the middle range `|τ| ≤ √t` (with `t ≥ 16`) this uses the functional equation (P7) and
  `χ(s+w) ≈ χ(s)(t/2π)^{−w}` (P8).  Elsewhere crude bounds suffice.
-/

open Complex HurwitzZeta Real MeasureTheory Filter

noncomputable section

namespace D4.AFE

/-- `Zc r = ∑ 1/n^r`, a bound for `|expZeta a z|` on `Re z = r > 1`. -/
def Zc (r : ℝ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ r

lemma Zc_nonneg (r : ℝ) : 0 ≤ Zc r :=
  tsum_nonneg fun n => by have := Real.rpow_nonneg n.cast_nonneg r; positivity

lemma norm_expZeta_le (a : ℝ) {z : ℂ} (hz : 1 < z.re) : ‖expZeta a z‖ ≤ Zc z.re := by
  have h := hasSum_expZeta_of_one_lt_re a hz
  have hs := summable_norm_expZeta_terms a hz
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
  unfold Zc
  congr 1
  funext n
  exact norm_expZeta_term a n (by linarith)

/-- The dual integrand. -/
def Dint (α t M : ℝ) (w : ℂ) : ℂ :=
  chi (1 / 2 + t * I) ^ 2 * expZeta (-α : ℝ) (1 - (1 / 2 + t * I) - w) ^ 2 * (M : ℂ) ^ (-w)
    * MPhi w

lemma re_dual_arg (t c τ : ℝ) : (1 - (1 / 2 + t * I) - ((c : ℂ) + τ * I)).re = 1 / 2 - c := by
  simp; ring

lemma norm_expZeta_dual (a t : ℝ) {c : ℝ} (hc : c < -1 / 2) (τ : ℝ) :
    ‖expZeta a (1 - (1 / 2 + t * I) - ((c : ℂ) + τ * I))‖ ≤ Zc (1 / 2 - c) := by
  have h := norm_expZeta_le a (z := 1 - (1 / 2 + t * I) - ((c : ℂ) + τ * I))
    (by rw [re_dual_arg]; linarith)
  rwa [re_dual_arg] at h

lemma norm_Dint_line (α t : ℝ) {M : ℝ} (hM : 0 < M) {c : ℝ} (hc : c < -1 / 2) (τ : ℝ) :
    ‖Dint α t M (c + τ * I)‖ ≤ Zc (1 / 2 - c) ^ 2 * M ^ (-c) * ‖MPhi (c + τ * I)‖ := by
  unfold Dint
  have hP := norm_expZeta_dual (-α) t hc τ
  have hMw : ‖(M : ℂ) ^ (-((c : ℂ) + τ * I))‖ = M ^ (-c) := by
    rw [norm_cpow_eq_rpow_re_of_pos hM]
    simp
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_chi_critical, hMw, one_pow, one_mul]
  have := Real.rpow_nonneg hM.le (-c)
  gcongr

lemma continuous_Dint_line (α t : ℝ) {M : ℝ} (hM : 0 < M) {c : ℝ} (hc : c < -1 / 2) :
    Continuous fun τ : ℝ => Dint α t M (c + τ * I) := by
  unfold Dint
  have hc0 : c ≠ 0 := by intro h; linarith
  have hP : Continuous fun τ : ℝ =>
      expZeta (-α : ℝ) (1 - (1 / 2 + t * I) - ((c : ℂ) + τ * I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hne : (1 - (1 / 2 + t * I) - ((c : ℂ) + τ * I)) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [re_dual_arg, one_re] at this
      linarith
    exact (differentiableAt_expZeta _ _ (Or.inl hne)).continuousAt.comp
      (f := fun τ : ℝ => 1 - (1 / 2 + t * I) - ((c : ℂ) + τ * I)) (by fun_prop)
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  refine ((continuous_const.mul (hP.pow 2)).mul ?_).mul (continuous_MPhi_vertical hc0)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hM')

lemma integrable_Dint_line (α t : ℝ) {M : ℝ} (hM : 0 < M) {c : ℝ} (hc : c < -1 / 2) :
    Integrable fun τ : ℝ => Dint α t M (c + τ * I) := by
  have hc0 : c ≠ 0 := by intro h; linarith
  obtain ⟨C₁, hC₁0, hC₁⟩ := MPhi_vertical_bound hc0 1
  set D : ℝ := Zc (1 / 2 - c) ^ 2 * M ^ (-c) * C₁ with hD
  refine (integrable_inv_one_add_sq.const_mul D).mono'
    (continuous_Dint_line α t hM hc).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  have hMP : ‖MPhi (c + τ * I)‖ ≤ C₁ * (1 + τ ^ 2)⁻¹ := by
    have := hC₁ τ
    rw [pow_one] at this
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    exact this
  have hpre : 0 ≤ Zc (1 / 2 - c) ^ 2 * M ^ (-c) := by
    have := Real.rpow_nonneg hM.le (-c)
    positivity
  calc ‖Dint α t M (c + τ * I)‖
      ≤ Zc (1 / 2 - c) ^ 2 * M ^ (-c) * ‖MPhi (c + τ * I)‖ := norm_Dint_line α t hM hc τ
    _ ≤ Zc (1 / 2 - c) ^ 2 * M ^ (-c) * (C₁ * (1 + τ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hMP hpre
    _ = D * (1 + τ ^ 2)⁻¹ := by rw [hD]; ring

/-- **`χ(s)² DualDP` as an integral on the line `Re w = c`.** -/
theorem chi_sq_DualDP_eq (α : ℝ) {M : ℝ} (hM : 0 < M) (t : ℝ) {c : ℝ} (hc : c < -1 / 2) :
    chi (1 / 2 + t * I) ^ 2 * DualDP α M t
      = -(1 / (2 * π) * ∫ τ : ℝ, Dint α t M (c + τ * I)) := by
  rw [DualDP_eq_vertical α hM t (σ := -c) (by linarith)]
  have key : ∀ τ : ℝ, chi (1 / 2 + t * I) ^ 2 *
      (expZeta (-α : ℝ) (1 / 2 - t * I + (((-c : ℝ) : ℂ) + τ * I)) ^ 2
        * (M : ℂ) ^ (((-c : ℝ) : ℂ) + τ * I) * (-MPhi (-(((-c : ℝ) : ℂ) + τ * I))))
      = -Dint α t M (c + ((-τ : ℝ) : ℂ) * I) := by
    intro τ
    unfold Dint
    have e1 : (1 - (1 / 2 + t * I) - ((c : ℂ) + ((-τ : ℝ) : ℂ) * I))
        = 1 / 2 - t * I + (((-c : ℝ) : ℂ) + τ * I) := by push_cast; ring
    have e2 : -((c : ℂ) + ((-τ : ℝ) : ℂ) * I) = ((-c : ℝ) : ℂ) + τ * I := by push_cast; ring
    have e3 : -(((-c : ℝ) : ℂ) + τ * I) = (c : ℂ) + ((-τ : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1, e2, e3]
    ring
  have hneg : (∫ τ : ℝ, Dint α t M (c + ((-τ : ℝ) : ℂ) * I))
      = ∫ τ : ℝ, Dint α t M (c + (τ : ℂ) * I) :=
    integral_neg_eq_self (fun τ : ℝ => Dint α t M (c + (τ : ℂ) * I)) volume
  rw [mul_left_comm, ← integral_const_mul]
  simp_rw [key]
  rw [integral_neg, hneg]
  ring

/-- The algebraic core of the middle-range estimate:
`Z² − b²P² = (Z − AP)(Z + AP) + (A − b)(A + b)P²`. -/
lemma alg_bound {Z A b P Q : ℂ} {Y Zc K e r : ℝ} (hY : 0 ≤ Y) (hK : 0 ≤ K) (he0 : 0 ≤ e)
    (her : e ≤ r) (hr2 : r ≤ 2) (he1 : e ≤ 1) (hP : ‖P‖ ≤ Zc) (hQ : ‖Q‖ ≤ Zc) (hb : ‖b‖ = Y)
    (hAb : ‖A - b‖ ≤ K * Y * r) (hfe : ‖Z - A * P‖ ≤ 2 * e * ‖A‖ * ‖Q - P‖) :
    ‖Z ^ 2 - b ^ 2 * P ^ 2‖ ≤ (24 * (1 + 2 * K) ^ 2 + K * (2 + 2 * K)) * Zc ^ 2 * Y ^ 2 * r := by
  have hZc : 0 ≤ Zc := (norm_nonneg _).trans hP
  have hr0 : 0 ≤ r := he0.trans her
  set κ : ℝ := 1 + 2 * K with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; linarith
  have hA : ‖A‖ ≤ κ * Y := by
    have h1 : ‖A‖ ≤ ‖b‖ + ‖A - b‖ := by
      calc ‖A‖ = ‖b + (A - b)‖ := by ring_nf
        _ ≤ ‖b‖ + ‖A - b‖ := norm_add_le _ _
    have h2 : K * Y * r ≤ K * Y * 2 := mul_le_mul_of_nonneg_left hr2 (mul_nonneg hK hY)
    rw [hκ]; linarith
  have hQP : ‖Q - P‖ ≤ 2 * Zc := by
    have := norm_sub_le Q P
    linarith
  have hZAP : ‖Z - A * P‖ ≤ 4 * κ * Zc * Y * e := by
    calc ‖Z - A * P‖ ≤ 2 * e * ‖A‖ * ‖Q - P‖ := hfe
      _ ≤ 2 * e * (κ * Y) * (2 * Zc) := by
          gcongr
      _ = 4 * κ * Zc * Y * e := by ring
  have hAP : ‖A * P‖ ≤ κ * Y * Zc := by
    rw [norm_mul]
    exact mul_le_mul hA hP (norm_nonneg _) (mul_nonneg hκ0 hY)
  have hZpAP : ‖Z + A * P‖ ≤ 6 * κ * Zc * Y := by
    have h1 : ‖Z + A * P‖ ≤ ‖Z - A * P‖ + 2 * ‖A * P‖ := by
      calc ‖Z + A * P‖ = ‖(Z - A * P) + 2 * (A * P)‖ := by ring_nf
        _ ≤ ‖Z - A * P‖ + ‖2 * (A * P)‖ := norm_add_le _ _
        _ = ‖Z - A * P‖ + 2 * ‖A * P‖ := by rw [norm_mul]; norm_num
    have h2 : 4 * κ * Zc * Y * e ≤ 4 * κ * Zc * Y * 1 :=
      mul_le_mul_of_nonneg_left he1 (by positivity)
    linarith
  have hApb : ‖A + b‖ ≤ (2 + 2 * K) * Y := by
    have := norm_add_le A b
    rw [hb] at this
    have : (2 + 2 * K) * Y = κ * Y + Y := by rw [hκ]; ring
    linarith
  have hid : Z ^ 2 - b ^ 2 * P ^ 2 = (Z - A * P) * (Z + A * P) + (A - b) * (A + b) * P ^ 2 := by
    ring
  have h1 : ‖(Z - A * P) * (Z + A * P)‖ ≤ 24 * κ ^ 2 * Zc ^ 2 * Y ^ 2 * r := by
    rw [norm_mul]
    calc ‖Z - A * P‖ * ‖Z + A * P‖ ≤ (4 * κ * Zc * Y * e) * (6 * κ * Zc * Y) :=
          mul_le_mul hZAP hZpAP (norm_nonneg _) (by positivity)
      _ = 24 * κ ^ 2 * Zc ^ 2 * Y ^ 2 * e := by ring
      _ ≤ 24 * κ ^ 2 * Zc ^ 2 * Y ^ 2 * r := mul_le_mul_of_nonneg_left her (by positivity)
  have h2 : ‖(A - b) * (A + b) * P ^ 2‖ ≤ K * (2 + 2 * K) * Zc ^ 2 * Y ^ 2 * r := by
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖A - b‖ * ‖A + b‖ * ‖P‖ ^ 2 ≤ (K * Y * r) * ((2 + 2 * K) * Y) * Zc ^ 2 := by
          gcongr
      _ = K * (2 + 2 * K) * Zc ^ 2 * Y ^ 2 * r := by ring
  rw [hid]
  calc ‖(Z - A * P) * (Z + A * P) + (A - b) * (A + b) * P ^ 2‖
      ≤ ‖(Z - A * P) * (Z + A * P)‖ + ‖(A - b) * (A + b) * P ^ 2‖ := norm_add_le _ _
    _ ≤ 24 * κ ^ 2 * Zc ^ 2 * Y ^ 2 * r + K * (2 + 2 * K) * Zc ^ 2 * Y ^ 2 * r := add_le_add h1 h2
    _ = (24 * κ ^ 2 + K * (2 + 2 * K)) * Zc ^ 2 * Y ^ 2 * r := by ring

/-- The middle-range constant. -/
def Kmid (c : ℝ) : ℝ := (24 * (1 + 2 * chiK) ^ 2 + chiK * (2 + 2 * chiK)) * Zc (1 / 2 - c) ^ 2

lemma chiK_nonneg : 0 ≤ chiK := by unfold chiK; positivity

lemma Kmid_nonneg (c : ℝ) : 0 ≤ Kmid c := by
  unfold Kmid; have := chiK_nonneg; positivity

lemma sqrt_le_quarter {t : ℝ} (ht : 16 ≤ t) : Real.sqrt t ≤ t / 4 := by
  have h4 : 4 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
  have hs := Real.mul_self_sqrt (show 0 ≤ t by linarith)
  nlinarith

lemma sq_le_of_abs_le_sqrt {t τ : ℝ} (ht : 0 ≤ t) (hτ : |τ| ≤ Real.sqrt t) : τ ^ 2 ≤ t := by
  calc τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
    _ ≤ Real.sqrt t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hτ 2
    _ = t := Real.sq_sqrt ht

/-- **Middle range**: `|τ| ≤ √t`, `t ≥ 16`. -/
theorem norm_Fint_sub_Dint_middle {t : ℝ} (ht : 16 ≤ t) {c : ℝ} (hc1 : -1 ≤ c) (hc : c < -1 / 2)
    {τ : ℝ} (hτ : |τ| ≤ Real.sqrt t) (α : ℝ) {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hNM : N * M = (t / (2 * π)) ^ 2) :
    ‖Fint α t N (c + τ * I) - Dint α t M (c + τ * I)‖
      ≤ Kmid c * M ^ (-c) * ((1 + τ ^ 2) * ‖MPhi (c + τ * I)‖) / t := by
  have ht0 : 0 < t := by linarith
  set y : ℝ := t / (2 * π) with hy
  have hy0 : 0 < y := by positivity
  set w : ℂ := (c : ℂ) + τ * I with hw
  have hwre : w.re = c := by simp [hw]
  have hwim : w.im = τ := by simp [hw]
  set z : ℂ := 1 / 2 + t * I + w with hz
  have hzim : z.im = t + τ := by simp [hz, hw]
  set Z : ℂ := hurwitzZeta α z with hZ
  set A : ℂ := chi z with hA
  set P : ℂ := expZeta (-α : ℝ) (1 - z) with hP
  set Q : ℂ := expZeta α (1 - z) with hQ
  set Y : ℂ := (y : ℂ) ^ (-w) with hY
  set b : ℂ := chi (1 / 2 + t * I) * Y with hb
  set r : ℝ := (1 + τ ^ 2) / t with hr
  set e : ℝ := Real.exp (-π * z.im) with he
  -- the two integrands
  have hMw : (M : ℂ) ^ (-w) = Y * Y * (N : ℂ) ^ w := by
    have hlog : Real.log M = 2 * Real.log y - Real.log N := by
      have h1 := Real.log_mul hN.ne' hM.ne'
      rw [hNM, Real.log_pow] at h1
      push_cast at h1
      linarith
    rw [hY, ofReal_cpow_eq_exp hM, ofReal_cpow_eq_exp hy0, ofReal_cpow_eq_exp hN,
      ← Complex.exp_add, ← Complex.exp_add, hlog]
    congr 1
    push_cast
    ring
  have hF : Fint α t N w = Z ^ 2 * (N : ℂ) ^ w * MPhi w := rfl
  have hD : Dint α t M w = b ^ 2 * P ^ 2 * (N : ℂ) ^ w * MPhi w := by
    unfold Dint
    rw [show (1 - (1 / 2 + t * I) - w : ℂ) = 1 - z by rw [hz]; ring, hMw]
    rw [hb]
    ring
  have hdiff : Fint α t N w - Dint α t M w = (Z ^ 2 - b ^ 2 * P ^ 2) * (N : ℂ) ^ w * MPhi w := by
    rw [hF, hD]; ring
  -- norms
  have hNw : ‖(N : ℂ) ^ w‖ = N ^ c := by rw [norm_cpow_eq_rpow_re_of_pos hN, hwre]
  have hYn : ‖Y‖ = y ^ (-c) := by
    rw [hY, norm_cpow_eq_rpow_re_of_pos hy0, neg_re, hwre]
  have hbn : ‖b‖ = y ^ (-c) := by rw [hb, norm_mul, norm_chi_critical, one_mul, hYn]
  have hre1 : 1 < (1 - z).re := by simp [hz, hw]; linarith
  have hre2 : (1 - z).re = 1 / 2 - c := by simp [hz, hw]; ring
  have hPn : ‖P‖ ≤ Zc (1 / 2 - c) := by rw [← hre2]; exact norm_expZeta_le _ hre1
  have hQn : ‖Q‖ ≤ Zc (1 / 2 - c) := by rw [← hre2]; exact norm_expZeta_le _ hre1
  -- ranges
  have hτ2 : τ ^ 2 ≤ t := sq_le_of_abs_le_sqrt ht0.le hτ
  have hsq := sqrt_le_quarter ht
  have hτlow : -Real.sqrt t ≤ τ := (abs_le.1 hτ).1
  have hzim1 : 1 ≤ z.im := by rw [hzim]; linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have het : e ≤ 1 / t := by
    have h1 : e ≤ Real.exp (-t) := by
      rw [he]
      apply Real.exp_le_exp.2
      rw [hzim]
      have := Real.pi_gt_three
      nlinarith
    have h2 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h3 : Real.exp (-t) ≤ 1 / t := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le ht0 h2
    linarith
  have her : e ≤ r := by
    refine het.trans ?_
    rw [hr]
    exact div_le_div_of_nonneg_right (by nlinarith) ht0.le
  have hr2 : r ≤ 2 := by
    rw [hr, div_le_iff₀ ht0]; linarith
  have he1 : e ≤ 1 := by
    refine het.trans ?_
    rw [div_le_one ht0]; linarith
  have hAb : ‖A - b‖ ≤ chiK * y ^ (-c) * r := by
    have h := chi_ratio_general ht (w := w) (by rw [hwre, abs_le]; constructor <;> linarith)
      (by rw [hwim]; exact hτ)
    rw [hwre, hwim] at h
    calc ‖A - b‖ ≤ chiK * (t / (2 * π)) ^ (-c) * (1 + τ ^ 2) / t := h
      _ = chiK * y ^ (-c) * r := by rw [hy, hr]; ring
  have hfe : ‖Z - A * P‖ ≤ 2 * e * ‖A‖ * ‖Q - P‖ := fe_error_bound α hzim1
  have hcore := alg_bound (Real.rpow_nonneg hy0.le (-c)) chiK_nonneg he0 her hr2 he1 hPn hQn hbn
    hAb hfe
  -- assemble
  have hyy : y ^ (-c) * y ^ (-c) * N ^ c = M ^ (-c) := by
    rw [← Real.mul_rpow hy0.le hy0.le, show y * y = N * M by rw [hNM]; ring,
      Real.mul_rpow hN.le hM.le, Real.rpow_neg hN.le]
    field_simp
  rw [hdiff, norm_mul, norm_mul, hNw]
  have hm := norm_nonneg (MPhi w)
  have hNc := Real.rpow_nonneg hN.le c
  calc ‖Z ^ 2 - b ^ 2 * P ^ 2‖ * N ^ c * ‖MPhi w‖
      ≤ ((24 * (1 + 2 * chiK) ^ 2 + chiK * (2 + 2 * chiK)) * Zc (1 / 2 - c) ^ 2
          * (y ^ (-c)) ^ 2 * r) * N ^ c * ‖MPhi w‖ := by gcongr
    _ = Kmid c * (y ^ (-c) * y ^ (-c) * N ^ c) * ((1 + τ ^ 2) * ‖MPhi w‖) / t := by
        rw [hr, Kmid]; ring
    _ = Kmid c * M ^ (-c) * ((1 + τ ^ 2) * ‖MPhi w‖) / t := by rw [hyy]

/-- **Crude bound** on the line, valid for all `t ≥ 0` and `τ`. -/
lemma norm_Fint_sub_Dint_crude {α₀ Cζ : ℝ} (hζ : ZetaBd α₀ Cζ) (hCζ : 0 ≤ Cζ) {α : ℝ}
    (h1 : α₀ ≤ α) (h2 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) {N M : ℝ} (hN : 0 < N) (hM : 0 < M) {c : ℝ}
    (hc1 : -3 / 4 ≤ c) (hc : c < -1 / 2) (τ : ℝ) :
    ‖Fint α t N (c + τ * I) - Dint α t M (c + τ * I)‖
      ≤ (4 * Cζ ^ 2 * (3 + t) ^ 4 * N ^ c + Zc (1 / 2 - c) ^ 2 * M ^ (-c))
          * ((1 + τ ^ 2) ^ 2 * ‖MPhi (c + τ * I)‖) := by
  have hF := norm_Fint_line hζ hCζ h1 h2 ht hN (τ := τ) hc1 (by linarith) (Or.inl (by linarith))
  have hD := norm_Dint_line α t hM hc τ
  have hm := norm_nonneg (MPhi (c + τ * I))
  have hu : 1 ≤ (1 + τ ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
  have hD' : ‖Dint α t M (c + τ * I)‖
      ≤ Zc (1 / 2 - c) ^ 2 * M ^ (-c) * ((1 + τ ^ 2) ^ 2 * ‖MPhi (c + τ * I)‖) := by
    refine hD.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · nlinarith
    · have := Real.rpow_nonneg hM.le (-c); positivity
  calc ‖Fint α t N (c + τ * I) - Dint α t M (c + τ * I)‖
      ≤ ‖Fint α t N (c + τ * I)‖ + ‖Dint α t M (c + τ * I)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hF hD'
    _ = _ := by ring

/-- The constant in `norm_Fint_sub_Dint`. -/
def Kline (c Cζ : ℝ) : ℝ :=
  Kmid c + 16 * (4 * Cζ ^ 2 * 19 ^ 4) + 16 * Zc (1 / 2 - c) ^ 2

/-- **Pointwise bound on the line `Re w = c`**, for all `t ≥ 2`. -/
theorem norm_Fint_sub_Dint {α₀ Cζ : ℝ} (hζ : ZetaBd α₀ Cζ) (hCζ : 0 ≤ Cζ) {α : ℝ}
    (h1 : α₀ ≤ α) (h2 : α ≤ 1) {t : ℝ} (ht : 2 ≤ t) {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hNM : N * M = (t / (2 * π)) ^ 2) {c : ℝ} (hc1 : -3 / 4 ≤ c) (hc : c < -1 / 2) (τ : ℝ) :
    ‖Fint α t N (c + τ * I) - Dint α t M (c + τ * I)‖
      ≤ Kline c Cζ * (N ^ c + M ^ (-c)) * ((1 + τ ^ 2) ^ 7 * ‖MPhi (c + τ * I)‖) / t := by
  have ht0 : 0 < t := by linarith
  set D := ‖Fint α t N (c + τ * I) - Dint α t M (c + τ * I)‖ with hDdef
  set m := ‖MPhi (c + τ * I)‖ with hmdef
  set u : ℝ := 1 + τ ^ 2 with hudef
  set a : ℝ := N ^ c with hadef
  set bM : ℝ := M ^ (-c) with hbdef
  set Z2 : ℝ := Zc (1 / 2 - c) ^ 2 with hZ2
  set F4 : ℝ := 4 * Cζ ^ 2 with hF4
  have hm : 0 ≤ m := norm_nonneg _
  have hu1 : 1 ≤ u := by rw [hudef]; nlinarith
  have hu0 : 0 ≤ u := by linarith
  have ha : 0 ≤ a := Real.rpow_nonneg hN.le c
  have hb : 0 ≤ bM := Real.rpow_nonneg hM.le (-c)
  have hZ2n : 0 ≤ Z2 := by positivity
  have hF4n : 0 ≤ F4 := by positivity
  have hKm := Kmid_nonneg c
  set L : ℝ := u ^ 7 * m with hL
  have hL0 : 0 ≤ L := by positivity
  have huL : u * m ≤ L := by
    rw [hL]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 7 by norm_num)) hm
  have hu2L : u ^ 2 * m ≤ L := by
    rw [hL]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) hm
  set T : ℝ := (16 * F4 * 19 ^ 4 * a + 16 * Z2 * bM + Kmid c * bM) * L with hT
  have hTK : T ≤ Kline c Cζ * (a + bM) * L := by
    rw [hT]
    refine mul_le_mul_of_nonneg_right ?_ hL0
    have e : Kline c Cζ * (a + bM) = Kmid c * a + Kmid c * bM + 16 * F4 * 19 ^ 4 * a
        + 16 * F4 * 19 ^ 4 * bM + 16 * Z2 * a + 16 * Z2 * bM := by
      rw [Kline, hF4, hZ2]; ring
    rw [e]
    have := mul_nonneg hKm ha
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hF4n)
      (by norm_num : (0:ℝ) ≤ 19 ^ 4)) hb
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hZ2n) ha
    linarith
  have hcrude := norm_Fint_sub_Dint_crude hζ hCζ h1 h2 ht0.le hN hM hc1 hc τ
  rw [← hDdef, ← hmdef, ← hudef, ← hadef, ← hbdef, ← hZ2, ← hF4] at hcrude
  have hX : 0 ≤ u ^ 2 * m := by positivity
  suffices hDt : D * t ≤ T by
    rw [le_div_iff₀ ht0]
    exact hDt.trans hTK
  rcases le_or_gt t 16 with hsmall | hbig
  · -- small `t`
    have h34 : (3 + t) ^ 4 ≤ 19 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hA : F4 * (3 + t) ^ 4 * a + Z2 * bM ≤ F4 * 19 ^ 4 * a + Z2 * bM := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h34 hF4n) ha
      linarith
    have hA0 : 0 ≤ F4 * 19 ^ 4 * a + Z2 * bM := by positivity
    calc D * t ≤ ((F4 * (3 + t) ^ 4 * a + Z2 * bM) * (u ^ 2 * m)) * t :=
          mul_le_mul_of_nonneg_right hcrude ht0.le
      _ ≤ ((F4 * 19 ^ 4 * a + Z2 * bM) * L) * 16 := by
          apply mul_le_mul _ hsmall ht0.le (by positivity)
          exact mul_le_mul hA hu2L hX hA0
      _ ≤ T := by
          rw [hT]
          have := mul_nonneg (mul_nonneg hKm hb) hL0
          have e : (16 * F4 * 19 ^ 4 * a + 16 * Z2 * bM + Kmid c * bM) * L
              = (F4 * 19 ^ 4 * a + Z2 * bM) * L * 16 + Kmid c * bM * L := by ring
          rw [e]; linarith
  · rcases le_or_gt |τ| (Real.sqrt t) with hmid | htail
    · -- middle range
      have hmb := norm_Fint_sub_Dint_middle hbig.le (by linarith) hc hmid α hN hM hNM
      rw [← hDdef, ← hmdef, ← hudef, ← hbdef] at hmb
      have h' : D * t ≤ Kmid c * bM * (u * m) := by
        rw [le_div_iff₀ ht0] at hmb; exact hmb
      calc D * t ≤ Kmid c * bM * (u * m) := h'
        _ ≤ Kmid c * bM * L := mul_le_mul_of_nonneg_left huL (mul_nonneg hKm hb)
        _ ≤ T := by
            rw [hT]
            have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hF4n)
              (by norm_num : (0:ℝ) ≤ 19 ^ 4)) ha) hL0
            have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hZ2n) hb) hL0
            have e : (16 * F4 * 19 ^ 4 * a + 16 * Z2 * bM + Kmid c * bM) * L
                = 16 * F4 * 19 ^ 4 * a * L + 16 * Z2 * bM * L + Kmid c * bM * L := by ring
            rw [e]; linarith
    · -- tail
      have hsqrt0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have htu : t ≤ u := by
        have : t < τ ^ 2 := by
          calc t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht0.le).symm
            _ < |τ| ^ 2 := pow_lt_pow_left₀ htail hsqrt0 (by norm_num)
            _ = τ ^ 2 := sq_abs τ
        rw [hudef]; linarith
      have ht5 : t ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ ht0.le htu 5
      have h34 : (3 + t) ^ 4 ≤ (2 * t) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have hk1 : (3 + t) ^ 4 * t ≤ 16 * u ^ 5 := by
        calc (3 + t) ^ 4 * t ≤ (2 * t) ^ 4 * t := mul_le_mul_of_nonneg_right h34 ht0.le
          _ = 16 * t ^ 5 := by ring
          _ ≤ 16 * u ^ 5 := by linarith
      have hk2 : t ≤ u ^ 5 := by
        calc t ≤ u := htu
          _ = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ 5 := pow_le_pow_right₀ hu1 (by norm_num)
      have hA : (F4 * (3 + t) ^ 4 * a + Z2 * bM) * t ≤ (16 * F4 * a + Z2 * bM) * u ^ 5 := by
        have e1 : (F4 * (3 + t) ^ 4 * a + Z2 * bM) * t
            = F4 * a * ((3 + t) ^ 4 * t) + Z2 * bM * t := by ring
        have e2 : (16 * F4 * a + Z2 * bM) * u ^ 5 = F4 * a * (16 * u ^ 5) + Z2 * bM * u ^ 5 := by
          ring
        rw [e1, e2]
        exact add_le_add (mul_le_mul_of_nonneg_left hk1 (mul_nonneg hF4n ha))
          (mul_le_mul_of_nonneg_left hk2 (mul_nonneg hZ2n hb))
      calc D * t ≤ ((F4 * (3 + t) ^ 4 * a + Z2 * bM) * (u ^ 2 * m)) * t :=
            mul_le_mul_of_nonneg_right hcrude ht0.le
        _ = ((F4 * (3 + t) ^ 4 * a + Z2 * bM) * t) * (u ^ 2 * m) := by ring
        _ ≤ ((16 * F4 * a + Z2 * bM) * u ^ 5) * (u ^ 2 * m) := mul_le_mul_of_nonneg_right hA hX
        _ = (16 * F4 * a + Z2 * bM) * L := by rw [hL]; ring
        _ ≤ T := by
            rw [hT]
            refine mul_le_mul_of_nonneg_right ?_ hL0
            have h1 := mul_nonneg hF4n ha
            have h2 := mul_nonneg hZ2n hb
            have h3 := mul_nonneg hKm hb
            have e1 : 16 * F4 * 19 ^ 4 * a = 16 * 19 ^ 4 * (F4 * a) := by ring
            have e2 : 16 * F4 * a = 16 * (F4 * a) := by ring
            have e3 : 16 * Z2 * bM = 16 * (Z2 * bM) := by ring
            rw [e1, e2, e3]; linarith

end D4.AFE

#print axioms D4.AFE.integrable_Dint_line
#print axioms D4.AFE.chi_sq_DualDP_eq
#print axioms D4.AFE.norm_Fint_sub_Dint_middle
#print axioms D4.AFE.norm_Fint_sub_Dint
