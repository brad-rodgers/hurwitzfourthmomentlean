import Mathlib

/-!
# AFE, piece P8 (part 1): a ratio form of complex Stirling for `Γ`

For `Re z > 0`, `|Im z| ≥ 2` and `2‖w‖ ≤ |Im z|`:

`‖Γ(z − w)/Γ(z) · e^{w log z} − 1‖ ≤ B e^B`, with `B = 4(‖w‖² + ‖w‖)/|Im z|`  (`Gamma_ratio_bound`).

The proof uses Euler's product `GammaSeq` (Mathlib's `GammaSeq_tendsto_Gamma`) and no Stirling series.
* `GammaSeq(z−w,n)/GammaSeq(z,n) = n^{−w} ∏_{k≤n} (1 − w/(z+k))^{−1}`.
* Each factor is `exp(−log(1 − a_k))` with `a_k = w/(z+k)` and `‖a_k‖ ≤ 1/2`.
* `−log(1−a_k) = a_k + O(‖a_k‖²)`.
* `∑ 1/(z+k) = log(z+n+1) − log z + O(∑ ‖z+k‖^{−2})`, from the exact telescoping identity
  `log(z+k+1) = log(z+k) + log(1 + 1/(z+k))` (no branch crossing, as `Re z ≥ 0`).
* `∑_k ‖z+k‖^{−2} ≤ 4/|Im z|`, by comparison with a telescoping sum.
-/

open Complex Filter Topology Finset

noncomputable section

namespace D4.AFE

/-- `‖eˣ − 1‖ ≤ ‖x‖ e^{‖x‖}`. -/
lemma norm_cexp_sub_one_le_mul_exp (x : ℂ) : ‖cexp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 1
  simpa using h

/-- `‖log(1+a) − a‖ ≤ ‖a‖²` for `‖a‖ ≤ 1/2`. -/
lemma norm_log_one_add_sub_self_le_sq {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) :
    ‖log (1 + a) - a‖ ≤ ‖a‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := a) (by linarith)
  have hinv : (1 - ‖a‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hsq : 0 ≤ ‖a‖ ^ 2 := by positivity
  calc ‖log (1 + a) - a‖ ≤ ‖a‖ ^ 2 * (1 - ‖a‖)⁻¹ / 2 := h
    _ ≤ ‖a‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖a‖ ^ 2 := by ring

section

variable {z : ℂ}

lemma norm_add_nat_ge (k : ℕ) : |z.im| ≤ ‖z + k‖ := by
  calc |z.im| = |(z + k).im| := by simp
    _ ≤ ‖z + k‖ := Complex.abs_im_le_norm _

lemma sq_norm_add_nat_ge (hz : 0 ≤ z.re) (k : ℕ) :
    ((k : ℝ) + |z.im|) ^ 2 / 2 ≤ ‖z + k‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  nlinarith [sq_abs z.im, sq_nonneg ((k : ℝ) - |z.im|), mul_nonneg hz hk]

lemma one_div_sq_le_tele {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ 2 ≤ 1 / (x - 1 / 2) - 1 / (x + 1 / 2) := by
  have h1 : x - 1 / 2 ≠ 0 := by linarith
  have h2 : x + 1 / 2 ≠ 0 := by linarith
  rw [div_sub_div _ _ h1 h2, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith

/-- `∑_{k<n} ‖z+k‖^{−2} ≤ 4/|Im z|`. -/
lemma sum_one_div_sq_norm_le (hz : 0 ≤ z.re) (hT : 1 ≤ |z.im|) (n : ℕ) :
    ∑ k ∈ range n, 1 / ‖z + k‖ ^ 2 ≤ 4 / |z.im| := by
  set f : ℕ → ℝ := fun k => 1 / ((k : ℝ) + |z.im| - 1 / 2) with hf
  have hterm : ∀ k : ℕ, 1 / ‖z + k‖ ^ 2 ≤ 2 * (f k - f (k + 1)) := by
    intro k
    have h1 := sq_norm_add_nat_ge hz k
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hx : 1 ≤ (k : ℝ) + |z.im| := by linarith
    have h2 := one_div_sq_le_tele hx
    have hpos : 0 < ((k : ℝ) + |z.im|) ^ 2 := by positivity
    have hfk1 : f (k + 1) = 1 / ((k : ℝ) + |z.im| + 1 / 2) := by
      simp only [hf]
      push_cast
      ring_nf
    rw [hfk1]
    calc 1 / ‖z + k‖ ^ 2 ≤ 1 / (((k : ℝ) + |z.im|) ^ 2 / 2) :=
          one_div_le_one_div_of_le (by positivity) h1
      _ = 2 * (1 / ((k : ℝ) + |z.im|) ^ 2) := by field_simp
      _ ≤ 2 * (f k - 1 / ((k : ℝ) + |z.im| + 1 / 2)) := by
          simp only [hf]
          linarith
  have hfn : 0 ≤ f n := by
    simp only [hf]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    apply div_nonneg zero_le_one
    linarith
  calc ∑ k ∈ range n, 1 / ‖z + k‖ ^ 2 ≤ ∑ k ∈ range n, 2 * (f k - f (k + 1)) :=
        sum_le_sum fun k _ => hterm k
    _ = 2 * (f 0 - f n) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 2 * f 0 := by linarith
    _ = 2 / (|z.im| - 1 / 2) := by simp [hf]; ring
    _ ≤ 4 / |z.im| := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

lemma add_nat_ne_zero (hT : 0 < |z.im|) (k : ℕ) : z + k ≠ 0 := by
  intro h
  have := norm_add_nat_ge (z := z) k
  rw [h, norm_zero] at this
  linarith

/-- The telescoping step: `log(z+k+1) = log(z+k) + log(1 + 1/(z+k))`. -/
lemma log_add_nat_succ (hz : 0 ≤ z.re) (hT : 2 ≤ |z.im|) (k : ℕ) :
    log (z + ((k + 1 : ℕ) : ℂ)) = log (z + k) + log (1 + 1 / (z + k)) := by
  have hne : z + k ≠ 0 := add_nat_ne_zero (by linarith) k
  have hnorm : ‖1 / (z + k)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans hT (norm_add_nat_ge k))
  have hre : 0 < (1 + 1 / (z + k)).re := by
    have := Complex.abs_re_le_norm (1 / (z + k))
    rw [add_re, one_re]
    have := (abs_le.1 (this.trans hnorm)).1
    linarith
  have hne2 : 1 + 1 / (z + k) ≠ 0 := by
    intro h
    rw [h, zero_re] at hre
    exact lt_irrefl _ hre
  have hmul : (z + k) * (1 + 1 / (z + k)) = z + ((k + 1 : ℕ) : ℂ) := by
    rw [mul_add, mul_one, mul_one_div_cancel hne]
    push_cast
    ring
  rw [← hmul, (log_mul_eq_add_log_iff hne hne2).2]
  have h1 : |arg (z + k)| ≤ Real.pi / 2 := by
    rw [abs_arg_le_pi_div_two_iff, add_re, natCast_re]
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have h2 : |arg (1 + 1 / (z + k))| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have := Real.pi_pos
  constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2, (abs_lt.1 h2).1, (abs_lt.1 h2).2]

lemma sum_log_one_add (hz : 0 ≤ z.re) (hT : 2 ≤ |z.im|) (n : ℕ) :
    ∑ k ∈ range n, log (1 + 1 / (z + k)) = log (z + n) - log z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, log_add_nat_succ hz hT n]
    ring

end

/-- `GammaSeq(z−w,n)/GammaSeq(z,n) = n^{−w} ∏_{k≤n} (z+k)/(z−w+k)`. -/
lemma GammaSeq_ratio (z w : ℂ) {n : ℕ} (hn : n ≠ 0) (hzw : ∀ k : ℕ, z - w + k ≠ 0)
    (hz : ∀ k : ℕ, z + k ≠ 0) :
    GammaSeq (z - w) n / GammaSeq z n
      = (n : ℂ) ^ (-w) * ∏ k ∈ range (n + 1), ((z + k) / (z - w + k)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hP1 : ∏ k ∈ range (n + 1), (z - w + k) ≠ 0 := prod_ne_zero_iff.2 fun k _ => hzw k
  have hP2 : ∏ k ∈ range (n + 1), (z + k) ≠ 0 := prod_ne_zero_iff.2 fun k _ => hz k
  have hnz : (n : ℂ) ^ z ≠ 0 := by
    rw [cpow_def_of_ne_zero hn']
    exact exp_ne_zero _
  have hnw : (n : ℂ) ^ w ≠ 0 := by
    rw [cpow_def_of_ne_zero hn']
    exact exp_ne_zero _
  have hfac : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  unfold GammaSeq
  rw [cpow_sub _ _ hn', cpow_neg, prod_div_distrib]
  field_simp

lemma factor_eq_exp {z w : ℂ} {k : ℕ} (hne : z + k ≠ 0) (ha : ‖w / (z + k)‖ < 1) :
    (z + k) / (z - w + k) = cexp (-log (1 + -(w / (z + k)))) := by
  have h1 : 1 + -(w / (z + k)) = (z - w + k) / (z + k) := by
    field_simp
    ring
  have h2 : 1 + -(w / (z + k)) ≠ 0 := by
    intro h
    have : w / (z + k) = 1 := by linear_combination -h
    rw [this, norm_one] at ha
    exact lt_irrefl _ ha
  rw [exp_neg, exp_log h2, h1, inv_div]

/-- `log(z + n + 1) − log n → 0`. -/
lemma tendsto_log_add_sub_log (z : ℂ) :
    Tendsto (fun n : ℕ => log (z + ((n + 1 : ℕ) : ℂ)) - log n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 + (z + 1) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (z + 1)).const_add (1 : ℂ)
  have h2 : Tendsto (fun n : ℕ => log (1 + (z + 1) / n)) atTop (𝓝 0) := by
    have := (continuousAt_clog (x := 1) (by simp [slitPlane])).tendsto.comp h1
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop ⌈‖z‖ + 1⌉₊] with n hn hn2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hne : 1 + (z + 1) / n ≠ 0 := by
    intro h
    have hnr : ‖z‖ + 1 < n := by
      have := Nat.lt_of_ceil_lt hn2
      linarith
    have h' : (z + 1) / n = -1 := by linear_combination h
    have : ‖(z + 1) / n‖ = 1 := by rw [h', norm_neg, norm_one]
    rw [norm_div, Complex.norm_natCast, div_eq_one_iff_eq hnpos.ne'] at this
    have := norm_add_le z 1
    rw [norm_one] at this
    linarith
  have hmul : (z + ((n + 1 : ℕ) : ℂ)) = ((n : ℝ) : ℂ) * (1 + (z + 1) / n) := by
    push_cast
    field_simp
    ring
  rw [hmul, log_ofReal_mul hnpos hne, ← natCast_log]
  push_cast
  ring

/-- **`Γ`-ratio (complex Stirling, ratio form).**  For `Re z > 0`, `|Im z| ≥ 2` and
`2‖w‖ ≤ |Im z|`, `‖Γ(z−w)/Γ(z) · e^{w log z} − 1‖ ≤ B e^B` with `B = 4(‖w‖²+‖w‖)/|Im z|`. -/
theorem Gamma_ratio_bound {z w : ℂ} (hz : 0 < z.re) (hT : 2 ≤ |z.im|)
    (hw : 2 * ‖w‖ ≤ |z.im|) :
    ‖Gamma (z - w) / Gamma z * cexp (w * log z) - 1‖
      ≤ 4 * (‖w‖ ^ 2 + ‖w‖) / |z.im| * Real.exp (4 * (‖w‖ ^ 2 + ‖w‖) / |z.im|) := by
  set T := |z.im| with hTdef
  set B := 4 * (‖w‖ ^ 2 + ‖w‖) / T with hB
  have hT0 : 0 < T := by linarith
  have hnorm : ∀ k : ℕ, T ≤ ‖z + k‖ := fun k => norm_add_nat_ge k
  have hne : ∀ k : ℕ, z + k ≠ 0 := add_nat_ne_zero hT0
  have hnpos : ∀ k : ℕ, 0 < ‖z + k‖ := fun k => lt_of_lt_of_le hT0 (hnorm k)
  have ha : ∀ k : ℕ, ‖w / (z + k)‖ ≤ 1 / 2 := by
    intro k
    rw [norm_div, div_le_iff₀ (hnpos k)]
    linarith [hnorm k]
  have hzw : ∀ k : ℕ, z - w + k ≠ 0 := by
    intro k h
    have h1 : w / (z + k) = 1 := by
      rw [div_eq_one_iff_eq (hne k)]
      linear_combination -h
    have := ha k
    rw [h1, norm_one] at this
    norm_num at this
  have hsum : ∀ n : ℕ, ∑ k ∈ range n, 1 / ‖z + k‖ ^ 2 ≤ 4 / T :=
    sum_one_div_sq_norm_le hz.le (by linarith)
  -- the exponent
  let Y : ℕ → ℂ := fun n =>
    -w * log n + ∑ k ∈ range (n + 1), -log (1 + -(w / (z + k))) + w * log z
  have hseq : ∀ n : ℕ, n ≠ 0 →
      GammaSeq (z - w) n / GammaSeq z n * cexp (w * log z) = cexp (Y n) := by
    intro n hn
    rw [GammaSeq_ratio z w hn hzw hne,
      prod_congr rfl (fun k _ => factor_eq_exp (hne k) (by linarith [ha k])),
      ← exp_sum, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn), ← exp_add, ← exp_add]
    congr 1
    simp only [Y]
    ring
  -- decomposition of the exponent
  have hdec : ∀ n : ℕ, Y n = w * (log (z + ((n + 1 : ℕ) : ℂ)) - log n)
      + ∑ k ∈ range (n + 1), (-log (1 + -(w / (z + k))) - w / (z + k))
      - w * ∑ k ∈ range (n + 1), (log (1 + 1 / (z + k)) - 1 / (z + k)) := by
    intro n
    have hsw : ∑ k ∈ range (n + 1), w / (z + k) = w * ∑ k ∈ range (n + 1), 1 / (z + k) := by
      rw [mul_sum]
      simp_rw [mul_one_div]
    simp only [Y]
    rw [sum_sub_distrib, sum_sub_distrib, sum_log_one_add hz.le hT, hsw]
    ring
  have hE : ∀ k : ℕ, ‖-log (1 + -(w / (z + k))) - w / (z + k)‖ ≤ ‖w‖ ^ 2 * (1 / ‖z + k‖ ^ 2) := by
    intro k
    have h := norm_log_one_add_sub_self_le_sq (a := -(w / (z + k))) (by rw [norm_neg]; exact ha k)
    rw [show -log (1 + -(w / (z + k))) - w / (z + k)
        = -(log (1 + -(w / (z + k))) - -(w / (z + k))) by ring, norm_neg]
    calc _ ≤ ‖-(w / (z + k))‖ ^ 2 := h
      _ = ‖w‖ ^ 2 * (1 / ‖z + k‖ ^ 2) := by rw [norm_neg, norm_div, div_pow]; ring
  have hF : ∀ k : ℕ, ‖log (1 + 1 / (z + k)) - 1 / (z + k)‖ ≤ 1 / ‖z + k‖ ^ 2 := by
    intro k
    have hb : ‖1 / (z + k)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans hT (hnorm k))
    calc _ ≤ ‖1 / (z + k)‖ ^ 2 := norm_log_one_add_sub_self_le_sq hb
      _ = 1 / ‖z + k‖ ^ 2 := by rw [norm_div, norm_one, div_pow, one_pow]
  have hYb : ∀ n : ℕ, ‖Y n‖ ≤ B + ‖w‖ * ‖log (z + ((n + 1 : ℕ) : ℂ)) - log n‖ := by
    intro n
    rw [hdec n]
    have h1 : ‖∑ k ∈ range (n + 1), (-log (1 + -(w / (z + k))) - w / (z + k))‖
        ≤ ‖w‖ ^ 2 * (4 / T) := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun k _ => hE k).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum _) (by positivity)
    have h2 : ‖∑ k ∈ range (n + 1), (log (1 + 1 / (z + k)) - 1 / (z + k))‖ ≤ 4 / T :=
      (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hF k).trans (hsum _))
    have h3 : ‖w * ∑ k ∈ range (n + 1), (log (1 + 1 / (z + k)) - 1 / (z + k))‖
        ≤ ‖w‖ * (4 / T) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h4 := norm_sub_le (w * (log (z + ((n + 1 : ℕ) : ℂ)) - log n)
      + ∑ k ∈ range (n + 1), (-log (1 + -(w / (z + k))) - w / (z + k)))
      (w * ∑ k ∈ range (n + 1), (log (1 + 1 / (z + k)) - 1 / (z + k)))
    have h5 := norm_add_le (w * (log (z + ((n + 1 : ℕ) : ℂ)) - log n))
      (∑ k ∈ range (n + 1), (-log (1 + -(w / (z + k))) - w / (z + k)))
    rw [norm_mul] at h5
    have hBeq : B = ‖w‖ ^ 2 * (4 / T) + ‖w‖ * (4 / T) := by rw [hB]; ring
    linarith
  -- pass to the limit
  have hlim : Tendsto (fun n : ℕ => GammaSeq (z - w) n / GammaSeq z n * cexp (w * log z))
      atTop (𝓝 (Gamma (z - w) / Gamma z * cexp (w * log z))) :=
    ((GammaSeq_tendsto_Gamma _).div (GammaSeq_tendsto_Gamma z)
      (Gamma_ne_zero_of_re_pos hz)).mul_const _
  have h1 : Tendsto (fun n : ℕ => ‖cexp (Y n) - 1‖) atTop
      (𝓝 ‖Gamma (z - w) / Gamma z * cexp (w * log z) - 1‖) := by
    refine ((hlim.sub_const 1).norm).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hseq n (by omega)]
  have hε := tendsto_log_add_sub_log z
  set ε : ℕ → ℝ := fun n => B + ‖w‖ * ‖log (z + ((n + 1 : ℕ) : ℂ)) - log n‖ with hεdef
  have h2 : Tendsto (fun n : ℕ => ε n * Real.exp (ε n)) atTop (𝓝 (B * Real.exp B)) := by
    have hε' : Tendsto ε atTop (𝓝 B) := by
      have := ((hε.norm).const_mul ‖w‖).const_add B
      simpa only [norm_zero, mul_zero, add_zero] using this
    exact hε'.mul (Real.continuous_exp.tendsto B |>.comp hε')
  refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
  have hY := hYb n
  calc ‖cexp (Y n) - 1‖ ≤ ‖Y n‖ * Real.exp ‖Y n‖ := norm_cexp_sub_one_le_mul_exp _
    _ ≤ ε n * Real.exp (ε n) :=
        mul_le_mul hY (Real.exp_le_exp.2 hY) (Real.exp_pos _).le
          (le_trans (norm_nonneg _) hY)

end D4.AFE

#print axioms D4.AFE.Gamma_ratio_bound
