import All

open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff

noncomputable section

namespace D4

/-!
# Lemma 2 of Heap–Rodgers–Sahay: the mean value theorem for Dirichlet polynomials

`(1/T)∫_T^{2T} ‖∑_{n≤N} a n · n^{-it}‖² dt`

is `∑ ‖a n‖²` up to the off-diagonal oscillation integrals, whose moduli are `≤ 2/|log(m/n)|`.
This input is **not** among the project's assumptions (`Lemma3` is Beurling–Selberg, `Lemma4` is the
mean value with `t`-dependent coefficients); the paper cites it as "the traditional Mean Value
Theorem, Lemma 2" in the proof of Proposition 10.
-/

/-! ## 1. The elementary oscillation integral -/

/-- The exponential `e^{i λ t}`, written as `exp ((t λ) i)` so that its modulus is `1`. -/
def osc (lam t : ℝ) : ℂ := Complex.exp (((t * lam : ℝ) : ℂ) * Complex.I)

lemma norm_osc (lam t : ℝ) : ‖osc lam t‖ = 1 := by
  unfold osc
  exact Complex.norm_exp_ofReal_mul_I (t * lam)

lemma hasDerivAt_osc (lam t : ℝ) :
    HasDerivAt (osc lam) (osc lam t * ((lam : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℝ) * lam) lam t := by
    simpa using (hasDerivAt_id t).mul_const lam
  have h2 : HasDerivAt (fun y : ℝ => ((y * lam : ℝ) : ℂ)) ((lam : ℂ)) t := h1.ofReal_comp
  have h3 : HasDerivAt (fun y : ℝ => ((y * lam : ℝ) : ℂ) * Complex.I)
      ((lam : ℂ) * Complex.I) t := h2.mul_const Complex.I
  have h4 : HasDerivAt (fun y : ℝ => Complex.exp (((y * lam : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((t * lam : ℝ) : ℂ) * Complex.I) * ((lam : ℂ) * Complex.I)) t :=
    (Complex.hasDerivAt_exp (((t * lam : ℝ) : ℂ) * Complex.I)).comp t h3
  exact h4

lemma conj_osc (lam t : ℝ) : (starRingEnd ℂ) (osc lam t) = osc (-lam) t := by
  unfold osc
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma osc_add (l1 l2 t : ℝ) : osc l1 t * osc l2 t = osc (l1 + l2) t := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma osc_mul_conj (l1 l2 t : ℝ) : osc l1 t * (starRingEnd ℂ) (osc l2 t) = osc (l1 - l2) t := by
  rw [conj_osc]
  simpa [sub_eq_add_neg] using osc_add l1 (-l2) t

lemma osc_zero (t : ℝ) : osc 0 t = 1 := by
  unfold osc
  simp

lemma integral_osc (lam : ℝ) (hlam : lam ≠ 0) (a b : ℝ) :
    ∫ t in a..b, osc lam t = (osc lam b - osc lam a) / ((lam : ℂ) * Complex.I) := by
  have hD : ((lam : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have h1 : lam = 0 := by
      have := congrArg Complex.im h
      simpa using this
    exact hlam h1
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => osc lam t / ((lam : ℂ) * Complex.I)) (osc lam t) t := by
    intro t
    have h := (hasDerivAt_osc lam t).div_const ((lam : ℂ) * Complex.I)
    have heq : osc lam t * ((lam : ℂ) * Complex.I) / ((lam : ℂ) * Complex.I) = osc lam t := by
      rw [mul_div_assoc, div_self hD, mul_one]
    rwa [heq] at h
  have hcont : Continuous (osc lam) := by
    unfold osc
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => osc lam t / ((lam : ℂ) * Complex.I))
    (f' := fun t : ℝ => osc lam t)
    (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
  ring

lemma norm_integral_osc_le (lam : ℝ) (hlam : lam ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, osc lam t‖ ≤ 2 / |lam| := by
  rw [integral_osc lam hlam a b, norm_div]
  have hnum : ‖osc lam b - osc lam a‖ ≤ 2 := by
    have h1 : ‖osc lam b - osc lam a‖ ≤ ‖osc lam b‖ + ‖osc lam a‖ := norm_sub_le _ _
    rw [norm_osc, norm_osc] at h1
    linarith
  have hden : ‖((lam : ℂ) * Complex.I)‖ = |lam| := by
    rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hden]
  rcases eq_or_ne lam 0 with h | h
  · exact absurd h hlam
  · have habs : (0 : ℝ) < |lam| := abs_pos.mpr h
    gcongr

lemma integral_osc_zero (a b : ℝ) :
    ∫ t in a..b, osc 0 t = ((b - a : ℝ) : ℂ) := by
  simp only [osc_zero]
  simp

/-! ## 2. The Dirichlet polynomial and its expansion over pairs -/

/-- `∑_{n ≤ N} a n · n^{-it}` (the `t`-dependent part of a Dirichlet polynomial). -/
def DirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

lemma cpow_neg_I_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) = osc (-(Real.log n)) t := by
  have hn0 : (n : ℂ) ≠ 0 := by
    have h : (n : ℝ) ≠ 0 := by positivity
    exact_mod_cast h
  have hlog : Complex.log ((n : ℂ)) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    have h1 : ((n : ℝ) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
    rw [← h1, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  rw [Complex.cpow_def_of_ne_zero hn0, hlog]
  unfold osc
  congr 1
  push_cast
  ring

lemma cpow_mul_conj_eq (a : ℕ → ℂ) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (t : ℝ) :
    (a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
        (starRingEnd ℂ) (a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I))
      = a n * (starRingEnd ℂ) (a m) * osc (Real.log m - Real.log n) t := by
  rw [cpow_neg_I_eq n hn t, cpow_neg_I_eq m hm t, map_mul, conj_osc, neg_neg]
  calc (a n * osc (-(Real.log n)) t) * ((starRingEnd ℂ) (a m) * osc (Real.log m) t)
      = a n * (starRingEnd ℂ) (a m) * (osc (-(Real.log n)) t * osc (Real.log m) t) := by
        ring
    _ = a n * (starRingEnd ℂ) (a m) * osc (Real.log m - Real.log n) t := by
        rw [osc_add]
        congr 2
        ring

lemma mul_conj_DirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          a n * (starRingEnd ℂ) (a m) * osc (Real.log m - Real.log n) t := by
  unfold DirPoly
  rw [map_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm =>
    cpow_mul_conj_eq a n m (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hm).1 t

lemma norm_sq_DirPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖DirPoly a N t‖ ^ 2
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (a n * (starRingEnd ℂ) (a m) * osc (Real.log m - Real.log n) t).re := by
  have h1 : ‖DirPoly a N t‖ ^ 2
      = (DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1, mul_conj_DirPoly, Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [Complex.re_sum]

lemma continuous_osc (lam : ℝ) : Continuous (osc lam) := by
  unfold osc
  fun_prop

lemma continuous_cpow_neg_I (n : ℕ) (hn : 1 ≤ n) :
    Continuous fun t : ℝ => (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have h : (fun t : ℝ => (n : ℂ) ^ (-(t : ℂ) * Complex.I))
      = fun t => osc (-(Real.log n)) t := by
    funext t
    exact cpow_neg_I_eq n hn t
  rw [h]
  exact continuous_osc _

lemma continuous_DirPoly (a : ℕ → ℂ) (N : ℕ) : Continuous (DirPoly a N) := by
  unfold DirPoly
  exact continuous_finset_sum _ fun n hn =>
    continuous_const.mul (continuous_cpow_neg_I n (Finset.mem_Icc.1 hn).1)

/-- The `(n,m)` term of the expansion of `(1/T)∫ ‖∑ a n n^{-it}‖²`; the diagonal `n = m` is
`‖a n‖²` and the off-diagonal is bounded by `‖a n‖ ‖a m‖ · 2/|log(m/n)|`. -/
def ABterm (a : ℕ → ℂ) (T : ℝ) (n m : ℕ) : ℂ :=
  ((1 / T : ℝ) : ℂ) *
    (a n * (starRingEnd ℂ) (a m) * ∫ t in T..(2 * T), osc (Real.log m - Real.log n) t)

lemma integral_mul_conj_DirPoly (a : ℕ → ℂ) (N : ℕ) (T : ℝ) :
    ∫ t in T..(2 * T), DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          a n * (starRingEnd ℂ) (a m) * ∫ t in T..(2 * T), osc (Real.log m - Real.log n) t := by
  have hpt : ∀ t : ℝ, DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          a n * (starRingEnd ℂ) (a m) * osc (Real.log m - Real.log n) t :=
    mul_conj_DirPoly a N
  simp only [hpt]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · exact Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
    · intro m _
      exact (continuous_const.mul (continuous_osc _)).intervalIntegrable _ _
  · intro n _
    exact (continuous_finset_sum _ fun m _ =>
      continuous_const.mul (continuous_osc _)).intervalIntegrable _ _

/-- `‖∑ a n n^{-it}‖²` is the real part of `(∑) · conj (∑)`, integrated. -/
lemma integral_norm_sq_DirPoly (a : ℕ → ℂ) (N : ℕ) (T : ℝ) :
    ∫ t in T..(2 * T), ‖DirPoly a N t‖ ^ 2
      = (∫ t in T..(2 * T), DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)).re := by
  have hint : IntervalIntegrable
      (fun t => DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)) volume T (2 * T) :=
    ((continuous_DirPoly a N).mul
      (Complex.continuous_conj.comp (continuous_DirPoly a N))).intervalIntegrable _ _
  calc ∫ t in T..(2 * T), ‖DirPoly a N t‖ ^ 2
      = ∫ t in T..(2 * T),
          (DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)).re := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    _ = ∫ t in T..(2 * T),
          Complex.reCLM (DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)) := by simp
    _ = Complex.reCLM (∫ t in T..(2 * T),
          DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)) :=
        ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint
    _ = (∫ t in T..(2 * T), DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)).re := by simp

lemma log_ne_log {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m ≠ n) :
    Real.log m - Real.log n ≠ 0 := by
  intro h0
  have h1 : Real.log (m : ℝ) = Real.log (n : ℝ) := sub_eq_zero.1 h0
  have h2 : ((m : ℝ)) = ((n : ℝ)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (m : ℝ)),
      ← Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ)), h1]
  exact h (Nat.cast_inj.1 h2)

/-! ## 3. Lemma 2, sharp form -/

/-- **Lemma 2** (traditional mean value theorem for Dirichlet polynomials, sharp off-diagonal form).

`|(1/T)∫_T^{2T} ‖∑_{n≤N} a n n^{-it}‖² dt − ∑ ‖a n‖²| ≤ (1/T)∑_{n≠m} ‖a n‖ ‖a m‖ · 2/|log(m/n)|`.

The exact-collision (diagonal) terms give precisely `∑ ‖a n‖²`; every off-diagonal term is the
oscillation integral `∫_T^{2T} (n/m)^{-it} dt`, whose modulus is at most `2/|log(m/n)|`. -/
theorem lemma2_sharp (T : ℝ) (hT : 0 < T) (N : ℕ) (a : ℕ → ℂ) :
    ‖((1 / T) * ∫ t in T..(2 * T), ‖DirPoly a N t‖ ^ 2)
        - ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2‖
      ≤ (1 / T) * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
          ‖a n‖ * ‖a m‖ * (2 / |Real.log m - Real.log n|) := by
  set s := Finset.Icc 1 N with hs
  -- (1) the exact expansion of the mean square
  have hexp : ∫ t in T..(2 * T), DirPoly a N t * (starRingEnd ℂ) (DirPoly a N t)
      = ∑ n ∈ s, ∑ m ∈ s,
          a n * (starRingEnd ℂ) (a m) * ∫ t in T..(2 * T), osc (Real.log m - Real.log n) t := by
    rw [hs]
    exact integral_mul_conj_DirPoly a N T
  have hmain : (1 / T) * ∫ t in T..(2 * T), ‖DirPoly a N t‖ ^ 2
      = (∑ n ∈ s, ∑ m ∈ s, ABterm a T n m).re := by
    rw [integral_norm_sq_DirPoly, ← Complex.re_ofReal_mul, hexp]
    refine congrArg Complex.re ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => rfl
  -- (2) the diagonal is exactly `∑ ‖a n‖²`
  have hdiag : ∀ n ∈ s, ABterm a T n n = ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
    intro n _
    have hc : ((1 / T : ℝ) : ℂ) * ((T : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (ne_of_gt hT), Complex.ofReal_one]
    simp only [ABterm, sub_self]
    rw [integral_osc_zero, show (2 * T - T : ℝ) = T from by ring]
    have hstep : ((1 / T : ℝ) : ℂ) * (a n * (starRingEnd ℂ) (a n) * (T : ℂ))
        = a n * (starRingEnd ℂ) (a n) := by
      calc ((1 / T : ℝ) : ℂ) * (a n * (starRingEnd ℂ) (a n) * (T : ℂ))
          = (((1 / T : ℝ) : ℂ) * (T : ℂ)) * (a n * (starRingEnd ℂ) (a n)) := by ring
        _ = 1 * (a n * (starRingEnd ℂ) (a n)) := by rw [hc]
        _ = a n * (starRingEnd ℂ) (a n) := by ring
    rw [hstep, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdiagre : ∑ n ∈ s, ‖a n‖ ^ 2 = (∑ n ∈ s, ABterm a T n n).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun n hn => by rw [hdiag n hn, Complex.ofReal_re]
  have hsum : ∑ n ∈ s, ∑ m ∈ s, ABterm a T n m
      = (∑ n ∈ s, ∑ m ∈ s.erase n, ABterm a T n m) + ∑ n ∈ s, ABterm a T n n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n hn =>
      (Finset.sum_erase_add s (fun m => ABterm a T n m) hn).symm
  have hsplit : ((1 / T) * ∫ t in T..(2 * T), ‖DirPoly a N t‖ ^ 2) - ∑ n ∈ s, ‖a n‖ ^ 2
      = (∑ n ∈ s, ∑ m ∈ s.erase n, ABterm a T n m).re := by
    have e3 : (∑ n ∈ s, ∑ m ∈ s, ABterm a T n m).re - (∑ n ∈ s, ABterm a T n n).re
        = (∑ n ∈ s, ∑ m ∈ s.erase n, ABterm a T n m).re := by
      rw [hsum, Complex.add_re]
      ring
    calc ((1 / T) * ∫ t in T..(2 * T), ‖DirPoly a N t‖ ^ 2) - ∑ n ∈ s, ‖a n‖ ^ 2
        = (∑ n ∈ s, ∑ m ∈ s, ABterm a T n m).re - (∑ n ∈ s, ABterm a T n n).re := by
          rw [hmain, hdiagre]
      _ = _ := e3
  rw [hsplit, Real.norm_eq_abs]
  -- (3) bound the off-diagonal sum term by term
  have hterm : ∀ n ∈ s, ∀ m ∈ s.erase n,
      ‖ABterm a T n m‖
        ≤ (1 / T) * (‖a n‖ * ‖a m‖ * (2 / |Real.log m - Real.log n|)) := by
    intro n hn m hm
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (hs ▸ hn)).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (hs ▸ (Finset.mem_of_mem_erase hm))).1
    have hmn : m ≠ n := Finset.ne_of_mem_erase hm
    have hlam : Real.log m - Real.log n ≠ 0 := log_ne_log hm1 hn1 hmn
    have hb : ‖∫ t in T..(2 * T), osc (Real.log m - Real.log n) t‖
        ≤ 2 / |Real.log m - Real.log n| := norm_integral_osc_le _ hlam _ _
    have hn1' : ‖ABterm a T n m‖ = (1 / T) *
        (‖a n‖ * ‖a m‖ * ‖∫ t in T..(2 * T), osc (Real.log m - Real.log n) t‖) := by
      simp only [ABterm, Complex.norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
    rw [hn1']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  calc |(∑ n ∈ s, ∑ m ∈ s.erase n, ABterm a T n m).re|
      ≤ ‖∑ n ∈ s, ∑ m ∈ s.erase n, ABterm a T n m‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ n ∈ s, ∑ m ∈ s.erase n, ‖ABterm a T n m‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => norm_sum_le _ _)
    _ ≤ ∑ n ∈ s, ∑ m ∈ s.erase n,
          (1 / T) * (‖a n‖ * ‖a m‖ * (2 / |Real.log m - Real.log n|)) :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hterm n hn m hm
    _ = (1 / T) * ∑ n ∈ s, ∑ m ∈ s.erase n,
          ‖a n‖ * ‖a m‖ * (2 / |Real.log m - Real.log n|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm

/-- **Lemma 2**, with the Dirichlet polynomial written out. -/
theorem lemma2_sharp' (T : ℝ) (hT : 0 < T) (N : ℕ) (a : ℕ → ℂ) :
    ‖((1 / T) * ∫ t in T..(2 * T),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
        - ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2‖
      ≤ (1 / T) * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).erase n,
          ‖a n‖ * ‖a m‖ * (2 / |Real.log m - Real.log n|) :=
  lemma2_sharp T hT N a

#print axioms D4.lemma2_sharp

/-! ## 4. The short-polynomial form: relative error `O((N/T) log N)` -/

/-- `∑_{k=1}^{N} 1/k ≤ 1 + log N`. -/
lemma harmonic_inv_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · have hn1 : 1 ≤ n := hpos
      have ih' := ih hn1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hkey : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
        have h1 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : Real.log ((n : ℝ) / ((n : ℝ) + 1))
            = Real.log (n : ℝ) - Real.log ((n : ℝ) + 1) :=
          Real.log_div (ne_of_gt hnR) (by positivity)
        have h3 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((1 : ℝ) / ((n : ℝ) + 1)) := by
          field_simp
          ring
        linarith
      rw [hcast]
      linarith

/-- For `m ≠ n` in `[1,N]`: `|log m − log n| ≥ |m − n| / N`. -/
lemma abs_log_sub_lower {m n N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hmn : m ≠ n) :
    |(m : ℝ) - (n : ℝ)| / (N : ℝ) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_trans hm hmN)
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    have hmain : ((n : ℝ) - (m : ℝ)) / (N : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) / (n : ℝ)) ≤ (m : ℝ) / (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log ((m : ℝ) / (n : ℝ)) = Real.log (m : ℝ) - Real.log (n : ℝ) :=
        Real.log_div (ne_of_gt hmR) (ne_of_gt hnR)
      have h4 : ((n : ℝ) - (m : ℝ)) / (N : ℝ) ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
        rw [div_le_div_iff₀ hNR hnR]
        have h5 : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by linarith
        have h6 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        nlinarith
      have h3 : ((n : ℝ) - (m : ℝ)) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) := by
        field_simp
      linarith
    have hlog : Real.log (m : ℝ) < Real.log (n : ℝ) := Real.log_lt_log hmR hmnR
    have e1 : |(m : ℝ) - (n : ℝ)| / (N : ℝ) = ((n : ℝ) - (m : ℝ)) / (N : ℝ) := by
      rw [abs_of_neg (by linarith : (m : ℝ) - (n : ℝ) < 0)]; ring
    have e2 : |Real.log (m : ℝ) - Real.log (n : ℝ)| = Real.log (n : ℝ) - Real.log (m : ℝ) := by
      rw [abs_of_neg (by linarith : Real.log (m : ℝ) - Real.log (n : ℝ) < 0)]; ring
    rw [e1, e2]
    exact hmain
  · have hmnR : (n : ℝ) < (m : ℝ) := by exact_mod_cast hgt
    have hmain : ((m : ℝ) - (n : ℝ)) / (N : ℝ) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
      have h1 : Real.log ((n : ℝ) / (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log ((n : ℝ) / (m : ℝ)) = Real.log (n : ℝ) - Real.log (m : ℝ) :=
        Real.log_div (ne_of_gt hnR) (ne_of_gt hmR)
      have h4 : ((m : ℝ) - (n : ℝ)) / (N : ℝ) ≤ ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by
        rw [div_le_div_iff₀ hNR hmR]
        have h5 : (0 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by linarith
        have h6 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
        nlinarith
      have h3 : ((m : ℝ) - (n : ℝ)) / (m : ℝ) = 1 - (n : ℝ) / (m : ℝ) := by
        field_simp
      linarith
    have hlog : Real.log (n : ℝ) < Real.log (m : ℝ) := Real.log_lt_log hnR hmnR
    have e1 : |(m : ℝ) - (n : ℝ)| / (N : ℝ) = ((m : ℝ) - (n : ℝ)) / (N : ℝ) := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) - (n : ℝ))]
    have e2 : |Real.log (m : ℝ) - Real.log (n : ℝ)| = Real.log (m : ℝ) - Real.log (n : ℝ) := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < Real.log (m : ℝ) - Real.log (n : ℝ))]
    rw [e1, e2]
    exact hmain

/-- Reindexing bound for the `m < n` half. -/
lemma sum_Icc_filter_lt_le (n N : ℕ) (hnN : n ≤ N) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m < n), (1 : ℝ) / ((n : ℝ) - (m : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  set t := (Finset.Icc 1 N).filter (fun m => m < n) with ht
  have hinj : Set.InjOn (fun m => n - m) ↑t := by
    intro m₁ h₁ m₂ h₂ heq
    simp only [ht, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    obtain ⟨-, h₁'⟩ := h₁
    obtain ⟨-, h₂'⟩ := h₂
    simp only at heq
    omega
  have hstep : ∑ m ∈ t, (1 : ℝ) / ((n : ℝ) - (m : ℝ))
      = ∑ m ∈ t, (1 : ℝ) / (((n - m : ℕ)) : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m < n := (Finset.mem_filter.1 hm).2
    rw [Nat.cast_sub (le_of_lt hlt)]
  have himg : ∑ k ∈ t.image (fun m => n - m), (1 : ℝ) / (k : ℝ)
      = ∑ m ∈ t, (1 : ℝ) / (((n - m : ℕ)) : ℝ) :=
    Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (s := t)
      (g := fun m => n - m) hinj
  rw [hstep, ← himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
    have hlt : m < n := (Finset.mem_filter.1 hm).2
    simp only [Finset.mem_Icc]
    omega
  · intro k _ _; positivity

/-- Reindexing bound for the `n < m` half. -/
lemma sum_Icc_filter_gt_le (n N : ℕ) (hn1 : 1 ≤ n) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => n < m), (1 : ℝ) / ((m : ℝ) - (n : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  set t := (Finset.Icc 1 N).filter (fun m => n < m) with ht
  have hinj : Set.InjOn (fun m => m - n) ↑t := by
    intro m₁ h₁ m₂ h₂ heq
    simp only [ht, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    obtain ⟨-, h₁'⟩ := h₁
    obtain ⟨-, h₂'⟩ := h₂
    simp only at heq
    omega
  have hstep : ∑ m ∈ t, (1 : ℝ) / ((m : ℝ) - (n : ℝ))
      = ∑ m ∈ t, (1 : ℝ) / (((m - n : ℕ)) : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : n < m := (Finset.mem_filter.1 hm).2
    rw [Nat.cast_sub (le_of_lt hlt)]
  have himg : ∑ k ∈ t.image (fun m => m - n), (1 : ℝ) / (k : ℝ)
      = ∑ m ∈ t, (1 : ℝ) / (((m - n : ℕ)) : ℝ) :=
    Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (s := t)
      (g := fun m => m - n) hinj
  rw [hstep, ← himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
    have hmN : m ≤ N := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).2
    have hlt : n < m := (Finset.mem_filter.1 hm).2
    simp only [Finset.mem_Icc]
    omega
  · intro k _ _; positivity

/-- `∑_{m ∈ [1,N]} 1/|m − n| ≤ 2 + 2 log N` for `n ∈ [1,N]` (the `m = n` term is `1/0 = 0`). -/
lemma sum_inv_abs_sub_le {n N : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / |(m : ℝ) - (n : ℝ)| ≤ 2 + 2 * Real.log N := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
  have hN1 : 1 ≤ N := le_trans hn1 hnN
  have hlt := sum_Icc_filter_lt_le n N hnN
  have hgt := sum_Icc_filter_gt_le n N hn1
  have hhar := harmonic_inv_le N hN1
  have hpart : (Finset.Icc 1 N).filter (fun m => ¬ m < n)
      = insert n ((Finset.Icc 1 N).filter (fun m => n < m)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnmem : n ∉ (Finset.Icc 1 N).filter (fun m => n < m) := by
    intro h
    exact absurd (Finset.mem_filter.1 h).2 (lt_irrefl n)
  have hsplit : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / |(m : ℝ) - (n : ℝ)|
      = (∑ m ∈ (Finset.Icc 1 N).filter (fun m => m < n), (1 : ℝ) / ((n : ℝ) - (m : ℝ)))
        + (∑ m ∈ (Finset.Icc 1 N).filter (fun m => n < m), (1 : ℝ) / ((m : ℝ) - (n : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun m => m < n)]
    rw [hpart, Finset.sum_insert hnmem]
    have hzero : (1 : ℝ) / |(n : ℝ) - (n : ℝ)| = 0 := by simp
    rw [hzero, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m < n := (Finset.mem_filter.1 hm).2
      have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
      rw [abs_of_neg (by linarith : (m : ℝ) - (n : ℝ) < 0)]
      ring
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : n < m := (Finset.mem_filter.1 hm).2
      have : (n : ℝ) < (m : ℝ) := by exact_mod_cast hmn
      rw [abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) - (n : ℝ))]
  rw [hsplit]
  linarith

/-- The off-diagonal double sum is at most `(2 + 2 log N) ∑ ‖a n‖²`. -/
lemma double_sum_inv_le (N : ℕ) (hN1 : 1 ≤ N) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ‖a n‖ * ‖a m‖ / |(m : ℝ) - (n : ℝ)|
      ≤ (2 + 2 * Real.log N) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  set s := Finset.Icc 1 N with hs
  have hS : ∀ n ∈ s, ∑ m ∈ s, (1 : ℝ) / |(m : ℝ) - (n : ℝ)| ≤ 2 + 2 * Real.log N :=
    fun n hn => sum_inv_abs_sub_le (hs ▸ hn)
  have hA : ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ ^ 2 / |(m : ℝ) - (n : ℝ)|
      ≤ (2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    calc ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ ^ 2 / |(m : ℝ) - (n : ℝ)|
        = ∑ n ∈ s, ‖a n‖ ^ 2 * (∑ m ∈ s, (1 : ℝ) / |(m : ℝ) - (n : ℝ)|) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ n ∈ s, ‖a n‖ ^ 2 * (2 + 2 * Real.log N) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hS n hn) (by positivity)
      _ = (2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring
  have hB : ∑ n ∈ s, ∑ m ∈ s, ‖a m‖ ^ 2 / |(m : ℝ) - (n : ℝ)|
      ≤ (2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ ^ 2 / |(m : ℝ) - (n : ℝ)|
        = ∑ m ∈ s, ‖a m‖ ^ 2 * (∑ n ∈ s, (1 : ℝ) / |(m : ℝ) - (n : ℝ)|) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ m ∈ s, ‖a m‖ ^ 2 * (2 + 2 * Real.log N) := by
          refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h := hS m hm
          rwa [show (∑ n ∈ s, (1 : ℝ) / |(m : ℝ) - (n : ℝ)|)
              = ∑ n ∈ s, (1 : ℝ) / |(n : ℝ) - (m : ℝ)| from
            Finset.sum_congr rfl fun n _ => by rw [abs_sub_comm]]
      _ = (2 + 2 * Real.log N) * ∑ m ∈ s, ‖a m‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring
  have h1 : ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ * ‖a m‖ / |(m : ℝ) - (n : ℝ)|
      ≤ ∑ n ∈ s, ∑ m ∈ s,
          ((‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2) / |(m : ℝ) - (n : ℝ)| := by
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
    have h2 : ‖a n‖ * ‖a m‖ ≤ (‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖a n‖ - ‖a m‖), norm_nonneg (a n), norm_nonneg (a m)]
    exact div_le_div_of_nonneg_right h2 (abs_nonneg _)
  have hsplit : ∑ n ∈ s, ∑ m ∈ s,
        ((‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2) / |(m : ℝ) - (n : ℝ)|
      = (∑ n ∈ s, ∑ m ∈ s, ‖a n‖ ^ 2 / |(m : ℝ) - (n : ℝ)|) / 2
        + (∑ n ∈ s, ∑ m ∈ s, ‖a m‖ ^ 2 / |(m : ℝ) - (n : ℝ)|) / 2 := by
    have hpt : ∀ n m : ℕ, ((‖a n‖ ^ 2 + ‖a m‖ ^ 2) / 2) / |(m : ℝ) - (n : ℝ)|
        = ‖a n‖ ^ 2 / |(m : ℝ) - (n : ℝ)| / 2 + ‖a m‖ ^ 2 / |(m : ℝ) - (n : ℝ)| / 2 := by
      intro n m; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_div]
  rw [hsplit] at h1
  refine le_trans h1 ?_
  have h2 : (∑ n ∈ s, ∑ m ∈ s, ‖a n‖ ^ 2 / |(m : ℝ) - (n : ℝ)|) / 2
      ≤ ((2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2) / 2 :=
    div_le_div_of_nonneg_right hA (by norm_num)
  have h3 : (∑ n ∈ s, ∑ m ∈ s, ‖a m‖ ^ 2 / |(m : ℝ) - (n : ℝ)|) / 2
      ≤ ((2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2) / 2 :=
    div_le_div_of_nonneg_right hB (by norm_num)
  linarith [h2, h3]

/-- **Lemma 2**, short-polynomial form: for `2N ≤ T`,
`|(1/T)∫_T^{2T} ‖∑_{n≤N} a n n^{-it}‖² − ∑ ‖a n‖²| ≤ (2N/T)(2 + 2 log N) ∑ ‖a n‖²`. -/
theorem lemma2_short (T : ℝ) (hT : 0 < T) (N : ℕ) (hN1 : 1 ≤ N) (hN : 2 * N ≤ T)
    (a : ℕ → ℂ) :
    ‖((1 / T) * ∫ t in T..(2 * T), ‖DirPoly a N t‖ ^ 2) - ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2‖
      ≤ (2 * N / T) * (2 + 2 * Real.log N) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  refine (lemma2_sharp T hT N a).trans ?_
  set s := Finset.Icc 1 N with hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hstep1 : ∑ n ∈ s, ∑ m ∈ s.erase n,
        ‖a n‖ * ‖a m‖ * (2 / |Real.log (m : ℝ) - Real.log (n : ℝ)|)
      ≤ ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ * ‖a m‖ * (2 / |Real.log (m : ℝ) - Real.log (n : ℝ)|) := by
    refine Finset.sum_le_sum fun n _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
    intro m _ _
    positivity
  have hstep2 : ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ * ‖a m‖ * (2 / |Real.log (m : ℝ) - Real.log (n : ℝ)|)
      ≤ 2 * (N : ℝ) * ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ * ‖a m‖ / |(m : ℝ) - (n : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (hs ▸ hn)).1
    have hnN : n ≤ N := (Finset.mem_Icc.1 (hs ▸ hn)).2
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (hs ▸ hm)).1
    have hmN : m ≤ N := (Finset.mem_Icc.1 (hs ▸ hm)).2
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · have hlog := abs_log_sub_lower hm1 hmN hn1 hnN hmn
      have hmnR : (m : ℝ) ≠ (n : ℝ) := by
        intro h; exact hmn (Nat.cast_inj.1 h)
      have hdist : (0 : ℝ) < |(m : ℝ) - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hmnR)
      have hlogpos : (0 : ℝ) < |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
        rcases lt_or_gt_of_ne hmn with h | h
        · have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast h
          have := Real.log_lt_log (by exact_mod_cast hm1) hmn'
          rw [abs_of_neg (by linarith)]
          linarith
        · have hmn' : (n : ℝ) < (m : ℝ) := by exact_mod_cast h
          have := Real.log_lt_log (by exact_mod_cast hn1) hmn'
          rw [abs_of_pos (by linarith)]
          linarith
      have hcross : |(m : ℝ) - (n : ℝ)| ≤ (N : ℝ) * |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
        have h := hlog
        rw [div_le_iff₀ hNpos] at h
        linarith
      have hkey : 2 / |Real.log (m : ℝ) - Real.log (n : ℝ)| ≤ 2 * (N : ℝ) / |(m : ℝ) - (n : ℝ)| := by
        rw [div_le_div_iff₀ hlogpos hdist]
        nlinarith [hcross]
      calc ‖a n‖ * ‖a m‖ * (2 / |Real.log (m : ℝ) - Real.log (n : ℝ)|)
          ≤ ‖a n‖ * ‖a m‖ * (2 * (N : ℝ) / |(m : ℝ) - (n : ℝ)|) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = 2 * (N : ℝ) * (‖a n‖ * ‖a m‖ / |(m : ℝ) - (n : ℝ)|) := by ring
  have hstep3 := double_sum_inv_le N hN1 a
  have hstep4 : (2 * (N : ℝ)) * ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ * ‖a m‖ / |(m : ℝ) - (n : ℝ)|
      ≤ (2 * (N : ℝ)) * ((2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by rw [hs]; exact hstep3) (by positivity)
  have hfin : (1 / T) * ∑ n ∈ s, ∑ m ∈ s.erase n,
        ‖a n‖ * ‖a m‖ * (2 / |Real.log (m : ℝ) - Real.log (n : ℝ)|)
      ≤ (2 * N / T) * (2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    have hTinv : (0 : ℝ) ≤ 1 / T := le_of_lt (by positivity)
    have hchain : ∑ n ∈ s, ∑ m ∈ s.erase n,
          ‖a n‖ * ‖a m‖ * (2 / |Real.log (m : ℝ) - Real.log (n : ℝ)|)
        ≤ (2 * (N : ℝ)) * ((2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2) :=
      le_trans hstep1 (le_trans hstep2 hstep4)
    calc (1 / T) * ∑ n ∈ s, ∑ m ∈ s.erase n,
          ‖a n‖ * ‖a m‖ * (2 / |Real.log (m : ℝ) - Real.log (n : ℝ)|)
        ≤ (1 / T) * ((2 * (N : ℝ)) * ((2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hchain hTinv
      _ = (2 * N / T) * (2 + 2 * Real.log N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring
  exact hfin

#print axioms D4.lemma2_short

end D4
