import CollarSide
import ShortPoly
import CutoffCompare
import Wiring
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-!
# Lemma 2 (mean value for a *short* Dirichlet polynomial) on an arbitrary window

`ShortPoly.meanSq_short'` proves, for the window `[T,2T]`, that a Dirichlet polynomial
`∑_{n ≤ N} b_n n^{it}` with `N ≤ T/4` has mean square equal to its diagonal up to the relative
error `4N/T`: the frequencies `log n` are separated by `1/N`, so Lemma 3's near-collision set
`{|λ_i − λ_j| ≤ C/T}` is empty at `C = T/(4N)`.

The separation is **window-independent**, so the same proof gives the statement for any window
`[aT,bT]` — this is `meanSq_short_win` below. It is the "cheap new lemma" of
the route to `CollarSideB`: the short cutoff `DualDP (cutN T)` (length `δT ≪ T`) has
mean square `(b−a)D + O(δD)` on every window, i.e. `θ(log T)² + o((log T)²)`.

The diagonal is `(b−a)∑‖b_n‖²`, as in the paper's Lemma 3.  (Before the integral in `Lemma3` was
parenthesised, this file carried `(b−a)²∑‖b_n‖²`, an artefact of the misparse.)
-/

namespace D4

/-- **Lemma 2 on an arbitrary window.**  For `N ≤ T/4` and any `0 < a < b`,
`(1/T)∫_{aT}^{bT}‖∑_{n≤N} b_n n^{it}‖² = (b−a)∑_{n≤N}‖b_n‖²` up to the relative error `4N/T`. -/
theorem meanSq_short_win (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (a b' T : ℝ), 0 < a → a < b' → 1 ≤ N → 0 < T →
      4 * (N : ℝ) ≤ T →
      |(1 / T) * (∫ t in a * T..b' * T,
          ‖∑ n ∈ Finset.Icc 1 N,
              b n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
        - (b' - a) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2|
      ≤ K * (4 * (N : ℝ) / T) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  classical
  obtain ⟨K, hK0, hK⟩ := hL3
  refine ⟨K, hK0, ?_⟩
  intro N b a b' T ha hab hN hT hTN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set C : ℝ := T / (4 * (N : ℝ)) with hCdef
  have hCpos : 0 < C := by rw [hCdef]; exact div_pos hT (by positivity)
  have hCT : C / T = 1 / (4 * (N : ℝ)) := by rw [hCdef]; field_simp
  -- the polynomial, as a `Fin N`-indexed exponential sum
  set f : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N,
    b n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) with hf
  have hpoly : ∀ t : ℝ, (∑ i : Fin N,
      b (i.val + 1) * Complex.exp (Complex.I * (Real.log ((i.val + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ)))
      = f t := by
    intro t
    rw [hf]
    rw [Fin.sum_univ_eq_sum_range
      (fun n => b (n + 1) * Complex.exp (Complex.I * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ))) N]
    exact (M1.sum_Icc_one_eq_sum_range
      (fun n => b n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) N).symm
  have hdiag : (∑ i : Fin N, ‖b (i.val + 1)‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => ‖b (n + 1)‖ ^ 2) N]
    exact (M1.sum_Icc_one_eq_sum_range (fun n => ‖b n‖ ^ 2) N).symm
  have hcont : Continuous fun t : ℝ => ‖f t‖ ^ 2 := by
    rw [hf]
    refine Continuous.pow (Continuous.norm ?_) 2
    refine continuous_finset_sum _ fun n _ => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  -- the near-collision set is empty at `C = T/(4N)`
  have hnc : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter
        (fun j : Fin N => j ≠ i ∧
          |Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)| ≤ C / T),
        ‖b (i.val + 1)‖ * ‖b (j.val + 1)‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hempty : Finset.univ.filter
        (fun j : Fin N => j ≠ i ∧
          |Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)| ≤ C / T) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _
      rintro ⟨hne, hle⟩
      have hsep : (1 : ℝ) / (N : ℝ) ≤
          |Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)| :=
        M1.log_sep_fin i j (Ne.symm hne)
      rw [hCT] at hle
      have hlt : (1 : ℝ) / (4 * (N : ℝ)) < 1 / (N : ℝ) := by
        have h4 : (0 : ℝ) < 4 * (N : ℝ) := by positivity
        have h := one_div_lt_one_div_of_lt hNpos (show (N : ℝ) < 4 * (N : ℝ) by linarith)
        simpa using h
      linarith
    rw [hempty]; simp
  have hCinv : C⁻¹ = 4 * (N : ℝ) / T := by rw [hCdef]; field_simp
  have key0 := hK a b' C ha hab hCpos T hT (Fin N)
    (fun i : Fin N => Real.log ((i.val + 1 : ℕ) : ℝ)) (fun i : Fin N => b (i.val + 1))
  rw [hnc, mul_zero, add_zero, hCinv] at key0
  -- pull the diagonal out of the integral
  have hcontFin : Continuous fun t : ℝ =>
      ‖∑ i : Fin N, b (i.val + 1) * Complex.exp (Complex.I * (Real.log ((i.val + 1 : ℕ) : ℝ) : ℂ)
        * (t : ℂ))‖ ^ 2 := by
    refine Continuous.pow (Continuous.norm ?_) 2
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  have hkey2 : |(1 / T) * (∫ t in a * T..b' * T, ‖f t‖ ^ 2)
        - (b' - a) * (∑ i : Fin N, ‖b (i.val + 1)‖ ^ 2)|
      ≤ K * (4 * (N : ℝ) / T) * (∑ i : Fin N, ‖b (i.val + 1)‖ ^ 2) := by
    have hint : (∫ t in a * T..b' * T,
        ‖∑ i : Fin N, b (i.val + 1) *
          Complex.exp (Complex.I * (Real.log ((i.val + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
        = ∫ t in a * T..b' * T, ‖f t‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hpoly t]
    rw [hint] at key0
    have hassoc : K * (4 * (N : ℝ) / T * (∑ i : Fin N, ‖b (i.val + 1)‖ ^ 2))
        = K * (4 * (N : ℝ) / T) * (∑ i : Fin N, ‖b (i.val + 1)‖ ^ 2) := by ring
    rw [hassoc] at key0
    exact key0
  have hfe : (∫ t in a * T..b' * T, ‖f t‖ ^ 2)
      = ∫ t in a * T..b' * T, ‖∑ n ∈ Finset.Icc 1 N,
          b n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hf]
  rw [hfe] at hkey2
  rw [hdiag] at hkey2
  exact hkey2


/-! ## 7. `DualPolShort` is a short Dirichlet polynomial: the `B″` term of the collar -/

/-- `n^{−1/2+it} = n^{−1/2}·e^{i t log n}` for a natural `n ≥ 1`. -/
lemma csb_cpow_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (((n : ℝ) : ℂ)) ^ (-(1 / 2) + (t : ℂ) * Complex.I)
      = (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
        * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : (((n : ℝ)) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; linarith
  rw [Complex.cpow_def_of_ne_zero hnne]
  have hlog : Complex.log (((n : ℝ)) : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (le_of_lt hnpos)]
  rw [hlog]
  have hkey : (Real.log (n : ℝ) : ℂ) * (-(1 / 2) + (t : ℂ) * Complex.I)
      = ((Real.log (n : ℝ) * (-(1 / 2)) : ℝ) : ℂ)
        + Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ) := by push_cast; try ring
  rw [hkey, Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hnpos]

/-- `DualPolShort` as the `n`-indexed polynomial `∑_{n ≤ ⌊cutN T⌋} c(n) Φ̃(n/cutN T) n^{−1/2} n^{it}`. -/
lemma csb_DualPolShort_eq {α T t : ℝ} (hT : 1 < T) :
    DualPolShort α T t = ∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
      (cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
        * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
      * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
  rw [DualPolShort, cc_Bdual_eq_coefSum (cutN_pos hT)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  unfold ccTerm
  rw [csb_cpow_eq hn1 t]
  ring

/-- The diagonal of `B″` is at most `lem8Sum α (cutN T)`. -/
lemma csb_short_diag_le {α T : ℝ} :
    ∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2
      ≤ lem8Sum α (cutN T) := by
  rw [lem8Sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hPhi : ‖((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (M1.PhiTilde_nonneg _)]
    exact M1.PhiTilde_le_one _
  have hrsq : ‖(((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2 = 1 / (n : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hnpos) _)]
    rw [cc_rpow_neg_half_sq n hn1, one_div]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hrsq]
  have hPhi2 : ‖((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)), hPhi]
  have h1 : ‖cCoef α n‖ ^ 2 * ‖((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)‖ ^ 2 ≤ ‖cCoef α n‖ ^ 2 := by
    calc ‖cCoef α n‖ ^ 2 * ‖((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)‖ ^ 2
        ≤ ‖cCoef α n‖ ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left hPhi2 (sq_nonneg _)
      _ = ‖cCoef α n‖ ^ 2 := by ring
  have h2 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  calc ‖cCoef α n‖ ^ 2 * ‖((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)‖ ^ 2 * (1 / (n : ℝ))
      ≤ ‖cCoef α n‖ ^ 2 * (1 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right h1 h2
    _ = ‖cCoef α n‖ ^ 2 / (n : ℝ) := by ring

/-- **The `B″` term of the collar**: for a window `[aT,bT]`,
`(1/T)∫‖B″‖² ≤ c·((b−a) + ⌊cutN T⌋/T)·lem8Sum α (cutN T)` with `c` absolute.  (Before the
integral in `Lemma3` was parenthesised this carried `(b−a)²`.) -/
theorem csb_short_window {α : ℝ} (h3 : Lemma3) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T a b' : ℝ}, 1 < T → 0 < a → a < b' → 1 ≤ ⌊cutN T⌋₊ →
      4 * (⌊cutN T⌋₊ : ℝ) ≤ T →
      (1 / T) * (∫ t in a * T..b' * T, ‖DualPolShort α T t‖ ^ 2)
        ≤ c * ((b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) * lem8Sum α (cutN T) := by
  obtain ⟨K, hK0, hK⟩ := meanSq_short_win h3
  refine ⟨max 1 K, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro T a b' hT ha hab hN hNT
  have hT0 : (0 : ℝ) < T := by linarith
  have h := hK ⌊cutN T⌋₊
    (fun n => cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
      * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) a b' T ha hab hN hT0 hNT
  have heq : (∫ t in a * T..b' * T,
      ‖∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        (cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ))
        * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
      = ∫ t in a * T..b' * T, ‖DualPolShort α T t‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [csb_DualPolShort_eq hT]
  rw [heq] at h
  have hD := csb_short_diag_le (α := α) (T := T)
  have hD0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
      ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
        * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  have hL0 : (0 : ℝ) ≤ lem8Sum α (cutN T) := by
    rw [lem8Sum]; exact Finset.sum_nonneg fun n _ => by positivity
  have h1 := (abs_le.1 h).2
  have hba : (0 : ℝ) ≤ b' - a := by linarith
  have hbase : (0 : ℝ) ≤ (b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T := by
    have : (0 : ℝ) ≤ 4 * (⌊cutN T⌋₊ : ℝ) / T := by positivity
    linarith
  have hKm : (0 : ℝ) ≤ K := le_of_lt hK0
  -- `(1/T)∫ ≤ (b'-a)D + K(4N/T)D ≤ max 1 K · ((b'-a)+4N/T) · lem8Sum`
  have hstep1 : (1 / T) * (∫ t in a * T..b' * T, ‖DualPolShort α T t‖ ^ 2)
      ≤ (b' - a) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2)
      + K * (4 * (⌊cutN T⌋₊ : ℝ) / T) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2) := by
    have h4 : K * ((4 * (⌊cutN T⌋₊ : ℝ) / T) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2))
        = K * (4 * (⌊cutN T⌋₊ : ℝ) / T) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2) := by ring
    linarith [h1, h4]
  have hstep2 : (b' - a) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2)
      + K * (4 * (⌊cutN T⌋₊ : ℝ) / T) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2)
      ≤ max 1 K * ((b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) * lem8Sum α (cutN T) := by
    have hDle : (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2) ≤ lem8Sum α (cutN T) := hD
    have hsum : (b' - a) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2)
      + K * (4 * (⌊cutN T⌋₊ : ℝ) / T) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2)
      ≤ ((b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T)) * lem8Sum α (cutN T) := by
      have : (b' - a) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2)
          + K * (4 * (⌊cutN T⌋₊ : ℝ) / T) * (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2)
          = ((b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T)) *
            (∑ n ∈ Finset.Icc 1 ⌊cutN T⌋₊,
        ‖cCoef α n * ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)
          * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left hDle ?_
      have : (0 : ℝ) ≤ K * (4 * (⌊cutN T⌋₊ : ℝ) / T) := mul_nonneg hKm (by positivity)
      linarith
    have hfin : ((b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T))
        ≤ max 1 K * ((b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) := by
      have hNN : (0 : ℝ) ≤ (⌊cutN T⌋₊ : ℝ) := by positivity
      have hTp : (0 : ℝ) < T := by linarith
      rcases lt_or_ge K 1 with hKlt | hKge
      · have hKle : K ≤ 1 := le_of_lt hKlt
        have h1' : (b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T)
            ≤ (b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T := by
          have h4 : K * (4 * (⌊cutN T⌋₊ : ℝ) / T) ≤ 1 * (4 * (⌊cutN T⌋₊ : ℝ) / T) := by
            apply mul_le_mul_of_nonneg_right hKle (by positivity)
          linarith
        have h2' : max 1 K = 1 := max_eq_left hKle
        rw [h2']
        linarith
      · have h1' : (b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T)
            ≤ K * (b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T) := by
          have h4 : (b' - a) ≤ K * (b' - a) := by
            nlinarith [hba, hKge]
          linarith
        have h5' : K * (b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T)
            = K * ((b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) := by ring
        have h3' : K * ((b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T)
            ≤ max 1 K * ((b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hbase
        linarith [h1', h5', h3']
    calc (b' - a) * _ + K * (4 * (⌊cutN T⌋₊ : ℝ) / T) * _
        ≤ ((b' - a) + K * (4 * (⌊cutN T⌋₊ : ℝ) / T)) * lem8Sum α (cutN T) := hsum
      _ ≤ max 1 K * ((b' - a) + 4 * (⌊cutN T⌋₊ : ℝ) / T) * lem8Sum α (cutN T) := by
          apply mul_le_mul_of_nonneg_right hfin hL0
  linarith [hstep1, hstep2]

end D4

#print axioms D4.meanSq_short_win
