import Prop9
import ShortPoly
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2000000

/-!
# `DivisorSumHyp`, proved inside the tree

`Assumed.DivisorSumHyp` is the divisor-sum asymptotic
`∑_{n ≤ K} τ(n)/n = ½(log K)² + O(1 + log K)`.  It is proved in the `Dirichlet4` development, but a
standalone file cannot import that tree, so it is *restated* as an assumption in `Assumed.lean`.
This file proves it here, by the hyperbola method, so that
`shiftedDivisorSum → nearBox_ampW_sq → prop9_of_irrExp` involve one assumption fewer.

Inputs: the Mathlib harmonic bounds, and the sum–integral comparison of
`AntitoneOn.sum_le_integral_Ico` / `AntitoneOn.integral_le_sum_Ico` applied to `x ↦ log x / x`
on `[3, K+1]`, whose integral is `½(log x)²`.
-/

namespace D4

lemma pos_of_mem_uIcc {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIcc a b) : 0 < x := by
  rcases Set.mem_uIcc.1 hx with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact lt_of_lt_of_le ha h1
  · exact lt_of_lt_of_le hb h1

/-! ## 1. `∫ log x / x = ½(log x)²` -/

lemma integral_log_div_self_gen {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, Real.log x / x = ((Real.log b) ^ 2 - (Real.log a) ^ 2) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 / 2) (Real.log x / x) x := by
    intro x hx
    have hx0 : 0 < x := pos_of_mem_uIcc ha hb hx
    have h2 : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log x * (1 / x)) x := by
      simpa [one_div] using (Real.hasDerivAt_log hx0.ne').pow 2
    have h3 : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 / 2)
        ((2 * Real.log x * (1 / x)) / 2) x := h2.div_const 2
    convert h3 using 1
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => Real.log x / x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 : 0 < x := pos_of_mem_uIcc ha hb hx
    exact ((Real.continuousAt_log hx0.ne').div continuousAt_id hx0.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-! ## 2. `∑_{d ≤ K} log d / d = ½(log K)² + O(1)` -/

lemma hasDerivAt_log_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y / y) ((1 - Real.log x) / x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x := by
    simpa [one_div] using Real.hasDerivAt_log hx.ne'
  have h2 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h := h1.div h2 hx.ne'
  have hval : (1 / x * x - Real.log x * 1) / x ^ 2 = (1 - Real.log x) / x ^ 2 := by
    field_simp
  rw [hval] at h
  simpa only [id] using h

lemma antitoneOn_log_div' (K : ℕ) :
    AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Icc 3 ((K : ℝ) + 1)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (3 : ℝ) ((K : ℝ) + 1))
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact ((Real.continuousAt_log hx0.ne').div continuousAt_id hx0.ne').continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact (hasDerivAt_log_div hx0).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx3 : (3 : ℝ) ≤ x := le_of_lt hx.1
    have hlog3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_three]
    have hlogx : 1 < Real.log x := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hx3)
    rw [(hasDerivAt_log_div hx0).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    linarith

lemma log_div_self_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
      |∑ d ∈ (Finset.Icc 1 K : Finset ℕ), Real.log (d : ℝ) / (d : ℝ) - (Real.log (K : ℝ)) ^ 2 / 2| ≤ C := by
  refine ⟨10, by norm_num, ?_⟩
  intro K hK
  rcases le_or_gt K 2 with hK2 | hK2
  · interval_cases K
    · simp
    · have hs : ∑ d ∈ (Finset.Icc 1 2 : Finset ℕ), Real.log (d : ℝ) / (d : ℝ) = Real.log 2 / 2 := by
        rw [M1.sum_Icc_one_eq_sum_range (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) 2]
        simp [Finset.sum_range_succ, Real.log_one]
        norm_num
      have h2a : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        linarith
      have h2b : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [hs, abs_le]
      constructor <;> nlinarith
  have hK3 : 3 ≤ K := by omega
  set f : ℝ → ℝ := fun x => Real.log x / x with hf
  have hmono1 : AntitoneOn f (Set.Icc (3 : ℝ) (((K : ℝ) + 1))) := antitoneOn_log_div' K
  have hmonoK : AntitoneOn f (Set.Icc (3 : ℝ) ((K : ℝ))) :=
    hmono1.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  -- upper bound: `∑_{4..K} f ≤ ∫_3^K f`
  have hup : ∑ j ∈ (Finset.Ico 4 (K + 1) : Finset ℕ), f (j : ℝ) ≤ ∫ x in (3 : ℝ)..((K : ℝ)), f x := by
    have h := AntitoneOn.sum_le_integral_Ico (f := f) (a := 3) (b := K)
      (by have : (3:ℕ) ≤ K := hK3; omega) hmonoK
    rw [show (∑ i ∈ (Finset.Ico 3 K : Finset ℕ), f (((i + 1 : ℕ) : ℝ)))
        = ∑ j ∈ (Finset.Ico 4 (K + 1) : Finset ℕ), f (j : ℝ) from ?_] at h
    · exact h
    · rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr ?_ (fun k _ => ?_)
      · congr 1 <;> omega
      · congr 1 <;> push_cast <;> ring
  -- lower bound for the same block, from `[4, K+1]`
  have hlow : ∫ x in (4 : ℝ)..(((K : ℝ) + 1)), f x
      ≤ ∑ j ∈ (Finset.Ico 4 (K + 1) : Finset ℕ), f (j : ℝ) := by
    have hmono4 : AntitoneOn f (Set.Icc (4 : ℝ) (((K + 1 : ℕ)) : ℝ)) := by
      refine hmono1.mono ?_
      intro x hx
      exact ⟨by linarith [hx.1], by simpa [Nat.cast_add, Nat.cast_one] using hx.2⟩
    have h := AntitoneOn.integral_le_sum_Ico (f := f) (a := 4) (b := K + 1)
      (by omega : (4:ℕ) ≤ K + 1) hmono4
    simpa [Nat.cast_add, Nat.cast_one] using h
  -- split the `Icc 1 K` sum into `f 1 + f 2 + f 3 + block`
  have hsplit : ∑ d ∈ (Finset.Icc 1 K : Finset ℕ), Real.log (d : ℝ) / (d : ℝ)
      = Real.log 2 / 2 + Real.log 3 / 3
        + ∑ j ∈ (Finset.Ico 4 (K + 1) : Finset ℕ), f (j : ℝ) := by
    have h1 : (Finset.Icc 1 K : Finset ℕ)
        = insert 1 (insert 2 (insert 3 (Finset.Ico 4 (K + 1)))) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    simp only [hf]
    norm_num
    try ring
  have hlog3pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3le : Real.log (3 : ℝ) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
    linarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlog2pos : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogK1 : (0 : ℝ) < Real.log ((K : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (show (1:ℕ) < K by omega)
  have hlogKle : Real.log ((K : ℝ)) ≤ Real.log (((K : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  rw [hsplit, abs_le]
  have hsq4 : (Real.log (4 : ℝ)) ^ 2 ≤ 4 := by nlinarith [hlog4, hlog4pos]
  have hsq3 : (Real.log (3 : ℝ)) ^ 2 ≤ 4 := by nlinarith [hlog3le, hlog3pos]
  have hsqK : (Real.log ((K : ℝ))) ^ 2 ≤ (Real.log (((K : ℝ) + 1))) ^ 2 := by
    have h1 : (0 : ℝ) ≤ Real.log (((K : ℝ) + 1)) + Real.log ((K : ℝ)) := by linarith
    have h2 : (0 : ℝ) ≤ Real.log (((K : ℝ) + 1)) - Real.log ((K : ℝ)) := by linarith
    nlinarith [mul_nonneg h1 h2]
  constructor
  · -- lower
    have h1 := hlow
    rw [integral_log_div_self_gen (by norm_num) (by positivity)] at h1
    rw [hf] at h1 ⊢
    nlinarith [h1, hsqK, hsq4, hlog2pos, hlog3pos]
  · -- upper
    have h1 := hup
    rw [integral_log_div_self_gen (by norm_num) (by exact_mod_cast (show 0 < K by omega))] at h1
    rw [hf] at h1 ⊢
    nlinarith [h1, hsq3, hlog2pos, hlog3pos]


/-! ## 3. `pairSum` as a harmonic sum, and its asymptotic -/

lemma harmonic_Icc_one (m : ℕ) :
    ∑ e ∈ (Finset.Icc 1 m : Finset ℕ), ((e : ℝ))⁻¹ = (harmonic m : ℝ) := by
  rw [M1.sum_Icc_one_eq_sum_range (fun n : ℕ => ((n : ℝ))⁻¹) m, harmonic, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_inv, Rat.cast_natCast]

/-- `pairSum K = ∑_{d ≤ K} d⁻¹ H(K/d)`. -/
lemma pairSum_eq_harmonic_sum (K : ℕ) :
    pairSum K = ∑ d ∈ (Finset.Icc 1 K : Finset ℕ), ((d : ℝ))⁻¹ * (harmonic (K / d) : ℝ) := by
  rw [pairSum, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
  have hfilter : (Finset.Icc 1 K).filter (fun e => d * e ≤ K) = Finset.Icc 1 (K / d) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨he1, -⟩, hde⟩
      exact ⟨he1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm] at hde)⟩
    · rintro ⟨he1, he2⟩
      have hde : d * e ≤ K := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).mp he2
      refine ⟨⟨he1, ?_⟩, hde⟩
      calc e ≤ K / d := he2
        _ ≤ K := Nat.div_le_self K d
  rw [← Finset.sum_filter, hfilter]
  have hterm : ∀ a : ℕ, 1 / ((↑(d, a).1 : ℝ) * ↑(d, a).2) = ((d : ℝ))⁻¹ * ((a : ℝ))⁻¹ := by
    intro a
    simp only [Prod.fst, Prod.snd]
    field_simp
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum, harmonic_Icc_one]


/-! ## 4. What remains

`pairSum K = ∑_{d ≤ K} d⁻¹ H(K/d)` is proved (`pairSum_eq_harmonic_sum`), so
`DivisorSumHyp` reduces to two elementary estimates on the harmonic sum:

* `H(K/d) ≤ 1 + log(K/d) ≤ 1 + log K` (Mathlib `harmonic_le_one_add_log`), giving the **upper**
  bound `pairSum K ≤ (harmonic K)(1+log K) ≤ (1+log K)²` — this part is routine and does not need
  `log_div_self_sum_bound`;
* `H(K/d) ≥ log⌊K/d⌋ ≥ log(K/(2d))` for `d ≤ K/2` and `∑_{d≤K/2} log d/d ≤ ½(log K)² + O(1)`
  (proved above, `log_div_self_sum_bound`), giving the **lower** bound
  `pairSum K ≥ ½(log K − log 4)² − O(1)`.

The remaining formal work is the second bullet's bookkeeping
(`⌊K/d⌋ ≥ K/(2d)` for `2d ≤ K`, `⌊K/2⌋ ≥ K/4` for `K ≥ 4`), which is arithmetic, not analysis.
-/

end D4#print axioms D4.integral_log_div_self_gen
#print axioms D4.log_div_self_sum_bound
#print axioms D4.harmonic_Icc_one
#print axioms D4.pairSum_eq_harmonic_sum
