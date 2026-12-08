import Assumed
import CollarSideB
import P11Solid

set_option maxHeartbeats 1000000

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-!
# The mean value theorem for Dirichlet polynomials, every `N`, from `Lemma3`

`Lemma4Proof.lean` records that `Lemma4` with `f n` constant in `t` is the classical mean value
theorem for Dirichlet polynomials, and that the tree has it only for `N ≤ T/4`
(`CollarSideB.meanSq_short_win`).  The point of this file is that **no restriction on `N` is
needed**: taking `C = √((b−a)T/N)` in `Lemma3` the near-collision set is contained in
`{0 < |m−n| ≤ Δ}` with `Δ = N C/T = √(N(b−a)/T)` (because `|log m − log n| ≥ |m−n|/N`), and the
hand count `Near ≤ (2Δ+1)∑‖c n‖²` gives

  `C⁻¹D + (b−a+C⁻¹)·Near ≤ (something) + (b−a)T·D + 2N·D`,

i.e. `∫ ≤ K((b−a)T + N)∑‖c‖²`.  This is the `(b−a)T + N` shape of the corrected `Lemma4`
(`Lemma4Proof.Lemma4Corrected`), for constant coefficients and every `N`.
-/

/-- A window of width `Δ` around `m` contains at most `2⌊Δ⌋₊ + 1` integers of `[1,N]`. -/
theorem card_window_le (N m : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => |(m:ℝ) - (n:ℝ)| ≤ Δ)).card) ≤ 2 * ⌊Δ⌋₊ + 1 := by
  classical
  set W := (Finset.Icc 1 N).filter (fun n : ℕ => |(m:ℝ) - (n:ℝ)| ≤ Δ) with hW
  have hsub : W ⊆ Finset.Icc (m - ⌊Δ⌋₊) (m + ⌊Δ⌋₊) := by
    intro n hn
    obtain ⟨-, hle⟩ := Finset.mem_filter.mp hn
    have h1 : (m:ℝ) - (n:ℝ) ≤ Δ := (abs_le.mp hle).2
    have h2 : (n:ℝ) - (m:ℝ) ≤ Δ := by linarith [(abs_le.mp hle).1]
    rcases le_total n m with hnm | hmn
    · have hk : m - n ≤ ⌊Δ⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_sub hnm]
        push_cast
        linarith
      have hk' : m ≤ n + ⌊Δ⌋₊ := by omega
      refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hk : n - m ≤ ⌊Δ⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_sub hmn]
        push_cast
        linarith
      have hk' : n ≤ m + ⌊Δ⌋₊ := by omega
      refine Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc W.card ≤ (Finset.Icc (m - ⌊Δ⌋₊) (m + ⌊Δ⌋₊)).card := Finset.card_le_card hsub
    _ ≤ 2 * ⌊Δ⌋₊ + 1 := by
        rw [Nat.card_Icc]; omega

/-- The near-collision count: the near-pair sum is at most `(2Δ+1)` times the diagonal. -/
theorem near_pair_le {N : ℕ} (c : ℕ → ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∑ m ∈ Finset.Icc 1 N,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
          ‖c m‖ * ‖c n‖
      ≤ (2 * Δ + 1) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  classical
  have hcard : ∀ m : ℕ, (((Finset.Icc 1 N).filter (fun n : ℕ => |(m:ℝ) - (n:ℝ)| ≤ Δ)).card : ℝ) ≤ 2 * Δ + 1 := by
    intro m
    have h1 : (⌊Δ⌋₊ : ℝ) ≤ Δ := Nat.floor_le hΔ
    have h2 := card_window_le N m hΔ
    have : ((2 * ⌊Δ⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Δ + 1 := by push_cast; linarith
    exact le_trans (by exact_mod_cast h2) this
  have hpoint : ∀ m : ℕ, m ∈ Finset.Icc 1 N →
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
          ‖c m‖ * ‖c n‖
        ≤ ((2 * Δ + 1) / 2) * (‖c m‖ ^ 2) + (1 / 2) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
              ‖c n‖ ^ 2 := by
    intro m hm
    set W := (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ) with hW
    have hWcard : (W.card : ℝ) ≤ 2 * Δ + 1 := by
      have hWsub : W ⊆ (Finset.Icc 1 N).filter (fun n : ℕ => |(m:ℝ) - (n:ℝ)| ≤ Δ) := by
        intro n hn
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩
      have hWc : (W.card : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => |(m:ℝ) - (n:ℝ)| ≤ Δ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hWsub
      exact le_trans hWc (hcard m)
    have hb : ∑ n ∈ W, ‖c m‖ * ‖c n‖ ≤ ∑ n ∈ W, ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      nlinarith [sq_nonneg (‖c m‖ - ‖c n‖), norm_nonneg (c m), norm_nonneg (c n)]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hb
    have h0 : (0:ℝ) ≤ ‖c m‖ ^ 2 := sq_nonneg _
    calc ∑ n ∈ W, ‖c m‖ * ‖c n‖
        ≤ ((W.card : ℝ) * ‖c m‖ ^ 2 + ∑ x ∈ W, ‖c x‖ ^ 2) / 2 := hb
      _ ≤ ((2 * Δ + 1) * ‖c m‖ ^ 2 + ∑ x ∈ W, ‖c x‖ ^ 2) / 2 := by nlinarith [hWcard, h0]
      _ = ((2 * Δ + 1) / 2) * ‖c m‖ ^ 2 + (1 / 2) * ∑ n ∈ W, ‖c n‖ ^ 2 := by ring
  have hstep2 : ∑ m ∈ Finset.Icc 1 N,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
        ‖c n‖ ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter
          (fun n : ℕ => |(m : ℝ) - (n : ℝ)| ≤ Δ), ‖c n‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => sq_nonneg _)
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩
  have hstep3 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter
        (fun n : ℕ => |(m : ℝ) - (n : ℝ)| ≤ Δ), ‖c n‖ ^ 2
      ≤ (2 * Δ + 1) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    have hrw : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter
          (fun n : ℕ => |(m : ℝ) - (n : ℝ)| ≤ Δ), ‖c n‖ ^ 2
        = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (if |(m : ℝ) - (n : ℝ)| ≤ Δ then ‖c n‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
    rw [hrw, Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ∑ m ∈ Finset.Icc 1 N, (if |(m : ℝ) - (n : ℝ)| ≤ Δ then ‖c n‖ ^ 2 else 0)
          ≤ (2 * Δ + 1) * ‖c n‖ ^ 2 := by
      intro n hn
      have hset : ∀ m : ℕ, (|(m : ℝ) - (n : ℝ)| ≤ Δ) ↔ (|(n : ℝ) - (m : ℝ)| ≤ Δ) := by
        intro m; rw [abs_sub_comm]
      simp only [hset]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h0 : (0:ℝ) ≤ ‖c n‖ ^ 2 := sq_nonneg _
      nlinarith [hcard n, h0]
    calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (if |(m : ℝ) - (n : ℝ)| ≤ Δ then ‖c n‖ ^ 2 else 0)
        ≤ ∑ n ∈ Finset.Icc 1 N, (2 * Δ + 1) * ‖c n‖ ^ 2 := Finset.sum_le_sum hinner
      _ = (2 * Δ + 1) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by rw [Finset.mul_sum]
  have hmain : ∑ m ∈ Finset.Icc 1 N,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
          ‖c m‖ * ‖c n‖
      ≤ ((2 * Δ + 1) / 2) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2
        + (1 / 2) * ((2 * Δ + 1) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2) := by
    calc ∑ m ∈ Finset.Icc 1 N,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
            ‖c m‖ * ‖c n‖
        ≤ ∑ m ∈ Finset.Icc 1 N, (((2 * Δ + 1) / 2) * ‖c m‖ ^ 2 + (1 / 2) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
              ‖c n‖ ^ 2) := Finset.sum_le_sum hpoint
      _ = ((2 * Δ + 1) / 2) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2 + (1 / 2) *
            ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter
              (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ), ‖c n‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ((2 * Δ + 1) / 2) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2 + (1 / 2) *
            ((2 * Δ + 1) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2) := by
          nlinarith [hstep2, hstep3]
  calc ∑ m ∈ Finset.Icc 1 N,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n ≠ m ∧ |(m : ℝ) - (n : ℝ)| ≤ Δ),
          ‖c m‖ * ‖c n‖
      ≤ ((2 * Δ + 1) / 2) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2
        + (1 / 2) * ((2 * Δ + 1) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2) := hmain
    _ = (2 * Δ + 1) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by ring

end D4

namespace D4

lemma sum_subtype_Icc {M : Type*} [AddCommMonoid M] {N : ℕ} (f : ℕ → M) :
    (∑ i : {n // n ∈ Finset.Icc 1 N}, f i.1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  have h : (Finset.univ : Finset {n // n ∈ Finset.Icc 1 N}) = (Finset.Icc 1 N).attach := by
    ext i; simp
  rw [h, Finset.sum_attach]

/-- **The mean value theorem for Dirichlet polynomials, every `N`, from `Lemma3`.**

This is the `f n` constant-in-`t` case of the corrected `Lemma4`, with no restriction on `N`
(the tree has only `N ≤ T/4`), in the `(T + N)` shape. -/
theorem meanSq_all_N (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (c : ℕ → ℂ) (a b T : ℝ), 0 < a → a < b → b - a ≤ 1 →
      1 ≤ N → 0 < T →
      (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
          c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
        ≤ K * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  classical
  obtain ⟨K3, hK3, hL⟩ := hL3
  refine ⟨1 + 4 * K3, by positivity, ?_⟩
  intro N c a b T ha hab hwin hN hT
  have hN0 : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hD : (0:ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  set D : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 with hDdef
  -- Lemma 3 at `C = 1`
  set amp : {n // n ∈ Finset.Icc 1 N} → ℂ := fun i => c i.1 with hampdef
  set lam : {n // n ∈ Finset.Icc 1 N} → ℝ := fun i => Real.log i.1 with hlamdef
  have hstep := hL a b 1 ha hab one_pos T hT {n // n ∈ Finset.Icc 1 N} lam amp
  -- rewrite the two `ι`-sums
  have hpoly : ∀ t : ℝ, (∑ i : {n // n ∈ Finset.Icc 1 N},
      amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ)))
      = ∑ n ∈ Finset.Icc 1 N,
          c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [← sum_subtype_Icc (fun n => c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))]
  have hDsum : (∑ i : {n // n ∈ Finset.Icc 1 N}, ‖amp i‖ ^ 2) = D := by
    rw [hDdef, ← sum_subtype_Icc (fun n => ‖c n‖ ^ 2)]
  have hInt : (∫ t in a * T..b * T, ‖∑ i : {n // n ∈ Finset.Icc 1 N},
      amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2)
      = ∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
          c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hpoly t]
  have hcont : Continuous fun t : ℝ => ‖∑ i : {n // n ∈ Finset.Icc 1 N},
      amp i * Complex.exp (Complex.I * (lam i : ℂ) * (t : ℂ))‖ ^ 2 := by
    refine Continuous.pow (Continuous.norm ?_) 2
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  rw [hInt, hDsum] at hstep
  -- the near-pair sum is at most `(2(N/T)+1)D`
  have hNear : (∑ i : {n // n ∈ Finset.Icc 1 N},
      ∑ j ∈ Finset.univ.filter (fun j : {n // n ∈ Finset.Icc 1 N} =>
        j ≠ i ∧ |lam i - lam j| ≤ 1 / T), ‖amp i‖ * ‖amp j‖)
      ≤ (2 * ((N:ℝ) / T) + 1) * D := by
    have hbig : (∑ i : {n // n ∈ Finset.Icc 1 N},
        ∑ j ∈ Finset.univ.filter (fun j : {n // n ∈ Finset.Icc 1 N} =>
          j ≠ i ∧ |lam i - lam j| ≤ 1 / T), ‖amp i‖ * ‖amp j‖)
        ≤ ∑ m ∈ Finset.Icc 1 N,
            ∑ n ∈ (Finset.Icc 1 N).filter
              (fun n : ℕ => n ≠ m ∧ |(m:ℝ) - (n:ℝ)| ≤ (N:ℝ) / T), ‖c m‖ * ‖c n‖ := by
      have hLHS : (∑ i : {n // n ∈ Finset.Icc 1 N},
          ∑ j ∈ Finset.univ.filter (fun j : {n // n ∈ Finset.Icc 1 N} =>
            j ≠ i ∧ |lam i - lam j| ≤ 1 / T), ‖amp i‖ * ‖amp j‖)
          = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              (if (n ≠ m ∧ |Real.log (m:ℝ) - Real.log (n:ℝ)| ≤ 1 / T)
                then ‖c m‖ * ‖c n‖ else 0) := by
        have e1 : (∑ i : {n // n ∈ Finset.Icc 1 N},
            ∑ j ∈ Finset.univ.filter (fun j : {n // n ∈ Finset.Icc 1 N} =>
              j ≠ i ∧ |lam i - lam j| ≤ 1 / T), ‖amp i‖ * ‖amp j‖)
            = ∑ i : {n // n ∈ Finset.Icc 1 N}, ∑ j : {n // n ∈ Finset.Icc 1 N},
                (if (j ≠ i ∧ |lam i - lam j| ≤ 1 / T) then ‖amp i‖ * ‖amp j‖ else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
        have e2 : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              (if (n ≠ m ∧ |Real.log (m:ℝ) - Real.log (n:ℝ)| ≤ 1 / T)
                then ‖c m‖ * ‖c n‖ else 0))
            = ∑ i : {n // n ∈ Finset.Icc 1 N}, ∑ j : {n // n ∈ Finset.Icc 1 N},
                (if (j ≠ i ∧ |lam i - lam j| ≤ 1 / T) then ‖amp i‖ * ‖amp j‖ else 0) := by
          rw [← sum_subtype_Icc (M := ℝ) (fun m : ℕ => ∑ n ∈ Finset.Icc 1 N,
              (if (n ≠ m ∧ |Real.log (m:ℝ) - Real.log (n:ℝ)| ≤ 1 / T)
                then ‖c m‖ * ‖c n‖ else 0))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sum_subtype_Icc (M := ℝ) (fun n : ℕ => (if (n ≠ i.1 ∧ |Real.log (i.1:ℝ) - Real.log (n:ℝ)| ≤ 1 / T)
                then ‖c i.1‖ * ‖c n‖ else 0))]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.1 = i.1
          · have hji : j = i := Subtype.ext hj
            subst hji
            simp
          · have hji : j ≠ i := fun hh => hj (congrArg Subtype.val hh)
            simp [hji, hj, lam, amp]
        rw [e1, e2]
      rw [hLHS]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hc : (n ≠ m ∧ |Real.log (m:ℝ) - Real.log (n:ℝ)| ≤ 1 / T)
      · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hnn : (n ≠ m ∧ |(m:ℝ) - (n:ℝ)| ≤ (N:ℝ) / T) := by
          refine ⟨hc.1, ?_⟩
          have hmn : (n:ℝ) ≠ (m:ℝ) := fun hh => hc.1 (by exact_mod_cast hh)
          have hlog := (log_sub_log_bounds (by exact_mod_cast hm1 : (0:ℝ) < (m:ℝ))
            (by exact_mod_cast hn1 : (0:ℝ) < (n:ℝ))).1
          have hmax : max (m:ℝ) (n:ℝ) ≤ (N:ℝ) :=
            max_le (by exact_mod_cast hmN) (by exact_mod_cast hnN)
          have hmaxpos : (0:ℝ) < max (m:ℝ) (n:ℝ) :=
            lt_of_lt_of_le (by exact_mod_cast hm1 : (0:ℝ) < (m:ℝ)) (le_max_left _ _)
          have hpos : (0:ℝ) < |(m:ℝ) - (n:ℝ)| := by
            rw [abs_pos, sub_ne_zero]; exact fun hh => hmn hh.symm
          have h1 : |(m:ℝ) - (n:ℝ)| / (N:ℝ) ≤ |Real.log (m:ℝ) - Real.log (n:ℝ)| :=
            le_trans (div_le_div_of_nonneg_left hpos.le hmaxpos hmax) hlog
          have h2 : |(m:ℝ) - (n:ℝ)| / (N:ℝ) ≤ 1 / T := le_trans h1 hc.2
          rw [div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ))] at h2
          rw [le_div_iff₀ hT]
          have hNT : (1 / T) * (N:ℝ) * T = (N:ℝ) := by field_simp
          nlinarith [h2, hNT, hT]
        rw [if_pos hc, if_pos hnn]
      · rw [if_neg hc]
        split_ifs with hcon <;> positivity
    refine le_trans hbig ?_
    exact near_pair_le c (by positivity)
  have hNearA : (∑ i ∈ (Finset.Icc 1 N).attach,
      ∑ j ∈ ((Finset.Icc 1 N).attach).filter (fun j : {n // n ∈ Finset.Icc 1 N} =>
        j ≠ i ∧ |lam i - lam j| ≤ 1 / T), ‖amp i‖ * ‖amp j‖)
      ≤ (2 * ((N:ℝ) / T) + 1) * D := by
    rw [← Finset.univ_eq_attach]
    exact hNear
  -- conclude
  have hupper : (1 / T) * (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
      c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
      ≤ (b - a) * D + K3 * (1 * D + (b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D) := by
    have hba' : (b - a) ≤ (b - a) := le_rfl
    have h2 := le_trans (le_abs_self _) hstep
    have hba1 : (0:ℝ) ≤ b - a + 1 := by linarith
    have hN0' : (0:ℝ) ≤ 2 * ((N:ℝ) / T) + 1 := by positivity
    have hLe : (1:ℝ)⁻¹ * D + (b - a + (1:ℝ)⁻¹) *
        (∑ i : {n // n ∈ Finset.Icc 1 N},
          ∑ j ∈ Finset.univ.filter (fun j : {n // n ∈ Finset.Icc 1 N} =>
            j ≠ i ∧ |lam i - lam j| ≤ 1 / T), ‖amp i‖ * ‖amp j‖)
        ≤ 1 * D + (b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D := by
      have h1 : (1:ℝ)⁻¹ = 1 := by norm_num
      rw [h1]
      have hb : (b - a + 1) * (∑ i : {n // n ∈ Finset.Icc 1 N},
          ∑ j ∈ Finset.univ.filter (fun j : {n // n ∈ Finset.Icc 1 N} =>
            j ≠ i ∧ |lam i - lam j| ≤ 1 / T), ‖amp i‖ * ‖amp j‖)
          ≤ (b - a + 1) * ((2 * ((N:ℝ) / T) + 1) * D) :=
        mul_le_mul_of_nonneg_left hNear hba1
      nlinarith [hb, hD, hba1, hN0']
    have step1 := mul_le_mul_of_nonneg_left hLe (le_of_lt hK3)
    have hsplit : (1 / T) * (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
        c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
        = ((1 / T) * (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
            c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
            - (b - a) * D) + (b - a) * D := by ring
    rw [hsplit]
    have h3 : (b - a) * D ≤ (b - a) * D := mul_le_mul_of_nonneg_right hba' hD
    linarith [h2, step1, h3]
  have hfinal : (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
      c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2)
      ≤ T * ((b - a) * D + K3 * (1 * D + (b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D)) := by
    have h1 : T * ((1 / T) * (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
        c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2))
        = ∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
            c n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hupper (le_of_lt hT)
    linarith [h1, h2]
  have hTND : T * ((b - a) * D + K3 * (1 * D + (b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D))
      ≤ (1 + 4 * K3) * (T + N) * D := by
    have h1 : (b - a) * T * D ≤ T * D := by
      have hbT : (b - a) * T ≤ T := by nlinarith [hT, hwin]
      exact mul_le_mul_of_nonneg_right hbT hD
    have h3 : K3 * T * ((b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D) ≤ K3 * (2 * (2 * N + T)) * D := by
      have hbracket : T * ((b - a + 1) * (2 * ((N:ℝ) / T) + 1)) ≤ 2 * (2 * N + T) := by
        have hEq : T * ((b - a + 1) * (2 * ((N:ℝ) / T) + 1)) = (b - a + 1) * (2 * N + T) := by
          field_simp
        rw [hEq]
        nlinarith [hN0, hT, hwin]
      calc K3 * T * ((b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D)
          = K3 * (T * ((b - a + 1) * (2 * ((N:ℝ) / T) + 1))) * D := by ring
        _ ≤ K3 * (2 * (2 * N + T)) * D := by
            refine mul_le_mul_of_nonneg_right ?_ hD
            exact mul_le_mul_of_nonneg_left hbracket (le_of_lt hK3)
    have hexp : T * ((b - a) * D + K3 * (1 * D + (b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D))
        = (b - a) * T * D + K3 * T * D + K3 * T * ((b - a + 1) * (2 * ((N:ℝ) / T) + 1) * D) := by
      ring
    have hTD : (0:ℝ) ≤ T * D := mul_nonneg (le_of_lt hT) hD
    rw [hexp]
    nlinarith [h1, h3, hK3, hD, hN0, hT, hTD]
  linarith [hfinal, hTND]

end D4

namespace D4

/-- `n^{-it} = conj(n^{it})` and `n^{it} = exp(I·log n·t)` for `n ≥ 1`. -/
lemma cpow_neg_conj_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℂ)) ^ (-(t : ℂ) * Complex.I)
      = (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : ((n : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; linarith
  have hne' : ((n : ℂ)) ≠ 0 := by
    simpa using hnne
  have hlog : Complex.log ((n : ℂ)) = ((Real.log (n : ℝ)) : ℂ) := by
    have : ((n : ℂ)) = ((n : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_log (le_of_lt hnpos)]
  rw [Complex.cpow_def_of_ne_zero hne', hlog, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **The mean value theorem for Dirichlet polynomials, every `N`, in the `n^{-it}` form.** -/
theorem meanSq_const_coeff (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (c : ℕ → ℂ) (a b T : ℝ), 0 < a → a < b → b - a ≤ 1 →
      1 ≤ N → 0 < T →
      (∫ t in a * T..b * T, ‖∑ n ∈ Finset.Icc 1 N,
          c n * ((n : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
        ≤ K * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  obtain ⟨K, hK, hmean⟩ := meanSq_all_N hL3
  refine ⟨K, hK, ?_⟩
  intro N c a b T ha hab hwin hN hT
  have hcongr : ∀ t : ℝ, ‖∑ n ∈ Finset.Icc 1 N, c n * ((n : ℂ)) ^ (-(t : ℂ) * Complex.I)‖
      = ‖∑ n ∈ Finset.Icc 1 N,
          (starRingEnd ℂ) (c n) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ := by
    intro t
    have h1 : (∑ n ∈ Finset.Icc 1 N, c n * ((n : ℂ)) ^ (-(t : ℂ) * Complex.I))
        = (starRingEnd ℂ) (∑ n ∈ Finset.Icc 1 N,
            (starRingEnd ℂ) (c n) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [cpow_neg_conj_eq n (Finset.mem_Icc.mp hn).1 t, map_mul, Complex.conj_conj]
    rw [h1, Complex.norm_conj]
  have hsq : ∀ t : ℝ, ‖∑ n ∈ Finset.Icc 1 N, c n * ((n : ℂ)) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
      = ‖∑ n ∈ Finset.Icc 1 N,
          (starRingEnd ℂ) (c n) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    intro t; rw [hcongr t]
  simp only [hsq]
  have hD : (∑ n ∈ Finset.Icc 1 N, ‖(starRingEnd ℂ) (c n)‖ ^ 2)
      = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.norm_conj]
  rw [← hD]
  exact hmean N (fun n => (starRingEnd ℂ) (c n)) a b T ha hab hwin hN hT

end D4

namespace D4
#print axioms D4.card_window_le
#print axioms D4.near_pair_le
#print axioms D4.meanSq_all_N
#print axioms D4.meanSq_const_coeff
end D4

namespace D4
#print axioms D4.meanSq_const_coeff
end D4
