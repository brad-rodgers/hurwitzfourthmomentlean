/-
  THE LOG IS IRREMOVABLE IN THE ABSOLUTE-VALUE FORM OF HILBERT'S INEQUALITY.

  Hilbert's inequality is
      |∑_{m≠n} a_m (conj b_n) / (m − n)| ≤ C ‖a‖₂ ‖b‖₂ ,   C absolute (sharp C = π).
  This file proves that the *absolute-value* (Schur / triangle-inequality) version of that
  statement, i.e.
      ∑_{m≠n} |a_m| |b_n| / |m − n| ≤ C ‖a‖₂ ‖b‖₂ ,
  is FALSE for every real `C`: on the window `{0,…,N−1}` the constant grows like `log N`.

  Precisely (all with the kernel `1/|m−n|`, diagonal `0`, window `range N`):
  * `row_sum`      : the row sums are exactly `H i + H (N−1−i)`;
  * `lower_main`   : `M * H M ≤ kernSum N` for `2M ≤ N`;
  * `no_absolute_constant` : for every `C > 0` there are `N, a, b` with
        `C ‖a‖₂ ‖b‖₂ < ∑_{m≠n}|a_m||b_n|/|m−n|`.
  Consequently there is no absolute constant for the absolute-value kernel: any proof of
  Hilbert's inequality must use cancellation between the `m<n` and `m>n` halves (indeed
  the test sequence `a = b = 1` realises `kernSum N ≍ N log N` while the *signed* form
  `∑_{m≠n} a_m b_n/(m−n)` vanishes identically — see `signed_const_eq_zero`).
-/
import Mathlib

open Finset

namespace HilbertAbs

noncomputable section

/-! ### The harmonic sum `H M = 1 + 1/2 + … + 1/M` -/

/-- `H M = 1 + 1/2 + ⋯ + 1/M`, in `ℝ` (`H 0 = 0`). -/
def H (M : ℕ) : ℝ := ∑ j ∈ Finset.range M, ((j : ℝ) + 1)⁻¹

theorem H_eq_harmonic (M : ℕ) : H M = ((harmonic M : ℚ) : ℝ) := by
  induction M with
  | zero => simp [H]
  | succ M ih =>
    have h1 : H (M + 1) = H M + ((M : ℝ) + 1)⁻¹ := by
      unfold H
      rw [Finset.sum_range_succ]
    rw [h1, ih, harmonic_succ]
    push_cast
    ring

theorem H_nonneg (M : ℕ) : 0 ≤ H M := by
  unfold H
  exact Finset.sum_nonneg (fun j _ => by positivity)

theorem H_mono : Monotone H := by
  intro M M' h
  unfold H
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun j _ _ => by positivity)

/-- `log (M+1) ≤ H M`: the harmonic sum dominates the logarithm. -/
theorem H_ge_log (M : ℕ) : Real.log ((M : ℝ) + 1) ≤ H M := by
  rw [H_eq_harmonic]
  have h := log_add_one_le_harmonic M
  push_cast at h ⊢
  exact h

/-- `H M ≤ 1 + log M`: the harmonic sum is at most the logarithm `+ 1`. -/
theorem H_le_one_add_log (M : ℕ) : H M ≤ 1 + Real.log (M : ℝ) := by
  rw [H_eq_harmonic]
  exact harmonic_le_one_add_log M

/-! ### The absolute kernel `1/|m-n|` and its row sums -/

/-- The absolute value of Hilbert's kernel, diagonal set to `0`. -/
def kern (i j : ℕ) : ℝ := if i = j then 0 else |(i : ℝ) - (j : ℝ)|⁻¹

theorem kern_nonneg (i j : ℕ) : 0 ≤ kern i j := by
  unfold kern
  split_ifs with h
  · exact le_refl 0
  · positivity

theorem kern_self (i : ℕ) : kern i i = 0 := by simp [kern]

theorem kern_comm (i j : ℕ) : kern i j = kern j i := by
  unfold kern
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), abs_sub_comm]

/-- Row sums of the absolute kernel: `∑_{j<N, j≠i} 1/|i−j| = H i + H (N−1−i)`. -/
theorem row_sum (N i : ℕ) (hi : i < N) :
    ∑ j ∈ Finset.range N, kern i j = H i + H (N - 1 - i) := by
  have hN : N = i + 1 + (N - 1 - i) := by omega
  -- the left half `j < i`
  have hhead : ∑ j ∈ Finset.range i, kern i j = H i := by
    have hstep : ∀ j ∈ Finset.range i, kern i j = ((i - j : ℕ) : ℝ)⁻¹ := by
      intro j hj
      have hji : j < i := Finset.mem_range.mp hj
      have h1 : (0 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
        have h2 : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_lt hji
        linarith
      unfold kern
      rw [if_neg (by omega : ¬ i = j), abs_of_nonneg h1, Nat.cast_sub (Nat.le_of_lt hji)]
    rw [Finset.sum_congr rfl hstep, H,
      ← Finset.sum_range_reflect (fun t : ℕ => ((t : ℝ) + 1)⁻¹) i]
    exact Finset.sum_congr rfl (fun j hj => by
      have hji : j < i := Finset.mem_range.mp hj
      have hcast : ((i - j : ℕ) : ℝ) = ((i - 1 - j : ℕ) : ℝ) + 1 := by
        have h : i - j = (i - 1 - j) + 1 := by omega
        rw [h]; push_cast; ring
      rw [hcast])
  -- the right half `i < j < N`
  have htail : ∑ t ∈ Finset.range (N - 1 - i), kern i (i + 1 + t) = H (N - 1 - i) := by
    rw [H]
    exact Finset.sum_congr rfl (fun t _ => by
      have hne : ¬ i = i + 1 + t := by omega
      have h1 : (i : ℝ) - ((i + 1 + t : ℕ) : ℝ) < 0 := by push_cast; linarith
      have hbase : -((i : ℝ) - ((i + 1 + t : ℕ) : ℝ)) = (t : ℝ) + 1 := by push_cast; ring
      unfold kern
      rw [if_neg hne, abs_of_neg h1, hbase])
  have hsplit : ∑ j ∈ Finset.range N, kern i j
      = ((∑ j ∈ Finset.range i, kern i j) + kern i i)
        + ∑ t ∈ Finset.range (N - 1 - i), kern i (i + 1 + t) := by
    conv_lhs => rw [hN]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit, hhead, kern_self, htail, add_zero]

/-! ### The double sum of the absolute kernel -/

/-- The full absolute kernel sum over the window `{0,…,N−1}`. -/
def kernSum (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, kern i j

/-- **Lower bound.** On a window of length `N ≥ 2M` the absolute kernel picks up `M · H M`
from the `M × M` block of shifted pairs; since `H M ≥ log (M+1)`, the absolute kernel sum
grows like `N log N`. -/
theorem lower_main (N M : ℕ) (hNM : 2 * M ≤ N) : (M : ℝ) * H M ≤ kernSum N := by
  have hrow : ∀ i ∈ Finset.range M, H M ≤ ∑ j ∈ Finset.range N, kern i j := by
    intro i hi
    have hiM : i < M := Finset.mem_range.mp hi
    rw [row_sum N i (by omega)]
    have h2 : M ≤ N - 1 - i := by omega
    have h1 : H M ≤ H (N - 1 - i) := H_mono h2
    have h0 : 0 ≤ H i := H_nonneg i
    linarith
  calc (M : ℝ) * H M = ∑ i ∈ Finset.range M, H M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, kern i j := Finset.sum_le_sum hrow
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, kern i j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : M ≤ N))
          (fun i _ _ => ?_)
        exact Finset.sum_nonneg (fun j _ => kern_nonneg i j)
    _ = kernSum N := rfl

/-- Hilbert's bilinear form with **absolute values** (the Schur form), over `range N`. -/
def absForm (N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |a i| * |b j| * kern i j

theorem absForm_const (N : ℕ) :
    absForm N (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = kernSum N := by
  unfold absForm kernSum
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [abs_one, one_mul, one_mul]

/-- The test sequence `a = b = 1` on `{0,…,N−1}` beats every supposed absolute constant. -/
theorem const_lower (N M : ℕ) (hNM : 2 * M ≤ N) :
    (M : ℝ) * H M ≤ absForm N (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
  rw [absForm_const]
  exact lower_main N M hNM

theorem sq_sum_one (N : ℕ) :
    ∑ i ∈ Finset.range N, ((fun _ => (1 : ℝ)) i) ^ 2 = (N : ℝ) := by
  simp

/-! ### No absolute constant exists -/

/-- **The main theorem.** For every real `C` there is a window length `N` and a pair of
sequences with `C ‖a‖₂ ‖b‖₂ < ∑_{m≠n} |a_m| |b_n| / |m−n|`. Hence the absolute-value
(Schur) form of Hilbert's inequality admits no absolute constant: the log is irremovable
there, and any proof of Hilbert's inequality must use cancellation. -/
theorem no_absolute_constant (C : ℝ) :
    ∃ (N : ℕ) (a b : ℕ → ℝ),
      C * Real.sqrt (∑ i ∈ Finset.range N, (a i) ^ 2)
          * Real.sqrt (∑ j ∈ Finset.range N, (b j) ^ 2) < absForm N a b := by
  set M : ℕ := ⌈Real.exp (2 * C + 1)⌉₊ + 1 with hM
  refine ⟨2 * M, fun _ => (1 : ℝ), fun _ => (1 : ℝ), ?_⟩
  have hlow : (M : ℝ) * H M ≤ absForm (2 * M) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) :=
    const_lower (2 * M) M le_rfl
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by simp [hM]
    exact_mod_cast this
  have hexp : Real.exp (2 * C + 1) ≤ (M : ℝ) := by
    have h1 : Real.exp (2 * C + 1) ≤ ((⌈Real.exp (2 * C + 1)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (2 * C + 1)⌉₊ : ℕ) : ℝ) ≤ (M : ℝ) := by
      have h3 : (⌈Real.exp (2 * C + 1)⌉₊ : ℕ) ≤ M := by simp [hM]
      exact_mod_cast h3
    linarith
  have hlog : 2 * C + 1 ≤ H M := by
    refine le_trans ?_ (H_ge_log M)
    calc 2 * C + 1 = Real.log (Real.exp (2 * C + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hnorm : C * Real.sqrt (∑ i ∈ Finset.range (2 * M), ((fun _ => (1 : ℝ)) i) ^ 2)
        * Real.sqrt (∑ j ∈ Finset.range (2 * M), ((fun _ => (1 : ℝ)) j) ^ 2)
      = C * ((2 : ℝ) * (M : ℝ)) := by
    rw [sq_sum_one]
    have hsq : Real.sqrt ((2 * M : ℕ) : ℝ) * Real.sqrt ((2 * M : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [mul_assoc, hsq]
    push_cast
    ring
  rw [hnorm]
  have hkey : (M : ℝ) * (2 * C + 1) ≤ absForm (2 * M) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
    have h1 : (M : ℝ) * (2 * C + 1) ≤ (M : ℝ) * H M :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hMpos)
    linarith
  have hlt : C * ((2 : ℝ) * (M : ℝ)) < (M : ℝ) * (2 * C + 1) := by nlinarith
  linarith

/-- The same statement with the window an arbitrary pair of finsets `s, t` — the shape in
which Hilbert's inequality is usually stated. -/
theorem no_absolute_constant_finset :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (s t : Finset ℕ) (a b : ℕ → ℝ),
      ∑ m ∈ s, ∑ n ∈ t, (if m = n then 0 else |a m| * |b n| / |(m : ℝ) - (n : ℝ)|)
        ≤ C * Real.sqrt (∑ m ∈ s, (a m) ^ 2) * Real.sqrt (∑ n ∈ t, (b n) ^ 2) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨N, a, b, hlt⟩ := no_absolute_constant C
  have h1 := h (Finset.range N) (Finset.range N) a b
  have h2 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (if m = n then 0 else |a m| * |b n| / |(m : ℝ) - (n : ℝ)|) = absForm N a b := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, kern_self, mul_zero]
    · unfold kern
      rw [if_neg hij, if_neg hij, div_eq_mul_inv]
  rw [h2] at h1
  exact absurd h1 (not_le.mpr hlt)

/-! ### The matching upper bound: the absolute-value constant is at most `2 H (N-1)` -/

/-- Each row of the absolute kernel is at most `2 H (N-1)`. -/
theorem row_le (N i : ℕ) (hi : i < N) :
    ∑ j ∈ Finset.range N, kern i j ≤ 2 * H (N - 1) := by
  rw [row_sum N i hi]
  have h1 : H i ≤ H (N - 1) := H_mono (by omega)
  have h2 : H (N - 1 - i) ≤ H (N - 1) := H_mono (by omega)
  linarith

/-- **Upper bound.** The absolute-value form is at most `H (N-1) (‖a‖² + ‖b‖²)`, i.e. the
absolute-value constant of Hilbert's inequality on a window of length `N` is `≤ 2 H (N-1)`,
which is `≤ 2 (1 + log N)`. Together with `lower_main` / `no_absolute_constant` this says the
optimal absolute-value constant is `Θ(log N)`: the log is a genuine lower bound, it cannot be
removed by any absolute-value argument. -/
theorem upper_main (N : ℕ) (a b : ℕ → ℝ) :
    absForm N a b
      ≤ H (N - 1) * ((∑ i ∈ Finset.range N, (a i) ^ 2) + (∑ i ∈ Finset.range N, (b i) ^ 2)) := by
  have hterm : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      |a i| * |b j| * kern i j ≤ (((a i) ^ 2 + (b j) ^ 2) / 2) * kern i j := by
    intro i _ j _
    have hk := kern_nonneg i j
    have h2 : 2 * (|a i| * |b j|) ≤ |a i| ^ 2 + |b j| ^ 2 := by
      nlinarith [sq_nonneg (|a i| - |b j|)]
    rw [sq_abs, sq_abs] at h2
    nlinarith
  refine le_trans (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hterm i hi j hj))) ?_
  -- the kernel is split off: `(a_i² + b_j²)/2 · kern i j`
  have hstep : ∀ i : ℕ, ∑ j ∈ Finset.range N, (((a i) ^ 2 + (b j) ^ 2) / 2) * kern i j
      = ((a i) ^ 2 / 2) * (∑ j ∈ Finset.range N, kern i j)
        + ∑ j ∈ Finset.range N, ((b j) ^ 2 / 2) * kern i j := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hswap : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ((b j) ^ 2 / 2) * kern i j
      = ∑ j ∈ Finset.range N, ((b j) ^ 2 / 2) * (∑ i ∈ Finset.range N, kern i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_add_distrib, hswap]
  -- bound each of the two terms by the row bound and collect
  have hrow : ∀ i ∈ Finset.range N, ∑ j ∈ Finset.range N, kern i j ≤ 2 * H (N - 1) :=
    fun i hi => row_le N i (Finset.mem_range.mp hi)
  have hrow' : ∀ j ∈ Finset.range N, ∑ i ∈ Finset.range N, kern i j ≤ 2 * H (N - 1) := by
    intro j hj
    have h := row_le N j (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl (fun i _ => kern_comm i j)]
    exact h
  have hA : ∑ i ∈ Finset.range N, ((a i) ^ 2 / 2) * (∑ j ∈ Finset.range N, kern i j)
      ≤ H (N - 1) * ∑ i ∈ Finset.range N, (a i) ^ 2 := by
    have h1 : ∑ i ∈ Finset.range N, ((a i) ^ 2 / 2) * (∑ j ∈ Finset.range N, kern i j)
        ≤ ∑ i ∈ Finset.range N, ((a i) ^ 2 / 2) * (2 * H (N - 1)) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have h0 : 0 ≤ (a i) ^ 2 / 2 := by positivity
      exact mul_le_mul_of_nonneg_left (hrow i hi) h0
    have h2 : ∑ i ∈ Finset.range N, ((a i) ^ 2 / 2) * (2 * H (N - 1))
        = H (N - 1) * ∑ i ∈ Finset.range N, (a i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hB : ∑ j ∈ Finset.range N, ((b j) ^ 2 / 2) * (∑ i ∈ Finset.range N, kern i j)
      ≤ H (N - 1) * ∑ j ∈ Finset.range N, (b j) ^ 2 := by
    have h1 : ∑ j ∈ Finset.range N, ((b j) ^ 2 / 2) * (∑ i ∈ Finset.range N, kern i j)
        ≤ ∑ j ∈ Finset.range N, ((b j) ^ 2 / 2) * (2 * H (N - 1)) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have h0 : 0 ≤ (b j) ^ 2 / 2 := by positivity
      exact mul_le_mul_of_nonneg_left (hrow' j hj) h0
    have h2 : ∑ j ∈ Finset.range N, ((b j) ^ 2 / 2) * (2 * H (N - 1))
        = H (N - 1) * ∑ j ∈ Finset.range N, (b j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  have hHnn : 0 ≤ H (N - 1) := H_nonneg _
  nlinarith [hA, hB, hHnn]

/-! ### The two-sided answer: the absolute-value constant is `Θ(log N)` -/

/-- Lower half, ratio form: on a window of length `2M` (so `‖a‖₂‖b‖₂ = 2M` for the test
sequence `a = b = 1`) the absolute-value form is at least `M · log (M+1)`, i.e. at least
`‖a‖₂‖b‖₂ · log (M+1) / 2`. -/
theorem test_form_ge (M : ℕ) :
    (M : ℝ) * Real.log ((M : ℝ) + 1)
      ≤ absForm (2 * M) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
  have hlow := const_lower (2 * M) M le_rfl
  have hlog : Real.log ((M : ℝ) + 1) ≤ H M := H_ge_log M
  have hM' : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

/-- Reading the upper bound with `H (N-1) ≤ 1 + log N`: on any window of length `N` the
absolute-value constant is at most `2 (1 + log N)`. -/
theorem abs_upper_log (N : ℕ) (a b : ℕ → ℝ) :
    absForm N a b ≤ (1 + Real.log (N : ℝ))
      * ((∑ i ∈ Finset.range N, (a i) ^ 2) + (∑ j ∈ Finset.range N, (b j) ^ 2)) := by
  have h1 := upper_main N a b
  have h2 : H (N - 1) ≤ 1 + Real.log (N : ℝ) := by
    have hlog : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      rcases Nat.eq_zero_or_pos N with hN0 | hN0
      · subst hN0; simp
      · have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
          have : N - 1 ≤ N := by omega
          exact_mod_cast this
        rcases Nat.eq_zero_or_pos (N - 1) with h | h
        · rw [h]
          simp only [Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (by exact_mod_cast hN0)
        · exact Real.log_le_log (by exact_mod_cast h) hle
    have h3 := H_le_one_add_log (N - 1)
    linarith
  have hA : (0 : ℝ) ≤ ∑ i ∈ Finset.range N, (a i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB : (0 : ℝ) ≤ ∑ j ∈ Finset.range N, (b j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hH : 0 ≤ H (N - 1) := H_nonneg _
  nlinarith

/-! ### The signed form on the same test sequence vanishes -/

/-- Signed row sums: `∑_{j<N, j≠i} 1/(i−j) = H i − H (N−1−i)` (note the minus). -/
theorem row_signed (N i : ℕ) (hi : i < N) :
    ∑ j ∈ Finset.range N, (if i = j then 0 else ((i : ℝ) - (j : ℝ))⁻¹)
      = H i - H (N - 1 - i) := by
  have hN : N = i + 1 + (N - 1 - i) := by omega
  have hhead : ∑ j ∈ Finset.range i, (if i = j then 0 else ((i : ℝ) - (j : ℝ))⁻¹) = H i := by
    have hstep : ∀ j ∈ Finset.range i,
        (if i = j then 0 else ((i : ℝ) - (j : ℝ))⁻¹) = ((i - j : ℕ) : ℝ)⁻¹ := by
      intro j hj
      have hji : j < i := Finset.mem_range.mp hj
      rw [if_neg (by omega : ¬ i = j), Nat.cast_sub (Nat.le_of_lt hji)]
    rw [Finset.sum_congr rfl hstep, H,
      ← Finset.sum_range_reflect (fun t : ℕ => ((t : ℝ) + 1)⁻¹) i]
    exact Finset.sum_congr rfl (fun j hj => by
      have hji : j < i := Finset.mem_range.mp hj
      have hcast : ((i - j : ℕ) : ℝ) = ((i - 1 - j : ℕ) : ℝ) + 1 := by
        have h : i - j = (i - 1 - j) + 1 := by omega
        rw [h]; push_cast; ring
      rw [hcast])
  have htail : ∑ t ∈ Finset.range (N - 1 - i),
      (if i = i + 1 + t then 0 else ((i : ℝ) - ((i + 1 + t : ℕ) : ℝ))⁻¹)
      = -H (N - 1 - i) := by
    rw [H, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun t _ => by
      rw [if_neg (by omega : ¬ i = i + 1 + t)]
      have hbase : ((i : ℝ) - ((i + 1 + t : ℕ) : ℝ)) = -((t : ℝ) + 1) := by push_cast; ring
      rw [hbase, inv_neg])
  have hsplit : ∑ j ∈ Finset.range N, (if i = j then 0 else ((i : ℝ) - (j : ℝ))⁻¹)
      = ((∑ j ∈ Finset.range i, (if i = j then 0 else ((i : ℝ) - (j : ℝ))⁻¹))
          + (if i = i then 0 else ((i : ℝ) - (i : ℝ))⁻¹))
        + ∑ t ∈ Finset.range (N - 1 - i),
            (if i = i + 1 + t then 0 else ((i : ℝ) - ((i + 1 + t : ℕ) : ℝ))⁻¹) := by
    conv_lhs => rw [hN]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit, hhead, htail, if_pos rfl]
  ring

/-- **The sharpest illustration of the obstruction.** On the test sequence `a = b = 1`,
which makes the *absolute-value* form as large as `≈ N log N` (`lower_main`), the *signed*
Hilbert form is exactly `0`: the two halves `m<n` and `m>n` cancel identically. Hence
Hilbert's inequality is not a quantitative refinement of an absolute-value estimate — its
entire content is that antisymmetry. -/
theorem signed_const_eq_zero (N : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (if i = j then 0 else ((i : ℝ) - (j : ℝ))⁻¹) = 0 := by
  rw [Finset.sum_congr rfl (fun i hi => row_signed N i (Finset.mem_range.mp hi))]
  rw [Finset.sum_sub_distrib, Finset.sum_range_reflect (fun t => H t) N, sub_self]

end

end HilbertAbs
