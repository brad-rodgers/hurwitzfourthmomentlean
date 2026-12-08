import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Small facts shared by the assembly of Proposition 9

`exists_dyadic_J` produces the dyadic cut `2^J ≈ 2X` with `2X ≤ 2^J ≤ 4X`.

(The companion facts `ampC_eq`, `ampW_sq_eq`, `ampNu_nonneg` live in `Diag.lean`.)
-/

namespace D4

/-- **The dyadic cut.**  For `X ≥ 1` there is `J` with `2X ≤ 2^J ≤ 4X`.

`2^J` is the least power of two that is at least `2X`; it is `< 4X` because `2^(J-1) < ⌈2X⌉₊` and
a power of two strictly above `2X` would already be at least `⌈2X⌉₊`. -/
theorem exists_dyadic_J {X : ℝ} (hX : 1 ≤ X) :
    ∃ J : ℕ, 2 * X ≤ (2 : ℝ) ^ J ∧ (2 : ℝ) ^ J ≤ 4 * X := by
  have h2X : (2 : ℝ) ≤ 2 * X := by linarith
  have hm2 : 2 ≤ ⌈2 * X⌉₊ := by
    have : (2 : ℝ) ≤ ((⌈2 * X⌉₊ : ℕ) : ℝ) := le_trans h2X (Nat.le_ceil _)
    exact_mod_cast this
  set J : ℕ := Nat.clog 2 ⌈2 * X⌉₊ with hJ
  have hmono : ⌈2 * X⌉₊ ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) _
  have hge : 2 * X ≤ (2 : ℝ) ^ J := by
    have h : ((⌈2 * X⌉₊ : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast hmono
    push_cast at h
    have := Nat.le_ceil (2 * X)
    linarith
  have hJ0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h] at hmono
      simp only [pow_zero] at hmono
      omega
    · exact h
  set k : ℕ := 2 ^ (J - 1) with hk
  have hpowR : (2 : ℝ) ^ J = 2 * (k : ℝ) := by
    have h1 : J = (J - 1) + 1 := (Nat.sub_add_cancel hJ0).symm
    rw [h1, pow_succ, hk]
    push_cast
    ring
  have hklt : k < ⌈2 * X⌉₊ := Nat.pow_pred_clog_lt_self (by norm_num) hm2
  refine ⟨J, hge, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hk2X : 2 * X < (k : ℝ) := by rw [hpowR] at hcon; linarith
  have hceil : ⌈2 * X⌉₊ ≤ k := Nat.ceil_le.mpr (le_of_lt hk2X)
  omega

end D4
