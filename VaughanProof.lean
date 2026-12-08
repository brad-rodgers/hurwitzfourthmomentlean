import Lemma8

/-
Vaughan's lemma with explicit constant 24 — PART B (block bound, Lemma 4 of the proof document).

Namespace `Vaughan`.  Everything here depends only on `Lemma8` (which supplies
`Hurwitz.HurwitzLemma3.nint`); nothing else is imported.

Main result: `Vaughan.block_bound` (Lemma 4 of the document), plus the variants
`block_bound_nat` (summation index in `ℕ`, the shape of Lemma 5's blocks) and
`block_bound_beta` (hypothesis `|β| ≤ 1/q²`, argument `(n₀+r)(p/q + β)`).

Note: `p.natAbs.Coprime q` is an essential hypothesis of the block bound — it is
used through the residue bijection (Lemma 3), and without it the statement is
false (e.g. `q = 100`, `p = 100`, `α = 1 + 10⁻⁴`, `Y = 10⁴`, `n₀ = 0`).
-/

open scoped BigOperators

namespace Vaughan

/-! ## (F1)--(F3), (T1)--(T2): the `nint` and term-function facts (Part A, proved here
so that this file is self-contained) -/

/-- (F1), second half: `nint` is invariant under integer translations. -/
theorem nint_add_intCast (x : ℝ) (k : ℤ) : Hurwitz.HurwitzLemma3.nint (x + k)
    = Hurwitz.HurwitzLemma3.nint x := by
  simp only [Hurwitz.HurwitzLemma3.nint, round_add_intCast]
  push_cast
  ring_nf

/-- (F2): `nint (x + δ) ≥ nint x - |δ|`. -/
theorem nint_ge_sub (x δ : ℝ) :
    Hurwitz.HurwitzLemma3.nint x - |δ| ≤ Hurwitz.HurwitzLemma3.nint (x + δ) := by
  have h := Hurwitz.HurwitzLemma3.nint_le_abs_sub_intCast x (round (x + δ))
  have h2 : |x - (round (x + δ) : ℝ)| ≤ |x + δ - (round (x + δ) : ℝ)| + |δ| := by
    have he : x - (round (x + δ) : ℝ) = (x + δ - (round (x + δ) : ℝ)) - δ := by ring
    rw [he]
    exact abs_sub _ _
  simp only [Hurwitz.HurwitzLemma3.nint] at *
  linarith

/-- (F3): for `0 ≤ x < 1`, `nint x = min x (1 - x)`. -/
theorem nint_eq_min (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Hurwitz.HurwitzLemma3.nint x = min x (1 - x) := by
  rw [Hurwitz.HurwitzLemma3.nint, abs_sub_round_eq_min,
    show Int.fract x = x from Int.fract_eq_self.mpr ⟨h0, h1⟩]

/-- (T2): if the distance is at least `c > 0`, the term is at most `1/c`. -/
theorem term_le_inv {Y x c : ℝ} (hc : 0 < c) (h : c ≤ Hurwitz.HurwitzLemma3.nint x) :
    min Y (1 / Hurwitz.HurwitzLemma3.nint x) ≤ 1 / c :=
  le_trans (min_le_right _ _) (one_div_le_one_div_of_le hc h)

/-- (T1), upper half. -/
theorem term_le (Y x : ℝ) : min Y (1 / Hurwitz.HurwitzLemma3.nint x) ≤ Y := min_le_left _ _

/-- (T1), lower half. -/
theorem term_nonneg {Y : ℝ} (hY : 0 ≤ Y) (x : ℝ) : 0 ≤ min Y (1 / Hurwitz.HurwitzLemma3.nint x) :=
  le_min hY (by have := Hurwitz.HurwitzLemma3.nint_nonneg x; positivity)

/-- Lemma 2 of the document: `1/min(a,b) ≤ 1/a + 1/b` for `a,b > 0`. -/
theorem inv_min_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 / min a b ≤ 1 / a + 1 / b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    have : 0 < 1 / b := by positivity
    linarith
  · rw [min_eq_right h]
    have : 0 < 1 / a := by positivity
    linarith

/-- Lemma 1 of the document (harmonic bound), `Icc` form. -/
theorem harmonic_le_log (q : ℕ) (hq : 1 ≤ q) (M : ℕ) (hM : M ≤ q) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / m ≤ 1 + Real.log (q : ℝ) := by
  have hstep : ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hstep]
  have h2 : (harmonic M : ℝ) ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M
  have h3 : Real.log (M : ℝ) ≤ Real.log (q : ℝ) := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h]
      simp only [Nat.cast_zero, Real.log_zero]
      have : (0 : ℝ) ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      linarith
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hM)
  linarith

/-- Lemma 1 of the document, `range` form (used in Step 5 of the block bound). -/
theorem harmonic_range_le_log (q n : ℕ) (hq : 1 ≤ q) (hn : n ≤ q) :
    ∑ t ∈ Finset.range n, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ 1 + Real.log (q : ℝ) := by
  have hstep : ∑ t ∈ Finset.range n, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) = (harmonic n : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hstep]
  have h2 : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  have h3 : Real.log (n : ℝ) ≤ Real.log (q : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]
      simp only [Nat.cast_zero, Real.log_zero]
      have : (0 : ℝ) ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      linarith
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hn)
  linarith

/-! ## Residues (Lemma 3 of the document) -/

/-- If `Q > 0`, `Q ∣ d` and `|d| < Q` then `d = 0`. -/
theorem int_eq_zero_of_dvd_of_abs_lt {Q d : ℤ} (hQ : 0 < Q) (hdvd : Q ∣ d) (hlt : |d| < Q) :
    d = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k = 0 := by
    by_contra h
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : |Q * k| = Q * |k| := by rw [abs_mul, abs_of_pos hQ]
    rw [h2] at hlt
    nlinarith
  rw [hk, mul_zero]

/-- Lemma 3(b) of the document, injectivity part: for `1 ≤ q` and `p` coprime to `q`,
`r ↦ (r p) mod q` is injective on `{1, …, q}`. -/
theorem residue_inj {q : ℕ} (hq : 1 ≤ q) {p : ℤ} (hcop : p.natAbs.Coprime q) :
    ∀ r r' : ℤ, r ∈ Finset.Icc (1 : ℤ) (q : ℤ) → r' ∈ Finset.Icc (1 : ℤ) (q : ℤ) →
      (r * p) % (q : ℤ) = (r' * p) % (q : ℤ) → r = r' := by
  intro r r' hr hr' heq
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  -- `q ∣ p * (r - r')`
  have hdvd : (q : ℤ) ∣ p * (r - r') := by
    have h2 : (r * p - r' * p) % (q : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
    have h3 : (q : ℤ) ∣ (r * p - r' * p) := Int.dvd_iff_emod_eq_zero.mpr h2
    have he : r * p - r' * p = p * (r - r') := by ring
    rwa [he] at h3
  have hgcd : Int.gcd (q : ℤ) p = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hcop.symm
  have hdvd2 : (q : ℤ) ∣ (r - r') := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hgcd
  have h1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have h2 : r ≤ (q : ℤ) := (Finset.mem_Icc.mp hr).2
  have h1' : 1 ≤ r' := (Finset.mem_Icc.mp hr').1
  have h2' : r' ≤ (q : ℤ) := (Finset.mem_Icc.mp hr').2
  have hlt : |r - r'| < (q : ℤ) := by
    rw [abs_lt]
    omega
  have h0 : r - r' = 0 := int_eq_zero_of_dvd_of_abs_lt hqZ hdvd2 hlt
  omega

/-- Lemma 3, injectivity of the shifted residue map `r ↦ (m + r p) mod q` on `{1, …, q}`. -/
theorem residue_shift_inj {q : ℕ} (hq : 1 ≤ q) {p : ℤ} (hcop : p.natAbs.Coprime q) (m : ℤ) :
    ∀ r r' : ℤ, r ∈ Finset.Icc (1 : ℤ) (q : ℤ) → r' ∈ Finset.Icc (1 : ℤ) (q : ℤ) →
      (m + (r * p) % (q : ℤ)) % (q : ℤ) = (m + (r' * p) % (q : ℤ)) % (q : ℤ) → r = r' := by
  intro r r' hr hr' heq
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  apply residue_inj hq hcop r r' hr hr'
  -- reduce `(m + s) % q = (m + s') % q` to `s = s'`
  have h2 : (m + (r * p) % (q : ℤ) - (m + (r' * p) % (q : ℤ))) % (q : ℤ) = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
  have h3 : (q : ℤ) ∣ (m + (r * p) % (q : ℤ) - (m + (r' * p) % (q : ℤ))) :=
    Int.dvd_iff_emod_eq_zero.mpr h2
  have he : m + (r * p) % (q : ℤ) - (m + (r' * p) % (q : ℤ))
      = (r * p) % (q : ℤ) - (r' * p) % (q : ℤ) := by ring
  rw [he] at h3
  have hb1 : 0 ≤ (r * p) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hqZ)
  have hb2 : (r * p) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have hc1 : 0 ≤ (r' * p) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hqZ)
  have hc2 : (r' * p) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have hlt : |(r * p) % (q : ℤ) - (r' * p) % (q : ℤ)| < (q : ℤ) := by
    rw [abs_lt]
    omega
  have h0 : (r * p) % (q : ℤ) - (r' * p) % (q : ℤ) = 0 :=
    int_eq_zero_of_dvd_of_abs_lt hqZ h3 hlt
  omega

/-! ## Step 5 alone: the sum over the residues -/

/-- The dominating function `g` of Step 5 of the document: for a residue `m` with
`min m (q-1-m) ≤ 1` it is `Y`, and otherwise it is
`q (1/(m-1) + 1/(q-2-m))` (with truncated subtraction; in the relevant range
`2 ≤ m ≤ q-3` this is the honest expression). -/
noncomputable def Gf (q : ℕ) (Y : ℝ) (m : ℕ) : ℝ :=
  if min m (q - 1 - m) ≤ 1 then Y
  else (q : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) + 1 / ((q - 2 - m : ℕ) : ℝ))

theorem Gf_nonneg {q : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (m : ℕ) : 0 ≤ Gf q Y m := by
  simp only [Gf]
  by_cases h : min m (q - 1 - m) ≤ 1
  · rw [if_pos h]; exact hY
  · rw [if_neg h]
    have h1 : (0 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) + 1 / ((q - 2 - m : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (q : ℝ) := by positivity
    nlinarith

theorem sum_Gf_le (q : ℕ) (hq : 1 ≤ q) (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ m ∈ Finset.range q, Gf q Y m ≤ 4 * Y + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  -- split the sum at the condition `min m (q-1-m) ≤ 1`
  have hsplit : ∑ m ∈ Finset.range q, Gf q Y m
      = (∑ m ∈ (Finset.range q).filter (fun m => min m (q - 1 - m) ≤ 1), Y)
        + ∑ m ∈ (Finset.range q).filter (fun m => ¬ (min m (q - 1 - m) ≤ 1)),
            (q : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) + 1 / ((q - 2 - m : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q)
      (fun m => min m (q - 1 - m) ≤ 1) (Gf q Y)]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro m hm
      simp only [Gf]
      rw [if_pos (Finset.mem_filter.mp hm).2]
    · refine Finset.sum_congr rfl ?_
      intro m hm
      simp only [Gf]
      rw [if_neg (Finset.mem_filter.mp hm).2]
  rw [hsplit]
  -- the `≤ 1` part: at most four indices
  have hcard : ((Finset.range q).filter (fun m => min m (q - 1 - m) ≤ 1)).card ≤ 4 := by
    have hsub : (Finset.range q).filter (fun m => min m (q - 1 - m) ≤ 1)
        ⊆ ({0, 1, q - 2, q - 1} : Finset ℕ) := by
      intro m hm
      obtain ⟨hmr, hpm⟩ := Finset.mem_filter.mp hm
      have hmq : m ≤ q - 1 := by have := Finset.mem_range.mp hmr; omega
      have hcases : m ≤ 1 ∨ q - 2 ≤ m := by
        by_contra h
        push_neg at h
        obtain ⟨h1, h2⟩ := h
        have h3 : 2 ≤ q - 1 - m := by omega
        have h4 : 2 ≤ min m (q - 1 - m) := le_min h1 h3
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc ((Finset.range q).filter (fun m => min m (q - 1 - m) ≤ 1)).card
        ≤ ({0, 1, q - 2, q - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 4 := Finset.card_le_four
  have hpart1 : ∑ m ∈ (Finset.range q).filter (fun m => min m (q - 1 - m) ≤ 1), Y ≤ 4 * Y := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((Finset.range q).filter (fun m => min m (q - 1 - m) ≤ 1)).card : ℝ) ≤ 4 := by
      exact_mod_cast hcard
    nlinarith
  -- the `≥ 2` part: reindex `m ↦ m - 2` and `m ↦ q - 3 - m` into `range (q-4)`
  have hpiece1 : ∑ m ∈ Finset.Icc 2 (q - 3), (1 : ℝ) / ((m - 1 : ℕ) : ℝ)
      = ∑ t ∈ Finset.range (q - 4), (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    refine Finset.sum_nbij (fun m : ℕ => m - 2) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_range]
      omega
    · intro m1 hm1 m2 hm2 h
      have e1 : 2 ≤ m1 ∧ m1 ≤ q - 3 := by simpa [Finset.mem_Icc] using hm1
      have e2 : 2 ≤ m2 ∧ m2 ≤ q - 3 := by simpa [Finset.mem_Icc] using hm2
      beta_reduce at h
      have h' : m1 - 2 = m2 - 2 := h
      omega
    · intro t ht
      have ht' : t < q - 4 := by simpa using ht
      refine ⟨t + 2, ?_, ?_⟩
      · show t + 2 ∈ Finset.Icc 2 (q - 3)
        simp only [Finset.mem_Icc]
        omega
      · show t + 2 - 2 = t
        omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      show (1 : ℝ) / ((m - 1 : ℕ) : ℝ) = (1 : ℝ) / ((m - 2 + 1 : ℕ) : ℝ)
      rw [show m - 2 + 1 = m - 1 by omega]
  have hpiece2 : ∑ m ∈ Finset.Icc 2 (q - 3), (1 : ℝ) / ((q - 2 - m : ℕ) : ℝ)
      = ∑ t ∈ Finset.range (q - 4), (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    refine Finset.sum_nbij (fun m : ℕ => q - 3 - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_range]
      omega
    · intro m1 hm1 m2 hm2 h
      have e1 : 2 ≤ m1 ∧ m1 ≤ q - 3 := by simpa [Finset.mem_Icc] using hm1
      have e2 : 2 ≤ m2 ∧ m2 ≤ q - 3 := by simpa [Finset.mem_Icc] using hm2
      beta_reduce at h
      have h' : q - 3 - m1 = q - 3 - m2 := h
      omega
    · intro t ht
      have ht' : t < q - 4 := by simpa using ht
      refine ⟨q - 3 - t, ?_, ?_⟩
      · show q - 3 - t ∈ Finset.Icc 2 (q - 3)
        simp only [Finset.mem_Icc]
        omega
      · show q - 3 - (q - 3 - t) = t
        omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      show (1 : ℝ) / ((q - 2 - m : ℕ) : ℝ)
        = (1 : ℝ) / ((q - 3 - m + 1 : ℕ) : ℝ)
      rw [show q - 2 - m = q - 3 - m + 1 by omega]
  have hBsub : (Finset.range q).filter (fun m => ¬ (min m (q - 1 - m) ≤ 1))
      ⊆ Finset.Icc 2 (q - 3) := by
    intro m hm
    obtain ⟨hmr, hpm⟩ := Finset.mem_filter.mp hm
    have hmq : m ≤ q - 1 := by have := Finset.mem_range.mp hmr; omega
    have hmin : 2 ≤ min m (q - 1 - m) := by omega
    have h2 : 2 ≤ m := le_trans hmin (min_le_left _ _)
    have h3 : 2 ≤ q - 1 - m := le_trans hmin (min_le_right _ _)
    simp only [Finset.mem_Icc]
    omega
  have hpart2 : ∑ m ∈ (Finset.range q).filter (fun m => ¬ (min m (q - 1 - m) ≤ 1)),
        (q : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) + 1 / ((q - 2 - m : ℕ) : ℝ))
      ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h1 : ∑ m ∈ (Finset.range q).filter (fun m => ¬ (min m (q - 1 - m) ≤ 1)),
          (q : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) + 1 / ((q - 2 - m : ℕ) : ℝ))
        = (q : ℝ) * ∑ m ∈ (Finset.range q).filter (fun m => ¬ (min m (q - 1 - m) ≤ 1)),
            (1 / ((m - 1 : ℕ) : ℝ) + 1 / ((q - 2 - m : ℕ) : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    rw [h1]
    have h2 : ∑ m ∈ (Finset.range q).filter (fun m => ¬ (min m (q - 1 - m) ≤ 1)),
          (1 / ((m - 1 : ℕ) : ℝ) + 1 / ((q - 2 - m : ℕ) : ℝ))
        ≤ 2 * ∑ t ∈ Finset.range (q - 4), (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hBsub ?_) ?_
      · intro m _ _
        positivity
      · rw [Finset.sum_add_distrib, hpiece1, hpiece2]
        linarith
    have h3 : ∑ t ∈ Finset.range (q - 4), (1 : ℝ) / ((t + 1 : ℕ) : ℝ)
        ≤ 1 + Real.log (q : ℝ) := harmonic_range_le_log q (q - 4) hq (by omega)
    nlinarith
  linarith



/-! ## The block bound (Lemma 4 of the document) -/

/-- The residue of `r * p` modulo `q`, as an integer in `[0, q)`. -/
def res (p : ℤ) (q : ℕ) (r : ℤ) : ℤ := (r * p) % (q : ℤ)

/-- The shifted residue `(m + r p) mod q`, as a natural number in `[0, q)`. -/
def jmap (p : ℤ) (q : ℕ) (m : ℤ) (r : ℤ) : ℕ := ((m + res p q r) % (q : ℤ)).toNat

/-- The integer by which `θ + r p/q` exceeds `(jmap r + φ)/q`. -/
def shift (p : ℤ) (q : ℕ) (m : ℤ) (r : ℤ) : ℤ :=
  (r * p) / (q : ℤ) + (m + res p q r) / (q : ℤ)

theorem res_nonneg (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (r : ℤ) : 0 ≤ res p q r :=
  Int.emod_nonneg _ (ne_of_gt (by exact_mod_cast hq : (0 : ℤ) < (q : ℤ)))

theorem res_lt (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (r : ℤ) : res p q r < (q : ℤ) :=
  Int.emod_lt_of_pos _ (by exact_mod_cast hq : (0 : ℤ) < (q : ℤ))

/-- The shift `jmap` takes values in `{0, …, q-1}`. -/
theorem jmap_lt (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (m : ℤ) (r : ℤ) : jmap p q m r < q := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have h1 : (m + res p q r) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have h2 : ((jmap p q m r : ℕ) : ℤ) = (m + res p q r) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hqZ))
  have : ((jmap p q m r : ℕ) : ℤ) < (q : ℤ) := by rw [h2]; exact h1
  exact_mod_cast this

/-- **Lemma 4 of the document (block bound).**  Let `1 ≤ q`, `1 ≤ Y`, let `p` be coprime
to `q`, and let `α` be within `1/q²` of `p/q`.  Then any `q` consecutive values of
`n ↦ min Y (1/‖nα‖)` sum to at most `4Y + 2q(1 + log q)`.

The coprimality hypothesis is essential: it is the one used through Lemma 3
(`p.natAbs.Coprime q`); without it the statement is false. -/
theorem block_bound (q : ℕ) (hq : 1 ≤ q) (Y : ℝ) (hY : 1 ≤ Y)
    (α : ℝ) (p : ℤ) (hcop : p.natAbs.Coprime q) (n₀ : ℤ)
    (hα : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
        min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α))
      ≤ 4 * Y + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqZ0 : (q : ℤ) ≠ 0 := ne_of_gt hqZ
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  -- `β = α - p/q`
  set β : ℝ := α - (p : ℝ) / (q : ℝ) with hβdef
  have hβabs : |β| ≤ 1 / (q : ℝ) ^ 2 := by rw [hβdef]; exact hα
  have hαeq : α = (p : ℝ) / (q : ℝ) + β := by rw [hβdef]; ring
  -- `θ = n₀ α`, and its position `(mm + φ)/q` modulo `1/q`
  set θ : ℝ := (n₀ : ℝ) * α with hθdef
  set mm : ℤ := ⌊(q : ℝ) * θ⌋ with hmmdef
  set φ : ℝ := Int.fract ((q : ℝ) * θ) with hφdef
  have hqθ : (q : ℝ) * θ = (mm : ℝ) + φ := by
    rw [hmmdef, hφdef]
    exact (Int.floor_add_fract ((q : ℝ) * θ)).symm
  have hφ0 : 0 ≤ φ := by rw [hφdef]; exact Int.fract_nonneg _
  have hφ1 : φ < 1 := by rw [hφdef]; exact Int.fract_lt_one _
  -- Step 1 + 2: the decomposition `θ + r p/q = (jmap r + φ)/q + (integer)`
  have h1Z : ∀ r : ℤ, (q : ℤ) * ((r * p) / (q : ℤ)) + res p q r = r * p := by
    intro r
    simpa only [res] using Int.mul_ediv_add_emod (r * p) (q : ℤ)
  have h2Z : ∀ r : ℤ, (q : ℤ) * ((mm + res p q r) / (q : ℤ)) + (jmap p q mm r : ℤ)
      = mm + res p q r := by
    intro r
    have := Int.mul_ediv_add_emod (mm + res p q r) (q : ℤ)
    have hj : ((jmap p q mm r : ℕ) : ℤ) = (mm + res p q r) % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ0)
    rw [hj]
    exact this
  have hZK : ∀ r : ℤ, (q : ℤ) * shift p q mm r = r * p + mm - (jmap p q mm r : ℤ) := by
    intro r
    simp only [shift]
    rw [mul_add]
    linarith [h1Z r, h2Z r]
  have hkey : ∀ r : ℤ, θ + (r : ℝ) * ((p : ℝ) / (q : ℝ))
      = ((jmap p q mm r : ℝ) + φ) / (q : ℝ) + (shift p q mm r : ℝ) := by
    intro r
    have hZK' : (q : ℝ) * (shift p q mm r : ℝ)
        = (r : ℝ) * (p : ℝ) + (mm : ℝ) - ((jmap p q mm r : ℕ) : ℝ) := by
      have hc := congrArg (fun z : ℤ => (z : ℝ)) (hZK r)
      push_cast at hc
      exact hc
    have hl : (q : ℝ) * (θ + (r : ℝ) * ((p : ℝ) / (q : ℝ)))
        = (q : ℝ) * θ + (r : ℝ) * (p : ℝ) := by
      rw [mul_add]
      congr 1
      field_simp
    have h1 : (q : ℝ) * (((jmap p q mm r : ℝ) + φ) / (q : ℝ))
        = (jmap p q mm r : ℝ) + φ := mul_div_cancel₀ _ (ne_of_gt hqR)
    have hmul : (q : ℝ) * (θ + (r : ℝ) * ((p : ℝ) / (q : ℝ)))
        = (q : ℝ) * (((jmap p q mm r : ℝ) + φ) / (q : ℝ) + (shift p q mm r : ℝ)) := by
      rw [hl, mul_add, h1, hZK']
      linarith [hqθ]
    exact mul_left_cancel₀ (ne_of_gt hqR) hmul
  -- the decomposition of `(n₀ + r) α`
  have hdecomp : ∀ r : ℤ, (((n₀ + r : ℤ) : ℝ) * α)
      = (((jmap p q mm r : ℝ) + φ) / (q : ℝ) + (shift p q mm r : ℝ)) + (r : ℝ) * β := by
    intro r
    have h1 : (((n₀ + r : ℤ) : ℝ) * α) = θ + (r : ℝ) * α := by
      rw [hθdef]; push_cast; ring
    have h2 : θ + (r : ℝ) * ((p : ℝ) / (q : ℝ) + β)
        = (θ + (r : ℝ) * ((p : ℝ) / (q : ℝ))) + (r : ℝ) * β := by ring
    rw [h1, hαeq, h2, hkey r]
  -- Step 3: the lower bound for `nint ((n₀ + r) α)`
  have hnint : ∀ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
      (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1) / (q : ℝ)
        ≤ Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    -- `x_r ∈ [0,1)`
    have hx0 : 0 ≤ ((jmap p q mm r : ℝ) + φ) / (q : ℝ) := by positivity
    have hx1 : ((jmap p q mm r : ℝ) + φ) / (q : ℝ) < 1 := by
      rw [div_lt_one hqR]
      have hjm : jmap p q mm r ≤ q - 1 := by have := jmap_lt p q hq mm r; omega
      have h1 : (jmap p q mm r : ℝ) ≤ (q : ℝ) - 1 := by
        have e : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]
          norm_num
        rw [← e]
        exact_mod_cast hjm
      linarith
    -- Step 3: `nint x_r ≥ min(j, q-1-j)/q`
    have hnx : (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ)) / (q : ℝ)
        ≤ Hurwitz.HurwitzLemma3.nint (((jmap p q mm r : ℝ) + φ) / (q : ℝ)) := by
      rw [nint_eq_min _ hx0 hx1]
      have hjm : jmap p q mm r ≤ q - 1 := by have := jmap_lt p q hq mm r; omega
      have hle1 : (jmap p q mm r : ℝ) / (q : ℝ)
          ≤ ((jmap p q mm r : ℝ) + φ) / (q : ℝ) := by
        rw [div_le_div_iff_of_pos_right hqR]
        linarith
      have hle2 : (((q - 1 - jmap p q mm r : ℕ)) : ℝ) / (q : ℝ)
          ≤ 1 - ((jmap p q mm r : ℝ) + φ) / (q : ℝ) := by
        have key : ((q : ℝ) - 1 - (jmap p q mm r : ℝ))
            ≤ ((q : ℝ) - ((jmap p q mm r : ℝ) + φ)) := by linarith
        calc (((q - 1 - jmap p q mm r : ℕ)) : ℝ) / (q : ℝ)
            = ((q : ℝ) - 1 - (jmap p q mm r : ℝ)) / (q : ℝ) := by
              rw [Nat.cast_sub hjm, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          _ ≤ ((q : ℝ) - ((jmap p q mm r : ℝ) + φ)) / (q : ℝ) := by
              rw [div_le_div_iff_of_pos_right hqR]
              exact key
          _ = 1 - ((jmap p q mm r : ℝ) + φ) / (q : ℝ) := by
              field_simp
      calc (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ)) / (q : ℝ)
          = min ((jmap p q mm r : ℝ) / (q : ℝ))
              ((((q - 1 - jmap p q mm r : ℕ)) : ℝ) / (q : ℝ)) := by
            rw [Nat.cast_min]
            exact (min_div_div_right hqR.le _ _).symm
        _ ≤ min (((jmap p q mm r : ℝ) + φ) / (q : ℝ))
              (1 - ((jmap p q mm r : ℝ) + φ) / (q : ℝ)) := min_le_min hle1 hle2
    -- Step 1: `|r β| ≤ 1/q`
    have hrβ : |(r : ℝ) * β| ≤ 1 / (q : ℝ) := by
      have hr0 : (0 : ℤ) ≤ r := by omega
      have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      have hrq : |(r : ℝ)| ≤ (q : ℝ) := by
        rw [abs_of_nonneg hr0']
        exact_mod_cast hr2
      calc |(r : ℝ) * β| = |(r : ℝ)| * |β| := abs_mul _ _
        _ ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) := mul_le_mul hrq hβabs (abs_nonneg _) hqR.le
        _ = 1 / (q : ℝ) := by field_simp
    -- assemble
    have hstep : (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ)) / (q : ℝ) - 1 / (q : ℝ)
        ≤ Hurwitz.HurwitzLemma3.nint ((((jmap p q mm r : ℝ) + φ) / (q : ℝ)) + (r : ℝ) * β) := by
      have h2 := nint_ge_sub (((jmap p q mm r : ℝ) + φ) / (q : ℝ)) ((r : ℝ) * β)
      linarith
    rw [hdecomp r]
    have hshift : Hurwitz.HurwitzLemma3.nint
          ((((jmap p q mm r : ℝ) + φ) / (q : ℝ) + (shift p q mm r : ℝ)) + (r : ℝ) * β)
        = Hurwitz.HurwitzLemma3.nint ((((jmap p q mm r : ℝ) + φ) / (q : ℝ)) + (r : ℝ) * β) := by
      rw [show (((jmap p q mm r : ℝ) + φ) / (q : ℝ) + (shift p q mm r : ℝ)) + (r : ℝ) * β
          = ((((jmap p q mm r : ℝ) + φ) / (q : ℝ)) + (r : ℝ) * β) + (shift p q mm r : ℝ)
          from by ring]
      rw [nint_add_intCast]
    rw [hshift]
    have heq : (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ)) / (q : ℝ) - 1 / (q : ℝ)
        = ((((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ)) - 1) / (q : ℝ) := by ring
    rw [heq] at hstep
    exact hstep
  -- Step 4: the pointwise comparison with `Gf`
  have hpt : ∀ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
      min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α)) ≤ Gf q Y (jmap p q mm r) := by
    intro r hr
    have hlow := hnint r hr
    have hjm : jmap p q mm r ≤ q - 1 := by have := jmap_lt p q hq mm r; omega
    by_cases hcase : min (jmap p q mm r) (q - 1 - jmap p q mm r) ≤ 1
    · have hG : Gf q Y (jmap p q mm r) = Y := by
        simp only [Gf]; rw [if_pos hcase]
      rw [hG]
      exact term_le Y _
    · -- here `min j (q-1-j) ≥ 2`
      have hii2 : 2 ≤ min (jmap p q mm r) (q - 1 - jmap p q mm r) := by omega
      have i1 : 2 ≤ jmap p q mm r := le_trans hii2 (min_le_left _ _)
      have i2 : 2 ≤ q - 1 - jmap p q mm r := le_trans hii2 (min_le_right _ _)
      have hcle : (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1) / (q : ℝ)
          ≤ Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α) := hlow
      have hcpos : 0 < (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1) / (q : ℝ) := by
        apply div_pos _ hqR
        have : (2 : ℝ) ≤ ((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) := by
          exact_mod_cast hii2
        linarith
      have hterm : min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α))
          ≤ 1 / ((((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1) / (q : ℝ)) :=
        term_le_inv hcpos hcle
      have hinv : 1 / ((((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1) / (q : ℝ))
          = (q : ℝ) / (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1) := by
        field_simp
      rw [hinv] at hterm
      -- convert `min j (q-1-j) - 1` into `min (j-1) (q-2-j)`
      have hnat : min (jmap p q mm r) (q - 1 - jmap p q mm r) - 1
          = min (jmap p q mm r - 1) (q - 2 - jmap p q mm r) := by omega
      have hcast : (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1)
          = (((min (jmap p q mm r - 1) (q - 2 - jmap p q mm r) : ℕ)) : ℝ) := by
        rw [← hnat, Nat.cast_sub (by omega : 1 ≤ min (jmap p q mm r) (q - 1 - jmap p q mm r)),
          Nat.cast_one]
      have hpos1 : (0 : ℝ) < ((jmap p q mm r - 1 : ℕ) : ℝ) := by
        have : 0 < jmap p q mm r - 1 := by omega
        exact_mod_cast this
      have hpos2 : (0 : ℝ) < ((q - 2 - jmap p q mm r : ℕ) : ℝ) := by
        have : 0 < q - 2 - jmap p q mm r := by omega
        exact_mod_cast this
      have hinvm := inv_min_le hpos1 hpos2
      have hG : Gf q Y (jmap p q mm r)
          = (q : ℝ) * (1 / ((jmap p q mm r - 1 : ℕ) : ℝ)
              + 1 / ((q - 2 - jmap p q mm r : ℕ) : ℝ)) := by
        simp only [Gf]; rw [if_neg hcase]
      rw [hG]
      have hterm' : min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α))
          ≤ (q : ℝ) / (((min (jmap p q mm r) (q - 1 - jmap p q mm r) : ℕ) : ℝ) - 1) := hterm
      refine le_trans hterm' ?_
      rw [hcast, Nat.cast_min, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinvm hqR.le
  -- Step 5: reindex and sum
  have hinj : Set.InjOn (jmap p q mm) (↑(Finset.Icc (1 : ℤ) (q : ℤ)) : Set ℤ) := by
    intro r hr r' hr' heq
    have h1 : ((jmap p q mm r : ℕ) : ℤ) = ((jmap p q mm r' : ℕ) : ℤ) := by rw [heq]
    have h2 : ((jmap p q mm r : ℕ) : ℤ) = (mm + res p q r) % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ0)
    have h2' : ((jmap p q mm r' : ℕ) : ℤ) = (mm + res p q r') % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ0)
    rw [h2, h2'] at h1
    exact residue_shift_inj hq hcop mm r r' hr hr' h1
  have hsub : Finset.image (jmap p q mm) (Finset.Icc (1 : ℤ) (q : ℤ)) ⊆ Finset.range q := by
    intro m hm
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (jmap_lt p q hq mm r)
  calc ∑ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
        min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α))
      ≤ ∑ r ∈ Finset.Icc (1 : ℤ) (q : ℤ), Gf q Y (jmap p q mm r) := Finset.sum_le_sum hpt
    _ = ∑ m ∈ Finset.image (jmap p q mm) (Finset.Icc (1 : ℤ) (q : ℤ)), Gf q Y m :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ m ∈ Finset.range q, Gf q Y m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Gf_nonneg hY0 m)
    _ ≤ 4 * Y + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_Gf_le q hq Y hY



/-! ## Variants of the block bound, for the assembly (Part C) -/

/-- The block bound with the summation index in `ℕ` (the form in which the ranges
`{hq+1, …, hq+q}` of Lemma 5 occur). -/
theorem block_bound_nat (q : ℕ) (hq : 1 ≤ q) (Y : ℝ) (hY : 1 ≤ Y)
    (α : ℝ) (p : ℤ) (hcop : p.natAbs.Coprime q) (n₀ : ℤ)
    (hα : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ r ∈ Finset.Icc 1 q, min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + (r : ℤ) : ℤ) : ℝ) * α))
      ≤ 4 * Y + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hmain := block_bound q hq Y hY α p hcop n₀ hα
  have hsum : (∑ r ∈ Finset.Icc 1 q,
        min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + (r : ℤ) : ℤ) : ℝ) * α)))
      = ∑ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
        min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * α)) := by
    refine Finset.sum_nbij (fun r : ℕ => (r : ℤ)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      omega
    · intro r1 h1 r2 h2 h
      have h' : (r1 : ℤ) = (r2 : ℤ) := h
      exact_mod_cast h'
    · intro m hm
      have hm' : (1 : ℤ) ≤ m ∧ m ≤ (q : ℤ) := by simpa [Finset.mem_Icc] using hm
      have hm0 : 0 ≤ m := by linarith
      refine ⟨m.toNat, ?_, ?_⟩
      · show m.toNat ∈ Finset.Icc 1 q
        simp only [Finset.mem_Icc]
        omega
      · show (m.toNat : ℤ) = m
        exact Int.toNat_of_nonneg hm0
    · intro r hr
      rfl
  rw [hsum]
  exact hmain

/-- The block bound in the `β`-form of the proof document: the hypothesis is
`|β| ≤ 1/q²` and the argument is `(n₀+r)(p/q + β)`. -/
theorem block_bound_beta (q : ℕ) (hq : 1 ≤ q) (Y : ℝ) (hY : 1 ≤ Y)
    (p : ℤ) (hcop : p.natAbs.Coprime q) (β : ℝ) (hβ : |β| ≤ 1 / (q : ℝ) ^ 2) (n₀ : ℤ) :
    ∑ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
        min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ))
          + ((n₀ + r : ℤ) : ℝ) * β))
      ≤ 4 * Y + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hα : |((p : ℝ) / (q : ℝ) + β) - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [add_sub_cancel_left]; exact hβ
  have h := block_bound q hq Y hY ((p : ℝ) / (q : ℝ) + β) p hcop n₀ hα
  have hsum : (∑ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
        min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ))
          + ((n₀ + r : ℤ) : ℝ) * β)))
      = ∑ r ∈ Finset.Icc (1 : ℤ) (q : ℤ),
        min Y (1 / Hurwitz.HurwitzLemma3.nint (((n₀ + r : ℤ) : ℝ)
          * ((p : ℝ) / (q : ℝ) + β))) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [show (((n₀ + r : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) + ((n₀ + r : ℤ) : ℝ) * β)
        = (((n₀ + r : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ) + β)) from by ring]
  rw [hsum]
  exact h

end Vaughan


open scoped BigOperators
open Finset

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Vaughan's lemma with explicit constant: Part C (the two cases and the assembly)

This file formalises Lemmas 5 and 6 and the assembly of
the proof of Vaughan's lemma, taking the lemmas of
Parts A and B (Facts 1, 2 and Lemmas 2, 3, 4) as hypotheses.
-/

namespace VaughanPartC

open Hurwitz.HurwitzLemma3 (nint nint_nonneg nint_le_half nint_intCast nint_le_abs_sub_intCast)

/-! ## Fact 1: properties of `nint` -/

/-- (F1), additive half: `nint` is invariant under integer translations. -/
theorem nint_add_intCast (x : ℝ) (k : ℤ) : nint (x + k) = nint x := by
  simp only [nint, round_add_intCast]; push_cast; ring_nf

/-- (F2): `nint` is 1-Lipschitz downwards. -/
theorem nint_add_ge (x δ : ℝ) : nint x - |δ| ≤ nint (x + δ) := by
  have h := nint_le_abs_sub_intCast x (round (x + δ))
  have h2 : |x - (round (x + δ) : ℝ)| ≤ |(x + δ) - (round (x + δ) : ℝ)| + |δ| := by
    rw [show x - (round (x+δ) : ℝ) = ((x + δ) - (round (x+δ) : ℝ)) + (-δ) by ring]
    calc |((x + δ) - (round (x+δ) : ℝ)) + (-δ)|
        ≤ |(x + δ) - (round (x+δ) : ℝ)| + |(-δ)| := abs_add_le _ _
      _ = |(x + δ) - (round (x+δ) : ℝ)| + |δ| := by rw [abs_neg]
  have hδ : 0 ≤ |δ| := abs_nonneg δ
  have hy : nint (x + δ) = |(x + δ) - (round (x+δ) : ℝ)| := rfl
  rw [hy] at *
  linarith only [h, h2, hδ]

/-- (F3): for `x ∈ [0,1)`, `nint x = min x (1 - x)`. -/
theorem nint_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : nint x = min x (1 - x) := by
  rw [nint, abs_sub_round_eq_min, show Int.fract x = x from Int.fract_eq_self.mpr ⟨h0, h1⟩]

/-! ## Splitting a sum over `{1, …, N}` into blocks of `q` consecutive integers -/

/-- A sum over `{1, …, B*q}` is at most the sum over the `B` blocks
`{h*q+1, …, h*q+q}`, `h = 0, …, B-1`. -/
theorem sum_Icc_mul_le_blocks (f : ℤ → ℝ) (q : ℕ) :
    ∀ B : ℕ, (∑ n ∈ Finset.Icc (1:ℤ) ((B:ℤ) * (q:ℤ)), f n)
      ≤ ∑ h ∈ Finset.range B, ∑ r ∈ Finset.Icc (1:ℤ) (q:ℤ), f ((h:ℤ) * (q:ℤ) + r) := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    have hH : (0:ℤ) ≤ (B:ℤ) * (q:ℤ) := by positivity
    have hq0 : (0:ℤ) ≤ (q:ℤ) := by positivity
    have hEq : (((B+1 : ℕ)) : ℤ) * (q:ℤ) = (B:ℤ) * (q:ℤ) + (q:ℤ) := by push_cast; ring
    rw [hEq, Finset.sum_range_succ]
    have hunion : Finset.Icc (1:ℤ) ((B:ℤ) * (q:ℤ) + (q:ℤ)) =
        Finset.Icc (1:ℤ) ((B:ℤ) * (q:ℤ)) ∪
          Finset.Icc ((B:ℤ) * (q:ℤ) + 1) ((B:ℤ) * (q:ℤ) + (q:ℤ)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : n ≤ (B:ℤ) * (q:ℤ)
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨by omega, h2⟩
    have hdisj : Disjoint (Finset.Icc (1:ℤ) ((B:ℤ) * (q:ℤ)))
        (Finset.Icc ((B:ℤ) * (q:ℤ) + 1) ((B:ℤ) * (q:ℤ) + (q:ℤ))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    have htrans : (∑ n ∈ Finset.Icc ((B:ℤ) * (q:ℤ) + 1) ((B:ℤ) * (q:ℤ) + (q:ℤ)), f n)
        = ∑ r ∈ Finset.Icc (1:ℤ) (q:ℤ), f ((B:ℤ) * (q:ℤ) + r) := by
      conv_lhs => rw [← Finset.image_add_left_Icc (1:ℤ) (q:ℤ) ((B:ℤ) * (q:ℤ))]
      rw [Finset.sum_image]
      intro x _ y _ h
      exact add_left_cancel h
    rw [hunion, Finset.sum_union hdisj, htrans]
    exact add_le_add ih le_rfl

/-- Enlarging the range of summation of a nonnegative summand. -/
theorem sum_Icc_le_of_le {f : ℤ → ℝ} (hf : ∀ n : ℤ, 0 ≤ f n) {N M : ℤ} (hNM : N ≤ M) :
    (∑ n ∈ Finset.Icc (1:ℤ) N, f n) ≤ ∑ n ∈ Finset.Icc (1:ℤ) M, f n := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro i _ _
    exact hf i


/-! ## The residue map `r ↦ (r*p) mod q` of Lemma 3 -/

/-- The residue `s(r) = (r * p) mod q` of Lemma 3 of the document, as a natural number. -/
def residue (p : ℤ) (q : ℕ) (r : ℤ) : ℕ := ((r * p) % (q:ℤ)).toNat

/-- The defining property of `residue`: `r*p/q = k + s(r)/q` for some integer `k`. -/
theorem residue_spec {p : ℤ} {q : ℕ} (hq : 0 < q) (r : ℤ) :
    ∃ k : ℤ, (r:ℝ) * (p:ℝ) / (q:ℝ)
      = (k:ℝ) + ((residue p q r : ℕ) : ℝ) / (q:ℝ) := by
  refine ⟨(r * p) / (q:ℤ), ?_⟩
  have h1 : (q:ℤ) * ((r*p)/(q:ℤ)) + (r*p) % (q:ℤ) = r*p := Int.mul_ediv_add_emod (r*p) (q:ℤ)
  have h2 : (0:ℤ) ≤ (r*p) % (q:ℤ) := Int.emod_nonneg _ (by omega)
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hresZ : (((residue p q r : ℕ)) : ℤ) = (r*p) % (q:ℤ) := by
    rw [residue]; exact Int.toNat_of_nonneg h2
  have hresR : ((residue p q r : ℕ) : ℝ) = (((r*p) % (q:ℤ) : ℤ) : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) hresZ
    simpa using hh
  have h1R : ((q:ℤ):ℝ) * ((((r*p)/(q:ℤ) : ℤ)) : ℝ) + ((((r*p) % (q:ℤ) : ℤ)) : ℝ)
      = ((r*p : ℤ) : ℝ) := by
    calc ((q:ℤ):ℝ) * ((((r*p)/(q:ℤ) : ℤ)) : ℝ) + ((((r*p) % (q:ℤ) : ℤ)) : ℝ)
        = (((q:ℤ) * ((r*p)/(q:ℤ)) + (r*p) % (q:ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((r*p : ℤ) : ℝ) := by rw [h1]
  have hcast : (r:ℝ) * (p:ℝ)
      = ((q:ℤ):ℝ) * ((((r*p)/(q:ℤ) : ℤ)) : ℝ) + ((residue p q r : ℕ) : ℝ) := by
    rw [hresR]
    calc (r:ℝ) * (p:ℝ) = ((r*p : ℤ):ℝ) := by push_cast; ring
      _ = _ := h1R.symm
  field_simp
  push_cast at hcast ⊢
  linarith [hcast]

section PartAB

variable (block_bound : ∀ (α : ℝ) (p : ℤ) (q : ℕ) (Y : ℝ) (n₀ : ℤ), 1 ≤ q → 1 ≤ Y →
    p.natAbs.Coprime q → |α - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 →
    (∑ r ∈ Finset.Icc (1:ℤ) (q:ℤ), min Y (1 / nint (((n₀ + r : ℤ) : ℝ) * α)))
      ≤ 4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ)))
variable (term_nonneg : ∀ (Y x : ℝ), 1 ≤ Y → 0 ≤ min Y (1 / nint x))
variable (term_le : ∀ (Y x : ℝ), 1 ≤ Y → min Y (1 / nint x) ≤ Y)
variable (term_inv : ∀ (Y x c : ℝ), 1 ≤ Y → c ≤ nint x → 0 < c → min Y (1 / nint x) ≤ 1/c)
variable (harmonic_le_log : ∀ (q : ℕ), 1 ≤ q → ∀ M : ℕ, M ≤ q →
    (∑ m ∈ Finset.Icc 1 M, (1:ℝ)/m) ≤ 1 + Real.log (q:ℝ))
variable (inv_min_le : ∀ a b : ℝ, 0 < a → 0 < b → 1 / min a b ≤ 1/a + 1/b)
variable (residue_range : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → p.natAbs.Coprime q → ∀ r : ℤ,
    1 ≤ r → r ≤ (q:ℤ) - 1 → 1 ≤ residue p q r ∧ residue p q r ≤ q - 1)
variable (residue_inj : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → p.natAbs.Coprime q → ∀ r r' : ℤ,
    1 ≤ r → r ≤ (q:ℤ) - 1 → 1 ≤ r' → r' ≤ (q:ℤ) - 1 →
    residue p q r = residue p q r' → r = r')

include block_bound term_nonneg term_le term_inv harmonic_le_log inv_min_le
include residue_range residue_inj

/-- **Lemma 5** (case `q ≤ 2X`): `S ≤ 12 XY/q + 6X + 6X log q`. -/
theorem case_small_q {α : ℝ} {p : ℤ} {q : ℕ} {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hcop : p.natAbs.Coprime q)
    (hβ : |α - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2) (hqx : (q:ℝ) ≤ 2*X) :
    (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, min Y (1 / nint ((n:ℝ) * α)))
      ≤ 12*(X*Y/(q:ℝ)) + 6*X + 6*X*Real.log (q:ℝ) := by
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one hX
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hq0z : (0:ℤ) < (q:ℤ) := by exact_mod_cast hq
  have hN1 : (1:ℤ) ≤ ⌊X⌋ := Int.le_floor.mpr (by exact_mod_cast hX)
  have hNX : ((⌊X⌋ : ℤ) : ℝ) ≤ X := Int.floor_le X
  have hqne : (q:ℤ) ≠ 0 := by omega
  set N : ℕ := ⌊X⌋.toNat with hN
  set B : ℕ := (N + q - 1) / q with hB
  have hNcast : (N:ℤ) = ⌊X⌋ := Int.toNat_of_nonneg (by omega)
  have hNpos : 1 ≤ N := by omega
  -- `B * q ≥ N`
  have hmod : (N + q - 1) % q + B * q = N + q - 1 := by
    rw [hB, mul_comm]
    exact Nat.mod_add_div (N + q - 1) q
  have hmodle : (N + q - 1) % q ≤ q - 1 := by
    have := Nat.mod_lt (N + q - 1) (show 0 < q by omega)
    omega
  have hBN : N ≤ B * q := by omega
  have hBN' : B * q ≤ N + q := by omega
  -- `B ≤ 3X/q`
  have hBle : (B:ℝ) ≤ (3*X)/(q:ℝ) := by
    have h1 : (B:ℝ) * (q:ℝ) ≤ (N:ℝ) + (q:ℝ) := by
      have : ((B*q : ℕ) : ℝ) ≤ ((N + q : ℕ) : ℝ) := by exact_mod_cast hBN'
      push_cast at this ⊢
      linarith
    have h2 : (B:ℝ) ≤ ((N:ℝ) + (q:ℝ)) / (q:ℝ) := by
      rw [le_div_iff₀ hq0]; linarith
    have h3 : ((N:ℝ) + (q:ℝ)) / (q:ℝ) ≤ (3*X)/(q:ℝ) := by
      rw [div_le_iff₀ hq0, div_mul_cancel₀ _ hq0.ne']
      have hNx : (N:ℝ) ≤ X := by
        have h1 : (((N:ℤ)) : ℝ) ≤ X := by rw [hNcast]; exact hNX
        simpa using h1
      have h2X : (q:ℝ) ≤ 2*X := hqx
      linarith
    linarith
  -- the summand
  set f : ℤ → ℝ := fun n => min Y (1 / nint ((n:ℝ) * α)) with hf
  have hfnn : ∀ n : ℤ, 0 ≤ f n := by
    intro n; exact term_nonneg Y ((n:ℝ) * α) hY
  have hNzB : ⌊X⌋ ≤ (B:ℤ) * (q:ℤ) := by
    rw [← hNcast]
    exact_mod_cast hBN
  have hblocks :
      (∑ n ∈ Finset.Icc (1:ℤ) ((B:ℤ) * (q:ℤ)), f n)
        ≤ ∑ h ∈ Finset.range B, ∑ r ∈ Finset.Icc (1:ℤ) (q:ℤ), f ((h:ℤ) * (q:ℤ) + r) :=
    sum_Icc_mul_le_blocks f q B
  have hmono : (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, f n)
      ≤ ∑ n ∈ Finset.Icc (1:ℤ) ((B:ℤ) * (q:ℤ)), f n := sum_Icc_le_of_le hfnn hNzB
  have hblock : ∀ h ∈ Finset.range B,
      (∑ r ∈ Finset.Icc (1:ℤ) (q:ℤ), f ((h:ℤ) * (q:ℤ) + r))
        ≤ 4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ)) := by
    intro h _
    exact block_bound α p q Y ((h:ℤ) * (q:ℤ)) hq hY hcop hβ
  have hsum : (∑ h ∈ Finset.range B, ∑ r ∈ Finset.Icc (1:ℤ) (q:ℤ), f ((h:ℤ) * (q:ℤ) + r))
      ≤ (B:ℝ) * (4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ))) := by
    calc (∑ h ∈ Finset.range B, ∑ r ∈ Finset.Icc (1:ℤ) (q:ℤ), f ((h:ℤ) * (q:ℤ) + r))
        ≤ ∑ h ∈ Finset.range B, (4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ))) := Finset.sum_le_sum hblock
      _ = (B:ℝ) * (4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hA : (0:ℝ) ≤ 4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ)) := by
    have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    have h1 : (0:ℝ) ≤ 2*(q:ℝ) := by linarith
    have h2 : (0:ℝ) ≤ 1 + Real.log (q:ℝ) := by linarith
    have h3 := mul_nonneg h1 h2
    linarith
  have hmul : (B:ℝ) * (4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ)))
      ≤ ((3*X)/(q:ℝ)) * (4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ))) :=
    mul_le_mul_of_nonneg_right hBle hA
  have heq : ((3*X)/(q:ℝ)) * (4*Y + 2*(q:ℝ)*(1 + Real.log (q:ℝ)))
      = 12*(X*Y/(q:ℝ)) + 6*X + 6*X*Real.log (q:ℝ) := by
    field_simp
    ring
  have key : (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, f n)
      ≤ 12*(X*Y/(q:ℝ)) + 6*X + 6*X*Real.log (q:ℝ) := by
    linarith [hmono, hblocks, hsum, hmul, heq]
  simpa [hf] using key

/-- **Lemma 6** (case `q > 2X`): `S ≤ 4q(1 + log q)`. -/
theorem case_large_q {α : ℝ} {p : ℤ} {q : ℕ} {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hcop : p.natAbs.Coprime q)
    (hβ : |α - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2) (hqx : 2*X < (q:ℝ)) :
    (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, min Y (1 / nint ((n:ℝ) * α)))
      ≤ 4*(q:ℝ)*(1 + Real.log (q:ℝ)) := by
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one hX
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hN1 : (1:ℤ) ≤ ⌊X⌋ := Int.le_floor.mpr (by exact_mod_cast hX)
  have hNX : ((⌊X⌋ : ℤ) : ℝ) ≤ X := Int.floor_le X
  have h2N : 2 * ((⌊X⌋ : ℤ) : ℝ) < (q:ℝ) := by linarith
  have hNq : (⌊X⌋ : ℤ) ≤ (q:ℤ) - 1 := by
    have h2 : 2 * ⌊X⌋ < (q:ℤ) := by exact_mod_cast h2N
    omega
  -- ## the pointwise bound
  have key : ∀ r ∈ Finset.Icc (1:ℤ) ⌊X⌋,
      min Y (1 / nint ((r:ℝ) * α))
        ≤ 2*(q:ℝ) * (1/((residue p q r : ℕ) : ℝ) + 1/((q - residue p q r : ℕ) : ℝ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    obtain ⟨hr1, hrN⟩ := hr
    obtain ⟨hrr1, hrrq⟩ := residue_range p q hq hcop r hr1 (by omega)
    obtain ⟨k, hk⟩ := residue_spec (p := p) (q := q) (by omega : 0 < q) r
    -- (Step 1) `|r β| ≤ 1/(2q)`
    have hr0 : (0:ℝ) ≤ (r:ℝ) := by
      have h : (0:ℤ) ≤ r := by omega
      exact_mod_cast h
    have hrR : (r:ℝ) ≤ ((⌊X⌋:ℤ):ℝ) := by exact_mod_cast hrN
    have hβr : |(r:ℝ) * (α - (p:ℝ)/(q:ℝ))| ≤ 1/(2*(q:ℝ)) := by
      rw [abs_mul, abs_of_nonneg hr0]
      have h2 : (r:ℝ) * |α - (p:ℝ)/(q:ℝ)| ≤ ((⌊X⌋:ℤ):ℝ) * (1/(q:ℝ)^2) :=
        mul_le_mul hrR hβ (abs_nonneg _) (by positivity)
      have h3 : ((⌊X⌋:ℤ):ℝ) * (1/(q:ℝ)^2) < 1/(2*(q:ℝ)) := by
        rw [show ((⌊X⌋:ℤ):ℝ) * (1/(q:ℝ)^2) = ((⌊X⌋:ℤ):ℝ)/((q:ℝ)^2) by ring]
        rw [div_lt_iff₀ (by positivity : (0:ℝ) < (q:ℝ)^2)]
        have he : (1/(2*(q:ℝ))) * (q:ℝ)^2 = (q:ℝ)/2 := by field_simp
        rw [he]
        linarith
      linarith
    -- (Step 1, continued) reduce `nint (r α)` to `nint (s/q + rβ)`
    have hstep1 : nint ((r:ℝ) * α)
        = nint (((residue p q r : ℕ) : ℝ)/(q:ℝ) + (r:ℝ)*(α - (p:ℝ)/(q:ℝ))) := by
      have hx : (r:ℝ) * α
          = ((residue p q r : ℕ) : ℝ)/(q:ℝ) + (r:ℝ)*(α - (p:ℝ)/(q:ℝ)) + (k:ℝ) := by
        have hk' : (k:ℝ) = (r:ℝ)*(p:ℝ)/(q:ℝ) - ((residue p q r : ℕ) : ℝ)/(q:ℝ) := by
          linarith [hk]
        rw [hk']; ring
      rw [hx, show ((residue p q r : ℕ) : ℝ)/(q:ℝ) + (r:ℝ)*(α - (p:ℝ)/(q:ℝ)) + (k:ℝ)
            = (((residue p q r : ℕ) : ℝ)/(q:ℝ) + (r:ℝ)*(α - (p:ℝ)/(q:ℝ))) + (k:ℝ) by ring]
      exact nint_add_intCast _ k
    have hF2 : nint (((residue p q r : ℕ) : ℝ)/(q:ℝ)) - |(r:ℝ)*(α - (p:ℝ)/(q:ℝ))|
        ≤ nint ((r:ℝ) * α) := by
      rw [hstep1]
      exact nint_add_ge _ _
    -- (Step 2) `nint (s/q) = min s (q-s) / q`
    have hs0 : (0:ℝ) ≤ ((residue p q r : ℕ) : ℝ)/(q:ℝ) := by positivity
    have hslt : ((residue p q r : ℕ) : ℝ)/(q:ℝ) < 1 := by
      rw [div_lt_one hq0]
      have h1 : ((residue p q r : ℕ) : ℝ) ≤ ((q-1 : ℕ) : ℝ) := by exact_mod_cast hrrq
      have h2 : ((q-1 : ℕ) : ℝ) = (q:ℝ) - 1 := by
        rw [Nat.cast_sub hq]; norm_num
      linarith
    have hF3 : nint (((residue p q r : ℕ) : ℝ)/(q:ℝ))
        = ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(q:ℝ) := by
      rw [nint_of_mem_Ico hs0 hslt]
      have hsub : (1:ℝ) - ((residue p q r : ℕ) : ℝ)/(q:ℝ)
          = (((q - residue p q r : ℕ)) : ℝ)/(q:ℝ) := by
        have hle : residue p q r ≤ q := by omega
        rw [Nat.cast_sub hle]
        field_simp
      rw [hsub, min_div_div_right hq0.le]
      rw [Nat.cast_min]
    have hi1 : 1 ≤ min (residue p q r) (q - residue p q r) := by omega
    have hi0 : (0:ℝ) < ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ) := by
      have : (0:ℕ) < min (residue p q r) (q - residue p q r) := by omega
      exact_mod_cast this
    -- (Step 2, continued) `nint (r α) ≥ min s (q-s)/(2q)`
    have hc : ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(2*(q:ℝ)) ≤ nint ((r:ℝ) * α) := by
      have hmid : ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(2*(q:ℝ))
          ≤ ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(q:ℝ) - 1/(2*(q:ℝ)) := by
        have hi : (1:ℝ) ≤ ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ) := by
          exact_mod_cast hi1
        have h2q : (0:ℝ) < 2*(q:ℝ) := by linarith
        rw [show ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(q:ℝ) - 1/(2*(q:ℝ))
              = (2*((min (residue p q r) (q - residue p q r) : ℕ) : ℝ) - 1)/(2*(q:ℝ)) by
            field_simp]
        rw [div_le_div_iff_of_pos_right h2q]
        linarith
      have hlow : ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(q:ℝ) - 1/(2*(q:ℝ))
          ≤ nint ((r:ℝ) * α) := by
        rw [hF3] at hF2
        linarith [hF2, hβr]
      linarith
    have hcpos : (0:ℝ) < ((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(2*(q:ℝ)) := by
      have h2q : (0:ℝ) < 2*(q:ℝ) := by linarith
      exact div_pos hi0 h2q
    have hterm : min Y (1 / nint ((r:ℝ) * α))
        ≤ 2*(q:ℝ)/((min (residue p q r) (q - residue p q r) : ℕ) : ℝ) := by
      have h := term_inv Y ((r:ℝ) * α) (((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(2*(q:ℝ))) hY hc hcpos
      have he : (1:ℝ)/(((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)/(2*(q:ℝ)))
          = 2*(q:ℝ)/((min (residue p q r) (q - residue p q r) : ℕ) : ℝ) := by
        field_simp
      rwa [he] at h
    -- (Step 2, continued) `1/min(s,q-s) ≤ 1/s + 1/(q-s)`
    have hinv : (1:ℝ)/((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)
        ≤ 1/((residue p q r : ℕ) : ℝ) + 1/((q - residue p q r : ℕ) : ℝ) := by
      have h1 : (0:ℝ) < ((residue p q r : ℕ) : ℝ) := by
        have : (0:ℕ) < residue p q r := by omega
        exact_mod_cast this
      have h2 : (0:ℝ) < ((q - residue p q r : ℕ) : ℝ) := by
        have : (0:ℕ) < q - residue p q r := by omega
        exact_mod_cast this
      rw [Nat.cast_min]
      exact inv_min_le _ _ h1 h2
    calc min Y (1 / nint ((r:ℝ) * α))
        ≤ 2*(q:ℝ)/((min (residue p q r) (q - residue p q r) : ℕ) : ℝ) := hterm
      _ = 2*(q:ℝ) * (1/((min (residue p q r) (q - residue p q r) : ℕ) : ℝ)) := by ring
      _ ≤ 2*(q:ℝ) * (1/((residue p q r : ℕ) : ℝ) + 1/((q - residue p q r : ℕ) : ℝ)) := by
          have h2q : (0:ℝ) ≤ 2*(q:ℝ) := by linarith
          nlinarith [mul_le_mul_of_nonneg_left hinv h2q]
  -- ## summing up
  set g : ℕ → ℝ := fun s => 2*(q:ℝ) * (1/((s:ℕ) : ℝ) + 1/((q - s : ℕ) : ℝ)) with hg
  have hS1 : (∑ r ∈ Finset.Icc (1:ℤ) ⌊X⌋, min Y (1 / nint ((r:ℝ) * α)))
      ≤ ∑ r ∈ Finset.Icc (1:ℤ) ⌊X⌋, g (residue p q r) := by
    apply Finset.sum_le_sum
    intro r hr
    exact key r hr
  have hinj : Set.InjOn (fun r : ℤ => residue p q r) ↑(Finset.Icc (1:ℤ) ⌊X⌋) := by
    intro r hr r' hr' heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hr hr'
    exact residue_inj p q hq hcop r r' hr.1 (by omega) hr'.1 (by omega) heq
  have hS2 : (∑ r ∈ Finset.Icc (1:ℤ) ⌊X⌋, g (residue p q r))
      = ∑ s ∈ (Finset.Icc (1:ℤ) ⌊X⌋).image (fun r => residue p q r), g s := by
    rw [Finset.sum_image hinj]
  have hS3 : (∑ s ∈ (Finset.Icc (1:ℤ) ⌊X⌋).image (fun r => residue p q r), g s)
      ≤ ∑ s ∈ Finset.Icc 1 (q-1), g s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      simp only [Finset.mem_image, Finset.mem_Icc] at hs ⊢
      obtain ⟨r, hr, rfl⟩ := hs
      exact residue_range p q hq hcop r hr.1 (by omega)
    · intro i hi _
      simp only [Finset.mem_Icc] at hi
      have h1 : (0:ℝ) < (i:ℝ) := by exact_mod_cast hi.1
      have h2 : (0:ℝ) < ((q - i : ℕ) : ℝ) := by
        have h3 : 0 < q - i := by omega
        exact_mod_cast h3
      have h4 : (0:ℝ) ≤ 2*(q:ℝ) := by linarith
      have h5 : (0:ℝ) ≤ 1/((i:ℝ)) + 1/(((q-i:ℕ)):ℝ) := by positivity
      calc (0:ℝ) ≤ 2*(q:ℝ) * (1/((i:ℝ)) + 1/(((q-i:ℕ)):ℝ)) := mul_nonneg h4 h5
        _ = g i := rfl
  -- ## evaluating the full sum
  have hrefl : (∑ s ∈ Finset.Icc 1 (q-1), 1/(((q:ℝ)) - (s:ℝ)))
      = ∑ s ∈ Finset.Icc 1 (q-1), (1:ℝ)/(s:ℝ) := by
    refine Finset.sum_nbij' (fun s => q - s) (fun s => q - s) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hle : a ≤ q := by omega
      exact Nat.sub_sub_self hle
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hle : a ≤ q := by omega
      exact Nat.sub_sub_self hle
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hle : a ≤ q := by omega
      rw [Nat.cast_sub hle]
  have hpt : ∀ s ∈ Finset.Icc 1 (q-1), g s
      = 2*(q:ℝ) * ((1:ℝ)/(s:ℝ) + 1/(((q:ℝ)) - (s:ℝ))) := by
    intro s hs
    simp only [Finset.mem_Icc] at hs
    simp only [hg]
    have hle : s ≤ q := by omega
    rw [Nat.cast_sub hle]
  have hgval : (∑ s ∈ Finset.Icc 1 (q-1), g s)
      = 2*(q:ℝ) * ((∑ s ∈ Finset.Icc 1 (q-1), (1:ℝ)/(s:ℝ))
          + (∑ s ∈ Finset.Icc 1 (q-1), 1/(((q:ℝ)) - (s:ℝ)))) := by
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hharm : (∑ s ∈ Finset.Icc 1 (q-1), (1:ℝ)/(s:ℝ)) ≤ 1 + Real.log (q:ℝ) :=
    harmonic_le_log q hq (q-1) (by omega)
  have hnonneg : (0:ℝ) ≤ ∑ s ∈ Finset.Icc 1 (q-1), (1:ℝ)/(s:ℝ) := by
    apply Finset.sum_nonneg
    intro s hs
    simp only [Finset.mem_Icc] at hs
    have : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs.1
    positivity
  have hfin : (∑ s ∈ Finset.Icc 1 (q-1), g s) ≤ 4*(q:ℝ)*(1 + Real.log (q:ℝ)) := by
    rw [hgval, hrefl]
    have h4q : (0:ℝ) ≤ 4*(q:ℝ) := by linarith
    nlinarith [hharm, hnonneg, h4q]
  linarith [hS1, hS2, hS3, hfin]


omit block_bound term_nonneg term_le term_inv harmonic_le_log inv_min_le residue_range residue_inj in
/-- **Assembly of the document (§6).**  Lemmas 5 and 6 give `VaughanLemma 24`. -/
theorem vaughanLemma_proof
    (hsmall : ∀ (α : ℝ) (p : ℤ) (q : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → 1 ≤ q →
      p.natAbs.Coprime q → |α - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 → (q:ℝ) ≤ 2*X →
      (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, min Y (1 / nint ((n:ℝ) * α)))
        ≤ 12*(X*Y/(q:ℝ)) + 6*X + 6*X*Real.log (q:ℝ))
    (hlarge : ∀ (α : ℝ) (p : ℤ) (q : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → 1 ≤ q →
      p.natAbs.Coprime q → |α - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 → 2*X < (q:ℝ) →
      (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, min Y (1 / nint ((n:ℝ) * α)))
        ≤ 4*(q:ℝ)*(1 + Real.log (q:ℝ))) :
    ∃ C_V : ℝ, _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V := by
  refine ⟨24, by norm_num, ?_⟩
  intro α p q X Y hX hY hq hcop hβ
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one hX
  have hY0 : (0:ℝ) < Y := lt_of_lt_of_le zero_lt_one hY
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hqne : (q:ℝ) ≠ 0 := hq0.ne'
  have hXYq : (0:ℝ) ≤ X*Y/(q:ℝ) := by positivity
  have hR : X*Y*(1/(q:ℝ) + 1/Y + (q:ℝ)/(X*Y)) = X*Y/(q:ℝ) + X + (q:ℝ) := by
    field_simp
  rw [hR]
  set L : ℝ := Real.log (2*(q:ℝ)*X) with hL
  have hlog2 : (0.69:ℝ) < L := by
    have h := Real.log_two_gt_d9
    have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    have hqX : (1:ℝ) ≤ (q:ℝ)*X := by
      nlinarith [mul_le_mul hq1 hX (by norm_num) hq0.le]
    have h2qX : (2:ℝ) ≤ 2*(q:ℝ)*X := by linarith
    have hmono : Real.log 2 ≤ Real.log (2*(q:ℝ)*X) := Real.log_le_log (by norm_num) h2qX
    rw [hL]
    linarith
  have hlog2pos : (0:ℝ) < L := by linarith
  have hlogq : Real.log (q:ℝ) ≤ L := by
    rw [hL]
    apply Real.log_le_log hq0
    nlinarith
  have hfac : (1:ℝ) ≤ L/0.69 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.69)]
    linarith
  have hL0 : (0:ℝ) ≤ L := hlog2pos.le
  have hXYqL : (0:ℝ) ≤ (X*Y/(q:ℝ))*L := by positivity
  have hXL : (0:ℝ) ≤ X*L := by positivity
  have hqL : (0:ℝ) ≤ (q:ℝ)*L := by positivity
  by_cases hcase : (q:ℝ) ≤ 2*X
  · -- ## case `q ≤ 2X`
    have hS := hsmall α p q X Y hX hY hq hcop hβ hcase
    have h1 : 12*(X*Y/(q:ℝ)) ≤ (12/0.69)*(X*Y/(q:ℝ))*L := by
      have h2 : (12:ℝ)*(X*Y/(q:ℝ)) = (12/0.69)*(X*Y/(q:ℝ))*0.69 := by field_simp
      rw [h2]
      have h3 : (0:ℝ) ≤ (12/0.69)*(X*Y/(q:ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (0.69:ℝ) ≤ L) h3]
    have h4 : 6*X*Real.log (q:ℝ) ≤ 6*X*L := by nlinarith
    have h5 : (6:ℝ)*X ≤ (6/0.69)*X*L := by
      have h6 : (6:ℝ) ≤ 6/0.69 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.69)]; norm_num
      nlinarith [mul_le_mul_of_nonneg_right h6 hXL]
    have h6 : (12/0.69)*(X*Y/(q:ℝ))*L + ((6/0.69)*X*L + 6*X*L)
        ≤ 17.4*(X*Y/(q:ℝ))*L + 14.7*X*L := by
      have h7 : ((12:ℝ)/0.69) ≤ 17.4 := by norm_num
      have h8 : ((6:ℝ)/0.69 + 6) ≤ 14.7 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right h7 hXYqL, mul_le_mul_of_nonneg_right h8 hXL]
    have h7 : (17.4:ℝ)*(X*Y/(q:ℝ))*L + 14.7*X*L
        ≤ 24*((X*Y/(q:ℝ) + X + (q:ℝ))*L) := by
      nlinarith [hXYqL, hXL, hqL]
    linarith
  · -- ## case `q > 2X`
    have h2X : 2*X < (q:ℝ) := lt_of_not_ge hcase
    have hS := hlarge α p q X Y hX hY hq hcop hβ h2X
    have hS' : (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, min Y (1 / nint ((n:ℝ) * α)))
        ≤ 4*(q:ℝ) + 4*(q:ℝ)*Real.log (q:ℝ) := by
      have h8 := hS
      calc (∑ n ∈ Finset.Icc (1:ℤ) ⌊X⌋, min Y (1 / nint ((n:ℝ) * α)))
          ≤ 4*(q:ℝ)*(1 + Real.log (q:ℝ)) := h8
        _ = 4*(q:ℝ) + 4*(q:ℝ)*Real.log (q:ℝ) := by ring
    have h1 : 4*(q:ℝ) ≤ (4/0.69)*(q:ℝ)*L := by
      have h2 : (4:ℝ)*(q:ℝ) = (4/0.69)*(q:ℝ)*0.69 := by field_simp
      rw [h2]
      have h3 : (0:ℝ) ≤ (4/0.69)*(q:ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (0.69:ℝ) ≤ L) h3]
    have h2 : 4*(q:ℝ)*Real.log (q:ℝ) ≤ 4*(q:ℝ)*L := by nlinarith
    have h3 : (4/0.69)*(q:ℝ)*L + 4*(q:ℝ)*L
        ≤ 24*((X*Y/(q:ℝ) + X + (q:ℝ))*L) := by
      have h9 : ((4:ℝ)/0.69 + 4) ≤ 24 := by norm_num
      have h10 : (4/0.69)*(q:ℝ)*L + 4*(q:ℝ)*L = ((4:ℝ)/0.69 + 4)*((q:ℝ)*L) := by ring
      rw [h10]
      have h11 : (0:ℝ) ≤ (q:ℝ)*L := hqL
      nlinarith [mul_le_mul_of_nonneg_right h9 h11, hXYqL, hXL]
    linarith

/-- The assembly applied to the concrete lemmas of Parts A and B. -/
theorem vaughanLemma_proof_of_parts :
    ∃ C_V : ℝ, _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V :=
  vaughanLemma_proof
    (fun α p q X Y hX hY hq hcop hβ hqx =>
      case_small_q block_bound term_nonneg term_le term_inv harmonic_le_log inv_min_le
        residue_range residue_inj (α := α) (p := p) (q := q) (X := X) (Y := Y)
        hX hY hq hcop hβ hqx)
    (fun α p q X Y hX hY hq hcop hβ hqx =>
      case_large_q block_bound term_nonneg term_le term_inv harmonic_le_log inv_min_le
        residue_range residue_inj (α := α) (p := p) (q := q) (X := X) (Y := Y)
        hX hY hq hcop hβ hqx)

end PartAB

end VaughanPartC

/-! ## Assembly into the target

The two files above provide, respectively, the block bound (Lemma 4) and the two cases plus the
`C = 24` arithmetic (Lemmas 5, 6 and §6).  This last part feeds the former into the latter.
-/

namespace D4

open Hurwitz

theorem vaughanLemma_proof : ∃ C_V : ℝ, _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V :=
  VaughanPartC.vaughanLemma_proof_of_parts
    (fun α p q Y n₀ hq hY hcop hβ => Vaughan.block_bound q hq Y hY α p hcop n₀ hβ)
    (fun Y x hY => Vaughan.term_nonneg (le_trans zero_le_one hY) x)
    (fun Y x _ => Vaughan.term_le Y x)
    (fun Y x c _ hc hpos => Vaughan.term_le_inv hpos hc)
    (fun q hq M hM => Vaughan.harmonic_le_log q hq M hM)
    (fun a b ha hb => Vaughan.inv_min_le ha hb)
    (fun p q hq hcop r hr1 hr2 => by
      have hqZ : (0:ℤ) < (q:ℤ) := by exact_mod_cast hq
      have e1 : ((VaughanPartC.residue p q r : ℕ) : ℤ) = Vaughan.res p q r := by
        simp only [VaughanPartC.residue, Vaughan.res]
        exact Int.toNat_of_nonneg (Vaughan.res_nonneg p q hq r)
      have hne : Vaughan.res p q r ≠ 0 := by
        intro h0
        have hd : (q:ℤ) ∣ r * p := by
          have : (r * p) % (q:ℤ) = 0 := by
            rw [← h0]; rfl
          exact Int.dvd_of_emod_eq_zero this
        have hcop' : IsCoprime (q:ℤ) p := by
          rw [Int.isCoprime_iff_nat_coprime]
          simpa using hcop.symm
        have hdvd : (q:ℤ) ∣ r := hcop'.dvd_of_dvd_mul_right hd
        have hrpos : (0:ℤ) < r := by omega
        have := Int.le_of_dvd hrpos hdvd
        omega
      constructor
      · have : (0:ℤ) < ((VaughanPartC.residue p q r : ℕ) : ℤ) := by rw [e1]; omega
        exact_mod_cast this
      · have hlt : Vaughan.res p q r < (q:ℤ) := Vaughan.res_lt p q hq r
        have : ((VaughanPartC.residue p q r : ℕ) : ℤ) ≤ (q:ℤ) - 1 := by rw [e1]; omega
        exact_mod_cast this)
    (fun p q hq hcop r r' hr1 hr2 hr1' hr2' h => by
      have e1 : ((VaughanPartC.residue p q r : ℕ) : ℤ) = Vaughan.res p q r := by
        simp only [VaughanPartC.residue, Vaughan.res]
        exact Int.toNat_of_nonneg (Vaughan.res_nonneg p q hq r)
      have e2 : ((VaughanPartC.residue p q r' : ℕ) : ℤ) = Vaughan.res p q r' := by
        simp only [VaughanPartC.residue, Vaughan.res]
        exact Int.toNat_of_nonneg (Vaughan.res_nonneg p q hq r')
      have hc : ((VaughanPartC.residue p q r : ℕ) : ℤ) = ((VaughanPartC.residue p q r' : ℕ) : ℤ) := by
        rw [h]
      have hres : Vaughan.res p q r = Vaughan.res p q r' := by omega
      exact Vaughan.residue_inj hq hcop r r'
        (Finset.mem_Icc.mpr ⟨hr1, by linarith⟩) (Finset.mem_Icc.mpr ⟨hr1', by linarith⟩) hres)

end D4
