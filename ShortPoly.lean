import CpwTool
open MeasureTheory intervalIntegral Filter
open D4
noncomputable section

/-!
# The paper's Lemma 2, derived from the assumed Lemma 3

`Assumed.lean` pins `Theorem5`, `Lemma3`, `Lemma4`, `Lemma7Hyp`, `Lemma8Hyp`. The paper's
**Lemma 2** — `(1/T)∫_T^{2T} ‖∑_{n≤N} a_n n^{-it}‖² dt = (1 + O(N/T))∑_{n≤N}|a_n|²` — is *not*
among them, and Prop 10's step (14) needs it for `B''`, whose length is `⌊δT⌋ ≪ T`.

It is a corollary of `Lemma3`: the frequencies `λ_n = log n` are separated by `1/N`, so for
`N ≤ T/4` the near-collision set `{|λ_i − λ_j| ≤ C/T}` is *empty* at `C = T/(4N)`.  Nothing is
smuggled in: `n ↦ log n` is injective outright, and the near-collision sum of `Lemma3` is not
assumed away but proved empty.

The conclusion is stated for coefficients indexed by `Fin N` with frequency `log (i+1)`; the
reindexing onto `Finset.Icc 1 N` is a separate, purely combinatorial step.
-/

namespace M1

/-- **Separation of `log n`.** For `1 ≤ m < n`, `log n − log m ≥ 1/n`. -/
theorem log_sep {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_trans hm hmn
    exact_mod_cast this
  have hx : (0 : ℝ) < (m : ℝ) / (n : ℝ) := div_pos hm0 hn0
  have hlog : Real.log ((m : ℝ) / (n : ℝ)) ≤ (m : ℝ) / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hx
  have hsplit : Real.log ((m : ℝ) / (n : ℝ)) = Real.log (m : ℝ) - Real.log (n : ℝ) :=
    Real.log_div (ne_of_gt hm0) (ne_of_gt hn0)
  have hnm : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
    have h : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hkey : (m : ℝ) / (n : ℝ) - 1 = -(((n : ℝ) - (m : ℝ)) / (n : ℝ)) := by
    field_simp
    ring
  have h1 : (1 : ℝ) / (n : ℝ) ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) :=
    div_le_div_of_nonneg_right hnm (le_of_lt hn0)
  rw [hsplit, hkey] at hlog
  linarith

/-- **The frequencies `log (i+1)`, `i < N`, are `(1/N)`-separated.** -/
theorem log_sep_fin {N : ℕ} :
    ∀ i j : Fin N, i ≠ j →
      (1 : ℝ) / (N : ℝ) ≤
        |Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)| := by
  intro i j hij
  have hiN : i.val + 1 ≤ N := Nat.succ_le_of_lt i.isLt
  have hjN : j.val + 1 ≤ N := Nat.succ_le_of_lt j.isLt
  have hi0 : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
  have hj0 : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
  have hiNr : ((i.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
  have hjNr : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hs := log_sep (Nat.succ_le_succ (Nat.zero_le i.val)) (Nat.succ_lt_succ h)
    have hle : (1 : ℝ) / (N : ℝ) ≤ 1 / ((j.val + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hj0 hjNr
    have hlt : Real.log ((i.val + 1 : ℕ) : ℝ) < Real.log ((j.val + 1 : ℕ) : ℝ) :=
      Real.log_lt_log hi0 (by exact_mod_cast Nat.succ_lt_succ h)
    rw [show Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)
        = -(Real.log ((j.val + 1 : ℕ) : ℝ) - Real.log ((i.val + 1 : ℕ) : ℝ)) by ring,
      abs_neg, abs_of_pos (by linarith)]
    linarith
  · exact absurd (Fin.ext h) hij
  · have hs := log_sep (Nat.succ_le_succ (Nat.zero_le j.val)) (Nat.succ_lt_succ h)
    have hle : (1 : ℝ) / (N : ℝ) ≤ 1 / ((i.val + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hi0 hiNr
    have hlt : Real.log ((j.val + 1 : ℕ) : ℝ) < Real.log ((i.val + 1 : ℕ) : ℝ) :=
      Real.log_lt_log hj0 (by exact_mod_cast Nat.succ_lt_succ h)
    rw [abs_of_pos (by linarith)]
    linarith

/-- **The paper's Lemma 2**, from the assumed `Lemma3`: for `N ≤ T/4`,

`|(1/T)∫_T^{2T}‖∑_{i<N} a_i (i+1)^{it}‖² − ∑_{i<N}‖a_i‖²| ≤ K(4N/T)∑_{i<N}‖a_i‖²`.

The relative error `4N/T` is what `B''` needs: with `N = ⌊δT⌋` it is `≤ 4δ → 0`. -/
theorem meanSq_short (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (a : Fin N → ℂ) (T : ℝ), 1 ≤ N → 0 < T → 4 * (N : ℝ) ≤ T →
      |(1 / T) * ∫ t in T..(2 * T),
          ‖∑ i : Fin N,
              a i * Complex.exp (Complex.I * (Real.log ((i.val + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
        - ∑ i : Fin N, ‖a i‖ ^ 2|
      ≤ K * (4 * (N : ℝ) / T) * ∑ i : Fin N, ‖a i‖ ^ 2 := by
  classical
  obtain ⟨K, hK0, hK⟩ := hL3
  refine ⟨K, hK0, ?_⟩
  intro N a T hN hT hTN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set C : ℝ := T / (4 * (N : ℝ)) with hCdef
  have hCpos : 0 < C := by rw [hCdef]; exact div_pos hT (by positivity)
  have hCT : C / T = 1 / (4 * (N : ℝ)) := by rw [hCdef]; field_simp
  have hmain := hK 1 2 C (by norm_num) (by norm_num) hCpos T hT (Fin N)
    (fun i : Fin N => Real.log ((i.val + 1 : ℕ) : ℝ)) (fun i : Fin N => a i)
  have hnc : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter
        (fun j : Fin N => j ≠ i ∧
          |Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)| ≤ C / T),
        ‖a i‖ * ‖a j‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hempty : Finset.univ.filter
        (fun j : Fin N => j ≠ i ∧
          |Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)| ≤ C / T) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _
      rintro ⟨hne, hle⟩
      have hsep : (1 : ℝ) / (N : ℝ) ≤
          |Real.log ((i.val + 1 : ℕ) : ℝ) - Real.log ((j.val + 1 : ℕ) : ℝ)| :=
        log_sep_fin i j (Ne.symm hne)
      rw [hCT] at hle
      have hlt : (1 : ℝ) / (4 * (N : ℝ)) < 1 / (N : ℝ) := by
        have h4 : (0 : ℝ) < 4 * (N : ℝ) := by positivity
        have h := one_div_lt_one_div_of_lt hNpos (show (N : ℝ) < 4 * (N : ℝ) by linarith)
        simpa using h
      linarith
    rw [hempty]; simp
  have hCinv : C⁻¹ = 4 * (N : ℝ) / T := by rw [hCdef]; field_simp
  rw [show (1 : ℝ) * T = T from one_mul T, show (2 : ℝ) - 1 = 1 by norm_num,
    one_mul, hnc, mul_zero, add_zero, hCinv] at hmain
  -- `Lemma3` has the diagonal outside the integral; this statement has it inside, which on the
  -- window `[T,2T]` (length `T`) is the same number.
  rw [mul_assoc]
  convert hmain using 2
  have hf : Continuous fun t : ℝ => ‖∑ i : Fin N,
      a i * Complex.exp (Complex.I * (Real.log ((i.val + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    fun_prop
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegral.intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- Reindexing: `∑_{n=1}^{N} f n = ∑_{i<N} f (i+1)`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ i ∈ Finset.range N, f (i + 1) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hI, Finset.sum_Ico_eq_sum_range f 1 (N + 1)]
    simp [Nat.add_comm]

/-- **The paper's Lemma 2 in the form the paper uses it**, `B''`'s mean square: a Dirichlet
polynomial `∑_{n≤N} b_n n^{it}` with `N ≤ T/4` has mean square equal to its diagonal up to the
relative error `4N/T`.  For `N = ⌊δT⌋` this is `≤ 4δ`, which is `o(1)`. -/
theorem meanSq_short' (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (T : ℝ), 1 ≤ N → 0 < T → 4 * (N : ℝ) ≤ T →
      |(1 / T) * ∫ t in T..(2 * T),
          ‖∑ n ∈ Finset.Icc 1 N,
              b n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
        - ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2|
      ≤ K * (4 * (N : ℝ) / T) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  classical
  obtain ⟨K, hK0, hshort⟩ := meanSq_short hL3
  refine ⟨K, hK0, ?_⟩
  intro N b T hN hT hTN
  have h := hshort N (fun i : Fin N => b (i.val + 1)) T hN hT hTN
  simp only [] at h
  have hdiag : (∑ i : Fin N, ‖b (i.val + 1)‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => ‖b (n + 1)‖ ^ 2) N]
    exact (sum_Icc_one_eq_sum_range (fun n => ‖b n‖ ^ 2) N).symm
  have hpoly : ∀ t : ℝ, (∑ i : Fin N,
        b (i.val + 1) * Complex.exp (Complex.I * (Real.log ((i.val + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ)))
      = ∑ n ∈ Finset.Icc 1 N,
          b n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [Fin.sum_univ_eq_sum_range
      (fun n => b (n + 1) * Complex.exp (Complex.I * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ))) N]
    exact (sum_Icc_one_eq_sum_range
      (fun n => b n * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) N).symm
  simp only [← hpoly, ← hdiag]
  exact h

/-- **Step (14) of the paper's Prop 10, in the exact shape it is used.**  For the `B''` of the
paper — the short Dirichlet polynomial `∑_{n ≤ ⌊δT⌋} c(n) n^{-1/2} Φ̃(n/δT) n^{it}`, whose summand
has modulus `‖c(n)‖ Φ̃(n/δT)/√n` (see `M1.norm_dual_summand` and `M1.rpow_neg_half_eq_inv_sqrt`) —
the mean square over `[T,2T]` equals its diagonal up to the relative error `4N/T`:

`|(1/T)∫_T^{2T}‖B''‖² − ∑_{n≤N} ‖c(n)‖² Φ̃(n/δT)²/n| ≤ K(4N/T) ∑_{n≤N} ‖c(n)‖² Φ̃(n/δT)²/n`,

and the right-hand sum is the `Φ̃`-smoothed `lem8Sum` (which `Lemma8Hyp` controls after the
sharp-vs-smooth comparison).  With `N = ⌊δT⌋` the relative error is `≤ 4δ → 0`. -/
theorem meanSq_shortDirichlet (hL3 : Lemma3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α δ T : ℝ) (N : ℕ), 0 < δ → 1 ≤ N → 0 < T → 4 * (N : ℝ) ≤ T →
      |(1 / T) * ∫ t in T..(2 * T), ‖∑ n ∈ Finset.Icc 1 N,
            (cCoef α n) * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / (δ * T)) : ℝ) : ℂ)
              * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2
        - ∑ n ∈ Finset.Icc 1 N,
            ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / (δ * T))) ^ 2 / (n : ℝ)|
      ≤ K * (4 * (N : ℝ) / T) * ∑ n ∈ Finset.Icc 1 N,
            ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / (δ * T))) ^ 2 / (n : ℝ) := by
  classical
  obtain ⟨K, hK0, hshort⟩ := meanSq_short' hL3
  refine ⟨K, hK0, ?_⟩
  intro α δ T N hδ hN hT hTN
  have h := hshort N
    (fun n => (cCoef α n) * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / (δ * T)) : ℝ) : ℂ))
    T hN hT hTN
  simp only [] at h
  have hpt : ∀ n : ℕ, 1 ≤ n →
      ‖(cCoef α n) * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / (δ * T)) : ℝ) : ℂ)‖ ^ 2
        = ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / (δ * T))) ^ 2 / (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrt : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hPhi : 0 ≤ PhiTilde ((n : ℝ) / (δ * T)) := PhiTilde_nonneg _
    have hx : (0 : ℝ) < 1 / Real.sqrt (n : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hx,
      abs_of_nonneg hPhi]
    field_simp
    rw [Real.sq_sqrt (le_of_lt hnpos)]
  have hsum : (∑ n ∈ Finset.Icc 1 N,
        ‖(cCoef α n) * (((1 / Real.sqrt (n : ℝ)) * PhiTilde ((n : ℝ) / (δ * T)) : ℝ) : ℂ)‖ ^ 2)
      = ∑ n ∈ Finset.Icc 1 N,
          ‖cCoef α n‖ ^ 2 * (PhiTilde ((n : ℝ) / (δ * T))) ^ 2 / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact hpt n (Finset.mem_Icc.1 hn).1
  rw [hsum] at h
  exact h

end M1
