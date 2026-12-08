import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# §5.1, the exact-collision diagonal

Lemma 7 counts only `0 < |ν_p − ν_{p'}| < c`, so the near-window estimate needs the diagonal
`ν_p = ν_{p'}` separately; it is the `C₁(1 + log T)` term of the near-window estimate.

The bound is `∑_{ν} a_ν b_ν ≤ 2 ∑_{N < ν ≤ 2N} 1/ν ≤ (2/N) · #{p : ν_p ≤ 2N}`, and the count is an
elementary hyperbola bound `#{(n₁,n₂) ≥ 1 : (n₁+α)(n₂+α) < M} ≤ M(1/α)(1+log(M/α+2)) + M/α + 1`,
built from `D4.sum_Icc_nstar_inv_le` (Prop9.lean).
-/

namespace D4

/-! ## 1. The hyperbola count -/

/-- `(n₁+α)(n₂+α) < M` forces `n₁ < M/α`. -/
lemma fst_lt_of_nu_lt {α : ℝ} (hα : 0 < α) {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) {M : ℝ}
    (h : nstar α n₁ * nstar α n₂ < M) : (n₁ : ℝ) < M / α := by
  have h1 : 0 < nstar α n₁ := nstar_pos hα n₁
  have h2 : α ≤ nstar α n₂ := by
    have := one_le_nstar hα hn₂
    unfold nstar at *; linarith
  have h3 : nstar α n₁ * α ≤ nstar α n₁ * nstar α n₂ :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt h1)
  have h4 : (n₁ : ℝ) ≤ nstar α n₁ := by unfold nstar; linarith
  have h5 : (n₁ : ℝ) * α ≤ nstar α n₁ * nstar α n₂ := by
    calc (n₁ : ℝ) * α ≤ nstar α n₁ * α := mul_le_mul_of_nonneg_right h4 (le_of_lt hα)
      _ ≤ nstar α n₁ * nstar α n₂ := h3
  rw [lt_div_iff₀ hα]
  calc (n₁ : ℝ) * α ≤ nstar α n₁ * nstar α n₂ := h5
    _ < M := h

/-- `(n₁+α)(n₂+α) < M` forces `n₂ < M/(n₁+α)`. -/
lemma snd_lt_of_nu_lt {α : ℝ} (hα : 0 < α) {n₁ n₂ : ℕ} {M : ℝ}
    (h : nstar α n₁ * nstar α n₂ < M) : (n₂ : ℝ) < M / nstar α n₁ := by
  have h1 : 0 < nstar α n₁ := nstar_pos hα n₁
  have h4 : (n₂ : ℝ) ≤ nstar α n₂ := by unfold nstar; linarith
  have h5 : (n₂ : ℝ) * nstar α n₁ < M := by
    calc (n₂ : ℝ) * nstar α n₁ ≤ nstar α n₂ * nstar α n₁ :=
          mul_le_mul_of_nonneg_right h4 (le_of_lt h1)
      _ = nstar α n₁ * nstar α n₂ := by ring
      _ < M := h
  rw [lt_div_iff₀ h1]
  linarith [h5]

/-- **The hyperbola bound.** -/
lemma card_nearBox_lt {α X M : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hM : 1 ≤ M)
    (hXM : 2 * X ≤ M) :
    (((nearBox α X).filter (fun p => nu α p < M)).card : ℝ)
      ≤ M * ((1 / α) * (1 + Real.log (M / α + 2))) + M / α + 1 := by
  classical
  set S := (nearBox α X).filter (fun p => nu α p < M) with hS
  set K : ℕ := ⌊M / α⌋₊ with hK
  have hα0 : (0 : ℝ) < α := hα
  have hM0 : (0 : ℝ) < M := by linarith
  have hmaps : ∀ p ∈ S, p.1 ∈ Finset.range (K + 1) := by
    intro p hp
    obtain ⟨-, h1, h2⟩ := mem_nearBox.mp (Finset.mem_filter.mp hp).1
    have hlt : (p.1 : ℝ) < M / α := fst_lt_of_nu_lt hα h2 (Finset.mem_filter.mp hp).2
    have hKle : (K : ℝ) ≤ M / α := by
      rw [hK]; exact Nat.floor_le (le_of_lt (div_pos hM0 hα0))
    have : (p.1 : ℝ) < (K : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (M / α)
      rw [← hK] at this
      linarith
    exact Finset.mem_range.mpr (by exact_mod_cast this)
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range (K + 1))
    (f := fun p : ℕ × ℕ => p.1) hmaps
  have hfiber : ∀ n ∈ Finset.range (K + 1),
      ((S.filter (fun p => p.1 = n)).card : ℝ) ≤ (⌊M / nstar α n⌋₊ : ℝ) + 1 := by
    intro n _
    have hpos : (0 : ℝ) < nstar α n := nstar_pos hα n
    have hmaps2 : ∀ p ∈ S.filter (fun p => p.1 = n), p.2 ∈ Finset.range (⌊M / nstar α n⌋₊ + 1) := by
      intro p hp
      obtain ⟨hpin, hpeq⟩ := Finset.mem_filter.mp hp
      have hlt : (p.2 : ℝ) < M / nstar α n := by
        rw [← hpeq]
        exact snd_lt_of_nu_lt hα (Finset.mem_filter.mp hpin).2
      have hle_nat : p.2 ≤ ⌊M / nstar α n⌋₊ := Nat.le_floor (le_of_lt hlt)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle_nat)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2) ↑(S.filter (fun p => p.1 = n)) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (by rw [hp.2, hq.2]) heq
    have h := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2)
      (t := Finset.range (⌊M / nstar α n⌋₊ + 1)) (fun p hp => hmaps2 p (by simpa using hp)) hinj
    rw [Finset.card_range] at h
    exact_mod_cast h
  have hcard : (S.card : ℝ) = ∑ n ∈ Finset.range (K + 1), ((S.filter (fun p => p.1 = n)).card : ℝ) := by
    rw [hfib]; push_cast; rfl
  rw [hcard]
  have hstep1 : ∑ n ∈ Finset.range (K + 1), ((S.filter (fun p => p.1 = n)).card : ℝ)
      ≤ ∑ n ∈ Finset.range (K + 1), ((⌊M / nstar α n⌋₊ : ℝ) + 1) :=
    Finset.sum_le_sum hfiber
  have hstep2 : ∑ n ∈ Finset.range (K + 1), ((⌊M / nstar α n⌋₊ : ℝ) + 1)
      ≤ ∑ n ∈ Finset.range (K + 1), (M * (1 / nstar α n) + 1) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hpos : (0 : ℝ) < nstar α n := nstar_pos hα n
    have hle : (⌊M / nstar α n⌋₊ : ℝ) ≤ M / nstar α n :=
      Nat.floor_le (le_of_lt (div_pos hM0 hpos))
    have heq : M * (1 / nstar α n) = M / nstar α n := by rw [mul_one_div]
    linarith [hle, heq.le, heq.ge]
  have hstep3 : ∑ n ∈ Finset.range (K + 1), (M * (1 / nstar α n) + 1)
      = M * ∑ n ∈ Finset.range (K + 1), (1 / nstar α n) + ((K : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  have hIcc : Finset.range (K + 1) = Finset.Icc 0 K := by
    ext i; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  have hsum : ∑ n ∈ Finset.range (K + 1), (1 / nstar α n)
      ≤ (1 / α) * (1 + Real.log (M / α + 2)) := by
    rw [hIcc]
    refine le_trans (sum_Icc_nstar_inv_le α hα0 hα1 K) ?_
    have hKle : (K : ℝ) ≤ M / α := by
      rw [hK]; exact Nat.floor_le (le_of_lt (div_pos hM0 hα0))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Real.log_le_log (by positivity : (0:ℝ) < (K : ℝ) + 2) (by linarith : (K:ℝ)+2 ≤ M/α+2)
    linarith
  have hstep4 : M * ∑ n ∈ Finset.range (K + 1), (1 / nstar α n) + ((K : ℝ) + 1)
      ≤ M * ((1 / α) * (1 + Real.log (M / α + 2))) + (M / α + 1) := by
    have hKle : (K : ℝ) ≤ M / α := by
      rw [hK]; exact Nat.floor_le (le_of_lt (div_pos hM0 hα0))
    have := mul_le_mul_of_nonneg_left hsum (le_of_lt hM0)
    linarith [this, hKle]
  linarith [hstep1, hstep2, hstep3.le, hstep3.ge, hstep4]

/-! ## 2. `suppBox` is inside the hyperbola at `M = 2X` -/

lemma card_suppBox_le {α X : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hX : 1 ≤ X) :
    ((suppBox α X).card : ℝ) ≤ 2 * X * ((1 / α) * (1 + Real.log (2 * X / α + 2))) + 2 * X / α + 1 := by
  have hsub : suppBox α X = (nearBox α X).filter (fun p => nu α p < 2 * X) := rfl
  have hM : (1 : ℝ) ≤ 2 * X := by linarith
  have := card_nearBox_lt (α := α) (X := X) (M := 2 * X) hα hα1 hM le_rfl
  rw [hsub]
  exact this

/-! ## 3. The fibre bound `r(ν) ≤ 2` from irrationality -/

/-- For irrational `α` a fibre of `nu` has at most two elements (a pair and its swap). -/
lemma fibre_card_le_two' {α : ℝ} (hirr : Irrational α) {X : ℝ} (p : ℕ × ℕ) :
    ((pairBox α X).filter (fun p' => nu α p' = nu α p)).card ≤ 2 := by
  have hsub : (pairBox α X).filter (fun p' => nu α p' = nu α p)
      ⊆ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)) := by
    intro q hq
    obtain ⟨-, hqν⟩ := Finset.mem_filter.mp hq
    rcases nu_eq_swap hirr hqν.symm with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  calc ((pairBox α X).filter (fun p' => nu α p' = nu α p)).card
      ≤ ({p, (p.2, p.1)} : Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
    _ ≤ 2 := by
        refine le_trans (Finset.card_insert_le p {(p.2, p.1)}) ?_
        simp

end D4

/-! ## Axiom audit -/

#print axioms D4.card_nearBox_lt
#print axioms D4.card_suppBox_le
#print axioms D4.fibre_card_le_two'
