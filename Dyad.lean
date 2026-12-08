import Dyadic
noncomputable section

namespace D4

/-! ## T1: the dyadic partition of the support box -/

theorem dyadWin_disjoint {α X : ℝ} {k k' : ℕ} (h : k ≠ k') :
    Disjoint (dyadWin α X k) (dyadWin α X k') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact h ((dyadWin_log hp).symm.trans (dyadWin_log hp'))

/-- On an element of the support box, `⌊ν_p⌋₊` is positive. -/
lemma suppBox_floor_pos {α X : ℝ} (hα : 0 < α) {p : ℕ × ℕ} (hp : p ∈ suppBox α X) :
    0 < ⌊nu α p⌋₊ := by
  have h1 := (mem_nearBox.mp (suppBox_subset_nearBox hp)).2
  have h2 : 1 < nu α p := by
    have hA : (1 : ℝ) < nstar α p.1 := by
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1.1
      unfold nstar; linarith
    have hB : (1 : ℝ) ≤ nstar α p.2 := one_le_nstar hα h1.2
    have hB0 : (0 : ℝ) < nstar α p.2 := nstar_pos hα p.2
    have hnu : nstar α p.1 * nstar α p.2 = nu α p := rfl
    nlinarith
  exact Nat.floor_pos.mpr (le_of_lt h2)

theorem dyad_partition {α X : ℝ} (hα : 0 < α) {J : ℕ} (hJ : 2 * X ≤ (2 : ℝ) ^ J) :
    suppBox α X = (Finset.range (J + 1)).biUnion (fun k => dyadWin α X k) := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro hp
    refine ⟨Nat.log 2 ⌊nu α p⌋₊, ?_, mem_dyadWin.mpr ⟨hp, rfl⟩⟩
    -- the window index is at most `J`
    have hne : ⌊nu α p⌋₊ ≠ 0 := ne_of_gt (suppBox_floor_pos hα hp)
    have h1 : 2 ^ Nat.log 2 ⌊nu α p⌋₊ ≤ ⌊nu α p⌋₊ := Nat.pow_log_le_self 2 hne
    have h2 : ((⌊nu α p⌋₊ : ℕ) : ℝ) < (2 : ℝ) ^ J := by
      have h3 : (⌊nu α p⌋₊ : ℝ) ≤ nu α p := Nat.floor_le (le_of_lt (nu_pos hα p))
      have h4 := (mem_suppBox.mp hp).2
      linarith
    have h2' : ⌊nu α p⌋₊ < 2 ^ J := by
      have hpow : (2 : ℝ) ^ J = ((2 ^ J : ℕ) : ℝ) := by push_cast; ring
      rw [hpow] at h2
      exact_mod_cast h2
    have h3 : (2 : ℕ) ^ Nat.log 2 ⌊nu α p⌋₊ < 2 ^ J := lt_of_le_of_lt h1 h2'
    have h4 : Nat.log 2 ⌊nu α p⌋₊ < J := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    omega
  · rintro ⟨k, _, hk⟩
    exact dyadWin_subset_suppBox k hk

/-! ## T2: dropping the `ampW = 0` part of the box -/

private lemma inner_reduce_dyad {α X C₀ T : ℝ} (hX : 0 < X) (p : ℕ × ℕ) :
    ∑ p' ∈ (suppBox α X).filter (nearC α C₀ T p), ampW α X p * ampW α X p'
      = ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p), ampW α X p * ampW α X p' := by
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨suppBox_subset_nearBox hx.1, hx.2⟩
  · intro p' hp' hnp'
    simp only [Finset.mem_filter] at hp' hnp'
    have hlt : ¬ (nu α p' < 2 * X) := by
      intro hlt
      exact hnp' ⟨mem_suppBox.mpr ⟨hp'.1, hlt⟩, hp'.2⟩
    rw [ampW_eq_zero (α := α) hX p' (not_lt.mp hlt), mul_zero]

theorem supp_reduce {α X C₀ T : ℝ} (hα : 0 < α) (hX : 0 < X) :
    ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p'
      = ∑ p ∈ suppBox α X, ∑ p' ∈ (suppBox α X).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p' := by
  have hstep : ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p'
      = ∑ p ∈ nearBox α X, ∑ p' ∈ (suppBox α X).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p' :=
    Finset.sum_congr rfl fun p _ => (inner_reduce_dyad hX p).symm
  rw [hstep]
  refine (Finset.sum_subset ?_ ?_).symm
  · exact suppBox_subset_nearBox
  · intro p hpN hpS
    apply Finset.sum_eq_zero
    intro p' hp'
    simp only [Finset.mem_filter] at hp'
    have hlt : ¬ (nu α p < 2 * X) := by
      intro h
      exact hpS (mem_suppBox.mpr ⟨hpN, h⟩)
    rw [ampW_eq_zero (α := α) hX p (not_lt.mp hlt), zero_mul]

end D4
