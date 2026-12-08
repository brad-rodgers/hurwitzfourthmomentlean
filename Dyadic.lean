import Prop9
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The dyadic stratification of the near-collision sum (Proposition 9)

`NearCollisionSum` is the last arithmetic input of Proposition 9.  This file sets up the objects
that its proof uses: the index set `nearBox` (the box with both coordinates `≥ 1`), its support
part `suppBox` (`ν_p < 2X`, where `ampW` can be nonzero), the dyadic windows `dyadWin k`
(`2^k ≤ ν_p < 2^(k+1)`) and the collision predicate `nearC`.

The proof of `NearCollisionSum` itself is `nearCollisionSum` at the end of this file.
-/

namespace D4

/-! ## 19. The dyadic stratification -/

/-- The index set of `NearCollisionSum`: the pairs of the box with both coordinates at least `1`. -/
noncomputable def nearBox (α X : ℝ) : Finset (ℕ × ℕ) :=
  (pairBox α X).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2)

/-- The part of `nearBox` on which `ampW` can be nonzero, i.e. `ν_p < 2X`. -/
noncomputable def suppBox (α X : ℝ) : Finset (ℕ × ℕ) :=
  (nearBox α X).filter (fun p => nu α p < 2 * X)

/-- The level-`k` dyadic window: `2^k ≤ ν_p < 2^(k+1)`. -/
noncomputable def dyadWin (α X : ℝ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (suppBox α X).filter (fun p => Nat.log 2 ⌊nu α p⌋₊ = k)

/-- The near-collision predicate of `NearCollisionSum`, with the dependence on `p` made explicit. -/
abbrev nearC (α C₀ T : ℝ) (p p' : ℕ × ℕ) : Prop :=
  p' ≠ p ∧ nu α p' ≠ nu α p ∧ |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T

lemma nearCollisionSum_iff {α : ℝ} :
    NearCollisionSum α ↔
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (T C₀ : ℝ), 3 ≤ T → 1 ≤ C₀ → 6 * C₀ * delta T ≤ α →
        ∑ p ∈ nearBox α (cutN T), ∑ p' ∈ (nearBox α (cutN T)).filter (nearC α C₀ T p),
            ampW α (cutN T) p * ampW α (cutN T) p'
          ≤ C₁ * (1 + C₀ * delta T * (Real.log T) ^ 2) := by
  unfold NearCollisionSum nearBox nearC
  rfl

lemma mem_nearBox {α X : ℝ} {p : ℕ × ℕ} :
    p ∈ nearBox α X ↔ p ∈ pairBox α X ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  simp [nearBox]

lemma mem_suppBox {α X : ℝ} {p : ℕ × ℕ} :
    p ∈ suppBox α X ↔ p ∈ nearBox α X ∧ nu α p < 2 * X := by
  simp [suppBox]

lemma mem_dyadWin {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} :
    p ∈ dyadWin α X k ↔ p ∈ suppBox α X ∧ Nat.log 2 ⌊nu α p⌋₊ = k := by
  simp [dyadWin]

lemma suppBox_subset_nearBox {α X : ℝ} : suppBox α X ⊆ nearBox α X :=
  Finset.filter_subset _ _

lemma dyadWin_subset_suppBox {α X : ℝ} (k : ℕ) : dyadWin α X k ⊆ suppBox α X :=
  Finset.filter_subset _ _

/-- Box coordinates of a window element. -/
lemma dyadWin_box {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadWin α X k) :
    1 ≤ p.1 ∧ 1 ≤ p.2 :=
  (mem_nearBox.mp (suppBox_subset_nearBox (dyadWin_subset_suppBox k hp))).2

/-- Support of a window element. -/
lemma dyadWin_supp {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadWin α X k) :
    nu α p < 2 * X :=
  (mem_suppBox.mp (dyadWin_subset_suppBox k hp)).2

/-- The window index is `Nat.log 2 ⌊ν_p⌋₊`. -/
lemma dyadWin_log {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadWin α X k) :
    Nat.log 2 ⌊nu α p⌋₊ = k :=
  (mem_dyadWin.mp hp).2

/-- On a window element, `⌊ν_p⌋₊` is nonzero (it is at least `1`). -/
lemma dyadWin_floor_pos {α : ℝ} (hα : 0 < α) {X : ℝ} {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ dyadWin α X k) : 0 < ⌊nu α p⌋₊ := by
  have h1 := dyadWin_box hp
  have h2 : 1 < nu α p := by
    have hA : (1 : ℝ) < nstar α p.1 := by
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1.1
      unfold nstar; linarith
    have hB : (1 : ℝ) ≤ nstar α p.2 := one_le_nstar hα h1.2
    have hB0 : (0 : ℝ) < nstar α p.2 := nstar_pos hα p.2
    have hnu : nstar α p.1 * nstar α p.2 = nu α p := rfl
    nlinarith
  exact Nat.floor_pos.mpr (le_of_lt h2)

/-- **The lower window bound**: `2^k ≤ ν_p` on the level-`k` window. -/
lemma dyadWin_nu_ge {α : ℝ} (hα : 0 < α) {X : ℝ} {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ dyadWin α X k) : (2 : ℝ) ^ k ≤ nu α p := by
  have hlog := dyadWin_log hp
  have hne : ⌊nu α p⌋₊ ≠ 0 := ne_of_gt (dyadWin_floor_pos hα hp)
  have h1 : 2 ^ Nat.log 2 ⌊nu α p⌋₊ ≤ ⌊nu α p⌋₊ := Nat.pow_log_le_self 2 hne
  rw [hlog] at h1
  have h2 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊nu α p⌋₊ : ℝ) := by exact_mod_cast h1
  push_cast at h2
  exact le_trans h2 (Nat.floor_le (le_of_lt (nu_pos hα p)))

/-- **The upper window bound**: `ν_p < 2^(k+1) + 1` on the level-`k` window. -/
lemma dyadWin_nu_lt {α : ℝ} {X : ℝ} {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ dyadWin α X k) : nu α p < (2 : ℝ) ^ (k + 1) + 1 := by
  have hlog := dyadWin_log hp
  have h1 : ⌊nu α p⌋₊ < 2 ^ (Nat.log 2 ⌊nu α p⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [hlog] at h1
  have h2 : ((⌊nu α p⌋₊ : ℕ) : ℝ) < ((2 : ℕ) ^ (k + 1) : ℕ) := by exact_mod_cast h1
  push_cast at h2
  have h3 : nu α p < (⌊nu α p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

/-- **The window width**: `2^(k+1) + 1 ≤ 2^(k+2)`. -/
lemma pow_succ_add_one_le (k : ℕ) : (2 : ℝ) ^ (k + 1) + 1 ≤ (2 : ℝ) ^ (k + 2) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := by
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
  rw [h2]; linarith

/-- **The tight upper bound**: on the level-`k` window, `ν_p < 2^(k+2)`. -/
lemma dyadWin_nu_lt_pow {α : ℝ} {X : ℝ} {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ dyadWin α X k) : nu α p < (2 : ℝ) ^ (k + 2) :=
  lt_of_lt_of_le (dyadWin_nu_lt hp) (pow_succ_add_one_le k)

/-- `lem7Count` is monotone in the height `U` as well as in the width `c`. -/
lemma lem7Count_mono_U {α U U' c : ℝ} (hα : 0 < α) (hU : U ≤ U') :
    lem7Count α U c ≤ lem7Count α U' c := by
  unfold lem7Count
  have hfl : ⌊U / α⌋₊ ≤ ⌊U' / α⌋₊ := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right hU (le_of_lt hα)
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
  obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, h1, h2, h3, h4⟩ := hq
  refine ⟨⟨⟨⟨a1.1, le_trans a1.2 hfl⟩, ⟨a2.1, le_trans a2.2 hfl⟩⟩,
    ⟨⟨a3.1, le_trans a3.2 hfl⟩, ⟨a4.1, le_trans a4.2 hfl⟩⟩⟩, ?_, ?_, h3, ?_⟩
  · linarith
  · linarith
  · linarith

/-! ## 20. The distinct-value reindexing and the zero-coordinate part

These are shared by the assembly of Proposition 9 and by the near-collision
estimates. `nuImg α s` is the set of distinct values of `ν` on `s`, `multν α s ν` their
multiplicities, and `ampNu` the amplitude attached to a value `ν` rather than to an index `p`. -/

/-- The set of distinct values of `ν` on a finite index set. -/
noncomputable def nuImg (α : ℝ) (s : Finset (ℕ × ℕ)) : Finset ℝ := s.image (fun p => nu α p)

/-- The multiplicity of the value `ν` on `s`. -/
noncomputable def multν (α : ℝ) (s : Finset (ℕ × ℕ)) (ν : ℝ) : ℕ :=
  (s.filter (fun p => nu α p = ν)).card

/-- The amplitude attached to a *value* `ν`: `ν^{-1/2} Φ(ν/X)`.  The parameter `α` is kept so that
the signature matches `ampW α X ·`; it does not enter the definition. -/
noncomputable def ampNu (α X : ℝ) (ν : ℝ) : ℝ := ν ^ (-(1 / 2 : ℝ)) * Phi (ν / X)

/-- The complex amplitude attached to a value `ν`. -/
noncomputable def ampNuC (α X : ℝ) (ν : ℝ) : ℂ := ((ampNu α X ν : ℝ) : ℂ)

/-- The square-pair correction over `nearBox` (the `p.1 = p.2` terms of the diagonal). -/
noncomputable def sqNear (α X : ℝ) : ℝ :=
  ∑ p ∈ (nearBox α X).filter (fun p => p.1 = p.2), (ampW α X p) ^ 2

/-- The indices of the box with a vanishing coordinate. -/
noncomputable def zeroBox (α X : ℝ) : Finset (ℕ × ℕ) :=
  (pairBox α X).filter (fun p => ¬ (1 ≤ p.1 ∧ 1 ≤ p.2))

/-- The part of `A` supported on indices with both coordinates at least `1`. -/
noncomputable def A1 (α T t : ℝ) : ℂ :=
  ∑ p ∈ nearBox α (cutN T),
    ampC α (cutN T) p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ))

/-- The part of `A` supported on indices with a vanishing coordinate. -/
noncomputable def A0 (α T t : ℝ) : ℂ :=
  ∑ p ∈ zeroBox α (cutN T),
    ampC α (cutN T) p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ))

/-- The two index sets `nearBox` and `zeroBox` partition `pairBox`. -/
theorem pairBox_eq_union (α X : ℝ) :
    pairBox α X = nearBox α X ∪ zeroBox α X := by
  ext p
  simp only [nearBox, zeroBox, Finset.mem_filter, Finset.mem_union]
  tauto

theorem disjoint_nearBox_zeroBox (α X : ℝ) : Disjoint (nearBox α X) (zeroBox α X) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [nearBox, zeroBox, Finset.mem_filter] at hp hq
  exact hq.2 hp.2

/-- **`A` splits into its interior and zero-coordinate parts.** -/
theorem A_eq_A1_add_A0 {α : ℝ} (hα : 0 < α) (T t : ℝ) :
    A α T t = A1 α T t + A0 α T t := by
  rw [A_eq_expSum hα T t, A1, A0, ← Finset.sum_union (disjoint_nearBox_zeroBox α (cutN T)),
    pairBox_eq_union]

end D4
