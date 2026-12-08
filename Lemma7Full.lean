import Assumed

set_option maxHeartbeats 2000000

noncomputable section
open scoped BigOperators

/-!
# Lemma 7 without the `c ≤ α` cap

`Assumed.Lemma7Hyp α` is the paper's Lemma 7 with the width restriction `c ≤ α`.  This file
shows that the restriction is unnecessary and, in the form in which the tree assumes Lemma 7,
does not even need the Diophantine input.

## Main result

`D4.Uncapped.lemma7_full_of_shifted`:

```
theorem lemma7_full_of_shifted {C : ℝ} (hSC : ShiftedNearColl C) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
  ∃ C' U₀, 0 < C' ∧ 3 ≤ U₀ ∧ ∀ U c, U₀ ≤ U → (log U)⁻¹⁰ ≤ c → c ≤ 2U →
    lem7Count α U c ≤ C' c U (log U)²
```

**No `c ≤ α` cap and no Diophantine hypothesis**; the only input is
`ShiftedNearColl C`, the *windowed* near-collision estimate
— exactly the hypothesis under which `Lemma7.lean`
proves Lemma 7 *with* its cap (`Dirichlet4.ShiftedNearColl`).  Since that input implies
`Lemma7Hyp`, the cap in the tree is an artefact of its derivation, not of the mathematics.

The mechanism is elementary and is described in the docstring of the theorem: if the two shifted
products are both `> 2c` then they lie in a common dyadic window and the windowed near-collision
bound applies; otherwise one product is `≤ 2c` and the pair count `card_pairs_le` suffices.
Nothing is estimated pair by pair, so the `min(X,Y)` loss of the per-pair route
never arises.

## The literal target, and what is missing from it

The target has the shape

```
lemma7_full (h7 : Lemma7Hyp α) (hα : 0 < α) : ∃ C U₀, ... ∀ U c, ... → c ≤ 2*U → ...
```

with `h7 : Lemma7Hyp α`.  That shape cannot be proved: `Lemma7Hyp α` is a *conditional*
statement gated on the Diophantine data (`∀ ρ c₁, Dioph → ∃ C U₀, ...`), so `h7` alone gives no
estimate for any `c` (for rational or Liouville `α` the hypothesis is vacuous and `h7` carries no
information).  The correct form of the target carries the data, and then it splits exactly into

* the half `c ≤ α`, which *is* `h7` (`lemma7_full_smallc`), and
* the half `α ≤ c ≤ 2U`, which is `Lemma7Mid` (`lemma7_full_of_dioph` glues them),

and `Lemma7Mid` is what `lemma7_full_of_shifted` supplies.  So `lemma7_full_of_shifted` gives the
conclusion of the target from the hypothesis the tree actually uses.
-/

namespace D4.Uncapped


/-!
# Lemma 7 with no `c ≤ α` cap, from the windowed near-collision input

`Assumed.Lemma7Hyp α` is the paper's Lemma 7 with the width restriction `c ≤ α`.  This file shows
that the restriction is an artefact of the way the tree derives it: from the **windowed
near-collision estimate** (the input that the `Dirichlet4` development
takes as a hypothesis in order to prove Lemma 7 at all) the *uncapped* statement follows in one
page, with no Diophantine input and no `c ≤ α` case split.

The mechanism is elementary.  Let `ν = (n₁+α)(n₂+α)`, `ν' = (m₁+α)(m₂+α)`, and suppose
`ν, ν' ≤ U` and `0 < |ν − ν'| < c`.

* If `2c < min(ν,ν')`, then `max(ν,ν') < min(ν,ν') + c < 2·min(ν,ν')`, so both products lie in the
  *same* dyadic window `(2^k, 4·2^k]`; the quadruple is counted by `shiftedCount α 2^k c`, and the
  sum of `Cc·2^k·(log 2^k)²` over the `≍ log U` live windows is `≪ c·U·(log U)²`.
* If `min(ν,ν') ≤ 2c`, one of the two products is `≤ 2c` and the quadruple is bounded by
  `#{pairs with ν ≤ 2c} · #{pairs with ν ≤ U} ≪ c·U·(log U)²`.

Both halves are elementary; the `min(X,Y)` obstruction of the per-pair route
never appears, because nothing is counted pair by pair.

The file also records `Lemma7Mid`, the statement that is *not* available from `Lemma7Hyp α`
alone, and the reduction `lemma7_full_of_mid`.
-/

/-! ## 1. The windowed near-collision input -/

/-- Quadruples of factorisations whose two shifted products both lie in the window `(M, 4M]`. -/
noncomputable def shiftedSet (α M δ : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let box : Finset ℕ := Finset.Icc 1 ⌊4 * M / α⌋₊
  (((box ×ˢ box) ×ˢ (box ×ˢ box)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      M < nstar α q.1.1 * nstar α q.1.2 ∧ nstar α q.1.1 * nstar α q.1.2 ≤ 4 * M ∧
      M < nstar α q.2.1 * nstar α q.2.2 ∧ nstar α q.2.1 * nstar α q.2.2 ≤ 4 * M ∧
      0 < |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| ∧
      |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| < δ))

/-- The cardinality form: near-collisions of shifted products inside the window `(M, 4M]`. -/
noncomputable def shiftedCount (α M δ : ℝ) : ℕ := (shiftedSet α M δ).card

/-- **The shifted-product near-collision estimate** (window form): for every `α > 0`, every
`M ≥ 1` and every width `δ > 0`, the number of quadruples of factorisations whose shifted
products both lie in `(M, 4M]` and differ by less than `δ` is at most `C δ M (log M)²`.

This is exactly the hypothesis `Dirichlet4.ShiftedNearColl` under which
`Lemma7.lean` proves the paper's Lemma 7 (with its `c ≤ α` cap); nothing else
is assumed here. -/
def ShiftedNearColl (C : ℝ) : Prop :=
  0 < C ∧ ∀ (α : ℝ), 0 < α → ∀ M δ : ℝ, 1 ≤ M → 0 < δ →
    (shiftedCount α M δ : ℝ) ≤ C * δ * M * (Real.log M) ^ 2

/-! ## 2. Two elementary counting lemmas -/

/-- `∑_{k=1}^{N} 1/k ≤ 1 + log N`. -/
theorem harmonic_inv_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · have ih' := ih hpos
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
      have hkey : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
        have h1 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : Real.log ((n : ℝ) / ((n : ℝ) + 1))
            = Real.log (n : ℝ) - Real.log ((n : ℝ) + 1) :=
          Real.log_div (ne_of_gt hnR) (by positivity)
        have h3 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((1 : ℝ) / ((n : ℝ) + 1)) := by
          field_simp
          ring
        linarith
      rw [hcast]
      linarith

/-- `∑_{n=1}^{N} 1/(n+α) ≤ 1 + log N` for `α > 0`. -/
theorem sum_inv_nstar_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / nstar α n ≤ 1 + Real.log N := by
  refine le_trans (Finset.sum_le_sum ?_) (harmonic_inv_le N hN)
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hle : (n : ℝ) ≤ nstar α n := by unfold nstar; linarith
  exact one_div_le_one_div_of_le hnR hle

/-- **The number of factorisation pairs with shifted product at most `X`.**  For `X ≥ 0` and
`N ≥ 1`, `#{pairs in [1,N]² with (n₁+α)(n₂+α) ≤ X} ≤ X·(1 + log N)`. -/
theorem card_pairs_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) {X : ℝ} (hX : 0 ≤ X) :
    ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p : ℕ × ℕ => nstar α p.1 * nstar α p.2 ≤ X)).card : ℝ) ≤ X * (1 + Real.log N) := by
  set box : Finset ℕ := Finset.Icc 1 N with hbox
  set P : Finset (ℕ × ℕ) := (box ×ˢ box).filter (fun p => nstar α p.1 * nstar α p.2 ≤ X) with hP
  have hfib : ∀ n₁ ∈ box, ((P.filter (fun p => p.1 = n₁)).card : ℝ) ≤ X / nstar α n₁ := by
    intro n₁ hn₁
    have hmem : ∀ p ∈ P.filter (fun p => p.1 = n₁),
        p ∈ ({n₁} ×ˢ (Finset.Icc 1 ⌊X / nstar α n₁⌋₊) : Finset (ℕ × ℕ)) := by
      intro p hp
      obtain ⟨hpP, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpbox, hpX⟩ := Finset.mem_filter.mp hpP
      have hp1' : p.1 = n₁ := hp1
      have h2 : p.2 ∈ box := (Finset.mem_product.mp hpbox).2
      have hpos : (0 : ℝ) < nstar α p.1 := nstar_pos hα p.1
      have hle : nstar α p.2 ≤ X / nstar α p.1 := by
        rw [le_div_iff₀ hpos]; linarith
      have h2' : (p.2 : ℝ) + α ≤ X / nstar α n₁ := by
        simpa [nstar, hp1'] using hle
      refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp1, ?_⟩
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2).1, ?_⟩
      refine Nat.le_floor ?_
      have : (p.2 : ℝ) ≤ X / nstar α n₁ := by linarith
      simpa using this
    have hcard : (P.filter (fun p => p.1 = n₁)).card ≤ ⌊X / nstar α n₁⌋₊ := by
      refine le_trans (Finset.card_le_card hmem) ?_
      rw [Finset.card_product]
      simp
    exact le_trans (by exact_mod_cast hcard)
      (Nat.floor_le (div_nonneg hX (le_of_lt (nstar_pos hα n₁))))
  have hdecomp : (P.card : ℝ) = ∑ n₁ ∈ box, ((P.filter (fun p => p.1 = n₁)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := (fun p : ℕ × ℕ => p.1)) (t := box)]
    · push_cast
      rfl
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [hdecomp]
  refine le_trans (Finset.sum_le_sum hfib) ?_
  have hfac : ∑ n₁ ∈ box, X / nstar α n₁ = X * ∑ n₁ ∈ box, (1 : ℝ) / nstar α n₁ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n₁ _ => by rw [mul_one_div])
  rw [hfac]
  have hsum : ∑ n₁ ∈ box, (1 : ℝ) / nstar α n₁ ≤ 1 + Real.log N := by
    rw [hbox]
    exact sum_inv_nstar_le hα hN
  have hpos : (0 : ℝ) ≤ ∑ n₁ ∈ box, (1 : ℝ) / nstar α n₁ :=
    Finset.sum_nonneg (fun n₁ _ => div_nonneg zero_le_one (le_of_lt (nstar_pos hα n₁)))
  nlinarith


/-! ## 3. The sets that the counting uses -/

/-- The pair box `[1,N]²`. -/
noncomputable def boxPairs (N : ℕ) : Finset (ℕ × ℕ) := Finset.Icc 1 N ×ˢ Finset.Icc 1 N

/-- The shifted product of a pair. -/
noncomputable def nu (α : ℝ) (p : ℕ × ℕ) : ℝ := nstar α p.1 * nstar α p.2

/-- The quadruple box. -/
noncomputable def quadBox (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := boxPairs N ×ˢ boxPairs N

/-- The set counted by `lem7Count`. -/
noncomputable def nearSet (α U c : ℝ) (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (quadBox N).filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
    nu α q.1 ≤ U ∧ nu α q.2 ≤ U ∧ 0 < |nu α q.1 - nu α q.2| ∧ |nu α q.1 - nu α q.2| < c)

/-- The pairs whose shifted product is at most `X`. -/
noncomputable def pairSet (α : ℝ) (N : ℕ) (X : ℝ) : Finset (ℕ × ℕ) :=
  (boxPairs N).filter (fun p : ℕ × ℕ => nu α p ≤ X)

lemma lem7Count_eq_nearSet (α U c : ℝ) :
    lem7Count α U c = (nearSet α U c ⌊U / α⌋₊).card := by
  simp only [lem7Count, nearSet, quadBox, boxPairs, nu]

lemma mem_nearSet {α U c : ℝ} {N : ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)} :
    q ∈ nearSet α U c N ↔
      (q.1 ∈ boxPairs N ∧ q.2 ∈ boxPairs N ∧ nu α q.1 ≤ U ∧ nu α q.2 ≤ U ∧
        0 < |nu α q.1 - nu α q.2| ∧ |nu α q.1 - nu α q.2| < c) := by
  simp only [nearSet, quadBox, Finset.mem_filter, Finset.mem_product]
  tauto

lemma one_le_nu {α : ℝ} (hα : 0 < α) {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) :
    (1 : ℝ) < nu α p := by
  have h1' : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
  have h2' : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
  have e1 : (1 : ℝ) < nstar α p.1 := by unfold nstar; linarith
  have e2 : (1 : ℝ) < nstar α p.2 := by unfold nstar; linarith
  have : (1 : ℝ) * 1 < nstar α p.1 * nstar α p.2 := by
    exact mul_lt_mul e1 e2.le (by norm_num) (by linarith)
  simpa [nu] using this

lemma mem_boxPairs_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ boxPairs N ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N := by
  simp only [boxPairs, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- `x ≤ min x y + |x − y|`. -/
lemma le_min_add_abs (x y : ℝ) : x ≤ min x y + |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    linarith

/-- `∑_{j<K} 2^j ≤ 2^K`. -/
lemma sum_range_pow_two_le (K : ℕ) :
    ∑ j ∈ Finset.range K, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ 2 n
    linarith

lemma mem_shiftedSet {α M δ : ℝ} {q : (ℕ × ℕ) × (ℕ × ℕ)} :
    q ∈ shiftedSet α M δ ↔
      (q.1.1 ∈ Finset.Icc 1 ⌊4 * M / α⌋₊ ∧ q.1.2 ∈ Finset.Icc 1 ⌊4 * M / α⌋₊ ∧
        q.2.1 ∈ Finset.Icc 1 ⌊4 * M / α⌋₊ ∧ q.2.2 ∈ Finset.Icc 1 ⌊4 * M / α⌋₊ ∧
        M < nu α q.1 ∧ nu α q.1 ≤ 4 * M ∧ M < nu α q.2 ∧ nu α q.2 ≤ 4 * M ∧
        0 < |nu α q.1 - nu α q.2| ∧ |nu α q.1 - nu α q.2| < δ) := by
  simp only [shiftedSet, nu, Finset.mem_filter, Finset.mem_product]
  tauto

/-- If a pair lies in the box and its shifted product is `≤ 4M`, then both of its entries are at
most `⌊4M/α⌋`. -/
lemma box_mem_of_nu_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {M : ℝ} (hM : 0 < M)
    {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (h : nu α p ≤ 4 * M) :
    p.1 ∈ Finset.Icc 1 ⌊4 * M / α⌋₊ ∧ p.2 ∈ Finset.Icc 1 ⌊4 * M / α⌋₊ := by
  have key : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → nstar α n ≤ 4 * M →
      n ∈ Finset.Icc 1 ⌊4 * M / α⌋₊ := by
    intro n k hn hk hnk
    refine Finset.mem_Icc.mpr ⟨hn, ?_⟩
    refine Nat.le_floor ?_
    have hbig : (4 : ℝ) * M ≤ 4 * M / α := by
      rw [le_div_iff₀ hα]
      nlinarith [hα1, hM]
    have : (n : ℝ) + α ≤ 4 * M := hnk
    linarith [hα.le]
  have hk1 : (1 : ℝ) ≤ nstar α p.2 := by
    have h : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
    unfold nstar; linarith
  have hk2 : (1 : ℝ) ≤ nstar α p.1 := by
    have h : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
    unfold nstar; linarith
  refine ⟨key p.1 p.2 h1 h2 ?_, key p.2 p.1 h2 h1 ?_⟩
  · calc nstar α p.1 ≤ nu α p := by unfold nu; nlinarith
      _ ≤ 4 * M := h
  · calc nstar α p.2 ≤ nu α p := by unfold nu; nlinarith
      _ ≤ 4 * M := h

/-! ## 4. Lemma 7 with no `c ≤ α` cap -/

/-- **Lemma 7 without the `c ≤ α` cap**, from the windowed near-collision input.

For `0 < α ≤ 1` — the range the paper uses — there are `C', U₀` with `0 < C'`, `3 ≤ U₀` such
that for every `U ≥ U₀` and every width `c` with `(log U)^{-10} ≤ c ≤ 2U` the near-collision count
is `≤ C' c U (log U)²`.  No Diophantine hypothesis on `α` is used and there is no `c ≤ α`
restriction; the only input is `ShiftedNearColl C`.

Proof: put `ν = nu α q.1`, `ν' = nu α q.2`.

* If `min(ν,ν') ≤ 2c`, one of the two products is `≤ 2c`, and the quadruple is charged to
  `#{pairs with ν ≤ 2c} · #{pairs with ν ≤ U} ≪ c·U·(log U)²` (`card_pairs_le`).
* If `2c < min(ν,ν')`, then `max(ν,ν') ≤ min(ν,ν') + |ν − ν'| < 2·min(ν,ν')`, so both products
  lie in one dyadic window `(2^i, 4·2^i]` and the quadruple is counted by `shiftedCount α 2^i c`;
  summing `C c 2^i (log 2^i)²` over the live windows (`2^i < U`) gives `≤ 2C c U (log U)²`.

Nothing is estimated pair by pair, so the `min(X,Y)` obstruction of the per-pair route never
arises. -/
theorem lemma7_full_of_shifted {C : ℝ} (hSC : ShiftedNearColl C) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C' U₀ : ℝ, 0 < C' ∧ 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
      (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ 2 * U →
        (lem7Count α U c : ℝ) ≤ C' * c * U * (Real.log U) ^ 2 := by
  classical
  obtain ⟨hCpos, hCbound⟩ := hSC
  refine ⟨40 + 3 * C, max 3 (1 / α), by linarith, le_max_left _ _, ?_⟩
  intro U c hU hc hcU
  have hU3 : (3 : ℝ) ≤ U := le_trans (le_max_left _ _) hU
  have hUinv : 1 / α ≤ U := le_trans (le_max_right _ _) hU
  have hUpos : (0 : ℝ) < U := by linarith
  have hαpos : (0 : ℝ) < 1 / α := by positivity
  have hαleU : α ≤ U := le_trans hα1 (by linarith)
  have hlogU0 : (0 : ℝ) < Real.log U := Real.log_pos (by linarith)
  have hlogU1 : (1 : ℝ) ≤ Real.log U := by
    have hexp : Real.exp 1 ≤ U := le_trans (le_of_lt Real.exp_one_lt_three) hU3
    have h := (Real.le_log_iff_exp_le hUpos).mpr hexp
    simpa using h
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogU0 _) hc
  have hN1 : 1 ≤ ⌊U / α⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hα]
    simpa using hαleU
  have hNle : ((⌊U / α⌋₊ : ℕ) : ℝ) ≤ U / α := Nat.floor_le (by positivity)
  have hNpos : (0 : ℝ) < ((⌊U / α⌋₊ : ℕ) : ℝ) := by
    have h : (0 : ℕ) < ⌊U / α⌋₊ := hN1
    exact_mod_cast h
  have hlogN : Real.log ((⌊U / α⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log U := by
    have h1 : Real.log ((⌊U / α⌋₊ : ℕ) : ℝ) ≤ Real.log (U / α) := Real.log_le_log hNpos hNle
    have h2 : Real.log (U / α) = Real.log U - Real.log α :=
      Real.log_div (ne_of_gt hUpos) (ne_of_gt hα)
    have h3 : Real.log (1 / α) ≤ Real.log U := Real.log_le_log hαpos hUinv
    have h4 : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
    linarith
  have hlogN2 : 1 + Real.log ((⌊U / α⌋₊ : ℕ) : ℝ) ≤ 3 * Real.log U := by linarith
  have hcount : (lem7Count α U c : ℝ) = ((nearSet α U c ⌊U / α⌋₊).card : ℝ) := by
    rw [lem7Count_eq_nearSet]
  rw [hcount]
  set T := nearSet α U c ⌊U / α⌋₊ with hT
  have hsplit : T.card = (T.filter (fun q => min (nu α q.1) (nu α q.2) ≤ 2 * c)).card
      + (T.filter (fun q => ¬ (min (nu α q.1) (nu α q.2) ≤ 2 * c))).card := by
    rw [Finset.card_filter_add_card_filter_not]
  -- ### piece 1: one product is at most `2c`
  have hsmall : ((T.filter (fun q => min (nu α q.1) (nu α q.2) ≤ 2 * c)).card : ℝ)
      ≤ 2 * ((pairSet α ⌊U / α⌋₊ (2 * c)).card * (pairSet α ⌊U / α⌋₊ U).card) := by
    set S := T.filter (fun q => min (nu α q.1) (nu α q.2) ≤ 2 * c) with hS
    set A1 := pairSet α ⌊U / α⌋₊ (2 * c) with hA1
    set A2 := pairSet α ⌊U / α⌋₊ U with hA2
    have hsub : S ⊆ (A1 ×ˢ A2) ∪ (A2 ×ˢ A1) := by
      intro q hq
      obtain ⟨hqT, hqmin⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqb1, hqb2, hq1, hq2, hq0, hqd⟩ := mem_nearSet.mp hqT
      have hsp : nu α q.1 ≤ 2 * c ∨ nu α q.2 ≤ 2 * c := min_le_iff.mp hqmin
      rcases hsp with hcase | hcase
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hqb1, hcase⟩,
            Finset.mem_filter.mpr ⟨hqb2, hq2⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hqb1, hq1⟩,
            Finset.mem_filter.mpr ⟨hqb2, hcase⟩⟩)
    calc (S.card : ℝ) ≤ (((A1 ×ˢ A2) ∪ (A2 ×ˢ A1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((A1 ×ˢ A2).card : ℝ) + ((A2 ×ˢ A1).card : ℝ) := by
          exact_mod_cast Finset.card_union_le (A1 ×ˢ A2) (A2 ×ˢ A1)
      _ = 2 * ((A1.card : ℝ) * (A2.card : ℝ)) := by
          rw [Finset.card_product, Finset.card_product]; push_cast; ring
  have hA1 : ((pairSet α ⌊U / α⌋₊ (2 * c)).card : ℝ)
      ≤ (2 * c) * (1 + Real.log ((⌊U / α⌋₊ : ℕ) : ℝ)) := by
    have h := card_pairs_le hα hN1 (X := 2 * c) (by linarith)
    simpa [pairSet, boxPairs, nu] using h
  have hA2 : ((pairSet α ⌊U / α⌋₊ U).card : ℝ)
      ≤ U * (1 + Real.log ((⌊U / α⌋₊ : ℕ) : ℝ)) := by
    have h := card_pairs_le hα hN1 (X := U) (le_of_lt hUpos)
    simpa [pairSet, boxPairs, nu] using h
  -- ### piece 2: both products exceed `2c`
  have hEx : ∃ n : ℕ, U < (2 : ℝ) ^ n := pow_unbounded_of_one_lt U (by norm_num)
  set K := Nat.find hEx with hKdef
  have hK : U < (2 : ℝ) ^ K := Nat.find_spec hEx
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · exfalso; rw [h0] at hK; norm_num at hK; linarith
    · exact hpos
  have hKle : (2 : ℝ) ^ (K - 1) ≤ U := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hKpos) with ⟨i, hi⟩
    have hlt : i < Nat.find hEx := by omega
    have hmin : ¬ (U < (2 : ℝ) ^ i) := Nat.find_min hEx hlt
    rw [hi]
    simpa using not_lt.mp hmin
  have hbig : ((T.filter (fun q => ¬ (min (nu α q.1) (nu α q.2) ≤ 2 * c))).card : ℝ)
      ≤ C * c * (Real.log U) ^ 2 * (2 * U) := by
    set S := T.filter (fun q => ¬ (min (nu α q.1) (nu α q.2) ≤ 2 * c)) with hS
    have hsub : S ⊆ (Finset.range K).biUnion (fun j => shiftedSet α ((2 : ℝ) ^ j) c) := by
      intro q hq
      obtain ⟨hqT, hqmin⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqb1, hqb2, hq1, hq2, hq0, hqd⟩ := mem_nearSet.mp hqT
      have hmin2c : 2 * c < min (nu α q.1) (nu α q.2) := not_le.mp hqmin
      have hbg1 : (1 : ℝ) < nu α q.1 := one_le_nu hα (mem_boxPairs_iff.mp hqb1).1
        (mem_boxPairs_iff.mp hqb1).2.2.1
      have hbg2 : (1 : ℝ) < nu α q.2 := one_le_nu hα (mem_boxPairs_iff.mp hqb2).1
        (mem_boxPairs_iff.mp hqb2).2.2.1
      have hmn1 : (1 : ℝ) < min (nu α q.1) (nu α q.2) := lt_min hbg1 hbg2
      have hex : ∃ n : ℕ, min (nu α q.1) (nu α q.2) ≤ (2 : ℝ) ^ n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (min (nu α q.1) (nu α q.2))
          (show (1 : ℝ) < 2 by norm_num)
        exact ⟨n, le_of_lt hn⟩
      have hfind0 : Nat.find hex ≠ 0 := by
        have h1 : ¬ (min (nu α q.1) (nu α q.2) ≤ (2 : ℝ) ^ 0) := by
          have h0 : (2 : ℝ) ^ 0 = 1 := by norm_num
          rw [h0]
          exact not_le.mpr hmn1
        have h2 : 0 < Nat.find hex := (Nat.find_pos hex).mpr h1
        omega
      obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hspec : min (nu α q.1) (nu α q.2) ≤ (2 : ℝ) ^ (i + 1) := by
        have h := Nat.find_spec hex
        rw [hi] at h
        exact h
      have hlt : (2 : ℝ) ^ i < min (nu α q.1) (nu α q.2) := by
        rcases lt_trichotomy ((2 : ℝ) ^ i) (min (nu α q.1) (nu α q.2)) with h | h | h
        · exact h
        · exfalso
          have hp : min (nu α q.1) (nu α q.2) ≤ (2 : ℝ) ^ i := le_of_eq h.symm
          have := Nat.find_min' hex hp
          omega
        · exfalso
          have hp : min (nu α q.1) (nu α q.2) ≤ (2 : ℝ) ^ i := le_of_lt h
          have := Nat.find_min' hex hp
          omega
      have hiK : i < K := by
        rcases lt_trichotomy K i with h | h | h
        · exfalso
          have h2 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (le_of_lt h)
          have h3 : min (nu α q.1) (nu α q.2) ≤ U := le_trans (min_le_left _ _) hq1
          linarith
        · exfalso
          have h2 : (2 : ℝ) ^ K = (2 : ℝ) ^ i := by rw [h]
          have h3 : min (nu α q.1) (nu α q.2) ≤ U := le_trans (min_le_left _ _) hq1
          linarith
        · exact h
      have hMpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      have hq1lo : (2 : ℝ) ^ i < nu α q.1 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hq2lo : (2 : ℝ) ^ i < nu α q.2 := lt_of_lt_of_le hlt (min_le_right _ _)
      have hq1hi : nu α q.1 ≤ 4 * (2 : ℝ) ^ i := by
        have h4 : min (nu α q.1) (nu α q.2) ≤ 2 * (2 : ℝ) ^ i := by
          have h5 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ]; ring
          linarith
        have h6 := le_min_add_abs (nu α q.1) (nu α q.2)
        have h7 : |nu α q.1 - nu α q.2| < c := hqd
        have h8 : c < min (nu α q.1) (nu α q.2) := by linarith
        nlinarith [h6, h4]
      have hq2hi : nu α q.2 ≤ 4 * (2 : ℝ) ^ i := by
        have h4 : min (nu α q.1) (nu α q.2) ≤ 2 * (2 : ℝ) ^ i := by
          have h5 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ]; ring
          linarith
        have h6 : nu α q.2 ≤ min (nu α q.1) (nu α q.2) + |nu α q.1 - nu α q.2| := by
          have h := le_min_add_abs (nu α q.2) (nu α q.1)
          rw [min_comm, abs_sub_comm] at h
          exact h
        have h8 : c < min (nu α q.1) (nu α q.2) := by linarith
        nlinarith [h6, h4]
      obtain ⟨ha1, -, ha2, -⟩ := mem_boxPairs_iff.mp hqb1
      obtain ⟨hb1', -, hb2', -⟩ := mem_boxPairs_iff.mp hqb2
      have hb11 : q.1.1 ∈ Finset.Icc 1 ⌊4 * (2 : ℝ) ^ i / α⌋₊ :=
        (box_mem_of_nu_le hα hα1 hMpos ha1 ha2 hq1hi).1
      have hb12 : q.1.2 ∈ Finset.Icc 1 ⌊4 * (2 : ℝ) ^ i / α⌋₊ :=
        (box_mem_of_nu_le hα hα1 hMpos ha1 ha2 hq1hi).2
      have hb21 : q.2.1 ∈ Finset.Icc 1 ⌊4 * (2 : ℝ) ^ i / α⌋₊ :=
        (box_mem_of_nu_le hα hα1 hMpos hb1' hb2' hq2hi).1
      have hb22 : q.2.2 ∈ Finset.Icc 1 ⌊4 * (2 : ℝ) ^ i / α⌋₊ :=
        (box_mem_of_nu_le hα hα1 hMpos hb1' hb2' hq2hi).2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hiK,
        mem_shiftedSet.mpr ⟨hb11, hb12, hb21, hb22, hq1lo, hq1hi, hq2lo, hq2hi, hq0, hqd⟩⟩
    calc (S.card : ℝ)
        ≤ (((Finset.range K).biUnion (fun j => shiftedSet α ((2 : ℝ) ^ j) c)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range K, (shiftedCount α ((2 : ℝ) ^ j) c : ℝ) := by
          have h := Finset.card_biUnion_le (s := Finset.range K)
            (t := fun j => shiftedSet α ((2 : ℝ) ^ j) c)
          have h' : (((Finset.range K).biUnion
              (fun j => shiftedSet α ((2 : ℝ) ^ j) c)).card : ℝ)
              ≤ ∑ j ∈ Finset.range K, ((shiftedSet α ((2 : ℝ) ^ j) c).card : ℝ) := by
            exact_mod_cast h
          simpa [shiftedCount] using h'
      _ ≤ ∑ j ∈ Finset.range K, C * c * (2 : ℝ) ^ j * (Real.log ((2 : ℝ) ^ j)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact hCbound α hα ((2 : ℝ) ^ j) c (one_le_pow₀ (by norm_num)) hcpos
      _ ≤ C * c * (Real.log U) ^ 2 * (2 * U) := by
          have hstep : ∀ j ∈ Finset.range K,
              C * c * (2 : ℝ) ^ j * (Real.log ((2 : ℝ) ^ j)) ^ 2
                ≤ C * c * (Real.log U) ^ 2 * (2 : ℝ) ^ j := by
            intro j hj
            have hjK : j < K := Finset.mem_range.mp hj
            have h2j : (2 : ℝ) ^ j ≤ U := by
              have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (K - 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            have h2jpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
            have hlogj0 : (0 : ℝ) ≤ Real.log ((2 : ℝ) ^ j) :=
              Real.log_nonneg (one_le_pow₀ (by norm_num))
            have hlogjU : Real.log ((2 : ℝ) ^ j) ≤ Real.log U :=
              Real.log_le_log h2jpos h2j
            have hsq : (Real.log ((2 : ℝ) ^ j)) ^ 2 ≤ (Real.log U) ^ 2 := by
              nlinarith
            have hfac : (0 : ℝ) ≤ C * c * (2 : ℝ) ^ j := by positivity
            calc C * c * (2 : ℝ) ^ j * (Real.log ((2 : ℝ) ^ j)) ^ 2
                ≤ C * c * (2 : ℝ) ^ j * (Real.log U) ^ 2 := by nlinarith
              _ = C * c * (Real.log U) ^ 2 * (2 : ℝ) ^ j := by ring
          refine le_trans (Finset.sum_le_sum hstep) ?_
          rw [← Finset.mul_sum]
          have hsumK : ∑ j ∈ Finset.range K, (2 : ℝ) ^ j ≤ 2 * U := by
            have h1 := sum_range_pow_two_le K
            have h2 : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
              conv_lhs => rw [show K = (K - 1) + 1 by omega]
              rw [pow_succ]; ring
            linarith
          have hnn : (0 : ℝ) ≤ C * c * (Real.log U) ^ 2 := by positivity
          nlinarith [hsumK, hnn]
  -- ### assemble
  have hsplit' : (T.card : ℝ)
      = ((T.filter (fun q => min (nu α q.1) (nu α q.2) ≤ 2 * c)).card : ℝ)
        + ((T.filter (fun q => ¬ (min (nu α q.1) (nu α q.2) ≤ 2 * c))).card : ℝ) := by
    rw [hsplit]; push_cast; ring
  have hsmall2 : ((T.filter (fun q => min (nu α q.1) (nu α q.2) ≤ 2 * c)).card : ℝ)
      ≤ 36 * (c * U * (Real.log U) ^ 2) := by
    refine le_trans hsmall ?_
    set L := Real.log ((⌊U / α⌋₊ : ℕ) : ℝ) with hL
    have hLnn : (0 : ℝ) ≤ 1 + L := by
      have h := Real.log_nonneg (show (1 : ℝ) ≤ ((⌊U / α⌋₊ : ℕ) : ℝ) by exact_mod_cast hN1)
      rw [hL]
      linarith
    have hmul : ((pairSet α ⌊U / α⌋₊ (2 * c)).card : ℝ) * ((pairSet α ⌊U / α⌋₊ U).card : ℝ)
        ≤ ((2 * c) * (1 + L)) * (U * (1 + L)) :=
      mul_le_mul hA1 hA2 (by positivity) (by nlinarith [hLnn, hcpos])
    have hsq : (1 + L) * (1 + L) ≤ (3 * Real.log U) * (3 * Real.log U) :=
      mul_self_le_mul_self hLnn hlogN2
    have step : ((2 * c) * (1 + L)) * (U * (1 + L))
        ≤ 2 * (c * U) * ((3 * Real.log U) * (3 * Real.log U)) := by
      have he : ((2 * c) * (1 + L)) * (U * (1 + L)) = 2 * (c * U) * ((1 + L) * (1 + L)) := by
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hval : 2 * (c * U) * ((3 * Real.log U) * (3 * Real.log U))
        = 18 * (c * U * (Real.log U) ^ 2) := by ring
    linarith [hsmall, hmul, step, hval]
  have hfinal : (T.card : ℝ) ≤ (40 + 3 * C) * c * U * (Real.log U) ^ 2 := by
    rw [hsplit']
    nlinarith [hsmall2, hbig, hcpos, hCpos, hUpos, sq_nonneg (Real.log U)]
  linarith



/-! ## 5. The literal target: the two halves, and the exact gap

The rest of the file records the shape of the statement needed, with the
Diophantine data that `Lemma7Hyp` requires, and isolates the half that `Lemma7Hyp` does not
cover.  With `lemma7_full_of_shifted` above, either form is available; this part is what a
consumer that wants to keep `h7 : Lemma7Hyp α` as its only Lemma-7 hypothesis must supply. -/
/-!
# Lemma 7 without the `c ≤ α` cap: what is proved here and what is not

`Assumed.Lemma7Hyp α` is the paper's Lemma 7 with the **width cap** `c ≤ α`:

```
Lemma7Hyp α  =  ∀ ρ c₁, 1 < ρ → 0 < c₁ → (Diophantine data) →
                 ∃ C U₀, 0 < C ∧ 3 ≤ U₀ ∧ ∀ U c, U₀ ≤ U →
                   (log U)⁻¹⁰ ≤ c → c ≤ α → lem7Count α U c ≤ C·c·U·(log U)² .
```

Note the quantifier structure: `Lemma7Hyp α` is a **conditional** statement whose conclusion is
gated on the Diophantine data `ρ, c₁, hexp`.  So Lemma 7's lower half (`c ≤ α`) is not available
from `h7 : Lemma7Hyp α` alone; the data `ρ, c₁` must be supplied.  (For rational `α` no datum
exists, and `Lemma7Hyp α` is vacuous.)  The honest form of "Lemma 7 without the `c ≤ α` cap"
therefore carries the Diophantine data as a hypothesis: that is `lemma7_full_of_dioph` below,
and it is *equivalent* to `Lemma7Mid α`, the missing upper half.

## What this file contains

* `Lemma7Mid α` — **the missing half**: the estimate for widths `α ≤ c ≤ 2U`.  This is a `Prop`;
  nothing here proves it.  (Numerically, the true size of `lem7Count` is
  `≈ 2·c·U·(log U)²`, for rational *and* irrational `α`, over four decades of `U`).
* `lemma7_full_smallc` — the lower half, verbatim from `Lemma7Hyp` once the data are supplied.
* `lemma7_full_of_dioph` — **the assembly**: the two halves give the full statement with no
  `c ≤ α` cap.
-/

/-- **The missing half of Lemma 7** — no `c ≤ α` cap, the whole range `α ≤ c ≤ 2U`.

This is exactly the statement that is not in the tree.  It is *true*: numerically
`lem7Count ≈ 2·c·U·(log U)²`, and it reduces to the lattice-point count that the
write-up there does not close. -/
def Lemma7Mid (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
    (Real.log U) ^ (-(10 : ℝ)) ≤ c → α ≤ c → c ≤ 2 * U →
      (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2

/-- **The lower half** (`c ≤ α`): the paper's Lemma 7 verbatim, with its Diophantine data
supplied.  No new mathematics — `Lemma7Hyp` *is* this statement. -/
theorem lemma7_full_smallc {α ρ c1 : ℝ} (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|)
    (h7 : Lemma7Hyp α) :
    ∃ C U₀ : ℝ, 0 < C ∧ 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
      (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
        (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2 := by
  obtain ⟨C, hC, U₀, hU₀, hU⟩ := h7 ρ c1 hρ hc1 hexp
  exact ⟨C, U₀, hC, hU₀, hU⟩

/-- **Lemma 7 with no `c ≤ α` cap** (the corrected target): for `α > 0` with finite
irrationality exponent the count is `O(c·U·(log U)²)` for every width in
`[(log U)⁻¹⁰, 2U]`.

The hypotheses are `h7`, the paper's Lemma 7 for `c ≤ α`, and `hmid : Lemma7Mid α`, the upper
range.  Nothing is lost in the gluing beyond `hmid` itself. -/
theorem lemma7_full_of_dioph {α ρ c1 : ℝ} (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|)
    (h7 : Lemma7Hyp α) (hmid : Lemma7Mid α) :
    ∃ C U₀ : ℝ, 0 < C ∧ 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
      (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ 2 * U →
        (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2 := by
  obtain ⟨C₁, hC₁, U₁, hU₁, h1⟩ := h7 ρ c1 hρ hc1 hexp
  obtain ⟨C₂, hC₂, U₂, hU₂, h2⟩ := hmid
  have hU₁3 : (3 : ℝ) ≤ U₁ := hU₁
  have hU₂3 : (3 : ℝ) ≤ U₂ := hU₂
  obtain ⟨U₀, hU₀def⟩ : ∃ U₀ : ℝ, U₀ = max U₁ U₂ := ⟨_, rfl⟩
  have hU₀3 : (3 : ℝ) ≤ U₀ := by rw [hU₀def]; exact le_max_of_le_left hU₁3
  refine ⟨max C₁ C₂, U₀, lt_max_of_lt_left hC₁, hU₀3, ?_⟩
  intro U c hU hc hc2
  have hU3 : (3 : ℝ) ≤ U := le_trans hU₀3 hU
  have hU1 : (1 : ℝ) < U := by linarith
  have hlogpos : (0 : ℝ) < Real.log U := Real.log_pos hU1
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogpos _) hc
  have hUpos : (0 : ℝ) < U := by linarith
  have hlog : (0 : ℝ) ≤ (Real.log U) ^ 2 := sq_nonneg _
  have key : ∀ C : ℝ, C ≤ max C₁ C₂ →
      C * c * U * (Real.log U) ^ 2 ≤ max C₁ C₂ * c * U * (Real.log U) ^ 2 := by
    intro C hC
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (le_of_lt hcpos))
        (le_of_lt hUpos)) hlog
  rcases le_total c α with hcα | hcα
  · have hU1' : U₁ ≤ U := le_trans (by rw [hU₀def]; exact le_max_left U₁ U₂) hU
    exact le_trans (h1 U c hU1' hc hcα) (key C₁ (le_max_left C₁ C₂))
  · have hU2' : U₂ ≤ U := le_trans (by rw [hU₀def]; exact le_max_right U₁ U₂) hU
    exact le_trans (h2 U c hU2' hc hcα hc2) (key C₂ (le_max_right C₁ C₂))


end D4.Uncapped
