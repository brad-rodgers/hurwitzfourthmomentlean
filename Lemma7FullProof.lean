import Lemma7FromShiu
import Lemma7Tool
import P11Layer

/-!
# `Lemma7Full` from Shiu's bound

The paper's Lemma 7 without the `c ≤ α` cap (`D4.Lemma7Full`), proved from `ShiuTau` and the
Diophantine data of `α`, for use in `Theorem1Master.lean`'s `lemma7Full`.

`Lemma7Full.lean`'s `lemma7_full_of_dioph` already glues the two ranges:

* `c ≤ α` is `Lemma7Hyp α`, which `lemma7_from_shiu` supplies;
* `α ≤ c ≤ 2U` is `Uncapped.Lemma7Mid α`, proved here as `lemma7Mid_of_shiu`.

## The proof of `Lemma7Mid`

By symmetry (`Dirichlet4.lem7Count_le_two_mul_card`) count only quadruples whose first plain
product `p = n₁n₂` is the smaller one.  Put `P = A·c` with `A = A(α)` large.

* `p < P`: then the first shifted product is at most `2P + 2`, so the quadruple lies in
  `{pairs with ν ≤ 2P+2} × {pairs with ν ≤ U}`, and `Uncapped.card_pairs_le` bounds this by
  `(2P+2)(1 + log N) · U(1 + log N) = O(c U (log U)²)`, because `c ≥ α`.
* `p ≥ P`: `Dirichlet4.exists_net_index` puts both plain products in a common net window
  `(b, 2b]`, `b = 2^{m/J}`, with `b ≥ P/2`; `Dirichlet4.card_le_sum_mainCount` bounds the count by
  a sum of `NearCollisions.mainCount α b c` over the net bases `b ≥ B m₁ > P/4`, and Theorem 1.1
  (`NearCollisions.main_theorem_of_shiu`) applies to each with `δ = c`: `b ≥ N0`,
  `(log b)^10 c ≥ 1` because `b ≥ exp(1/α)` and `c ≥ α`, and `c ≤ b/10` because `P ≥ 40c`.
  `Dirichlet4.geom_net_log_sq` sums the result to `O(c U (log U)²)`.

Because `c ≥ α`, the `U^{1/16}` threshold and the factor `K = 16^10` of `Dirichlet4.lemma7` are not
needed.
-/

open Finset

noncomputable section

namespace D4
namespace L7FP

/-- Membership in `L7set` bounds every coordinate by `⌊U/α⌋₊`. -/
theorem L7set_box {α U c : ℝ} {q : (ℕ × ℕ) × (ℕ × ℕ)} (h : q ∈ Dirichlet4.L7set α U c) :
    q.1.1 ≤ ⌊U / α⌋₊ ∧ q.1.2 ≤ ⌊U / α⌋₊ ∧ q.2.1 ≤ ⌊U / α⌋₊ ∧ q.2.2 ≤ ⌊U / α⌋₊ := by
  simp only [Dirichlet4.L7set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Dirichlet4.L7box] at h
  exact ⟨h.1.1.1.2, h.1.1.2.2, h.1.2.1.2, h.1.2.2.2⟩

/-- A shifted product is at most `2·(plain product) + 2` when `0 < α < 1`. -/
theorem nstar_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n1 n2 : ℕ} (h1 : 1 ≤ n1)
    (h2 : 1 ≤ n2) : nstar α n1 * nstar α n2 ≤ 2 * ((n1 : ℝ) * (n2 : ℝ)) + 2 := by
  unfold nstar
  have h1' : (1 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast h1
  have h2' : (1 : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast h2
  have ha : (0 : ℝ) ≤ 1 - α := by linarith
  have hs : (0 : ℝ) ≤ (n1 : ℝ) + (n2 : ℝ) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2'), mul_nonneg ha hs,
    mul_nonneg hα0.le ha]

set_option maxHeartbeats 1000000 in
/-- **`Lemma7Mid` from Shiu's bound**: the near-collision count is `O(c U (log U)²)` for
`α ≤ c ≤ 2U`. -/
theorem lemma7Mid_of_shiu (hshiu : BilinearDivisor.ShiuTau) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hαirr : Irrational α) {ρ c1 : ℝ} (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    Uncapped.Lemma7Mid α := by
  classical
  obtain ⟨C₀, N0, hC₀, hN0, hmain⟩ :=
    NearCollisions.main_theorem_of_shiu hshiu α hα0 hαirr ρ c1 hρ hc1 hexp
  have h1α : (0 : ℝ) < 1 - α := by linarith
  have hR₀1 : (1 : ℝ) < (3 + α) / 2 := by linarith
  have hR₀2 : (3 + α) / 2 < 2 := by linarith
  obtain ⟨J, hJ, hJl⟩ := NetCover.exists_J hR₀1 hR₀2
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  -- *** constants ***
  set D : ℝ := max N0 (max (Real.exp (1 / α)) 3) with hDdef
  have hDN0 : N0 ≤ D := le_max_left _ _
  have hDe : Real.exp (1 / α) ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD3 : (3 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  set A : ℝ := max (6 / (1 - α)) (max 40 (4 * D / α)) with hAdef
  have hA6 : 6 / (1 - α) ≤ A := le_max_left _ _
  have hA40 : (40 : ℝ) ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAD : 4 * D / α ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA0 : (0 : ℝ) < A := by linarith
  have h2α : (0 : ℝ) < 2 / α := div_pos two_pos hα0
  set Cst : ℝ := 18 * (2 * A + 2 / α) + 8 * (J : ℝ) * C₀ with hCdef
  have hCst : 0 < Cst := by
    have h8 : (0 : ℝ) ≤ 8 * (J : ℝ) * C₀ := mul_nonneg (by positivity) hC₀.le
    rw [hCdef]; linarith
  refine ⟨Cst, hCst, max 3 (1 / α), le_max_left _ _, ?_⟩
  intro U c hU hc hαc hc2
  -- *** basic facts about `U` and `c` ***
  have hU3 : (3 : ℝ) ≤ U := le_trans (le_max_left _ _) hU
  have hUinv : 1 / α ≤ U := le_trans (le_max_right _ _) hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hαpos : (0 : ℝ) < 1 / α := by positivity
  have hαleU : α ≤ U := by linarith
  have hlogU1 : (1 : ℝ) ≤ Real.log U := by
    have hexp1 : Real.exp 1 ≤ U := le_trans (le_of_lt Real.exp_one_lt_three) hU3
    have h := (Real.le_log_iff_exp_le hU0).mpr hexp1
    simpa using h
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le hα0 hαc
  set N : ℕ := ⌊U / α⌋₊ with hNdef
  have hN1 : 1 ≤ N := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hα0]
    simpa using hαleU
  have hNle : ((N : ℕ) : ℝ) ≤ U / α := Nat.floor_le (by positivity)
  have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := by
    have h : (0 : ℕ) < N := hN1
    exact_mod_cast h
  have hlogN : Real.log ((N : ℕ) : ℝ) ≤ 2 * Real.log U := by
    have h1 : Real.log ((N : ℕ) : ℝ) ≤ Real.log (U / α) := Real.log_le_log hNpos hNle
    have h2 : Real.log (U / α) = Real.log U - Real.log α :=
      Real.log_div (ne_of_gt hU0) (ne_of_gt hα0)
    have h3 : Real.log (1 / α) ≤ Real.log U := Real.log_le_log hαpos hUinv
    have h4 : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
    linarith
  have hlogN0 : (0 : ℝ) ≤ Real.log ((N : ℕ) : ℝ) := by
    have h : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hN1
    exact Real.log_nonneg h
  set Lg : ℝ := 1 + Real.log ((N : ℕ) : ℝ) with hLgdef
  have hLg3 : Lg ≤ 3 * Real.log U := by rw [hLgdef]; linarith
  have hLg0 : (0 : ℝ) ≤ Lg := by rw [hLgdef]; linarith
  -- *** the threshold `P = A c` ***
  set P : ℝ := A * c with hPdef
  have hP0 : (0 : ℝ) < P := mul_pos hA0 hc0
  have hAα : 4 * D ≤ A * α := by
    have h := hAD
    rw [div_le_iff₀ hα0] at h
    exact h
  have hP4D : 4 * D ≤ P := le_trans hAα (mul_le_mul_of_nonneg_left hαc hA0.le)
  have hP40 : 40 * c ≤ P := mul_le_mul_of_nonneg_right hA40 hc0.le
  have hP3 : (3 : ℝ) ≤ P := by linarith
  -- the `logb` hypothesis of `exists_net_index`, at `p₀ = P`
  have hJl' : 1 / (J : ℝ) < 1 - Real.logb 2 (1 + α + (α + α ^ 2 + c) / P) := by
    have hα2 : α ^ 2 ≤ α := by nlinarith
    have h2 : α + α ^ 2 + c ≤ 3 * c := by linarith
    have h6 : 6 ≤ A * (1 - α) := by
      have h := hA6
      rw [div_le_iff₀ h1α] at h
      exact h
    have h1 : (α + α ^ 2 + c) / P ≤ (1 - α) / 2 := by
      rw [div_le_iff₀ hP0, hPdef]
      have h7 : 6 * c ≤ A * (1 - α) * c := mul_le_mul_of_nonneg_right h6 hc0.le
      nlinarith [h7, h2]
    have hRle : 1 + α + (α + α ^ 2 + c) / P ≤ (3 + α) / 2 := by linarith only [h1]
    have hRpos : (0 : ℝ) < 1 + α + (α + α ^ 2 + c) / P := by
      have h : (0 : ℝ) ≤ (α + α ^ 2 + c) / P := by
        apply div_nonneg _ (le_of_lt hP0)
        nlinarith only [hα0, sq_nonneg α, hc0]
      linarith only [h, hα0]
    have hR₀pos : (0 : ℝ) < (3 + α) / 2 := by linarith only [hα0]
    have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hRpos hR₀pos).2 hRle
    linarith only [hJl, hmono]
  -- *** symmetry ***
  set S1 := (Dirichlet4.L7set α U c).filter (fun q => q.1.1 * q.1.2 ≤ q.2.1 * q.2.2) with hS1def
  have hcount : (lem7Count α U c : ℝ) ≤ 2 * (S1.card : ℝ) := by
    have h := Dirichlet4.lem7Count_le_two_mul_card α U c
    have h' : (lem7Count α U c : ℝ) ≤ ((2 * S1.card : ℕ) : ℝ) := by
      rw [lem7Count_eq]; exact_mod_cast h
    simpa using h'
  have hS1sub : ∀ q ∈ S1, q ∈ Dirichlet4.L7set α U c := fun q hq =>
    (Finset.mem_filter.1 hq).1
  have hS1p : ∀ q ∈ S1, q.1.1 * q.1.2 ≤ q.2.1 * q.2.2 := fun q hq =>
    (Finset.mem_filter.1 hq).2
  set Ss := S1.filter (fun q => ((q.1.1 * q.1.2 : ℕ) : ℝ) < P) with hSsdef
  set Sb := S1.filter (fun q => ¬ ((q.1.1 * q.1.2 : ℕ) : ℝ) < P) with hSbdef
  have hsplit : S1.card = Ss.card + Sb.card := by
    rw [hSsdef, hSbdef, Finset.card_filter_add_card_filter_not]
  -- *** small first product: crude bound ***
  set A1 := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun p : ℕ × ℕ => nstar α p.1 * nstar α p.2 ≤ 2 * P + 2) with hA1def
  set A2 := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun p : ℕ × ℕ => nstar α p.1 * nstar α p.2 ≤ U) with hA2def
  have hSs_sub : Ss ⊆ A1 ×ˢ A2 := by
    intro q hq
    have hq1 : q ∈ S1 := (Finset.mem_filter.1 hq).1
    have hqr : ((q.1.1 * q.1.2 : ℕ) : ℝ) < P := (Finset.mem_filter.1 hq).2
    have hqL := hS1sub q hq1
    obtain ⟨c1', c2', c3', c4'⟩ := Dirichlet4.L7set_coords hqL
    obtain ⟨b1, b2, b3, b4⟩ := L7set_box hqL
    obtain ⟨hs1, hs2, -, -⟩ := Dirichlet4.L7set_spec hqL
    have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
    have hν : nstar α q.1.1 * nstar α q.1.2 ≤ 2 * P + 2 := by
      have h := nstar_mul_le hα0 hα1 c1' c2'
      rw [hpp] at hqr
      linarith
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨c1', b1⟩, Finset.mem_Icc.2 ⟨c2', b2⟩⟩, hν⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨c3', b3⟩, Finset.mem_Icc.2 ⟨c4', b4⟩⟩, hs2⟩
  have hA1card : (A1.card : ℝ) ≤ (2 * P + 2) * Lg := by
    have h := Uncapped.card_pairs_le hα0 hN1 (X := 2 * P + 2) (by linarith)
    exact h
  have hA2card : (A2.card : ℝ) ≤ U * Lg := by
    have h := Uncapped.card_pairs_le hα0 hN1 (X := U) hU0.le
    exact h
  have hSs : (Ss.card : ℝ) ≤ (2 * A + 2 / α) * c * U * (9 * (Real.log U) ^ 2) := by
    have h1 : (Ss.card : ℝ) ≤ (A1.card : ℝ) * (A2.card : ℝ) := by
      have h := Finset.card_le_card hSs_sub
      rw [Finset.card_product] at h
      exact_mod_cast h
    have h2 : (A1.card : ℝ) * (A2.card : ℝ) ≤ ((2 * P + 2) * Lg) * (U * Lg) :=
      mul_le_mul hA1card hA2card (by positivity) (by positivity)
    have hX : 2 * P + 2 ≤ (2 * A + 2 / α) * c := by
      have h3 : (2 : ℝ) ≤ 2 / α * c := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα0]; linarith
      rw [hPdef]; nlinarith [h3]
    have hLL : Lg * Lg ≤ 9 * (Real.log U) ^ 2 := by nlinarith [hLg3, hLg0]
    have hXnn : (0 : ℝ) ≤ 2 * P + 2 := by linarith
    have h4 : ((2 * P + 2) * Lg) * (U * Lg) = (2 * P + 2) * U * (Lg * Lg) := by ring
    have h5 : (2 * P + 2) * U * (Lg * Lg)
        ≤ (2 * A + 2 / α) * c * U * (9 * (Real.log U) ^ 2) := by
      have h6 : (2 * P + 2) * U ≤ (2 * A + 2 / α) * c * U :=
        mul_le_mul_of_nonneg_right hX hU0.le
      have h7 : (0 : ℝ) ≤ Lg * Lg := mul_nonneg hLg0 hLg0
      have h8 : (0 : ℝ) ≤ (2 * A + 2 / α) * c * U := by
        have : (0 : ℝ) ≤ 2 * A + 2 / α := by linarith
        exact mul_nonneg (mul_nonneg this hc0.le) hU0.le
      exact mul_le_mul h6 hLL h7 h8
    linarith [h1, h2, h4, h5]
  -- *** large first product: the net ***
  set B : ℕ → ℝ := fun m => (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) with hBdef
  set M : ℕ := ⌊(J : ℝ) * Real.logb 2 U⌋₊ with hMdef
  have hex : ∀ q ∈ Sb, ∃ m : ℕ, B m < (q.1.1 : ℝ) * q.1.2 ∧ (q.1.1 : ℝ) * q.1.2 ≤ 2 * B m ∧
      B m < (q.2.1 : ℝ) * q.2.2 ∧ (q.2.1 : ℝ) * q.2.2 ≤ 2 * B m := by
    intro q hq
    have hq1 : q ∈ S1 := (Finset.mem_filter.1 hq).1
    have hqr : ¬ ((q.1.1 * q.1.2 : ℕ) : ℝ) < P := (Finset.mem_filter.1 hq).2
    have hqL := hS1sub q hq1
    obtain ⟨c1', c2', c3', c4'⟩ := Dirichlet4.L7set_coords hqL
    obtain ⟨-, -, -, hsc⟩ := Dirichlet4.L7set_spec hqL
    have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
    have hp : P ≤ (q.1.1 : ℝ) * (q.1.2 : ℝ) := by rw [← hpp]; exact not_lt.1 hqr
    have hle : (q.1.1 : ℝ) * (q.1.2 : ℝ) ≤ (q.2.1 : ℝ) * (q.2.2 : ℝ) := by
      have h := hS1p q hq1
      exact_mod_cast h
    have hdiff : |((q.2.1 : ℝ) + α) * ((q.2.2 : ℝ) + α)
        - ((q.1.1 : ℝ) + α) * ((q.1.2 : ℝ) + α)| < c := by
      have h := hsc
      unfold Dirichlet4.nStar at h
      rwa [abs_sub_comm] at h
    exact Dirichlet4.exists_net_index hα0 hP0 hJ hJl' c1' c2' hp hle hdiff (by linarith)
  set idx : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun q =>
    if hq : q ∈ Sb then (hex q hq).choose else 0 with hidxdef
  have hidxspec : ∀ q ∈ Sb, B (idx q) < (q.1.1 : ℝ) * q.1.2 ∧
      (q.1.1 : ℝ) * q.1.2 ≤ 2 * B (idx q) ∧
      B (idx q) < (q.2.1 : ℝ) * q.2.2 ∧ (q.2.1 : ℝ) * q.2.2 ≤ 2 * B (idx q) := by
    intro q hq
    have h := (hex q hq).choose_spec
    simpa only [hidxdef, dif_pos hq] using h
  -- the index is at most `M`
  have hidxle : ∀ q ∈ Sb, idx q ≤ M := by
    intro q hq
    obtain ⟨h1, -, -, -⟩ := hidxspec q hq
    have hqL : q ∈ Dirichlet4.L7set α U c := hS1sub q (Finset.mem_filter.1 hq).1
    obtain ⟨hs1, -, -, -⟩ := Dirichlet4.L7set_spec hqL
    have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
    have hpleU : (q.1.1 : ℝ) * (q.1.2 : ℝ) ≤ U := by
      have h := Dirichlet4.nStar_prod_ge α (le_of_lt hα0) q.1.1 q.1.2
      rw [hpp] at h
      linarith
    have h2'' : (2 : ℝ) ^ (((idx q : ℕ) : ℝ) / (J : ℝ)) ≤ U := by
      have h2' : B (idx q) ≤ U := le_trans (le_of_lt h1) hpleU
      simpa only [hBdef] using h2'
    have h3 := Dirichlet4.index_le_of_rpow_le hJ hU0 h2''
    simpa only [hMdef] using h3
  -- the bottom index `m₁`, with `P/4 < B m₁ ≤ P/2`
  set m₁ : ℕ := ⌊(J : ℝ) * Real.logb 2 (P / 2)⌋₊ with hm₁def
  have hlogP : (0 : ℝ) < Real.logb 2 (P / 2) := Real.logb_pos (by norm_num) (by linarith)
  have hBm₁_le : B m₁ ≤ P / 2 := by
    have h1 : ((m₁ : ℕ) : ℝ) ≤ (J : ℝ) * Real.logb 2 (P / 2) := Nat.floor_le (by positivity)
    have h2 : ((m₁ : ℕ) : ℝ) / (J : ℝ) ≤ Real.logb 2 (P / 2) := by
      rw [div_le_iff₀ hJ0]; linarith
    calc B m₁ = (2 : ℝ) ^ (((m₁ : ℕ) : ℝ) / (J : ℝ)) := rfl
      _ ≤ (2 : ℝ) ^ Real.logb 2 (P / 2) :=
          (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h2
      _ = P / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hBm₁_ge : P / 4 < B m₁ := by
    have h1 : (J : ℝ) * Real.logb 2 (P / 2) < ((m₁ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have h2 : Real.logb 2 (P / 2) - 1 < ((m₁ : ℕ) : ℝ) / (J : ℝ) := by
      rw [lt_div_iff₀ hJ0]; nlinarith
    have h3 : (2 : ℝ) ^ (Real.logb 2 (P / 2) - 1) = P / 4 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      ring
    calc P / 4 = (2 : ℝ) ^ (Real.logb 2 (P / 2) - 1) := h3.symm
      _ < (2 : ℝ) ^ (((m₁ : ℕ) : ℝ) / (J : ℝ)) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h2
      _ = B m₁ := rfl
  -- every index is at least `m₁`
  have hidxge : ∀ q ∈ Sb, m₁ ≤ idx q := by
    intro q hq
    by_contra hlt
    push_neg at hlt
    obtain ⟨-, h2, -, -⟩ := hidxspec q hq
    have hqr : ¬ ((q.1.1 * q.1.2 : ℕ) : ℝ) < P := (Finset.mem_filter.1 hq).2
    have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
    have hp : P ≤ (q.1.1 : ℝ) * (q.1.2 : ℝ) := by rw [← hpp]; exact not_lt.1 hqr
    have hB : B (idx q) < B m₁ := Dirichlet4.rpow_lt_rpow_index hJ hlt
    linarith
  -- *** the bound for `Sb` ***
  have hSb : (Sb.card : ℝ) ≤ 4 * (J : ℝ) * C₀ * c * U * (Real.log U) ^ 2 := by
    have hRHS : (0 : ℝ) ≤ 4 * (J : ℝ) * C₀ * c * U * (Real.log U) ^ 2 := by
      have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by positivity : (0 : ℝ) ≤ 4 * (J : ℝ)) hC₀.le) hc0.le) hU0.le) (sq_nonneg (Real.log U))
      simpa [mul_assoc] using h
    by_cases hm : m₁ ≤ M
    swap
    · -- no index fits: `Sb` is empty
      have hempty : Sb = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact hm (le_trans (hidxge q hq) (hidxle q hq))
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact hRHS
    -- reindex from `m₁`
    set B' : ℕ → ℝ := fun j => B (m₁ + j) with hB'def
    set idx' : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun q => idx q - m₁ with hidx'def
    have hB'idx : ∀ q ∈ Sb, B' (idx' q) = B (idx q) := by
      intro q hq
      simp only [hB'def, hidx'def]
      rw [Nat.add_sub_cancel' (hidxge q hq)]
    have hcard := Dirichlet4.card_le_sum_mainCount (α := α) (U := U) (c := c) (K := 1) le_rfl Sb
      (fun q hq => hS1sub q (Finset.mem_filter.1 hq).1) idx' B' (M - m₁)
      (fun q hq => by
        have h1 := hidxle q hq
        simp only [hidx'def]
        omega)
      (fun q hq => by
        rw [hB'idx q hq]
        exact hidxspec q hq)
    have hcardR : (Sb.card : ℝ) ≤
        ∑ j ∈ Finset.range (M - m₁ + 1), (NearCollisions.mainCount α (B' j) (1 * c) : ℝ) := by
      exact_mod_cast hcard
    -- each window is a Theorem 1.1 window
    have hBmono : ∀ j : ℕ, B m₁ ≤ B (m₁ + j) := by
      intro j
      have h : ((m₁ : ℕ) : ℝ) / (J : ℝ) ≤ ((m₁ + j : ℕ) : ℝ) / (J : ℝ) := by
        apply div_le_div_of_nonneg_right _ hJ0.le
        push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
      exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h
    have hterm : ∀ j ∈ Finset.range (M - m₁ + 1),
        (NearCollisions.mainCount α (B' j) (1 * c) : ℝ)
          ≤ C₀ * (1 * c) * B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2 := by
      intro j _
      have hge : P / 4 < B (m₁ + j) := lt_of_lt_of_le hBm₁_ge (hBmono j)
      have hb0 : (0 : ℝ) < B (m₁ + j) := by linarith
      have hbN0 : N0 ≤ B (m₁ + j) := by linarith
      have hbe : Real.exp (1 / α) ≤ B (m₁ + j) := by linarith
      have hlog : 1 / α ≤ Real.log (B (m₁ + j)) := (Real.le_log_iff_exp_le hb0).2 hbe
      have hα1' : (1 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      have hlog1 : (1 : ℝ) ≤ Real.log (B (m₁ + j)) := le_trans hα1' hlog
      have hpow : Real.log (B (m₁ + j)) ≤ (Real.log (B (m₁ + j))) ^ 10 :=
        le_self_pow₀ hlog1 (by norm_num)
      have hdelta : 1 ≤ (Real.log (B (m₁ + j))) ^ 10 * (1 * c) := by
        have h1 : 1 / α ≤ (Real.log (B (m₁ + j))) ^ 10 := le_trans hlog hpow
        have h2 : (1 / α) * α ≤ (Real.log (B (m₁ + j))) ^ 10 * c :=
          mul_le_mul h1 hαc hα0.le (by linarith)
        have h3 : (1 / α) * α = 1 := by field_simp
        linarith
      have hdelta_le : 1 * c ≤ B (m₁ + j) / 10 := by linarith
      exact hmain (B (m₁ + j)) (1 * c) hbN0 hdelta hdelta_le
    -- the top of the net
    have hBM : B M ≤ U := by
      show (2 : ℝ) ^ (((M : ℕ) : ℝ) / (J : ℝ)) ≤ U
      have hlogbU : (0 : ℝ) < Real.logb 2 U := Real.logb_pos (by norm_num) (by linarith)
      have h1 : ((M : ℕ) : ℝ) ≤ (J : ℝ) * Real.logb 2 U := Nat.floor_le (by positivity)
      have h2 : ((M : ℕ) : ℝ) / (J : ℝ) ≤ Real.logb 2 U := by
        rw [div_le_iff₀ hJ0]; linarith
      calc (2 : ℝ) ^ (((M : ℕ) : ℝ) / (J : ℝ))
          ≤ (2 : ℝ) ^ Real.logb 2 U :=
            (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h2
        _ = U := Real.rpow_logb (by norm_num) (by norm_num) hU0
    have hBM1 : (1 : ℝ) ≤ B M := by
      show (1 : ℝ) ≤ (2 : ℝ) ^ (((M : ℕ) : ℝ) / (J : ℝ))
      exact Real.one_le_rpow (by norm_num) (by positivity)
    have hlogBM : Real.log (B M) ≤ Real.log U := Real.log_le_log (by linarith) hBM
    have hlogBM0 : (0 : ℝ) ≤ Real.log (B M) := Real.log_nonneg hBM1
    have hBm₁1 : (1 : ℝ) ≤ B m₁ := by linarith
    have hBj : ∀ j : ℕ, B (m₁ + j) = B m₁ * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ)) := by
      intro j
      simp only [hBdef]
      rw [← Dirichlet4.rpow_index_add]
    have htop : B m₁ * (2 : ℝ) ^ ((((M - m₁) : ℕ) : ℝ) / (J : ℝ)) = B M := by
      rw [← hBj (M - m₁), Nat.add_sub_cancel' hm]
    have hgeom := Dirichlet4.geom_net_log_sq J hJ (B m₁) hBm₁1 (M - m₁)
    have hsum_eq : (∑ j ∈ Finset.range (M - m₁ + 1),
          B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2)
        = ∑ j ∈ Finset.range (M - m₁ + 1),
          ((B m₁) * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ))) *
            (Real.log ((B m₁) * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ)))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hBj j]
    have hsumB : (∑ j ∈ Finset.range (M - m₁ + 1),
          B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2)
        ≤ 4 * (J : ℝ) * (U * (Real.log U) ^ 2) := by
      rw [hsum_eq]
      refine le_trans hgeom ?_
      rw [htop]
      have h2 : Real.log (B M) ^ 2 ≤ (Real.log U) ^ 2 := pow_le_pow_left₀ hlogBM0 hlogBM 2
      have h3 : B M * (Real.log (B M)) ^ 2 ≤ U * (Real.log U) ^ 2 :=
        mul_le_mul hBM h2 (sq_nonneg _) hU0.le
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hC0c : (0 : ℝ) ≤ C₀ * (1 * c) := mul_nonneg hC₀.le (by linarith)
    calc (Sb.card : ℝ)
        ≤ ∑ j ∈ Finset.range (M - m₁ + 1), (NearCollisions.mainCount α (B' j) (1 * c) : ℝ) :=
          hcardR
      _ ≤ ∑ j ∈ Finset.range (M - m₁ + 1),
            C₀ * (1 * c) * B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = C₀ * (1 * c) * ∑ j ∈ Finset.range (M - m₁ + 1),
            B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ C₀ * (1 * c) * (4 * (J : ℝ) * (U * (Real.log U) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsumB hC0c
      _ = 4 * (J : ℝ) * C₀ * c * U * (Real.log U) ^ 2 := by ring
  -- *** assemble ***
  have hS1R : (S1.card : ℝ) = (Ss.card : ℝ) + (Sb.card : ℝ) := by
    rw [hsplit]; push_cast; ring
  have hfin : (lem7Count α U c : ℝ) ≤
      2 * ((2 * A + 2 / α) * c * U * (9 * (Real.log U) ^ 2)
        + 4 * (J : ℝ) * C₀ * c * U * (Real.log U) ^ 2) := by
    rw [hS1R] at hcount
    linarith [hSs, hSb]
  have hEq : 2 * ((2 * A + 2 / α) * c * U * (9 * (Real.log U) ^ 2)
        + 4 * (J : ℝ) * C₀ * c * U * (Real.log U) ^ 2)
      = Cst * c * U * (Real.log U) ^ 2 := by
    rw [hCdef]; ring
  linarith [hfin, hEq]

/-- **`Lemma7Full` from Shiu's bound**, for `α ∈ (0,1]` with a finite irrationality exponent.
`α = 1` is excluded by `IrrExp` (it forces `α` irrational).  The two ranges are glued by
`Uncapped.lemma7_full_of_dioph`: `c ≤ α` from `lemma7_from_shiu`, `α ≤ c ≤ 2U` from
`lemma7Mid_of_shiu`, both at the Diophantine data `ρ = max (mu − 1) 2` given by
`hexp_of_irrExp`. -/
theorem lemma7Full_of_shiu (hshiu : BilinearDivisor.ShiuTau) {α mu : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hmu : IrrExp α mu) : Lemma7Full α := by
  have hirr : Irrational α := irrational_of_irrExp hmu
  have hα1' : α < 1 := lt_of_le_of_ne hα1 hirr.ne_one
  have hρ : (1 : ℝ) < max (mu - 1) 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  obtain ⟨c1, hc1, hexp⟩ := hexp_of_irrExp (ρ := max (mu - 1) 2) hmu (le_max_left _ _)
  have h7 : Lemma7Hyp α := lemma7_from_shiu hshiu α hα hα1' hirr
  have hmid := lemma7Mid_of_shiu hshiu hα hα1' hirr hρ hc1 hexp
  obtain ⟨C, U₀, hC, hU₀, h⟩ := Uncapped.lemma7_full_of_dioph hρ hc1 hexp h7 hmid
  exact ⟨C, U₀, hC, hU₀, h⟩

end L7FP
end D4
