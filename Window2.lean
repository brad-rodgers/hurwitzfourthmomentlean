import Nbr
import Window
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# The corrected per-window bound

The first version of `window_budget` (`Window.lean`) restricted *both* indices of the double sum to
the same window `dyadWin k`.  That is not enough: a near-collision partner of `p ∈ dyadWin k` can
lie one window away (explicit cross-window pairs exist).  `nearC_mem_dyadNbr`
(`Nbr.lean`) says the partner always lies in `dyadNbr k = {2^k/2 ≤ ν < 2^(k+3)}`, so summing `p`
over `dyadWin k` and `p'` over `dyadNbr k` bounds the whole double sum once the outer index is
partitioned (`dyad_partition`, `Dyad.lean`).
-/

namespace D4

theorem dyadNbr_subset_suppBox {α X : ℝ} (k : ℕ) : dyadNbr α X k ⊆ suppBox α X :=
  Finset.filter_subset _ _

theorem dyadNbr_box {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadNbr α X k) :
    1 ≤ p.1 ∧ 1 ≤ p.2 :=
  (mem_nearBox.mp (suppBox_subset_nearBox (dyadNbr_subset_suppBox k hp))).2

theorem dyadNbr_lo {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadNbr α X k) :
    (2 : ℝ) ^ k / 2 ≤ nu α p :=
  (Finset.mem_filter.mp hp).2.1

theorem dyadNbr_hi {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadNbr α X k) :
    nu α p < (2 : ℝ) ^ (k + 3) :=
  (Finset.mem_filter.mp hp).2.2

theorem dyadNbr_supp {α X : ℝ} {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadNbr α X k) :
    nu α p < 2 * X :=
  (mem_suppBox.mp (dyadNbr_subset_suppBox k hp)).2

/-- **Corrected per-window bound.**  Lemma 7 applied to one dyadic window, with the partner ranging
over the three-window neighbourhood `dyadNbr k`. -/
theorem window_budget' {α X T C₀ U₀ C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hX : 0 < X) (hXc : X ≤ cutN T) (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀)
    (h6 : 6 * C₀ * delta T ≤ α) (hC : 0 < C) (hU₀ : 3 ≤ U₀)
    (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α)
    (h7 : ∀ (U c : ℝ), U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
      (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2)
    (k : ℕ) :
    ∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadNbr α X k).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p'
      ≤ (2 / (2 : ℝ) ^ k) *
          (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * X))
              ((Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ (-(10 : ℝ))))
            * (max U₀ ((2 : ℝ) ^ (k + 3))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ 2) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hC₀0 : (0 : ℝ) < C₀ := by linarith
  have hε : (0 : ℝ) < C₀ / T := div_pos hC₀0 hT0
  have hK : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  have hdelta : 0 < delta T := by
    unfold delta
    exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  set U : ℝ := max U₀ ((2 : ℝ) ^ (k + 3)) with hU
  have hU₀U : U₀ ≤ U := le_max_left _ _
  have hpowU : (2 : ℝ) ^ (k + 3) ≤ U := le_max_right _ _
  have hUpos : 0 < U := lt_of_lt_of_le hpow hpowU
  set c : ℝ := max ((C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * X)) ((Real.log U) ^ (-(10 : ℝ)))
    with hc
  have hdist : ∀ p ∈ dyadWin α X k, ∀ p' ∈ dyadNbr α X k,
      |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T → |nu α p - nu α p'| < c := by
    intro p hp p' hp' hlog
    have h1 := abs_sub_nu_le_max_mul hα p p'
    have hmaxlt : max (nu α p) (nu α p') < min ((2 : ℝ) ^ (k + 3)) (2 * X) := by
      rw [max_lt_iff]
      refine ⟨lt_min ?_ (dyadWin_supp hp), lt_min (dyadNbr_hi hp') (dyadNbr_supp hp')⟩
      exact lt_trans (dyadWin_nu_lt_pow hp) (by
        have : (0:ℝ) < (2:ℝ) ^ (k + 2) := by positivity
        have h4 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) * 2 := by rw [pow_succ]
        rw [h4]; nlinarith)
    have hmaxnn : (0 : ℝ) ≤ max (nu α p) (nu α p') :=
      le_of_lt (lt_of_lt_of_le (nu_pos hα p) (le_max_left _ _))
    have hstep : max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')|
        < min ((2 : ℝ) ^ (k + 3)) (2 * X) * (C₀ / T) := by
      calc max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')|
          ≤ max (nu α p) (nu α p') * (C₀ / T) := mul_le_mul_of_nonneg_left hlog hmaxnn
        _ < min ((2 : ℝ) ^ (k + 3)) (2 * X) * (C₀ / T) :=
            mul_lt_mul_of_pos_right hmaxlt hε
    calc |nu α p - nu α p'|
        ≤ max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')| := h1
      _ < min ((2 : ℝ) ^ (k + 3)) (2 * X) * (C₀ / T) := hstep
      _ = (C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * X) := by ring
      _ ≤ c := le_max_left _ _
  have hcα : c ≤ α := by
    apply max_le
    · have hεnn : (0 : ℝ) ≤ C₀ / T := le_of_lt hε
      have h1 : min ((2 : ℝ) ^ (k + 3)) (2 * X) ≤ 2 * X := min_le_right _ _
      have h2 : (C₀ / T) * min ((2 : ℝ) ^ (k + 3)) (2 * X) ≤ (C₀ / T) * (2 * X) :=
        mul_le_mul_of_nonneg_left h1 hεnn
      have h3 : (C₀ / T) * (2 * X) ≤ (C₀ / T) * (2 * cutN T) :=
        mul_le_mul_of_nonneg_left (by linarith) hεnn
      have h4 : (C₀ / T) * (2 * cutN T) = 2 * C₀ * delta T := by
        unfold cutN
        field_simp
      nlinarith [hdelta, hC₀0]
    · have hU₀pos : 0 < U₀ := by linarith
      have hlogle : Real.log U₀ ≤ Real.log U := Real.log_le_log hU₀pos hU₀U
      have hlogpos : 0 < Real.log U₀ := Real.log_pos (by linarith)
      have hmono : (Real.log U) ^ (-(10 : ℝ)) ≤ (Real.log U₀) ^ (-(10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hlogpos hlogle (by norm_num)
      linarith
  have hclog : (Real.log U) ^ (-(10 : ℝ)) ≤ c := le_max_right _ _
  have hb := window_sum_le (α := α) (X := X) (K := (2 : ℝ) ^ k) (c := c) (ε := C₀ / T)
    (U := U) hα hK (dyadWin α X k) (dyadNbr α X k)
    (fun p hp => dyadWin_box hp) (fun p hp => dyadNbr_box hp)
    (fun p hp => le_of_lt (lt_of_lt_of_le (dyadWin_nu_lt_pow hp) (le_trans (by
      have h4 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) * 2 := by rw [pow_succ]
      rw [h4]; nlinarith [hpow]) hpowU)))
    (fun p hp => le_of_lt (lt_of_lt_of_le (dyadNbr_hi hp) hpowU))
    (fun p hp => by have := dyadWin_nu_ge hα hp; linarith)
    (fun p hp => by have := dyadNbr_lo hp; linarith)
    hdist
  have h7' := h7 U c hU₀U hclog hcα
  have hnn : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by positivity
  have hlhs : (∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadNbr α X k).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p')
      = ∑ p ∈ dyadWin α X k, ∑ p' ∈ dyadNbr α X k,
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T)
          then ampW α X p * ampW α X p' else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    exact Finset.sum_filter
      (fun p' => (p' ≠ p ∧ nu α p' ≠ nu α p ∧
        |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T))
      (fun p' => ampW α X p * ampW α X p')
  calc (∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadNbr α X k).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p')
      = _ := hlhs
    _ ≤ (2 / (2 : ℝ) ^ k) * (lem7Count α U c : ℝ) := hb
    _ ≤ (2 / (2 : ℝ) ^ k) * (C * c * U * (Real.log U) ^ 2) :=
        mul_le_mul_of_nonneg_left h7' hnn

end D4
