import Dyadic
noncomputable section

set_option linter.unusedVariables false

namespace D4

theorem window_budget {α X T C₀ U₀ C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hX : 0 < X) (hXc : X ≤ cutN T) (hT : 3 ≤ T) (hC₀ : 1 ≤ C₀)
    (h6 : 6 * C₀ * delta T ≤ α) (hC : 0 < C) (hU₀ : 3 ≤ U₀)
    (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α)
    (h7 : ∀ (U c : ℝ), U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
      (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2)
    (k : ℕ) :
    ∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadWin α X k).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p'
      ≤ (2 / (2 : ℝ) ^ k) *
          (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * X))
              ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))))
            * (max U₀ ((2 : ℝ) ^ (k + 2))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2) := by
  -- basic positivity
  have hT0 : (0 : ℝ) < T := by linarith
  have hC₀0 : (0 : ℝ) < C₀ := by linarith
  have hε : (0 : ℝ) < C₀ / T := div_pos hC₀0 hT0
  have hK : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have hdelta : 0 < delta T := by
    unfold delta
    exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  set U : ℝ := max U₀ ((2 : ℝ) ^ (k + 2)) with hU
  have hU₀U : U₀ ≤ U := le_max_left _ _
  have hpowU : (2 : ℝ) ^ (k + 2) ≤ U := le_max_right _ _
  have hUpos : 0 < U := lt_of_lt_of_le hpow (hpowU)
  set c : ℝ := max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * X)) ((Real.log U) ^ (-(10 : ℝ))) with hc
  -- ## the distance hypothesis
  have hdist : ∀ p ∈ dyadWin α X k, ∀ p' ∈ dyadWin α X k,
      |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T → |nu α p - nu α p'| < c := by
    intro p hp p' hp' hlog
    have h1 := abs_sub_nu_le_max_mul hα p p'
    have hmaxlt : max (nu α p) (nu α p') < min ((2 : ℝ) ^ (k + 2)) (2 * X) := by
      rw [max_lt_iff]
      exact ⟨lt_min (dyadWin_nu_lt_pow hp) (dyadWin_supp hp),
        lt_min (dyadWin_nu_lt_pow hp') (dyadWin_supp hp')⟩
    have hmaxnn : (0 : ℝ) ≤ max (nu α p) (nu α p') :=
      le_of_lt (lt_of_lt_of_le (nu_pos hα p) (le_max_left _ _))
    have hstep : max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')|
        < min ((2 : ℝ) ^ (k + 2)) (2 * X) * (C₀ / T) := by
      calc max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')|
          ≤ max (nu α p) (nu α p') * (C₀ / T) := mul_le_mul_of_nonneg_left hlog hmaxnn
        _ < min ((2 : ℝ) ^ (k + 2)) (2 * X) * (C₀ / T) :=
            mul_lt_mul_of_pos_right hmaxlt hε
    calc |nu α p - nu α p'|
        ≤ max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')| := h1
      _ < min ((2 : ℝ) ^ (k + 2)) (2 * X) * (C₀ / T) := hstep
      _ = (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * X) := by ring
      _ ≤ c := le_max_left _ _
  -- ## the two side conditions on `c`
  have hcα : c ≤ α := by
    apply max_le
    · have hεnn : (0 : ℝ) ≤ C₀ / T := le_of_lt hε
      have h1 : min ((2 : ℝ) ^ (k + 2)) (2 * X) ≤ 2 * X := min_le_right _ _
      have h2 : (C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * X) ≤ (C₀ / T) * (2 * X) :=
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
  -- ## apply the window lemma
  have hb := window_sum_le (α := α) (X := X) (K := (2 : ℝ) ^ k) (c := c) (ε := C₀ / T)
    (U := U) hα hK (dyadWin α X k) (dyadWin α X k)
    (fun p hp => dyadWin_box hp) (fun p hp => dyadWin_box hp)
    (fun p hp => le_of_lt (lt_of_lt_of_le (dyadWin_nu_lt_pow hp) hpowU))
    (fun p hp => le_of_lt (lt_of_lt_of_le (dyadWin_nu_lt_pow hp) hpowU))
    (fun p hp => by have := dyadWin_nu_ge hα hp; linarith)
    (fun p hp => by have := dyadWin_nu_ge hα hp; linarith)
    hdist
  have h7' := h7 U c hU₀U hclog hcα
  have hnn : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by positivity
  have hlhs : (∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadWin α X k).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p')
      = ∑ p ∈ dyadWin α X k, ∑ p' ∈ dyadWin α X k,
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T)
          then ampW α X p * ampW α X p' else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    exact Finset.sum_filter
      (fun p' => (p' ≠ p ∧ nu α p' ≠ nu α p ∧
        |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T))
      (fun p' => ampW α X p * ampW α X p')
  calc (∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadWin α X k).filter (nearC α C₀ T p),
        ampW α X p * ampW α X p')
      = _ := hlhs
    _ ≤ (2 / (2 : ℝ) ^ k) * (lem7Count α U c : ℝ) := hb
    _ ≤ (2 / (2 : ℝ) ^ k) * (C * c * U * (Real.log U) ^ 2) :=
        mul_le_mul_of_nonneg_left h7' hnn



/-- `window_budget` in exactly the shape of hypothesis `h3` of
`nearCollisionSum_of_pieces` (`T5`), so the assembly can consume it unchanged.
The only difference is `hα1 : α ≤ 1`, which `T5` derives from its `α < 1`. -/
theorem window_budget_h3 {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∀ {X T C₀ U₀ C : ℝ}, 0 < X → X ≤ cutN T → 3 ≤ T → 1 ≤ C₀ →
      6 * C₀ * delta T ≤ α → 0 < C → 3 ≤ U₀ →
      (Real.log U₀) ^ (-(10 : ℝ)) ≤ α →
      (∀ (U c : ℝ), U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
        (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2) →
      ∀ k : ℕ,
        ∑ p ∈ dyadWin α X k, ∑ p' ∈ (dyadWin α X k).filter (nearC α C₀ T p),
            ampW α X p * ampW α X p'
          ≤ (2 / (2 : ℝ) ^ k) *
              (C * (max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * X))
                  ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))))
                * (max U₀ ((2 : ℝ) ^ (k + 2))) * (Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ 2) :=
  fun hX hXc hT hC₀ h6 hC hU₀ hU₀α h7 k =>
    window_budget hα hα1 hX hXc hT hC₀ h6 hC hU₀ hU₀α h7 k

end D4

#print axioms D4.window_budget
#print axioms D4.window_budget_h3
