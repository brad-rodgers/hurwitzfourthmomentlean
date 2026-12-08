import AfeLine

/-!
# AFE, piece P10 (part 2): assembly of Theorem 5

Let `s = 1/2 + it`, `c = −1/2 − ε'` with `ε' = min(ε/2, 1/4)`,
and `NM = (t/2π)²` with `N, M ≥ h`.  Then

`ζ(s)² − DP − χ(s)² DualDP = −[I₁ − I_c − ζ(s)²] − (1/2π) ∫ (Fint − Dint)(c+iτ) dτ`,

where `I_σ = (1/2π)∫ Fint(σ+iτ) dτ`.  This uses P4 (`DP = I₁`) and `chi_sq_DualDP_eq`.

* The bracket is at most `C (N + N^c + t⁴)/t⁵` (P9, `contour_shift`).
* The last integral is at most `K C₈ (N^c + M^{−c})/(2t)` (`line_error_bound`).

`final_arith` turns both into `C N^{−1/2} t^ε`.
-/

open Complex HurwitzZeta Real MeasureTheory Filter

noncomputable section

namespace D4.AFE

lemma Kline_nonneg (c Cζ : ℝ) : 0 ≤ Kline c Cζ := by
  unfold Kline
  have := Kmid_nonneg c
  positivity

lemma norm_one_div_two_pi : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
  rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **The error on the line `Re w = c`.** -/
lemma line_error_bound {α₀ Cζ : ℝ} (hζ : ZetaBd α₀ Cζ) (hCζ : 0 ≤ Cζ) {α : ℝ}
    (h1 : α₀ ≤ α) (h2 : α ≤ 1) {t : ℝ} (ht : 2 ≤ t) {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hNM : N * M = (t / (2 * π)) ^ 2) {c : ℝ} (hc1 : -3 / 4 ≤ c) (hc : c < -1 / 2) {C₈ : ℝ}
    (hC₈ : ∀ τ : ℝ, ‖MPhi (c + τ * I)‖ * (1 + τ ^ 2) ^ 8 ≤ C₈) :
    ‖1 / (2 * π) * ∫ τ : ℝ, (Fint α t N (c + τ * I) - Dint α t M (c + τ * I))‖
      ≤ Kline c Cζ * C₈ * (N ^ c + M ^ (-c)) / (2 * t) := by
  have ht0 : 0 < t := by linarith
  set B : ℝ := Kline c Cζ * (N ^ c + M ^ (-c)) * C₈ / t with hB
  have hK0 : 0 ≤ Kline c Cζ * (N ^ c + M ^ (-c)) := by
    have := Kline_nonneg c Cζ
    have := Real.rpow_nonneg hN.le c
    have := Real.rpow_nonneg hM.le (-c)
    positivity
  have hpt : ∀ τ : ℝ, ‖Fint α t N (c + τ * I) - Dint α t M (c + τ * I)‖ ≤ B * (1 + τ ^ 2)⁻¹ := by
    intro τ
    have hb := norm_Fint_sub_Dint hζ hCζ h1 h2 ht hN hM hNM hc1 hc τ
    have hu : 0 < 1 + τ ^ 2 := by positivity
    have hX : (1 + τ ^ 2) ^ 7 * ‖MPhi (c + τ * I)‖ ≤ C₈ * (1 + τ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hu]
      calc (1 + τ ^ 2) ^ 7 * ‖MPhi (c + τ * I)‖ * (1 + τ ^ 2)
          = ‖MPhi (c + τ * I)‖ * (1 + τ ^ 2) ^ 8 := by ring
        _ ≤ C₈ := hC₈ τ
    calc ‖Fint α t N (c + τ * I) - Dint α t M (c + τ * I)‖
        ≤ Kline c Cζ * (N ^ c + M ^ (-c)) * ((1 + τ ^ 2) ^ 7 * ‖MPhi (c + τ * I)‖) / t := hb
      _ ≤ Kline c Cζ * (N ^ c + M ^ (-c)) * (C₈ * (1 + τ ^ 2)⁻¹) / t := by
          gcongr
      _ = B * (1 + τ ^ 2)⁻¹ := by rw [hB]; ring
  have hint := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul B)
    (Eventually.of_forall hpt)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hint
  rw [norm_mul, norm_one_div_two_pi]
  calc 1 / (2 * π) * ‖∫ τ : ℝ, (Fint α t N (c + τ * I) - Dint α t M (c + τ * I))‖
      ≤ 1 / (2 * π) * (B * π) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = Kline c Cζ * C₈ * (N ^ c + M ^ (-c)) / (2 * t) := by
        rw [hB]; field_simp

/-- The final real-number estimate.  Here `q = √N`, `p = h^{−1/2}`, `g = h^{−ε'}` and
`T = t^ε`. -/
lemma final_arith {t N q p g T a bM Cs KC : ℝ} (ht : 2 ≤ t) (hq : 0 < q) (hN : N = q ^ 2)
    (hqp : q ≤ t * p) (hp : 0 ≤ p) (hg : 0 ≤ g) (hT : 1 ≤ T) (ha0 : 0 ≤ a) (ha : a ≤ g / q)
    (hb : bM ≤ t * g * T / q) (hCs : 0 ≤ Cs) (hKC : 0 ≤ KC) :
    Cs * (N + a + t ^ 4) / t ^ 5 + KC * (a + bM) / (2 * t)
      ≤ (Cs * (p ^ 3 + g + p) + KC * g) * (1 / q) * T := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht5 : 1 ≤ t ^ 5 := one_le_pow₀ ht1
  have ht5' : 0 < t ^ 5 := by positivity
  -- the three pieces of the first term
  have hN5 : N / t ^ 5 ≤ p ^ 3 / q := by
    rw [div_le_div_iff₀ ht5' hq, hN]
    have h3 : q ^ 3 ≤ (t * p) ^ 3 := pow_le_pow_left₀ hq.le hqp 3
    have : t ^ 3 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    have hp3 : 0 ≤ p ^ 3 := by positivity
    calc q ^ 2 * q = q ^ 3 := by ring
      _ ≤ (t * p) ^ 3 := h3
      _ = p ^ 3 * t ^ 3 := by ring
      _ ≤ p ^ 3 * t ^ 5 := mul_le_mul_of_nonneg_left this hp3
  have ha5 : a / t ^ 5 ≤ g / q := (div_le_self ha0 ht5).trans ha
  have h45 : t ^ 4 / t ^ 5 ≤ p / q := by
    rw [div_le_div_iff₀ ht5' hq]
    calc t ^ 4 * q ≤ t ^ 4 * (t * p) := mul_le_mul_of_nonneg_left hqp (by positivity)
      _ = p * t ^ 5 := by ring
  have hfirst : Cs * (N + a + t ^ 4) / t ^ 5 ≤ Cs * (p ^ 3 + g + p) * (1 / q) := by
    have e1 : Cs * (N + a + t ^ 4) / t ^ 5 = Cs * (N / t ^ 5 + a / t ^ 5 + t ^ 4 / t ^ 5) := by
      field_simp
    have e2 : Cs * (p ^ 3 + g + p) * (1 / q) = Cs * (p ^ 3 / q + g / q + p / q) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) hCs
  -- the second term
  have hat : a / t ≤ g / q := (div_le_self ha0 ht1).trans ha
  have hbt : bM / t ≤ g * T / q := by
    rw [div_le_iff₀ ht0]
    calc bM ≤ t * g * T / q := hb
      _ = g * T / q * t := by ring
  have hgq : g / q ≤ g * T / q := by
    apply div_le_div_of_nonneg_right _ hq.le
    nlinarith
  have hsecond : KC * (a + bM) / (2 * t) ≤ KC * g * (1 / q) * T := by
    have e1 : KC * (a + bM) / (2 * t) = KC * ((a / t + bM / t) / 2) := by field_simp
    have e2 : KC * g * (1 / q) * T = KC * (g * T / q) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) hKC
  have hfirst' : Cs * (p ^ 3 + g + p) * (1 / q) ≤ Cs * (p ^ 3 + g + p) * (1 / q) * T := by
    have : 0 ≤ Cs * (p ^ 3 + g + p) * (1 / q) := by positivity
    nlinarith
  calc Cs * (N + a + t ^ 4) / t ^ 5 + KC * (a + bM) / (2 * t)
      ≤ Cs * (p ^ 3 + g + p) * (1 / q) * T + KC * g * (1 / q) * T := by linarith
    _ = (Cs * (p ^ 3 + g + p) + KC * g) * (1 / q) * T := by ring

/-- **Theorem 5**, the approximate functional equation for `ζ(s,α)²`. -/
theorem afe_proof : Theorem5 := by
  intro α₀ hα₀ _hα₀1 ε hε h hh _hh2
  set ε' : ℝ := min (ε / 2) (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'2 : 2 * ε' ≤ ε := by have := min_le_left (ε / 2) (1 / 4); linarith
  set c : ℝ := -1 / 2 - ε' with hcdef
  have hc1 : -3 / 4 ≤ c := by rw [hcdef]; linarith
  have hc2 : c ≤ -1 / 2 := by rw [hcdef]; linarith
  have hc : c < -1 / 2 := by rw [hcdef]; linarith
  have hc0 : c ≠ 0 := by intro h0; linarith
  obtain ⟨Cs, hCs, hshift⟩ := contour_shift hα₀ hc1 hc2
  obtain ⟨Cζ, hCζ, hζ⟩ := exists_zetaBd hα₀
  obtain ⟨C₈, hC₈0, hC₈⟩ := MPhi_vertical_bound hc0 8
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  set p : ℝ := 1 / Real.sqrt h with hp
  set g : ℝ := h ^ (-ε') with hg
  set KC : ℝ := Kline c Cζ * C₈ with hKC
  have hp0 : 0 < p := by positivity
  have hg0 : 0 < g := Real.rpow_pos_of_pos hh _
  have hKC0 : 0 ≤ KC := mul_nonneg (Kline_nonneg c Cζ) hC₈0
  refine ⟨Cs * (p ^ 3 + g + p) + KC * g,
    add_pos_of_pos_of_nonneg (mul_pos hCs (by positivity)) (mul_nonneg hKC0 hg0.le), ?_⟩
  intro α h1 h2 t ht N M hN hM hNM
  have ht0 : 0 < t := by linarith
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  have hα0 : 0 < α := by linarith
  -- the decomposition
  have hDP : DP α N t = 1 / (2 * π) * ∫ τ : ℝ, Fint α t N ((1 : ℝ) + τ * I) :=
    DP_eq_vertical hα0 h2 hN0 t (σ := 1) (by norm_num)
  have hDual := chi_sq_DualDP_eq α hM0 t hc
  have hiF := integrable_Fint_line hζ hCζ.le h1 h2 ht0.le hN0 hc1 (by linarith)
    (Or.inl (by linarith))
  have hiD := integrable_Dint_line α t hM0 hc
  have hsplit := integral_sub hiF hiD
  set S : ℂ := 1 / (2 * π) * (∫ τ : ℝ, Fint α t N ((1 : ℝ) + τ * I))
      - 1 / (2 * π) * (∫ τ : ℝ, Fint α t N (c + τ * I)) - hurwitzZeta α (1 / 2 + t * I) ^ 2
    with hS
  set E : ℂ := 1 / (2 * π) * ∫ τ : ℝ, (Fint α t N (c + τ * I) - Dint α t M (c + τ * I))
    with hE
  have key : hurwitzZeta α (1 / 2 + t * I) ^ 2 - DP α N t
      - chi (1 / 2 + t * I) ^ 2 * DualDP α M t = -S - E := by
    rw [hDP, hDual, hS, hE, hsplit]; ring
  have hSb : ‖S‖ ≤ Cs * (N + N ^ c + t ^ 4) / t ^ 5 := hshift α h1 h2 t ht N hN0
  have hEb : ‖E‖ ≤ KC * (N ^ c + M ^ (-c)) / (2 * t) :=
    line_error_bound hζ hCζ.le h1 h2 ht hN0 hM0 hNM hc1 hc hC₈
  -- the real-number estimates
  set q := Real.sqrt N with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hN0
  have hNq : N = q ^ 2 := (Real.sq_sqrt hN0.le).symm
  have hy : (t / (2 * π)) ^ 2 ≤ t ^ 2 := by
    have : t / (2 * π) ≤ t := div_le_self ht0.le (by nlinarith [Real.pi_gt_three])
    exact pow_le_pow_left₀ (by positivity) this 2
  have hNh : N * h ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hM hN0.le
    linarith
  have hMh : M * h ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hN hM0.le
    linarith
  have hqp : q ≤ t * p := by
    rw [hp, hq, mul_one_div, le_div_iff₀ hsh, ← Real.sqrt_mul hN0.le]
    calc Real.sqrt (N * h) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hNh
      _ = t := Real.sqrt_sq ht0.le
  have hT : 1 ≤ t ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hNneg : N ^ (-(1 / 2 : ℝ)) = 1 / q := by
    rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow, one_div]
  have ha : N ^ c ≤ g / q := by
    have e : N ^ c = N ^ (-ε') * N ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hN0]; congr 1; rw [hcdef]; ring
    rw [e, hNneg]
    have : N ^ (-ε') ≤ g := Real.rpow_le_rpow_of_nonpos hh hN (by linarith)
    calc N ^ (-ε') * (1 / q) ≤ g * (1 / q) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = g / q := by ring
  have hb : M ^ (-c) ≤ t * g * t ^ ε / q := by
    have e : M ^ (-c) = Real.sqrt M * M ^ ε' := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM0]; congr 1; rw [hcdef]; ring
    have hsM : Real.sqrt M ≤ t / q := by
      rw [le_div_iff₀ hq0, hq, ← Real.sqrt_mul hM0.le]
      calc Real.sqrt (M * N) = Real.sqrt ((t / (2 * π)) ^ 2) := by rw [mul_comm, hNM]
        _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hy
        _ = t := Real.sqrt_sq ht0.le
    have hMe : M ^ ε' ≤ t ^ ε * g := by
      have hM' : M ≤ t ^ 2 * h⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hh]; exact hMh
      calc M ^ ε' ≤ (t ^ 2 * h⁻¹) ^ ε' := Real.rpow_le_rpow hM0.le hM' hε'0.le
        _ = t ^ (2 * ε') * g := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hh.le, hg,
              Real.rpow_neg hh.le, Real.rpow_mul ht0.le]
            norm_num
        _ ≤ t ^ ε * g := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hε'2) hg0.le
    rw [e]
    calc Real.sqrt M * M ^ ε' ≤ (t / q) * (t ^ ε * g) :=
          mul_le_mul hsM hMe (by positivity) (by positivity)
      _ = t * g * t ^ ε / q := by ring
  have hfin := final_arith ht hq0 hNq hqp hp0.le hg0.le hT (Real.rpow_nonneg hN0.le c) ha hb
    hCs.le hKC0
  rw [key, hNneg]
  calc ‖-S - E‖ = ‖S + E‖ := by rw [show -S - E = -(S + E) by ring, norm_neg]
    _ ≤ ‖S‖ + ‖E‖ := norm_add_le _ _
    _ ≤ Cs * (N + N ^ c + t ^ 4) / t ^ 5 + KC * (N ^ c + M ^ (-c)) / (2 * t) :=
        add_le_add hSb hEb
    _ ≤ _ := hfin

end D4.AFE

#print axioms D4.AFE.line_error_bound
#print axioms D4.AFE.final_arith
#print axioms D4.AFE.afe_proof
