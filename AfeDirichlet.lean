import AfeMellinInv

/-!
# AFE, piece P3: `ζ(z,α)²` and `P(z,−α)²` as double Dirichlet series

For `Re z > 1`:

* `hasSum_hurwitzZeta_sq`: `ζ(z,α)² = ∑_{n₁,n₂ ≥ 0} (n₁⋆n₂⋆)^{−z}` for `α ∈ (0,1]`, where `n⋆ = n + α`;
* `hasSum_expZeta_neg_sq`: `P(z,−α)² = ∑_{j₁,j₂ ≥ 0} e(−α(j₁+j₂)) (j₁j₂)^{−z}`, where
  `P(z,a) = expZeta a z`.  The terms with `j₁ = 0` or `j₂ = 0` vanish, since `0^{−z} = 0`.

Both are absolutely convergent; the norm-summability lemmas are exported for P4/P5.
-/

open Complex HurwitzZeta Real

noncomputable section

namespace D4.AFE

/-! ## Hurwitz zeta -/

lemma norm_one_div_cpow_nat_add {α : ℝ} (hα : 0 < α) (n : ℕ) (z : ℂ) :
    ‖1 / ((n : ℂ) + α) ^ z‖ = 1 / |(n : ℝ) + α| ^ z.re := by
  have hpos : 0 < (n : ℝ) + α := by positivity
  rw [norm_div, norm_one, show ((n : ℂ) + α) = (((n : ℝ) + α : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos, abs_of_pos hpos]

lemma summable_norm_hurwitz_terms {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 1 < z.re) :
    Summable fun n : ℕ => ‖1 / ((n : ℂ) + α) ^ z‖ := by
  simp_rw [norm_one_div_cpow_nat_add hα]
  exact (Real.summable_one_div_nat_add_rpow α z.re).2 hz

/-- **`ζ(z,α)²` as a double Dirichlet series** (`Re z > 1`, `α ∈ (0,1]`). -/
theorem hasSum_hurwitzZeta_sq {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun p : ℕ × ℕ => ((nstar α p.1 * nstar α p.2 : ℝ) : ℂ) ^ (-z))
      (hurwitzZeta α z ^ 2) := by
  have h := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα.le, hα1⟩ hz
  have hs := summable_norm_hurwitz_terms hα hz
  have hp : Summable (fun x : ℕ × ℕ => (1 / ((x.1 : ℂ) + α) ^ z) * (1 / ((x.2 : ℂ) + α) ^ z)) :=
    (hs.mul_norm hs).of_norm
  have hm := h.mul h hp
  have key : (fun p : ℕ × ℕ => ((nstar α p.1 * nstar α p.2 : ℝ) : ℂ) ^ (-z))
      = fun p : ℕ × ℕ => 1 / ((p.1 : ℂ) + α) ^ z * (1 / ((p.2 : ℂ) + α) ^ z) := by
    funext p
    have h1 : (0 : ℝ) ≤ nstar α p.1 := (nstar_pos hα _).le
    have h2 : (0 : ℝ) ≤ nstar α p.2 := (nstar_pos hα _).le
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1 h2, Complex.cpow_neg,
      Complex.cpow_neg, one_div, one_div]
    simp only [nstar, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [key, sq]
  exact hm

/-! ## The exponential zeta function at `−α` -/

lemma norm_expZeta_term (a : ℝ) (n : ℕ) {z : ℂ} (hz : z.re ≠ 0) :
    ‖cexp (2 * π * I * a * n) / (n : ℂ) ^ z‖ = 1 / (n : ℝ) ^ z.re := by
  have he : ‖cexp (2 * π * I * a * n)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_div, he, norm_natCast_cpow_of_re_ne_zero n hz]

lemma summable_norm_expZeta_terms (a : ℝ) {z : ℂ} (hz : 1 < z.re) :
    Summable fun n : ℕ => ‖cexp (2 * π * I * a * n) / (n : ℂ) ^ z‖ := by
  have hz0 : z.re ≠ 0 := by linarith
  simp_rw [norm_expZeta_term a _ hz0]
  exact Real.summable_one_div_nat_rpow.2 hz

/-- **`P(z,−α)²` as a double Dirichlet series** (`Re z > 1`). -/
theorem hasSum_expZeta_neg_sq (α : ℝ) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun p : ℕ × ℕ =>
        eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ)))) * ((((p.1 : ℝ) * (p.2 : ℝ)) : ℝ) : ℂ) ^ (-z))
      (expZeta (-α : ℝ) z ^ 2) := by
  have h := hasSum_expZeta_of_one_lt_re (-α) hz
  have hs := summable_norm_expZeta_terms (-α) hz
  have hp : Summable (fun x : ℕ × ℕ => cexp (2 * π * I * ((-α : ℝ) : ℂ) * x.1) / (x.1 : ℂ) ^ z
      * (cexp (2 * π * I * ((-α : ℝ) : ℂ) * x.2) / (x.2 : ℂ) ^ z)) :=
    (hs.mul_norm hs).of_norm
  have hm := h.mul h hp
  have key : (fun p : ℕ × ℕ =>
        eFun (-(α * ((p.1 : ℝ) + (p.2 : ℝ)))) * ((((p.1 : ℝ) * (p.2 : ℝ)) : ℝ) : ℂ) ^ (-z))
      = fun p : ℕ × ℕ => cexp (2 * π * I * ((-α : ℝ) : ℂ) * p.1) / (p.1 : ℂ) ^ z
          * (cexp (2 * π * I * ((-α : ℝ) : ℂ) * p.2) / (p.2 : ℂ) ^ z) := by
    funext p
    have h1 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1 h2, Complex.cpow_neg,
      Complex.cpow_neg]
    unfold eFun
    simp only [Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_add]
    have hexp : cexp (2 * π * I * -(α * ((p.1 : ℂ) + (p.2 : ℂ))))
        = cexp (2 * π * I * -α * p.1) * cexp (2 * π * I * -α * p.2) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [key, sq]
  exact hm

end D4.AFE

#print axioms D4.AFE.hasSum_hurwitzZeta_sq
#print axioms D4.AFE.hasSum_expZeta_neg_sq
