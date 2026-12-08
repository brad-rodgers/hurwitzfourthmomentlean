import Mathlib

noncomputable section

open MeasureTheory intervalIntegral
open scoped Real

namespace HilbertIneq

/-! ## Exponential monomials on the circle -/

/-- `E k θ = exp (I k θ)`. -/
def E (k : ℤ) (θ : ℝ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * θ)

@[simp] lemma E_zero (θ : ℝ) : E 0 θ = 1 := by simp [E]

lemma E_eq (k : ℤ) (θ : ℝ) :
    E k θ = (Real.cos ((k : ℝ) * θ) : ℂ) + (Real.sin ((k : ℝ) * θ) : ℂ) * Complex.I := by
  rw [E, show Complex.I * (k : ℂ) * θ = (((k : ℝ) * θ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I]
  norm_cast

lemma E_add (k l : ℤ) (θ : ℝ) : E k θ * E l θ = E (k + l) θ := by
  rw [E, E, E, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_E (k : ℤ) (θ : ℝ) : ‖E k θ‖ = 1 := by
  rw [E, Complex.norm_exp]
  have h : (Complex.I * (k : ℂ) * θ).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  rw [h, Real.exp_zero]

lemma star_E (k : ℤ) (θ : ℝ) : star (E k θ) = E (-k) θ := by
  have hinv : E (-k) θ = (E k θ)⁻¹ := by
    rw [E, E, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hinv]
  exact (Complex.inv_eq_conj (norm_E k θ)).symm

lemma continuous_E (k : ℤ) : Continuous fun θ : ℝ => E k θ := by unfold E; fun_prop

lemma exp_two_pi_int_mul_I (k : ℤ) :
    Complex.exp (((k : ℝ) * (2 * Real.pi)) * Complex.I) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

/-- **Orthogonality**: `∫₀^{2π} e^{ikθ} dθ = 2π δ_{k0}`. -/
lemma integral_E (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), E k θ) = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [if_neg hk]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi)
      (c := Complex.I * (k : ℂ)) hc
    have hfun : (fun θ : ℝ => E k θ) = fun θ : ℝ => Complex.exp ((Complex.I * (k : ℂ)) * θ) := rfl
    rw [hfun, hint]
    have h2 : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have h : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
          = ((k : ℝ) * (2 * Real.pi)) * Complex.I := by push_cast; ring
      rw [h, exp_two_pi_int_mul_I]
    rw [h2]
    simp

/-! ## Integrating finite sums of monomials -/

lemma integral_sum_E {ι : Type*} (u : Finset ι) (C : ι → ℂ) (P : ι → ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ u, C i * E (P i) θ)
      = ((2 * Real.pi : ℝ) : ℂ) * ∑ i ∈ u, if P i = 0 then C i else 0 := by
  rw [intervalIntegral.integral_finset_sum]
  swap
  · intro i _
    exact (continuous_const.mul (continuous_E (P i))).intervalIntegrable _ _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_E]
  by_cases h : P i = 0 <;> simp [h, mul_comm]

lemma integral_dsum_E {ι κ : Type*} (u : Finset ι) (v : Finset κ)
    (C : ι → κ → ℂ) (P : ι → κ → ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ u, ∑ j ∈ v, C i j * E (P i j) θ)
      = ((2 * Real.pi : ℝ) : ℂ) * ∑ i ∈ u, ∑ j ∈ v, if P i j = 0 then C i j else 0 := by
  rw [intervalIntegral.integral_finset_sum]
  swap
  · intro i _
    have h : Continuous fun θ : ℝ => ∑ j ∈ v, C i j * E (P i j) θ :=
      continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_E (P i j))
    exact h.intervalIntegrable _ _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_E]

lemma integral_tsum_E {ι κ μ : Type*} (u : Finset ι) (v : Finset κ) (w : Finset μ)
    (C : ι → κ → μ → ℂ) (P : ι → κ → μ → ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ u, ∑ j ∈ v, ∑ l ∈ w, C i j l * E (P i j l) θ)
      = ((2 * Real.pi : ℝ) : ℂ) * ∑ i ∈ u, ∑ j ∈ v, ∑ l ∈ w,
          if P i j l = 0 then C i j l else 0 := by
  rw [intervalIntegral.integral_finset_sum]
  swap
  · intro i _
    have h : Continuous fun θ : ℝ => ∑ j ∈ v, ∑ l ∈ w, C i j l * E (P i j l) θ :=
      continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun l _ => continuous_const.mul (continuous_E (P i j l))
    exact h.intervalIntegrable _ _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_dsum_E]

/-! ## The `L²` identity `∫₀^{2π} ‖∑_{n∈u} aₙ e^{inθ}‖² dθ = 2π ∑ ‖aₙ‖²` -/

theorem integral_mul_star (u : Finset ℕ) (a : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ i ∈ u, a i * E (i : ℤ) θ) * (∑ j ∈ u, star (a j) * E (-(j : ℤ)) θ))
      = ((2 * Real.pi : ℝ) : ℂ) * ((∑ i ∈ u, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  have hpt : ∀ θ : ℝ,
      (∑ i ∈ u, a i * E (i : ℤ) θ) * (∑ j ∈ u, star (a j) * E (-(j : ℤ)) θ)
        = ∑ i ∈ u, ∑ j ∈ u, (a i * star (a j)) * E ((i : ℤ) + -(j : ℤ)) θ := by
    intro θ
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    calc (a i * E (i : ℤ) θ) * (star (a j) * E (-(j : ℤ)) θ)
        = (a i * star (a j)) * (E (i : ℤ) θ * E (-(j : ℤ)) θ) := by ring
      _ = (a i * star (a j)) * E ((i : ℤ) + -(j : ℤ)) θ := by rw [E_add]
  simp only [hpt]
  rw [integral_dsum_E]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : ∀ j : ℕ, ((i : ℤ) + -(j : ℤ) = 0) ↔ (j = i) := by
    intro j
    constructor
    · intro h; omega
    · intro h; subst h; simp
  simp only [h1]
  rw [Finset.sum_ite_eq']
  simp [hi, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem integral_normSq (u : Finset ℕ) (a : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∑ i ∈ u, a i * E (i : ℤ) θ‖ ^ 2)
      = 2 * Real.pi * ∑ i ∈ u, ‖a i‖ ^ 2 := by
  have hfun : (fun θ : ℝ => ((‖∑ i ∈ u, a i * E (i : ℤ) θ‖ ^ 2 : ℝ) : ℂ))
      = fun θ : ℝ =>
          (∑ i ∈ u, a i * E (i : ℤ) θ) * (∑ j ∈ u, star (a j) * E (-(j : ℤ)) θ) := by
    funext θ
    have h2 : (∑ j ∈ u, star (a j) * E (-(j : ℤ)) θ)
        = star (∑ i ∈ u, a i * E (i : ℤ) θ) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul, star_E]
      ring
    rw [h2, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  have key : ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖∑ i ∈ u, a i * E (i : ℤ) θ‖ ^ 2 : ℝ) : ℂ)
      = ((2 * Real.pi * ∑ i ∈ u, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, hfun, integral_mul_star]
    push_cast
    ring
  exact_mod_cast key

/-! ## The bilinear pairing with a weight kernel -/

/-- The truncated exponential kernel with weights `w`. -/
def kern (w : ℤ → ℂ) (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), w k * E k θ

/-- **Pairing identity.**  The `L²` pairing of the two exponential polynomials against the
weighted kernel `kern w M` is the weighted bilinear form with weights `w (n - m)`. -/
theorem pairing (s t : Finset ℕ) (a b : ℕ → ℂ) (w : ℤ → ℂ) (M : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ m ∈ s, a m * E (m : ℤ) θ) * (∑ n ∈ t, star (b n) * E (-(n : ℤ)) θ)
          * kern w M θ)
      = ((2 * Real.pi : ℝ) : ℂ) *
          ∑ m ∈ s, ∑ n ∈ t,
            if ((n : ℤ) - (m : ℤ)) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)
              then a m * star (b n) * w ((n : ℤ) - (m : ℤ)) else 0 := by
  have hpt : ∀ θ : ℝ,
      (∑ m ∈ s, a m * E (m : ℤ) θ) * (∑ n ∈ t, star (b n) * E (-(n : ℤ)) θ)
          * kern w M θ
        = ∑ m ∈ s, ∑ n ∈ t, ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (a m * star (b n) * w k) * E ((m : ℤ) + -(n : ℤ) + k) θ := by
    intro θ
    rw [kern]
    have h1 : (∑ m ∈ s, a m * E (m : ℤ) θ) * (∑ n ∈ t, star (b n) * E (-(n : ℤ)) θ)
        = ∑ m ∈ s, ∑ n ∈ t, (a m * E (m : ℤ) θ) * (star (b n) * E (-(n : ℤ)) θ) := by
      rw [Finset.sum_mul_sum]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    refine Finset.sum_congr rfl ?_
    intro k _
    have hE : (E (m : ℤ) θ * E (-(n : ℤ)) θ) * E k θ = E ((m : ℤ) + -(n : ℤ) + k) θ := by
      rw [E_add, E_add]
    calc (a m * E (m : ℤ) θ) * (star (b n) * E (-(n : ℤ)) θ) * (w k * E k θ)
        = (a m * star (b n) * w k) * ((E (m : ℤ) θ * E (-(n : ℤ)) θ) * E k θ) := by ring
      _ = (a m * star (b n) * w k) * E ((m : ℤ) + -(n : ℤ) + k) θ := by rw [hE]
  simp only [hpt]
  rw [integral_tsum_E]
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hc : ∀ k : ℤ, ((m : ℤ) + -(n : ℤ) + k = 0) ↔ k = ((n : ℤ) - (m : ℤ)) := by
    intro k
    constructor <;> intro h <;> omega
  simp only [hc]
  rw [Finset.sum_ite_eq']

/-! ## The target statement, in the form used by `Lemma 4` -/

/-- The signed Hilbert bilinear form over two finite sets of positive integers
(`m = n` terms are `x / 0 = 0` in Lean, so no `if` is needed). -/
def HSum (s t : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ s, ∑ n ∈ t, a m * star (b n) / ((m : ℂ) - (n : ℂ))

/-- **HILBERT's inequality** (signed Hilbert inequality for finite sequences), with an explicit
absolute constant `C`.  `C = π` is the sharp value.  This is the missing input of `D4.Lemma4`. -/
def HilbertStatement (C : ℝ) : Prop :=
  ∀ (s t : Finset ℕ) (a b : ℕ → ℂ),
    ‖HSum s t a b‖
      ≤ C * Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2)

/-- `HilbertStatement` is monotone in the constant. -/
theorem HilbertStatement.mono {C C' : ℝ} (h : C ≤ C') (H : HilbertStatement C) :
    HilbertStatement C' := by
  intro s t a b
  refine le_trans (H s t a b) ?_
  have hA : 0 ≤ ∑ m ∈ s, ‖a m‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ ∑ n ∈ t, ‖b n‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have := Real.sqrt_nonneg (∑ m ∈ s, ‖a m‖ ^ 2)
  have := Real.sqrt_nonneg (∑ n ∈ t, ‖b n‖ ^ 2)
  nlinarith [mul_nonneg ‹(0:ℝ) ≤ Real.sqrt (∑ m ∈ s, ‖a m‖ ^ 2)› ‹(0:ℝ) ≤ Real.sqrt (∑ n ∈ t, ‖b n‖ ^ 2)›]

end HilbertIneq

/-! ## Axiom audit -/

#print axioms HilbertIneq.integral_normSq
#print axioms HilbertIneq.integral_mul_star
#print axioms HilbertIneq.pairing
#print axioms HilbertIneq.HilbertStatement.mono
