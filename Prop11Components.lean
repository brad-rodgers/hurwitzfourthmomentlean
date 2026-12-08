import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 11 — machine-checked components

Target: `D4.Prop11 α : ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, |(1/T) * IC α T| ≤ ε * (log T)^2`.

This file machine-checks the four pieces of that
argument that are independent of the analytic inputs:

* §1 the exact integral of a character `t ↦ e^{-itλ}` over `[T,2T]` and its two norm bounds
  (`2/|λ|` on the one hand, `2T` on the other) — these are what turn `IC` into a double sum;
* §2 the reindexing of `DP` by the values of the product `ν = (n₁+α)(n₂+α)`, which is the entry
  point of every route (Beurling–Selberg, layer cake, or the smooth-window route);
* §3 the fibre bound `r(ν) ≤ 2` for irrational `α`, in the form actually used in the counting;
* §4 a machine-checked warning: `r(ν) ≤ 2` fails for rational `α` (`α = 1/2`, `ν = 45/4` has
  three distinct representations, hence fibre cardinality `≥ 3 > 2`), even though `Prop11` as
  stated quantifies over all `α ∈ (0,1)`; and the products are `α`-dense, so they are not the
  integers that a naive lattice count would assume.
-/

namespace D4

/-! ## 1. The character integral `∫_T^{2T} e^{-itλ} dt` -/

lemma integral_cexp {c : ℂ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Complex.exp (c * (t:ℂ)) = (Complex.exp (c*(b:ℂ)) - Complex.exp (c*(a:ℂ)))/c := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (c*(s:ℂ))/c)
      (Complex.exp (c*(t:ℂ))) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ => ((s:ℂ))) (1:ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => c * (s:ℂ)) (c * 1) t := h0.const_mul c
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (c*(s:ℂ))) (Complex.exp (c*(t:ℂ)) * (c*1)) t :=
      h1.cexp
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (c*(s:ℂ))/c)
      ((Complex.exp (c*(t:ℂ)) * (c*1))/c) t := h2.div_const c
    have h4 := h3
    simp only [mul_one] at h4
    rw [mul_div_cancel_right₀ _ hc] at h4
    exact h4
  have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t:ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable _ _)]
  rw [div_sub_div_same]

lemma integral_cexp_I (lam T : ℝ) (hlam : lam ≠ 0) :
    ∫ t in T..(2*T), Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ))
      = (Complex.exp (Complex.I * (lam:ℂ) * ((2*T:ℝ):ℂ))
          - Complex.exp (Complex.I * (lam:ℂ) * ((T:ℝ):ℂ))) / (Complex.I * (lam:ℂ)) := by
  have hc : Complex.I * (lam:ℂ) ≠ 0 := by
    intro h
    have h1 : (lam:ℂ) = 0 := by
      have h2 : (lam:ℂ) * Complex.I = 0 := by rw [mul_comm]; exact h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 Complex.I_ne_zero
    exact hlam (Complex.ofReal_eq_zero.mp h1)
  have := integral_cexp hc T (2*T)
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

lemma norm_cexp_ofReal_mul_I (x : ℝ) : ‖Complex.exp ((x:ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- **Kernel bound, decay form.** `|∫_T^{2T} e^{-itλ}dt| ≤ 2/|λ|` for `λ ≠ 0`. -/
lemma integral_cexp_I_norm_le {lam T : ℝ} (hlam : lam ≠ 0) :
    ‖∫ t in T..(2*T), Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ))‖ ≤ 2 / |lam| := by
  rw [integral_cexp_I lam T hlam]
  have h1 : Complex.I * (lam:ℂ) * ((2*T:ℝ):ℂ) = ((lam*2*T:ℝ):ℂ) * Complex.I := by
    push_cast; ring
  have h2 : Complex.I * (lam:ℂ) * ((T:ℝ):ℂ) = ((lam*T:ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  have hnum : ‖Complex.exp (((lam*2*T:ℝ)) * Complex.I)
      - Complex.exp (((lam*T:ℝ)) * Complex.I)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_cexp_ofReal_mul_I, norm_cexp_ofReal_mul_I]
    norm_num
  have hden : ‖Complex.I * (lam:ℂ)‖ = |lam| := by simp
  rw [norm_div, hden]
  gcongr

/-- **Kernel bound, trivial form.** `|∫_T^{2T} e^{-itλ}dt| ≤ 2T` for `T ≥ 0`. -/
lemma integral_cexp_I_norm_le' {lam T : ℝ} (hT : 0 ≤ T) :
    ‖∫ t in T..(2*T), Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ))‖ ≤ 2 * T := by
  have h : ∀ t : ℝ, ‖Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ))‖ = 1 := by
    intro t
    have h1 : Complex.I * (lam:ℂ) * (t:ℂ) = ((lam*t:ℝ):ℂ) * Complex.I := by push_cast; ring
    rw [h1]; exact norm_cexp_ofReal_mul_I _
  calc ‖∫ t in T..(2*T), Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ))‖
      ≤ ∫ t in T..(2*T), ‖Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ = ∫ t in T..(2*T), (1:ℝ) := by simp only [h]
    _ = 2 * T - T := by simp
    _ ≤ 2 * T := by linarith

/-! ## 2. `DP` grouped by the product `ν = (n₁+α)(n₂+α)` -/

/-- Fibrewise summation over the image of a map. -/
lemma sum_fiberwise_image (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) (f : ℕ × ℕ → ℂ) :
    ∑ ν ∈ s.image g, ∑ p ∈ s.filter (fun p => g p = ν), f p = ∑ p ∈ s, f p := by
  have h : (s.image g).biUnion (fun ν => s.filter (fun p => g p = ν)) = s := by
    ext p
    constructor
    · intro hp
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hp
      exact hp.choose_spec.2.1
    · intro hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨g p, ⟨p, hp, rfl⟩, hp, rfl⟩
  rw [← Finset.sum_biUnion]
  · rw [h]
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr ?_
    intro z hz1 hz2
    simp only [Finset.mem_filter] at hz1 hz2
    exact hxy (hz1.2.symm.trans hz2.2)

/-- **`DP` in product form.** Writing `r(ν)` for the number of pairs `(n₁,n₂)` in the box with
`(n₁+α)(n₂+α) = ν`, `DP α X t = ∑_ν r(ν) ν^{-(1/2+it)} Φ(ν/X)`. -/
lemma DP_eq_fiberSum (α X t : ℝ) :
    DP α X t = ∑ ν ∈ (pairBox α X).image (nu α),
      (((pairBox α X).filter (fun p => nu α p = ν)).card : ℂ) *
        (((ν : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (ν / X) : ℂ)) := by
  have h1 : DP α X t = ∑ p ∈ pairBox α X,
      (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / X) : ℂ)) := by
    unfold DP pairBox
    rw [Finset.sum_product]
    rfl
  rw [h1, ← sum_fiberwise_image (s := pairBox α X) (g := nu α)
    (f := fun p => ((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / X) : ℂ))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
    nsmul_eq_mul]

/-! ## 3. The fibre bound for irrational `α` -/

/-- **`r(ν) ≤ 2`** for irrational `α`, in the form used by the counting: a fibre has at most two
elements (the pair and its swap). -/
lemma fibre_card_le_two {α : ℝ} (hirr : Irrational α) {X : ℝ} (p : ℕ × ℕ)
    (hp : p ∈ pairBox α X) :
    ({p' ∈ pairBox α X | nu α p' = nu α p}).card ≤ 2 := by
  rw [fiber_nu hirr hp]
  split_ifs with h
  · simp
  · rw [Finset.card_insert_of_notMem]
    · simp
    · simp only [Finset.mem_singleton]
      intro heq
      exact h (congrArg Prod.fst heq)

/-! ## 4. Why `Irrational α` cannot be dropped, and why products are not integers -/

/-- **`r(ν) ≤ 2` fails for rational `α`.** At `α = 1/2` the products are `(2n₁+1)(2n₂+1)/4`, so
`r(ν)` is a divisor function: `(0,22)`, `(1,7)`, `(2,4)` all have `ν = 45/4`, giving a fibre of
cardinality `≥ 3`. -/
theorem fibre_card_gt_two :
    ∃ (X : ℝ) (p : ℕ × ℕ), 3 ≤ ({p' ∈ pairBox (1/2) X | nu (1/2) p' = nu (1/2) p}).card := by
  refine ⟨45/4, (0,22), ?_⟩
  have h3 : ({(0,22),(1,7),(2,4)} : Finset (ℕ × ℕ)) ⊆
      {p' ∈ pairBox (1/2) (45/4) | nu (1/2) p' = nu (1/2) (0,22)} := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, pairBox,
      Finset.mem_product, Finset.mem_range] at hp ⊢
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [nu, nstar]⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [nu, nstar]⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [nu, nstar]⟩
  have hcard : ({(0,22),(1,7),(2,4)} : Finset (ℕ × ℕ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp
  calc 3 = ({(0,22),(1,7),(2,4)} : Finset (ℕ × ℕ)).card := hcard.symm
    _ ≤ _ := Finset.card_le_card h3

/-- **Products are `α`-dense, not integer-spaced.** Along the row `n₂ = 0` consecutive products
differ by exactly `α`; so a window of relative width `2γ` around `ν` contains `≈ 2γν/α` products
from that row alone. Any proof that counts products as integers is wrong. -/
lemma nu_row_succ (α : ℝ) (n : ℕ) : nu α (0, n+1) - nu α (0, n) = α := by
  simp only [nu, nstar]
  push_cast
  ring

end D4
