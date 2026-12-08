import Mathlib

-- ===== base: near-collisions development + target statement (target renamed lemma7_stub) =====

/-
# Near-collisions of shifted divisor products: Theorem 1.1 as a single module

This is the complete development of the near-collision estimate for shifted divisor products,
assembled from the project's sixteen modules into one
self-contained file, together with a machine-checked reduction of the paper's analytic
input to Shiu's theorem.

## What is proved

* `BilinearDivisor.LinearDivisorEstimate` is the paper's **Proposition 3.1** (the linear
  Shiu-type divisor estimate), as a `Prop`.  It is *not* an axiom: it has been proved below
  from `BilinearDivisor.ShiuTau`, which is Shiu's theorem
  (P. Shiu, *A Brun-Titchmarsh theorem for multiplicative functions*,
  J. Reine Angew. Math. **313** (1980) 161-170, Theorem 1) specialised to `τ`:

  `BilinearDivisor.linearDivisorEstimate_of_shiu : ShiuTau → LinearDivisorEstimate`.

* `NearCollisions.main_theorem` is **Theorem 1.1**: for `α > 0` irrational with finite
  irrationality exponent, `mainCount α N δ ≤ C δ N (log N)²` uniformly for
  `(log N)⁻¹⁰ ≤ δ ≤ N/10` and `N` large, *assuming* `LinearDivisorEstimate`.

* `NearCollisions.main_theorem_of_shiu` is the same theorem with the single assumption
  `ShiuTau` (Shiu 1980) instead.

Everything else in this file is unconditional.

## Status of the analytic input

Proposition 3.1 is true: it is a corollary of Shiu's theorem together with Mertens'
estimate and `τ(m) ≪_ε m^ε`; the reduction is `linearDivisorEstimate_of_shiu` below.  What is *not* available is a formalization
of Shiu's theorem itself: Mathlib has no such analytic number theory (no Mertens theorems,
no sieve bounds, no smooth-number counts), and none exists elsewhere.  Hence this file is
sorry-free and axiom-free but not unconditional; making it unconditional requires
formalizing Shiu's theorem (a research-level project).

## Trust and verification

* Toolchain: `leanprover/lean4:v4.28.0` with Mathlib `v4.28.0` (the project's pin).
* Build: `lake build Lemma7` — succeeds, no errors.
* `#print axioms NearCollisions.main_theorem` and
  `#print axioms NearCollisions.main_theorem_of_shiu` both give
  `[propext, Classical.choice, Quot.sound]`: no `sorryAx`, no project axiom, no
  `implemented_by`.

## Layout

The file is the concatenation, in dependency order, of the project's modules:
`DivisorBound, Counting, Bilinear, NCDefs, NCCorrelation, NCDioph, NCLargeBlock,
NCDyadic, SummatoryEstimates, NCSmallB, NCReduction, NCFromLinear, NCOppSign, NCTheorem`,
followed by the Shiu reduction and the two top-level theorems.

The main chain is
`main_theorem ← opp_sign_bound, same_sign_bound ← sopp_bound ← dyadic_tail_bound ←
lemma_9_1_of_linear ← lemma_9_1 ← inner_bilinear ← bilinear_divisor_estimate ←
LinearDivisorEstimate ← ShiuTau`.
-/


open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option grind.warning false


/-! ## DivisorBound -/
open scoped BigOperators
open scoped Classical

namespace BilinearDivisor

/-
For a fixed `δ > 0`, there is a constant `C₀ ≥ 1` such that for every base `p ≥ 2`
and every exponent `a`, we have `a + 1 ≤ C₀ * p ^ (δ * a)`.
This is the per-prime-power bound: `(a+1)/p^{δ a}` is uniformly bounded.
-/
theorem succ_le_const_mul_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (p : ℕ), 2 ≤ p → ∀ a : ℕ,
      ((a : ℝ) + 1) ≤ C₀ * (p : ℝ) ^ (δ * a) := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ a : ℕ, (a + 1 : ℝ) ≤ C₀ * (2 : ℝ) ^ (δ * a) := by
    -- We'll use that exponential functions grow faster than linear functions.
    have h_exp_growth : Filter.Tendsto (fun a : ℕ => ((a : ℝ) + 1) / (2 : ℝ) ^ (δ * a)) Filter.atTop (nhds 0) := by
      -- We can convert this limit into a form that is easier to handle by substituting $x = a \delta \ln 2$.
      suffices h_subst : Filter.Tendsto (fun x : ℝ => (x / (δ * Real.log 2) + 1) / Real.exp x) Filter.atTop (nhds 0) by
        convert h_subst.comp ( tendsto_natCast_atTop_atTop.const_mul_atTop ( show 0 < δ * Real.log 2 by positivity ) ) using 2 ; norm_num [ Real.rpow_def_of_pos ] ; ring;
        norm_num [ mul_assoc, mul_comm, mul_left_comm, hδ.ne', Real.log_ne_zero ];
      -- We can factor out $e^{-x}$ and use the fact that $\lim_{x \to \infty} x e^{-x} = 0$.
      suffices h_factor : Filter.Tendsto (fun x : ℝ => x * Real.exp (-x) / (δ * Real.log 2) + Real.exp (-x)) Filter.atTop (nhds 0) by
        convert h_factor using 2 ; norm_num [ Real.exp_neg ] ; ring;
      simpa using Filter.Tendsto.add ( Filter.Tendsto.div_const ( Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 ) _ ) ( Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot );
    -- Since the sequence tends to 0, there exists a constant $C₀$ such that for all $a$, $(a + 1) / 2^{δa} ≤ C₀$.
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ a : ℕ, ((a : ℝ) + 1) / (2 : ℝ) ^ (δ * a) ≤ C₀ := by
      exact ⟨ _, fun a => le_csSup ( h_exp_growth.bddAbove_range ) ⟨ a, rfl ⟩ ⟩;
    exact ⟨ Max.max C₀ 1, le_max_right _ _, fun a => by rw [ ← div_le_iff₀ ( by positivity ) ] ; exact le_trans ( hC₀ a ) ( le_max_left _ _ ) ⟩;
  exact ⟨ C₀, hC₀.1, fun p hp a => le_trans ( hC₀.2 a ) ( mul_le_mul_of_nonneg_left ( Real.rpow_le_rpow ( by positivity ) ( by norm_cast ) ( by positivity ) ) ( by linarith ) ) ⟩

/-
If `p^δ ≥ 2` then the factor `a+1 ≤ p^{δ a}` (no constant needed).
This holds because `a + 1 ≤ 2^a ≤ (p^δ)^a = p^{δ a}`.
-/
theorem succ_le_rpow_of_two_le_rpow (δ : ℝ) (p : ℕ) (hp : 2 ≤ (p : ℝ) ^ δ) (a : ℕ) :
    ((a : ℝ) + 1) ≤ (p : ℝ) ^ (δ * a) := by
  rw [ Real.rpow_mul ( by positivity ), Real.rpow_natCast ];
  exact le_trans ( by norm_cast; exact Nat.recOn a ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; nlinarith [ Nat.one_le_pow n 2 zero_lt_two ] ) ( pow_le_pow_left₀ ( by positivity ) hp _ )

/-
The number of divisors grows slower than any positive power:
for every `δ > 0` there is `C > 0` with `τ(n) ≤ C n^δ` for all `n ≥ 1`.
-/
theorem card_divisors_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  -- By `succ_le_const_mul_rpow δ hδ`, obtain `C₀ ≥ 1` such that `(a+1) ≤ C₀ * p^(δ*a)` for all `p ≥ 2` and `a`.
  obtain ⟨C₀, hC₀_ge_one, hC₀⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (p : ℕ) (hp : 2 ≤ p) (a : ℕ), ((a : ℝ) + 1) ≤ C₀ * (p : ℝ) ^ (δ * a) := by
    convert BilinearDivisor.succ_le_const_mul_rpow δ hδ using 1;
  -- Set $C := C₀^N₀$ where $N₀$ is a fixed natural bounding the number of "small" primes.
  set N₀ := Nat.floor ((2 : ℝ) ^ (1 / δ)) + 1 with hN₀_def
  use C₀ ^ N₀;
  -- Fix `n ≥ 1`. If `n = 1` trivial. Otherwise let `s := n.factorization.support` (a Finset of primes dividing `n`).
  have h_divisors_card : ∀ n : ℕ, 0 < n → (Nat.divisors n).card ≤ (∏ p ∈ Nat.primeFactors n, (if (p : ℝ) ^ δ < 2 then C₀ else 1)) * (n : ℝ) ^ δ := by
    intro n hn_pos
    have h_card_divisors_eq : ((Nat.divisors n).card : ℝ) = (∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ)) := by
      convert congr_arg ( ( ↑ ) : ℕ → ℝ ) ( Nat.card_divisors hn_pos.ne' ) using 1;
      norm_cast;
    -- Applying the bound from `hC₀` to each term in the product.
    have h_prod_bound : (∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ)) ≤ (∏ p ∈ n.primeFactors, if (p:ℝ)^δ < 2 then C₀ else 1) * (∏ p ∈ n.primeFactors, (p:ℝ)^(δ * n.factorization p)) := by
      rw [ ← Finset.prod_mul_distrib ];
      refine Finset.prod_le_prod ?_ ?_ <;> norm_num;
      · exact fun _ _ _ _ => by positivity;
      · intro p pp _ _; split_ifs <;> simp_all +decide [ mul_comm ] ;
        · exact hC₀ p pp.two_le _;
        · convert succ_le_rpow_of_two_le_rpow δ p ‹_› ( n.factorization p ) using 1;
    convert h_prod_bound using 2;
    conv_lhs => rw [ ← Nat.factorization_prod_pow_eq_self hn_pos.ne' ];
    norm_num [ Finsupp.prod, Real.rpow_mul ];
    rw [ ← Real.finset_prod_rpow _ _ fun p hp => by positivity, Finset.prod_congr rfl ] ; intros ; rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( Nat.cast_nonneg _ ), mul_comm, Real.rpow_mul ( Nat.cast_nonneg _ ) ] ; norm_num;
  -- The product $\prod_{p \in s} f(p)$ is bounded by $C₀^{N₀}$ because $f(p) = C₀$ for at most $N₀$ primes and $f(p) = 1$ otherwise.
  have h_prod_bound : ∀ n : ℕ, 0 < n → (∏ p ∈ Nat.primeFactors n, (if (p : ℝ) ^ δ < 2 then C₀ else 1)) ≤ C₀ ^ N₀ := by
    intros n hn_pos
    have h_small_primes : Finset.filter (fun p : ℕ => (p : ℝ) ^ δ < 2) (Nat.primeFactors n) ⊆ Finset.Ico 2 N₀ := by
      intro p hp; simp_all +decide [ Finset.subset_iff ] ;
      exact ⟨ hp.1.1.two_le, Nat.le_floor <| by exact le_trans ( by rw [ ← Real.rpow_mul ( Nat.cast_nonneg _ ), mul_inv_cancel₀ hδ.ne', Real.rpow_one ] ) ( Real.rpow_le_rpow ( by positivity ) hp.2.le <| by positivity ) ⟩;
    simp_all +decide [ Finset.prod_ite ];
    exact pow_le_pow_right₀ hC₀_ge_one ( le_trans ( Finset.card_le_card h_small_primes ) ( by simp +arith +decide ) );
  exact ⟨ by positivity, fun n hn => le_trans ( h_divisors_card n hn ) ( mul_le_mul_of_nonneg_right ( h_prod_bound n hn ) ( by positivity ) ) ⟩

end BilinearDivisor

/-! ## Counting -/
open scoped BigOperators
open scoped Classical

namespace BilinearDivisor

/-- Number-of-divisors function on the integers: `τ(n) = #divisors(|n|)`. -/
def tau (n : ℤ) : ℕ := n.natAbs.divisors.card

/-- The "minus" divisor sum `σ⁻(n) = ∑_{d ∣ |n|} 1/d`. -/
noncomputable def sigmaMinus (n : ℤ) : ℝ := ∑ d ∈ n.natAbs.divisors, (1 : ℝ) / (d : ℝ)

/-- The bilinear form `F(a,t) = Q a t + s a + P t + D`. -/
def F (Q s P D a t : ℤ) : ℤ := Q * a * t + s * a + P * t + D

/-
`τ` is submultiplicative: `τ(mn) ≤ τ(m)·τ(n)`.
-/
theorem tau_mul_le (m n : ℤ) : tau (m * n) ≤ tau m * tau n := by
  unfold tau;
  rw [ Int.natAbs_mul, Nat.divisors_mul ];
  exact Finset.card_mul_le

/-
`τ` is monotone with respect to divisibility (away from `0`).
-/
theorem tau_dvd_le (a b : ℤ) (h : a ∣ b) (hb : b ≠ 0) : tau a ≤ tau b := by
  -- Since $a \mid b$, we have $|a| \mid |b|$. Therefore, the divisors of $|a|$ are a subset of the divisors of $|b|$.
  have h_divisors_subset : Int.natAbs a ∣ Int.natAbs b := by
    exact Int.natAbs_dvd_natAbs.mpr h;
  exact Finset.card_mono fun x hx => Nat.mem_divisors.mpr ⟨ dvd_trans ( Nat.dvd_of_mem_divisors hx ) h_divisors_subset, by aesop ⟩

/-
The polynomial divisor bound, transported to `τ` on `ℤ`:
for every `δ > 0` there is `C > 0` with `τ(n) ≤ C |n|^δ`.
-/
theorem tau_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n ≠ 0 → (tau n : ℝ) ≤ C * (|n| : ℝ) ^ δ := by
  obtain ⟨ C, hC₀, hC ⟩ := BilinearDivisor.card_divisors_le_rpow δ hδ;
  refine' ⟨ C, hC₀, fun n hn => _ ⟩;
  convert hC ( Int.natAbs n ) ( Int.natAbs_pos.mpr hn ) using 1;
  norm_num

/-
Counting integers of an interval inside one residue class:
if every two elements of `S ⊆ [lo,hi]` are congruent mod `e ≥ 1`,
then `#S ≤ #[lo,hi]/e + 1`.
-/
theorem card_filter_le_of_oneclass (lo hi e : ℤ) (he : 1 ≤ e)
    (S : Finset ℤ) (hsub : S ⊆ Finset.Icc lo hi)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, e ∣ (x - y)) :
    (S.card : ℝ) ≤ (Finset.Icc lo hi).card / (e : ℝ) + 1 := by
  by_cases hS : S.Nonempty;
  · obtain ⟨m, hm⟩ : ∃ m ∈ S, ∀ x ∈ S, m ≤ x := by
      exact ⟨ Finset.min' S hS, Finset.min'_mem _ _, fun x hx => Finset.min'_le _ _ hx ⟩;
    -- Define `f : ℤ → ℤ`, `f x := (x - m) / e`.
    set f : ℤ → ℤ := fun x => (x - m) / e
    have hf_inj : Set.InjOn f S := by
      intro x hx y hy; have := hcong x hx y hy; have := hcong y hy x hx; simp_all +decide [ dvd_sub_comm ] ;
      exact fun h => by nlinarith [ Int.ediv_mul_cancel ( hcong x hx m hm.1 ), Int.ediv_mul_cancel ( hcong y hy m hm.1 ) ] ;
    have hf_image : S.image f ⊆ Finset.Icc 0 ((hi - lo) / e) := by
      exact Finset.image_subset_iff.mpr fun x hx => Finset.mem_Icc.mpr ⟨ Int.ediv_nonneg ( sub_nonneg.mpr ( hm.2 x hx ) ) ( by linarith ), Int.ediv_le_ediv ( by linarith ) ( by linarith [ Finset.mem_Icc.mp ( hsub hx ), Finset.mem_Icc.mp ( hsub hm.1 ) ] ) ⟩
    have h_card_image : (S.image f).card ≤ ((hi - lo) / e + 1) := by
      have := Finset.card_le_card hf_image; simp_all +decide ;
      grind +locals
    have h_card_S : S.card ≤ ((hi - lo) / e + 1) := by
      rwa [ Finset.card_image_of_injOn hf_inj ] at h_card_image
    have h_cast : (S.card : ℝ) ≤ ((hi - lo) / e + 1 : ℝ) := by
      rw [ div_add_one, le_div_iff₀ ] <;> norm_cast;
      · nlinarith [ Int.mul_ediv_add_emod ( hi - lo ) e, Int.emod_nonneg ( hi - lo ) ( by linarith : e ≠ 0 ), Int.emod_lt_of_pos ( hi - lo ) ( by linarith : 0 < e ) ];
      · grobner
    have h_final : (S.card : ℝ) ≤ ((Finset.Icc lo hi).card / e + 1 : ℝ) := by
      refine le_trans h_cast ?_ ; norm_num [ Int.toNat_of_nonneg, he ] ; ring_nf ;
      field_simp;
      exact_mod_cast by linarith [ Int.self_le_toNat ( 1 + ( hi - lo ) ) ] ;
    exact h_final;
  · rw [ Finset.not_nonempty_iff_eq_empty.mp hS ] ; norm_num ; positivity

/-
Two-form residue uniqueness: if `e` divides `Qx+s, Px+D, Qy+s, Py+D` and
`(P,Q)=1`, then `e ∣ x - y`.
-/
theorem oneclass_two_form (P Q s D e x y : ℤ) (hPQ : IsCoprime P Q)
    (h1 : e ∣ Q * x + s) (h2 : e ∣ P * x + D)
    (h3 : e ∣ Q * y + s) (h4 : e ∣ P * y + D) :
    e ∣ (x - y) := by
  obtain ⟨ a, b, H ⟩ := hPQ;
  convert dvd_add ( dvd_mul_of_dvd_right ( h2.sub h4 ) a ) ( dvd_mul_of_dvd_right ( h1.sub h3 ) b ) using 1 ; linear_combination -H * ( x - y )

/-
Single-form residue uniqueness: if `e` divides `Qx+P` and `Qy+P` and `(P,Q)=1`,
then `e ∣ x - y`.
-/
theorem oneclass_single_form (P Q e x y : ℤ) (hPQ : IsCoprime P Q)
    (h1 : e ∣ Q * x + P) (h3 : e ∣ Q * y + P) :
    e ∣ (x - y) := by
  have h_div : e ∣ Q * (x - y) := by
    convert dvd_sub h1 h3 using 1 ; ring;
  refine' IsCoprime.dvd_of_dvd_mul_left _ h_div;
  obtain ⟨ a, b, h ⟩ := hPQ;
  obtain ⟨ k, hk ⟩ := h1;
  exact ⟨ a * k, b - a * x, by linear_combination' h - a * hk ⟩

/-
Aggregated divisor count over an interval.
With forms `αx+β`, `γx+ρ`, `gcd_x := gcd(αx+β, γx+ρ)`, `Δ = αρ - γβ ≠ 0`,
and the "one residue class" property `honeclass`, we have
`∑_x τ(gcd_x) ≤ #[lo,hi]·σ⁻(Δ) + τ(Δ)`.
-/
theorem sum_tau_gcd_le
    (α β γ ρ Δ : ℤ) (hΔ : Δ = α * ρ - γ * β) (hΔ0 : Δ ≠ 0)
    (honeclass : ∀ e : ℤ, 1 ≤ e → e ∣ Δ → ∀ x y : ℤ,
        e ∣ (α * x + β) → e ∣ (γ * x + ρ) → e ∣ (α * y + β) → e ∣ (γ * y + ρ) → e ∣ (x - y))
    (lo hi : ℤ) :
    (∑ x ∈ Finset.Icc lo hi, ((Int.gcd (α * x + β) (γ * x + ρ)).divisors.card : ℝ))
      ≤ (Finset.Icc lo hi).card * sigmaMinus Δ + (tau Δ : ℝ) := by
  have h_divisors : ∀ x ∈ Finset.Icc lo hi, (Nat.divisors (Int.gcd (α * x + β) (γ * x + ρ))).card ≤ ∑ d ∈ Nat.divisors (Int.natAbs Δ), (if d ∣ Int.gcd (α * x + β) (γ * x + ρ) then 1 else 0) := by
    intros x hx; rw [ ← Finset.card_filter ] ; refine Finset.card_mono ?_; intro d hd; simp_all +decide [ Nat.dvd_gcd_iff ] ;
    rw [ ← Int.natCast_dvd ] at *;
    convert Int.dvd_sub ( dvd_mul_of_dvd_right ( Int.dvd_trans ( Int.natCast_dvd_natCast.mpr hd.1 ) ( Int.gcd_dvd_right _ _ ) ) α ) ( dvd_mul_of_dvd_right ( Int.dvd_trans ( Int.natCast_dvd_natCast.mpr hd.1 ) ( Int.gcd_dvd_left _ _ ) ) γ ) using 1 ; ring;
  -- For each $d \mid \Delta$, the number of $x \in [lo, hi]$ such that $d \mid \gcd(\alpha x + \beta, \gamma x + \rho)$ is at most $\frac{hi - lo + 1}{d} + 1$.
  have h_count : ∀ d ∈ Nat.divisors (Int.natAbs Δ), (Finset.filter (fun x => d ∣ Int.gcd (α * x + β) (γ * x + ρ)) (Finset.Icc lo hi)).card ≤ ((Finset.Icc lo hi).card : ℝ) / d + 1 := by
    intro d hd;
    convert card_filter_le_of_oneclass lo hi d ( mod_cast Nat.pos_of_mem_divisors hd ) _ _ _ using 1;
    · exact Finset.filter_subset _ _;
    · simp_all +decide [ Int.natCast_dvd, Nat.dvd_gcd_iff ];
      simp_all +decide [ ← Int.natCast_dvd_natCast, Int.natAbs_dvd_natAbs ];
      exact fun x hx₁ hx₂ hx₃ y hy₁ hy₂ hy₃ => honeclass d ( mod_cast Nat.pos_of_dvd_of_pos ( Int.natAbs_dvd_natAbs.mpr hd ) ( Int.natAbs_pos.mpr hΔ0 ) ) hd x y ( Int.dvd_trans hx₃ ( Int.gcd_dvd_left _ _ ) ) ( Int.dvd_trans hx₃ ( Int.gcd_dvd_right _ _ ) ) ( Int.dvd_trans hy₃ ( Int.gcd_dvd_left _ _ ) ) ( Int.dvd_trans hy₃ ( Int.gcd_dvd_right _ _ ) );
  refine' le_trans ( Finset.sum_le_sum fun x hx => Nat.cast_le.mpr ( h_divisors x hx ) ) _;
  convert Finset.sum_le_sum h_count using 1;
  · norm_cast;
    rw [ Finset.sum_comm, Finset.sum_congr rfl ] ; aesop;
  · unfold sigmaMinus tau; simp +decide [ Finset.sum_add_distrib, Finset.mul_sum _ _ _, div_eq_mul_inv ] ;

end BilinearDivisor

/-! ## Bilinear -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 1000000

namespace BilinearDivisor

/-- **Linear divisor estimate** (Shiu's theorem for `τ`), taken as analytic input.
For every `δ > 0` there is a constant `K` so that, for any coprime linear form `u·n+v`
with `u ≥ 1` whose values lie in `[1, Y]` over an integer interval, the sum of `τ`
over that interval is `≤ K (M·log(2Y) + Y^δ)`, where `M` is the length of the interval. -/
def LinearDivisorEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ (u v lo hi : ℤ) (Y : ℝ),
      1 ≤ u → IsCoprime u v → 2 ≤ Y →
      (∀ n ∈ Finset.Icc lo hi, (1 : ℝ) ≤ ((u * n + v : ℤ) : ℝ) ∧ ((u * n + v : ℤ) : ℝ) ≤ Y) →
      (∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ))
        ≤ K * ((Finset.Icc lo hi).card * Real.log (2 * Y) + Y ^ δ)

/-
Single linear-form estimate: for a fixed form `u·n+v` with `u > 0`, summing `τ(u·n+v)`
over `n ∈ [lo,hi]` is bounded by `K1·M·log(2X)·τ(gcd(u,v)) + K1·K2·X^ε`, using the linear
input (at exponent `ε/2`) together with the divisor bound (at exponent `ε/(2C)`).
-/
theorem linear_form_estimate
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (K1 : ℝ) (hK1 : 0 < K1)
    (hlin1 : ∀ (u v lo hi : ℤ) (Y : ℝ), 1 ≤ u → IsCoprime u v → 2 ≤ Y →
        (∀ n ∈ Finset.Icc lo hi, (1 : ℝ) ≤ ((u * n + v : ℤ) : ℝ) ∧ ((u * n + v : ℤ) : ℝ) ≤ Y) →
        (∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ))
          ≤ K1 * ((Finset.Icc lo hi).card * Real.log (2 * Y) + Y ^ (ε / 2)))
    (K2 : ℝ) (hK2 : 0 < K2)
    (hdiv : ∀ n : ℤ, n ≠ 0 → (tau n : ℝ) ≤ K2 * (|n| : ℝ) ^ (ε / (2 * C)))
    (u v Δ : ℤ) (X : ℝ) (hX : 2 ≤ X) (hu : 0 < u)
    (hgΔ : ((Int.gcd u v : ℤ)) ∣ Δ) (hΔ0 : Δ ≠ 0) (hΔX : (|Δ| : ℝ) ≤ X ^ C)
    (lo hi : ℤ)
    (hF : ∀ n ∈ Finset.Icc lo hi, (1 : ℝ) ≤ ((u * n + v : ℤ) : ℝ) ∧ ((u * n + v : ℤ) : ℝ) ≤ X) :
    (∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ))
      ≤ K1 * (Finset.Icc lo hi).card * Real.log (2 * X) * ((Int.gcd u v).divisors.card : ℝ)
        + K1 * K2 * X ^ ε := by
  -- Set g = gcd(u,v) (a ℕ), u' = u/g, v' = v/g. Then u=g*u', v=g*v'.
  set g := Int.gcd u v with hg
  set u' := u / g with hu'
  set v' := v / g with hv';
  -- Then $u = g u'$, $v = g v'$, and $u' n + v'$ is coprime for all $n$.
  have h_coprime : IsCoprime u' v' := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr ( by rw [ Int.gcd_div ( Int.gcd_dvd_left _ _ ) ( Int.gcd_dvd_right _ _ ), Int.natAbs_natCast, Nat.div_self ( Int.gcd_pos_of_ne_zero_left _ hu.ne' ) ] )
  have h_factor : ∀ n, u * n + v = (g : ℤ) * (u' * n + v') := by
    intros n
    have h_eq : u = g * u' ∧ v = g * v' := by
      exact ⟨ by rw [ Int.mul_ediv_cancel' ( Int.gcd_dvd_left _ _ ) ], by rw [ Int.mul_ediv_cancel' ( Int.gcd_dvd_right _ _ ) ] ⟩;
    linear_combination' h_eq.1 * n + h_eq.2
  have h_bounds : ∀ n ∈ Finset.Icc lo hi, 1 ≤ (u' * n + v' : ℝ) ∧ (u' * n + v' : ℝ) ≤ X := by
    intro n hn; specialize hF n hn; norm_cast at *; simp_all +decide [ mul_comm ] ;
    constructor <;> nlinarith [ show ( Int.gcd u v : ℝ ) ≥ 1 by exact_mod_cast Nat.pos_of_ne_zero ( mt Int.gcd_eq_zero_iff.mp ( by aesop ) ) ];
  -- Applying the linear divisor estimate to $u' n + v'$.
  have h_linear : (∑ n ∈ Finset.Icc lo hi, (tau (u' * n + v') : ℝ)) ≤ K1 * ((Finset.Icc lo hi).card * Real.log (2 * X) + X ^ (ε / 2)) := by
    convert hlin1 u' v' lo hi X _ h_coprime hX _ using 1;
    · nlinarith [ Int.ediv_mul_cancel ( Int.gcd_dvd_left u v ) ];
    · exact_mod_cast h_bounds;
  -- Applying the divisor bound to $g$.
  have h_divisor_bound : (g.divisors.card : ℝ) ≤ K2 * X ^ (ε / 2) := by
    refine' le_trans ( hdiv g _ ) _;
    · positivity;
    · gcongr;
      refine' le_trans ( Real.rpow_le_rpow ( by positivity ) ( show ( |↑↑g| : ℝ ) ≤ X ^ C by exact le_trans ( mod_cast Int.le_of_dvd ( abs_pos.mpr hΔ0 ) ( by simpa ) ) hΔX ) ( by positivity ) ) _;
      rw [ ← Real.rpow_mul ( by positivity ), mul_comm ] ; ring_nf ; norm_num [ hC.ne', hε.ne' ];
  -- Applying the divisor bound to $g$ and combining with the linear divisor estimate.
  have h_combined : (∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ)) ≤ (g.divisors.card : ℝ) * K1 * ((Finset.Icc lo hi).card * Real.log (2 * X) + X ^ (ε / 2)) := by
    have h_combined : ∀ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ) ≤ (g.divisors.card : ℝ) * (tau (u' * n + v') : ℝ) := by
      intros n hn
      rw [h_factor n];
      exact_mod_cast BilinearDivisor.tau_mul_le _ _;
    exact le_trans ( Finset.sum_le_sum h_combined ) ( by simpa only [ mul_assoc, Finset.mul_sum _ _ _ ] using mul_le_mul_of_nonneg_left h_linear <| Nat.cast_nonneg _ );
  rw [ show X ^ ε = ( X ^ ( ε / 2 ) ) ^ 2 by rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( by positivity ) ] ; ring ] ; nlinarith [ show 0 ≤ K1 * X ^ ( ε / 2 ) by positivity, show 0 ≤ K1 * K2 * X ^ ( ε / 2 ) by positivity ] ;

/-
One-sided bilinear estimate (sum over `a` first, controlled via the `t`-interval).
Valid for all interval lengths; the final theorem chooses this when `#A ≥ #T`.
-/
theorem oneSidedA (hlin : LinearDivisorEstimate) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P Q s D a1 a2 t1 t2 : ℤ) (X : ℝ),
      1 ≤ Q → IsCoprime P Q → Q * D - P * s ≠ 0 →
      (∀ t ∈ Finset.Icc t1 t2, 0 < Q * t + s) →
      2 ≤ X →
      (∀ a ∈ Finset.Icc a1 a2, ∀ t ∈ Finset.Icc t1 t2,
        (1 : ℝ) ≤ (F Q s P D a t : ℝ) ∧ (F Q s P D a t : ℝ) ≤ X) →
      (|Q * D - P * s| : ℝ) ≤ X ^ C →
      (∑ a ∈ Finset.Icc a1 a2, ∑ t ∈ Finset.Icc t1 t2, (tau (F Q s P D a t) : ℝ))
        ≤ K * ((Finset.Icc a1 a2).card * (Finset.Icc t1 t2).card * Real.log (2 * X)
                  * sigmaMinus (Q * D - P * s)
              + (Finset.Icc a1 a2).card * Real.log (2 * X) * (tau (Q * D - P * s) : ℝ)
              + (Finset.Icc t1 t2).card * X ^ ε) := by
  obtain ⟨ K1, hK1, h1 ⟩ := hlin ( ε / 2 ) ( by positivity );
  obtain ⟨ K2, hK2, h2 ⟩ := BilinearDivisor.tau_le_rpow ( ε / ( 2 * C ) ) ( by positivity );
  refine' ⟨ K1 + K1 * K2, by positivity, _ ⟩;
  intros P Q s D a1 a2 t1 t2 X hQ hPQ hΔ0 hpos hX hF hΔX
  have h_sum : ∑ t ∈ Finset.Icc t1 t2, ∑ a ∈ Finset.Icc a1 a2, (tau (F Q s P D a t) : ℝ) ≤ K1 * (Finset.Icc a1 a2).card * Real.log (2 * X) * (∑ t ∈ Finset.Icc t1 t2, ((Int.gcd (Q * t + s) (P * t + D)).divisors.card : ℝ)) + K1 * K2 * (Finset.Icc t1 t2).card * X ^ ε := by
    have h_sum : ∀ t ∈ Finset.Icc t1 t2, ∑ a ∈ Finset.Icc a1 a2, (tau (F Q s P D a t) : ℝ) ≤ K1 * (Finset.Icc a1 a2).card * Real.log (2 * X) * ((Int.gcd (Q * t + s) (P * t + D)).divisors.card : ℝ) + K1 * K2 * X ^ ε := by
      intro t ht;
      convert linear_form_estimate C ε hC hε K1 hK1 _ K2 hK2 _ ( Q * t + s ) ( P * t + D ) ( Q * D - P * s ) X hX ( hpos t ht ) _ _ _ a1 a2 _ using 1;
      any_goals tauto;
      · exact Finset.sum_congr rfl fun _ _ => by unfold F; ring;
      · convert Int.dvd_sub ( dvd_mul_of_dvd_right ( Int.gcd_dvd_right _ _ ) Q ) ( dvd_mul_of_dvd_right ( Int.gcd_dvd_left _ _ ) P ) using 1 ; ring;
      · exact_mod_cast hΔX;
      · intro n hn; specialize hF n hn t ht; unfold F at hF; ring_nf at hF ⊢; aesop;
    convert Finset.sum_le_sum h_sum using 1 ; norm_num [ Finset.mul_sum _ _ _, Finset.sum_add_distrib, mul_assoc ] ; ring;
  -- Apply the sum_tau_gcd_le theorem to bound the sum over t.
  have h_sum_tau_gcd : ∑ t ∈ Finset.Icc t1 t2, ((Int.gcd (Q * t + s) (P * t + D)).divisors.card : ℝ) ≤ (Finset.Icc t1 t2).card * sigmaMinus (Q * D - P * s) + (tau (Q * D - P * s) : ℝ) := by
    convert BilinearDivisor.sum_tau_gcd_le Q s P D ( Q * D - P * s ) _ _ _ t1 t2 using 1 <;> norm_num [ hΔ0 ];
    exact fun e he he' x y hx hy hx' hy' => BilinearDivisor.oneclass_two_form P Q s D e x y hPQ hx hy hx' hy';
  rw [ Finset.sum_comm ];
  refine le_trans h_sum ?_;
  refine le_trans ( add_le_add ( mul_le_mul_of_nonneg_left h_sum_tau_gcd <| by exact mul_nonneg ( mul_nonneg hK1.le <| Nat.cast_nonneg _ ) <| Real.log_nonneg <| by linarith ) le_rfl ) ?_;
  refine' le_of_sub_nonneg _;
  ring_nf;
  refine' add_nonneg ( add_nonneg _ _ ) _;
  · exact mul_nonneg ( mul_nonneg ( mul_nonneg ( mul_nonneg ( mul_nonneg hK1.le hK2.le ) ( Nat.cast_nonneg _ ) ) ( Nat.cast_nonneg _ ) ) ( Real.log_nonneg ( by linarith ) ) ) ( Finset.sum_nonneg fun _ _ => by positivity );
  · exact mul_nonneg ( mul_nonneg ( mul_nonneg ( mul_nonneg hK1.le hK2.le ) ( Nat.cast_nonneg _ ) ) ( Real.log_nonneg ( by linarith ) ) ) ( Nat.cast_nonneg _ );
  · positivity

/-
One-sided bilinear estimate (sum over `t` first, controlled via the `a`-interval).
Valid for all interval lengths; the final theorem chooses this when `#T ≥ #A`.
-/
theorem oneSidedB (hlin : LinearDivisorEstimate) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P Q s D a1 a2 t1 t2 : ℤ) (X : ℝ),
      1 ≤ Q → IsCoprime P Q → Q * D - P * s ≠ 0 →
      (∀ a ∈ Finset.Icc a1 a2, 0 < Q * a + P) →
      2 ≤ X →
      (∀ a ∈ Finset.Icc a1 a2, ∀ t ∈ Finset.Icc t1 t2,
        (1 : ℝ) ≤ (F Q s P D a t : ℝ) ∧ (F Q s P D a t : ℝ) ≤ X) →
      (|Q * D - P * s| : ℝ) ≤ X ^ C →
      (∑ a ∈ Finset.Icc a1 a2, ∑ t ∈ Finset.Icc t1 t2, (tau (F Q s P D a t) : ℝ))
        ≤ K * ((Finset.Icc a1 a2).card * (Finset.Icc t1 t2).card * Real.log (2 * X)
                  * sigmaMinus (Q * D - P * s)
              + (Finset.Icc t1 t2).card * Real.log (2 * X) * (tau (Q * D - P * s) : ℝ)
              + (Finset.Icc a1 a2).card * X ^ ε) := by
  -- Set up the constants K1 and K2 for the linear form estimate.
  obtain ⟨K1, hK1_pos, hK1⟩ := hlin (ε / 2) (by linarith)
  obtain ⟨K2, hK2_pos, hK2⟩ := tau_le_rpow (ε / (2 * C)) (by
  positivity);
  refine' ⟨ K1 + K1 * K2, by positivity, _ ⟩;
  intros P Q s D a1 a2 t1 t2 X hQ hPQ hΔ hpos hX hF hΔX
  have h_sum : (∑ a ∈ Finset.Icc a1 a2, ∑ t ∈ Finset.Icc t1 t2, (tau (F Q s P D a t) : ℝ)) ≤
    K1 * (Finset.Icc t1 t2).card * Real.log (2 * X) * (∑ a ∈ Finset.Icc a1 a2, ((Int.gcd (Q * a + P) (s * a + D)).divisors.card : ℝ)) +
    K1 * K2 * (Finset.Icc a1 a2).card * X ^ ε := by
      have h_sum : ∀ a ∈ Finset.Icc a1 a2, (∑ t ∈ Finset.Icc t1 t2, (tau (F Q s P D a t) : ℝ)) ≤
        K1 * (Finset.Icc t1 t2).card * Real.log (2 * X) * ((Int.gcd (Q * a + P) (s * a + D)).divisors.card : ℝ) +
        K1 * K2 * X ^ ε := by
          intro a ha;
          convert linear_form_estimate C ε hC hε K1 hK1_pos hK1 K2 hK2_pos hK2 ( Q * a + P ) ( s * a + D ) ( Q * D - P * s ) X hX ( hpos a ha ) _ _ _ t1 t2 _ using 1;
          · exact Finset.sum_congr rfl fun _ _ => by unfold F; ring;
          · convert dvd_sub ( dvd_mul_of_dvd_right ( Int.gcd_dvd_right _ _ ) Q ) ( dvd_mul_of_dvd_right ( Int.gcd_dvd_left _ _ ) s ) using 1 ; ring;
          · exact hΔ;
          · exact_mod_cast hΔX;
          · convert hF a ha using 1;
            unfold F; ring;
      convert Finset.sum_le_sum h_sum using 1 ; norm_num [ Finset.mul_sum _ _ _, Finset.sum_add_distrib, mul_assoc ] ; ring;
  -- Apply the sum_tau_gcd_le theorem to bound the sum of gcd counts.
  have h_gcd_sum : (∑ a ∈ Finset.Icc a1 a2, ((Int.gcd (Q * a + P) (s * a + D)).divisors.card : ℝ)) ≤
    (Finset.Icc a1 a2).card * sigmaMinus (Q * D - P * s) + (tau (Q * D - P * s) : ℝ) := by
      convert sum_tau_gcd_le Q P s D ( Q * D - P * s ) _ _ _ a1 a2 using 1 <;> norm_num [ hΔ ];
      · ring;
      · exact fun e he he' x y hx hy hx' hy' => oneclass_single_form P Q e x y hPQ ( by simpa only [ mul_comm ] using hx ) ( by simpa only [ mul_comm ] using hx' );
  refine le_trans h_sum ?_;
  refine le_trans ( add_le_add ( mul_le_mul_of_nonneg_left h_gcd_sum <| by exact mul_nonneg ( mul_nonneg hK1_pos.le <| Nat.cast_nonneg _ ) <| Real.log_nonneg <| by linarith ) le_rfl ) ?_;
  norm_num [ mul_assoc, mul_comm, mul_left_comm ];
  nlinarith [ show 0 ≤ K1 * K2 * ( X ^ ε * ( a2 + 1 - a1 |> Int.toNat : ℝ ) ) by positivity, show 0 ≤ K1 * ( X ^ ε * ( a2 + 1 - a1 |> Int.toNat : ℝ ) ) by positivity, show 0 ≤ K1 * K2 * ( sigmaMinus ( Q * D - P * s ) * ( a2 + 1 - a1 |> Int.toNat : ℝ ) * ( t2 + 1 - t1 |> Int.toNat : ℝ ) * Real.log ( X * 2 ) ) by exact mul_nonneg ( mul_nonneg hK1_pos.le hK2_pos.le ) ( mul_nonneg ( mul_nonneg ( mul_nonneg ( by exact Finset.sum_nonneg fun _ _ => by positivity ) ( by positivity ) ) ( by positivity ) ) ( Real.log_nonneg ( by linarith ) ) ), show 0 ≤ K1 * ( tau ( Q * D - P * s ) * ( t2 + 1 - t1 |> Int.toNat : ℝ ) * Real.log ( X * 2 ) ) by exact mul_nonneg hK1_pos.le ( mul_nonneg ( mul_nonneg ( Nat.cast_nonneg _ ) ( by positivity ) ) ( Real.log_nonneg ( by linarith ) ) ) ]

/-
**Bilinear divisor estimate.**  Under the linear divisor estimate `hlin`, for fixed
`C, ε > 0` there is a constant `K` such that for all parameters `P,Q,s,D`, all integer
intervals `[a1,a2]`, `[t1,t2]`, and all `X ≥ 2` satisfying the stated positivity, range
and size conditions (with `Δ = QD - Ps ≠ 0` and `|Δ| ≤ X^C`),
`∑_{a,t} τ(F(a,t)) ≤ K (LT log(2X) σ⁻(|Δ|) + max(L,T) log(2X) τ(|Δ|) + min(L,T) X^ε)`,
where `L = #[a1,a2]`, `T = #[t1,t2]`.

The hypotheses `hL : a1 ≤ a2` and `hT : t1 ≤ t2` encode the requested interval lengths
`L ≥ 1`, `T ≥ 1`; they are not actually needed for the bound (which holds trivially for
empty intervals), but are kept to match the statement of the exercise.
-/
theorem bilinear_divisor_estimate (hlin : LinearDivisorEstimate)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P Q s D a1 a2 t1 t2 : ℤ) (X : ℝ),
      1 ≤ Q → IsCoprime P Q → Q * D - P * s ≠ 0 →
      a1 ≤ a2 → t1 ≤ t2 →
      (∀ t ∈ Finset.Icc t1 t2, 0 < Q * t + s) →
      (∀ a ∈ Finset.Icc a1 a2, 0 < Q * a + P) →
      2 ≤ X →
      (∀ a ∈ Finset.Icc a1 a2, ∀ t ∈ Finset.Icc t1 t2,
        (1 : ℝ) ≤ (F Q s P D a t : ℝ) ∧ (F Q s P D a t : ℝ) ≤ X) →
      (|Q * D - P * s| : ℝ) ≤ X ^ C →
      (∑ a ∈ Finset.Icc a1 a2, ∑ t ∈ Finset.Icc t1 t2, (tau (F Q s P D a t) : ℝ))
        ≤ K * ((Finset.Icc a1 a2).card * (Finset.Icc t1 t2).card * Real.log (2 * X)
                  * sigmaMinus (Q * D - P * s)
              + max ((Finset.Icc a1 a2).card) ((Finset.Icc t1 t2).card) * Real.log (2 * X)
                  * (tau (Q * D - P * s) : ℝ)
              + min ((Finset.Icc a1 a2).card) ((Finset.Icc t1 t2).card) * X ^ ε) := by
  obtain ⟨ KA, hKA_pos, hA ⟩ := oneSidedA hlin C ε hC hε
  obtain ⟨ KB, hKB_pos, hB ⟩ := oneSidedB hlin C ε hC hε
  use max KA KB
  simp [hKA_pos, hKB_pos];
  intros P Q s D a1 a2 t1 t2 X hQ hPQ hΔ hL hT ht ha hX h_bound hΔX
  by_cases hLT : (Finset.Icc t1 t2).card ≤ (Finset.Icc a1 a2).card;
  · refine le_trans ( hA P Q s D a1 a2 t1 t2 X hQ hPQ hΔ ( fun t ht' => ht t ( Finset.mem_Icc.mp ht' |>.1 ) ( Finset.mem_Icc.mp ht' |>.2 ) ) hX ( fun a ha' t ht' => h_bound a ( Finset.mem_Icc.mp ha' |>.1 ) ( Finset.mem_Icc.mp ha' |>.2 ) t ( Finset.mem_Icc.mp ht' |>.1 ) ( Finset.mem_Icc.mp ht' |>.2 ) ) hΔX ) ?_;
    gcongr;
    any_goals norm_cast;
    any_goals simpa using hLT;
    · exact add_nonneg ( add_nonneg ( mul_nonneg ( mul_nonneg ( Nat.cast_nonneg _ ) ( Real.log_nonneg ( by linarith ) ) ) ( Finset.sum_nonneg fun _ _ => by positivity ) ) ( mul_nonneg ( mul_nonneg ( Nat.cast_nonneg _ ) ( Real.log_nonneg ( by linarith ) ) ) ( Nat.cast_nonneg _ ) ) ) ( mul_nonneg ( Nat.cast_nonneg _ ) ( Real.rpow_nonneg ( by linarith ) _ ) );
    · exact Finset.sum_nonneg fun _ _ => by positivity;
    · exact Real.log_nonneg ( by linarith );
    · exact Real.log_nonneg ( by linarith );
  · refine le_trans ( hB P Q s D a1 a2 t1 t2 X hQ hPQ hΔ ( fun a ha' => ha a ( Finset.mem_Icc.mp ha' |>.1 ) ( Finset.mem_Icc.mp ha' |>.2 ) ) hX ( fun a ha' t ht' => h_bound a ( Finset.mem_Icc.mp ha' |>.1 ) ( Finset.mem_Icc.mp ha' |>.2 ) t ( Finset.mem_Icc.mp ht' |>.1 ) ( Finset.mem_Icc.mp ht' |>.2 ) ) hΔX ) ?_;
    refine' mul_le_mul _ _ _ _;
    · exact le_max_right _ _;
    · gcongr <;> norm_num [ Int.toNat_of_nonneg, hL, hT ];
      · exact Finset.sum_nonneg fun _ _ => by positivity;
      · exact Real.log_nonneg ( by linarith );
      · exact Real.log_nonneg ( by linarith );
      · exact Or.inl ( by norm_num [ Int.card_Icc ] at hLT; linarith );
    · refine' add_nonneg ( add_nonneg _ _ ) _;
      · exact mul_nonneg ( mul_nonneg ( mul_nonneg ( Nat.cast_nonneg _ ) ( Nat.cast_nonneg _ ) ) ( Real.log_nonneg ( by linarith ) ) ) ( Finset.sum_nonneg fun _ _ => by positivity );
      · exact mul_nonneg ( mul_nonneg ( Nat.cast_nonneg _ ) ( Real.log_nonneg ( by linarith ) ) ) ( Nat.cast_nonneg _ );
      · positivity;
    · positivity

end BilinearDivisor

/-! ## NCDefs -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

open BilinearDivisor

/-!
# Near-collisions of shifted divisor products: Lemmas 9.1 and 10.1

This file formalizes Lemmas 9.1 ("Large-block divisor estimate") and 10.1
("Dyadic summation") of the manuscript *Near-Collisions of Shifted Divisor
Products: A Lemma-Based Proof*, incorporating the corrections from the review
note (in particular the corrected dyadic estimate, which for the exponent `η = 0`
carries an extra `log N`).

The following inputs are **assumed**, exactly as instructed:

* **Lemma 3.2** (bilinear divisor estimate): `BilinearEstimate` below.  This is
  not merely assumed: `bilinearEstimate_of_linear` derives it from the linear
  Shiu-type analytic input `BilinearDivisor.LinearDivisorEstimate`, which is the
  principal analytic input of the manuscript.
* **Lemma 5.1** (Dirichlet denominator bounded away from zero): its conclusion is
  fed in as the hypotheses on the integers `P, Q` (coprime, `1 ≤ Q ≤ Hᶿ`,
  `Q ≥ c·H^{θγ}`, `|Qα - P| ≤ H^{-θ}`, `P > 0`).
* **Lemma 2.1(iii)** (elementary summatory divisor estimates):
  `SumSigmaMinusBound` and `SumTauBound` below.

Throughout `α > 0` is irrational with finite irrationality exponent; the latter
is what produces the constants `γ ∈ (0,1)`, `θ ∈ (1/(1+γ), 1)`, `β = θγ`,
`λ = 2 - θ(1+γ)` used below.
-/

/-- **Lemma 3.2 (bilinear divisor estimate)**, as an assumed input.  For fixed
`C, ε > 0` there is `K > 0` such that the bilinear sum of `τ ∘ F` over two integer
intervals is bounded by `K·(LT log(2X) σ⁻(Δ) + max(L,T) log(2X) τ(Δ) + min(L,T) X^ε)`. -/
def BilinearEstimate : Prop :=
  ∀ (C ε : ℝ), 0 < C → 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (P Q s D a1 a2 t1 t2 : ℤ) (X : ℝ),
      1 ≤ Q → IsCoprime P Q → Q * D - P * s ≠ 0 →
      a1 ≤ a2 → t1 ≤ t2 →
      (∀ t ∈ Finset.Icc t1 t2, 0 < Q * t + s) →
      (∀ a ∈ Finset.Icc a1 a2, 0 < Q * a + P) →
      2 ≤ X →
      (∀ a ∈ Finset.Icc a1 a2, ∀ t ∈ Finset.Icc t1 t2,
        (1 : ℝ) ≤ (F Q s P D a t : ℝ) ∧ (F Q s P D a t : ℝ) ≤ X) →
      (|Q * D - P * s| : ℝ) ≤ X ^ C →
      (∑ a ∈ Finset.Icc a1 a2, ∑ t ∈ Finset.Icc t1 t2, (tau (F Q s P D a t) : ℝ))
        ≤ K * ((Finset.Icc a1 a2).card * (Finset.Icc t1 t2).card * Real.log (2 * X)
                  * sigmaMinus (Q * D - P * s)
              + max ((Finset.Icc a1 a2).card) ((Finset.Icc t1 t2).card) * Real.log (2 * X)
                  * (tau (Q * D - P * s) : ℝ)
              + min ((Finset.Icc a1 a2).card) ((Finset.Icc t1 t2).card) * X ^ ε)

/-- Lemma 3.2 is genuinely available: it follows from the assumed linear divisor
estimate (the manuscript's analytic input, Proposition 3.1). -/
theorem bilinearEstimate_of_linear (h : LinearDivisorEstimate) : BilinearEstimate :=
  fun C ε hC hε => bilinear_divisor_estimate h C ε hC hε

/-- **Lemma 2.1(iii)** (first estimate), assumed: `∑_{n ≤ X} σ₋₁(n) ≪ X`. -/
def SumSigmaMinusBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 2 ≤ Y →
    (∑ n ∈ Finset.Icc (1 : ℤ) ⌊Y⌋, sigmaMinus n) ≤ K * Y

/-- **Lemma 2.1(iii)** (second estimate), assumed: `∑_{n ≤ X} τ(n) ≪ X log(2X)`. -/
def SumTauBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 2 ≤ Y →
    (∑ n ∈ Finset.Icc (1 : ℤ) ⌊Y⌋, (tau n : ℝ)) ≤ K * Y * Real.log (2 * Y)

/-- **Lemma 5.1 (Dirichlet denominator bounded away from zero)**, stated for the
record.  For `α > 0` irrational with finite irrationality exponent there are
`c > 0`, `γ ∈ (0,1)`, `M₀ ≥ 1` such that for every `M ≥ M₀` there exist coprime
`P, Q` with `1 ≤ Q ≤ M`, `|Qα - P| ≤ M⁻¹`, `Q ≥ c Mᵞ`, and `P > 0`.

In Lemmas 9.1/10.1 below, the conclusion of this lemma is supplied directly as
hypotheses on the relevant `P, Q`. -/
def DiophApprox (α : ℝ) : Prop :=
  ∃ (c γ : ℝ) (M₀ : ℝ), 0 < c ∧ 0 < γ ∧ γ < 1 ∧ 1 ≤ M₀ ∧
    ∀ M : ℝ, M₀ ≤ M → ∃ P Q : ℤ, IsCoprime P Q ∧ 1 ≤ Q ∧ (Q : ℝ) ≤ M ∧
      |(Q : ℝ) * α - (P : ℝ)| ≤ M⁻¹ ∧ c * M ^ γ ≤ (Q : ℝ) ∧ 0 < P

/-- `L(B) = min(√(2N), 2N/B)`. -/
noncomputable def blockL (N : ℝ) (B : ℤ) : ℝ := min (Real.sqrt (2 * N)) (2 * N / (B : ℝ))

/-- `L_H = min(√(2N), 2N/H)`. -/
noncomputable def bigL (N H : ℝ) : ℝ := min (Real.sqrt (2 * N)) (2 * N / H)

/-- `U_H = 1 + δ Q + H^{1-θ}`. -/
noncomputable def bigU (θ δ H : ℝ) (Q : ℤ) : ℝ := 1 + δ * (Q : ℝ) + H ^ (1 - θ)

/-- `V_H = 1 + H/Q`. -/
noncomputable def bigV (H : ℝ) (Q : ℤ) : ℝ := 1 + H / (Q : ℝ)

/-- The set of admissible shifts `c` for a fixed `(a, B)`: integers `c` with
`|c - αB| < δ` and `aB + c > 0`. -/
noncomputable def cBlock (α δ : ℝ) (a B : ℤ) : Finset ℤ :=
  (Finset.Icc ⌊α * (B : ℝ) - δ⌋ ⌈α * (B : ℝ) + δ⌉).filter
    (fun c => |(c : ℝ) - α * (B : ℝ)| < δ ∧ 0 < a * B + c)

/-- The block sum `Σ_H = ∑_{H<B≤2H} ∑_{1≤a≤L(B)} ∑_{c : |c-αB|<δ, aB+c>0} τ(aB+c)`. -/
noncomputable def Sblock (α N δ H : ℝ) : ℝ :=
  ∑ B ∈ Finset.Ioc ⌊H⌋ ⌊2 * H⌋,
    ∑ a ∈ Finset.Icc (1 : ℤ) ⌊blockL N B⌋,
      ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ)

end NearCollisions


/-! ## NCCorrelation -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-!
# Lemmas 4.1 and 4.2: two divisor-correlation estimates
-/

/-
Divisor pairing: if `m ≤ R*R` then at least half of the divisors of `m` are
`≤ R`.
-/
theorem nat_divisors_le_two_small (m R : ℕ) (hm : 0 < m) (hmR : m ≤ R * R) :
    m.divisors.card ≤ 2 * (m.divisors.filter (fun d => d ≤ R)).card := by
  by_contra! h_contra;
  -- Split the divisors of m into those ≤ R and those > R.
  have h_split : m.divisors.card = (m.divisors.filter (· ≤ R)).card + (m.divisors.filter (¬ · ≤ R)).card := by
    rw [ Finset.card_filter_add_card_filter_not ];
  -- If $d > R$ and $d \mid m$, then $m/d$ is a divisor of $m$ and $m/d \leq R$.
  have h_map : ∀ d ∈ m.divisors.filter (¬ · ≤ R), m / d ∈ m.divisors.filter (· ≤ R) := by
    simp +zetaDelta at *;
    exact fun d h1 h2 h3 => ⟨ ⟨ Nat.div_dvd_of_dvd h1, h2 ⟩, Nat.le_of_lt_succ <| Nat.div_lt_of_lt_mul <| by nlinarith ⟩;
  -- The map $d \mapsto m/d$ from the "big" divisors into the "small" divisors is injective.
  have h_inj : Finset.card (Finset.image (fun d => m / d) (m.divisors.filter (¬ · ≤ R))) = (m.divisors.filter (¬ · ≤ R)).card := by
    exact Finset.card_image_of_injOn fun x hx y hy hxy => Nat.div_div_self ( Nat.dvd_of_mem_divisors ( Finset.filter_subset _ _ hx ) ) ( by aesop ) ▸ Nat.div_div_self ( Nat.dvd_of_mem_divisors ( Finset.filter_subset _ _ hy ) ) ( by aesop ) ▸ by aesop;
  linarith [ show Finset.card ( Finset.image ( fun d => m / d ) ( Finset.filter ( fun x => ¬x ≤ R ) ( Nat.divisors m ) ) ) ≤ Finset.card ( Finset.filter ( fun x => x ≤ R ) ( Nat.divisors m ) ) from Finset.card_le_card <| Finset.image_subset_iff.mpr h_map ]

/-
Counting an interval under two congruences `d ∣ n` and `e ∣ (n+h)`: the count is
at most `#[lo,hi] / lcm(d,e) + 1`.
-/
theorem count_two_congruence (lo hi d e h : ℤ) (hd : 1 ≤ d) (he : 1 ≤ e) :
    (((Finset.Icc lo hi).filter (fun n => d ∣ n ∧ e ∣ (n + h))).card : ℝ)
      ≤ (Finset.Icc lo hi).card / (Int.lcm d e : ℝ) + 1 := by
  -- Let $S = \{n \in [lo, hi] \mid d \mid n \land e \mid (n + h)\}$.
  set S := Finset.filter (fun n => d ∣ n ∧ e ∣ (n + h)) (Finset.Icc lo hi) with hS_def
  have hS_subset : S ⊆ Finset.Icc lo hi := by
    exact Finset.filter_subset _ _;
  convert BilinearDivisor.card_filter_le_of_oneclass lo hi ( Int.lcm d e ) ?_ S hS_subset ?_ using 1 <;> norm_cast;
  · exact Nat.lcm_pos ( by positivity ) ( by positivity );
  · simp +zetaDelta at *;
    exact fun x hx₁ hx₂ hx₃ hx₄ y hy₁ hy₂ hy₃ hy₄ => Int.coe_lcm_dvd ( Int.dvd_sub hx₃ hy₃ ) ( Int.dvd_sub hx₄ hy₄ |> fun h => by convert h using 1; ring )

/-- `k ≤ (√k+1)²`. -/
theorem le_succ_sqrt_mul (k : ℕ) : k ≤ (Nat.sqrt k + 1) * (Nat.sqrt k + 1) :=
  le_of_lt (Nat.lt_succ_sqrt k)

/-
`τ(n)` bounded by twice the number of integer divisors `≤ R` (as an indicator
sum over `[1,R]`), when `|n| ≤ R²`.
-/
theorem tau_le_two_Icc (n : ℤ) (R : ℕ) (hn : 1 ≤ n) (hnR : n.natAbs ≤ R * R) :
    (tau n : ℝ) ≤ 2 * ∑ d ∈ Finset.Icc 1 R, (if (d : ℤ) ∣ n then (1 : ℝ) else 0) := by
  have h_bound : (Nat.divisors (Int.natAbs n)).card ≤ 2 * (Finset.filter (fun d => d ≤ R) (Nat.divisors (Int.natAbs n))).card := by
    convert nat_divisors_le_two_small ( Int.natAbs n ) R ( by positivity ) hnR using 1;
  convert Nat.cast_le.mpr h_bound using 1 ; norm_cast ; simp +decide [ tau ];
  · refine' Finset.card_bij ( fun x hx => x ) _ _ _ <;> simp +decide [ Int.natCast_dvd ];
    · exact fun a ha₁ ha₂ ha₃ => ⟨ ⟨ ha₃, by linarith ⟩, ha₂ ⟩;
    · exact fun b hb _ hb' => ⟨ ⟨ Nat.pos_of_dvd_of_pos hb ( by positivity ), hb' ⟩, hb ⟩;
  · infer_instance;
  · infer_instance;
  · infer_instance

/-
Harmonic bound over `[1,R]`: `∑_{d≤R} 1/d ≤ 1 + log R`.
-/
theorem harmonic_Icc_le (R : ℕ) :
    ∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log R := by
  induction' R with R ih <;> norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
  rcases R with ( _ | R ) <;> norm_num at *;
  rw [ show ( R : ℝ ) + 1 + 1 = ( R + 1 ) * ( 1 + ( R + 1 : ℝ ) ⁻¹ ) by nlinarith only [ mul_inv_cancel₀ ( by linarith : ( R + 1 : ℝ ) ≠ 0 ) ], Real.log_mul ( by linarith ) ( by positivity ) ];
  nlinarith [ inv_mul_cancel₀ ( by positivity : ( R + 1 : ℝ ) ≠ 0 ), inv_mul_cancel₀ ( by positivity : ( ( R + 1 : ℝ ) * ( 1 + ( R + 1 : ℝ ) ⁻¹ ) ) ≠ 0 ), Real.log_inv ( 1 + ( R + 1 : ℝ ) ⁻¹ ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by positivity : 0 < ( 1 + ( R + 1 : ℝ ) ⁻¹ ) ) ), mul_inv_cancel₀ ( by positivity : ( 1 + ( R + 1 : ℝ ) ⁻¹ ) ≠ 0 ) ]

/-
The number of multiples of `g` in `[1,H]` is at most `H/g`.
-/
theorem card_multiples_le (g H : ℤ) (hg : 1 ≤ g) (hH : 0 ≤ H) :
    (((Finset.Icc (1 : ℤ) H).filter (fun x => g ∣ x)).card : ℝ) ≤ (H : ℝ) / (g : ℝ) := by
  rw [ le_div_iff₀ ] <;> norm_cast;
  -- The set of multiples of $g$ in the interval $[1, H]$ is exactly $\{g, 2g, \ldots, \lfloor H/g \rfloor g\}$.
  have h_multiples : Finset.filter (fun x => g ∣ x) (Finset.Icc 1 H) ⊆ Finset.image (fun k => g * k) (Finset.Icc 1 (H / g)) := by
    intro x hx; simp_all +decide [ Finset.mem_image ];
    exact ⟨ x / g, ⟨ by nlinarith [ Int.ediv_mul_cancel hx.2 ], by rw [ Int.le_ediv_iff_mul_le hg ] ; nlinarith [ Int.ediv_mul_cancel hx.2 ] ⟩, by rw [ mul_comm, Int.ediv_mul_cancel hx.2 ] ⟩;
  have := Finset.card_mono h_multiples; simp_all +decide [ Finset.card_image_of_injective, Function.Injective, ne_of_gt ( zero_lt_one.trans_le hg ) ] ;
  nlinarith [ Int.mul_ediv_add_emod H g, Int.emod_nonneg H ( by linarith : g ≠ 0 ), Int.emod_lt_of_pos H ( by linarith : 0 < g ), Int.toNat_of_nonneg ( Int.ediv_nonneg hH ( by linarith : 0 ≤ g ) ) ]

/-
The number of integers in `(⌊N⌋, ⌊2N⌋]` is at most `2N`.
-/
theorem ioc_card_le_two_N (N : ℝ) (hN : 0 ≤ N) :
    ((Finset.Ioc ⌊N⌋ ⌊2 * N⌋).card : ℝ) ≤ 2 * N := by
  convert Int.toNat_of_nonneg ( Int.sub_nonneg_of_le <| Int.floor_mono <| mul_le_mul_of_nonneg_left ( show N ≥ 0 by linarith ) zero_le_two ) |> le_of_eq |> le_trans <| Int.floor_le _ using 1;
  norm_num [ two_mul, Int.add_emod ];
  cases h : ⌊N + N⌋ <;> cases h' : ⌊N⌋ <;> simp_all +decide [ Int.subNatNat_eq_coe ];
  · rw [ Int.floor_eq_iff ] at * ; norm_num at * ; rw [ Nat.cast_sub ];
    · linarith;
    · exact Nat.le_of_lt_succ ( by rw [ ← @Nat.cast_lt ℝ ] ; push_cast; linarith );
  · rw [ Int.floor_eq_iff ] at h' ; norm_num at h' ; linarith;
  · rw [ Int.floor_eq_iff ] at h ; norm_num at h ; linarith;
  · rw [ Int.floor_eq_iff ] at * ; norm_num at * ; linarith

/-
**Lemma 4.1 (Additive divisor correlation).** Uniformly for `1 ≤ H ≤ N`,
`∑_{1≤h≤H} ∑_{N<n≤2N} τ(n)τ(n+h) ≪ HN(log N)²`.
-/
theorem additive_divisor_correlation :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (H : ℤ), 2 ≤ N → 1 ≤ H → (H : ℝ) ≤ N →
      (∑ h ∈ Finset.Icc (1 : ℤ) H,
        ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, (tau n : ℝ) * (tau (n + h) : ℝ))
        ≤ C * (H : ℝ) * N * (Real.log N) ^ 2 := by
  refine ⟨ 1000000000, by norm_num, ?_ ⟩;
  intros N H hN hH hHN
  have h1 : (∑ h ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, (tau n : ℝ) * (tau (n + h))) ≤ 4 * (∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), ∑ e ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), (2 * H * N / (d * e : ℝ) + H / (Int.gcd d e : ℝ))) := by
    have h_bound : ∀ h ∈ Finset.Icc 1 H, ∀ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, (tau n : ℝ) * (tau (n + h) : ℝ) ≤ 4 * (∑ d ∈ Finset.Icc 1 (Nat.sqrt ⌊3 * N⌋₊ + 1), ∑ e ∈ Finset.Icc 1 (Nat.sqrt ⌊3 * N⌋₊ + 1), (if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ (n + h) then (1 : ℝ) else 0)) := by
      intros h hh n hn
      have h_tau_bound : (tau n : ℝ) ≤ 2 * (∑ d ∈ Finset.Icc 1 (Nat.sqrt ⌊3 * N⌋₊ + 1), (if (d : ℤ) ∣ n then (1 : ℝ) else 0)) := by
        convert tau_le_two_Icc n ( Nat.sqrt ⌊3 * N⌋₊ + 1 ) _ _ using 1;
        · exact le_trans ( Int.floor_pos.mpr ( by linarith ) ) ( Finset.mem_Ioc.mp hn |>.1.le );
        · have h_n_le_3N : n ≤ ⌊3 * N⌋₊ := by
            exact le_trans ( Finset.mem_Ioc.mp hn |>.2 ) ( Int.le_of_lt_add_one <| Int.floor_lt.mpr <| by norm_num; linarith [ Nat.lt_floor_add_one ( 3 * N ) ] );
          exact Nat.le_of_lt_succ <| by nlinarith [ Nat.lt_succ_sqrt ⌊3 * N⌋₊, abs_of_nonneg <| show 0 ≤ n by linarith [ Finset.mem_Ioc.mp hn, Int.floor_nonneg.mpr <| show 0 ≤ N by linarith ] ] ;
      have h_tau_bound_h : (tau (n + h) : ℝ) ≤ 2 * (∑ e ∈ Finset.Icc 1 (Nat.sqrt ⌊3 * N⌋₊ + 1), (if (e : ℤ) ∣ (n + h) then (1 : ℝ) else 0)) := by
        convert tau_le_two_Icc ( n + h ) ( Nat.sqrt ⌊3 * N⌋₊ + 1 ) _ _ using 1 <;> norm_num at *;
        · linarith [ show ⌊N⌋ ≥ 1 by exact Int.floor_pos.mpr ( by linarith ) ];
        · rw [ ← Int.ofNat_le, Int.natAbs_of_nonneg ];
          · have h_bound : n + h ≤ 3 * N := by
              linarith [ show ( n : ℝ ) ≤ ⌊2 * N⌋ by exact_mod_cast hn.2, show ( h : ℝ ) ≤ H by exact_mod_cast hh.2, Int.floor_le ( 2 * N ), Int.lt_floor_add_one ( 2 * N ) ];
            exact Int.le_of_lt_add_one ( by rw [ ← @Int.cast_lt ℝ ] ; push_cast; nlinarith [ Nat.lt_floor_add_one ( 3 * N ), Real.sqrt_nonneg ( ⌊3 * N⌋₊ : ℝ ), Real.mul_self_sqrt ( Nat.cast_nonneg ⌊3 * N⌋₊ ), show ( ⌊3 * N⌋₊ : ℝ ) ≤ ( ⌊3 * N⌋₊.sqrt + 1 ) * ( ⌊3 * N⌋₊.sqrt + 1 ) by norm_cast; nlinarith only [ Nat.lt_succ_sqrt ⌊3 * N⌋₊ ] ] );
          · linarith [ show ⌊N⌋ ≥ 0 by positivity ];
      convert mul_le_mul h_tau_bound h_tau_bound_h ( by positivity ) ( by positivity ) using 1 ; ring;
      rw [ Finset.sum_mul _ _ _ ];
      rw [ Finset.sum_mul _ _ _ ];
      rw [ Finset.sum_mul _ _ _ ] ; congr ; ext ; split_ifs <;> simp +decide [ * ] ;
    have h_sum_bound : ∀ d e : ℕ, 1 ≤ d → 1 ≤ e → d ≤ Nat.sqrt ⌊3 * N⌋₊ + 1 → e ≤ Nat.sqrt ⌊3 * N⌋₊ + 1 → (∑ h ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, (if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ (n + h) then (1 : ℝ) else 0)) ≤ (2 * H * N / (d * e : ℝ) + H / (Int.gcd d e : ℝ)) := by
      intros d e hd he hd_le he_le
      have h_filter : ∀ h ∈ Finset.Icc 1 H, (∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, (if (d : ℤ) ∣ n ∧ (e : ℤ) ∣ (n + h) then (1 : ℝ) else 0)) ≤ (if (Int.gcd d e : ℤ) ∣ h then (2 * N / (Int.lcm d e : ℝ) + 1) else 0) := by
        intros h hh
        by_cases h_div : (Int.gcd d e : ℤ) ∣ h;
        · have := count_two_congruence ⌊N⌋ ⌊2 * N⌋ d e h (by linarith) (by linarith);
          simp_all +decide [ Finset.sum_ite ];
          refine le_trans ?_ ( this.trans ?_ );
          · exact_mod_cast Finset.card_mono <| Finset.filter_subset_filter _ <| Finset.Ioc_subset_Icc_self;
          · gcongr;
            rw [ ← Int.cast_natCast ];
            rw [ Int.toNat_of_nonneg ] <;> norm_num;
            · linarith [ show ( ⌊2 * N⌋ : ℝ ) ≤ 2 * N by exact Int.floor_le _, show ( ⌊N⌋ : ℝ ) ≥ 1 by exact_mod_cast Int.floor_pos.mpr ( by linarith ) ];
            · exact le_add_of_le_of_nonneg ( Int.floor_mono ( by linarith ) ) zero_le_one;
        · simp [h_div];
          rw [ if_neg ];
          · rw [ Finset.card_eq_zero.mpr ] <;> norm_num;
            intro x hx₁ hx₂ hx₃ hx₄; contrapose! h_div;
            simpa using dvd_sub ( Int.gcd_dvd_right ( d : ℤ ) e |> fun h => h.trans hx₄ ) ( Int.gcd_dvd_left ( d : ℤ ) e |> fun h => h.trans hx₃ );
          · convert h_div using 1;
      have h_filter_sum : (∑ h ∈ Finset.Icc 1 H, (if (Int.gcd d e : ℤ) ∣ h then (2 * N / (Int.lcm d e : ℝ) + 1) else 0)) ≤ (2 * H * N / (d * e : ℝ) + H / (Int.gcd d e : ℝ)) := by
        have h_filter_sum : (∑ h ∈ Finset.Icc 1 H, (if (Int.gcd d e : ℤ) ∣ h then (1 : ℝ) else 0)) ≤ (H / (Int.gcd d e : ℝ)) := by
          have h_filter_sum : Finset.card (Finset.filter (fun h : ℤ => (Int.gcd d e : ℤ) ∣ h) (Finset.Icc 1 H)) ≤ H / (Int.gcd d e : ℝ) := by
            convert card_multiples_le ( Int.gcd d e ) H ( mod_cast Nat.gcd_pos_of_pos_left _ hd ) ( by positivity ) using 1;
          aesop;
        simp_all +decide [ Finset.sum_ite ];
        refine' add_le_add _ h_filter_sum;
        refine le_trans ( mul_le_mul_of_nonneg_right h_filter_sum <| by positivity ) ?_;
        rw [ div_mul_div_comm, div_le_div_iff₀ ] <;> try positivity;
        rw [ ← Nat.cast_mul, ← Nat.cast_mul, Nat.gcd_mul_lcm ] ; ring_nf ; norm_num;
      exact le_trans ( Finset.sum_le_sum h_filter ) h_filter_sum;
    refine' le_trans ( Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun n hn => h_bound h hh n hn ) _;
    push_cast [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul ];
    refine' mul_le_mul_of_nonneg_left _ zero_le_four;
    convert Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => h_sum_bound d e ( Finset.mem_Icc.mp hd |>.1 ) ( Finset.mem_Icc.mp he |>.1 ) ( Finset.mem_Icc.mp hd |>.2 ) ( Finset.mem_Icc.mp he |>.2 ) using 1;
    simp +decide only [Finset.sum_sigma'];
    refine' Finset.sum_bij ( fun x hx => ⟨ x.snd.snd.fst, x.snd.snd.snd, x.fst, x.snd.fst ⟩ ) _ _ _ _ <;> simp +decide;
    · tauto;
    · bound;
    · exact fun b hb₁ hb₂ hb₃ hb₄ hb₅ hb₆ hb₇ hb₈ => ⟨ b.snd.snd.fst, b.snd.snd.snd, b.fst, b.snd.fst, ⟨ ⟨ hb₅, hb₆ ⟩, ⟨ hb₇, hb₈ ⟩, ⟨ hb₁, hb₂ ⟩, hb₃, hb₄ ⟩, rfl ⟩;
  -- Apply the harmonic bound and the gcd sum bound.
  have h2 : (∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), ∑ e ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), (2 * H * N / (d * e : ℝ) + H / (Int.gcd d e : ℝ))) ≤ 2 * H * N * (1 + Real.log (Nat.sqrt (Nat.floor (3 * N)) + 1))^2 + H * (Nat.sqrt (Nat.floor (3 * N)) + 1)^2 := by
    have h2 : (∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), ∑ e ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), (2 * H * N / (d * e : ℝ))) ≤ 2 * H * N * (1 + Real.log (Nat.sqrt (Nat.floor (3 * N)) + 1))^2 := by
      have h2 : (∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), (1 : ℝ) / d) ≤ 1 + Real.log (Nat.sqrt (Nat.floor (3 * N)) + 1) := by
        convert harmonic_Icc_le ( Nat.sqrt ⌊3 * N⌋₊ + 1 ) using 1;
        norm_cast;
      convert mul_le_mul_of_nonneg_left ( pow_le_pow_left₀ ( Finset.sum_nonneg fun _ _ => by positivity ) h2 2 ) ( show ( 0 :ℝ ) ≤ 2 * H * N by positivity ) using 1 ; ring;
      simp +decide [ sq, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, Finset.sum_mul ];
    have h3 : (∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), ∑ e ∈ Finset.Icc 1 (Nat.sqrt (Nat.floor (3 * N)) + 1), (H / (Int.gcd d e : ℝ))) ≤ H * (Nat.sqrt (Nat.floor (3 * N)) + 1)^2 := by
      refine' le_trans ( Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => div_le_self ( by positivity ) ( mod_cast Nat.gcd_pos_of_pos_left _ <| Finset.mem_Icc.mp hi |>.1 ) ) _ ; norm_num ; ring_nf ; norm_cast;
    simpa only [ Finset.sum_add_distrib ] using add_le_add h2 h3;
  -- Apply the logarithmic bound and the gcd sum bound.
  have h3 : (1 + Real.log (Nat.sqrt (Nat.floor (3 * N)) + 1))^2 ≤ (10 * Real.log N)^2 := by
    gcongr;
    · exact add_nonneg zero_le_one ( Real.log_nonneg ( by linarith ) );
    · -- We'll use that $Real.log (Nat.sqrt (Nat.floor (3 * N)) + 1) \leq Real.log (3 * N)$ and $Real.log (3 * N) \leq Real.log N + Real.log 3$.
      have h_log_bound : Real.log (Nat.sqrt (Nat.floor (3 * N)) + 1) ≤ Real.log (3 * N) := by
        exact Real.log_le_log ( by positivity ) ( by nlinarith [ Nat.floor_le ( show 0 ≤ 3 * N by positivity ), show ( Nat.sqrt ⌊3 * N⌋₊ : ℝ ) ≤ Real.sqrt ( ⌊3 * N⌋₊ : ℝ ) by exact Real.le_sqrt_of_sq_le ( mod_cast Nat.sqrt_le' _ ), Real.mul_self_sqrt ( Nat.cast_nonneg ⌊3 * N⌋₊ ) ] );
      rw [ Real.log_mul ( by positivity ) ( by positivity ) ] at h_log_bound;
      linarith [ show Real.log 3 ≤ 2 * Real.log N by rw [ ← Real.log_rpow, Real.log_le_log_iff ] <;> norm_num <;> nlinarith, show Real.log N ≥ 1 / 2 by exact le_trans ( Real.log_two_gt_d9.le.trans' <| by norm_num ) <| Real.log_le_log ( by norm_num ) <| by linarith ];
  have h4 : (Nat.sqrt (Nat.floor (3 * N)) + 1)^2 ≤ 9 * N := by
    have := Nat.sqrt_le ( ⌊3 * N⌋₊ );
    rw [ Nat.le_floor_iff ( by positivity ) ] at this;
    norm_num at * ; nlinarith [ Real.sqrt_nonneg 3, Real.sq_sqrt zero_le_three ];
  have h5 : (H : ℝ) * (Nat.sqrt (Nat.floor (3 * N)) + 1)^2 ≤ (H : ℝ) * 9 * N := by
    simpa only [ mul_assoc ] using mul_le_mul_of_nonneg_left h4 <| by positivity;
  have h6 : (H : ℝ) * 9 * N ≤ (H : ℝ) * N * (Real.log N)^2 * 1000000000 / 100 := by
    have h6 : (Real.log N)^2 ≥ 1 / 100 := by
      exact le_trans ( by norm_num ) ( pow_le_pow_left₀ ( by positivity ) ( Real.log_two_gt_d9.le.trans ( Real.log_le_log ( by norm_num ) hN ) ) 2 );
    nlinarith only [ show ( H : ℝ ) ≥ 1 by norm_cast, show ( N : ℝ ) ≥ 2 by norm_cast, h6, mul_le_mul_of_nonneg_left h6 <| show ( 0 : ℝ ) ≤ H * N by positivity ];
  nlinarith [ show ( 0 : ℝ ) ≤ H * N by positivity ]

/-- The count of equal-product quadruples with close unequal sums:
`#{x,y,u,v ≥ 1 : N < xy = uv ≤ 2N, 0 < |x+y-u-v| < X}`. -/
noncomputable def equalProductCount (N X : ℝ) : ℕ :=
  (((Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ
      (Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * N⌋)).filter
    (fun q =>
      q.1 * q.2.1 = q.2.2.1 * q.2.2.2 ∧
      N < (q.1 * q.2.1 : ℤ) ∧ (q.1 * q.2.1 : ℤ) ≤ 2 * N ∧
      0 < |q.1 + q.2.1 - q.2.2.1 - q.2.2.2| ∧
      (|(q.1 + q.2.1 - q.2.2.1 - q.2.2.2 : ℤ)| : ℝ) < X)).card

/-! ### Helper counting lemmas for Lemma 4.2 -/

/-
Count of positive integers `≤ Z` (within `[1,Bz]`) is at most `Z`.
-/
theorem eqp_card_le_of_real_le (Bz : ℤ) (Z : ℝ) (hZ : 0 ≤ Z) :
    (((Finset.Icc (1 : ℤ) Bz).filter (fun m => (m : ℝ) ≤ Z)).card : ℝ) ≤ Z := by
  refine' le_trans ( Nat.cast_le.mpr <| Finset.card_le_card _ ) _;
  exact Finset.image ( fun m : ℤ => m : ℤ → ℝ ) ( Finset.Icc 1 ( ⌊Z⌋ ) );
  · simp +contextual [ Finset.subset_iff ];
    exact fun x n hn₁ hn₂ hn₃ hn₄ => ⟨ n, ⟨ hn₁, Int.le_floor.2 <| hn₃.symm ▸ hn₄ ⟩, hn₃ ⟩;
  · rw [ Finset.card_image_of_injective ] <;> norm_num [ Function.Injective ];
    exact Nat.floor_le hZ

/-
Count of positive integers `m` with `m² ≤ Mu` is at most `√Mu`.
-/
theorem eqp_card_sq_le (Bz : ℤ) (Mu : ℝ) (hMu : 0 ≤ Mu) :
    (((Finset.Icc (1 : ℤ) Bz).filter (fun m => (m : ℝ) ^ 2 ≤ Mu)).card : ℝ)
      ≤ Real.sqrt Mu := by
  have := @eqp_card_le_of_real_le Bz ( Real.sqrt Mu ) ( Real.sqrt_nonneg Mu );
  convert this using 3;
  ext; simp [Finset.inter_filter, Finset.mem_Icc];
  intro x hx₁ hx₂ hx₃; subst hx₃; rw [ Real.le_sqrt ( by positivity ) ] ;
  linarith

/-
Count of nonzero integers `d` with `|d| < Y` is at most `2Y`.
-/
theorem eqp_card_abs_lt (Bz : ℤ) (Y : ℝ) (hY : 0 ≤ Y) :
    (((Finset.Icc (-Bz) Bz).filter (fun d => 0 < |d| ∧ (|d| : ℝ) < Y)).card : ℝ)
      ≤ 2 * Y := by
  -- The set {d ∈ [-Bz, Bz] : 0 < |d| ∧ (|d|:ℝ) < Y} is a subset of {d ∈ [-Bz, Bz] : 0 < |d| ∧ (|d|:ℝ) ≤ Y}.
  have h_subset : Finset.filter (fun d : ℤ => 0 < |d| ∧ |(d : ℝ)| < Y) (Finset.Icc (-Bz) Bz) ⊆ Finset.image (fun d : ℤ => d) (Finset.Icc 1 (⌊Y⌋₊)) ∪ Finset.image (fun d : ℤ => -d) (Finset.Icc 1 (⌊Y⌋₊)) := by
    intro d hd; simp_all +decide [ abs_lt ] ;
    cases lt_or_gt_of_ne hd.2.1 <;> [ exact Or.inr ⟨ -d, ⟨ by linarith, by exact Int.le_of_lt_add_one <| by rw [ ← @Int.cast_lt ℝ ] ; push_cast ; linarith [ Nat.lt_floor_add_one Y ] ⟩, by linarith ⟩ ; exact Or.inl ⟨ by linarith, by exact Int.le_of_lt_add_one <| by rw [ ← @Int.cast_lt ℝ ] ; push_cast ; linarith [ Nat.lt_floor_add_one Y ] ⟩ ];
  convert le_trans ( Nat.cast_le.mpr <| Finset.card_le_card h_subset ) _ using 1;
  all_goals try infer_instance;
  · convert rfl;
    refine' Finset.card_bij ( fun x hx => x ) _ _ _ <;> aesop;
  · refine' le_trans ( Nat.cast_le.mpr <| Finset.card_union_le _ _ ) _ ; norm_num;
    rw [ Finset.card_image_of_injective ] <;> norm_num [ Function.Injective ] ; linarith [ Nat.floor_le hY ]

/-
Count of pairs `(g,w) ∈ [1,Bz]²` with `0 < |g-w| < Y` and `g·w ≤ Mu`
is at most `2·Y·√Mu`.  Proof: the map `(g,w) ↦ (g-w, min g w)` injects this set into
`{d : 0<|d|<Y} ×ˢ {m : m²≤Mu}`, whose cardinality is bounded via `eqp_card_abs_lt`
and `eqp_card_sq_le`.
-/
theorem eqp_count_gw (Bz : ℤ) (Y Mu : ℝ) (hY : 0 ≤ Y) (hMu : 0 ≤ Mu) :
    ((((Finset.Icc (1 : ℤ) Bz) ×ˢ (Finset.Icc (1 : ℤ) Bz)).filter
        (fun p => 0 < |p.1 - p.2| ∧ (|p.1 - p.2| : ℝ) < Y ∧
          ((p.1 * p.2 : ℤ) : ℝ) ≤ Mu)).card : ℝ)
      ≤ 2 * Y * Real.sqrt Mu := by
  -- Define the map φ : ℤ×ℤ → ℤ×ℤ by φ(g,w) = (g - w, min g w).
  set S := Finset.filter (fun p : ℤ × ℤ => 0 < |p.1 - p.2| ∧ |(p.1 - p.2 : ℝ)| < Y ∧ (p.1 * p.2 : ℤ) ≤ Mu) (Finset.Icc 1 Bz ×ˢ Finset.Icc 1 Bz)
  set D := Finset.filter (fun d : ℤ => 0 < |d| ∧ |(d : ℝ)| < Y) (Finset.Icc (-Bz) Bz)
  set Msq := Finset.filter (fun m : ℤ => (m : ℝ) ^ 2 ≤ Mu) (Finset.Icc 1 Bz);
  -- By definition of $S$, we know that every element $(g, w) \in S$ maps to a unique element $(d, m) \in D \times Msq$ under the map $\phi$.
  have h_inj : Finset.card S ≤ Finset.card (D ×ˢ Msq) := by
    have h_maps_to : ∀ p ∈ S, (p.1 - p.2, min p.1 p.2) ∈ D ×ˢ Msq := by
      simp +zetaDelta at *;
      intro a b ha hb ha' hb' hab hY hMu; refine' ⟨ ⟨ ⟨ by linarith, by linarith ⟩, hab, hY ⟩, ⟨ ⟨ ha, ha' ⟩, Or.inl hb ⟩, _ ⟩ ; cases le_total a b <;> simp_all +decide [ sq ] ;
      · exact le_trans ( mul_le_mul_of_nonneg_left ( mod_cast by linarith ) ( by positivity ) ) hMu;
      · nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ b ), ( by norm_cast : ( b : ℝ ) ≤ a ) ];
    have h_inj : ∀ p1 p2 : ℤ × ℤ, p1 ∈ S → p2 ∈ S → (p1.1 - p1.2, min p1.1 p1.2) = (p2.1 - p2.2, min p2.1 p2.2) → p1 = p2 := by
      grind;
    exact Finset.card_le_card ( show S.image ( fun p => ( p.1 - p.2, min p.1 p.2 ) ) ⊆ D ×ˢ Msq from Finset.image_subset_iff.mpr h_maps_to ) |> le_trans ( by rw [ Finset.card_image_of_injOn fun p hp q hq h => h_inj p q hp hq h ] );
  refine' le_trans ( Nat.cast_le.mpr h_inj ) _;
  convert mul_le_mul ( eqp_card_abs_lt Bz Y hY ) ( eqp_card_sq_le Bz Mu hMu ) ?_ ?_ using 1 <;> norm_num;
  · congr! 2; all_goals refine' Finset.card_bij ( fun x hx => x ) _ _ _ <;> aesop;
  · linarith

/-
The `(g,w)`-fiber bound.  For fixed `r,s ≥ 1`, the number of `(g,w) ∈ [1,Bz]²`
with `N < g·r·s·w ≤ 2N` and `0 < |(r-s)(g-w)| < X` is at most `2X·√(2N/(rs))`.
When `r = s` the set is empty.  When `r ≠ s`, `|r-s| ≥ 1`, so the conditions imply
`0 < |g-w| < X/|r-s| ≤ X` and `g·w ≤ 2N/(rs)`; apply `eqp_count_gw` with
`Y = X/|r-s|`, `Mu = 2N/(rs)` and use `Y ≤ X`.
-/
theorem eqp_fiber_bound (Bz : ℤ) (N X : ℝ) (hN : 2 ≤ N) (hX : 1 ≤ X)
    (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((((Finset.Icc (1 : ℤ) Bz) ×ˢ (Finset.Icc (1 : ℤ) Bz)).filter
        (fun p =>
          N < ((p.1 * r * s * p.2 : ℤ) : ℝ) ∧ ((p.1 * r * s * p.2 : ℤ) : ℝ) ≤ 2 * N ∧
          0 < |(r - s) * (p.1 - p.2)| ∧ (|(r - s) * (p.1 - p.2)| : ℝ) < X)).card : ℝ)
      ≤ 2 * X * Real.sqrt (2 * N / ((r * s : ℤ) : ℝ)) := by
  -- Apply the `eqp_count_gw` lemma with `Y = X / |r - s|` and `Mu = 2 * N / (r * s)`.
  have h_apply_eqp_count_gw : (Finset.card (Finset.filter (fun p : ℤ × ℤ => 0 < |p.1 - p.2| ∧ (|p.1 - p.2| : ℝ) < X / |(r - s : ℝ)| ∧ ((p.1 * p.2 : ℤ) : ℝ) ≤ 2 * N / (r * s)) (Finset.Icc 1 Bz ×ˢ Finset.Icc 1 Bz))) ≤ 2 * (X / |(r - s : ℝ)|) * Real.sqrt (2 * N / (r * s)) := by
    convert eqp_count_gw Bz ( X / |( r - s : ℝ )| ) ( 2 * N / ( r * s ) ) _ _ using  1 ; positivity;
    positivity;
  refine le_trans ?_ ( h_apply_eqp_count_gw.trans ?_ );
  · refine' Nat.cast_le.mpr ( Finset.card_mono _ );
    intro p hp; simp_all +decide [ abs_mul, mul_assoc, mul_comm, mul_left_comm ] ;
    exact ⟨ by aesop_cat, by rw [ lt_div_iff₀ ( abs_pos.mpr <| sub_ne_zero.mpr <| by norm_cast; aesop_cat ) ] ; linarith, by rw [ le_div_iff₀ <| by positivity ] ; linarith ⟩;
  · by_cases h : r = s <;> simp_all +decide [ abs_of_nonneg, sub_eq_zero ];
    · positivity;
    · exact mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left ( div_le_self ( by positivity ) ( mod_cast abs_pos.mpr ( sub_ne_zero.mpr h ) ) ) zero_le_two ) ( Real.sqrt_nonneg _ )

/-
The `(g,w)`-fiber is empty when `2N < r·s` (since `g,w ≥ 1` force `r·s ≤ g·r·s·w ≤ 2N`).
-/
theorem eqp_fiber_zero (Bz : ℤ) (N X : ℝ) (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hrs : 2 * N < ((r * s : ℤ) : ℝ)) :
    (((Finset.Icc (1 : ℤ) Bz) ×ˢ (Finset.Icc (1 : ℤ) Bz)).filter
        (fun p =>
          N < ((p.1 * r * s * p.2 : ℤ) : ℝ) ∧ ((p.1 * r * s * p.2 : ℤ) : ℝ) ≤ 2 * N ∧
          0 < |(r - s) * (p.1 - p.2)| ∧ (|(r - s) * (p.1 - p.2)| : ℝ) < X)).card = 0 := by
  contrapose! hrs;
  obtain ⟨ p, hp ⟩ := Finset.card_pos.mp ( Nat.pos_of_ne_zero hrs ) ; norm_num at *;
  nlinarith [ show ( p.1 : ℝ ) * p.2 ≥ 1 by norm_cast; nlinarith ]

/-
`∑_{s ∈ [1,Bz], s ≤ M} 1/√s ≤ 2√M`.
-/
theorem eqp_sum_inv_sqrt_le (Bz : ℤ) (M : ℝ) (hM : 0 ≤ M) :
    (∑ s ∈ (Finset.Icc (1 : ℤ) Bz).filter (fun s => (s : ℝ) ≤ M),
        1 / Real.sqrt (s : ℝ)) ≤ 2 * Real.sqrt M := by
  refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg _ _ ) _;
  exact Finset.image ( fun n : ℕ => n : ℕ → ℝ ) ( Finset.Icc 1 ( Nat.floor M ) );
  · simp +decide [ Finset.subset_iff ];
    rintro x n hn₁ hn₂ rfl hx; exact ⟨ n.natAbs, ⟨ by linarith [ abs_of_nonneg ( by linarith : 0 ≤ n ) ], Nat.le_floor <| by simpa [ abs_of_nonneg ( by linarith : 0 ≤ n ) ] using hx ⟩, by simp +decide [ abs_of_nonneg ( by linarith : 0 ≤ n ) ] ⟩ ;
  · exact fun _ _ _ => by positivity;
  · -- We'll use the fact that $\sum_{s=1}^{n} \frac{1}{\sqrt{s}} \leq 2\sqrt{n}$ for any $n \geq 1$.
    have h_sum_bound : ∀ n : ℕ, 1 ≤ n → (∑ s ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt s) ≤ 2 * Real.sqrt n := by
      intro n hn; induction' hn with n hn ih <;> norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
      nlinarith [ sq_nonneg ( Real.sqrt n - Real.sqrt ( n + 1 ) ), Real.mul_self_sqrt ( show ( n:ℝ ) ≥ 0 by positivity ), Real.mul_self_sqrt ( show ( n + 1:ℝ ) ≥ 0 by positivity ), inv_pos.mpr ( Real.sqrt_pos.mpr ( show ( n + 1:ℝ ) > 0 by positivity ) ), mul_inv_cancel₀ ( ne_of_gt ( Real.sqrt_pos.mpr ( show ( n + 1:ℝ ) > 0 by positivity ) ) ) ];
    by_cases hM1 : 1 ≤ ⌊M⌋₊ <;> simp_all +decide [ Finset.sum_image ];
    exact le_trans ( h_sum_bound _ <| Nat.floor_pos.mpr hM1 ) <| mul_le_mul_of_nonneg_left ( Real.sqrt_le_sqrt <| Nat.floor_le hM ) zero_le_two

/-
Harmonic bound `∑_{r ∈ [1,Bz]} 1/r ≤ 1 + log Bz`.
-/
theorem eqp_sum_inv_le (Bz : ℤ) (hBz : 1 ≤ Bz) :
    (∑ r ∈ Finset.Icc (1 : ℤ) Bz, 1 / (r : ℝ)) ≤ 1 + Real.log (Bz : ℝ) := by
  -- Reindex the integer interval Icc (1:ℤ) Bz to a natural-number sum: there is a bijection with Finset.Icc 1 (Bz.toNat).
  have h_bij : Finset.Icc 1 Bz = Finset.image (fun k : ℕ => k : ℕ → ℤ) (Finset.Icc 1 (Int.toNat Bz)) := by
    ext ( _ | k ) <;> norm_num; all_goals grind;
  convert harmonic_floor_le_one_add_log ( Bz.toNat : ℝ ) _ |> le_trans _ using 1;
  · cases Bz <;> aesop;
  · rw [ h_bij, Finset.sum_image ] <;> norm_num [ harmonic_eq_sum_Icc ];
  · exact_mod_cast by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ Bz ) ] ;

/-
Hyperbola sum `∑_{(r,s) : rs ≤ K} √(K/(rs)) ≤ 2K(1+log K)`.
Proof: `√(K/(rs)) = √K/√(rs)`; summing first over `s` gives, for fixed `r`,
`√(K/r)·∑_{s≤K/r}1/√s ≤ √(K/r)·2√(K/r) = 2K/r` (using `eqp_sum_inv_sqrt_le`);
then `∑_r 2K/r ≤ 2K(1+log Bz) ≤ 2K(1+log K)` (using `eqp_sum_inv_le`).
-/
theorem eqp_sum_sqrt_hyperbola (Bz : ℤ) (K : ℝ) (hK : 2 ≤ K) (hBz : 1 ≤ Bz)
    (hBzK : (Bz : ℝ) ≤ K) :
    (∑ p ∈ ((Finset.Icc (1 : ℤ) Bz) ×ˢ (Finset.Icc (1 : ℤ) Bz)).filter
        (fun p => ((p.1 * p.2 : ℤ) : ℝ) ≤ K),
        Real.sqrt (K / ((p.1 * p.2 : ℤ) : ℝ))) ≤ 2 * K * (1 + Real.log K) := by
  -- Apply the inequality from `eqp_sum_inv_sqrt_le` to the inner sum.
  have h_inner_sum : ∀ r ∈ Finset.Icc (1 : ℤ) Bz, (∑ s ∈ Finset.Icc (1 : ℤ) Bz, if (r * s : ℝ) ≤ K then Real.sqrt (K / (r * s : ℝ)) else 0) ≤ 2 * K / (r : ℝ) := by
    intro r hr
    have h_inner_sum : (∑ s ∈ Finset.Icc (1 : ℤ) Bz, if (r * s : ℝ) ≤ K then (1 : ℝ) / Real.sqrt (s : ℝ) else 0) ≤ 2 * Real.sqrt (K / (r : ℝ)) := by
      have := @eqp_sum_inv_sqrt_le Bz ( K / r ) ?_;
      · convert this using 1;
        simp +decide [ Finset.sum_filter, mul_comm, le_div_iff₀ ( show 0 < ( r : ℝ ) by norm_cast; linarith [ Finset.mem_Icc.mp hr ] ) ];
      · exact div_nonneg ( by positivity ) ( by norm_cast; linarith [ Finset.mem_Icc.mp hr ] );
    convert mul_le_mul_of_nonneg_left h_inner_sum ( Real.sqrt_nonneg ( K / r ) ) using 1;
    · rw [ Finset.mul_sum _ _ _ ] ; refine' Finset.sum_congr rfl fun x hx => _ ; split_ifs <;> ring ;
      rw [ Real.sqrt_mul ( by exact mul_nonneg ( by positivity ) ( inv_nonneg.mpr ( by norm_cast; linarith [ Finset.mem_Icc.mp hr ] ) ) ), Real.sqrt_inv ];
    · ring;
      rw [ Real.sq_sqrt ( mul_nonneg ( by positivity ) ( inv_nonneg.mpr ( by norm_cast; linarith [ Finset.mem_Icc.mp hr ] ) ) ) ];
  convert le_trans ( Finset.sum_le_sum h_inner_sum ) _ using 1;
  · rw [ Finset.sum_filter, Finset.sum_product ] ; norm_cast;
  · have h_sum_inv : (∑ r ∈ Finset.Icc (1 : ℤ) Bz, (1 : ℝ) / r) ≤ 1 + Real.log (Bz : ℝ) := by
      convert eqp_sum_inv_le Bz hBz using 1;
    simp_all +decide [ div_eq_mul_inv, Finset.mul_sum _ _ _ ];
    rw [ ← Finset.mul_sum _ _ _ ] ; exact mul_le_mul_of_nonneg_left ( h_sum_inv.trans ( by gcongr ) ) ( by positivity )

/-- The tuple count: quadruples `(r,s,g,w) ∈ [1,⌊2N⌋]⁴` with `N < grsw ≤ 2N` and
`0 < |(r-s)(g-w)| < X`.  Each equal-product quadruple injects here via the gcd
parametrization, so this bounds `equalProductCount`. -/
noncomputable def tupleCount (N X : ℝ) : ℕ :=
  (((Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ
      (Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * N⌋)).filter
    (fun q =>
      N < ((q.2.2.1 * q.1 * q.2.1 * q.2.2.2 : ℤ) : ℝ) ∧
      ((q.2.2.1 * q.1 * q.2.1 * q.2.2.2 : ℤ) : ℝ) ≤ 2 * N ∧
      0 < |(q.1 - q.2.1) * (q.2.2.1 - q.2.2.2)| ∧
      (|(q.1 - q.2.1) * (q.2.2.1 - q.2.2.2)| : ℝ) < X)).card

/-
The gcd parametrization injection: `equalProductCount ≤ tupleCount`.
Map `(x,y,u,v) ↦ (r,s,g,w) = (x/G, u/G, G, v·G/x)` where `G = gcd(x,u)`.
Its left inverse is `(r,s,g,w) ↦ (g·r, s·w, g·s, r·w)`: indeed `g·r = x`, `g·s = u`
(as `G ∣ x`, `G ∣ u`), and `s·w = y`, `r·w = v` (as `x ∣ v·G`, from `r ∣ v` which
follows from `r·y = s·v` with `gcd(r,s)=1`).  Under these identities the product
`grsw = xy` and `(r-s)(g-w) = x+y-u-v`, so the filter conditions transfer, and all
four coordinates lie in `[1,⌊2N⌋]`.
-/
theorem eqp_count_le_tuples (N X : ℝ) (hN : 2 ≤ N) :
    (equalProductCount N X : ℝ) ≤ (tupleCount N X : ℝ) := by
  refine' Nat.cast_le.mpr ( Finset.card_le_card_of_injOn _ _ _ );
  use fun q => ( q.1 / Int.gcd q.1 q.2.2.1, q.2.2.1 / Int.gcd q.1 q.2.2.1, Int.gcd q.1 q.2.2.1, q.2.2.2 * Int.gcd q.1 q.2.2.1 / q.1 );
  · intro q hq;
    simp_all +decide [ Finset.mem_filter, Finset.mem_product ];
    refine' ⟨ _, _, _, _, _ ⟩;
    · refine' ⟨ ⟨ _, _ ⟩, ⟨ _, _ ⟩, ⟨ _, _ ⟩, _, _ ⟩;
      any_goals nlinarith [ Int.ediv_mul_cancel ( Int.gcd_dvd_left q.1 q.2.2.1 ), Int.ediv_mul_cancel ( Int.gcd_dvd_right q.1 q.2.2.1 ), Int.gcd_pos_of_ne_zero_left q.2.2.1 ( by linarith : q.1 ≠ 0 ) ];
      · exact le_trans ( Int.le_of_dvd ( by linarith ) ( Int.gcd_dvd_left _ _ ) ) hq.1.1.2;
      · refine' Int.le_ediv_of_mul_le ( by linarith ) _;
        have h_div : q.1 ∣ q.2.2.2 * Int.gcd q.1 q.2.2.1 := by
          have h_eq : q.1 * q.2.1 = q.2.2.1 * q.2.2.2 := hq.right.left
          rw [ Int.gcd_eq_gcd_ab ];
          rw [ mul_add, mul_left_comm ];
          exact dvd_add ( dvd_mul_right _ _ ) ( by exact ⟨ q.2.1 * q.1.gcdB q.2.2.1, by linear_combination' h_eq.symm * q.1.gcdB q.2.2.1 ⟩ );
        exact Int.le_of_dvd ( mul_pos ( by linarith ) ( Int.natCast_pos.mpr ( Int.gcd_pos_of_ne_zero_left _ ( by linarith ) ) ) ) ( by simpa using h_div );
      · refine' Int.ediv_le_of_le_mul _ _;
        · linarith;
        · exact mul_le_mul ( by linarith ) ( Int.le_of_dvd ( by linarith ) ( Int.gcd_dvd_left _ _ ) ) ( by positivity ) ( by linarith );
    · convert hq.2.2.1 using 1;
      rw [ Int.cast_div, Int.cast_div, Int.cast_div ] <;> norm_num;
      any_goals intro h; linarith;
      · field_simp;
        rw [ div_eq_iff ( by norm_cast; exact mul_ne_zero ( by norm_cast; exact ne_of_gt ( Int.gcd_pos_of_ne_zero_left _ ( by linarith ) ) ) ( by norm_cast; linarith ) ) ] ; norm_cast ; rw [ hq.2.1 ] ; ring;
      · rw [ ← Int.dvd_natAbs ];
        norm_num [ Int.natAbs_mul, Nat.gcd_mul_left ];
        rw [ abs_of_nonneg ( by linarith ) ];
        rw [ Int.gcd_eq_gcd_ab ];
        exact ⟨ q.2.2.2 * Int.gcdA q.1 q.2.2.1 + q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 / q.1, by nlinarith [ Int.ediv_mul_cancel ( show q.1 ∣ q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 from dvd_mul_of_dvd_left ( by exact ⟨ q.2.1, by linarith ⟩ ) _ ) ] ⟩;
      · exact Int.gcd_dvd_right _ _;
      · exact Int.gcd_dvd_left _ _;
    · convert hq.2.2.2.1 using 1;
      rw [ Int.cast_div, Int.cast_div, Int.cast_div ] <;> norm_num;
      any_goals intro h; linarith;
      · rw [ mul_div_cancel₀ ] <;> norm_cast <;> norm_num [ Int.gcd_eq_zero_iff ];
        · simp +decide [ Rat.mkRat_eq_div, Rat.divInt_eq_div, mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( show 0 < q.1 from by linarith ), ne_of_gt ( show 0 < q.2.2.1 from by linarith ) ];
          rw [ div_mul_div_comm, div_eq_iff ] <;> norm_cast <;> nlinarith [ Int.gcd_pos_of_ne_zero_left q.2.2.1 ( by linarith : q.1 ≠ 0 ) ];
        · grind;
      · rw [ Int.gcd_eq_gcd_ab ];
        exact ⟨ q.2.2.2 * Int.gcdA q.1 q.2.2.1 + q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 / q.1, by nlinarith [ Int.ediv_mul_cancel ( show q.1 ∣ q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 from dvd_mul_of_dvd_left ( by exact ⟨ q.2.1, by linarith ⟩ ) _ ) ] ⟩;
      · exact Int.gcd_dvd_right _ _;
      · exact Int.gcd_dvd_left _ _;
    · refine' mul_pos _ _;
      · contrapose! hq; simp_all +decide [ abs_eq_zero ];
        intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; rw [ sub_eq_zero ] at hq;
        have := Int.ediv_mul_cancel ( Int.gcd_dvd_left q.1 q.2.2.1 ) ; have := Int.ediv_mul_cancel ( Int.gcd_dvd_right q.1 q.2.2.1 ) ; aesop;
      · rw [ abs_eq_max_neg ] ; norm_num;
        rw [ Int.ediv_eq_iff_eq_mul_left ];
        · intro h; simp_all +decide [ mul_comm ] ;
          cases h <;> simp_all +decide [ ne_of_gt ];
          exact hq.2.2.2.2.1 ( by nlinarith );
        · linarith;
        · rw [ Int.gcd_eq_gcd_ab ];
          exact ⟨ q.2.2.2 * Int.gcdA q.1 q.2.2.1 + q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 / q.1, by nlinarith [ Int.ediv_mul_cancel ( show q.1 ∣ q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 from dvd_mul_of_dvd_left ( by exact ⟨ q.2.1, by linarith ⟩ ) _ ) ] ⟩;
    · convert hq.2.2.2.2.2 using 1;
      rw [ ← abs_mul ] ; ring;
      rw [ Int.cast_div ( Int.gcd_dvd_left _ _ ), Int.cast_div ( Int.gcd_dvd_right _ _ ) ] <;> norm_num;
      · rw [ Int.cast_div ] <;> norm_num;
        · field_simp;
          rw [ mul_div_cancel_left₀ _ ( by norm_cast; exact ne_of_gt ( Int.gcd_pos_of_ne_zero_left _ ( by linarith ) ) ) ] ; rw [ show ( q.2.1 : ℝ ) = q.2.2.1 * q.2.2.2 / q.1 by rw [ eq_div_iff ( by norm_cast; linarith ) ] ; norm_cast; linarith ] ; ring;
          rw [ mul_right_comm, mul_inv_cancel₀ ( by norm_cast; linarith ), one_mul ];
        · rw [ Int.gcd_eq_gcd_ab ];
          exact ⟨ q.2.2.2 * Int.gcdA q.1 q.2.2.1 + q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 / q.1, by nlinarith [ Int.ediv_mul_cancel ( show q.1 ∣ q.2.2.1 * q.2.2.2 * Int.gcdB q.1 q.2.2.1 from dvd_mul_of_dvd_left ( by exact ⟨ q.2.1, by linarith ⟩ ) _ ) ] ⟩;
        · linarith;
      · aesop;
      · aesop;
  · intro q hq q' hq' h_eq; simp_all +decide [ Set.InjOn ] ;
    have h_eq1 : q.1 = q'.1 := by
      have := Int.ediv_mul_cancel ( Int.gcd_dvd_left q.1 q.2.2.1 ) ; have := Int.ediv_mul_cancel ( Int.gcd_dvd_left q'.1 q'.2.2.1 ) ; aesop;
    have h_eq2 : q.2.2.1 = q'.2.2.1 := by
      have := Int.ediv_mul_cancel ( Int.gcd_dvd_right q.1 q.2.2.1 ) ; have := Int.ediv_mul_cancel ( Int.gcd_dvd_right q'.1 q'.2.2.1 ) ; aesop;
    have h_eq3 : q.2.2.2 = q'.2.2.2 := by
      simp_all +decide [ Int.gcd_eq_natAbs ];
      rw [ Int.ediv_eq_iff_eq_mul_left ] at h_eq <;> norm_cast at *;
      · rw [ Int.ediv_mul_cancel ] at h_eq;
        · exact mul_right_cancel₀ ( Nat.cast_ne_zero.mpr ( Nat.ne_of_gt ( Nat.gcd_pos_of_pos_left _ ( Int.natAbs_pos.mpr ( by linarith ) ) ) ) ) h_eq;
        · rw [ ← Int.natAbs_dvd_natAbs ] at *;
          simp +decide [ Int.natAbs_mul, Nat.gcd_dvd_left, Nat.gcd_dvd_right ];
          rw [ ← Nat.gcd_mul_left ];
          refine' Nat.dvd_gcd ( dvd_mul_left _ _ ) _;
          rw [ ← Int.natAbs_mul ];
          exact Int.natAbs_dvd_natAbs.mpr ( by exact ⟨ q'.2.1, by linarith ⟩ );
      · linarith;
      · rw [ ← Int.natAbs_dvd_natAbs, Int.natAbs_mul ] at *;
        simp +zetaDelta at *;
        rw [ ← Nat.gcd_mul_left ];
        refine' Nat.dvd_gcd ( dvd_mul_left _ _ ) _;
        rw [ ← Int.natAbs_mul ];
        exact Int.natAbs_dvd_natAbs.mpr ( by exact ⟨ q.2.1, by linarith ⟩ )
    have h_eq4 : q.2.1 = q'.2.1 := by
      nlinarith [ show 0 < q.1 by linarith ]
    aesop

/-
`tupleCount ≤ 8·X·N·(1+log(2N))`.
Write `tupleCount` as `∑_{(r,s) ∈ [1,⌊2N⌋]²}` of the `(g,w)`-fiber cardinality
(`Finset.card_eq_sum_card_fiberwise` along `q ↦ (r,s)`).  Fibers with `rs > 2N`
vanish (`eqp_fiber_zero`), so the sum is over `rs ≤ 2N`; bound each by
`2X·√(2N/(rs))` (`eqp_fiber_bound`) and apply `eqp_sum_sqrt_hyperbola` with `K=2N`.
-/
theorem eqp_tuple_le (N X : ℝ) (hN : 2 ≤ N) (hX : 1 ≤ X) :
    (tupleCount N X : ℝ) ≤ 8 * X * N * (1 + Real.log (2 * N)) := by
  set Bz := ⌊2 * N⌋ with hBz_def
  have hBz_ge_1 : 1 ≤ Bz := by
    exact Int.floor_pos.mpr ( by linarith )
  have hBz_le_2N : (Bz : ℝ) ≤ 2 * N := by
    exact Int.floor_le _;
  -- By definition of `tupleCount`, we can write it as a sum over pairs `(r, s)` of the cardinality of the corresponding `(g, w)`-fiber.
  have h_tupleCount_sum : (tupleCount N X : ℝ) = ∑ rs ∈ Finset.product (Finset.Icc 1 Bz) (Finset.Icc 1 Bz), (Finset.filter (fun p : ℤ × ℤ => N < (p.1 * rs.1 * rs.2 * p.2 : ℝ) ∧ (p.1 * rs.1 * rs.2 * p.2 : ℝ) ≤ 2 * N ∧ 0 < |(rs.1 - rs.2) * (p.1 - p.2)| ∧ (|(rs.1 - rs.2) * (p.1 - p.2)| : ℝ) < X) (Finset.product (Finset.Icc 1 Bz) (Finset.Icc 1 Bz))).card := by
    rw [ tupleCount ];
    simp +zetaDelta at *;
    rw_mod_cast [ Finset.card_filter ];
    simp +decide only [Finset.sum_product, Finset.card_filter];
  -- Apply the bound from `eqp_fiber_bound` to each term in the sum.
  have h_bound : ∀ rs ∈ Finset.product (Finset.Icc 1 Bz) (Finset.Icc 1 Bz), (Finset.filter (fun p : ℤ × ℤ => N < (p.1 * rs.1 * rs.2 * p.2 : ℝ) ∧ (p.1 * rs.1 * rs.2 * p.2 : ℝ) ≤ 2 * N ∧ 0 < |(rs.1 - rs.2) * (p.1 - p.2)| ∧ (|(rs.1 - rs.2) * (p.1 - p.2)| : ℝ) < X) (Finset.product (Finset.Icc 1 Bz) (Finset.Icc 1 Bz))).card ≤ 2 * X * Real.sqrt (2 * N / ((rs.1 * rs.2 : ℤ) : ℝ)) * (if (rs.1 * rs.2 : ℝ) ≤ 2 * N then 1 else 0) := by
    intro rs hrs
    by_cases h_rs : (rs.1 * rs.2 : ℝ) ≤ 2 * N;
    · convert eqp_fiber_bound Bz N X hN hX rs.1 rs.2 ( Finset.mem_Icc.mp ( Finset.mem_product.mp hrs |>.1 ) |>.1 ) ( Finset.mem_Icc.mp ( Finset.mem_product.mp hrs |>.2 ) |>.1 ) using 1 ; aesop;
      rw [ if_pos h_rs, mul_one ];
    · rw [ if_neg h_rs ] ; norm_num;
      intro a b ha hb ha' hb' hab hba hpos; nlinarith [ show ( a : ℝ ) * b ≥ 1 by exact_mod_cast one_le_mul_of_one_le_of_one_le ha ha' ] ;
  -- Apply the bound from `eqp_sum_sqrt_hyperbola` to the sum.
  have h_sum_bound : ∑ rs ∈ Finset.filter (fun rs => (rs.1 * rs.2 : ℝ) ≤ 2 * N) (Finset.product (Finset.Icc 1 Bz) (Finset.Icc 1 Bz)), Real.sqrt (2 * N / ((rs.1 * rs.2 : ℤ) : ℝ)) ≤ 2 * (2 * N) * (1 + Real.log (2 * N)) := by
    convert eqp_sum_sqrt_hyperbola Bz ( 2 * N ) ( by linarith ) hBz_ge_1 hBz_le_2N using 1;
    norm_cast;
  convert le_trans ( Finset.sum_le_sum h_bound ) _ using 1;
  · exact_mod_cast h_tupleCount_sum;
  · convert mul_le_mul_of_nonneg_left h_sum_bound ( show 0 ≤ 2 * X by positivity ) using 1 <;> norm_num [ Finset.sum_ite ] ; ring;
    · simp +decide only [mul_assoc, Finset.mul_sum _ _ _, Finset.sum_mul];
    · ring

/-
`8(1 + log 2N) ≤ C (log N)²` uniformly for `N ≥ 2`, for some absolute `C`.
-/
theorem eqp_log_const :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 2 ≤ N → 8 * (1 + Real.log (2 * N)) ≤ C * (Real.log N) ^ 2 := by
  use 64 * Real.log 2 + 64;
  refine' ⟨ by positivity, fun N hN => _ ⟩;
  rw [ Real.log_mul ( by positivity ) ( by positivity ) ];
  have := Real.log_two_gt_d9 ; norm_num at * ; nlinarith [ Real.log_le_log ( by positivity ) hN, Real.log_le_sub_one_of_pos zero_lt_two, pow_two_nonneg ( Real.log N - 1 ) ]

/-- **Lemma 4.2 (Equal products with close, unequal sums).** Uniformly for `X ≥ 1`,
`#{x,y,u,v ≥ 1 : N < xy = uv ≤ 2N, 0 < |x+y-u-v| < X} ≪ XN(log N)²`. -/
theorem equal_product_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N X : ℝ), 2 ≤ N → 1 ≤ X →
      (equalProductCount N X : ℝ) ≤ C * X * N * (Real.log N) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := eqp_log_const
  refine ⟨C, hCpos, ?_⟩
  intro N X hN hX
  have h1 : (equalProductCount N X : ℝ) ≤ (tupleCount N X : ℝ) := eqp_count_le_tuples N X hN
  have h2 : (tupleCount N X : ℝ) ≤ 8 * X * N * (1 + Real.log (2 * N)) := eqp_tuple_le N X hN hX
  have h3 : 8 * (1 + Real.log (2 * N)) ≤ C * (Real.log N) ^ 2 := hC N hN
  have hXN : (0 : ℝ) ≤ X * N := by positivity
  calc (equalProductCount N X : ℝ) ≤ 8 * X * N * (1 + Real.log (2 * N)) := h1.trans h2
    _ = (X * N) * (8 * (1 + Real.log (2 * N))) := by ring
    _ ≤ (X * N) * (C * (Real.log N) ^ 2) := by
        exact mul_le_mul_of_nonneg_left h3 hXN
    _ = C * X * N * (Real.log N) ^ 2 := by ring

end NearCollisions

/-! ## NCDioph -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

/-!
# Lemma 5.1: Dirichlet denominator bounded away from zero

We prove `DiophApprox α` (the conclusion of Lemma 5.1) from the hypothesis that
`α` has *finite irrationality exponent*, expressed faithfully as: there are
`ρ > 1`, `c₁ > 0` with `c₁ k^{-ρ} ≤ |kα - m|` for all integers `m` and all
`k ≥ 1` (equivalently `|α - m/k| ≥ c₁ k^{-(ρ+1)}`).
-/

/-
**Lemma 5.1 (Dirichlet denominator bounded away from zero).** If `α > 0` is
irrational with finite irrationality exponent (the lower bound `hexp`), then the
Diophantine approximation data `DiophApprox α` holds.
-/
theorem diophApprox_of_finite_exponent (α : ℝ) (hα : 0 < α) (hαirr : Irrational α)
    (ρ c1 : ℝ) (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    DiophApprox α := by
  refine' ⟨ c1 ^ ( 1 / ρ ), 1 / ρ, Max.max 2 ( 2 / α + 1 ), _, _, _, _, _ ⟩ <;> norm_num;
  · positivity;
  · positivity;
  · exact inv_lt_one_of_one_lt₀ hρ;
  · intro M hM₁ hM₂
    obtain ⟨j, k, hk₁, hk₂, hk₃⟩ : ∃ j k : ℤ, 0 < k ∧ k ≤ ⌊M⌋₊ ∧ |(k : ℝ) * α - j| ≤ 1 / (⌊M⌋₊ + 1) := by
      convert Real.exists_int_int_abs_mul_sub_le α ( show 0 < ⌊M⌋₊ by exact Nat.floor_pos.mpr ( by linarith ) ) using 1;
    -- Set d = gcd(k, j) and let Q = k/d and P = j/d.
    obtain ⟨d, Q, P, hd, hQ, hP⟩ : ∃ d Q P : ℤ, 0 < d ∧ k = d * Q ∧ j = d * P ∧ Int.gcd Q P = 1 := by
      exact ⟨ Int.gcd k j, k / Int.gcd k j, j / Int.gcd k j, by positivity, by rw [ Int.mul_ediv_cancel' ( Int.gcd_dvd_left _ _ ) ], by rw [ Int.mul_ediv_cancel' ( Int.gcd_dvd_right _ _ ) ], by rw [ Int.gcd_div ( Int.gcd_dvd_left _ _ ) ( Int.gcd_dvd_right _ _ ), Int.natAbs_natCast, Nat.div_self ( Int.gcd_pos_of_ne_zero_left _ hk₁.ne' ) ] ⟩;
    refine' ⟨ P, Q, _, _, _, _, _ ⟩;
    · exact Int.isCoprime_iff_gcd_eq_one.mpr ( by rw [ Int.gcd_comm ] ; aesop );
    · nlinarith;
    · nlinarith [ show ( k : ℝ ) ≤ ⌊M⌋₊ by exact_mod_cast hk₂, Nat.floor_le ( show 0 ≤ M by linarith ), show ( d : ℝ ) ≥ 1 by exact_mod_cast hd, show ( k : ℝ ) = d * Q by exact_mod_cast hQ ];
    · -- Substitute $k = dQ$ and $j = dP$ into the inequality $|k\alpha - j| \leq 1 / (\lfloor M \rfloor + 1)$.
      have h_sub : |(d * Q : ℝ) * α - (d * P : ℝ)| ≤ 1 / (⌊M⌋₊ + 1) := by
        aesop;
      -- Divide both sides of the inequality by $d$.
      have h_div : |(Q : ℝ) * α - P| ≤ 1 / (d * (⌊M⌋₊ + 1)) := by
        rw [ le_div_iff₀ ] at * <;> try positivity;
        convert h_sub using 1 ; rw [ show ( d : ℝ ) * Q * α - d * P = d * ( Q * α - P ) by ring ] ; rw [ abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ d ) ] ; ring;
      refine' le_trans h_div _;
      rw [ inv_eq_one_div, div_le_div_iff₀ ] <;> nlinarith [ show ( d : ℝ ) ≥ 1 by exact_mod_cast hd, show ( ⌊M⌋₊ : ℝ ) ≥ 1 by exact_mod_cast Nat.floor_pos.mpr ( by linarith ), Nat.lt_floor_add_one M ];
    · constructor;
      · have hQ_ge_c1M : (Q : ℝ) ^ ρ ≥ c1 * M := by
          have hQ_ge_c1M : c1 * (Q : ℝ) ^ (-ρ) ≤ 1 / M := by
            have hQ_ge_c1M : c1 * (Q : ℝ) ^ (-ρ) ≤ |(Q : ℝ) * α - P| := by
              convert hexp P Q ( by nlinarith ) using 1;
            have hQ_ge_c1M : |(Q : ℝ) * α - P| ≤ 1 / (⌊M⌋₊ + 1) := by
              simp_all +decide [ abs_mul, mul_assoc, mul_comm, mul_left_comm ];
              rw [ abs_le ] at *;
              constructor <;> nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ d ), mul_inv_cancel₀ ( by positivity : ( ⌊M⌋₊ + 1 : ℝ ) ≠ 0 ) ];
            exact le_trans ‹_› ( hQ_ge_c1M.trans ( one_div_le_one_div_of_le ( by positivity ) ( by linarith [ Nat.lt_floor_add_one M ] ) ) );
          rw [ Real.rpow_neg ( by norm_cast; nlinarith ) ] at hQ_ge_c1M;
          rw [ le_div_iff₀ ] at hQ_ge_c1M <;> try linarith;
          nlinarith [ show 0 < ( Q : ℝ ) ^ ρ by exact Real.rpow_pos_of_pos ( by norm_cast; nlinarith ) _, mul_inv_cancel₀ ( show ( Q : ℝ ) ^ ρ ≠ 0 by exact ne_of_gt ( Real.rpow_pos_of_pos ( by norm_cast; nlinarith ) _ ) ) ];
        rw [ ← Real.mul_rpow ( by positivity ) ( by positivity ) ];
        exact le_trans ( Real.rpow_le_rpow ( by positivity ) hQ_ge_c1M ( by positivity ) ) ( by rw [ ← Real.rpow_mul ( by norm_cast; nlinarith ), mul_inv_cancel₀ ( by positivity ), Real.rpow_one ] );
      · -- Since $|(Q : ℝ) * α - P| ≤ M⁻¹$ and $M ≥ 2$, we have $|(Q : ℝ) * α - P| < α$.
        have h_abs_lt_alpha : |(Q : ℝ) * α - P| < α := by
          have h_abs_lt_alpha : |(Q : ℝ) * α - P| ≤ 1 / (⌊M⌋₊ + 1) := by
            simp_all +decide [ mul_assoc, mul_comm, mul_left_comm ];
            rw [ abs_le ] at *;
            constructor <;> nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ d ), inv_mul_cancel₀ ( by positivity : ( ⌊M⌋₊ : ℝ ) + 1 ≠ 0 ) ];
          exact h_abs_lt_alpha.trans_lt ( by rw [ div_lt_iff₀ ] <;> nlinarith [ Nat.lt_floor_add_one M, mul_div_cancel₀ 2 hα.ne' ] );
        exact_mod_cast ( by nlinarith [ abs_lt.mp h_abs_lt_alpha, show ( Q : ℝ ) ≥ 1 by norm_cast; nlinarith ] : ( 0 : ℝ ) < P )

end NearCollisions

/-! ## NCLargeBlock -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-
Residue-class partition of an integer interval modulo `Q ≥ 1`:
`∑_{b ∈ (lo,hi]} f b = ∑_{s=0}^{Q-1} ∑_{t : lo < s+tQ ≤ hi} f (s+tQ)`.
-/
theorem sum_Ioc_residue {M : Type*} [AddCommMonoid M] (lo hi Q : ℤ) (hQ : 1 ≤ Q)
    (f : ℤ → M) :
    (∑ b ∈ Finset.Ioc lo hi, f b)
      = ∑ s ∈ Finset.Ico 0 Q, ∑ t ∈ Finset.Ioc ((lo - s) / Q) ((hi - s) / Q), f (s + t * Q) := by
  rw [ Finset.sum_sigma' ];
  refine' Finset.sum_bij ( fun b hb => ⟨ b % Q, b / Q ⟩ ) _ _ _ _ <;> simp +decide [ Int.emod_nonneg, Int.emod_lt_of_pos, hQ ];
  · intro a ha₁ ha₂; refine' ⟨ ⟨ Int.emod_nonneg _ ( by linarith ), Int.emod_lt_of_pos _ ( by linarith ) ⟩, _, _ ⟩;
    · rw [ Int.ediv_lt_iff_lt_mul ] <;> nlinarith [ Int.emod_add_mul_ediv a Q, Int.emod_nonneg a ( by linarith : ( Q : ℤ ) ≠ 0 ), Int.emod_lt_of_pos a ( by linarith : ( Q : ℤ ) > 0 ), Int.mul_ediv_add_emod ( lo - a % Q ) Q, Int.emod_nonneg ( lo - a % Q ) ( by linarith : ( Q : ℤ ) ≠ 0 ), Int.emod_lt_of_pos ( lo - a % Q ) ( by linarith : ( Q : ℤ ) > 0 ) ];
    · rw [ Int.le_ediv_iff_mul_le hQ ] ; linarith [ Int.emod_add_mul_ediv a Q, Int.emod_nonneg a ( by linarith : Q ≠ 0 ), Int.emod_lt_of_pos a ( by linarith : 0 < Q ) ];
  · intro a₁ ha₁ ha₂ a₂ ha₃ ha₄ h₁ h₂; rw [ ← Int.emod_add_mul_ediv a₁ Q, ← Int.emod_add_mul_ediv a₂ Q, h₁, h₂ ] ;
  · intro b hb₁ hb₂ hb₃ hb₄
    use b.fst + b.snd * Q;
    simp_all +decide [ Int.emod_eq_of_lt, Int.emod_eq_of_lt, Int.add_mul_ediv_right, show Q ≠ 0 by linarith ];
    exact ⟨ ⟨ by nlinarith [ Int.mul_ediv_add_emod ( lo - b.fst ) Q, Int.emod_lt_of_pos ( lo - b.fst ) ( by linarith : 0 < Q ) ], by nlinarith [ Int.mul_ediv_add_emod ( hi - b.fst ) Q, Int.emod_nonneg ( hi - b.fst ) ( by linarith : Q ≠ 0 ) ] ⟩, by rw [ show b.fst / Q = 0 by exact Int.ediv_eq_zero_of_lt ( by linarith ) ( by linarith ) ] ; simp +decide ⟩;
  · exact fun a _ _ => by rw [ Int.emod_add_ediv' ] ;

/-- A finite set of integers that is order-convex equals the `Icc` of its endpoints. -/
theorem finset_int_convex_eq_Icc (S : Finset ℤ) (hS : S.Nonempty)
    (hconv : ∀ x ∈ S, ∀ y ∈ S, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ S) :
    S = Finset.Icc (S.min' hS) (S.max' hS) := by
  apply Finset.Subset.antisymm
  · intro x hx; exact Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
  · intro z hz
    rw [Finset.mem_Icc] at hz
    exact hconv _ (S.min'_mem hS) _ (S.max'_mem hS) z hz.1 hz.2

/-- Positivity-free shift set: integers `c` with `|c - αB| < δ`. -/
noncomputable def cBlk (α δ : ℝ) (B : ℤ) : Finset ℤ :=
  (Finset.Icc ⌊α * (B : ℝ) - δ⌋ ⌈α * (B : ℝ) + δ⌉).filter (fun c => |(c : ℝ) - α * (B : ℝ)| < δ)

/-
Under the range conditions the positivity constraint `aB+c>0` in `cBlock` is
redundant, so `cBlock = cBlk`.
-/
theorem cBlock_eq_cBlk (α δ : ℝ) (a B : ℤ) (ha : 1 ≤ a) (hB : 0 < B) (hpos : δ < α * (B : ℝ)) :
    cBlock α δ a B = cBlk α δ B := by
  ext c;
  constructor <;> intro hc <;> simp_all +decide [ cBlock, cBlk ];
  exact_mod_cast ( by nlinarith [ abs_lt.mp hc.2, show ( a : ℝ ) ≥ 1 by norm_cast, show ( B : ℝ ) ≥ 1 by norm_cast ] : ( 0 : ℝ ) < a * B + c )

/-
Translation reindexing of the inner shift-sum by `c ↦ D = c - tP`, turning
`τ(a(s+tQ)+c)` into `τ(F Q s P D a t)`.
-/
theorem cshift_reindex (α δ : ℝ) (a s t P Q : ℤ) :
    (∑ c ∈ cBlk α δ (s + t * Q), (tau (a * (s + t * Q) + c) : ℝ))
      = ∑ D ∈ (cBlk α δ (s + t * Q)).image (· - t * P), (tau (F Q s P D a t) : ℝ) := by
  unfold F; norm_num; ring;

/-- The `t`-range for `B = s + tQ ∈ (⌊H⌋, ⌊2H⌋]`. -/
noncomputable def tBlk (H : ℝ) (Q s : ℤ) : Finset ℤ :=
  Finset.Ioc ((⌊H⌋ - s) / Q) ((⌊2 * H⌋ - s) / Q)

/-- The `t`-interval for a fixed `(s, D)`: `t ∈ tBlk` with `|（D+tP) - α(s+tQ)| < δ`. -/
noncomputable def Jset (α δ H : ℝ) (P Q s D : ℤ) : Finset ℤ :=
  (tBlk H Q s).filter (fun t => |((D : ℝ) + t * P) - α * ((s : ℝ) + t * Q)| < δ)

/-- The set of determinant-shifts `D` occurring for a fixed residue `s`. -/
noncomputable def Dallset (α δ H : ℝ) (P Q s : ℤ) : Finset ℤ :=
  (tBlk H Q s).biUnion (fun t => (cBlk α δ (s + t * Q)).image (· - t * P))

/-- The per-`(s,D)` bilinear inner sum over `a ∈ [1, L_H]` and `t ∈ Jset`. -/
noncomputable def INNERsum (α δ H N : ℝ) (P Q s D : ℤ) : ℝ :=
  ∑ a ∈ Finset.Icc (1 : ℤ) ⌊bigL N H⌋, ∑ t ∈ Jset α δ H P Q s D, (tau (F Q s P D a t) : ℝ)

/-
**Reindexing of the block sum.** Grouping `Σ_H` by residue `s = B mod Q` and by
the determinant-shift `D = c - (B/Q)P`, the block sum is bounded by the sum over
`(s, D)` of the per-block bilinear inner sums.
-/
theorem block_to_inner (α N δ H : ℝ) (P Q : ℤ) (K : ℝ)
    (hα : 0 < α) (hK : 2 / α < K) (hQ : 1 ≤ Q)
    (hH : K * δ < H) (hHN : H ≤ 2 * N) (hδ : 0 < δ) :
    Sblock α N δ H
      ≤ ∑ s ∈ Finset.Ico 0 Q, ∑ D ∈ Dallset α δ H P Q s, INNERsum α δ H N P Q s D := by
  refine' le_trans ( Finset.sum_le_sum fun B hB => _ ) _;
  use fun B => ∑ a ∈ Finset.Icc 1 ⌊bigL N H⌋, ∑ c ∈ cBlk α δ B, ( tau ( a * B + c ) : ℝ );
  · refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.Icc_subset_Icc_right _ ) fun _ _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _ ) _;
    exact ⌊bigL N H⌋;
    · refine' Int.floor_mono ( min_le_min le_rfl _ );
      gcongr;
      · linarith [ show 0 ≤ H by nlinarith [ show 0 ≤ K * δ by exact mul_nonneg ( le_trans ( by positivity ) hK.le ) hδ.le ] ];
      · nlinarith [ show 0 < K by exact lt_of_le_of_lt ( by positivity ) hK ];
      · exact le_of_lt ( Int.floor_lt.mp ( Finset.mem_Ioc.mp hB |>.1 ) );
    · gcongr;
      intro c hc; simp_all +decide [ cBlock, cBlk ] ;
  · rw [ sum_Ioc_residue _ _ _ hQ ];
    refine' Finset.sum_le_sum fun s hs => _;
    -- By Fubini's theorem, we can interchange the order of summation.
    have h_fubini : ∑ t ∈ tBlk H Q s, ∑ a ∈ Finset.Icc (1 : ℤ) ⌊bigL N H⌋, ∑ D ∈ (cBlk α δ (s + t * Q)).image (· - t * P), (tau (F Q s P D a t) : ℝ) ≤ ∑ D ∈ Dallset α δ H P Q s, ∑ t ∈ tBlk H Q s, ∑ a ∈ Finset.Icc (1 : ℤ) ⌊bigL N H⌋, (if D ∈ (cBlk α δ (s + t * Q)).image (· - t * P) then (tau (F Q s P D a t) : ℝ) else 0) := by
      rw [ Finset.sum_comm, Finset.sum_congr rfl ];
      rotate_right;
      use fun a => ∑ t ∈ tBlk H Q s, ∑ D ∈ Dallset α δ H P Q s, if D ∈ Finset.image ( fun x => x - t * P ) ( cBlk α δ ( s + t * Q ) ) then ( tau ( F Q s P D a t ) : ℝ ) else 0;
      · rw [ Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm ];
        rw [ Finset.sum_comm ];
      · intro a ha; refine' Finset.sum_congr rfl fun t ht => _; rw [ ← Finset.sum_filter ] ;
        refine' Finset.sum_subset _ _ <;> intro x hx <;> simp_all +decide [ Dallset ];
        exact ⟨ t, ht, hx ⟩;
    refine' le_trans _ ( h_fubini.trans _ );
    · exact Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun a ha => cshift_reindex α δ a s t P Q ▸ le_rfl;
    · refine' Finset.sum_le_sum fun D hD => _;
      rw [ Finset.sum_comm ];
      refine' Finset.sum_le_sum fun a ha => _;
      rw [ ← Finset.sum_filter ];
      refine' Finset.sum_le_sum_of_subset_of_nonneg _ _;
      · intro t ht; simp_all +decide [ Jset ] ;
        obtain ⟨ a, ha, rfl ⟩ := ht.2; simp_all +decide [ cBlk ] ;
      · exact fun _ _ _ => Nat.cast_nonneg _

/-
Determinant size bound for an occurring pair `(s, D)`:
`|QD - Ps| ≤ δQ + 2H^{1-θ}` (from `|Qα - P| ≤ H^{-θ}` and `B ≤ 2H`, `|c - αB| < δ`).
-/
theorem det_bound (α δ H θ : ℝ) (P Q s D : ℤ)
    (hHpos : 0 < H) (hQ : 0 < Q) (hdio : |(Q : ℝ) * α - (P : ℝ)| ≤ H ^ (-θ))
    (hD : D ∈ Dallset α δ H P Q s) :
    |((Q * D - P * s : ℤ) : ℝ)| ≤ δ * (Q : ℝ) + 2 * H ^ (1 - θ) := by
  obtain ⟨t, ht, c, hc, rfl⟩ : ∃ t ∈ tBlk H Q s, ∃ c ∈ cBlk α δ (s + t * Q), D = c - t * P := by
    unfold Dallset at hD; aesop;
  -- From `c ∈ cBlk α δ (s+t*Q)` (= filter of an Icc by `|(c:ℝ) - α*(s+t*Q)| < δ`), get `|(c:ℝ) - α*((s:ℝ)+t*Q)| < δ`.
  have h_abs_c : |(c : ℝ) - α * ((s : ℝ) + t * Q)| < δ := by
    unfold cBlk at hc; aesop;
  -- From `t ∈ tBlk H Q s = Finset.Ioc ((⌊H⌋-s)/Q) ((⌊2*H⌋-s)/Q)`, `Finset.mem_Ioc` gives `(⌊H⌋-s)/Q < t ≤ (⌊2*H⌋-s)/Q`.
  have h_bounds : ⌊H⌋ < s + t * Q ∧ s + t * Q ≤ ⌊2 * H⌋ := by
    unfold tBlk at ht; norm_num at ht; constructor <;> nlinarith [ Int.mul_ediv_add_emod ( ⌊H⌋ - s ) Q, Int.emod_nonneg ( ⌊H⌋ - s ) hQ.ne', Int.emod_lt_of_pos ( ⌊H⌋ - s ) hQ, Int.mul_ediv_add_emod ( ⌊2 * H⌋ - s ) Q, Int.emod_nonneg ( ⌊2 * H⌋ - s ) hQ.ne', Int.emod_lt_of_pos ( ⌊2 * H⌋ - s ) hQ ] ;
  -- From `h_bounds`, we have `0 < s + t * Q` and `s + t * Q ≤ 2 * H`.
  have h_pos : 0 < s + t * Q := by
    linarith [ Int.floor_nonneg.2 hHpos.le ]
  have h_le : (s + t * Q : ℝ) ≤ 2 * H := by
    exact le_trans ( mod_cast h_bounds.2 ) ( Int.floor_le _ );
  rw [ show ( 1 - θ : ℝ ) = -θ + 1 by ring, Real.rpow_add ] <;> norm_num <;> try linarith;
  refine' abs_le.mpr ⟨ _, _ ⟩ <;> nlinarith [ abs_lt.mp h_abs_c, abs_le.mp hdio, show ( Q : ℝ ) ≥ 1 by exact_mod_cast hQ, show ( s + t * Q : ℝ ) ≥ 1 by exact_mod_cast h_pos ]

/-
Injectivity of `(s, D) ↦ QD - Ps` on residues `0 ≤ s < Q` (uses `(P,Q)=1`).
-/
theorem det_inj (P Q : ℤ) (hPQ : IsCoprime P Q) (hQ : 1 ≤ Q)
    (s1 D1 s2 D2 : ℤ) (hs1 : 0 ≤ s1) (hs1' : s1 < Q) (hs2 : 0 ≤ s2) (hs2' : s2 < Q)
    (h : Q * D1 - P * s1 = Q * D2 - P * s2) : s1 = s2 ∧ D1 = D2 := by
  -- From `h : Q*D1 - P*s1 = Q*D2 - P*s2` we get `Q*(D1 - D2) = P*(s1 - s2)`. Hence `Q ∣ P*(s1 - s2)`.
  have h_div : Q ∣ P * (s1 - s2) := by
    exact ⟨ D1 - D2, by linarith ⟩;
  -- Since `Q ∣ P*(s1 - s2)` and `IsCoprime P Q`, we have `Q ∣ (s1 - s2)`.
  have h_div_s : Q ∣ (s1 - s2) := by
    exact hPQ.symm.dvd_of_dvd_mul_left h_div;
  obtain ⟨ a, ha ⟩ := h_div_s;
  rcases lt_trichotomy a 0 with ha' | rfl | ha' <;> first | nlinarith | simp_all +decide [ sub_eq_iff_eq_add ] ;
  exact h.resolve_right ( by linarith )

/-
Cardinality of the `t`-block: `#tBlk ≤ H/Q + 2`.
-/
theorem tBlk_card_le (H : ℝ) (Q s : ℤ) (hQ : 1 ≤ Q) (hH : 0 ≤ H) :
    ((tBlk H Q s).card : ℝ) ≤ H / (Q : ℝ) + 2 := by
  norm_num [ tBlk ];
  rw [ div_add', le_div_iff₀ ] <;> try positivity;
  have h_card : ((⌊2 * H⌋ - s) / Q - (⌊H⌋ - s) / Q : ℤ) * Q ≤ ⌊2 * H⌋ - ⌊H⌋ + Q := by
    linarith [ Int.mul_ediv_add_emod ( ⌊2 * H⌋ - s ) Q, Int.mul_ediv_add_emod ( ⌊H⌋ - s ) Q, Int.emod_nonneg ( ⌊2 * H⌋ - s ) ( by linarith : Q ≠ 0 ), Int.emod_lt_of_pos ( ⌊2 * H⌋ - s ) ( by linarith : 0 < Q ), Int.emod_nonneg ( ⌊H⌋ - s ) ( by linarith : Q ≠ 0 ), Int.emod_lt_of_pos ( ⌊H⌋ - s ) ( by linarith : 0 < Q ) ];
  rw [ ← @Int.cast_le ℝ ] at * ; norm_num at *;
  cases max_cases ( ( ⌊2 * H⌋ - s ) / Q - ( ⌊H⌋ - s ) / Q : ℤ ) 0 <;> simp_all +decide;
  · convert h_card.trans _ using 1;
    · norm_cast;
      rw [ Int.toNat_of_nonneg ( sub_nonneg.mpr ‹_› ) ];
    · linarith [ Int.floor_le ( 2 * H ), Int.lt_floor_add_one ( 2 * H ), Int.floor_le H, Int.lt_floor_add_one H ];
  · rw [ Int.toNat_of_nonpos ] <;> norm_num ; linarith;
    grind

/-
`Jset` is order-convex (it is the intersection of an interval with the set where
an affine function has absolute value `< δ`).
-/
theorem Jset_convex (α δ H : ℝ) (P Q s D : ℤ) :
    ∀ x ∈ Jset α δ H P Q s D, ∀ y ∈ Jset α δ H P Q s D, ∀ z : ℤ,
      x ≤ z → z ≤ y → z ∈ Jset α δ H P Q s D := by
  intros x hx y hy z hxz hyz
  simp [Jset] at hx hy;
  refine' Finset.mem_filter.mpr ⟨ _, _ ⟩;
  · exact Finset.mem_Ioc.mpr ⟨ by linarith [ Finset.mem_Ioc.mp hx.1 ], by linarith [ Finset.mem_Ioc.mp hy.1 ] ⟩;
  · by_cases h : ( P : ℝ ) - α * Q ≥ 0 <;> simp_all +decide [ abs_lt ];
    · constructor <;> nlinarith [ ( by norm_cast : ( x : ℝ ) ≤ z ), ( by norm_cast : ( z : ℝ ) ≤ y ) ];
    · constructor <;> nlinarith [ ( by norm_cast : ( x : ℝ ) ≤ z ), ( by norm_cast : ( z : ℝ ) ≤ y ) ]

/-
Size and sign bounds for `F` on the rectangle `[1, L_H] × Jset` (with `X = (5+4α)N`).
-/
theorem F_bounds (α δ H N : ℝ) (hα : 0 < α) (P Q s D a t : ℤ) (K : ℝ)
    (hK : 2 / α < K) (hH : K * δ < H) (hHN : H ≤ 2 * N) (hδ : 0 < δ) (hδN : δ ≤ N)
    (hQ : 1 ≤ Q) (hP : 0 < P) (ha1 : 1 ≤ a) (haL : (a : ℝ) ≤ bigL N H)
    (ht : t ∈ Jset α δ H P Q s D) :
    0 < Q * t + s ∧ 0 < Q * a + P ∧
      (1 : ℝ) ≤ (F Q s P D a t : ℝ) ∧ (F Q s P D a t : ℝ) ≤ (5 + 4 * α) * N := by
  -- By definition of $Jset$, we know that $t \in Jset$ implies $t \in tBlk$ and $|(D+tP) - α(s+tQ)| < δ$.
  have ht_tBlk : t ∈ tBlk H Q s := by
    exact Finset.mem_filter.mp ht |>.1
  have ht_abs : |((D:ℝ) + t * P) - α * ((s:ℝ) + t * Q)| < δ := by
    exact Finset.mem_filter.mp ht |>.2;
  -- By definition of $tBlk$, we know that $t \in tBlk$ implies $⌊H⌋ < s + t * Q ≤ ⌊2 * H⌋$.
  have ht_bounds : ⌊H⌋ < s + t * Q ∧ s + t * Q ≤ ⌊2 * H⌋ := by
    unfold tBlk at ht_tBlk; norm_num at ht_tBlk; constructor <;> nlinarith [ Int.mul_ediv_add_emod ( ⌊H⌋ - s ) Q, Int.emod_nonneg ( ⌊H⌋ - s ) ( by linarith : ( Q : ℤ ) ≠ 0 ), Int.emod_lt_of_pos ( ⌊H⌋ - s ) ( by linarith : ( Q : ℤ ) > 0 ), Int.mul_ediv_add_emod ( ⌊2 * H⌋ - s ) Q, Int.emod_nonneg ( ⌊2 * H⌋ - s ) ( by linarith : ( Q : ℤ ) ≠ 0 ), Int.emod_lt_of_pos ( ⌊2 * H⌋ - s ) ( by linarith : ( Q : ℤ ) > 0 ) ] ;
  refine' ⟨ _, _, _, _ ⟩;
  · linarith [ show ⌊H⌋ ≥ 0 by exact Int.floor_nonneg.mpr ( by nlinarith [ div_nonneg zero_le_two hα.le ] ) ];
  · positivity;
  · -- Since $c > 0$, we have $aB + c \geq 1$.
    have hc_pos : 0 < (D : ℝ) + t * P := by
      rw [ div_lt_iff₀ ( by positivity ) ] at hK;
      nlinarith [ abs_lt.mp ht_abs, show ( s + t * Q : ℝ ) ≥ ⌊H⌋ + 1 by exact_mod_cast ht_bounds.1, Int.floor_le H, Int.lt_floor_add_one H ];
    unfold F; push_cast; ring_nf at *;
    nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ a ), ( by norm_cast : ( 1 : ℝ ) ≤ Q ), show ( s + t * Q : ℝ ) ≥ 1 by exact_mod_cast lt_of_le_of_lt ( Int.floor_nonneg.mpr ( show 0 ≤ H by nlinarith [ inv_pos.mpr hα ] ) ) ht_bounds.1 ];
  · -- From `ht_bounds`, get `H < s + t*Q ≤ 2*H`.
    have ht_bounds_real : H < s + t * Q ∧ s + t * Q ≤ 2 * H := by
      exact ⟨ by exact_mod_cast Int.floor_lt.mp ht_bounds.1, by exact_mod_cast Int.le_floor.mp ht_bounds.2 ⟩;
    -- From `haL`, get `a * (s + t * Q) ≤ 4 * N`.
    have haL_real : (a : ℝ) * (s + t * Q) ≤ 4 * N := by
      have haL_real : (a : ℝ) ≤ 2 * N / H := by
        exact haL.trans ( min_le_right _ _ );
      rw [ le_div_iff₀ ] at haL_real <;> nlinarith [ show ( 0 : ℝ ) < H by nlinarith [ show ( 0 : ℝ ) < K * δ by exact mul_pos ( lt_trans ( by positivity ) hK ) hδ ] ];
    unfold F; push_cast; nlinarith [ abs_lt.mp ht_abs ] ;

/-
Determinant bound in the form needed for Lemma 3.2: `|QD - Ps| ≤ ((5+4α)N)³`.
-/
theorem det_le_Xcube (α δ H N θ : ℝ) (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (P Q s D : ℤ)
    (hHN : H ≤ 2 * N) (hH1 : 1 ≤ H) (hδN : δ ≤ N) (hN6 : 6 / (5 + 4 * α) ^ 3 ≤ N)
    (hQ : 0 < Q) (hQθ : (Q : ℝ) ≤ H ^ θ) (hdio : |(Q : ℝ) * α - (P : ℝ)| ≤ H ^ (-θ))
    (hD : D ∈ Dallset α δ H P Q s) :
    |((Q * D - P * s : ℤ) : ℝ)| ≤ ((5 + 4 * α) * N) ^ (3 : ℝ) := by
  refine le_trans ( det_bound α δ H θ P Q s D ( by linarith ) hQ hdio hD ) ?_;
  -- Since $Q \leq H^\theta$ and $H \leq 2N$, we have $Q \leq (2N)^\theta$. Also, since $\theta \leq 1$, we have $(2N)^\theta \leq 2N$.
  have hQ_le_2N : (Q : ℝ) ≤ 2 * N := by
    exact le_trans hQθ ( le_trans ( Real.rpow_le_rpow_of_exponent_le hH1 hθ1.le ) ( by norm_num; linarith ) );
  rw [ div_le_iff₀ ( by positivity ) ] at hN6;
  rw [ Real.rpow_sub ] <;> norm_num;
  · refine' le_trans ( add_le_add ( mul_le_mul_of_nonneg_left hQ_le_2N <| _ ) ( mul_le_mul_of_nonneg_left ( div_le_self ( by linarith ) <| Real.one_le_rpow ( by linarith ) <| by linarith ) zero_le_two ) ) _;
    · unfold Dallset at hD; simp_all +decide [ cBlk ] ;
      obtain ⟨ a, ha, b, hb, rfl ⟩ := hD; linarith [ abs_lt.mp hb.2 ] ;
    · ring_nf at *;
      nlinarith [ sq_nonneg ( N - 1 / 2 ), mul_le_mul_of_nonneg_left hα.le ( sq_nonneg N ) ];
  · linarith

/-
Per-`(s,D)` bilinear bound (for nonzero determinant), via Lemma 3.2 applied to
the rectangle `[1, L_H] × Jset` together with the `F`-bounds and `|Δ| ≤ X³`.
-/
theorem inner_bilinear (hbil : BilinearEstimate) (α : ℝ) (hα : 0 < α) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Kbil H0 : ℝ), 0 < Kbil ∧ 0 < H0 ∧
      ∀ (N δ H : ℝ) (P Q s D : ℤ) (K : ℝ),
        2 / α < K → H0 ≤ H → K * δ < H → H ≤ 2 * N → 0 < δ → δ ≤ N →
        IsCoprime P Q → 1 ≤ Q → 0 < P → (Q : ℝ) ≤ H ^ θ →
        |(Q : ℝ) * α - (P : ℝ)| ≤ H ^ (-θ) → Q * D - P * s ≠ 0 →
        D ∈ Dallset α δ H P Q s →
        INNERsum α δ H N P Q s D
          ≤ Kbil * (bigL N H * bigV H Q * Real.log (2 * ((5 + 4 * α) * N)) * sigmaMinus (Q * D - P * s)
                    + (bigL N H + bigV H Q) * Real.log (2 * ((5 + 4 * α) * N)) * (tau (Q * D - P * s) : ℝ)
                    + bigL N H * N ^ ε) := by
  obtain ⟨ Kbil, hKbil, hB ⟩ := hbil 3 ε ( by norm_num ) hε;
  refine' ⟨ 2 * Kbil * ( 1 + ( 5 + 4 * α ) ^ ε ), 2 * Max.max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), _, _, _ ⟩ <;> norm_num;
  · positivity;
  · intro N δ H P Q s D K hK hH hHK hHN hδ hδN hPQ hQ hP hQθ hdio hD hDall
    unfold INNERsum;
    by_cases hJ : Jset α δ H P Q s D = ∅;
    · simp [hJ];
      refine' mul_nonneg ( by positivity ) ( add_nonneg ( add_nonneg _ _ ) _ );
      · refine' mul_nonneg _ _;
        · refine' mul_nonneg ( mul_nonneg _ _ ) ( Real.log_nonneg _ );
          · exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) );
          · exact add_nonneg zero_le_one ( div_nonneg ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ( by positivity ) );
          · nlinarith [ show 1 ≤ max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by exact le_max_left _ _, show 0 < 6 / ( 5 + 4 * α ) ^ 3 by positivity ];
        · exact Finset.sum_nonneg fun _ _ => by positivity;
      · refine' mul_nonneg ( mul_nonneg _ _ ) _;
        · exact add_nonneg ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( mul_nonneg zero_le_two ( by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ) ) ( by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ) ) ) ( add_nonneg zero_le_one ( div_nonneg ( by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ) ( by positivity ) ) );
        · exact Real.log_nonneg ( by nlinarith [ show 1 ≤ max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by exact le_max_left _ _, show 0 ≤ 6 / ( 5 + 4 * α ) ^ 3 by positivity ] );
        · positivity;
      · exact mul_nonneg ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ) ) ) ( Real.rpow_nonneg ( by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ) _ );
    · -- Set `t1 := (Jset …).min' hne`, `t2 := (Jset …).max' hne`.
      set t1 := (Jset α δ H P Q s D).min' (Finset.nonempty_of_ne_empty hJ)
      set t2 := (Jset α δ H P Q s D).max' (Finset.nonempty_of_ne_empty hJ);
      -- Apply the bilinear estimate to the rectangle `[1, L_H] × Jset`.
      have hbb : ∑ a ∈ Finset.Icc 1 ⌊bigL N H⌋, ∑ t ∈ Finset.Icc t1 t2, (tau (F Q s P D a t) : ℝ) ≤ Kbil * ((Finset.Icc 1 ⌊bigL N H⌋).card * (Finset.Icc t1 t2).card * Real.log (2 * ((5 + 4 * α) * N)) * sigmaMinus (Q * D - P * s) + max ((Finset.Icc 1 ⌊bigL N H⌋).card) ((Finset.Icc t1 t2).card) * Real.log (2 * ((5 + 4 * α) * N)) * (tau (Q * D - P * s) : ℝ) + min ((Finset.Icc 1 ⌊bigL N H⌋).card) ((Finset.Icc t1 t2).card) * ((5 + 4 * α) * N) ^ ε) := by
        apply hB;
        any_goals assumption;
        any_goals rw [ show ( 3 : ℝ ) = ( 3 : ℕ ) by norm_num ] ; exact_mod_cast det_le_Xcube α δ H N θ hα hθ0 hθ1 P Q s D hHN ( by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ) hδN ( by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ) ( by positivity ) hQθ hdio hDall;
        any_goals nlinarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), div_mul_cancel₀ 6 ( by positivity : ( 5 + 4 * α ) ^ 3 ≠ 0 ) ];
        · refine' Int.floor_pos.mpr _;
          refine' le_min _ _;
          · exact Real.le_sqrt_of_sq_le ( by linarith [ show 1 ≤ H by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ] );
          · rw [ le_div_iff₀ ] <;> linarith [ show 0 < H by linarith [ show 0 < max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ];
        · exact Finset.min'_le _ _ ( Finset.max'_mem _ _ );
        · intro t ht;
          convert F_bounds α δ H N hα P Q s D 1 t K hK hHK hHN hδ hδN hQ hP le_rfl _ _ |>.1 using 1;
          · refine' le_min _ _;
            · exact Real.le_sqrt_of_sq_le ( by norm_num; linarith [ show 1 ≤ H by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ] );
            · rw [ le_div_iff₀ ] <;> norm_num;
              · linarith;
              · exact lt_of_lt_of_le ( by positivity ) hH;
          · exact finset_int_convex_eq_Icc _ ( Finset.nonempty_of_ne_empty hJ ) ( Jset_convex α δ H P Q s D ) ▸ ht;
        · exact fun a ha => by nlinarith [ Finset.mem_Icc.mp ha ] ;
        · intros a ha t ht
          have hF_bounds : 0 < Q * t + s ∧ 0 < Q * a + P ∧ (1 : ℝ) ≤ (F Q s P D a t : ℝ) ∧ (F Q s P D a t : ℝ) ≤ (5 + 4 * α) * N := by
            apply F_bounds α δ H N hα P Q s D a t K hK hHK hHN hδ hδN hQ hP (Finset.mem_Icc.mp ha).left (Int.le_floor.mp (Finset.mem_Icc.mp ha).right) (by
            exact finset_int_convex_eq_Icc _ ( Finset.nonempty_of_ne_empty hJ ) ( Jset_convex α δ H P Q s D ) ▸ ht)
          exact ⟨hF_bounds.right.right.left, hF_bounds.right.right.right⟩;
      -- Apply the cardinality bounds to the bilinear estimate.
      have hcard_bounds : (Finset.Icc 1 ⌊bigL N H⌋).card ≤ bigL N H ∧ (Finset.Icc t1 t2).card ≤ 2 * bigV H Q := by
        constructor;
        · norm_num [ Int.toNat_of_nonneg, Int.floor_nonneg ];
          exact Nat.floor_le ( show 0 ≤ bigL N H from le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith [ show 0 ≤ N by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ] ) ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ) );
        · have hct : (Finset.Icc t1 t2).card ≤ (tBlk H Q s).card := by
            refine Finset.card_le_card ?_;
            intro x hx;
            exact Finset.mem_filter.mp ( Finset.min'_mem ( Jset α δ H P Q s D ) ( Finset.nonempty_of_ne_empty hJ ) ) |>.1 |> fun h => Finset.mem_filter.mp ( Finset.max'_mem ( Jset α δ H P Q s D ) ( Finset.nonempty_of_ne_empty hJ ) ) |>.1 |> fun h' => Finset.mem_filter.mp ( show x ∈ Jset α δ H P Q s D from by exact Finset.mem_of_subset ( show Finset.Icc t1 t2 ⊆ Jset α δ H P Q s D from fun x hx => by exact finset_int_convex_eq_Icc _ ( Finset.nonempty_of_ne_empty hJ ) ( Jset_convex α δ H P Q s D ) ▸ hx ) hx ) |>.1;
          refine' le_trans ( Nat.cast_le.mpr hct ) _;
          refine' le_trans ( tBlk_card_le H Q s hQ ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ) _;
          unfold bigV; ring_nf; norm_num [ hQ ] ;
          exact le_mul_of_one_le_right ( mul_nonneg ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ( inv_nonneg.mpr ( by positivity ) ) ) ( by norm_num );
      refine le_trans ?_ ( hbb.trans ?_ );
      · rw [ finset_int_convex_eq_Icc _ ( Finset.nonempty_of_ne_empty hJ ) ( Jset_convex α δ H P Q s D ) ];
      · refine' le_trans ( mul_le_mul_of_nonneg_left _ hKbil.le ) _;
        any_goals exact ( bigL N H * ( 2 * bigV H Q ) * Real.log ( 2 * ( ( 5 + 4 * α ) * N ) ) * sigmaMinus ( Q * D - P * s ) + ( bigL N H + 2 * bigV H Q ) * Real.log ( 2 * ( ( 5 + 4 * α ) * N ) ) * ( tau ( Q * D - P * s ) : ℝ ) + bigL N H * ( 5 + 4 * α ) ^ ε * N ^ ε );
        · refine' add_le_add_three _ _ _;
          · gcongr;
            · exact Finset.sum_nonneg fun _ _ => by positivity;
            · exact Real.log_nonneg ( by nlinarith [ show 1 ≤ H by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ] );
            · grind;
            · exact hcard_bounds.1;
            · exact hcard_bounds.2;
          · gcongr;
            · exact Real.log_nonneg ( by nlinarith [ show 1 ≤ max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by exact le_max_left _ _, show 0 ≤ 6 / ( 5 + 4 * α ) ^ 3 by positivity ] );
            · grind;
          · rw [ Real.mul_rpow ( by positivity ) ( by linarith [ show 0 ≤ N by linarith [ show 0 ≤ H by linarith [ show 0 ≤ max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ] ) ];
            rw [ mul_assoc ];
            exact mul_le_mul_of_nonneg_right ( le_trans ( Nat.cast_le.mpr ( min_le_left _ _ ) ) hcard_bounds.1 ) ( mul_nonneg ( Real.rpow_nonneg ( by positivity ) _ ) ( Real.rpow_nonneg ( by linarith [ show 0 ≤ N by linarith [ show 0 ≤ H by linarith [ show 0 ≤ max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ] ) _ ) );
        · refine' le_of_sub_nonneg _;
          ring_nf;
          refine' add_nonneg _ _;
          · refine' add_nonneg _ _;
            · refine' add_nonneg _ _;
              · refine' add_nonneg _ _;
                · refine' add_nonneg _ _;
                  · refine' mul_nonneg _ zero_le_two;
                    refine' mul_nonneg _ _;
                    · refine' mul_nonneg _ _;
                      · exact mul_nonneg ( mul_nonneg ( mul_nonneg hKbil.le ( by positivity ) ) ( by exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ) ) ) ( by exact add_nonneg zero_le_one ( div_nonneg ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ( by positivity ) ) );
                      · exact Real.log_nonneg ( by nlinarith [ show 1 ≤ H by exact le_trans ( by norm_num ) ( hH.trans' ( mul_le_mul_of_nonneg_left ( le_max_left _ _ ) zero_le_two ) ) ] );
                    · exact Finset.sum_nonneg fun _ _ => by positivity;
                  · refine' mul_nonneg _ _ <;> norm_num;
                    refine' mul_nonneg _ _;
                    · refine' mul_nonneg _ _;
                      · exact mul_nonneg ( mul_nonneg hKbil.le ( Real.rpow_nonneg ( by positivity ) _ ) ) ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ) );
                      · exact Real.log_nonneg ( by nlinarith [ show 1 ≤ H by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ] );
                    · positivity;
                · exact mul_nonneg ( mul_nonneg ( mul_nonneg hKbil.le ( by positivity ) ) ( by exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ) ) ) ( by exact Real.rpow_nonneg ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) _ );
              · refine' mul_nonneg _ zero_le_two;
                refine' mul_nonneg _ _;
                · refine' mul_nonneg _ _;
                  · exact mul_nonneg ( mul_nonneg hKbil.le ( Real.rpow_nonneg ( by positivity ) _ ) ) ( by exact add_nonneg zero_le_one ( div_nonneg ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ( by positivity ) ) );
                  · exact Real.log_nonneg ( by nlinarith [ show 1 ≤ H by exact le_trans ( by norm_num ) ( le_trans ( le_max_left _ _ ) ( le_trans ( le_mul_of_one_le_left ( by positivity ) ( by norm_num ) ) hH ) ) ] );
                · positivity;
            · refine' mul_nonneg _ _;
              · refine mul_nonneg ( mul_nonneg hKbil.le ?_ ) ( Real.log_nonneg ?_ );
                · exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) );
                · nlinarith [ show 1 ≤ H by linarith [ le_max_left 1 ( 6 / ( 5 + 4 * α ) ^ 3 ), le_max_right 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) ] ];
              · positivity;
          · exact mul_nonneg ( mul_nonneg ( mul_nonneg hKbil.le ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( mul_nonneg zero_le_two ( by linarith [ show 0 ≤ N by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ] ) ) ( by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ) ) ) ) ( Real.rpow_nonneg ( by linarith [ show 0 ≤ N by linarith [ show 0 ≤ H by linarith [ show 0 ≤ 2 * max 1 ( 6 / ( 5 + 4 * α ) ^ 3 ) by positivity ] ] ] ) _ ) ) zero_le_two

/-
Aggregation over determinant classes: for an even nonnegative `g` with `g 0 = 0`,
the sum of `g(QD - Ps)` over all occurring `(s, D)` is `≤ 2 ∑_{n=1}^{⌊Y⌋} g(n)`,
using injectivity of `(s,D) ↦ QD - Ps` and `|QD - Ps| ≤ Y`.
-/
theorem sum_even_det_le (P Q : ℤ) (hPQ : IsCoprime P Q) (hQ : 1 ≤ Q) (α δ H : ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hbnd : ∀ s ∈ Finset.Ico 0 Q, ∀ D ∈ Dallset α δ H P Q s, |((Q * D - P * s : ℤ) : ℝ)| ≤ Y)
    (g : ℤ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hgeven : ∀ n, g (-n) = g n) (hgzero : g 0 = 0) :
    (∑ x ∈ (Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s), g (Q * x.2 - P * x.1))
      ≤ 2 * ∑ n ∈ Finset.Icc (1 : ℤ) ⌊Y⌋, g n := by
  have step2 : ∑ x ∈ (Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s), g (Q * x.snd - P * x.fst) ≤ ∑ n ∈ Finset.Icc (-(⌊Y⌋ : ℤ)) ⌊Y⌋, g n := by
    have step2 : ∑ x ∈ (Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s), g (Q * x.snd - P * x.fst) ≤ ∑ n ∈ Finset.image (fun x => Q * x.snd - P * x.fst) ((Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s)), g n := by
      rw [ Finset.sum_image ];
      intros x hx y hy hxy;
      have := det_inj P Q hPQ hQ x.fst x.snd y.fst y.snd; aesop;
    refine le_trans step2 <| Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg0 _;
    intro n hn; obtain ⟨ x, hx, rfl ⟩ := Finset.mem_image.mp hn; specialize hbnd x.1 ( Finset.mem_sigma.mp hx |>.1 ) x.2 ( Finset.mem_sigma.mp hx |>.2 ) ; norm_num [ abs_le ] at *;
    exact ⟨ Int.le_of_lt_add_one <| by rw [ ← @Int.cast_lt ℝ ] ; push_cast; linarith [ Int.lt_floor_add_one Y ], Int.le_of_lt_add_one <| by rw [ ← @Int.cast_lt ℝ ] ; push_cast; linarith [ Int.lt_floor_add_one Y ] ⟩;
  have step3 : ∑ n ∈ Finset.Icc (-(⌊Y⌋ : ℤ)) ⌊Y⌋, g n = g 0 + 2 * ∑ n ∈ Finset.Icc 1 ⌊Y⌋, g n := by
    have : Finset.Icc (-(⌊Y⌋ : ℤ)) ⌊Y⌋ = Finset.image (fun n => -n) (Finset.Icc 1 ⌊Y⌋) ∪ {0} ∪ Finset.Icc 1 ⌊Y⌋ := by
      ext n
      simp [Finset.mem_Icc, Finset.mem_image];
      constructor <;> intro hn;
      · exact if h : n = 0 then Or.inl h else if h' : n < 0 then Or.inr <| Or.inl ⟨ -n, ⟨ by omega, by omega ⟩, by omega ⟩ else Or.inr <| Or.inr ⟨ by omega, by omega ⟩;
      · rcases hn with ( rfl | ⟨ a, ⟨ ha₁, ha₂ ⟩, rfl ⟩ | ⟨ ha₁, ha₂ ⟩ ) <;> constructor <;> linarith [ Int.floor_nonneg.2 hY ]
    rw [ this, Finset.sum_union, Finset.sum_union ] <;> norm_num [ Finset.disjoint_right, hgzero, hgeven ] ; ring;
    · intros; linarith;
    · exact fun n hn₁ hn₂ => ⟨ by linarith, fun x hx₁ hx₂ => by linarith ⟩;
  linarith

/-
Crude per-`(s,D)` bound for the zero-determinant pair: `INNERsum ≤ Cz · L_H V_H N^ε`.
-/
theorem inner_zero_bound (α : ℝ) (hα : 0 < α) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cz : ℝ, 0 < Cz ∧
      ∀ (N δ H : ℝ) (P Q s D : ℤ) (K : ℝ),
        2 / α < K → K * δ < H → H ≤ 2 * N → 0 < δ → δ ≤ N → 1 ≤ Q → 0 < P →
        INNERsum α δ H N P Q s D ≤ Cz * bigL N H * bigV H Q * N ^ ε := by
  -- Let's choose any $Kz > 0$.
  obtain ⟨Kz, hKz⟩ : ∃ Kz : ℝ, 0 < Kz ∧ ∀ (n : ℤ) (hn : n ≠ 0), (tau n : ℝ) ≤ Kz * (|n| : ℝ) ^ ε := by
    obtain ⟨C, hC, hCle⟩ := tau_le_rpow ε hε
    exact ⟨C, hC, fun n hn => hCle n hn⟩
  refine' ⟨ Kz * 2 * ( 5 + 4 * α ) ^ ε, by exact mul_pos ( mul_pos hKz.1 zero_lt_two ) ( Real.rpow_pos_of_pos ( by positivity ) _ ), fun N δ H P Q s D K hK hH hHN hδ hδN hQ hP => _ ⟩;
  refine' le_trans ( Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun t ht => _ ) _;
  use fun a t => Kz * ( ( 5 + 4 * α ) * N ) ^ ε;
  · refine' le_trans ( hKz.2 _ _ ) _;
    · have := F_bounds α δ H N hα P Q s D a t K hK hH hHN hδ hδN hQ hP ( by linarith [ Finset.mem_Icc.mp ha ] ) ( by
        exact Int.le_floor.mp ( Finset.mem_Icc.mp ha |>.2 ) ) ht;
      exact ne_of_gt ( by exact_mod_cast this.2.2.1.trans_lt' zero_lt_one );
    · gcongr;
      · linarith;
      · have := F_bounds α δ H N hα P Q s D a t K hK hH hHN hδ hδN hQ hP ( Finset.mem_Icc.mp ha |>.1 ) ( Int.le_floor.mp ( Finset.mem_Icc.mp ha |>.2 ) ) ht;
        rw [ abs_of_nonneg ] <;> linarith;
  · norm_num [ Finset.sum_const, nsmul_eq_mul ];
    -- We'll use that $|Jset| \leq 2 * bigV H Q$.
    have hJset_card : (Jset α δ H P Q s D).card ≤ 2 * bigV H Q := by
      refine' le_trans _ ( mul_le_mul_of_nonneg_left ( show ( 1 + H / Q : ℝ ) ≥ ( H / Q + 2 ) / 2 by linarith [ show ( 0 : ℝ ) ≤ H / Q by exact div_nonneg ( by nlinarith [ show ( 0 : ℝ ) ≤ K * δ by exact mul_nonneg ( le_trans ( by positivity ) hK.le ) hδ.le ] ) ( by positivity ) ] ) zero_le_two );
      refine' le_trans _ ( mul_le_mul_of_nonneg_left ( show ( H / Q + 2 : ℝ ) / 2 ≥ ( tBlk H Q s |> Finset.card : ℝ ) / 2 by linarith [ tBlk_card_le H Q s hQ ( by nlinarith [ show ( 0 : ℝ ) ≤ K * δ by exact mul_nonneg ( le_trans ( by positivity ) hK.le ) hδ.le ] ) ] ) zero_le_two );
      rw [ mul_div_cancel₀ _ two_ne_zero ];
      exact_mod_cast Finset.card_le_card ( Finset.filter_subset _ _ );
    refine' le_trans ( mul_le_mul_of_nonneg_right ( Nat.floor_le _ ) _ ) _;
    · exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ show 0 ≤ H by nlinarith [ show 0 ≤ K * δ by exact mul_nonneg ( le_trans ( by positivity ) hK.le ) hδ.le ] ] ) );
    · exact mul_nonneg ( Nat.cast_nonneg _ ) ( mul_nonneg hKz.1.le ( Real.rpow_nonneg ( by nlinarith ) _ ) );
    · convert mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_right hJset_card ( show 0 ≤ Kz * ( ( 5 + 4 * α ) * N ) ^ ε by exact mul_nonneg hKz.1.le ( Real.rpow_nonneg ( by nlinarith ) _ ) ) ) ( show 0 ≤ bigL N H by exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by linarith [ show 0 ≤ H by nlinarith [ show 0 ≤ K by exact le_trans ( by positivity ) hK.le ] ] ) ) ) using 1 ; ring;
      rw [ show α * N * 4 + N * 5 = ( 5 + α * 4 ) * N by ring, Real.mul_rpow ( by positivity ) ( by linarith ) ] ; ring

/-
`log(2(5+4α)N) ≪ log N`.
-/
theorem log_2X_le (α : ℝ) (hα : 0 < α) :
    ∃ Cl N0 : ℝ, 0 < Cl ∧ 2 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      Real.log (2 * ((5 + 4 * α) * N)) ≤ Cl * Real.log N := by
  refine' ⟨ 1 + |Real.log ( 2 * ( 5 + 4 * α ) )|, ( Max.max 2 ( Real.exp 1 ) ), _, _, _ ⟩ <;> norm_num;
  · positivity;
  · intro N hN₁ hN₂; rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_mul ( by positivity ) ( by positivity ) ] ; ring_nf;
    rw [ show ( 10 + α * 8 ) = 2 * ( 5 + α * 4 ) by ring, Real.log_mul ( by positivity ) ( by positivity ) ];
    cases abs_cases ( Real.log 2 + Real.log ( 5 + α * 4 ) ) <;> nlinarith [ Real.log_pos one_lt_two, Real.log_pos ( show 5 + α * 4 > 1 by linarith ), Real.log_exp 1, Real.log_le_log ( by positivity ) hN₂ ]

/-
`log(4U) ≪ log N` when `1 ≤ U ≤ 5N²`.
-/
theorem log_4U_le :
    ∃ Cl N0 : ℝ, 0 < Cl ∧ 2 ≤ N0 ∧ ∀ (N U : ℝ), N0 ≤ N → 1 ≤ U → U ≤ 5 * N ^ 2 →
      Real.log (4 * U) ≤ Cl * Real.log N := by
  use Real.log 20 + 2, Real.exp 1 + 2;
  refine' ⟨ by positivity, by linarith [ Real.exp_pos 1 ], fun N U hN hU hU' => _ ⟩;
  -- Using the properties of logarithms, we can simplify the inequality.
  have h_log : Real.log (4 * U) ≤ Real.log 20 + 2 * Real.log N := by
    rw [ ← Real.log_rpow, ← Real.log_mul, Real.log_le_log_iff ] <;> norm_num <;> nlinarith [ Real.exp_pos 1 ];
  nlinarith [ Real.log_exp 1, Real.log_le_log ( by positivity ) ( by linarith [ Real.add_one_le_exp 1 ] : N ≥ Real.exp 1 ), Real.log_pos ( show 20 > 1 by norm_num ) ]

/-
`U_H ≤ 5N²`.
-/
theorem bigU_le (θ δ H N : ℝ) (Q : ℤ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) (hδN : δ ≤ N)
    (hQ : 1 ≤ Q) (hQθ : (Q : ℝ) ≤ H ^ θ) (hH : 0 < H) (hHN : H ≤ 2 * N) (hN : 1 ≤ N) :
    bigU θ δ H Q ≤ 5 * N ^ 2 := by
  -- Bound each summand: δ * (Q:ℝ) ≤ 2*N^2 and H^(1-θ) ≤ 2*N.
  have h_bound : δ * (Q : ℝ) ≤ 2 * N^2 ∧ H ^ (1 - θ) ≤ 2 * N := by
    constructor;
    · nlinarith [ show ( Q : ℝ ) ≤ 2 * N by exact le_trans hQθ ( by exact le_trans ( Real.rpow_le_rpow ( by positivity ) ( show H ≤ 2 * N by linarith ) ( by positivity ) ) ( by exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) hθ1.le ) ( by norm_num ) ) ) ];
    · exact le_trans ( Real.rpow_le_rpow ( by positivity ) hHN ( by linarith ) ) ( by exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show 1 - θ ≤ 1 by linarith ) ) ( by norm_num ) );
  exact le_trans ( add_le_add_three le_rfl h_bound.1 h_bound.2 ) ( by nlinarith )

/-
Aggregated `σ⁻` over determinant classes: `∑ σ⁻(QD-Ps) ≤ Cσ · U_H`.
-/
theorem detSum_sigmaMinus (hσ : SumSigmaMinusBound) (α θ : ℝ) :
    ∃ Cσ : ℝ, 0 < Cσ ∧ ∀ (P Q : ℤ) (δ H : ℝ), IsCoprime P Q → 1 ≤ Q → 0 < δ → 0 < H →
      (∀ s ∈ Finset.Ico 0 Q, ∀ D ∈ Dallset α δ H P Q s,
        |((Q * D - P * s : ℤ) : ℝ)| ≤ δ * (Q : ℝ) + 2 * H ^ (1 - θ)) →
      (∑ x ∈ (Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s), sigmaMinus (Q * x.2 - P * x.1))
        ≤ Cσ * bigU θ δ H Q := by
  obtain ⟨ Kσ, hKσ, hσb ⟩ := hσ;
  refine' ⟨ 4 * Kσ, by positivity, fun P Q δ H hPQ hQ hδ hH hbnd => _ ⟩;
  -- Apply `sum_even_det_le` with `Y := δ * (Q : ℝ) + 2 * H ^ (1 - θ)`.
  have h_sum_even_det : ∑ x ∈ (Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s), sigmaMinus (Q * x.snd - P * x.fst) ≤ 2 * ∑ n ∈ Finset.Icc 1 ⌊δ * (Q : ℝ) + 2 * H ^ (1 - θ)⌋, sigmaMinus n := by
    convert sum_even_det_le P Q hPQ hQ α δ H ( δ * Q + 2 * H ^ ( 1 - θ ) ) ( by positivity ) hbnd sigmaMinus _ _ _ using 1;
    · exact fun n => Finset.sum_nonneg fun _ _ => by positivity;
    · unfold sigmaMinus; aesop;
    · unfold sigmaMinus; norm_num;
  -- Apply `hσb` to bound the sum.
  have h_sum_bound : ∑ n ∈ Finset.Icc 1 ⌊δ * (Q : ℝ) + 2 * H ^ (1 - θ)⌋, sigmaMinus n ≤ Kσ * (δ * (Q : ℝ) + 2 * H ^ (1 - θ) + 2) := by
    refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.Icc_subset_Icc_right ( Int.floor_mono ( show δ * Q + 2 * H ^ ( 1 - θ ) ≤ δ * Q + 2 * H ^ ( 1 - θ ) + 2 by linarith ) ) ) fun _ _ _ => _ ) _;
    · exact Finset.sum_nonneg fun _ _ => by positivity;
    · exact hσb _ ( by nlinarith [ show ( Q : ℝ ) ≥ 1 by norm_cast, show ( H : ℝ ) ^ ( 1 - θ ) ≥ 0 by positivity ] );
  unfold bigU; nlinarith [ show ( Q : ℝ ) ≥ 1 by norm_cast, show ( 0 : ℝ ) ≤ δ * Q by positivity, show ( 0 : ℝ ) ≤ 2 * H ^ ( 1 - θ ) by positivity ] ;

/-
Aggregated count of nonzero determinant classes: `#{Δ ≠ 0} ≤ 4 · U_H`.
-/
theorem detSum_count (P Q : ℤ) (hPQ : IsCoprime P Q) (hQ : 1 ≤ Q)
    (α δ H θ : ℝ) (hδ : 0 < δ) (hH : 0 < H)
    (hbnd : ∀ s ∈ Finset.Ico 0 Q, ∀ D ∈ Dallset α δ H P Q s,
      |((Q * D - P * s : ℤ) : ℝ)| ≤ δ * (Q : ℝ) + 2 * H ^ (1 - θ)) :
    (((((Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s)).filter
        (fun x => Q * x.2 - P * x.1 ≠ 0)).card : ℝ)) ≤ 4 * bigU θ δ H Q := by
  refine' le_trans _ ( mul_le_mul_of_nonneg_left ( show bigU θ δ H Q ≥ δ * Q / 2 + H ^ ( 1 - θ ) by
                                                    unfold bigU; linarith [ show ( Q : ℝ ) ≥ 1 by norm_cast, show ( 1 : ℝ ) ≥ 0 by norm_num, show ( δ * Q : ℝ ) ≥ 0 by positivity, show ( H ^ ( 1 - θ ) : ℝ ) ≥ 0 by positivity ] ; ) zero_le_four );
  have := @sum_even_det_le P Q hPQ hQ α δ H ( δ * Q + 2 * H ^ ( 1 - θ ) ) ( by positivity ) hbnd ( fun n => if n = 0 then 0 else 1 ) ?_ ?_ ?_ <;> norm_num at *;
  · convert this.trans _ using 1;
    · norm_num [ Finset.sum_ite ];
    · rw [ Finset.sum_congr rfl fun x hx => if_neg <| by linarith [ Finset.mem_Icc.mp hx ] ] ; norm_num;
      linarith [ Int.floor_le ( δ * Q + 2 * H ^ ( 1 - θ ) ), show ( ⌊δ * Q + 2 * H ^ ( 1 - θ ) ⌋.toNat : ℝ ) ≤ δ * Q + 2 * H ^ ( 1 - θ ) by exact_mod_cast Nat.floor_le ( by positivity ) ];
  · exact fun n => by split_ifs <;> norm_num;

/-
Aggregated `τ` over determinant classes: `∑ τ(QD-Ps) ≤ Cτ · U_H · log N`.
-/
theorem detSum_tau (hτ : SumTauBound) (α θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Cτ N0 : ℝ, 0 < Cτ ∧ 2 ≤ N0 ∧ ∀ (P Q : ℤ) (N δ H : ℝ),
      IsCoprime P Q → 1 ≤ Q →
      N0 ≤ N → 0 < δ → δ ≤ N → 0 < H → H ≤ 2 * N → (Q : ℝ) ≤ H ^ θ →
      (∀ s ∈ Finset.Ico 0 Q, ∀ D ∈ Dallset α δ H P Q s,
        |((Q * D - P * s : ℤ) : ℝ)| ≤ δ * (Q : ℝ) + 2 * H ^ (1 - θ)) →
      (∑ x ∈ (Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s), (tau (Q * x.2 - P * x.1) : ℝ))
        ≤ Cτ * bigU θ δ H Q * Real.log N := by
  obtain ⟨ Kτ, hKτ, hτb ⟩ := hτ;
  obtain ⟨ Cl, Nl, hCl, hNl, h4U ⟩ := log_4U_le;
  refine' ⟨ 4 * 2 * Kτ * Cl, Max.max Nl 2, _, _, _ ⟩ <;> norm_num;
  · positivity;
  · intro P Q N δ H hPQ hQ hN hN2 hδ hδN hH hHN hQθ hbnd
    have hY : 0 ≤ δ * (Q : ℝ) + 2 * H ^ (1 - θ) := by
      positivity;
    have h_sum_even_det_le : (∑ x ∈ (Finset.Ico 0 Q).sigma (fun s => Dallset α δ H P Q s), (tau (Q * x.2 - P * x.1) : ℝ)) ≤ 2 * (∑ n ∈ Finset.Icc (1 : ℤ) ⌊δ * (Q : ℝ) + 2 * H ^ (1 - θ) + 2⌋, (tau n : ℝ)) := by
      apply sum_even_det_le P Q hPQ hQ α δ H (δ * (Q : ℝ) + 2 * H ^ (1 - θ) + 2) (by linarith) (fun s hs D hD => by
        exact le_add_of_le_of_nonneg ( mod_cast hbnd s ( Finset.mem_Ico.mp hs |>.1 ) ( Finset.mem_Ico.mp hs |>.2 ) D hD ) zero_le_two) (fun n => (tau n : ℝ)) (fun n => Nat.cast_nonneg _) (fun n => by
        unfold tau; simp +decide [ Int.natAbs_neg ] ;) (by
      unfold tau; norm_num;);
    refine' le_trans h_sum_even_det_le ( le_trans ( mul_le_mul_of_nonneg_left ( hτb _ _ ) zero_le_two ) _ );
    · linarith;
    · have h_log_bound : Real.log (2 * (δ * (Q : ℝ) + 2 * H ^ (1 - θ) + 2)) ≤ Cl * Real.log N := by
        refine le_trans ?_ ( h4U N ( bigU θ δ H Q ) hN ?_ ?_ );
        · unfold bigU; ring_nf;
          exact Real.log_le_log ( by positivity ) ( by nlinarith [ show ( Q : ℝ ) ≥ 1 by norm_cast ] );
        · exact le_add_of_le_of_nonneg ( le_add_of_nonneg_right <| by positivity ) <| by positivity;
        · apply bigU_le;
          all_goals linarith;
      have h_bigU_bound : δ * (Q : ℝ) + 2 * H ^ (1 - θ) + 2 ≤ 2 * bigU θ δ H Q := by
        unfold bigU;
        nlinarith [ show ( Q : ℝ ) ≥ 1 by norm_cast ];
      refine' le_trans ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left h_log_bound <| by positivity ) <| by positivity ) _;
      nlinarith [ show 0 ≤ Kτ * Cl * Real.log N by exact mul_nonneg ( mul_nonneg hKτ.le hCl.le ) ( Real.log_nonneg ( by linarith ) ) ]

/-- **Lemma 9.1 (Large-block divisor estimate).**
Let `α > 0` be irrational, with the Diophantine constants `γ ∈ (0,1)`,
`θ ∈ (1/(1+γ),1)`, and `c > 0` from Lemma 5.1.  Assume the bilinear estimate
(Lemma 3.2) and the elementary summatory estimates (Lemma 2.1(iii)).  Then for
every fixed `ε > 0` there are a constant `Cbnd > 0` and a threshold `H₀` such
that, whenever `K > 2/α`, `H₀ ≤ H`, `Kδ < H ≤ 2N`, `0 < δ ≤ N`, and `P, Q` are
the coprime integers from Lemma 5.1 at `M = Hᶿ` (so `1 ≤ Q ≤ Hᶿ`,
`Q ≥ c·H^{θγ}`, `|Qα - P| ≤ H^{-θ}`, `P > 0`), one has

`Σ_H ≤ Cbnd · (L_H V_H U_H log N + U_H(L_H+V_H)(log N)² + U_H L_H Nᵋ + L_H V_H Nᵋ)`.

The hypotheses `hαirr` (irrationality of `α`), `hγ1` (`γ < 1`), `hcdio`/`hQlo`
(the lower bound `c·H^{θγ} ≤ Q` from Lemma 5.1) are kept to faithfully reflect the
manuscript's standing assumptions (α a positive irrational with finite
irrationality exponent, `P,Q` supplied by Lemma 5.1), even though the proof of this
particular estimate does not consume them; the lower bound on `Q` is used in the
dyadic summation (Lemma 10.1) instead. -/
theorem lemma_9_1
    (α : ℝ) (hα : 0 < α) (hαirr : Irrational α)
    (γ θ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1)
    (cdio : ℝ) (hcdio : 0 < cdio)
    (hbil : BilinearEstimate) (hσ : SumSigmaMinusBound) (hτ : SumTauBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Cbnd H0 : ℝ), 0 < Cbnd ∧
      ∀ (N δ H : ℝ) (P Q : ℤ) (K : ℝ),
        2 / α < K → H0 ≤ H → K * δ < H → H ≤ 2 * N → 0 < δ → δ ≤ N →
        IsCoprime P Q → 1 ≤ Q → 0 < P →
        (Q : ℝ) ≤ H ^ θ → cdio * H ^ (θ * γ) ≤ (Q : ℝ) →
        |(Q : ℝ) * α - (P : ℝ)| ≤ H ^ (-θ) →
        Sblock α N δ H ≤ Cbnd *
          (bigL N H * bigV H Q * bigU θ δ H Q * Real.log N
            + bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2
            + bigU θ δ H Q * bigL N H * N ^ ε
            + bigL N H * bigV H Q * N ^ ε) := by
  have hθ0' : (0 : ℝ) < θ := lt_of_le_of_lt (by positivity) hθ0
  obtain ⟨Kbil, Hb, hKbil, hHb, hIB⟩ := inner_bilinear hbil α hα θ hθ0' hθ1 ε hε
  obtain ⟨Cz, hCz, hZ⟩ := inner_zero_bound α hα ε hε
  obtain ⟨Cσ, hCσ, hSσ⟩ := detSum_sigmaMinus hσ α θ
  obtain ⟨Cτ, Nτ, hCτ, hNτ, hSτ⟩ := detSum_tau hτ α θ hθ0' hθ1
  obtain ⟨Cl, Nl, hCl, hNl, hL2X⟩ := log_2X_le α hα
  refine ⟨Kbil * Cσ * Cl + Kbil * Cτ * Cl + 4 * Kbil + Cz,
    max Hb (max (2 * Nτ) (max (2 * Nl) 2)), by positivity, ?_⟩
  intro N δ H P Q K hK hH0 hKδ hHN hδ hδN hPQ hQ hP hQθ hQlo hdio
  have e1 : Hb ≤ H := le_trans (le_max_left _ _) hH0
  have e2 : 2 * Nτ ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH0
  have e3 : 2 * Nl ≤ H :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hH0
  have e4 : (2 : ℝ) ≤ H :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hH0
  have hHpos : 0 < H := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNτ' : Nτ ≤ N := by linarith
  have hNl' : Nl ≤ N := by linarith
  have hQpos : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hbL : 0 ≤ bigL N H :=
    le_min (Real.sqrt_nonneg _) (div_nonneg (by linarith) hHpos.le)
  have hbV : 0 ≤ bigV H Q :=
    add_nonneg zero_le_one (div_nonneg hHpos.le (by exact_mod_cast hQpos.le))
  have hbU : 0 ≤ bigU θ δ H Q :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg hδ.le (by exact_mod_cast hQpos.le)))
      (Real.rpow_nonneg hHpos.le _)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hNε : 0 ≤ N ^ ε := Real.rpow_nonneg (by linarith) _
  have hlog2X : Real.log (2 * ((5 + 4 * α) * N)) ≤ Cl * Real.log N := hL2X N hNl'
  have hlog2X0 : 0 ≤ Real.log (2 * ((5 + 4 * α) * N)) := Real.log_nonneg (by nlinarith)
  have hbnd : ∀ s ∈ Finset.Ico (0 : ℤ) Q, ∀ D ∈ Dallset α δ H P Q s,
      |((Q * D - P * s : ℤ) : ℝ)| ≤ δ * (Q : ℝ) + 2 * H ^ (1 - θ) :=
    fun s _ D hD => det_bound α δ H θ P Q s D hHpos hQpos hdio hD
  refine le_trans (block_to_inner α N δ H P Q K hα hK hQ hKδ hHN hδ) ?_
  rw [Finset.sum_sigma']
  set SD := (Finset.Ico (0 : ℤ) Q).sigma (fun s => Dallset α δ H P Q s) with hSDdef
  set A := bigL N H * bigV H Q * Real.log (2 * ((5 + 4 * α) * N)) with hAdef
  set B := (bigL N H + bigV H Q) * Real.log (2 * ((5 + 4 * α) * N)) with hBdef
  set C := bigL N H * N ^ ε with hCdef
  have hSσtot : (∑ x ∈ SD, sigmaMinus (Q * x.2 - P * x.1)) ≤ Cσ * bigU θ δ H Q :=
    hSσ P Q δ H hPQ hQ hδ hHpos hbnd
  have hSτtot : (∑ x ∈ SD, (tau (Q * x.2 - P * x.1) : ℝ)) ≤ Cτ * bigU θ δ H Q * Real.log N :=
    hSτ P Q N δ H hPQ hQ hNτ' hδ hδN hHpos hHN hQθ hbnd
  have hcard : (((SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0)).card : ℝ)) ≤ 4 * bigU θ δ H Q :=
    detSum_count P Q hPQ hQ α δ H θ hδ hHpos hbnd
  rw [← Finset.sum_filter_add_sum_filter_not SD (fun x => Q * x.2 - P * x.1 ≠ 0)]
  -- Part 1: nonzero determinants
  have hpart1 : (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0),
        INNERsum α δ H N P Q x.1 x.2)
      ≤ Kbil * Cσ * Cl * (bigL N H * bigV H Q * bigU θ δ H Q * Real.log N)
        + Kbil * Cτ * Cl * (bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2)
        + 4 * Kbil * (bigU θ δ H Q * bigL N H * N ^ ε) := by
    have key : ∀ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0),
        INNERsum α δ H N P Q x.1 x.2
          ≤ Kbil * (A * sigmaMinus (Q * x.2 - P * x.1) + B * (tau (Q * x.2 - P * x.1) : ℝ) + C) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxmem := hx.1
      rw [hSDdef, Finset.mem_sigma] at hxmem
      exact hIB N δ H P Q x.1 x.2 K hK e1 hKδ hHN hδ hδN hPQ hQ hP hQθ hdio hx.2 hxmem.2
    refine le_trans (Finset.sum_le_sum key) ?_
    have hfact : (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0),
          Kbil * (A * sigmaMinus (Q * x.2 - P * x.1) + B * (tau (Q * x.2 - P * x.1) : ℝ) + C))
        = Kbil * (A * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), sigmaMinus (Q * x.2 - P * x.1))
            + B * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), (tau (Q * x.2 - P * x.1) : ℝ))
            + C * ((SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0)).card : ℝ)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hfact]
    have hSσF : (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), sigmaMinus (Q * x.2 - P * x.1))
        ≤ Cσ * bigU θ δ H Q :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => by unfold sigmaMinus; positivity)) hSσtot
    have hSτF : (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), (tau (Q * x.2 - P * x.1) : ℝ))
        ≤ Cτ * bigU θ δ H Q * Real.log N :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => by positivity)) hSτtot
    have hA0 : 0 ≤ A := by rw [hAdef]; exact mul_nonneg (mul_nonneg hbL hbV) hlog2X0
    have hB0 : 0 ≤ B := by rw [hBdef]; exact mul_nonneg (add_nonneg hbL hbV) hlog2X0
    have hC0 : 0 ≤ C := by rw [hCdef]; exact mul_nonneg hbL hNε
    have hSσ0 : 0 ≤ (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), sigmaMinus (Q * x.2 - P * x.1)) :=
      Finset.sum_nonneg (fun x _ => by unfold sigmaMinus; positivity)
    have hSτ0 : 0 ≤ (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), (tau (Q * x.2 - P * x.1) : ℝ)) :=
      Finset.sum_nonneg (fun x _ => by positivity)
    have hcard0 : 0 ≤ ((SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0)).card : ℝ) := by positivity
    -- term bounds
    have tA : A * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), sigmaMinus (Q * x.2 - P * x.1))
        ≤ Cσ * Cl * (bigL N H * bigV H Q * bigU θ δ H Q * Real.log N) := by
      have h1 : A ≤ bigL N H * bigV H Q * (Cl * Real.log N) := by
        rw [hAdef]; nlinarith [mul_nonneg hbL hbV, hlog2X]
      calc A * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), sigmaMinus (Q * x.2 - P * x.1))
          ≤ (bigL N H * bigV H Q * (Cl * Real.log N)) * (Cσ * bigU θ δ H Q) :=
            mul_le_mul h1 hSσF hSσ0 (by positivity)
        _ = Cσ * Cl * (bigL N H * bigV H Q * bigU θ δ H Q * Real.log N) := by ring
    have tB : B * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), (tau (Q * x.2 - P * x.1) : ℝ))
        ≤ Cτ * Cl * (bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2) := by
      have h1 : B ≤ (bigL N H + bigV H Q) * (Cl * Real.log N) := by
        rw [hBdef]; nlinarith [add_nonneg hbL hbV, hlog2X]
      calc B * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), (tau (Q * x.2 - P * x.1) : ℝ))
          ≤ ((bigL N H + bigV H Q) * (Cl * Real.log N)) * (Cτ * bigU θ δ H Q * Real.log N) :=
            mul_le_mul h1 hSτF hSτ0 (by positivity)
        _ = Cτ * Cl * (bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2) := by ring
    have tC : C * ((SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0)).card : ℝ)
        ≤ 4 * (bigU θ δ H Q * bigL N H * N ^ ε) := by
      calc C * ((SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0)).card : ℝ)
          ≤ C * (4 * bigU θ δ H Q) := mul_le_mul_of_nonneg_left hcard hC0
        _ = 4 * (bigU θ δ H Q * bigL N H * N ^ ε) := by rw [hCdef]; ring
    have hexpand :
        Kbil * (A * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), sigmaMinus (Q * x.2 - P * x.1))
            + B * (∑ x ∈ SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0), (tau (Q * x.2 - P * x.1) : ℝ))
            + C * ((SD.filter (fun x => Q * x.2 - P * x.1 ≠ 0)).card : ℝ))
          ≤ Kbil * (Cσ * Cl * (bigL N H * bigV H Q * bigU θ δ H Q * Real.log N)
              + Cτ * Cl * (bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2)
              + 4 * (bigU θ δ H Q * bigL N H * N ^ ε)) := by
      apply mul_le_mul_of_nonneg_left _ hKbil.le
      linarith [tA, tB, tC]
    refine le_trans hexpand (le_of_eq ?_); ring
  -- Part 2: zero determinant (at most one pair)
  have hpart2 : (∑ x ∈ SD.filter (fun x => ¬ (Q * x.2 - P * x.1 ≠ 0)),
        INNERsum α δ H N P Q x.1 x.2)
      ≤ Cz * bigL N H * bigV H Q * N ^ ε := by
    have key2 : ∀ x ∈ SD.filter (fun x => ¬ (Q * x.2 - P * x.1 ≠ 0)),
        INNERsum α δ H N P Q x.1 x.2 ≤ Cz * bigL N H * bigV H Q * N ^ ε :=
      fun x _ => hZ N δ H P Q x.1 x.2 K hK hKδ hHN hδ hδN hQ hP
    have hcard2 : (SD.filter (fun x => ¬ (Q * x.2 - P * x.1 ≠ 0))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      have haz : Q * a.2 - P * a.1 = 0 := by simpa using ha.2
      have hbz : Q * b.2 - P * b.1 = 0 := by simpa using hb.2
      have hamem := ha.1; rw [hSDdef, Finset.mem_sigma, Finset.mem_Ico] at hamem
      have hbmem := hb.1; rw [hSDdef, Finset.mem_sigma, Finset.mem_Ico] at hbmem
      obtain ⟨h1, h2⟩ := det_inj P Q hPQ hQ a.1 a.2 b.1 b.2 hamem.1.1 hamem.1.2
        hbmem.1.1 hbmem.1.2 (by rw [haz, hbz])
      obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
      simp_all
    calc (∑ x ∈ SD.filter (fun x => ¬ (Q * x.2 - P * x.1 ≠ 0)), INNERsum α δ H N P Q x.1 x.2)
        ≤ (∑ x ∈ SD.filter (fun x => ¬ (Q * x.2 - P * x.1 ≠ 0)), Cz * bigL N H * bigV H Q * N ^ ε) :=
          Finset.sum_le_sum key2
      _ = ((SD.filter (fun x => ¬ (Q * x.2 - P * x.1 ≠ 0))).card : ℝ) * (Cz * bigL N H * bigV H Q * N ^ ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (Cz * bigL N H * bigV H Q * N ^ ε) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard2
      _ = Cz * bigL N H * bigV H Q * N ^ ε := by ring
  -- combine
  refine le_trans (add_le_add hpart1 hpart2) ?_
  have hT1 : 0 ≤ bigL N H * bigV H Q * bigU θ δ H Q * Real.log N := by positivity
  have hT2 : 0 ≤ bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2 := by positivity
  have hT3 : 0 ≤ bigU θ δ H Q * bigL N H * N ^ ε := by positivity
  have hT4 : 0 ≤ bigL N H * bigV H Q * N ^ ε := by positivity
  nlinarith [hT1, hT2, hT3, hT4, hKbil.le, hCσ.le, hCτ.le, hCl.le, hCz.le,
    mul_nonneg (mul_nonneg hKbil.le hCσ.le) hCl.le,
    mul_nonneg (mul_nonneg hKbil.le hCτ.le) hCl.le]

end NearCollisions


/-! ## NCDyadic -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-- The set of dyadic exponents `j` with `Kδ < 2ʲ ≤ 2N`. -/
noncomputable def dyadicExps (K δ N : ℝ) (J : ℕ) : Finset ℕ :=
  (Finset.range (J + 1)).filter (fun j => K * δ < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * N)

/-- The set of *all* dyadic exponents `j` with `2ʲ ≤ 2N` (no lower cut). -/
noncomputable def allDy (N : ℝ) (J : ℕ) : Finset ℕ :=
  (Finset.range (J + 1)).filter (fun j => (2 : ℝ) ^ j ≤ 2 * N)

theorem dyadicExps_subset_allDy (K δ N : ℝ) (J : ℕ) :
    dyadicExps K δ N J ⊆ allDy N J := by
  intro j hj
  simp only [dyadicExps, allDy, Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨hj.1, hj.2.2⟩

/-
A fixed power of `log N` is eventually dominated by any positive power of `N`.
-/
theorem log_pow_le_rpow (p : ℝ) (hp : 0 < p) (m : ℕ) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → (Real.log N) ^ m ≤ N ^ p := by
  -- Use the Mathlib fact `isLittleO_log_rpow_rpow_atTop : ∀ {s : ℝ} (r : ℝ), 0 < s → (fun x => Real.log x ^ r) =o[Filter.atTop] fun x => x ^ s`.
  have h_log_pow : (fun x : ℝ => (Real.log x) ^ m) =o[Filter.atTop] (fun x : ℝ => x ^ p) := by
    simpa using isLittleO_log_rpow_rpow_atTop ( m : ℝ ) hp;
  rw [ Asymptotics.isLittleO_iff ] at h_log_pow;
  obtain ⟨ N0, hN0 ⟩ := Filter.eventually_atTop.mp ( h_log_pow zero_lt_one );
  exact ⟨ Max.max N0 1, le_max_right _ _, fun N hN => le_of_abs_le <| by simpa [ abs_of_nonneg ( Real.rpow_nonneg ( by linarith [ le_max_right N0 1 ] : 0 ≤ N ) _ ) ] using hN0 N <| le_trans ( le_max_left _ _ ) hN ⟩

/-
**Dyadic estimate (corrected).** For `η ∈ [0,1]`,
`∑_{H} L_H · H^η ≪ N^{(1+η)/2} · log N`, where `H = 2ʲ` ranges over dyadic
values with `H ≤ 2N`.  The factor `log N` is the correction from the review note
(needed at `η = 0`, harmless for `η > 0`).
-/
theorem dyadic_bigL_pow (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (J : ℕ), 2 ≤ N →
      (∑ j ∈ allDy N J, bigL N ((2 : ℝ) ^ j) * ((2 : ℝ) ^ j) ^ η)
        ≤ C * N ^ ((1 + η) / 2) * Real.log N := by
  -- By `dyadic_count`, there is C0 > 0 with `((allDy N J).card : ℝ) ≤ C0 * Real.log N` for N ≥ 2.
  obtain ⟨C0, hC0_pos, hC0⟩ : ∃ C0 : ℝ, 0 < C0 ∧ ∀ N : ℝ, ∀ J : ℕ, 2 ≤ N → (allDy N J).card ≤ C0 * Real.log N := by
    refine' ⟨ 8, by norm_num, fun N J hN => _ ⟩;
    -- The number of dyadic exponents $j$ with $2^j \leq 2N$ is at most $\log_2(2N) + 1$.
    have h_card : (allDy N J).card ≤ Nat.floor (Real.logb 2 (2 * N)) + 1 := by
      refine' le_trans ( Finset.card_le_card _ ) _;
      exact Finset.Icc 0 ( Nat.floor ( Real.logb 2 ( 2 * N ) ) );
      · intro j hj; simp_all +decide [ allDy ];
        exact Nat.le_floor <| by rw [ Real.le_logb_iff_rpow_le ] <;> norm_num <;> linarith;
      · norm_num;
    -- Since $\log_2(2N) = \log_2(2) + \log_2(N) = 1 + \log_2(N)$, we have $\lfloor \log_2(2N) \rfloor \leq 1 + \log_2(N)$.
    have h_log : Real.logb 2 (2 * N) ≤ 1 + Real.log N / Real.log 2 := by
      rw [ Real.logb_mul ( by positivity ) ( by positivity ), Real.logb ] ; ring_nf ; norm_num;
      rw [ Real.logb, inv_mul_eq_div ];
    refine le_trans ( Nat.cast_le.mpr h_card ) ?_;
    have := Nat.floor_le ( show 0 ≤ Real.logb 2 ( 2 * N ) by exact Real.logb_nonneg ( by norm_num ) ( by linarith ) ) ; norm_num at * ; nlinarith [ Real.log_two_gt_d9, Real.log_le_log ( by norm_num ) hN, mul_div_cancel₀ ( Real.log N ) ( ne_of_gt ( Real.log_pos one_lt_two ) ) ] ;
  refine' ⟨ 2 * C0, by positivity, fun N J hN => _ ⟩;
  -- Apply the pointwise bound to each term in the sum.
  have h_pointwise : ∀ j ∈ allDy N J, bigL N ((2 : ℝ) ^ j) * ((2 : ℝ) ^ j) ^ η ≤ (2 * N) ^ ((1 + η) / 2) := by
    intros j hj
    have h_term : bigL N ((2 : ℝ)^j) * ((2 : ℝ)^j)^η ≤ (Real.sqrt (2 * N))^(1 - η) * (2 * N / (2 : ℝ)^j)^η * ((2 : ℝ)^j)^η := by
      unfold bigL;
      gcongr;
      cases min_cases ( Real.sqrt ( 2 * N ) ) ( 2 * N / 2 ^ j ) <;> simp_all +decide [ Real.rpow_sub ];
      · exact le_trans ( by rw [ ← Real.rpow_add ( by positivity ), sub_add_cancel, Real.rpow_one ] ) ( mul_le_mul_of_nonneg_left ( Real.rpow_le_rpow ( by positivity ) ‹_› ( by positivity ) ) ( by positivity ) );
      · refine' le_trans _ ( mul_le_mul_of_nonneg_right ( Real.rpow_le_rpow ( by positivity ) ( show ( Real.sqrt 2 * Real.sqrt N ) ≥ 2 * N / 2 ^ j by linarith ) ( by linarith ) ) ( by positivity ) );
        rw [ ← Real.rpow_add ( by positivity ), sub_add_cancel, Real.rpow_one ];
    convert h_term using 1 ; rw [ Real.sqrt_eq_rpow, ← Real.rpow_mul ( by positivity ) ] ; ring;
    rw [ show ( N * 2 ) ^ ( 1 / 2 + η * ( 1 / 2 ) ) = ( N * 2 ) ^ ( 1 / 2 + η * ( -1 / 2 ) ) * ( N * 2 ) ^ ( η ) by rw [ ← Real.rpow_add ( by positivity ) ] ; ring ] ; ring;
    rw [ mul_assoc, ← Real.mul_rpow ( by positivity ) ( by positivity ) ] ; ring ; norm_num [ show ( 2 : ℝ ) ^ j ≠ 0 by positivity ] ;
    norm_num [ mul_assoc, ← mul_pow ];
  refine' le_trans ( Finset.sum_le_sum h_pointwise ) _;
  norm_num [ Real.mul_rpow ( by positivity : ( 0 : ℝ ) ≤ 2 ) ( by positivity : ( 0 : ℝ ) ≤ N ) ];
  refine' le_trans ( mul_le_mul_of_nonneg_right ( hC0 N J hN ) ( by positivity ) ) _;
  nlinarith [ show 0 ≤ C0 * Real.log N * N ^ ( ( 1 + η ) / 2 ) by exact mul_nonneg ( mul_nonneg hC0_pos.le ( Real.log_nonneg ( by linarith ) ) ) ( Real.rpow_nonneg ( by linarith ) _ ), show ( 2 : ℝ ) ^ ( ( 1 + η ) / 2 ) ≤ 2 by exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by norm_num ) ( show ( 1 + η ) / 2 ≤ 1 by linarith ) ) ( by norm_num ) ]

/-
Dyadic geometric sum without the `L_H` weight, for a positive exponent:
`∑_{H} H^a ≪ N^a` (`H = 2ʲ ≤ 2N`).
-/
theorem dyadic_pow (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (J : ℕ), 2 ≤ N →
      (∑ j ∈ allDy N J, ((2 : ℝ) ^ j) ^ a) ≤ C * N ^ a := by
  refine' ⟨ ( 2 ^ a ) / ( 2 ^ a - 1 ) * 2 ^ a, _, _ ⟩;
  · exact mul_pos ( div_pos ( by positivity ) ( sub_pos.mpr ( Real.one_lt_rpow ( by norm_num ) ha0 ) ) ) ( by positivity );
  · intro N J hN
    have h_geom_sum : ∑ j ∈ allDy N J, ((2 : ℝ) ^ j) ^ a ≤ ((2 : ℝ) ^ a) / ((2 : ℝ) ^ a - 1) * ((2 : ℝ) ^ (Nat.floor (Real.logb 2 (2 * N))) : ℝ) ^ a := by
      have h_geom_sum : ∑ j ∈ Finset.range (Nat.floor (Real.logb 2 (2 * N)) + 1), ((2 : ℝ) ^ j) ^ a ≤ ((2 : ℝ) ^ a) / ((2 : ℝ) ^ a - 1) * ((2 : ℝ) ^ (Nat.floor (Real.logb 2 (2 * N))) : ℝ) ^ a := by
        have h_geom_sum : ∑ j ∈ Finset.range (Nat.floor (Real.logb 2 (2 * N)) + 1), ((2 : ℝ) ^ a) ^ j ≤ ((2 : ℝ) ^ a) ^ (Nat.floor (Real.logb 2 (2 * N)) + 1) / ((2 : ℝ) ^ a - 1) := by
          rw [ geom_sum_eq ];
          · exact div_le_div_of_nonneg_right ( sub_le_self _ zero_le_one ) ( sub_nonneg_of_le ( Real.one_le_rpow ( by norm_num ) ha0.le ) );
          · exact ne_of_gt ( Real.one_lt_rpow ( by norm_num ) ha0 );
        convert h_geom_sum using 1 <;> norm_num [ ← Real.rpow_natCast, ← Real.rpow_mul, mul_comm ] ; ring;
        rw [ Real.rpow_add ] <;> norm_num ; ring;
      refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg _ _ ) h_geom_sum;
      · intro j hj; simp_all +decide [ allDy ] ;
        exact Nat.le_floor <| by rw [ Real.le_logb_iff_rpow_le ] <;> norm_num <;> linarith;
      · exact fun _ _ _ => by positivity;
    -- Since $2^{\lfloor \log_2(2N) \rfloor} \leq 2N$, we have $(2^{\lfloor \log_2(2N) \rfloor})^a \leq (2N)^a$.
    have h_exp_le : ((2 : ℝ) ^ (Nat.floor (Real.logb 2 (2 * N))) : ℝ) ^ a ≤ (2 * N) ^ a := by
      exact Real.rpow_le_rpow ( by positivity ) ( by have := Nat.floor_le ( Real.logb_nonneg one_lt_two ( by linarith : ( 1 : ℝ ) ≤ 2 * N ) ) ; rw [ Real.le_logb_iff_rpow_le ] at this <;> norm_cast at * ; linarith ) ( by positivity );
    convert h_geom_sum.trans ( mul_le_mul_of_nonneg_left h_exp_le <| div_nonneg ( Real.rpow_nonneg zero_le_two _ ) <| sub_nonneg.mpr <| Real.one_le_rpow one_le_two ha0.le ) using 1 ; rw [ Real.mul_rpow ( by positivity ) ( by positivity ) ] ; ring

/-
The number of dyadic blocks `H = 2ʲ ≤ 2N` is `≪ log N`.
-/
theorem dyadic_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (J : ℕ), 2 ≤ N →
      ((allDy N J).card : ℝ) ≤ C * Real.log N := by
  refine' ⟨ 3 / Real.log 2, _, _ ⟩;
  · positivity;
  · intro N J hN
    have h_card : (allDy N J).card ≤ Nat.floor (Real.log (2 * N) / Real.log 2) + 1 := by
      have h_card : ∀ j ∈ allDy N J, j ≤ Nat.floor (Real.log (2 * N) / Real.log 2) := by
        intro j hj; exact Nat.le_floor <| by rw [ le_div_iff₀ <| Real.log_pos <| by norm_num ] ; simpa using Real.log_le_log ( by positivity ) <| show ( 2 : ℝ ) ^ j ≤ 2 * N from Finset.mem_filter.mp hj |>.2;
      exact le_trans ( Finset.card_le_card fun x hx => Finset.mem_Icc.mpr ⟨ Nat.zero_le _, h_card x hx ⟩ ) ( by simpa );
    rw [ div_mul_eq_mul_div, le_div_iff₀ ] <;> try positivity;
    refine' le_trans ( mul_le_mul_of_nonneg_right ( Nat.cast_le.mpr h_card ) ( Real.log_nonneg one_le_two ) ) _ ; norm_num [ Real.log_mul, show N ≠ 0 by linarith ];
    nlinarith [ Nat.floor_le ( show 0 ≤ ( Real.log 2 + Real.log N ) / Real.log 2 by exact div_nonneg ( add_nonneg ( Real.log_nonneg ( by norm_num ) ) ( Real.log_nonneg ( by linarith ) ) ) ( Real.log_nonneg ( by norm_num ) ) ), Real.log_pos one_lt_two, Real.log_le_log ( by positivity ) hN, mul_div_cancel₀ ( Real.log 2 + Real.log N ) ( ne_of_gt ( Real.log_pos one_lt_two ) ) ]

/-
Absorption (with a `δ` factor): for `q < 1`, eventually `N^q (log N)^k ≤ δ N`,
provided `δ ≥ (log N)^{-10}`.
-/
theorem absorb (q : ℝ) (k : ℕ) (hq : q < 1) :
    ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ (N δ : ℝ), N0 ≤ N → 0 < δ →
      1 ≤ (Real.log N) ^ (10 : ℕ) * δ →
      N ^ q * (Real.log N) ^ k ≤ δ * N := by
  -- Let's choose $N_0$ such that $(\log N_0)^{k+10} \leq N_0^{1-q}$.
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ N ≥ N0, (Real.log N) ^ (k + 10) ≤ N ^ (1 - q) := by
    have := log_pow_le_rpow ( 1 - q ) ( by linarith ) ( k + 10 );
    exact ⟨ Max.max this.choose 2, le_max_right _ _, fun N hN => this.choose_spec.2 N <| le_trans ( le_max_left _ _ ) hN ⟩;
  refine' ⟨ N0, hN0.1, fun N δ hN hδ hδ' => _ ⟩;
  have h_ineq : N ^ q * (Real.log N) ^ k * (Real.log N) ^ 10 ≤ N := by
    convert mul_le_mul_of_nonneg_left ( hN0.2 N hN ) ( Real.rpow_nonneg ( show 0 ≤ N by linarith ) q ) using 1 <;> ring;
    rw [ ← Real.rpow_add ( by linarith ), add_sub_cancel, Real.rpow_one ];
  nlinarith [ show 0 < N ^ q * Real.log N ^ k by exact mul_pos ( Real.rpow_pos_of_pos ( by linarith ) _ ) ( pow_pos ( Real.log_pos ( by linarith ) ) _ ) ]

/-
Absorption (no `δ` factor): for `q < 1`, eventually `N^q (log N)^k ≤ N`.
-/
theorem absorb_free (q : ℝ) (k : ℕ) (hq : q < 1) :
    ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → N ^ q * (Real.log N) ^ k ≤ N := by
  -- Let `p := 1 - q > 0`.
  set p : ℝ := 1 - q
  have hp_pos : 0 < p := by
    exact sub_pos_of_lt hq;
  obtain ⟨ N0, hN0 ⟩ := log_pow_le_rpow p hp_pos k;
  refine' ⟨ Max.max N0 2, le_max_right _ _, fun N hN => _ ⟩;
  convert mul_le_mul_of_nonneg_left ( hN0.2 N ( le_trans ( le_max_left _ _ ) hN ) ) ( Real.rpow_nonneg ( by linarith [ le_max_right N0 2 ] : 0 ≤ N ) q ) using 1 ; rw [ ← Real.rpow_add ( by linarith [ le_max_right N0 2 ] ) ] ; ring;
  aesop

/-- Common Diophantine bounds on `Qf` over the dyadic blocks (the output of
Lemma 5.1): `1 ≤ Q`, `cdio·H^{θγ} ≤ Q ≤ H^θ` for `H = 2ʲ`. -/
def QfBounds (γ θ cdio K : ℝ) (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ) : Prop :=
  ∀ j ∈ dyadicExps K δ N J, 1 ≤ Qf j ∧
    cdio * ((2 : ℝ) ^ j) ^ (θ * γ) ≤ (Qf j : ℝ) ∧ (Qf j : ℝ) ≤ ((2 : ℝ) ^ j) ^ θ

/-
Dyadic summation, term 1: `∑ L_H V_H U_H log N ≪ δN(log N)²`.
-/
theorem dysum_term1 (γ θ cdio K : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1) (hcdio : 0 < cdio) :
    ∃ C N0 : ℝ, 0 < C ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      QfBounds γ θ cdio K N δ J Qf →
      (∑ j ∈ dyadicExps K δ N J,
        bigL N ((2 : ℝ) ^ j) * bigV ((2 : ℝ) ^ j) (Qf j) * bigU θ δ ((2 : ℝ) ^ j) (Qf j) * Real.log N)
        ≤ C * (δ * N * (Real.log N) ^ 2) := by
  -- Apply `dyadic_bigL_pow` to each monomial in the expression.
  obtain ⟨C0, hC0⟩ := dyadic_bigL_pow 0 (by norm_num) (by norm_num);
  obtain ⟨C1, hC1⟩ := dyadic_bigL_pow θ (by
  exact le_trans ( by positivity ) hθ0.le) (by
  linarith)
  obtain ⟨C2, hC2⟩ := dyadic_bigL_pow (1 - θ) (by
  linarith) (by
  linarith [ show 0 ≤ θ by exact le_trans ( by positivity ) hθ0.le ])
  obtain ⟨C3, hC3⟩ := dyadic_bigL_pow (1 - θ * γ) (by
  rw [ div_lt_iff₀ ] at hθ0 <;> nlinarith) (by
  nlinarith [ mul_div_cancel₀ 1 ( by linarith : ( 1 + γ ) ≠ 0 ) ])
  obtain ⟨C4, hC4⟩ := dyadic_bigL_pow 1 (by norm_num) (by norm_num)
  obtain ⟨C5, hC5⟩ := dyadic_bigL_pow (2 - θ - θ * γ) (by
  rw [ div_lt_iff₀ ] at hθ0 <;> nlinarith) (by
  rw [ div_lt_iff₀ ] at hθ0 <;> nlinarith);
  -- Apply `absorb` to each term in the sum.
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ (N : ℝ), N0 ≤ N → ∀ (δ : ℝ), 0 < δ → 1 ≤ (Real.log N) ^ 10 * δ → N ^ (1 / 2 : ℝ) ≤ δ * N ∧ N ^ (1 - θ / 2) ≤ δ * N ∧ N ^ (1 - θ * γ / 2) ≤ δ * N ∧ N ^ ((1 + (2 - θ - θ * γ)) / 2) ≤ δ * N := by
    have h_absorb : ∀ q : ℝ, q < 1 → ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ (N : ℝ), N0 ≤ N → ∀ (δ : ℝ), 0 < δ → 1 ≤ (Real.log N) ^ 10 * δ → N ^ q ≤ δ * N := by
      intros q hq
      obtain ⟨N0, hN0⟩ := absorb q 0 hq
      use N0
      aesop;
    obtain ⟨ N0, hN0₁, hN0₂ ⟩ := h_absorb ( 1 / 2 ) ( by norm_num );
    obtain ⟨ N1, hN1₁, hN1₂ ⟩ := h_absorb ( 1 - θ / 2 ) ( by nlinarith [ mul_div_cancel₀ 1 ( by linarith : ( 1 + γ ) ≠ 0 ) ] );
    obtain ⟨ N2, hN2₁, hN2₂ ⟩ := h_absorb ( 1 - θ * γ / 2 ) ( by nlinarith [ mul_div_cancel₀ 1 ( by linarith : ( 1 + γ ) ≠ 0 ) ] );
    obtain ⟨ N3, hN3₁, hN3₂ ⟩ := h_absorb ( ( 1 + ( 2 - θ - θ * γ ) ) / 2 ) ( by nlinarith [ mul_div_cancel₀ 1 ( by linarith : ( 1 + γ ) ≠ 0 ) ] );
    exact ⟨ Max.max N0 ( Max.max N1 ( Max.max N2 N3 ) ), by norm_num [ hN0₁, hN1₁, hN2₁, hN3₁ ], fun N hN δ hδ hδ' => ⟨ hN0₂ N ( le_trans ( le_max_left _ _ ) hN ) δ hδ hδ', hN1₂ N ( le_trans ( le_max_of_le_right ( le_max_left _ _ ) ) hN ) δ hδ hδ', hN2₂ N ( le_trans ( le_max_of_le_right ( le_max_of_le_right ( le_max_left _ _ ) ) ) hN ) δ hδ hδ', hN3₂ N ( le_trans ( le_max_of_le_right ( le_max_of_le_right ( le_max_right _ _ ) ) ) hN ) δ hδ hδ' ⟩ ⟩;
  refine' ⟨ C0 + C1 + C2 + C3 / cdio + C4 + C5 / cdio, N0, _, _, _ ⟩ <;> try linarith;
  · exact add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg hC0.1 ( le_of_lt hC1.1 ) ) ( le_of_lt hC2.1 ) ) ( div_nonneg hC3.1.le hcdio.le ) ) ( le_of_lt hC4.1 ) ) ( div_nonneg hC5.1.le hcdio.le );
  · intro N δ J Qf hN hδ hδ' hQf
    have h_sum : ∑ j ∈ dyadicExps K δ N J, bigL N (2 ^ j) * bigV (2 ^ j) (Qf j) * bigU θ δ (2 ^ j) (Qf j) * Real.log N ≤ ∑ j ∈ allDy N J, bigL N (2 ^ j) * (1 + δ * (2 ^ j) ^ θ + (2 ^ j) ^ (1 - θ) + (1 / cdio) * (2 ^ j) ^ (1 - θ * γ) + δ * (2 ^ j) + (1 / cdio) * (2 ^ j) ^ (2 - θ - θ * γ)) * Real.log N := by
      refine' le_trans _ ( Finset.sum_le_sum_of_subset_of_nonneg ( dyadicExps_subset_allDy K δ N J ) _ );
      · refine' Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right _ ( Real.log_nonneg <| by linarith [ show 2 ≤ N by linarith ] );
        have h_bound : bigV (2 ^ j) (Qf j) * bigU θ δ (2 ^ j) (Qf j) ≤ 1 + δ * (2 ^ j) ^ θ + (2 ^ j) ^ (1 - θ) + (1 / cdio) * (2 ^ j) ^ (1 - θ * γ) + δ * (2 ^ j) + (1 / cdio) * (2 ^ j) ^ (2 - θ - θ * γ) := by
          have h_bound : bigV (2 ^ j) (Qf j) * bigU θ δ (2 ^ j) (Qf j) ≤ 1 + δ * (Qf j : ℝ) + (2 ^ j) ^ (1 - θ) + (2 ^ j) / (Qf j : ℝ) + δ * (2 ^ j) + (2 ^ j) ^ (2 - θ) / (Qf j : ℝ) := by
            unfold bigV bigU; ring_nf;
            rw [ show ( 2 - θ : ℝ ) = ( 1 - θ ) + 1 by ring, Real.rpow_add ] <;> norm_num ; ring_nf;
            rw [ mul_inv_cancel₀ ( by norm_cast; linarith [ hQf j hj ] ) ] ; ring_nf ; norm_num;
          have h_bound : (Qf j : ℝ) ≤ (2 ^ j) ^ θ ∧ (Qf j : ℝ) ≥ cdio * (2 ^ j) ^ (θ * γ) := by
            exact ⟨ hQf j hj |>.2.2, hQf j hj |>.2.1 ⟩;
          have h_bound : (2 ^ j : ℝ) / (Qf j : ℝ) ≤ (1 / cdio) * (2 ^ j) ^ (1 - θ * γ) ∧ (2 ^ j) ^ (2 - θ) / (Qf j : ℝ) ≤ (1 / cdio) * (2 ^ j) ^ (2 - θ - θ * γ) := by
            constructor <;> rw [ div_mul_eq_mul_div, div_le_div_iff₀ ] <;> try positivity;
            · rw [ Real.rpow_sub ] <;> norm_num;
              rw [ div_mul_eq_mul_div, le_div_iff₀ ] <;> first | positivity | nlinarith [ pow_pos ( zero_lt_two' ℝ ) j ] ;
            · exact lt_of_lt_of_le ( by positivity ) h_bound.2;
            · rw [ show ( 2 - θ : ℝ ) = ( 2 - θ - θ * γ ) + θ * γ by ring, Real.rpow_add ] <;> norm_num ; nlinarith [ show ( 0 : ℝ ) < ( 2 ^ j ) ^ ( 2 - θ - θ * γ ) by positivity, show ( 0 : ℝ ) < ( 2 ^ j ) ^ ( θ * γ ) by positivity ];
            · exact lt_of_lt_of_le ( by positivity ) h_bound.2;
          nlinarith [ show 0 ≤ δ by exact le_of_not_gt fun h => by nlinarith [ show 0 ≤ Real.log N ^ 10 by positivity ] ];
        simpa only [ mul_assoc ] using mul_le_mul_of_nonneg_left h_bound ( show 0 ≤ bigL N ( 2 ^ j ) by exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( mul_nonneg zero_le_two ( by linarith [ show 0 ≤ N by linarith ] ) ) ( by positivity ) ) );
      · intro i hi hi'; refine' mul_nonneg ( mul_nonneg _ _ ) _;
        · exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( mul_nonneg zero_le_two ( by linarith [ show 0 ≤ N by linarith ] ) ) ( by positivity ) );
        · exact add_nonneg ( add_nonneg ( add_nonneg ( add_nonneg ( add_nonneg zero_le_one ( mul_nonneg ( by nlinarith [ show 0 ≤ δ by nlinarith [ show 0 ≤ Real.log N ^ 10 by positivity ] ] ) ( by positivity ) ) ) ( by positivity ) ) ( mul_nonneg ( by positivity ) ( by positivity ) ) ) ( mul_nonneg ( by nlinarith [ show 0 ≤ δ by nlinarith [ show 0 ≤ Real.log N ^ 10 by positivity ] ] ) ( by positivity ) ) ) ( mul_nonneg ( by positivity ) ( by positivity ) );
        · exact Real.log_nonneg ( by linarith );
    -- Apply the bounds from `hC0`, `hC1`, `hC2`, `hC3`, `hC4`, and `hC5`.
    have h_bounds : ∑ j ∈ allDy N J, bigL N (2 ^ j) * (1 + δ * (2 ^ j) ^ θ + (2 ^ j) ^ (1 - θ) + (1 / cdio) * (2 ^ j) ^ (1 - θ * γ) + δ * (2 ^ j) + (1 / cdio) * (2 ^ j) ^ (2 - θ - θ * γ)) * Real.log N ≤
      (C0 * N ^ (1 / 2 : ℝ) + δ * C1 * N ^ ((1 + θ) / 2 : ℝ) + C2 * N ^ ((1 + (1 - θ)) / 2 : ℝ) + (C3 / cdio) * N ^ ((1 + (1 - θ * γ)) / 2 : ℝ) + δ * C4 * N + (C5 / cdio) * N ^ ((1 + (2 - θ - θ * γ)) / 2 : ℝ)) * Real.log N ^ 2 := by
        have h_bounds : ∑ j ∈ allDy N J, bigL N (2 ^ j) * (1 + δ * (2 ^ j) ^ θ + (2 ^ j) ^ (1 - θ) + (1 / cdio) * (2 ^ j) ^ (1 - θ * γ) + δ * (2 ^ j) + (1 / cdio) * (2 ^ j) ^ (2 - θ - θ * γ)) ≤
          (C0 * N ^ (1 / 2 : ℝ) + δ * C1 * N ^ ((1 + θ) / 2 : ℝ) + C2 * N ^ ((1 + (1 - θ)) / 2 : ℝ) + (C3 / cdio) * N ^ ((1 + (1 - θ * γ)) / 2 : ℝ) + δ * C4 * N + (C5 / cdio) * N ^ ((1 + (2 - θ - θ * γ)) / 2 : ℝ)) * Real.log N := by
            convert add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( hC0.2 N J ( by linarith ) ) ( mul_le_mul_of_nonneg_left ( hC1.2 N J ( by linarith ) ) ( show 0 ≤ δ by
                                                                                                                                                                              exact le_of_not_gt fun h => by nlinarith [ pow_nonneg ( Real.log_nonneg ( show N ≥ 1 by linarith ) ) 10 ] ; ) ) ) ( hC2.2 N J ( by linarith ) ) ) ( mul_le_mul_of_nonneg_left ( hC3.2 N J ( by linarith ) ) ( show 0 ≤ 1 / cdio by positivity ) ) ) ( mul_le_mul_of_nonneg_left ( hC4.2 N J ( by linarith ) ) ( show 0 ≤ δ by
                                                                                                                                                                                                                                                                                                                                                                                                      exact le_of_not_gt fun h => by nlinarith [ pow_nonneg ( Real.log_nonneg ( show N ≥ 1 by linarith ) ) 10 ] ; ) ) ) ( mul_le_mul_of_nonneg_left ( hC5.2 N J ( by linarith ) ) ( show 0 ≤ 1 / cdio by positivity ) ) using 1 ; ring;
            · norm_num [ Finset.mul_sum _ _ _, Finset.sum_add_distrib, mul_assoc, mul_comm, mul_left_comm, pow_one ] ; ring;
            · norm_num ; ring;
        rw [ ← Finset.sum_mul _ _ _ ] ; nlinarith [ Real.log_nonneg ( show N ≥ 1 by linarith ) ] ;
    refine' le_trans h_sum ( le_trans h_bounds _ );
    have := hN0.2 N hN δ ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos <| by linarith ) _ ] ) hδ;
    ring_nf at *;
    refine' le_trans ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left this.1 <| by linarith ) <| by positivity ) <| mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left ( show N ^ ( 1 / 2 + θ * ( 1 / 2 ) ) ≤ N by
                                                                                                                                                                                                                                                        exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show 1 / 2 + θ * ( 1 / 2 ) ≤ 1 by linarith ) ) ( by norm_num ) ) <| by
                                                                                                                                                                                                                                                        exact mul_nonneg ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos <| by linarith ) _ ] ) hC1.1.le ) <| by positivity ) <| le_rfl ) <| mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left this.2.1 <| by linarith ) <| by positivity ) <| mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left this.2.2.1 <| by
                                                                                                                                                                                                                                                        exact mul_nonneg hC3.1.le ( inv_nonneg.2 hcdio.le ) ) <| by positivity ) <| mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left this.2.2.2 <| by
                                                                                                                                                                                                                                                        exact mul_nonneg ( inv_nonneg.2 hcdio.le ) hC5.1.le ) <| by positivity ) _;
    linarith

/-
Dyadic summation, term 2a: `∑ U_H L_H (log N)² ≪ δN(log N)²`.
-/
theorem dysum_term2a (γ θ cdio K : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1) (hcdio : 0 < cdio) :
    ∃ C N0 : ℝ, 0 < C ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      QfBounds γ θ cdio K N δ J Qf →
      (∑ j ∈ dyadicExps K δ N J,
        bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigL N ((2 : ℝ) ^ j) * (Real.log N) ^ 2)
        ≤ C * (δ * N * (Real.log N) ^ 2) := by
  -- Apply dyadic_bigL_pow at η=0,θ,1-θ:
  obtain ⟨C0, hC0⟩ := dyadic_bigL_pow 0 (by norm_num) (by norm_num)
  obtain ⟨C1, hC1⟩ := dyadic_bigL_pow θ (by
  exact le_trans ( by positivity ) hθ0.le) (by
  linarith)
  obtain ⟨C2, hC2⟩ := dyadic_bigL_pow (1 - θ) (by
  linarith) (by
  linarith [ show 0 < θ by exact lt_of_le_of_lt ( by positivity ) hθ0 ]);
  -- Apply absorb and absorb_free to bound the terms involving $N^{1/2}$, $N^{(1+θ)/2}$, and $N^{1-θ/2}$.
  obtain ⟨N0_0, hN0_0⟩ := absorb (1 / 2) 1 (by norm_num)
  obtain ⟨N0_1, hN0_1⟩ := absorb_free ((1 + θ) / 2) 1 (by
  linarith)
  obtain ⟨N0_2, hN0_2⟩ := absorb (1 - θ / 2) 1 (by
  linarith [ show 0 < θ by exact lt_of_le_of_lt ( by positivity ) hθ0 ]);
  refine' ⟨ 3 * ( C0 + C1 + C2 ), Max.max N0_0 ( Max.max N0_1 N0_2 ), _, _, _ ⟩ <;> norm_num;
  · grind;
  · exact Or.inl hN0_0.1;
  · intro N δ J Qf hN0_0 hN0_1 hN0_2 hδ hδ' hQf
    have h_sum : ∑ j ∈ dyadicExps K δ N J, bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigL N ((2 : ℝ) ^ j) * (Real.log N) ^ 2 ≤ (Real.log N) ^ 2 * (C0 * N ^ (1 / 2 : ℝ) * Real.log N + δ * C1 * N ^ ((1 + θ) / 2 : ℝ) * Real.log N + C2 * N ^ (1 - θ / 2 : ℝ) * Real.log N) := by
      have h_sum : ∑ j ∈ dyadicExps K δ N J, bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigL N ((2 : ℝ) ^ j) * (Real.log N) ^ 2 ≤ (Real.log N) ^ 2 * (∑ j ∈ allDy N J, bigL N ((2 : ℝ) ^ j) * (1 + δ * ((2 : ℝ) ^ j) ^ θ + ((2 : ℝ) ^ j) ^ (1 - θ))) := by
        have h_sum : ∀ j ∈ dyadicExps K δ N J, bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigL N ((2 : ℝ) ^ j) * (Real.log N) ^ 2 ≤ (Real.log N) ^ 2 * bigL N ((2 : ℝ) ^ j) * (1 + δ * ((2 : ℝ) ^ j) ^ θ + ((2 : ℝ) ^ j) ^ (1 - θ)) := by
          intros j hj
          have h_bigU : bigU θ δ ((2 : ℝ) ^ j) (Qf j) ≤ 1 + δ * ((2 : ℝ) ^ j) ^ θ + ((2 : ℝ) ^ j) ^ (1 - θ) := by
            have := hQf j hj;
            unfold bigU; nlinarith [ show 0 ≤ δ by exact le_of_not_gt fun h => by nlinarith [ pow_pos ( Real.log_pos <| show 1 < N by linarith ) 10 ] ] ;
          nlinarith [ show 0 ≤ bigL N ( 2 ^ j ) * Real.log N ^ 2 by exact mul_nonneg ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( mul_nonneg zero_le_two ( show 0 ≤ N by linarith ) ) ( by positivity ) ) ) ( sq_nonneg _ ) ];
        refine' le_trans ( Finset.sum_le_sum h_sum ) _;
        norm_num [ Finset.mul_sum _ _ _, mul_assoc ];
        refine' Finset.sum_le_sum_of_subset_of_nonneg ( dyadicExps_subset_allDy K δ N J ) fun _ _ _ => mul_nonneg ( sq_nonneg _ ) ( mul_nonneg ( _ ) ( _ ) );
        · exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( mul_nonneg zero_le_two ( by linarith ) ) ( by positivity ) );
        · exact add_nonneg ( add_nonneg zero_le_one ( mul_nonneg ( by nlinarith [ show 0 ≤ δ by exact le_of_not_gt fun h => by nlinarith [ show 0 ≤ Real.log N ^ 10 by positivity ] ] ) ( by positivity ) ) ) ( by positivity );
      refine le_trans h_sum ?_;
      refine' mul_le_mul_of_nonneg_left _ ( sq_nonneg _ );
      convert add_le_add_three ( hC0.2 N J ( by linarith ) ) ( mul_le_mul_of_nonneg_left ( hC1.2 N J ( by linarith ) ) ( show 0 ≤ δ by nlinarith [ pow_nonneg ( Real.log_nonneg ( show N ≥ 1 by linarith ) ) 10 ] ) ) ( hC2.2 N J ( by linarith ) ) using 1 <;> ring;
      norm_num [ Finset.sum_add_distrib, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _ ] ; ring;
    rename_i hN0_0' hN0_1' hN0_2';
    have h_absorb : C0 * N ^ (1 / 2 : ℝ) * Real.log N ≤ C0 * δ * N ∧ δ * C1 * N ^ ((1 + θ) / 2 : ℝ) * Real.log N ≤ δ * C1 * N ∧ C2 * N ^ (1 - θ / 2 : ℝ) * Real.log N ≤ C2 * δ * N := by
      simp_all +decide [ mul_assoc ];
      exact ⟨ hN0_0'.2 N δ hN0_0 ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) hδ, mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( hN0_1'.2 N hN0_1 ) hC1.1.le ) ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ), hN0_2'.2 N δ hN0_2 ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) hδ ⟩;
    nlinarith [ show 0 ≤ Real.log N ^ 2 * δ * N by exact mul_nonneg ( mul_nonneg ( sq_nonneg _ ) ( by nlinarith [ show 0 ≤ δ by exact le_of_not_gt fun h => by nlinarith [ pow_nonneg ( Real.log_nonneg ( show N ≥ 1 by linarith ) ) 10 ] ] ) ) ( by linarith ) ]

/-
Pointwise bound `V_H U_H ≤ poly6(H)` (the key expansion keeping the
`(H/Q)(δQ) = δH` cancellation).
-/
theorem bigUV_le_poly6 (γ θ cdio : ℝ) (hcdio : 0 < cdio)
    (δ H : ℝ) (Q : ℤ) (hδ : 0 ≤ δ) (hH : 0 < H) (hQ1 : 1 ≤ Q)
    (hQlo : cdio * H ^ (θ * γ) ≤ (Q : ℝ)) (hQhi : (Q : ℝ) ≤ H ^ θ) :
    bigV H Q * bigU θ δ H Q
      ≤ 1 + δ * H ^ θ + H ^ (1 - θ) + (1 / cdio) * H ^ (1 - θ * γ)
          + δ * H + (1 / cdio) * H ^ (2 - θ - θ * γ) := by
  -- Expand the product of bigV and bigU.
  have h_expand : bigV H Q * bigU θ δ H Q = 1 + δ * (Q : ℝ) + H ^ (1 - θ) + H / (Q : ℝ) + δ * H + H ^ (2 - θ) / (Q : ℝ) := by
    unfold bigV bigU; ring;
    rw [ show ( 2 - θ ) = ( 1 - θ ) + 1 by ring, Real.rpow_add hH ] ; norm_num [ show Q ≠ 0 by linarith ] ; ring;
  -- Bound each term involving $Q$.
  have h_bound_Q : δ * (Q : ℝ) ≤ δ * H ^ θ ∧ H / (Q : ℝ) ≤ (1 / cdio) * H ^ (1 - θ * γ) ∧ H ^ (2 - θ) / (Q : ℝ) ≤ (1 / cdio) * H ^ (2 - θ - θ * γ) := by
    refine' ⟨ mul_le_mul_of_nonneg_left hQhi hδ, _, _ ⟩;
    · rw [ div_mul_eq_mul_div, div_le_div_iff₀ ] <;> try positivity;
      rw [ Real.rpow_sub hH, Real.rpow_one ];
      rw [ one_mul, div_mul_eq_mul_div, le_div_iff₀ ] <;> first | positivity | nlinarith [ Real.rpow_pos_of_pos hH ( θ * γ ) ] ;
    · rw [ div_mul_eq_mul_div, div_le_div_iff₀ ] <;> try positivity;
      rw [ show ( 2 - θ ) = ( 2 - θ - θ * γ ) + θ * γ by ring, Real.rpow_add hH ] ; norm_num ; nlinarith [ Real.rpow_pos_of_pos hH ( 2 - θ - θ * γ ) ];
  linarith

/-
The `poly6` dyadic sum: `∑ [1 + δH^θ + H^{1-θ} + c⁻¹H^{1-θγ} + δH + c⁻¹H^{2-θ-θγ}] ≪ δN`.
-/
theorem dyadic_poly6 (γ θ cdio K : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1) (hcdio : 0 < cdio) :
    ∃ C N0 : ℝ, 0 < C ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ),
      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      (∑ j ∈ dyadicExps K δ N J,
        (1 + δ * ((2 : ℝ) ^ j) ^ θ + ((2 : ℝ) ^ j) ^ (1 - θ)
          + (1 / cdio) * ((2 : ℝ) ^ j) ^ (1 - θ * γ) + δ * ((2 : ℝ) ^ j)
          + (1 / cdio) * ((2 : ℝ) ^ j) ^ (2 - θ - θ * γ)))
        ≤ C * (δ * N) := by
  -- By assumption, we have:
  have h_absorb : ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ (N δ : ℝ), N0 ≤ N → 1 ≤ (Real.log N) ^ 10 * δ → δ ≤ N / 10 →
    N ^ 0 * (Real.log N) ^ 1 ≤ δ * N := by
      have := @absorb 0 1;
      norm_num at *;
      exact ⟨ this.choose, this.choose_spec.1, fun N δ hN hδ₁ hδ₂ => this.choose_spec.2 N δ hN ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos <| by linarith [ this.choose_spec.1 ] ) _ ] ) hδ₁ ⟩;
  obtain ⟨N0, hN0⟩ := h_absorb;
  -- By assumption, we have the following bounds:
  obtain ⟨C1, hC1⟩ := dyadic_count
  obtain ⟨D1, hD1⟩ := dyadic_pow θ (by
  exact lt_of_le_of_lt ( by positivity ) hθ0) (by
  linarith)
  obtain ⟨D2, hD2⟩ := dyadic_pow (1 - θ) (by
  linarith) (by
  linarith [ show 0 < θ by exact lt_of_le_of_lt ( by positivity ) hθ0 ])
  obtain ⟨D3, hD3⟩ := dyadic_pow (1 - θ * γ) (by
  rw [ div_lt_iff₀ ] at hθ0 <;> nlinarith) (by
  nlinarith [ show 0 < θ by exact lt_of_le_of_lt ( by positivity ) hθ0 ])
  obtain ⟨D4, hD4⟩ := dyadic_pow 1 (by
  norm_num) (by
  norm_num)
  obtain ⟨D5, hD5⟩ := dyadic_pow (2 - θ - θ * γ) (by
  rw [ div_lt_iff₀ ] at hθ0 <;> nlinarith) (by
  rw [ div_lt_iff₀ ] at hθ0 <;> nlinarith);
  obtain ⟨N1, hN1⟩ := absorb (1 - θ) 0 (by
  linarith [ show 0 < θ by exact lt_of_le_of_lt ( by positivity ) hθ0 ])
  obtain ⟨N2, hN2⟩ := absorb (1 - θ * γ) 0 (by
  nlinarith [ show 0 < θ by exact lt_of_le_of_lt ( by positivity ) hθ0 ])
  obtain ⟨N3, hN3⟩ := absorb (2 - θ - θ * γ) 0 (by
  rw [ div_lt_iff₀ ] at hθ0 <;> nlinarith);
  refine' ⟨ C1 + D1 + D2 + ( 1 / cdio ) * D3 + D4 + ( 1 / cdio ) * D5, Max.max N0 ( Max.max N1 ( Max.max N2 ( Max.max N3 2 ) ) ), _, _, _ ⟩ <;> norm_num;
  · exact add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg ( add_pos_of_pos_of_nonneg hC1.1 ( le_of_lt hD1.1 ) ) ( le_of_lt hD2.1 ) ) ( mul_nonneg ( inv_nonneg.2 hcdio.le ) ( le_of_lt hD3.1 ) ) ) ( le_of_lt hD4.1 ) ) ( mul_nonneg ( inv_nonneg.2 hcdio.le ) ( le_of_lt hD5.1 ) );
  · intros N δ J hN0 hN1 hN2 hN3 hN hδ hδ';
    refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( dyadicExps_subset_allDy K δ N J ) _ ) _;
    · exact fun _ _ _ => by have := show 0 ≤ δ by nlinarith [ show 0 ≤ Real.log N ^ 10 by positivity ] ; ; positivity;
    · simp_all +decide [ Finset.sum_add_distrib, Finset.mul_sum _ _ _ ];
      simp_all +decide [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul ];
      refine' le_trans ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( hC1.2 N J hN ) ( mul_le_mul_of_nonneg_left ( hD1.2 N J hN ) ( by linarith [ show 0 ≤ δ by nlinarith [ pow_nonneg ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) 10 ] ] ) ) ) ( hD2.2 N J hN ) ) ( mul_le_mul_of_nonneg_left ( hD3.2 N J hN ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_left ( hD4.2 N J hN ) ( by linarith [ show 0 ≤ δ by nlinarith [ pow_nonneg ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) 10 ] ] ) ) ) ( mul_le_mul_of_nonneg_left ( hD5.2 N J hN ) ( by positivity ) ) ) _;
      rename_i hN0' hN1' hN2' hN3';
      refine' le_trans ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( mul_le_mul_of_nonneg_left ( hN0'.2 N δ hN0 hδ hδ' ) ( by linarith ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( show N ^ θ ≤ N by exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) hθ1.le ) ( by norm_num ) ) ( by linarith ) ) ( by linarith [ show 0 ≤ δ by nlinarith [ pow_nonneg ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) 10 ] ] ) ) ) ( mul_le_mul_of_nonneg_left ( hN1'.2 N δ hN1 ( by nlinarith [ pow_nonneg ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) 10 ] ) hδ ) ( by linarith ) ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( hN2'.2 N δ hN2 ( by nlinarith [ pow_nonneg ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) 10 ] ) hδ ) ( by linarith ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( show N ≤ N by linarith ) ( by linarith ) ) ( by linarith [ show 0 ≤ δ by nlinarith [ pow_nonneg ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) 10 ] ] ) ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( hN3'.2 N δ hN3 ( by nlinarith [ pow_nonneg ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) 10 ] ) hδ ) ( by linarith ) ) ( by positivity ) ) ) _;
      linarith

/-- Dyadic summation, term 2b: `∑ U_H V_H (log N)² ≪ δN(log N)²`. -/
theorem dysum_term2b (γ θ cdio K : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1) (hcdio : 0 < cdio) :
    ∃ C N0 : ℝ, 0 < C ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      QfBounds γ θ cdio K N δ J Qf →
      (∑ j ∈ dyadicExps K δ N J,
        bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigV ((2 : ℝ) ^ j) (Qf j) * (Real.log N) ^ 2)
        ≤ C * (δ * N * (Real.log N) ^ 2) := by
  obtain ⟨C, N0, hC, hN0, h6⟩ := dyadic_poly6 γ θ cdio K hγ0 hγ1 hθ0 hθ1 hcdio
  refine ⟨C, max N0 3, hC, le_trans hN0 (le_max_left _ _), ?_⟩
  intro N δ J Qf hN hδ hδ' hQf
  have hδ0 : 0 ≤ δ := by
    by_contra h
    have : (Real.log N) ^ (10 : ℕ) * δ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp h).le
    linarith
  simp only [QfBounds] at hQf
  have hlogsq : 0 ≤ (Real.log N) ^ 2 := sq_nonneg _
  have hstep : (∑ j ∈ dyadicExps K δ N J,
      bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigV ((2 : ℝ) ^ j) (Qf j) * (Real.log N) ^ 2)
      ≤ (Real.log N) ^ 2 *
        (∑ j ∈ dyadicExps K δ N J,
          (1 + δ * ((2 : ℝ) ^ j) ^ θ + ((2 : ℝ) ^ j) ^ (1 - θ)
            + (1 / cdio) * ((2 : ℝ) ^ j) ^ (1 - θ * γ) + δ * ((2 : ℝ) ^ j)
            + (1 / cdio) * ((2 : ℝ) ^ j) ^ (2 - θ - θ * γ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hHpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hb := bigUV_le_poly6 γ θ cdio hcdio δ ((2 : ℝ) ^ j) (Qf j) hδ0 hHpos
      (hQf j hj).1 (hQf j hj).2.1 (hQf j hj).2.2
    have : bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigV ((2 : ℝ) ^ j) (Qf j)
        = bigV ((2 : ℝ) ^ j) (Qf j) * bigU θ δ ((2 : ℝ) ^ j) (Qf j) := by ring
    calc bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigV ((2 : ℝ) ^ j) (Qf j) * (Real.log N) ^ 2
        = (bigV ((2 : ℝ) ^ j) (Qf j) * bigU θ δ ((2 : ℝ) ^ j) (Qf j)) * (Real.log N) ^ 2 := by rw [this]
      _ ≤ _ := by
          rw [mul_comm ((Real.log N) ^ 2) _]
          exact mul_le_mul_of_nonneg_right hb hlogsq
  refine le_trans hstep ?_
  have := h6 N δ J (le_trans (le_max_left _ _) hN) hδ hδ'
  nlinarith [this, hlogsq, hC.le]

/-- Dyadic summation, term 2: `∑ U_H (L_H+V_H) (log N)² ≪ δN(log N)²`. -/
theorem dysum_term2 (γ θ cdio K : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1) (hcdio : 0 < cdio) :
    ∃ C N0 : ℝ, 0 < C ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      QfBounds γ θ cdio K N δ J Qf →
      (∑ j ∈ dyadicExps K δ N J,
        bigU θ δ ((2 : ℝ) ^ j) (Qf j) * (bigL N ((2 : ℝ) ^ j) + bigV ((2 : ℝ) ^ j) (Qf j)) * (Real.log N) ^ 2)
        ≤ C * (δ * N * (Real.log N) ^ 2) := by
  obtain ⟨C1, M1, hC1, hM1, h1⟩ := dysum_term2a γ θ cdio K hγ0 hγ1 hθ0 hθ1 hcdio
  obtain ⟨C2, M2, hC2, hM2, h2⟩ := dysum_term2b γ θ cdio K hγ0 hγ1 hθ0 hθ1 hcdio
  refine ⟨C1 + C2, max M1 M2, by positivity, le_trans hM1 (le_max_left _ _), ?_⟩
  intro N δ J Qf hN hδ hδ' hQf
  have hsplit : (∑ j ∈ dyadicExps K δ N J,
      bigU θ δ ((2 : ℝ) ^ j) (Qf j) * (bigL N ((2 : ℝ) ^ j) + bigV ((2 : ℝ) ^ j) (Qf j)) * (Real.log N) ^ 2)
      = (∑ j ∈ dyadicExps K δ N J, bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigL N ((2 : ℝ) ^ j) * (Real.log N) ^ 2)
      + (∑ j ∈ dyadicExps K δ N J, bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigV ((2 : ℝ) ^ j) (Qf j) * (Real.log N) ^ 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit]
  have e1 := h1 N δ J Qf (le_trans (le_max_left _ _) hN) hδ hδ' hQf
  have e2 := h2 N δ J Qf (le_trans (le_max_right _ _) hN) hδ hδ' hQf
  nlinarith [e1, e2]

/-
Dyadic summation, term 3: `∑ U_H L_H N^ε ≪ δN(log N)²` for small `ε`.
-/
theorem dysum_term3 (γ θ cdio K : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1) (hcdio : 0 < cdio)
    (ε : ℝ) (hε0 : 0 < ε) (hεθ : ε < θ / 2) (hε1θ : ε < (1 - θ) / 2) :
    ∃ C N0 : ℝ, 0 < C ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      QfBounds γ θ cdio K N δ J Qf →
      (∑ j ∈ dyadicExps K δ N J,
        bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigL N ((2 : ℝ) ^ j) * N ^ ε)
        ≤ C * (δ * N * (Real.log N) ^ 2) := by
  obtain ⟨C0, N0, hC0, hN0⟩ : ∃ C0 N0 : ℝ, 0 < C0 ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
    N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
    QfBounds γ θ cdio K N δ J Qf →
    (∑ j ∈ dyadicExps K δ N J,
      (1 + δ * (Qf j : ℝ)) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
      ≤ C0 * (δ * N * (Real.log N) ^ 2) := by
        obtain ⟨C0, N0, hC0, hN0⟩ : ∃ C0 N0 : ℝ, 0 < C0 ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
          N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
          QfBounds γ θ cdio K N δ J Qf →
          (∑ j ∈ dyadicExps K δ N J,
            (δ * (Qf j : ℝ)) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
            ≤ C0 * (δ * N * (Real.log N) ^ 2) := by
              have h_term3 : ∃ C0 N0 : ℝ, 0 < C0 ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
                N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
                QfBounds γ θ cdio K N δ J Qf →
                (∑ j ∈ dyadicExps K δ N J,
                  (Qf j : ℝ) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
                  ≤ C0 * (N * (Real.log N) ^ 2) := by
                    obtain ⟨C0, N0, hC0, hN0⟩ : ∃ C0 N0 : ℝ, 0 < C0 ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
                      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
                      QfBounds γ θ cdio K N δ J Qf →
                      (∑ j ∈ dyadicExps K δ N J,
                        ((2 : ℝ) ^ j) ^ θ * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
                        ≤ C0 * (N * (Real.log N) ^ 2) := by
                          obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (N : ℝ) (J : ℕ), 2 ≤ N → (∑ j ∈ allDy N J, ((2 : ℝ) ^ j) ^ θ * bigL N ((2 : ℝ) ^ j)) ≤ C0 * N ^ ((1 + θ) / 2) * Real.log N := by
                            convert dyadic_bigL_pow θ ( show 0 ≤ θ by exact le_trans ( by positivity ) hθ0.le ) ( show θ ≤ 1 by exact le_of_lt hθ1 ) using 1;
                            simp +decide only [mul_comm];
                          obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ (N : ℝ), N0 ≤ N → N ^ ((1 + θ) / 2 + ε) * Real.log N ≤ N * (Real.log N) ^ 2 := by
                            obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ (N : ℝ), N0 ≤ N → N ^ ((1 + θ) / 2 + ε - 1) ≤ Real.log N := by
                              have h_absorb : Filter.Tendsto (fun N : ℝ => N ^ ((1 + θ) / 2 + ε - 1) / Real.log N) Filter.atTop (nhds 0) := by
                                have h_absorb : Filter.Tendsto (fun N : ℝ => Real.exp (( (1 + θ) / 2 + ε - 1 ) * Real.log N) / Real.log N) Filter.atTop (nhds 0) := by
                                  have h_absorb : Filter.Tendsto (fun x : ℝ => Real.exp (( (1 + θ) / 2 + ε - 1 ) * x) / x) Filter.atTop (nhds 0) := by
                                    have h_absorb : Filter.Tendsto (fun x : ℝ => Real.exp (-((1 - (1 + θ) / 2 - ε) * x)) / x) Filter.atTop (nhds 0) := by
                                      exact Filter.Tendsto.div_atTop ( Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <| Filter.tendsto_id.const_mul_atTop <| by linarith ) Filter.tendsto_id;
                                    convert h_absorb using 2 ; ring;
                                  exact h_absorb.comp ( Real.tendsto_log_atTop );
                                refine h_absorb.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with N hN using by rw [ Real.rpow_def_of_pos hN ] ; ring );
                              exact Filter.eventually_atTop.mp ( h_absorb.eventually ( gt_mem_nhds zero_lt_one ) ) |> fun ⟨ N0, hN0 ⟩ ↦ ⟨ Max.max N0 2, le_max_right _ _, fun N hN ↦ by have := hN0 N ( le_trans ( le_max_left _ _ ) hN ) ; rw [ div_lt_one ( Real.log_pos <| by linarith [ le_max_right N0 2 ] ) ] at this; linarith ⟩;
                            use N0;
                            exact ⟨ hN0.1, fun N hN => by rw [ show N ^ ( ( 1 + θ ) / 2 + ε ) = N ^ ( ( 1 + θ ) / 2 + ε - 1 ) * N by rw [ ← Real.rpow_add_one ( by linarith ) ] ; ring ] ; nlinarith [ hN0.2 N hN, Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ), mul_le_mul_of_nonneg_right ( hN0.2 N hN ) ( Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ N ) ) ] ⟩;
                          refine' ⟨ C0, Max.max N0 2, hC0.1, _, _ ⟩ <;> norm_num;
                          intro N δ J Qf hN0 hN hδ hδ' hQf; rw [ ← Finset.sum_mul _ _ _ ] ; refine' le_trans ( mul_le_mul_of_nonneg_right ( hC0.2 N J hN |> le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( dyadicExps_subset_allDy K δ N J ) fun _ _ _ => mul_nonneg ( Real.rpow_nonneg ( by positivity ) _ ) ( by exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by positivity ) ( by positivity ) ) ) ) ) ( by positivity ) ) _ ;
                          convert mul_le_mul_of_nonneg_left ( ‹2 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → N ^ ( ( 1 + θ ) / 2 + ε ) * Real.log N ≤ N * Real.log N ^ 2›.2 N hN0 ) hC0.1.le using 1 ; ring;
                          rw [ Real.rpow_add ( by positivity ) ] ; ring;
                          rw [ Real.rpow_add ( by positivity ), Real.rpow_add ( by positivity ) ] ; ring;
                    refine' ⟨ C0, N0, hC0, hN0.1, fun N δ J Qf hN hδ hδ' hQf => le_trans _ ( hN0.2 N δ J Qf hN hδ hδ' hQf ) ⟩;
                    gcongr;
                    · exact Real.rpow_nonneg ( by linarith ) _;
                    · exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by positivity ) );
                    · exact hQf _ ‹_› |>.2.2;
              simp_all +decide [ mul_assoc ];
              obtain ⟨ C0, hC0, x, hx, h ⟩ := h_term3; exact ⟨ C0, hC0, x, hx, fun N δ J Qf hN hδ hδ' hQf => by rw [ ← Finset.mul_sum _ _ _ ] ; exact by nlinarith [ h N δ J Qf hN hδ hδ' hQf, show 0 ≤ δ by exact le_of_not_gt fun hδ'' => by nlinarith [ show 0 ≤ Real.log N ^ 10 by positivity ] ] ⟩ ;
        obtain ⟨C1, N1, hC1, hN1⟩ : ∃ C1 N1 : ℝ, 0 < C1 ∧ 2 ≤ N1 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
          N1 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
          QfBounds γ θ cdio K N δ J Qf →
          (∑ j ∈ dyadicExps K δ N J,
            (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
            ≤ C1 * (δ * N * (Real.log N) ^ 2) := by
              obtain ⟨C1, N1, hC1, hN1⟩ : ∃ C1 N1 : ℝ, 0 < C1 ∧ 2 ≤ N1 ∧ ∀ (N : ℝ) (J : ℕ), N1 ≤ N → (∑ j ∈ allDy N J, (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε) ≤ C1 * (N ^ (ε + 1 / 2) * (Real.log N)) := by
                have := dyadic_bigL_pow 0 ( by norm_num ) ( by norm_num );
                obtain ⟨ C, hC₀, hC ⟩ := this; use C, 2; norm_num at *;
                exact ⟨ hC₀, fun N J hN => by rw [ ← Finset.sum_mul _ _ _ ] ; convert mul_le_mul_of_nonneg_right ( hC N J hN ) ( Real.rpow_nonneg ( by linarith : 0 ≤ N ) ε ) using 1 ; rw [ Real.rpow_add ( by linarith ) ] ; ring ⟩;
              obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, 2 ≤ N2 ∧ ∀ (N δ : ℝ), N2 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 → N ^ (ε + 1 / 2) * (Real.log N) ≤ δ * N * (Real.log N) ^ 2 := by
                have := absorb ( ε + 1 / 2 ) 1 ( by linarith );
                obtain ⟨ N0, hN0₁, hN0₂ ⟩ := this; use Max.max N0 3; norm_num at *;
                exact fun N δ hN₁ hN₂ hN₃ hN₄ => le_trans ( hN0₂ N δ hN₁ ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) hN₃ ) ( le_mul_of_one_le_right ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) ( one_le_pow₀ ( Real.le_log_iff_exp_le ( by linarith ) |>.2 <| by exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith ) ) );
              refine' ⟨ C1, Max.max N1 N2, hC1, _, _ ⟩ <;> norm_num;
              · exact Or.inl hN1.1;
              · intros N δ J Qf hN1 hN2 hδ1 hδ2 hQf
                have h_sum : (∑ j ∈ dyadicExps K δ N J, (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε) ≤ (∑ j ∈ allDy N J, (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_ <;> norm_num [ dyadicExps_subset_allDy ];
                  exact fun _ _ _ => mul_nonneg ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by positivity ) ) ) ( Real.rpow_nonneg ( by linarith ) _ );
                rename_i hN1' hN2';
                exact h_sum.trans ( le_trans ( hN1'.2 N J hN1 ) ( mul_le_mul_of_nonneg_left ( hN2'.2 N δ hN2 hδ1 hδ2 ) hC1.le ) );
        use C0 + C1, max N0 N1;
        simp_all +decide [ add_mul, Finset.sum_add_distrib ];
        exact ⟨ by positivity, fun N δ J Qf hN0' hN1' hδ hδ' hQf => by linarith [ hN0.2 N δ J Qf hN0' hδ hδ' hQf, hN1.2 N δ J Qf hN1' hδ hδ' hQf ] ⟩;
  -- Apply the absorption lemma to handle the term involving $H^{1-\theta}$.
  obtain ⟨C2, N2, hC2, hN2⟩ : ∃ C2 N2 : ℝ, 0 < C2 ∧ 2 ≤ N2 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
    N2 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
    QfBounds γ θ cdio K N δ J Qf →
    (∑ j ∈ dyadicExps K δ N J,
      ((2 : ℝ) ^ j) ^ (1 - θ) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
      ≤ C2 * (δ * N * (Real.log N) ^ 2) := by
        -- Apply the absorption lemma to handle the term involving $H^{1-\theta}$ and $N^\epsilon$.
        obtain ⟨C2, N2, hC2, hN2⟩ : ∃ C2 N2 : ℝ, 0 < C2 ∧ 2 ≤ N2 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
          N2 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
          QfBounds γ θ cdio K N δ J Qf →
          (∑ j ∈ allDy N J,
            ((2 : ℝ) ^ j) ^ (1 - θ) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
            ≤ C2 * (δ * N * (Real.log N) ^ 2) := by
              obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, 0 < C2 ∧ ∀ (N : ℝ) (J : ℕ), 2 ≤ N →
                (∑ j ∈ allDy N J,
                  ((2 : ℝ) ^ j) ^ (1 - θ) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε)
                  ≤ C2 * N ^ (ε + 1 - θ / 2) * Real.log N := by
                    have := dyadic_bigL_pow ( 1 - θ ) ( by linarith ) ( by linarith );
                    obtain ⟨ C, hC₀, hC ⟩ := this; use C; refine' ⟨ hC₀, fun N J hN => _ ⟩ ; convert mul_le_mul_of_nonneg_right ( hC N J hN ) ( Real.rpow_nonneg ( by linarith : 0 ≤ N ) ε ) using 1 ; ring;
                    · rw [ Finset.mul_sum _ _ _ ] ; exact Finset.sum_congr rfl fun _ _ => by ring;
                    · rw [ show ε + 1 - θ / 2 = ( 1 + ( 1 - θ ) ) / 2 + ε by ring, Real.rpow_add ( by positivity ) ] ; ring;
              obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ (N δ : ℝ), N0 ≤ N → 0 < δ → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → N ^ (ε + 1 - θ / 2) ≤ δ * N := by
                have := absorb ( ε + 1 - θ / 2 ) 0 ( by linarith );
                aesop;
              refine' ⟨ C2, Max.max N0 3, hC2.1, _, _ ⟩ <;> norm_num;
              intro N δ J Qf hN0 hN1 hN2 hN3 hN4; refine' le_trans ( hC2.2 N J ( by linarith ) ) _ ; ring_nf at *;
              rename_i hN0';
              have := hN0'.2 N δ ( by linarith ) ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) hN2;
              nlinarith [ show 0 < C2 * Real.log N by exact mul_pos hC2.1 ( Real.log_pos ( by linarith ) ), show Real.log N ≥ 1 by rw [ ge_iff_le ] ; rw [ Real.le_log_iff_exp_le ( by linarith ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ), mul_le_mul_of_nonneg_left ( show Real.log N ≥ 1 by rw [ ge_iff_le ] ; rw [ Real.le_log_iff_exp_le ( by linarith ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith ) ) ( show 0 ≤ C2 * δ * N by exact mul_nonneg ( mul_nonneg hC2.1.le ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) ) ( by linarith ) ) ];
        refine' ⟨ C2, N2, hC2, hN2.1, fun N δ J Qf hN hδ hδ' hQf => le_trans _ ( hN2.2 N δ J Qf hN hδ hδ' hQf ) ⟩;
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_ <;> norm_num [ dyadicExps_subset_allDy ];
        exact fun _ _ _ => mul_nonneg ( mul_nonneg ( Real.rpow_nonneg ( by positivity ) _ ) ( by exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by positivity ) ) ) ) ( Real.rpow_nonneg ( by linarith ) _ );
  refine' ⟨ C0 + C2, Max.max N0 N2, _, _, _ ⟩ <;> norm_num;
  · linarith;
  · exact Or.inl hN0.1;
  · intros N δ J Qf hN0 hN2 hδ1 hδ2 hQf
    have h_sum : ∑ j ∈ dyadicExps K δ N J, bigU θ δ (2 ^ j) (Qf j) * bigL N (2 ^ j) * N ^ ε ≤ ∑ j ∈ dyadicExps K δ N J, (1 + δ * (Qf j : ℝ)) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε + ∑ j ∈ dyadicExps K δ N J, ((2 : ℝ) ^ j) ^ (1 - θ) * (bigL N ((2 : ℝ) ^ j)) * (N : ℝ) ^ ε := by
      rw [ ← Finset.sum_add_distrib ];
      gcongr;
      unfold bigU; ring_nf; norm_num;
    grind

/-
Dyadic summation, term 4: `∑ L_H V_H N^ε ≪ δN(log N)²` for small `ε`.
-/
theorem dysum_term4 (γ θ cdio K : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ1 : θ < 1) (hcdio : 0 < cdio)
    (ε : ℝ) (hε0 : 0 < ε) (hεβ : ε < θ * γ / 2) :
    ∃ C N0 : ℝ, 0 < C ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
      N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      QfBounds γ θ cdio K N δ J Qf →
      (∑ j ∈ dyadicExps K δ N J,
        bigL N ((2 : ℝ) ^ j) * bigV ((2 : ℝ) ^ j) (Qf j) * N ^ ε)
        ≤ C * (δ * N * (Real.log N) ^ 2) := by
  obtain ⟨C0, N0, hC0, hN0⟩ : ∃ C0 N0 : ℝ, 0 < C0 ∧ 2 ≤ N0 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
    N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
    QfBounds γ θ cdio K N δ J Qf →
    (∑ j ∈ dyadicExps K δ N J,
      bigL N ((2 : ℝ) ^ j) * N ^ ε)
      ≤ C0 * (δ * N * (Real.log N) ^ 2) := by
        -- Apply the dyadic summation result to the sum over `dyadicExps`.
        obtain ⟨C0, N0, hC0, hN0⟩ : ∃ C0 N0 : ℝ, 0 < C0 ∧ 2 ≤ N0 ∧ ∀ (N : ℝ) (J : ℕ), 2 ≤ N → (∑ j ∈ allDy N J, bigL N ((2 : ℝ) ^ j) * N ^ ε) ≤ C0 * (N ^ (1 / 2 + ε) * Real.log N) := by
          have := @dyadic_bigL_pow 0 ( by norm_num ) ( by norm_num );
          obtain ⟨ C, hC₀, hC ⟩ := this; use C, 2; norm_num at *;
          exact ⟨ hC₀, fun N J hN => by rw [ ← Finset.sum_mul _ _ _ ] ; convert mul_le_mul_of_nonneg_right ( hC N J hN ) ( Real.rpow_nonneg ( by linarith : 0 ≤ N ) ε ) using 1 ; rw [ Real.rpow_add ( by linarith ) ] ; ring ⟩;
        obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ, 2 ≤ N1 ∧ ∀ (N : ℝ) (δ : ℝ), N1 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 → N ^ (1 / 2 + ε) * Real.log N ≤ δ * N * (Real.log N) ^ 2 := by
          have := absorb ( 1 / 2 + ε ) 1 ( by linarith [ show ε < 1 / 2 by nlinarith [ mul_div_cancel₀ 1 ( by linarith : ( 1 + γ ) ≠ 0 ) ] ] );
          obtain ⟨ N0, hN0₁, hN0₂ ⟩ := this;
          use Max.max N0 3;
          simp +zetaDelta at *;
          exact ⟨ Or.inl hN0₁, fun N δ hN₁ hN₂ hN₃ hN₄ => le_trans ( hN0₂ N δ hN₁ ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos <| by linarith ) _ ] ) hN₃ ) <| le_mul_of_one_le_right ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos <| by linarith ) _ ] ) <| one_le_pow₀ <| by rw [ Real.le_log_iff_exp_le <| by linarith ] ; exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith ⟩;
        refine' ⟨ C0, Max.max N0 N1, hC0, _, _ ⟩ <;> norm_num;
        · exact Or.inl hN0.1;
        · intros N δ J Qf hN0 hN1 hδ1 hδ2 hQf
          have h_sum : ∑ j ∈ dyadicExps K δ N J, bigL N ((2 : ℝ) ^ j) * N ^ ε ≤ ∑ j ∈ allDy N J, bigL N ((2 : ℝ) ^ j) * N ^ ε := by
            apply Finset.sum_le_sum_of_subset_of_nonneg;
            · exact dyadicExps_subset_allDy K δ N J;
            · exact fun _ _ _ => mul_nonneg ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith ) ( by positivity ) ) ) ( Real.rpow_nonneg ( by linarith ) _ );
          rename_i hN0' hN1';
          exact h_sum.trans ( le_trans ( hN0'.2 N J ( by linarith ) ) ( mul_le_mul_of_nonneg_left ( hN1'.2 N δ hN1 hδ1 hδ2 ) hC0.le ) );
  obtain ⟨C1, N1, hC1, hN1⟩ : ∃ C1 N1 : ℝ, 0 < C1 ∧ 2 ≤ N1 ∧ ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
    N1 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
    QfBounds γ θ cdio K N δ J Qf →
    (∑ j ∈ dyadicExps K δ N J,
      bigL N ((2 : ℝ) ^ j) * ((1 : ℝ) / cdio) * ((2 : ℝ) ^ j) ^ (1 - θ * γ) * N ^ ε)
      ≤ C1 * (δ * N * (Real.log N) ^ 2) := by
        obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, 0 < C1 ∧ ∀ (N : ℝ) (J : ℕ), 2 ≤ N →
          (∑ j ∈ allDy N J, bigL N ((2 : ℝ) ^ j) * ((1 : ℝ) / cdio) * ((2 : ℝ) ^ j) ^ (1 - θ * γ) * N ^ ε)
            ≤ C1 * N ^ (ε + 1 - θ * γ / 2) * Real.log N := by
              have := dyadic_bigL_pow ( 1 - θ * γ ) ( by nlinarith [ mul_div_cancel₀ ( 1 : ℝ ) ( by linarith : ( 1 + γ ) ≠ 0 ) ] ) ( by nlinarith [ mul_div_cancel₀ ( 1 : ℝ ) ( by linarith : ( 1 + γ ) ≠ 0 ) ] );
              obtain ⟨ C, hC₀, hC ⟩ := this; use C * ( 1 / cdio ) ; refine' ⟨ mul_pos hC₀ ( one_div_pos.mpr hcdio ), fun N J hN => _ ⟩ ; convert mul_le_mul_of_nonneg_right ( hC N J hN ) ( show 0 ≤ ( 1 / cdio ) * N ^ ε by positivity ) using 1 ; ring;
              · rw [ Finset.mul_sum _ _ _ ] ; exact Finset.sum_congr rfl fun _ _ => by ring;
              · rw [ show ε + 1 - θ * γ / 2 = ( 1 + ( 1 - θ * γ ) ) / 2 + ε by ring ] ; rw [ Real.rpow_add ( by positivity ) ] ; ring;
        obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ, 2 ≤ N1 ∧ ∀ (N δ : ℝ), N1 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 → N ^ (ε + 1 - θ * γ / 2) * Real.log N ≤ δ * N * (Real.log N) ^ 2 := by
          have := absorb ( ε + 1 - θ * γ / 2 ) 1 ( by linarith );
          obtain ⟨ N0, hN0₁, hN0₂ ⟩ := this;
          use Max.max N0 3;
          simp +zetaDelta at *;
          exact ⟨ Or.inl hN0₁, fun N δ hN₁ hN₂ hN₃ hN₄ => le_trans ( hN0₂ N δ hN₁ ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) hN₃ ) ( le_mul_of_one_le_right ( by nlinarith [ show 0 < Real.log N ^ 10 by exact pow_pos ( Real.log_pos ( by linarith ) ) _ ] ) ( one_le_pow₀ ( Real.le_log_iff_exp_le ( by linarith ) |>.2 <| by exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith ) ) ) ⟩;
        refine' ⟨ C1, N1, hC1.1, hN1.1, fun N δ J Qf hN hδ hδ' hQf => le_trans _ ( mul_le_mul_of_nonneg_left ( hN1.2 N δ hN hδ hδ' ) hC1.1.le ) ⟩;
        refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( dyadicExps_subset_allDy K δ N J ) fun _ _ _ => _ ) _;
        · exact mul_nonneg ( mul_nonneg ( mul_nonneg ( le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith [ show 0 ≤ N by linarith ] ) ( by positivity ) ) ) ( by positivity ) ) ( by positivity ) ) ( by exact Real.rpow_nonneg ( by linarith [ show 0 ≤ N by linarith ] ) _ );
        · simpa only [ mul_assoc ] using hC1.2 N J ( by linarith );
  refine' ⟨ C0 + C1, Max.max N0 N1, by positivity, by norm_num [ hN0.1, hN1.1 ], fun N δ J Qf hN hδ hδ' hQf => _ ⟩;
  have h_term4 : ∀ j ∈ dyadicExps K δ N J, bigL N ((2 : ℝ) ^ j) * bigV ((2 : ℝ) ^ j) (Qf j) * N ^ ε ≤ bigL N ((2 : ℝ) ^ j) * N ^ ε + bigL N ((2 : ℝ) ^ j) * ((1 : ℝ) / cdio) * ((2 : ℝ) ^ j) ^ (1 - θ * γ) * N ^ ε := by
    intro j hj
    have h_term4 : bigV ((2 : ℝ) ^ j) (Qf j) ≤ 1 + (1 / cdio) * ((2 : ℝ) ^ j) ^ (1 - θ * γ) := by
      have := hQf j hj;
      rw [ Real.rpow_sub ] <;> norm_num;
      field_simp;
      unfold bigV; nlinarith [ show ( 0 : ℝ ) < cdio * ( 2 ^ j ) ^ ( θ * γ ) by positivity, show ( 0 : ℝ ) < 2 ^ j by positivity, mul_div_cancel₀ ( ( 2 : ℝ ) ^ j ) ( show ( Qf j : ℝ ) ≠ 0 by norm_cast; linarith ) ] ;
    convert mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left h_term4 ( show 0 ≤ bigL N ( 2 ^ j ) by exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by linarith [ le_max_left N0 N1, le_max_right N0 N1 ] ) ( by positivity ) ) ) ) ( show 0 ≤ N ^ ε by exact Real.rpow_nonneg ( by linarith [ le_max_left N0 N1, le_max_right N0 N1 ] ) _ ) using 1 ; ring;
  refine le_trans ( Finset.sum_le_sum h_term4 ) ?_;
  rw [ Finset.sum_add_distrib ] ; exact le_trans ( add_le_add ( hN0.2 N δ J Qf ( by linarith [ le_max_left N0 N1 ] ) hδ hδ' hQf ) ( hN1.2 N δ J Qf ( by linarith [ le_max_right N0 N1 ] ) hδ hδ' hQf ) ) ( by nlinarith ) ;

/-
**Lemma 10.1 (Dyadic summation).**
With `α, γ, θ` as above and `β = θγ`, `λ = 2 - θ(1+γ) < 1`, summing the four-term
block bound of Lemma 9.1 over the dyadic blocks `H = 2ʲ` with `Kδ < H ≤ 2N`
(each carrying its own `Q` from Lemma 5.1, so `c·H^{θγ} ≤ Q ≤ Hᶿ`) yields, for
sufficiently small fixed `ε > 0`,

`∑_H (L_H V_H U_H log N + U_H(L_H+V_H)(log N)² + U_H L_H Nᵋ + L_H V_H Nᵋ) ≪_α δN(log N)²`,

uniformly for `(log N)^{-10} ≤ δ ≤ N/10`.  (This uses the corrected dyadic
estimate from the review note.)
-/
theorem lemma_10_1
    (γ θ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1)
    (cdio : ℝ) (hcdio : 0 < cdio) (K : ℝ) :
    ∃ (Cbnd N0 ε : ℝ), 0 < Cbnd ∧ 0 < ε ∧
      ∀ (N δ : ℝ) (J : ℕ) (Qf : ℕ → ℤ),
        N0 ≤ N → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
        QfBounds γ θ cdio K N δ J Qf →
        (∑ j ∈ dyadicExps K δ N J,
          (bigL N ((2 : ℝ) ^ j) * bigV ((2 : ℝ) ^ j) (Qf j) * bigU θ δ ((2 : ℝ) ^ j) (Qf j) * Real.log N
            + bigU θ δ ((2 : ℝ) ^ j) (Qf j) * (bigL N ((2 : ℝ) ^ j) + bigV ((2 : ℝ) ^ j) (Qf j)) * (Real.log N) ^ 2
            + bigU θ δ ((2 : ℝ) ^ j) (Qf j) * bigL N ((2 : ℝ) ^ j) * N ^ ε
            + bigL N ((2 : ℝ) ^ j) * bigV ((2 : ℝ) ^ j) (Qf j) * N ^ ε))
          ≤ Cbnd * (δ * N * (Real.log N) ^ 2) := by
  -- Choose ε := (min (θ/2) (min ((1-θ)/2) (θ*γ/2))) / 2.
  obtain ⟨ε, hε0, hεθ, hε1θ, hεβ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < θ / 2 ∧ ε < (1 - θ) / 2 ∧ ε < θ * γ / 2 := by
    norm_num +zetaDelta at *;
    obtain ⟨ ε, hε ⟩ := exists_between ( show 0 < Min.min ( θ / 2 ) ( Min.min ( ( 1 - θ ) / 2 ) ( θ * γ / 2 ) ) from lt_min ( by linarith [ inv_pos.2 ( by linarith : 0 < 1 + γ ) ] ) ( lt_min ( by linarith ) ( by nlinarith [ inv_pos.2 ( by linarith : 0 < 1 + γ ) ] ) ) ) ; use ε; aesop;
  obtain ⟨C1, N1, hC1, hN1⟩ := dysum_term1 γ θ cdio K hγ0 hγ1 hθ0 hθ1 hcdio
  obtain ⟨C2, N2, hC2, hN2⟩ := dysum_term2 γ θ cdio K hγ0 hγ1 hθ0 hθ1 hcdio
  obtain ⟨C3, N3, hC3, hN3⟩ := dysum_term3 γ θ cdio K hγ0 hγ1 hθ0 hθ1 hcdio ε hε0 hεθ hε1θ
  obtain ⟨C4, N4, hC4, hN4⟩ := dysum_term4 γ θ cdio K hγ0 hγ1 hθ1 hcdio ε hε0 hεβ;
  use C1 + C2 + C3 + C4, max (max (max N1 N2) N3) N4, ε;
  refine' ⟨ by positivity, hε0, _ ⟩;
  intro N δ J Qf hN hδ hδ' hQf; rw [ Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib ] ; linarith [ hN1.2 N δ J Qf ( by linarith [ le_max_left ( max ( max N1 N2 ) N3 ) N4, le_max_right ( max ( max N1 N2 ) N3 ) N4, le_max_left ( max N1 N2 ) N3, le_max_right ( max N1 N2 ) N3, le_max_left N1 N2, le_max_right N1 N2 ] ) hδ hδ' hQf, hN2.2 N δ J Qf ( by linarith [ le_max_left ( max ( max N1 N2 ) N3 ) N4, le_max_right ( max ( max N1 N2 ) N3 ) N4, le_max_left ( max N1 N2 ) N3, le_max_right ( max N1 N2 ) N3, le_max_left N1 N2, le_max_right N1 N2 ] ) hδ hδ' hQf, hN3.2 N δ J Qf ( by linarith [ le_max_left ( max ( max N1 N2 ) N3 ) N4, le_max_right ( max ( max N1 N2 ) N3 ) N4, le_max_left ( max N1 N2 ) N3, le_max_right ( max N1 N2 ) N3, le_max_left N1 N2, le_max_right N1 N2 ] ) hδ hδ' hQf, hN4.2 N δ J Qf ( by linarith [ le_max_left ( max ( max N1 N2 ) N3 ) N4, le_max_right ( max ( max N1 N2 ) N3 ) N4, le_max_left ( max N1 N2 ) N3, le_max_right ( max N1 N2 ) N3, le_max_left N1 N2, le_max_right N1 N2 ] ) hδ hδ' hQf ] ;

end NearCollisions

/-! ## SummatoryEstimates -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-!
# Elementary summatory divisor estimates (Lemma 2.1(iii))

This file *proves* the two elementary summatory estimates that were previously
assumed as the inputs `SumSigmaMinusBound` and `SumTauBound`:

* `∑_{n ≤ Y} σ₋₁(n) ≤ 2 Y`
* `∑_{n ≤ Y} τ(n)   ≤ 2 Y log(2Y)`

Both follow from the Dirichlet hyperbola identity
`∑_{m ≤ M} ∑_{d ∣ m} f(d) = ∑_{d ≤ M} f(d) · ⌊M/d⌋`, together with the bounds
`∑_{d} 1/d² ≤ 2` (for `σ₋₁`) and the harmonic bound `∑_{d≤M} 1/d ≤ 1 + log M`
(for `τ`).
-/

/-
Dirichlet hyperbola swap: summing a function of the divisors over `[1,M]`
equals weighting each `d ≤ M` by the number of its multiples `⌊M/d⌋`.
-/
lemma sum_divisors_swap_count (M : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors, f d
      = ∑ d ∈ Finset.Icc 1 M, f d * ((M / d : ℕ) : ℝ) := by
  induction' M with M ih;
  · norm_num;
  · simp_all +decide [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ];
    simp +decide [ Nat.succ_div, Finset.sum_filter, Nat.divisors ];
    simp +decide [ Finset.sum_add_distrib, mul_add, Finset.sum_Ico_succ_top ];
    ring!

/-
Reindex an integer sum over `Icc 1 b` (`b ≥ 0`) as a natural-number sum.
-/
lemma sum_Icc_int_eq_nat (b : ℤ) (hb : 0 ≤ b) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (1:ℤ) b, f n = ∑ m ∈ Finset.Icc (1:ℕ) b.toNat, f (m:ℤ) := by
  refine' Finset.sum_bij ( fun x hx => Int.toNat x ) _ _ _ _ <;> simp +decide [ hb ];
  · grind +revert;
  · exact fun a₁ ha₁ ha₂ a₂ ha₃ ha₄ h => by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ a₁ ), Int.toNat_of_nonneg ( by linarith : 0 ≤ a₂ ) ] ;
  · exact fun n hn hn' => ⟨ n, ⟨ mod_cast hn, mod_cast hn' ⟩, rfl ⟩;
  · grind

/-
`∑_{d ≤ M} 1/d² ≤ 2`.
-/
lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ((d : ℝ) ^ 2)⁻¹ ≤ 2 := by
  erw [ Finset.sum_Ico_eq_sub _ ] <;> norm_num;
  -- We'll use the fact that $\sum_{k=1}^{\infty} \frac{1}{k^2} = \frac{\pi^2}{6}$.
  have h_sum : ∑' k : ℕ, (k ^ 2 : ℝ)⁻¹ = Real.pi ^ 2 / 6 := by
    simpa using hasSum_zeta_two.tsum_eq;
  exact le_trans ( Summable.sum_le_tsum ( Finset.range ( M + 1 ) ) ( fun _ _ => by positivity ) ( by simp ) ) ( h_sum.le.trans ( by nlinarith only [ Real.pi_gt_three, show Real.pi < 3.4 by pi_upper_bound [ 7 / 5 ] ] ) )

/-
**Lemma 2.1(iii), first estimate**: `∑_{n ≤ Y} σ₋₁(n) ≪ Y`, now proved.
-/
theorem sumSigmaMinusBound : SumSigmaMinusBound := by
  refine' ⟨ 2, by norm_num, _ ⟩;
  intro Y hY
  have h_sum : ∑ n ∈ Finset.Icc 1 ⌊Y⌋, sigmaMinus n ≤ ∑ d ∈ Finset.Icc 1 (Int.toNat ⌊Y⌋), (1 / (d : ℝ)) * ((Int.toNat ⌊Y⌋ / d : ℕ) : ℝ) := by
    convert sum_divisors_swap_count ( Int.toNat ⌊Y⌋ ) ( fun d => ( 1 : ℝ ) / d ) |> le_of_eq using 1;
    convert sum_Icc_int_eq_nat ⌊Y⌋ ( Int.floor_nonneg.mpr ( by positivity ) ) _ using 1;
  -- Since $\frac{\lfloor Y \rfloor}{d} \leq \frac{Y}{d}$ for all $d$, we have $\sum_{d \leq \lfloor Y \rfloor} \frac{\lfloor Y \rfloor}{d^2} \leq \sum_{d \leq \lfloor Y \rfloor} \frac{Y}{d^2}$.
  have h_le : ∑ d ∈ Finset.Icc 1 (Int.toNat ⌊Y⌋), (1 / (d : ℝ)) * ((Int.toNat ⌊Y⌋ / d : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (Int.toNat ⌊Y⌋), (Y / (d : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun x hx => ?_;
    rw [ div_mul_eq_mul_div, div_le_div_iff₀ ] <;> norm_cast <;> norm_num at *;
    · nlinarith [ show ( ⌊Y⌋.toNat : ℝ ) ≤ Y by exact_mod_cast Nat.floor_le ( by positivity ), show ( x : ℝ ) ≥ 1 by exact_mod_cast hx.1, show ( ⌊Y⌋.toNat : ℝ ) / x ≥ ↑ ( ⌊Y⌋.toNat / x ) by exact_mod_cast Nat.cast_div_le .., mul_div_cancel₀ ( ⌊Y⌋.toNat : ℝ ) ( show ( x : ℝ ) ≠ 0 by norm_cast; linarith ) ];
    · linarith;
    · nlinarith;
  -- Since $\sum_{d \leq \lfloor Y \rfloor} \frac{1}{d^2} \leq 2$, we have $\sum_{d \leq \lfloor Y \rfloor} \frac{Y}{d^2} \leq 2Y$.
  have h_sum_le_two : ∑ d ∈ Finset.Icc 1 (Int.toNat ⌊Y⌋), (1 / (d : ℝ) ^ 2) ≤ 2 := by
    convert sum_inv_sq_le_two ( Int.toNat ⌊Y⌋ ) using 1;
    norm_num;
  exact h_sum.trans <| h_le.trans <| by simpa [ div_eq_mul_inv, mul_comm, Finset.mul_sum _ _ _ ] using mul_le_mul_of_nonneg_left h_sum_le_two <| show 0 ≤ Y by positivity;

/-
**Lemma 2.1(iii), second estimate**: `∑_{n ≤ Y} τ(n) ≪ Y log(2Y)`, now proved.
-/
theorem sumTauBound : SumTauBound := by
  refine' ⟨ 2, by norm_num, _ ⟩;
  intro Y hy
  set M := ⌊Y⌋.toNat with hM_def
  have h_sum_swap : ∑ n ∈ Finset.Icc (1 : ℤ) ⌊Y⌋, (tau n : ℝ) = ∑ n ∈ Finset.Icc (1 : ℕ) M, (tau n : ℝ) := by
    convert sum_Icc_int_eq_nat ⌊Y⌋ ( Int.floor_nonneg.mpr ( by positivity ) ) ( fun n => ( tau n : ℝ ) ) using 1;
  -- By the Dirichlet hyperbola identity, we have:
  have h_dirichlet : ∑ n ∈ Finset.Icc (1 : ℕ) M, (tau n : ℝ) ≤ M * (∑ d ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / d) := by
    have h_dirichlet : ∑ n ∈ Finset.Icc (1 : ℕ) M, (tau n : ℝ) = ∑ d ∈ Finset.Icc (1 : ℕ) M, ((M / d : ℕ) : ℝ) := by
      convert sum_divisors_swap_count M ( fun _ => 1 ) using 1;
      · norm_num [ tau ];
      · norm_num;
    rw [ h_dirichlet, Finset.mul_sum _ _ _ ];
    exact Finset.sum_le_sum fun x hx => by rw [ mul_one_div, le_div_iff₀ ] <;> norm_cast <;> nlinarith [ Finset.mem_Icc.mp hx, Nat.div_mul_le_self M x ] ;
  -- By the harmonic bound, we have:
  have h_harmonic : (∑ d ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / d) ≤ 1 + Real.log Y := by
    have := @harmonic_floor_le_one_add_log Y ( by linarith );
    convert this using 1 ; norm_num [ harmonic_eq_sum_Icc ];
    rfl;
  -- By combining the inequalities from h_dirichlet and h_harmonic, we get:
  have h_combined : ∑ n ∈ Finset.Icc (1 : ℤ) ⌊Y⌋, (tau n : ℝ) ≤ Y * (1 + Real.log Y) := by
    exact h_sum_swap.symm ▸ h_dirichlet.trans ( mul_le_mul ( Nat.floor_le ( by positivity ) ) h_harmonic ( Finset.sum_nonneg fun _ _ => by positivity ) ( by positivity ) );
  rw [ Real.log_mul ( by positivity ) ( by positivity ) ];
  have := Real.log_two_gt_d9 ; norm_num at * ; nlinarith [ Real.log_nonneg ( by linarith : ( 1:ℝ ) ≤ Y ) ]

end NearCollisions

/-! ## NCSmallB -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-!
# Lemmas 8.1 and 8.2: bounded and small values of `B`

These bound the contribution to the master sum `S_opp` coming from small ranges
of `B`.  Both reduce to the per-block estimate `per_B_bound`.
-/

/-- The contribution to `S_opp` from a range `lo ≤ B ≤ hi` of `B`. -/
noncomputable def SoppRange (α N δ : ℝ) (lo hi : ℤ) : ℝ :=
  ∑ B ∈ Finset.Icc lo hi,
    ∑ a ∈ Finset.Icc (1 : ℤ) ⌊blockL N B⌋,
      ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ)

/-
**Per-block estimate.** For a single `B ≥ 1`, the inner double sum is
`≪_α (δ/B + 1) N log N`.  (This is the estimate used inside the proofs of
Lemmas 8.1 and 8.2.)
-/
theorem per_B_bound (α : ℝ) (hα : 0 < α) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧
      ∀ (N δ : ℝ) (B : ℤ), N0 ≤ N → 0 < δ → δ ≤ N / 10 → 1 ≤ B → (B : ℝ) ≤ 2 * N →
        (∑ a ∈ Finset.Icc (1 : ℤ) ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ))
          ≤ C * (δ / (B : ℝ) + 1) * N * Real.log N := by
  refine' ⟨ 4 * ( Classical.choose ( sumTauBound ) ) * ( 5 + 4 * α ) * 2 * ( 1 + ( Real.log ( 2 * ( 5 + 4 * α ) ) ) / Real.log 2 ), 2, _, _, _ ⟩;
  · exact mul_pos ( mul_pos ( mul_pos ( mul_pos zero_lt_four ( Classical.choose_spec sumTauBound |>.1 ) ) ( by positivity ) ) zero_lt_two ) ( by exact add_pos_of_pos_of_nonneg zero_lt_one ( div_nonneg ( Real.log_nonneg ( by linarith ) ) ( Real.log_nonneg ( by norm_num ) ) ) );
  · norm_num;
  · intro N δ B hN hδ hδ' hB hB';
    -- Apply the bound from Lemma 8.1.
    have h_bound : (∑ a ∈ Finset.Icc 1 ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ)) ≤ (2 * δ / (B : ℝ) + 1) * (Classical.choose sumTauBound) * (5 + 4 * α) * N * Real.log (2 * (5 + 4 * α) * N) := by
      have h_bound : (∑ a ∈ Finset.Icc 1 ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ)) ≤ (2 * δ / (B : ℝ) + 1) * (∑ n ∈ Finset.Icc (1 : ℤ) ⌊(5 + 4 * α) * N⌋, (tau n : ℝ)) := by
        -- For each fixed $n$, the number of pairs $(a, c)$ such that $aB + c = n$ is at most $2\delta/B + 1$.
        have h_card : ∀ n ∈ Finset.Icc (1 : ℤ) ⌊(5 + 4 * α) * N⌋, (∑ a ∈ Finset.Icc 1 ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, if a * B + c = n then (1 : ℝ) else 0) ≤ (2 * δ / B + 1) := by
          intro n hn
          have h_card : ∀ a ∈ Finset.Icc 1 ⌊blockL N B⌋, ∀ c ∈ cBlock α δ a B, a * B + c = n → |(a : ℝ) - (n / B - α)| < δ / B := by
            intros a ha c hc h_eq
            have h_abs : |(c : ℝ) - α * B| < δ := by
              exact Finset.mem_filter.mp hc |>.2.1;
            rw [ abs_lt ] at *;
            constructor <;> nlinarith [ show ( B : ℝ ) ≥ 1 by norm_cast, mul_div_cancel₀ ( δ : ℝ ) ( by positivity : ( B : ℝ ) ≠ 0 ), mul_div_cancel₀ ( ( n : ℝ ) : ℝ ) ( by positivity : ( B : ℝ ) ≠ 0 ), ( by norm_cast : ( a : ℝ ) * B + c = n ) ];
          -- The number of integers $a$ in the interval $[1, \lfloor \text{blockL } N B \rfloor]$ such that $|a - (n/B - \alpha)| < \delta/B$ is at most $\lfloor 2\delta/B \rfloor + 1$.
          have h_card_a : Finset.card (Finset.filter (fun a : ℤ => |(a : ℝ) - (n / B - α)| < δ / B) (Finset.Icc 1 ⌊blockL N B⌋)) ≤ ⌊2 * δ / B⌋ + 1 := by
            have h_card_a : Finset.card (Finset.filter (fun a : ℤ => |(a : ℝ) - (n / B - α)| < δ / B) (Finset.Icc 1 ⌊blockL N B⌋)) ≤ Finset.card (Finset.Icc (⌈(n / B - α) - δ / B⌉) (⌊(n / B - α) + δ / B⌋)) := by
              refine Finset.card_mono ?_;
              intro a ha; simp_all +decide [ abs_lt ];
              exact ⟨ Int.ceil_le.mpr ( by linarith ), Int.le_floor.mpr ( by linarith ) ⟩;
            refine le_trans ( Nat.cast_le.mpr h_card_a ) ?_;
            norm_num [ two_mul, add_div ];
            exact ⟨ by rw [ Int.floor_lt ] ; push_cast; linarith [ Int.lt_floor_add_one ( δ / B + δ / B ), Int.le_ceil ( ( n : ℝ ) / B - α - δ / B ) ], by positivity ⟩;
          refine' le_trans _ ( le_trans ( Int.cast_le.mpr h_card_a ) _ );
          · rw [ Finset.card_filter ];
            push_cast;
            gcongr;
            split_ifs <;> simp_all +decide [ Finset.sum_ite ];
            · exact Finset.card_le_one.mpr fun x hx y hy => by aesop;
            · grind;
          · norm_num;
            exact Int.floor_le _;
        have h_group : (∑ a ∈ Finset.Icc 1 ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ)) = (∑ n ∈ Finset.Icc (1 : ℤ) ⌊(5 + 4 * α) * N⌋, (tau n : ℝ) * (∑ a ∈ Finset.Icc 1 ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, if a * B + c = n then (1 : ℝ) else 0)) := by
          have h_group : ∀ a ∈ Finset.Icc 1 ⌊blockL N B⌋, ∀ c ∈ cBlock α δ a B, a * B + c ∈ Finset.Icc (1 : ℤ) ⌊(5 + 4 * α) * N⌋ := by
            intros a ha c hc
            have h_range : 1 ≤ a * B + c ∧ a * B + c ≤ (5 + 4 * α) * N := by
              constructor;
              · exact Finset.mem_filter.mp hc |>.2.2;
              · have h_range : (a : ℝ) ≤ 2 * N / B := by
                  exact le_trans ( Int.cast_le.mpr ( Finset.mem_Icc.mp ha |>.2 ) ) ( Int.floor_le _ ) |> le_trans <| min_le_right _ _;
                have h_range : (c : ℝ) ≤ α * B + δ := by
                  exact le_of_lt ( by linarith [ abs_lt.mp ( Finset.mem_filter.mp hc |>.2.1 ) ] );
                rw [ le_div_iff₀ ] at * <;> nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ B ) ];
            exact Finset.mem_Icc.mpr ⟨ h_range.1, Int.le_floor.mpr <| mod_cast h_range.2 ⟩;
          simp +decide only [Finset.mul_sum _ _ _];
          rw [ Finset.sum_comm, Finset.sum_congr rfl ];
          intro a ha; rw [ Finset.sum_comm ] ; simp +decide [ Finset.sum_ite ] ;
          rw [ Finset.sum_filter_of_ne ] ; aesop;
        rw [ h_group, Finset.mul_sum _ _ _ ];
        exact Finset.sum_le_sum fun n hn => by rw [ mul_comm ] ; exact mul_le_mul_of_nonneg_right ( h_card n hn ) ( Nat.cast_nonneg _ ) ;
      have := Classical.choose_spec sumTauBound;
      have := this.2 ( ( 5 + 4 * α ) * N ) ( by nlinarith );
      convert h_bound.trans ( mul_le_mul_of_nonneg_left this ( by positivity ) ) using 1 ; ring;
    -- Apply the bound from Lemma 8.1 to conclude the proof.
    have h_final_bound : Real.log (2 * (5 + 4 * α) * N) ≤ (1 + (Real.log (2 * (5 + 4 * α))) / Real.log 2) * Real.log N := by
      rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_mul ( by positivity ) ( by positivity ) ];
      rw [ add_mul, div_mul_eq_mul_div, add_div', le_div_iff₀ ] <;> nlinarith [ Real.log_pos one_lt_two, Real.log_le_log ( by positivity ) hN, Real.log_pos ( show 5 + 4 * α > 1 by linarith ) ];
    refine' le_trans h_bound _;
    refine' le_trans ( mul_le_mul_of_nonneg_left h_final_bound <| by exact mul_nonneg ( mul_nonneg ( mul_nonneg ( by positivity ) <| by exact le_of_lt <| Classical.choose_spec sumTauBound |>.1 ) <| by positivity ) <| by positivity ) _;
    field_simp;
    nlinarith [ show 0 < Classical.choose sumTauBound * ( Real.log 2 + Real.log ( 2 * ( 5 + 4 * α ) ) ) * Real.log N by exact mul_pos ( mul_pos ( Classical.choose_spec sumTauBound |>.1 ) ( add_pos_of_pos_of_nonneg ( Real.log_pos ( by norm_num ) ) ( Real.log_nonneg ( by linarith ) ) ) ) ( Real.log_pos ( by linarith ) ), show ( B : ℝ ) ≥ 1 by norm_cast ]

/-
The per-block estimate extended to *all* `B ≥ 1`: for `(B:ℝ) > 2N` the inner
sum is empty (hence `0`), so the same bound holds without the upper constraint.
-/
theorem inner_le_all_B (α : ℝ) (hα : 0 < α) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧
      ∀ (N δ : ℝ) (B : ℤ), N0 ≤ N → 0 < δ → δ ≤ N / 10 → 1 ≤ B →
        (∑ a ∈ Finset.Icc (1 : ℤ) ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ))
          ≤ C * (δ / (B : ℝ) + 1) * N * Real.log N := by
  obtain ⟨ Cpb, Npb, hCpb, hNpb, hpb ⟩ := per_B_bound α hα;
  refine' ⟨ Cpb, Max.max Npb 2, _, _, _ ⟩ <;> norm_num [ hCpb, hNpb ];
  intro N δ B hN hN' hδ hδ' hB; by_cases hB' : ( B : ℝ ) ≤ 2 * N;
  · exact hpb N δ B hN hδ hδ' hB hB';
  · -- Since $B > 2N$, we have $blockL N B = \min(\sqrt{2N}, 2N/B) = 2N/B < 1$.
    have h_blockL_lt_1 : blockL N B < 1 := by
      exact lt_of_le_of_lt ( min_le_right _ _ ) ( by rw [ div_lt_iff₀ ] <;> linarith [ show ( B : ℝ ) ≥ 1 by norm_cast ] );
    rw [ show ⌊blockL N B⌋ = 0 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith [ show 0 ≤ blockL N B from le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by positivity ) ( by positivity ) ) ], by norm_num; linarith ⟩ ] ; norm_num;
    exact mul_nonneg ( mul_nonneg ( mul_nonneg hCpb.le ( add_nonneg ( div_nonneg hδ.le ( by positivity ) ) zero_le_one ) ) ( by positivity ) ) ( Real.log_nonneg ( by linarith ) )

/-
If `δ` is at most the distance from `αB` to the nearest integer, then there is
no admissible shift `c`, i.e. `cBlock α δ a B = ∅`.
-/
theorem cBlock_empty_of_le (α δ : ℝ) (a B : ℤ)
    (h : δ ≤ |α * (B : ℝ) - (round (α * (B : ℝ)) : ℝ)|) : cBlock α δ a B = ∅ := by
  ext c
  simp [cBlock];
  contrapose! h;
  exact lt_of_le_of_lt ( by simpa [ abs_sub_comm ] using round_le ( α * B ) c ) h.2.2.1

/-
If every block in `[1,B0]` has `δ` below the nearest-integer distance, the
range sum vanishes.
-/
theorem soppRange_eq_zero (α δ N : ℝ) (B0 : ℤ)
    (hz : ∀ B ∈ Finset.Icc (1 : ℤ) B0,
      δ ≤ |α * (B : ℝ) - (round (α * (B : ℝ)) : ℝ)|) :
    SoppRange α N δ 1 B0 = 0 := by
  refine Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun c hc => ?_;
  exact absurd hc ( by rw [ cBlock_empty_of_le α δ a B ( hz B hB ) ] ; simp +decide )

/-
The range sum is bounded by summing the per-block estimate `inner_le_all_B`.
-/
theorem soppRange_le_sum (α : ℝ) (hα : 0 < α) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ (N δ : ℝ) (B0 : ℤ), N0 ≤ N → 0 < δ → δ ≤ N / 10 →
      SoppRange α N δ 1 B0
        ≤ C * N * Real.log N * (∑ B ∈ Finset.Icc (1 : ℤ) B0, (δ / (B : ℝ) + 1)) := by
  obtain ⟨ C, N0, hC, hN0, h ⟩ := inner_le_all_B α hα;
  refine' ⟨ C, N0, hC, hN0, fun N δ B0 hN hδ hδ' => _ ⟩;
  rw [ Finset.mul_sum _ _ _ ];
  refine' Finset.sum_le_sum fun B hB => _;
  convert h N δ B hN hδ hδ' ( Finset.mem_Icc.mp hB |>.1 ) using 1 ; ring

/-
**Lemma 8.1 (Fixed finite set of B's).** For every fixed `B₀ ≥ 1`, the
contribution to `S_opp` from `1 ≤ B ≤ B₀` is `≪_{α,B₀} δN(log N)²`.
-/
theorem finite_B_bound (α : ℝ) (hα : 0 < α) (hαirr : Irrational α) (B0 : ℤ) (hB0 : 1 ≤ B0) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N → 0 < δ → δ ≤ N / 10 →
      SoppRange α N δ 1 B0 ≤ C * δ * N * (Real.log N) ^ 2 := by
  -- Set η := Finset.min' (Finset.image (fun B : ℤ => |α*(B:ℝ) - (round (α*(B:ℝ)):ℝ)|) (Finset.Icc 1 B0)) (by sorry).
  obtain ⟨η, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ B ∈ Finset.Icc (1 : ℤ) B0, η ≤ |α * (B : ℝ) - (round (α * (B : ℝ)) : ℝ)| := by
    have h_dist_pos : ∀ B ∈ Finset.Icc (1 : ℤ) B0, 0 < |α * (B : ℝ) - (round (α * (B : ℝ)) : ℝ)| := by
      intro B hB; exact abs_pos.mpr ( sub_ne_zero.mpr <| by exact fun h => hαirr.ne_rat ( round ( α * B ) / B ) <| by push_cast; rw [ eq_div_iff <| by norm_cast; linarith [ Finset.mem_Icc.mp hB ] ] ; linarith ) ;
    exact ⟨ Finset.min' ( Finset.image ( fun B : ℤ => |α * B - round ( α * B )| ) ( Finset.Icc 1 B0 ) ) ⟨ _, Finset.mem_image_of_mem _ ( Finset.left_mem_Icc.mpr hB0 ) ⟩, by have := Finset.min'_mem ( Finset.image ( fun B : ℤ => |α * B - round ( α * B )| ) ( Finset.Icc 1 B0 ) ) ⟨ _, Finset.mem_image_of_mem _ ( Finset.left_mem_Icc.mpr hB0 ) ⟩ ; aesop, fun B hB => Finset.min'_le _ _ <| Finset.mem_image_of_mem _ hB ⟩;
  obtain ⟨C, N0, hC, hN0, hsum⟩ := soppRange_le_sum α hα;
  refine' ⟨ C * ( ∑ B ∈ Finset.Icc 1 B0, ( 1 : ℝ ) / B + B0 / η + 1 ), Max.max N0 ( Max.max ( Real.exp 1 ) B0 ), _, _, _ ⟩ <;> norm_num;
  · exact mul_pos hC ( add_pos_of_nonneg_of_pos ( add_nonneg ( Finset.sum_nonneg fun _ _ => inv_nonneg.2 ( by norm_cast; linarith [ Finset.mem_Icc.1 ‹_› ] ) ) ( div_nonneg ( by positivity ) hη.1.le ) ) zero_lt_one );
  · exact Or.inl hN0;
  · intro N δ hN0 hexp hB0 hδ hδN
    by_cases hδη : δ ≤ η;
    · have h_soppRange_zero : SoppRange α N δ 1 B0 = 0 := by
        apply soppRange_eq_zero;
        exact fun B hB => le_trans hδη ( hη.2 B hB );
      exact h_soppRange_zero.symm ▸ mul_nonneg ( mul_nonneg ( mul_nonneg ( mul_nonneg hC.le ( add_nonneg ( add_nonneg ( Finset.sum_nonneg fun _ _ => inv_nonneg.2 ( by norm_cast; linarith [ Finset.mem_Icc.1 ‹_› ] ) ) ( div_nonneg ( by positivity ) hη.1.le ) ) zero_le_one ) ) hδ.le ) ( by linarith [ Real.exp_pos 1 ] ) ) ( sq_nonneg _ );
    · refine le_trans ( hsum N δ B0 hN0 hδ hδN ) ?_;
      -- Simplify the right-hand side of the inequality.
      suffices h_simp : ∑ B ∈ Finset.Icc (1 : ℤ) B0, (δ / (B : ℝ) + 1) ≤ (δ * (∑ B ∈ Finset.Icc (1 : ℤ) B0, (1 : ℝ) / B) + B0 / η * δ) by
        refine le_trans ( mul_le_mul_of_nonneg_left h_simp <| by exact mul_nonneg ( mul_nonneg hC.le <| by linarith [ Real.exp_pos 1 ] ) <| Real.log_nonneg <| by linarith [ Real.add_one_le_exp 1 ] ) ?_ ; ring_nf;
        gcongr;
        · refine' le_add_of_nonneg_of_le ( by exact mul_nonneg ( mul_nonneg ( mul_nonneg hC.le ( by linarith [ Real.exp_pos 1 ] ) ) ( sq_nonneg _ ) ) hδ.le ) _;
          exact mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left ( by nlinarith [ Real.add_one_le_exp 1, Real.log_exp 1, Real.log_le_log ( by positivity ) hexp ] ) ( by exact mul_nonneg hC.le ( by linarith [ Real.exp_pos 1 ] ) ) ) hδ.le ) ( Finset.sum_nonneg fun _ _ => inv_nonneg.2 ( by norm_cast; linarith [ Finset.mem_Icc.1 ‹_› ] ) );
        · exact inv_nonneg.2 hη.1.le;
        · exact mul_nonneg hC.le ( by linarith [ Real.exp_pos 1 ] );
        · exact le_self_pow₀ ( Real.le_log_iff_exp_le ( by linarith [ Real.exp_pos 1 ] ) |>.2 hexp ) two_ne_zero;
      norm_num [ div_eq_mul_inv, Finset.mul_sum _ _ _, Finset.sum_add_distrib ];
      rw [ mul_assoc ];
      exact le_trans ( by norm_cast; linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ B0 ) ] ) ( le_mul_of_one_le_right ( by positivity ) ( by nlinarith [ inv_mul_cancel₀ ( ne_of_gt hη.1 ) ] ) )

/-
**Lemma 8.2 (Small B relative to δ).** For every fixed `C₀ ≥ 1`, the
contribution to `S_opp` from `1 ≤ B ≤ C₀δ` is `≪_{α,C₀} δN(log N)²`.
-/
theorem small_B_bound (α : ℝ) (hα : 0 < α) (C0 : ℝ) (hC0 : 1 ≤ C0) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N → 0 < δ → δ ≤ N / 10 →
      SoppRange α N δ 1 ⌊C0 * δ⌋ ≤ C * δ * N * (Real.log N) ^ 2 := by
  obtain ⟨Cpb, Npb, hCpb, hNpb, hpb⟩ := per_B_bound α hα;
  -- Choose $N0$ such that for all $N \geq N0$, we have $\log N \geq 1$ and $\log(C0 N) \leq \log N + \log C0$.
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, 0 < N0 ∧ ∀ N : ℝ, N0 ≤ N → 1 ≤ Real.log N ∧ Real.log (C0 * N) ≤ Real.log N + Real.log C0 := by
    exact ⟨ Real.exp 1, by positivity, fun N hN => ⟨ by rw [ Real.le_log_iff_exp_le ( by linarith [ Real.exp_pos 1 ] ) ] ; linarith, by rw [ Real.log_mul ( by positivity ) ( by linarith [ Real.exp_pos 1 ] ), add_comm ] ⟩ ⟩;
  refine' ⟨ 2 * Cpb * ( 1 + Real.log C0 + C0 ), Max.max N0 ( Max.max Npb 2 ), _, _, _ ⟩ <;> norm_num;
  · exact mul_pos ( mul_pos two_pos hCpb ) ( by linarith [ Real.log_nonneg hC0 ] );
  · intro N δ hN1 hN2 hN3 hδ1 hδ2
    have h_sum_bound : SoppRange α N δ 1 ⌊C0 * δ⌋ ≤ Cpb * N * Real.log N * (∑ B ∈ Finset.Icc 1 ⌊C0 * δ⌋, (δ / (B : ℝ) + 1)) := by
      rw [ Finset.mul_sum _ _ _ ];
      refine' Finset.sum_le_sum fun B hB => _;
      by_cases hB2 : (B : ℝ) ≤ 2 * N;
      · convert hpb N δ B hN2 hδ1 hδ2 ( Finset.mem_Icc.mp hB |>.1 ) hB2 using 1 ; ring;
      · rw [ show ⌊blockL N B⌋ = 0 from Int.floor_eq_zero_iff.mpr ⟨ ?_, ?_ ⟩ ] <;> norm_num;
        · exact mul_nonneg ( mul_nonneg ( mul_nonneg hCpb.le ( by linarith ) ) ( Real.log_nonneg ( by linarith ) ) ) ( add_nonneg ( div_nonneg hδ1.le ( by norm_cast; linarith [ Finset.mem_Icc.mp hB ] ) ) zero_le_one );
        · exact le_min ( Real.sqrt_nonneg _ ) ( div_nonneg ( by positivity ) ( by norm_cast; linarith [ Finset.mem_Icc.mp hB ] ) );
        · exact lt_of_le_of_lt ( min_le_right _ _ ) ( by rw [ div_lt_iff₀ ] <;> nlinarith [ show ( B : ℝ ) ≥ 1 by exact_mod_cast Finset.mem_Icc.mp hB |>.1 ] );
    -- Bound the sum $\sum_{B=1}^{\lfloor C0 \delta \rfloor} (\delta / B + 1)$.
    have h_sum_bound : ∑ B ∈ Finset.Icc 1 ⌊C0 * δ⌋, (δ / (B : ℝ) + 1) ≤ δ * (1 + Real.log C0 + Real.log N) + C0 * δ := by
      have h_sum_bound : ∑ B ∈ Finset.Icc 1 ⌊C0 * δ⌋, (1 / (B : ℝ)) ≤ 1 + Real.log C0 + Real.log N := by
        have h_sum_bound : ∀ m : ℕ, 1 ≤ m → ∑ B ∈ Finset.Icc 1 m, (1 / (B : ℝ)) ≤ 1 + Real.log m := by
          intro m hm; induction hm <;> norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
          rename_i k hk ih;
          rw [ show ( k : ℝ ) + 1 = k * ( 1 + ( k : ℝ ) ⁻¹ ) by nlinarith only [ mul_inv_cancel₀ ( by positivity : ( k : ℝ ) ≠ 0 ) ], Real.log_mul ( by positivity ) ( by positivity ) ];
          nlinarith [ inv_pos.mpr ( by positivity : 0 < ( k : ℝ ) * ( 1 + ( k : ℝ ) ⁻¹ ) ), mul_inv_cancel₀ ( by positivity : ( k : ℝ ) * ( 1 + ( k : ℝ ) ⁻¹ ) ≠ 0 ), Real.log_inv ( 1 + ( k : ℝ ) ⁻¹ ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by positivity : 0 < ( 1 + ( k : ℝ ) ⁻¹ ) ) ), mul_inv_cancel₀ ( by positivity : ( k : ℝ ) ≠ 0 ), mul_inv_cancel₀ ( by positivity : ( 1 + ( k : ℝ ) ⁻¹ ) ≠ 0 ) ];
        by_cases h_floor : ⌊C0 * δ⌋ ≥ 1;
        · have h_sum_bound : ∑ B ∈ Finset.Icc 1 ⌊C0 * δ⌋, (1 / (B : ℝ)) ≤ 1 + Real.log (⌊C0 * δ⌋) := by
            convert h_sum_bound ( Int.natAbs ⌊C0 * δ⌋ ) ( by linarith [ abs_of_nonneg ( by linarith : 0 ≤ ⌊C0 * δ⌋ ) ] ) using 1;
            · refine' Finset.sum_bij ( fun x hx => Int.natAbs x ) _ _ _ _ <;> norm_num;
              · lia;
              · intros; omega;
              · exact fun b hb₁ hb₂ => ⟨ b, ⟨ mod_cast hb₁, by linarith [ abs_of_nonneg ( by linarith : 0 ≤ ⌊C0 * δ⌋ ) ] ⟩, rfl ⟩;
              · exact fun a ha₁ ha₂ => by rw [ abs_of_nonneg ( by positivity ) ] ;
            · norm_num [ abs_of_nonneg ( by positivity : 0 ≤ ⌊C0 * δ⌋ ) ];
          have h_log_bound : Real.log (⌊C0 * δ⌋) ≤ Real.log (C0 * N) := by
            exact Real.log_le_log ( by positivity ) ( by nlinarith [ Int.floor_le ( C0 * δ ), Int.lt_floor_add_one ( C0 * δ ) ] );
          linarith [ hN0.2 N hN1 ];
        · norm_num [ show ⌊C0 * δ⌋ = 0 by exact le_antisymm ( not_lt.mp h_floor ) ( Int.floor_nonneg.mpr ( by positivity ) ) ];
          exact add_nonneg ( add_nonneg zero_le_one ( Real.log_nonneg hC0 ) ) ( Real.log_nonneg ( by linarith ) );
      norm_num [ div_eq_mul_inv, Finset.sum_add_distrib, Finset.mul_sum _ _ _ ] at *;
      exact add_le_add ( by rw [ ← Finset.mul_sum _ _ _ ] ; exact mul_le_mul_of_nonneg_left h_sum_bound hδ1.le ) ( by linarith [ Int.floor_le ( C0 * δ ), show ( ⌊C0 * δ⌋.toNat : ℝ ) ≤ C0 * δ by exact_mod_cast Nat.floor_le ( by positivity ) ] );
    refine' le_trans ‹_› ( le_trans ( mul_le_mul_of_nonneg_left h_sum_bound <| by exact mul_nonneg ( mul_nonneg hCpb.le <| by positivity ) <| Real.log_nonneg <| by linarith ) _ );
    -- Cancel out the common terms $Cpb * N * δ * Real.log N$ from both sides.
    suffices h_cancel : (1 + Real.log C0 + Real.log N) + C0 ≤ 2 * (1 + Real.log C0 + C0) * Real.log N by
      nlinarith [ show 0 < Cpb * N * δ * Real.log N by exact mul_pos ( mul_pos ( mul_pos hCpb ( by linarith ) ) hδ1 ) ( Real.log_pos ( by linarith ) ) ];
    nlinarith [ hN0.2 N hN1, Real.log_nonneg hC0, Real.log_le_log ( by positivity ) hC0 ]

end NearCollisions

/-! ## NCReduction -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-!
# Main count, the same-sign / opposite-sign split, and the reduction lemmas

This file sets up the principal counting quantity of Theorem 1.1 (the number of
near-collision quadruples), splits it according to the sign of `A·B`, and states
the two main reduction lemmas (the same-sign bound, Lemma 6.1, and the
opposite-sign parametrization, Lemma 7.1).
-/

/-- The shifted difference `(m₁+α)(m₂+α) - (n₁+α)(n₂+α)`. -/
noncomputable def shiftedDiff (α : ℝ) (m1 m2 n1 n2 : ℤ) : ℝ :=
  ((m1 : ℝ) + α) * ((m2 : ℝ) + α) - ((n1 : ℝ) + α) * ((n2 : ℝ) + α)

/-- `A = m₁m₂ - n₁n₂`. -/
def Aval (m1 m2 n1 n2 : ℤ) : ℤ := m1 * m2 - n1 * n2

/-- `B = m₁+m₂ - n₁-n₂`. -/
def Bval (m1 m2 n1 n2 : ℤ) : ℤ := m1 + m2 - n1 - n2

/-- The key identity `(m₁+α)(m₂+α) - (n₁+α)(n₂+α) = A + αB`. -/
theorem shiftedDiff_eq (α : ℝ) (m1 m2 n1 n2 : ℤ) :
    shiftedDiff α m1 m2 n1 n2
      = (Aval m1 m2 n1 n2 : ℝ) + α * (Bval m1 m2 n1 n2 : ℝ) := by
  unfold shiftedDiff Aval Bval
  push_cast
  ring

/-- The membership predicate for a near-collision quadruple `(m₁,m₂,n₁,n₂)`:
both products lie in `(N, 2N]` and the shifted difference is nonzero but `< δ` in
absolute value. -/
def quadPred (α N δ : ℝ) (m1 m2 n1 n2 : ℤ) : Prop :=
  N < (m1 * m2 : ℤ) ∧ (m1 * m2 : ℤ) ≤ 2 * N ∧
  N < (n1 * n2 : ℤ) ∧ (n1 * n2 : ℤ) ≤ 2 * N ∧
  0 < |shiftedDiff α m1 m2 n1 n2| ∧ |shiftedDiff α m1 m2 n1 n2| < δ

/-- The box of quadruples to search over: each coordinate lies in `[1, ⌊2N⌋]`. -/
noncomputable def quadBox (N : ℝ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ
    (Finset.Icc (1 : ℤ) ⌊2 * N⌋) ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * N⌋)

/-- The full near-collision count of Theorem 1.1. -/
noncomputable def mainCount (α N δ : ℝ) : ℕ :=
  ((quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2)).card

/-- The same-sign contribution: quadruples with `A·B ≥ 0`. -/
noncomputable def sameSignCount (α N δ : ℝ) : ℕ :=
  ((quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      0 ≤ Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2)).card

/-- The opposite-sign contribution: quadruples with `A·B < 0`. -/
noncomputable def oppSignCount (α N δ : ℝ) : ℕ :=
  ((quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2 < 0)).card

/-- The opposite-sign master divisor sum `S_opp` of equation (master-sum):
`∑_{B=1}^{⌊2N⌋} ∑_{a=1}^{⌊L(B)⌋} ∑_{c : |c-αB|<δ, aB+c>0} τ(aB+c)`. -/
noncomputable def Sopp (α N δ : ℝ) : ℝ :=
  ∑ B ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    ∑ a ∈ Finset.Icc (1 : ℤ) ⌊blockL N B⌋,
      ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ)

/-- The count splits as same-sign plus opposite-sign. -/
theorem mainCount_le_split (α N δ : ℝ) :
    mainCount α N δ ≤ sameSignCount α N δ + oppSignCount α N δ := by
  unfold mainCount sameSignCount oppSignCount
  refine le_trans (Finset.card_le_card (t :=
    ((quadBox N).filter (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        0 ≤ Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2)) ∪
     ((quadBox N).filter (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2 < 0))) ?_)
    (Finset.card_union_le _ _)
  intro q hq
  rw [Finset.mem_filter] at hq
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases lt_or_ge (Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2) 0 with h | h
  · exact Or.inr ⟨hq.1, hq.2, h⟩
  · exact Or.inl ⟨hq.1, hq.2, h⟩

/-! ### Helper development for Lemma 6.1 (same-sign contribution)

We split the same-sign quadruples (`A·B ≥ 0`) into the three cases `A = 0`,
`A > 0`, `A < 0`.  The `A = 0` case is the equal-product count of Lemma 4.2;
the `A ≠ 0` cases inject into the additive divisor correlation sum of
Lemma 4.1.  -/

/-- Same-sign quadruples with `A = 0`. -/
noncomputable def countA0 (α N δ : ℝ) : ℕ :=
  ((quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      Aval q.1 q.2.1 q.2.2.1 q.2.2.2 = 0)).card

/-- Same-sign quadruples with `A > 0`. -/
noncomputable def countApos (α N δ : ℝ) : ℕ :=
  ((quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      0 < Aval q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      0 ≤ Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2)).card

/-- Same-sign quadruples with `A < 0`. -/
noncomputable def countAneg (α N δ : ℝ) : ℕ :=
  ((quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      Aval q.1 q.2.1 q.2.2.1 q.2.2.2 < 0 ∧
      0 ≤ Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2)).card

/-
The same-sign count splits into the three sign cases of `A`.
-/
theorem sameSign_le_three (α N δ : ℝ) :
    sameSignCount α N δ ≤ countA0 α N δ + countApos α N δ + countAneg α N δ := by
  rw [ sameSignCount, countA0, countApos, countAneg ];
  rw [ ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint ];
  · refine Finset.card_le_card ?_;
    grind;
  · simp +contextual [ Finset.disjoint_left ];
    grind;
  · exact Finset.disjoint_filter.mpr fun _ _ _ _ => by linarith;

/-
If `A > 0` and `A·B ≥ 0` (same sign), then `A ≤ |A + αB| = |shiftedDiff|`.
-/
theorem Aval_le_abs_shiftedDiff (α : ℝ) (hα : 0 < α) (m1 m2 n1 n2 : ℤ)
    (hpos : 0 < Aval m1 m2 n1 n2)
    (hAB : 0 ≤ Aval m1 m2 n1 n2 * Bval m1 m2 n1 n2) :
    (Aval m1 m2 n1 n2 : ℝ) ≤ |shiftedDiff α m1 m2 n1 n2| := by
  -- Since $A > 0$ and $A * B \geq 0$, we have $B \geq 0$. Thus, $\alpha * B \geq 0$.
  have hB_nonneg : 0 ≤ Bval m1 m2 n1 n2 := by
    nlinarith
  have hαB_nonneg : 0 ≤ α * (Bval m1 m2 n1 n2 : ℝ) := by
    positivity
  rw [shiftedDiff_eq]
  exact le_trans (le_add_of_nonneg_right hαB_nonneg) (le_abs_self _)

/-
Membership of the fiber index `(A, n₁n₂)` in `Icc 1 ⌊δ⌋ × Ioc ⌊N⌋ ⌊2N⌋`, for a
`countApos` quadruple.  Uses `Aval_le_abs_shiftedDiff` and `quadPred`.
-/
theorem countApos_phi_mem (α N δ : ℝ) (hα : 0 < α) (m1 m2 n1 n2 : ℤ)
    (hpred : quadPred α N δ m1 m2 n1 n2)
    (hpos : 0 < Aval m1 m2 n1 n2)
    (hAB : 0 ≤ Aval m1 m2 n1 n2 * Bval m1 m2 n1 n2) :
    Aval m1 m2 n1 n2 ∈ Finset.Icc (1 : ℤ) ⌊δ⌋ ∧
      n1 * n2 ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋ := by
  unfold quadPred at hpred;
  constructor;
  · exact Finset.mem_Icc.mpr ⟨ hpos, Int.le_floor.mpr <| by linarith [ Aval_le_abs_shiftedDiff α hα m1 m2 n1 n2 hpos hAB ] ⟩;
  · exact Finset.mem_Ioc.mpr ⟨ Int.floor_lt.mpr hpred.2.2.1, Int.le_floor.mpr hpred.2.2.2.1 ⟩

/-
**Injection for `A > 0`.** Each quadruple with `0 < A`, same sign, both
products in `(N, 2N]` and `|shiftedDiff| < δ` maps injectively to the divisor
data `(h, n, n₁, m₁)` with `h = A ∈ [1, ⌊δ⌋]`, `n = n₁n₂ ∈ (⌊N⌋, ⌊2N⌋]`,
`n₁ ∣ n`, `m₁ ∣ n + h = m₁m₂`.
-/
theorem countApos_le_sum (α N δ : ℝ) (hα : 0 < α) :
    countApos α N δ
      ≤ ∑ h ∈ Finset.Icc (1 : ℤ) ⌊δ⌋,
          ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, tau n * tau (n + h) := by
  refine' le_trans ( Finset.card_le_card _ ) _;
  refine' Finset.biUnion ( Finset.Icc 1 ⌊δ⌋ ×ˢ Finset.Ioc ⌊N⌋ ⌊2 * N⌋ ) fun k => Finset.image ( fun p : ℕ × ℕ => ( p.2, ( k.2 + k.1 ) / p.2, k.2 / p.1, p.1 ) ) ( Finset.filter ( fun p : ℕ × ℕ => p.1 ∣ k.2.natAbs ∧ p.2 ∣ ( k.2 + k.1 ).natAbs ) ( Nat.divisors k.2.natAbs ×ˢ Nat.divisors ( k.2 + k.1 |> Int.natAbs ) ) );
  · intro q hq;
    simp_all +decide [ quadBox, quadPred ];
    refine' ⟨ Aval q.1 q.2.1 q.2.2.1 q.2.2.2, _, q.2.2.1 * q.2.2.2, _, _ ⟩;
    · refine' ⟨ _, Int.le_floor.mpr _ ⟩;
      · exact_mod_cast hq.2.2.1;
      · convert Aval_le_abs_shiftedDiff α hα q.1 q.2.1 q.2.2.1 q.2.2.2 hq.2.2.1 hq.2.2.2 |> le_trans <| le_of_lt hq.2.1.2.2.2.2.2 using 1;
    · exact ⟨ Int.floor_lt.mpr ( mod_cast hq.2.1.2.2.1 ), Int.le_floor.mpr ( mod_cast hq.2.1.2.2.2.1 ) ⟩;
    · refine' ⟨ q.2.2.2.natAbs, q.1.natAbs, _, _ ⟩ <;> simp_all +decide [ Aval, Bval ];
      · exact ⟨ ⟨ by linarith, by linarith ⟩, by linarith, by linarith ⟩;
      · norm_num [ abs_of_nonneg ( by linarith : 0 ≤ q.1 ), abs_of_nonneg ( by linarith : 0 ≤ q.2.2.2 ) ];
        rw [ Int.mul_ediv_cancel_left _ ( by linarith ), Int.mul_ediv_cancel _ ( by linarith ) ];
  · refine' le_trans ( Finset.card_biUnion_le ) _;
    refine' le_trans ( Finset.sum_le_sum fun x hx => Finset.card_image_le ) _;
    rw [ Finset.sum_product ];
    refine' Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => _;
    refine' le_trans ( Finset.card_filter_le _ _ ) _ ; aesop

/-
**Injection for `A < 0`.** Symmetric to `countApos_le_sum` (swap the `m`- and
`n`-pairs).
-/
theorem countAneg_le_sum (α N δ : ℝ) (hα : 0 < α) :
    countAneg α N δ
      ≤ ∑ h ∈ Finset.Icc (1 : ℤ) ⌊δ⌋,
          ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, tau n * tau (n + h) := by
  convert countApos_le_sum ( α := α ) ( N := N ) ( δ := δ ) hα using 1;
  refine' Finset.card_bij ( fun q hq => ( q.2.2.1, q.2.2.2, q.1, q.2.1 ) ) _ _ _ <;> simp +decide [ countAneg, countApos ];
  · unfold quadPred; simp +decide [ Aval, Bval ] ;
    unfold quadBox; simp +decide [ shiftedDiff ] ;
    grind +extAll;
  · aesop;
  · unfold Aval Bval quadPred quadBox; simp +decide [ mul_comm ] ;
    intro a a_1 a_2 b ha ha' hb hb' hc hc' hd hd' h₁ h₂ h₃ h₄ h₅ h₆ h₇; simp_all +decide [ shiftedDiff ] ;
    exact fun _ => ⟨ ⟨ by contrapose! h₅; linarith, by rw [ abs_sub_comm ] ; exact h₆ ⟩, by nlinarith ⟩

/-
The `A = 0` same-sign quadruples are an equal-product count: with `A = 0` we
have `m₁m₂ = n₁n₂`, the shifted difference equals `α·B`, and `0 < |B| < δ/α`.
-/
theorem countA0_le_eqp (α N δ : ℝ) (hα : 0 < α) :
    countA0 α N δ ≤ equalProductCount N (1 + δ / α) := by
  refine' Finset.card_le_card _;
  simp_all +decide [ Aval, Bval, quadBox, quadPred ];
  intro q hq; simp_all +decide [ sub_eq_iff_eq_add ] ;
  unfold shiftedDiff at hq; simp_all +decide [ mul_comm ] ;
  constructor;
  · intro h; simp_all +decide [ ← @Int.cast_inj ℝ ] ;
    grind;
  · rw [ abs_lt ] at *;
    constructor <;> nlinarith [ mul_div_cancel₀ δ hα.ne', show ( q.1 * q.2.1 : ℝ ) = q.2.2.1 * q.2.2.2 by exact_mod_cast hq.2.2 ]

/-
If `δ < α`, there is no nonzero `B` with `α|B| < δ`, so the `A = 0`
contribution is empty.
-/
theorem countA0_zero_of_small (α N δ : ℝ) (hα : 0 < α) (hδ : δ < α) :
    countA0 α N δ = 0 := by
  refine' Finset.card_eq_zero.mpr _;
  ext ⟨m1, m2, n1, n2⟩
  simp [quadPred, Aval];
  intro h1 h2 h3 h4 h5 h6 h7
  by_contra h_contra
  have hB : (m1 + m2 - n1 - n2 : ℝ) = 0 := by
    simp_all +decide [ shiftedDiff_eq, Aval, Bval ];
    rw [ abs_of_pos hα ] at h7 ; nlinarith [ show ( |↑m1 + ↑m2 - ↑n1 - ↑n2| : ℝ ) ≥ 1 by exact mod_cast abs_pos.mpr h6.2 ] ;
  simp_all +decide [ sub_eq_iff_eq_add, shiftedDiff ];
  exact h6 ( by nlinarith [ ( by norm_cast : ( m1 : ℝ ) * m2 = n1 * n2 ) ] )

/-
The divisor-correlation double sum is `≪ δN(log N)²` (Lemma 4.1).
-/
theorem divisor_double_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N δ : ℝ, 2 ≤ N → 0 < δ → δ ≤ N / 10 →
      (∑ h ∈ Finset.Icc (1 : ℤ) ⌊δ⌋,
          ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, (tau n : ℝ) * (tau (n + h) : ℝ))
        ≤ C * δ * N * (Real.log N) ^ 2 := by
  have := @NearCollisions.additive_divisor_correlation;
  obtain ⟨ C, hC₀, hC ⟩ := this;
  refine' ⟨ C, hC₀, fun N δ hN hδ hδ' => _ ⟩;
  by_cases hδ1 : 1 ≤ δ;
  · refine' le_trans ( hC N ⌊δ⌋ hN ( Int.floor_pos.mpr hδ1 ) ( Int.floor_le _ |> le_trans <| by linarith ) ) _;
    gcongr ; exact Int.floor_le _;
  · norm_num [ show ⌊δ⌋ = 0 by exact Int.floor_eq_iff.mpr ⟨ by norm_num; linarith, by norm_num; linarith ⟩ ] ; positivity

/-
The `A = 0` contribution is `≪_α δN(log N)²` (Lemma 4.2).
-/
theorem countA0_bound (α : ℝ) (hα : 0 < α) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N → 0 < δ → δ ≤ N / 10 →
      (countA0 α N δ : ℝ) ≤ C * δ * N * (Real.log N) ^ 2 := by
  obtain ⟨Ce, hCe, heqp⟩ := equal_product_bound;
  refine' ⟨ 2 * Ce / α, 2, _, _, _ ⟩ <;> try positivity;
  intro N δ hN hδ hδN
  by_cases hδα : δ < α;
  · rw [ countA0_zero_of_small α N δ hα hδα ] ; norm_num ; positivity;
  · refine' le_trans ( Nat.cast_le.mpr <| show countA0 α N δ ≤ equalProductCount N ( 1 + δ / α ) from _ ) _;
    · exact countA0_le_eqp α N δ hα;
    · refine' le_trans ( heqp N ( 1 + δ / α ) hN ( by linarith [ div_nonneg hδ.le hα.le ] ) ) _;
      field_simp;
      nlinarith [ show 0 ≤ Real.log N ^ 2 by positivity ]

/-- **Lemma 6.1 (Same-sign contribution).** The contribution of quadruples with
`A·B ≥ 0` is `≪_α δN(log N)²`. -/
theorem same_sign_bound (α : ℝ) (hα : 0 < α) (hαirr : Irrational α) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N → 0 < δ →
      1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      (sameSignCount α N δ : ℝ) ≤ C * δ * N * (Real.log N) ^ 2 := by
  obtain ⟨C0, N0a, hC0, hN0a, hbound0⟩ := countA0_bound α hα
  obtain ⟨C1, hC1, hbound1⟩ := divisor_double_sum_bound
  refine ⟨C0 + 2 * C1, max N0a 2, by positivity,
    lt_max_of_lt_right (by norm_num), ?_⟩
  intro N δ hN hδ _ hδN
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hN0a' : N0a ≤ N := le_trans (le_max_left _ _) hN
  set L2 : ℝ := (Real.log N) ^ 2 with hL2
  have hA0 : (countA0 α N δ : ℝ) ≤ C0 * δ * N * L2 := hbound0 N δ hN0a' hδ hδN
  have hsum : (∑ h ∈ Finset.Icc (1 : ℤ) ⌊δ⌋,
        ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, (tau n : ℝ) * (tau (n + h) : ℝ))
        ≤ C1 * δ * N * L2 := hbound1 N δ hN2 hδ hδN
  have hcast : ∀ k : ℕ, (k : ℝ) ≤
        (∑ h ∈ Finset.Icc (1 : ℤ) ⌊δ⌋,
          ∑ n ∈ Finset.Ioc ⌊N⌋ ⌊2 * N⌋, tau n * tau (n + h) : ℕ) →
        (k : ℝ) ≤ C1 * δ * N * L2 := by
    intro k hk
    refine le_trans hk (le_trans (le_of_eq ?_) hsum)
    push_cast; ring
  have hpos : (countApos α N δ : ℝ) ≤ C1 * δ * N * L2 :=
    hcast _ (by exact_mod_cast countApos_le_sum α N δ hα)
  have hneg : (countAneg α N δ : ℝ) ≤ C1 * δ * N * L2 :=
    hcast _ (by exact_mod_cast countAneg_le_sum α N δ hα)
  have hsplit := sameSign_le_three α N δ
  calc (sameSignCount α N δ : ℝ)
      ≤ ((countA0 α N δ + countApos α N δ + countAneg α N δ : ℕ) : ℝ) := by
        exact_mod_cast hsplit
    _ = (countA0 α N δ : ℝ) + (countApos α N δ : ℝ) + (countAneg α N δ : ℝ) := by
        push_cast; ring
    _ ≤ C0 * δ * N * L2 + C1 * δ * N * L2 + C1 * δ * N * L2 := by
        exact add_le_add (add_le_add hA0 hpos) hneg
    _ = (C0 + 2 * C1) * δ * N * L2 := by ring

/-! ### Helper development for Lemma 7.1 (opposite-sign parametrization)

The opposite-sign quadruples have `A·B < 0`.  We reduce, by the symmetry group
`(ℤ/2)³` (swap the `m`- and `n`-pairs, and order each pair), to *sorted*
quadruples with `m₁ ≤ m₂`, `n₁ ≤ n₂`, `A < 0`, `B > 0`.  The **interlacing**
lemma (an elementary replacement for the manuscript's topological argument) shows
such quadruples satisfy `m₁ < n₁ ≤ n₂ < m₂`, which lets us parametrize
`(m₁,m₂,n₁,n₂) = (a, a+q+r+B, a+r, a+q)` with `a = m₁`, `r = n₁-m₁ ≥ 1`,
`q = n₂-m₁ ≥ r`, and inject into the divisor data of `n = aB+c = rq`.  -/

/-- **Interlacing (elementary form).**  If `m₁ ≤ m₂`, `n₁ ≤ n₂`, `n₁ > 0`, the
sum of the `n`-pair is smaller (`n₁+n₂ < m₁+m₂`) and its product is larger
(`m₁m₂ < n₁n₂`), then `m₁ < n₁` and `n₂ < m₂`.  This replaces the manuscript's
argument via the roots of `f_m(X)=(X-m₁)(X-m₂)`: one checks directly that
`(nⱼ-m₁)(nⱼ-m₂) = (S_n-S_m)nⱼ + (P_m-P_n) < 0`. -/
theorem interlacing (m1 m2 n1 n2 : ℤ) (hm : m1 ≤ m2) (hn : n1 ≤ n2)
    (hn1pos : 0 < n1) (hS : n1 + n2 < m1 + m2) (hP : m1 * m2 < n1 * n2) :
    m1 < n1 ∧ n2 < m2 := by
  have hn2pos : 0 < n2 := lt_of_lt_of_le hn1pos hn
  have h1 : (n1 - m1) * (n1 - m2) < 0 := by nlinarith
  have h2 : (n2 - m1) * (n2 - m2) < 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ m1 - n1) (by linarith : (0:ℤ) ≤ m2 - n1)]
  · by_contra h
    push_neg at h
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ n2 - m1) (by linarith : (0:ℤ) ≤ n2 - m2)]

/-- The opposite-sign quadruple set (whose cardinality is `oppSignCount`). -/
noncomputable def oppSet (α N δ : ℝ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      Aval q.1 q.2.1 q.2.2.1 q.2.2.2 * Bval q.1 q.2.1 q.2.2.1 q.2.2.2 < 0)

theorem oppSignCount_eq (α N δ : ℝ) : oppSignCount α N δ = (oppSet α N δ).card := rfl

/-- The *sorted* opposite-sign quadruples: `A < 0`, `B > 0`, `m₁ ≤ m₂`,
`n₁ ≤ n₂`. -/
noncomputable def sortedOppSet (α N δ : ℝ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (quadBox N).filter
    (fun q => quadPred α N δ q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      Aval q.1 q.2.1 q.2.2.1 q.2.2.2 < 0 ∧
      0 < Bval q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2)

/-- The canonical representative of an opposite-sign quadruple: order each pair,
and put the larger-sum pair first (so that `B > 0`). -/
noncomputable def canonQuad (q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if 0 < Bval q.1 q.2.1 q.2.2.1 q.2.2.2 then
    (min q.1 q.2.1, max q.1 q.2.1, min q.2.2.1 q.2.2.2, max q.2.2.1 q.2.2.2)
  else
    (min q.2.2.1 q.2.2.2, max q.2.2.1 q.2.2.2, min q.1 q.2.1, max q.1 q.2.1)

/-- The (at most) `8` arrangements of a quadruple obtained by ordering each pair
and swapping the two pairs. -/
def arrangements (b : ℤ × ℤ × ℤ × ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(b.1, b.2.1, b.2.2.1, b.2.2.2), (b.2.1, b.1, b.2.2.1, b.2.2.2),
   (b.1, b.2.1, b.2.2.2, b.2.2.1), (b.2.1, b.1, b.2.2.2, b.2.2.1),
   (b.2.2.1, b.2.2.2, b.1, b.2.1), (b.2.2.2, b.2.2.1, b.1, b.2.1),
   (b.2.2.1, b.2.2.2, b.2.1, b.1), (b.2.2.2, b.2.2.1, b.2.1, b.1)}

theorem arrangements_card_le (b : ℤ × ℤ × ℤ × ℤ) : (arrangements b).card ≤ 8 := by
  unfold arrangements
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine Nat.succ_le_succ ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine Nat.succ_le_succ ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine Nat.succ_le_succ ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine Nat.succ_le_succ ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine Nat.succ_le_succ ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine Nat.succ_le_succ ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  refine Nat.succ_le_succ ?_
  exact le_of_eq (Finset.card_singleton _)

/-- The natural-number version of `Sopp`. -/
noncomputable def natSopp (α N δ : ℝ) : ℕ :=
  ∑ B ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    ∑ a ∈ Finset.Icc (1 : ℤ) ⌊blockL N B⌋,
      ∑ c ∈ cBlock α δ a B, tau (a * B + c)

theorem Sopp_eq_natSopp (α N δ : ℝ) : Sopp α N δ = (natSopp α N δ : ℝ) := by
  unfold Sopp natSopp; push_cast; rfl

/-
**Symmetry reduction.**  Every opposite-sign quadruple is one of the (at most
`8`) arrangements of its sorted canonical representative, and the representative
is itself a sorted opposite-sign quadruple.  Hence the opposite-sign set is
covered by the arrangements of the sorted set.
-/
theorem oppSet_subset_biUnion (α N δ : ℝ) :
    oppSet α N δ ⊆ (sortedOppSet α N δ).biUnion arrangements := by
  intro q hq;
  obtain ⟨hq_quad, hq_pred, hq_opp⟩ := Finset.mem_filter.mp hq;
  refine' Finset.mem_biUnion.mpr ⟨canonQuad q, _, _⟩;
  · unfold canonQuad; split_ifs <;> simp_all +decide [ mul_neg_iff ] ;
    · refine' Finset.mem_filter.mpr ⟨ _, _, _, _, _ ⟩ <;> norm_num [ quadBox ] at *;
      · grind;
      · unfold quadPred at *; simp_all +decide [ min_def, max_def ] ;
        grind +locals;
      · cases le_total q.1 q.2.1 <;> cases le_total q.2.2.1 q.2.2.2 <;> simp +decide [ *, Aval ] at *;
        · cases hq_opp <;> linarith [ show Bval q.1 q.2.1 q.2.2.1 q.2.2.2 > 0 from by assumption ];
        · cases hq_opp <;> nlinarith [ show Bval q.1 q.2.1 q.2.2.1 q.2.2.2 = q.1 + q.2.1 - q.2.2.1 - q.2.2.2 from rfl ];
        · cases hq_opp <;> linarith [ show Bval q.1 q.2.1 q.2.2.1 q.2.2.2 = q.1 + q.2.1 - q.2.2.1 - q.2.2.2 from rfl ];
        · cases hq_opp <;> nlinarith [ show Bval q.1 q.2.1 q.2.2.1 q.2.2.2 = q.1 + q.2.1 - q.2.2.1 - q.2.2.2 from rfl ];
      · unfold Bval at *; cases le_total q.1 q.2.1 <;> cases le_total q.2.2.1 q.2.2.2 <;> simp +decide [ * ] at * <;> linarith;
    · unfold sortedOppSet; simp_all +decide [ Finset.mem_filter, Finset.mem_product ] ;
      unfold quadBox quadPred Aval Bval at *; simp_all +decide [ Finset.mem_product, Finset.mem_Icc ] ;
      cases le_total q.1 q.2.1 <;> cases le_total q.2.2.1 q.2.2.2 <;> simp_all +decide [ shiftedDiff ];
      · exact ⟨ ⟨ by cases lt_or_gt_of_ne hq_pred.2.2.2.2.1 <;> linarith, by rw [ abs_sub_comm ] ; exact hq_pred.2.2.2.2.2 ⟩, by nlinarith, by nlinarith ⟩;
      · grind;
      · grind +splitImp;
      · exact ⟨ ⟨ by cases lt_or_gt_of_ne hq_pred.2.2.2.2.1 <;> nlinarith, by rw [ abs_lt ] at * ; constructor <;> nlinarith ⟩, by nlinarith, by nlinarith ⟩;
  · unfold canonQuad; split_ifs <;> simp_all +decide [ arrangements ] ;
    · grind;
    · grind +revert

/-- The opposite-sign count is at most `8` times the sorted opposite-sign
count. -/
theorem oppSignCount_le_sorted (α N δ : ℝ) :
    oppSignCount α N δ ≤ 8 * (sortedOppSet α N δ).card := by
  rw [oppSignCount_eq]
  refine le_trans (Finset.card_le_card (oppSet_subset_biUnion α N δ)) ?_
  refine le_trans (Finset.card_biUnion_le) ?_
  refine le_trans (Finset.sum_le_sum (fun b _ => arrangements_card_le b)) ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Parametrization.**  Each sorted opposite-sign quadruple injects into the
divisor data of `n = aB+c`, so the sorted count is at most `natSopp`.  The map is
`(m₁,m₂,n₁,n₂) ↦ (B, a, c, d)` with `B = m₁+m₂-n₁-n₂`, `a = m₁`,
`c = n₁n₂-m₁m₂`, and the divisor `d = n₁-m₁` of `n = aB+c = (n₁-m₁)(n₂-m₁)`. -/
theorem sortedOppCount_le_natSopp (α N δ : ℝ) :
    (sortedOppSet α N δ).card ≤ natSopp α N δ := by
  unfold natSopp
  refine le_trans (Finset.card_le_card (t :=
    (Finset.Icc (1 : ℤ) ⌊2 * N⌋).biUnion (fun B =>
      (Finset.Icc (1 : ℤ) ⌊blockL N B⌋).biUnion (fun a =>
        (cBlock α δ a B).biUnion (fun c =>
          Finset.image
            (fun d : ℕ =>
              (a, a + (a * B + c) / (d : ℤ) + (d : ℤ) + B, a + (d : ℤ),
                a + (a * B + c) / (d : ℤ)))
            (Nat.divisors (a * B + c).natAbs)))))
    ?cover) ?bound
  case cover =>
    intro q hq
    simp [sortedOppSet] at hq
    obtain ⟨hm₁, hm₂, hn₁, hn₂, hA, hB, hS, hP⟩ : q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧ 0 < q.1 ∧ 0 < q.2.2.1 ∧ N < q.1 * q.2.1 ∧ q.1 * q.2.1 ≤ 2 * N ∧ N < q.2.2.1 * q.2.2.2 ∧ q.2.2.1 * q.2.2.2 ≤ 2 * N ∧ 0 < |shiftedDiff α q.1 q.2.1 q.2.2.1 q.2.2.2| ∧ |shiftedDiff α q.1 q.2.1 q.2.2.1 q.2.2.2| < δ ∧ Aval q.1 q.2.1 q.2.2.1 q.2.2.2 < 0 ∧ 0 < Bval q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      unfold quadBox quadPred at hq; norm_num at hq
      exact ⟨ hq.2.2.2.2.1, hq.2.2.2.2.2, by linarith, by linarith, hq.2.1.1, hq.2.1.2.1, hq.2.1.2.2.1, hq.2.1.2.2.2.1, abs_pos.mpr hq.2.1.2.2.2.2.1, hq.2.1.2.2.2.2.2, hq.2.2.1, hq.2.2.2.1 ⟩
    obtain ⟨B, a, c, d, hB, ha, hc, hd⟩ : ∃ B a c d : ℤ, B = Bval q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ a = q.1 ∧ c = q.2.2.1 * q.2.2.2 - q.1 * q.2.1 ∧ d = q.2.2.1 - q.1 ∧ 0 < d ∧ a * B + c = d * (q.2.2.2 - q.1) := by
      unfold Aval Bval at *; norm_num at *; exact ⟨ by nlinarith, by ring ⟩
    refine' Finset.mem_biUnion.mpr ⟨ B, _, _ ⟩ <;> simp_all +decide [ Bval, Aval ]
    · grind +locals
    · refine' ⟨ q.1, _, _ ⟩
      · refine' ⟨ hn₁, Int.le_floor.mpr _ ⟩
        refine' le_min _ _
        · exact Real.le_sqrt_of_sq_le ( by nlinarith [ ( by norm_cast : ( 1 : ℝ ) ≤ q.1 ), ( by norm_cast : ( q.1 : ℝ ) ≤ q.2.1 ) ] )
        · rw [ le_div_iff₀ ] <;> norm_cast
          · exact le_trans ( mod_cast by nlinarith ) hP.1
          · linarith
      · refine' ⟨ c, _, _ ⟩ <;> simp_all +decide [ cBlock ]
        · refine' ⟨ ⟨ _, _ ⟩, _, _ ⟩
          · refine' Int.le_of_lt_add_one _
            rw [ Int.floor_lt ]
            unfold shiftedDiff at * ; norm_num at * ; linarith [ abs_lt.mp hP.2.2 ]
          · unfold shiftedDiff at *
            exact Int.le_of_lt_add_one ( by rw [ ← @Int.cast_lt ℝ ] ; push_cast; linarith [ abs_lt.mp hP.2.2, Int.le_ceil ( α * ( q.1 + q.2.1 - q.2.2.1 - q.2.2.2 ) + δ ) ] )
          · convert hP.2.2 using 1 ; rw [ shiftedDiff, ← abs_neg ] ; congr 1 ; ring
          · nlinarith
        · refine' ⟨ Int.natAbs ( q.2.2.1 - q.1 ), _, _ ⟩ <;> simp_all +decide [ Int.natAbs_mul, Int.natAbs_neg ]
          · exact ⟨ by linarith, by linarith ⟩
          · rw [ abs_of_pos ]
            · rw [ Int.mul_ediv_cancel_left _ ( by linarith ) ] ; ring
            · linarith
  case bound =>
    refine le_trans (Finset.card_biUnion_le) ?_
    refine Finset.sum_le_sum (fun B _ => ?_)
    refine le_trans (Finset.card_biUnion_le) ?_
    refine Finset.sum_le_sum (fun a _ => ?_)
    refine le_trans (Finset.card_biUnion_le) ?_
    refine Finset.sum_le_sum (fun c _ => ?_)
    simpa [tau] using Finset.card_image_le

/-- **Lemma 7.1 (Interlacing and parametrization).** The opposite-sign count is
bounded, up to an absolute constant, by the master divisor sum `S_opp`. -/
theorem opp_param_bound (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ N δ : ℝ, 2 ≤ N → 0 < δ →
      (oppSignCount α N δ : ℝ) ≤ C * Sopp α N δ := by
  refine ⟨8, by norm_num, ?_⟩
  intro N δ _ _
  have h3 := oppSignCount_le_sorted α N δ
  have h2 := sortedOppCount_le_natSopp α N δ
  have hcomb : oppSignCount α N δ ≤ 8 * natSopp α N δ :=
    le_trans h3 (Nat.mul_le_mul_left 8 h2)
  rw [Sopp_eq_natSopp]
  calc (oppSignCount α N δ : ℝ)
      ≤ ((8 * natSopp α N δ : ℕ) : ℝ) := by exact_mod_cast hcomb
    _ = 8 * (natSopp α N δ : ℝ) := by push_cast; ring

end NearCollisions

/-! ## NCFromLinear -/
open scoped BigOperators
open scoped Classical

namespace NearCollisions

open BilinearDivisor

/-!
# Lemma 9.1 from the linear divisor estimate alone

`lemma_9_1` is stated with three analytic inputs as hypotheses: the bilinear
divisor estimate `BilinearEstimate` and the two elementary summatory estimates
`SumSigmaMinusBound`, `SumTauBound`.  All three are now available unconditionally
from the manuscript's single analytic input `LinearDivisorEstimate`:

* `bilinearEstimate_of_linear` derives `BilinearEstimate` from `LinearDivisorEstimate`;
* `sumSigmaMinusBound` and `sumTauBound` are proved in the `SummatoryEstimates` section.

Hence `lemma_9_1_of_linear` restates Lemma 9.1 with the **only** assumptions being
`LinearDivisorEstimate` together with the Diophantine data of `α`
(`α > 0`, irrational, and the constants `γ, θ, cdio` from Lemma 5.1).
-/

/-- **Lemma 9.1**, with the bilinear and summatory inputs discharged: the only
remaining assumption is the linear divisor estimate `LinearDivisorEstimate`
together with the Diophantine properties of `α`. -/
theorem lemma_9_1_of_linear
    (hlin : LinearDivisorEstimate)
    (α : ℝ) (hα : 0 < α) (hαirr : Irrational α)
    (γ θ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hθ0 : 1 / (1 + γ) < θ) (hθ1 : θ < 1)
    (cdio : ℝ) (hcdio : 0 < cdio)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Cbnd H0 : ℝ), 0 < Cbnd ∧
      ∀ (N δ H : ℝ) (P Q : ℤ) (K : ℝ),
        2 / α < K → H0 ≤ H → K * δ < H → H ≤ 2 * N → 0 < δ → δ ≤ N →
        IsCoprime P Q → 1 ≤ Q → 0 < P →
        (Q : ℝ) ≤ H ^ θ → cdio * H ^ (θ * γ) ≤ (Q : ℝ) →
        |(Q : ℝ) * α - (P : ℝ)| ≤ H ^ (-θ) →
        Sblock α N δ H ≤ Cbnd *
          (bigL N H * bigV H Q * bigU θ δ H Q * Real.log N
            + bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2
            + bigU θ δ H Q * bigL N H * N ^ ε
            + bigL N H * bigV H Q * N ^ ε) :=
  lemma_9_1 α hα hαirr γ θ hγ0 hγ1 hθ0 hθ1 cdio hcdio
    (bilinearEstimate_of_linear hlin) sumSigmaMinusBound sumTauBound ε hε

end NearCollisions


/-! ## NCOppSign -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-!
# Lemma 10.2: the opposite-sign contribution

We bound the master divisor sum `S_opp` by decomposing the `B`-range into the
bounded part (Lemma 8.1), the small part `B ≤ 2Kδ` (Lemma 8.2), and the large
dyadic blocks (Lemma 9.1 summed via Lemma 10.1).  Combined with the
parametrization (Lemma 7.1), this bounds the opposite-sign count.
-/

/-- `bigL N H ≥ 0`. -/
theorem bigL_nonneg (N H : ℝ) (hN : 0 ≤ N) (hH : 0 ≤ H) : 0 ≤ bigL N H :=
  le_min (Real.sqrt_nonneg _) (div_nonneg (by linarith) hH)

/-- `bigV H Q ≥ 0` when `Q ≥ 1`. -/
theorem bigV_nonneg (H : ℝ) (Q : ℤ) (hH : 0 ≤ H) (hQ : 1 ≤ Q) : 0 ≤ bigV H Q :=
  add_nonneg zero_le_one (div_nonneg hH (by exact_mod_cast le_trans zero_le_one hQ))

/-- `bigU θ δ H Q ≥ 0`. -/
theorem bigU_nonneg (θ δ H : ℝ) (Q : ℤ) (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hQ : 0 ≤ Q) :
    0 ≤ bigU θ δ H Q :=
  add_nonneg (add_nonneg zero_le_one (mul_nonneg hδ (by exact_mod_cast hQ)))
    (Real.rpow_nonneg hH _)

/-- The four-term per-block bound is nonnegative. -/
theorem fourterm_nonneg (θ δ N ε H : ℝ) (Q : ℤ)
    (hδ : 0 ≤ δ) (hN : 1 ≤ N) (hH : 0 ≤ H) (hQ : 1 ≤ Q) :
    0 ≤ bigL N H * bigV H Q * bigU θ δ H Q * Real.log N
        + bigU θ δ H Q * (bigL N H + bigV H Q) * (Real.log N) ^ 2
        + bigU θ δ H Q * bigL N H * N ^ ε
        + bigL N H * bigV H Q * N ^ ε := by
  have hL := bigL_nonneg N H (by linarith) hH
  have hV := bigV_nonneg H Q hH hQ
  have hU := bigU_nonneg θ δ H Q hδ hH (by linarith)
  have hNε : 0 ≤ N ^ ε := Real.rpow_nonneg (by linarith) _
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  positivity

/-- **Dyadic tail bound.** The contribution of the large dyadic blocks
(those with `Hthr ≤ 2ʲ`, where `Hthr` is a fixed threshold making Lemma 9.1 and
the Dirichlet construction applicable) is `≪_α δN(log N)²`.  This combines the
per-block estimate (Lemma 9.1, via `lemma_9_1_of_linear`) over the large blocks
with the dyadic summation (Lemma 10.1). -/
theorem dyadic_tail_bound (hlin : LinearDivisorEstimate)
    (α : ℝ) (hα : 0 < α) (hαirr : Irrational α) (hdio : DiophApprox α) :
    ∃ (C N0 Hthr : ℝ), 0 < C ∧ 0 < N0 ∧ 0 < Hthr ∧ ∀ (N δ : ℝ) (J : ℕ),
      N0 ≤ N → 0 < δ → 1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      (∑ j ∈ (dyadicExps (3 / α) δ N J).filter (fun j => Hthr ≤ (2 : ℝ) ^ j),
          Sblock α N δ ((2 : ℝ) ^ j))
        ≤ C * δ * N * (Real.log N) ^ 2 := by
  obtain ⟨cdio0, γ, M₀, hc0, hγ0, hγ1, hM0, hdioM⟩ := hdio
  set θ := (1 / (1 + γ) + 1) / 2
  set cdio := min cdio0 (M₀ ^ (-γ))
  set K := 3 / α
  obtain ⟨C10, N10, ε, hC10, hε, h10⟩ := lemma_10_1 γ θ hγ0 hγ1 (by
  exact lt_div_iff₀' ( by positivity ) |>.2 ( by nlinarith [ div_mul_cancel₀ 1 ( by positivity : ( 1 + γ ) ≠ 0 ) ] )) (by
  exact div_lt_one ( by positivity ) |>.2 ( by nlinarith [ one_div_mul_cancel ( by positivity : ( 1 + γ ) ≠ 0 ) ] )) cdio (by
  exact lt_min hc0 ( Real.rpow_pos_of_pos ( by positivity ) _ )) K
  obtain ⟨C9, H0_9, hC9, h9⟩ := lemma_9_1_of_linear hlin α hα hαirr γ θ hγ0 hγ1 (by
  exact lt_div_iff₀' ( by positivity ) |>.2 ( by nlinarith [ one_div_mul_cancel ( by positivity : ( 1 + γ ) ≠ 0 ) ] )) (by
  exact div_lt_one ( by positivity ) |>.2 ( by nlinarith [ one_div_mul_cancel ( by positivity : ( 1 + γ ) ≠ 0 ) ] )) cdio (by
  exact lt_min hc0 ( Real.rpow_pos_of_pos ( by positivity ) _ )) ε hε
  set Hthr := max (max H0_9 (M₀^(1/θ))) 2;
  refine' ⟨ C9 * C10, Max.max N10 2, Hthr, mul_pos hC9 hC10, _, _, _ ⟩;
  · positivity;
  · positivity;
  · intros N δ J hN hδ hδlo hδhi
    have hN2 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
    set Pf : ℕ → ℤ := fun j => if h : M₀ ≤ ((2 : ℝ) ^ j) ^ θ then (hdioM (((2 : ℝ) ^ j) ^ θ) h).choose else 1
    set Qf : ℕ → ℤ := fun j => if h : M₀ ≤ ((2 : ℝ) ^ j) ^ θ then (hdioM (((2 : ℝ) ^ j) ^ θ) h).choose_spec.choose else 1
    have hQfBounds : QfBounds γ θ cdio K N δ J Qf := by
      intro j hj
      simp [Qf] at *;
      split_ifs <;> norm_num at *;
      · have := Classical.choose_spec ( hdioM ( ( 2 ^ j ) ^ θ ) ‹_› ) |> Classical.choose_spec;
        refine' ⟨ this.2.1, _, this.2.2.1 ⟩;
        refine' le_trans _ this.2.2.2.2.1;
        rw [ ← Real.rpow_mul ( by positivity ) ] ; gcongr ; aesop;
      · refine' ⟨ _, _ ⟩;
        · refine' le_trans ( mul_le_mul_of_nonneg_right ( min_le_right _ _ ) ( by positivity ) ) _;
          rw [ Real.rpow_mul ( by positivity ), Real.rpow_neg ( by positivity ) ];
          rw [ inv_mul_le_iff₀ ( by positivity ) ] ; exact le_trans ( Real.rpow_le_rpow ( by positivity ) ( le_of_lt ‹_› ) ( by positivity ) ) ( by norm_num [ ← Real.rpow_mul ( by positivity : 0 ≤ M₀ ), mul_comm ] ) ;
        · exact Real.one_le_rpow ( one_le_pow₀ ( by norm_num ) ) ( by exact div_nonneg ( add_nonneg ( one_div_nonneg.mpr ( by positivity ) ) zero_le_one ) zero_le_two );
    refine' le_trans ( Finset.sum_le_sum _ ) _;
    use fun j => C9 * ( bigL N ( 2 ^ j ) * bigV ( 2 ^ j ) ( Qf j ) * bigU θ δ ( 2 ^ j ) ( Qf j ) * Real.log N + bigU θ δ ( 2 ^ j ) ( Qf j ) * ( bigL N ( 2 ^ j ) + bigV ( 2 ^ j ) ( Qf j ) ) * Real.log N ^ 2 + bigU θ δ ( 2 ^ j ) ( Qf j ) * bigL N ( 2 ^ j ) * N ^ ε + bigL N ( 2 ^ j ) * bigV ( 2 ^ j ) ( Qf j ) * N ^ ε );
    · intro j hj;
      simp +zetaDelta at *;
      split_ifs with h;
      · convert h9 N δ ( 2 ^ j ) ( hdioM ( ( 2 ^ j ) ^ ( ( ( 1 + γ ) ⁻¹ + 1 ) / 2 ) ) h |> Exists.choose ) ( hdioM ( ( 2 ^ j ) ^ ( ( ( 1 + γ ) ⁻¹ + 1 ) / 2 ) ) h |> Exists.choose_spec |> Exists.choose ) ( 3 / α ) _ _ _ _ _ _ _ _ _ _ _ _ using 1;
        any_goals linarith [ show ( 3 : ℝ ) / α > 2 / α by gcongr ; norm_num ];
        any_goals linarith [ Finset.mem_filter.mp hj.1 ];
        any_goals exact hdioM _ h |> Exists.choose_spec |> Exists.choose_spec |> And.right |> And.right |> And.right |> And.left |> le_trans <| by norm_num [ Real.rpow_neg, Real.rpow_mul ];
        · exact hdioM _ h |> Exists.choose_spec |> Exists.choose_spec |> And.left;
        · exact hdioM _ h |> Exists.choose_spec |> Exists.choose_spec |> And.right |> And.left;
        · exact hdioM _ h |> Exists.choose_spec |> Exists.choose_spec |> And.right |> And.right |> And.right |> And.right |> And.right;
        · convert ( hdioM ( ( 2 ^ j ) ^ ( ( ( 1 + γ ) ⁻¹ + 1 ) / 2 ) ) h |> Exists.choose_spec |> Exists.choose_spec |> And.right |> And.right |> And.left ) using 1;
        · have := Exists.choose_spec ( hdioM ( ( 2 ^ j ) ^ ( ( ( 1 + γ ) ⁻¹ + 1 ) / 2 ) ) h ) |> Exists.choose_spec;
          refine' le_trans _ this.2.2.2.2.1;
          rw [ ← Real.rpow_mul ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( min_le_left _ _ ) ( by positivity ) ;
      · contrapose! h;
        convert Real.rpow_le_rpow ( by positivity ) hj.2.1.2 ( show 0 ≤ ( ( 1 + γ ) ⁻¹ + 1 ) / 2 by positivity ) using 1 ; rw [ ← Real.rpow_mul ( by positivity ) ] ; ring_nf ; norm_num [ show ( 1 + γ ) ≠ 0 by positivity ];
        field_simp;
        rw [ show ( 1 + ( 1 + γ ) ) / ( 1 + γ + 1 ) = 1 by rw [ div_eq_iff ] <;> linarith ] ; norm_num;
    · refine' le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.filter_subset _ _ )
        (fun j hj _ => mul_nonneg hC9.le (fourterm_nonneg θ δ N ε ((2:ℝ)^j) (Qf j) hδ.le (by linarith) (by positivity) (by exact_mod_cast (hQfBounds j hj).1))) ) _;
      rw [ ← Finset.mul_sum _ _ _ ];
      simpa only [ mul_assoc ] using mul_le_mul_of_nonneg_left ( h10 N δ J Qf ( le_trans ( le_max_left _ _ ) hN ) hδlo hδhi hQfBounds ) hC9.le

/-- `∑_{s∪t} f ≤ ∑_s f + ∑_t f` for nonnegative `f`. -/
theorem sum_union_le_of_nonneg (s t : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg (fun i _ => hf i)
  linarith

/-- `∑_{s.biUnion g} f ≤ ∑_{j∈s} ∑_{g j} f` for nonnegative `f`. -/
theorem sum_biUnion_le_of_nonneg (s : Finset ℕ) (g : ℕ → Finset ℤ) (f : ℤ → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s.biUnion g, f i ≤ ∑ j ∈ s, ∑ i ∈ g j, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ∑ x ∈ g a ∪ s.biUnion g, f x ≤ ∑ x ∈ g a, f x + ∑ x ∈ s.biUnion g, f x :=
        sum_union_le_of_nonneg _ _ f hf
      calc ∑ x ∈ g a ∪ s.biUnion g, f x
          ≤ ∑ x ∈ g a, f x + ∑ x ∈ s.biUnion g, f x := hu
        _ ≤ ∑ x ∈ g a, f x + ∑ j ∈ s, ∑ i ∈ g j, f i := by linarith [ih]

/-- **Covering decomposition.** The master sum splits into the bounded part
`[1,B0]`, the small part `[1,⌊C0δ⌋]`, and the large dyadic blocks. -/
theorem sopp_cover (α : ℝ) (hα : 0 < α) (N δ Hthr : ℝ) (B0 : ℤ) (J : ℕ)
    (hN : 2 ≤ N) (hδ : 0 < δ) (hHthr : 0 < Hthr)
    (hB0 : 2 * Hthr ≤ (B0 : ℝ)) (hJ : 2 * N ≤ (2 : ℝ) ^ J) :
    Sopp α N δ ≤ SoppRange α N δ 1 B0
        + SoppRange α N δ 1 ⌊(max 1 (2 * (3 / α))) * δ⌋
        + ∑ j ∈ (dyadicExps (3 / α) δ N J).filter (fun j => Hthr ≤ (2 : ℝ) ^ j),
            Sblock α N δ ((2 : ℝ) ^ j) := by
  classical
  set inner : ℤ → ℝ :=
    fun B => ∑ a ∈ Finset.Icc (1 : ℤ) ⌊blockL N B⌋, ∑ c ∈ cBlock α δ a B, (tau (a * B + c) : ℝ)
    with hinner_def
  have hinn : ∀ B : ℤ, 0 ≤ inner B :=
    fun B => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by positivity
  have hSblk : ∀ j : ℕ, Sblock α N δ ((2 : ℝ) ^ j)
      = ∑ B ∈ Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)), inner B := by
    intro j
    have h1 : ⌊(2 : ℝ) ^ j⌋ = (2 : ℤ) ^ j := by
      rw [show ((2 : ℝ) ^ j) = (((2 : ℤ) ^ j : ℤ) : ℝ) by push_cast; ring]; exact Int.floor_intCast _
    have h2 : ⌊2 * (2 : ℝ) ^ j⌋ = (2 : ℤ) ^ (j + 1) := by
      rw [show (2 * (2 : ℝ) ^ j) = (((2 : ℤ) ^ (j + 1) : ℤ) : ℝ) by push_cast; ring]
      exact Int.floor_intCast _
    show (∑ B ∈ Finset.Ioc ⌊(2 : ℝ) ^ j⌋ ⌊2 * (2 : ℝ) ^ j⌋, inner B) = _
    rw [h1, h2]
  show (∑ B ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, inner B) ≤
      (∑ B ∈ Finset.Icc (1 : ℤ) B0, inner B)
        + (∑ B ∈ Finset.Icc (1 : ℤ) ⌊(max 1 (2 * (3 / α))) * δ⌋, inner B)
        + ∑ j ∈ (dyadicExps (3 / α) δ N J).filter (fun j => Hthr ≤ (2 : ℝ) ^ j),
            Sblock α N δ ((2 : ℝ) ^ j)
  rw [show (∑ j ∈ (dyadicExps (3 / α) δ N J).filter (fun j => Hthr ≤ (2 : ℝ) ^ j),
        Sblock α N δ ((2 : ℝ) ^ j))
      = ∑ j ∈ (dyadicExps (3 / α) δ N J).filter (fun j => Hthr ≤ (2 : ℝ) ^ j),
          ∑ B ∈ Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)), inner B
      from Finset.sum_congr rfl (fun j _ => hSblk j)]
  set C0 := max 1 (2 * (3 / α)) with hC0def
  set FS := (dyadicExps (3 / α) δ N J).filter (fun j => Hthr ≤ (2 : ℝ) ^ j) with hFSdef
  have hB0pos : 1 ≤ B0 := by
    have h0 : (0 : ℝ) < (B0 : ℝ) := lt_of_lt_of_le (by linarith) hB0
    have : (0 : ℤ) < B0 := by exact_mod_cast h0
    omega
  have cover : Finset.Icc (1 : ℤ) ⌊2 * N⌋ ⊆
      (Finset.Icc (1 : ℤ) B0) ∪ (Finset.Icc (1 : ℤ) ⌊C0 * δ⌋)
        ∪ (FS.biUnion (fun j => Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)))) := by
    intro B hB
    rw [Finset.mem_Icc] at hB
    obtain ⟨hB1, hB2⟩ := hB
    by_cases hb0 : B ≤ B0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hB1, hb0⟩))
    · by_cases hbc : B ≤ ⌊C0 * δ⌋
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hB1, hbc⟩))
      · push_neg at hb0 hbc
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        have hBge2 : 2 ≤ B := by omega
        set n := B.toNat with hndef
        have hnB : (n : ℤ) = B := Int.toNat_of_nonneg (by linarith)
        have hn2 : 2 ≤ n := by
          have : (2 : ℤ) ≤ (n : ℤ) := by rw [hnB]; exact hBge2
          exact_mod_cast this
        have hn1 : n - 1 ≠ 0 := by omega
        set j := Nat.log 2 (n - 1) with hjdef
        have hlow : 2 ^ j ≤ n - 1 := Nat.pow_log_le_self 2 hn1
        have hhigh : n - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - 1)
        have hnle : n ≤ 2 ^ (j + 1) := by omega
        have hblo : (2 : ℤ) ^ j < B := by
          have e1 : ((2 ^ j : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by
            have : ((2 ^ j : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hlow
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
          have e1' : (2 : ℤ) ^ j ≤ (n : ℤ) - 1 := by
            have hc : (2 : ℤ) ^ j = ((2 ^ j : ℕ) : ℤ) := by push_cast; ring
            rw [hc]; exact e1
          rw [hnB] at e1'; omega
        have hbhi : B ≤ (2 : ℤ) ^ (j + 1) := by
          have : (n : ℤ) ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast hnle
          rw [hnB] at this
          calc B ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := this
            _ = (2 : ℤ) ^ (j + 1) := by push_cast; ring
        have hRcast : ((2 : ℤ) ^ j : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
        have hRcast1 : ((2 : ℤ) ^ (j + 1) : ℝ) = 2 * (2 : ℝ) ^ j := by push_cast; ring
        have hBR_lo : (2 : ℝ) ^ j < (B : ℝ) := by
          have := hblo; rw [← hRcast]; exact_mod_cast this
        have hBR_hi : (B : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
          have := hbhi; rw [← hRcast1]; exact_mod_cast this
        have hfloorN : ((⌊2 * N⌋ : ℤ) : ℝ) ≤ 2 * N := Int.floor_le _
        have hB_le2N : (B : ℝ) ≤ 2 * N := by
          have : (B : ℝ) ≤ ((⌊2 * N⌋ : ℤ) : ℝ) := by exact_mod_cast hB2
          linarith
        have hB0R : 2 * Hthr < (B : ℝ) := by
          have : ((B0 : ℤ) : ℝ) < (B : ℝ) := by exact_mod_cast hb0
          linarith
        have hCδR : 2 * (3 / α) * δ < (B : ℝ) := by
          have hlt : (⌊C0 * δ⌋ : ℝ) < (B : ℝ) := by
            have : (⌊C0 * δ⌋ : ℤ) < B := hbc
            exact_mod_cast this
          have hfl : C0 * δ < (⌊C0 * δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          have hC0ge : 2 * (3 / α) ≤ C0 := le_max_right _ _
          have : 2 * (3 / α) * δ ≤ C0 * δ := by
            apply mul_le_mul_of_nonneg_right hC0ge hδ.le
          have hge : ((⌊C0 * δ⌋ : ℤ) : ℝ) + 1 ≤ (B : ℝ) := by
            have : (⌊C0 * δ⌋ : ℤ) + 1 ≤ B := by omega
            exact_mod_cast this
          linarith
        refine ⟨j, ?_, Finset.mem_Ioc.mpr ⟨hblo, hbhi⟩⟩
        rw [hFSdef, Finset.mem_filter]
        refine ⟨?_, by linarith⟩
        rw [dyadicExps, Finset.mem_filter, Finset.mem_range]
        have hjJ : j < J + 1 := by
          have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := by
            have : (2 : ℝ) ^ j ≤ 2 * N := by linarith
            linarith [le_trans this hJ]
          have : j ≤ J := by
            exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 hle
          omega
        refine ⟨hjJ, by linarith, by linarith⟩
  calc (∑ B ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, inner B)
      ≤ ∑ B ∈ ((Finset.Icc (1 : ℤ) B0) ∪ (Finset.Icc (1 : ℤ) ⌊C0 * δ⌋)
          ∪ (FS.biUnion (fun j => Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))))), inner B :=
        Finset.sum_le_sum_of_subset_of_nonneg cover (fun i _ _ => hinn i)
    _ ≤ ((∑ B ∈ Finset.Icc (1 : ℤ) B0, inner B) + (∑ B ∈ Finset.Icc (1 : ℤ) ⌊C0 * δ⌋, inner B))
          + ∑ B ∈ FS.biUnion (fun j => Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))), inner B := by
        refine le_trans (sum_union_le_of_nonneg _ _ inner hinn) ?_
        have := sum_union_le_of_nonneg (Finset.Icc (1 : ℤ) B0) (Finset.Icc (1 : ℤ) ⌊C0 * δ⌋) inner hinn
        linarith
    _ ≤ ((∑ B ∈ Finset.Icc (1 : ℤ) B0, inner B) + (∑ B ∈ Finset.Icc (1 : ℤ) ⌊C0 * δ⌋, inner B))
          + ∑ j ∈ FS, ∑ B ∈ Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)), inner B := by
        have := sum_biUnion_le_of_nonneg FS (fun j => Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))) inner hinn
        linarith
    _ = (∑ B ∈ Finset.Icc (1 : ℤ) B0, inner B)
          + (∑ B ∈ Finset.Icc (1 : ℤ) ⌊C0 * δ⌋, inner B)
          + ∑ j ∈ FS, ∑ B ∈ Finset.Ioc ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)), inner B := by ring

/-- **Lemma 10.2 (opposite-sign master sum bound).** Under the linear divisor
estimate and the Diophantine data of `α`, the master sum satisfies
`S_opp ≪_α δN(log N)²`. -/
theorem sopp_bound (hlin : LinearDivisorEstimate)
    (α : ℝ) (hα : 0 < α) (hαirr : Irrational α) (hdio : DiophApprox α) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N → 0 < δ →
      1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      Sopp α N δ ≤ C * δ * N * (Real.log N) ^ 2 := by
  obtain ⟨Cdy, Ndy, Hthr, hCdy, hNdy, hHthr, hdyb⟩ := dyadic_tail_bound hlin α hα hαirr hdio
  set B0 : ℤ := max 1 ⌈2 * Hthr⌉ with hB0def
  have hB01 : 1 ≤ B0 := le_max_left _ _
  have hB0H : 2 * Hthr ≤ (B0 : ℝ) := by
    have : (⌈2 * Hthr⌉ : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast le_max_right (1 : ℤ) ⌈2 * Hthr⌉
    exact le_trans (Int.le_ceil (2 * Hthr)) this
  obtain ⟨Cfin, Nfin, hCfin, hNfin, hfin⟩ := finite_B_bound α hα hαirr B0 hB01
  obtain ⟨Csm, Nsm, hCsm, hNsm, hsm⟩ := small_B_bound α hα (max 1 (2 * (3 / α))) (le_max_left _ _)
  refine ⟨Cfin + Csm + Cdy, max (max Nfin Nsm) (max Ndy 2), by positivity, by positivity, ?_⟩
  intro N δ hN hδ hδlo hδhi
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNfin' : Nfin ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNsm' : Nsm ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNdy' : Ndy ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 * N ≤ (2 : ℝ) ^ J := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * N)
    exact ⟨m, le_trans hm (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hcov := sopp_cover α hα N δ Hthr B0 J hN2 hδ hHthr hB0H hJ
  have e1 : SoppRange α N δ 1 B0 ≤ Cfin * δ * N * (Real.log N) ^ 2 := hfin N δ hNfin' hδ hδhi
  have e2 : SoppRange α N δ 1 ⌊(max 1 (2 * (3 / α))) * δ⌋ ≤ Csm * δ * N * (Real.log N) ^ 2 :=
    hsm N δ hNsm' hδ hδhi
  have e3 := hdyb N δ J hNdy' hδ hδlo hδhi
  calc Sopp α N δ
      ≤ SoppRange α N δ 1 B0 + SoppRange α N δ 1 ⌊(max 1 (2 * (3 / α))) * δ⌋
          + ∑ j ∈ (dyadicExps (3 / α) δ N J).filter (fun j => Hthr ≤ (2 : ℝ) ^ j),
              Sblock α N δ ((2 : ℝ) ^ j) := hcov
    _ ≤ Cfin * δ * N * (Real.log N) ^ 2 + Csm * δ * N * (Real.log N) ^ 2
          + Cdy * δ * N * (Real.log N) ^ 2 := by
        linarith [add_le_add (add_le_add e1 e2) e3]
    _ = (Cfin + Csm + Cdy) * δ * N * (Real.log N) ^ 2 := by ring

/-- **Lemma 10.2 (Opposite-sign contribution).** Under the linear divisor estimate
and the Diophantine data of `α`, the opposite-sign count is `≪_α δN(log N)²`. -/
theorem opp_sign_bound (hlin : LinearDivisorEstimate)
    (α : ℝ) (hα : 0 < α) (hαirr : Irrational α) (hdio : DiophApprox α) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N → 0 < δ →
      1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      (oppSignCount α N δ : ℝ) ≤ C * δ * N * (Real.log N) ^ 2 := by
  obtain ⟨C7, hC7, hparam⟩ := opp_param_bound α hα
  obtain ⟨C10, N0, hC10, hN0, hsopp⟩ := sopp_bound hlin α hα hαirr hdio
  refine ⟨C7 * C10, max N0 2, by positivity, by positivity, ?_⟩
  intro N δ hN hδ hδlo hδhi
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  calc (oppSignCount α N δ : ℝ)
      ≤ C7 * Sopp α N δ := hparam N δ hN2 hδ
    _ ≤ C7 * (C10 * δ * N * (Real.log N) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsopp N δ hN0' hδ hδlo hδhi) hC7.le
    _ = C7 * C10 * δ * N * (Real.log N) ^ 2 := by ring

end NearCollisions


/-! ## NCTheorem -/
open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace NearCollisions

open BilinearDivisor

/-!
# Theorem 1.1: near-collisions of shifted divisor products

This is the main theorem of the manuscript, proved up to the assumed linear
divisor estimate (Proposition 3.1, `LinearDivisorEstimate`).  The hypothesis on
`α` is that it is positive, irrational, and has finite irrationality exponent —
the latter expressed faithfully as the lower bound `hexp`
(`c₁ k^{-ρ} ≤ |kα - m|` for `ρ > 1`, all integers `m`, `k ≥ 1`).

`mainCount α N δ` is the number of quadruples `(m₁,m₂,n₁,n₂)` of positive
integers with `N < m₁m₂ ≤ 2N`, `N < n₁n₂ ≤ 2N`, and
`0 < |(m₁+α)(m₂+α) - (n₁+α)(n₂+α)| < δ`.  The conclusion is the bound
`mainCount α N δ ≤ C_α · δN(log N)²`, uniform for `(log N)^{-10} ≤ δ ≤ N/10`
(written here as `1 ≤ (log N)^{10}·δ` and `δ ≤ N/10`). -/
theorem main_theorem (hlin : LinearDivisorEstimate)
    (α : ℝ) (hα : 0 < α) (hαirr : Irrational α)
    (ρ c1 : ℝ) (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N →
      1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      (mainCount α N δ : ℝ) ≤ C * δ * N * (Real.log N) ^ 2 := by
  have hdio : DiophApprox α := diophApprox_of_finite_exponent α hα hαirr ρ c1 hρ hc1 hexp
  obtain ⟨Cs, Ns, hCs, hNs, hsame⟩ := same_sign_bound α hα hαirr
  obtain ⟨Co, No, hCo, hNo, hopp⟩ := opp_sign_bound hlin α hα hαirr hdio
  refine ⟨Cs + Co, max (max Ns No) 3, by positivity, by positivity, ?_⟩
  intro N δ hN hδlo hδhi
  have h3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNs' : Ns ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNo' : No ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hlogpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hpow : 0 < (Real.log N) ^ (10 : ℕ) := by positivity
  have hδ : 0 < δ := by
    by_contra h
    push_neg at h
    have := mul_nonpos_of_nonneg_of_nonpos hpow.le h
    linarith
  have hsplit : (mainCount α N δ : ℝ)
      ≤ (sameSignCount α N δ : ℝ) + (oppSignCount α N δ : ℝ) := by
    exact_mod_cast mainCount_le_split α N δ
  calc (mainCount α N δ : ℝ)
      ≤ (sameSignCount α N δ : ℝ) + (oppSignCount α N δ : ℝ) := hsplit
    _ ≤ Cs * δ * N * (Real.log N) ^ 2 + Co * δ * N * (Real.log N) ^ 2 :=
        add_le_add (hsame N δ hNs' hδ hδlo hδhi) (hopp N δ hNo' hδ hδlo hδhi)
    _ = (Cs + Co) * δ * N * (Real.log N) ^ 2 := by ring

end NearCollisions



/-! ## The analytic input: Shiu's theorem (1980) for `τ`, and Proposition 3.1 from it

The paper assumes Proposition 3.1 (`LinearDivisorEstimate`).  It is a theorem, a corollary
of Shiu's Brun-Titchmarsh theorem for multiplicative functions; `ShiuTau` below is that
theorem specialised to `τ`, and `linearDivisorEstimate_of_shiu` derives the paper's input
from it.
-/

namespace BilinearDivisor

/-- Shiu's theorem (P. Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*,
J. Reine Angew. Math. 313 (1980), 161–170, Theorem 1) specialised to `τ`, with the
summation set written as an arbitrary finite set of integers whose values `u n + v` lie in
the window `(x - y, x]`.  The full residue class `{n : x - y < u n + v ≤ x}` is the case
`I = {n : x - y < u n + v ≤ x}`, and every other admissible `I` gives a sub-sum, so this
is equivalent to Shiu's statement. -/
def ShiuTau : Prop :=
  ∀ (α β : ℝ), 0 < α → 0 < β → β < 1 / 2 → ∃ κ : ℝ, 0 < κ ∧
    ∀ (u v : ℤ) (x y : ℝ) (I : Finset ℤ),
      1 ≤ u → IsCoprime u v → 2 ≤ x → 0 < y → y ≤ x → x ^ α ≤ y →
      (u : ℝ) < y ^ (1 - β) →
      (∀ n ∈ I, 0 < u * n + v) →
      (∀ n ∈ I, x - y < ((u * n + v : ℤ) : ℝ) ∧ ((u * n + v : ℤ) : ℝ) ≤ x) →
      (∑ n ∈ I, (tau (u * n + v) : ℝ)) ≤ κ * (y / (u : ℝ)) * Real.log x

theorem linearDivisorEstimate_of_shiu (h : ShiuTau) : LinearDivisorEstimate := by
  intro δ hδ
  obtain ⟨δ₁, hδ₁, hδ₁le, hδ₁leδ⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 4 ∧ δ₁ ≤ δ :=
    ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hγ : 0 < δ₁ / 4 := by linarith
  have hγ2 : δ₁ / 4 < 1 / 2 := by linarith
  obtain ⟨κ, hκpos, hShiu⟩ := h (δ₁ / 4) (δ₁ / 4) hγ hγ hγ2
  obtain ⟨Cd, hCdpos, hCd⟩ := tau_le_rpow (δ₁ / 2) (by linarith)
  refine ⟨2 * (κ + Cd) + 2, by positivity, ?_⟩
  intro u v lo hi Y hu huv hY hbnd
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlog2Y : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huR0 : (0 : ℝ) < (u : ℝ) := by linarith
  have hYδ : (0 : ℝ) ≤ Y ^ δ := Real.rpow_nonneg hY0.le _
  have hKpos : (0 : ℝ) < 2 * (κ + Cd) + 2 := by positivity
  by_cases hle : lo ≤ hi
  · have hMcardZ : ((Finset.Icc lo hi).card : ℤ) = hi - lo + 1 := by
      rw [Int.card_Icc]
      have h0 : (0 : ℤ) ≤ hi + 1 - lo := by omega
      rw [Int.toNat_of_nonneg h0]
      ring
    have hMcard : ((Finset.Icc lo hi).card : ℝ) = ((hi - lo + 1 : ℤ) : ℝ) := by
      rw [← hMcardZ]
      push_cast
      ring
    by_cases hsmall : ((Finset.Icc lo hi).card : ℝ) ≤ Y ^ (δ₁ / 4) + 1
    · -- Case A: few terms; pointwise divisor bound
      have hterm : ∀ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ) ≤ Cd * Y ^ (δ₁ / 2) := by
        intro n hn
        obtain ⟨h1, h2⟩ := hbnd n hn
        have hpos : (0 : ℝ) < ((u * n + v : ℤ) : ℝ) := by linarith
        have hne : u * n + v ≠ 0 := by
          intro hc
          rw [hc] at hpos
          simp at hpos
        have h1' := hCd (u * n + v) hne
        rw [abs_of_nonneg hpos.le] at h1'
        exact le_trans h1' (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hpos.le h2 (by linarith)) hCdpos.le)
      have hsum : ∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ)
          ≤ ((Finset.Icc lo hi).card : ℝ) * (Cd * Y ^ (δ₁ / 2)) := by
        calc ∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ)
            ≤ ∑ _n ∈ Finset.Icc lo hi, Cd * Y ^ (δ₁ / 2) := Finset.sum_le_sum hterm
          _ = ((Finset.Icc lo hi).card : ℝ) * (Cd * Y ^ (δ₁ / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hYpow1 : Y ^ (δ₁ / 4) * Y ^ (δ₁ / 2) ≤ Y ^ δ := by
        rw [← Real.rpow_add hY0]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hY1 hδ₁leδ)
      have hYpow2 : Y ^ (δ₁ / 2) ≤ Y ^ δ :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hY1 hδ₁leδ)
      have hstep : (Y ^ (δ₁ / 4) + 1) * (Cd * Y ^ (δ₁ / 2)) ≤ 2 * Cd * Y ^ δ := by
        have hexp : (Y ^ (δ₁ / 4) + 1) * (Cd * Y ^ (δ₁ / 2))
            = Cd * (Y ^ (δ₁ / 4) * Y ^ (δ₁ / 2)) + Cd * Y ^ (δ₁ / 2) := by ring
        rw [hexp]
        nlinarith [hYpow1, hYpow2, hCdpos]
      have hmono : ((Finset.Icc lo hi).card : ℝ) * (Cd * Y ^ (δ₁ / 2))
          ≤ (Y ^ (δ₁ / 4) + 1) * (Cd * Y ^ (δ₁ / 2)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      have hfin : 2 * Cd * Y ^ δ
          ≤ (2 * (κ + Cd) + 2) * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ) := by
        have h1 : 2 * Cd ≤ 2 * (κ + Cd) + 2 := by nlinarith [hκpos]
        have h2 : Y ^ δ ≤ ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ := by
          have h3 : 0 ≤ ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) := by positivity
          linarith
        calc 2 * Cd * Y ^ δ ≤ (2 * (κ + Cd) + 2) * Y ^ δ :=
              mul_le_mul_of_nonneg_right h1 hYδ
          _ ≤ (2 * (κ + Cd) + 2) * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ) :=
              mul_le_mul_of_nonneg_left h2 hKpos.le
      linarith [hsum, hmono, hstep, hfin]
    · -- Case B: many terms; Shiu's theorem
      have hbig : Y ^ (δ₁ / 4) + 1 < ((Finset.Icc lo hi).card : ℝ) := not_le.mp hsmall
      have hcard1 : (1 : ℝ) < ((Finset.Icc lo hi).card : ℝ) := by
        have h0 : (0 : ℝ) ≤ Y ^ (δ₁ / 4) := Real.rpow_nonneg hY0.le _
        linarith
      have hMge1 : (1 : ℝ) ≤ ((hi - lo + 1 : ℤ) : ℝ) := by
        rw [← hMcard]
        linarith
      have hhilo : (0 : ℤ) < hi - lo := by
        have h2 : (1 : ℝ) < ((hi - lo + 1 : ℤ) : ℝ) := by rw [← hMcard]; exact hcard1
        have h3 : (1 : ℤ) < hi - lo + 1 := by exact_mod_cast h2
        omega
      have hhiloR : (0 : ℝ) < ((hi - lo : ℤ) : ℝ) := by exact_mod_cast hhilo
      set x : ℝ := ((u * hi + v : ℤ) : ℝ) with hxdef
      set y : ℝ := ((u * (hi - lo) : ℤ) : ℝ) + 1 with hydef
      have hxY : x ≤ Y := by
        have h1 := (hbnd hi (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩)).2
        simpa [x] using h1
      have hypos : (0 : ℝ) < y := by
        have h2 : (0 : ℤ) ≤ u * (hi - lo) :=
          Int.mul_nonneg (by omega) (by omega)
        have h3 : (0 : ℝ) ≤ ((u * (hi - lo) : ℤ) : ℝ) := by exact_mod_cast h2
        simp only [y]
        linarith
      have hyle : y ≤ x := by
        have h1 := (hbnd lo (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)).1
        have h4 : y = x - ((u * lo + v : ℤ) : ℝ) + 1 := by
          simp only [x, y]
          push_cast
          ring
        linarith
      have hyxY : y ≤ Y := le_trans hyle hxY
      have hycard : ((Finset.Icc lo hi).card : ℝ) ≤ y := by
        have h0 : ((hi - lo + 1 : ℤ) : ℝ) = ((hi - lo : ℤ) : ℝ) + 1 := by
          push_cast
          ring
        rw [hMcard, h0]
        have h1 : ((hi - lo : ℤ) : ℝ) ≤ (u : ℝ) * ((hi - lo : ℤ) : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right huR hhiloR.le
          simpa using h2
        have h3 : y = (u : ℝ) * ((hi - lo : ℤ) : ℝ) + 1 := by
          simp only [y]
          push_cast
          ring
        rw [h3]
        linarith
      have hnl_ge : y ^ (δ₁ / 4) ≤ ((hi - lo : ℤ) : ℝ) := by
        have h1 : y ^ (δ₁ / 4) ≤ Y ^ (δ₁ / 4) :=
          Real.rpow_le_rpow hypos.le hyxY (by linarith)
        have h2 : Y ^ (δ₁ / 4) < ((Finset.Icc lo hi).card : ℝ) - 1 := by linarith
        have h3 : ((Finset.Icc lo hi).card : ℝ) - 1 = ((hi - lo : ℤ) : ℝ) := by
          rw [hMcard]; push_cast; ring
        linarith
      have hu_lt : (u : ℝ) < y ^ (1 - δ₁ / 4) := by
        have hy1 : y - 1 = (u : ℝ) * ((hi - lo : ℤ) : ℝ) := by
          simp only [y]
          push_cast
          ring
        have hu_eq : (u : ℝ) = (y - 1) / ((hi - lo : ℤ) : ℝ) := by
          rw [hy1]
          field_simp
        have hstrict : (y - 1) / ((hi - lo : ℤ) : ℝ) < y / ((hi - lo : ℤ) : ℝ) :=
          div_lt_div_of_pos_right (by linarith) hhiloR
        have hmono : y / ((hi - lo : ℤ) : ℝ) ≤ y / y ^ (δ₁ / 4) :=
          div_le_div_of_nonneg_left hypos.le (Real.rpow_pos_of_pos hypos _) hnl_ge
        have hlt : (y - 1) / ((hi - lo : ℤ) : ℝ) < y / y ^ (δ₁ / 4) :=
          lt_of_lt_of_le hstrict hmono
        rw [hu_eq]
        have h2 : y / y ^ (δ₁ / 4) = y ^ (1 - δ₁ / 4) := by
          rw [Real.rpow_sub hypos, Real.rpow_one]
        rw [h2] at hlt
        exact hlt
      have hxge : x ^ (δ₁ / 4) ≤ y := by
        have h1 : Y ^ (δ₁ / 4) < y := by linarith [hbig, hycard]
        exact le_trans (Real.rpow_le_rpow (by linarith [hxY, hY0]) hxY (by linarith)) h1.le
      have hposn : ∀ n ∈ Finset.Icc lo hi, 0 < u * n + v := by
        intro n hn
        have h1 := (hbnd n hn).1
        have h2 : (0 : ℝ) < ((u * n + v : ℤ) : ℝ) := by linarith
        exact_mod_cast h2
      have hwindow : ∀ n ∈ Finset.Icc lo hi,
          x - y < ((u * n + v : ℤ) : ℝ) ∧ ((u * n + v : ℤ) : ℝ) ≤ x := by
        intro n hn
        obtain ⟨hnl, hnh⟩ := Finset.mem_Icc.mp hn
        constructor
        · have hxyeq : x - y = ((u * lo + v : ℤ) : ℝ) - 1 := by
            simp only [x, y]
            push_cast
            ring
          have h2 : ((u * lo + v : ℤ) : ℝ) ≤ ((u * n + v : ℤ) : ℝ) := by
            have h3 : u * lo ≤ u * n := Int.mul_le_mul_of_nonneg_left hnl (by omega)
            have h4 : u * lo + v ≤ u * n + v := by omega
            exact_mod_cast h4
          rw [hxyeq]
          linarith
        · have h3 : u * n ≤ u * hi := Int.mul_le_mul_of_nonneg_left hnh (by omega)
          have h4 : u * n + v ≤ u * hi + v := by omega
          have h5 : ((u * n + v : ℤ) : ℝ) ≤ ((u * hi + v : ℤ) : ℝ) := by exact_mod_cast h4
          simpa [x] using h5
      have hyu : y / (u : ℝ) ≤ ((hi - lo + 1 : ℤ) : ℝ) := by
        have h1 : y / (u : ℝ) = ((hi - lo : ℤ) : ℝ) + 1 / (u : ℝ) := by
          simp only [y]
          push_cast
          field_simp
        rw [h1]
        have h2 : 1 / (u : ℝ) ≤ 1 := by
          rw [div_le_one huR0]
          exact huR
        push_cast
        linarith
      by_cases hx2 : x < 2
      · -- all values are 1
        have hone : ∀ n ∈ Finset.Icc lo hi, u * n + v = 1 := by
          intro n hn
          have h1 : (1 : ℝ) ≤ ((u * n + v : ℤ) : ℝ) := (hbnd n hn).1
          have h3 : ((u * n + v : ℤ) : ℝ) < 2 := by
            have h4 := (hwindow n hn).2
            linarith
          have h5 : u * n + v < (2 : ℤ) := by exact_mod_cast h3
          have h6 : (1 : ℤ) ≤ u * n + v := by exact_mod_cast h1
          omega
        have hsum1 : ∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ)
            = ((Finset.Icc lo hi).card : ℝ) := by
          calc ∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ)
              = ∑ _n ∈ Finset.Icc lo hi, (1 : ℝ) := by
                apply Finset.sum_congr rfl
                intro n hn
                rw [hone n hn]
                simp [tau]
            _ = ((Finset.Icc lo hi).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hlog1 : (1 : ℝ) ≤ Real.log (2 * Y) := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          nlinarith [Real.exp_one_lt_d9]
        have hc0 : (0 : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by positivity
        have h1 : ((Finset.Icc lo hi).card : ℝ)
            ≤ ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) := by nlinarith
        have h3 : (1 : ℝ) ≤ 2 * (κ + Cd) + 2 := by nlinarith [hCdpos]
        have h4 : (0 : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) := by positivity
        have h2 : ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y)
            ≤ (2 * (κ + Cd) + 2) * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ) := by
          calc ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y)
              = 1 * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y)) := by ring
            _ ≤ (2 * (κ + Cd) + 2) * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y)) :=
                mul_le_mul_of_nonneg_right h3 h4
            _ ≤ (2 * (κ + Cd) + 2) * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ) := by
                apply mul_le_mul_of_nonneg_left _ hKpos.le
                linarith
        rw [hsum1]
        linarith
      · -- Shiu's theorem applies
        push_neg at hx2
        have hSh := hShiu u v x y (Finset.Icc lo hi) hu huv hx2 hypos hyle hxge hu_lt hposn hwindow
        have hlogmono : Real.log x ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) (by linarith)
        have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        have hstep1 : κ * (y / (u : ℝ)) * Real.log x
            ≤ κ * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y) := by
          have h1 : κ * (y / (u : ℝ)) ≤ κ * ((hi - lo + 1 : ℤ) : ℝ) :=
            mul_le_mul_of_nonneg_left hyu hκpos.le
          have h1' : (0 : ℝ) ≤ κ * (y / (u : ℝ)) := by positivity
          have h2 : κ * (y / (u : ℝ)) * Real.log x
              ≤ κ * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y) := by
            calc κ * (y / (u : ℝ)) * Real.log x
                ≤ κ * ((hi - lo + 1 : ℤ) : ℝ) * Real.log x :=
                  mul_le_mul_of_nonneg_right h1 hlogx0
              _ ≤ κ * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y) := by
                  apply mul_le_mul_of_nonneg_left hlogmono
                  have := hκpos.le
                  nlinarith [hMge1]
          exact h2
        have hstep2 : κ * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y)
            ≤ (2 * (κ + Cd) + 2) * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ) := by
          have h1 : κ ≤ 2 * (κ + Cd) + 2 := by nlinarith [hCdpos]
          have hMnn : (0 : ℝ) ≤ ((hi - lo + 1 : ℤ) : ℝ) := by linarith
          have h2 : κ * ((hi - lo + 1 : ℤ) : ℝ) ≤ (2 * (κ + Cd) + 2) * ((hi - lo + 1 : ℤ) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hMnn
          have h3 : κ * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y)
              ≤ (2 * (κ + Cd) + 2) * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y) :=
            mul_le_mul_of_nonneg_right h2 hlog2Y
          have h4 : ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y)
              ≤ ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ := by
            rw [hMcard]
            linarith
          calc κ * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y)
              ≤ (2 * (κ + Cd) + 2) * ((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y) := h3
            _ = (2 * (κ + Cd) + 2) * (((hi - lo + 1 : ℤ) : ℝ) * Real.log (2 * Y)) := by ring
            _ ≤ (2 * (κ + Cd) + 2) * (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ) :=
                mul_le_mul_of_nonneg_left h4 hKpos.le
        linarith [hSh, hstep1, hstep2]
  · -- empty interval
    have hempty : Finset.Icc lo hi = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    have hzero : ∑ n ∈ Finset.Icc lo hi, (tau (u * n + v) : ℝ) = 0 := by simp [hempty]
    have hcard0 : ((Finset.Icc lo hi).card : ℝ) = 0 := by simp [hempty]
    have hfin : (0 : ℝ) ≤ (2 * (κ + Cd) + 2) *
        (((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) + Y ^ δ) := by
      have h1 : (0 : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) * Real.log (2 * Y) := by rw [hcard0]; simp
      have h2 := hKpos
      nlinarith [hYδ]
    rw [hzero]
    exact hfin


end BilinearDivisor

namespace NearCollisions

open BilinearDivisor

/-- **Theorem 1.1**, with the paper's analytic input discharged to Shiu's theorem (1980). -/
theorem main_theorem_of_shiu (hshiu : ShiuTau)
    (α : ℝ) (hα : 0 < α) (hαirr : Irrational α)
    (ρ c1 : ℝ) (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    ∃ C N0 : ℝ, 0 < C ∧ 0 < N0 ∧ ∀ N δ : ℝ, N0 ≤ N →
      1 ≤ (Real.log N) ^ (10 : ℕ) * δ → δ ≤ N / 10 →
      (mainCount α N δ : ℝ) ≤ C * δ * N * (Real.log N) ^ 2 :=
  main_theorem (linearDivisorEstimate_of_shiu hshiu) α hα hαirr ρ c1 hρ hc1 hexp

end NearCollisions

/- Sanity checks (uncomment to re-verify the axiom footprint):

#print axioms NearCollisions.main_theorem
#print axioms NearCollisions.main_theorem_of_shiu
#print axioms BilinearDivisor.linearDivisorEstimate_of_shiu
-/

/-!
# Lemma 7 of Heap–Rodgers–Sahay, *Dirichlet polynomial arguments for the fourth moment of
# Hurwitz zeta*

> Lemma 7. For fixed `α` which has finite irrationality exponent and uniformly for
> `(log U)^{-100} ≪ c`, and `U ≥ 3`,
>   `∑_{n⋆₁n⋆₂ ≤ U, m⋆₁m⋆₂ ≤ U} 1(0 < |n⋆₁n⋆₂ − m⋆₁m⋆₂| < c) ≪ c U (log U)²`.

This is the near-collision count of `NearCollisions.main_theorem` (Theorem 1.1 of the
near-collisions paper) summed over dyadic windows: for a pair with both shifted products `≤ U`
and `0 < |difference| < c`, the two products lie in a bounded number of dyadic windows
`(N, 2N]` with `N ≤ U`, and `mainCount α N c` counts exactly such pairs whose *plain* products
lie in `(N, 2N]`.  Since `α > 0`, the shifted and plain products differ by a bounded factor.

**Two deviations from the paper, both documented:**
* the range of `c` is `c ≥ (log U)^{-10}` rather than `(log U)^{-100}` — Theorem 1.1 requires
  `δ ≥ (log N)^{-10}`, and monotonicity in `δ` gives no information below that threshold.  The
  application (Proposition 9) uses `c ≍ √δ` with `δ ≫ (log T)^{-1/2}`, so `c ≫ (log T)^{-1/4}`
  and the weaker hypothesis suffices there;
* indices are taken `≥ 1` (as in `mainCount`), not `≥ 0` as in the paper's standing convention.
-/

namespace Dirichlet4

open scoped BigOperators

/-- `n⋆ = n + α`. -/
noncomputable def nStar (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) + α

/-- The quantity counted by Lemma 7: pairs of factorizations `(n₁,n₂)`, `(m₁,m₂)` of positive
integers with both shifted products `≤ U` and `0 < |n⋆₁n⋆₂ − m⋆₁m⋆₂| < c`. -/
noncomputable def lem7Count (α U c : ℝ) : ℕ :=
  let box : Finset ℕ := Finset.Icc 1 ⌊U / α⌋₊
  (((box ×ˢ box) ×ˢ (box ×ˢ box)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      nStar α q.1.1 * nStar α q.1.2 ≤ U ∧
      nStar α q.2.1 * nStar α q.2.2 ≤ U ∧
      0 < |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| ∧
      |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| < c)).card

/-! ### The missing input: near-collisions of shifted products in a window

The formalized Theorem 1.1 (`NearCollisions.main_theorem_of_shiu`) counts near-collisions whose
*plain* products `m₁m₂`, `n₁n₂` both lie in the SAME dyadic window `(N, 2N]`.  That is strictly
weaker than what Lemma 7 needs: a compiled witness (`α = √2`, `c = 1/2`,
`(n₁,n₂) = (1,100)`, `(m₁,m₂) = (10,20)`) has shifted products `102 + 101√2 = 244.836` and
`202 + 30√2 = 244.426`, differing by `|100 − 71√2| = 0.409 < 1/2` with both `≤ 250`, while the
plain products are `100` and `200`, which lie in NO common window `(N, 2N]` (that would need
`max/2 ≤ N < min`, i.e. `100 ≤ N < 100`).  So no sum of `mainCount` terms bounds `lem7Count`.

What is needed is the shifted-product form of the near-collision estimate,
stated for windows of ratio `4` and arbitrary real `M` (the proof of the near-collision theorem
does not use dyadicity, only that the two products are comparable).  We take it as an explicit
hypothesis, exactly as Shiu's bound and Vaughan's lemma are taken. -/

/-- Near-collisions of shifted products inside the window `(M, 4M]`. -/
noncomputable def shiftedCount (α M δ : ℝ) : ℕ :=
  let box : Finset ℕ := Finset.Icc 1 ⌊4 * M / α⌋₊
  (((box ×ˢ box) ×ˢ (box ×ˢ box)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      M < nStar α q.1.1 * nStar α q.1.2 ∧ nStar α q.1.1 * nStar α q.1.2 ≤ 4 * M ∧
      M < nStar α q.2.1 * nStar α q.2.2 ∧ nStar α q.2.1 * nStar α q.2.2 ≤ 4 * M ∧
      0 < |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| ∧
      |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| < δ)).card

/-- **The near-collision input for Lemma 7** (in the
window form and generality the proof below needs): for every `α > 0`, every `M ≥ 1` and every
`δ > 0`, the number of pairs of factorizations whose shifted products both lie in `(M, 4M]` and
differ by less than `δ` is at most `C δ M (log M)²`. -/
def ShiftedNearColl (C : ℝ) : Prop :=
  0 < C ∧ ∀ (α : ℝ), 0 < α → ∀ M δ : ℝ, 1 ≤ M → 0 < δ →
    (shiftedCount α M δ : ℝ) ≤ C * δ * M * (Real.log M) ^ 2

/-- The paper's claim, verbatim (range `(log U)^{-100}`, indices `≥ 0`), for reference; it is
not proved here in this range — see `lemma7` for what is. -/
def lemma7_statement : Prop :=
  ∀ (α : ℝ), 0 < α → Irrational α →
    (∃ (ρ c1 : ℝ), 1 < ρ ∧ 0 < c1 ∧
      ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) →
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
      (Real.log U) ^ (-(100 : ℝ)) ≤ c →
        (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2

end Dirichlet4


-- ===== net covering (NetCover) =====

/-
# Dyadic net covering, and the sharp status of the "window reduction" for Lemma 7

Context.  `NearCollisions.mainCount α N δ` (the counting quantity of Theorem 1.1) counts
quadruples whose *two* plain products `m₁m₂`, `n₁n₂` both lie in the **single** interval
`(N, 2N]`.  Lemma 7 of Heap–Rodgers–Sahay counts quadruples whose *shifted* products
`n⋆₁n⋆₂ = (n₁+α)(n₂+α)` and `m⋆₁m⋆₂` are both `≤ U` and differ by less than `c`.  The natural
reduction ("put the two plain products in a bounded number of dyadic windows") runs into the
fact that a single ratio-`2` window can contain both products only if the products are in the
same window — which they need not be (`no_common_window`, `not_common_window_100_200` below).

The correct covering device is a **net**: for any ratio bound `R < 2` the family of ratio-`2`
windows with bases `2^(m/J)`, `m ∈ ℤ` (equivalently the `J` dyadic nets `t_j · 2^k`,
`t_j = 2^(j/J)`) contains a common window for *every* pair of positive reals with ratio `< 2`.
`exists_net_base` proves this with the explicit `J` (`exists_J`).

Consequence recorded here (`plain_lt_of_shifted`): if `α > 0` then for a quadruple of positive
integers with `|n⋆₁n⋆₂ - m⋆₁m⋆₂| < c` and `n₁n₂ ≤ m₁m₂` one has
`m₁m₂ < (1+α)·n₁n₂ + α + α² + c`, so the plain-product ratio is `< 2` as soon as `α < 1` and
`n₁n₂` is large.  (For `α > 1` the ratio can exceed `2`; see `ratio_not_covered`.)
-/

namespace NetCover

/-! ## 1. Multiples of `1/J` in a long enough interval -/

/-- A half-open interval of length `> 1/J` contains a multiple of `1/J`. -/
theorem exists_int_div_mem {J : ℕ} (hJ : 0 < J) {a b : ℝ} (h : a + 1 / (J : ℝ) < b) :
    ∃ m : ℤ, a ≤ (m : ℝ) / (J : ℝ) ∧ (m : ℝ) / (J : ℝ) < b := by
  have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  refine ⟨⌈a * (J : ℝ)⌉, ?_, ?_⟩
  · rw [le_div_iff₀ hJ']
    simpa using Int.le_ceil (a * (J : ℝ))
  · rw [div_lt_iff₀ hJ']
    have h1 : ((⌈a * (J : ℝ)⌉ : ℤ) : ℝ) < a * (J : ℝ) + 1 := Int.ceil_lt_add_one _
    have h2 : a * (J : ℝ) + 1 < b * (J : ℝ) := by
      have hm := mul_lt_mul_of_pos_right h hJ'
      have hsimp : (a + 1 / (J : ℝ)) * (J : ℝ) = a * (J : ℝ) + 1 := by
        field_simp
      linarith
    linarith

/-! ## 2. The covering lemma -/

/-- **Net covering.**  Let `1 < R`, let `J ≥ 1` with `1/J < 1 - log₂ R`, and let `0 < x ≤ y`
with `y ≤ R x`.  Then some base `b = 2^(m/J)` (`m ∈ ℤ`) satisfies `b < x` and `y ≤ 2b`, i.e.
`x` and `y` both lie in the ratio-`2` window `(b, 2b]` of the net. -/
theorem exists_net_base {R x y : ℝ} (hR : 1 < R) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ R * x) {J : ℕ} (hJ : 0 < J) (hJl : 1 / (J : ℝ) < 1 - Real.logb 2 R) :
    ∃ m : ℤ, (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) < x ∧
      y ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h20 : (0 : ℝ) < 2 := by norm_num
  have h21 : (2 : ℝ) ≠ 1 := by norm_num
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hR0 : 0 < R := by linarith
  have hlog : Real.logb 2 y ≤ Real.logb 2 R + Real.logb 2 x := by
    have h1 : Real.logb 2 y ≤ Real.logb 2 (R * x) := by
      rw [Real.logb_le_logb h2 hy0 (mul_pos hR0 hx)]
      exact hy
    rwa [Real.logb_mul (ne_of_gt hR0) (ne_of_gt hx)] at h1
  have hlen : (Real.logb 2 y - 1) + 1 / (J : ℝ) < Real.logb 2 x := by linarith
  obtain ⟨m, hm1, hm2⟩ :=
    exists_int_div_mem hJ (a := Real.logb 2 y - 1) (b := Real.logb 2 x) hlen
  refine ⟨m, ?_, ?_⟩
  · have hlt : (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) < (2 : ℝ) ^ Real.logb 2 x :=
      (Real.rpow_lt_rpow_left_iff h2).mpr hm2
    rwa [Real.rpow_logb h20 h21 hx] at hlt
  · have hle : (2 : ℝ) ^ Real.logb 2 y ≤ (2 : ℝ) ^ ((m : ℝ) / (J : ℝ) + 1) :=
      (Real.rpow_le_rpow_left_iff h2).mpr (by linarith)
    have hsplit : (2 : ℝ) ^ ((m : ℝ) / (J : ℝ) + 1) = 2 * (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := by
      rw [Real.rpow_add h20, Real.rpow_one]
      ring
    calc y = (2 : ℝ) ^ Real.logb 2 y := by
          rw [Real.rpow_logb h20 h21 hy0]
      _ ≤ (2 : ℝ) ^ ((m : ℝ) / (J : ℝ) + 1) := hle
      _ = 2 * (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := hsplit

/-- Existence of the net fineness `J` for any `R < 2`. -/
theorem exists_J {R : ℝ} (hR : 1 < R) (hR2 : R < 2) :
    ∃ J : ℕ, 0 < J ∧ 1 / (J : ℝ) < 1 - Real.logb 2 R := by
  have h22 : Real.logb 2 2 = 1 := by
    rw [Real.logb]
    exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  have hpos : 0 < 1 - Real.logb 2 R := by
    have hlt : Real.logb 2 R < 1 := by
      have h := Real.logb_lt_logb (b := 2) (x := R) (y := 2) (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < R) hR2
      rwa [h22] at h
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hpos
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rwa [hcast] at hn

/-! ## 3. A single net cannot do it -/

/-- A single ratio-`2` window cannot contain both `x` and `y` when `2x ≤ y`. -/
theorem no_common_window {x y N : ℝ} (h : 2 * x ≤ y) (hN : N < x) (hyN : y ≤ 2 * N) : False := by
  linarith

/-- Explicit failure for a single net: `100` and `200` lie in no common `(N, 2N]`. -/
theorem not_common_window_100_200 :
    ¬ ∃ N : ℝ, N < 100 ∧ (100 : ℝ) ≤ 2 * N ∧ N < 200 ∧ (200 : ℝ) ≤ 2 * N := by
  rintro ⟨N, h1, h2, h3, h4⟩
  exact no_common_window (by norm_num) h1 h4

/-! ## 4. Sharp ratio bound for near-collision quadruples -/

/-- For positive integers `n₁,n₂` one has `n₁ + n₂ ≤ n₁n₂ + 1`. -/
theorem add_le_mul_add_one {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) : n1 + n2 ≤ n1 * n2 + 1 := by
  have h : 1 ≤ n1 * n2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  nlinarith [Nat.mul_pos (by omega : 0 < n1) (by omega : 0 < n2)]

/-- The shifted product expands as `(n₁+α)(n₂+α) = n₁n₂ + α(n₁+n₂) + α²`. -/
theorem shifted_eq (α : ℝ) (n1 n2 : ℕ) :
    ((n1 : ℝ) + α) * ((n2 : ℝ) + α)
      = (n1 : ℝ) * (n2 : ℝ) + α * ((n1 : ℝ) + (n2 : ℝ)) + α ^ 2 := by
  ring

/-- **Ratio bound.**  If `α > 0` and a quadruple of positive integers has
`|n⋆₁n⋆₂ - m⋆₁m⋆₂| < c` with `n₁n₂ ≤ m₁m₂`, then
`m₁m₂ < (1+α) n₁n₂ + α + α² + c`. -/
theorem plain_lt_of_shifted {α c : ℝ} (hα : 0 < α) {n1 n2 m1 m2 : ℕ}
    (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (h : |((m1 : ℝ) + α) * ((m2 : ℝ) + α) - ((n1 : ℝ) + α) * ((n2 : ℝ) + α)| < c) :
    (m1 : ℝ) * (m2 : ℝ) < (1 + α) * ((n1 : ℝ) * (n2 : ℝ)) + α + α ^ 2 + c := by
  have hsum : ((n1 : ℝ) + (n2 : ℝ)) ≤ (n1 : ℝ) * (n2 : ℝ) + 1 := by
    have := add_le_mul_add_one h1 h2
    exact_mod_cast this
  have hp : ((n1 : ℝ) + α) * ((n2 : ℝ) + α)
      = (n1 : ℝ) * (n2 : ℝ) + α * ((n1 : ℝ) + (n2 : ℝ)) + α ^ 2 := shifted_eq α n1 n2
  have hq : ((m1 : ℝ) + α) * ((m2 : ℝ) + α)
      = (m1 : ℝ) * (m2 : ℝ) + α * ((m1 : ℝ) + (m2 : ℝ)) + α ^ 2 := shifted_eq α m1 m2
  have hmnonneg : (0 : ℝ) ≤ (m1 : ℝ) + (m2 : ℝ) := by positivity
  have hqa : (m1 : ℝ) * (m2 : ℝ) ≤ ((m1 : ℝ) + α) * ((m2 : ℝ) + α) := by
    rw [hq]; nlinarith
  have ha : |((m1 : ℝ) + α) * ((m2 : ℝ) + α) - ((n1 : ℝ) + α) * ((n2 : ℝ) + α)| < c := h
  have hc := abs_lt.1 ha
  have hpbound : ((n1 : ℝ) + α) * ((n2 : ℝ) + α) ≤ (1 + α) * ((n1 : ℝ) * (n2 : ℝ)) + α + α ^ 2 := by
    rw [hp]
    nlinarith
  linarith [hc.2, hqa, hpbound]

/-- Consequently, `2 n₁n₂ ≤ m₁m₂` is impossible for a near-collision quadruple as soon as
`α + α² + c < (1 - α) n₁n₂` (which itself forces `α < 1`).  So for `α < 1` the plain-product
ratio of a near-collision quadruple with `n₁n₂` large is `< 2`, which is exactly the range in
which a ratio-`2` net can cover both products. -/
theorem not_two_mul_of_shifted {α c : ℝ} (hα : 0 < α) {n1 n2 m1 m2 : ℕ}
    (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (h : |((m1 : ℝ) + α) * ((m2 : ℝ) + α) - ((n1 : ℝ) + α) * ((n2 : ℝ) + α)| < c)
    (hbig : α + α ^ 2 + c < (1 - α) * ((n1 : ℝ) * (n2 : ℝ))) :
    ¬ (2 * ((n1 : ℝ) * (n2 : ℝ)) ≤ (m1 : ℝ) * (m2 : ℝ)) := by
  have := plain_lt_of_shifted hα h1 h2 h
  intro hcon
  nlinarith

/-! ## 5. Usable form: the window shape that `NearCollisions.quadPred` consumes -/

/-- **Net window in `quadPred` shape.**  For `1 < R < 2`, `J` as above, and positive integers
`n₁,n₂,m₁,m₂` with `p = n₁n₂ ≤ q = m₁m₂ ≤ R p`, there is a real window base `N > 0` with
`N < p`, `p ≤ 2N`, `N < q`, `q ≤ 2N` — i.e. both plain products lie in `(N, 2N]`, so the
quadruple is counted by `mainCount α N δ` whenever `0 < |shifted difference| < δ`. -/
theorem net_window_of_products {R : ℝ} (hR : 1 < R) {J : ℕ} (hJ : 0 < J)
    (hJl : 1 / (J : ℝ) < 1 - Real.logb 2 R) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : (q : ℝ) ≤ R * (p : ℝ)) :
    ∃ N : ℝ, 0 < N ∧ N < (p : ℝ) ∧ (p : ℝ) ≤ 2 * N ∧ N < (q : ℝ) ∧ (q : ℝ) ≤ 2 * N := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  obtain ⟨m, h1, h2⟩ := exists_net_base hR hp0 hpq' hq hJ hJl
  refine ⟨(2 : ℝ) ^ ((m : ℝ) / (J : ℝ)), by positivity, h1, ?_, lt_of_lt_of_le h1 hpq', h2⟩
  linarith

/-- **Packaged usable form.**  For `α ∈ (0,1)`, if every plain product under consideration is at
least `p₀ > 0` with `1 + α + (α + α² + c)/p₀ < 2`, then a near-collision quadruple of positive
integers (shifted products differing by `< c`, with the smaller plain product `≥ p₀`) always has
both plain products in one member of the ratio-`2` net of fineness `J`, i.e. it is counted by
`mainCount` at the real window base `N` produced here.  This is what replaces the (incorrect)
"bounded number of dyadic windows" step: for `α ≥ 1` no such bound holds
(`ratio_two_witness`). -/
theorem net_window_of_quadruple {α c p₀ : ℝ} (hα : 0 < α) (hp₀ : 0 < p₀)
    {J : ℕ} (hJ : 0 < J)
    (hJl : 1 / (J : ℝ) < 1 - Real.logb 2 (1 + α + (α + α ^ 2 + c) / p₀))
    {n1 n2 m1 m2 : ℕ} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (hp : p₀ ≤ (n1 : ℝ) * (n2 : ℝ)) (hle : (n1 : ℝ) * (n2 : ℝ) ≤ (m1 : ℝ) * (m2 : ℝ))
    (h : |((m1 : ℝ) + α) * ((m2 : ℝ) + α) - ((n1 : ℝ) + α) * ((n2 : ℝ) + α)| < c) :
    ∃ N : ℝ, 0 < N ∧ N < (n1 : ℝ) * (n2 : ℝ) ∧ (n1 : ℝ) * (n2 : ℝ) ≤ 2 * N ∧
      N < (m1 : ℝ) * (m2 : ℝ) ∧ (m1 : ℝ) * (m2 : ℝ) ≤ 2 * N := by
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg _) h
  have hw : 0 < α + α ^ 2 + c := by nlinarith [sq_nonneg α]
  have hpn : 0 < (n1 : ℝ) * (n2 : ℝ) := by
    have : 0 < n1 * n2 := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hlt := plain_lt_of_shifted hα h1 h2 h
  have hstep : α + α ^ 2 + c ≤ ((n1 : ℝ) * (n2 : ℝ)) * ((α + α ^ 2 + c) / p₀) := by
    have hmul : (α + α ^ 2 + c) * p₀ ≤ (α + α ^ 2 + c) * ((n1 : ℝ) * (n2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hp (le_of_lt hw)
    have h1' : α + α ^ 2 + c ≤ (((n1 : ℝ) * (n2 : ℝ)) * (α + α ^ 2 + c)) / p₀ := by
      rw [le_div_iff₀ hp₀]
      linarith
    calc α + α ^ 2 + c ≤ (((n1 : ℝ) * (n2 : ℝ)) * (α + α ^ 2 + c)) / p₀ := h1'
      _ = ((n1 : ℝ) * (n2 : ℝ)) * ((α + α ^ 2 + c) / p₀) := by ring
  have hr : (m1 : ℝ) * (m2 : ℝ)
      ≤ (1 + α + (α + α ^ 2 + c) / p₀) * ((n1 : ℝ) * (n2 : ℝ)) := by
    have hexp : (1 + α + (α + α ^ 2 + c) / p₀) * ((n1 : ℝ) * (n2 : ℝ))
        = (1 + α) * ((n1 : ℝ) * (n2 : ℝ))
          + ((n1 : ℝ) * (n2 : ℝ)) * ((α + α ^ 2 + c) / p₀) := by ring
    linarith [hlt, hstep, hexp.le, hexp.ge]
  have hR : (1 : ℝ) < 1 + α + (α + α ^ 2 + c) / p₀ := by
    have : 0 < (α + α ^ 2 + c) / p₀ := div_pos hw hp₀
    linarith
  have hpq : n1 * n2 ≤ m1 * m2 := by exact_mod_cast hle
  have hpne : 0 < n1 * n2 := Nat.mul_pos (by omega) (by omega)
  have hr' : ((m1 * m2 : ℕ) : ℝ)
      ≤ (1 + α + (α + α ^ 2 + c) / p₀) * ((n1 * n2 : ℕ) : ℝ) := by
    push_cast
    exact hr
  obtain ⟨N, hN0, hN1, hN2, hN3, hN4⟩ := net_window_of_products hR hJ hJl hpne hpq hr'
  refine ⟨N, hN0, ?_, ?_, ?_, ?_⟩
  · push_cast at hN1 ⊢; exact hN1
  · push_cast at hN2 ⊢; exact hN2
  · push_cast at hN3 ⊢; exact hN3
  · push_cast at hN4 ⊢; exact hN4

/-! ## 6. `α > 1` breaks any single-window reduction -/

/-- `100 - 71√2` lies within `1/2` of `0`. -/
theorem sqrt2_approx : |(100 : ℝ) - 71 * Real.sqrt 2| < 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [abs_lt]
  constructor <;> nlinarith

/-- The shifted-product difference for `α = √2`, `(n₁,n₂) = (1,100)`, `(m₁,m₂) = (10,20)`
is `100 - 71√2`. -/
theorem ratio_two_witness_diff :
    ((10 : ℝ) + Real.sqrt 2) * ((20 : ℝ) + Real.sqrt 2)
      - ((1 : ℝ) + Real.sqrt 2) * ((100 : ℝ) + Real.sqrt 2) = 100 - 71 * Real.sqrt 2 := by
  ring

/-- The same quadruple satisfies the size constraints of `lem7Count α U c` for `α = √2`,
`U = 250`. -/
theorem ratio_two_witness_box :
    ((1 : ℝ) + Real.sqrt 2) * ((100 : ℝ) + Real.sqrt 2) ≤ 250 ∧
      ((10 : ℝ) + Real.sqrt 2) * ((20 : ℝ) + Real.sqrt 2) ≤ 250 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- **No single dyadic window contains this genuine near-collision quadruple.**  With `α = √2`,
the quadruple `(n₁,n₂) = (1,100)`, `(m₁,m₂) = (10,20)` has shifted products `102 + 101√2` and
`202 + 30√2`, both `≤ 250`, differing in modulus by `< 1/2`, while its plain products `100` and
`200` admit no common `(N, 2N]`.  Hence (for `U = 250`, `c = 1/2`) this quadruple is counted by
`lem7Count` but by no `mainCount α N c`, so the reduction to `mainCount` cannot use a single
family of ratio-`2` windows when `α > 1`. -/
theorem ratio_two_witness :
    |((10 : ℝ) + Real.sqrt 2) * ((20 : ℝ) + Real.sqrt 2)
        - ((1 : ℝ) + Real.sqrt 2) * ((100 : ℝ) + Real.sqrt 2)| < 1 / 2 ∧
      2 * ((1 : ℝ) * 100) ≤ (10 : ℝ) * 20 ∧
      ¬ ∃ N : ℝ, N < (1 : ℝ) * 100 ∧ (1 : ℝ) * 100 ≤ 2 * N ∧ N < (10 : ℝ) * 20 ∧
        (10 : ℝ) * 20 ≤ 2 * N := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [ratio_two_witness_diff]
    exact sqrt2_approx
  · rintro ⟨N, h1, h2, h3, h4⟩
    exact no_common_window (by norm_num) h1 h4

/-! ## 7. Summing a net of windows -/

/-- `∑_{k ≤ K} b·2^k = b(2^{K+1} - 1)`. -/
theorem sum_range_mul_pow_two (b : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), b * (2 : ℝ) ^ k = b * ((2 : ℝ) ^ (K + 1) - 1) := by
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

/-- **Geometric bound with logarithmic weights.**  For `b ≥ 1` the sum of `N log²N` over the
window bases `N = b·2^k`, `k ≤ K`, is dominated by twice its top term — which is what turns a
per-window bound `≪ δ N (log N)²` into a bound `≪ δ U (log U)²` for the whole net. -/
theorem geom_log_sq_bound {b : ℝ} (hb : 1 ≤ b) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (b * (2 : ℝ) ^ k) * (Real.log (b * (2 : ℝ) ^ k)) ^ 2
      ≤ 2 * (b * (2 : ℝ) ^ K) * (Real.log (b * (2 : ℝ) ^ K)) ^ 2 := by
  have hbK1 : (1 : ℝ) ≤ b * (2 : ℝ) ^ K := by
    have h : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    nlinarith
  have hstep : ∀ k ∈ Finset.range (K + 1),
      (b * (2 : ℝ) ^ k) * (Real.log (b * (2 : ℝ) ^ k)) ^ 2
        ≤ (b * (2 : ℝ) ^ k) * (Real.log (b * (2 : ℝ) ^ K)) ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkK : k ≤ K := by omega
    have hpos : (0 : ℝ) < b * (2 : ℝ) ^ k := by positivity
    have hle : b * (2 : ℝ) ^ k ≤ b * (2 : ℝ) ^ K := by
      have hpk := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkK
      nlinarith
    have hlogle : Real.log (b * (2 : ℝ) ^ k) ≤ Real.log (b * (2 : ℝ) ^ K) :=
      Real.log_le_log hpos hle
    have h1 : (1 : ℝ) ≤ b * (2 : ℝ) ^ k := by
      have h : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hlog0 : 0 ≤ Real.log (b * (2 : ℝ) ^ k) := Real.log_nonneg h1
    have hlogK : 0 ≤ Real.log (b * (2 : ℝ) ^ K) := Real.log_nonneg hbK1
    have hsq : (Real.log (b * (2 : ℝ) ^ k)) ^ 2 ≤ (Real.log (b * (2 : ℝ) ^ K)) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq (le_of_lt hpos)
  calc ∑ k ∈ Finset.range (K + 1), (b * (2 : ℝ) ^ k) * (Real.log (b * (2 : ℝ) ^ k)) ^ 2
      ≤ ∑ k ∈ Finset.range (K + 1), (b * (2 : ℝ) ^ k) * (Real.log (b * (2 : ℝ) ^ K)) ^ 2 :=
        Finset.sum_le_sum hstep
    _ = (Real.log (b * (2 : ℝ) ^ K)) ^ 2 * ∑ k ∈ Finset.range (K + 1), (b * (2 : ℝ) ^ k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = (Real.log (b * (2 : ℝ) ^ K)) ^ 2 * (b * ((2 : ℝ) ^ (K + 1) - 1)) := by
        rw [sum_range_mul_pow_two]
    _ ≤ 2 * (b * (2 : ℝ) ^ K) * (Real.log (b * (2 : ℝ) ^ K)) ^ 2 := by
        have h2 : (2 : ℝ) ^ (K + 1) - 1 ≤ 2 * (2 : ℝ) ^ K := by
          rw [pow_succ]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity]
        have hb0 : 0 ≤ b := by linarith
        have hL : 0 ≤ (Real.log (b * (2 : ℝ) ^ K)) ^ 2 := sq_nonneg _
        have h3 : b * ((2 : ℝ) ^ (K + 1) - 1) ≤ 2 * (b * (2 : ℝ) ^ K) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h3 hL]

end NetCover

#print axioms NetCover.exists_int_div_mem
#print axioms NetCover.exists_net_base
#print axioms NetCover.exists_J
#print axioms NetCover.no_common_window
#print axioms NetCover.not_common_window_100_200
#print axioms NetCover.plain_lt_of_shifted
#print axioms NetCover.not_two_mul_of_shifted
#print axioms NetCover.net_window_of_products
#print axioms NetCover.net_window_of_quadruple
#print axioms NetCover.sqrt2_approx
#print axioms NetCover.ratio_two_witness_diff
#print axioms NetCover.ratio_two_witness_box
#print axioms NetCover.ratio_two_witness
#print axioms NetCover.sum_range_mul_pow_two
#print axioms NetCover.geom_log_sq_bound


-- ===== counting lemmas for Lemma 7 (Dirichlet4) =====


open Finset
namespace Dirichlet4

/-! ## Reformulation of `lem7Count` as the cardinality of an explicit set -/

/-- The summation box of `lem7Count`. -/
noncomputable def L7box (α U : ℝ) : Finset ℕ := Finset.Icc 1 ⌊U / α⌋₊

/-- The membership predicate of `lem7Count`. -/
def L7pred (α U c : ℝ) (q : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  nStar α q.1.1 * nStar α q.1.2 ≤ U ∧
  nStar α q.2.1 * nStar α q.2.2 ≤ U ∧
  0 < |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| ∧
  |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| < c

/-- The finite set whose cardinality is `lem7Count α U c`. -/
noncomputable def L7set (α U c : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := by
  classical
  exact ((L7box α U ×ˢ L7box α U) ×ˢ (L7box α U ×ˢ L7box α U)).filter (L7pred α U c)

theorem lem7Count_eq (α U c : ℝ) : lem7Count α U c = (L7set α U c).card := by
  simp only [lem7Count, L7set, L7box]
  congr 1
  ext q
  simp only [Finset.mem_filter, L7pred]

theorem L7set_spec {α U c : ℝ} {q : (ℕ × ℕ) × (ℕ × ℕ)} (h : q ∈ L7set α U c) :
    nStar α q.1.1 * nStar α q.1.2 ≤ U ∧
    nStar α q.2.1 * nStar α q.2.2 ≤ U ∧
    0 < |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| ∧
    |nStar α q.1.1 * nStar α q.1.2 - nStar α q.2.1 * nStar α q.2.2| < c := by
  simp only [L7set, Finset.mem_filter] at h
  exact h.2

theorem L7set_coords {α U c : ℝ} {q : (ℕ × ℕ) × (ℕ × ℕ)} (h : q ∈ L7set α U c) :
    1 ≤ q.1.1 ∧ 1 ≤ q.1.2 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2 := by
  simp only [L7set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, L7box] at h
  exact ⟨h.1.1.1.1, h.1.1.2.1, h.1.2.1.1, h.1.2.2.1⟩

/-! ## Symmetry: we may assume the first plain product is the smaller one -/

/-- Swap the two factorizations. -/
def swapQ (q : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) := (q.2, q.1)

theorem swapQ_injective : Function.Injective swapQ := by
  intro a b h
  simp only [swapQ, Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

theorem L7pred_swap_iff (α U c : ℝ) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
    L7pred α U c (swapQ q) ↔ L7pred α U c q := by
  unfold L7pred swapQ
  simp only
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, by rwa [abs_sub_comm] at h3, by rwa [abs_sub_comm] at h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩

theorem L7set_swap_mem {α U c : ℝ} {q : (ℕ × ℕ) × (ℕ × ℕ)} (h : q ∈ L7set α U c) :
    swapQ q ∈ L7set α U c := by
  simp only [L7set, Finset.mem_filter, Finset.mem_product] at h ⊢
  exact ⟨⟨h.1.2, h.1.1⟩, (L7pred_swap_iff α U c q).2 h.2⟩

/-- `lem7Count` is at most twice the number of counted quadruples whose first plain
product is the smaller one. -/
theorem lem7Count_le_two_mul_card (α U c : ℝ) :
    lem7Count α U c ≤
      2 * ((L7set α U c).filter (fun q => q.1.1 * q.1.2 ≤ q.2.1 * q.2.2)).card := by
  classical
  rw [lem7Count_eq]
  set S := L7set α U c
  set S1 := S.filter (fun q => q.1.1 * q.1.2 ≤ q.2.1 * q.2.2)
  set S2 := S.filter (fun q => ¬ q.1.1 * q.1.2 ≤ q.2.1 * q.2.2)
  have hunion : S1 ∪ S2 = S := by
    rw [Finset.filter_union_filter_not_eq]
  have h1 : S.card ≤ S1.card + S2.card := by
    rw [← hunion]; exact Finset.card_union_le _ _
  have hmaps : ∀ q ∈ S2, swapQ q ∈ S1 := by
    intro q hq
    simp only [S2, S, Finset.mem_filter] at hq
    simp only [S1, Finset.mem_filter]
    refine ⟨L7set_swap_mem hq.1, ?_⟩
    have hlt : q.2.1 * q.2.2 < q.1.1 * q.1.2 := Nat.lt_of_not_le hq.2
    simpa only [swapQ] using Nat.le_of_lt hlt
  have h2 : S2.card ≤ S1.card := by
    have hinj : Set.InjOn swapQ ↑S2 := fun a _ b _ h => swapQ_injective h
    calc S2.card = (S2.image swapQ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S1.card := Finset.card_le_card (by
          intro x hx
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
          exact hmaps q hq)
  omega

/-! ## A crude box bound -/

theorem card_le_fourth {S : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {Q : ℕ}
    (h : ∀ q ∈ S, 1 ≤ q.1.1 ∧ q.1.1 ≤ Q ∧ 1 ≤ q.1.2 ∧ q.1.2 ≤ Q ∧
      1 ≤ q.2.1 ∧ q.2.1 ≤ Q ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ Q) :
    S.card ≤ Q ^ 4 := by
  have hsub : S ⊆ ((Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q) ×ˢ
      (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q)) := by
    intro q hq
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h q hq
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, ⟨⟨a5, a6⟩, ⟨a7, a8⟩⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_of_eq ?_)
  simp only [Finset.card_product, Nat.card_Icc]
  have hQ : Q + 1 - 1 = Q := by omega
  simp only [hQ, pow_succ, pow_zero, mul_one]
  ring


/-! ## The net: both plain products in one window `(b, 2b]`, indexed by `m` with `b = 2^{m/J}` -/

theorem exists_net_index {α c p₀ : ℝ} (hα : 0 < α) (hp₀ : 0 < p₀) {J : ℕ} (hJ : 0 < J)
    (hJl : 1 / (J : ℝ) < 1 - Real.logb 2 (1 + α + (α + α ^ 2 + c) / p₀))
    {n1 n2 m1 m2 : ℕ} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (hp : p₀ ≤ (n1 : ℝ) * (n2 : ℝ)) (hle : (n1 : ℝ) * (n2 : ℝ) ≤ (m1 : ℝ) * (m2 : ℝ))
    (h : |((m1 : ℝ) + α) * ((m2 : ℝ) + α) - ((n1 : ℝ) + α) * ((n2 : ℝ) + α)| < c)
    (hbig : 3 ≤ (n1 : ℝ) * (n2 : ℝ)) :
    ∃ m : ℕ, (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) < (n1 : ℝ) * (n2 : ℝ) ∧
      (n1 : ℝ) * (n2 : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) ∧
      (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) < (m1 : ℝ) * (m2 : ℝ) ∧
      (m1 : ℝ) * (m2 : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := by
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg _) h
  have hw : 0 < α + α ^ 2 + c := by nlinarith [sq_nonneg α]
  have hpn : 0 < (n1 : ℝ) * (n2 : ℝ) := by
    have : 0 < n1 * n2 := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hlt := NetCover.plain_lt_of_shifted hα h1 h2 h
  have hstep : α + α ^ 2 + c ≤ ((n1 : ℝ) * (n2 : ℝ)) * ((α + α ^ 2 + c) / p₀) := by
    have hmul : (α + α ^ 2 + c) * p₀ ≤ (α + α ^ 2 + c) * ((n1 : ℝ) * (n2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hp (le_of_lt hw)
    rw [← mul_div_assoc, le_div_iff₀ hp₀]
    linarith
  have hr : (m1 : ℝ) * (m2 : ℝ)
      ≤ (1 + α + (α + α ^ 2 + c) / p₀) * ((n1 : ℝ) * (n2 : ℝ)) := by
    have hexp : (1 + α + (α + α ^ 2 + c) / p₀) * ((n1 : ℝ) * (n2 : ℝ))
        = (1 + α) * ((n1 : ℝ) * (n2 : ℝ))
          + ((n1 : ℝ) * (n2 : ℝ)) * ((α + α ^ 2 + c) / p₀) := by ring
    linarith [hlt, hstep, hexp.le, hexp.ge]
  have hR : (1 : ℝ) < 1 + α + (α + α ^ 2 + c) / p₀ := by
    have : 0 < (α + α ^ 2 + c) / p₀ := div_pos hw hp₀
    linarith
  obtain ⟨m, hb1, hb2⟩ := NetCover.exists_net_base hR hpn hle hr hJ hJl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := by positivity
  have hb3 : (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) < (m1 : ℝ) * (m2 : ℝ) :=
    lt_of_lt_of_le hb1 hle
  have hb4 : (n1 : ℝ) * (n2 : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := by linarith
  -- the index is nonnegative
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := by linarith
  have hexp0 : (0 : ℝ) ≤ (m : ℝ) / (J : ℝ) := by
    by_contra hneg
    push_neg at hneg
    have hlt2 : (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hneg
    rw [Real.rpow_zero] at hlt2
    linarith
  have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hm0' : (0 : ℝ) ≤ (m : ℝ) := by
    rcases div_nonneg_iff.1 hexp0 with ⟨h, _⟩ | ⟨h, h2⟩
    · exact h
    · linarith
  have hm0 : (0 : ℤ) ≤ m := by exact_mod_cast hm0'
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have h := Int.toNat_of_nonneg hm0
    exact_mod_cast h
  refine ⟨m.toNat, ?_, ?_, ?_, ?_⟩
  · rw [hcast]; exact hb1
  · rw [hcast]; exact hb4
  · rw [hcast]; exact hb3
  · rw [hcast]; exact hb2

/-! ## Fibre counting: the net windows are counted by `NearCollisions.mainCount` -/

theorem card_le_sum_mainCount {α U c K : ℝ} (hK : 1 ≤ K)
    (S : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hS : ∀ q ∈ S, q ∈ L7set α U c)
    (idx : (ℕ × ℕ) × (ℕ × ℕ) → ℕ) (B : ℕ → ℝ) (M : ℕ)
    (hidx : ∀ q ∈ S, idx q ≤ M)
    (hwin : ∀ q ∈ S, B (idx q) < (q.1.1 : ℝ) * q.1.2 ∧ (q.1.1 : ℝ) * q.1.2 ≤ 2 * B (idx q) ∧
        B (idx q) < (q.2.1 : ℝ) * q.2.2 ∧ (q.2.1 : ℝ) * q.2.2 ≤ 2 * B (idx q)) :
    S.card ≤ ∑ m ∈ Finset.range (M + 1), NearCollisions.mainCount α (B m) (K * c) := by
  classical
  have hcard : S.card = ∑ m ∈ Finset.range (M + 1), (S.filter (fun q => idx q = m)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro q hq
    have h := Nat.lt_succ_of_le (hidx q hq)
    simpa using h
  rw [hcard]
  refine Finset.sum_le_sum (fun m hm => ?_)
  simp only [Finset.mem_range] at hm
  refine Finset.card_le_card_of_injOn
    (fun q => ((q.2.1 : ℤ), (q.2.2 : ℤ), (q.1.1 : ℤ), (q.1.2 : ℤ))) ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq
    obtain ⟨hqS, hidxq⟩ := hq
    obtain ⟨h1, h2, h3, h4⟩ := L7set_coords (hS q hqS)
    obtain ⟨hs1, hs2, hs0, hsc⟩ := L7set_spec (hS q hqS)
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hwin q hqS
    rw [hidxq] at hw1 hw2 hw3 hw4
    have h1' : (1 : ℝ) ≤ q.1.1 := by exact_mod_cast h1
    have h2' : (1 : ℝ) ≤ q.1.2 := by exact_mod_cast h2
    have h3' : (1 : ℝ) ≤ q.2.1 := by exact_mod_cast h3
    have h4' : (1 : ℝ) ≤ q.2.2 := by exact_mod_cast h4
    have hnn1 : (0 : ℝ) ≤ q.1.1 := by linarith
    have hnn2 : (0 : ℝ) ≤ q.1.2 := by linarith
    have hnn3 : (0 : ℝ) ≤ q.2.1 := by linarith
    have hnn4 : (0 : ℝ) ≤ q.2.2 := by linarith
    have hb1 : (1 : ℤ) ≤ (q.2.1 : ℤ) := by exact_mod_cast h3
    have hb2 : (1 : ℤ) ≤ (q.2.2 : ℤ) := by exact_mod_cast h4
    have hb3 : (1 : ℤ) ≤ (q.1.1 : ℤ) := by exact_mod_cast h1
    have hb4 : (1 : ℤ) ≤ (q.1.2 : ℤ) := by exact_mod_cast h2
    have hc1 : (q.2.1 : ℤ) ≤ ⌊2 * B m⌋ := by
      rw [Int.le_floor]
      push_cast
      calc (q.2.1 : ℝ) = (q.2.1 : ℝ) * 1 := by ring
        _ ≤ (q.2.1 : ℝ) * q.2.2 := by
            have := mul_le_mul_of_nonneg_left h4' hnn3
            simpa using this
        _ ≤ 2 * B m := hw4
    have hc2 : (q.2.2 : ℤ) ≤ ⌊2 * B m⌋ := by
      rw [Int.le_floor]
      push_cast
      calc (q.2.2 : ℝ) = (q.2.2 : ℝ) * 1 := by ring
        _ ≤ (q.2.2 : ℝ) * q.2.1 := by
            have := mul_le_mul_of_nonneg_left h3' hnn4
            simpa [mul_comm] using this
        _ ≤ 2 * B m := by linarith [hw4]
    have hc3 : (q.1.1 : ℤ) ≤ ⌊2 * B m⌋ := by
      rw [Int.le_floor]
      push_cast
      calc (q.1.1 : ℝ) = (q.1.1 : ℝ) * 1 := by ring
        _ ≤ (q.1.1 : ℝ) * q.1.2 := by
            have := mul_le_mul_of_nonneg_left h2' hnn1
            simpa using this
        _ ≤ 2 * B m := hw2
    have hc4 : (q.1.2 : ℤ) ≤ ⌊2 * B m⌋ := by
      rw [Int.le_floor]
      push_cast
      calc (q.1.2 : ℝ) = (q.1.2 : ℝ) * 1 := by ring
        _ ≤ (q.1.2 : ℝ) * q.1.1 := by
            have := mul_le_mul_of_nonneg_left h1' hnn2
            simpa [mul_comm] using this
        _ ≤ 2 * B m := by linarith [hw2]
    have hP1 : B m < (((q.2.1 : ℤ) * (q.2.2 : ℤ) : ℤ) : ℝ) := by
      push_cast
      exact hw3
    have hP2 : (((q.2.1 : ℤ) * (q.2.2 : ℤ) : ℤ) : ℝ) ≤ 2 * B m := by
      push_cast
      exact hw4
    have hP3 : B m < (((q.1.1 : ℤ) * (q.1.2 : ℤ) : ℤ) : ℝ) := by
      push_cast
      exact hw1
    have hP4 : (((q.1.1 : ℤ) * (q.1.2 : ℤ) : ℤ) : ℝ) ≤ 2 * B m := by
      push_cast
      exact hw2
    have hS0 : 0 < |NearCollisions.shiftedDiff α (q.2.1 : ℤ) (q.2.2 : ℤ) (q.1.1 : ℤ) (q.1.2 : ℤ)| := by
      unfold NearCollisions.shiftedDiff
      push_cast
      rw [abs_sub_comm]
      exact hs0
    have hS1 : |NearCollisions.shiftedDiff α (q.2.1 : ℤ) (q.2.2 : ℤ) (q.1.1 : ℤ) (q.1.2 : ℤ)| < K * c := by
      unfold NearCollisions.shiftedDiff
      push_cast
      rw [abs_sub_comm]
      have hcK : c ≤ K * c := by nlinarith
      exact lt_of_lt_of_le hsc hcK
    simp only [Finset.mem_coe, NearCollisions.quadBox, NearCollisions.quadPred,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hb1, hc1⟩, ⟨hb2, hc2⟩, ⟨hb3, hc3⟩, hb4, hc4⟩, hP1, hP2, hP3, hP4, hS0, hS1⟩
  · intro a ha b hb hab
    have e1 : a.2.1 = b.2.1 := Nat.cast_injective (by simpa using congrArg Prod.fst hab)
    have e2 : a.2.2 = b.2.2 := Nat.cast_injective (by simpa using congrArg (fun x => x.2.1) hab)
    have e3 : a.1.1 = b.1.1 := Nat.cast_injective (by simpa using congrArg (fun x => x.2.2.1) hab)
    have e4 : a.1.2 = b.1.2 := Nat.cast_injective (by simpa using congrArg (fun x => x.2.2.2) hab)
    cases a with
    | mk a1 a2 =>
      cases a1 with
      | mk a11 a12 =>
        cases a2 with
        | mk a21 a22 =>
          cases b with
          | mk b1 b2 =>
            cases b1 with
            | mk b11 b12 =>
              cases b2 with
              | mk b21 b22 =>
                simp_all


/-! ## The geometric lemma: a log-weighted net sum is dominated by its top term -/

lemma one_div_rpow_two_le (J : ℕ) (hJ : 0 < J) :
    1 / (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) ≤ 1 - 1 / (3 * (J : ℝ) + 1) := by
  have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hlog : (1 : ℝ) / 3 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hmain : (1 : ℝ) + 1 / (3 * (J : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (1 : ℝ) + 1 / (3 * (J : ℝ)) ≤ 1 + (Real.log 2 * ((1 : ℝ) / (J : ℝ))) := by
      have h2 : 1 / (3 * (J : ℝ)) ≤ Real.log 2 * ((1 : ℝ) / (J : ℝ)) := by
        have h3 : (1 : ℝ) / 3 * ((1 : ℝ) / (J : ℝ)) ≤ Real.log 2 * ((1 : ℝ) / (J : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
        have h4 : (1 : ℝ) / (3 * (J : ℝ)) = (1 : ℝ) / 3 * ((1 : ℝ) / (J : ℝ)) := by
          field_simp
        linarith
      linarith
    calc (1 : ℝ) + 1 / (3 * (J : ℝ)) ≤ 1 + (Real.log 2 * ((1 : ℝ) / (J : ℝ))) := h1
      _ ≤ Real.exp (Real.log 2 * ((1 : ℝ) / (J : ℝ))) := by
          have := Real.add_one_le_exp (Real.log 2 * ((1 : ℝ) / (J : ℝ)))
          linarith
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) := by positivity
  have hb0 : (0 : ℝ) < 1 + 1 / (3 * (J : ℝ)) := by positivity
  have hinv : 1 / (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) ≤ 1 / (1 + 1 / (3 * (J : ℝ))) :=
    one_div_le_one_div_of_le hb0 hmain
  have heq : (1 : ℝ) / (1 + 1 / (3 * (J : ℝ))) = 1 - 1 / (3 * (J : ℝ) + 1) := by
    field_simp
    ring
  linarith

/-- One step of the geometric estimate: multiplying by `2^{1/J}` increases `x (log x)^2` by at
least the factor `1/(1 - 1/(3J+1))`. -/
lemma geom_step (J : ℕ) (hJ : 0 < J) {x : ℝ} (hx : 1 ≤ x) :
    x * (Real.log x) ^ 2 ≤
      (1 - 1 / (3 * (J : ℝ) + 1)) *
        ((x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) *
          (Real.log (x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)))) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) := by positivity
  have hr1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlr : 0 ≤ Real.log ((2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) := Real.log_nonneg hr1
  have hlog : Real.log (x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)))
      = Real.log x + Real.log ((2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) :=
    Real.log_mul (ne_of_gt hx0) (ne_of_gt hr0)
  rw [hlog]
  set L := Real.log x + Real.log ((2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) with hL
  have hL0 : 0 ≤ L := by positivity
  have hsq : (Real.log x) ^ 2 ≤ L ^ 2 := by nlinarith
  have hA : (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) * (x * (Real.log x) ^ 2)
      ≤ (x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) * L ^ 2 := by
    have h2 : x * (Real.log x) ^ 2 ≤ x * L ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hx0)
    calc (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) * (x * (Real.log x) ^ 2)
        ≤ (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) * (x * L ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hr0)
      _ = (x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) * L ^ 2 := by ring
  have hinv := one_div_rpow_two_le J hJ
  have hpos : 0 ≤ (x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) * L ^ 2 := by positivity
  have hkey : x * (Real.log x) ^ 2
      = (1 / (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) *
          ((2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) * (x * (Real.log x) ^ 2)) := by
    field_simp
  calc x * (Real.log x) ^ 2
      = (1 / (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) *
          ((2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) * (x * (Real.log x) ^ 2)) := hkey
    _ ≤ (1 / (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) *
          ((x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ (1 - 1 / (3 * (J : ℝ) + 1)) * ((x * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ))) * L ^ 2) :=
        mul_le_mul_of_nonneg_right hinv hpos

/-- **Geometric estimate.**  For `J ≥ 1` and `b ≥ 1`, the sum of `b 2^{k/J} (log (b 2^{k/J}))^2`
over `k ≤ K` is at most `4J` times its top term. -/
theorem geom_net_log_sq (J : ℕ) (hJ : 0 < J) (b : ℝ) (hb : 1 ≤ b) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
        (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)))) ^ 2
      ≤ 4 * (J : ℝ) * ((b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ)))) ^ 2) := by
  have hstep : ∀ k : ℕ,
      (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)))) ^ 2
        ≤ (1 - 1 / (3 * (J : ℝ) + 1)) *
          ((b * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (J : ℝ))) *
            (Real.log (b * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (J : ℝ)))) ^ 2) := by
    intro k
    have hxk : 1 ≤ b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)) := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith
    have hs := geom_step J hJ hxk
    have hkc : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    have hsplit : (2 : ℝ) ^ (((k : ℝ) + 1) / (J : ℝ))
        = (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (J : ℝ)) := by
      rw [add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [hkc, hsplit]
    simpa only [mul_assoc] using hs
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hA : (1 : ℝ) ≤ 3 * (J : ℝ) + 1 := by linarith
  have hA4 : (3 * (J : ℝ) + 1) ≤ 4 * (J : ℝ) := by linarith
  have hone : (3 * (J : ℝ) + 1) * (1 - 1 / (3 * (J : ℝ) + 1)) = 3 * (J : ℝ) := by
    have hne : (3 * (J : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hgoal : ∀ K : ℕ, (∑ k ∈ Finset.range (K + 1),
      (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ))) *
        (Real.log (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)))) ^ 2)
      ≤ (3 * (J : ℝ) + 1) * ((b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ)))) ^ 2) := by
    intro K
    induction K with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [zero_add]
      have h0 : (0 : ℝ) ≤ (b * (2 : ℝ) ^ ((0 : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((0 : ℝ) / (J : ℝ)))) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      nlinarith
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep K
      have hgK : (0 : ℝ) ≤ (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ)))) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      calc ∑ k ∈ Finset.range (K + 1),
            (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ))) *
              (Real.log (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)))) ^ 2
            + (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ))) *
              (Real.log (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ)))) ^ 2
          ≤ (3 * (J : ℝ) + 1) * ((b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ))) *
              (Real.log (b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ)))) ^ 2)
            + (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ))) *
              (Real.log (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ)))) ^ 2 := by linarith
        _ ≤ (3 * (J : ℝ) + 1) * ((1 - 1 / (3 * (J : ℝ) + 1)) *
              ((b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ))) *
                (Real.log (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ)))) ^ 2))
            + (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ))) *
              (Real.log (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ)))) ^ 2 := by
            have h3 : (0 : ℝ) ≤ 3 * (J : ℝ) + 1 := by positivity
            nlinarith
        _ = (3 * (J : ℝ) + 1) * ((b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ))) *
              (Real.log (b * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (J : ℝ)))) ^ 2) := by
            rw [← mul_assoc, hone]
            ring
  have h1 := hgoal K
  have hgK : (0 : ℝ) ≤ (b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ))) *
      (Real.log (b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ)))) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  calc ∑ k ∈ Finset.range (K + 1),
        (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)))) ^ 2
      ≤ (3 * (J : ℝ) + 1) * ((b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ)))) ^ 2) := h1
    _ ≤ 4 * (J : ℝ) * ((b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ))) *
          (Real.log (b * (2 : ℝ) ^ ((K : ℝ) / (J : ℝ)))) ^ 2) := by nlinarith

end Dirichlet4


-- ===== numerical side conditions =====

open Finset
namespace Dirichlet4

/-- `Q` (the crude box size) is at most `C_Q * T`. -/
lemma hQ_bound {α c p₀ B₁ T P : ℝ} {Q : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hcα : c ≤ α) (hT1 : 1 ≤ T)
    (hp₀0 : 0 < p₀) (hB₁0 : 0 < B₁)
    (hP : P ≤ p₀ + 2 * B₁ + 2 * T)
    (hQle : (Q : ℝ) ≤ (1 + α) * P + α + α ^ 2 + c + 2) :
    (Q : ℝ) ≤ ((1 + α) * (p₀ + 2 * B₁ + 2) + 5) * T := by
  have h3 : α + α ^ 2 + c ≤ 3 := by nlinarith only [hα0, hα1, hcα, sq_nonneg α]
  have h5 : (0 : ℝ) ≤ 1 + α := by linarith only [hα0]
  have h4 : (1 + α) * P ≤ (1 + α) * (p₀ + 2 * B₁ + 2 * T) :=
    mul_le_mul_of_nonneg_left hP h5
  have h8 : p₀ + 2 * B₁ ≤ (p₀ + 2 * B₁) * T := by nlinarith only [hT1, hp₀0, hB₁0]
  have h7 : p₀ + 2 * B₁ + 2 * T ≤ (p₀ + 2 * B₁ + 2) * T := by
    nlinarith only [h8, hT1]
  have h6 : (1 + α) * (p₀ + 2 * B₁ + 2 * T) ≤ (1 + α) * (p₀ + 2 * B₁ + 2) * T := by
    calc (1 + α) * (p₀ + 2 * B₁ + 2 * T) ≤ (1 + α) * ((p₀ + 2 * B₁ + 2) * T) :=
          mul_le_mul_of_nonneg_left h7 h5
      _ = (1 + α) * (p₀ + 2 * B₁ + 2) * T := by ring
  have h9 : ((1 + α) * (p₀ + 2 * B₁ + 2) + 5) * T
      = (1 + α) * (p₀ + 2 * B₁ + 2) * T + 5 * T := by ring
  have h10 : (5 : ℝ) ≤ 5 * T := by linarith only [hT1]
  linarith only [hQle, h3, h4, h6, h9, h10]

/-- The `Q^4` piece. -/
lemma hQ_pow_bound {U C_Q C₁ T L : ℝ} {Q : ℕ}
    (hC_Q0 : 0 ≤ C_Q) (hC₁ : 2 * C_Q ^ 4 ≤ C₁) (hC₁0 : 0 ≤ C₁) (hL1 : 1 ≤ L)
    (hQT : (Q : ℝ) ≤ C_Q * T) (hT4 : T ^ 4 = U ^ ((1 : ℝ) / 4))
    (hU4 : (0 : ℝ) ≤ U ^ ((1 : ℝ) / 4)) :
    2 * ((Q : ℝ) ^ 4) ≤ C₁ * (1 + L) * U ^ ((1 : ℝ) / 4) := by
  have h1 : ((Q : ℝ)) ^ 4 ≤ (C_Q * T) ^ 4 := pow_le_pow_left₀ (by positivity) hQT 4
  have h2 : (C_Q * T) ^ 4 = C_Q ^ 4 * U ^ ((1 : ℝ) / 4) := by rw [mul_pow, hT4]
  have h3 : (1 : ℝ) ≤ 1 + L := by linarith only [hL1]
  have step1 : 2 * ((Q : ℝ) ^ 4) ≤ 2 * C_Q ^ 4 * U ^ ((1 : ℝ) / 4) := by
    nlinarith only [h1, h2]
  have step2 : 2 * C_Q ^ 4 * U ^ ((1 : ℝ) / 4) ≤ C₁ * U ^ ((1 : ℝ) / 4) := by
    have h := mul_le_mul_of_nonneg_right hC₁ hU4
    linarith only [h]
  have step3 : C₁ * U ^ ((1 : ℝ) / 4) ≤ C₁ * (1 + L) * U ^ ((1 : ℝ) / 4) := by
    have h : C₁ * 1 ≤ C₁ * (1 + L) := mul_le_mul_of_nonneg_left h3 hC₁0
    calc C₁ * U ^ ((1 : ℝ) / 4) = C₁ * 1 * U ^ ((1 : ℝ) / 4) := by ring
      _ ≤ C₁ * (1 + L) * U ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right h hU4
  linarith only [step1, step2, step3]

/-- The `m₁ (2 max(B₁,T)+1)^4` piece. -/
lemma hcrude2_bound {U B₁ T C_S C₁ L J : ℝ} {m₁ : ℕ}
    (hT1 : 1 ≤ T) (hB₁1 : 1 ≤ B₁) (hL1 : 1 ≤ L) (hJ1 : 1 ≤ J)
    (hm : (m₁ : ℝ) ≤ (2 * J + 1) * (Real.log B₁ + 2) * (1 + L))
    (hCS : C_S = 81 * B₁ ^ 4 * ((2 * J + 1) * (Real.log B₁ + 2)))
    (hlogB₁ : 0 ≤ Real.log B₁)
    (hC₁ : 2 * C_S ≤ C₁) (hC₁0 : 0 ≤ C₁) (hC_S0 : 0 ≤ C_S)
    (hT4 : T ^ 4 = U ^ ((1 : ℝ) / 4)) (hU4 : (0 : ℝ) ≤ U ^ ((1 : ℝ) / 4)) :
    2 * ((m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4) ≤ C₁ * (1 + L) * U ^ ((1 : ℝ) / 4) := by
  have h1 : max B₁ T ≤ B₁ * T := by
    apply max_le
    · nlinarith only [hT1, hB₁1]
    · nlinarith only [hB₁1, hT1]
  have h2 : 2 * max B₁ T + 1 ≤ 3 * B₁ * T := by nlinarith only [h1, hT1, hB₁1]
  have h3 : (0 : ℝ) ≤ 2 * max B₁ T + 1 := by
    have hh : B₁ ≤ max B₁ T := le_max_left _ _
    linarith only [hT1, hB₁1, hh]
  have h4 : (2 * max B₁ T + 1) ^ 4 ≤ (3 * B₁ * T) ^ 4 := pow_le_pow_left₀ h3 h2 4
  have h5 : (3 * B₁ * T) ^ 4 = 81 * B₁ ^ 4 * U ^ ((1 : ℝ) / 4) := by
    rw [mul_pow, mul_pow, hT4]; norm_num
  have hstep : (m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4
      ≤ ((2 * J + 1) * (Real.log B₁ + 2) * (1 + L)) * (81 * B₁ ^ 4 * U ^ ((1 : ℝ) / 4)) := by
    rw [h5] at h4
    exact mul_le_mul hm h4 (by positivity) (by positivity)
  have hstep2 : ((2 * J + 1) * (Real.log B₁ + 2) * (1 + L)) * (81 * B₁ ^ 4 * U ^ ((1 : ℝ) / 4))
      = C_S * (1 + L) * U ^ ((1 : ℝ) / 4) := by
    rw [hCS]; ring
  have hstep3 : C_S * (1 + L) * U ^ ((1 : ℝ) / 4) ≤ C₁ * (1 + L) * U ^ ((1 : ℝ) / 4) := by
    have h : C_S * (1 + L) ≤ C₁ * (1 + L) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith only [hL1])
      linarith only [hC₁, hC_S0]
    exact mul_le_mul_of_nonneg_right h hU4
  have hstep4 : 2 * (C_S * (1 + L) * U ^ ((1 : ℝ) / 4)) ≤ C₁ * (1 + L) * U ^ ((1 : ℝ) / 4) := by
    have h : 2 * C_S * (1 + L) ≤ C₁ * (1 + L) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith only [hL1])
      linarith only [hC₁]
    calc 2 * (C_S * (1 + L) * U ^ ((1 : ℝ) / 4)) = (2 * C_S * (1 + L)) * U ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (C₁ * (1 + L)) * U ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right h hU4
      _ = C₁ * (1 + L) * U ^ ((1 : ℝ) / 4) := by ring
  linarith only [hstep, hstep2, hstep3, hstep4]


/-- The net-fineness index `m₁` is `O(log U)`. -/
lemma hm1_aux {J B₁ T U m₁ : ℝ}
    (hJ0 : 0 < J) (hT1 : 1 ≤ T) (hB₁1 : 1 ≤ B₁) (hB₁0 : 0 < B₁) (hU0 : 0 < U)
    (hTdef : T = U ^ ((1 : ℝ) / 16)) (hL0 : 0 ≤ Real.log U)
    (hm : m₁ ≤ J * Real.logb 2 (max B₁ T) + 1) :
    m₁ ≤ (2 * J + 1) * (Real.log B₁ + 2) * (1 + Real.log U) := by
  have hlogB₁ : 0 ≤ Real.log B₁ := Real.log_nonneg hB₁1
  have hT0 : 0 < T := by linarith only [hT1]
  have h2 : Real.logb 2 (max B₁ T) ≤ 2 * (Real.log B₁ + Real.log U) := by
    have h3 : max B₁ T ≤ B₁ * T := by
      apply max_le
      · have h : B₁ * T = B₁ + B₁ * (T - 1) := by ring
        have h2 : (0 : ℝ) ≤ B₁ * (T - 1) := mul_nonneg (le_of_lt hB₁0) (by linarith only [hT1])
        linarith only [h, h2]
      · have h : T * B₁ = T + T * (B₁ - 1) := by ring
        have h2 : (0 : ℝ) ≤ T * (B₁ - 1) := mul_nonneg (le_of_lt hT0) (by linarith only [hB₁1])
        linarith only [h, h2]
    have h4 : Real.logb 2 (max B₁ T) ≤ Real.logb 2 (B₁ * T) :=
      (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
        (lt_of_lt_of_le hB₁0 (le_max_left B₁ T)) (mul_pos hB₁0 hT0)).2 h3
    have h5 : Real.logb 2 (B₁ * T) = (Real.log B₁ + Real.log U / 16) / Real.log 2 := by
      rw [Real.logb, Real.log_mul (ne_of_gt hB₁0) (ne_of_gt hT0), hTdef, Real.log_rpow hU0]
      ring_nf
    have h6 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h7 : (Real.log B₁ + Real.log U / 16) / Real.log 2 ≤ 2 * (Real.log B₁ + Real.log U) := by
      rw [div_le_iff₀ (by linarith only [h6])]
      nlinarith only [h6, hlogB₁, hL0]
    linarith only [h4, h5, h7]
  have h8 : (0 : ℝ) ≤ J := le_of_lt hJ0
  have h9 : (1 : ℝ) ≤ 1 + Real.log U := by linarith only [hL0]
  have hstep : m₁ ≤ J * (2 * (Real.log B₁ + Real.log U)) + 1 := by
    have hh := mul_le_mul_of_nonneg_left h2 h8
    linarith only [hm, hh]
  have hfin : J * (2 * (Real.log B₁ + Real.log U)) + 1
      ≤ (2 * J + 1) * (Real.log B₁ + 2) * (1 + Real.log U) := by
    have e3 : (Real.log B₁ + Real.log U) ≤ (Real.log B₁ + 2) * (1 + Real.log U) := by
      nlinarith only [hlogB₁, hL0]
    have e5 : (0 : ℝ) ≤ (Real.log B₁ + 2) * (1 + Real.log U) := by
      nlinarith only [hlogB₁, hL0]
    have e6 : (0 : ℝ) ≤ Real.log B₁ + Real.log U := by linarith only [hlogB₁, hL0]
    have e4 : (1 : ℝ) ≤ (Real.log B₁ + 2) * (1 + Real.log U) := by
      nlinarith only [hlogB₁, hL0]
    have e7 : (0 : ℝ) ≤ 2 * J := by linarith only [hJ0]
    have e8 : (2 * J) * (Real.log B₁ + Real.log U) ≤ (2 * J + 1) * ((Real.log B₁ + 2) * (1 + Real.log U)) := by
      nlinarith
    have e9 : (1 : ℝ) ≤ (2 * J + 1) * ((Real.log B₁ + 2) * (1 + Real.log U)) := by
      nlinarith
    nlinarith
  linarith only [hstep, hfin]

end Dirichlet4


-- ===== proof of Dirichlet4.lemma7 =====


open Finset
namespace Dirichlet4

lemma log_ge_one {U : ℝ} (hU : 3 ≤ U) : 1 ≤ Real.log U := by
  have h3 : Real.exp 1 ≤ (3 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log U := by
        apply Real.log_le_log (by positivity)
        linarith

/-- Numerical side condition: `C₁ (1 + log U) U^{1/4} ≤ c U (log U)^2` when `c ≥ (log U)^{-10}`
and `U` is large. -/
lemma crude_bound {U c C₁ : ℝ} (hU3 : 3 ≤ U) (hC₁ : 0 ≤ C₁)
    (hc : (Real.log U) ^ (-(10 : ℝ)) ≤ c)
    (hUbig : 64 * C₁ * (32 : ℝ) ^ 8 ≤ U ^ ((15 : ℝ) / 32)) :
    C₁ * (1 + Real.log U) * U ^ ((1 : ℝ) / 4) ≤ c * U * (Real.log U) ^ 2 := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log U := log_ge_one hU3
  have hL0 : (0 : ℝ) < Real.log U := by linarith
  have h32 : (0 : ℝ) < (32 : ℝ) ^ 8 := by positivity
  have hLp : (0 : ℝ) < (Real.log U) ^ 8 := pow_pos hL0 8
  -- `1 ≤ c * (log U)^10`
  have hcL : 1 ≤ c * (Real.log U) ^ 10 := by
    have h1 : (Real.log U) ^ (-(10 : ℝ)) = ((Real.log U) ^ 10)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hL0)]
      simp
    rw [h1, inv_eq_one_div] at hc
    have hp : (0 : ℝ) < (Real.log U) ^ 10 := pow_pos hL0 10
    have h2 := mul_le_mul_of_nonneg_right hc (le_of_lt hp)
    rw [div_mul_cancel₀ _ (ne_of_gt hp)] at h2
    linarith
  -- `log U ≤ 32 U^{1/32}`
  have hlogb : Real.log U ≤ 32 * U ^ ((1 : ℝ) / 32) := by
    have h := Real.log_le_rpow_div (le_of_lt hU0) (show (0 : ℝ) < (1 : ℝ) / 32 by norm_num)
    have h2 : U ^ ((1 : ℝ) / 32) / ((1 : ℝ) / 32) = 32 * U ^ ((1 : ℝ) / 32) := by
      field_simp
    linarith
  -- `(log U)^8 ≤ 32^8 U^{1/4}`
  have hL8 : (Real.log U) ^ 8 ≤ (32 : ℝ) ^ 8 * U ^ ((1 : ℝ) / 4) := by
    have h1 : (Real.log U) ^ 8 ≤ (32 * U ^ ((1 : ℝ) / 32)) ^ 8 :=
      pow_le_pow_left₀ (le_of_lt hL0) hlogb 8
    have h2 : (32 * U ^ ((1 : ℝ) / 32)) ^ 8
        = (32 : ℝ) ^ 8 * U ^ ((1 : ℝ) / 4) := by
      rw [mul_pow, ← Real.rpow_natCast (U ^ ((1 : ℝ) / 32)) 8, ← Real.rpow_mul (le_of_lt hU0)]
      norm_num
    linarith
  have hP3 : U ^ ((3 : ℝ) / 4) * U ^ ((1 : ℝ) / 4) = U := by
    rw [← Real.rpow_add hU0]; norm_num
  have hP4 : U ^ ((1 : ℝ) / 32) * U ^ ((1 : ℝ) / 4) = U ^ ((9 : ℝ) / 32) := by
    rw [← Real.rpow_add hU0]; norm_num
  have hP5 : U ^ ((15 : ℝ) / 32) * U ^ ((9 : ℝ) / 32) = U ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hU0]; norm_num
  -- (A) `64 C₁ U^{9/32} ≤ U^{3/4} / 32^8`
  have hA : 64 * C₁ * U ^ ((9 : ℝ) / 32) ≤ U ^ ((3 : ℝ) / 4) / (32 : ℝ) ^ 8 := by
    rw [le_div_iff₀ h32]
    have h := mul_le_mul_of_nonneg_right hUbig
      (Real.rpow_nonneg (le_of_lt hU0) ((9 : ℝ) / 32))
    calc 64 * C₁ * U ^ ((9 : ℝ) / 32) * (32 : ℝ) ^ 8
        = 64 * C₁ * (32 : ℝ) ^ 8 * U ^ ((9 : ℝ) / 32) := by ring
      _ ≤ U ^ ((15 : ℝ) / 32) * U ^ ((9 : ℝ) / 32) := h
      _ = U ^ ((3 : ℝ) / 4) := hP5
  -- (B) `U^{3/4} / 32^8 ≤ U / (log U)^8`
  have hB : U ^ ((3 : ℝ) / 4) / (32 : ℝ) ^ 8 ≤ U / (Real.log U) ^ 8 := by
    rw [div_le_iff₀ h32, div_mul_eq_mul_div, le_div_iff₀ hLp]
    have h := mul_le_mul_of_nonneg_left hL8 (Real.rpow_nonneg (le_of_lt hU0) ((3 : ℝ) / 4))
    calc U ^ ((3 : ℝ) / 4) * (Real.log U) ^ 8
        ≤ U ^ ((3 : ℝ) / 4) * ((32 : ℝ) ^ 8 * U ^ ((1 : ℝ) / 4)) := h
      _ = (U ^ ((3 : ℝ) / 4) * U ^ ((1 : ℝ) / 4)) * (32 : ℝ) ^ 8 := by ring
      _ = U * (32 : ℝ) ^ 8 := by rw [hP3]
  -- (C) `U / (log U)^8 ≤ c U (log U)^2`
  have hC : U / (Real.log U) ^ 8 ≤ c * U * (Real.log U) ^ 2 := by
    rw [div_le_iff₀ hLp]
    have h : U ≤ U * (c * (Real.log U) ^ 10) := by
      simpa using mul_le_mul_of_nonneg_left hcL (le_of_lt hU0)
    calc U ≤ U * (c * (Real.log U) ^ 10) := h
      _ = c * U * (Real.log U) ^ 2 * (Real.log U) ^ 8 := by ring
  -- (LHS)
  have hLHS : C₁ * (1 + Real.log U) * U ^ ((1 : ℝ) / 4) ≤ 64 * C₁ * U ^ ((9 : ℝ) / 32) := by
    have h2 : (1 + Real.log U) ≤ 2 * Real.log U := by linarith
    have hp : (0 : ℝ) ≤ U ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (le_of_lt hU0) _
    have h4 : C₁ * (1 + Real.log U) ≤ C₁ * (2 * Real.log U) :=
      mul_le_mul_of_nonneg_left h2 hC₁
    have h6 : Real.log U * U ^ ((1 : ℝ) / 4) ≤ (32 * U ^ ((1 : ℝ) / 32)) * U ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hlogb hp
    calc C₁ * (1 + Real.log U) * U ^ ((1 : ℝ) / 4)
        ≤ C₁ * (2 * Real.log U) * U ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right h4 hp
      _ = 2 * C₁ * (Real.log U * U ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ 2 * C₁ * ((32 * U ^ ((1 : ℝ) / 32)) * U ^ ((1 : ℝ) / 4)) := by
          have hC2 : (0 : ℝ) ≤ 2 * C₁ := by linarith
          exact mul_le_mul_of_nonneg_left h6 hC2
      _ = 64 * C₁ * (U ^ ((1 : ℝ) / 32) * U ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * C₁ * U ^ ((9 : ℝ) / 32) := by rw [hP4]
  linarith


/-! ## Auxiliary facts about the net bases -/

lemma nStar_prod_ge (α : ℝ) (hα : 0 ≤ α) (n1 n2 : ℕ) :
    ((n1 * n2 : ℕ) : ℝ) ≤ nStar α n1 * nStar α n2 := by
  unfold nStar
  push_cast
  nlinarith [show (0 : ℝ) ≤ (n1 : ℝ) by positivity, show (0 : ℝ) ≤ (n2 : ℝ) by positivity]

theorem mainCount_le_pow4 (α N δ : ℝ) (hN : 0 ≤ N) :
    (NearCollisions.mainCount α N δ : ℝ) ≤ (2 * N + 1) ^ 4 := by
  classical
  have hI : (Finset.Icc (1 : ℤ) ⌊2 * N⌋).card = ⌊2 * N⌋₊ := by
    rw [Int.card_Icc]
    have h1 : (⌊2 * N⌋ : ℤ) + 1 - 1 = (⌊2 * N⌋ : ℤ) := by ring
    rw [h1, Int.floor_toNat]
  have hcard : (NearCollisions.quadBox N).card = ⌊2 * N⌋₊ ^ 4 := by
    unfold NearCollisions.quadBox
    simp only [Finset.card_product, hI]
    ring
  have hle : NearCollisions.mainCount α N δ ≤ (NearCollisions.quadBox N).card := by
    unfold NearCollisions.mainCount
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hfl : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N + 1 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ 2 * N by linarith)
    linarith
  calc (NearCollisions.mainCount α N δ : ℝ) ≤ ((NearCollisions.quadBox N).card : ℝ) := by
        exact_mod_cast hle
    _ = (⌊2 * N⌋₊ : ℝ) ^ 4 := by rw [hcard]; push_cast; ring
    _ ≤ (2 * N + 1) ^ 4 := by
        apply pow_le_pow_left₀ (by positivity) hfl

theorem rpow_lt_rpow_index {J : ℕ} (hJ : 0 < J) {a b : ℕ} (h : a < b) :
    (2 : ℝ) ^ ((a : ℝ) / (J : ℝ)) < (2 : ℝ) ^ ((b : ℝ) / (J : ℝ)) := by
  apply (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
  have h' : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
  have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  exact div_lt_div_of_pos_right h' hJ'

theorem index_le_of_rpow_le {J : ℕ} (hJ : 0 < J) {m : ℕ} {U : ℝ} (hU : 0 < U)
    (h : (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) ≤ U) : m ≤ ⌊(J : ℝ) * Real.logb 2 U⌋₊ := by
  have h1 : (m : ℝ) / (J : ℝ) ≤ Real.logb 2 U := by
    have hb : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) := by positivity
    have h2 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hb hU).2 h
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
  have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have h3 : (m : ℝ) ≤ (J : ℝ) * Real.logb 2 U := by
    rw [div_le_iff₀ hJ'] at h1
    linarith
  exact Nat.le_floor h3

theorem rpow_index_add {J : ℕ} (m k : ℕ) :
    (2 : ℝ) ^ (((m + k : ℕ) : ℝ) / (J : ℝ))
      = (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / (J : ℝ)) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  rw [add_div]


set_option maxHeartbeats 1000000 in
/-- **Lemma 7** of Heap–Rodgers–Sahay: the number of near-collisions of shifted divisor
products up to `U` is `≪ c U (log U)^2` uniformly for `c ≥ (log U)^{-10}`, `α ∈ (0,1)`.

Proved from Theorem 1.1 (`NearCollisions.main_theorem_of_shiu`) and the ratio-`2` net of
`NetCover`: the plain products `p = n₁n₂ ≤ q = m₁m₂` of a counted quadruple satisfy `q < 2p`
(else `p < 3/(1-α)` is bounded) and `q ≤ R₀ p` with `R₀ = (3+α)/2 < 2`, so a common net window
`(b, 2b]` exists; summing `mainCount` over the net bases `b = 2^{m/J}` with the log-weighted
geometric estimate gives the bound.  Windows with `b < U^{1/16}` (where Theorem 1.1 is not
applicable because `(log b)^10 K c` may be `< 1`) are handled by the trivial `(2b)^4` bound,
which contributes only `O(log U · U^{1/4})`. -/
theorem lemma7 (hshiu : BilinearDivisor.ShiuTau) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hαirr : Irrational α) (ρ c1 : ℝ) (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
      (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
        (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2 := by
  classical
  obtain ⟨C₀, N0, hC₀, hN0, hmain⟩ :=
    NearCollisions.main_theorem_of_shiu hshiu α hα0 hαirr ρ c1 hρ hc1 hexp
  have hα1' : (0 : ℝ) < 1 - α := by linarith
  -- *** constants ***
  set K : ℝ := (16 : ℝ) ^ 10 with hKdef
  have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; norm_num
  have hK0 : (0 : ℝ) < K := by rw [hKdef]; norm_num
  set p₀ : ℝ := 6 / (1 - α) with hp₀def
  have hp₀0 : (0 : ℝ) < p₀ := by rw [hp₀def]; positivity
  have hp₀6 : (6 : ℝ) ≤ p₀ := by
    rw [hp₀def, le_div_iff₀ hα1']; linarith
  have hp₀_eq : p₀ * (1 - α) = 6 := by
    rw [hp₀def]; field_simp
  have hR₀1 : (1 : ℝ) < (3 + α) / 2 := by linarith
  have hR₀2 : (3 + α) / 2 < 2 := by linarith
  obtain ⟨J, hJ, hJl⟩ := NetCover.exists_J hR₀1 hR₀2
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  set B₁ : ℝ := max N0 (max (10 * K * α) 3) with hB₁def
  have hB₁N0 : N0 ≤ B₁ := by rw [hB₁def]; exact le_max_left _ _
  have hB₁K : 10 * K * α ≤ B₁ := by
    rw [hB₁def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hB₁3 : (3 : ℝ) ≤ B₁ := by
    rw [hB₁def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hB₁1 : (1 : ℝ) ≤ B₁ := by linarith
  have hB₁0 : (0 : ℝ) < B₁ := by linarith
  have hlogB₁ : (0 : ℝ) ≤ Real.log B₁ := Real.log_nonneg hB₁1
  set C_Q : ℝ := (1 + α) * (p₀ + 2 * B₁ + 2) + 5 with hC_Qdef
  have hC_Q0 : (0 : ℝ) < C_Q := by rw [hC_Qdef]; nlinarith
  set C_S : ℝ := 81 * B₁ ^ 4 * ((2 * (J : ℝ) + 1) * (Real.log B₁ + 2)) with hC_Sdef
  have hC_S0 : (0 : ℝ) ≤ C_S := by rw [hC_Sdef]; positivity
  set C₁ : ℝ := 2 * C_Q ^ 4 + 2 * C_S + 1 with hC₁def
  have hC₁0 : (0 : ℝ) < C₁ := by
    rw [hC₁def]; have := pow_pos hC_Q0 4; linarith
  refine ⟨2 + 8 * (J : ℝ) * C₀ * K, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ 8 * (J : ℝ) * C₀ * K := by positivity
    linarith
  · refine ⟨max 3 ((64 * C₁ * (32 : ℝ) ^ 8) ^ ((32 : ℝ) / 15)), le_max_left _ _, ?_⟩
    intro U c hU hc hcα
    have hU3 : 3 ≤ U := le_trans (le_max_left _ _) hU
    have hU0 : (0 : ℝ) < U := by linarith
    have hU1 : (1 : ℝ) ≤ U := by linarith
    have hL : 1 ≤ Real.log U := log_ge_one hU3
    have hL0 : (0 : ℝ) < Real.log U := by linarith
    -- the numerical hypothesis of `crude_bound`
    have hUbig : 64 * C₁ * (32 : ℝ) ^ 8 ≤ U ^ ((15 : ℝ) / 32) := by
      have hbase : (0 : ℝ) ≤ 64 * C₁ * (32 : ℝ) ^ 8 := by positivity
      calc 64 * C₁ * (32 : ℝ) ^ 8
          = (64 * C₁ * (32 : ℝ) ^ 8) ^ (((32 : ℝ) / 15) * ((15 : ℝ) / 32)) := by
            rw [show ((32 : ℝ) / 15) * ((15 : ℝ) / 32) = 1 by norm_num, Real.rpow_one]
        _ = ((64 * C₁ * (32 : ℝ) ^ 8) ^ ((32 : ℝ) / 15)) ^ ((15 : ℝ) / 32) := by
            rw [Real.rpow_mul hbase]
        _ ≤ U ^ ((15 : ℝ) / 32) := by
            apply Real.rpow_le_rpow (by positivity)
            exact le_trans (le_max_right _ _) hU
            norm_num
    have hc0 : (0 : ℝ) < c := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) hc
    -- *** the thresholds ***
    set T : ℝ := U ^ ((1 : ℝ) / 16) with hTdef
    have hT1 : (1 : ℝ) ≤ T := by rw [hTdef]; exact Real.one_le_rpow hU1 (by norm_num)
    have hT0 : (0 : ℝ) < T := by linarith
    have hT4 : T ^ 4 = U ^ ((1 : ℝ) / 4) := by
      rw [hTdef, ← Real.rpow_natCast (U ^ ((1 : ℝ) / 16)) 4, ← Real.rpow_mul (le_of_lt hU0)]
      norm_num
    set P : ℝ := max p₀ (2 * max B₁ T) with hPdef
    have hPp₀ : p₀ ≤ P := le_max_left _ _
    have hP2B₁ : 2 * B₁ ≤ P := by
      have h1 : B₁ ≤ max B₁ T := le_max_left _ _
      have h2 : 2 * max B₁ T ≤ P := by rw [hPdef]; exact le_max_right _ _
      linarith
    have hP2T : 2 * T ≤ P := by
      have h1 : T ≤ max B₁ T := le_max_right _ _
      have h2 : 2 * max B₁ T ≤ P := by rw [hPdef]; exact le_max_right _ _
      linarith
    have hP6 : (6 : ℝ) ≤ P := le_trans hp₀6 hPp₀
    have hP0 : (0 : ℝ) < P := by linarith
    -- *** the monoid of net bases ***
    set B : ℕ → ℝ := fun m => (2 : ℝ) ^ ((m : ℝ) / (J : ℝ)) with hBdef
    set M : ℕ := ⌊(J : ℝ) * Real.logb 2 U⌋₊ with hMdef
    set m₁ : ℕ := ⌈(J : ℝ) * Real.logb 2 (max B₁ T)⌉₊ with hm₁def
    -- the `logb` hypothesis in the form needed by `exists_net_index`
    have hJl' : 1 / (J : ℝ) < 1 - Real.logb 2 (1 + α + (α + α ^ 2 + c) / p₀) := by
      have h2 : α + α ^ 2 + c ≤ 3 := by nlinarith only [hα0, hα1, hcα, sq_nonneg α]
      have h1 : (α + α ^ 2 + c) / p₀ ≤ (1 - α) / 2 := by
        rw [div_le_iff₀ hp₀0]
        have h3 : (1 - α) / 2 * p₀ = 3 := by
          rw [div_mul_eq_mul_div, mul_comm (1 - α) p₀, hp₀_eq]
          norm_num
        linarith only [h2, h3]
      have hRle : 1 + α + (α + α ^ 2 + c) / p₀ ≤ (3 + α) / 2 := by linarith only [h1]
      have hRpos : (0 : ℝ) < 1 + α + (α + α ^ 2 + c) / p₀ := by
        have h : (0 : ℝ) ≤ (α + α ^ 2 + c) / p₀ := by
          apply div_nonneg _ (le_of_lt hp₀0)
          nlinarith only [hα0, sq_nonneg α, hc0]
        linarith only [h, hα0]
      have hR₀pos : (0 : ℝ) < (3 + α) / 2 := by linarith only [hα0]
      have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hRpos hR₀pos).2 hRle
      linarith only [hJl, hmono]
    -- *** the sets ***
    set S1 := (L7set α U c).filter (fun q => q.1.1 * q.1.2 ≤ q.2.1 * q.2.2) with hS1def
    set Ss := S1.filter (fun q => ((q.1.1 * q.1.2 : ℕ) : ℝ) < P) with hSsdef
    set Sb := S1.filter (fun q => ¬ ((q.1.1 * q.1.2 : ℕ) : ℝ) < P) with hSbdef
    have hS1sub : ∀ q ∈ S1, q ∈ L7set α U c := by
      intro q hq
      rw [hS1def] at hq
      exact (Finset.mem_filter.1 hq).1
    have hS1p : ∀ q ∈ S1, q.1.1 * q.1.2 ≤ q.2.1 * q.2.2 := by
      intro q hq
      rw [hS1def] at hq
      exact (Finset.mem_filter.1 hq).2
    have hcard1 : S1.card ≤ Ss.card + Sb.card := by
      have hun : Ss ∪ Sb = S1 := by
        rw [hSsdef, hSbdef, Finset.filter_union_filter_not_eq]
      calc S1.card = (Ss ∪ Sb).card := by rw [hun]
        _ ≤ Ss.card + Sb.card := Finset.card_union_le _ _
    -- *** crude bound for `Ss` ***
    set Q : ℕ := ⌈(1 + α) * P + α + α ^ 2 + c⌉₊ + 1 with hQdef
    have hPleQ : ((1 + α) * P + α + α ^ 2 + c) ≤ (Q : ℝ) := by
      rw [hQdef]
      push_cast
      have := Nat.le_ceil ((1 + α) * P + α + α ^ 2 + c)
      linarith
    have hSs_bound : Ss.card ≤ Q ^ 4 := by
      refine card_le_fourth (Q := Q) ?_
      intro q hq
      have hq1 : q ∈ S1 := (Finset.mem_filter.1 hq).1
      have hqr : ((q.1.1 * q.1.2 : ℕ) : ℝ) < P := (Finset.mem_filter.1 hq).2
      have hqL : q ∈ L7set α U c := hS1sub q hq1
      obtain ⟨c1, c2, c3, c4⟩ := L7set_coords hqL
      obtain ⟨hs1, hs2, hs0, hsc⟩ := L7set_spec hqL
      have hnn1 : (0 : ℝ) ≤ (q.1.1 : ℝ) := by positivity
      have hnn2 : (0 : ℝ) ≤ (q.1.2 : ℝ) := by positivity
      have hnn3 : (0 : ℝ) ≤ (q.2.1 : ℝ) := by positivity
      have hnn4 : (0 : ℝ) ≤ (q.2.2 : ℝ) := by positivity
      have hc1' : (1 : ℝ) ≤ (q.1.1 : ℝ) := by exact_mod_cast c1
      have hc2' : (1 : ℝ) ≤ (q.1.2 : ℝ) := by exact_mod_cast c2
      have hc3' : (1 : ℝ) ≤ (q.2.1 : ℝ) := by exact_mod_cast c3
      have hc4' : (1 : ℝ) ≤ (q.2.2 : ℝ) := by exact_mod_cast c4
      have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
      have hqq : ((q.2.1 * q.2.2 : ℕ) : ℝ) = (q.2.1 : ℝ) * (q.2.2 : ℝ) := by push_cast; ring
      -- the shifted-difference hypothesis
      have hdiff : |((q.2.1 : ℝ) + α) * ((q.2.2 : ℝ) + α)
          - ((q.1.1 : ℝ) + α) * ((q.1.2 : ℝ) + α)| < c := by
        have h := hsc
        unfold nStar at h
        rwa [abs_sub_comm] at h
      have hplain := NetCover.plain_lt_of_shifted hα0 c1 c2 hdiff
      rw [hpp] at hqr
      -- bounds
      have hq1Q : q.1.1 ≤ Q := by
        have h1 : (q.1.1 : ℝ) ≤ (q.1.1 : ℝ) * (q.1.2 : ℝ) := by nlinarith only [hc1', hc2']
        have h2 : (q.1.1 : ℝ) * (q.1.2 : ℝ) ≤ (P : ℝ) := le_of_lt hqr
        have h3 : (P : ℝ) ≤ (Q : ℝ) := by
          have h7 : (P : ℝ) ≤ (1 + α) * P + α + α ^ 2 + c := by
            nlinarith only [hP0, hα0, sq_nonneg α, hc0]
          linarith only [h7, hPleQ]
        have h4 : (q.1.1 : ℝ) ≤ (Q : ℝ) := by linarith only [h1, h2, h3]
        exact_mod_cast h4
      have hq2Q : q.1.2 ≤ Q := by
        have h1 : (q.1.2 : ℝ) ≤ (q.1.1 : ℝ) * (q.1.2 : ℝ) := by nlinarith only [hc1', hc2']
        have h2 : (q.1.1 : ℝ) * (q.1.2 : ℝ) ≤ (P : ℝ) := le_of_lt hqr
        have h3 : (P : ℝ) ≤ (Q : ℝ) := by
          have h7 : (P : ℝ) ≤ (1 + α) * P + α + α ^ 2 + c := by
            nlinarith only [hP0, hα0, sq_nonneg α, hc0]
          linarith only [h7, hPleQ]
        have h4 : (q.1.2 : ℝ) ≤ (Q : ℝ) := by linarith only [h1, h2, h3]
        exact_mod_cast h4
      have hmQ : (q.2.1 : ℝ) * (q.2.2 : ℝ) ≤ (Q : ℝ) := by
        have h4 : (q.2.1 : ℝ) * (q.2.2 : ℝ) < (1 + α) * ((q.1.1 : ℝ) * (q.1.2 : ℝ)) + α + α ^ 2 + c := hplain
        have h5 : (1 + α) * ((q.1.1 : ℝ) * (q.1.2 : ℝ)) ≤ (1 + α) * P := by
          have h6 : (0 : ℝ) ≤ 1 + α := by linarith only [hα0]
          exact mul_le_mul_of_nonneg_left (le_of_lt hqr) h6
        linarith only [h4, h5, hPleQ]
      have hq3Q : q.2.1 ≤ Q := by
        have h1 : (q.2.1 : ℝ) ≤ (q.2.1 : ℝ) * (q.2.2 : ℝ) := by nlinarith only [hc3', hc4']
        have h2 : (q.2.1 : ℝ) ≤ (Q : ℝ) := by linarith only [h1, hmQ]
        exact_mod_cast h2
      have hq4Q : q.2.2 ≤ Q := by
        have h1 : (q.2.2 : ℝ) ≤ (q.2.1 : ℝ) * (q.2.2 : ℝ) := by nlinarith only [hc3', hc4']
        have h2 : (q.2.2 : ℝ) ≤ (Q : ℝ) := by linarith only [h1, hmQ]
        exact_mod_cast h2
      exact ⟨c1, hq1Q, c2, hq2Q, c3, hq3Q, c4, hq4Q⟩
    -- *** the net: existence of the window index for each `q ∈ Sb` ***
    have hex : ∀ q ∈ Sb, ∃ m : ℕ, B m < ((q.1.1 * q.1.2 : ℕ) : ℝ) ∧
        ((q.1.1 * q.1.2 : ℕ) : ℝ) ≤ 2 * B m ∧
        B m < ((q.2.1 * q.2.2 : ℕ) : ℝ) ∧ ((q.2.1 * q.2.2 : ℕ) : ℝ) ≤ 2 * B m := by
      intro q hq
      have hq1 : q ∈ S1 := (Finset.mem_filter.1 hq).1
      have hqr : ¬ ((q.1.1 * q.1.2 : ℕ) : ℝ) < P := (Finset.mem_filter.1 hq).2
      have hPle : P ≤ ((q.1.1 * q.1.2 : ℕ) : ℝ) := not_lt.mp hqr
      have hqL : q ∈ L7set α U c := hS1sub q hq1
      obtain ⟨c1, c2, c3, c4⟩ := L7set_coords hqL
      obtain ⟨hs1, hs2, hs0, hsc⟩ := L7set_spec hqL
      have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
      have hqq : ((q.2.1 * q.2.2 : ℕ) : ℝ) = (q.2.1 : ℝ) * (q.2.2 : ℝ) := by push_cast; ring
      have hdiff : |((q.2.1 : ℝ) + α) * ((q.2.2 : ℝ) + α)
          - ((q.1.1 : ℝ) + α) * ((q.1.2 : ℝ) + α)| < c := by
        have h := hsc
        unfold nStar at h
        rwa [abs_sub_comm] at h
      have hpge : p₀ ≤ (q.1.1 : ℝ) * (q.1.2 : ℝ) := by rw [← hpp]; exact le_trans hPp₀ hPle
      have hle : (q.1.1 : ℝ) * (q.1.2 : ℝ) ≤ (q.2.1 : ℝ) * (q.2.2 : ℝ) := by
        rw [← hpp, ← hqq]; exact_mod_cast hS1p q hq1
      have hbig : 3 ≤ (q.1.1 : ℝ) * (q.1.2 : ℝ) := by rw [← hpp]; linarith
      obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        exists_net_index (α := α) (c := c) (p₀ := p₀) (J := J)
          (n1 := q.1.1) (n2 := q.1.2) (m1 := q.2.1) (m2 := q.2.2)
          hα0 hp₀0 hJ hJl' c1 c2 hpge hle hdiff hbig
      exact ⟨m, by rw [hpp]; exact hm1, by rw [hpp]; exact hm2,
        by rw [hqq]; exact hm3, by rw [hqq]; exact hm4⟩
    -- the chosen index
    set idx : (ℕ × ℕ) × (ℕ × ℕ) → ℕ :=
      fun q => if h : q ∈ Sb then (hex q h).choose else 0 with hidxdef
    have hidxspec : ∀ q ∈ Sb, B (idx q) < ((q.1.1 * q.1.2 : ℕ) : ℝ) ∧
        ((q.1.1 * q.1.2 : ℕ) : ℝ) ≤ 2 * B (idx q) ∧
        B (idx q) < ((q.2.1 * q.2.2 : ℕ) : ℝ) ∧ ((q.2.1 * q.2.2 : ℕ) : ℝ) ≤ 2 * B (idx q) := by
      intro q hq
      have h := (hex q hq).choose_spec
      simpa only [hidxdef, dif_pos hq] using h
    -- the index is at most `M`
    have hidxle : ∀ q ∈ Sb, idx q ≤ M := by
      intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := hidxspec q hq
      have hqL : q ∈ L7set α U c := hS1sub q (Finset.mem_filter.1 hq).1
      obtain ⟨hs1, hs2, hs0, hsc⟩ := L7set_spec hqL
      have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
      have hpleU : ((q.1.1 * q.1.2 : ℕ) : ℝ) ≤ U := by
        have h := nStar_prod_ge α (le_of_lt hα0) q.1.1 q.1.2
        rw [hpp]
        linarith
      have h2' : B (idx q) ≤ U := le_trans (le_of_lt h1) hpleU
      have h2'' : (2 : ℝ) ^ (((idx q : ℕ) : ℝ) / (J : ℝ)) ≤ U := by
        simpa only [hBdef] using h2'
      have h3 := index_le_of_rpow_le hJ hU0 h2''
      simpa only [hMdef] using h3
    -- the cardinality bound for `Sb`
    have hSb_card : (Sb.card : ℝ) ≤
        ∑ m ∈ Finset.range (M + 1), (NearCollisions.mainCount α (B m) (K * c) : ℝ) := by
      have h := card_le_sum_mainCount (α := α) (U := U) (c := c) (K := K) hK1 Sb
        (fun q hq => hS1sub q (Finset.mem_filter.1 hq).1) idx B M hidxle
        (fun q hq => by
          obtain ⟨w1, w2, w3, w4⟩ := hidxspec q hq
          have hpp : ((q.1.1 * q.1.2 : ℕ) : ℝ) = (q.1.1 : ℝ) * (q.1.2 : ℝ) := by push_cast; ring
          have hqq : ((q.2.1 * q.2.2 : ℕ) : ℝ) = (q.2.1 : ℝ) * (q.2.2 : ℝ) := by push_cast; ring
          exact ⟨by rw [← hpp]; exact w1, by rw [← hpp]; exact w2,
            by rw [← hqq]; exact w3, by rw [← hqq]; exact w4⟩)
      exact_mod_cast h
    -- *** bound of the sum over the net ***
    have hBM : B M ≤ U := by
      rw [hBdef, hMdef]
      have hlogbU : (0 : ℝ) < Real.logb 2 U := Real.logb_pos (by norm_num) (by linarith)
      have h1 : ((⌊(J : ℝ) * Real.logb 2 U⌋₊ : ℕ) : ℝ) ≤ (J : ℝ) * Real.logb 2 U :=
        Nat.floor_le (by positivity)
      have h2 : ((⌊(J : ℝ) * Real.logb 2 U⌋₊ : ℕ) : ℝ) / (J : ℝ) ≤ Real.logb 2 U := by
        rw [div_le_iff₀ hJ0]; linarith
      calc (2 : ℝ) ^ (((⌊(J : ℝ) * Real.logb 2 U⌋₊ : ℕ) : ℝ) / (J : ℝ))
          ≤ (2 : ℝ) ^ Real.logb 2 U := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mpr h2
        _ = U := Real.rpow_logb (by norm_num) (by norm_num) hU0
    have hBM1 : (1 : ℝ) ≤ B M := by
      rw [hBdef]; exact Real.one_le_rpow (by norm_num) (by positivity)
    have hlogBM : Real.log (B M) ≤ Real.log U := by
      apply Real.log_le_log (by linarith) hBM
    have hlogBM0 : (0 : ℝ) ≤ Real.log (B M) := Real.log_nonneg hBM1
    -- split the sum at `m₁`
    have hsum_bound : (∑ m ∈ Finset.range (M + 1), (NearCollisions.mainCount α (B m) (K * c) : ℝ))
        ≤ (m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4 + 4 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 := by
      by_cases hcase : m₁ ≤ M
      · -- split
        have hMeq : M + 1 = m₁ + (M + 1 - m₁) := (Nat.add_sub_cancel' (show m₁ ≤ M + 1 by omega)).symm
        rw [hMeq, Finset.sum_range_add]
        have hhead : (∑ m ∈ Finset.range m₁, (NearCollisions.mainCount α (B m) (K * c) : ℝ))
            ≤ (m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4 := by
          have hterm : ∀ m ∈ Finset.range m₁, (NearCollisions.mainCount α (B m) (K * c) : ℝ)
              ≤ (2 * max B₁ T + 1) ^ 4 := by
            intro m hm
            have hm' : m < m₁ := Finset.mem_range.1 hm
            have hlt : B m < max B₁ T := by
              rw [hBdef]
              have h1 : ((m : ℝ)) < (J : ℝ) * Real.logb 2 (max B₁ T) := by
                have h2 : m < ⌈(J : ℝ) * Real.logb 2 (max B₁ T)⌉₊ := by rw [← hm₁def]; exact hm'
                have := (Nat.lt_ceil).1 h2
                exact this
              have h3 : ((m : ℝ) / (J : ℝ)) < Real.logb 2 (max B₁ T) := by
                rw [div_lt_iff₀ hJ0]; linarith
              calc (2 : ℝ) ^ ((m : ℝ) / (J : ℝ))
                  < (2 : ℝ) ^ Real.logb 2 (max B₁ T) :=
                    (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mpr h3
                _ = max B₁ T := Real.rpow_logb (by norm_num) (by norm_num)
                    (by have hh := le_max_left B₁ T; linarith only [hh, hB₁3])
            have hBm0 : (0 : ℝ) ≤ B m := by rw [hBdef]; positivity
            have hle := mainCount_le_pow4 α (B m) (K * c) hBm0
            have hle2 : (2 * B m + 1) ^ 4 ≤ (2 * max B₁ T + 1) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by linarith only [hlt]) 4
            linarith only [hle, hle2]
          calc (∑ m ∈ Finset.range m₁, (NearCollisions.mainCount α (B m) (K * c) : ℝ))
              ≤ ∑ m ∈ Finset.range m₁, (2 * max B₁ T + 1) ^ 4 := Finset.sum_le_sum hterm
            _ = (m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have htail : (∑ j ∈ Finset.range (M + 1 - m₁),
              (NearCollisions.mainCount α (B (m₁ + j)) (K * c) : ℝ))
            ≤ 4 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 := by
          have hterm : ∀ j ∈ Finset.range (M + 1 - m₁),
              (NearCollisions.mainCount α (B (m₁ + j)) (K * c) : ℝ)
                ≤ C₀ * (K * c) * B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2 := by
            intro j hj
            have hjm : m₁ + j ≤ M := by
              have := Finset.mem_range.1 hj
              omega
            have hge : max B₁ T ≤ B (m₁ + j) := by
              rw [hBdef]
              have h1 : (J : ℝ) * Real.logb 2 (max B₁ T) ≤ ((m₁ + j : ℕ) : ℝ) := by
                have h2 := Nat.le_ceil ((J : ℝ) * Real.logb 2 (max B₁ T))
                have h3 : m₁ = ⌈(J : ℝ) * Real.logb 2 (max B₁ T)⌉₊ := hm₁def
                have h4 : (J : ℝ) * Real.logb 2 (max B₁ T) ≤ (m₁ : ℝ) := by
                  rw [h3]; exact h2
                have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
                push_cast
                linarith only [h4, hj]
              have h3 : Real.logb 2 (max B₁ T) ≤ ((m₁ + j : ℕ) : ℝ) / (J : ℝ) := by
                rw [le_div_iff₀ hJ0]; linarith
              calc max B₁ T = (2 : ℝ) ^ Real.logb 2 (max B₁ T) :=
                    (Real.rpow_logb (by norm_num) (by norm_num)
                      (by have hh := le_max_left B₁ T; linarith only [hh, hB₁3])).symm
                _ ≤ (2 : ℝ) ^ (((m₁ + j : ℕ) : ℝ) / (J : ℝ)) :=
                    (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mpr h3
            have hN0 : N0 ≤ B (m₁ + j) := le_trans hB₁N0 (le_trans (le_max_left _ _) hge)
            -- `(log b)^10 * (K c) ≥ 1`
            have hlog_ge : (1 : ℝ) / 16 * Real.log U ≤ Real.log (B (m₁ + j)) := by
              have hTle : T ≤ B (m₁ + j) := le_trans (le_max_right _ _) hge
              have h1 : Real.log T ≤ Real.log (B (m₁ + j)) := by
                apply Real.log_le_log (by linarith) hTle
              have h2 : Real.log T = (1 : ℝ) / 16 * Real.log U := by
                rw [hTdef, Real.log_rpow hU0]
              linarith only [h1, h2]
            have hdelta : 1 ≤ (Real.log (B (m₁ + j))) ^ 10 * (K * c) := by
              have h1 : ((1 : ℝ) / 16 * Real.log U) ^ 10 ≤ (Real.log (B (m₁ + j))) ^ 10 :=
                pow_le_pow_left₀ (by positivity) hlog_ge 10
              have h2 : ((1 : ℝ) / 16 * Real.log U) ^ 10 = (Real.log U) ^ 10 / K := by
                rw [hKdef]; field_simp
              have h3 : 1 ≤ (Real.log U) ^ 10 * c := by
                have h4 : (Real.log U) ^ (-(10 : ℝ)) = ((Real.log U) ^ 10)⁻¹ := by
                  rw [Real.rpow_neg (le_of_lt hL0)]; simp
                rw [h4, inv_eq_one_div] at hc
                have hp : (0 : ℝ) < (Real.log U) ^ 10 := pow_pos hL0 10
                have h5 := mul_le_mul_of_nonneg_right hc (le_of_lt hp)
                rw [div_mul_cancel₀ _ (ne_of_gt hp)] at h5
                linarith only [h5]
              have hKne : K ≠ 0 := ne_of_gt hK0
              have h6 : (Real.log U) ^ 10 / K * (K * c) = (Real.log U) ^ 10 * c := by
                field_simp
              calc 1 ≤ (Real.log U) ^ 10 * c := h3
                _ = (Real.log U) ^ 10 / K * (K * c) := h6.symm
                _ ≤ (Real.log (B (m₁ + j))) ^ 10 * (K * c) := by
                    exact mul_le_mul_of_nonneg_right (by rw [← h2]; exact h1)
                      (by nlinarith only [hc0, hK0])
            have hdelta_le : K * c ≤ B (m₁ + j) / 10 := by
              have h1 : K * c ≤ K * α := mul_le_mul_of_nonneg_left hcα (le_of_lt hK0)
              have h2a : 10 * K * α ≤ B (m₁ + j) := le_trans hB₁K (le_trans (le_max_left _ _) hge)
              have h2 : K * α * 10 ≤ B (m₁ + j) := by linarith only [h2a]
              linarith only [h1, h2]
            exact hmain (B (m₁ + j)) (K * c) hN0 hdelta hdelta_le
          calc (∑ j ∈ Finset.range (M + 1 - m₁),
                (NearCollisions.mainCount α (B (m₁ + j)) (K * c) : ℝ))
              ≤ ∑ j ∈ Finset.range (M + 1 - m₁),
                  C₀ * (K * c) * B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2 :=
                Finset.sum_le_sum hterm
            _ = C₀ * (K * c) * ∑ j ∈ Finset.range (M + 1 - m₁),
                  B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2 := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            _ ≤ C₀ * (K * c) * (4 * (J : ℝ) * (B M * (Real.log (B M)) ^ 2)) := by
                have hBm₁1 : (1 : ℝ) ≤ B m₁ := by rw [hBdef]; exact Real.one_le_rpow (by norm_num) (by positivity)
                have hgeom := geom_net_log_sq J hJ (B m₁) hBm₁1 (M - m₁)
                have hKm : M + 1 - m₁ = (M - m₁) + 1 := by omega
                have hBj : ∀ j : ℕ, B (m₁ + j) = (B m₁) * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ)) := by
                  intro j
                  rw [hBdef, ← rpow_index_add]
                have hsum_eq : (∑ j ∈ Finset.range (M + 1 - m₁),
                      B (m₁ + j) * (Real.log (B (m₁ + j))) ^ 2)
                    = ∑ j ∈ Finset.range ((M - m₁) + 1),
                      ((B m₁) * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ))) *
                        (Real.log ((B m₁) * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ)))) ^ 2 := by
                  rw [hKm]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [hBj j]
                rw [hsum_eq]
                have htop : (B m₁) * (2 : ℝ) ^ ((((M - m₁) : ℕ) : ℝ) / (J : ℝ)) = B M := by
                  rw [← hBj (M - m₁)]
                  rw [Nat.add_sub_cancel' hcase]
                have hKm1 : (0 : ℝ) ≤ C₀ * (K * c) := by
                  have hkc : (0:ℝ) < K * c := by nlinarith only [hc0, hK0]
                  exact mul_nonneg (le_of_lt hC₀) (le_of_lt hkc)
                calc C₀ * (K * c) * (∑ j ∈ Finset.range ((M - m₁) + 1),
                      ((B m₁) * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ))) *
                        (Real.log ((B m₁) * (2 : ℝ) ^ ((j : ℝ) / (J : ℝ)))) ^ 2)
                    ≤ C₀ * (K * c) * (4 * (J : ℝ) * (((B m₁) * (2 : ℝ) ^ ((((M - m₁) : ℕ) : ℝ) / (J : ℝ))) *
                        (Real.log ((B m₁) * (2 : ℝ) ^ ((((M - m₁) : ℕ) : ℝ) / (J : ℝ)))) ^ 2)) :=
                      mul_le_mul_of_nonneg_left hgeom hKm1
                  _ = C₀ * (K * c) * (4 * (J : ℝ) * (B M * (Real.log (B M)) ^ 2)) := by rw [htop]
            _ ≤ C₀ * (K * c) * (4 * (J : ℝ) * (U * (Real.log U) ^ 2)) := by
                have h1 : B M * (Real.log (B M)) ^ 2 ≤ U * (Real.log U) ^ 2 := by
                  have h2 : Real.log (B M) ^ 2 ≤ (Real.log U) ^ 2 := pow_le_pow_left₀ hlogBM0 hlogBM 2
                  exact mul_le_mul hBM h2 (sq_nonneg _) (by linarith only [hU0])
                have h0 : (0 : ℝ) ≤ C₀ * (K * c) * 4 * (J : ℝ) := by
                  have hkc : (0:ℝ) < K * c := by nlinarith only [hc0, hK0]
                  exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hC₀) (le_of_lt hkc))
                    (by norm_num)) (le_of_lt hJ0)
                have h2 : 4 * (J : ℝ) * (B M * (Real.log (B M)) ^ 2) ≤ 4 * (J : ℝ) * (U * (Real.log U) ^ 2) := by
                  apply mul_le_mul_of_nonneg_left h1
                  linarith only [hJ0]
                have h3 : (0 : ℝ) ≤ C₀ * (K * c) := by
                  have hkc : (0:ℝ) < K * c := by nlinarith only [hc0, hK0]
                  exact mul_nonneg (le_of_lt hC₀) (le_of_lt hkc)
                calc C₀ * (K * c) * (4 * (J : ℝ) * (B M * (Real.log (B M)) ^ 2))
                    ≤ C₀ * (K * c) * (4 * (J : ℝ) * (U * (Real.log U) ^ 2)) :=
                      mul_le_mul_of_nonneg_left h2 h3
                  _ = C₀ * (K * c) * (4 * (J : ℝ) * (U * (Real.log U) ^ 2)) := rfl
            _ = 4 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 := by ring
        linarith only [hhead, htail]
      · -- `m₁ > M+1`: everything is crude
        have hcase' : M < m₁ := Nat.lt_of_not_le hcase
        have hterm : ∀ m ∈ Finset.range (M + 1), (NearCollisions.mainCount α (B m) (K * c) : ℝ)
            ≤ (2 * max B₁ T + 1) ^ 4 := by
          intro m hm
          have hm' : m < M + 1 := Finset.mem_range.1 hm
          have hlt : m < m₁ := by omega
          have hBlt : B m < max B₁ T := by
            rw [hBdef]
            have h1 : ((m : ℝ)) < (J : ℝ) * Real.logb 2 (max B₁ T) := by
              have h2 : m < ⌈(J : ℝ) * Real.logb 2 (max B₁ T)⌉₊ := by rw [← hm₁def]; exact hlt
              exact (Nat.lt_ceil).1 h2
            have h3 : ((m : ℝ) / (J : ℝ)) < Real.logb 2 (max B₁ T) := by
              rw [div_lt_iff₀ hJ0]; linarith
            calc (2 : ℝ) ^ ((m : ℝ) / (J : ℝ))
                < (2 : ℝ) ^ Real.logb 2 (max B₁ T) :=
                  (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mpr h3
              _ = max B₁ T := Real.rpow_logb (by norm_num) (by norm_num)
                  (by have hh := le_max_left B₁ T; linarith only [hh, hB₁3])
          have hBm0 : (0 : ℝ) ≤ B m := by rw [hBdef]; positivity
          have hle := mainCount_le_pow4 α (B m) (K * c) hBm0
          have hle2 : (2 * B m + 1) ^ 4 ≤ (2 * max B₁ T + 1) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hBlt]) 4
          linarith only [hle, hle2]
        have h1 : (∑ m ∈ Finset.range (M + 1), (NearCollisions.mainCount α (B m) (K * c) : ℝ))
            ≤ (M + 1 : ℝ) * (2 * max B₁ T + 1) ^ 4 := by
          calc (∑ m ∈ Finset.range (M + 1), (NearCollisions.mainCount α (B m) (K * c) : ℝ))
              ≤ ∑ m ∈ Finset.range (M + 1), (2 * max B₁ T + 1) ^ 4 := Finset.sum_le_sum hterm
            _ = (M + 1 : ℝ) * (2 * max B₁ T + 1) ^ 4 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        have h2 : (M + 1 : ℝ) ≤ (m₁ : ℝ) := by
          have h2' : M + 1 ≤ m₁ := by omega
          exact_mod_cast h2'
        have h3 : (0 : ℝ) ≤ (2 * max B₁ T + 1) ^ 4 := by positivity
        have h4 : (0 : ℝ) ≤ 4 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 := by positivity
        calc (∑ m ∈ Finset.range (M + 1), (NearCollisions.mainCount α (B m) (K * c) : ℝ))
            ≤ (M + 1 : ℝ) * (2 * max B₁ T + 1) ^ 4 := h1
          _ ≤ (m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4 := by
              apply mul_le_mul_of_nonneg_right h2 h3
          _ ≤ (m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4 + 4 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 := by
              linarith
    -- *** numerical bounds for the two pieces ***
    have hP_le : P ≤ p₀ + 2 * B₁ + 2 * T := by
      have h3 : max B₁ T ≤ B₁ + T := max_le (by linarith only [hT1]) (by linarith only [hB₁1])
      have h5 : max p₀ (2 * max B₁ T) ≤ max p₀ (2 * (B₁ + T)) :=
        max_le_max le_rfl (by linarith only [h3])
      have h6 : max p₀ (2 * (B₁ + T)) ≤ p₀ + 2 * (B₁ + T) :=
        max_le (by linarith only [hp₀0, hB₁1, hT1]) (by linarith only [hp₀0, hB₁1, hT1])
      rw [hPdef]
      linarith only [h5, h6]
    have hQle : (Q : ℝ) ≤ (1 + α) * P + α + α ^ 2 + c + 2 := by
      have h2 : (Q : ℝ) = ((⌈(1 + α) * P + α + α ^ 2 + c⌉₊ : ℕ) : ℝ) + 1 := by
        rw [hQdef]; push_cast; ring
      have h4 : (0 : ℝ) ≤ (1 + α) * P + α + α ^ 2 + c := by
        nlinarith only [hP0, hα0, sq_nonneg α, hc0]
      have h5 := Nat.ceil_lt_add_one h4
      have h6 : ((⌈(1 + α) * P + α + α ^ 2 + c⌉₊ : ℕ) : ℝ) ≤ (1 + α) * P + α + α ^ 2 + c + 1 := by
        push_cast at h5 ⊢
        linarith only [h5]
      linarith only [h2, h6]
    have hQT : (Q : ℝ) ≤ C_Q * T := by
      have h := hQ_bound hα0 hα1 hcα hT1 hp₀0 hB₁0 hP_le hQle
      simpa only [hC_Qdef] using h
    have hcrude1 : 2 * ((Q : ℝ) ^ 4) ≤ C₁ * (1 + Real.log U) * U ^ ((1 : ℝ) / 4) :=
      hQ_pow_bound (Q := Q) (U := U) (C_Q := C_Q) (C₁ := C₁) (T := T) (L := Real.log U)
        (le_of_lt hC_Q0) (by rw [hC₁def]; have hp := pow_pos hC_Q0 4; linarith only [hC_S0, hp]) (le_of_lt hC₁0) hL hQT hT4
        (Real.rpow_nonneg (le_of_lt hU0) _)
    have hm₁le : (m₁ : ℝ) ≤ (2 * (J : ℝ) + 1) * (Real.log B₁ + 2) * (1 + Real.log U) := by
      have h1 : (m₁ : ℝ) ≤ (J : ℝ) * Real.logb 2 (max B₁ T) + 1 := by
        have hpos : (0 : ℝ) ≤ (J : ℝ) * Real.logb 2 (max B₁ T) := by
          apply mul_nonneg (le_of_lt hJ0)
          exact le_of_lt (Real.logb_pos (by norm_num) (by linarith only [hB₁3, le_max_left B₁ T]))
        have h := Nat.ceil_lt_add_one hpos
        have hm₁' : m₁ = ⌈(J : ℝ) * Real.logb 2 (max B₁ T)⌉₊ := hm₁def
        rw [hm₁']
        push_cast at h ⊢
        linarith only [h]
      exact hm1_aux hJ0 hT1 hB₁1 hB₁0 hU0 hTdef (by linarith only [hL]) h1
    have hcrude2 : 2 * ((m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4) ≤ C₁ * (1 + Real.log U) * U ^ ((1 : ℝ) / 4) :=
      hcrude2_bound (U := U) (B₁ := B₁) (T := T) (C_S := C_S) (C₁ := C₁) (L := Real.log U)
        (J := (J : ℝ)) (m₁ := m₁)
        (hT1 := hT1) (hB₁1 := hB₁1) (hL1 := hL) (hJ1 := hJ1) (hm := hm₁le)
        (hCS := by rw [hC_Sdef]) (hlogB₁ := hlogB₁)
        (hC₁ := by rw [hC₁def]; have hp := pow_pos hC_Q0 4; linarith only [hC_S0, hp]) (hC₁0 := le_of_lt hC₁0)
        (hC_S0 := hC_S0) (hT4 := hT4)
        (hU4 := Real.rpow_nonneg (le_of_lt hU0) _)
    have hnum : C₁ * (1 + Real.log U) * U ^ ((1 : ℝ) / 4) ≤ c * U * (Real.log U) ^ 2 :=
      crude_bound hU3 (le_of_lt hC₁0) hc hUbig
    have hA : 2 * ((Q : ℝ) ^ 4) ≤ c * U * (Real.log U) ^ 2 := le_trans hcrude1 hnum
    have hB : 2 * ((m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4) ≤ c * U * (Real.log U) ^ 2 :=
      le_trans hcrude2 hnum
    have hcard_final : (lem7Count α U c : ℝ) ≤
        2 * ((Q : ℝ) ^ 4) + 2 * ((m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4)
          + 8 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 := by
      have h1 : lem7Count α U c ≤ 2 * S1.card := lem7Count_le_two_mul_card α U c
      have h2 : (S1.card : ℝ) ≤ (Ss.card : ℝ) + (Sb.card : ℝ) := by exact_mod_cast hcard1
      have h3 : (Ss.card : ℝ) ≤ (Q : ℝ) ^ 4 := by exact_mod_cast hSs_bound
      have h4 : (Sb.card : ℝ) ≤ (m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4
          + 4 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 :=
        le_trans hSb_card hsum_bound
      have h5 : 8 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2
          = 2 * (4 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2) := by ring
      have h6 : (lem7Count α U c : ℝ) ≤ 2 * (S1.card : ℝ) := by exact_mod_cast h1
      linarith only [h6, h2, h3, h4, h5]
    have hfinal : 2 * ((Q : ℝ) ^ 4) + 2 * ((m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4)
        + 8 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2
        ≤ (2 + 8 * (J : ℝ) * C₀ * K) * (c * U * (Real.log U) ^ 2) := by
      have hE : 8 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2
          = 8 * (J : ℝ) * C₀ * K * (c * U * (Real.log U) ^ 2) := by ring
      have hexp : (2 + 8 * (J : ℝ) * C₀ * K) * (c * U * (Real.log U) ^ 2)
          = c * U * (Real.log U) ^ 2 + c * U * (Real.log U) ^ 2
            + 8 * (J : ℝ) * C₀ * K * (c * U * (Real.log U) ^ 2) := by ring
      linarith only [hA, hB, hE, hexp]
    calc (lem7Count α U c : ℝ)
        ≤ 2 * ((Q : ℝ) ^ 4) + 2 * ((m₁ : ℝ) * (2 * max B₁ T + 1) ^ 4)
          + 8 * (J : ℝ) * C₀ * (K * c) * U * (Real.log U) ^ 2 := hcard_final
      _ ≤ (2 + 8 * (J : ℝ) * C₀ * K) * (c * U * (Real.log U) ^ 2) := hfinal
      _ = (2 + 8 * (J : ℝ) * C₀ * K) * c * U * (Real.log U) ^ 2 := by ring

end Dirichlet4
