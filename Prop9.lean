import Assumed
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 9

`(1/T)∫_T^{2T} ‖A‖² = (log T)²(1 + o(1))`, where `A α T t = ∑_{n₁,n₂≥0} (n₁⋆n₂⋆)^{-1/2-it} Φ(n₁⋆n₂⋆/N)`
with `N = δT` and `δ = (log T)^{-1/4}`.

This file reduces `A` to an exponential sum, so that the assumed Lemma 3 applies, and collects the
two arithmetic inputs the estimate needs.
-/

namespace D4

/-! ## 1. `A` as an exponential sum -/

/-- The product `ν(p) = n₁⋆n₂⋆`. -/
def nu (α : ℝ) (p : ℕ × ℕ) : ℝ := nstar α p.1 * nstar α p.2

/-- The box of pairs over which `DP α X ·` sums. -/
def pairBox (α X : ℝ) : Finset (ℕ × ℕ) :=
  Finset.range (⌊2 * X / α⌋₊ + 1) ×ˢ Finset.range (⌊2 * X / α⌋₊ + 1)

lemma nu_pos {α : ℝ} (hα : 0 < α) (p : ℕ × ℕ) : 0 < nu α p :=
  mul_pos (nstar_pos hα _) (nstar_pos hα _)

/-- `DP` as a sum over pairs. -/
lemma DP_eq_sum (α X t : ℝ) :
    DP α X t = ∑ p ∈ pairBox α X,
      (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / X) : ℂ)) := by
  unfold DP pairBox nu nstar
  rw [Finset.sum_product]

/-- The amplitude and the frequency of the pair `p`. -/
noncomputable def ampW (α X : ℝ) (p : ℕ × ℕ) : ℝ := (nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / X)
/-- The complex amplitude: `ν^{-1/2}Φ(ν/X)`, written with the complex power so that it matches
`DP` syntactically. -/
noncomputable def ampC (α X : ℝ) (p : ℕ × ℕ) : ℂ :=
  (((nu α p : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ)) * (Phi (nu α p / X) : ℂ)
noncomputable def lam (α : ℝ) (p : ℕ × ℕ) : ℝ := -Real.log (nu α p)

/-- Splitting the complex power: `ν^{-1/2-it} = ν^{-1/2}·e^{i(-log ν)t}`. -/
lemma cpow_factor {ν t : ℝ} (hν : 0 < ν) :
    (((ν : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)))
      = (((ν : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ)) *
        Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
  have hν0 : ((ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hν
  have hlog : Complex.log ((ν : ℝ) : ℂ) = ((Real.log ν : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (le_of_lt hν)]
  have hsplit : Complex.log ((ν : ℝ) : ℂ) * (-(1 / 2 + (t : ℂ) * Complex.I))
      = (-(1 / 2 : ℝ) : ℂ) * Complex.log ((ν : ℝ) : ℂ)
        + Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ) := by
    rw [hlog]; push_cast; ring
  have h2 : Complex.exp ((-(1 / 2 : ℝ) : ℂ) * Complex.log ((ν : ℝ) : ℂ))
      = (((ν : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hν0, hlog]
    congr 1
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hν0, hsplit, Complex.exp_add, h2]

/-- **`A` is an exponential sum.** -/
lemma A_eq_expSum {α : ℝ} (hα : 0 < α) (T t : ℝ) :
    A α T t = ∑ p ∈ pairBox α (cutN T),
      ampC α (cutN T) p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ)) := by
  rw [A, DP_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hν := nu_pos hα p
  rw [cpow_factor hν]
  unfold ampC lam
  ring

lemma norm_ampC {α : ℝ} (X : ℝ) (p : ℕ × ℕ) (hν : 0 < nu α p) :
    ‖ampC α X p‖ = ampW α X p := by
  unfold ampC ampW
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Phi_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos hν]
  have h2 : ((-(1 / 2 : ℝ)) : ℂ).re = -(1 / 2) := by simp
  rw [h2]

lemma ampW_nonneg {α : ℝ} (hα : 0 < α) (X : ℝ) (p : ℕ × ℕ) : 0 ≤ ampW α X p := by
  unfold ampW
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt (nu_pos hα p)) _) (Phi_nonneg _)

/-! ## 2. Multiplicities: equal products force the pairs to agree up to order -/

/-- **Pair structure.** For irrational `α`, two pairs with the same shifted product agree up to
order.  (Expanding `(n₁+α)(n₂+α) = (m₁+α)(m₂+α)`, the `α²` cancels, so the relation is linear in
`α`; irrationality forces both the linear and the constant coefficient to vanish.) -/
lemma nu_eq_swap {α : ℝ} (hα : Irrational α) {p p' : ℕ × ℕ} (h : nu α p = nu α p') :
    p' = p ∨ p' = (p.2, p.1) := by
  obtain ⟨n₁, n₂⟩ := p
  obtain ⟨m₁, m₂⟩ := p'
  simp only [nu, nstar] at h
  have hEq : ((n₁ : ℝ) * (n₂ : ℝ) - (m₁ : ℝ) * (m₂ : ℝ))
      + α * ((n₁ : ℝ) + (n₂ : ℝ) - (m₁ : ℝ) - (m₂ : ℝ)) = 0 := by
    nlinarith [h]
  set S : ℤ := (n₁ : ℤ) + (n₂ : ℤ) - (m₁ : ℤ) - (m₂ : ℤ) with hSdef
  set K : ℤ := (n₁ : ℤ) * (n₂ : ℤ) - (m₁ : ℤ) * (m₂ : ℤ) with hKdef
  have hSR : (S : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) - (m₁ : ℝ) - (m₂ : ℝ) := by
    rw [hSdef]; push_cast; ring
  have hKR : (K : ℝ) = (n₁ : ℝ) * (n₂ : ℝ) - (m₁ : ℝ) * (m₂ : ℝ) := by
    rw [hKdef]; push_cast; ring
  have hS0 : S = 0 := by
    rcases eq_or_ne S 0 with h0 | hne
    · exact h0
    · exfalso
      have hSRne : (S : ℝ) ≠ 0 := by exact_mod_cast hne
      have hmul : α * (S : ℝ) = -((K : ℝ)) := by
        have h' := hEq
        rw [← hSR, ← hKR] at h'
        linarith [h']
      have hαval : α = -((K : ℝ)) / (S : ℝ) := by
        field_simp
        linarith [hmul]
      have hq : ∃ q : ℚ, α = (q : ℝ) := by
        refine ⟨-((K : ℚ)) / ((S : ℚ)), ?_⟩
        have hSq : ((S : ℚ)) ≠ 0 := by exact_mod_cast hne
        rw [hαval]
        push_cast
        ring
      obtain ⟨q, hq'⟩ := hq
      exact hα ⟨q, hq'.symm⟩
  have hS0' : (S : ℝ) = 0 := by rw [hS0]; simp
  have hsum : (n₁ : ℝ) + (n₂ : ℝ) = (m₁ : ℝ) + (m₂ : ℝ) := by
    rw [hSR] at hS0'; linarith [hS0']
  have hprod : (n₁ : ℝ) * (n₂ : ℝ) = (m₁ : ℝ) * (m₂ : ℝ) := by
    have h' := hEq
    rw [← hKR, ← hSR] at h'
    rw [hS0'] at h'
    have hK0 : (K : ℝ) = 0 := by linarith [h']
    rw [hKR] at hK0
    linarith [hK0]
  have hquad : ((n₁ : ℝ) - (m₁ : ℝ)) * ((n₁ : ℝ) - (m₂ : ℝ)) = 0 := by
    nlinarith [hsum, hprod]
  have hcases : n₁ = m₁ ∨ n₁ = m₂ := by
    rcases mul_eq_zero.1 hquad with h' | h'
    · left
      have h1 : (n₁ : ℝ) = (m₁ : ℝ) := by linarith
      exact_mod_cast h1
    · right
      have h1 : (n₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact_mod_cast h1
  rcases hcases with h' | h'
  · left
    have h2 : (n₂ : ℝ) = (m₂ : ℝ) := by
      have h1 : (n₁ : ℝ) = (m₁ : ℝ) := by exact_mod_cast h'
      linarith [hsum]
    have hn2 : n₂ = m₂ := by exact_mod_cast h2
    rw [h', hn2]
  · right
    have h2 : (n₂ : ℝ) = (m₁ : ℝ) := by
      have h1 : (n₁ : ℝ) = (m₂ : ℝ) := by exact_mod_cast h'
      linarith [hsum]
    have hn2 : n₂ = m₁ := by exact_mod_cast h2
    rw [h', hn2]

/-! ## 3. The fiber of `nu`, and the main-term identity -/

lemma nu_swap (α : ℝ) (p : ℕ × ℕ) : nu α (p.2, p.1) = nu α p := by
  simp only [nu, nstar]; ring

lemma swap_mem_pairBox {α X : ℝ} {p : ℕ × ℕ} :
    (p.2, p.1) ∈ pairBox α X ↔ p ∈ pairBox α X := by
  simp only [pairBox, Finset.mem_product, Finset.mem_range]
  tauto

/-- The equal-product class of a pair: `{p}` for a square pair `p = (n,n)`, and `{p, swap p}`
otherwise.  This is `r(ν) ∈ {1,2}`. -/
lemma fiber_nu {α : ℝ} (hα : Irrational α) {X : ℝ} {p : ℕ × ℕ} (hp : p ∈ pairBox α X) :
    (pairBox α X).filter (fun p' => nu α p' = nu α p)
      = if p.1 = p.2 then {p} else {p, (p.2, p.1)} := by
  have hsp : ∀ (_ : p.1 = p.2), (p.2, p.1) = p := by
    intro h
    refine Prod.ext ?_ ?_ <;> simp [h]
  by_cases h : p.1 = p.2
  · rw [if_pos h]
    ext p'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hν⟩
      rcases nu_eq_swap hα hν.symm with h'' | h''
      · exact h''
      · exact h''.trans (hsp h)
    · rintro rfl
      exact ⟨hp, rfl⟩
  · rw [if_neg h]
    ext p'
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hν⟩
      rcases nu_eq_swap hα hν.symm with h'' | h''
      · exact Or.inl h''
      · exact Or.inr h''
    · rintro (rfl | rfl)
      · exact ⟨hp, rfl⟩
      · exact ⟨swap_mem_pairBox.2 hp, nu_swap α p⟩

/-- Summing over the equal-product class of `p` multiplies the weight by `r(ν_p)`. -/
lemma fiber_sum {α : ℝ} (hα : Irrational α) {X : ℝ} {p : ℕ × ℕ} (hp : p ∈ pairBox α X)
    (w : ℝ → ℝ) :
    ∑ p' ∈ (pairBox α X).filter (fun p' => nu α p' = nu α p), w (nu α p')
      = (if p.1 = p.2 then 1 else 2) * w (nu α p) := by
  rw [fiber_nu hα hp]
  by_cases h : p.1 = p.2
  · rw [if_pos h, Finset.sum_singleton, if_pos h]; ring
  · rw [if_neg h, if_neg h, Finset.sum_pair]
    · rw [nu_swap]; ring
    · intro he
      exact h (by simpa using congrArg Prod.fst he)

/-- **Main-term identity.**  The diagonal of Lemma 3, summed over the pair box, is
`∑_ν r(ν)² Φ(ν/N)²/ν = 2∑_p Φ(ν_p/N)²/ν_p − ∑_{n} Φ((n⋆)²/N)²/(n⋆)²`: the `r² = 2r − 1_square`
step of the paper. -/
lemma main_term_eq {α : ℝ} (hα : Irrational α) (X : ℝ) (w : ℝ → ℝ) :
    ∑ p ∈ pairBox α X,
        w (nu α p) * (∑ p' ∈ (pairBox α X).filter (fun p' => nu α p' = nu α p), w (nu α p'))
      = 2 * ∑ p ∈ pairBox α X, (w (nu α p)) ^ 2
        - ∑ p ∈ (pairBox α X).filter (fun p => p.1 = p.2), (w (nu α p)) ^ 2 := by
  have step : ∀ p ∈ pairBox α X,
      w (nu α p) * (∑ p' ∈ (pairBox α X).filter (fun p' => nu α p' = nu α p), w (nu α p'))
        = (if p.1 = p.2 then (1 : ℝ) else 2) * (w (nu α p)) ^ 2 := by
    intro p hp
    rw [fiber_sum hα hp]
    ring
  rw [Finset.sum_congr rfl step]
  have hpt : ∀ p : ℕ × ℕ, (if p.1 = p.2 then (1 : ℝ) else 2) * (w (nu α p)) ^ 2
      = 2 * (w (nu α p)) ^ 2 - (if p.1 = p.2 then (w (nu α p)) ^ 2 else 0) := by
    intro p; by_cases h : p.1 = p.2 <;> (simp [h]; try ring)
  rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite]
  simp

/-! ## 4. The two arithmetic inputs that remain

Both are stated here with the exact form Proposition 9 consumes.  Neither is in the paper; they are
the two places where its proof says "one can check".

* `ShiftedDivisorSum` is the smooth shifted divisor sum.  It is *not* new mathematics: it follows
  from the project's own `DivisorSumHyp`
  (`∑_{n≤K} τ(n)/n = ½(log K)² + O(log K)`) by comparing the shifted lattice `(n₁+α)(n₂+α)` with
  the plain one, the difference being `O_α(log Y)`; and `Φ²` is sandwiched between `1_{ν≤Y}` and
  `1_{ν≤2Y}`.
* `NearCollisionSum` is the dyadic near-collision bound.  It follows from `Lemma7Hyp` by
  decomposing the box into windows `K ≤ ν_p < 2K`: in a window, `amp_p amp_{p'} ≤ 1/K` and
  `|ν_p − ν_{p'}| ≤ 3KC/T`, so Lemma 7 at `U = 2K`, `c = 3KC/T` gives
  `≤ 12(C/T)K(log K)²` per window, i.e. `≪ Cδ(log T)²` summed dyadically, plus `O(1)` from the
  windows where Lemma 7's range `(log U)^{-10} ≤ c ≤ α` fails.
-/

/-- The smooth shifted divisor sum: `∑_p Φ(ν_p/Y)²/ν_p = ½(log Y)² + O_α(log Y)`. -/
def ShiftedDivisorSum (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    |∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p - (Real.log Y) ^ 2 / 2|
      ≤ C * (1 + Real.log Y)

/-- **The genuine near-collision sum**, restated for the class with both coordinates `≥ 1`.

The restriction is not cosmetic: `lem7Count`'s box is `Icc 1 ⌊U/α⌋`, so Lemma 7 cannot count any
pair with a zero coordinate, and three independent audits showed the mixed class `(0,m),(a,b)`
reduces to `‖ab/α‖`, which `hexp` (a *lower* bound on `‖kα‖`) cannot control.  The index-0 rows are
handled in the assembly by splitting `A = A₀ + A₁`, where `A₀` contributes only `O_α(log N)` to
`‖A‖²`, i.e. `o(log²T)`.

The two other restrictions are forced as well: `3 ≤ T` because at `T = 1+ε` one has
`cutN T ≈ ε^{-1/4} → ∞` while `delta T * (log T)² ≈ ε^{7/4} → 0`; and `6 C₀ delta T ≤ α` because
Lemma 7 requires the collision width `c` to satisfy `c ≤ α`, and at the top window `c ≈ 6C₀δ_T`. -/
def NearCollisionSum (α : ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (T C₀ : ℝ), 3 ≤ T → 1 ≤ C₀ → 6 * C₀ * delta T ≤ α →
    ∑ p ∈ (pairBox α (cutN T)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
        ∑ p' ∈ ((pairBox α (cutN T)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2)).filter (fun p' =>
            p' ≠ p ∧ nu α p' ≠ nu α p ∧ |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T),
          ampW α (cutN T) p * ampW α (cutN T) p'
      ≤ C₁ * (1 + C₀ * delta T * (Real.log T) ^ 2)

/-! ## 5. The shifted divisor sum

`∑_p Φ(ν_p/Y)²/ν_p = ½(log Y)² + O_α(log Y)`.

Route: `Φ²` is sandwiched between `1_{ν≤Y}` and `1_{ν≤2Y}`, so it suffices to compute the *sharp*
shifted count.  That in turn is compared with the plain pair sum
`U(K) = ∑_{n₁n₂ ≤ K} 1/(n₁n₂) = ∑_{n ≤ K} τ(n)/n`, whose asymptotic is `DivisorSumHyp`
(proved in §13 below).  The comparison costs `O_α(log Y)`: dropping
`1/((n₁+α)(n₂+α)) ≤ 1/(n₁n₂)` gives the upper bound, and the first-order expansion
`1/((n₁+α)(n₂+α)) ≥ (1/(n₁n₂))(1 − α/n₁ − α/n₂)` gives the lower one.
-/

/-- The plain pair sum over products `≤ K`. -/
noncomputable def pairSum (K : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ K),
    1 / ((p.1 : ℝ) * (p.2 : ℝ))

/-- Each antidiagonal term equals `1/n`. -/
lemma antidiag_term (n : ℕ) (hn : n ≠ 0) :
    ∑ p ∈ n.divisorsAntidiagonal, 1 / ((p.1 : ℝ) * (p.2 : ℝ))
      = ((n.divisorsAntidiagonal.card : ℝ)) / (n : ℝ) := by
  have hterm : ∀ p ∈ n.divisorsAntidiagonal, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) = 1 / (n : ℝ) := by
    intro p hp
    have h : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.1 hp).1
    have h' : ((p.1 : ℝ) * (p.2 : ℝ)) = (n : ℝ) := by rw [← Nat.cast_mul, h]
    rw [h']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

lemma disjoint_antidiag {n m : ℕ} (h : n ≠ m) :
    Disjoint (n.divisorsAntidiagonal) (m.divisorsAntidiagonal) := by
  rw [Finset.disjoint_left]
  intro p hpn hpm
  rw [Nat.mem_divisorsAntidiagonal] at hpn hpm
  exact h (hpn.1.symm.trans hpm.1)

lemma biUnion_antidiag (K : ℕ) :
    (Finset.Icc 1 K).biUnion (fun n => n.divisorsAntidiagonal)
      = (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ K) := by
  ext p
  simp only [Finset.mem_biUnion, Nat.mem_divisorsAntidiagonal, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨n, ⟨hn1, hnK⟩, hpn, hn0⟩
    have hp1 : 1 ≤ p.1 := by
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · rw [h, zero_mul] at hpn; omega
      · exact h
    have hp2 : 1 ≤ p.2 := by
      rcases Nat.eq_zero_or_pos p.2 with h | h
      · rw [h, mul_zero] at hpn; omega
      · exact h
    have h1K : p.1 ≤ K := by
      calc p.1 = p.1 * 1 := by ring
        _ ≤ p.1 * p.2 := Nat.mul_le_mul_left _ hp2
        _ = n := hpn
        _ ≤ K := hnK
    have h2K : p.2 ≤ K := by
      calc p.2 = 1 * p.2 := by ring
        _ ≤ p.1 * p.2 := Nat.mul_le_mul_right _ hp1
        _ = n := hpn
        _ ≤ K := hnK
    exact ⟨⟨⟨hp1, h1K⟩, ⟨hp2, h2K⟩⟩, by rw [hpn]; exact hnK⟩
  · rintro ⟨⟨⟨hp1, hp1K⟩, ⟨hp2, hp2K⟩⟩, hle⟩
    have hne : p.1 * p.2 ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact ⟨p.1 * p.2, ⟨Nat.one_le_iff_ne_zero.2 hne, hle⟩, rfl, hne⟩

/-- **The divisor bijection**: `∑_{n≤K} τ(n)/n = ∑_{n₁n₂≤K} 1/(n₁n₂)`. -/
lemma divSum_eq_pairSum (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, ((n.divisorsAntidiagonal.card : ℝ)) / (n : ℝ) = pairSum K := by
  rw [pairSum]
  have h1 : ∀ n ∈ Finset.Icc 1 K, ((n.divisorsAntidiagonal.card : ℝ)) / (n : ℝ)
      = ∑ p ∈ n.divisorsAntidiagonal, 1 / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have : (1 : ℕ) ≤ n := (Finset.mem_Icc.1 hn).1
      omega
    exact (antidiag_term n hn0).symm
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion
    (fun n _ m _ hnm => disjoint_antidiag hnm), biUnion_antidiag]

/-- The plain pair sum has the divisor asymptotic. -/
lemma pairSum_asymptotic (hD : DivisorSumHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
      |pairSum K - (Real.log (K : ℝ)) ^ 2 / 2| ≤ C * (1 + Real.log (K : ℝ)) := by
  obtain ⟨C, hC, hCb⟩ := hD
  exact ⟨C, hC, fun K hK => by rw [← divSum_eq_pairSum]; exact hCb K hK⟩

/-! ## 6. The sharp shifted count and the sandwich -/

/-- The sharp shifted count `∑_{ν_p ≤ Y} 1/ν_p`. -/
noncomputable def sharpShift (α Y : ℝ) : ℝ :=
  ∑ p ∈ pairBox α Y, if nu α p ≤ Y then 1 / nu α p else 0

lemma Phi_sq_le_one (x : ℝ) : (Phi x) ^ 2 ≤ 1 := by
  have h1 := Phi_nonneg x
  have h2 := Phi_le_one x
  nlinarith

/-- `Φ(ν/Y)²/ν ≤ 1/ν`. -/
lemma Phi_sq_div_le {α : ℝ} (hα : 0 < α) {Y : ℝ} (p : ℕ × ℕ) :
    (Phi (nu α p / Y)) ^ 2 / nu α p ≤ 1 / nu α p := by
  have h1 : (Phi (nu α p / Y)) ^ 2 ≤ 1 := Phi_sq_le_one _
  have hν' : (0:ℝ) ≤ (nu α p)⁻¹ := le_of_lt (inv_pos.mpr (nu_pos hα p))
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h1 hν'

/-- **Sandwich, lower half.** -/
lemma sharp_le_S1 {α : ℝ} (hα : 0 < α) {Y : ℝ} (hY : 0 < Y) :
    sharpShift α Y ≤ ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p := by
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : nu α p ≤ Y
  · rw [if_pos h, show Phi (nu α p / Y) = 1 from Phi_eq_one' (by
      rw [div_le_one hY]; exact h), one_pow]
  · rw [if_neg h]
    exact div_nonneg (by positivity) (le_of_lt (nu_pos hα p))

/-- **Sandwich, upper half.** -/
lemma S1_le_sharp_two {α : ℝ} (hα : 0 < α) {Y : ℝ} (hY : 0 < Y) :
    ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p ≤ sharpShift α (2 * Y) := by
  have hsub : pairBox α Y ⊆ pairBox α (2 * Y) := by
    intro p hp
    simp only [pairBox, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    refine ⟨lt_of_lt_of_le h1 ?_, lt_of_lt_of_le h2 ?_⟩
    · gcongr; linarith
    · gcongr; linarith
  calc ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p
      ≤ ∑ p ∈ pairBox α (2 * Y), (Phi (nu α p / Y)) ^ 2 / nu α p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
          exact div_nonneg (by positivity) (le_of_lt (nu_pos hα p)))
    _ ≤ ∑ p ∈ pairBox α (2 * Y), (if nu α p ≤ 2 * Y then 1 / nu α p else 0) := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases h : nu α p ≤ 2 * Y
        · rw [if_pos h]; exact Phi_sq_div_le hα p
        · rw [if_neg h]
          have h2 : 2 ≤ nu α p / Y := by rw [le_div_iff₀ hY]; linarith [not_le.1 h]
          rw [Phi_eq_zero h2]
          simp
    _ = sharpShift α (2 * Y) := rfl

/-! ## 7. The interior upper bound

`intShift α Y ≤ pairSum ⌊Y⌋₊`, hence `intShift α Y ≤ ½(log Y)² + O(log Y)`. -/

/-- Only pairs with `n₁, n₂ ≥ 1` and `ν_p ≤ Y` contribute to the interior part. -/
noncomputable def intShift (α Y : ℝ) : ℝ :=
  ∑ p ∈ pairBox α Y, if (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y) then 1 / nu α p else 0

lemma cast_mul_le_nu {α : ℝ} (hα : 0 ≤ α) (p : ℕ × ℕ) :
    (p.1 : ℝ) * (p.2 : ℝ) ≤ nu α p := by
  have h1 : (p.1 : ℝ) ≤ nstar α p.1 := by unfold nstar; linarith
  have h2 : (p.2 : ℝ) ≤ nstar α p.2 := by unfold nstar; linarith
  have h2' : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
  have h1' : (0 : ℝ) ≤ nstar α p.1 := le_trans (Nat.cast_nonneg p.1) h1
  unfold nu
  exact mul_le_mul h1 h2 h2' h1'

lemma intShift_index_subset {α : ℝ} (hα : 0 < α) (Y : ℝ) :
    (pairBox α Y).filter (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y)
      ⊆ (Finset.Icc 1 ⌊Y⌋₊ ×ˢ Finset.Icc 1 ⌊Y⌋₊).filter
          (fun p : ℕ × ℕ => p.1 * p.2 ≤ ⌊Y⌋₊) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  obtain ⟨-, hp1, hp2, hpY⟩ := hp
  have hprod : p.1 * p.2 ≤ ⌊Y⌋₊ := by
    refine Nat.le_floor ?_
    calc ((p.1 * p.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by push_cast; ring
      _ ≤ nu α p := cast_mul_le_nu (le_of_lt hα) p
      _ ≤ Y := hpY
  have h1 : p.1 ≤ ⌊Y⌋₊ := by
    calc p.1 = p.1 * 1 := by ring
      _ ≤ p.1 * p.2 := Nat.mul_le_mul_left _ hp2
      _ ≤ ⌊Y⌋₊ := hprod
  have h2 : p.2 ≤ ⌊Y⌋₊ := by
    calc p.2 = 1 * p.2 := by ring
      _ ≤ p.1 * p.2 := Nat.mul_le_mul_right _ hp1
      _ ≤ ⌊Y⌋₊ := hprod
  exact ⟨⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩, hprod⟩

theorem intShift_le_pairSum {α : ℝ} (hα : 0 < α) (Y : ℝ) :
    intShift α Y ≤ pairSum ⌊Y⌋₊ := by
  classical
  have hshift : intShift α Y
      = ∑ p ∈ (pairBox α Y).filter
          (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y), 1 / nu α p := by
    rw [intShift, Finset.sum_filter]
  have hstep : ∑ p ∈ (pairBox α Y).filter
        (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y), 1 / nu α p
      ≤ ∑ p ∈ (pairBox α Y).filter
        (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y),
          1 / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    obtain ⟨-, hp1, hp2, -⟩ := hp
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
    have hpos : (0 : ℝ) < (p.1 : ℝ) * (p.2 : ℝ) := by positivity
    exact one_div_le_one_div_of_le hpos (cast_mul_le_nu (le_of_lt hα) p)
  have hmono : ∑ p ∈ (pairBox α Y).filter
        (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y),
          1 / ((p.1 : ℝ) * (p.2 : ℝ))
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊ ×ˢ Finset.Icc 1 ⌊Y⌋₊).filter
          (fun p : ℕ × ℕ => p.1 * p.2 ≤ ⌊Y⌋₊), 1 / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (intShift_index_subset hα Y) ?_
    intro p hpT _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpT
    obtain ⟨⟨⟨hp1, -⟩, ⟨hp2, -⟩⟩, -⟩ := hpT
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
    positivity
  calc intShift α Y
      = ∑ p ∈ (pairBox α Y).filter
          (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y), 1 / nu α p := hshift
    _ ≤ ∑ p ∈ (pairBox α Y).filter
          (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y),
            1 / ((p.1 : ℝ) * (p.2 : ℝ)) := hstep
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊ ×ˢ Finset.Icc 1 ⌊Y⌋₊).filter
          (fun p : ℕ × ℕ => p.1 * p.2 ≤ ⌊Y⌋₊), 1 / ((p.1 : ℝ) * (p.2 : ℝ)) := hmono
    _ = pairSum ⌊Y⌋₊ := by rw [pairSum]

/-- The interior upper bound in the shape Proposition 9 consumes. -/
theorem intShift_le_log_sq (hD : DivisorSumHyp) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      intShift α Y ≤ (Real.log Y) ^ 2 / 2 + C * (1 + Real.log Y) := by
  obtain ⟨C, hC, hCb⟩ := pairSum_asymptotic hD
  refine ⟨C, hC, fun Y hY => ?_⟩
  have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le zero_lt_one hY
  have hKY : 1 ≤ ⌊Y⌋₊ := Nat.one_le_floor_iff Y |>.mpr hY
  have hKR : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hKY
  have hlogK : 0 ≤ Real.log (⌊Y⌋₊ : ℝ) := Real.log_nonneg hKR
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hpair : pairSum ⌊Y⌋₊
      ≤ (Real.log (⌊Y⌋₊ : ℝ)) ^ 2 / 2 + C * (1 + Real.log (⌊Y⌋₊ : ℝ)) := by
    have := (abs_le.1 (hCb ⌊Y⌋₊ hKY)).2
    linarith
  have hlogmono : Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y :=
    Real.log_le_log (by linarith) (Nat.floor_le (le_of_lt hYpos))
  have hsq : (Real.log (⌊Y⌋₊ : ℝ)) ^ 2 / 2 ≤ (Real.log Y) ^ 2 / 2 := by nlinarith
  have hlin : C * (1 + Real.log (⌊Y⌋₊ : ℝ)) ≤ C * (1 + Real.log Y) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC)
  calc intShift α Y ≤ pairSum ⌊Y⌋₊ := intShift_le_pairSum hα Y
    _ ≤ (Real.log (⌊Y⌋₊ : ℝ)) ^ 2 / 2 + C * (1 + Real.log (⌊Y⌋₊ : ℝ)) := hpair
    _ ≤ (Real.log Y) ^ 2 / 2 + C * (1 + Real.log Y) := by linarith

/-! ## 8. Bookkeeping lemmas -/

theorem sum_Icc_one_div_sq_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (M + 1)
  simp only [Nat.cast_zero, zero_add] at h
  have heq : Finset.Icc 1 M = Finset.Ioo 0 (M + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [heq]
  simpa [one_div] using h

/-- The same bound with the summation starting at `0` (the `n = 0` term is `0`). -/
theorem sum_Icc_zero_succ_one_div_sq_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 0 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hsub : Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp)]
  simpa using sum_Icc_one_div_sq_le M

/-! ### dE-2: `∑_{n=0}^{M} 1/(n+α) ≤ C(1 + log(M+2))` for `0 < α ≤ 1` -/

/-- The real harmonic sum `∑_{n<M} 1/(n+1)` is the rational harmonic number `H_M`. -/
theorem harm_cast (M : ℕ) :
    ∑ n ∈ Finset.Icc 0 M, (1 : ℝ) / ((n : ℝ) + 1) = ((harmonic (M + 1) : ℚ) : ℝ) := by
  have hI : Finset.Icc 0 M = Finset.range (M + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hI, harmonic]
  push_cast
  simp [one_div]

/-- `∑_{n=0}^{M} 1/(n+α) ≤ (1/α)(1 + log(M+2))` for `0 < α ≤ 1`; this is the `1/α`
factor needed at `p.1 = 0` (where `ν_p = α(n+α)`). -/
theorem sum_Icc_one_div_add_le (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (M : ℕ) :
    ∑ n ∈ Finset.Icc 0 M, (1 : ℝ) / ((n : ℝ) + α) ≤
      (1 / α) * (1 + Real.log ((M : ℝ) + 2)) := by
  have hterm : ∀ n ∈ Finset.Icc 0 M,
      (1 : ℝ) / ((n : ℝ) + α) ≤ (1 / α) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
    intro n _
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos1 : (0 : ℝ) < (n : ℝ) + α := by linarith
    have hle : α * ((n : ℝ) + 1) ≤ (n : ℝ) + α := by nlinarith
    have hpos3 : (0 : ℝ) < α * ((n : ℝ) + 1) := by positivity
    have hstep : (1 : ℝ) / ((n : ℝ) + α) ≤ 1 / (α * ((n : ℝ) + 1)) :=
      one_div_le_one_div_of_le (a := α * ((n : ℝ) + 1)) (b := (n : ℝ) + α) hpos3 hle
    calc (1 : ℝ) / ((n : ℝ) + α) ≤ 1 / (α * ((n : ℝ) + 1)) := hstep
      _ = (1 / α) * ((1 : ℝ) / ((n : ℝ) + 1)) := by field_simp
  calc ∑ n ∈ Finset.Icc 0 M, (1 : ℝ) / ((n : ℝ) + α)
      ≤ ∑ n ∈ Finset.Icc 0 M, (1 / α) * ((1 : ℝ) / ((n : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = (1 / α) * ∑ n ∈ Finset.Icc 0 M, (1 : ℝ) / ((n : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ = (1 / α) * ((harmonic (M + 1) : ℚ) : ℝ) := by rw [harm_cast]
    _ ≤ (1 / α) * (1 + Real.log ((M : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := harmonic_le_one_add_log (M + 1)
        push_cast at this
        simpa using this
    _ ≤ (1 / α) * (1 + Real.log ((M : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have h3 : ((M : ℝ) + 1) ≤ ((M : ℝ) + 2) := by linarith
        linarith [Real.log_le_log h2 h3]

/-- dE-2 in the `nstar` phrasing used by the dA statement (`nstar α n = n + α`). -/
theorem sum_Icc_nstar_inv_le (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (M : ℕ) :
    ∑ n ∈ Finset.Icc 0 M, (1 : ℝ) / nstar α n ≤
      (1 / α) * (1 + Real.log ((M : ℝ) + 2)) := by
  simpa [nstar] using sum_Icc_one_div_add_le α hα0 hα1 M

/-! ### dE-2b: the real harmonic bound `∑_{n=1}^{M} 1/n ≤ 1 + log M` -/

/-- `∑_{n=1}^{M} 1/n ≤ 1 + log M` over `ℝ` (the `ℚ`-valued Mathlib harmonic bound, cast). -/
theorem sum_Icc_one_div_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h1 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hshift : ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)
      = ∑ k ∈ Finset.range M, (1 : ℝ) / (((k + 1 : ℕ)) : ℝ) := by
    rw [h1, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr rfl (fun k _ => by rw [add_comm])
  rw [hshift]
  have hcast : ∑ k ∈ Finset.range M, (1 : ℝ) / (((k + 1 : ℕ)) : ℝ)
      = ((harmonic M : ℚ) : ℝ) := by
    rw [harmonic]
    push_cast
    simp [one_div]
  rw [hcast]
  exact harmonic_le_one_add_log M

/-! ### dE-3: `|log x − log y| ≤ C₀/T ⟹ |x − y| ≤ (3C₀/T)·max x y` -/

theorem abs_sub_le_of_abs_log_sub_le {x y C₀ T : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hT : 1 ≤ T) (hC₀ : 1 ≤ C₀) (h : |Real.log x - Real.log y| ≤ C₀ / T) :
    |x - y| ≤ (3 * C₀ / T) * max x y := by
  have hT0 : (0 : ℝ) < T := by linarith
  have h3 : 3 * C₀ / T = 3 * (C₀ / T) := by ring
  have hCT : (0 : ℝ) ≤ C₀ / T := by positivity
  rw [h3]
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy, abs_of_nonpos (by linarith)]
    have hlog : Real.log y - Real.log x ≤ C₀ / T := by
      have h' := h
      rw [abs_of_nonpos (by linarith [Real.log_le_log hx hxy])] at h'
      linarith
    have hr : (0 : ℝ) < y / x := div_pos hy hx
    have h1 := Real.one_sub_inv_le_log_of_pos hr
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at h1
    have heq : 1 - (y / x)⁻¹ = (y - x) / y := by field_simp
    rw [heq, div_le_iff₀ hy] at h1
    nlinarith [h1, hlog, hy, hCT]
  · rw [max_eq_left hxy, abs_of_nonneg (by linarith)]
    have hlog : Real.log x - Real.log y ≤ C₀ / T := by
      have h' := h
      rw [abs_of_nonneg (by linarith [Real.log_le_log hy hxy])] at h'
      exact h'
    have hr : (0 : ℝ) < x / y := div_pos hx hy
    have h1 := Real.one_sub_inv_le_log_of_pos hr
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at h1
    have heq : 1 - (x / y)⁻¹ = (x - y) / x := by field_simp
    rw [heq, div_le_iff₀ hx] at h1
    nlinarith [h1, hlog, hx, hCT]

/-- dE-3 in the `nu` phrasing used by dD: a log-neighbourhood bound for the shifted
products `ν_p = (p₁+α)(p₂+α)` gives an additive one. -/
theorem abs_sub_nu_le {α C₀ T : ℝ} (hα : 0 < α) (hT : 1 ≤ T) (hC₀ : 1 ≤ C₀)
    (p p' : ℕ × ℕ)
    (h : |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T) :
    |nu α p - nu α p'| ≤ (3 * C₀ / T) * max (nu α p) (nu α p') := by
  have hpos : ∀ p : ℕ × ℕ, 0 < nu α p := by
    intro p
    have h1 : 0 < nstar α p.1 := by
      have : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
      simp only [nstar]; linarith
    have h2 : 0 < nstar α p.2 := by
      have : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
      simp only [nstar]; linarith
    exact mul_pos h1 h2
  exact abs_sub_le_of_abs_log_sub_le (hpos p) (hpos p') hT hC₀ h


/-- The equal-product part of Lemma 3's near-collision sum. -/
noncomputable def eqSum (α N : ℝ) : ℝ :=
  ∑ p ∈ pairBox α N, ∑ p' ∈ (pairBox α N).filter
    (fun p' => p' ≠ p ∧ nu α p' = nu α p), ampW α N p * ampW α N p'

/-- The genuine near-collision part. -/
noncomputable def genSum (α N : ℝ) (C₀ : ℝ) : ℝ :=
  ∑ p ∈ pairBox α N, ∑ p' ∈ (pairBox α N).filter
    (fun p' => p' ≠ p ∧ nu α p' ≠ nu α p
      ∧ |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀), ampW α N p * ampW α N p'

/-- The square-pair correction `∑_{n₁=n₂} Φ(ν/N)²/ν`. -/
noncomputable def sqSum (α N : ℝ) : ℝ :=
  ∑ p ∈ (pairBox α N).filter (fun p => p.1 = p.2), (ampW α N p) ^ 2

/-! ## 10. The boundary terms -/

lemma sum_range_add_inv_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + α)⁻¹ ≤ α⁻¹ + 1 + Real.log N := by
  rw [Finset.sum_range_succ']
  have hterm : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + α)⁻¹
      ≤ ∑ k ∈ Finset.range N, ((((k + 1 : ℕ)) : ℝ))⁻¹ := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [inv_le_inv₀ (by linarith : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + α) hk]
    linarith
  have hharm : ∑ k ∈ Finset.range N, ((((k + 1 : ℕ)) : ℝ))⁻¹ = (harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Rat.cast_inv, Rat.cast_natCast]
  rw [hharm] at hterm
  have hb : (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
  simp only [Nat.cast_zero, zero_add]
  linarith

/-- Reusable `Icc`-shaped corollary (the bookkeeping bound of the "dE" list):
`∑_{n=0}^{M} 1/(n+α) ≤ (1/α + 1)(1 + log(M+2))` for every `α > 0`, every `M : ℕ`. -/
lemma sum_Icc_add_inv_le {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∑ n ∈ Finset.Icc 0 M, ((n : ℝ) + α)⁻¹ ≤ (α⁻¹ + 1) * (1 + Real.log (M + 2)) := by
  have hidx : Finset.Icc 0 M = Finset.range (M + 1) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_range]
  have hsum : ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + α)⁻¹
      ≤ α⁻¹ + 1 + Real.log (M : ℝ) := sum_range_add_inv_le hα M
  have hlogM : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · refine Real.log_le_log (by exact_mod_cast hM) ?_
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith
  have hlog2 : 0 ≤ Real.log ((M : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  rw [hidx]
  have h1 : (1 : ℝ) ≤ α⁻¹ + 1 := by have := inv_pos.mpr hα; linarith
  have hkey : α⁻¹ + 1 + Real.log (M : ℝ)
      ≤ (α⁻¹ + 1) * (1 + Real.log ((M : ℝ) + 2)) := by
    have hmul : Real.log ((M : ℝ) + 2) ≤ (α⁻¹ + 1) * Real.log ((M : ℝ) + 2) := by
      calc Real.log ((M : ℝ) + 2) = 1 * Real.log ((M : ℝ) + 2) := by ring
        _ ≤ (α⁻¹ + 1) * Real.log ((M : ℝ) + 2) := mul_le_mul_of_nonneg_right h1 hlog2
    have h' : α⁻¹ + 1 + Real.log ((M : ℝ) + 2)
        ≤ (α⁻¹ + 1) + (α⁻¹ + 1) * Real.log ((M : ℝ) + 2) := by linarith
    nlinarith [hlogM, h']
  linarith [hsum, hkey]

/-- Sum of `1/(α(k+α))` over the first coordinate strip `p.1 = 0` of the box. -/
lemma sum_ite_fst_zero (α Y : ℝ) :
    ∑ p ∈ pairBox α Y, (if p.1 = 0 then (α * ((p.2 : ℝ) + α))⁻¹ else 0)
      = α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹ := by
  rw [pairBox, Finset.sum_product, Finset.sum_comm]
  have hinner : ∀ y : ℕ,
      ∑ x ∈ Finset.range (⌊2 * Y / α⌋₊ + 1),
        (if x = 0 then (α * ((y : ℝ) + α))⁻¹ else 0) = (α * ((y : ℝ) + α))⁻¹ := by
    intro y
    refine Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  simp only [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_inv]

/-- Sum of `1/(α(k+α))` over the second coordinate strip `p.2 = 0` of the box. -/
lemma sum_ite_snd_zero (α Y : ℝ) :
    ∑ p ∈ pairBox α Y, (if p.2 = 0 then (α * ((p.1 : ℝ) + α))⁻¹ else 0)
      = α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹ := by
  rw [pairBox, Finset.sum_product]
  have hinner : ∀ x : ℕ,
      ∑ y ∈ Finset.range (⌊2 * Y / α⌋₊ + 1),
        (if y = 0 then (α * ((x : ℝ) + α))⁻¹ else 0) = (α * ((x : ℝ) + α))⁻¹ := by
    intro x
    refine Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  simp only [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_inv]

/-- Pointwise: a boundary term of the box sum is dominated by the two coordinate strips.
The constraint `nu α p ≤ Y` is *not* needed here. -/
lemma one_div_nu_le_strips {α : ℝ} (hα : 0 < α) {p : ℕ × ℕ} (h : ¬(1 ≤ p.1 ∧ 1 ≤ p.2)) :
    (1 : ℝ) / nu α p
      ≤ (if p.1 = 0 then (α * ((p.2 : ℝ) + α))⁻¹ else 0)
        + (if p.2 = 0 then (α * ((p.1 : ℝ) + α))⁻¹ else 0) := by
  have hnu : nu α p = ((p.1 : ℝ) + α) * ((p.2 : ℝ) + α) := rfl
  have hz : p.1 = 0 ∨ p.2 = 0 := by
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · exact Or.inl h0
    · rcases Nat.eq_zero_or_pos p.2 with h0' | h0'
      · exact Or.inr h0'
      · exact absurd ⟨h0, h0'⟩ h
  rcases hz with h0 | h0
  · have hL : (1 : ℝ) / nu α p = (α * ((p.2 : ℝ) + α))⁻¹ := by
      simp only [nu, nstar, h0, Nat.cast_zero, zero_add, one_div]
    rw [hL, if_pos h0]
    exact le_add_of_nonneg_right (by split_ifs with h' <;> positivity)
  · have hL : (1 : ℝ) / nu α p = (α * ((p.1 : ℝ) + α))⁻¹ := by
      simp only [nu, nstar, h0, Nat.cast_zero, zero_add, one_div, mul_comm]
    rw [hL, if_pos h0]
    exact le_add_of_nonneg_left (by split_ifs with h' <;> positivity)

/-- Pointwise: a boundary term of the box sum is dominated by the two coordinate strips. -/
lemma ite_nu_le_strips {α : ℝ} (hα : 0 < α) (Y : ℝ) (p : ℕ × ℕ) :
    (if (¬(1 ≤ p.1 ∧ 1 ≤ p.2) ∧ nu α p ≤ Y) then 1 / nu α p else 0)
      ≤ (if p.1 = 0 then (α * ((p.2 : ℝ) + α))⁻¹ else 0)
        + (if p.2 = 0 then (α * ((p.1 : ℝ) + α))⁻¹ else 0) := by
  by_cases hc : (¬(1 ≤ p.1 ∧ 1 ≤ p.2) ∧ nu α p ≤ Y)
  · rw [if_pos hc]
    exact one_div_nu_le_strips hα hc.1
  · rw [if_neg hc]
    have h1 : (0 : ℝ) ≤ (if p.1 = 0 then (α * ((p.2 : ℝ) + α))⁻¹ else 0) := by
      split_ifs with h' <;> positivity
    have h2 : (0 : ℝ) ≤ (if p.2 = 0 then (α * ((p.1 : ℝ) + α))⁻¹ else 0) := by
      split_ifs with h' <;> positivity
    linarith

/-- The boundary part of the box sum is at most twice a single shifted reciprocal sum. -/
lemma boundary_sum_le {α Y : ℝ} (hα : 0 < α) :
    ∑ p ∈ pairBox α Y, (if (¬(1 ≤ p.1 ∧ 1 ≤ p.2) ∧ nu α p ≤ Y) then 1 / nu α p else 0)
      ≤ 2 * (α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹) := by
  have h1 : ∑ p ∈ pairBox α Y,
        (if (¬(1 ≤ p.1 ∧ 1 ≤ p.2) ∧ nu α p ≤ Y) then 1 / nu α p else 0)
      ≤ ∑ p ∈ pairBox α Y,
        ((if p.1 = 0 then (α * ((p.2 : ℝ) + α))⁻¹ else 0)
          + (if p.2 = 0 then (α * ((p.1 : ℝ) + α))⁻¹ else 0)) :=
    Finset.sum_le_sum fun p _ => ite_nu_le_strips hα Y p
  rw [Finset.sum_add_distrib, sum_ite_fst_zero, sum_ite_snd_zero] at h1
  linarith

/-- The same bound with the constraint `nu α p ≤ Y` removed. -/
lemma boundary_sum_le' {α Y : ℝ} (hα : 0 < α) :
    ∑ p ∈ pairBox α Y, (if ¬(1 ≤ p.1 ∧ 1 ≤ p.2) then 1 / nu α p else 0)
      ≤ 2 * (α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹) := by
  have h1 : ∑ p ∈ pairBox α Y, (if ¬(1 ≤ p.1 ∧ 1 ≤ p.2) then 1 / nu α p else 0)
      ≤ ∑ p ∈ pairBox α Y,
        ((if p.1 = 0 then (α * ((p.2 : ℝ) + α))⁻¹ else 0)
          + (if p.2 = 0 then (α * ((p.1 : ℝ) + α))⁻¹ else 0)) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hc : ¬(1 ≤ p.1 ∧ 1 ≤ p.2)
    · rw [if_pos hc]
      exact one_div_nu_le_strips hα hc
    · rw [if_neg hc]
      have h1' : (0 : ℝ) ≤ (if p.1 = 0 then (α * ((p.2 : ℝ) + α))⁻¹ else 0) := by
        split_ifs with h' <;> positivity
      have h2' : (0 : ℝ) ≤ (if p.2 = 0 then (α * ((p.1 : ℝ) + α))⁻¹ else 0) := by
        split_ifs with h' <;> positivity
      linarith
  rw [Finset.sum_add_distrib, sum_ite_fst_zero, sum_ite_snd_zero] at h1
  linarith

/-- Assembly: the two-strip bound gives the final `C * (1 + log Y)` shape. -/
lemma strips_to_target {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {Y S : ℝ} (hY : 1 ≤ Y)
    (hS : S ≤ 2 * (α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹)) :
    S ≤ (2 * α⁻¹ * (α⁻¹ + 2 + Real.log (2 / α)) + 1) * (1 + Real.log Y) := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have h0 : (0 : ℝ) ≤ Real.log (2 / α) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hα0]
    linarith
  have hcinv : 0 < α⁻¹ := inv_pos.mpr hα0
  have hM1 : 1 ≤ ⌊2 * Y / α⌋₊ := by
    rw [Nat.one_le_floor_iff]
    rw [le_div_iff₀ hα0]
    linarith
  have hstep2 := sum_range_add_inv_le hα0 ⌊2 * Y / α⌋₊
  have hposM : (0 : ℝ) < ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) := by exact_mod_cast hM1
  have h2Y : (0 : ℝ) ≤ 2 * Y / α := by positivity
  have hfloor : ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ 2 * Y / α := Nat.floor_le h2Y
  have hlogM : Real.log ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ Real.log Y + Real.log (2 / α) := by
    calc Real.log ((⌊2 * Y / α⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Y / α) :=
          Real.log_le_log hposM hfloor
      _ = Real.log Y + Real.log (2 / α) := by
          rw [show 2 * Y / α = Y * (2 / α) by field_simp]
          exact Real.log_mul (ne_of_gt hY0) (by positivity)
  have hy : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hkey : ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹
      ≤ α⁻¹ + 1 + (Real.log Y + Real.log (2 / α)) := by linarith
  have hmul : α⁻¹ * ∑ k ∈ Finset.range (⌊2 * Y / α⌋₊ + 1), ((k : ℝ) + α)⁻¹
      ≤ α⁻¹ * (α⁻¹ + 1 + (Real.log Y + Real.log (2 / α))) :=
    mul_le_mul_of_nonneg_left hkey hcinv.le
  have hY1 : (0 : ℝ) ≤ 1 + Real.log Y := by linarith
  have hc2 : (0 : ℝ) ≤ α⁻¹ * α⁻¹ := mul_nonneg hcinv.le hcinv.le
  have hcy : (0 : ℝ) ≤ α⁻¹ * Real.log Y := mul_nonneg hcinv.le hy
  have hca : (0 : ℝ) ≤ α⁻¹ * Real.log (2 / α) := mul_nonneg hcinv.le h0
  have hc2y : (0 : ℝ) ≤ α⁻¹ * α⁻¹ * Real.log Y := mul_nonneg hc2 hy
  have hcay : (0 : ℝ) ≤ α⁻¹ * Real.log (2 / α) * Real.log Y := mul_nonneg hca hy
  have h2 : 2 * (α⁻¹ * (α⁻¹ + 1 + (Real.log Y + Real.log (2 / α))))
      ≤ (2 * α⁻¹ * (α⁻¹ + 2 + Real.log (2 / α)) + 1) * (1 + Real.log Y) := by
    nlinarith [hcinv, hy, hY1, h0, hc2, hcy, hca, hc2y, hcay]
  linarith

/-- **dA (boundary), exact target statement.** For `0 < α < 1` the boundary part of the
box sum is `O(1 + log Y)`. -/
theorem boundary_target (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ p ∈ pairBox α Y,
          (if (¬(1 ≤ p.1 ∧ 1 ≤ p.2) ∧ nu α p ≤ Y) then 1 / nu α p else 0)
        ≤ C * (1 + Real.log Y) := by
  have h0 : (0 : ℝ) ≤ Real.log (2 / α) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hα0]
    linarith
  have hcinv : 0 < α⁻¹ := inv_pos.mpr hα0
  refine ⟨2 * α⁻¹ * (α⁻¹ + 2 + Real.log (2 / α)) + 1, by nlinarith, fun Y hY => ?_⟩
  exact strips_to_target hα0 hα1 hY (boundary_sum_le hα0)

/-- **dA, stronger form**: the hypothesis `nu α p ≤ Y` in the boundary term is redundant. -/
theorem boundary_target' (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ p ∈ pairBox α Y, (if ¬(1 ≤ p.1 ∧ 1 ≤ p.2) then 1 / nu α p else 0)
        ≤ C * (1 + Real.log Y) := by
  have h0 : (0 : ℝ) ≤ Real.log (2 / α) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hα0]
    linarith
  have hcinv : 0 < α⁻¹ := inv_pos.mpr hα0
  refine ⟨2 * α⁻¹ * (α⁻¹ + 2 + Real.log (2 / α)) + 1, by nlinarith, fun Y hY => ?_⟩
  exact strips_to_target hα0 hα1 hY (boundary_sum_le' hα0)

/-! ## 11. The interior lower bound -/

lemma key_term {α a b : ℝ} (hα : 0 < α) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / (a * b) - α * (1 / (a ^ 2 * b) + 1 / (a * b ^ 2)) ≤ 1 / ((a + α) * (b + α)) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hA : (0 : ℝ) < (a + α) * (b + α) := by positivity
  rw [le_div_iff₀ hA]
  have h1 : a * b ≠ 0 := by positivity
  have h2 : a ^ 2 * b ≠ 0 := by positivity
  have h3 : a * b ^ 2 ≠ 0 := by positivity
  have hkey : 0 ≤ α ^ 2 * ((a + b) ^ 2 + α * (a + b) - a * b) := by
    apply mul_nonneg (sq_nonneg α)
    nlinarith [sq_nonneg (a - b), mul_nonneg hα.le (by positivity : (0 : ℝ) ≤ a + b),
      mul_nonneg ha0.le hb0.le]
  field_simp
  nlinarith [hkey]

/-- `∑_{n ≤ K} 1/n² ≤ 2` (telescoping `1/n² ≤ 1/(n−1) − 1/n` with the sharper `2 − 1/n`). -/
lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, 1 / ((n : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp
  · have key : ∀ k : ℕ, 1 ≤ k → ∑ n ∈ Finset.Icc 1 k, 1 / ((n : ℝ) ^ 2) ≤ 2 - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm IH =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have step : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have h1 : (m : ℝ) ≠ 0 := ne_of_gt hmr
          have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          nlinarith
        push_cast
        linarith
    have hpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have h1K : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    have := key K hK
    linarith

lemma harmonic_real (K : ℕ) :
    ((harmonic K : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

/-- `∑_{n ≤ K} 1/n ≤ 1 + log K` (Mathlib's harmonic bound). -/
lemma sum_inv_le_one_add_log (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  rw [← harmonic_real K]
  exact_mod_cast harmonic_le_one_add_log K

/-! ## dB: the interior sum is at most the plain pair sum -/

/-- **dB (interior, upper).**  The shifted interior sum is at most the plain pair sum. -/

theorem intShift_lower {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      pairSum ⌊Y / (1 + α) ^ 2⌋₊ - C * (1 + Real.log Y) ≤ intShift α Y := by
  refine ⟨4 * α, by positivity, ?_⟩
  intro Y hY
  set K : ℕ := ⌊Y / (1 + α) ^ 2⌋₊ with hKdef
  set A : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ K) with hAdef
  have hY0 : (0 : ℝ) < Y := by linarith
  have hsqa : (0 : ℝ) < (1 + α) ^ 2 := by positivity
  have hsqa1 : (1 : ℝ) ≤ (1 + α) ^ 2 := by nlinarith
  have hKle : (K : ℝ) ≤ Y / (1 + α) ^ 2 := by
    rw [hKdef]; exact Nat.floor_le (by positivity)
  have hKY : (K : ℝ) ≤ Y := by
    have h : Y / (1 + α) ^ 2 ≤ Y := by
      rw [div_le_iff₀ hsqa]; nlinarith
    linarith
  have hbasic : ∀ p ∈ A, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ K ∧ p.2 ≤ K ∧ p.1 * p.2 ≤ K := by
    intro p hp
    rw [hAdef] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨h1, h1K⟩, ⟨h2, h2K⟩⟩, hprod⟩ := hp
    exact ⟨h1, h2, h1K, h2K, hprod⟩
  -- the shifted product of every pair of `A` is `≤ Y`
  have hnu : ∀ p ∈ A, nu α p ≤ Y := by
    intro p hp
    obtain ⟨hp1, hp2, hp1K, hp2K, hprod⟩ := hbasic p hp
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
    have e1 : (p.1 : ℝ) + α ≤ (1 + α) * (p.1 : ℝ) := by nlinarith
    have e2 : (p.2 : ℝ) + α ≤ (1 + α) * (p.2 : ℝ) := by nlinarith
    have hprod' : ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (K : ℝ) := by exact_mod_cast hprod
    calc nu α p = ((p.1 : ℝ) + α) * ((p.2 : ℝ) + α) := by simp [nu, nstar]
      _ ≤ ((1 + α) * (p.1 : ℝ)) * ((1 + α) * (p.2 : ℝ)) := by
            apply mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = (1 + α) ^ 2 * ((p.1 : ℝ) * (p.2 : ℝ)) := by ring
      _ ≤ (1 + α) ^ 2 * (K : ℝ) := by
            apply mul_le_mul_of_nonneg_left hprod' (le_of_lt hsqa)
      _ ≤ (1 + α) ^ 2 * (Y / (1 + α) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hKle (le_of_lt hsqa)
      _ = Y := by field_simp
  -- every pair of `A` lies in the box
  have hbox : ∀ p ∈ A, p ∈ pairBox α Y := by
    intro p hp
    obtain ⟨hp1, hp2, hp1K, hp2K, hprod⟩ := hbasic p hp
    have h1 : (p.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp1K
    have h2 : (p.2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp2K
    have hKa : (K : ℝ) * α ≤ 2 * Y := by
      have e1 : (K : ℝ) * α ≤ Y * α := mul_le_mul_of_nonneg_right hKY hα.le
      have e2 : Y * α < Y * 1 := by
        simpa using mul_lt_mul_of_pos_left hα1 hY0
      linarith
    have hle : (p.1 : ℝ) ≤ 2 * Y / α := by
      rw [le_div_iff₀ hα]
      nlinarith [mul_le_mul_of_nonneg_right h1 hα.le]
    have hle2 : (p.2 : ℝ) ≤ 2 * Y / α := by
      rw [le_div_iff₀ hα]
      nlinarith [mul_le_mul_of_nonneg_right h2 hα.le]
    have hf1 : p.1 ≤ ⌊2 * Y / α⌋₊ := Nat.le_floor hle
    have hf2 : p.2 ≤ ⌊2 * Y / α⌋₊ := Nat.le_floor hle2
    simp only [pairBox, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hf1, Nat.lt_succ_of_le hf2⟩
  -- step 1: extend the sum to the whole box
  have hstep1 : ∑ p ∈ A, 1 / nu α p ≤ intShift α Y := by
    rw [intShift]
    have hcongr : ∑ p ∈ A, 1 / nu α p
        = ∑ p ∈ A, (if (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y) then 1 / nu α p else 0) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      obtain ⟨hp1, hp2, rest⟩ := hbasic p hp
      rw [if_pos ⟨hp1, hp2, hnu p hp⟩]
    rw [hcongr]
    refine Finset.sum_le_sum_of_subset_of_nonneg hbox (fun p _ _ => ?_)
    split_ifs with hh
    · have hp : (0 : ℝ) < nu α p := by unfold nu nstar; positivity
      exact le_of_lt (one_div_pos.mpr hp)
    · exact le_rfl
  -- step 2: the first-order expansion, termwise
  have hpair : pairSum K = ∑ p ∈ A, 1 / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    rw [pairSum, hAdef]
  have hterm : ∀ p ∈ A, 1 / ((p.1 : ℝ) * (p.2 : ℝ))
      - α * (1 / ((p.1 : ℝ) ^ 2 * p.2) + 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2)) ≤ 1 / nu α p := by
    intro p hp
    obtain ⟨hp1, hp2, rest⟩ := hbasic p hp
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
    have h2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
    simpa [nu, nstar] using key_term (α := α) hα h1 h2
  have hstep2 : pairSum K - α * (∑ p ∈ A, (1 / ((p.1 : ℝ) ^ 2 * p.2)
      + 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2))) ≤ ∑ p ∈ A, 1 / nu α p := by
    rw [hpair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hterm
  -- step 3: the correction term is `O(log Y)`
  have split1 : ∀ x y : ℕ, 1 / ((x : ℝ) ^ 2 * y) = (1 / ((x : ℝ) ^ 2)) * (1 / (y : ℝ)) := by
    intro x y; ring
  have split2 : ∀ x y : ℕ, 1 / ((x : ℝ) * (y : ℝ) ^ 2) = (1 / (x : ℝ)) * (1 / ((y : ℝ) ^ 2)) := by
    intro x y; ring
  have e2a : ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, 1 / ((p.1 : ℝ) ^ 2 * p.2)
      = (∑ m ∈ Finset.Icc 1 K, 1 / ((m : ℝ) ^ 2)) * (∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ)) := by
    simp only [split1]
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
  have e2b : ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2)
      = (∑ m ∈ Finset.Icc 1 K, 1 / (m : ℝ)) * (∑ n ∈ Finset.Icc 1 K, 1 / ((n : ℝ) ^ 2)) := by
    simp only [split2]
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
  have hcorr : ∑ p ∈ A, (1 / ((p.1 : ℝ) ^ 2 * p.2) + 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2))
      ≤ 4 * (1 + Real.log Y) := by
    have hsub : A ⊆ Finset.Icc 1 K ×ˢ Finset.Icc 1 K := by
      rw [hAdef]; exact Finset.filter_subset _ _
    have hnn : ∀ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, p ∉ A →
        (0 : ℝ) ≤ 1 / ((p.1 : ℝ) ^ 2 * p.2) + 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
      intro p _ _; positivity
    have e1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    have e1' : ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
          (1 / ((p.1 : ℝ) ^ 2 * p.2) + 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2))
        = (∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, 1 / ((p.1 : ℝ) ^ 2 * p.2))
          + (∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2)) :=
      Finset.sum_add_distrib
    rw [e1', e2a, e2b] at e1
    have hSq : ∑ m ∈ Finset.Icc 1 K, 1 / ((m : ℝ) ^ 2) ≤ 2 := sum_inv_sq_le_two K
    have hH : ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ) ≤ 1 + Real.log (K : ℝ) :=
      sum_inv_le_one_add_log K
    have hSq0 : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 K, 1 / ((m : ℝ) ^ 2) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have hH0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have hlog : Real.log (K : ℝ) ≤ Real.log Y := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · rw [hK]; simp [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)]
      · exact Real.log_le_log (by exact_mod_cast hK) hKY
    have hp1 : (∑ m ∈ Finset.Icc 1 K, 1 / ((m : ℝ) ^ 2)) * (∑ n ∈ Finset.Icc 1 K, 1 / (n : ℝ))
        ≤ 2 * (1 + Real.log (K : ℝ)) :=
      mul_le_mul hSq hH hH0 (by norm_num)
    have hlogK0 : (0 : ℝ) ≤ 1 + Real.log (K : ℝ) := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · rw [hK]; simp
      · have hh : (0 : ℝ) ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
        linarith
    have hp2 : (∑ m ∈ Finset.Icc 1 K, 1 / (m : ℝ)) * (∑ n ∈ Finset.Icc 1 K, 1 / ((n : ℝ) ^ 2))
        ≤ (1 + Real.log (K : ℝ)) * 2 :=
      mul_le_mul hH hSq hSq0 hlogK0
    linarith
  -- assembly
  have h3 : α * (∑ p ∈ A, (1 / ((p.1 : ℝ) ^ 2 * p.2)
      + 1 / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2))) ≤ α * (4 * (1 + Real.log Y)) :=
    mul_le_mul_of_nonneg_left hcorr hα.le
  linarith

/-! ## 13. The divisor asymptotic, proved -/

theorem sum_inv_eq_harmonic (K : ℕ) :
    (∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ)) = (harmonic K : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

theorem harmonic_bounds (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ (harmonic m : ℝ) ∧ (harmonic m : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  constructor
  · have h := log_add_one_le_harmonic m
    have h' : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h']
    simpa using h
  · simpa using harmonic_le_one_add_log m

/-! ## The plain pair sum as a harmonic sum

`pairSum K = ∑_{a ≤ K} H_{⌊K/a⌋}/a`: iterate the double sum and use `ab ≤ K ↔ b ≤ K/a`. -/

theorem pairSum_eq (K : ℕ) (_hK : 1 ≤ K) :
    pairSum K = ∑ a ∈ Finset.Icc 1 K, (harmonic (K / a) : ℝ) / (a : ℝ) := by
  unfold pairSum
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Finset.mem_Icc] at ha
  have ha0 : 0 < a := ha.1
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
  have hstep : ∀ b ∈ Finset.Icc 1 K,
      (if a * b ≤ K then (1 : ℝ) / ((a : ℝ) * (b : ℝ)) else 0)
        = (1 / (a : ℝ)) * (if b ≤ K / a then (1 : ℝ) / (b : ℝ) else 0) := by
    intro b hb
    simp only [Finset.mem_Icc] at hb
    have hb0 : 0 < b := hb.1
    have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
    have hiff : a * b ≤ K ↔ b ≤ K / a := by
      rw [Nat.le_div_iff_mul_le ha0, mul_comm]
    by_cases h : a * b ≤ K
    · rw [if_pos h, if_pos (hiff.mp h)]
      field_simp
    · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh))]
      ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hfilter : (∑ b ∈ Finset.Icc 1 K, (if b ≤ K / a then (1 : ℝ) / (b : ℝ) else 0))
      = ∑ b ∈ Finset.Icc 1 (K / a), (1 : ℝ) / (b : ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 (Nat.div_le_self K a)⟩, h2⟩
  rw [hfilter, sum_inv_eq_harmonic]
  field_simp

/-! ## The log sum `∑_{n ≤ K} log n / n = (log K)²/2 + O(log K)` (integral test) -/

theorem antitoneOn_log_div_self_Icc {a b : ℕ} (ha : Real.exp 1 ≤ (a:ℝ)) :
    AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Icc (a:ℝ) (b:ℝ)) := by
  refine Real.log_div_self_antitoneOn.mono ?_
  intro x hx
  simp only [Set.mem_Icc] at hx
  exact le_trans ha hx.1

theorem integral_log_div_self {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x / x = (Real.log b)^2/2 - (Real.log a)^2/2 := by
  have ha0 : (0:ℝ) < a := by linarith
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => (Real.log y)^2/2) (Real.log x / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by
      have hxpos : 0 < x := lt_of_lt_of_le ha0 hx.1
      linarith
    have h := (Real.hasDerivAt_log hx0).pow 2
    have h2 : HasDerivAt (fun y : ℝ => (Real.log y)^2/2)
        ((2 * (Real.log x)^(2-1)) * x⁻¹ / 2) x := h.div_const 2
    have h3 : (2 * (Real.log x)^(2-1)) * x⁻¹ / 2 = Real.log x / x := by
      rw [show (2:ℕ)-1 = 1 from rfl, pow_one]
      rw [div_eq_div_iff (by norm_num) hx0]
      field_simp
    rw [← h3]
    exact h2
  have hint : IntervalIntegrable (fun x : ℝ => Real.log x / x) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by
      have hxpos : 0 < x := lt_of_lt_of_le ha0 hx.1
      linarith
    exact ((Real.continuousAt_log hx0).div continuousAt_id (by simpa using hx0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

theorem sum_Icc_one_eq_range (K : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 K, g n) = ∑ i ∈ Finset.range K, g (i+1) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- `∑_{n ≤ K} log n / n = (log K)²/2 + O(1)`, by the integral test. -/
theorem L_bdd (K : ℕ) (hK1 : 1 ≤ K) :
    |(∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ)) - (Real.log (K:ℝ))^2/2|
      ≤ 5 * (1 + Real.log (K:ℝ)) := by
  have hlogK : 0 ≤ Real.log (K:ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hK1
  have h5 : (0:ℝ) ≤ 5 * (1 + Real.log (K:ℝ)) := by linarith
  rcases Nat.lt_or_ge K 4 with hKsmall | hK
  · -- small K: crude bound
    have hKle : K ≤ 3 := by omega
    have hbound : |∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ)| ≤ 3 := by
      calc |∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ)|
          ≤ ∑ n ∈ Finset.Icc 1 K, |Real.log (n:ℝ) / (n:ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 K, (1:ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_Icc] at hn
            have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn.1
            have hn0 : (0:ℝ) < (n:ℝ) := by linarith
            have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
            have hlogn : Real.log (n:ℝ) ≤ (n:ℝ) := by
              have h := Real.log_le_sub_one_of_pos hn0
              linarith
            rw [abs_of_nonneg (div_nonneg hlog0 hn0.le), div_le_one hn0]
            exact hlogn
        _ = (K:ℝ) := by simp
        _ ≤ 3 := by exact_mod_cast hKle
    have hsq : (Real.log (K:ℝ))^2/2 ≤ 2 := by
      have hlogK3 : Real.log (K:ℝ) ≤ 2 := by
        have hK3 : (K:ℝ) ≤ 3 := by exact_mod_cast hKle
        have h0 : (0:ℝ) < (K:ℝ) := by
          have : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK1
          linarith
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
          linarith
        calc Real.log (K:ℝ) ≤ Real.log 3 := Real.log_le_log h0 hK3
          _ ≤ 2 := h3
      nlinarith
    have : |(∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ)) - (Real.log (K:ℝ))^2/2| ≤ 3 + 2 := by
      have h := abs_sub_le (∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ)) 0 ((Real.log (K:ℝ))^2/2)
      simp only [sub_zero, zero_sub, abs_neg] at h
      have h2 : |(Real.log (K:ℝ))^2/2| ≤ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact hsq
      linarith [hbound, h2]
    linarith
  · -- K ≥ 4: integral test
    have hK4 : 4 ≤ K := hK
    have hK4r : (4:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK4
    have hanti : ∀ (b : ℕ), AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Icc (3:ℝ) (b:ℝ)) := by
      intro b
      exact antitoneOn_log_div_self_Icc (le_of_lt Real.exp_one_lt_three)
    have hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ Real.log (n:ℝ) / (n:ℝ) := by
      intro n hn
      have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
      have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg h1) hn0.le
    have hlow : (Real.log (K:ℝ))^2/2 - (Real.log 3)^2/2
        ≤ ∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ) := by
      have h1 : ∫ x in (3:ℝ)..((K:ℝ)+1), Real.log x / x
          ≤ ∑ x ∈ Finset.Ico 3 (K+1), Real.log (x:ℝ) / (x:ℝ) := by
        have := AntitoneOn.integral_le_sum_Ico (a := 3) (b := K+1) (by omega) (hanti (K+1))
        simpa using this
      have h2 : ∫ x in (3:ℝ)..((K:ℝ)+1), Real.log x / x
          = (Real.log ((K:ℝ)+1))^2/2 - (Real.log 3)^2/2 := by
        have h := integral_log_div_self (a := 3) (b := (K:ℝ)+1) (by norm_num) (by linarith)
        simpa using h
      have h3 : (Real.log (K:ℝ))^2 ≤ (Real.log ((K:ℝ)+1))^2 := by
        have h0 : (0:ℝ) < (K:ℝ) := by linarith
        have h4 : Real.log (K:ℝ) ≤ Real.log ((K:ℝ)+1) := Real.log_le_log h0 (by linarith)
        have h5 : 0 ≤ Real.log (K:ℝ) := Real.log_nonneg (by linarith)
        exact pow_le_pow_left₀ h5 h4 2
      have h4 : ∑ x ∈ Finset.Ico 3 (K+1), Real.log (x:ℝ) / (x:ℝ)
          ≤ ∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ) := by
        have hsub : Finset.Ico 3 (K+1) ⊆ Finset.Icc 1 K := by
          intro x hx
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
          omega
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hf_nonneg i (by
          simp only [Finset.mem_Icc] at hi
          omega))
      linarith
    have hup : (∑ n ∈ Finset.Icc 1 K, Real.log (n:ℝ) / (n:ℝ)) ≤ (Real.log (K:ℝ))^2/2 + 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, K = 3 + m := ⟨K - 3, by omega⟩
      have h4 : (3:ℝ)+((m:ℕ):ℝ) = ((3+m:ℕ):ℝ) := by push_cast; ring
      have h1 : ∑ i ∈ Finset.range m, Real.log ((3:ℝ)+((i:ℝ)+1)) / ((3:ℝ)+((i:ℝ)+1))
          ≤ ∫ x in (3:ℝ)..((3+m:ℕ):ℝ), Real.log x / x := by
        have h := AntitoneOn.sum_le_integral (x₀ := (3:ℝ)) (a := m)
          (f := fun x : ℝ => Real.log x / x) (by
            have hh := hanti (3 + m)
            simpa using hh)
        simpa using h
      have h2 : ∑ i ∈ Finset.range m, Real.log ((3:ℝ)+((i:ℝ)+1)) / ((3:ℝ)+((i:ℝ)+1))
          = ∑ n ∈ Finset.range m, Real.log ((n:ℝ)+4) / ((n:ℝ)+4) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hh : (3:ℝ) + ((i:ℝ)+1) = (i:ℝ)+4 := by ring
        rw [hh]
      have h3 : ∫ x in (3:ℝ)..((3+m:ℕ):ℝ), Real.log x / x
          = (Real.log ((3+m:ℕ):ℝ))^2/2 - (Real.log 3)^2/2 := by
        exact integral_log_div_self (a := 3) (b := ((3+m:ℕ):ℝ)) (by norm_num) (by push_cast; linarith)
      have hsplit : ∑ n ∈ Finset.Icc 1 (3+m), Real.log (n:ℝ) / (n:ℝ)
          = (∑ n ∈ Finset.range m, Real.log ((n:ℝ)+4) / ((n:ℝ)+4))
            + (Real.log 1 / 1 + Real.log 2 / 2 + Real.log 3 / 3) := by
        rw [sum_Icc_one_eq_range, Finset.sum_range_add, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hh : ((3 + i + 1 : ℕ) : ℝ) = (i:ℝ) + 4 := by push_cast; ring
          simp only [Nat.cast_add, Nat.cast_one] at hh ⊢
          rw [hh]
        · norm_num [Finset.sum_range_succ]
      rw [hsplit]
      have hlog2 : Real.log 2 / 2 ≤ 1 := by
        have h : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
          linarith
        linarith
      have hlog3 : Real.log 3 / 3 ≤ 1 := by
        have h : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
          linarith
        linarith
      have hlog1 : Real.log 1 / 1 = 0 := by simp
      have hl30 : (0:ℝ) ≤ (Real.log 3)^2/2 := by positivity
      linarith [h1, h2, h3, hlog1, hl30]
    have hl3 : (Real.log 3)^2/2 ≤ 2 := by
      have h : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
        linarith
      have h0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      nlinarith
    rw [abs_le]
    constructor
    · linarith [hlow, hl3, h5]
    · linarith [hup, h5]

/-! ## The divisor-sum asymptotic, and the hypothesis it discharges -/

/-- The divisor-sum asymptotic with the explicit constant `10`. -/
theorem divisorSumHyp_explicit (K : ℕ) (hK : 1 ≤ K) :
    |pairSum K - (Real.log (K : ℝ)) ^ 2 / 2| ≤ 10 * (1 + Real.log (K : ℝ)) := by
  have hKr : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hKpos : (0:ℝ) < (K:ℝ) := by linarith
  have hlogK : 0 ≤ Real.log (K:ℝ) := Real.log_nonneg hKr
  rw [pairSum_eq K hK]
  -- the `log (K/a)` sum
  set G : ℝ := ∑ a ∈ Finset.Icc 1 K, Real.log ((K:ℝ)/(a:ℝ)) / (a:ℝ) with hG
  have hGsplit : G = Real.log (K:ℝ) * (harmonic K : ℝ)
      - (∑ a ∈ Finset.Icc 1 K, Real.log (a:ℝ) / (a:ℝ)) := by
    rw [hG, ← sum_inv_eq_harmonic K, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_Icc] at ha
    have har : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha.1
    rw [Real.log_div (by linarith) (ne_of_gt har), sub_div, mul_one_div]
  have hL := L_bdd K hK
  have hH := harmonic_bounds K
  -- upper bound for the divisor sum
  have hupper : (∑ a ∈ Finset.Icc 1 K, (harmonic (K / a) : ℝ) / (a:ℝ))
      ≤ G + (harmonic K : ℝ) := by
    have h : ∀ a ∈ Finset.Icc 1 K, (harmonic (K / a) : ℝ) / (a:ℝ)
        ≤ Real.log ((K:ℝ)/(a:ℝ)) / (a:ℝ) + (1:ℝ)/(a:ℝ) := by
      intro a ha
      simp only [Finset.mem_Icc] at ha
      have har : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha.1
      have h1 := (harmonic_bounds (K / a)).2
      have hga : 0 < (K / a : ℕ) := by
        have h1' : 1 ≤ K / a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by simpa using ha.2)
        omega
      have h2 : Real.log (((K / a : ℕ)):ℝ) ≤ Real.log ((K:ℝ)/(a:ℝ)) := by
        apply Real.log_le_log (by exact_mod_cast hga)
        exact Nat.cast_div_le
      have : (harmonic (K / a) : ℝ) / (a:ℝ)
          ≤ (1 + Real.log ((K:ℝ)/(a:ℝ))) / (a:ℝ) := by
        apply div_le_div_of_nonneg_right _ har.le
        linarith
      have h3 : (1 + Real.log ((K:ℝ)/(a:ℝ))) / (a:ℝ)
          = Real.log ((K:ℝ)/(a:ℝ)) / (a:ℝ) + 1/(a:ℝ) := by
        field_simp
        ring
      rw [h3] at this
      exact this
    calc (∑ a ∈ Finset.Icc 1 K, (harmonic (K / a) : ℝ) / (a:ℝ))
        ≤ ∑ a ∈ Finset.Icc 1 K, (Real.log ((K:ℝ)/(a:ℝ)) / (a:ℝ) + (1:ℝ)/(a:ℝ)) :=
          Finset.sum_le_sum h
      _ = G + (harmonic K : ℝ) := by
          rw [Finset.sum_add_distrib, hG, sum_inv_eq_harmonic]
  -- lower bound
  have hlower : G ≤ (∑ a ∈ Finset.Icc 1 K, (harmonic (K / a) : ℝ) / (a:ℝ)) := by
    have h : ∀ a ∈ Finset.Icc 1 K, Real.log ((K:ℝ)/(a:ℝ)) / (a:ℝ)
        ≤ (harmonic (K / a) : ℝ) / (a:ℝ) := by
      intro a ha
      simp only [Finset.mem_Icc] at ha
      have har : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha.1
      have h1 := (harmonic_bounds (K / a)).1
      have h2 : ((K:ℝ)/(a:ℝ)) < ((K / a : ℕ) : ℝ) + 1 := by
        have hlt : K < (K / a + 1) * a := by
          have h1 : (K / a) * a + K % a = K := by
            rw [mul_comm]; exact Nat.div_add_mod K a
          have h2 : K % a < a := Nat.mod_lt _ ha.1
          nlinarith
        have hcast : ((K:ℝ)) < (((K / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at hcast
        rw [div_lt_iff₀ har]
        nlinarith [hcast]
      have h3 : Real.log ((K:ℝ)/(a:ℝ)) ≤ Real.log (((K / a : ℕ)) + 1) :=
        Real.log_le_log (by positivity) h2.le
      have h4 : Real.log (((K / a : ℕ)) + 1) ≤ (harmonic (K / a) : ℝ) := h1
      have : Real.log ((K:ℝ)/(a:ℝ)) / (a:ℝ) ≤ (harmonic (K / a) : ℝ) / (a:ℝ) := by
        apply div_le_div_of_nonneg_right _ har.le
        linarith
      exact this
    exact Finset.sum_le_sum h
  -- assemble
  have hG_upper : G ≤ (1 + Real.log (K:ℝ)) * Real.log (K:ℝ)
      - ((Real.log (K:ℝ))^2/2 - 5 * (1 + Real.log (K:ℝ))) := by
    rw [hGsplit]
    have hLb := (abs_le.mp hL).1
    have h1 : (harmonic K : ℝ) ≤ 1 + Real.log (K:ℝ) := hH.2
    have hmul : Real.log (K:ℝ) * (harmonic K : ℝ) ≤ Real.log (K:ℝ) * (1 + Real.log (K:ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hlogK
    have hL' : Real.log (K:ℝ)^2/2 - 5 * (1 + Real.log (K:ℝ))
        ≤ ∑ a ∈ Finset.Icc 1 K, Real.log (a:ℝ) / (a:ℝ) := by linarith
    linarith [hmul, hL']
  have hG_lower : Real.log (K:ℝ) * Real.log (K:ℝ)
      - ((Real.log (K:ℝ))^2/2 + 5 * (1 + Real.log (K:ℝ))) ≤ G := by
    rw [hGsplit]
    have hLb := (abs_le.mp hL).2
    have h1 : Real.log ((K:ℝ)+1) ≤ (harmonic K : ℝ) := hH.1
    have h2 : Real.log (K:ℝ) ≤ Real.log ((K:ℝ)+1) := by
      apply Real.log_le_log hKpos (by linarith)
    have hmul : Real.log (K:ℝ) * Real.log (K:ℝ)
        ≤ Real.log (K:ℝ) * (harmonic K : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hlogK
    have hL' : (∑ a ∈ Finset.Icc 1 K, Real.log (a:ℝ) / (a:ℝ))
        ≤ Real.log (K:ℝ)^2/2 + 5 * (1 + Real.log (K:ℝ)) := by linarith
    linarith [hmul, hL']
  have hHle : (harmonic K : ℝ) ≤ 1 + Real.log (K:ℝ) := hH.2
  rw [abs_le]
  constructor
  · -- lower bound of the whole
    linarith [hlower, hG_lower, hlogK]
  · linarith [hupper, hG_upper, hHle, hlogK]
/-- **The divisor-sum hypothesis is a theorem.**  `DivisorSumHyp` is stated in the `τ(n)` form;
`divisorSumHyp_explicit` gives the pair form, and `divSum_eq_pairSum` bridges them. -/
theorem divisorSumHyp : DivisorSumHyp := by
  refine ⟨10, by norm_num, fun K hK => ?_⟩
  rw [divSum_eq_pairSum]
  exact divisorSumHyp_explicit K hK

/-- The upper half of `DivisorSumHyp` with the explicit constant `10`. -/
theorem pairSum_le (K : ℕ) (hK : 1 ≤ K) :
    pairSum K ≤ (Real.log (K : ℝ)) ^ 2 / 2 + 10 * (1 + Real.log (K : ℝ)) := by
  have hle := (abs_le.mp (divisorSumHyp_explicit K hK)).2
  linarith

/-- The lower half of `DivisorSumHyp` with the explicit constant `10`. -/
theorem pairSum_ge (K : ℕ) (hK : 1 ≤ K) :
    (Real.log (K : ℝ)) ^ 2 / 2 - 10 * (1 + Real.log (K : ℝ)) ≤ pairSum K := by
  have hle := (abs_le.mp (divisorSumHyp_explicit K hK)).1
  linarith

/-! ## 14. Box and counting side lemmas -/

lemma alpha_le_nstar {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : α ≤ nstar α n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold nstar
  linarith

lemma alpha_sq_le_nu {α : ℝ} (hα : 0 ≤ α) (p : ℕ × ℕ) : α * α ≤ nu α p :=
  mul_le_mul (alpha_le_nstar hα p.1) (alpha_le_nstar hα p.2) hα
    (le_trans hα (alpha_le_nstar hα p.1))

/-! ### 2. The box is big enough: `nu α p ≤ Y` puts `p` in `pairBox α Y` -/

lemma mem_pairBox {α X : ℝ} {p : ℕ × ℕ} :
    p ∈ pairBox α X ↔ p.1 ≤ ⌊2 * X / α⌋₊ ∧ p.2 ≤ ⌊2 * X / α⌋₊ := by
  simp [pairBox, Finset.mem_product, Finset.mem_range]

lemma nstar_le_of_mul_le {α Y : ℝ} (hα : 0 < α) {n m : ℕ}
    (h : nstar α n * nstar α m ≤ Y) : nstar α n ≤ Y / α := by
  rw [le_div_iff₀ hα]
  exact le_trans
    (mul_le_mul_of_nonneg_left (alpha_le_nstar (le_of_lt hα) m) (le_of_lt (nstar_pos hα n))) h

lemma mem_pairBox_of_nu_le {α Y : ℝ} (hα : 0 < α) {p : ℕ × ℕ} (h : nu α p ≤ Y) :
    p ∈ pairBox α Y := by
  have hY : 0 < Y := lt_of_lt_of_le (nu_pos hα p) h
  have h1 : nstar α p.1 ≤ Y / α := nstar_le_of_mul_le hα h
  have h2 : nstar α p.2 ≤ Y / α := nstar_le_of_mul_le hα (by rw [mul_comm]; exact h)
  have key : ∀ n : ℕ, nstar α n ≤ Y / α → (n : ℝ) ≤ 2 * Y / α := by
    intro n hn
    have hA : nstar α n * α ≤ Y := by rw [le_div_iff₀ hα] at hn; exact hn
    have hB : (n : ℝ) * α ≤ nstar α n * α := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hα)
      unfold nstar; linarith
    rw [le_div_iff₀ hα]
    nlinarith
  rw [mem_pairBox]
  exact ⟨Nat.le_floor (key p.1 h1), Nat.le_floor (key p.2 h2)⟩

lemma pairBox_mono {α : ℝ} (hα : 0 < α) {X X' : ℝ} (h : X ≤ X') :
    pairBox α X ⊆ pairBox α X' := by
  intro p hp
  rw [mem_pairBox] at hp ⊢
  have hle : ⌊2 * X / α⌋₊ ≤ ⌊2 * X' / α⌋₊ := by
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (le_of_lt hα)
    linarith
  exact ⟨le_trans hp.1 hle, le_trans hp.2 hle⟩

/-! ### 3. `lem7Count` is monotone in the collision width `c` (used by dD) -/

lemma lem7Count_mono {α U c c' : ℝ} (h : c ≤ c') : lem7Count α U c ≤ lem7Count α U c' := by
  unfold lem7Count
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, lt_of_lt_of_le hq.2.2.2.2 h⟩

/-! ### 4. The weight `ampW`: support, positivity, and the window bound `1/K` -/

/-! ## 15. The sharp cutoff sum, pinned -/

noncomputable def intShiftF (α Y : ℝ) : ℝ :=
  ∑ p ∈ pairBox α Y, if (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y) then 1 / nu α p else 0

/-- The shifted product sum with the real cutoff `ν_p ≤ Y`. -/
noncomputable def cutSum (α Y : ℝ) : ℝ :=
  ∑ p ∈ (pairBox α Y).filter (fun p => nu α p ≤ Y), 1 / nu α p

/-- The boundary part of the cutoff sum, where a coordinate vanishes. -/
noncomputable def bndSum (α Y : ℝ) : ℝ :=
  ∑ p ∈ (pairBox α Y).filter (fun p => nu α p ≤ Y ∧ ¬ (1 ≤ p.1 ∧ 1 ≤ p.2)),
    1 / nu α p

/-- **Divisor sum hypothesis**: asymptotics of the plain pair sum. -/
def DivisorSumPairHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
    |pairSum K - (Real.log (K : ℝ)) ^ 2 / 2| ≤ C * (1 + Real.log (K : ℝ))

/-- **dA as a hypothesis**: the boundary part is `O(1 + log Y)`. -/
def BoundaryHyp (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → bndSum α Y ≤ C * (1 + Real.log Y)

/-- **dB as a hypothesis**: the interior sum is at most the plain pair sum. -/
def IntUpperHyp (α : ℝ) : Prop := ∀ Y : ℝ, intShiftF α Y ≤ pairSum ⌊Y⌋₊

/-- **dC as a hypothesis**: the interior sum is at least the plain pair sum at `Y/(1+α)^2`. -/
def IntLowerHyp (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    pairSum ⌊Y / (1 + α) ^ 2⌋₊ - C * (1 + Real.log Y) ≤ intShiftF α Y

/-! ### Elementary positivity -/

lemma one_div_nu_pos {α : ℝ} (hα : 0 < α) (p : ℕ × ℕ) : 0 < 1 / nu α p :=
  div_pos one_pos (nu_pos hα p)

/-! ### Splitting the cutoff sum -/

lemma cutSum_split (α Y : ℝ) : cutSum α Y = bndSum α Y + intShiftF α Y := by
  have h1 : ∀ p : ℕ × ℕ,
      (if nu α p ≤ Y then 1 / nu α p else 0)
        = (if (nu α p ≤ Y ∧ ¬ (1 ≤ p.1 ∧ 1 ≤ p.2)) then 1 / nu α p else 0)
          + (if (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ nu α p ≤ Y) then 1 / nu α p else 0) := by
    intro p
    by_cases hY : nu α p ≤ Y <;> by_cases hb : 1 ≤ p.1 ∧ 1 ≤ p.2 <;> simp [hY, hb]
  unfold cutSum bndSum intShiftF
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => (h1 p))

lemma bndSum_nonneg {α Y : ℝ} (hα : 0 < α) : 0 ≤ bndSum α Y :=
  Finset.sum_nonneg (fun p _ => le_of_lt (one_div_nu_pos hα p))

lemma cutSum_nonneg {α Y : ℝ} (hα : 0 < α) : 0 ≤ cutSum α Y :=
  Finset.sum_nonneg (fun p _ => le_of_lt (one_div_nu_pos hα p))

/-! ### The assembly -/

/-- Sharp interior lower bound: the cutoff is **not** shifted, `pairSum ⌊Y⌋₊` is compared
with `intShiftF α Y` directly. -/
def IntLowerSharpHyp (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    pairSum ⌊Y⌋₊ - C * (1 + Real.log Y) ≤ intShiftF α Y

set_option maxHeartbeats 1000000 in
/-- With the sharp interior lower bound the cutoff sum is pinned to leading order:
`cutSum α Y = (1/2)(log Y)² + O(1 + log Y)`. -/
theorem prop9_shift_sum_sharp (α : ℝ) (hα : 0 < α)
    (hB : BoundaryHyp α) (hU : IntUpperHyp α) (hL : IntLowerSharpHyp α)
    (hD : DivisorSumPairHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      |cutSum α Y - (1 / 2) * (Real.log Y) ^ 2| ≤ C * (1 + Real.log Y) := by
  obtain ⟨CA, hCApos, hCA⟩ := hB
  obtain ⟨CL, hCLpos, hCL⟩ := hL
  obtain ⟨CD, hCDpos, hCD⟩ := hD
  set c : ℝ := Real.log 2 with hcdef
  have hc_nn : 0 ≤ c := by rw [hcdef]; exact Real.log_nonneg (by norm_num)
  refine ⟨c ^ 2 + CA + CD + CL + 1, by positivity, ?_⟩
  intro Y hY
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hone_pos : (0 : ℝ) < 1 + Real.log Y := by linarith
  have hone : (1 : ℝ) ≤ 1 + Real.log Y := by linarith
  have hc2 : c ^ 2 ≤ c ^ 2 * (1 + Real.log Y) := by
    have h := mul_le_mul_of_nonneg_left hone (sq_nonneg c)
    simpa using h
  have hK1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  have hKle : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hKpos : (0 : ℝ) < ((⌊Y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hK1
  have hlogK_nn : 0 ≤ Real.log ((⌊Y⌋₊ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hlogK_le : Real.log ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Real.log Y := Real.log_le_log hKpos hKle
  have hsqK_le : (Real.log ((⌊Y⌋₊ : ℕ) : ℝ)) ^ 2 ≤ (Real.log Y) ^ 2 := by
    have h := pow_le_pow_left₀ hlogK_nn hlogK_le 2
    simpa using h
  have hDmono : CD * (1 + Real.log ((⌊Y⌋₊ : ℕ) : ℝ)) ≤ CD * (1 + Real.log Y) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hCDpos)
  have hpair_up : pairSum ⌊Y⌋₊ ≤ (1 / 2) * (Real.log Y) ^ 2 + CD * (1 + Real.log Y) := by
    have h1 := (abs_le.mp (hCD ⌊Y⌋₊ hK1)).2
    linarith [h1, hsqK_le, hDmono]
  have hupper : cutSum α Y ≤ (1 / 2) * (Real.log Y) ^ 2
      + (c ^ 2 + CA + CD + CL + 1) * (1 + Real.log Y) := by
    have hsplit := cutSum_split α Y
    have hb := hCA Y hY
    have hi := hU Y
    have hexp : (CA + CD) * (1 + Real.log Y)
        = CA * (1 + Real.log Y) + CD * (1 + Real.log Y) := by ring
    have hcle : CA + CD ≤ c ^ 2 + CA + CD + CL + 1 := by linarith [le_of_lt hCLpos, sq_nonneg c]
    have hmulC : (CA + CD) * (1 + Real.log Y)
        ≤ (c ^ 2 + CA + CD + CL + 1) * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_right hcle (le_of_lt hone_pos)
    linarith [hsplit, hb, hi, hpair_up, hexp, hmulC]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hcut_ge : intShiftF α Y ≤ cutSum α Y := by
      have hsplit := cutSum_split α Y
      have hb := bndSum_nonneg (α := α) (Y := Y) hα
      linarith
    have hCLY := hCL Y hY
    have hcle : CD + CL ≤ c ^ 2 + CA + CD + CL + 1 := by
      linarith [le_of_lt hCApos, sq_nonneg c]
    have hexp : (CD + CL) * (1 + Real.log Y)
        = CD * (1 + Real.log Y) + CL * (1 + Real.log Y) := by ring
    have hmulC : (CD + CL) * (1 + Real.log Y)
        ≤ (c ^ 2 + CA + CD + CL + 1) * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_right hcle (le_of_lt hone_pos)
    rcases le_or_gt 2 Y with hY2 | hY2
    · have hlogK_ge : Real.log Y - c ≤ Real.log ((⌊Y⌋₊ : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one Y
        have hge : Y / 2 ≤ ((⌊Y⌋₊ : ℕ) : ℝ) := by linarith
        have hYle : Y ≤ ((⌊Y⌋₊ : ℕ) : ℝ) * 2 := by
          have h := mul_le_mul_of_nonneg_right hge (by norm_num : (0 : ℝ) ≤ 2)
          have heq : Y / 2 * 2 = Y := by field_simp
          linarith [h, heq]
        have hmul : Real.log (((⌊Y⌋₊ : ℕ) : ℝ) * 2)
            = Real.log ((⌊Y⌋₊ : ℕ) : ℝ) + c := by
          rw [Real.log_mul (ne_of_gt hKpos) (by norm_num), hcdef]
        have hmono : Real.log Y ≤ Real.log (((⌊Y⌋₊ : ℕ) : ℝ) * 2) :=
          Real.log_le_log (by linarith) hYle
        linarith [hmul, hmono]
      have hpos : 0 ≤ Real.log Y - c := by
        have hmono : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
        have hc : c = Real.log 2 := hcdef
        linarith
      have hsq_ge : (1 / 2) * (Real.log Y) ^ 2 - c * Real.log Y
          ≤ (1 / 2) * (Real.log ((⌊Y⌋₊ : ℕ) : ℝ)) ^ 2 := by
        have h1 : (Real.log Y - c) ^ 2 ≤ (Real.log ((⌊Y⌋₊ : ℕ) : ℝ)) ^ 2 := by
          have h := pow_le_pow_left₀ hpos hlogK_ge 2
          simpa using h
        have h2 : (1 / 2) * (Real.log Y) ^ 2 - c * Real.log Y
            ≤ (1 / 2) * (Real.log Y - c) ^ 2 := by
          nlinarith [sq_nonneg c]
        linarith [h1, h2]
      have hpair_lo : (1 / 2) * (Real.log Y) ^ 2 - c * Real.log Y
          - CD * (1 + Real.log Y) ≤ pairSum ⌊Y⌋₊ := by
        have h1 := (abs_le.mp (hCD ⌊Y⌋₊ hK1)).1
        linarith [h1, hsq_ge, hDmono]
      have hsum : c * Real.log Y + (CD + CL) * (1 + Real.log Y)
          ≤ (c ^ 2 + CA + CD + CL + 1) * (1 + Real.log Y) := by
        have h1 : c * Real.log Y ≤ c * (1 + Real.log Y) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_nn
        have h2 : c + CD + CL ≤ c ^ 2 + CA + CD + CL + 1 := by
          nlinarith [sq_nonneg (c - 1 / 2), le_of_lt hCApos]
        have h3 : (c + CD + CL) * (1 + Real.log Y)
            ≤ (c ^ 2 + CA + CD + CL + 1) * (1 + Real.log Y) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt hone_pos)
        have h4 : c * (1 + Real.log Y) + (CD + CL) * (1 + Real.log Y)
            = (c + CD + CL) * (1 + Real.log Y) := by ring
        linarith [h1, h3, h4]
      linarith [hcut_ge, hCLY, hpair_lo, hexp, hsum]
    · have hlogY_le : Real.log Y ≤ c := by
        have hmono : Real.log Y ≤ Real.log 2 := Real.log_le_log (by linarith) (le_of_lt hY2)
        have hc : c = Real.log 2 := hcdef
        linarith
      have hcut_nn := cutSum_nonneg (α := α) (Y := Y) hα
      have hlog2 : (Real.log Y) ^ 2 ≤ c ^ 2 := by
        have h := pow_le_pow_left₀ hlogY_nn hlogY_le 2
        simpa using h
      have hconst : c ^ 2 / 2 ≤ c ^ 2 + CA + CD + CL + 1 := by
        linarith [le_of_lt hCApos, le_of_lt hCDpos, le_of_lt hCLpos, sq_nonneg c]
      have hone2 : (c ^ 2 + CA + CD + CL + 1) * 1
          ≤ (c ^ 2 + CA + CD + CL + 1) * (1 + Real.log Y) := by
        have hpos : (0 : ℝ) < c ^ 2 + CA + CD + CL + 1 := by positivity
        simpa using mul_le_mul_of_nonneg_left hone (le_of_lt hpos)
      linarith [hcut_nn, hlog2, hconst, hone2]
  · have hc3 : c ^ 2 ≤ (c ^ 2 + CA + CD + CL + 1) * (1 + Real.log Y) := by
      have hle : c ^ 2 ≤ c ^ 2 + CA + CD + CL + 1 := by linarith [le_of_lt hCApos]
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hone_pos)
      linarith [hc2, hm]
    linarith [hupper, hc3]

/-! ### The layer deficit of the plain pair sum

(The complementary statement, that dA+dC *without* the deficit lemma below only give the
bracket `1/4 ≤ liminf ≤ limsup ≤ 1/2` of the leading constant, is a special case of the
sharp result proved here.  It is omitted to keep the file short.)

`pairSum ⌊Y⌋₊ - pairSum ⌊Y/(1+α)²⌋₊` is `O(1 + log Y)`: by `DivisorSumPairHyp` both sums are
`(1/2) log² + O(log)`, and the difference of the two squares of logarithms is `O(log Y)`
because the two cutoffs differ by the fixed factor `(1+α)²`. -/

lemma pairSum_nonneg (K : ℕ) : 0 ≤ pairSum K :=
  Finset.sum_nonneg (fun p _ => by
    have h1 : (0 : ℝ) < (p.1 : ℝ) := by
      have : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹p ∈ _›).1).1).1
      exact_mod_cast this
    have h2 : (0 : ℝ) < (p.2 : ℝ) := by
      have : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹p ∈ _›).1).2).1
      exact_mod_cast this
    positivity)

set_option maxHeartbeats 1000000 in
theorem pairSum_shift_deficit (α : ℝ) (hα : 0 < α) (hD : DivisorSumPairHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      pairSum ⌊Y⌋₊ - pairSum ⌊Y / (1 + α) ^ 2⌋₊ ≤ C * (1 + Real.log Y) := by
  obtain ⟨CD, hCDpos, hCD⟩ := hD
  have hden : (0 : ℝ) < (1 + α) ^ 2 := by positivity
  have htwo : (0 : ℝ) < 2 * (1 + α) ^ 2 := by positivity
  have htwo1 : (1 : ℝ) ≤ 2 * (1 + α) ^ 2 := by nlinarith
  set c : ℝ := Real.log (2 * (1 + α) ^ 2) with hcdef
  have hc_nn : 0 ≤ c := by rw [hcdef]; exact Real.log_nonneg htwo1
  refine ⟨c ^ 2 + c + 2 * CD + 1, by positivity, ?_⟩
  intro Y hY
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hone_pos : (0 : ℝ) < 1 + Real.log Y := by linarith
  have hone : (1 : ℝ) ≤ 1 + Real.log Y := by linarith
  have hK1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  have hKle : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hlogK_nn : 0 ≤ Real.log ((⌊Y⌋₊ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hlogK_le : Real.log ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Real.log Y :=
    Real.log_le_log (by exact_mod_cast hK1) hKle
  have hsqK_le : (Real.log ((⌊Y⌋₊ : ℕ) : ℝ)) ^ 2 ≤ (Real.log Y) ^ 2 := by
    have h := pow_le_pow_left₀ hlogK_nn hlogK_le 2
    simpa using h
  have hDup : pairSum ⌊Y⌋₊ ≤ (1 / 2) * (Real.log Y) ^ 2 + CD * (1 + Real.log Y) := by
    have h1 := (abs_le.mp (hCD ⌊Y⌋₊ hK1)).2
    have h2 : CD * (1 + Real.log ((⌊Y⌋₊ : ℕ) : ℝ)) ≤ CD * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hCDpos)
    linarith [h1, hsqK_le, h2]
  rcases le_or_gt (2 * (1 + α) ^ 2) Y with hbig | hsmall
  · have hx2 : 2 ≤ Y / (1 + α) ^ 2 := by
      rw [le_div_iff₀ hden]; linarith
    have hK1' : 1 ≤ ⌊Y / (1 + α) ^ 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hKpos : (0 : ℝ) < ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) := by exact_mod_cast hK1'
    have hKge : Y / (2 * (1 + α) ^ 2) ≤ ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) := by
      have hlt : Y / (1 + α) ^ 2 - 1 < ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) := by
        have h := Nat.lt_floor_add_one (Y / (1 + α) ^ 2)
        linarith
      have hhalf : Y / (2 * (1 + α) ^ 2) ≤ Y / (1 + α) ^ 2 - 1 := by
        have heq : Y / (2 * (1 + α) ^ 2) = Y / (1 + α) ^ 2 / 2 := by field_simp
        rw [heq]; linarith
      linarith
    have hYle : Y ≤ ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) * (2 * (1 + α) ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hKge (le_of_lt htwo)
      have heq : Y / (2 * (1 + α) ^ 2) * (2 * (1 + α) ^ 2) = Y := by field_simp
      linarith [heq]
    have hlogK'_lb : Real.log Y - c ≤ Real.log ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) := by
      have hmul : Real.log (((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) * (2 * (1 + α) ^ 2))
          = Real.log ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) + c := by
        rw [Real.log_mul (ne_of_gt hKpos) (ne_of_gt htwo), hcdef]
      have hmono : Real.log Y
          ≤ Real.log (((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) * (2 * (1 + α) ^ 2)) :=
        Real.log_le_log (by linarith) hYle
      linarith
    have hpos : 0 ≤ Real.log Y - c := by
      have hmono : Real.log (2 * (1 + α) ^ 2) ≤ Real.log Y := Real.log_le_log htwo hbig
      have hc : c = Real.log (2 * (1 + α) ^ 2) := hcdef
      linarith
    have hsqdiff : (1 / 2) * (Real.log Y) ^ 2
        - (1 / 2) * (Real.log ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ)) ^ 2 ≤ c * Real.log Y := by
      have h1 : (Real.log Y - c) ^ 2 ≤ (Real.log ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ hpos hlogK'_lb 2
        simpa using h
      have hexp : (Real.log Y - c) ^ 2 = (Real.log Y) ^ 2 - 2 * (c * Real.log Y) + c ^ 2 := by ring
      nlinarith [h1, hexp]
    have hDlo : (1 / 2) * (Real.log ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ)) ^ 2 - CD * (1 + Real.log Y)
        ≤ pairSum ⌊Y / (1 + α) ^ 2⌋₊ := by
      have h1 := (abs_le.mp (hCD ⌊Y / (1 + α) ^ 2⌋₊ hK1')).1
      have h2 : CD * (1 + Real.log ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ)) ≤ CD * (1 + Real.log Y) :=
        mul_le_mul_of_nonneg_left (by
          have h3 : Real.log ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) ≤ Real.log Y := by
            have hstep : ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) ≤ Y := by
              have h4 : ((⌊Y / (1 + α) ^ 2⌋₊ : ℕ) : ℝ) ≤ Y / (1 + α) ^ 2 := Nat.floor_le (by positivity)
              have hden1 : (1 : ℝ) ≤ (1 + α) ^ 2 := by nlinarith
              have h5 : Y / (1 + α) ^ 2 ≤ Y := by
                rw [div_le_iff₀ hden]
                have hh := mul_le_mul_of_nonneg_left hden1 (le_trans zero_le_one hY)
                linarith [hh]
              linarith
            exact Real.log_le_log hKpos hstep
          linarith) (le_of_lt hCDpos)
      linarith [h1, h2]
    have hfin : c * Real.log Y ≤ c * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_nn
    have hstep : pairSum ⌊Y⌋₊ - pairSum ⌊Y / (1 + α) ^ 2⌋₊
        ≤ c * Real.log Y + 2 * CD * (1 + Real.log Y) := by
      linarith [hDup, hDlo, hsqdiff]
    have hexp2 : c * (1 + Real.log Y) + 2 * CD * (1 + Real.log Y)
        = (c + 2 * CD) * (1 + Real.log Y) := by ring
    have hcle : c + 2 * CD ≤ c ^ 2 + c + 2 * CD + 1 := by linarith [sq_nonneg c]
    have hmulC : (c + 2 * CD) * (1 + Real.log Y)
        ≤ (c ^ 2 + c + 2 * CD + 1) * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_right hcle (le_of_lt hone_pos)
    linarith [hstep, hfin, hexp2, hmulC]
  · -- small `Y`: only the first sum can contribute
    have hlogY_le : Real.log Y ≤ c := by
      have hmono : Real.log Y ≤ Real.log (2 * (1 + α) ^ 2) := Real.log_le_log (by linarith) (le_of_lt hsmall)
      have hc : c = Real.log (2 * (1 + α) ^ 2) := hcdef
      linarith
    have hlog2 : (Real.log Y) ^ 2 ≤ c ^ 2 := by
      have h := pow_le_pow_left₀ hlogY_nn hlogY_le 2
      simpa using h
    have hnn := pairSum_nonneg ⌊Y / (1 + α) ^ 2⌋₊
    have hconst : c ^ 2 / 2 + CD ≤ c ^ 2 + c + 2 * CD + 1 := by
      linarith [hc_nn, le_of_lt hCDpos, sq_nonneg c]
    have hexp2 : c ^ 2 / 2 * (1 + Real.log Y) + CD * (1 + Real.log Y)
        = (c ^ 2 / 2 + CD) * (1 + Real.log Y) := by ring
    have hmulC : (c ^ 2 / 2 + CD) * (1 + Real.log Y)
        ≤ (c ^ 2 + c + 2 * CD + 1) * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_right hconst (le_of_lt hone_pos)
    have hmid : (1 / 2) * (Real.log Y) ^ 2 ≤ (c ^ 2 / 2) * (1 + Real.log Y) := by
      have h1 : (1 / 2) * (Real.log Y) ^ 2 ≤ c ^ 2 / 2 := by linarith [hlog2]
      have h2 : c ^ 2 / 2 ≤ (c ^ 2 / 2) * (1 + Real.log Y) := by
        have h := mul_le_mul_of_nonneg_left hone (by positivity : (0 : ℝ) ≤ c ^ 2 / 2)
        simpa using h
      linarith [h1, h2]
    linarith [hDup, hnn, hmid, hexp2, hmulC]


theorem intLowerSharp_of_intLower (α : ℝ) (hα : 0 < α) (hL : IntLowerHyp α)
    (hD : DivisorSumPairHyp) : IntLowerSharpHyp α := by
  obtain ⟨CL, hCLpos, hCL⟩ := hL
  obtain ⟨Cdf, hCdfpos, hCdf⟩ := pairSum_shift_deficit α hα hD
  refine ⟨CL + Cdf, by positivity, ?_⟩
  intro Y hY
  have h1 := hCL Y hY
  have h2 := hCdf Y hY
  linarith [h1, h2]

set_option maxHeartbeats 1000000 in
/-- **The headline statement.**  From the three listed shift estimates (dA, dB, dC) and
`DivisorSumPairHyp` alone, the cutoff sum has the sharp leading term:
`cutSum α Y = (1/2)(log Y)² + O(1 + log Y)`. -/
theorem prop9_shift_sum_main (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hB : BoundaryHyp α) (hU : IntUpperHyp α) (hL : IntLowerHyp α) (hD : DivisorSumPairHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      |cutSum α Y - (1 / 2) * (Real.log Y) ^ 2| ≤ C * (1 + Real.log Y) :=
  prop9_shift_sum_sharp α hα hB hU (intLowerSharp_of_intLower α hα hL hD) hD

/-- The interior sum in filter form (`intShiftF`) agrees with the `if`-form `intShift`. -/
lemma intShiftF_eq (α Y : ℝ) : intShiftF α Y = intShift α Y := rfl

/-- The pair form of the divisor asymptotic, from the proved `divisorSumHyp_explicit`. -/
lemma divisorSumPairHyp : DivisorSumPairHyp :=
  ⟨10, by norm_num, divisorSumHyp_explicit⟩

/-! ## 16. `ShiftedDivisorSum`, proved -/

/-- `bndSum` in the `if` form that `boundary_target` produces. -/
lemma bndSum_eq_boundary (α Y : ℝ) :
    bndSum α Y
      = ∑ p ∈ pairBox α Y,
          (if (¬(1 ≤ p.1 ∧ 1 ≤ p.2) ∧ nu α p ≤ Y) then 1 / nu α p else 0) := by
  unfold bndSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : nu α p ≤ Y
  · by_cases h2 : 1 ≤ p.1 ∧ 1 ≤ p.2 <;> simp [h, h2, and_comm]
  · simp [h]

/-- `cutSum` is `sharpShift`. -/
lemma cutSum_eq_sharpShift (α Y : ℝ) : cutSum α Y = sharpShift α Y := by
  unfold cutSum sharpShift
  rw [Finset.sum_filter]

lemma boundaryHyp_of {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : BoundaryHyp α := by
  obtain ⟨C, hC, h⟩ := boundary_target α hα hα1
  refine ⟨C, hC, fun Y hY => ?_⟩
  rw [bndSum_eq_boundary]
  exact h Y hY

lemma intUpperHyp_of {α : ℝ} (hα : 0 < α) : IntUpperHyp α :=
  fun Y => by rw [intShiftF_eq]; exact intShift_le_pairSum hα Y

lemma intLowerHyp_of {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : IntLowerHyp α := by
  obtain ⟨C, hC, h⟩ := intShift_lower (α := α) hα hα1
  exact ⟨C, hC, fun Y hY => by rw [intShiftF_eq]; exact h Y hY⟩

/-- **The smooth shifted divisor sum**, from the four proved inputs. -/
theorem shiftedDivisorSum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : ShiftedDivisorSum α := by
  obtain ⟨C, hC, h⟩ := prop9_shift_sum_main α hα0 hα1 (boundaryHyp_of hα0 hα1)
    (intUpperHyp_of hα0) (intLowerHyp_of hα0 hα1) divisorSumPairHyp
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + 2 * C + 2 * (Real.log 2) ^ 2 + 2, by nlinarith [hC, sq_nonneg (Real.log 2)], fun Y hY => ?_⟩
  have hYpos : (0:ℝ) < Y := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  -- the cutoff sum at `Y` and at `2Y`
  have h1 : |cutSum α Y - (1 / 2) * (Real.log Y) ^ 2| ≤ C * (1 + Real.log Y) := h Y hY
  have h2Y : (1:ℝ) ≤ 2 * Y := by linarith
  have h2 : |cutSum α (2 * Y) - (1 / 2) * (Real.log (2 * Y)) ^ 2|
      ≤ C * (1 + Real.log (2 * Y)) := h (2 * Y) h2Y
  -- `log (2Y) = log 2 + log Y`
  have hlog2Y : Real.log (2 * Y) = Real.log 2 + Real.log Y := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hYpos)]
  rw [hlog2Y] at h2
  -- sandwich
  have hlow : sharpShift α Y ≤ ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p :=
    sharp_le_S1 hα0 hYpos
  have hup : ∑ p ∈ pairBox α Y, (Phi (nu α p / Y)) ^ 2 / nu α p ≤ sharpShift α (2 * Y) :=
    S1_le_sharp_two hα0 hYpos
  rw [cutSum_eq_sharpShift] at h1
  rw [cutSum_eq_sharpShift] at h2
  rw [abs_le] at h1 h2 ⊢
  have hl2le : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  refine ⟨?_, ?_⟩ <;>
    nlinarith [h1.1, h1.2, h2.1, h2.2, hlow, hup, hlogY, hlog2, hl2le,
      sq_nonneg (Real.log 2), sq_nonneg (Real.log Y)]

lemma one_le_nstar {α : ℝ} (hα : 0 < α) {n : ℕ} (h : 1 ≤ n) : 1 ≤ nstar α n := by
  unfold nstar
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

/-! ## 17. Window bounds for the near-collision estimate -/

lemma ampW_le_rpow {α : ℝ} (hα : 0 < α) (X : ℝ) (p : ℕ × ℕ) :
    ampW α X p ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := by
  unfold ampW
  calc (nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / X)
      ≤ (nu α p) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (Phi_le_one _) (Real.rpow_nonneg (le_of_lt (nu_pos hα p)) _)
    _ = (nu α p) ^ (-(1 / 2 : ℝ)) := mul_one _

lemma ampW_eq_zero {α : ℝ} {X : ℝ} (hX : 0 < X) (p : ℕ × ℕ)
    (h : 2 * X ≤ nu α p) : ampW α X p = 0 := by
  unfold ampW
  have h2 : 2 ≤ nu α p / X := by
    rw [le_div_iff₀ hX]; linarith
  rw [Phi_eq_zero h2, mul_zero]

lemma ampW_le_rpow_of_le {α : ℝ} (hα : 0 < α) {X K : ℝ} (hK : 0 < K) (p : ℕ × ℕ)
    (h : K ≤ nu α p) : ampW α X p ≤ K ^ (-(1 / 2 : ℝ)) :=
  (ampW_le_rpow hα X p).trans (Real.rpow_le_rpow_of_nonpos hK h (by norm_num))

lemma rpow_neg_half_mul_self {K : ℝ} (hK : 0 < K) :
    K ^ (-(1 / 2 : ℝ)) * K ^ (-(1 / 2 : ℝ)) = 1 / K := by
  have h1 : K ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) = K ^ (-(1 / 2 : ℝ)) * K ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_add hK _ _
  rw [← h1]
  have h2 : (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) = (-1 : ℝ) := by norm_num
  rw [h2, Real.rpow_neg_one, one_div]

lemma nu_zero_left (α : ℝ) (m : ℕ) : nu α (0, m) = α * ((m : ℝ) + α) := by
  simp [nu, nstar]

lemma nu_zero_right (α : ℝ) (m : ℕ) : nu α (m, 0) = ((m : ℝ) + α) * α := by
  simp [nu, nstar]

lemma one_le_abs_cast_sub {m m' : ℕ} (h : m ≠ m') : 1 ≤ |(m : ℝ) - (m' : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · have h1 : (m' : ℝ) ≥ (m : ℝ) + 1 := by
      have : m + 1 ≤ m' := hlt
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast this
      push_cast at h2
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : (m : ℝ) ≥ (m' : ℝ) + 1 := by
      have : m' + 1 ≤ m := hgt
      have h2 : ((m' + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at h2
      linarith
    rw [abs_of_pos (by linarith)]
    linarith

/-- Two indices with a zero coordinate cannot have `nu`-values closer than `α`:
`nu α (0,m) = α (m + α)` is injective in `m` with spacing `α`. -/
lemma zero_coord_apart {α : ℝ} (hα : 0 < α) {m m' : ℕ} (h : m ≠ m') :
    α ≤ |nu α (0, m) - nu α (0, m')| := by
  rw [nu_zero_left, nu_zero_left]
  have h1 : α * ((m : ℝ) + α) - α * ((m' : ℝ) + α) = α * ((m : ℝ) - m') := by ring
  rw [h1, abs_mul, abs_of_pos hα]
  have h2 : (1 : ℝ) ≤ |(m : ℝ) - (m' : ℝ)| := one_le_abs_cast_sub h
  nlinarith

/-- The exact difference of a zero-coordinate index and a general one. -/
lemma nu_sub_zero_left (α : ℝ) (m a b : ℕ) :
    nu α (0, m) - nu α (a, b) = α * ((m : ℝ) - a - b) - (a : ℝ) * b := by
  simp only [nu, nstar, Nat.cast_zero, zero_add]
  ring

/-- **The obstruction to plan step 5.**  A mixed near collision `(0,m)` versus
`(a,b)` forces the *integer* `a*b` to lie within `c` of the multiple
`((m : ℝ) - a - b) * α` of `α`, i.e. it is a statement about the fractional parts
of `a*b/α = a*b * (1/α)` — about `1/α`, not about `α`.  `hexp` controls only
`‖k α‖`, so it cannot bound this, and `lem7Count`'s box (which starts at `1`) cannot
hold the pair either.  This class is therefore not covered by `Lemma7Hyp`. -/
lemma mixed_ab_near {α : ℝ} {m a b : ℕ} {c : ℝ}
    (h : |nu α (0, m) - nu α (a, b)| < c) :
    |(a : ℝ) * (b : ℝ) - ((m : ℝ) - a - b) * α| < c := by
  rw [nu_sub_zero_left, abs_sub_comm] at h
  simpa only [mul_comm] using h

/-! ### Box membership for the `lem7Count` injection -/

lemma fst_le_of_nu_le {α U : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {p : ℕ × ℕ} (h2 : 1 ≤ p.2)
    (h : nu α p ≤ U) : (p.1 : ℝ) ≤ U / α := by
  have hν1 : (p.1 : ℝ) ≤ nstar α p.1 := by
    unfold nstar; linarith
  have hν2 : 1 ≤ nstar α p.2 := one_le_nstar hα h2
  have hν0 : 0 ≤ nstar α p.1 := le_of_lt (nstar_pos hα p.1)
  have h1 : (p.1 : ℝ) ≤ nu α p := by
    unfold nu
    exact le_trans hν1 (le_mul_of_one_le_right hν0 hν2)
  have hU0 : 0 ≤ U := le_trans (le_of_lt (nu_pos hα p)) h
  have h3 : U ≤ U / α := by
    rw [le_div_iff₀ hα]; nlinarith
  linarith

lemma snd_le_of_nu_le {α U : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {p : ℕ × ℕ} (h1 : 1 ≤ p.1)
    (h : nu α p ≤ U) : (p.2 : ℝ) ≤ U / α := by
  have hν1 : (p.2 : ℝ) ≤ nstar α p.2 := by
    unfold nstar; linarith
  have hν2 : 1 ≤ nstar α p.1 := one_le_nstar hα h1
  have hν0 : 0 ≤ nstar α p.2 := le_of_lt (nstar_pos hα p.2)
  have h2 : (p.2 : ℝ) ≤ nu α p := by
    unfold nu
    rw [mul_comm]
    exact le_trans hν1 (le_mul_of_one_le_right hν0 hν2)
  have hU0 : 0 ≤ U := le_trans (le_of_lt (nu_pos hα p)) h
  have h3 : U ≤ U / α := by
    rw [le_div_iff₀ hα]; nlinarith
  linarith

lemma fst_mem_box_of_nu_le {α U : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {p : ℕ × ℕ}
    (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (h : nu α p ≤ U) : p.1 ∈ Finset.Icc 1 ⌊U / α⌋₊ := by
  rw [Finset.mem_Icc]
  exact ⟨h1, Nat.le_floor (fst_le_of_nu_le hα hα1 h2 h)⟩

lemma snd_mem_box_of_nu_le {α U : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {p : ℕ × ℕ}
    (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (h : nu α p ≤ U) : p.2 ∈ Finset.Icc 1 ⌊U / α⌋₊ := by
  rw [Finset.mem_Icc]
  exact ⟨h2, Nat.le_floor (snd_le_of_nu_le hα hα1 h1 h)⟩

/-- Step 4, constant-2 form (recommended route, no `exp` bounds needed).

If `|log a - log b| ≤ ε`, `a, b ∈ (0, 2K]` and `ε ≥ 0` then `|a - b| ≤ 2 K ε`.
Proof: with `M = max a b`, `n = min a b`, `Real.one_sub_inv_le_log_of_pos` gives
`1 - n/M ≤ log (M/n) = |log a - log b| ≤ ε`, so `M - n ≤ M ε ≤ 2 K ε`. -/
lemma abs_sub_le_two_mul {a b ε K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log a - Real.log b| ≤ ε) (hε : 0 ≤ ε)
    (haK : a ≤ 2 * K) (hbK : b ≤ 2 * K) : |a - b| ≤ 2 * K * ε := by
  have h1 : Real.log a - Real.log b ≤ ε := (abs_le.1 h).2
  have h2 : Real.log b - Real.log a ≤ ε := by linarith [(abs_le.1 h).1]
  rcases le_total b a with hba | hab
  · have hbne : b ≠ 0 := hb.ne'
    have hane : a ≠ 0 := ha.ne'
    have hpos : 0 < a / b := div_pos ha hb
    have hlog : Real.log (a / b) = Real.log a - Real.log b := Real.log_div hane hbne
    have h3 : 1 - b / a ≤ ε := by
      have h4 := Real.one_sub_inv_le_log_of_pos hpos
      rw [hlog] at h4
      have hinv : (a / b)⁻¹ = b / a := by
        rw [inv_div]
      rw [hinv] at h4
      linarith
    have hd : a - b = a * (1 - b / a) := by
      field_simp
    rw [abs_of_nonneg (by linarith), hd]
    calc a * (1 - b / a) ≤ a * ε := mul_le_mul_of_nonneg_left h3 (le_of_lt ha)
      _ ≤ 2 * K * ε := by
          have h5 : a * ε ≤ (2 * K) * ε := mul_le_mul_of_nonneg_right haK hε
          linarith
  · have hpos : 0 < b / a := div_pos hb ha
    have hlog : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'
    have h3 : 1 - a / b ≤ ε := by
      have h4 := Real.one_sub_inv_le_log_of_pos hpos
      rw [hlog] at h4
      have hinv : (b / a)⁻¹ = a / b := by
        rw [inv_div]
      rw [hinv] at h4
      linarith
    have hd : b - a = b * (1 - a / b) := by
      field_simp
    have habs : |a - b| = b - a := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs, hd]
    calc b * (1 - a / b) ≤ b * ε := mul_le_mul_of_nonneg_left h3 (le_of_lt hb)
      _ ≤ 2 * K * ε := by
          have h5 : b * ε ≤ (2 * K) * ε := mul_le_mul_of_nonneg_right hbK hε
          linarith

/-- Step 4 in the form used in the window argument: inside a level-`K` window a
logarithmic distance `C₀/T` forces `|nu p - nu p'| ≤ 2 K C₀/T`. -/
lemma nu_dist_le {α : ℝ} (hα : 0 < α) {K C₀ T : ℝ} (hT : 0 < T) (hC₀ : 0 ≤ C₀) {p p' : ℕ × ℕ}
    (hp : K ≤ nu α p) (hp2 : nu α p ≤ 2 * K) (hp' : K ≤ nu α p')
    (hp2' : nu α p' ≤ 2 * K)
    (hlog : |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T) :
    |nu α p - nu α p'| ≤ 2 * K * (C₀ / T) := by
  have h1 : 0 < nu α p := nu_pos hα p
  have h2 : 0 < nu α p' := nu_pos hα p'
  have hε : 0 ≤ C₀ / T := div_nonneg hC₀ (le_of_lt hT)
  exact abs_sub_le_two_mul h1 h2 hlog hε hp2 hp2'

/-- **Step 5 bookkeeping, resolved in favour of the stated hypothesis.**

If `6 C₀ delta T ≤ α`, `0 < C₀`, `0 < T` and `K ≤ 2 * cutN T`, then
`3 C₀ K / T ≤ α`.  Since `cutN T = delta T * T`, this is just
`3 C₀ K/T ≤ 6 C₀ delta T ≤ α`.  Combined with `nu_dist_le`, this shows that
`c = max ((log (4K))^(-10), 3 C₀ K/T)` is admissible in `Lemma7Hyp` at every
window that meets the support `nu p < 2 * cutN T`, including the top one — the
factor `4` in `K ≤ 4 cutN T` never arises because `ampW` vanishes for
`2 * cutN T ≤ nu p`. -/
lemma three_mul_le_alpha {α C₀ T K : ℝ} (hC0 : 0 < C₀) (hT : 0 < T)
    (h : 6 * C₀ * delta T ≤ α) (hK : K ≤ 2 * cutN T) : 3 * C₀ * K / T ≤ α := by
  have h1 : 3 * C₀ * K ≤ 3 * C₀ * (2 * cutN T) := by nlinarith
  have h2 : 3 * C₀ * K / T ≤ 3 * C₀ * (2 * cutN T) / T :=
    div_le_div_of_nonneg_right h1 (le_of_lt hT)
  have h3 : 3 * C₀ * (2 * cutN T) / T = 6 * C₀ * delta T := by
    unfold cutN
    field_simp
    ring
  linarith



/-! ## 18. The window interface and dyadic sums -/

lemma Phi_eq_zero_of_two_le {x : ℝ} (h : 2 ≤ x) : Phi x = 0 := Phi_eq_zero h

lemma ampW_le_inv_sqrt {α X : ℝ} (hα : 0 < α) (p : ℕ × ℕ) :
    ampW α X p ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (Phi_le_one (nu α p / X))
    (Real.rpow_nonneg (le_of_lt (nu_pos hα p)) (-(1 / 2 : ℝ)))
  simpa [ampW] using h

lemma ampW_mul_le {α X K : ℝ} (hα : 0 < α) (hK : 0 < K) {p p' : ℕ × ℕ}
    (hp : K ≤ nu α p) (hp' : K ≤ nu α p') : ampW α X p * ampW α X p' ≤ 1 / K := by
  have hnp := nu_pos hα p
  have hnp' := nu_pos hα p'
  have h1 := ampW_le_inv_sqrt (α := α) (X := X) hα p
  have h2 := ampW_le_inv_sqrt (α := α) (X := X) hα p'
  have h0' := ampW_nonneg (α := α) (X := X) hα p'
  calc ampW α X p * ampW α X p'
      ≤ (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α p') ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul h1 h2 h0' (le_of_lt (Real.rpow_pos_of_pos hnp _))
    _ = (nu α p * nu α p') ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (le_of_lt hnp) (le_of_lt hnp')]
    _ ≤ (K * K) ^ (-(1 / 2 : ℝ)) := by
        apply Real.rpow_le_rpow_of_nonpos (mul_pos hK hK) _ (by norm_num)
        nlinarith
    _ = 1 / K := by
        rw [Real.rpow_neg (le_of_lt (mul_pos hK hK)), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul_self (le_of_lt hK), inv_eq_one_div]

/-- Only pairs with `nu α p < 2 * X` contribute to the weighted sum. -/

lemma ampW_mul_le_two_div {α X K : ℝ} (hα : 0 < α) (hK : 0 < K) {p p' : ℕ × ℕ}
    (hp : K / 2 ≤ nu α p) (hp' : K / 2 ≤ nu α p') : ampW α X p * ampW α X p' ≤ 2 / K := by
  have hKh : (0 : ℝ) < K / 2 := by linarith
  have h := ampW_mul_le (α := α) (X := X) (K := K / 2) hα hKh hp hp'
  have h2 : (1 : ℝ) / (K / 2) = 2 / K := by field_simp
  linarith

/-- Only pairs with `nu p < 2 * X` contribute. -/

theorem abs_sub_le_max_mul_abs_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x - y| ≤ max x y * |Real.log x - Real.log y| := by
  rcases le_total x y with hxy | hxy
  · have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    have hmax : max x y = y := max_eq_right hxy
    have habs1 : |x - y| = y - x := by
      rw [abs_of_nonpos (by linarith : x - y ≤ 0)]; ring
    have habs2 : |Real.log x - Real.log y| = Real.log y - Real.log x := by
      rw [abs_of_nonpos (by linarith : Real.log x - Real.log y ≤ 0)]; ring
    rw [habs1, habs2, hmax]
    have hz : (0 : ℝ) < y / x := div_pos hy hx
    have h1 := Real.one_sub_inv_le_log_of_pos hz
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at h1
    have heq : 1 - (y / x)⁻¹ = (y - x) / y := by field_simp
    rw [heq, div_le_iff₀ hy] at h1
    linarith
  · have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy hxy
    have hmax : max x y = x := max_eq_left hxy
    have habs1 : |x - y| = x - y := by
      rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    have habs2 : |Real.log x - Real.log y| = Real.log x - Real.log y := by
      rw [abs_of_nonneg (by linarith : 0 ≤ Real.log x - Real.log y)]
    rw [habs1, habs2, hmax]
    have hz : (0 : ℝ) < x / y := div_pos hx hy
    have h1 := Real.one_sub_inv_le_log_of_pos hz
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at h1
    have heq : 1 - (x / y)⁻¹ = (x - y) / x := by field_simp
    rw [heq, div_le_iff₀ hx] at h1
    linarith

/-- The `nu`-phrasing of the sharp distance bound. -/

theorem abs_sub_nu_le_max_mul {α : ℝ} (hα : 0 < α) (p p' : ℕ × ℕ) :
    |nu α p - nu α p'| ≤ max (nu α p) (nu α p') *
      |Real.log (nu α p) - Real.log (nu α p')| :=
  abs_sub_le_max_mul_abs_log_sub (nu_pos hα p) (nu_pos hα p')

lemma coord_le_floor_div {α U : ℝ} (hα : 0 < α) {n m : ℕ}
    (h : nstar α n * nstar α m ≤ U) : n ≤ ⌊U / α⌋₊ := by
  have h1 : nstar α n ≤ U / α := nstar_le_of_mul_le hα h
  have h2 : (n : ℝ) ≤ U / α := by
    have : (n : ℝ) ≤ nstar α n := by unfold nstar; linarith
    linarith
  exact Nat.le_floor h2

/-- The pairs near-colliding inside `W × W'` inject into the set `lem7Count α U c` counts. -/

theorem card_near_le_lem7Count {α U c : ℝ} (hα : 0 < α)
    (W W' : Finset (ℕ × ℕ))
    (hWbox : ∀ p ∈ W, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hW'box : ∀ p ∈ W', 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hWU : ∀ p ∈ W, nu α p ≤ U) (hW'U : ∀ p ∈ W', nu α p ≤ U) :
    ((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        nstar α q.1.1 * nstar α q.1.2 ≤ U ∧
        nstar α q.2.1 * nstar α q.2.2 ≤ U ∧
        0 < |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| ∧
        |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| < c)).card
      ≤ lem7Count α U c := by
  unfold lem7Count
  have hsub : W ×ˢ W' ⊆
      (Finset.Icc 1 ⌊U / α⌋₊ ×ˢ Finset.Icc 1 ⌊U / α⌋₊) ×ˢ
        (Finset.Icc 1 ⌊U / α⌋₊ ×ˢ Finset.Icc 1 ⌊U / α⌋₊) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨b11, b12⟩ := hWbox q.1 hq1
    obtain ⟨b21, b22⟩ := hW'box q.2 hq2
    have h1' : nstar α q.1.2 * nstar α q.1.1 ≤ U := by rw [mul_comm]; exact hWU q.1 hq1
    have h2' : nstar α q.2.2 * nstar α q.2.1 ≤ U := by rw [mul_comm]; exact hW'U q.2 hq2
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
      Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_Icc.mpr ⟨b11, coord_le_floor_div hα (hWU q.1 hq1)⟩
    · exact Finset.mem_Icc.mpr ⟨b12, coord_le_floor_div hα h1'⟩
    · exact Finset.mem_Icc.mpr ⟨b21, coord_le_floor_div hα (hW'U q.2 hq2)⟩
    · exact Finset.mem_Icc.mpr ⟨b22, coord_le_floor_div hα h2'⟩
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

theorem window_sum_le {α X K c ε U : ℝ} (hα : 0 < α) (hK : 0 < K)
    (W W' : Finset (ℕ × ℕ))
    (hWbox : ∀ p ∈ W, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hW'box : ∀ p ∈ W', 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hWU : ∀ p ∈ W, nu α p ≤ U)
    (hW'U : ∀ p ∈ W', nu α p ≤ U)
    (hWlo : ∀ p ∈ W, K / 2 ≤ nu α p)
    (hW'lo : ∀ p ∈ W', K / 2 ≤ nu α p)
    (hdist : ∀ p ∈ W, ∀ p' ∈ W',
      |Real.log (nu α p) - Real.log (nu α p')| ≤ ε → |nu α p - nu α p'| < c) :
    ∑ p ∈ W, ∑ p' ∈ W',
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ ε)
          then ampW α X p * ampW α X p' else 0)
      ≤ (2 / K) * (lem7Count α U c : ℝ) := by
  have hcard : ((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      nstar α q.1.1 * nstar α q.1.2 ≤ U ∧
        nstar α q.2.1 * nstar α q.2.2 ≤ U ∧
          0 < |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| ∧
            |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| < c)).card
      ≤ lem7Count α U c :=
    card_near_le_lem7Count hα W W' hWbox hW'box hWU hW'U
  have hstep1 : ∑ p ∈ W, ∑ p' ∈ W',
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ ε)
          then ampW α X p * ampW α X p' else 0)
      = ∑ q ∈ W ×ˢ W',
        (if (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)
          then ampW α X q.1 * ampW α X q.2 else 0) := by
    rw [Finset.sum_product]
  have hstep2 : ∑ q ∈ W ×ˢ W',
        (if (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)
          then ampW α X q.1 * ampW α X q.2 else 0)
      ≤ ∑ q ∈ W ×ˢ W',
        (if (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)
          then (2 / K : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    by_cases hc : (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
        |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)
    · rw [if_pos hc, if_pos hc]
      exact ampW_mul_le_two_div hα hK (hWlo q.1 hq1) (hW'lo q.2 hq2)
    · rw [if_neg hc, if_neg hc]
  have hstep3 : ∑ q ∈ W ×ˢ W',
        (if (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)
          then (2 / K : ℝ) else 0)
      = (2 / K) * (((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsub : (W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
          |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε))
      ⊆ (W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          nstar α q.1.1 * nstar α q.1.2 ≤ U ∧
            nstar α q.2.1 * nstar α q.2.2 ≤ U ∧
              0 < |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| ∧
                |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| < c) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    obtain ⟨⟨hq1, hq2⟩, hne, hnu, hlog⟩ := hq
    exact ⟨⟨hq1, hq2⟩, hWU q.1 hq1, hW'U q.2 hq2,
      abs_pos.mpr (sub_ne_zero.mpr (fun h => hnu h.symm)),
      hdist q.1 hq1 q.2 hq2 hlog⟩
  have hle3 : (((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
          |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε))).card : ℝ)
      ≤ (((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          nstar α q.1.1 * nstar α q.1.2 ≤ U ∧
            nstar α q.2.1 * nstar α q.2.2 ≤ U ∧
              0 < |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| ∧
                |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| < c)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hK2 : (0 : ℝ) < 2 / K := by positivity
  calc ∑ p ∈ W, ∑ p' ∈ W',
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ ε)
          then ampW α X p * ampW α X p' else 0)
      = ∑ q ∈ W ×ˢ W',
        (if (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)
          then ampW α X q.1 * ampW α X q.2 else 0) := hstep1
    _ ≤ ∑ q ∈ W ×ˢ W',
        (if (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)
          then (2 / K : ℝ) else 0) := hstep2
    _ = (2 / K) * (((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε))).card : ℝ) := hstep3
    _ ≤ (2 / K) * (lem7Count α U c : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hK2)
        exact le_trans hle3 (by exact_mod_cast hcard)


/-- Step 4 of the plan in the form the window lemma needs: if both `nu`'s are at most `2K`
then a log-window of width `eps` gives an additive window of width `2*K*eps`. -/

theorem abs_sub_nu_le_window {α K ε : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    {p p' : ℕ × ℕ} (hp : nu α p ≤ 2 * K) (hp' : nu α p' ≤ 2 * K)
    (h : |Real.log (nu α p) - Real.log (nu α p')| ≤ ε) :
    |nu α p - nu α p'| ≤ 2 * K * ε := by
  have h1 := abs_sub_nu_le_max_mul hα p p'
  have h2 : max (nu α p) (nu α p') ≤ 2 * K := max_le hp hp'
  calc |nu α p - nu α p'|
      ≤ max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')| := h1
    _ ≤ (2 * K) * ε := by
        apply mul_le_mul h2 h (abs_nonneg _)
        linarith

theorem geom_dyadic (J : ℕ) :
    ∑ k ∈ Finset.range J, (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2
      ≤ 2 * (2 : ℝ) ^ J * ((J : ℝ) + 1) ^ 2 := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    rw [h2]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith [ih, hpos, sq_nonneg ((n : ℝ) + 1), sq_nonneg ((n : ℝ) + 2)]

/-- Step 6: the dyadic sum of the window costs is dominated by the top window. -/

theorem dyadic_log_sq_sum (J : ℕ) :
    ∑ k ∈ Finset.range J, (2 : ℝ) ^ k * (Real.log ((2 : ℝ) ^ (k + 1))) ^ 2
      ≤ 2 * (2 : ℝ) ^ J * (Real.log ((2 : ℝ) ^ (J + 1))) ^ 2 := by
  have hlog : ∀ k : ℕ, Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
    intro k
    rw [Real.log_pow]
    push_cast
    ring
  simp only [hlog]
  have hfac : ∑ k ∈ Finset.range J, (2 : ℝ) ^ k * (((k : ℝ) + 1) * Real.log 2) ^ 2
      = (Real.log 2) ^ 2 * ∑ k ∈ Finset.range J, (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hfac]
  have hg := geom_dyadic J
  have hL2 : (0 : ℝ) ≤ (Real.log 2) ^ 2 := sq_nonneg _
  nlinarith [hg, hL2, sq_nonneg (((J : ℝ) + 1) * Real.log 2)]



#print axioms D4.Phi_eq_zero_of_two_le
#print axioms D4.ampW_mul_le
#print axioms D4.abs_sub_le_max_mul_abs_log_sub
#print axioms D4.abs_sub_nu_le_max_mul
#print axioms D4.lem7Count_mono
#print axioms D4.card_near_le_lem7Count
#print axioms D4.window_sum_le
#print axioms D4.abs_sub_nu_le_window
#print axioms D4.geom_dyadic
#print axioms D4.dyadic_log_sq_sum

end D4
