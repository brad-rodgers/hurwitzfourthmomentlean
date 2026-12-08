import Prop10Asm
import Hs8D4

set_option maxHeartbeats 1200000

open MeasureTheory intervalIntegral Filter
open scoped BigOperators Topology

noncomputable section

/-!
# Proposition 10, step (13) = `CutoffCompare`: the telescoping proof

The paper's `B′ − B″` has coefficients supported in the band
`N/2 < n ≤ Kb T` (`N = cutN T`), and the sum of their squares is a *difference* of two
Lemma-8 sums, `lem8Sum α (Kb T) − lem8Sum α (N/2) = log²(Kb T) − log²(N/2) + O(log T)`.
Lemma 4 at length `Kb T ≍ T/(π²δ)` then gives `O(δ^{-1}log T log log T) = o((log T)²)`.

The analytic inputs are the assumed `Lemma4` and `hs8_of_vaughan` (`Hs8D4.lean`, Lemma 8 with
the explicit error `C(1 + log U)`).  Nothing in the argument needs `α < 1`, or any information
about `α` beyond what `hs8` already carries.
-/

namespace D4

/-! ## 1. `Φ̃`: the two elementary bounds and the bound on its derivative -/

lemma cc_PhiTilde_nonneg (x : ℝ) : 0 ≤ PhiTilde x := by
  have h := Phi_le_one x⁻¹
  unfold PhiTilde
  linarith

lemma cc_PhiTilde_le_one (x : ℝ) : PhiTilde x ≤ 1 := by
  have h := Phi_nonneg x⁻¹
  unfold PhiTilde
  linarith

lemma cc_PhiTilde_abs_sub_le_one (a b : ℝ) : ‖PhiTilde a - PhiTilde b‖ ≤ 1 := by
  have h1 := cc_PhiTilde_nonneg a
  have h2 := cc_PhiTilde_nonneg b
  have h3 := cc_PhiTilde_le_one a
  have h4 := cc_PhiTilde_le_one b
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma cc_deriv_Phi_eq_zero_of_lt_one {y : ℝ} (hy : y < 1) : deriv Phi y = 0 := by
  have h : Phi =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
    exact Phi_eq_one' (le_of_lt hz)
  rw [h.deriv_eq]
  simp

lemma cc_deriv_Phi_eq_zero_of_gt_two {y : ℝ} (hy : 2 < y) : deriv Phi y = 0 := by
  have h : Phi =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact Phi_eq_zero (le_of_lt hz)
  rw [h.deriv_eq]
  simp

lemma cc_exists_deriv_Phi_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, ‖deriv Phi y‖ ≤ C := by
  have hcont : Continuous (deriv Phi) := ContDiff.continuous_deriv contDiff_Phi (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (1:ℝ) 2)
    hcont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y => ?_⟩
  rcases lt_or_ge y 1 with h1 | h1
  · rw [cc_deriv_Phi_eq_zero_of_lt_one h1]
    exact le_trans (by simp) (le_max_right _ _)
  · rcases le_or_gt y 2 with h2 | h2
    · exact le_trans (hC y ⟨h1, h2⟩) (le_max_left _ _)
    · rw [cc_deriv_Phi_eq_zero_of_gt_two h2]
      exact le_trans (by simp) (le_max_right _ _)

/-- A global bound for `‖Φ′‖`. -/
noncomputable def ccCPhi : ℝ := max 1 (Classical.choose cc_exists_deriv_Phi_bound)

lemma ccCPhi_pos : 0 < ccCPhi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma ccCPhi_ge_one : 1 ≤ ccCPhi := le_max_left _ _

lemma cc_deriv_Phi_bound (y : ℝ) : ‖deriv Phi y‖ ≤ ccCPhi :=
  le_trans ((Classical.choose_spec cc_exists_deriv_Phi_bound).2 y) (le_max_right _ _)

/-- The derivative of `Φ̃` at a nonzero point. -/
lemma cc_hasDerivAt_PhiTilde {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt PhiTilde (deriv Phi x⁻¹ / x ^ 2) x := by
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hPhi : HasDerivAt Phi (deriv Phi x⁻¹) x⁻¹ :=
    (contDiff_Phi.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun y : ℝ => Phi y⁻¹) (deriv Phi x⁻¹ * (-(x ^ 2)⁻¹)) x :=
    hPhi.comp x hinv
  have h : HasDerivAt (fun y : ℝ => (1 : ℝ) - Phi y⁻¹)
      (0 - deriv Phi x⁻¹ * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub hcomp
  have hval : deriv Phi x⁻¹ / x ^ 2 = 0 - deriv Phi x⁻¹ * (-(x ^ 2)⁻¹) := by
    field_simp
    ring
  rw [hval]
  exact h

lemma cc_deriv_PhiTilde_val {x : ℝ} (hx : x ≠ 0) : deriv PhiTilde x = deriv Phi x⁻¹ / x ^ 2 :=
  (cc_hasDerivAt_PhiTilde hx).deriv

/-- On `(0,∞)`, `‖Φ̃′‖ ≤ 4 C_Φ`: `Φ̃′ = Φ′(1/x)/x²`, and `Φ′` vanishes off `[1,2]`. -/
lemma cc_deriv_PhiTilde_bound {x : ℝ} (hx : 0 < x) : ‖deriv PhiTilde x‖ ≤ 4 * ccCPhi := by
  rw [cc_deriv_PhiTilde_val (ne_of_gt hx), Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < x ^ 2)]
  have hnonneg : (0:ℝ) ≤ 4 * ccCPhi := by linarith [ccCPhi_pos]
  rcases le_or_gt 1 x⁻¹ with h1 | h1
  · rcases le_or_gt x⁻¹ 2 with h2 | h2
    · have hxhalf : (1/2 : ℝ) ≤ x := by
        have h : x⁻¹ * x ≤ 2 * x := mul_le_mul_of_nonneg_right h2 (le_of_lt hx)
        rw [inv_mul_cancel₀ (ne_of_gt hx)] at h
        linarith
      have hx2' : (1/4 : ℝ) ≤ x ^ 2 := by nlinarith
      have hx2 : (0:ℝ) < x ^ 2 := by positivity
      calc |deriv Phi x⁻¹| / x ^ 2 ≤ ccCPhi / x ^ 2 :=
            div_le_div_of_nonneg_right (cc_deriv_Phi_bound _) (le_of_lt hx2)
        _ ≤ ccCPhi / (1/4) :=
            div_le_div_of_nonneg_left (le_of_lt ccCPhi_pos) (by norm_num) hx2'
        _ = 4 * ccCPhi := by ring
    · rw [cc_deriv_Phi_eq_zero_of_gt_two h2, abs_zero, zero_div]
      exact hnonneg
  · rw [cc_deriv_Phi_eq_zero_of_lt_one h1, abs_zero, zero_div]
    exact hnonneg

/-! ## 2. The chain rule for `t ↦ Φ̃(n / M(t))` -/

lemma cc_hasDerivAt_Mfun {T : ℝ} (hT : 1 < T) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u => Mfun T u) (2 * Mfun T t / t) t := by
  have hc0 : cutN T ≠ 0 := ne_of_gt (cutN_pos hT)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : HasDerivAt (fun u : ℝ => (u / (2 * Real.pi)) ^ 2)
      (2 * (t / (2 * Real.pi)) ^ (2 - 1) * (1 / (2 * Real.pi))) t :=
    ((hasDerivAt_id t).div_const (2 * Real.pi)).pow 2
  have h2 : HasDerivAt (fun u : ℝ => (u / (2 * Real.pi)) ^ 2 / cutN T)
      (2 * (t / (2 * Real.pi)) ^ (2 - 1) * (1 / (2 * Real.pi)) / cutN T) t :=
    h1.div_const (cutN T)
  have hval : 2 * (t / (2 * Real.pi)) ^ (2 - 1) * (1 / (2 * Real.pi)) / cutN T
      = 2 * Mfun T t / t := by
    unfold Mfun
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    field_simp
  rw [hval] at h2
  exact h2

lemma cc_hasDerivAt_div_Mfun {T : ℝ} (hT : 1 < T) {t : ℝ} (ht : 0 < t) (n : ℝ) :
    HasDerivAt (fun u => n / Mfun T u) (-(2 / t) * (n / Mfun T t)) t := by
  have hMpos : 0 < Mfun T t := Mfun_pos hT ht
  have hinv : HasDerivAt (fun u => (Mfun T u)⁻¹)
      (-(2 * Mfun T t / t) / (Mfun T t) ^ 2) t :=
    (cc_hasDerivAt_Mfun hT (ne_of_gt ht)).inv (ne_of_gt hMpos)
  have h := hinv.const_mul n
  have hval : n * (-(2 * Mfun T t / t) / (Mfun T t) ^ 2) = -(2 / t) * (n / Mfun T t) := by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hM0 : Mfun T t ≠ 0 := ne_of_gt hMpos
    field_simp
  rw [hval] at h
  exact h

/-- The derivative of `t ↦ Φ̃(n / M(t))`. -/
lemma cc_hasDerivAt_PhiTilde_div {T : ℝ} (hT : 1 < T) {t : ℝ} (ht : 0 < t) (n : ℝ)
    (hn : 0 < n) :
    HasDerivAt (fun u => PhiTilde (n / Mfun T u))
      (deriv PhiTilde (n / Mfun T t) * (-(2 / t) * (n / Mfun T t))) t := by
  have hpos : 0 < n / Mfun T t := div_pos hn (Mfun_pos hT ht)
  have h2 : HasDerivAt PhiTilde (deriv PhiTilde (n / Mfun T t)) (n / Mfun T t) := by
    have h := cc_hasDerivAt_PhiTilde (x := n / Mfun T t) (ne_of_gt hpos)
    rw [show deriv Phi (n / Mfun T t)⁻¹ / (n / Mfun T t) ^ 2 = deriv PhiTilde (n / Mfun T t)
      from (cc_deriv_PhiTilde_val (ne_of_gt hpos)).symm] at h
    exact h
  have hmain : HasDerivAt ((fun y => PhiTilde y) ∘ (fun u => n / Mfun T u))
      (deriv PhiTilde (n / Mfun T t) * (-(2 / t) * (n / Mfun T t))) t :=
    h2.comp t (cc_hasDerivAt_div_Mfun hT ht n)
  simpa only [Function.comp_apply] using hmain

/-- The derivative bound used in Lemma 4: `t ‖d/dt Φ̃(n/M(t))‖ ≤ 64 C_Φ`. -/
lemma cc_deriv_PhiTilde_div_bound {T : ℝ} (hT : 1 < T) {t : ℝ} (ht : 0 < t) {n : ℝ}
    (hn : 0 < n) (hx8 : n / Mfun T t ≤ 8) :
    ‖deriv (fun u => PhiTilde (n / Mfun T u)) t‖ ≤ 64 * ccCPhi / t := by
  rw [(cc_hasDerivAt_PhiTilde_div hT ht n hn).deriv, norm_mul]
  have hx0 : 0 < n / Mfun T t := div_pos hn (Mfun_pos hT ht)
  have hb1 : ‖deriv PhiTilde (n / Mfun T t)‖ ≤ 4 * ccCPhi := cc_deriv_PhiTilde_bound hx0
  have hb2 : ‖(-(2 / t) * (n / Mfun T t) : ℝ)‖ ≤ 16 / t := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have h2t : (0:ℝ) < 2 / t := by positivity
    rw [abs_of_pos h2t, abs_of_pos hx0]
    have : (2 / t) * (n / Mfun T t) ≤ (2 / t) * 8 := by
      apply mul_le_mul_of_nonneg_left hx8 (le_of_lt h2t)
    calc (2 / t) * (n / Mfun T t) ≤ (2 / t) * 8 := this
      _ = 16 / t := by ring
  have h4 : (0:ℝ) ≤ 4 * ccCPhi := by linarith [ccCPhi_pos]
  calc ‖deriv PhiTilde (n / Mfun T t)‖ * ‖(-(2 / t) * (n / Mfun T t) : ℝ)‖
      ≤ (4 * ccCPhi) * (16 / t) := by
        apply mul_le_mul hb1 hb2 (norm_nonneg _) h4
    _ = 64 * ccCPhi / t := by ring


/-! ## 3. Grouping by `n = j₁j₂` -/

/-- `Bdual` at an *arbitrary* positive cutoff, grouped by the product `n = j₁j₂`. -/
theorem cc_Bdual_eq_coefSum_gen {α M t : ℝ} (hMpos : 0 < M) :
    Bdual α M t =
      ∑ n ∈ Finset.Icc 1 ⌊M⌋₊,
        cCoef α n * (((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I))
          * (PhiTilde ((n : ℝ) / M) : ℂ) := by
  set K : ℕ := ⌊2 * M⌋₊ with hK
  set N : ℕ := ⌊M⌋₊ with hN
  have hNK : N ≤ K := by
    rw [hN, hK]
    exact Nat.floor_mono (by linarith)
  have hNlt : (N : ℝ) ≤ M := Nat.floor_le (le_of_lt hMpos)
  have hNlt' : M < (N : ℝ) + 1 := Nat.lt_floor_add_one M
  -- step 1: as a sum over pairs
  have h1 : Bdual α M t
      = ∑ p ∈ (Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K), bterm α M t p.1 p.2 := by
    rw [Bdual, Finset.sum_product]
  rw [h1]
  -- step 2: drop the terms whose product exceeds `N`
  have h2 : ∑ p ∈ (Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K), bterm α M t p.1 p.2
      = ∑ p ∈ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun p => p.1 * p.2 ≤ N),
          bterm α M t p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hle : p.1 * p.2 ≤ N
    · simp [hle]
    · have h0 : bterm α M t p.1 p.2 = 0 := by
        have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).1).1
        have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
        have hprod : M < (p.1 : ℝ) * (p.2 : ℝ) := by
          have hlt : N + 1 ≤ p.1 * p.2 := Nat.lt_of_not_le hle
          have hcast : ((N : ℝ) + 1) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
            have : ((N + 1 : ℕ) : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hlt
            push_cast at this
            exact this
          linarith
        have hge : 1 ≤ (p.1 : ℝ) * (p.2 : ℝ) / M := by
          rw [le_div_iff₀ hMpos]
          linarith
        unfold bterm
        rw [PhiTilde_eq_zero_of_one_le hge]
        simp
      rw [if_neg hle, h0]
  rw [h2]
  -- step 3: group by the product
  have hmap : ∀ p ∈ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter (fun p => p.1 * p.2 ≤ N),
      p.1 * p.2 ∈ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hle⟩ := hp
    refine Finset.mem_Icc.2 ⟨?_, hle⟩
    have h1b : 1 ≤ p.1 := (Finset.mem_Icc.1 hp1).1
    have h2' : 1 ≤ p.2 := (Finset.mem_Icc.1 hp2).1
    calc 1 = 1 * 1 := by ring
      _ ≤ p.1 * p.2 := Nat.mul_le_mul h1b h2'
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun n hn => ?_
  -- the fibre at `n` is `n.divisorsAntidiagonal`
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
  have hn0 : n ≠ 0 := by omega
  have hfib : (((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter
      (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨⟨hp1, hp2⟩, hle⟩, hpn⟩
      exact ⟨hpn, hn0⟩
    · rintro ⟨hpn, -⟩
      have hp1 : 1 ≤ p.1 := by
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · rw [h, Nat.zero_mul] at hpn; omega
        · exact h
      have hp2 : 1 ≤ p.2 := by
        rcases Nat.eq_zero_or_pos p.2 with h | h
        · rw [h, Nat.mul_zero] at hpn; omega
        · exact h
      have hp1K : p.1 ≤ K := by
        have h1 : p.1 ≤ p.1 * p.2 := by
          calc p.1 = p.1 * 1 := (mul_one _).symm
            _ ≤ p.1 * p.2 := Nat.mul_le_mul_left p.1 hp2
        exact le_trans (le_trans (by rw [← hpn]; exact h1) hnN) hNK
      have hp2K : p.2 ≤ K := by
        have h1 : p.2 ≤ p.1 * p.2 := by
          calc p.2 = 1 * p.2 := (one_mul _).symm
            _ ≤ p.1 * p.2 := Nat.mul_le_mul_right p.2 hp1
        exact le_trans (le_trans (by rw [← hpn]; exact h1) hnN) hNK
      exact ⟨⟨⟨⟨hp1, hp1K⟩, ⟨hp2, hp2K⟩⟩, by rw [hpn]; exact hnN⟩, hpn⟩
  rw [hfib, Nat.sum_divisorsAntidiagonal]
  -- the remaining factors are constant on the fibre
  have hconst : ∀ d ∈ n.divisors, bterm α M t d (n / d)
      = eFun (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))
        * (((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I)) * (PhiTilde ((n : ℝ) / M) : ℂ) := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.1 hd).1
    have hdn : n / d * d = n := Nat.div_mul_cancel hdvd
    have hcast : ((d : ℝ) * ((n / d : ℕ) : ℝ)) = ((n : ℝ)) := by
      have : (d * (n / d) : ℕ) = n := by rw [mul_comm]; exact hdn
      exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) this
    unfold bterm
    rw [show ((d : ℝ) * ((n / d : ℕ) : ℝ)) = (n : ℝ) from hcast]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

/-- The coefficient of `n^{−1/2+it}` in `B′ − B″` (or in either sum). -/
noncomputable def ccTerm (α t M : ℝ) (n : ℕ) : ℂ :=
  cCoef α n * (((n : ℝ) : ℂ) ^ (-(1 / 2) + (t : ℂ) * Complex.I))
    * (PhiTilde ((n : ℝ) / M) : ℂ)

lemma cc_Bdual_eq_coefSum {α M t : ℝ} (hMpos : 0 < M) :
    Bdual α M t = ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, ccTerm α t M n := by
  rw [cc_Bdual_eq_coefSum_gen hMpos]
  rfl

lemma cc_term_eq_zero_of_lt {α t M : ℝ} (hMpos : 0 < M) {n : ℕ} (hn : ⌊M⌋₊ < n) :
    ccTerm α t M n = 0 := by
  have hlt : M < (n : ℝ) := by
    have h1 : ((⌊M⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
    have h2 := Nat.lt_floor_add_one M
    linarith
  have hge : 1 ≤ (n : ℝ) / M := by
    rw [le_div_iff₀ hMpos]
    linarith
  simp only [ccTerm, PhiTilde_eq_zero_of_one_le hge, Complex.ofReal_zero, mul_zero]

lemma cc_lt_of_not_mem {K n : ℕ} (h1 : 1 ≤ n) (h : n ∉ Finset.Icc 1 K) : K < n := by
  by_contra hc
  push_neg at hc
  exact h (Finset.mem_Icc.2 ⟨h1, hc⟩)

/-- `B″` grouped by `n`, with the *large* index bound `Kb T`. -/
lemma cc_DualPolShort_eq_sum {α T t : ℝ} (hT : 1 < T) (hK : ⌊cutN T⌋₊ ≤ Kb T) :
    DualPolShort α T t = ∑ n ∈ Finset.Icc 1 (Kb T), ccTerm α t (cutN T) n := by
  rw [DualPolShort, cc_Bdual_eq_coefSum (cutN_pos hT)]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hK) fun n hn hn' => ?_
  exact cc_term_eq_zero_of_lt (cutN_pos hT) (cc_lt_of_not_mem (Finset.mem_Icc.1 hn).1 hn')

/-- `B′` grouped by `n`, with the *large* index bound `Kb T`. -/
lemma cc_DualPol_eq_sum {α T t : ℝ} (hT : 1 < T) (ht : t ∈ Set.Icc T (2 * T)) :
    DualPol α T t = ∑ n ∈ Finset.Icc 1 (Kb T), ccTerm α t (Mfun T t) n := by
  have htpos : 0 < t := by linarith [ht.1]
  have hMpos : 0 < Mfun T t := Mfun_pos hT htpos
  rw [DualPol_eq_Bdual hT ht, cc_Bdual_eq_coefSum hMpos]
  have hK : ⌊Mfun T t⌋₊ ≤ Kb T := by
    have h1 : Mfun T t ≤ Mfun T (2 * T) := Mfun_mono hT (le_of_lt htpos) ht.2
    have h2 : (0:ℝ) ≤ Mfun T (2 * T) := le_of_lt (Mfun_pos hT (by linarith [ht.1]))
    have h3 : Mfun T t ≤ 2 * Mfun T (2 * T) := by linarith
    exact Nat.floor_mono h3
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hK) fun n hn hn' => ?_
  exact cc_term_eq_zero_of_lt hMpos (cc_lt_of_not_mem (Finset.mem_Icc.1 hn).1 hn')

/-! ## 4. The conjugate, in Lemma 4's shape -/

/-- `conj (r^{−1/2+it}) = r^{−1/2} r^{−it}` for a positive real base. -/
lemma cc_conj_cpow {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (starRingEnd ℂ) (((r : ℂ)) ^ (-(1 / 2) + (t : ℂ) * Complex.I))
      = ((r : ℂ)) ^ (-(1 / 2) : ℂ) * ((r : ℂ)) ^ (-(t : ℂ) * Complex.I) := by
  have harg : Complex.arg ((r : ℂ)) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact fun h => Real.pi_ne_zero h.symm
  have h := Complex.cpow_conj ((r : ℂ)) (-(1 / 2) + (t : ℂ) * Complex.I) harg
  rw [Complex.conj_ofReal] at h
  rw [← h]
  have hval : (starRingEnd ℂ) (-(1 / 2) + (t : ℂ) * Complex.I)
      = (-(1 / 2) : ℂ) + (-(t : ℂ)) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hval, Complex.cpow_add _ _ (by exact_mod_cast ne_of_gt hr)]

lemma cc_norm_cpow_half (n : ℕ) (hn : 1 ≤ n) :
    ‖(((n : ℝ)) : ℂ) ^ (-(1 / 2) : ℂ)‖ = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn : (0:ℝ) < (n:ℝ))]
  norm_num

lemma cc_rpow_neg_half_sq (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
  have h : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  rw [sq, ← Real.rpow_add h]
  norm_num
  exact Real.rpow_neg_one (n : ℝ)

/-- The coefficients of `B′ − B″` conjugated, in Lemma 4's shape `f n t · n^{−it}`. -/
noncomputable def ccF (α T t : ℝ) (n : ℕ) : ℂ :=
  (starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ))
    * ((PhiTilde ((n : ℝ) / Mfun T t) : ℂ) - (PhiTilde ((n : ℝ) / cutN T) : ℂ))

lemma cc_conj_term_eq {α t M : ℝ} (hMpos : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    (starRingEnd ℂ) (ccTerm α t M n)
      = (starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ))
        * (PhiTilde ((n : ℝ) / M) : ℂ) * (((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  have hr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp only [ccTerm, map_mul, Complex.conj_ofReal]
  rw [cc_conj_cpow hr t]
  ring

/-- **The reindexing identity**: `conj(B′ − B″)` is a Lemma-4 sum `∑ f n t · n^{−it}`. -/
lemma cc_conj_diff {α T t : ℝ} (hT : 1 < T) (ht : t ∈ Set.Icc T (2 * T))
    (hK : ⌊cutN T⌋₊ ≤ Kb T) :
    (starRingEnd ℂ) (DualPol α T t - DualPolShort α T t)
      = ∑ n ∈ Finset.Icc 1 (Kb T), ccF α T t n * (((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  rw [cc_DualPol_eq_sum hT ht, cc_DualPolShort_eq_sum hT hK, map_sub, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have htpos : 0 < t := by linarith [ht.1]
  rw [cc_conj_term_eq (α := α) (t := t) (n := n) (M := Mfun T t) (Mfun_pos hT htpos) hn1,
    cc_conj_term_eq (α := α) (t := t) (n := n) (M := cutN T) (cutN_pos hT) hn1]
  simp only [ccF]
  ring


/-! ## 5. The two hypotheses of Lemma 4 -/

/-- `Φ̃` vanishes–or is `1`–on the low band `2n ≤ N`: both `Φ̃(n/M(t))` and `Φ̃(n/N)` are `1`. -/
lemma cc_ccF_eq_zero {α T t : ℝ} (hT : 1 < T) (ht : t ∈ Set.Icc T (2 * T))
    (hN : cutN T ≤ Mfun T T) {n : ℕ} (hn1 : 1 ≤ n) (hn : 2 * (n : ℝ) ≤ cutN T) :
    ccF α T t n = 0 := by
  have htpos : 0 < t := by linarith [ht.1]
  have hMT : 0 < Mfun T T := Mfun_pos hT (by linarith [ht.1])
  have hmono : Mfun T T ≤ Mfun T t := Mfun_mono (t₁ := T) (t₂ := t) hT (by linarith) ht.1
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  have hMpos : 0 < Mfun T t := Mfun_pos hT htpos
  have hcN : 0 < cutN T := cutN_pos hT
  have h1 : PhiTilde ((n:ℝ) / Mfun T t) = 1 := by
    refine PhiTilde_eq_one_of_le_half (div_pos hnpos hMpos) ?_
    rw [div_le_iff₀ hMpos]
    linarith
  have h2 : PhiTilde ((n:ℝ) / cutN T) = 1 := by
    refine PhiTilde_eq_one_of_le_half (div_pos hnpos hcN) ?_
    rw [div_le_iff₀ hcN]
    linarith
  simp only [ccF, h1, h2, Complex.ofReal_one, sub_self, mul_zero]

/-- Lemma 4's amplitude: `0` on the low band, `64 C_Φ ‖c(n)‖ n^{−1/2}` above it. -/
noncomputable def ccAmp (α T : ℝ) (n : ℕ) : ℝ :=
  if 2 * (n : ℝ) ≤ cutN T then 0 else 64 * ccCPhi * ‖cCoef α n‖ * ((n : ℝ) ^ (-(1/2) : ℝ))

lemma ccAmp_nonneg (α T : ℝ) (n : ℕ) : 0 ≤ ccAmp α T n := by
  unfold ccAmp
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by linarith [ccCPhi_pos] : (0:ℝ) ≤ 64 * ccCPhi)
      (norm_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The function fed to Lemma 4: `ccF` with the low band replaced by `0`.  On `[T,2T]` the two
agree, because `ccF` already vanishes on the low band there; but this way the derivative bound
`t ‖f′‖ ≤ Amp` also holds at the endpoint `t = T`. -/
noncomputable def ccG (α T : ℝ) (n : ℕ) : ℝ → ℂ :=
  if 2 * (n : ℝ) ≤ cutN T then (fun _ => 0) else (fun u => ccF α T u n)

lemma ccG_of_band {α T : ℝ} {n : ℕ} (hb : 2 * (n:ℝ) ≤ cutN T) :
    ccG α T n = fun _ => 0 := if_pos hb

lemma ccG_of_not_band {α T : ℝ} {n : ℕ} (hb : ¬ 2 * (n:ℝ) ≤ cutN T) :
    ccG α T n = fun u => ccF α T u n := if_neg hb

lemma ccG_apply {α T t : ℝ} (hT : 1 < T) (ht : t ∈ Set.Icc T (2 * T))
    (hN : cutN T ≤ Mfun T T) {n : ℕ} (hn1 : 1 ≤ n) : ccG α T n t = ccF α T t n := by
  by_cases hb : 2 * (n:ℝ) ≤ cutN T
  · rw [ccG_of_band hb, cc_ccF_eq_zero hT ht hN hn1 hb]
  · rw [ccG_of_not_band hb]

lemma cc_norm_ccF_le_ccAmp {α T : ℝ} (hT : 1 < T) (ht : t ∈ Set.Icc T (2 * T))
    (hN : cutN T ≤ Mfun T T) {n : ℕ} (hn1 : 1 ≤ n) :
    ‖ccF α T t n‖ ≤ ccAmp α T n := by
  by_cases hband : 2 * (n:ℝ) ≤ cutN T
  · rw [cc_ccF_eq_zero hT ht hN hn1 hband]
    simp [ccAmp, if_pos hband]
  · simp only [ccAmp, if_neg hband]
    have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
    have h3 : ‖((PhiTilde ((n:ℝ)/Mfun T t) : ℂ) - (PhiTilde ((n:ℝ)/cutN T) : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact cc_PhiTilde_abs_sub_le_one _ _
    have hnn : (0:ℝ) ≤ (n:ℝ) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (le_of_lt hnpos) _
    have hcn : (0:ℝ) ≤ ‖cCoef α n‖ := norm_nonneg _
    have hC : (1:ℝ) ≤ 64 * ccCPhi := by linarith [ccCPhi_ge_one]
    rw [ccF, norm_mul, norm_mul, Complex.norm_conj, cc_norm_cpow_half n hn1]
    calc ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) * ‖((PhiTilde ((n:ℝ)/Mfun T t) : ℂ)
            - (PhiTilde ((n:ℝ)/cutN T) : ℂ))‖
        ≤ ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left h3
          exact mul_nonneg hcn hnn
      _ = ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) := by ring
      _ ≤ 64 * ccCPhi * ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) := by
          have h := mul_le_mul_of_nonneg_right hC (mul_nonneg hcn hnn)
          calc ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ)
              = 1 * (‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ)) := (one_mul _).symm
            _ ≤ (64 * ccCPhi) * (‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ)) := h
            _ = 64 * ccCPhi * ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) := by ring

lemma cc_norm_ccG_le {α T : ℝ} (hT : 1 < T) (ht : t ∈ Set.Icc T (2 * T))
    (hN : cutN T ≤ Mfun T T) {n : ℕ} (hn1 : 1 ≤ n) :
    ‖ccG α T n t‖ ≤ ccAmp α T n := by
  rw [ccG_apply hT ht hN hn1]
  exact cc_norm_ccF_le_ccAmp hT ht hN hn1

lemma cc_deriv_PhiTilde_div_val {T : ℝ} (hT : 1 < T) {t : ℝ} (ht : 0 < t) (n : ℝ)
    (hn : 0 < n) :
    deriv (fun u => PhiTilde (n / Mfun T u)) t
      = deriv PhiTilde (n / Mfun T t) * (-(2 / t) * (n / Mfun T t)) :=
  (cc_hasDerivAt_PhiTilde_div hT ht n hn).deriv

/-- `d/dt ccF` — the `t`-dependence is only through `Φ̃(n/M(t))`. -/
lemma cc_hasDerivAt_ccF {α T : ℝ} (hT : 1 < T) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn1 : 1 ≤ n) :
    HasDerivAt (fun u => ccF α T u n)
      ((starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ))
        * ((deriv PhiTilde ((n:ℝ) / Mfun T t) * (-(2 / t) * ((n:ℝ) / Mfun T t)) : ℝ) : ℂ)) t := by
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  have hg : HasDerivAt (fun u : ℝ => (PhiTilde ((n:ℝ) / Mfun T u) : ℂ))
      ((deriv PhiTilde ((n:ℝ) / Mfun T t) * (-(2 / t) * ((n:ℝ) / Mfun T t)) : ℝ) : ℂ) t := by
    have hCLM : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) (PhiTilde ((n:ℝ) / Mfun T t)) :=
      ContinuousLinearMap.hasDerivAt Complex.ofRealCLM
    have h := HasDerivAt.scomp (x := t) hCLM (cc_hasDerivAt_PhiTilde_div hT ht (n:ℝ) hnpos)
    simpa using h
  have h2 := hg.sub_const ((PhiTilde ((n:ℝ) / cutN T)) : ℂ)
  have h3 := h2.const_mul ((starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ)))
  simpa [ccF, mul_assoc] using h3

lemma cc_deriv_ccF_bound {α T : ℝ} (hT : 1 < T) {t : ℝ} (ht : t ∈ Set.Icc T (2 * T))
    {n : ℕ} (hn1 : 1 ≤ n) (hx8 : (n:ℝ) / Mfun T t ≤ 8) :
    t * ‖deriv (fun u => ccF α T u n) t‖
      ≤ 64 * ccCPhi * ‖cCoef α n‖ * ((n:ℝ) ^ (-(1/2) : ℝ)) := by
  have htpos : 0 < t := by linarith [ht.1]
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  rw [(cc_hasDerivAt_ccF hT htpos hn1).deriv,
    ← cc_deriv_PhiTilde_div_val hT htpos (n:ℝ) hnpos,
    norm_mul, norm_mul, Complex.norm_conj, cc_norm_cpow_half n hn1, Complex.norm_real]
  have hd : ‖deriv (fun u => PhiTilde ((n:ℝ) / Mfun T u)) t‖ ≤ 64 * ccCPhi / t :=
    cc_deriv_PhiTilde_div_bound hT htpos hnpos hx8
  have hnn : (0:ℝ) ≤ (n:ℝ) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (le_of_lt hnpos) _
  have hcn : (0:ℝ) ≤ ‖cCoef α n‖ := norm_nonneg _
  have step : ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) * ‖deriv (fun u => PhiTilde ((n:ℝ) / Mfun T u)) t‖
      ≤ ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) * (64 * ccCPhi / t) := by
    apply mul_le_mul_of_nonneg_left hd
    exact mul_nonneg hcn hnn
  calc t * (‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ)
        * ‖deriv (fun u => PhiTilde ((n:ℝ) / Mfun T u)) t‖)
      ≤ t * (‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) * (64 * ccCPhi / t)) :=
        mul_le_mul_of_nonneg_left step (le_of_lt htpos)
    _ = 64 * ccCPhi * ‖cCoef α n‖ * (n:ℝ)^(-(1/2):ℝ) := by
        field_simp

/-! ## 6. `Kb T` and the ratio `n/M(t)`, then Lemma 4 -/

lemma cc_Mfun_four {T : ℝ} (hT : 1 < T) : Mfun T (2 * T) = 4 * Mfun T T := by
  have hc : cutN T ≠ 0 := ne_of_gt (cutN_pos hT)
  unfold Mfun
  field_simp
  ring

/-- `Kb T` in closed form: `⌊2T(log T)^{1/4}/π²⌋₊`. -/
lemma cc_two_Mfun_two {T : ℝ} (hT : 1 < T) :
    2 * Mfun T (2 * T) = 2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2 := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hT0 : (0:ℝ) < T := by linarith
  have hpi : (0:ℝ) < Real.pi ^ 2 := by positivity
  have hc : cutN T ≠ 0 := ne_of_gt (cutN_pos hT)
  have hL4 : (Real.log T) ^ (1/4 : ℝ) ≠ 0 := by positivity
  have hcut : cutN T = T * (Real.log T) ^ (-(1/4) : ℝ) := by
    rw [cutN, delta, mul_comm]
  have hLinv : (Real.log T) ^ (-(1/4) : ℝ) = ((Real.log T) ^ (1/4 : ℝ))⁻¹ :=
    Real.rpow_neg (le_of_lt hlog) _
  unfold Mfun
  rw [hcut, hLinv]
  field_simp

lemma cc_Kb_eq {T : ℝ} (hT : 1 < T) :
    Kb T = ⌊2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2⌋₊ := by
  unfold Kb
  rw [cc_two_Mfun_two hT]

lemma cc_ratio_le_eight {T : ℝ} (hT : 1 < T) {t : ℝ} (ht : t ∈ Set.Icc T (2 * T)) {n : ℕ}
    (hn : n ≤ Kb T) : (n:ℝ) / Mfun T t ≤ 8 := by
  have htpos : 0 < t := by linarith [ht.1]
  have hMpos : 0 < Mfun T t := Mfun_pos hT htpos
  have hMT : 0 < Mfun T T := Mfun_pos hT (by linarith [ht.1])
  have hmono : Mfun T T ≤ Mfun T t := Mfun_mono (t₁ := T) (t₂ := t) hT (by linarith) ht.1
  have hM2 : (0:ℝ) < Mfun T (2 * T) := Mfun_pos hT (by linarith [ht.1])
  have hKb : (Kb T : ℝ) ≤ 2 * Mfun T (2 * T) := Nat.floor_le (by linarith)
  have hnK : (n:ℝ) ≤ Kb T := by exact_mod_cast hn
  have h4 : Mfun T (2 * T) = 4 * Mfun T T := cc_Mfun_four hT
  rw [div_le_iff₀ hMpos]
  nlinarith

lemma cc_deriv_ccG_bound {α T : ℝ} (hT : 1 < T) {t : ℝ} (ht : t ∈ Set.Icc T (2 * T))
    {n : ℕ} (hn : n ∈ Finset.Icc 1 (Kb T)) :
    t * ‖deriv (ccG α T n) t‖ ≤ ccAmp α T n := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  by_cases hb : 2 * (n:ℝ) ≤ cutN T
  · rw [ccG_of_band hb]
    simp [ccAmp, hb]
  · rw [ccG_of_not_band hb, ccAmp, if_neg hb]
    exact cc_deriv_ccF_bound hT ht hn1
      (cc_ratio_le_eight hT ht (Finset.mem_Icc.1 hn).2)


/-! ## 8. Regularity of `ccF`/`ccG` in `t`

`Lemma 4` in the form proved from `Lemma3` (`M1FreezeResidual.lean`) needs `Continuous (f n)` and
`Continuous (deriv (f n))`.  Below: `ccF α T · n` is a constant times `Φ̃ (K/t²)`, so everything
reduces to the regularity of that function for `K ≥ 0`.
-/

lemma continuous_deriv_Phi : Continuous (deriv Phi) :=
  contDiff_Phi.continuous_deriv (by simp)

/-- `Φ̃ x = 0` for `x ≥ 1`. -/
lemma PhiTilde_eq_zero_of_ge_one {x : ℝ} (h : 1 ≤ x) : PhiTilde x = 0 := by
  unfold PhiTilde
  have hinv : x⁻¹ ≤ 1 := by
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ x from le_trans zero_le_one h) with h0 | h0
    · simp [← h0]
    · rw [inv_le_one₀ h0]; linarith
  rw [Phi_eq_one' hinv]
  ring

/-- `Φ̃ x = 0` for `x ≤ 0`. -/
lemma PhiTilde_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : PhiTilde x = 0 := by
  unfold PhiTilde
  rw [Phi_eq_one' ?_]
  · ring
  rcases lt_or_eq_of_le h with h' | h'
  · have : x⁻¹ < 0 := by
      have := inv_pos_of_pos (show (0:ℝ) < -x by linarith)
      rw [inv_neg] at this; linarith
    linarith
  · simp [h']

/-- `Φ̃` is continuous away from `0`. -/
lemma continuousAt_PhiTilde_of_ne {x : ℝ} (hx : x ≠ 0) : ContinuousAt PhiTilde x := by
  unfold PhiTilde
  exact continuousAt_const.sub
    (contDiff_Phi.continuous.continuousAt.comp (continuousAt_inv₀ hx))

/-- `deriv Φ̃` is continuous away from `0`. -/
lemma continuousAt_deriv_PhiTilde {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (deriv PhiTilde) x := by
  have hcont : ContinuousAt (fun y : ℝ => deriv Phi y⁻¹ / y ^ 2) x := by
    have h1 : ContinuousAt (fun y : ℝ => deriv Phi y⁻¹) x :=
      continuous_deriv_Phi.continuousAt.comp (continuousAt_inv₀ hx)
    exact h1.div (by fun_prop) (pow_ne_zero 2 hx)
  refine hcont.congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hx)] with y hy
  exact (cc_deriv_PhiTilde_val hy).symm

/-- `t ↦ Φ̃ (K / t²)` is continuous for `K ≥ 0`. -/
theorem continuous_PhiTilde_div_sq {K : ℝ} (hK : 0 ≤ K) :
    Continuous fun t : ℝ => PhiTilde (K / t ^ 2) := by
  rcases eq_or_lt_of_le hK with h | h
  · have : (fun t : ℝ => PhiTilde (K / t ^ 2)) = fun _ => PhiTilde 0 := by
      funext t; rw [← h]; simp
    rw [this]; exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    rcases eq_or_ne t₀ 0 with rfl | ht₀
    · -- at `0` the function is eventually `0`, and its value there is `0`
      have hev : (fun t : ℝ => PhiTilde (K / t ^ 2)) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
        have hsmall : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t ^ 2 < K :=
          (by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2) 0).eventually
            (isOpen_Iio.mem_nhds (by simpa using h))
        filter_upwards [hsmall] with t ht
        rcases eq_or_ne t 0 with rfl | htne
        · rw [show K / (0:ℝ) ^ 2 = 0 by simp]
          exact PhiTilde_eq_zero_of_nonpos (le_refl (0:ℝ))
        · have h2 : 0 < t ^ 2 := by positivity
          have hge : 1 ≤ K / t ^ 2 := by
            rw [le_div_iff₀ h2]; linarith
          exact PhiTilde_eq_zero_of_ge_one hge
      have h0 : K / (0:ℝ) ^ 2 = 0 := by simp
      simpa [h0] using continuousAt_const.congr hev.symm
    · have hval : K / t₀ ^ 2 ≠ 0 :=
        div_ne_zero (ne_of_gt h) (by positivity)
      have hinner : ContinuousAt (fun t : ℝ => K / t ^ 2) t₀ :=
        continuousAt_const.div (by fun_prop) (pow_ne_zero 2 ht₀)
      exact ContinuousAt.comp (g := PhiTilde) (f := fun t : ℝ => K / t ^ 2) (x := t₀)
        (continuousAt_PhiTilde_of_ne hval) hinner

/-- The value of `d/dt Φ̃ (K/t²)`. -/
lemma deriv_PhiTilde_div_sq {K : ℝ} {t : ℝ} (hK : K ≠ 0) (ht : t ≠ 0) :
    deriv (fun u : ℝ => PhiTilde (K / u ^ 2)) t
      = deriv PhiTilde (K / t ^ 2) * (-(2 * K) / t ^ 3) := by
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hg : HasDerivAt (fun u : ℝ => K / u ^ 2) (-(2 * K) / t ^ 3) t := by
    have h := (hasDerivAt_const (x := t) (c := K)).div h2 (pow_ne_zero 2 ht)
    have heq : (0 * t ^ 2 - K * (2 * t)) / (t ^ 2) ^ 2 = -(2 * K) / t ^ 3 := by
      field_simp
      ring
    rw [heq] at h
    exact h
  have hval : K / t ^ 2 ≠ 0 := div_ne_zero hK (pow_ne_zero 2 ht)
  have hcomp := HasDerivAt.comp t (D4.cc_hasDerivAt_PhiTilde hval) hg
  have hd : deriv (fun u : ℝ => PhiTilde (K / u ^ 2)) t
      = deriv Phi (K / t ^ 2)⁻¹ / (K / t ^ 2) ^ 2 * (-(2 * K) / t ^ 3) := hcomp.deriv
  rw [hd, D4.cc_deriv_PhiTilde_val hval]

/-- `t ↦ d/dt Φ̃ (K/t²)` is continuous for `K ≥ 0`. -/
theorem continuous_deriv_PhiTilde_div_sq {K : ℝ} (hK : 0 ≤ K) :
    Continuous fun t : ℝ => deriv (fun u : ℝ => PhiTilde (K / u ^ 2)) t := by
  rcases eq_or_lt_of_le hK with h | h
  · have hconst : (fun u : ℝ => PhiTilde (K / u ^ 2)) = fun _ => PhiTilde 0 := by
      funext u; rw [← h]; simp
    have : (fun t : ℝ => deriv (fun u : ℝ => PhiTilde (K / u ^ 2)) t) = fun _ => 0 := by
      funext t; rw [hconst]; simp
    rw [this]; exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    rcases eq_or_ne t₀ 0 with rfl | ht₀
    · -- near `0` the function is constant, so `deriv` is eventually `0`
      have hsmall : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t ^ 2 < K :=
        (by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2) 0).eventually
          (isOpen_Iio.mem_nhds (by simpa using h))
      have hev : ∀ᶠ t : ℝ in 𝓝 0, PhiTilde (K / t ^ 2) = 0 := by
        filter_upwards [hsmall] with t ht
        rcases eq_or_ne t 0 with rfl | htne
        · rw [show K / (0:ℝ) ^ 2 = 0 by simp]
          exact PhiTilde_eq_zero_of_nonpos (le_refl (0:ℝ))
        · have h2 : 0 < t ^ 2 := by positivity
          exact PhiTilde_eq_zero_of_ge_one (by rw [le_div_iff₀ h2]; linarith)
      obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_nhds_iff.mp hev
      have hder0 : (fun t : ℝ => deriv (fun u : ℝ => PhiTilde (K / u ^ 2)) t)
          =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
        filter_upwards [hUopen.mem_nhds h0U] with t ht
        have hloc : (fun u : ℝ => PhiTilde (K / u ^ 2)) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
          Filter.eventually_of_mem (hUopen.mem_nhds ht) (fun s hs => hUsub hs)
        rw [EventuallyEq.deriv_eq hloc]
        simp
      exact continuousAt_const.congr hder0.symm
    · have hval : K / t₀ ^ 2 ≠ 0 := div_ne_zero (ne_of_gt h) (by positivity)
      have hinner : ContinuousAt (fun t : ℝ => K / t ^ 2) t₀ :=
        continuousAt_const.div (by fun_prop) (pow_ne_zero 2 ht₀)
      have h1 : ContinuousAt (fun t : ℝ => deriv PhiTilde (K / t ^ 2)) t₀ :=
        ContinuousAt.comp (g := deriv PhiTilde) (f := fun t : ℝ => K / t ^ 2) (x := t₀)
          (continuousAt_deriv_PhiTilde hval) hinner
      have h3 : ContinuousAt (fun t : ℝ => t ^ 3) t₀ := by fun_prop
      have h2c : ContinuousAt (fun t : ℝ => -(2 * K) / t ^ 3) t₀ :=
        continuousAt_const.div h3 (pow_ne_zero 3 ht₀)
      have : (fun t : ℝ => deriv (fun u : ℝ => PhiTilde (K / u ^ 2)) t)
          =ᶠ[𝓝 t₀] (fun t : ℝ => deriv PhiTilde (K / t ^ 2) * (-(2 * K) / t ^ 3)) :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds (by simpa using ht₀))
          (fun t ht => deriv_PhiTilde_div_sq (ne_of_gt h) ht)
      exact (h1.mul h2c).congr this.symm

/-- `HasDerivAt` form of `deriv_PhiTilde_div_sq`. -/
lemma hasDerivAt_PhiTilde_div_sq {K t : ℝ} (hK : K ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ => PhiTilde (K / u ^ 2))
      (deriv PhiTilde (K / t ^ 2) * (-(2 * K) / t ^ 3)) t := by
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hg : HasDerivAt (fun u : ℝ => K / u ^ 2) (-(2 * K) / t ^ 3) t := by
    have h := (hasDerivAt_const (x := t) (c := K)).div h2 (pow_ne_zero 2 ht)
    have heq : (0 * t ^ 2 - K * (2 * t)) / (t ^ 2) ^ 2 = -(2 * K) / t ^ 3 := by
      field_simp; ring
    rw [heq] at h
    exact h
  have hval : K / t ^ 2 ≠ 0 := div_ne_zero hK (pow_ne_zero 2 ht)
  have hcomp := HasDerivAt.comp t (D4.cc_hasDerivAt_PhiTilde hval) hg
  have hd : deriv PhiTilde (K / t ^ 2)
      = deriv Phi (K / t ^ 2)⁻¹ / (K / t ^ 2) ^ 2 := D4.cc_deriv_PhiTilde_val hval
  rw [hd]
  exact hcomp

/-- `Φ̃ (K/t²)` is differentiable everywhere for `K ≥ 0`. -/
lemma differentiableAt_PhiTilde_div_sq {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ => PhiTilde (K / u ^ 2)) t := by
  rcases eq_or_lt_of_le hK with h | h
  · have hconst : (fun u : ℝ => PhiTilde (K / u ^ 2)) = fun _ => PhiTilde 0 := by
      funext u; rw [← h]; simp
    rw [hconst]; exact differentiableAt_const _
  · rcases eq_or_ne t 0 with rfl | ht
    · -- locally constant near `0`
      have hsmall : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t ^ 2 < K :=
        (by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2) 0).eventually
          (isOpen_Iio.mem_nhds (by simpa using h))
      have hev : (fun u : ℝ => PhiTilde (K / u ^ 2)) =ᶠ[𝓝 (0:ℝ)] fun _ => PhiTilde 0 := by
        filter_upwards [hsmall] with t ht
        rcases eq_or_ne t 0 with rfl | htne
        · rw [show K / (0:ℝ) ^ 2 = 0 by simp]
        · have h2 : 0 < t ^ 2 := by positivity
          rw [PhiTilde_eq_zero_of_ge_one (by rw [le_div_iff₀ h2]; linarith)]
          exact (PhiTilde_eq_zero_of_nonpos (le_refl (0:ℝ))).symm
      exact (hasDerivAt_const (x := (0:ℝ)) (c := PhiTilde 0)).congr_of_eventuallyEq hev |>.differentiableAt
    · exact (hasDerivAt_PhiTilde_div_sq (ne_of_gt h) ht).differentiableAt

/-- Lifting a real derivative to `ℂ`. -/
lemma hasDerivAt_ofReal_comp {G : ℝ → ℝ} {t : ℝ} (hG : DifferentiableAt ℝ G t) :
    HasDerivAt (fun u : ℝ => ((G u : ℝ) : ℂ)) ((deriv G t : ℝ) : ℂ) t := by
  have h := HasDerivAt.scomp (x := t) (g₁ := fun x : ℝ => ((x : ℝ) : ℂ))
    Complex.ofRealCLM.hasDerivAt hG.hasDerivAt
  simpa using h

/-- `n / Mfun T t` is `K / t²`. -/
lemma Mfun_div_eq {T : ℝ} (n : ℕ) :
    (fun t : ℝ => (n:ℝ) / Mfun T t)
      = fun t : ℝ => ((n:ℝ) * cutN T * (2 * Real.pi) ^ 2) / t ^ 2 := by
  funext t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Mfun]
  · rw [Mfun]
    field_simp

lemma cutN_pos_of_one_lt {T : ℝ} (hT : 1 < T) : 0 < cutN T := by
  rw [cutN, delta]
  exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos hT) _) (by linarith)

/-- `K = n·δ_T T·(2π)²`. -/
noncomputable def ccK (T : ℝ) (n : ℕ) : ℝ := (n : ℝ) * cutN T * (2 * Real.pi) ^ 2

lemma ccK_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ ccK T n := by
  have := cutN_pos_of_one_lt hT
  rw [ccK]; positivity

/-- `ccF` at a point, in the form the regularity lemmas below use. -/
lemma ccF_eq (α T : ℝ) (n : ℕ) (t : ℝ) :
    ccF α T t n = ((starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ))) *
      (((PhiTilde (ccK T n / t ^ 2) : ℝ) : ℂ) - ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)) := by
  simp only [ccF, ccK]
  rw [show (n : ℝ) / Mfun T t = ((n : ℝ) * cutN T * (2 * Real.pi) ^ 2) / t ^ 2 from
    congrFun (Mfun_div_eq (T := T) n) t]

lemma continuous_ccF (α T : ℝ) (hT : 1 < T) (n : ℕ) : Continuous fun t : ℝ => ccF α T t n := by
  simp only [ccF_eq]
  exact continuous_const.mul
    (((Complex.continuous_ofReal.comp (continuous_PhiTilde_div_sq (ccK_nonneg hT n))).sub
      continuous_const))

lemma continuous_deriv_ccF (α T : ℝ) (hT : 1 < T) (n : ℕ) :
    Continuous fun t : ℝ => deriv (fun u : ℝ => ccF α T u n) t := by
  have hbody : (fun t : ℝ => deriv (fun u : ℝ => ccF α T u n) t) = fun t : ℝ =>
      ((starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ))) *
        ((deriv (fun u : ℝ => PhiTilde (ccK T n / u ^ 2)) t : ℝ) : ℂ) := by
    funext t
    have hH : HasDerivAt (fun u : ℝ =>
        ((starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ))) *
          (((PhiTilde (ccK T n / u ^ 2) : ℝ) : ℂ) - ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ)))
        (((starRingEnd ℂ) (cCoef α n) * (((n : ℝ) : ℂ) ^ (-(1 / 2) : ℂ))) *
          ((deriv (fun u : ℝ => PhiTilde (ccK T n / u ^ 2)) t : ℝ) : ℂ)) t := by
      have hl : HasDerivAt (fun u : ℝ =>
          ((PhiTilde (ccK T n / u ^ 2) : ℝ) : ℂ) - ((PhiTilde ((n : ℝ) / cutN T) : ℝ) : ℂ))
          ((deriv (fun u : ℝ => PhiTilde (ccK T n / u ^ 2)) t : ℝ) : ℂ) t :=
        (hasDerivAt_ofReal_comp
          (differentiableAt_PhiTilde_div_sq (ccK_nonneg hT n) t)).sub_const _
      exact hl.const_mul _
    have := hH.deriv
    simpa only [ccF_eq] using this
  simp only [hbody]
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_deriv_PhiTilde_div_sq (ccK_nonneg hT n)))

lemma differentiableAt_ccF (α T : ℝ) (hT : 1 < T) (n : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ => ccF α T u n) t := by
  simp only [ccF_eq]
  exact (differentiableAt_const _).mul
    (((hasDerivAt_ofReal_comp
      (differentiableAt_PhiTilde_div_sq (ccK_nonneg hT n) t)).differentiableAt).sub
      (differentiableAt_const _))

lemma continuous_ccG (α T : ℝ) (hT : 1 < T) (n : ℕ) : Continuous (ccG α T n) := by
  rw [ccG]; split_ifs
  · exact continuous_const
  · exact continuous_ccF α T hT n

lemma continuous_deriv_ccG (α T : ℝ) (hT : 1 < T) (n : ℕ) :
    Continuous fun t : ℝ => deriv (ccG α T n) t := by
  rw [ccG]; split_ifs
  · simp only [deriv_const]; exact continuous_const
  · exact continuous_deriv_ccF α T hT n

lemma differentiableAt_ccG (α T : ℝ) (hT : 1 < T) (n : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (ccG α T n) t := by
  rw [ccG]; split_ifs
  · exact differentiableAt_const _
  · exact differentiableAt_ccF α T hT n t

/-- **Lemma 4 applied to `B′ − B″`**: the `L²` bound in terms of the band sum. -/
theorem cc_lemma4_apply {α T : ℝ} (hT : 1 < T) (hN : cutN T ≤ Mfun T T)
    (hK : ⌊cutN T⌋₊ ≤ Kb T) (h4 : Lemma4) :
    (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
      ≤ Classical.choose h4 * (T + (Kb T : ℝ)) * ∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2 := by
  obtain ⟨hKpos, hK4⟩ := Classical.choose_spec h4
  have hbound := hK4 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    T (by linarith) (Kb T) (ccAmp α T)
    (fun n _ => ccAmp_nonneg α T n) (fun n u => ccG α T n u)
    (fun n _ => continuous_ccG α T hT n)
    (fun n _ => continuous_deriv_ccG α T hT n)
    (fun n _ t _ => differentiableAt_ccG α T hT n t)
    (fun n hn t ht' => cc_norm_ccG_le hT ⟨by simpa using ht'.1, ht'.2⟩ hN (Finset.mem_Icc.1 hn).1)
    (fun n hn t ht' => cc_deriv_ccG_bound hT ⟨by simpa using ht'.1, ht'.2⟩ hn)
  have hcongr : (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
      = ∫ t in 1 * T..2 * T, ‖∑ n ∈ Finset.Icc 1 (Kb T),
          ccG α T n t * (((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
    rw [one_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : T ≤ 2 * T)] at ht
    have hKb : ⌊cutN T⌋₊ ≤ Kb T := hK
    have hc := cc_conj_diff (α := α) hT ht hKb
    have hsum : ∑ n ∈ Finset.Icc 1 (Kb T), ccG α T n t * (((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I))
        = ∑ n ∈ Finset.Icc 1 (Kb T), ccF α T t n * (((n : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [ccG_apply hT ht hN (Finset.mem_Icc.1 hn).1]
    rw [hsum, ← hc, Complex.norm_conj]
  rw [hcongr]
  exact hbound

/-! ## 7. The band sum as a difference of two Lemma-8 sums -/

lemma cc_amp_sq_eq (α T : ℝ) {n : ℕ} (hn1 : 1 ≤ n) :
    (ccAmp α T n) ^ 2
      = if 2 * (n:ℝ) ≤ cutN T then 0
        else (64 * ccCPhi) ^ 2 * (‖cCoef α n‖ ^ 2 / (n:ℝ)) := by
  by_cases hb : 2 * (n:ℝ) ≤ cutN T
  · simp [ccAmp, hb]
  · simp only [ccAmp, if_neg hb]
    have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
    have hsq : ((n:ℝ) ^ (-(1/2) : ℝ)) ^ 2 = ((n:ℝ))⁻¹ := cc_rpow_neg_half_sq n hn1
    rw [mul_pow, mul_pow, hsq, div_eq_mul_inv]
    ring

/-- **The telescoping**: the band sum is `lem8Sum α (Kb T) − lem8Sum α (N/2)`. -/
lemma cc_band_sum_eq {α T : ℝ} (hT : 1 < T) (hK : ⌊cutN T / 2⌋₊ ≤ Kb T) :
    ∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2
      = (64 * ccCPhi) ^ 2 * (lem8Sum α (Kb T) - lem8Sum α (⌊cutN T / 2⌋₊)) := by
  set M := ⌊cutN T / 2⌋₊ with hM
  set s := Finset.Icc 1 (Kb T) with hs
  set t := Finset.Icc 1 M with ht
  set G : ℕ → ℝ := fun n => (64 * ccCPhi) ^ 2 * (‖cCoef α n‖ ^ 2 / (n:ℝ)) with hG
  have hMnonneg : (0:ℝ) ≤ cutN T / 2 := by
    have := cutN_pos hT
    linarith
  have hiff : ∀ n : ℕ, (n ≤ M ↔ 2 * (n:ℝ) ≤ cutN T) := by
    intro n
    rw [hM, Nat.le_floor_iff hMnonneg]
    constructor <;> intro h <;> linarith
  have htsub : t ⊆ s := by
    intro n hn
    rw [hs, ht, Finset.mem_Icc] at *
    exact ⟨hn.1, le_trans hn.2 hK⟩
  have hstep1 : ∑ n ∈ s, (if n ≤ M then 0 else G n) = ∑ n ∈ s \ t, G n := by
    have h1 : ∑ n ∈ s.filter (fun n => ¬ (n ≤ M)), G n
        = ∑ n ∈ s, (if ¬ (n ≤ M) then G n else 0) :=
      Finset.sum_filter (p := fun n => ¬ (n ≤ M)) (f := G)
    have h1b : ∑ n ∈ s, (if n ≤ M then 0 else G n)
        = ∑ n ∈ s, (if ¬ (n ≤ M) then G n else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n ≤ M <;> simp [h]
    have h2 : s.filter (fun n => ¬ (n ≤ M)) = s \ t := by
      rw [ht, Finset.sdiff_eq_filter]
      refine Finset.filter_congr ?_
      intro n hn
      rw [hs, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      tauto
    rw [h1b, ← h1, h2]
  have hsum : ∑ n ∈ s, (ccAmp α T n) ^ 2 = ∑ n ∈ s, (if n ≤ M then 0 else G n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cc_amp_sq_eq α T (Finset.mem_Icc.1 hn).1]
    have hh := hiff n
    by_cases h : n ≤ M
    · simp [h, hh.mp h]
    · simp only [if_neg h, if_neg (fun hc => h (hh.mpr hc))]
      rw [hG]
  rw [hsum, hstep1]
  have hsums : ∑ n ∈ s, G n = (64 * ccCPhi) ^ 2 * lem8Sum α (Kb T) := by
    rw [hs, hG, lem8Sum, Finset.mul_sum]
    simp only [Nat.floor_natCast]
  have hsumt : ∑ n ∈ t, G n = (64 * ccCPhi) ^ 2 * lem8Sum α M := by
    rw [ht, hG, lem8Sum, Finset.mul_sum]
    simp only [Nat.floor_natCast]
  have hsd := Finset.sum_sdiff htsub (f := G)
  rw [hsums, hsumt] at hsd
  rw [hM]
  linarith


/-! ## 8. The ε-argument -/

lemma cc_log_delta {T : ℝ} (hT : 1 < T) :
    Real.log (delta T) = -(1/4) * Real.log (Real.log T) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  unfold delta
  rw [Real.log_rpow hL]

lemma cc_log_cutN {T : ℝ} (hT : 1 < T) :
    Real.log (cutN T) = Real.log T - (1/4) * Real.log (Real.log T) := by
  have hTpos : (0:ℝ) < T := by linarith
  rw [cutN, Real.log_mul (ne_of_gt (delta_pos hT)) (ne_of_gt hTpos), cc_log_delta hT]
  try ring

/-- The `L²` bound in the shape `A · L^{5/4} log L`. -/
lemma cc_key_bound {α T K C : ℝ} (hKpos : 0 < K) (hCpos : 0 < C)
    (hCU : ∀ U : ℝ, 1 ≤ U → |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U))
    (hint : (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
      ≤ K * (T + (Kb T : ℝ)) * ∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2)
    (hT : 1 < T) (hK2 : ⌊cutN T / 2⌋₊ ≤ Kb T)
    (hU1 : 1 ≤ (Kb T : ℝ)) (hU2 : 1 ≤ (⌊cutN T / 2⌋₊ : ℝ)) (hN4 : 4 ≤ cutN T)
    (hL2 : 2 ≤ Real.log T) (hm1 : 1 ≤ Real.log (Real.log T))
    (hmL : Real.log (Real.log T) ≤ Real.log T) :
    (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
      ≤ (2 * K * (64 * ccCPhi) ^ 2 * (15 + 5 * C)) * (Real.log T) ^ (5/4 : ℝ)
        * Real.log (Real.log T) := by
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < Real.log T := by linarith
  have hm0 : 0 ≤ Real.log (Real.log T) := by linarith
  have hCb2 : (0:ℝ) ≤ (64 * ccCPhi) ^ 2 := by positivity
  have hpi2 : (2:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hL14 : (1:ℝ) ≤ (Real.log T) ^ (1/4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  -- the two Lemma-8 bounds
  have e1 : lem8Sum α (Kb T) ≤ (Real.log (Kb T))^2 + C * (1 + Real.log (Kb T)) := by
    have := (abs_le.1 (hCU (Kb T) hU1)).2
    linarith
  have e2 : (Real.log (⌊cutN T / 2⌋₊ : ℝ))^2 - C * (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ))
      ≤ lem8Sum α (⌊cutN T / 2⌋₊) := by
    have := (abs_le.1 (hCU (⌊cutN T / 2⌋₊) hU2)).1
    linarith
  -- log bounds
  have hU1le : (Kb T : ℝ) ≤ 2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2 := by
    have h0 : (0:ℝ) ≤ 2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2 := by positivity
    have h1 : ((Kb T : ℕ) : ℝ) = ((⌊2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2⌋₊ : ℕ) : ℝ) := by
      rw [cc_Kb_eq hT]
    rw [h1]
    exact Nat.floor_le h0
  have hlogU1 : Real.log (Kb T) ≤ Real.log T + (1/4) * Real.log (Real.log T) := by
    have h1 : Real.log (Kb T) ≤ Real.log (2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2) :=
      Real.log_le_log (by linarith) hU1le
    have h2 : Real.log (2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2)
        = Real.log 2 + Real.log T + (1/4) * Real.log (Real.log T) - Real.log (Real.pi ^ 2) := by
      have hT0 : T ≠ 0 := ne_of_gt hTpos
      have hL4pos : (0:ℝ) < (Real.log T) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos (1/4)
      have hpi2pos : (0:ℝ) < Real.pi ^ 2 := by positivity
      rw [Real.log_div (by positivity) (ne_of_gt hpi2pos),
        Real.log_mul (by positivity) (ne_of_gt hL4pos),
        Real.log_mul (by norm_num) hT0,
        Real.log_rpow hLpos]
      try ring
    have h3 : Real.log 2 ≤ Real.log (Real.pi ^ 2) := by
      apply Real.log_le_log (by norm_num)
      linarith
    linarith
  have hU2ge : cutN T / 4 ≤ (⌊cutN T / 2⌋₊ : ℝ) := by
    have h1 : cutN T / 2 < (⌊cutN T / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hlogU2ge : Real.log T - (1/4) * Real.log (Real.log T) - Real.log 4 ≤ Real.log (⌊cutN T / 2⌋₊ : ℝ) := by
    have h1 : Real.log (cutN T / 4) ≤ Real.log (⌊cutN T / 2⌋₊ : ℝ) :=
      Real.log_le_log (by positivity) hU2ge
    have h2 : Real.log (cutN T / 4) = Real.log T - (1/4) * Real.log (Real.log T) - Real.log 4 := by
      rw [Real.log_div (ne_of_gt (cutN_pos hT)) (by norm_num), cc_log_cutN hT]
    linarith
  have hU2leT : (⌊cutN T / 2⌋₊ : ℝ) ≤ T := by
    have h1 : (⌊cutN T / 2⌋₊ : ℝ) ≤ cutN T / 2 := by
      have := Nat.floor_le (show (0:ℝ) ≤ cutN T / 2 by positivity)
      linarith
    have h2 : cutN T ≤ T := by
      have h3 : cutN T = T * (Real.log T) ^ (-(1/4) : ℝ) := by rw [cutN, delta, mul_comm]
      rw [h3]
      have h4 : (Real.log T) ^ (-(1/4) : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt hLpos)]
        exact inv_le_one_of_one_le₀ hL14
      nlinarith
    linarith
  have hlogU2le : Real.log (⌊cutN T / 2⌋₊ : ℝ) ≤ Real.log T :=
    Real.log_le_log (by linarith) hU2leT
  have hlogU1nn : 0 ≤ Real.log (Kb T) := Real.log_nonneg hU1
  have hlogU2nn : 0 ≤ Real.log (⌊cutN T / 2⌋₊ : ℝ) := Real.log_nonneg hU2
  have hU21 : (⌊cutN T / 2⌋₊ : ℝ) ≤ (Kb T : ℝ) := by
    have : ⌊cutN T / 2⌋₊ ≤ Kb T := hK2
    exact_mod_cast this
  have hlogU21 : Real.log (⌊cutN T / 2⌋₊ : ℝ) ≤ Real.log (Kb T) :=
    Real.log_le_log (by linarith) hU21
  have hlog41 : Real.log 4 ≤ 4 := by
    have := Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)
    linarith
  -- the difference of squares
  have hsq : (Real.log (Kb T))^2 - (Real.log (⌊cutN T / 2⌋₊ : ℝ))^2
      = (Real.log (Kb T) - Real.log (⌊cutN T / 2⌋₊ : ℝ))
        * (Real.log (Kb T) + Real.log (⌊cutN T / 2⌋₊ : ℝ)) := by ring
  have hb1 : Real.log (Kb T) - Real.log (⌊cutN T / 2⌋₊ : ℝ) ≤ Real.log (Real.log T) + 4 := by
    linarith
  have hb2 : Real.log (Kb T) + Real.log (⌊cutN T / 2⌋₊ : ℝ) ≤ 3 * Real.log T := by
    linarith
  have hb3 : (0:ℝ) ≤ Real.log (Kb T) - Real.log (⌊cutN T / 2⌋₊ : ℝ) := by linarith
  have hb4 : (0:ℝ) ≤ Real.log (Kb T) + Real.log (⌊cutN T / 2⌋₊ : ℝ) := by linarith
  have hprod : (Real.log (Kb T))^2 - (Real.log (⌊cutN T / 2⌋₊ : ℝ))^2
      ≤ (Real.log (Real.log T) + 4) * (3 * Real.log T) := by
    rw [hsq]
    exact mul_le_mul hb1 hb2 hb4 (by linarith)
  have hadd : C * (1 + Real.log (Kb T)) + C * (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ))
      ≤ 5 * C * Real.log T := by
    have h3 : 1 + Real.log (Kb T) + (1 + Real.log (⌊cutN T / 2⌋₊ : ℝ)) ≤ 5 * Real.log T := by
      linarith
    nlinarith
  -- the band sum
  have hS : ∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2
      ≤ (64 * ccCPhi) ^ 2 * (15 * Real.log T * Real.log (Real.log T) + 5 * C * Real.log T) := by
    rw [cc_band_sum_eq hT hK2]
    have hinner : lem8Sum α (Kb T) - lem8Sum α (⌊cutN T / 2⌋₊)
        ≤ ((Real.log (Real.log T) + 4) * (3 * Real.log T)) + 5 * C * Real.log T := by
      linarith
    have hstep := mul_le_mul_of_nonneg_left hinner hCb2
    refine le_trans hstep ?_
    apply mul_le_mul_of_nonneg_left _ hCb2
    nlinarith [hm0, hm1, hmL]
  -- the ratio `Kb T / T`
  have hU1T : (Kb T : ℝ) / T ≤ 2 * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2 := by
    have h2 : (2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2) / T
        = 2 * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2 := by
      field_simp
    calc (Kb T : ℝ) / T ≤ (2 * T * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2) / T :=
          div_le_div_of_nonneg_right hU1le (le_of_lt hTpos)
      _ = 2 * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2 := h2
  have hratio : 1 + (Kb T : ℝ) / T ≤ 2 * (Real.log T) ^ (1/4 : ℝ) := by
    have h1 : 2 * (Real.log T) ^ (1/4 : ℝ) / Real.pi ^ 2 ≤ (Real.log T) ^ (1/4 : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < Real.pi ^ 2)]
      nlinarith
    linarith
  -- assemble
  have hstep1 : (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
      ≤ K * (1 + (Kb T : ℝ) / T) * (∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2) := by
    have h1 : (1 / T) * (∫ t in T..(2 * T), ‖DualPol α T t - DualPolShort α T t‖ ^ 2)
        ≤ (1 / T) * (K * (T + (Kb T : ℝ))
          * (∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left hint (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    field_simp
    try ring
  have hstep2 : K * (1 + (Kb T : ℝ) / T) * (∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2)
      ≤ K * (2 * (Real.log T) ^ (1/4 : ℝ))
        * ((64 * ccCPhi) ^ 2 * (15 * Real.log T * Real.log (Real.log T) + 5 * C * Real.log T)) := by
    have hSnn : (0:ℝ) ≤ ∑ n ∈ Finset.Icc 1 (Kb T), (ccAmp α T n) ^ 2 :=
      Finset.sum_nonneg fun n _ => by positivity
    have h1 : K * (1 + (Kb T : ℝ) / T) ≤ K * (2 * (Real.log T) ^ (1/4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left hratio (le_of_lt hKpos)
    exact mul_le_mul h1 hS hSnn (by positivity)
  refine le_trans hstep1 (le_trans hstep2 ?_)
  -- final algebra
  have hrpow : (Real.log T) ^ (1/4 : ℝ) * Real.log T = (Real.log T) ^ (5/4 : ℝ) := by
    rw [show (5/4 : ℝ) = 1/4 + 1 from by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  have hCm : (15 * Real.log T * Real.log (Real.log T) + 5 * C * Real.log T)
      ≤ (15 + 5 * C) * Real.log T * Real.log (Real.log T) := by
    have h5CL : (0:ℝ) ≤ 5 * C * Real.log T := by positivity
    have hm1' : (0:ℝ) ≤ Real.log (Real.log T) - 1 := by linarith
    have hprod := mul_nonneg h5CL hm1'
    nlinarith [hprod]
  have key : K * (2 * (Real.log T) ^ (1/4 : ℝ))
      * ((64 * ccCPhi) ^ 2 * (15 * Real.log T * Real.log (Real.log T) + 5 * C * Real.log T))
      ≤ (2 * K * (64 * ccCPhi) ^ 2 * (15 + 5 * C)) * (Real.log T) ^ (5/4 : ℝ)
        * Real.log (Real.log T) := by
    have h1 : K * (2 * (Real.log T) ^ (1/4 : ℝ))
        * ((64 * ccCPhi) ^ 2 * (15 * Real.log T * Real.log (Real.log T) + 5 * C * Real.log T))
        ≤ K * (2 * (Real.log T) ^ (1/4 : ℝ))
          * ((64 * ccCPhi) ^ 2 * ((15 + 5 * C) * Real.log T * Real.log (Real.log T))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hCm hCb2
    refine le_trans h1 (le_of_eq ?_)
    rw [← hrpow]
    ring
  exact key


/-- `Mfun T T` in terms of `cutN T` and `delta T`. -/
lemma cc_Mfun_T_eq {T : ℝ} (hT : 1 < T) :
    Mfun T T = cutN T / (4 * Real.pi ^ 2 * (delta T) ^ 2) := by
  have hc : cutN T ≠ 0 := ne_of_gt (cutN_pos hT)
  have hd : cutN T = delta T * T := rfl
  have hT0 : T ≠ 0 := ne_of_gt (by linarith)
  have hd0 : delta T ≠ 0 := ne_of_gt (delta_pos hT)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Mfun
  rw [hd]
  field_simp
  ring

/-- The "large `T`" effects, in one place. -/
lemma cc_exists_large : ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
    1 < T ∧ 2 ≤ Real.log T ∧ 1 ≤ Real.log (Real.log T) ∧ Real.log (Real.log T) ≤ Real.log T ∧
    ⌊cutN T / 2⌋₊ ≤ Kb T ∧ 1 ≤ (Kb T : ℝ) ∧ 1 ≤ ((⌊cutN T / 2⌋₊ : ℕ) : ℝ) ∧ 4 ≤ cutN T ∧
    cutN T ≤ Mfun T T ∧ ⌊cutN T⌋₊ ≤ Kb T := by
  refine ⟨Real.exp (16 * Real.pi ^ 4 + (Real.pi ^ 2 / 2) ^ 2 + 16) + 16, fun T hT => ?_⟩
  set L₀ : ℝ := 16 * Real.pi ^ 4 + (Real.pi ^ 2 / 2) ^ 2 + 16 with hL₀def
  have hexp : Real.exp L₀ ≤ T := by
    have := Real.exp_pos L₀
    linarith
  have hTge16 : (16:ℝ) ≤ T := by
    have := Real.exp_pos L₀
    linarith
  have hT1 : 1 < T := by linarith
  have hTpos : (0:ℝ) < T := by linarith
  have hL : L₀ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hexp
  have hpi2 : (0:ℝ) < Real.pi ^ 2 := by positivity
  have hpi2le : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  have hpi2ge : (9:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi4ge : (81:ℝ) ≤ Real.pi ^ 4 := by
    rw [show (Real.pi : ℝ) ^ 4 = (Real.pi ^ 2) ^ 2 from by ring]
    nlinarith [hpi2ge]
  set L := Real.log T with hLdef
  have hLge2 : (2:ℝ) ≤ L := by nlinarith [hL, hpi4ge]
  have hLpos : 0 < L := by linarith
  have hL16 : 16 * Real.pi ^ 4 ≤ L := by linarith [hL]
  have hLpi4 : Real.pi ^ 4 ≤ L := by linarith [hL, hpi4ge]
  have hLle : L ≤ T := Real.log_le_self (le_of_lt hTpos)
  have hL14 : (1:ℝ) ≤ L ^ (1/4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hLqpos : (0:ℝ) < L ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hTqpos : (0:ℝ) < T ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hTpos _
  have hcut : cutN T = T * L ^ (-(1/4) : ℝ) := by rw [cutN, delta, mul_comm]
  have hcutpos : (0:ℝ) < cutN T := cutN_pos hT1
  -- `L^{1/2} ≥ π²` and `≥ 4π²`
  have hLsemi : Real.pi ^ 2 ≤ L ^ (1/2 : ℝ) := by
    have h1 : ((Real.pi ^ 2) ^ 2 : ℝ) ^ (1/2 : ℝ) ≤ L ^ (1/2 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity)
      · rw [show ((Real.pi ^ 2) ^ 2 : ℝ) = Real.pi ^ 4 from by ring]; exact hLpi4
      · norm_num
    have h2 : ((Real.pi ^ 2) ^ 2 : ℝ) ^ (1/2 : ℝ) = Real.pi ^ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    exact h1
  have hsemi4 : (4:ℝ) * Real.pi ^ 2 ≤ L ^ (1/2 : ℝ) := by
    have h1 : ((16 * Real.pi ^ 4) : ℝ) ^ (1/2 : ℝ) ≤ L ^ (1/2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL16 (by norm_num)
    have h2 : ((16 * Real.pi ^ 4) : ℝ) ^ (1/2 : ℝ) = 4 * Real.pi ^ 2 := by
      rw [show (16 * Real.pi ^ 4 : ℝ) = (4 * Real.pi ^ 2) ^ 2 from by ring,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    exact h1
  have hLsq : L ^ (1/4 : ℝ) * L ^ (1/4 : ℝ) = L ^ (1/2 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  -- `1 ≤ Kb T`
  have hKb1 : (1:ℝ) ≤ (Kb T : ℝ) := by
    have h1 : ((Kb T : ℕ) : ℝ) = ((⌊2 * T * L ^ (1/4 : ℝ) / Real.pi ^ 2⌋₊ : ℕ) : ℝ) := by
      rw [cc_Kb_eq hT1]
    rw [h1]
    have h2 : ((1:ℕ) : ℝ) ≤ 2 * T * L ^ (1/4 : ℝ) / Real.pi ^ 2 := by
      have h3 : (1:ℝ) ≤ 2 * T * L ^ (1/4 : ℝ) / Real.pi ^ 2 := by
        rw [le_div_iff₀ hpi2]
        nlinarith [hTge16, hL14, hpi2le]
      push_cast
      linarith
    exact_mod_cast Nat.le_floor h2
  -- `4 ≤ cutN T`
  have hT34 : T * T ^ (-(1/4) : ℝ) = T ^ (3/4 : ℝ) := by
    rw [show (3/4 : ℝ) = 1 - 1/4 from by norm_num, Real.rpow_sub hTpos, Real.rpow_one,
      Real.rpow_neg (le_of_lt hTpos)]
    ring
  have hcut4 : 4 ≤ cutN T := by
    rw [hcut]
    have hLqle : L ^ (1/4 : ℝ) ≤ T ^ (1/4 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hLpos) hLle (by norm_num)
    have h2 : T ^ (-(1/4) : ℝ) ≤ L ^ (-(1/4) : ℝ) := by
      rw [Real.rpow_neg (le_of_lt hTpos), Real.rpow_neg (le_of_lt hLpos)]
      exact (inv_le_inv₀ hTqpos hLqpos).mpr hLqle
    have h6 : T * T ^ (-(1/4) : ℝ) ≤ T * L ^ (-(1/4) : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hTpos)
    have h3 : (8:ℝ) ≤ T ^ (3/4 : ℝ) := by
      have h4 : (16:ℝ) ^ (3/4 : ℝ) ≤ T ^ (3/4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hTge16 (by norm_num)
      have h5 : (16:ℝ) ^ (3/4 : ℝ) = 8 := by norm_num
      linarith [h4, h5.le, h5.ge]
    rw [← hT34] at h3
    linarith
  -- `cutN T ≤ Mfun T T`
  have hMem : cutN T ≤ Mfun T T := by
    rw [cc_Mfun_T_eq hT1]
    have hδ2 : (delta T) ^ 2 = L ^ (-(1/2) : ℝ) := by
      unfold delta
      rw [sq, ← Real.rpow_add hLpos]
      norm_num
    rw [hδ2]
    rw [Real.rpow_neg (le_of_lt hLpos)]
    have h4 : (0:ℝ) < L ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have h3 : 4 * Real.pi ^ 2 * (L ^ (1/2 : ℝ))⁻¹ ≤ 1 := by
      rw [inv_eq_one_div, mul_one_div, div_le_iff₀ h4]
      linarith
    have hpos : (0:ℝ) < 4 * Real.pi ^ 2 * (L ^ (1/2 : ℝ))⁻¹ := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith [h3, hcutpos]
  -- `cutN T ≤ 2T L^{1/4}/π²`
  have hNle3 : cutN T ≤ 2 * T * L ^ (1/4 : ℝ) / Real.pi ^ 2 := by
    rw [hcut, Real.rpow_neg (le_of_lt hLpos)]
    have hkey : (L ^ (1/4 : ℝ))⁻¹ ≤ 2 * L ^ (1/4 : ℝ) / Real.pi ^ 2 := by
      have h2 : (1:ℝ) ≤ 2 * L ^ (1/2 : ℝ) / Real.pi ^ 2 := by
        rw [le_div_iff₀ hpi2]
        nlinarith [hLsemi, hpi2le]
      have h3 : (1:ℝ) ≤ (2 * L ^ (1/4 : ℝ) / Real.pi ^ 2) * L ^ (1/4 : ℝ) := by
        rw [show (2 * L ^ (1/4 : ℝ) / Real.pi ^ 2) * L ^ (1/4 : ℝ)
          = 2 * L ^ (1/2 : ℝ) / Real.pi ^ 2 from by rw [← hLsq]; ring]
        exact h2
      calc (L ^ (1/4 : ℝ))⁻¹ = 1 * (L ^ (1/4 : ℝ))⁻¹ := (one_mul _).symm
        _ ≤ ((2 * L ^ (1/4 : ℝ) / Real.pi ^ 2) * L ^ (1/4 : ℝ)) * (L ^ (1/4 : ℝ))⁻¹ := by
            apply mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 * L ^ (1/4 : ℝ) / Real.pi ^ 2 := by
            field_simp
    calc T * (L ^ (1/4 : ℝ))⁻¹ ≤ T * (2 * L ^ (1/4 : ℝ) / Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_left hkey (le_of_lt hTpos)
      _ = 2 * T * L ^ (1/4 : ℝ) / Real.pi ^ 2 := by ring
  have hNle : ⌊cutN T⌋₊ ≤ Kb T := by
    rw [cc_Kb_eq hT1]
    exact Nat.floor_mono (by linarith)
  have hNle2' : ⌊cutN T / 2⌋₊ ≤ Kb T := by
    rw [cc_Kb_eq hT1]
    refine Nat.floor_mono ?_
    linarith
  have hU2ge1 : (1:ℝ) ≤ ((⌊cutN T / 2⌋₊ : ℕ) : ℝ) := by
    have h2 : ((1:ℕ) : ℝ) ≤ cutN T / 2 := by push_cast; linarith
    exact_mod_cast Nat.le_floor h2
  have hlogL1 : (1:ℝ) ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_three
    nlinarith [hpi4ge, hLpi4]
  exact ⟨hT1, hLge2, hlogL1, Real.log_le_self (le_of_lt hLpos), hNle2', hKb1, hU2ge1, hcut4,
    hMem, hNle⟩


/-- **Proposition 10, equation (13)**, from Lemma 4 and Lemma 8 with its explicit error. -/
theorem cutoffCompare_of_hs8 {α : ℝ} (h4 : Lemma4)
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    CutoffCompare α := by
  intro ε hε
  obtain ⟨C, hCpos, hCU⟩ := hs8
  obtain ⟨T₁, hT₁⟩ := cc_exists_large
  have hKpos : 0 < Classical.choose h4 := (Classical.choose_spec h4).1
  set A : ℝ := 2 * Classical.choose h4 * (64 * ccCPhi) ^ 2 * (15 + 5 * C) with hAdef
  have hApos : 0 < A := by
    have hphi : (0:ℝ) < 64 * ccCPhi := by linarith [ccCPhi_pos]
    have h1 : (0:ℝ) < (64 * ccCPhi) ^ 2 := by positivity
    have h2 : (0:ℝ) < 15 + 5 * C := by linarith
    rw [hAdef]
    exact mul_pos (mul_pos (mul_pos two_pos hKpos) h1) h2
  have hlittle : ∀ᶠ T : ℝ in atTop,
      Real.log (Real.log T) / (Real.log T) ^ (3/4 : ℝ) ≤ ε / A := by
    have h1 : Tendsto (fun L : ℝ => Real.log L / L ^ (3/4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).tendsto_div_nhds_zero
    have h2 : ∀ᶠ L : ℝ in atTop, Real.log L / L ^ (3/4 : ℝ) < ε / A :=
      (tendsto_order.1 h1).2 _ (by positivity)
    exact Real.tendsto_log_atTop.eventually (h2.mono fun x hx => le_of_lt hx)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.1 hlittle
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have hTbig : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hlit : Real.log (Real.log T) / (Real.log T) ^ (3/4 : ℝ) ≤ ε / A :=
    hT₂ T (le_trans (le_max_right _ _) hT)
  obtain ⟨hT1, hL2, hm1, hmL, hK2, hU1, hU2, hN4, hMem, hKfloor⟩ := hT₁ T hTbig
  have hint := cc_lemma4_apply (α := α) hT1 hMem hKfloor h4
  have hkey := cc_key_bound (α := α) (T := T) (K := Classical.choose h4) hKpos hCpos hCU
    hint hT1 hK2 hU1 hU2 hN4 hL2 hm1 hmL
  have hTpos : (0:ℝ) < T := by linarith
  have hLpos : 0 < Real.log T := by linarith
  have h34 : (0:ℝ) < (Real.log T) ^ (3/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hrw : (Real.log T) ^ (5/4 : ℝ) * Real.log (Real.log T)
      = (Real.log T) ^ 2 * (Real.log (Real.log T) / (Real.log T) ^ (3/4 : ℝ)) := by
    have h : (Real.log T) ^ (5/4 : ℝ) = (Real.log T) ^ 2 / (Real.log T) ^ (3/4 : ℝ) := by
      rw [eq_div_iff (ne_of_gt h34), ← Real.rpow_add hLpos]
      norm_num
    rw [h]
    ring
  have hfin : (2 * Classical.choose h4 * (64 * ccCPhi) ^ 2 * (15 + 5 * C))
      * (Real.log T) ^ (5/4 : ℝ) * Real.log (Real.log T) ≤ ε * (Real.log T) ^ 2 := by
    have hA' : (2 * Classical.choose h4 * (64 * ccCPhi) ^ 2 * (15 + 5 * C)) = A := hAdef.symm
    rw [hA', show A * (Real.log T) ^ (5/4 : ℝ) * Real.log (Real.log T)
        = A * ((Real.log T) ^ (5/4 : ℝ) * Real.log (Real.log T)) from by ring, hrw]
    have h2 : A * ((Real.log T) ^ 2 * (Real.log (Real.log T) / (Real.log T) ^ (3/4 : ℝ)))
        ≤ A * ((Real.log T) ^ 2 * (ε / A)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hApos)
      exact mul_le_mul_of_nonneg_left hlit (by positivity)
    refine le_trans h2 (le_of_eq ?_)
    have hane : A ≠ 0 := ne_of_gt hApos
    field_simp
  linarith [hkey, hfin]

#print axioms D4.cutoffCompare_of_hs8

/-- **Proposition 10, equation (13)**, from Lemma 4 and Vaughan's lemma. -/
theorem cutoffCompare_of_vaughan {C_V : ℝ}
    (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V) {α : ℝ}
    (hirr : Irrational α) {mu : ℝ} (hmu : 2 ≤ mu) (hirrExp : IrrExp α mu) (h4 : Lemma4) :
    CutoffCompare α :=
  cutoffCompare_of_hs8 h4 (hs8_of_vaughan hV α hirr hmu hirrExp)

#print axioms D4.cutoffCompare_of_vaughan


/-- The target's shape: `CutoffCompare α` for `0 < α`, from Lemma 4 and `hs8`.  (`0 < α` is not
needed by the argument — the coefficient sums only ever meet `‖cCoef α n‖` through `hs8` — but it
is what Proposition 10 needs.) -/
theorem cutoffCompare_of_hs8' {α : ℝ} (hα : 0 < α) (h4 : Lemma4)
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    CutoffCompare α :=
  cutoffCompare_of_hs8 h4 hs8

/-- The target's shape with Vaughan's lemma supplied: `CutoffCompare α` for `0 < α < 1`. -/
theorem cutoffCompare {C_V : ℝ}
    (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hirr : Irrational α) {mu : ℝ} (hmu : 2 ≤ mu) (hirrExp : IrrExp α mu) (h4 : Lemma4) :
    CutoffCompare α :=
  cutoffCompare_of_hs8 h4 (hs8_of_vaughan hV α hirr hmu hirrExp)

#print axioms D4.cutoffCompare


/-- **Proposition 10, with (13) discharged**: from the pointwise step (9), the short-cutoff mean
square (14), Lemma 4 and Lemma 8 with its explicit error, `Prop10 α` follows.  Nothing else. -/
theorem prop10_of_lemma4_hs8 {α : ℝ} (hα : 0 < α) (h9 : NineStep α) (hshort : ShortMeanSq α)
    (h4 : Lemma4)
    (hs8 : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ C * (1 + Real.log U)) :
    Prop10 α :=
  p10a_prop10 hα h9 (cutoffCompare_of_hs8 h4 hs8) hshort

#print axioms D4.prop10_of_lemma4_hs8


end D4
