import M0

/-!
# Proposition 11 — the §6 assembly, and why §4 cannot be fed

This file contains the *assembly* half of the argument: everything from the two counting
estimates (§5.1, §5.2) to `D4.Prop11`, with every constant explicit.  The inputs are named
hypotheses:

* `Collar θ C η ρ` — §3–§4: `1_[1,2] = η − ρ` on `[1,2]`, the `‖·‖₁` bounds for `η, ρ`, and the
  cubic Fourier decay of (3.1);
* `nearMass … ≤ C₁(1+log T) + C₂ δ_T s (log T)²` — §5.1;
* `farMass … ≤ C₃ δ_T (log T)²/s² + o(1)` — §5.2 (recorded as `+1`, which is what `o(1)` gives);
* the reindexing (2.1)+(4.1): `|IC α T|/T ≤ ∑_p w_p (‖η̂(Tλ_p)‖ + ‖ρ̂(Tλ_p)‖)`.

Given those, the analytic core is *fully proved* here (all with `#print axioms` =
`[propext, Classical.choice, Quot.sound]`):

1. `window_split` — the `min(c₀, c₁|ξ|⁻³)` kernel split, at *any* threshold `s > 0`;
2. `eta_budget`, `rho_budget` — the whole of §6: with `δ = L^{-1/4}`, `θ = θ_T = L^{-1/8}` and the
   single threshold `s = L^{1/12}` (rather than `s_η = C^{1/3}θ^{-2/3}`; `s_ρ` is *not* needed),
   the `η` kernel costs `≤ (4C₁+2C₂+C·C₃+C)L^{11/6}` and the `ρ` kernel the same;
3. `prop11_of_rpow` — any `|IC|/T ≤ K(log T)^c` with `c < 2` gives `Prop11`.

**Remark 1 (constants).** A naive count drops the factor `θ^{-2}` that the
kernel bound `|η̂| ≤ Cθ^{-2}|ξ|^{-3}` carries into the *far* term, and drops the `2θ` weight of the
`ρ` kernel from the near term.  With those kept the largest exponent is `11/6`, not `7/4`
(`L^{15/8}` also occurs).  Both are `o(L²)`, so `Prop11` is unaffected, but "every term is
`O(L^{7/4})`" is false.  One split threshold `s = L^{1/12}` suffices.

**Remark 2 (the collar can be trivial at `ξ = 0`).** As literally written,
`|η̂(ξ)| ≤ min(1, Cθ^{-2}|ξ|^{-3})` is unattainable at `ξ = 0`: `|ξ|^{-3}` there is `0`, and no
normalisation of `η` makes `η̂(0) = 0` while `1_[1,2] = η − ρ` holds.  This is why `Collar` states
the mass bound and the cubic decay *separately*, and why `window_split` takes the two bounds as
separate hypotheses `hk₀`, `hk₃`.

**Obstruction: §4 cannot actually be fed.**
`(1/T)·IC = ∑_p w_p b1(Tλ_p)` exactly, with `b1(S) = ∫_1^2 e^{iSu}du = (e^{2iS}−e^{iS})/(iS)`.
§4 needs `η − ρ = 1_[1,2]` as functions on all of `ℝ`, and then
`‖η̂(ξ)‖ + ‖ρ̂(ξ)‖ ≥ ‖η̂(ξ) − ρ̂(ξ)‖ = |b1(ξ)|`, so
`∑_p w_p(‖η̂‖+‖ρ̂‖)(Tλ_p) ≥ ∑_p w_p|b1(Tλ_p)|`, which is the diverging sharp-window quantity
(2452 at `T = 25`).  So the fourth input above — the only one this file does *not* prove — is
*not* satisfiable in the form §4 needs, and no choice of collar can fix it: the loss is the
triangle inequality itself.  What this file therefore establishes is exactly: **§5.1 + §5.2 do
bound the smooth part `∑_p w_p‖σ̂_θ(Tλ_p)‖` by `2(4C₁+2C₂+C·C₃+C)L^{11/6} = o(L²)`; turning that
into `Prop11` needs a genuinely oscillatory estimate for `b1` itself, not an absolute-value one.**
-/

open MeasureTheory intervalIntegral Filter
open scoped ContDiff

noncomputable section

namespace D4

/-! ## 1. The kernel split -/

/-- Near-window weighted mass over a finite index set `S`: `∑_{p ∈ S, |T·λ_p| ≤ s} w_p`. -/
def nearMass {ι : Type*} (S : Finset ι) (w lam : ι → ℝ) (T s : ℝ) : ℝ :=
  ∑ p ∈ S, if |T * lam p| ≤ s then w p else 0

/-- Far-window cubically weighted mass: `∑_{p ∈ S, |T·λ_p| > s} w_p |T·λ_p|^{-3}`. -/
def farMass {ι : Type*} (S : Finset ι) (w lam : ι → ℝ) (T s : ℝ) : ℝ :=
  ∑ p ∈ S, if s < |T * lam p| then w p * |T * lam p| ^ (-3 : ℤ) else 0

/-- **The kernel split.**  A kernel with `‖k ξ‖ ≤ c₀` everywhere and `‖k ξ‖ ≤ c₁|ξ|^{-3}` for
`ξ ≠ 0` costs `c₀` times the near mass plus `c₁` times the far mass.  This is the only place where
the `min(·,·)` of (3.1) is used, and it is valid for *every* split threshold `s > 0`. -/
theorem window_split {ι : Type*} (S : Finset ι)
    (w lam : ι → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) {T : ℝ}
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (k : ℝ → ℂ)
    (hk₀ : ∀ ξ : ℝ, ‖k ξ‖ ≤ c₀)
    (hk₃ : ∀ ξ : ℝ, ξ ≠ 0 → ‖k ξ‖ ≤ c₁ * |ξ| ^ (-3 : ℤ))
    {s A₀ A₁ B η₀ : ℝ} (hs : 0 < s)
    (hN : nearMass S w lam T s ≤ A₀ + A₁ * s)
    (hF : farMass S w lam T s ≤ B * (s ^ 2)⁻¹ + η₀) :
    ∑ p ∈ S, w p * ‖k (T * lam p)‖ ≤ c₀ * (A₀ + A₁ * s) + c₁ * (B * (s ^ 2)⁻¹ + η₀) := by
  classical
  have hpt : ∀ p ∈ S,
      w p * ‖k (T * lam p)‖ ≤
        c₀ * (if |T * lam p| ≤ s then w p else 0) +
        c₁ * (if s < |T * lam p| then w p * |T * lam p| ^ (-3 : ℤ) else 0) := by
    intro p hp
    by_cases h : |T * lam p| ≤ s
    · rw [if_pos h, if_neg (not_lt.mpr h), mul_zero, add_zero, mul_comm c₀]
      exact mul_le_mul_of_nonneg_left (hk₀ _) (hw p hp)
    · rw [if_neg h, if_pos (not_le.mp h), mul_zero, zero_add]
      have hpos : 0 < |T * lam p| := lt_trans hs (not_le.mp h)
      have hne : T * lam p ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hpos
        exact lt_irrefl 0 hpos
      calc w p * ‖k (T * lam p)‖ ≤ w p * (c₁ * |T * lam p| ^ (-3 : ℤ)) :=
            mul_le_mul_of_nonneg_left (hk₃ _ hne) (hw p hp)
        _ = c₁ * (w p * |T * lam p| ^ (-3 : ℤ)) := by ring
  calc ∑ p ∈ S, w p * ‖k (T * lam p)‖
      ≤ ∑ p ∈ S, (c₀ * (if |T * lam p| ≤ s then w p else 0) +
          c₁ * (if s < |T * lam p| then w p * |T * lam p| ^ (-3 : ℤ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = c₀ * nearMass S w lam T s + c₁ * farMass S w lam T s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [nearMass, farMass]
    _ ≤ c₀ * (A₀ + A₁ * s) + c₁ * (B * (s ^ 2)⁻¹ + η₀) :=
        add_le_add (mul_le_mul_of_nonneg_left hN hc₀) (mul_le_mul_of_nonneg_left hF hc₁)

/-! ## 2. From a power bound to `Prop11` -/

/-- **Any `O((log T)^c)` bound with `c < 2` implies `Prop11`.**  This is the last line of §6:
`K (log T)^c ≤ ε (log T)²` once `(log T)^{2-c} ≥ K/ε`. -/
theorem prop11_of_rpow {α : ℝ} {T₀ K c : ℝ} (hc : c < 2)
    (h : ∀ T : ℝ, T₀ ≤ T → |(1 / T) * IC α T| ≤ K * (Real.log T) ^ c) : Prop11 α := by
  intro ε hε
  set A := max (K / ε) 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  have hKA : K ≤ ε * A := by
    have h1 : K / ε ≤ A := le_max_left _ _
    have h2 : ε * (K / ε) = K := by field_simp
    calc K = ε * (K / ε) := h2.symm
      _ ≤ ε * A := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
  have hpos : (0 : ℝ) < 2 - c := by linarith
  obtain ⟨m, hm⟩ :=
    tendsto_atTop_atTop.mp (tendsto_rpow_atTop hpos) A
  refine ⟨max T₀ (Real.exp (max m 1)), ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_right _ _) hT)
  have hexp : Real.exp (max m 1) ≤ T := le_trans (le_max_right _ _) hT
  have hlog : max m 1 ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hexp
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_right _ _) hlog
  have hLpos : 0 < Real.log T := lt_of_lt_of_le one_pos hL1
  have hLm : m ≤ Real.log T := le_trans (le_max_left _ _) hlog
  have hpow : A ≤ (Real.log T) ^ (2 - c) := hm _ hLm
  have hKe : K ≤ ε * (Real.log T) ^ (2 - c) := le_trans hKA (mul_le_mul_of_nonneg_left hpow (le_of_lt hε))
  have hcpos : (0 : ℝ) ≤ (Real.log T) ^ c := Real.rpow_nonneg (le_of_lt hLpos) c
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  refine le_trans (h T hT0) ?_
  calc K * (Real.log T) ^ c ≤ (ε * (Real.log T) ^ (2 - c)) * (Real.log T) ^ c := by
        exact mul_le_mul_of_nonneg_right hKe hcpos
    _ = ε * ((Real.log T) ^ (2 - c) * (Real.log T) ^ c) := by ring
    _ = ε * (Real.log T) ^ ((2 - c) + c) := by rw [Real.rpow_add hLpos]
    _ = ε * (Real.log T) ^ 2 := by
        rw [show (2 - c) + c = (2 : ℝ) by ring, Real.rpow_two]

/-! ## 3. The §6 numeric budget -/

/-- `θ_T = (log T)^{-1/8}`. -/
def thetaT (T : ℝ) : ℝ := (Real.log T) ^ (-(1 / 8 : ℝ))

/-- The split threshold used for **both** kernels: `s = (log T)^{1/12} = θ_T^{-2/3}`. -/
def sCut (T : ℝ) : ℝ := (Real.log T) ^ (1 / 12 : ℝ)

/-- Combine three powers of a positive base. -/
theorem rpow_prod3 {L : ℝ} (hL : 0 < L) (a b c : ℝ) :
    L ^ a * L ^ b * L ^ c = L ^ (a + b + c) := by
  have h1 : L ^ a * L ^ b = L ^ (a + b) := (Real.rpow_add hL a b).symm
  have h2 : L ^ (a + b) * L ^ c = L ^ ((a + b) + c) := (Real.rpow_add hL (a + b) c).symm
  have h3 : L ^ a * L ^ b * L ^ c = L ^ (a + b) * L ^ c := by rw [h1]
  rw [h3, h2, show (a + b) + c = a + b + c by ring]

/-- Combine four powers of a positive base. -/
theorem rpow_prod4 {L : ℝ} (hL : 0 < L) (a b c d : ℝ) :
    L ^ a * L ^ b * L ^ c * L ^ d = L ^ (a + b + c + d) := by
  have h1 : L ^ a * L ^ b = L ^ (a + b) := (Real.rpow_add hL a b).symm
  have h := rpow_prod3 hL (a + b) c d
  rw [show a + b + c + d = (a + b) + c + d by ring, ← h, ← h1]

/-- `(L^a)² = L^{2a}`. -/
theorem rpow_sq {L : ℝ} (hL : 0 < L) (a : ℝ) : (L ^ a) ^ 2 = L ^ (2 * a) := by
  rw [← Real.rpow_natCast (L ^ a) 2, ← Real.rpow_mul (le_of_lt hL)]
  congr 1
  push_cast
  ring

/-- `δ_T · s² = L^{11/6}`: the near part of the `η` budget. -/
theorem key_near {C₂ L : ℝ} (hL : 0 < L) :
    C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)) = C₂ * L ^ (11 / 6 : ℝ) := by
  have hp := rpow_prod3 hL (-(1 / 4) : ℝ) (1 / 12 : ℝ) (2 : ℝ)
  rw [show (-(1 / 4) : ℝ) + 1 / 12 + 2 = 11 / 6 by norm_num] at hp
  rw [hp]

/-- `ρ`'s near part: `L^{-1/8} · δ_T · s² = L^{41/24}`. -/
theorem key_near_rho {C₂ L : ℝ} (hL : 0 < L) :
    L ^ (-(1 / 8) : ℝ) * (C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))
      = C₂ * L ^ (41 / 24 : ℝ) := by
  have hp := rpow_prod4 hL (-(1 / 8) : ℝ) (-(1 / 4) : ℝ) (1 / 12 : ℝ) (2 : ℝ)
  rw [show (-(1 / 8) : ℝ) + (-(1 / 4)) + 1 / 12 + 2 = 41 / 24 by norm_num] at hp
  have e : L ^ (-(1 / 8) : ℝ) * (C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))
      = C₂ * (L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)) := by
    ring
  rw [e, hp]

/-- `C·θ^{-2}·δ_T·s^{-2}·L² = C·C₃·L^{11/6}`: the far part of both budgets.  The factor
`s^{-2} = (L^{1/12})^{-2}` is written `L^{-1/6}` so that no inverse survives. -/
theorem key_far {C C₃ L : ℝ} (hL : 0 < L) :
    C * L ^ (1 / 4 : ℝ) *
        (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ))
      = C * C₃ * L ^ (11 / 6 : ℝ) := by
  have hp := rpow_prod4 hL (1 / 4 : ℝ) (-(1 / 4) : ℝ) (2 : ℝ) (-(1 / 6) : ℝ)
  rw [show (1 / 4 : ℝ) + (-(1 / 4)) + 2 + (-(1 / 6)) = 11 / 6 by norm_num] at hp
  have e : C * L ^ (1 / 4 : ℝ) *
        (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ))
      = C * C₃ *
          (L ^ (1 / 4 : ℝ) * L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ) * L ^ (-(1 / 6) : ℝ)) := by ring
  rw [e, hp]

/-- Monotonicity of `L ↦ L^a` above `1`. -/
theorem rpow_le_rpow' {L : ℝ} (hL : 1 ≤ L) {a b : ℝ} (hab : a ≤ b) : L ^ a ≤ L ^ b :=
  Real.rpow_le_rpow_of_exponent_le hL hab

/-- `L ≤ L^{11/6}` for `L ≥ 1`. -/
theorem le_rpow_116 {L : ℝ} (hL : 1 ≤ L) : L ≤ L ^ (11 / 6 : ℝ) := by
  have h := rpow_le_rpow' hL (show (1 : ℝ) ≤ 11 / 6 by norm_num)
  rwa [Real.rpow_one] at h

/-- **The `η` budget.**  Kernel bounds `‖η̂‖ ≤ 2` and `‖η̂‖ ≤ C θ^{-2}|ξ|^{-3}`, split at
`s = L^{1/12}`; every term is `O(L^{11/6})`. -/
theorem eta_budget {L C C₁ C₂ C₃ : ℝ} (hL : 1 ≤ L) (hC : 0 < C)
    (h1 : 0 ≤ C₁) (_h2 : 0 ≤ C₂) (_h3 : 0 ≤ C₃) :
    2 * (C₁ * (1 + L) + C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))
      + C * L ^ (1 / 4 : ℝ) *
          (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ) + 1)
    ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * L ^ (11 / 6 : ℝ) := by
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hP : (0 : ℝ) < L ^ (11 / 6 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hLle : L ≤ L ^ (11 / 6 : ℝ) := le_rpow_116 hL
  have h4le : L ^ (1 / 4 : ℝ) ≤ L ^ (11 / 6 : ℝ) :=
    rpow_le_rpow' hL (show (1 : ℝ) / 4 ≤ 11 / 6 by norm_num)
  have hA1 : C₁ ≤ C₁ * L := by
    have := mul_le_mul_of_nonneg_left hL h1
    simpa using this
  have hA2 : C₁ * L ≤ C₁ * L ^ (11 / 6 : ℝ) := mul_le_mul_of_nonneg_left hLle h1
  have hA : 2 * (C₁ * (1 + L)) ≤ 4 * C₁ * L ^ (11 / 6 : ℝ) := by
    have e : 2 * (C₁ * (1 + L)) = 2 * C₁ + 2 * (C₁ * L) := by ring
    rw [e]; linarith
  have hD : C * L ^ (1 / 4 : ℝ) ≤ C * L ^ (11 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_left h4le (le_of_lt hC)
  have hsp : C * L ^ (1 / 4 : ℝ) *
        (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ) + 1)
      = C * L ^ (1 / 4 : ℝ) *
          (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ))
        + C * L ^ (1 / 4 : ℝ) := by ring
  rw [hsp, key_near hLpos, key_far hLpos]
  have hgoal : (4 * C₁ + 2 * C₂ + C * C₃ + C) * L ^ (11 / 6 : ℝ)
      = 4 * C₁ * L ^ (11 / 6 : ℝ) + 2 * C₂ * L ^ (11 / 6 : ℝ)
        + C * C₃ * L ^ (11 / 6 : ℝ) + C * L ^ (11 / 6 : ℝ) := by ring
  rw [hgoal]
  linarith [hA, hD]

/-- **The `ρ` budget.**  Kernel bounds `‖ρ̂‖ ≤ 2θ` and `‖ρ̂‖ ≤ C θ^{-2}|ξ|^{-3}`, same split. -/
theorem rho_budget {L C C₁ C₂ C₃ : ℝ} (hL : 1 ≤ L) (hC : 0 < C)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (_h3 : 0 ≤ C₃) :
    (2 * L ^ (-(1 / 8) : ℝ)) *
        (C₁ * (1 + L) + C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))
      + C * L ^ (1 / 4 : ℝ) *
          (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ) + 1)
    ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * L ^ (11 / 6 : ℝ) := by
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hP : (0 : ℝ) < L ^ (11 / 6 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hLle : L ≤ L ^ (11 / 6 : ℝ) := le_rpow_116 hL
  have h18 : (0 : ℝ) < L ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos hLpos _
  have h18le : L ^ (-(1 / 8) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (show (-(1 / 8) : ℝ) ≤ 0 by norm_num)
  have hA1 : C₁ ≤ C₁ * L := by
    have := mul_le_mul_of_nonneg_left hL h1
    simpa using this
  have hA2 : C₁ * L ≤ C₁ * L ^ (11 / 6 : ℝ) := mul_le_mul_of_nonneg_left hLle h1
  have h4le : L ^ (1 / 4 : ℝ) ≤ L ^ (11 / 6 : ℝ) :=
    rpow_le_rpow' hL (show (1 : ℝ) / 4 ≤ 11 / 6 by norm_num)
  have h4124 : L ^ (41 / 24 : ℝ) ≤ L ^ (11 / 6 : ℝ) :=
    rpow_le_rpow' hL (show (41 : ℝ) / 24 ≤ 11 / 6 by norm_num)
  have h4124pos : (0 : ℝ) < L ^ (41 / 24 : ℝ) := Real.rpow_pos_of_pos hLpos _
  -- the ρ-near term
  have hB1 : 2 * C₁ * L ^ (-(1 / 8) : ℝ) ≤ 2 * C₁ := by
    have := mul_le_mul_of_nonneg_left h18le (by linarith : (0:ℝ) ≤ 2 * C₁)
    linarith [this]
  have hB2 : 2 * C₁ * L ^ (-(1 / 8) : ℝ) * L ≤ 2 * C₁ * L := by
    have := mul_le_mul_of_nonneg_right hB1 (le_of_lt hLpos)
    linarith
  have hB : (2 * L ^ (-(1 / 8) : ℝ)) * (C₁ * (1 + L)) ≤ 4 * C₁ * L ^ (11 / 6 : ℝ) := by
    have e : (2 * L ^ (-(1 / 8) : ℝ)) * (C₁ * (1 + L))
        = 2 * C₁ * L ^ (-(1 / 8) : ℝ) + 2 * C₁ * L ^ (-(1 / 8) : ℝ) * L := by ring
    rw [e]; linarith
  -- the ρ near-and-δ term
  have hC' : L ^ (-(1 / 8) : ℝ) * L ^ (41 / 24 : ℝ) ≤ L ^ (41 / 24 : ℝ) := by
    have := mul_le_mul_of_nonneg_right h18le (le_of_lt h4124pos)
    simpa using this
  have hC'' : C₂ * (L ^ (-(1 / 8) : ℝ) * L ^ (41 / 24 : ℝ)) ≤ C₂ * L ^ (41 / 24 : ℝ) :=
    mul_le_mul_of_nonneg_left hC' h2
  have hC2 : C₂ * L ^ (41 / 24 : ℝ) ≤ C₂ * L ^ (11 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_left h4124 h2
  have hC3 : (2 * L ^ (-(1 / 8) : ℝ)) *
        (C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))
      ≤ 2 * C₂ * L ^ (11 / 6 : ℝ) := by
    have e1 : (2 * L ^ (-(1 / 8) : ℝ)) *
        (C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))
        = 2 * (L ^ (-(1 / 8) : ℝ) *
            (C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))) := by ring
    rw [e1, key_near_rho hLpos]
    linarith [hC2]
  -- the far term (same as for η)
  have hD : C * L ^ (1 / 4 : ℝ) ≤ C * L ^ (11 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_left h4le (le_of_lt hC)
  have hsp : C * L ^ (1 / 4 : ℝ) *
        (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ) + 1)
      = C * L ^ (1 / 4 : ℝ) *
          (C₃ * (L ^ (-(1 / 4) : ℝ) * L ^ (2 : ℝ)) * L ^ (-(1 / 6) : ℝ))
        + C * L ^ (1 / 4 : ℝ) := by ring
  rw [hsp, key_far hLpos]
  have hfin : (2 * L ^ (-(1 / 8) : ℝ)) *
        (C₁ * (1 + L) + C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ)))
      = (2 * L ^ (-(1 / 8) : ℝ)) * (C₁ * (1 + L))
        + (2 * L ^ (-(1 / 8) : ℝ)) *
            (C₂ * (L ^ (-(1 / 4) : ℝ) * L ^ (1 / 12 : ℝ) * L ^ (2 : ℝ))) := by ring
  rw [hfin]
  have hgoal : (4 * C₁ + 2 * C₂ + C * C₃ + C) * L ^ (11 / 6 : ℝ)
      = 4 * C₁ * L ^ (11 / 6 : ℝ) + 2 * C₂ * L ^ (11 / 6 : ℝ)
        + C * C₃ * L ^ (11 / 6 : ℝ) + C * L ^ (11 / 6 : ℝ) := by ring
  rw [hgoal]
  linarith [hB, hC3, hD]


/-! ## 4. The collar predicate, and `Prop11` from the four pieces -/

/-- Fourier transform with §4's sign convention: `ĥ(ξ) = ∫ h(u) e^{-iuξ} du`. -/
def ft (h : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ u : ℝ, (h u : ℂ) * Complex.exp (((-(ξ * u) : ℝ) : ℂ) * Complex.I)

/-- **The collar data**, in the additive form that §4 and §6 use.  `1_{[1,2]} = η − ρ`
on `[1,2]`; the `‖·‖₁` bounds `‖η̂‖ ≤ 1 + 2θ` (`η = 1_{[1,2]} + ρ` so `‖η‖₁ ≤ 1 + ‖ρ‖₁`) and
`‖ρ̂‖ ≤ 2θ`; and, off the crossover, the cubic decay of (3.1) — with `θ^{-2}` written `(θ²)⁻¹`. -/
structure Collar (θ C : ℝ) (η ρ : ℝ → ℝ) : Prop where
  hwin : ∀ u ∈ Set.Icc (1 : ℝ) 2, η u - ρ u = 1
  heta : ∀ ξ : ℝ, ‖ft η ξ‖ ≤ 1 + 2 * θ
  heta3 : ∀ ξ : ℝ, ξ ≠ 0 → ‖ft η ξ‖ ≤ C * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ)
  hrho : ∀ ξ : ℝ, ‖ft ρ ξ‖ ≤ 2 * θ
  hrho3 : ∀ ξ : ℝ, ξ ≠ 0 → ‖ft ρ ξ‖ ≤ C * (θ ^ 2)⁻¹ * |ξ| ^ (-3 : ℤ)

/-- `θ_T² = δ_T`. -/
theorem thetaT_sq {T : ℝ} (hL : 0 < Real.log T) :
    (thetaT T) ^ 2 = (Real.log T) ^ (-(1 / 4) : ℝ) := by
  rw [thetaT, rpow_sq hL]
  congr 1
  ring

/-- `(θ_T²)⁻¹ = (log T)^{1/4}`: the factor `θ^{-2}` of (3.1) at `θ = θ_T`. -/
theorem thetaT_factor {T C : ℝ} (hL : 0 < Real.log T) :
    C * ((thetaT T) ^ 2)⁻¹ = C * (Real.log T) ^ (1 / 4 : ℝ) := by
  rw [thetaT_sq hL, ← Real.rpow_neg (le_of_lt hL) (-(1 / 4))]
  congr 1
  ring

/-- `((sCut T)²)⁻¹ = (log T)^{-1/6}`: the far denominator of the `ρ`/`η` budgets. -/
theorem sCut_inv_sq {T : ℝ} (hL : 0 < Real.log T) :
    ((sCut T) ^ 2)⁻¹ = (Real.log T) ^ (-(1 / 6) : ℝ) := by
  have hsq : (sCut T) ^ 2 = (Real.log T) ^ (1 / 6 : ℝ) := by
    rw [sCut, rpow_sq hL]
    congr 1
    ring
  rw [hsq, ← Real.rpow_neg (le_of_lt hL) (1 / 6)]

/-- `256^{-1/8} = 1/2`. -/
theorem rpow256 : (256 : ℝ) ^ (-(1 / 8) : ℝ) = 1 / 2 := by norm_num

/-- `θ_T < 1/2` once `log T > 256`. -/
theorem thetaT_lt_half {T : ℝ} (hL : 256 < Real.log T) : thetaT T < 1 / 2 := by
  have h256 : (256 : ℝ) < Real.log T := hL
  have h0 : (0 : ℝ) < 256 := by norm_num
  have hmono : (Real.log T) ^ (-(1 / 8) : ℝ) < (256 : ℝ) ^ (-(1 / 8) : ℝ) :=
    Real.rpow_lt_rpow_of_neg h0 h256 (by norm_num)
  rw [thetaT]
  rw [rpow256] at hmono
  exact hmono

/-- **The smooth part, unconditionally proved.**  Let `w >= 0`, `lam` be any weights and phases
satisfying the two counting estimates §5.1 and §5.2 at `T` (with `log T >= 1`), and let `k` be any
kernel with `‖k ξ‖ ≤ 1` and `‖k ξ‖ ≤ C (log T)^{1/4} |ξ|^{-3}` off `0`.  Then the weighted sum is
`≤ (4C₁+2C₂+C·C₃+C)(log T)^{11/6} = o((log T)²)`.

This is the honest content of the argument: for `k = σ̂_θ` (a smooth bump with `1_[1,2] ≤ σ_θ` and
`supp σ_θ ⊂ [1-θ, 2+θ]`, `θ = θ_T`) the hypotheses hold with `C` the constant of (3.1), so the
*smooth* window contributes `o((log T)²)`.  What it does **not** give is `Prop11`: see the module
docstring — `b1` has no cubic decay, so §4 cannot be fed. -/
theorem smooth_window_bound {ι : Type*} {C C₁ C₂ C₃ : ℝ}
    (hC : 0 < C) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    {S : Finset ι} {w lam : ι → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) {T : ℝ}
    (hL : 1 ≤ Real.log T)
    (hN : ∀ s : ℝ, 0 < s →
      nearMass S w lam T s ≤ C₁ * (1 + Real.log T) + C₂ * delta T * s * (Real.log T) ^ 2)
    (hF : ∀ s : ℝ, 0 < s →
      farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 / s ^ 2 + 1)
    (k : ℝ → ℂ) (hk₀ : ∀ ξ : ℝ, ‖k ξ‖ ≤ 1)
    (hk₃ : ∀ ξ : ℝ, ξ ≠ 0 → ‖k ξ‖ ≤ C * (Real.log T) ^ (1 / 4 : ℝ) * |ξ| ^ (-3 : ℤ)) :
    ∑ p ∈ S, w p * ‖k (T * lam p)‖
      ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
  have hLpos : 0 < Real.log T := by linarith
  have hsS : 0 < sCut T := by rw [sCut]; exact Real.rpow_pos_of_pos hLpos _
  have hdelta : 0 < delta T := by rw [delta]; exact Real.rpow_pos_of_pos hLpos _
  have hc1 : 0 ≤ C * (Real.log T) ^ (1 / 4 : ℝ) := by
    have := Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ)
    positivity
  have hNear : ∀ s : ℝ, 0 < s →
      nearMass S w lam T s ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * s := by
    intro s hs
    have h := hN s hs
    rwa [show C₂ * delta T * s * (Real.log T) ^ 2 = C₂ * delta T * (Real.log T) ^ 2 * s by ring]
      at h
  have hFar : ∀ s : ℝ, 0 < s →
      farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 * (s ^ 2)⁻¹ + 1 := by
    intro s hs
    have h := hF s hs
    rwa [div_eq_mul_inv] at h
  have hsplit : ∑ p ∈ S, w p * ‖k (T * lam p)‖
      ≤ 1 * (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
        + (C * (Real.log T) ^ (1 / 4 : ℝ)) *
          (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1) := by
    refine window_split (T := T) (c₀ := 1) (c₁ := C * (Real.log T) ^ (1 / 4 : ℝ))
      (s := sCut T) (A₀ := C₁ * (1 + Real.log T)) (A₁ := C₂ * delta T * (Real.log T) ^ 2)
      (B := C₃ * delta T * (Real.log T) ^ 2) (η₀ := 1)
      S w lam hw (by norm_num) hc1 k hk₀ hk₃ hsS (hNear (sCut T) hsS) (hFar (sCut T) hsS)
  have key := eta_budget (L := Real.log T) (C := C) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃)
    hL hC h1 h2 h3
  have hconv : 1 * (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
      + (C * (Real.log T) ^ (1 / 4 : ℝ)) *
        (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1)
      = 1 * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
            * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
        + C * (Real.log T) ^ (1 / 4 : ℝ) *
          (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
            * (Real.log T) ^ (-(1 / 6) : ℝ) + 1) := by
    rw [sCut_inv_sq hLpos]
    simp only [delta, sCut]
    ring
  have hkey' : 2 * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
          * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
        + C * (Real.log T) ^ (1 / 4 : ℝ) *
          (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
            * (Real.log T) ^ (-(1 / 6) : ℝ) + 1)
      ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
    simpa only [Real.rpow_two] using key
  have hBr : 0 ≤ C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
      * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2) := by
    have ha : 0 ≤ C₁ * (1 + Real.log T) := by
      have : (0:ℝ) ≤ 1 + Real.log T := by linarith
      positivity
    have hb : 0 ≤ C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
        * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2) := by positivity
    linarith
  refine le_trans hsplit ?_
  rw [hconv]
  have hstep : 1 * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
        * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
      ≤ 2 * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
        * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2)) := by linarith [hBr]
  exact le_trans (add_le_add hstep (le_refl (C * (Real.log T) ^ (1 / 4 : ℝ) *
    (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
      * (Real.log T) ^ (-(1 / 6) : ℝ) + 1)))) hkey'

/-- **Proposition 11 from the four named pieces.**

* `hCollar` — §3–§4 (the smooth window `1_{[1,2]} = η − ρ`);
* `hData`, second conjunct — §5.1, the near-window estimate, exactly as stated there;
* `hData`, third conjunct — §5.2, the far-window estimate, with its `o(1)` recorded as `+1`
  (which is what `o(1)` gives, and all the assembly needs);
* `hData`, fourth conjunct — §1–§2 plus (4.1), the reindexing.

Nothing else is assumed: the kernel split (`window_split`), all of §6
(`eta_budget`/`rho_budget`, every term `O(L^{11/6})`) and the final `o((log T)²)` step
(`prop11_of_rpow`) are proved above. -/
theorem prop11_of_components {α : ℝ} {C C₁ C₂ C₃ : ℝ}
    (hC : 0 < C) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hCollar : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → ∃ η ρ : ℝ → ℝ, Collar θ C η ρ)
    (hData : ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        ∃ (S : Finset (ℝ × ℝ)) (w lam : ℝ × ℝ → ℝ),
          (∀ p ∈ S, 0 ≤ w p) ∧
          (∀ s : ℝ, 0 < s →
            nearMass S w lam T s
              ≤ C₁ * (1 + Real.log T) + C₂ * delta T * s * (Real.log T) ^ 2) ∧
          (∀ s : ℝ, 0 < s →
            farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 / s ^ 2 + 1) ∧
          (∀ η ρ : ℝ → ℝ, Collar (thetaT T) C η ρ →
            |(1 / T) * IC α T|
              ≤ ∑ p ∈ S, w p * (‖ft η (T * lam p)‖ + ‖ft ρ (T * lam p)‖)))
    : Prop11 α := by
  obtain ⟨T₁, hT₁⟩ := hData
  refine prop11_of_rpow (T₀ := max T₁ (Real.exp 257))
    (K := 2 * (4 * C₁ + 2 * C₂ + C * C₃ + C)) (c := 11 / 6) (by norm_num) ?_
  intro T hT
  obtain ⟨S, w, lam, hw, hNear₀, hFar₀, hICb⟩ :=
    hT₁ T (le_trans (le_max_left _ _) hT)
  -- the two window estimates in the shape the kernel split consumes
  have hNear : ∀ s : ℝ, 0 < s →
      nearMass S w lam T s ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * s := by
    intro s hs
    have h := hNear₀ s hs
    rwa [show C₂ * delta T * s * (Real.log T) ^ 2 = C₂ * delta T * (Real.log T) ^ 2 * s by ring] at h
  have hFar : ∀ s : ℝ, 0 < s →
      farMass S w lam T s ≤ C₃ * delta T * (Real.log T) ^ 2 * (s ^ 2)⁻¹ + 1 := by
    intro s hs
    have h := hFar₀ s hs
    rwa [div_eq_mul_inv] at h
  -- growth of `log T`
  have hexp : Real.exp 257 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 257) hexp
  have hLgt : 256 < Real.log T := by
    refine (Real.lt_log_iff_exp_lt hTpos).mpr ?_
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hexp
  have hLpos : 0 < Real.log T := by linarith
  have hL1 : 1 ≤ Real.log T := by linarith
  -- the collar at `θ = θ_T`
  have hθ0 : 0 < thetaT T := by
    rw [thetaT]; exact Real.rpow_pos_of_pos hLpos _
  have hθhalf : thetaT T < 1 / 2 := thetaT_lt_half hLgt
  obtain ⟨η, ρ, hCol⟩ := hCollar (thetaT T) hθ0 hθhalf
  have hsS : 0 < sCut T := by
    rw [sCut]; exact Real.rpow_pos_of_pos hLpos _
  have hdelta : 0 < delta T := by
    rw [delta]; exact Real.rpow_pos_of_pos hLpos _
  have hfac : C * ((thetaT T) ^ 2)⁻¹ = C * (Real.log T) ^ (1 / 4 : ℝ) := thetaT_factor hLpos
  have hc1 : 0 ≤ C * ((thetaT T) ^ 2)⁻¹ := by
    have h2' : 0 < (thetaT T) ^ 2 := pow_pos hθ0 2
    exact le_of_lt (mul_pos hC (inv_pos.mpr h2'))
  have hBr : 0 ≤ C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T := by
    have ha : 0 ≤ C₁ * (1 + Real.log T) := by
      have : (0:ℝ) ≤ 1 + Real.log T := by linarith
      positivity
    have hb : 0 ≤ C₂ * delta T * (Real.log T) ^ 2 * sCut T := by positivity
    linarith
  -- the two kernel splits
  have hsplit_eta : ∑ p ∈ S, w p * ‖ft η (T * lam p)‖
      ≤ (1 + 2 * thetaT T) *
          (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
        + (C * ((thetaT T) ^ 2)⁻¹) *
          (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1) :=
    window_split (T := T) (c₀ := 1 + 2 * thetaT T) (c₁ := C * ((thetaT T) ^ 2)⁻¹)
      (s := sCut T) (A₀ := C₁ * (1 + Real.log T)) (A₁ := C₂ * delta T * (Real.log T) ^ 2)
      (B := C₃ * delta T * (Real.log T) ^ 2) (η₀ := 1)
      S w lam hw (by linarith) hc1 (ft η) hCol.heta hCol.heta3 hsS
      (hNear (sCut T) hsS) (hFar (sCut T) hsS)
  have hsplit_rho : ∑ p ∈ S, w p * ‖ft ρ (T * lam p)‖
      ≤ (2 * thetaT T) *
          (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
        + (C * ((thetaT T) ^ 2)⁻¹) *
          (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1) :=
    window_split (T := T) (c₀ := 2 * thetaT T) (c₁ := C * ((thetaT T) ^ 2)⁻¹)
      (s := sCut T) (A₀ := C₁ * (1 + Real.log T)) (A₁ := C₂ * delta T * (Real.log T) ^ 2)
      (B := C₃ * delta T * (Real.log T) ^ 2) (η₀ := 1)
      S w lam hw (by linarith) hc1 (ft ρ) hCol.hrho hCol.hrho3 hsS
      (hNear (sCut T) hsS) (hFar (sCut T) hsS)
  -- the §6 budgets
  have keyE := eta_budget (L := Real.log T) (C := C) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃)
    hL1 hC h1 h2 h3
  have keyR := rho_budget (L := Real.log T) (C := C) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃)
    hL1 hC h1 h2 h3
  have keyE' : 2 * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
          * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
        + C * (Real.log T) ^ (1 / 4 : ℝ) *
          (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
            * (Real.log T) ^ (-(1 / 6) : ℝ) + 1)
      ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
    simpa only [Real.rpow_two] using keyE
  have keyR' : (2 * (Real.log T) ^ (-(1 / 8) : ℝ)) *
        (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
          * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
        + C * (Real.log T) ^ (1 / 4 : ℝ) *
          (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
            * (Real.log T) ^ (-(1 / 6) : ℝ) + 1)
      ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
    simpa only [Real.rpow_two] using keyR
  have heta_le : ∑ p ∈ S, w p * ‖ft η (T * lam p)‖
      ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
    have hconv : 2 * (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
        + (C * ((thetaT T) ^ 2)⁻¹) *
          (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1)
        = 2 * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
              * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
          + C * (Real.log T) ^ (1 / 4 : ℝ) *
            (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
              * (Real.log T) ^ (-(1 / 6) : ℝ) + 1) := by
      rw [hfac, sCut_inv_sq hLpos]
      simp only [delta, sCut]
      ring
    calc ∑ p ∈ S, w p * ‖ft η (T * lam p)‖
        ≤ (1 + 2 * thetaT T) *
            (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
          + (C * ((thetaT T) ^ 2)⁻¹) *
            (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1) := hsplit_eta
      _ ≤ 2 * (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
          + (C * ((thetaT T) ^ 2)⁻¹) *
            (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1) := by
        have hle : 1 + 2 * thetaT T ≤ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hle hBr
        linarith [hmul]
      _ = 2 * (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
              * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
          + C * (Real.log T) ^ (1 / 4 : ℝ) *
            (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
              * (Real.log T) ^ (-(1 / 6) : ℝ) + 1) := hconv
      _ ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := keyE'
  have hrho_le : ∑ p ∈ S, w p * ‖ft ρ (T * lam p)‖
      ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
    have hconv : (2 * (Real.log T) ^ (-(1 / 8) : ℝ)) *
          (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
        + (C * ((thetaT T) ^ 2)⁻¹) *
          (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1)
        = (2 * (Real.log T) ^ (-(1 / 8) : ℝ)) *
            (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
              * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
          + C * (Real.log T) ^ (1 / 4 : ℝ) *
            (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
              * (Real.log T) ^ (-(1 / 6) : ℝ) + 1) := by
      rw [hfac, sCut_inv_sq hLpos]
      simp only [delta, sCut]
      ring
    calc ∑ p ∈ S, w p * ‖ft ρ (T * lam p)‖
        ≤ (2 * thetaT T) *
            (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
          + (C * ((thetaT T) ^ 2)⁻¹) *
            (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1) := hsplit_rho
      _ = (2 * (Real.log T) ^ (-(1 / 8) : ℝ)) *
            (C₁ * (1 + Real.log T) + C₂ * delta T * (Real.log T) ^ 2 * sCut T)
          + (C * ((thetaT T) ^ 2)⁻¹) *
            (C₃ * delta T * (Real.log T) ^ 2 * ((sCut T) ^ 2)⁻¹ + 1) := by rw [thetaT]
      _ = (2 * (Real.log T) ^ (-(1 / 8) : ℝ)) *
            (C₁ * (1 + Real.log T) + C₂ * ((Real.log T) ^ (-(1 / 4) : ℝ)
              * (Real.log T) ^ (1 / 12 : ℝ) * (Real.log T) ^ 2))
          + C * (Real.log T) ^ (1 / 4 : ℝ) *
            (C₃ * ((Real.log T) ^ (-(1 / 4) : ℝ) * (Real.log T) ^ 2)
              * (Real.log T) ^ (-(1 / 6) : ℝ) + 1) := hconv
      _ ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := keyR'
  -- combine the two kernels
  have hsum : ∑ p ∈ S, w p * (‖ft η (T * lam p)‖ + ‖ft ρ (T * lam p)‖)
      = (∑ p ∈ S, w p * ‖ft η (T * lam p)‖) + ∑ p ∈ S, w p * ‖ft ρ (T * lam p)‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have hICb' : |(1 / T) * IC α T|
      ≤ ∑ p ∈ S, w p * (‖ft η (T * lam p)‖ + ‖ft ρ (T * lam p)‖) := hICb η ρ hCol
  rw [hsum] at hICb'
  calc |(1 / T) * IC α T|
      ≤ (∑ p ∈ S, w p * ‖ft η (T * lam p)‖) + ∑ p ∈ S, w p * ‖ft ρ (T * lam p)‖ := hICb'
    _ ≤ (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ)
        + (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by
        linarith [heta_le, hrho_le]
    _ = 2 * (4 * C₁ + 2 * C₂ + C * C₃ + C) * (Real.log T) ^ (11 / 6 : ℝ) := by ring

end D4
