import SigmaToolkit
import NearCollision
import M0
import Lemma7Full

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 11, the paper's (16): the main term by a single layer cake
-/

namespace D4

/-! ## 0. TARGET A as a hypothesis -/

/-- **The `c`-cap-free Lemma 7** (`Lemma7Full.lean`).  `lemma7Count` is
`Assumed.lem7Count`, unchanged; the only difference from `Lemma7Hyp` is the range of `c`, which
here extends to `2U`. -/
def Lemma7Full (α : ℝ) : Prop :=
  ∃ C U₀ : ℝ, 0 < C ∧ 3 ≤ U₀ ∧ ∀ U c : ℝ, U₀ ≤ U →
    (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ 2 * U →
      (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2

/-- `Lemma7Full` implies `Lemma7Hyp`: the capped range `c ≤ α` is contained in `c ≤ 2U` once
`U ≥ 3 > α`. -/
theorem lemma7Hyp_of_full {α : ℝ} (_hα : 0 < α) (hα1 : α ≤ 1) (h : Lemma7Full α) :
    Lemma7Hyp α := by
  obtain ⟨C, U₀, hC, hU₀, hb⟩ := h
  intro ρ c1 hρ hc1 hexp
  refine ⟨C, hC, max U₀ 3, le_max_right _ _, ?_⟩
  intro U c hU hc hcα
  have hU₀' : U₀ ≤ U := le_trans (le_max_left _ _) hU
  have hU1 : (3 : ℝ) ≤ U := le_trans (le_max_right _ _) hU
  exact hb U c hU₀' hc (by linarith)


/-! ### 0b. Discharging `Lemma7Full` from the tree

`Lemma7Full.lean` proves the same statement in namespace `D4.Uncapped`
from the windowed near-collision Proposition 2 (`ShiftedNearColl C`), and also from
`Lemma7Hyp α` plus the sharp range (`Lemma7Mid α`).  Both are re-exported here under the names this
file uses, so that `Lemma7Full α` is not an extra assumption of the final wiring. -/

theorem lemma7Full_of_shifted {C : ℝ} (hSC : Uncapped.ShiftedNearColl C) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) : Lemma7Full α :=
  Uncapped.lemma7_full_of_shifted (C := C) hSC hα hα1

theorem lemma7Full_of_dioph {α ρ c1 : ℝ} (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|)
    (h7 : Lemma7Hyp α) (hmid : Uncapped.Lemma7Mid α) : Lemma7Full α :=
  Uncapped.lemma7_full_of_dioph hρ hc1 hexp h7 hmid

/-! ## 1. The amplitudes and the phase -/

/-- The real amplitude of `A`: `ν_p^{-1/2} Φ(ν_p/N)`. -/
noncomputable def ampAf (α T : ℝ) (p : ℕ × ℕ) : ℝ :=
  (nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / cutN T)

/-- The real amplitude of `B = DP X − DP N`: `ν_q^{-1/2} (Φ(ν_q/X) − Φ(ν_q/N))`. -/
noncomputable def ampBf (α T : ℝ) (p : ℕ × ℕ) : ℝ :=
  (nu α p) ^ (-(1 / 2 : ℝ)) * (Phi (nu α p / cutX T) - Phi (nu α p / cutN T))

/-- The frequency of the pair `(p,q)`: `log ν_q − log ν_p`. -/
noncomputable def phase (α : ℝ) (p q : ℕ × ℕ) : ℝ := Real.log (nu α q) - Real.log (nu α p)

lemma conj_osc (ξ t : ℝ) : (starRingEnd ℂ) (osc ξ t) = osc (-ξ) t := by
  have hz : ((ξ : ℂ) * Complex.I * (t : ℂ)) = (((ξ * t : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  have hz' : (((-ξ : ℝ)) : ℂ) * Complex.I * (t : ℂ) = (((-(ξ * t) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [osc, hz, hz']
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- `osc ξ t * osc η t = osc (ξ+η) t`. -/
lemma osc_add (ξ η t : ℝ) : osc ξ t * osc η t = osc (ξ + η) t := by
  simp only [osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `ν^{-1/2-it} = ν^{-1/2}·e^{i(-log ν)t}`. -/
lemma cpow_eq_amp_osc {ν t : ℝ} (hν : 0 < ν) :
    (((ν : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)))
      = (((ν ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) * osc (-(Real.log ν)) t := by
  have hν0 : ((ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hν
  rw [Complex.cpow_def_of_ne_zero hν0, ← Complex.ofReal_log (le_of_lt hν)]
  rw [show (((Real.log ν : ℝ) : ℂ)) * (-(1 / 2 + (t : ℂ) * Complex.I))
      = ((-(1 / 2) * Real.log ν : ℝ) : ℂ) + (((-(Real.log ν) : ℝ)) : ℂ) * Complex.I * (t : ℂ) by
    push_cast; ring]
  rw [Complex.exp_add]
  simp only [osc]
  rw [Real.rpow_def_of_pos hν, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The conjugate: `conj(ν^{-1/2-it}) = ν^{-1/2} e^{i(log ν)t}`. -/
lemma conj_cpow_eq_amp_osc {ν t : ℝ} (hν : 0 < ν) :
    (starRingEnd ℂ) (((ν : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)))
      = (((ν ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) * osc (Real.log ν) t := by
  rw [cpow_eq_amp_osc hν, map_mul, conj_osc]
  simp only [Complex.conj_ofReal, neg_neg]

/-! ## 2. Elementary bounds on the cutoffs -/

lemma cutX_pos {T : ℝ} (hT : 0 < T) : 0 < cutX T := by unfold cutX; positivity

lemma cutN_le_cutX' {T : ℝ} (hT : 3 ≤ T) : cutN T ≤ cutX T := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hδ := delta_le_one hT
  have hδ0 := delta_pos hT1
  have hT0 : (0 : ℝ) < T := by linarith
  unfold cutN cutX
  nlinarith [mul_pos hT0 hT0]

/-- `DP` at the cutoff `X`, extended to a larger box: the extra terms vanish. -/
lemma DP_extend {α X Y t : ℝ} (hα : 0 < α) (hX : 0 < X) (hXY : X ≤ Y) :
    DP α X t = ∑ p ∈ pairBox α Y,
      (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) * (Phi (nu α p / X) : ℂ) := by
  rw [DP_eq_sum]
  refine (Finset.sum_subset (s₂ := pairBox α Y)
    (f := fun p => (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) *
      (Phi (nu α p / X) : ℂ)) (pairBox_mono hα hXY) ?_)
  intro p hpY hpX
  have hbox : pairBox α X = Finset.range (⌊2 * X / α⌋₊ + 1) ×ˢ
      Finset.range (⌊2 * X / α⌋₊ + 1) := rfl
  rw [hbox, Finset.mem_product, not_and_or] at hpX
  have hlt : ∀ n : ℕ, n ∉ Finset.range (⌊2 * X / α⌋₊ + 1) → 2 * X / α < (n : ℝ) := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have h1 : 2 * X / α < (((⌊2 * X / α⌋₊ : ℝ)) + 1) := by
      have h := Nat.lt_succ_floor (2 * X / α)
      push_cast at h
      exact h
    have h2 : (((⌊2 * X / α⌋₊ : ℝ)) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hgt : 2 * X < nstar α p.1 * nstar α p.2 := by
    have h2pos : 0 < nstar α p.2 := nstar_pos hα p.2
    have h1pos : 0 < nstar α p.1 := nstar_pos hα p.1
    have hα2' : α ≤ nstar α p.2 := by unfold nstar; linarith [Nat.cast_nonneg (α := ℝ) p.2]
    have hαsq : 0 < α * α := mul_pos hα hα
    rcases hpX with h | h
    · have h1 : 2 * X / α < (p.1 : ℝ) := hlt p.1 h
      rw [div_lt_iff₀ hα] at h1
      have hval : nstar α p.1 * α = (p.1 : ℝ) * α + α * α := by unfold nstar; ring
      nlinarith [h1pos, hα2']
    · have h1 : 2 * X / α < (p.2 : ℝ) := hlt p.2 h
      rw [div_lt_iff₀ hα] at h1
      have hα2 : α ≤ nstar α p.1 := by unfold nstar; linarith [Nat.cast_nonneg (α := ℝ) p.1]
      have hval : nstar α p.2 * α = (p.2 : ℝ) * α + α * α := by unfold nstar; ring
      nlinarith [h2pos, hα2]
  have h3 : 2 ≤ nu α p / X := by
    unfold nu
    rw [le_div_iff₀ hX]
    linarith
  simp only [Phi_eq_zero h3, Complex.ofReal_zero, mul_zero]

/-! ## 3. The expansion of `AB` as a double oscillatory sum -/

/-- The `A`-summand as amplitude times oscillation. -/
lemma termA_eq (hα : 0 < α) (T : ℝ) (p : ℕ × ℕ) (t : ℝ) :
    (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) * (Phi (nu α p / cutN T) : ℂ)
      = ((ampAf α T p : ℝ) : ℂ) * osc (-(Real.log (nu α p))) t := by
  rw [cpow_eq_amp_osc (nu_pos hα p)]
  simp only [ampAf]
  push_cast
  ring

/-- The conjugate of the `B`-summand as amplitude times oscillation. -/
lemma conj_termB_eq (hα : 0 < α) (T : ℝ) (q : ℕ × ℕ) (t : ℝ) :
    (starRingEnd ℂ) ((((nu α q : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) *
        ((Phi (nu α q / cutX T) - Phi (nu α q / cutN T) : ℝ) : ℂ))
      = ((ampBf α T q : ℝ) : ℂ) * osc (Real.log (nu α q)) t := by
  rw [map_mul, conj_cpow_eq_amp_osc (nu_pos hα q), Complex.conj_ofReal]
  simp only [ampBf]
  push_cast
  ring

/-- One product term of the double sum. -/
lemma termA_mul_conj_termB (hα : 0 < α) (T : ℝ) (p q : ℕ × ℕ) (t : ℝ) :
    ((((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) * (Phi (nu α p / cutN T) : ℂ)) *
      (starRingEnd ℂ) ((((nu α q : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) *
        ((Phi (nu α q / cutX T) - Phi (nu α q / cutN T) : ℝ) : ℂ))
      = ((ampAf α T p * ampBf α T q : ℝ) : ℂ) * osc (phase α p q) t := by
  rw [conj_termB_eq hα T q t, termA_eq hα T p t]
  calc ((ampAf α T p : ℝ) : ℂ) * osc (-(Real.log (nu α p))) t *
        (((ampBf α T q : ℝ) : ℂ) * osc (Real.log (nu α q)) t)
      = (((ampAf α T p : ℝ) : ℂ) * ((ampBf α T q : ℝ) : ℂ)) *
          (osc (-(Real.log (nu α p))) t * osc (Real.log (nu α q)) t) := by ring
    _ = ((ampAf α T p * ampBf α T q : ℝ) : ℂ) * osc (phase α p q) t := by
        rw [osc_add, show (-(Real.log (nu α p)) + Real.log (nu α q))
          = phase α p q by simp only [phase]; ring]
        push_cast
        ring

/-- `A` as a sum over the long box. -/
lemma A_eq_sum {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (t : ℝ) :
    A α T t = ∑ p ∈ pairBox α (cutX T),
      (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) * (Phi (nu α p / cutN T) : ℂ) := by
  unfold A
  exact DP_extend hα (cutN_pos (by linarith)) (cutN_le_cutX' hT)

/-- `B` as a sum over the long box. -/
lemma B_eq_sum {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (t : ℝ) :
    B α T t = ∑ q ∈ pairBox α (cutX T),
      (((nu α q : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))) *
        ((Phi (nu α q / cutX T) - Phi (nu α q / cutN T) : ℝ) : ℂ) := by
  unfold B
  rw [DP_eq_sum, DP_extend (X := cutN T) (Y := cutX T) hα
    (cutN_pos (by linarith)) (cutN_le_cutX' hT), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  push_cast
  ring

/-- **The expansion of `AB`**: a double sum of amplitudes times `e^{i(log ν_q − log ν_p)t}`. -/
theorem AB_eq_sum {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (t : ℝ) :
    AB α T t = ∑ p ∈ pairBox α (cutX T), ∑ q ∈ pairBox α (cutX T),
      ((ampAf α T p * ampBf α T q : ℝ) : ℂ) * osc (phase α p q) t := by
  unfold AB
  rw [A_eq_sum hα hT t, B_eq_sum hα hT t, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact termA_mul_conj_termB hα T p q t

/-- The same expansion, flattened to a single finite sum over the product index set. -/
theorem AB_eq_prod_sum {α T : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (t : ℝ) :
    AB α T t = ∑ i ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
      ((ampAf α T i.1 * ampBf α T i.2 : ℝ) : ℂ) * osc (phase α i.1 i.2) t := by
  rw [AB_eq_sum hα hT t, Finset.sum_product]

/-! ## 4. The identity (i): the σ-smoothed integral *is* the double sum of `σ̂` -/

/-- **The identity behind (16).**

`(1/T)∫_{T(1-θ)}^{T(2+θ)} σ_θ(t/T) A conj(B) dt
  = ∑_{p,q} ampA p · ampB q · σ̂_θ(T log(ν_q/ν_p))`.

The `1/T` cancels against the `T` in `integral_sigmaC_mul_osc_eq`. -/
theorem integral_AB_eq_sum {α T θ : ℝ} (hα : 0 < α) (hT : 3 ≤ T) :
    (1 / T) * ∫ t in (T * (1 - θ))..(T * (2 + θ)), sigmaC θ (t / T) * AB α T t
      = ∑ p ∈ pairBox α (cutX T), ∑ q ∈ pairBox α (cutX T),
          ((ampAf α T p * ampBf α T q : ℝ) : ℂ) * sigmaHat θ (T * phase α p q) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hpt : ∀ t : ℝ, sigmaC θ (t / T) * AB α T t
      = sigmaC θ (t / T) * (∑ i ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
          ((ampAf α T i.1 * ampBf α T i.2 : ℝ) : ℂ) * osc (phase α i.1 i.2) t) := by
    intro t
    rw [AB_eq_prod_sum hα hT t]
  rw [funext hpt]
  rw [integral_sigmaC_mul_finset ((pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)))
    (fun i => ((ampAf α T i.1 * ampBf α T i.2 : ℝ) : ℂ)) (fun i => phase α i.1 i.2) hT0]
  rw [Finset.mul_sum]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hTne : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hT0)
  field_simp

/-! ## 5. Elementary counting: `#{p : ν_p ≤ Y}` -/

/-- Telescoping logarithmic sum:
`∑_{a<A} log((a+α+2)/(a+α+1)) = log(A+α+1) - log(α+1)`. -/
lemma telescope_log {α : ℝ} (hα : 0 < α) (A : ℕ) :
    ∑ a ∈ Finset.range A, Real.log (((a : ℝ) + α + 2) / ((a : ℝ) + α + 1))
      = Real.log ((A : ℝ) + α + 1) - Real.log (α + 1) := by
  induction A with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : Real.log ((((n : ℕ) : ℝ) + α + 2) / (((n : ℕ) : ℝ) + α + 1))
        = Real.log ((n : ℝ) + α + 2) - Real.log ((n : ℝ) + α + 1) :=
      Real.log_div (by positivity) (by positivity)
    rw [hstep]
    push_cast
    ring_nf

/-- `∑_{a ≤ A} 1/(a+α) ≤ 1/α + 4 log(A + α + 2)`. -/
lemma sum_inv_shift_le {α : ℝ} (hα : 0 < α) (A : ℕ) :
    ∑ a ∈ Finset.range (A + 1), 1 / ((a : ℝ) + α)
      ≤ 1 / α + 4 * Real.log ((A : ℝ) + α + 2) := by
  rw [Finset.sum_range_succ']
  push_cast
  simp only [Nat.cast_zero, zero_add]
  have hstep : ∀ a : ℕ, 1 / ((a : ℝ) + 1 + α)
      ≤ 4 * Real.log (((a : ℝ) + α + 2) / ((a : ℝ) + α + 1)) := by
    intro a
    have hpos1 : 0 < (a : ℝ) + α + 1 := by positivity
    have h1 : 1 ≤ ((a : ℝ) + α + 2) / ((a : ℝ) + α + 1) := by
      rw [le_div_iff₀ hpos1]; linarith
    have h2 : ((a : ℝ) + α + 2) / ((a : ℝ) + α + 1) ≤ 2 := by
      rw [div_le_iff₀ hpos1]; linarith
    have hlog := (log_bounds_of_one_le h1 h2).1
    have hrw : ((a : ℝ) + α + 2) / ((a : ℝ) + α + 1) - 1
        = 1 / ((a : ℝ) + α + 1) := by
      field_simp; ring
    rw [hrw] at hlog
    have hmain : 1 / ((a : ℝ) + α + 1)
        ≤ 4 * Real.log (((a : ℝ) + α + 2) / ((a : ℝ) + α + 1)) := by
      nlinarith [hlog]
    rw [show ((a : ℝ) + 1 + α) = ((a : ℝ) + α + 1) by ring]
    exact hmain
  have hsum : ∑ a ∈ Finset.range A, 1 / ((a : ℝ) + 1 + α)
      ≤ 4 * (Real.log ((A : ℝ) + α + 1) - Real.log (α + 1)) := by
    have h := Finset.sum_le_sum (fun a (_ : a ∈ Finset.range A) => hstep a)
    rw [← Finset.mul_sum, telescope_log hα A] at h
    exact h
  have hmono : Real.log (α + 1) ≤ Real.log ((A : ℝ) + α + 2) := by
    apply Real.log_le_log (by linarith)
    have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    linarith
  have hmono2 : Real.log ((A : ℝ) + α + 1) ≤ Real.log ((A : ℝ) + α + 2) := by
    apply Real.log_le_log (by positivity)
    linarith
  have hlog0 : 0 ≤ Real.log (α + 1) := Real.log_nonneg (by linarith)
  linarith

/-! ## 5b. Counting naturals in a short window -/

/-- A set of naturals whose `α(k+α)` all lie in an interval of length `2c` has at most
`⌊2c/α⌋+1` elements. -/
lemma card_int_window {μ c α : ℝ} (hα : 0 < α) (M : ℕ) :
    ((Finset.range M).filter (fun k : ℕ => |α * ((k : ℝ) + α) - μ| < c)).card
      ≤ ⌊2 * c / α⌋₊ + 1 := by
  classical
  set T := (Finset.range M).filter (fun k : ℕ => |α * ((k : ℝ) + α) - μ| < c) with hT
  rcases T.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp
  · set m := T.min' hne with hmdef
    have hm : m ∈ T := Finset.min'_mem T hne
    have hmin : ∀ k ∈ T, m ≤ k := fun k hk => Finset.min'_le T k hk
    have hmem : ∀ k ∈ T, |α * ((k : ℝ) + α) - μ| < c := by
      intro k hk
      rw [hT, Finset.mem_filter] at hk
      exact hk.2
    have hstep : ∀ k ∈ T, k ≤ m + ⌊2 * c / α⌋₊ := by
      intro k hk
      have h1 := hmem k hk
      have h2 := hmem m hm
      have habs : |α * ((k : ℝ) + α) - α * ((m : ℝ) + α)| < 2 * c := by
        have h3 : α * ((k : ℝ) + α) - α * ((m : ℝ) + α)
            = (α * ((k : ℝ) + α) - μ) - (α * ((m : ℝ) + α) - μ) := by ring
        rw [h3]
        calc |_ - _| ≤ |α * ((k : ℝ) + α) - μ| + |α * ((m : ℝ) + α) - μ| := abs_sub _ _
          _ < c + c := by linarith
          _ = 2 * c := by ring
      have hkey : α * ((k : ℝ) - (m : ℝ)) < 2 * c := by
        have h4 : α * ((k : ℝ) + α) - α * ((m : ℝ) + α) = α * ((k : ℝ) - (m : ℝ)) := by ring
        rw [h4] at habs
        have h5 : 0 ≤ α * ((k : ℝ) - (m : ℝ)) := by
          have : (0 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
            have : m ≤ k := hmin k hk
            have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast ‹m ≤ k›
            linarith
          positivity
        rwa [abs_of_nonneg h5] at habs
      have h6 : ((k : ℝ) - (m : ℝ)) < 2 * c / α :=
        (lt_div_iff₀ hα).mpr (by linarith [hkey])
      have h7 : ((k - m : ℕ) : ℝ) < 2 * c / α := by
        rw [Nat.cast_sub (hmin k hk)]
        exact h6
      have h8 : k - m ≤ ⌊2 * c / α⌋₊ := Nat.le_floor h7.le
      omega
    have hsub : T ⊆ Finset.Icc m (m + ⌊2 * c / α⌋₊) := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨hmin k hk, hstep k hk⟩
    calc T.card ≤ (Finset.Icc m (m + ⌊2 * c / α⌋₊)).card := Finset.card_le_card hsub
      _ = ⌊2 * c / α⌋₊ + 1 := by rw [Nat.card_Icc]; omega


/-! ## 6. Support, amplitude bounds, and the decay forms -/

lemma ampAf_nonneg {α : ℝ} (hα : 0 < α) (T : ℝ) (p : ℕ × ℕ) : 0 ≤ ampAf α T p :=
  mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (nu_pos hα p) _)) (Phi_nonneg _)

lemma ampAf_le {α : ℝ} (hα : 0 < α) (T : ℝ) (p : ℕ × ℕ) :
    ampAf α T p ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := by
  unfold ampAf
  have h : 0 < (nu α p) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (nu_pos hα p) _
  have h2 := Phi_le_one (nu α p / cutN T)
  have h3 := Phi_nonneg (nu α p / cutN T)
  nlinarith

lemma abs_ampBf_le {α : ℝ} (hα : 0 < α) (T : ℝ) (p : ℕ × ℕ) :
    |ampBf α T p| ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := by
  unfold ampBf
  have h : 0 < (nu α p) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (nu_pos hα p) _
  have h1 := Phi_nonneg (nu α p / cutX T)
  have h2 := Phi_le_one (nu α p / cutX T)
  have h3 := Phi_nonneg (nu α p / cutN T)
  have h4 := Phi_le_one (nu α p / cutN T)
  rw [abs_mul, abs_of_pos h]
  have hb : |Phi (nu α p / cutX T) - Phi (nu α p / cutN T)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

/-- `Φ(ν_p/N) = 0` once `ν_p ≥ 2N`: the support of `A`. -/
lemma ampAf_eq_zero_of_support {α T : ℝ} (hN : 0 < cutN T) {p : ℕ × ℕ}
    (h : 2 * cutN T ≤ nu α p) : ampAf α T p = 0 := by
  unfold ampAf
  have h2 : 2 ≤ nu α p / cutN T := by
    rw [le_div_iff₀ hN]; linarith
  rw [Phi_eq_zero h2, mul_zero]

/-- `B` vanishes below `N/2` (both `Φ`'s equal `1`). -/
lemma ampBf_eq_zero_of_le {α T : ℝ} (hN : 0 < cutN T) (hX : cutN T ≤ cutX T) {p : ℕ × ℕ}
    (h : nu α p ≤ cutN T / 2) : ampBf α T p = 0 := by
  unfold ampBf
  have hN2 : nu α p / cutN T ≤ 1 := by
    rw [div_le_one hN]; linarith
  have hX2 : nu α p / cutX T ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le hN hX)]
    linarith
  rw [Phi_eq_one' hX2, Phi_eq_one' hN2, sub_self, mul_zero]

/-- `B` vanishes above `2X` (both `Φ`'s equal `0`). -/
lemma ampBf_eq_zero_of_ge {α T : ℝ} (hN : 0 < cutN T) (hX : cutN T ≤ cutX T) {p : ℕ × ℕ}
    (h : 2 * cutX T ≤ nu α p) : ampBf α T p = 0 := by
  unfold ampBf
  have hX0 : 0 < cutX T := lt_of_lt_of_le hN hX
  have h2 : 2 ≤ nu α p / cutX T := by
    rw [le_div_iff₀ hX0]; linarith
  have h2' : 2 ≤ nu α p / cutN T := by
    rw [le_div_iff₀ hN]; linarith
  rw [Phi_eq_zero h2, Phi_eq_zero h2', sub_self, mul_zero]

/-- The two decay forms of `SigmaToolkit`, exported under the names used below. -/
theorem decay_glob {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ‖sigmaHat θ ξ‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_sigmaHat_decay θ hθ 0
  exact ⟨C, hC, fun ξ => by simpa using h ξ⟩

theorem decay_near (θ : ℝ) (hθ : 0 < θ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν μ T : ℝ}, 0 < μ → 0 < T → (1 : ℝ) / 2 ≤ ν / μ → ν / μ ≤ 2 →
      ‖sigmaHat θ (T * Real.log (ν / μ))‖ ≤ C / (1 + (1 / 2) * (T * |ν - μ| / μ)) ^ k :=
  sigmaHat_decay_log_ratio θ hθ k

theorem decay_far (θ : ℝ) (hθ : 0 < θ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν μ T : ℝ}, 0 < T → 1 ≤ T * |Real.log (ν / μ)| →
      ‖sigmaHat θ (T * Real.log (ν / μ))‖ ≤ C / (T * |Real.log (ν / μ)|) ^ k :=
  sigmaHat_decay_far θ hθ k

/-- Off the near window `[1/2,2]` the decay argument is at least `T·log 2`. -/
theorem abs_log_ge_of_not_near {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (h : ¬((1 : ℝ) / 2 ≤ ν / μ ∧ ν / μ ≤ 2)) :
    Real.log 2 ≤ |Real.log (ν / μ)| := by
  have hr : 0 < ν / μ := div_pos hν hμ
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases not_and_or.mp h with h1 | h1
  · rw [not_le] at h1
    have h2 : Real.log (ν / μ) ≤ Real.log (1 / 2) := Real.log_le_log hr (le_of_lt h1)
    rw [show Real.log (1 / 2) = -Real.log 2 by
      rw [show (1:ℝ)/2 = 2⁻¹ by norm_num, Real.log_inv]] at h2
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [not_le] at h1
    have h2 : Real.log 2 ≤ Real.log (ν / μ) := Real.log_le_log (by norm_num) (le_of_lt h1)
    rw [abs_of_nonneg (by linarith)]
    exact h2



/-! ## 7. The paper's steps (ii) and (iii): the triangle inequality and the near amplitude -/

/-- **Step (ii).**  The σ-smoothed integral is bounded by the double sum of `σ̂` values with the
amplitudes in absolute value.  This is the starting point of every estimate of (16). -/
theorem norm_integral_le_sum {α T θ : ℝ} (hα : 0 < α) (hT : 3 ≤ T) :
    ‖(1 / T) * ∫ t in (T * (1 - θ))..(T * (2 + θ)), sigmaC θ (t / T) * AB α T t‖
      ≤ ∑ p ∈ pairBox α (cutX T), ∑ q ∈ pairBox α (cutX T),
          |ampAf α T p| * |ampBf α T q| * ‖sigmaHat θ (T * phase α p q)‖ := by
  rw [integral_AB_eq_sum hα hT]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun p _ => ?_
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]

/-- **Step (iii).**  On the near window `ν_q/ν_p ∈ [1/2,2]` with `ν_q > N/2`, the product of the
two amplitudes is at most `2√2/N`. -/
theorem near_amplitude_le {α T : ℝ} (hα : 0 < α) {p q : ℕ × ℕ}
    (hN : 0 < cutN T) (hq : cutN T / 2 < nu α q)
    (hr2 : nu α q / nu α p ≤ 2) :
    ampAf α T p * ampBf α T q ≤ 2 * Real.sqrt 2 / cutN T := by
  have hp := nu_pos hα p
  have hqpos := nu_pos hα q
  have hp4 : cutN T / 4 < nu α p := by
    rw [div_le_iff₀ hp] at hr2
    linarith
  have hkey : (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α q) ^ (-(1 / 2 : ℝ))
      ≤ 2 * Real.sqrt 2 / cutN T := by
    rw [← Real.mul_rpow (le_of_lt hp) (le_of_lt hqpos)]
    have hprod : (cutN T * cutN T) / 8 ≤ nu α p * nu α q := by nlinarith
    have h1 : (nu α p * nu α q) ^ (-(1 / 2 : ℝ))
        ≤ ((cutN T * cutN T) / 8) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hprod (by norm_num)
    have h2 : ((cutN T * cutN T) / 8) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt 2 / cutN T := by
      have hs : 0 < cutN T / (2 * Real.sqrt 2) := by positivity
      have hsq : (cutN T * cutN T) / 8 = (cutN T / (2 * Real.sqrt 2)) ^ 2 := by
        field_simp
        ring_nf
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hsq, Real.rpow_neg (le_of_lt (by positivity : (0:ℝ) < (cutN T / (2 * Real.sqrt 2)) ^ 2)),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (le_of_lt hs), inv_div]
    linarith
  calc ampAf α T p * ampBf α T q ≤ |ampAf α T p * ampBf α T q| := le_abs_self _
    _ = |ampAf α T p| * |ampBf α T q| := abs_mul _ _
    _ ≤ (nu α p) ^ (-(1 / 2 : ℝ)) * (nu α q) ^ (-(1 / 2 : ℝ)) := by
        refine mul_le_mul ?_ (abs_ampBf_le hα T q) (abs_nonneg _)
          (le_of_lt (Real.rpow_pos_of_pos hp _))
        calc |ampAf α T p| = ampAf α T p := abs_of_nonneg (ampAf_nonneg hα T p)
          _ ≤ (nu α p) ^ (-(1 / 2 : ℝ)) := ampAf_le hα T p
    _ ≤ 2 * Real.sqrt 2 / cutN T := hkey


/-! ## 5d. The geometric majorant that turns the decay into a layer cake -/

/-- **The dyadic layer majorant.**  For `r ≥ 0` and `k ≥ 1`, and for any `J` with `r < 2^{J+1}`,

`1/(1+r)^k ≤ 2^k · ∑_{j ≤ J} 2^{−kj} · 1{r < 2^{j+1}}`.

This is the single inequality behind the paper's "performing a layer cake decomposition": it lets
`∑_{p,q} ‖σ̂_θ(T log(ν_q/ν_p))‖` be replaced by `∑_j 2^{−kj} #{|Δ| < c_j}` with **no** partition of
the index set (the layers are counted by nested sets, so no disjointness is needed). -/
theorem geom_majorant {r : ℝ} (hr : 0 ≤ r) {J : ℕ} (hJ : r < 2 ^ (J + 1)) (k : ℕ) :
    1 / (1 + r) ^ k ≤
      2 ^ k * ∑ j ∈ Finset.range (J + 1),
        (1 / (2 : ℝ) ^ (k * j)) * (if r < 2 ^ (j + 1) then (1 : ℝ) else 0) := by
  classical
  have hne : ∃ j : ℕ, r < 2 ^ (j + 1) := ⟨J, hJ⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, r < 2 ^ (m + 1) ∧ ∀ j, r < 2 ^ (j + 1) → m ≤ j := by
    refine ⟨Nat.find hne, Nat.find_spec hne, fun j hj => ?_⟩
    by_contra h
    push_neg at h
    exact Nat.find_min hne h hj
  set S := ∑ j ∈ Finset.range (J + 1),
      (1 / (2 : ℝ) ^ (k * j)) * (if r < 2 ^ (j + 1) then (1 : ℝ) else 0) with hS
  have hterm : ∀ j ∈ Finset.range (J + 1),
      0 ≤ (1 / (2 : ℝ) ^ (k * j)) * (if r < 2 ^ (j + 1) then (1 : ℝ) else 0) := by
    intro j _
    have h1 : (0:ℝ) < (2:ℝ) ^ (k * j) := by positivity
    split_ifs <;> positivity
  have hmJ : m ≤ J := hmin J hJ
  have hmem : m ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmJ)
  have hsingle : (1 / (2 : ℝ) ^ (k * m)) ≤ S := by
    have h1 := Finset.single_le_sum hterm hmem
    rw [hS]
    have h2 : (1 / (2 : ℝ) ^ (k * m)) * (if r < 2 ^ (m + 1) then (1 : ℝ) else 0)
        = 1 / (2 : ℝ) ^ (k * m) := by rw [if_pos hm, mul_one]
    rw [← h2]
    exact h1
  have hpow : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · -- `m = 0`: the sum contains `j = 0`
    subst h0
    have h2 : 1 / (1 + r) ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    have h3 : (1 / (2 : ℝ) ^ (k * 0)) ≤ S := hsingle
    simp only [Nat.mul_zero, pow_zero, div_one] at h3
    nlinarith
  · -- `m ≥ 1`: `2^m ≤ r`, so `2^{km} ≤ (1+r)^k`
    have hprev : ¬ (r < 2 ^ ((m - 1) + 1)) := by
      intro h
      have := hmin (m - 1) h
      omega
    have h2m : (2:ℝ) ^ m ≤ r := by
      have : ((m - 1) + 1) = m := by omega
      rw [this] at hprev
      push_neg at hprev
      exact hprev
    have h2mr : (2:ℝ) ^ m ≤ 1 + r := by linarith
    have hkey : (2:ℝ) ^ (k * m) ≤ (1 + r) ^ k := by
      rw [mul_comm k m, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h2mr k
    have h2pos : (0:ℝ) < (2:ℝ) ^ (k * m) := by positivity
    have h4 : 1 / (1 + r) ^ k ≤ 1 / (2 : ℝ) ^ (k * m) := by
      apply one_div_le_one_div_of_le h2pos hkey
    have h5 : 2 ^ k * (1 / (2 : ℝ) ^ (k * m)) = 2 ^ k / (2 : ℝ) ^ (k * m) := by ring
    have h6 : 1 / (2 : ℝ) ^ (k * m) ≤ 2 ^ k * S := by
      calc 1 / (2 : ℝ) ^ (k * m) = 1 * (1 / (2 : ℝ) ^ (k * m)) := (one_mul _).symm
        _ ≤ 2 ^ k * (1 / (2 : ℝ) ^ (k * m)) := by
            apply mul_le_mul_of_nonneg_right hpow (by positivity)
        _ ≤ 2 ^ k * S := mul_le_mul_of_nonneg_left hsingle (by positivity)
    linarith

end D4

#print axioms D4.integral_AB_eq_sum
#print axioms D4.AB_eq_sum
#print axioms D4.lemma7Hyp_of_full
#print axioms D4.sum_inv_shift_le
#print axioms D4.card_int_window
#print axioms D4.geom_majorant
#print axioms D4.norm_integral_le_sum
#print axioms D4.lemma7Full_of_shifted
#print axioms D4.lemma7Full_of_dioph
#print axioms D4.near_amplitude_le
#print axioms D4.near_amplitude_le

#print axioms D4.abs_log_ge_of_not_near
#print axioms D4.decay_far

