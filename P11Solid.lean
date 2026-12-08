import P11Data
import NearWindow
import Lemma7Tool

open MeasureTheory intervalIntegral Filter
open scoped ContDiff
noncomputable section

namespace D4

/-!
# Elementary inputs for `p11Data`'s near/far conjuncts

Slicing / harmonic / log-comparison lemmas consumed by the near and far conjuncts.
-/

/-! ## 1. Monotonicity of `lem7Count` in the width -/

lemma mem_nearSet_of_mem {α U c c' : ℝ} {N : ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)}
    (h : q ∈ Uncapped.nearSet α U c N) (hc : c ≤ c') :
    q ∈ Uncapped.nearSet α U c' N := by
  rw [Uncapped.mem_nearSet] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, lt_of_lt_of_le h6 hc⟩

theorem lem7Count_mono_c {α U c c' : ℝ} (h : c ≤ c') :
    lem7Count α U c ≤ lem7Count α U c' := by
  rw [Uncapped.lem7Count_eq_nearSet, Uncapped.lem7Count_eq_nearSet]
  exact Finset.card_le_card fun q hq => mem_nearSet_of_mem hq h

theorem lem7Count_nonneg (α U c : ℝ) : 0 ≤ (lem7Count α U c : ℝ) := Nat.cast_nonneg _

/-! ## 2. The hyperbola count over a full pair box -/

lemma coord_le_of_nu_le {α : ℝ} (hα : 0 < α) {Y : ℝ} {p : ℕ × ℕ} (h : nu α p ≤ Y) :
    p.1 ≤ ⌊Y / α⌋₊ ∧ p.2 ≤ ⌊Y / α⌋₊ := by
  have h1 : 0 < nstar α p.1 := nstar_pos hα p.1
  have h2 : 0 < nstar α p.2 := nstar_pos hα p.2
  have h3 : α ≤ nstar α p.1 := by unfold nstar; linarith
  have h4 : α ≤ nstar α p.2 := by unfold nstar; linarith
  have hc1 : nstar α p.1 ≤ Y / α := by
    rw [le_div_iff₀ hα]
    calc nstar α p.1 * α ≤ nstar α p.1 * nstar α p.2 := by
          exact mul_le_mul_of_nonneg_left h4 (le_of_lt h1)
      _ = nu α p := rfl
      _ ≤ Y := h
  have hc2 : nstar α p.2 ≤ Y / α := by
    rw [le_div_iff₀ hα]
    calc nstar α p.2 * α ≤ nstar α p.2 * nstar α p.1 := by
          exact mul_le_mul_of_nonneg_left h3 (le_of_lt h2)
      _ = nu α p := by rw [nu, mul_comm]
      _ ≤ Y := h
  refine ⟨?_, ?_⟩
  · refine Nat.le_floor ?_
    have h5 : (p.1 : ℝ) + α ≤ Y / α := hc1
    linarith
  · refine Nat.le_floor ?_
    have h5 : (p.2 : ℝ) + α ≤ Y / α := hc2
    linarith

lemma fiber_card_le {α : ℝ} (hα : 0 < α) {Y : ℝ} (hY : 0 ≤ Y) (A M : ℕ)
    (a : ℕ) :
    ((((Finset.range (A + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p : ℕ × ℕ => nu α p ≤ Y)).filter (fun p => p.1 = a)).card : ℝ)
      ≤ Y / ((a : ℝ) + α) + 1 := by
  classical
  set S := ((Finset.range (A + 1) ×ˢ Finset.range (M + 1)).filter
    (fun p : ℕ × ℕ => nu α p ≤ Y)) with hS
  have hsub : S.filter (fun p => p.1 = a) ⊆
      (Finset.range (⌊Y / ((a : ℝ) + α)⌋₊ + 1)).image (fun b => (a, b)) := by
    intro p hp
    obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hpY⟩ := Finset.mem_filter.mp hpS
    have hpos : 0 < (a : ℝ) + α := by positivity
    have hprod : ((a : ℝ) + α) * ((p.2 : ℝ) + α) ≤ Y := by
      rw [← hp1]
      simpa [nu, nstar] using hpY
    have hle : (p.2 : ℝ) + α ≤ Y / ((a : ℝ) + α) := by
      rw [le_div_iff₀ hpos]; linarith
    have hb : p.2 ≤ ⌊Y / ((a : ℝ) + α)⌋₊ := by
      refine Nat.le_floor ?_
      have h6 : (p.2 : ℝ) ≤ Y / ((a : ℝ) + α) := by linarith
      simpa using h6
    refine Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hb)
    · exact Prod.ext hp1.symm rfl
  have hcard : (S.filter (fun p => p.1 = a)).card ≤ ⌊Y / ((a : ℝ) + α)⌋₊ + 1 := by
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy)]
    simp
  have h2 : (⌊Y / ((a : ℝ) + α)⌋₊ : ℝ) ≤ Y / ((a : ℝ) + α) :=
    Nat.floor_le (by positivity)
  have h3 : ((S.filter (fun p => p.1 = a)).card : ℝ) ≤ (⌊Y / ((a : ℝ) + α)⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith

theorem card_nu_le_box {α : ℝ} (hα : 0 < α) {Y : ℝ} (hY : 0 ≤ Y) (A M : ℕ) :
    (((Finset.range (A + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p : ℕ × ℕ => nu α p ≤ Y)).card : ℝ)
      ≤ Y * (1 / α + 4 * Real.log ((A : ℝ) + α + 2)) + ((A : ℝ) + 1) := by
  classical
  set S := ((Finset.range (A + 1) ×ˢ Finset.range (M + 1)).filter
    (fun p : ℕ × ℕ => nu α p ≤ Y)) with hS
  have hdecomp : (S.card : ℝ) = ∑ a ∈ Finset.range (A + 1),
      ((S.filter (fun p => p.1 = a)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := (fun p : ℕ × ℕ => p.1))
      (t := Finset.range (A + 1))]
    · push_cast; rfl
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [hdecomp]
  have hsum1 : ∑ a ∈ Finset.range (A + 1), Y / ((a : ℝ) + α)
      = Y * ∑ a ∈ Finset.range (A + 1), (1 : ℝ) / ((a : ℝ) + α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_one_div]
  have hsum2 : ∑ a ∈ Finset.range (A + 1), (1 : ℝ) / ((a : ℝ) + α)
      ≤ 1 / α + 4 * Real.log ((A : ℝ) + α + 2) := sum_inv_shift_le hα A
  calc ∑ a ∈ Finset.range (A + 1), ((S.filter (fun p => p.1 = a)).card : ℝ)
      ≤ ∑ a ∈ Finset.range (A + 1), (Y / ((a : ℝ) + α) + 1) :=
        Finset.sum_le_sum fun a _ => fiber_card_le hα hY A M a
    _ = Y * ∑ a ∈ Finset.range (A + 1), (1 : ℝ) / ((a : ℝ) + α) + ((A : ℝ) + 1) := by
        rw [Finset.sum_add_distrib, hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Y * (1 / α + 4 * Real.log ((A : ℝ) + α + 2)) + ((A : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hsum2 hY
        linarith

theorem card_nu_le {α Y X : ℝ} (hα : 0 < α) (hY : 0 ≤ Y) :
    (((pairBox α X).filter (fun p : ℕ × ℕ => nu α p ≤ Y)).card : ℝ)
      ≤ Y * (1 / α + 4 * Real.log ((⌊Y / α⌋₊ : ℝ) + α + 2)) + ((⌊Y / α⌋₊ : ℝ) + 1) := by
  classical
  set A := ⌊Y / α⌋₊ with hA
  set S := (pairBox α X).filter (fun p : ℕ × ℕ => nu α p ≤ Y) with hS
  have hsub : S ⊆ (Finset.range (A + 1) ×ˢ Finset.range (A + 1)).filter
      (fun p : ℕ × ℕ => nu α p ≤ Y) := by
    intro p hp
    obtain ⟨-, hpY⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := coord_le_of_nu_le hα hpY
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpY⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h1)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h2)
  calc (S.card : ℝ) ≤ (((Finset.range (A + 1) ×ˢ Finset.range (A + 1)).filter
        (fun p : ℕ × ℕ => nu α p ≤ Y)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ Y * (1 / α + 4 * Real.log ((A : ℝ) + α + 2)) + ((A : ℝ) + 1) :=
        card_nu_le_box hα hY A A

/-! ## 3. Comparison of `log`-differences with differences -/

/-- For positive `x y`, `|log x - log y|` is between `|x-y|/max x y` and `|x-y|/min x y`. -/
theorem log_sub_log_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x - y| / max x y ≤ |Real.log x - Real.log y| ∧
      |Real.log x - Real.log y| ≤ |x - y| / min x y := by
  have key : forall a b : ℝ, 0 < a -> 0 < b -> b <= a ->
      |a - b| / a <= |Real.log a - Real.log b| ∧
        |Real.log a - Real.log b| <= |a - b| / b := by
    intro a b ha hb hba
    have habs : |a - b| = a - b := abs_of_nonneg (by linarith)
    have hquot : 0 < a / b := by positivity
    have h1 : Real.log a - Real.log b = Real.log (a / b) := by
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
    have hlow : 1 - (a / b)⁻¹ <= Real.log (a / b) := Real.one_sub_inv_le_log_of_pos hquot
    have hup : Real.log (a / b) <= a / b - 1 := Real.log_le_sub_one_of_pos hquot
    have hinv : (a / b)⁻¹ = b / a := inv_div a b
    rw [hinv] at hlow
    have e1 : 1 - b / a = (a - b) / a := by field_simp
    have e2 : a / b - 1 = (a - b) / b := by field_simp
    rw [e1] at hlow
    rw [e2] at hup
    have hlognn : 0 <= Real.log (a / b) := Real.log_nonneg (by
      rw [le_div_iff₀ hb]; linarith)
    rw [h1, habs, abs_of_nonneg hlognn]
    exact ⟨hlow, hup⟩
  rcases le_total y x with hxy | hxy
  · have h := key x y hx hy hxy
    rw [max_eq_left hxy, min_eq_right hxy]
    exact h
  · have h := key y x hy hx hxy
    rw [max_eq_right hxy, min_eq_left hxy, abs_sub_comm x y,
      abs_sub_comm (Real.log x) (Real.log y)]
    exact h

/-! ## 4. The dyadic layer majorant -/

/-- **Layer cake.**  For `x p ≥ c > 0` bounded by `2^(K+1) c`, `x^{-3}` is dominated by the
dyadic layers `(2^k c)^{-3} · 1{x < 2^(k+1) c}`. -/
theorem sum_inv_cube_le_layers {ι : Type*} (T : Finset ι) (x : ι → ℝ) {c : ℝ} (hc : 0 < c)
    {K : ℕ} (hx1 : ∀ p ∈ T, c ≤ x p) (hx2 : ∀ p ∈ T, x p < (2 : ℝ) ^ (K + 1) * c) :
    ∑ p ∈ T, (x p) ^ (-3 : ℤ)
      ≤ ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ k * c) ^ (-3 : ℤ) *
          (((T.filter (fun p => x p < (2 : ℝ) ^ (k + 1) * c)).card : ℕ) : ℝ) := by
  classical
  have hpos : ∀ k : ℕ, (0:ℝ) < (2:ℝ) ^ k * c := fun k => by positivity
  have hpoint : ∀ p ∈ T, (x p) ^ (-3 : ℤ) ≤
      ∑ k ∈ Finset.range (K + 1),
        ((2 : ℝ) ^ k * c) ^ (-3 : ℤ) * (if x p < (2 : ℝ) ^ (k + 1) * c then (1:ℝ) else 0) := by
    intro p hp
    have hex : ∃ k : ℕ, x p < (2 : ℝ) ^ (k + 1) * c := ⟨K, hx2 p hp⟩
    set m := Nat.find hex with hm
    have hmK : m ≤ K := by
      have := Nat.find_min' hex (hx2 p hp)
      exact this
    have hmem : m ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmK)
    have h2mc : (2 : ℝ) ^ m * c ≤ x p := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos'
      · rw [h0, pow_zero, one_mul]; exact hx1 p hp
      · have hprev : ¬ (x p < (2 : ℝ) ^ ((m - 1) + 1) * c) := Nat.find_min hex (by omega)
        have : ((m - 1) + 1) = m := by omega
        rw [this] at hprev
        exact not_lt.mp hprev
    have hterm : ((2 : ℝ) ^ m * c) ^ (-3 : ℤ) ≤
        ∑ k ∈ Finset.range (K + 1),
          ((2 : ℝ) ^ k * c) ^ (-3 : ℤ) * (if x p < (2 : ℝ) ^ (k + 1) * c then (1:ℝ) else 0) := by
      have hsingle := Finset.single_le_sum
        (f := fun k => ((2 : ℝ) ^ k * c) ^ (-3 : ℤ) *
          (if x p < (2 : ℝ) ^ (k + 1) * c then (1:ℝ) else 0))
        (fun k _ => by positivity) hmem
      have hone : ((2 : ℝ) ^ m * c) ^ (-3 : ℤ) *
          (if x p < (2 : ℝ) ^ (m + 1) * c then (1:ℝ) else 0)
          = ((2 : ℝ) ^ m * c) ^ (-3 : ℤ) := by
        rw [if_pos (Nat.find_spec hex), mul_one]
      rw [← hone]
      exact hsingle
    refine le_trans ?_ hterm
    have h3 : ((2 : ℝ) ^ m * c) ^ (3:ℕ) ≤ (x p) ^ (3:ℕ) :=
      pow_le_pow_left₀ (le_of_lt (hpos m)) h2mc 3
    have hkey : ((x p) ^ 3)⁻¹ ≤ (((2 : ℝ) ^ m * c) ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    simpa [zpow_neg] using hkey
  calc ∑ p ∈ T, (x p) ^ (-3 : ℤ)
      ≤ ∑ p ∈ T, ∑ k ∈ Finset.range (K + 1),
          ((2 : ℝ) ^ k * c) ^ (-3 : ℤ) *
            (if x p < (2 : ℝ) ^ (k + 1) * c then (1:ℝ) else 0) :=
        Finset.sum_le_sum hpoint
    _ = ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ k * c) ^ (-3 : ℤ) *
          (((T.filter (fun p => x p < (2 : ℝ) ^ (k + 1) * c)).card : ℕ) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcf : ((T.filter (fun p => x p < (2 : ℝ) ^ (k + 1) * c)).card : ℝ)
            = ∑ p ∈ T, (if x p < (2 : ℝ) ^ (k + 1) * c then (1:ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          rfl
        rw [← Finset.mul_sum, hcf, Finset.mul_sum]

end D4

namespace D4

/-! ## 2. The counting set of the near window -/

/-- All pairs of the box that can carry near-window mass. -/
noncomputable def nearSetP (α T s : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((pairBox α (cutX T)) ×ˢ (pairBox α (cutX T))).filter
    (fun z => |T * phase α z.1 z.2| ≤ s ∧ nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2)

lemma mem_nearSetP {α T s : ℝ} {z : (ℕ × ℕ) × (ℕ × ℕ)} :
    z ∈ nearSetP α T s ↔
      (z.1 ∈ pairBox α (cutX T) ∧ z.2 ∈ pairBox α (cutX T) ∧
        |T * phase α z.1 z.2| ≤ s ∧ nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2) := by
  simp only [nearSetP, Finset.mem_filter, Finset.mem_product]
  tauto

/-- **The near mass is at most `2√2/N` times the number of near-window pairs.** -/
theorem nearMass_le_card {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T)
    (hs2 : s / T ≤ Real.log 2) :
    nearMass (p11S α T) (p11w α T) (p11lam α T) T s
      ≤ 2 * Real.sqrt 2 / cutN T * ((nearSetP α T s).card : ℝ) := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have hN0 : (0 : ℝ) < cutN T := cutN_pos (by linarith)
  have hNX : cutN T ≤ cutX T := cutN_le_cutX' hT
  rw [nearMass]
  simp only [p11w, p11lam]
  rw [sum_p11S α T
    (fun z1 z2 => if |T * phase α z1 z2| ≤ s then ampAf α T z1 * ampBf α T z2 else 0)]
  have hpt : ∀ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
      (if |T * phase α z.1 z.2| ≤ s then ampAf α T z.1 * ampBf α T z.2 else 0)
        ≤ 2 * Real.sqrt 2 / cutN T *
            (if z ∈ nearSetP α T s then (1 : ℝ) else 0) := by
    intro z _
    by_cases h1 : |T * phase α z.1 z.2| ≤ s
    · rw [if_pos h1]
      by_cases h2 : nu α z.1 < 2 * cutN T
      · by_cases h3 : cutN T / 2 < nu α z.2
        · rw [if_pos (mem_nearSetP.mpr ⟨by
              obtain ⟨hzp, -⟩ := Finset.mem_product.mp ‹z ∈ _›
              exact hzp, by
              obtain ⟨-, hzq⟩ := Finset.mem_product.mp ‹z ∈ _›
              exact hzq, h1, h2, h3⟩), mul_one]
          have hr : nu α z.2 / nu α z.1 ≤ 2 := by
            have hl : Real.log (nu α z.2 / nu α z.1) = phase α z.1 z.2 := by
              rw [phase, Real.log_div (ne_of_gt (nu_pos hα z.2)) (ne_of_gt (nu_pos hα z.1))]
            have habs : |Real.log (nu α z.2 / nu α z.1)| ≤ s / T := by
              have h1' : |phase α z.1 z.2| * T ≤ s := by
                rw [← abs_of_pos hT0, ← abs_mul, mul_comm]
                exact h1
              rw [hl, le_div_iff₀ hT0]
              linarith
            calc nu α z.2 / nu α z.1 = Real.exp (Real.log (nu α z.2 / nu α z.1)) :=
                  (Real.exp_log (div_pos (nu_pos hα z.2) (nu_pos hα z.1))).symm
              _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (le_trans (abs_le.mp habs).2 hs2)
              _ = 2 := Real.exp_log (by norm_num)
          exact near_amplitude_le hα hN0 h3 hr
        · rw [if_neg (fun hc => h3 (mem_nearSetP.mp hc).2.2.2.2), mul_zero]
          rw [ampBf_eq_zero_of_le (p := z.2) hN0 hNX (not_lt.mp h3)]
          simp
      · rw [if_neg (fun hc => h2 (mem_nearSetP.mp hc).2.2.2.1), mul_zero]
        rw [ampAf_eq_zero_of_support (p := z.1) hN0 (not_lt.mp h2)]
        simp
    · rw [if_neg h1, if_neg (fun hc => h1 (mem_nearSetP.mp hc).2.2.1)]
      simp
  calc ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
        (if |T * phase α z.1 z.2| ≤ s then ampAf α T z.1 * ampBf α T z.2 else 0)
      ≤ ∑ z ∈ (pairBox α (cutX T)) ×ˢ (pairBox α (cutX T)),
          2 * Real.sqrt 2 / cutN T * (if z ∈ nearSetP α T s then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hpt
    _ = 2 * Real.sqrt 2 / cutN T * ((nearSetP α T s).card : ℝ) := by
        have hfilter : (pairBox α (cutX T) ×ˢ pairBox α (cutX T)).filter
            (fun z => z ∈ nearSetP α T s) = nearSetP α T s := by
          ext z
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_product.mpr
            ⟨(mem_nearSetP.mp h).1, (mem_nearSetP.mp h).2.1⟩, h⟩⟩
        have hsum : ∑ z ∈ (pairBox α (cutX T) ×ˢ pairBox α (cutX T)),
              (if z ∈ nearSetP α T s then (1:ℝ) else 0)
            = (((pairBox α (cutX T) ×ˢ pairBox α (cutX T)).filter
                (fun z => z ∈ nearSetP α T s)).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          rfl
        rw [← Finset.mul_sum, hsum, hfilter]


end D4

namespace D4

/-! ## 3. Basic consequences of membership in `nearSetP` -/

lemma nearSetP_ratio {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hs2 : s / T ≤ Real.log 2)
    {z : (ℕ × ℕ) × (ℕ × ℕ)} (hz : z ∈ nearSetP α T s) :
    nu α z.2 / nu α z.1 ≤ 2 ∧ nu α z.1 < 2 * cutN T ∧ cutN T / 2 < nu α z.2 := by
  obtain ⟨-, -, h1, h2, h3⟩ := mem_nearSetP.mp hz
  have hT0 : (0 : ℝ) < T := by linarith
  refine ⟨?_, h2, h3⟩
  have hl : Real.log (nu α z.2 / nu α z.1) = phase α z.1 z.2 := by
    rw [phase, Real.log_div (ne_of_gt (nu_pos hα z.2)) (ne_of_gt (nu_pos hα z.1))]
  have habs : |Real.log (nu α z.2 / nu α z.1)| ≤ s / T := by
    have h1' : |phase α z.1 z.2| * T ≤ s := by
      rw [← abs_of_pos hT0, ← abs_mul, mul_comm]; exact h1
    rw [hl, le_div_iff₀ hT0]; linarith
  calc nu α z.2 / nu α z.1 = Real.exp (Real.log (nu α z.2 / nu α z.1)) :=
        (Real.exp_log (div_pos (nu_pos hα z.2) (nu_pos hα z.1))).symm
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (le_trans (abs_le.mp habs).2 hs2)
    _ = 2 := Real.exp_log (by norm_num)

lemma nearSetP_abs {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hs2 : s / T ≤ Real.log 2)
    (hs : 0 < s) {z : (ℕ × ℕ) × (ℕ × ℕ)} (hz : z ∈ nearSetP α T s) :
    |nu α z.2 - nu α z.1| < 8 * s * delta T := by
  obtain ⟨-, -, habs, h4, h5⟩ := mem_nearSetP.mp hz
  obtain ⟨hrat, -, -⟩ := nearSetP_ratio hα hT hs2 hz
  have hT0 : (0 : ℝ) < T := by linarith
  have hN0 : 0 < cutN T := cutN_pos (by linarith)
  have hp := nu_pos hα z.1
  have hq := nu_pos hα z.2
  have hle : nu α z.2 ≤ 2 * nu α z.1 := by
    rw [div_le_iff₀ hp] at hrat; exact hrat
  have hmax : max (nu α z.1) (nu α z.2) < 4 * cutN T := by
    rcases le_total (nu α z.1) (nu α z.2) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hphase : |phase α z.1 z.2| ≤ s / T := by
    have h1' : |phase α z.1 z.2| * T ≤ s := by
      rw [← abs_of_pos hT0, ← abs_mul, mul_comm]; exact habs
    rw [le_div_iff₀ hT0]; linarith
  have hlog : |Real.log (nu α z.1) - Real.log (nu α z.2)| ≤ s / T := by
    have hph : phase α z.1 z.2 = Real.log (nu α z.2) - Real.log (nu α z.1) := rfl
    have he : Real.log (nu α z.1) - Real.log (nu α z.2) = - phase α z.1 z.2 := by
      rw [hph]; ring
    rw [he, abs_neg]; exact hphase
  have hlow := (log_sub_log_bounds hp hq).1
  have hstep : |nu α z.1 - nu α z.2| / max (nu α z.1) (nu α z.2) ≤ s / T :=
    le_trans hlow hlog
  have hgt0 : 0 < max (nu α z.1) (nu α z.2) := lt_max_of_lt_left hp
  have hkey : |nu α z.1 - nu α z.2| ≤ (s / T) * max (nu α z.1) (nu α z.2) := by
    rw [div_le_iff₀ hgt0] at hstep
    exact hstep
  have hfin : |nu α z.2 - nu α z.1| < 8 * s * delta T := by
    have h2 : (s / T) * max (nu α z.1) (nu α z.2) < (s / T) * (4 * cutN T) :=
      mul_lt_mul_of_pos_left hmax (div_pos hs hT0)
    have h3 : (s / T) * (4 * cutN T) = 4 * s * delta T := by
      unfold cutN; field_simp
    rw [abs_sub_comm]
    calc |nu α z.1 - nu α z.2| ≤ (s / T) * max (nu α z.1) (nu α z.2) := hkey
      _ < (s / T) * (4 * cutN T) := h2
      _ = 4 * s * delta T := h3
      _ < 8 * s * delta T := by
          have hsd : 0 < s * delta T := mul_pos hs (delta_pos (by linarith))
          linarith
  exact hfin

end D4

namespace D4

/-! ## 4. Cardinality of the near-window set -/

theorem interior_card_le {α T s : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hT : 3 ≤ T)
    (hs2 : s / T ≤ Real.log 2) (hs : 0 < s) :
    (((nearSetP α T s).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2)).filter
      (fun z => nu α z.2 ≠ nu α z.1)).card ≤ lem7Count α (4 * cutN T) (8 * s * delta T) := by
  classical
  have hN0 : 0 < cutN T := cutN_pos (by linarith)
  have hsub : ((nearSetP α T s).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2)).filter
      (fun z => nu α z.2 ≠ nu α z.1)
      ⊆ Uncapped.nearSet α (4 * cutN T) (8 * s * delta T) ⌊4 * cutN T / α⌋₊ := by
    intro z hz
    obtain ⟨hz1, hne⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzP, hint⟩ := Finset.mem_filter.mp hz1
    obtain ⟨h1, h2, habs, h4, h5⟩ := mem_nearSetP.mp hzP
    obtain ⟨h11, h12, h21, h22⟩ := hint
    obtain ⟨hrat, -, -⟩ := nearSetP_ratio hα hT hs2 hzP
    have hp := nu_pos hα z.1
    have hq := nu_pos hα z.2
    have hle : nu α z.2 ≤ 2 * nu α z.1 := by
      rw [div_le_iff₀ hp] at hrat; exact hrat
    have hq4 : nu α z.2 ≤ 4 * cutN T := by nlinarith
    have hp4 : nu α z.1 ≤ 4 * cutN T := by nlinarith
    have hb1 := Uncapped.box_mem_of_nu_le hα hα1 hN0 h11 h12 hp4
    have hb2 := Uncapped.box_mem_of_nu_le hα hα1 hN0 h21 h22 hq4
    rw [Uncapped.mem_nearSet]
    refine ⟨?_, ?_, hp4, hq4, ?_, ?_⟩
    · exact Finset.mem_product.mpr hb1
    · exact Finset.mem_product.mpr hb2
    · rw [abs_pos, sub_ne_zero]
      exact fun hh => hne hh.symm
    · have := nearSetP_abs hα hT hs2 hs hzP
      rw [abs_sub_comm]; exact this
  calc (((nearSetP α T s).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2)).filter
      (fun z => nu α z.2 ≠ nu α z.1)).card
      ≤ (Uncapped.nearSet α (4 * cutN T) (8 * s * delta T) ⌊4 * cutN T / α⌋₊).card :=
        Finset.card_le_card hsub
    _ = lem7Count α (4 * cutN T) (8 * s * delta T) :=
        (Uncapped.lem7Count_eq_nearSet _ _ _).symm

/-- Every `z ∈ nearSetP` with `ν_{z.1} = ν_{z.2}` has at most two preimages over `z.2`. -/
theorem diag_card_le {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T) (hs2 : s / T ≤ Real.log 2)
    (hirr : Irrational α) :
    (((nearSetP α T s).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) => nu α z.2 = nu α z.1)).card : ℝ)
      ≤ 2 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
  classical
  set box := pairBox α (cutX T) with hbox
  set D := (nearSetP α T s).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) => nu α z.2 = nu α z.1) with hD
  have hdec : (D.card : ℝ) = ∑ q ∈ box, ((D.filter (fun z => z.2 = q)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2)) (t := box)]
    · push_cast; rfl
    · intro z hz
      exact (mem_nearSetP.mp (Finset.mem_filter.mp hz).1).2.1
  have hfib : ∀ q ∈ box, ((D.filter (fun z => z.2 = q)).card : ℝ)
      ≤ if nu α q ≤ 4 * cutN T then (2 : ℝ) else 0 := by
    intro q hq
    by_cases hq4 : nu α q ≤ 4 * cutN T
    · rw [if_pos hq4]
      have hsub : D.filter (fun z => z.2 = q) ⊆ {((q, q) : (ℕ × ℕ) × (ℕ × ℕ)), ((q.2, q.1), q)} := by
        intro z hz
        obtain ⟨hzD, hzq⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzP, hzeq⟩ := Finset.mem_filter.mp hzD
        have heq : nu α z.1 = nu α q := by rw [hzq] at hzeq; exact hzeq.symm
        rcases nu_eq_swap hirr heq with h | h
        · have hzz : z = (q, q) := Prod.ext h.symm hzq
          simp [hzz]
        · have h2 := Prod.ext_iff.mp h.symm
          have hzz : z = ((q.2, q.1), q) := Prod.ext (Prod.ext h2.2 h2.1) hzq
          simp [hzz]
      have h2 : (D.filter (fun z => z.2 = q)).card ≤ 2 := by
        refine le_trans (Finset.card_le_card hsub) ?_
        apply le_trans (Finset.card_insert_le _ _)
        simp
      have : ((D.filter (fun z => z.2 = q)).card : ℝ) ≤ 2 := by exact_mod_cast h2
      exact this
    · rw [if_neg hq4]
      have hempty : D.filter (fun z => z.2 = q) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro z hz
        obtain ⟨hzD, hzq⟩ := Finset.mem_filter.mp hz
        have hzP := (Finset.mem_filter.mp hzD).1
        obtain ⟨hrat, h4, -⟩ := nearSetP_ratio hα hT hs2 hzP
        have hp := nu_pos hα z.1
        have hle : nu α z.2 ≤ 2 * nu α z.1 := by
          rw [div_le_iff₀ hp] at hrat; exact hrat
        rw [hzq] at hle
        exact hq4 (by nlinarith)
      rw [hempty]; simp
  calc (D.card : ℝ) = ∑ q ∈ box, ((D.filter (fun z => z.2 = q)).card : ℝ) := hdec
    _ ≤ ∑ q ∈ box, (if nu α q ≤ 4 * cutN T then (2 : ℝ) else 0) := Finset.sum_le_sum hfib
    _ = 2 * ((box.filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring

end D4

namespace D4

theorem bdry_p_card_le {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T)
    (hs2 : s / T ≤ Real.log 2) (hs : 0 < s) :
    (((nearSetP α T s).filter
        (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ¬(1 ≤ z.1.1 ∧ 1 ≤ z.1.2))).card : ℝ)
      ≤ (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
          (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
  classical
  set box := pairBox α (cutX T) with hbox
  set bdP := (nearSetP α T s).filter
    (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ¬(1 ≤ z.1.1 ∧ 1 ≤ z.1.2)) with hbd
  have hdec : (bdP.card : ℝ) = ∑ q ∈ box, ((bdP.filter (fun z => z.2 = q)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2)) (t := box)]
    · push_cast; rfl
    · intro z hz
      exact (mem_nearSetP.mp (Finset.mem_filter.mp hz).1).2.1
  have hfib : ∀ q ∈ box, ((bdP.filter (fun z => z.2 = q)).card : ℝ)
      ≤ if nu α q ≤ 4 * cutN T then (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) else 0 := by
    intro q hq
    by_cases hq4 : nu α q ≤ 4 * cutN T
    · rw [if_pos hq4]
      set K := (Finset.range (⌊2 * cutX T / α⌋₊ + 1)).filter
        (fun k : ℕ => |α * ((k : ℝ) + α) - nu α q| < 16 * s * delta T) with hK
      have hKcard : (K.card : ℝ) ≤ (⌊32 * s * delta T / α⌋₊ : ℝ) + 1 := by
        have h1 : K.card ≤ ⌊2 * (16 * s * delta T) / α⌋₊ + 1 := card_int_window hα _
        have h2 : (2 * (16 * s * delta T)) = 32 * s * delta T := by ring
        rw [h2] at h1
        exact_mod_cast h1
      have hsub : bdP.filter (fun z => z.2 = q) ⊆
          (K.image (fun k : ℕ => (((0, k) : ℕ × ℕ), q))) ∪
            (K.image (fun k : ℕ => (((k, 0) : ℕ × ℕ), q))) := by
        intro z hz
        obtain ⟨hzB, hzq⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzP, hzb⟩ := Finset.mem_filter.mp hzB
        obtain ⟨hbox1, -, -, -, -⟩ := mem_nearSetP.mp hzP
        have hcoord := Finset.mem_product.mp hbox1
        have hM1 : z.1.1 < ⌊2 * cutX T / α⌋₊ + 1 := Finset.mem_range.mp hcoord.1
        have hM2 : z.1.2 < ⌊2 * cutX T / α⌋₊ + 1 := Finset.mem_range.mp hcoord.2
        have hnu : (z.1.1 = 0 ∧ |α * ((z.1.2 : ℝ) + α) - nu α q| < 16 * s * delta T) ∨
            (z.1.2 = 0 ∧ |α * ((z.1.1 : ℝ) + α) - nu α q| < 16 * s * delta T) := by
          have hraw := nearSetP_abs hα hT hs2 hs hzP
          rw [hzq] at hraw
          have hpos : 0 < s * delta T := mul_pos hs (delta_pos (by linarith))
          rcases Nat.eq_zero_or_pos z.1.1 with h0 | h0pos
          · left
            refine ⟨h0, ?_⟩
            have hz1 : z.1 = (0, z.1.2) := Prod.ext h0 rfl
            rw [hz1, nu_zero_left, abs_sub_comm] at hraw
            linarith
          · right
            rcases Nat.eq_zero_or_pos z.1.2 with h0 | h0pos2
            · refine ⟨h0, ?_⟩
              have hz1 : z.1 = (z.1.1, 0) := Prod.ext rfl h0
              rw [hz1, nu_zero_right, abs_sub_comm, mul_comm] at hraw
              linarith
            · exact absurd ⟨Nat.pos_of_ne_zero (fun hc => by omega), h0pos2⟩ hzb
        rcases hnu with ⟨h0, hn⟩ | ⟨h0, hn⟩
        · have hkK : z.1.2 ∈ K := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM2, ?_⟩
            exact hn
          have hzform : z = (((0, z.1.2) : ℕ × ℕ), q) := Prod.ext (Prod.ext h0 rfl) hzq
          rw [Finset.mem_union]
          exact Or.inl (Finset.mem_image.mpr ⟨z.1.2, hkK, hzform.symm⟩)
        · have hkK : z.1.1 ∈ K := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM1, ?_⟩
            exact hn
          have hzform : z = (((z.1.1, 0) : ℕ × ℕ), q) := Prod.ext (Prod.ext rfl h0) hzq
          rw [Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨z.1.1, hkK, hzform.symm⟩)
      have hcard : ((bdP.filter (fun z => z.2 = q)).card : ℝ) ≤ 2 * (K.card : ℝ) := by
        have h1 : (bdP.filter (fun z => z.2 = q)).card ≤
            ((K.image (fun k : ℕ => (((0, k) : ℕ × ℕ), q))) ∪
              (K.image (fun k : ℕ => (((k, 0) : ℕ × ℕ), q)))).card :=
          Finset.card_le_card hsub
        have h2 : ((K.image (fun k : ℕ => (((0, k) : ℕ × ℕ), q))) ∪
              (K.image (fun k : ℕ => (((k, 0) : ℕ × ℕ), q)))).card
            ≤ (K.image (fun k : ℕ => (((0, k) : ℕ × ℕ), q))).card +
              (K.image (fun k : ℕ => (((k, 0) : ℕ × ℕ), q))).card :=
          Finset.card_union_le _ _
        have h3 : ∀ (f : ℕ → (ℕ × ℕ) × (ℕ × ℕ)), Function.Injective f →
            (K.image f).card = K.card := fun f hf => Finset.card_image_of_injective _ hf
        have hinj1 : Function.Injective (fun k : ℕ => (((0, k) : ℕ × ℕ), q)) := by
          intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact hab.1.2
        have hinj2 : Function.Injective (fun k : ℕ => (((k, 0) : ℕ × ℕ), q)) := by
          intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact hab.1.1
        rw [h3 _ hinj1, h3 _ hinj2] at h2
        have : (bdP.filter (fun z => z.2 = q)).card ≤ 2 * K.card := by
          have := le_trans h1 h2; omega
        exact_mod_cast this
      calc ((bdP.filter (fun z => z.2 = q)).card : ℝ) ≤ 2 * (K.card : ℝ) := hcard
        _ ≤ 2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1) := by linarith
    · rw [if_neg hq4]
      have hempty : bdP.filter (fun z => z.2 = q) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro z hz
        obtain ⟨hzB, hzq⟩ := Finset.mem_filter.mp hz
        have hzP := (Finset.mem_filter.mp hzB).1
        obtain ⟨hrat, h4, -⟩ := nearSetP_ratio hα hT hs2 hzP
        have hp := nu_pos hα z.1
        have hle : nu α z.2 ≤ 2 * nu α z.1 := by
          rw [div_le_iff₀ hp] at hrat; exact hrat
        rw [hzq] at hle
        exact hq4 (by nlinarith)
      rw [hempty]
      simp
  calc (bdP.card : ℝ) = ∑ q ∈ box, ((bdP.filter (fun z => z.2 = q)).card : ℝ) := hdec
    _ ≤ ∑ q ∈ box, (if nu α q ≤ 4 * cutN T then (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) else 0) :=
        Finset.sum_le_sum hfib
    _ = 2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1) *
          ((box.filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring

theorem bdry_q_card_le {α T s : ℝ} (hα : 0 < α) (hT : 3 ≤ T)
    (hs2 : s / T ≤ Real.log 2) (hs : 0 < s) :
    (((nearSetP α T s).filter
        (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ¬(1 ≤ z.2.1 ∧ 1 ≤ z.2.2))).card : ℝ)
      ≤ (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
          (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ) := by
  classical
  set box := pairBox α (cutX T) with hbox
  set bdP := (nearSetP α T s).filter
    (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ¬(1 ≤ z.2.1 ∧ 1 ≤ z.2.2)) with hbd
  have hdec : (bdP.card : ℝ) = ∑ q ∈ box, ((bdP.filter (fun z => z.1 = q)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1)) (t := box)]
    · push_cast; rfl
    · intro z hz
      exact (mem_nearSetP.mp (Finset.mem_filter.mp hz).1).1
  have hfib : ∀ q ∈ box, ((bdP.filter (fun z => z.1 = q)).card : ℝ)
      ≤ if nu α q ≤ 2 * cutN T then (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) else 0 := by
    intro q hq
    by_cases hq4 : nu α q ≤ 2 * cutN T
    · rw [if_pos hq4]
      set K := (Finset.range (⌊2 * cutX T / α⌋₊ + 1)).filter
        (fun k : ℕ => |α * ((k : ℝ) + α) - nu α q| < 16 * s * delta T) with hK
      have hKcard : (K.card : ℝ) ≤ (⌊32 * s * delta T / α⌋₊ : ℝ) + 1 := by
        have h1 : K.card ≤ ⌊2 * (16 * s * delta T) / α⌋₊ + 1 := card_int_window hα _
        have h2 : (2 * (16 * s * delta T)) = 32 * s * delta T := by ring
        rw [h2] at h1
        exact_mod_cast h1
      have hsub : bdP.filter (fun z => z.1 = q) ⊆
          (K.image (fun k : ℕ => (q, ((0, k) : ℕ × ℕ)))) ∪
            (K.image (fun k : ℕ => (q, ((k, 0) : ℕ × ℕ)))) := by
        intro z hz
        obtain ⟨hzB, hzq⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzP, hzb⟩ := Finset.mem_filter.mp hzB
        obtain ⟨-, hbox1, -, -, -⟩ := mem_nearSetP.mp hzP
        have hcoord := Finset.mem_product.mp hbox1
        have hM1 : z.2.1 < ⌊2 * cutX T / α⌋₊ + 1 := Finset.mem_range.mp hcoord.1
        have hM2 : z.2.2 < ⌊2 * cutX T / α⌋₊ + 1 := Finset.mem_range.mp hcoord.2
        have hnu : (z.2.1 = 0 ∧ |α * ((z.2.2 : ℝ) + α) - nu α q| < 16 * s * delta T) ∨
            (z.2.2 = 0 ∧ |α * ((z.2.1 : ℝ) + α) - nu α q| < 16 * s * delta T) := by
          have hraw := nearSetP_abs hα hT hs2 hs hzP
          rw [hzq] at hraw
          have hpos : 0 < s * delta T := mul_pos hs (delta_pos (by linarith))
          rcases Nat.eq_zero_or_pos z.2.1 with h0 | h0pos
          · left
            refine ⟨h0, ?_⟩
            have hz1 : z.2 = (0, z.2.2) := Prod.ext h0 rfl
            rw [hz1, nu_zero_left] at hraw
            linarith
          · right
            rcases Nat.eq_zero_or_pos z.2.2 with h0 | h0pos2
            · refine ⟨h0, ?_⟩
              have hz1 : z.2 = (z.2.1, 0) := Prod.ext rfl h0
              rw [hz1, nu_zero_right, mul_comm] at hraw
              linarith
            · exact absurd ⟨Nat.pos_of_ne_zero (fun hc => by omega), h0pos2⟩ hzb
        rcases hnu with ⟨h0, hn⟩ | ⟨h0, hn⟩
        · have hkK : z.2.2 ∈ K := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM2, ?_⟩
            exact hn
          have hzform : z = (q, ((0, z.2.2) : ℕ × ℕ)) := Prod.ext hzq (Prod.ext h0 rfl)
          rw [Finset.mem_union]
          exact Or.inl (Finset.mem_image.mpr ⟨z.2.2, hkK, hzform.symm⟩)
        · have hkK : z.2.1 ∈ K := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM1, ?_⟩
            exact hn
          have hzform : z = (q, ((z.2.1, 0) : ℕ × ℕ)) := Prod.ext hzq (Prod.ext rfl h0)
          rw [Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨z.2.1, hkK, hzform.symm⟩)
      have hcard : ((bdP.filter (fun z => z.1 = q)).card : ℝ) ≤ 2 * (K.card : ℝ) := by
        have h1 : (bdP.filter (fun z => z.1 = q)).card ≤
            ((K.image (fun k : ℕ => (q, ((0, k) : ℕ × ℕ)))) ∪
              (K.image (fun k : ℕ => (q, ((k, 0) : ℕ × ℕ))))).card :=
          Finset.card_le_card hsub
        have h2 : ((K.image (fun k : ℕ => (q, ((0, k) : ℕ × ℕ)))) ∪
              (K.image (fun k : ℕ => (q, ((k, 0) : ℕ × ℕ))))).card
            ≤ (K.image (fun k : ℕ => (q, ((0, k) : ℕ × ℕ)))).card +
              (K.image (fun k : ℕ => (q, ((k, 0) : ℕ × ℕ)))).card :=
          Finset.card_union_le _ _
        have h3 : ∀ (f : ℕ → (ℕ × ℕ) × (ℕ × ℕ)), Function.Injective f →
            (K.image f).card = K.card := fun f hf => Finset.card_image_of_injective _ hf
        have hinj1 : Function.Injective (fun k : ℕ => (q, ((0, k) : ℕ × ℕ))) := by
          intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact hab.2.2
        have hinj2 : Function.Injective (fun k : ℕ => (q, ((k, 0) : ℕ × ℕ))) := by
          intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact hab.2.1
        rw [h3 _ hinj1, h3 _ hinj2] at h2
        have : (bdP.filter (fun z => z.1 = q)).card ≤ 2 * K.card := by
          have := le_trans h1 h2; omega
        exact_mod_cast this
      calc ((bdP.filter (fun z => z.1 = q)).card : ℝ) ≤ 2 * (K.card : ℝ) := hcard
        _ ≤ 2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1) := by linarith
    · rw [if_neg hq4]
      have hempty : bdP.filter (fun z => z.1 = q) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro z hz
        obtain ⟨hzB, hzq⟩ := Finset.mem_filter.mp hz
        have hzP := (Finset.mem_filter.mp hzB).1
        obtain ⟨hrat, h4, -⟩ := nearSetP_ratio hα hT hs2 hzP
        rw [hzq] at h4
        exact hq4 (by linarith)
      rw [hempty]
      simp
  calc (bdP.card : ℝ) = ∑ q ∈ box, ((bdP.filter (fun z => z.1 = q)).card : ℝ) := hdec
    _ ≤ ∑ q ∈ box, (if nu α q ≤ 2 * cutN T then (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) else 0) :=
        Finset.sum_le_sum hfib
    _ = 2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1) *
          ((box.filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring


end D4

namespace D4

/-- **The near-window cardinality bound.** -/
theorem nearSetP_card_le {α T s C U₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hirr : Irrational α)
    (hT : 3 ≤ T) (hs : 0 < s) (hs2 : s / T ≤ Real.log 2)
    (h8 : 8 * s * delta T ≤ α)
    (h7 : Lemma7Est α C U₀) (hU₀ : 3 ≤ U₀) (hU : U₀ ≤ 4 * cutN T)
    (hfloor : (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ 8 * s * delta T) :
    ((nearSetP α T s).card : ℝ)
      ≤ C * (8 * s * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
        + 2 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
        + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
            (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
        + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
            (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ) := by
  classical
  set F := nearSetP α T s with hF
  set A := F.filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
    1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2) |>.filter (fun z => nu α z.2 ≠ nu α z.1) with hA
  set B := F.filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) => nu α z.2 = nu α z.1) with hB
  set Cc := F.filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ¬(1 ≤ z.1.1 ∧ 1 ≤ z.1.2)) with hC
  set D := F.filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ¬(1 ≤ z.2.1 ∧ 1 ≤ z.2.2)) with hD
  have hcover : F ⊆ ((A ∪ B) ∪ Cc) ∪ D := by
    intro z hz
    by_cases hint : (1 ≤ z.1.1 ∧ 1 ≤ z.1.2 ∧ 1 ≤ z.2.1 ∧ 1 ≤ z.2.2)
    · by_cases hne : nu α z.2 ≠ nu α z.1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz, hint⟩, hne⟩)))
      · push_neg at hne
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, hne⟩)))
    · have hsplit : ¬(1 ≤ z.1.1 ∧ 1 ≤ z.1.2) ∨ ¬(1 ≤ z.2.1 ∧ 1 ≤ z.2.2) := by
        rcases Classical.em (1 ≤ z.1.1 ∧ 1 ≤ z.1.2) with h1 | h1
        · rcases Classical.em (1 ≤ z.2.1 ∧ 1 ≤ z.2.2) with h2 | h2
          · exact absurd ⟨h1.1, h1.2, h2.1, h2.2⟩ hint
          · exact Or.inr h2
        · exact Or.inl h1
      rcases hsplit with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h⟩)
  have hcards : (F.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + (Cc.card : ℝ) + (D.card : ℝ) := by
    have h1 : F.card ≤ (((A ∪ B) ∪ Cc) ∪ D).card := Finset.card_le_card hcover
    have h2 : (((A ∪ B) ∪ Cc) ∪ D).card ≤ ((A ∪ B) ∪ Cc).card + D.card :=
      Finset.card_union_le _ _
    have h3 : ((A ∪ B) ∪ Cc).card ≤ (A ∪ B).card + Cc.card := Finset.card_union_le _ _
    have h4 : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le _ _
    have : F.card ≤ A.card + B.card + Cc.card + D.card := by omega
    exact_mod_cast this
  have hA' : (A.card : ℝ) ≤ lem7Count α (4 * cutN T) (8 * s * delta T) := by
    have h := interior_card_le (α := α) (T := T) (s := s) hα hα1 hT hs2 hs
    exact_mod_cast h
  have hA7 : (lem7Count α (4 * cutN T) (8 * s * delta T) : ℝ)
      ≤ C * (8 * s * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2 :=
    h7 (4 * cutN T) (8 * s * delta T) hU hfloor h8
  have hB' : (B.card : ℝ) ≤ 2 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) :=
    diag_card_le (α := α) (T := T) (s := s) hα hT hs2 hirr
  have hC' : (Cc.card : ℝ) ≤ 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
      (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
    have h := bdry_p_card_le (α := α) (T := T) (s := s) hα hT hs2 hs
    calc (Cc.card : ℝ) ≤ (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
          (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := h
      _ ≤ 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
          (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by
          have h1 : (0 : ℝ) ≤ (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) := by positivity
          have h2 : (0 : ℝ) ≤ (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ) := by positivity
          nlinarith
  have hD' : (D.card : ℝ) ≤ 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
      (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ) := by
    have h := bdry_q_card_le (α := α) (T := T) (s := s) hα hT hs2 hs
    calc (D.card : ℝ) ≤ (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
          (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ) := h
      _ ≤ 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
          (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ) := by
          have h1 : (0 : ℝ) ≤ (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) := by positivity
          have h2 : (0 : ℝ) ≤ (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ) := by positivity
          nlinarith
  rw [hF]
  linarith [hcards, hA', hA7, hB', hC', hD']

/-- **The near conjunct of `p11Data`, in raw form.** -/
theorem nearMass_bound {α T s C U₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hirr : Irrational α)
    (hT : 3 ≤ T) (hs : 0 < s) (hs2 : s / T ≤ Real.log 2)
    (h8 : 8 * s * delta T ≤ α)
    (h7 : Lemma7Est α C U₀) (hU₀ : 3 ≤ U₀) (hU : U₀ ≤ 4 * cutN T)
    (hfloor : (Real.log (4 * cutN T)) ^ (-(10 : ℝ)) ≤ 8 * s * delta T) :
    nearMass (p11S α T) (p11w α T) (p11lam α T) T s
      ≤ 2 * Real.sqrt 2 / cutN T *
          (C * (8 * s * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
            + 2 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
            + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
                (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
            + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
                (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ)) := by
  have hN0 : (0 : ℝ) < cutN T := cutN_pos (by linarith)
  have hnn : (0 : ℝ) ≤ 2 * Real.sqrt 2 / cutN T := by positivity
  calc nearMass (p11S α T) (p11w α T) (p11lam α T) T s
      ≤ 2 * Real.sqrt 2 / cutN T * ((nearSetP α T s).card : ℝ) :=
        nearMass_le_card hα hT hs2
    _ ≤ 2 * Real.sqrt 2 / cutN T *
          (C * (8 * s * delta T) * (4 * cutN T) * (Real.log (4 * cutN T)) ^ 2
            + 2 * (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
            + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
                (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 4 * cutN T)).card : ℝ)
            + 2 * (2 * ((⌊32 * s * delta T / α⌋₊ : ℝ) + 1)) *
                (((pairBox α (cutX T)).filter (fun q => nu α q ≤ 2 * cutN T)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (nearSetP_card_le hα hα1 hirr hT hs hs2 h8 h7 hU₀ hU hfloor) hnn

end D4


namespace D4

#print axioms D4.card_nu_le
#print axioms D4.log_sub_log_bounds
#print axioms D4.sum_inv_cube_le_layers
#print axioms D4.nearMass_le_card
#print axioms D4.nearSetP_abs
#print axioms D4.interior_card_le
#print axioms D4.diag_card_le
#print axioms D4.bdry_p_card_le
#print axioms D4.bdry_q_card_le
#print axioms D4.nearSetP_card_le
#print axioms D4.nearMass_bound

end D4
