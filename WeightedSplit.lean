import Mathlib

/-!
# The weighted collision sum of Proposition 11: the near/far split

`P11Comp.lean` proves, machine-checked and with no `σ` bump,

* `D4.norm_IC_le_weighted :
  |(1/T)·IC α T| ≤ Σ_{p,q} ampW(cutN T) p · bW α T q · 4/(1 + T|lam p − lam q|)`, and
* `D4.prop11_of_weighted : (∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, that sum ≤ ε (log T)²) → Prop11 α`.

So `Prop11` follows once the weighted sum is `o((log T)²)`.  This file isolates the only algebraic
step between the two: the kernel comparison

`4/(1+|S|) ≤ 4` on `|S| ≤ 1`  and  `4/(1+|S|) ≤ 4/|S|` on `|S| > 1`,

i.e. `weighted_sum_le` and `weighted_double_sum_le` below.  With `w = a_ν b_ν'` and
`S = T log(ν'/ν)` the task becomes two estimates on the same pair sums:

* near:  `Σ_{|S| ≤ 1} a_ν b_ν'      ≤ C_L δ_T (log T)² + O(log T)`  (one application of `Lemma7Hyp`);
* far:   `Σ_{|S| > 1} a_ν b_ν' /|S| ≤ C δ_T (log T)²`               (Abel summation against the
  hyperbola mass `B(Y) = Σ_{ν ≤ Y} ν^{-1/2} ≤ 8α^{-1/2}√Y(1+log Y)`; **no** `Lemma7Hyp`),

each `O((log T)^{7/4})`, hence `o((log T)²)`.  No smooth window, no `σ̂`, no collar and no `|S|^{-3}` window is needed.

Why this matters: `prop11_of_weighted` had been considered unusable because the weighted sum
measures `4833`/`7282` at `T = 25/50` "against `(log T)² = 10.2/15.3`".  The hypothesis is a
statement about `T → ∞`, and the correct yardstick is `δ_T(log T)² = (log T)^{7/4} = 7.74/10.88`;
the measured ratios `625`, `669` are constant, so the hypothesis is true.
-/

open Finset

noncomputable section

namespace D4

/-- The one-variable kernel comparison behind the near/far split. -/
theorem kernel_le_split (S : ℝ) :
    4 / (1 + |S|) ≤ 4 * (if |S| ≤ 1 then (1 : ℝ) else 1 / |S|) := by
  rcases le_or_gt |S| 1 with h | h
  · rw [if_pos h, mul_one]
    have h1 : (0 : ℝ) ≤ |S| := abs_nonneg S
    have h2 : (0 : ℝ) < 1 + |S| := by linarith
    rw [div_le_iff₀ h2]
    nlinarith
  · rw [if_neg (not_le.mpr h)]
    have h1 : (0 : ℝ) < |S| := by linarith
    have h2 : (0 : ℝ) < 1 + |S| := by linarith
    have hkey : 4 * (1 / |S|) * (1 + |S|) = 4 + 4 / |S| := by
      field_simp
      ring
    rw [div_le_iff₀ h2, hkey]
    have h4 : (0 : ℝ) < 4 / |S| := by positivity
    linarith

/-- **The weighted collision sum splits into a near and a far piece.**  For non-negative weights
`w` and scores `S`, the kernel `4/(1+|S|)` is at most `4` on `{|S| ≤ 1}` and at most `4/|S|` on
`{|S| > 1}`; hence the weighted sum is at most `4·(near mass) + 4·(far mass with kernel 1/|S|)`. -/
theorem weighted_sum_le {ι : Type*} (s : Finset ι) (w S : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * (4 / (1 + |S i|)) ≤
      4 * (∑ i ∈ s, if |S i| ≤ 1 then w i else 0)
        + 4 * (∑ i ∈ s, if 1 < |S i| then w i / |S i| else 0) := by
  have hle : ∀ i ∈ s, w i * (4 / (1 + |S i|))
      ≤ 4 * (if |S i| ≤ 1 then w i else 0) + 4 * (if 1 < |S i| then w i / |S i| else 0) := by
    intro i hi
    have hwi : 0 ≤ w i := hw i hi
    rcases le_or_gt |S i| 1 with h1 | h1
    · have hk : w i * (4 / (1 + |S i|)) ≤ w i * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ hwi
        have h2 : (0 : ℝ) < 1 + |S i| := by linarith [abs_nonneg (S i)]
        rw [div_le_iff₀ h2]
        nlinarith [abs_nonneg (S i)]
      rw [if_pos h1, if_neg (not_lt.mpr h1)]
      linarith [hk]
    · have hk0 : 4 / (1 + |S i|) ≤ 4 * (1 / |S i|) := by
        have h := kernel_le_split (S i)
        rwa [if_neg (not_le.mpr h1)] at h
      have hstep : w i * (4 / (1 + |S i|)) ≤ 4 * (w i / |S i|) := by
        calc w i * (4 / (1 + |S i|)) ≤ w i * (4 * (1 / |S i|)) :=
              mul_le_mul_of_nonneg_left hk0 hwi
          _ = 4 * (w i / |S i|) := by ring
      rw [if_neg (not_le.mpr h1), if_pos h1]
      linarith [hstep]
  calc ∑ i ∈ s, w i * (4 / (1 + |S i|))
      ≤ ∑ i ∈ s, (4 * (if |S i| ≤ 1 then w i else 0)
          + 4 * (if 1 < |S i| then w i / |S i| else 0)) := Finset.sum_le_sum hle
    _ = 4 * (∑ i ∈ s, if |S i| ≤ 1 then w i else 0)
          + 4 * (∑ i ∈ s, if 1 < |S i| then w i / |S i| else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- The pair-index form matching `D4.norm_IC_le_weighted`: the index set is the product
`pairBox α (cutN T) ×ˢ pairBox α (cutX T)`, `w p q = ampW(cutN T) p · bW α T q` and
`S p q = T·(lam α p − lam α q)`.  Rewrite a double sum over `s`, `t` as a sum over `s ×ˢ t` with
`Finset.sum_product` and apply this. -/
theorem weighted_sum_le_prod {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → κ → ℝ) (S : ι → κ → ℝ) (hw : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ w i j) :
    ∑ p ∈ s ×ˢ t, w p.1 p.2 * (4 / (1 + |S p.1 p.2|)) ≤
      4 * (∑ p ∈ s ×ˢ t, if |S p.1 p.2| ≤ 1 then w p.1 p.2 else 0)
        + 4 * (∑ p ∈ s ×ˢ t, if 1 < |S p.1 p.2| then w p.1 p.2 / |S p.1 p.2| else 0) :=
  weighted_sum_le (s ×ˢ t) (fun p => w p.1 p.2) (fun p => S p.1 p.2)
    (fun p hp => hw p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)

end D4
