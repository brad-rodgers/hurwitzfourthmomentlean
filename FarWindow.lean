import Dyadic
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 11, §5.2: the far-window (cubically weighted) estimate

This file machine-checks the elementary analytic core of the far-window estimate —

`∑_{p,q} a_p b_q · |T log(ν_q/ν_p)|^{-3} · 1_{|T log(ν_q/ν_p)| > s}  ≤  C₃ δ_T (log T)²/s² + o(1)`.

The argument splits `|Tλ|` into dyadic bins `2^j s`, applies Lemma 7 with collision width
`c_j = 4·2^j (s/T) K`, and handles the bins with `c_j > α` by `(∑a)(∑b)` and "the geometric tail
`O(√(2NX)/T³)`".  That last step does not work: multiplying a per-`ν`-layer bound
`(∑a)(∑b) ≤ 16K log²K` by the bin tail `≲ K³/(α³T³)` and summing over dyadic `K ≤ 2N` costs
`∑_K K⁴/T³ ≍ N⁵/T³ = δ⁵T²`, which diverges.  The crude bound cannot be improved either, because on
a layer the number of pairs at separation scale `c` grows like `2Kc log²K` for **every** `c`, so a
per-band bound with a `1/c²` gain is needed rather than a single total mass.

Contents (all proved, no gaps):

* §1 the reverse logarithmic distance bound `|a−b| ≤ max a b · |log a − log b|` (the far window needs
  an *upper* bound on the separation in terms of `|T log(ν_q/ν_p)|` — the opposite direction from
  `D4.abs_sub_le_two_mul` / `D4.nu_dist_le`);
* §2 the far-kernel bound `|T log(ν_q/ν_p)| ≥ T|ν_q−ν_p|/(2K)` on a layer;
* §3 the scalar step majorant `1/x³ ≤ 1/s³ + ∑_{m<M}(2^m s)^{-3}·1_{T sep/(2K) < 2^m s}`, which is
  the whole dyadic banding in `sep` in one line;
* §4 the counting bridge `∑_{p,q} w_p v_q 1_{0<|ν_q−ν_p|<c} ≤ A B · lem7Count α U c` for arbitrary
  weights `w, v ≤ A, B` (`D4.window_sum_le` is the special case `w = v = ampW` with the log kernel);
* §5 the geometric sums;
* §6 the assembled per-layer far-window bound.

The single remaining input is stated as a hypothesis (`hcount`): Lemma 7's count **without** the
upper bound `c ≤ α` on the width, i.e. `lem7Count α U c ≤ C_D · c · U · (log U)²` for `c ∈ (0, U]`.
`Lemma7Hyp` gives this for `c ≤ α`; the extension to `α < c ≤ U` is a shifted-divisor count carrying
no arithmetic input, but it is *not* a consequence of `Lemma7Hyp`, and it is exactly what the informal
far-window argument assumes silently.
-/

namespace D4

/-! ## 1. Reverse logarithmic distance -/

/-- For `a, b > 0`, `|a - b| ≤ max a b * |log a - log b|`.  Reverse of `D4.abs_sub_le_two_mul`. -/
theorem abs_sub_le_max_mul_abs_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ max a b * |Real.log a - Real.log b| := by
  have hsym : |Real.log b - Real.log a| = |Real.log a - Real.log b| := abs_sub_comm _ _
  rcases le_total b a with hba | hab
  · have hpos : 0 < a / b := div_pos ha hb
    have h1 : 1 - b / a ≤ Real.log a - Real.log b := by
      have h4 := Real.one_sub_inv_le_log_of_pos hpos
      rw [Real.log_div ha.ne' hb.ne'] at h4
      have hinv : (a / b)⁻¹ = b / a := by rw [inv_div]
      rw [hinv] at h4
      exact h4
    have hmax : max a b = a := max_eq_left hba
    have hd : a - b = a * (1 - b / a) := by field_simp
    rw [abs_of_nonneg (by linarith), hmax, hd]
    calc a * (1 - b / a) ≤ a * (Real.log a - Real.log b) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt ha)
      _ ≤ a * |Real.log a - Real.log b| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt ha)
  · have hpos : 0 < b / a := div_pos hb ha
    have h1 : 1 - a / b ≤ Real.log b - Real.log a := by
      have h4 := Real.one_sub_inv_le_log_of_pos hpos
      rw [Real.log_div hb.ne' ha.ne'] at h4
      have hinv : (b / a)⁻¹ = a / b := by rw [inv_div]
      rw [hinv] at h4
      exact h4
    have hmax : max a b = b := max_eq_right hab
    have hd : b - a = b * (1 - a / b) := by field_simp
    have habs : |a - b| = b - a := by rw [abs_of_nonpos (by linarith)]; ring
    have h1' : 1 - a / b ≤ |Real.log a - Real.log b| :=
      calc 1 - a / b ≤ Real.log b - Real.log a := h1
        _ ≤ |Real.log b - Real.log a| := le_abs_self _
        _ = |Real.log a - Real.log b| := hsym
    rw [habs, hmax, hd]
    exact mul_le_mul_of_nonneg_left h1' (le_of_lt hb)

/-! ## 2. The far-kernel bound on a layer -/

/-- On a dyadic layer `0 < ν_p, ν_q ≤ 2K`, `|T log(ν_q/ν_p)| ≥ T|ν_q − ν_p|/(2K)`. -/
theorem log_dist_ge_sep {K T : ℝ} (hT : 0 < T) (hK : 0 < K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haK : a ≤ 2 * K) (hbK : b ≤ 2 * K) :
    T * |b - a| / (2 * K) ≤ |T * (Real.log b - Real.log a)| := by
  have h1 := abs_sub_le_max_mul_abs_log ha hb
  have hmax : max a b ≤ 2 * K := max_le haK hbK
  have h2 : |b - a| ≤ 2 * K * |Real.log b - Real.log a| := by
    have h3 : |a - b| ≤ 2 * K * |Real.log a - Real.log b| :=
      calc |a - b| ≤ max a b * |Real.log a - Real.log b| := h1
        _ ≤ 2 * K * |Real.log a - Real.log b| :=
            mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
    rwa [abs_sub_comm a b, abs_sub_comm (Real.log a) (Real.log b)] at h3
  have h5 : |T * (Real.log b - Real.log a)| = T * |Real.log b - Real.log a| := by
    rw [abs_mul, abs_of_pos hT]
  rw [h5]
  have h6 : T * |b - a| / (2 * K) ≤ T * (2 * K * |Real.log b - Real.log a|) / (2 * K) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt hT)
  have h7 : T * (2 * K * |Real.log b - Real.log a|) / (2 * K)
      = T * |Real.log b - Real.log a| := by
    field_simp
  linarith [h6, le_of_eq h7]

/-! ## 3. The scalar step majorant -/

/-- `1/x³ ≤ 1/a³` for `0 < a ≤ x`. -/
theorem one_div_cube_le {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) : 1 / x ^ 3 ≤ 1 / a ^ 3 := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (le_of_lt ha) hax 3

/-- **The dyadic banding of the far kernel, scalar form.**  If `0 < s`, `0 < T`, `0 < K`,
`sep < 2K`, `x ≥ max s (T·sep/(2K))` and `2T/s ≤ 2^M`, then

`1/x³ ≤ 1/s³ + ∑_{m<M} (2^m s)^{-3} · 1_{T·sep/(2K) < 2^(m+1) s}`.

For a pair with `y := T·sep/(2K) ≥ s`, the `m = log₂⌊y/s⌋`-th summand dominates `1/y³ ≥ 1/x³`, and
`sep < 2K` forces `y < T`, hence `m + 1 < M`. -/
theorem inv_cube_le_step {s T K sep x : ℝ} (hT : 0 < T) (hK : 0 < K) (hs : 0 < s)
    (hsepK : sep < 2 * K) (hx : max s (T * sep / (2 * K)) ≤ x)
    (M : ℕ) (hM : 2 * T / s ≤ (2 : ℝ) ^ M) :
    1 / x ^ 3 ≤ 1 / s ^ 3 * (if sep < 2 * K * s / T then 1 else 0) +
      ∑ m ∈ Finset.range M,
        (1 / ((2 : ℝ) ^ m * s) ^ 3) *
          (if sep < (2 : ℝ) ^ (m + 1) * (2 * K * s / T) then 1 else 0) := by
  have hF0 : (0 : ℝ) ≤ ∑ m ∈ Finset.range M,
        (1 / ((2 : ℝ) ^ m * s) ^ 3) *
          (if sep < (2 : ℝ) ^ (m + 1) * (2 * K * s / T) then 1 else 0) :=
    Finset.sum_nonneg (fun m _ => by positivity)
  rcases lt_or_ge sep (2 * K * s / T) with hlt | hge
  · -- near regime: `T sep/(2K) < s`, and `x ≥ s`
    have h2 : T * (2 * K * s / T) / (2 * K) = s := by field_simp
    have hy : T * sep / (2 * K) < s := by
      calc T * sep / (2 * K) < T * (2 * K * s / T) / (2 * K) := by
            apply div_lt_div_of_pos_right _ (by positivity)
            exact mul_lt_mul_of_pos_left hlt hT
        _ = s := h2
    have hxs : s ≤ x := le_trans (le_max_left _ _) hx
    have h1 : 1 / x ^ 3 ≤ 1 / s ^ 3 := one_div_cube_le hs hxs
    have hind : (if sep < 2 * K * s / T then (1 : ℝ) else 0) = 1 := if_pos hlt
    rw [hind, mul_one]
    linarith
  · -- far regime: `s ≤ T sep/(2K)`, and `x ≥ T sep/(2K)`
    have hsy : s ≤ T * sep / (2 * K) := by
      have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hT)
      have h2 : T * (2 * K * s / T) = 2 * K * s := by field_simp
      rw [h2] at hmul
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)]
      linarith
    have hypos : 0 < T * sep / (2 * K) := lt_of_lt_of_le hs hsy
    have hxs : T * sep / (2 * K) ≤ x := le_trans (le_max_right _ _) hx
    set y : ℝ := T * sep / (2 * K) with hy
    have h1 : 1 / x ^ 3 ≤ 1 / y ^ 3 := one_div_cube_le hypos hxs
    have hys1 : (1 : ℝ) ≤ y / s := by
      rw [le_div_iff₀ hs]; linarith
    have hN1 : 0 < ⌊y / s⌋₊ := Nat.floor_pos.mpr hys1
    set m : ℕ := Nat.log 2 ⌊y / s⌋₊ with hm
    have h2 : (2 : ℝ) ^ m ≤ (⌊y / s⌋₊ : ℝ) := by
      have h2' : ((2 : ℕ) ^ Nat.log 2 ⌊y / s⌋₊ : ℕ) ≤ ⌊y / s⌋₊ :=
        Nat.pow_log_le_self 2 (by omega)
      calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊y / s⌋₊ : ℝ) := by exact_mod_cast h2'
    have h3 : (⌊y / s⌋₊ : ℝ) ≤ y / s := Nat.floor_le (by positivity)
    have h4n : ⌊y / s⌋₊ + 1 ≤ 2 ^ (m + 1) := by
      rw [hm]
      exact Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
    have h5 : (2 : ℝ) ^ m * s ≤ y := by
      have h2' : (2 : ℝ) ^ m ≤ y / s := le_trans h2 h3
      rw [le_div_iff₀ hs] at h2'
      linarith
    have hy6 : y < (2 : ℝ) ^ (m + 1) * s := by
      have h4'' : y / s < (2 : ℝ) ^ (m + 1) := by
        have hlt := Nat.lt_floor_add_one (y / s)
        have hcast : ((⌊y / s⌋₊ : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
          calc ((⌊y / s⌋₊ : ℕ) : ℝ) + 1 = ((⌊y / s⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h4n
            _ = (2 : ℝ) ^ (m + 1) := by push_cast; ring
        linarith
      rw [div_lt_iff₀ hs] at h4''
      linarith
    have hyT : y < T := by
      rw [hy]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * K)]
      nlinarith [hsepK, hT]
    have h7 : (2 : ℝ) ^ (m + 1) * s ≤ 2 * T := by
      have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
      rw [hpow]; nlinarith [h5, hyT]
    have h8 : (2 : ℝ) ^ (m + 1) ≤ 2 * T / s := by
      rw [le_div_iff₀ hs]; linarith
    have hmM : m ∈ Finset.range M := by
      rw [Finset.mem_range]
      by_contra hc
      push_neg at hc
      have h9 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hc
      have h10 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
      have h11 : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
      nlinarith [h8, h9, h10, h11]
    -- transfer `y < 2^(m+1) s` into the `sep` form used in the statement
    have hsep6 : sep < (2 : ℝ) ^ (m + 1) * (2 * K * s / T) := by
      have hTK : (0 : ℝ) < 2 * K / T := by positivity
      have h1 : y * (2 * K / T) < (2 : ℝ) ^ (m + 1) * s * (2 * K / T) :=
        mul_lt_mul_of_pos_right hy6 hTK
      have h2 : y * (2 * K / T) = sep := by rw [hy]; field_simp
      have h3 : (2 : ℝ) ^ (m + 1) * s * (2 * K / T)
          = (2 : ℝ) ^ (m + 1) * (2 * K * s / T) := by ring
      rw [h2, h3] at h1
      exact h1
    have hsum : (1 : ℝ) / ((2 : ℝ) ^ m * s) ^ 3 ≤ ∑ m' ∈ Finset.range M,
        (1 / ((2 : ℝ) ^ m' * s) ^ 3) *
          (if sep < (2 : ℝ) ^ (m' + 1) * (2 * K * s / T) then 1 else 0) := by
      have hnn : ∀ m' ∈ Finset.range M, (0 : ℝ) ≤ (1 / ((2 : ℝ) ^ m' * s) ^ 3) *
          (if sep < (2 : ℝ) ^ (m' + 1) * (2 * K * s / T) then 1 else 0) :=
        fun m' _ => by positivity
      have hs1 := Finset.single_le_sum (f := fun m' => (1 / ((2 : ℝ) ^ m' * s) ^ 3) *
          (if sep < (2 : ℝ) ^ (m' + 1) * (2 * K * s / T) then 1 else 0)) hnn hmM
      simpa only [if_pos hsep6, mul_one] using hs1
    have h10 : 1 / y ^ 3 ≤ 1 / ((2 : ℝ) ^ m * s) ^ 3 := one_div_cube_le (by positivity) h5
    have hfin : 1 / x ^ 3 ≤ ∑ m' ∈ Finset.range M,
        (1 / ((2 : ℝ) ^ m' * s) ^ 3) *
          (if sep < (2 : ℝ) ^ (m' + 1) * (2 * K * s / T) then 1 else 0) :=
      le_trans (le_trans h1 h10) hsum
    have hspos : (0 : ℝ) ≤ 1 / s ^ 3 := by positivity
    have hzero : (if sep < 2 * K * s / T then (1 : ℝ) else 0) = 0 := if_neg (not_lt.mpr hge)
    rw [hzero, mul_zero, zero_add]
    exact hfin


/-! ## 4. The counting bridge for arbitrary weights -/

/-- `∑ i ∈ s, f i * (if p i then 1 else 0) = ∑ i ∈ s.filter p, f i`. -/
theorem sum_mul_indicator {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ι → Prop)
    [DecidablePred p] :
    ∑ i ∈ s, f i * (if p i then (1 : ℝ) else 0) = ∑ i ∈ s.filter p, f i := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

/-- **The counting bridge for arbitrary weights.**  If `W, W'` lie in Lemma 7's box
(`1 ≤ p.1, p.2` and `ν_p ≤ U`) and the weights are nonnegative and bounded by `A`, `B`, then the
near-collision double sum at width `c` is at most `A B · lem7Count α U c`.

This is `D4.window_sum_le` with `ampW` replaced by arbitrary weights and the log kernel by the
separation kernel. -/
theorem band_sum_le {α U c A B : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (W W' : Finset (ℕ × ℕ))
    (hWbox : ∀ p ∈ W, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hW'box : ∀ p ∈ W', 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hWU : ∀ p ∈ W, nu α p ≤ U) (hW'U : ∀ p ∈ W', nu α p ≤ U)
    (w v : ℕ × ℕ → ℝ)
    (hw0 : ∀ p ∈ W, 0 ≤ w p) (hv0 : ∀ p ∈ W', 0 ≤ v p)
    (hwA : ∀ p ∈ W, w p ≤ A) (hvB : ∀ p ∈ W', v p ≤ B) :
    ∑ p ∈ W, ∑ q ∈ W',
        (if 0 < |nu α q - nu α p| ∧ |nu α q - nu α p| < c then w p * v q else 0)
      ≤ A * B * (lem7Count α U c : ℝ) := by
  have hcard : ((W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c)).card
      ≤ lem7Count α U c := by
    have hsub : ((W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c))
        ⊆ ((W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
          nstar α z.1.1 * nstar α z.1.2 ≤ U ∧
          nstar α z.2.1 * nstar α z.2.2 ≤ U ∧
          0 < |nstar α z.1.1 * nstar α z.1.2 - nstar α z.2.1 * nstar α z.2.2| ∧
          |nstar α z.1.1 * nstar α z.1.2 - nstar α z.2.1 * nstar α z.2.2| < c)) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzP, hz1, hz2⟩ := hz
      obtain ⟨hzW, hzW'⟩ := Finset.mem_product.mp hzP
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzW, hzW'⟩, ?_, ?_, ?_, ?_⟩
      · simpa only [nu] using hWU z.1 hzW
      · simpa only [nu] using hW'U z.2 hzW'
      · show 0 < |nstar α z.1.1 * nstar α z.1.2 - nstar α z.2.1 * nstar α z.2.2|
        rw [abs_sub_comm]
        simpa only [nu] using hz1
      · show |nstar α z.1.1 * nstar α z.1.2 - nstar α z.2.1 * nstar α z.2.2| < c
        rw [abs_sub_comm]
        simpa only [nu] using hz2
    calc ((W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c)).card
        ≤ ((W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
          nstar α z.1.1 * nstar α z.1.2 ≤ U ∧
          nstar α z.2.1 * nstar α z.2.2 ≤ U ∧
          0 < |nstar α z.1.1 * nstar α z.1.2 - nstar α z.2.1 * nstar α z.2.2| ∧
          |nstar α z.1.1 * nstar α z.1.2 - nstar α z.2.1 * nstar α z.2.2| < c)).card :=
          Finset.card_le_card hsub
      _ ≤ lem7Count α U c := card_near_le_lem7Count hα W W' hWbox hW'box hWU hW'U
  have hswap : ∑ z ∈ W ×ˢ W', (if 0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c
        then w z.1 * v z.2 else 0)
      = ∑ p ∈ W, ∑ q ∈ W',
          (if 0 < |nu α q - nu α p| ∧ |nu α q - nu α p| < c then w p * v q else 0) := by
    rw [Finset.sum_product]
  rw [← hswap, ← Finset.sum_filter]
  have hb : ∀ z ∈ (W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c),
      w z.1 * v z.2 ≤ A * B := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨h1, h2⟩, -⟩ := hz
    exact mul_le_mul (hwA z.1 h1) (hvB z.2 h2) (hv0 z.2 h2) hA
  calc ∑ z ∈ (W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c), w z.1 * v z.2
      ≤ ∑ z ∈ (W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c), A * B :=
        Finset.sum_le_sum hb
    _ = (((W ×ˢ W').filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c)).card : ℝ) * (A * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (lem7Count α U c : ℝ) * (A * B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA hB)
        exact_mod_cast hcard
    _ = A * B * (lem7Count α U c : ℝ) := by ring

/-! ## 5. Geometric sums -/

theorem geom_quarter_eq (M : ℕ) :
    (∑ m ∈ Finset.range M, ((1 : ℝ) / 4) ^ m) = 4 / 3 - (4 / 3) * ((1 : ℝ) / 4) ^ M := by
  induction M with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

theorem geom_quarter_le (M : ℕ) :
    (∑ m ∈ Finset.range M, ((1 : ℝ) / 4) ^ m) ≤ 4 / 3 := by
  rw [geom_quarter_eq]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) M]

/-- `(1/8)^m * 2^(m+1) = 2 * (1/4)^m`. -/
theorem geom_mix_term (m : ℕ) :
    ((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ (m + 1) = 2 * ((1 : ℝ) / 4) ^ m := by
  have h1 : ((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ m = ((1 : ℝ) / 4) ^ m := by
    rw [← mul_pow]
    norm_num
  rw [pow_succ]
  calc ((1 : ℝ) / 8) ^ m * ((2 : ℝ) ^ m * 2)
      = (((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ m) * 2 := by ring
    _ = ((1 : ℝ) / 4) ^ m * 2 := by rw [h1]
    _ = 2 * ((1 : ℝ) / 4) ^ m := by ring

theorem geom_mix_le (M : ℕ) :
    (∑ m ∈ Finset.range M, ((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ (m + 1)) ≤ 8 / 3 := by
  calc (∑ m ∈ Finset.range M, ((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ (m + 1))
      = ∑ m ∈ Finset.range M, 2 * ((1 : ℝ) / 4) ^ m := by
        exact Finset.sum_congr rfl (fun m _ => geom_mix_term m)
    _ = 2 * ∑ m ∈ Finset.range M, ((1 : ℝ) / 4) ^ m := by rw [Finset.mul_sum]
    _ ≤ 2 * (4 / 3) :=
        mul_le_mul_of_nonneg_left (geom_quarter_le M) (by norm_num)
    _ = 8 / 3 := by norm_num

/-- `1/((2^m s)^3) = (1/s^3)·(1/8)^m`. -/
theorem inv_pow_eight (m : ℕ) (s : ℝ) :
    (1 : ℝ) / ((2 : ℝ) ^ m * s) ^ 3 = (1 / s ^ 3) * ((1 : ℝ) / 8) ^ m := by
  have h2 : ((2 : ℝ) ^ m) ^ 3 = (8 : ℝ) ^ m := by
    have e1 : ((2 : ℝ) ^ m) ^ 3 = (2 : ℝ) ^ (m * 3) := (pow_mul 2 m 3).symm
    have e2 : (8 : ℝ) ^ m = (2 : ℝ) ^ (3 * m) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
      exact (pow_mul 2 3 m).symm
    rw [e1, e2, Nat.mul_comm m 3]
  have h8 : ((1 : ℝ) / 8) ^ m = 1 / (8 : ℝ) ^ m := one_div_pow 8 m
  rw [mul_pow, h2, h8]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · field_simp


/-! ## 6. The assembled per-layer far-window bound -/

/-- **§5.2, far window, on a dyadic layer.**  `W, W'` are index sets of `DP`-pairs lying in a layer
`0 < ν ≤ 2K` and in Lemma 7's box `ν ≤ U`; `w, v ≥ 0` are the amplitudes, bounded by `A, B`.  Then

`∑_{p∈W} ∑_{q∈W'} w_p v_q |T log(ν_q/ν_p)|^{-3} 1_{|T log(ν_q/ν_p)|>s}
   ≤ A B C_D U (log U)² · (22/3) K/(T s²)`.

The pairs are banded by `sep = |ν_q − ν_p|` (not by `|Tλ|`), using `X := |T log(ν_q/ν_p)| ≥
T·sep/(2K)` (`D4.log_dist_ge_sep`) and the scalar step majorant `D4.inv_cube_le_step`; the counting
input `hcount` (Lemma 7's count *without* the width cap `c ≤ α`) is invoked at the widths
`2K s/T` and `2^(m+1)·2K s/T`, and `∑_m 2^{m+1}/8^m = 8/3` gives `2 + 16/3 = 22/3`. -/
theorem farLayer_le {α U T K s A B C_D : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hK : 0 < K) (hs : 0 < s) (hsT : s ≤ T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCD : 0 ≤ C_D) (hUK : 8 * K ≤ U)
    (M : ℕ) (hM : 2 * T / s ≤ (2 : ℝ) ^ M) (hMub : (2 : ℝ) ^ M ≤ 4 * T / s)
    (W W' : Finset (ℕ × ℕ))
    (hWbox : ∀ p ∈ W, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hW'box : ∀ p ∈ W', 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hWU : ∀ p ∈ W, nu α p ≤ U) (hW'U : ∀ p ∈ W', nu α p ≤ U)
    (hW2K : ∀ p ∈ W, nu α p ≤ 2 * K) (hW'2K : ∀ p ∈ W', nu α p ≤ 2 * K)
    (w v : ℕ × ℕ → ℝ)
    (hw0 : ∀ p ∈ W, 0 ≤ w p) (hv0 : ∀ p ∈ W', 0 ≤ v p)
    (hwA : ∀ p ∈ W, w p ≤ A) (hvB : ∀ p ∈ W', v p ≤ B)
    (hcount : ∀ c : ℝ, 0 < c → c ≤ U →
      (lem7Count α U c : ℝ) ≤ C_D * c * U * (Real.log U) ^ 2) :
    ∑ p ∈ W, ∑ q ∈ W',
        (if s < |T * (Real.log (nu α q) - Real.log (nu α p))| then
          w p * v q / |T * (Real.log (nu α q) - Real.log (nu α p))| ^ 3 else 0)
      ≤ A * B * C_D * U * (Real.log U) ^ 2 * ((22 / 3) * K / (T * s ^ 2)) := by
  set sp : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun z => |nu α z.2 - nu α z.1| with hsp
  set X : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ :=
    fun z => |T * (Real.log (nu α z.2) - Real.log (nu α z.1))| with hX
  set wv : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun z => w z.1 * v z.2 with hwv
  set c0 : ℝ := 2 * K * s / T with hc0
  set am : ℕ → ℝ := fun m => 1 / ((2 : ℝ) ^ m * s) ^ 3 with ham
  set cm : ℕ → ℝ := fun m => (2 : ℝ) ^ (m + 1) * c0 with hcm
  set P : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := W ×ˢ W' with hP
  set Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := P.filter (fun z => 0 < sp z) with hQ
  set L : ℝ := (Real.log U) ^ 2 with hL
  have hLnn : 0 ≤ L := by rw [hL]; exact sq_nonneg _
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  have hampos : ∀ m, 0 < am m := by intro m; rw [ham]; positivity
  have hcmpos : ∀ m, 0 < cm m := by
    intro m; rw [hcm]; exact mul_pos (by positivity) hc0pos
  have hc0U : c0 ≤ U := by
    rw [hc0]
    have h1 : 2 * K * s / T ≤ 2 * K := by
      rw [div_le_iff₀ hT]; nlinarith [hsT, hT, hK]
    linarith
  have hcmU : ∀ m ∈ Finset.range M, cm m ≤ U := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [hcm, hc0]
    have hmM : m + 1 ≤ M := by omega
    have hp : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hmM
    have hmono : (2 : ℝ) ^ (m + 1) * (2 * K * s / T) ≤ (2 : ℝ) ^ M * (2 * K * s / T) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    have h2 : (2 : ℝ) ^ M * (2 * K * s / T) ≤ (4 * T / s) * (2 * K * s / T) :=
      mul_le_mul_of_nonneg_right hMub (by positivity)
    have h3 : (4 * T / s) * (2 * K * s / T) = 8 * K := by field_simp; ring
    linarith
  -- ## 0. the diagonal contributes nothing
  have hdiag : ∀ z ∈ P, ¬ (0 < sp z) → (if s < X z then wv z / X z ^ 3 else 0) = 0 := by
    intro z hz h0
    have hsp0 : sp z = 0 := by
      have h1 : 0 ≤ sp z := by rw [hsp]; exact abs_nonneg _
      exact le_antisymm (not_lt.mp h0) h1
    have hnu : nu α z.2 = nu α z.1 := by
      rw [hsp] at hsp0
      exact sub_eq_zero.mp (abs_eq_zero.mp hsp0)
    have hX0 : X z = 0 := by
      show |T * (Real.log (nu α z.2) - Real.log (nu α z.1))| = 0
      rw [hnu]; simp
    rw [hX0]
    simp
  have hstep0 : ∑ z ∈ P, (if s < X z then wv z / X z ^ 3 else 0)
      = ∑ z ∈ Q, (if s < X z then wv z / X z ^ 3 else 0) := by
    rw [hQ, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h0 : 0 < sp z
    · rw [if_pos h0]
    · rw [if_neg h0, hdiag z hz h0]
  -- ## 1. pointwise majorant
  have hpt : ∀ z ∈ Q, (if s < X z then wv z / X z ^ 3 else 0) ≤
      wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0)
        + ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0)) := by
    intro z hz
    rw [hQ, Finset.mem_filter, hP, Finset.mem_product] at hz
    obtain ⟨⟨hzW, hzW'⟩, hspos⟩ := hz
    have hnu1 : 0 < nu α z.1 := nu_pos hα z.1
    have hnu2 : 0 < nu α z.2 := nu_pos hα z.2
    have hsp2K : sp z < 2 * K := by
      rw [hsp, abs_lt]
      exact ⟨by have := hW2K z.1 hzW; linarith,
             by have := hW'2K z.2 hzW'; linarith⟩
    have hwvnn : 0 ≤ wv z := by rw [hwv]; exact mul_nonneg (hw0 z.1 hzW) (hv0 z.2 hzW')
    by_cases hsX : s < X z
    · have hmax : max s (T * sp z / (2 * K)) ≤ X z := by
        refine max_le hsX.le ?_
        show T * sp z / (2 * K) ≤ X z
        rw [hsp]
        show T * |nu α z.2 - nu α z.1| / (2 * K)
            ≤ |T * (Real.log (nu α z.2) - Real.log (nu α z.1))|
        exact log_dist_ge_sep hT hK hnu1 hnu2 (hW2K z.1 hzW) (hW'2K z.2 hzW')
      have hstep := inv_cube_le_step (s := s) (T := T) (K := K) (sep := sp z) (x := X z)
        hT hK hs hsp2K hmax M hM
      rw [← hc0] at hstep
      rw [if_pos hsX, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hstep hwvnn
    · have h0 : (if s < X z then wv z / X z ^ 3 else 0) = 0 := if_neg hsX
      rw [h0]
      exact mul_nonneg hwvnn (by positivity)
  -- ## 2. the counting input at one width
  have hG : ∀ c : ℝ, 0 < c → ∑ z ∈ Q.filter (fun z => sp z < c), wv z
      ≤ A * B * (lem7Count α U c : ℝ) := by
    intro c hc
    have hfilter : Q.filter (fun z => sp z < c)
        = (W ×ˢ W').filter
            (fun z : (ℕ × ℕ) × (ℕ × ℕ) => 0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c) := by
      rw [hQ, hP, Finset.filter_filter]
    rw [hfilter]
    have hswap : ∑ z ∈ W ×ˢ W', (if 0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c
          then w z.1 * v z.2 else 0)
        = ∑ p ∈ W, ∑ q ∈ W',
            (if 0 < |nu α q - nu α p| ∧ |nu α q - nu α p| < c then w p * v q else 0) := by
      rw [Finset.sum_product]
    have hsw : ∑ p ∈ W, ∑ q ∈ W',
          (if 0 < |nu α q - nu α p| ∧ |nu α q - nu α p| < c then w p * v q else 0)
        = ∑ z ∈ (W ×ˢ W').filter
            (fun z : (ℕ × ℕ) × (ℕ × ℕ) => 0 < |nu α z.2 - nu α z.1| ∧ |nu α z.2 - nu α z.1| < c),
            w z.1 * v z.2 := by
      rw [← hswap, ← Finset.sum_filter]
    rw [← hsw]
    exact band_sum_le hα hc hA hB W W' hWbox hW'box hWU hW'U w v hw0 hv0 hwA hvB
  -- ## 3. the rearrangement
  have hrearr : ∑ z ∈ Q, wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0)
        + ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0))
      = (1 / s ^ 3) * (∑ z ∈ Q.filter (fun z => sp z < c0), wv z)
        + ∑ m ∈ Finset.range M, am m * (∑ z ∈ Q.filter (fun z => sp z < cm m), wv z) := by
    have e1 : ∀ z ∈ Q, wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0)
        + ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0))
        = wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0))
          + wv z * ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0) := by
      intro z _; ring
    have e2 : ∀ z ∈ Q, wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0))
        = (1 / s ^ 3) * (wv z * (if sp z < c0 then 1 else 0)) := by
      intro z _; ring
    have e3 : ∀ z ∈ Q, wv z * ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0)
        = ∑ m ∈ Finset.range M, wv z * (am m * (if sp z < cm m then 1 else 0)) := by
      intro z _; exact Finset.mul_sum _ _ _
    have e4 : ∀ m : ℕ, ∑ z ∈ Q, wv z * (am m * (if sp z < cm m then 1 else 0))
        = am m * ∑ z ∈ Q.filter (fun z => sp z < cm m), wv z := by
      intro m
      have e5 : ∀ z ∈ Q, wv z * (am m * (if sp z < cm m then 1 else 0))
          = am m * (wv z * (if sp z < cm m then 1 else 0)) := by
        intro z _; ring
      rw [Finset.sum_congr rfl e5, ← Finset.mul_sum, sum_mul_indicator]
    have e6 : ∑ z ∈ Q, wv z * (if sp z < c0 then 1 else 0)
        = ∑ z ∈ Q.filter (fun z => sp z < c0), wv z := sum_mul_indicator Q wv _
    calc ∑ z ∈ Q, wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0)
          + ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0))
        = ∑ z ∈ Q, (wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0))
            + wv z * ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0)) :=
          Finset.sum_congr rfl e1
      _ = (∑ z ∈ Q, wv z * ((1 / s ^ 3) * (if sp z < c0 then 1 else 0)))
            + ∑ z ∈ Q, wv z * ∑ m ∈ Finset.range M, am m * (if sp z < cm m then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (1 / s ^ 3) * (∑ z ∈ Q, wv z * (if sp z < c0 then 1 else 0))
            + ∑ z ∈ Q, ∑ m ∈ Finset.range M, wv z * (am m * (if sp z < cm m then 1 else 0)) := by
          rw [Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, ← Finset.mul_sum]
      _ = (1 / s ^ 3) * (∑ z ∈ Q.filter (fun z => sp z < c0), wv z)
            + ∑ m ∈ Finset.range M, ∑ z ∈ Q, wv z * (am m * (if sp z < cm m then 1 else 0)) := by
          rw [e6, Finset.sum_comm]
      _ = (1 / s ^ 3) * (∑ z ∈ Q.filter (fun z => sp z < c0), wv z)
            + ∑ m ∈ Finset.range M, am m * (∑ z ∈ Q.filter (fun z => sp z < cm m), wv z) := by
          rw [Finset.sum_congr rfl (fun m _ => e4 m)]
  -- ## 4. bounds on the two pieces
  have hpiece1 : (1 / s ^ 3) * (∑ z ∈ Q.filter (fun z => sp z < c0), wv z)
      ≤ (A * B * (C_D * U * L)) * (c0 * (1 / s ^ 3)) := by
    have h1 : ∑ z ∈ Q.filter (fun z => sp z < c0), wv z ≤ A * B * (lem7Count α U c0 : ℝ) :=
      hG c0 hc0pos
    have h2 : (lem7Count α U c0 : ℝ) ≤ C_D * c0 * U * L := by
      have := hcount c0 hc0pos hc0U
      rwa [hL]
    have h3 : A * B * (lem7Count α U c0 : ℝ) ≤ A * B * (C_D * c0 * U * L) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hA hB)
    have h4 : (1 / s ^ 3) * (A * B * (C_D * c0 * U * L))
        = (A * B * (C_D * U * L)) * (c0 * (1 / s ^ 3)) := by ring
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h3) (by positivity)) (le_of_eq h4)
  have hpiecem : ∀ m ∈ Finset.range M,
      am m * (∑ z ∈ Q.filter (fun z => sp z < cm m), wv z)
        ≤ am m * (A * B * (C_D * cm m * U * L)) := by
    intro m hm
    have h1 : ∑ z ∈ Q.filter (fun z => sp z < cm m), wv z
        ≤ A * B * (lem7Count α U (cm m) : ℝ) := hG (cm m) (hcmpos m)
    have h2 : (lem7Count α U (cm m) : ℝ) ≤ C_D * cm m * U * L := by
      have := hcount (cm m) (hcmpos m) (hcmU m hm)
      rwa [hL]
    have h3 : A * B * (lem7Count α U (cm m) : ℝ) ≤ A * B * (C_D * cm m * U * L) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hA hB)
    exact mul_le_mul_of_nonneg_left (le_trans h1 h3) (le_of_lt (hampos m))
  -- ## 5. geometric summation
  have hgeo : ∑ m ∈ Finset.range M, am m * (C_D * cm m * U * L)
      ≤ (C_D * U * L) * (c0 * (1 / s ^ 3)) * (8 / 3) := by
    have e : ∀ m ∈ Finset.range M, am m * (C_D * cm m * U * L)
        = ((C_D * U * L) * (c0 * (1 / s ^ 3)))
            * (((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ (m + 1)) := by
      intro m _
      show (1 : ℝ) / ((2 : ℝ) ^ m * s) ^ 3
          * (C_D * ((2 : ℝ) ^ (m + 1) * c0) * U * L)
          = ((C_D * U * L) * (c0 * (1 / s ^ 3))) * (((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ (m + 1))
      rw [inv_pow_eight]
      ring
    have hUpos : (0 : ℝ) < U := by linarith
    have hbase : (0 : ℝ) ≤ (C_D * U * L) * (c0 * (1 / s ^ 3)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCD (le_of_lt hUpos)) hLnn)
        (mul_nonneg (le_of_lt hc0pos) (by positivity))
    calc ∑ m ∈ Finset.range M, am m * (C_D * cm m * U * L)
        = ∑ m ∈ Finset.range M, ((C_D * U * L) * (c0 * (1 / s ^ 3)))
            * (((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ (m + 1)) := Finset.sum_congr rfl e
      _ = ((C_D * U * L) * (c0 * (1 / s ^ 3)))
            * ∑ m ∈ Finset.range M, (((1 : ℝ) / 8) ^ m * (2 : ℝ) ^ (m + 1)) := by
          rw [Finset.mul_sum]
      _ ≤ ((C_D * U * L) * (c0 * (1 / s ^ 3))) * (8 / 3) :=
          mul_le_mul_of_nonneg_left (geom_mix_le M) hbase
      _ = (C_D * U * L) * (c0 * (1 / s ^ 3)) * (8 / 3) := by ring
  -- ## 6. the final arithmetic
  have hconv : c0 * (1 / s ^ 3) = 2 * K / (T * s ^ 2) := by
    rw [hc0]; field_simp
  have hfinal : (A * B * (C_D * U * L)) * (c0 * (1 / s ^ 3))
        + A * B * ((C_D * U * L) * (c0 * (1 / s ^ 3)) * (8 / 3))
      = A * B * C_D * U * L * ((22 / 3) * K / (T * s ^ 2)) := by
    rw [hconv]; ring
  -- ## assemble
  have hXX : ∑ p ∈ W, ∑ q ∈ W',
        (if s < |T * (Real.log (nu α q) - Real.log (nu α p))| then
          w p * v q / |T * (Real.log (nu α q) - Real.log (nu α p))| ^ 3 else 0)
      = ∑ z ∈ P, (if s < X z then wv z / X z ^ 3 else 0) := by
    rw [hP, Finset.sum_product]
  rw [hXX, hstep0]
  refine le_trans (Finset.sum_le_sum hpt) ?_
  rw [hrearr]
  have hpm : ∑ m ∈ Finset.range M, am m * (∑ z ∈ Q.filter (fun z => sp z < cm m), wv z)
      ≤ A * B * ∑ m ∈ Finset.range M, am m * (C_D * cm m * U * L) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have := hpiecem m hm
    calc am m * (∑ z ∈ Q.filter (fun z => sp z < cm m), wv z)
        ≤ am m * (A * B * (C_D * cm m * U * L)) := this
      _ = A * B * (am m * (C_D * cm m * U * L)) := by ring
  have hpg : A * B * ∑ m ∈ Finset.range M, am m * (C_D * cm m * U * L)
      ≤ A * B * ((C_D * U * L) * (c0 * (1 / s ^ 3)) * (8 / 3)) :=
    mul_le_mul_of_nonneg_left hgeo (mul_nonneg hA hB)
  linarith [hpiece1, hpm, hpg, hfinal]


/-! ## 7. The per-layer bound with the concrete `DP` amplitudes, and the dyadic summation -/

/-- **The per-layer far-window bound in the shape used for the layer sum.**

On the layer `ν ∈ [K,2K)` the `DP` amplitudes satisfy `a_ν ≤ 2/√K` and `b_ν ≤ 2/√K` (because
`Φ ≤ 1` and `r(ν) ≤ 2`), i.e. `A = B = 2/√K`, `AB = 4/K`; and taking the Lemma 7 box `U = 8K`
(dyadically harmless, and the layer satisfies `ν ≤ 2K ≤ 8K`) the per-layer bound of `farLayer_le`
becomes `(704/3)·C_D·K·(log(8K))²/(T s²)`. -/
theorem farLayer_le_dpAmp {α T K s C_D A B : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hK : 0 < K) (hs : 0 < s) (hsT : s ≤ T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCD : 0 ≤ C_D)
    (hAB : A * B = 4 / K)
    (M : ℕ) (hM : 2 * T / s ≤ (2 : ℝ) ^ M) (hMub : (2 : ℝ) ^ M ≤ 4 * T / s)
    (W W' : Finset (ℕ × ℕ))
    (hWbox : ∀ p ∈ W, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hW'box : ∀ p ∈ W', 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hWν : ∀ p ∈ W, K ≤ nu α p ∧ nu α p ≤ 2 * K)
    (hW'ν : ∀ p ∈ W', K ≤ nu α p ∧ nu α p ≤ 2 * K)
    (w v : ℕ × ℕ → ℝ)
    (hw0 : ∀ p ∈ W, 0 ≤ w p) (hv0 : ∀ p ∈ W', 0 ≤ v p)
    (hwA : ∀ p ∈ W, w p ≤ A) (hvB : ∀ p ∈ W', v p ≤ B)
    (hcount : ∀ c : ℝ, 0 < c → c ≤ 8 * K →
      (lem7Count α (8 * K) c : ℝ) ≤ C_D * c * (8 * K) * (Real.log (8 * K)) ^ 2) :
    ∑ p ∈ W, ∑ q ∈ W',
        (if s < |T * (Real.log (nu α q) - Real.log (nu α p))| then
          w p * v q / |T * (Real.log (nu α q) - Real.log (nu α p))| ^ 3 else 0)
      ≤ (704 / 3) * C_D * K * (Real.log (8 * K)) ^ 2 / (T * s ^ 2) := by
  have h8K : 0 < 8 * K := by linarith
  have hUK : 8 * K ≤ 8 * K := le_rfl
  have hmain := farLayer_le (α := α) (U := 8 * K) (T := T) (K := K) (s := s)
    hα hT hK hs hsT hA hB hCD hUK M hM hMub W W'
    hWbox hW'box (fun p hp => by have := (hWν p hp).2; linarith) (fun p hp => by have := (hW'ν p hp).2; linarith)
    (fun p hp => by have := (hWν p hp).2; linarith) (fun p hp => by have := (hW'ν p hp).2; linarith)
    w v hw0 hv0 hwA hvB hcount
  refine le_trans hmain ?_
  rw [hAB]
  have heq : (4 / K) * C_D * (8 * K) * (Real.log (8 * K)) ^ 2 * ((22 / 3) * K / (T * s ^ 2))
      = (704 / 3) * C_D * K * (Real.log (8 * K)) ^ 2 / (T * s ^ 2) := by
    field_simp
    ring
  exact le_of_eq heq

/-- `∑_{k<J} 2^k = 2^J − 1`. -/
theorem geom_two_eq (J : ℕ) :
    (∑ k ∈ Finset.range J, (2 : ℝ) ^ k) = (2 : ℝ) ^ J - 1 := by
  induction J with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The dyadic layer sum: `∑_{k<J} 2^k ≤ 2^J ≤ 2N` when `2^J ≤ 2N`. -/
theorem geom_two_le {J : ℕ} {N : ℝ} (h : (2 : ℝ) ^ J ≤ 2 * N) :
    (∑ k ∈ Finset.range J, (2 : ℝ) ^ k) ≤ 2 * N := by
  rw [geom_two_eq]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  linarith

end D4
