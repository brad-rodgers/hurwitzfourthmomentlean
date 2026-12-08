import Dyadic

noncomputable section
namespace D4

/-!
# Lemma 7 at a threshold where `(log U₀) ^ (-10) ≤ α` holds

`Lemma7Hyp α` supplies `C > 0` and `U₀ ≥ 3` such that the near-collision count is bounded for
every `U ≥ U₀` and every width `c` with `(log U) ^ (-10) ≤ c ≤ α`.

The dyadic proof of `NearCollisionSum` uses the width

`c_k = max ((C₀ / T) * min (2 ^ (k+2)) (2 * X)) ((log (max U₀ (2 ^ (k+2)))) ^ (-10))`

and has to check `c_k ≤ α`.  The first entry is `≤ α / 3` when `6 C₀ δ_T ≤ α`; the second is
`≤ (log U₀) ^ (-10)` because `(log ·) ^ (-10)` is antitone on `[3, ∞)`.  So the missing side
condition is `(log U₀) ^ (-10) ≤ α`.

Nothing in `Lemma7Hyp` forces that — but `U₀` may be *raised* (the estimate only gets easier when
the threshold grows) and `(log ·) ^ (-10)` decreases to `0`.  Raising `U₀` only increases the
constant of the final bound, which is allowed to depend on `α`.  This file does that:

* `exists_threshold_log_rpow` : for every `α > 0` there is `V ≥ 3` with `(log V) ^ (-10) ≤ α`;
* `log_rpow_neg_ten_antitone` : `(log ·) ^ (-10)` is antitone on `[3, ∞)`;
* `lemma7_budget` : from `Lemma7Hyp α` and the Diophantine data `ρ, c₁` it produces `C > 0` and
  a threshold `U₀ ≥ 3` with **both** `(log U₀) ^ (-10) ≤ α` and the full estimate.

`Lemma7Est α C U₀` is the estimate alone, with the threshold split off; it is extensionally the
`∀ U c, ...` part of `Lemma7Hyp`, so consumers (`window_budget`, `dyadic_budget_sum`, the
assembly) can take `h7 : Lemma7Est α C U₀` and get `hU₀α` from the same package.
-/

/-- The estimate part of `Lemma7Hyp`, with the choice of `C` and of the threshold `U₀` split off. -/
def Lemma7Est (α C U₀ : ℝ) : Prop :=
  ∀ (U c : ℝ), U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
    (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2

/-- The estimate survives raising the threshold: `U₀` is only a lower bound on the height. -/
theorem lemma7Est_mono_threshold {α C U₀ U₀' : ℝ} (h : Lemma7Est α C U₀) (hU : U₀ ≤ U₀') :
    Lemma7Est α C U₀' :=
  fun U c hU' => h U c (le_trans hU hU')

/-- `(log ·) ^ (-10)` is antitone on `[3, ∞)`. -/
theorem log_rpow_neg_ten_antitone {U₀ U : ℝ} (h₀ : 3 ≤ U₀) (hU : U₀ ≤ U) :
    (Real.log U) ^ (-(10 : ℝ)) ≤ (Real.log U₀) ^ (-(10 : ℝ)) := by
  have h1 : (1 : ℝ) < U₀ := by linarith
  have hU1 : (1 : ℝ) < U := by linarith
  have hpos : 0 < Real.log U₀ := Real.log_pos h1
  have hle : Real.log U₀ ≤ Real.log U := Real.log_le_log (by linarith) hU
  exact Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)

/-- For every `α > 0` there is a threshold `V ≥ 3` with `(log V) ^ (-10) ≤ α`. -/
theorem exists_threshold_log_rpow {α : ℝ} (hα : 0 < α) :
    ∃ V : ℝ, 3 ≤ V ∧ (Real.log V) ^ (-(10 : ℝ)) ≤ α := by
  set A : ℝ := α ^ (-(1 / 10 : ℝ)) with hAdef
  have hA : 0 < A := Real.rpow_pos_of_pos hα _
  refine ⟨max 3 (Real.exp A), le_max_left _ _, ?_⟩
  have hAle : A ≤ Real.log (max 3 (Real.exp A)) := by
    have h1 : Real.log (Real.exp A) = A := Real.log_exp A
    have h2 : Real.exp A ≤ max 3 (Real.exp A) := le_max_right _ _
    have h3 : Real.log (Real.exp A) ≤ Real.log (max 3 (Real.exp A)) :=
      Real.log_le_log (Real.exp_pos A) h2
    linarith
  have hpow : (Real.log (max 3 (Real.exp A))) ^ (-(10 : ℝ)) ≤ A ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hA hAle (by norm_num)
  have hAA : A ^ (-(10 : ℝ)) = α := by
    rw [hAdef, ← Real.rpow_mul (le_of_lt hα)]
    have h1 : (-(1 / 10 : ℝ)) * (-(10 : ℝ)) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  rw [hAA] at hpow
  exact hpow

/-- **Lemma 7 at a usable threshold.**  For `α > 0` and Diophantine data `ρ > 1`, `c₁ > 0`,
Lemma 7 holds with some `C > 0` and a threshold `U₀ ≥ 3` which in addition satisfies
`(log U₀) ^ (-10) ≤ α`, so that every width of the form
`max (...) ((log (max U₀ K)) ^ (-10))` can be kept `≤ α`. -/
theorem lemma7_budget {α : ℝ} (hα : 0 < α) (h7 : Lemma7Hyp α) {ρ c1 : ℝ}
    (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 3 ≤ U₀ ∧ (Real.log U₀) ^ (-(10 : ℝ)) ≤ α ∧
      Lemma7Est α C U₀ := by
  obtain ⟨C, hC, U₀, hU₀3, hU₀⟩ := h7 ρ c1 hρ hc1 hexp
  obtain ⟨V, hV3, hV⟩ := exists_threshold_log_rpow hα
  refine ⟨C, hC, max U₀ V, le_trans hU₀3 (le_max_left _ _), ?_, ?_⟩
  · exact le_trans (log_rpow_neg_ten_antitone hV3 (le_max_right _ _)) hV
  · exact lemma7Est_mono_threshold (show Lemma7Est α C U₀ from hU₀) (le_max_left _ _)

/-- The same package, stated with the threshold already at least an arbitrary `A`.  Any consumer
that wants `U₀ ≥ A` (for instance `U₀ ≥ 3` together with the floor condition) can use this. -/
theorem lemma7_budget_large {α : ℝ} (hα : 0 < α) (h7 : Lemma7Hyp α) {ρ c1 : ℝ}
    (hρ : 1 < ρ) (hc1 : 0 < c1)
    (hexp : ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)|)
    {A : ℝ} (_hA : 3 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, A ≤ U₀ ∧ (Real.log U₀) ^ (-(10 : ℝ)) ≤ α ∧
      Lemma7Est α C U₀ := by
  obtain ⟨C, hC, U₀, hU₀3, hU₀α, hU₀⟩ := lemma7_budget hα h7 hρ hc1 hexp
  obtain ⟨V, hV3, hV⟩ := exists_threshold_log_rpow hα
  refine ⟨C, hC, max (max U₀ A) V, le_trans (le_max_right _ _) (le_max_left _ _), ?_, ?_⟩
  · exact le_trans (log_rpow_neg_ten_antitone hV3 (le_max_right _ _)) hV
  · exact lemma7Est_mono_threshold hU₀ (le_trans (le_max_left _ _) (le_max_left _ _))

/-- **The floor condition is exactly what the window width needs.**  If `U₀ ≥ 3` and
`(log U₀) ^ (-10) ≤ α` then for every `K ≥ 1` the floor entry `(log (max U₀ K)) ^ (-10)` of the
window width is `≤ α`. -/
theorem log_rpow_neg_ten_max_le {α U₀ K : ℝ} (h₀ : 3 ≤ U₀)
    (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α) :
    (Real.log (max U₀ K)) ^ (-(10 : ℝ)) ≤ α :=
  le_trans (log_rpow_neg_ten_antitone h₀ (le_max_left _ _)) hU₀α

/-! ## The other half of the width side condition: `(C₀ / T) * min K (2X) ≤ α`

`window_budget` has to produce a width `c_k ≤ α`.  Its two entries are handled by
`window_width_min_le_alpha` (this file, from `6 C₀ δ_T ≤ α` and `X ≤ cutN T`) and by
`log_rpow_neg_ten_max_le` (from `(log U₀) ^ (-10) ≤ α`), so `max_le` closes the side condition.
-/

theorem delta_pos {T : ℝ} (hT : 1 < T) : 0 < delta T :=
  Real.rpow_pos_of_pos (Real.log_pos hT) _

theorem cutN_pos {T : ℝ} (hT : 1 < T) : 0 < cutN T :=
  mul_pos (delta_pos hT) (by linarith)

/-- The `min` entry of the window width is `≤ α`, from `6 C₀ δ_T ≤ α` and `X ≤ cutN T`. -/
theorem window_width_min_le_alpha {α C₀ T X K' : ℝ} (hC₀ : 0 < C₀) (hT : 1 < T)
    (h6 : 6 * C₀ * delta T ≤ α) (hXc : X ≤ cutN T) :
    (C₀ / T) * min K' (2 * X) ≤ α := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hCT : 0 ≤ C₀ / T := le_of_lt (div_pos hC₀ hT0)
  have hmin : min K' (2 * X) ≤ 2 * cutN T :=
    le_trans (min_le_right _ _) (by linarith)
  have h1 : (C₀ / T) * min K' (2 * X) ≤ (C₀ / T) * (2 * cutN T) :=
    mul_le_mul_of_nonneg_left hmin hCT
  have h2 : (C₀ / T) * (2 * cutN T) = 2 * C₀ * delta T := by
    have hTne : T ≠ 0 := ne_of_gt hT0
    have hstep : (C₀ / T) * (2 * cutN T) = ((C₀ / T) * T) * (2 * delta T) := by
      unfold cutN; ring
    rw [hstep, div_mul_cancel₀ C₀ hTne]
    ring
  have hd : 0 < delta T := delta_pos hT
  have h3 : 2 * C₀ * delta T ≤ 6 * C₀ * delta T := by nlinarith [mul_pos hC₀ hd]
  linarith

/-- **The full width side condition.**  With `6 C₀ δ_T ≤ α`, `X ≤ cutN T`, `U₀ ≥ 3` and
`(log U₀) ^ (-10) ≤ α`, the width of the level-`k` window is at most `α` —
i.e. `Lemma7Hyp`'s hypothesis `c ≤ α` can be met at every window. -/
theorem window_width_le_alpha {α C₀ T X U₀ : ℝ} (hC₀ : 0 < C₀) (hT : 3 ≤ T)
    (h6 : 6 * C₀ * delta T ≤ α) (hXc : X ≤ cutN T) (h₀ : 3 ≤ U₀)
    (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α) (k : ℕ) :
    max ((C₀ / T) * min ((2 : ℝ) ^ (k + 2)) (2 * X))
        ((Real.log (max U₀ ((2 : ℝ) ^ (k + 2)))) ^ (-(10 : ℝ))) ≤ α :=
  max_le (window_width_min_le_alpha hC₀ (by linarith) h6 hXc)
    (log_rpow_neg_ten_max_le h₀ hU₀α)

/-! ## A near-collision partner of the level-`k` window stays in the three-window band

The near-collision condition does *not* keep `p'` inside `dyadWin k`: with `ν_p ∈ [2^k, 2^(k+2))`
and `|log ν_p - log ν_p'| ≤ ε` one only gets `ν_p' ∈ [ν_p e^{-ε}, ν_p e^{ε})`.  When
`ε ≤ log 2` this is contained in `[2^k / 2, 2^(k+2) + 2)`, which meets the `Nat.log` bins
`k-1, k, k+1` and, in a sliver of width `2`, the bin `k+2`.  That is the containment a
cross-window per-window budget needs (or filter `suppBox` by the real interval instead of by
windows, which avoids the bin bookkeeping entirely). -/

theorem nu_near_band {α X C₀ T : ℝ} (hα : 0 < α) (hεT : C₀ / T ≤ Real.log 2)
    {k : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ dyadWin α X k)
    (hnear : |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T) :
    (2 : ℝ) ^ k / 2 ≤ nu α p' ∧ nu α p' < (2 : ℝ) ^ (k + 2) + 2 := by
  have hν : 0 < nu α p := nu_pos hα p
  have hν' : 0 < nu α p' := nu_pos hα p'
  have h1 : Real.log (nu α p) - Real.log (nu α p') ≤ C₀ / T := (abs_le.mp hnear).2
  have h2 : Real.log (nu α p') - Real.log (nu α p) ≤ C₀ / T := by
    have := (abs_le.mp hnear).1
    linarith
  have hexp2 : Real.exp (C₀ / T) ≤ 2 := by
    have h := Real.exp_le_exp.mpr hεT
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hexppos : 0 < Real.exp (C₀ / T) := Real.exp_pos _
  have hupper : nu α p ≤ nu α p' * Real.exp (C₀ / T) := by
    refine (Real.log_le_log_iff hν (mul_pos hν' hexppos)).mp ?_
    rw [Real.log_mul (ne_of_gt hν') (ne_of_gt hexppos), Real.log_exp]
    linarith
  have hlow : nu α p' ≤ nu α p * Real.exp (C₀ / T) := by
    refine (Real.log_le_log_iff hν' (mul_pos hν hexppos)).mp ?_
    rw [Real.log_mul (ne_of_gt hν) (ne_of_gt hexppos), Real.log_exp]
    linarith
  constructor
  · have hge := dyadWin_nu_ge hα hp
    nlinarith [hupper, hexp2]
  · have hlt := dyadWin_nu_lt hp
    have h3 : nu α p' < ((2 : ℝ) ^ (k + 1) + 1) * 2 := by nlinarith [hlow, hexp2, hlt]
    calc nu α p' < ((2 : ℝ) ^ (k + 1) + 1) * 2 := h3
      _ = (2 : ℝ) ^ (k + 2) + 2 := by rw [pow_succ]; ring

/-- The coarser form of `nu_near_band`: a near-collision partner of the level-`k` window has
`ν_{p'} < 2 ^ (k + 3)`, i.e. it lies in one of the bins `k-1, k, k+1, k+2`. -/
theorem nu_near_band_lt_pow {α X C₀ T : ℝ} (hα : 0 < α) (hεT : C₀ / T ≤ Real.log 2)
    {k : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ dyadWin α X k)
    (hnear : |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T) :
    (2 : ℝ) ^ k / 2 ≤ nu α p' ∧ nu α p' < (2 : ℝ) ^ (k + 3) := by
  obtain ⟨h1, h2⟩ := nu_near_band hα hεT hp hnear
  refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have h5 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    have h6 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have h4 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) * 2 := by rw [pow_succ]
  rw [h4]
  linarith

/-! ## From `IrrExp` to Lemma 7's Diophantine hypothesis

`Lemma7Hyp α` consumes a *homogeneous* Diophantine lower bound

`hexp ρ c₁ : ∀ m k : ℤ, 1 ≤ k → c₁ * k ^ (-ρ) ≤ |k * α - m|`

with `ρ > 1`, while the pinned hypothesis of Theorem 1 is the *inhomogeneous* `IrrExp α mu`
(`∃ c > 0, ∀ p q : ℕ, 1 ≤ q → c * q ^ (-mu) ≤ |α - p / q|`).

Multiplying by `q` turns the latter into `c * q ^ (1 - mu) ≤ |q * α - p|`, and `q ^ (-ρ)` is
smaller than `q ^ (1 - mu)` whenever `ρ ≥ mu - 1` and `q ≥ 1`.  So every `IrrExp α mu` supplies
`hexp ρ c₁` for any exponent `ρ ≥ mu - 1` - in particular for some `ρ > 1`, whatever `mu` is.
That is the bridge needed to instantiate `Lemma7Hyp` in the final assembly.
-/

/-- `IrrExp` in the homogeneous form used by `Lemma7Hyp`, with any exponent `ρ ≥ mu - 1`. -/
theorem hexp_of_irrExp {α mu ρ : ℝ} (hirr : IrrExp α mu) (hρ : mu - 1 ≤ ρ) :
    ∃ c1 : ℝ, 0 < c1 ∧
      ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)| := by
  obtain ⟨c, hc, hb⟩ := hirr
  refine ⟨c, hc, fun m k hk => ?_⟩
  have hk0 : (0 : ℤ) ≤ k := by linarith
  set q : ℕ := k.toNat with hqdef
  have hqk : (q : ℤ) = k := by simp [hqdef, Int.toNat_of_nonneg hk0]
  have hqkR : (q : ℝ) = (k : ℝ) := by
    rw [← hqk]; push_cast; ring
  have hq1 : 1 ≤ q := by
    have h : (1 : ℤ) ≤ (q : ℤ) := by rw [hqk]; exact hk
    exact_mod_cast h
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hbq := hb m q hq1
  have hmul : c * (q : ℝ) ^ (-mu) * (q : ℝ) ≤ |α - (m : ℝ) / (q : ℝ)| * (q : ℝ) :=
    mul_le_mul_of_nonneg_right hbq (le_of_lt hqpos)
  have hright : |α - (m : ℝ) / (q : ℝ)| * (q : ℝ) = |(k : ℝ) * α - (m : ℝ)| := by
    have h2 : (α - (m : ℝ) / (q : ℝ)) * (q : ℝ) = (q : ℝ) * α - (m : ℝ) := by
      field_simp
    calc |α - (m : ℝ) / (q : ℝ)| * (q : ℝ)
        = |α - (m : ℝ) / (q : ℝ)| * |(q : ℝ)| := by simp only [abs_of_pos hqpos]
      _ = |(α - (m : ℝ) / (q : ℝ)) * (q : ℝ)| := (abs_mul _ _).symm
      _ = |(q : ℝ) * α - (m : ℝ)| := by rw [h2]
      _ = |(k : ℝ) * α - (m : ℝ)| := by rw [hqkR]
  have hleft : c * (q : ℝ) ^ (-mu) * (q : ℝ) = c * (q : ℝ) ^ (1 - mu) := by
    have h1 : (q : ℝ) ^ (1 - mu) = (q : ℝ) ^ (-mu) * (q : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hqpos, Real.rpow_one, mul_comm (q : ℝ)]
    rw [h1, mul_assoc]
  have hstep : c * (q : ℝ) ^ (-ρ) ≤ c * (q : ℝ) ^ (1 - mu) := by
    have hle : (q : ℝ) ^ (-ρ) ≤ (q : ℝ) ^ (1 - mu) :=
      Real.rpow_le_rpow_of_exponent_le hq1R (by linarith)
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hc)
  have hfin : c * (q : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)| := by linarith
  rw [hqkR] at hfin
  exact hfin

/-- The existence form: every `IrrExp α mu` supplies Lemma 7's hypothesis with an exponent
`ρ > 1`. -/
theorem exists_hexp_of_irrExp {α mu : ℝ} (hirr : IrrExp α mu) :
    ∃ ρ c1 : ℝ, 1 < ρ ∧ 0 < c1 ∧
      ∀ (m k : ℤ), 1 ≤ k → c1 * (k : ℝ) ^ (-ρ) ≤ |(k : ℝ) * α - (m : ℝ)| := by
  have h2 : (2 : ℝ) ≤ max mu 2 := le_max_right _ _
  obtain ⟨c1, hc1, h⟩ := hexp_of_irrExp (ρ := max mu 2) hirr (by
    have h3 := le_max_left mu (2 : ℝ)
    linarith)
  exact ⟨max mu 2, c1, by linarith, hc1, h⟩

/-! The bridge composed with `lemma7_budget`: `IrrExp α mu` alone yields the threshold and the
estimate in the shape the dyadic proof consumes, with `(log U₀) ^ (-10) ≤ α` available. -/
theorem lemma7_est_of_irrExp {α mu : ℝ} (hα : 0 < α) (hirr : IrrExp α mu) (h7 : Lemma7Hyp α) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 3 ≤ U₀ ∧ (Real.log U₀) ^ (-(10 : ℝ)) ≤ α ∧
      Lemma7Est α C U₀ := by
  obtain ⟨ρ, c1, hρ, hc1, hexp⟩ := exists_hexp_of_irrExp hirr
  exact lemma7_budget hα h7 hρ hc1 hexp


end D4

/-! ## Axiom audit -/

#print axioms D4.lemma7Est_mono_threshold
#print axioms D4.log_rpow_neg_ten_antitone
#print axioms D4.exists_threshold_log_rpow
#print axioms D4.lemma7_budget
#print axioms D4.lemma7_budget_large
#print axioms D4.window_width_min_le_alpha
#print axioms D4.window_width_le_alpha
#print axioms D4.nu_near_band
#print axioms D4.nu_near_band_lt_pow
#print axioms D4.hexp_of_irrExp
#print axioms D4.exists_hexp_of_irrExp
#print axioms D4.lemma7_est_of_irrExp
