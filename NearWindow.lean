import All
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# The near-window estimate

The report's remaining gap for Proposition 11 is the *near window* count

  `∑_{ν,ν'} a_ν b_ν' · 1_{|T·log(ν'/ν)| ≤ s} ≤ C₁(1 + log T) + C₂ δ_T s (log T)²`

where `a_ν = r(ν)Φ(ν/cutN T)/√ν` (supported on `ν ≤ 2 cutN T`) and
`b_ν = r(ν)(Φ(ν/cutX T) − Φ(ν/cutN T))/√ν`.

This file proves the part of it that needs Lemma 7, i.e. the count of *distinct* product pairs
(the diagonal `ν = ν'` is excluded — a separate `O(1 + log T)` term):

* §1 `window_sum_le_gen`: a two-weight version of `window_sum_le` (Prop9.lean), so that the two
  amplitudes `a` and `b` can differ.  `card_near_le_lem7Count` is reused verbatim.
* §2 the dyadic layer decomposition of the window sum: the outer index is partitioned by
  `dyadWin α (cutN T) k` and, on the near window, the inner index is forced into
  `dyadNbr α X k` (three-window neighbourhood, two different cutoffs).
* §3 the per-layer bound `(2/2^k) · C · c_k · U_k · (log U_k)²` from `Lemma7Est`.
* §4 the geometric summation over the layers.
-/

namespace D4

/-! ## 0. The summand -/

/-- The summand of the near-window double sum: `a p · b p'` on the log-near window of half-width
`s/T`, and `0` off it.  Exact collisions `ν_p = ν_{p'}` are excluded (they form the diagonal). -/
noncomputable def nearTerm (α T s : ℝ) (a b : ℕ × ℕ → ℝ) (p p' : ℕ × ℕ) : ℝ :=
  if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
      |Real.log (nu α p) - Real.log (nu α p')| ≤ s / T) then a p * b p' else 0

/-- The near part of the cross sum, at the index level. -/
noncomputable def nearWinSum (α T s X : ℝ) (a b : ℕ × ℕ → ℝ) : ℝ :=
  ∑ p ∈ suppBox α (cutN T), ∑ p' ∈ suppBox α X, nearTerm α T s a b p p'

/-! ## 1. A two-weight version of `window_sum_le` -/

/-- **Two-weight window counting.**  If `a p · b p' ≤ Wt` on `W × W'`, and every log-near pair has
`|ν_p − ν_{p'}| < c`, then the near part of the double sum is at most `Wt · lem7Count α U c`. -/
theorem window_sum_le_gen {α c ε U Wt : ℝ} (hα : 0 < α) (hWt : 0 ≤ Wt)
    (W W' : Finset (ℕ × ℕ)) (a b : ℕ × ℕ → ℝ)
    (hWbox : ∀ p ∈ W, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hW'box : ∀ p ∈ W', 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hWU : ∀ p ∈ W, nu α p ≤ U) (hW'U : ∀ p ∈ W', nu α p ≤ U)
    (hw : ∀ p ∈ W, ∀ p' ∈ W', a p * b p' ≤ Wt)
    (hdist : ∀ p ∈ W, ∀ p' ∈ W',
      |Real.log (nu α p) - Real.log (nu α p')| ≤ ε → |nu α p - nu α p'| < c) :
    ∑ p ∈ W, ∑ p' ∈ W',
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ ε)
          then a p * b p' else 0)
      ≤ Wt * (lem7Count α U c : ℝ) := by
  classical
  have hstep1 : ∑ p ∈ W, ∑ p' ∈ W',
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ ε)
          then a p * b p' else 0)
      = ∑ q ∈ (W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)), a q.1 * b q.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  have hcard : ((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
          |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε))).card
      ≤ lem7Count α U c := by
    have hsub : (W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε))
        ⊆ (W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
            nstar α q.1.1 * nstar α q.1.2 ≤ U ∧
              nstar α q.2.1 * nstar α q.2.2 ≤ U ∧
                0 < |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| ∧
                  |nstar α q.1.1 * nstar α q.1.2 - nstar α q.2.1 * nstar α q.2.2| < c) := by
      intro q hq
      obtain ⟨hqmem, hqne, hνne, hlog⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqmem
      refine Finset.mem_filter.mpr ⟨hqmem, hWU q.1 hq1, hW'U q.2 hq2, ?_, ?_⟩
      · show 0 < |nu α q.1 - nu α q.2|
        rw [abs_pos]
        exact sub_ne_zero.mpr (Ne.symm hνne)
      · show |nu α q.1 - nu α q.2| < c
        exact hdist q.1 hq1 q.2 hq2 hlog
    exact le_trans (Finset.card_le_card hsub)
      (card_near_le_lem7Count hα W W' hWbox hW'box hWU hW'U)
  calc ∑ p ∈ W, ∑ p' ∈ W',
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |Real.log (nu α p) - Real.log (nu α p')| ≤ ε)
          then a p * b p' else 0)
      = ∑ q ∈ (W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)), a q.1 * b q.2 := hstep1
    _ ≤ ∑ q ∈ (W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε)), Wt := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hqmem, hqne, hνne, hlog⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqmem
        exact hw q.1 hq1 q.2 hq2
    _ = Wt * (((W ×ˢ W').filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          (q.2 ≠ q.1 ∧ nu α q.2 ≠ nu α q.1 ∧
            |Real.log (nu α q.1) - Real.log (nu α q.2)| ≤ ε))).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Wt * (lem7Count α U c : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hWt
        exact_mod_cast hcard

/-! ## 2. The dyadic layer decomposition of the near-window sum -/

/-- **A near partner lies in the neighbourhood window, for two different cutoffs.** -/
theorem mem_dyadNbr_of {α X X' : ℝ} (hα : 0 < α) {C₀ T : ℝ} (hlog2 : C₀ / T ≤ Real.log 2)
    {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ dyadWin α X k) {p' : ℕ × ℕ} (hp' : p' ∈ suppBox α X')
    (h : |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T) : p' ∈ dyadNbr α X' k := by
  have hle := abs_le.mp h
  have h1 : nu α p' ≤ 2 * nu α p := nu_le_two_mul hα (by linarith [hle.2])
  have h2 : nu α p / 2 ≤ nu α p' := half_le_nu hα (by linarith [hle.1])
  have hlt : nu α p < (2 : ℝ) ^ (k + 2) := dyadWin_nu_lt_pow hp
  have hge : (2 : ℝ) ^ k ≤ nu α p := dyadWin_nu_ge hα hp
  rw [dyadNbr, Finset.mem_filter]
  refine ⟨hp', ?_, ?_⟩
  · have : (2 : ℝ) ^ k / 2 ≤ nu α p / 2 := by linarith
    linarith
  · have h2' : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 from rfl, pow_succ]; ring
    rw [h2']; linarith

/-- **The layer decomposition.** -/
theorem nearWinSum_le_layers {α X T s : ℝ} (hα : 0 < α)
    (hε : s / T ≤ Real.log 2) {J : ℕ} (hJ1 : 2 * cutN T ≤ (2 : ℝ) ^ J)
    {a b : ℕ × ℕ → ℝ} :
    nearWinSum α T s X a b
      ≤ ∑ k ∈ Finset.range (J + 1), ∑ p ∈ dyadWin α (cutN T) k, ∑ p' ∈ dyadNbr α X k,
          nearTerm α T s a b p p' := by
  classical
  have hbU : (∑ p ∈ (Finset.range (J + 1)).biUnion (fun k => dyadWin α (cutN T) k),
        ∑ p' ∈ suppBox α X, nearTerm α T s a b p p')
      = ∑ k ∈ Finset.range (J + 1), ∑ p ∈ dyadWin α (cutN T) k, ∑ p' ∈ suppBox α X,
          nearTerm α T s a b p p' :=
    Finset.sum_biUnion (s := Finset.range (J + 1))
      (t := fun k => dyadWin α (cutN T) k)
      (f := fun p : ℕ × ℕ => ∑ p' ∈ suppBox α X, nearTerm α T s a b p p')
      (fun k _ l _ hkl => dyadWin_disjoint hkl)
  have hstep : nearWinSum α T s X a b
      = ∑ k ∈ Finset.range (J + 1), ∑ p ∈ dyadWin α (cutN T) k, ∑ p' ∈ suppBox α X,
          nearTerm α T s a b p p' := by
    unfold nearWinSum
    rw [dyad_partition (α := α) (X := cutN T) hα hJ1]
    exact hbU
  rw [hstep]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun p hp => ?_
  have hzero : ∀ x ∈ suppBox α X, x ∉ dyadNbr α X k → nearTerm α T s a b p x = 0 := by
    intro p' hp'supp hp'nbr
    rw [nearTerm, if_neg]
    rintro ⟨-, hne, hlog⟩
    exact hp'nbr (mem_dyadNbr_of (α := α) (X := cutN T) (X' := X) (C₀ := s) hα hε hp hp'supp hlog)
  exact le_of_eq (Finset.sum_subset (s₁ := dyadNbr α X k) (s₂ := suppBox α X)
    (dyadNbr_subset_suppBox k) (f := fun p' => nearTerm α T s a b p p') hzero).symm

/-! ## 3. The per-layer bound -/

/-- The per-layer width `c_k = max ((s/T)·min (2^(k+3)) (2X)) ((log U_k)^{-10})`. -/
noncomputable def nearWidth (X T s U₀ : ℝ) (k : ℕ) : ℝ :=
  max ((s / T) * min ((2 : ℝ) ^ (k + 3)) (2 * X))
    ((Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ (-(10 : ℝ)))

/-- The per-layer height `U_k = max U₀ 2^(k+3)`. -/
noncomputable def nearHeight (U₀ : ℝ) (k : ℕ) : ℝ := max U₀ ((2 : ℝ) ^ (k + 3))

/-- **The per-layer bound.** -/
theorem layer_le {α C U₀ X T s : ℝ} (hα : 0 < α)
    (hU₀ : 3 ≤ U₀) (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α)
    (hEst : ∀ (U c : ℝ), U₀ ≤ U → (Real.log U) ^ (-(10 : ℝ)) ≤ c → c ≤ α →
      (lem7Count α U c : ℝ) ≤ C * c * U * (Real.log U) ^ 2)
    (hT : 0 < T) (hX : cutN T ≤ X) (hs : 0 < s)
    {a b : ℕ × ℕ → ℝ} (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ p, 0 ≤ b p)
    (haB : ∀ p ∈ suppBox α (cutN T), a p ≤ (nu α p) ^ (-(1 / 2 : ℝ)))
    (hbB : ∀ p ∈ suppBox α X, b p ≤ (nu α p) ^ (-(1 / 2 : ℝ)))
    (k : ℕ) (hck : (s / T) * (2 : ℝ) ^ (k + 3) ≤ α) :
    ∑ p ∈ dyadWin α (cutN T) k, ∑ p' ∈ dyadNbr α X k, nearTerm α T s a b p p'
      ≤ (2 / (2 : ℝ) ^ k) * (C * nearWidth X T s U₀ k * nearHeight U₀ k
          * (Real.log (nearHeight U₀ k)) ^ 2) := by
  classical
  set K : ℝ := (2 : ℝ) ^ k with hKdef
  set P : ℝ := (2 : ℝ) ^ (k + 3) with hPdef
  set U : ℝ := max U₀ P with hUdef
  have hKpos : 0 < K := by rw [hKdef]; positivity
  have hPpos : 0 < P := by rw [hPdef]; positivity
  have hU₀U : U₀ ≤ U := le_max_left _ _
  have hPU : P ≤ U := le_max_right _ _
  have hU3 : 3 ≤ U := le_trans hU₀ hU₀U
  have hlogUpos : 0 < Real.log U := Real.log_pos (by linarith)
  have hlogU₀pos : 0 < Real.log U₀ := Real.log_pos (by linarith)
  have hTpos : (0 : ℝ) < T := hT
  have hεpos : (0 : ℝ) < s / T := div_pos hs hTpos
  have hK2 : (0 : ℝ) < K / 2 := by linarith
  -- the distance implication
  have hdist : ∀ p ∈ dyadWin α (cutN T) k, ∀ p' ∈ dyadNbr α X k,
      |Real.log (nu α p) - Real.log (nu α p')| ≤ s / T →
        |nu α p - nu α p'| < nearWidth X T s U₀ k := by
    intro p hp p' hp' hlog
    have h1 := abs_sub_nu_le_max_mul hα p p'
    have hmaxlt : max (nu α p) (nu α p') < min P (2 * X) := by
      rw [max_lt_iff]
      have h4 : P = (2 : ℝ) ^ (k + 2) * 2 := by rw [hPdef, pow_succ]
      refine ⟨lt_min ?_ ?_, lt_min (by rw [hPdef]; exact dyadNbr_hi hp') (dyadNbr_supp hp')⟩
      · rw [h4]; nlinarith [dyadWin_nu_lt_pow hp, hPpos]
      · exact lt_of_lt_of_le (dyadWin_supp hp) (by linarith)
    have hmaxnn : (0 : ℝ) ≤ max (nu α p) (nu α p') :=
      le_of_lt (lt_of_lt_of_le (nu_pos hα p) (le_max_left _ _))
    have hstep : max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')|
        < min P (2 * X) * (s / T) :=
      calc max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')|
          ≤ max (nu α p) (nu α p') * (s / T) := mul_le_mul_of_nonneg_left hlog hmaxnn
        _ < min P (2 * X) * (s / T) := mul_lt_mul_of_pos_right hmaxlt hεpos
    calc |nu α p - nu α p'|
        ≤ max (nu α p) (nu α p') * |Real.log (nu α p) - Real.log (nu α p')| := h1
      _ < min P (2 * X) * (s / T) := hstep
      _ = (s / T) * min P (2 * X) := by ring
      _ ≤ nearWidth X T s U₀ k := le_max_left _ _
  -- the width lies in `[(log U)^{-10}, α]`
  have hwidth_le : nearWidth X T s U₀ k ≤ α := by
    refine max_le ?_ ?_
    · refine le_trans ?_ hck
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hεpos)
      rw [hPdef]
      exact min_le_left _ _
    · have hmono : (Real.log U) ^ (-(10 : ℝ)) ≤ (Real.log U₀) ^ (-(10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hlogU₀pos (Real.log_le_log (by linarith) hU₀U) (by norm_num)
      exact le_trans hmono hU₀α
  have hwidth_log : (Real.log U) ^ (-(10 : ℝ)) ≤ nearWidth X T s U₀ k := le_max_right _ _
  -- the weight bound
  have hw : ∀ p ∈ dyadWin α (cutN T) k, ∀ p' ∈ dyadNbr α X k, a p * b p' ≤ 2 / K := by
    intro p hp p' hp'
    have hp1 : K / 2 ≤ nu α p := by rw [hKdef]; linarith [dyadWin_nu_ge hα hp]
    have hp2 : K / 2 ≤ nu α p' := by rw [hKdef]; exact dyadNbr_lo hp'
    have hmono : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      fun hx hxy => Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)
    have ha' : a p ≤ (K / 2) ^ (-(1 / 2 : ℝ)) :=
      le_trans (haB p (dyadWin_subset_suppBox k hp)) (hmono (by linarith) hp1)
    have hb' : b p' ≤ (K / 2) ^ (-(1 / 2 : ℝ)) :=
      le_trans (hbB p' (dyadNbr_subset_suppBox k hp')) (hmono (by linarith) hp2)
    have hnn : 0 ≤ (K / 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hK2) _
    calc a p * b p' ≤ (K / 2) ^ (-(1 / 2 : ℝ)) * (K / 2) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul ha' hb' (hb0 p') hnn
      _ = (K / 2) ^ ((-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ))) := (Real.rpow_add hK2 _ _).symm
      _ = (K / 2) ^ (-(1 : ℝ)) := by norm_num
      _ = 2 / K := by rw [Real.rpow_neg_one]; field_simp
  have hmain := window_sum_le_gen (α := α) (c := nearWidth X T s U₀ k) (ε := s / T)
    (U := U) (Wt := 2 / K) hα (by positivity)
    (dyadWin α (cutN T) k) (dyadNbr α X k) a b
    (fun p hp => dyadWin_box hp) (fun p hp => dyadNbr_box hp)
    (fun p hp => by
      have h5 : nu α p < P := by
        rw [hPdef]
        have h4 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) * 2 := by rw [pow_succ]
        rw [h4]; nlinarith [dyadWin_nu_lt_pow hp, hPpos]
      linarith)
    (fun p hp => by
      have h5 : nu α p < P := by rw [hPdef]; exact dyadNbr_hi hp
      linarith)
    hw hdist
  refine le_trans hmain ?_
  have hEst' := hEst U (nearWidth X T s U₀ k) hU₀U hwidth_log hwidth_le
  have hnn : (0 : ℝ) ≤ 2 / K := by positivity
  have hUeq : U = nearHeight U₀ k := rfl
  rw [hUeq] at hEst'
  exact mul_le_mul_of_nonneg_left hEst' hnn

/-! ## 4. The geometric summation over the layers -/

/-- `∑_{k=0}^{J} 2^k ≤ 2^{J+1}`. -/
lemma geom_two_pow_sum_le (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (J + 1) := by
  induction J with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      have h2 : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      have h3 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [h2]
      nlinarith [ih, h1]

/-- `∑_{k=0}^{J} 2/2^k = 4 − 4/2^{J+1}` (the exact geometric sum). -/
lemma geom_two_div_sum (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), 2 / (2 : ℝ) ^ k = 4 - 4 / (2 : ℝ) ^ (J + 1) := by
  induction J with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (n + 1) := by
        rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ]; ring
      have hp : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      rw [h2]
      field_simp
      ring

/-- `(2/2^k)·2^{k+3} = 16`. -/
lemma two_div_pow_mul_pow (k : ℕ) : (2 : ℝ) / (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 3) = 16 := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsplit : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ k * 8 := by
    rw [show k + 3 = k + 3 from rfl, pow_add]; norm_num
  rw [hsplit]
  field_simp
  norm_num

/-- `x^{-10} · x² ≤ 1` for `x ≥ 1`. -/
lemma rpow_neg_ten_mul_sq_le_one {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(10 : ℝ)) * x ^ 2 ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have h2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_natCast x 2
  rw [← h2, ← Real.rpow_add hx0]
  have h3 : (-(10 : ℝ)) + 2 = -(8 : ℝ) := by norm_num
  rw [h3]
  exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)

/-- `∑_{k=0}^{J} (2/2^k)·U_k ≤ 4U₀ + 16(J+1)` for `U_k = max U₀ 2^{k+3}`. -/
lemma sum_two_div_height (U₀ : ℝ) (hU₀ : 0 < U₀) (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), (2 / (2 : ℝ) ^ k) * nearHeight U₀ k
      ≤ 4 * U₀ + 16 * ((J : ℝ) + 1) := by
  have hstep : ∀ k ∈ Finset.range (J + 1),
      (2 / (2 : ℝ) ^ k) * nearHeight U₀ k ≤ (2 / (2 : ℝ) ^ k) * U₀ + 16 := by
    intro k _
    have hnn : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by positivity
    have hUk : nearHeight U₀ k ≤ U₀ + (2 : ℝ) ^ (k + 3) := by
      have h2 : nearHeight U₀ k = max U₀ ((2 : ℝ) ^ (k + 3)) := rfl
      rw [h2]
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (le_of_lt hU₀))
    have hmul : (2 / (2 : ℝ) ^ k) * nearHeight U₀ k
        ≤ (2 / (2 : ℝ) ^ k) * (U₀ + (2 : ℝ) ^ (k + 3)) :=
      mul_le_mul_of_nonneg_left hUk hnn
    have hid : (2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k + 3) = 16 := two_div_pow_mul_pow k
    have : (2 / (2 : ℝ) ^ k) * (U₀ + (2 : ℝ) ^ (k + 3))
        = (2 / (2 : ℝ) ^ k) * U₀ + 16 := by rw [mul_add, hid]
    linarith [hmul, this.le, this.ge]
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, geom_two_div_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hcast : (((J + 1 : ℕ)) : ℝ) = (J : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (J + 1) := by positivity
  have hle : (0 : ℝ) ≤ 4 / (2 : ℝ) ^ (J + 1) := by positivity
  have hle2 : (0 : ℝ) ≤ U₀ * (4 / (2 : ℝ) ^ (J + 1)) := by positivity
  nlinarith [hle, hle2]

/-- `∑_{k=0}^{J} U_k ≤ U₀(J+1) + 8·2^{J+1}` for `U_k = max U₀ 2^{k+3}`. -/
lemma sum_height_le (U₀ : ℝ) (hU₀ : 0 < U₀) (J : ℕ) :
    ∑ k ∈ Finset.range (J + 1), nearHeight U₀ k
      ≤ U₀ * ((J : ℝ) + 1) + 8 * (2 : ℝ) ^ (J + 1) := by
  have hstep : ∀ k ∈ Finset.range (J + 1), nearHeight U₀ k ≤ U₀ + (2 : ℝ) ^ (k + 3) := by
    intro k _
    have h2 : nearHeight U₀ k = max U₀ ((2 : ℝ) ^ (k + 3)) := rfl
    rw [h2]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (le_of_lt hU₀))
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcast : (((J + 1 : ℕ)) : ℝ) = (J : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have h8 : ∑ k ∈ Finset.range (J + 1), (2 : ℝ) ^ (k + 3)
      = 8 * ∑ k ∈ Finset.range (J + 1), (2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show k + 3 = k + 3 from rfl, pow_add]; norm_num; ring
  rw [h8]
  have hg := geom_two_pow_sum_le J
  have hp : (0 : ℝ) < (2 : ℝ) ^ (J + 1) := by positivity
  nlinarith [hg, hp]

/-- **The geometric sum of the per-layer widths.**  With `U_k = max U₀ 2^{k+3}` and
`c_k = max ((s/T)·min (2^{k+3}) (2X)) ((log U_k)^{-10})`,
`∑_{k ≤ J} (2/2^k) · c_k U_k (log U_k)²` is `O((1+U₀)(1+log²U₀)·s δ_T log²T)`. -/
theorem nearWidth_sum_le {X T s U₀ : ℝ} (hU₀ : 3 ≤ U₀) (hT : 3 ≤ T) (hs : 1 ≤ s)
    {J : ℕ} (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T)
    (hlogN : Real.log (32 * cutN T) ≤ 2 * Real.log T)
    (hJlog : (J : ℝ) + 1 ≤ 4 * Real.log T)
    (hTlog : 1 ≤ Real.log T)
    (hTδ : Real.log T ≤ T * delta T)
    (hδlog1 : 1 ≤ s * delta T * Real.log T) :
    ∑ k ∈ Finset.range (J + 1),
        (2 / (2 : ℝ) ^ k) * (nearWidth X T s U₀ k * nearHeight U₀ k
          * (Real.log (nearHeight U₀ k)) ^ 2)
      ≤ 65536 * (1 + U₀) * (1 + (Real.log U₀) ^ 2)
          * (1 + s * delta T * (Real.log T) ^ 2) := by
  classical
  set M : ℝ := Real.log (max U₀ (32 * cutN T)) with hMdef
  set Λ : ℝ := Real.log U₀ with hΛdef
  have hT0 : (0 : ℝ) < T := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hU₀0 : (0 : ℝ) < U₀ := by linarith
  have hΛ0 : (0 : ℝ) ≤ Λ := by
    rw [hΛdef]; apply Real.log_nonneg; linarith
  have hMnn : (0 : ℝ) ≤ M := by
    rw [hMdef]
    apply Real.log_nonneg
    have := le_max_left U₀ (32 * cutN T)
    linarith
  have hδ0 : (0 : ℝ) ≤ delta T := by rw [delta]; positivity
  have hLpos : (0 : ℝ) < Real.log T := by linarith
  -- the target quantity
  have hZ1 : (1 : ℝ) ≤ s * delta T * (Real.log T) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hδlog1 (le_of_lt hLpos)
    nlinarith [h]
  -- the height facts
  have hHlo : ∀ k : ℕ, (8 : ℝ) ≤ nearHeight U₀ k := by
    intro k
    have h2 : nearHeight U₀ k = max U₀ ((2 : ℝ) ^ (k + 3)) := rfl
    have h3 : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
      have hp : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hp ⊢; exact hp
    have h4 : (2 : ℝ) ^ (k + 3) ≤ nearHeight U₀ k := by rw [h2]; exact le_max_right _ _
    linarith
  have hHle : ∀ k ≤ J, nearHeight U₀ k ≤ max U₀ (32 * cutN T) := by
    intro k hk
    have h2 : nearHeight U₀ k = max U₀ ((2 : ℝ) ^ (k + 3)) := rfl
    rw [h2]
    apply max_le (le_max_left _ _)
    have h3 : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ (J + 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (J + 3) = 8 * (2 : ℝ) ^ J := by
      rw [show J + 3 = J + 3 from rfl, pow_add]; norm_num; ring
    have h5 : 8 * (2 : ℝ) ^ J ≤ 32 * cutN T := by linarith [hJ2]
    have h6 : 32 * cutN T ≤ max U₀ (32 * cutN T) := le_max_right _ _
    linarith
  have hHlog : ∀ k ≤ J, Real.log (nearHeight U₀ k) ≤ M := by
    intro k hk
    refine Real.log_le_log ?_ (hHle k hk)
    have h2 : nearHeight U₀ k = max U₀ ((2 : ℝ) ^ (k + 3)) := rfl
    rw [h2]
    exact lt_of_lt_of_le hU₀0 (le_max_left _ _)
  have hHlog1 : ∀ k : ℕ, (1 : ℝ) ≤ Real.log (nearHeight U₀ k) := by
    intro k
    have h8 : (1 : ℝ) < Real.log 8 := by
      have h : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      have h2 := Real.log_two_gt_d9
      rw [h]; linarith
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) (hHlo k)
    linarith
  -- the termwise bound
  have hterm : ∀ k ∈ Finset.range (J + 1),
      (2 / (2 : ℝ) ^ k) * (nearWidth X T s U₀ k * nearHeight U₀ k
        * (Real.log (nearHeight U₀ k)) ^ 2)
      ≤ (2 / (2 : ℝ) ^ k) * (((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2)
        + (2 / (2 : ℝ) ^ k) * nearHeight U₀ k := by
    intro k hk
    have hkJ : k ≤ J := by have := Finset.mem_range.mp hk; omega
    have hHp : (0 : ℝ) < nearHeight U₀ k := by linarith [hHlo k]
    have hlog1 : (1 : ℝ) ≤ Real.log (nearHeight U₀ k) := hHlog1 k
    have hlogM : Real.log (nearHeight U₀ k) ≤ M := hHlog k hkJ
    have hlogMnn : (0 : ℝ) ≤ Real.log (nearHeight U₀ k) := le_trans zero_le_one hlog1
    have hsq : (Real.log (nearHeight U₀ k)) ^ 2 ≤ M ^ 2 := by nlinarith
    have hfl : (Real.log (nearHeight U₀ k)) ^ (-(10 : ℝ)) * (Real.log (nearHeight U₀ k)) ^ 2 ≤ 1 :=
      rpow_neg_ten_mul_sq_le_one hlog1
    have hAnn : (0 : ℝ) ≤ (s / T) * (2 : ℝ) ^ (k + 3) := by positivity
    have hWle : nearWidth X T s U₀ k ≤ (s / T) * (2 : ℝ) ^ (k + 3)
        + (Real.log (nearHeight U₀ k)) ^ (-(10 : ℝ)) := by
      have h1 : nearWidth X T s U₀ k = max ((s / T) * min ((2 : ℝ) ^ (k + 3)) (2 * X))
          ((Real.log (max U₀ ((2 : ℝ) ^ (k + 3)))) ^ (-(10 : ℝ))) := rfl
      rw [h1]
      have h2 : (s / T) * min ((2 : ℝ) ^ (k + 3)) (2 * X) ≤ (s / T) * (2 : ℝ) ^ (k + 3) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      have hflnn : (0 : ℝ) ≤ (Real.log (nearHeight U₀ k)) ^ (-(10 : ℝ)) :=
        Real.rpow_nonneg hlogMnn _
      exact max_le (by linarith) (le_add_of_nonneg_left hAnn)
    have hbound : nearWidth X T s U₀ k * nearHeight U₀ k * (Real.log (nearHeight U₀ k)) ^ 2
        ≤ ((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2 + nearHeight U₀ k := by
      have hnn : (0 : ℝ) ≤ nearHeight U₀ k * (Real.log (nearHeight U₀ k)) ^ 2 :=
        mul_nonneg (le_of_lt hHp) (sq_nonneg _)
      have e1 : nearWidth X T s U₀ k * nearHeight U₀ k * (Real.log (nearHeight U₀ k)) ^ 2
          ≤ ((s / T) * (2 : ℝ) ^ (k + 3)
              + (Real.log (nearHeight U₀ k)) ^ (-(10 : ℝ)))
            * nearHeight U₀ k * (Real.log (nearHeight U₀ k)) ^ 2 := by
        nlinarith [hWle, hnn]
      have e2 : ((s / T) * (2 : ℝ) ^ (k + 3)
              + (Real.log (nearHeight U₀ k)) ^ (-(10 : ℝ)))
            * nearHeight U₀ k * (Real.log (nearHeight U₀ k)) ^ 2
          = ((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * (Real.log (nearHeight U₀ k)) ^ 2
            + nearHeight U₀ k * ((Real.log (nearHeight U₀ k)) ^ (-(10 : ℝ))
                * (Real.log (nearHeight U₀ k)) ^ 2) := by ring
      have e3 : nearHeight U₀ k * ((Real.log (nearHeight U₀ k)) ^ (-(10 : ℝ))
            * (Real.log (nearHeight U₀ k)) ^ 2) ≤ nearHeight U₀ k := by
        have h := mul_le_mul_of_nonneg_left hfl (le_of_lt hHp)
        linarith [h]
      have e4 : ((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * (Real.log (nearHeight U₀ k)) ^ 2
          ≤ ((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsq
        positivity
      rw [e2] at e1
      linarith [e1, e3, e4]
    have hnn2 : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ k := by positivity
    have := mul_le_mul_of_nonneg_left hbound hnn2
    calc (2 / (2 : ℝ) ^ k) * (nearWidth X T s U₀ k * nearHeight U₀ k
          * (Real.log (nearHeight U₀ k)) ^ 2)
        ≤ (2 / (2 : ℝ) ^ k) * (((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2
            + nearHeight U₀ k) := by
          calc (2 / (2 : ℝ) ^ k) * (nearWidth X T s U₀ k * nearHeight U₀ k
                * (Real.log (nearHeight U₀ k)) ^ 2)
              ≤ (2 / (2 : ℝ) ^ k) * (((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2
                  + nearHeight U₀ k) := mul_le_mul_of_nonneg_left hbound hnn2
            _ = _ := by ring
      _ = _ := by ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib]
  -- part 1
  have hpart1 : ∑ k ∈ Finset.range (J + 1),
      (2 / (2 : ℝ) ^ k) * (((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2)
      ≤ ((s / T) * 16 * M ^ 2) * (U₀ * ((J : ℝ) + 1) + 8 * (2 : ℝ) ^ (J + 1)) := by
    have hterm2 : ∀ k ∈ Finset.range (J + 1),
        (2 / (2 : ℝ) ^ k) * (((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2)
          = ((s / T) * 16 * M ^ 2) * nearHeight U₀ k := by
      intro k _
      calc (2 / (2 : ℝ) ^ k) * (((s / T) * (2 : ℝ) ^ (k + 3)) * nearHeight U₀ k * M ^ 2)
          = ((2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (k + 3)) * ((s / T) * nearHeight U₀ k * M ^ 2) := by
            ring
        _ = 16 * ((s / T) * nearHeight U₀ k * M ^ 2) := by rw [two_div_pow_mul_pow]
        _ = ((s / T) * 16 * M ^ 2) * nearHeight U₀ k := by ring
    rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_height_le U₀ hU₀0 J) (by positivity)
  have hpart2 := sum_two_div_height U₀ hU₀0 J
  -- combine
  refine le_trans (add_le_add hpart1 hpart2) ?_
  -- the final numeric chase
  have hXpos : (0 : ℝ) < 32 * cutN T := by
    have := cutN_pos (by linarith : (1 : ℝ) < T); linarith
  have hMle : M ≤ Λ + 2 * Real.log T := by
    have h1 : Real.log (max U₀ (32 * cutN T)) ≤ Real.log U₀ + Real.log (32 * cutN T) := by
      have hpos : (0 : ℝ) < max U₀ (32 * cutN T) := lt_of_lt_of_le hU₀0 (le_max_left _ _)
      have h1U : (1 : ℝ) ≤ U₀ := by linarith
      have h1X : (1 : ℝ) ≤ 32 * cutN T := by
        have h := one_le_cutN (T := T) (by linarith : 3 ≤ T); linarith
      have hle1 : U₀ ≤ U₀ * (32 * cutN T) := by
        calc U₀ = U₀ * 1 := by ring
          _ ≤ U₀ * (32 * cutN T) := mul_le_mul_of_nonneg_left h1X (le_of_lt hU₀0)
      have hle2 : 32 * cutN T ≤ U₀ * (32 * cutN T) := by
        calc 32 * cutN T = 1 * (32 * cutN T) := by ring
          _ ≤ U₀ * (32 * cutN T) := mul_le_mul_of_nonneg_right h1U (le_of_lt hXpos)
      have hle : max U₀ (32 * cutN T) ≤ U₀ * (32 * cutN T) := max_le hle1 hle2
      calc Real.log (max U₀ (32 * cutN T)) ≤ Real.log (U₀ * (32 * cutN T)) :=
            Real.log_le_log hpos hle
        _ = Real.log U₀ + Real.log (32 * cutN T) :=
            Real.log_mul (ne_of_gt hU₀0) (ne_of_gt hXpos)
    rw [hMdef, hΛdef]
    linarith [h1, hlogN]
  have hM2 : M ^ 2 ≤ 8 * (1 + Λ ^ 2) * (Real.log T) ^ 2 := by
    have hL2 : (1 : ℝ) ≤ (Real.log T) ^ 2 := by nlinarith [hTlog]
    have h1 : M ^ 2 ≤ (Λ + 2 * Real.log T) ^ 2 := by nlinarith [hMle, hMnn]
    have hcross : 4 * (Λ * Real.log T) ≤ 2 * Λ ^ 2 + 2 * (Real.log T) ^ 2 := by
      nlinarith [sq_nonneg (Λ - Real.log T)]
    have hΛ2 : Λ ^ 2 ≤ Λ ^ 2 * (Real.log T) ^ 2 := by nlinarith [hΛ0, hL2]
    have h2 : (Λ + 2 * Real.log T) ^ 2 ≤ 8 * (1 + Λ ^ 2) * (Real.log T) ^ 2 := by
      nlinarith [hcross, hΛ2, sq_nonneg Λ, sq_nonneg (Real.log T)]
    linarith [h1, h2]
  have hNJ : (8 : ℝ) * (2 : ℝ) ^ (J + 1) ≤ 128 * cutN T := by
    have h7 : (2 : ℝ) ^ (J + 3) = 8 * (2 : ℝ) ^ J := by
      rw [show J + 3 = J + 3 from rfl, pow_add]; norm_num; ring
    have h6 : (2 : ℝ) ^ (J + 3) ≤ 32 * cutN T := by linarith [hJ2]
    have h8 : (2 : ℝ) ^ (J + 3) = 4 * (2 : ℝ) ^ (J + 1) := by
      rw [show J + 3 = (J + 1) + 2 from rfl, pow_add]; norm_num; ring
    linarith [h6, h8]
  -- bound A
  have hA : (s / T) * M ^ 2 * U₀ * ((J : ℝ) + 1)
      ≤ 32 * (1 + Λ ^ 2) * U₀ * (s * delta T * (Real.log T) ^ 2) := by
    have h1 : (s / T) * (Real.log T) ^ 3 ≤ s * delta T * (Real.log T) ^ 2 := by
      have h2 : s * Real.log T ≤ s * delta T * T := by
        have h := mul_le_mul_of_nonneg_left hTδ (le_of_lt hs0)
        nlinarith [h]
      have h3 : (s / T) * (Real.log T) ^ 3 = (s * Real.log T / T) * (Real.log T) ^ 2 := by
        field_simp
      rw [h3]
      have h4 : s * Real.log T / T ≤ s * delta T := by
        rw [div_le_iff₀ hT0]; linarith [h2]
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have h2 : (s / T) * M ^ 2 * U₀ * ((J : ℝ) + 1)
        ≤ (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) * U₀ * (4 * Real.log T) := by
      have hnn1 : (0 : ℝ) ≤ s / T := by positivity
      have hle1 : (s / T) * M ^ 2 ≤ (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) :=
        mul_le_mul_of_nonneg_left hM2 hnn1
      have hle2 : U₀ * ((J : ℝ) + 1) ≤ U₀ * (4 * Real.log T) :=
        mul_le_mul_of_nonneg_left hJlog (le_of_lt hU₀0)
      have hnn3 : (0 : ℝ) ≤ (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) := by positivity
      have hnn5 : (0 : ℝ) ≤ U₀ * ((J : ℝ) + 1) := by positivity
      calc (s / T) * M ^ 2 * U₀ * ((J : ℝ) + 1)
          = ((s / T) * M ^ 2) * (U₀ * ((J : ℝ) + 1)) := by ring
        _ ≤ ((s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2)) * (U₀ * (4 * Real.log T)) :=
            mul_le_mul hle1 hle2 hnn5 hnn3
        _ = (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) * U₀ * (4 * Real.log T) := by ring
    have h3 : (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) * U₀ * (4 * Real.log T)
        = 32 * (1 + Λ ^ 2) * U₀ * ((s / T) * (Real.log T) ^ 3) := by ring
    rw [h3] at h2
    refine le_trans h2 ?_
    have hnn : (0 : ℝ) ≤ 32 * (1 + Λ ^ 2) * U₀ := by positivity
    exact mul_le_mul_of_nonneg_left h1 hnn
  -- bound B
  have hB : (s / T) * M ^ 2 * (8 * (2 : ℝ) ^ (J + 1))
      ≤ 1024 * (1 + Λ ^ 2) * (s * delta T * (Real.log T) ^ 2) := by
    have h2 : (s / T) * M ^ 2 * (8 * (2 : ℝ) ^ (J + 1))
        ≤ (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) * (128 * cutN T) := by
      have hnn1 : (0 : ℝ) ≤ s / T := by positivity
      have hle1 : (s / T) * M ^ 2 ≤ (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) :=
        mul_le_mul_of_nonneg_left hM2 hnn1
      have hnn3 : (0 : ℝ) ≤ (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) := by positivity
      have hnn4 : (0 : ℝ) ≤ 8 * (2 : ℝ) ^ (J + 1) := by positivity
      calc (s / T) * M ^ 2 * (8 * (2 : ℝ) ^ (J + 1))
          = ((s / T) * M ^ 2) * (8 * (2 : ℝ) ^ (J + 1)) := by ring
        _ ≤ ((s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2)) * (128 * cutN T) :=
            mul_le_mul hle1 hNJ hnn4 hnn3
    have h3 : (s / T) * (8 * (1 + Λ ^ 2) * (Real.log T) ^ 2) * (128 * cutN T)
        = 1024 * (1 + Λ ^ 2) * ((s / T) * cutN T) * (Real.log T) ^ 2 := by ring
    rw [h3] at h2
    have h4 : (s / T) * cutN T = s * delta T := by
      rw [cutN]; field_simp
    rw [h4] at h2
    have h5 : 1024 * (1 + Λ ^ 2) * (s * delta T) * (Real.log T) ^ 2
        = 1024 * (1 + Λ ^ 2) * (s * delta T * (Real.log T) ^ 2) := by ring
    linarith [h2, h5.le, h5.ge]
  -- bound C
  have hC : 4 * U₀ + 16 * ((J : ℝ) + 1)
      ≤ 68 * (1 + U₀) * (s * delta T * (Real.log T) ^ 2) := by
    have h1 : Real.log T ≤ s * delta T * (Real.log T) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hδlog1 (le_of_lt hLpos)
      nlinarith [h]
    have h2 : 4 * U₀ ≤ 4 * U₀ * (s * delta T * (Real.log T) ^ 2) := by nlinarith [hZ1, hU₀0]
    have h3 : 16 * ((J : ℝ) + 1) ≤ 64 * (s * delta T * (Real.log T) ^ 2) := by
      have h4 : 16 * ((J : ℝ) + 1) ≤ 16 * (4 * Real.log T) := by linarith [hJlog]
      have h5 : 16 * (4 * Real.log T) ≤ 64 * (s * delta T * (Real.log T) ^ 2) := by linarith [h1]
      linarith [h4, h5]
    have h6 : (0 : ℝ) ≤ 1 + Λ ^ 2 := by positivity
    have h7 : (0 : ℝ) ≤ s * delta T * (Real.log T) ^ 2 := by linarith [hZ1]
    nlinarith [h2, h3, hU₀0, h6, h7]
  -- assemble
  set Z : ℝ := s * delta T * (Real.log T) ^ 2 with hZdef
  have hZnn : (0 : ℝ) ≤ Z := by rw [hZdef]; linarith [hZ1]
  have h8 : (0 : ℝ) ≤ 1 + Λ ^ 2 := by positivity
  have h9 : (0 : ℝ) ≤ 1 + U₀ := by linarith
  have hP : (0 : ℝ) ≤ U₀ * (1 + Λ ^ 2) * Z := by positivity
  have hkey : 512 * (1 + Λ ^ 2) * U₀ * Z + 16384 * (1 + Λ ^ 2) * Z
      ≤ 16384 * (1 + U₀) * (1 + Λ ^ 2) * Z := by
    have e : 16384 * (1 + U₀) * (1 + Λ ^ 2) * Z
        = 16384 * (1 + Λ ^ 2) * Z + 16384 * (U₀ * (1 + Λ ^ 2) * Z) := by ring
    rw [e]
    have h2 : 512 * (1 + Λ ^ 2) * U₀ * Z ≤ 16384 * (U₀ * (1 + Λ ^ 2) * Z) := by nlinarith [hP]
    linarith [h2]
  have hA' : (s / T) * M ^ 2 * U₀ * ((J : ℝ) + 1) ≤ 32 * (1 + Λ ^ 2) * U₀ * Z := by
    rw [hZdef]; exact hA
  have hB' : (s / T) * M ^ 2 * (8 * (2 : ℝ) ^ (J + 1)) ≤ 1024 * (1 + Λ ^ 2) * Z := by
    rw [hZdef]; exact hB
  have hC' : 4 * U₀ + 16 * ((J : ℝ) + 1) ≤ 68 * (1 + U₀) * Z := by
    rw [hZdef]; exact hC
  have e1 : ((s / T) * 16 * M ^ 2) * (U₀ * ((J : ℝ) + 1) + 8 * (2 : ℝ) ^ (J + 1))
      ≤ 16384 * (1 + U₀) * (1 + Λ ^ 2) * Z := by
    have hexp : ((s / T) * 16 * M ^ 2) * (U₀ * ((J : ℝ) + 1) + 8 * (2 : ℝ) ^ (J + 1))
        = 16 * ((s / T) * M ^ 2 * U₀ * ((J : ℝ) + 1))
          + 16 * ((s / T) * M ^ 2 * (8 * (2 : ℝ) ^ (J + 1))) := by ring
    rw [hexp]
    have h16 := mul_le_mul_of_nonneg_left hA' (by norm_num : (0 : ℝ) ≤ 16)
    have h17 := mul_le_mul_of_nonneg_left hB' (by norm_num : (0 : ℝ) ≤ 16)
    linarith [h16, h17, hkey]
  have hfin : ((s / T) * 16 * M ^ 2) * (U₀ * ((J : ℝ) + 1) + 8 * (2 : ℝ) ^ (J + 1))
        + (4 * U₀ + 16 * ((J : ℝ) + 1))
      ≤ 65536 * (1 + U₀) * (1 + Λ ^ 2) * (1 + s * delta T * (Real.log T) ^ 2) := by
    have hcoef : (0 : ℝ) ≤ 16384 * (1 + U₀) * (1 + Λ ^ 2) := by positivity
    have h11 : 68 * (1 + U₀) * Z ≤ 16384 * (1 + U₀) * (1 + Λ ^ 2) * Z := by
      have h12 : (0 : ℝ) ≤ (1 + U₀) * Z := by positivity
      have h13 : (0 : ℝ) ≤ (1 + U₀) * Z * Λ ^ 2 := mul_nonneg h12 (sq_nonneg Λ)
      have e : 16384 * (1 + U₀) * (1 + Λ ^ 2) * Z
          = 16384 * ((1 + U₀) * Z) + 16384 * ((1 + U₀) * Z * Λ ^ 2) := by ring
      rw [e]
      nlinarith [h12, h13]
    have h14 : 16384 * (1 + U₀) * (1 + Λ ^ 2) * Z
        ≤ 16384 * (1 + U₀) * (1 + Λ ^ 2) * (1 + Z) := by
      have h10 : Z ≤ 1 + Z := by linarith
      nlinarith [h10, hcoef]
    have h15 : (0 : ℝ) ≤ 16384 * (1 + U₀) * (1 + Λ ^ 2) * (1 + Z) := by positivity
    linarith [e1, hC', h11, h14, h15]

  exact hfin

/-! ## 5. The near-window estimate (§5.1) -/

/-- `|T·x| ≤ s ↔ |x| ≤ s/T` for `T > 0`. -/
lemma abs_mul_le_div_iff {x T s : ℝ} (hT : 0 < T) : |T * x| ≤ s ↔ |x| ≤ s / T := by
  rw [abs_mul, abs_of_pos hT, mul_comm, le_div_iff₀ hT]

/-- **The near-window estimate (off the diagonal).**

For two nonnegative weight functions `a`, `b` bounded by `ν^{-1/2}` on `suppBox α (cutN T)` resp.
`suppBox α X`, the near-window double sum over *distinct* products is `O(s δ_T (log T)²)`:

`∑_{0 < |log ν_p − log ν_{p'}| ≤ s/T} a p · b p' ≤ 65536 · C · (1+U₀)(1+log²U₀) · (1 + s δ_T log²T)`

where `C, U₀` come from `Lemma7Est` (the paper's Lemma 7).  The exact-collision diagonal
`ν_p = ν_{p'}` is *not* included: Lemma 7 counts only `0 < |ν − ν'| < c`; the diagonal is a
separate `O(1 + log T)` term.

The side conditions are all "eventually in `T`" facts:
`2 cutN T ≤ 2^J ≤ 4 cutN T` (`exists_dyadic_J`), `log (32 cutN T) ≤ 2 log T` (`δ_T ≤ 1/32`),
`(J:ℝ)+1 ≤ 4 log T`, `1 ≤ log T`, `log T ≤ T δ_T` (`log^{5/4}T ≤ T`), `s δ_T log T ≥ 1`. -/
theorem near_window_le {α C U₀ X T s : ℝ} (hα : 0 < α)
    (hU₀ : 3 ≤ U₀) (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α)
    (hEst : Lemma7Est α C U₀) (hC : 0 ≤ C)
    (hT : 3 ≤ T) (hX : cutN T ≤ X) (hs : 1 ≤ s) (hε2 : s / T ≤ Real.log 2)
    (h32 : 32 * s * delta T ≤ α)
    {a b : ℕ × ℕ → ℝ} (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ p, 0 ≤ b p)
    (haB : ∀ p ∈ suppBox α (cutN T), a p ≤ (nu α p) ^ (-(1 / 2 : ℝ)))
    (hbB : ∀ p ∈ suppBox α X, b p ≤ (nu α p) ^ (-(1 / 2 : ℝ)))
    {J : ℕ} (hJ1 : 2 * cutN T ≤ (2 : ℝ) ^ J) (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T)
    (hlogN : Real.log (32 * cutN T) ≤ 2 * Real.log T)
    (hJlog : (J : ℝ) + 1 ≤ 4 * Real.log T)
    (hTlog : 1 ≤ Real.log T)
    (hTδ : Real.log T ≤ T * delta T)
    (hδlog1 : 1 ≤ s * delta T * Real.log T) :
    nearWinSum α T s X a b
      ≤ 65536 * C * (1 + U₀) * (1 + (Real.log U₀) ^ 2)
          * (1 + s * delta T * (Real.log T) ^ 2) := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  -- the width hypothesis of Lemma 7 on every layer
  have hck : ∀ k, k ≤ J → (s / T) * (2 : ℝ) ^ (k + 3) ≤ α := by
    intro k hk
    have hPle : (2 : ℝ) ^ (k + 3) ≤ 32 * cutN T := by
      have h1 : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ (J + 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (J + 3) = 8 * (2 : ℝ) ^ J := by
        rw [show J + 3 = J + 3 from rfl, pow_add]; norm_num; ring
      linarith [hJ2]
    have h4 : (s / T) * (2 : ℝ) ^ (k + 3) ≤ (s / T) * (32 * cutN T) :=
      mul_le_mul_of_nonneg_left hPle (by positivity)
    have h5 : (s / T) * (32 * cutN T) = 32 * s * delta T := by
      rw [cutN]; field_simp
    linarith [h4, h32]
  calc nearWinSum α T s X a b
      ≤ ∑ k ∈ Finset.range (J + 1), (2 / (2 : ℝ) ^ k)
          * (C * nearWidth X T s U₀ k * nearHeight U₀ k
              * (Real.log (nearHeight U₀ k)) ^ 2) := by
        refine le_trans (nearWinSum_le_layers hα hε2 hJ1) ?_
        refine Finset.sum_le_sum fun k hk => ?_
        have hkJ : k ≤ J := by have := Finset.mem_range.mp hk; omega
        exact layer_le hα hU₀ hU₀α hEst hT0 hX hs0 ha0 hb0 haB hbB k (hck k hkJ)
    _ = C * ∑ k ∈ Finset.range (J + 1), (2 / (2 : ℝ) ^ k)
          * (nearWidth X T s U₀ k * nearHeight U₀ k
              * (Real.log (nearHeight U₀ k)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ C * (65536 * (1 + U₀) * (1 + (Real.log U₀) ^ 2)
          * (1 + s * delta T * (Real.log T) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (nearWidth_sum_le hU₀ hT hs hJ2 hlogN hJlog hTlog hTδ hδlog1) hC
    _ = 65536 * C * (1 + U₀) * (1 + (Real.log U₀) ^ 2)
          * (1 + s * delta T * (Real.log T) ^ 2) := by ring

/-- **The near-window estimate, second form**: the near window written with
`|T·(log ν_p − log ν_{p'})| ≤ s` rather than `|log ν_p − log ν_{p'}| ≤ s/T`. -/
theorem near_window_le' {α C U₀ X T s : ℝ} (hα : 0 < α)
    (hU₀ : 3 ≤ U₀) (hU₀α : (Real.log U₀) ^ (-(10 : ℝ)) ≤ α)
    (hEst : Lemma7Est α C U₀) (hC : 0 ≤ C)
    (hT : 3 ≤ T) (hX : cutN T ≤ X) (hs : 1 ≤ s) (hε2 : s / T ≤ Real.log 2)
    (h32 : 32 * s * delta T ≤ α)
    {a b : ℕ × ℕ → ℝ} (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ p, 0 ≤ b p)
    (haB : ∀ p ∈ suppBox α (cutN T), a p ≤ (nu α p) ^ (-(1 / 2 : ℝ)))
    (hbB : ∀ p ∈ suppBox α X, b p ≤ (nu α p) ^ (-(1 / 2 : ℝ)))
    {J : ℕ} (hJ1 : 2 * cutN T ≤ (2 : ℝ) ^ J) (hJ2 : (2 : ℝ) ^ J ≤ 4 * cutN T)
    (hlogN : Real.log (32 * cutN T) ≤ 2 * Real.log T)
    (hJlog : (J : ℝ) + 1 ≤ 4 * Real.log T)
    (hTlog : 1 ≤ Real.log T)
    (hTδ : Real.log T ≤ T * delta T)
    (hδlog1 : 1 ≤ s * delta T * Real.log T) :
    (∑ p ∈ suppBox α (cutN T), ∑ p' ∈ suppBox α X,
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |T * (Real.log (nu α p) - Real.log (nu α p'))| ≤ s)
          then a p * b p' else 0))
      ≤ 65536 * C * (1 + U₀) * (1 + (Real.log U₀) ^ 2)
          * (1 + s * delta T * (Real.log T) ^ 2) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hcongr : (∑ p ∈ suppBox α (cutN T), ∑ p' ∈ suppBox α X,
        (if (p' ≠ p ∧ nu α p' ≠ nu α p ∧
            |T * (Real.log (nu α p) - Real.log (nu α p'))| ≤ s)
          then a p * b p' else 0))
      = nearWinSum α T s X a b := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    unfold nearTerm
    by_cases h1 : (p' ≠ p ∧ nu α p' ≠ nu α p)
    · have hab : (|T * (Real.log (nu α p) - Real.log (nu α p'))| ≤ s)
          ↔ (|Real.log (nu α p) - Real.log (nu α p')| ≤ s / T) := abs_mul_le_div_iff hT0
      by_cases h3 : |Real.log (nu α p) - Real.log (nu α p')| ≤ s / T
      · have h4 : |T * (Real.log (nu α p) - Real.log (nu α p'))| ≤ s := hab.mpr h3
        rw [if_pos ⟨h1.1, h1.2, h4⟩, if_pos ⟨h1.1, h1.2, h3⟩]
      · have h4 : ¬ (|T * (Real.log (nu α p) - Real.log (nu α p'))| ≤ s) := fun h => h3 (hab.mp h)
        rw [if_neg (fun h => h4 h.2.2), if_neg (fun h => h3 h.2.2)]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
  refine hcongr ▸ near_window_le hα hU₀ hU₀α hEst hC hT hX hs hε2 h32 ha0 hb0 haB hbB hJ1 hJ2
    hlogN hJlog hTlog hTδ hδlog1

end D4


/-! ## Axiom audit -/

#print axioms D4.geom_two_pow_sum_le
#print axioms D4.window_sum_le_gen
#print axioms D4.nearWinSum_le_layers
#print axioms D4.layer_le
#print axioms D4.nearWidth_sum_le
#print axioms D4.near_window_le
