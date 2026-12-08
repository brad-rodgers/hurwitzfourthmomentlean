import Dyadic
import Diag
import SqSum
import Reindex
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# P1 — the distinct-value reindexing of the near part `A1`
-/

namespace D4

/-! ## P0: small algebraic facts -/

lemma fiber_nu_near_eq {α X : ℝ} (hα : 0 < α) (hirr : Irrational α) {p : ℕ × ℕ}
    (hp : p ∈ nearBox α X) :
    (nearBox α X).filter (fun p' => nu α p' = nu α p)
      = (pairBox α X).filter (fun p' => nu α p' = nu α p) := by
  classical
  ext p'
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_nearBox.mp h1).1, h2⟩
  · rintro ⟨hpb, hν⟩
    have hp2 := (mem_nearBox.mp hp).2
    refine ⟨mem_nearBox.mpr ⟨hpb, ?_⟩, hν⟩
    rcases nu_eq_swap hirr hν.symm with h | h
    · rw [h]; exact hp2
    · rw [h]; exact ⟨hp2.2, hp2.1⟩

/-- The fibre of `nu` inside `nearBox` is `{p}` for a square pair and `{p, swap p}` otherwise. -/
lemma fiber_nu_near {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {X : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ nearBox α X) :
    (nearBox α X).filter (fun p' => nu α p' = nu α p)
      = if p.1 = p.2 then {p} else {p, (p.2, p.1)} := by
  rw [fiber_nu_near_eq hα hirr hp, fiber_nu hirr (mem_nearBox.mp hp).1]

/-- `nearBox` is invariant under the swap of coordinates. -/
lemma swap_mem_nearBox {α X : ℝ} {p : ℕ × ℕ} :
    (p.2, p.1) ∈ nearBox α X ↔ p ∈ nearBox α X := by
  simp only [mem_nearBox, swap_mem_pairBox]
  tauto

/-- Summing over the `nearBox` equal-product class of `p` multiplies the weight by `r(ν_p)`. -/
lemma fiber_sum_near {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {X : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ nearBox α X) (w : ℝ → ℝ) :
    ∑ p' ∈ (nearBox α X).filter (fun p' => nu α p' = nu α p), w (nu α p')
      = (if p.1 = p.2 then 1 else 2) * w (nu α p) := by
  rw [fiber_nu_near hα hirr hp]
  by_cases h : p.1 = p.2
  · rw [if_pos h, Finset.sum_singleton, if_pos h]; ring
  · rw [if_neg h, if_neg h, Finset.sum_pair]
    · rw [nu_swap]; ring
    · intro he
      exact h (by simpa using congrArg Prod.fst he)

/-- **Main-term identity over `nearBox`** (the `r² = 2r − 1_square` step). -/
lemma main_term_eq_near {α : ℝ} (hα : 0 < α) (hirr : Irrational α) (X : ℝ) (w : ℝ → ℝ) :
    ∑ p ∈ nearBox α X,
        w (nu α p) * (∑ p' ∈ (nearBox α X).filter (fun p' => nu α p' = nu α p), w (nu α p'))
      = 2 * ∑ p ∈ nearBox α X, (w (nu α p)) ^ 2
        - ∑ p ∈ (nearBox α X).filter (fun p => p.1 = p.2), (w (nu α p)) ^ 2 := by
  have step : ∀ p ∈ nearBox α X,
      w (nu α p) * (∑ p' ∈ (nearBox α X).filter (fun p' => nu α p' = nu α p), w (nu α p'))
        = (if p.1 = p.2 then (1 : ℝ) else 2) * (w (nu α p)) ^ 2 := by
    intro p hp
    rw [fiber_sum_near hα hirr hp]
    ring
  rw [Finset.sum_congr rfl step]
  have hpt : ∀ p : ℕ × ℕ, (if p.1 = p.2 then (1 : ℝ) else 2) * (w (nu α p)) ^ 2
      = 2 * (w (nu α p)) ^ 2 - (if p.1 = p.2 then (w (nu α p)) ^ 2 else 0) := by
    intro p; by_cases h : p.1 = p.2 <;> (simp [h]; try ring)
  rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite]
  simp

/-! ## The reindexing of `A1` over distinct values of `nu` -/

/-- **Fibre-square identity.** Summing the square of a fibre sum equals the double sum over the
equal-`g` class. -/
lemma sum_fiber_sq {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (s : Finset ι) (g : ι → β) (a : ι → ℝ) :
    ∑ ν ∈ s.image g, (∑ p ∈ s.filter (fun p => g p = ν), a p) ^ 2
      = ∑ p ∈ s, a p * ∑ p' ∈ s.filter (fun p' => g p' = g p), a p' := by
  classical
  have key : ∀ ν ∈ s.image g, (∑ p ∈ s.filter (fun p => g p = ν), a p) ^ 2
      = ∑ p ∈ s.filter (fun p => g p = ν),
          a p * ∑ p' ∈ s.filter (fun p' => g p' = g p), a p' := by
    intro ν hν
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, ← (Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl key]
  exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem g hp) _

/-- **`A1` is an exponential sum over the distinct values of `ν`**, with amplitude
`r(ν)·ν^{-1/2}Φ(ν/X)`. -/
theorem A1_eq_nuSum {α : ℝ} (hα : 0 < α) (hirr : Irrational α) (T t : ℝ) :
    A1 α T t = ∑ ν ∈ nuImg α (nearBox α (cutN T)),
      (ampNuC α (cutN T) ν * (multν α (nearBox α (cutN T)) ν : ℂ))
        * Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
  classical
  set X := cutN T with hX
  set s := nearBox α X with hs
  have hmem : ∀ p ∈ s, nu α p ∈ s.image (fun p => nu α p) :=
    fun p hp => Finset.mem_image_of_mem _ hp
  have hsummand : ∀ p ∈ s,
      ampC α X p * Complex.exp (Complex.I * ((lam α p : ℝ) : ℂ) * (t : ℂ))
        = (fun ν => ampNuC α X ν * Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)))
            (nu α p) := by
    intro p hp
    rw [ampC_eq (nu_pos hα p)]
    unfold ampNuC lam
    rfl
  unfold A1
  rw [Finset.sum_congr rfl hsummand,
    ← Finset.sum_fiberwise_of_maps_to' hmem
      (f := fun ν => ampNuC α X ν * Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)))]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Finset.sum_const, multν, nsmul_eq_mul]
  ring

/-- **The diagonal over distinct values is `2∑_p ampW² − sqNear`** (the `r² = 2r − 1_square` step). -/
theorem nuDiag_eq {α : ℝ} (hα : 0 < α) (hirr : Irrational α) (X : ℝ) :
    ∑ ν ∈ nuImg α (nearBox α X), ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν) ^ 2
      = 2 * ∑ p ∈ nearBox α X, (ampW α X p) ^ 2 - sqNear α X := by
  classical
  set s := nearBox α X with hs
  simp only [nuImg]
  have hfib : ∀ ν ∈ s.image (fun p => nu α p),
      (∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p)
        = (multν α s ν : ℝ) * ampNu α X ν := by
    intro ν hν
    rw [show (∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p)
        = ∑ p ∈ s.filter (fun p => nu α p = ν), ampNu α X ν from
      Finset.sum_congr rfl (fun p hp => by
        unfold ampW ampNu
        rw [(Finset.mem_filter.mp hp).2])]
    rw [Finset.sum_const, multν, nsmul_eq_mul]
  have hstep : ∀ ν ∈ s.image (fun p => nu α p),
      ((multν α s ν : ℝ) * ampNu α X ν) ^ 2
        = (∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p) ^ 2 := by
    intro ν hν
    rw [hfib ν hν]
  rw [Finset.sum_congr rfl hstep,
    sum_fiber_sq s (fun p => nu α p) (fun p => ampW α X p)]
  exact main_term_eq_near hα hirr X (fun x => x ^ (-(1 / 2 : ℝ)) * Phi (x / X))

/-- `sqNear ≤ sqSum`: `nearBox ⊆ pairBox` and the summands are nonnegative. -/
lemma sum_prod_filter {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → ι → Prop) [DecidableRel P]
    (f : ι → ι → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s.filter (fun b => P a b), f a b
      = ∑ q ∈ (s ×ˢ s).filter (fun q => P q.1 q.2), f q.1 q.2 := by
  classical
  have h1 : ∀ a ∈ s, ∑ b ∈ s.filter (fun b => P a b), f a b = ∑ b ∈ s, if P a b then f a b else 0 :=
    fun a _ => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl h1,
    ← Finset.sum_product s s (fun q : ι × ι => if P q.1 q.2 then f q.1 q.2 else 0),
    ← Finset.sum_filter]

lemma fiber_double_sum {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (s : Finset ι) (g : ι → β) (Q : β → β → Prop) [DecidableRel Q] (a : ι → ℝ) :
    ∑ ν ∈ s.image g, (∑ p ∈ s.filter (fun p => g p = ν), a p)
        * (∑ ν' ∈ (s.image g).filter (fun ν' => Q ν ν'),
            ∑ p' ∈ s.filter (fun p' => g p' = ν'), a p')
      = ∑ p ∈ s, ∑ p' ∈ s.filter (fun p' => Q (g p) (g p')), a p * a p' := by
  classical
  set t := s.image g with ht
  have hR : ∑ p ∈ s, ∑ p' ∈ s.filter (fun p' => Q (g p) (g p')), a p * a p'
      = ∑ q ∈ (s ×ˢ s).filter (fun q => Q (g q.1) (g q.2)), a q.1 * a q.2 :=
    sum_prod_filter s (fun p p' => Q (g p) (g p')) (fun p p' => a p * a p')
  have hL : ∑ ν ∈ t, (∑ p ∈ s.filter (fun p => g p = ν), a p)
        * (∑ ν' ∈ t.filter (fun ν' => Q ν ν'),
            ∑ p' ∈ s.filter (fun p' => g p' = ν'), a p')
      = ∑ q ∈ (t ×ˢ t).filter (fun q => Q q.1 q.2),
          (∑ p ∈ s.filter (fun p => g p = q.1), a p)
            * (∑ p' ∈ s.filter (fun p' => g p' = q.2), a p') := by
    rw [← sum_prod_filter t Q (fun ν ν' =>
      (∑ p ∈ s.filter (fun p => g p = ν), a p)
        * (∑ p' ∈ s.filter (fun p' => g p' = ν'), a p'))]
    exact Finset.sum_congr rfl fun ν hν => by rw [Finset.mul_sum]
  rw [hR, hL]
  have hfib : ∀ q : β × β,
      (s.filter (fun p => g p = q.1)) ×ˢ (s.filter (fun p' => g p' = q.2))
        = (s ×ˢ s).filter (fun i => (g i.1, g i.2) = q) := by
    intro q
    ext i
    simp only [Finset.mem_product, Finset.mem_filter, Prod.ext_iff]
    tauto
  have step : ∑ q ∈ (t ×ˢ t).filter (fun q => Q q.1 q.2),
        (∑ p ∈ s.filter (fun p => g p = q.1), a p)
          * (∑ p' ∈ s.filter (fun p' => g p' = q.2), a p')
      = ∑ q ∈ (t ×ˢ t), ∑ i ∈ (s ×ˢ s).filter (fun i => (g i.1, g i.2) = q),
          (if Q q.1 q.2 then a i.1 * a i.2 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hmul : (∑ p ∈ s.filter (fun p => g p = q.1), a p)
          * (∑ p' ∈ s.filter (fun p' => g p' = q.2), a p')
        = ∑ i ∈ (s ×ˢ s).filter (fun i => (g i.1, g i.2) = q), a i.1 * a i.2 := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product (s.filter (fun p => g p = q.1))
        (s.filter (fun p' => g p' = q.2)) (fun i : ι × ι => a i.1 * a i.2), hfib q]
    rw [hmul]
    by_cases hQ : Q q.1 q.2 <;> simp [hQ]
  rw [step]
  have collapse : ∑ q ∈ (t ×ˢ t), ∑ i ∈ (s ×ˢ s).filter (fun i => (g i.1, g i.2) = q),
        (if Q q.1 q.2 then a i.1 * a i.2 else 0)
      = ∑ i ∈ s ×ˢ s, (if Q (g i.1) (g i.2) then a i.1 * a i.2 else 0) := by
    have key := Finset.sum_fiberwise_of_maps_to (s := s ×ˢ s) (t := t ×ˢ t)
      (g := fun i : ι × ι => (g i.1, g i.2))
      (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hi
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem g h1, Finset.mem_image_of_mem g h2⟩)
      (f := fun i => if Q (g i.1) (g i.2) then a i.1 * a i.2 else 0)
    rw [← key]
    refine Finset.sum_congr rfl fun q hq => ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    have hGi : (g i.1, g i.2) = q := (Finset.mem_filter.mp hi).2
    rw [← hGi]
  rw [collapse, Finset.sum_filter]

/-- The "product inside the inner sum" form of `fiber_double_sum`. -/
lemma fiber_double_sum' {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (s : Finset ι) (g : ι → β) (Q : β → β → Prop) [DecidableRel Q] (a : ι → ℝ) :
    ∑ ν ∈ s.image g, ∑ ν' ∈ (s.image g).filter (fun ν' => Q ν ν'),
        (∑ p ∈ s.filter (fun p => g p = ν), a p) * (∑ p' ∈ s.filter (fun p' => g p' = ν'), a p')
      = ∑ p ∈ s, ∑ p' ∈ s.filter (fun p' => Q (g p) (g p')), a p * a p' := by
  rw [← fiber_double_sum s g Q a]
  exact Finset.sum_congr rfl fun ν hν => by rw [Finset.mul_sum]

/-- The amplitude attached to the value `ν` times its multiplicity is the fibre sum of `ampW`. -/
lemma multν_ampNu_eq_fiber {α X : ℝ} (s : Finset (ℕ × ℕ)) (ν : ℝ) :
    (multν α s ν : ℝ) * ampNu α X ν = ∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p := by
  classical
  rw [show (∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p)
      = ∑ p ∈ s.filter (fun p => nu α p = ν), ampNu α X ν from
    Finset.sum_congr rfl (fun p hp => by
      unfold ampW ampNu
      rw [(Finset.mem_filter.mp hp).2])]
  rw [Finset.sum_const, multν, nsmul_eq_mul]

/-- **The near-collision sum over distinct values is the near-collision sum over indices.** -/
lemma sqSum_eq_range {α X : ℝ} :
    sqSum α X = ∑ n ∈ Finset.range (⌊2 * X / α⌋₊ + 1), (ampW α X (n, n)) ^ 2 := by
  unfold sqSum pairBox
  rw [show (Finset.range (⌊2 * X / α⌋₊ + 1) ×ˢ Finset.range (⌊2 * X / α⌋₊ + 1)).filter
        (fun p => p.1 = p.2) = (Finset.range (⌊2 * X / α⌋₊ + 1)).diag from ?_]
  · rw [Finset.sum_diag]
  · ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 ▸ h1⟩, h3⟩

/-- The diagonal `∑_{n₁=n₂} Φ(ν/Y)²/ν` is at most `1/α² + 2`: it is dominated by
`∑_n 1/(n+α)² = 1/α² + ∑_{n≥1} 1/(n+α)² ≤ 1/α² + ∑_{n≥1} 1/n² ≤ 1/α² + 2`. -/
theorem sqNear_le_alpha {α : ℝ} (hα : 0 < α) (Y : ℝ) (hY : 1 ≤ Y) :
    sqNear α Y ≤ 1 / α ^ 2 + 2 :=
  le_trans (sqNear_le_sqSum hα) (sqSum_le hα hY)

/-! ## The δ_T side conditions of the assembly -/

/-- `δ_T = (log T)^(-1/4) → 0`. -/
lemma tendsto_delta_zero : Tendsto delta atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  refine (h.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards with T
  simp only [Function.comp_apply, delta]

/-- `1 ≤ δ_T^(-1/2)`, i.e. `1 ≤ (log T)^(1/8)`, once `log T ≥ 1`. -/
lemma one_le_delta_rpow {T : ℝ} (hT : 1 ≤ Real.log T) : 1 ≤ delta T ^ (-(1 / 2) : ℝ) := by
  unfold delta
  have h0 : (0 : ℝ) ≤ Real.log T := le_trans zero_le_one hT
  rw [← Real.rpow_mul h0]
  have hm : (-(1 / 4 : ℝ)) * (-(1 / 2 : ℝ)) = (1 / 8 : ℝ) := by norm_num
  rw [hm]
  exact Real.one_le_rpow hT (by norm_num)

/-- `6 δ_T^(1/2) ≤ α` eventually: the side condition `6 C₀ δ_T ≤ α` at `C₀ = δ_T^(-1/2)`. -/
lemma eventually_six_mul_delta_rpow_le {α : ℝ} (hα : 0 < α) :
    ∀ᶠ T : ℝ in atTop, 6 * delta T ^ (1 / 2 : ℝ) ≤ α := by
  have hh : Tendsto (fun T : ℝ => delta T ^ (1 / 2 : ℝ)) atTop (nhds ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
    tendsto_delta_zero.rpow_const (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hh
  have hlt : ∀ᶠ T : ℝ in atTop, delta T ^ (1 / 2 : ℝ) < α / 6 :=
    hh.eventually_lt_const (by positivity)
  filter_upwards [hlt] with T hT
  linarith

/-- `1 ≤ δ_T^(-1/2)` eventually. -/
lemma eventually_one_le_delta_rpow : ∀ᶠ T : ℝ in atTop, 1 ≤ delta T ^ (-(1 / 2) : ℝ) := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  refine one_le_delta_rpow ?_
  have h := Real.log_le_log (Real.exp_pos 1) hT
  rwa [Real.log_exp] at h


/-- Elements of `nuImg α (nearBox α X)` are positive. -/
theorem nuImg_pos {α X : ℝ} (hα : 0 < α) {ν : ℝ} (hν : ν ∈ nuImg α (nearBox α X)) :
    0 < ν := by
  obtain ⟨p, -, hpe⟩ := Finset.mem_image.mp hν
  rw [← hpe]
  exact nu_pos hα p

/-- **The value-level and index-level near-collision sums agree, with no hypothesis on the sign of
`C₀/T`.**  `Reindex.nuNear_eq_pairNear` needs `0 < C₀/T`; when `C₀/T ≤ 0` both double sums vanish,
because `|log ν − log ν'| ≤ C₀/T ≤ 0` forces `log ν = log ν'`, hence `ν = ν'` on positive values. -/
theorem nuNear_eq_pairNear' {α X C₀ T : ℝ} (hα : 0 < α) (hirr : Irrational α) (hX : 0 < X) :
    (∑ ν ∈ nuImg α (nearBox α X),
        ∑ ν' ∈ (nuImg α (nearBox α X)).filter
            (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
          ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν)
            * ((multν α (nearBox α X) ν' : ℝ) * ampNu α X ν'))
      = ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
          ampW α X p * ampW α X p' := by
  rcases lt_or_ge 0 (C₀ / T) with h | h
  · exact nuNear_eq_pairNear hα hirr hX h
  · have hval : ∀ ν ∈ nuImg α (nearBox α X),
        (nuImg α (nearBox α X)).filter
          (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T) = ∅ := by
      intro ν hν
      rw [Finset.filter_eq_empty_iff]
      intro ν' hν' hcon
      obtain ⟨hne, hle⟩ := hcon
      have h0 : |Real.log ν - Real.log ν'| = 0 :=
        le_antisymm (le_trans hle h) (abs_nonneg _)
      rw [abs_eq_zero] at h0
      exact hne (Real.log_injOn_pos (nuImg_pos hα hν) (nuImg_pos hα hν') (by linarith)).symm
    have hpair : ∀ p ∈ nearBox α X, (nearBox α X).filter (nearC α C₀ T p) = ∅ := by
      intro p _
      rw [Finset.filter_eq_empty_iff]
      intro p' hp' hcon
      obtain ⟨-, hne, hle⟩ := hcon
      have h0 : |Real.log (nu α p) - Real.log (nu α p')| = 0 :=
        le_antisymm (le_trans hle h) (abs_nonneg _)
      rw [abs_eq_zero] at h0
      exact hne (Real.log_injOn_pos (nu_pos hα p) (nu_pos hα p') (by linarith)).symm
    have hz1 : (∑ ν ∈ nuImg α (nearBox α X),
        ∑ ν' ∈ (nuImg α (nearBox α X)).filter
            (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
          ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν)
            * ((multν α (nearBox α X) ν' : ℝ) * ampNu α X ν')) = 0 := by
      refine Finset.sum_eq_zero fun ν hν => ?_
      rw [hval ν hν]
      simp
    have hz2 : (∑ p ∈ nearBox α X,
        ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p), ampW α X p * ampW α X p') = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hpair p hp]
      simp
    rw [hz1, hz2]

end D4
