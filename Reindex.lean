import Dyadic
namespace D4
noncomputable section

/-! ## T7: the distinct-`ν` reindexing -/

/-- The amplitude of a pair is the amplitude of its value. -/
lemma ampW_apply (α X : ℝ) (p : ℕ × ℕ) : ampW α X p = ampNu α X (nu α p) := rfl

lemma mem_nuImg {α : ℝ} {s : Finset (ℕ × ℕ)} {ν : ℝ} :
    ν ∈ nuImg α s ↔ ∃ p ∈ s, nu α p = ν := by
  simp [nuImg]

lemma mapsTo_nuImg {α : ℝ} (s : Finset (ℕ × ℕ)) : ∀ p ∈ s, nu α p ∈ nuImg α s :=
  fun p hp => mem_nuImg.mpr ⟨p, hp, rfl⟩

/-- The sum of a fibre-constant weight over a fibre is `multν · weight`. -/
lemma sum_fiber_const {α : ℝ} {s : Finset (ℕ × ℕ)} {ν : ℝ} (h : ℝ → ℝ) :
    ∑ p ∈ s.filter (fun p => nu α p = ν), h (nu α p) = (multν α s ν : ℝ) * h ν := by
  have hstep : ∑ p ∈ s.filter (fun p => nu α p = ν), h (nu α p)
      = ∑ _p ∈ s.filter (fun p => nu α p = ν), h ν := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hstep, Finset.sum_const, nsmul_eq_mul, multν]

/-- **Fiberwise counting**: a sum of a function of `ν_p` is the sum over distinct values
weighted by their multiplicity. -/
lemma sum_fiber_count {α : ℝ} (s : Finset (ℕ × ℕ)) (h : ℝ → ℝ) :
    ∑ p ∈ s, h (nu α p) = ∑ ν ∈ nuImg α s, (multν α s ν : ℝ) * h ν := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := nuImg α s) (g := fun p => nu α p)
    (mapsTo_nuImg s) (fun p => h (nu α p))]
  exact Finset.sum_congr rfl fun ν _ => sum_fiber_const h

lemma ampNu_fiber_sum_aux {α : ℝ} (s : Finset (ℕ × ℕ)) (X : ℝ) {ν : ℝ}
    (hν : ν ∈ nuImg α s) :
    ∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p = (multν α s ν : ℝ) * ampNu α X ν := by
  rw [show ∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p
      = ∑ p ∈ s.filter (fun p => nu α p = ν), ampNu α X (nu α p) from
    Finset.sum_congr rfl fun p _ => ampW_apply α X p]
  exact sum_fiber_const (ampNu α X)

/-- Summing the amplitudes over a whole fibre recovers `r(ν) · w(ν)`. -/
theorem ampNu_fiber_sum {α : ℝ} (hα : 0 < α) {X : ℝ} (s : Finset (ℕ × ℕ)) {ν : ℝ}
    (hν : ν ∈ nuImg α s) :
    ∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p = (multν α s ν : ℝ) * ampNu α X ν :=
  ampNu_fiber_sum_aux s X hν


/-- **Fiberwise regrouping of a double sum.**  Summing a product `a p * a p'` over the pairs whose
values `ν_p, ν_p'` satisfy a value-level predicate `P` equals summing `F ν * F ν'` over distinct
values, where `F ν` is the fibre sum of `a`. -/
lemma sum_pair_fiber {α : ℝ} (s : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) (P : ℝ → ℝ → Prop)
    [DecidableRel P] :
    ∑ ν ∈ nuImg α s, ∑ ν' ∈ (nuImg α s).filter (fun ν' => P ν ν'),
        (∑ p ∈ s.filter (fun p => nu α p = ν), a p) *
        (∑ p' ∈ s.filter (fun p' => nu α p' = ν'), a p')
      = ∑ p ∈ s, ∑ p' ∈ s.filter (fun p' => P (nu α p) (nu α p')), a p * a p' := by
  classical
  set F : ℝ → ℝ := fun ν => ∑ p ∈ s.filter (fun p => nu α p = ν), a p with hF
  set T : ℝ → ℝ := fun μ => ∑ p' ∈ s.filter (fun p' => P μ (nu α p')), a p' with hT
  have hTa : ∀ μ : ℝ, T μ = ∑ ν' ∈ (nuImg α s).filter (fun ν' => P μ ν'), F ν' := by
    intro μ
    have hfil : s.filter (fun p' => P μ (nu α p'))
        = s.filter (fun p' => nu α p' ∈ (nuImg α s).filter (fun ν' => P μ ν')) := by
      ext p'
      constructor
      · intro h
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h).1,
           Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨p', (Finset.mem_filter.mp h).1, rfl⟩,
             (Finset.mem_filter.mp h).2⟩⟩
      · intro h
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2⟩
    have hTμ : T μ = ∑ p' ∈ s.filter (fun p' => P μ (nu α p')), a p' := rfl
    rw [hTμ, hfil, ← Finset.sum_fiberwise_eq_sum_filter (s := s)
      (t := (nuImg α s).filter (fun ν' => P μ ν')) (g := fun p => nu α p) (f := a)]
  have hR : (∑ p ∈ s, ∑ p' ∈ s.filter (fun p' => P (nu α p) (nu α p')), a p * a p')
      = ∑ ν ∈ nuImg α s, F ν * T ν := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := nuImg α s) (g := fun p => nu α p)
      (mapsTo_nuImg s) (fun p => ∑ p' ∈ s.filter (fun p' => P (nu α p) (nu α p')), a p * a p')]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have step1 : ∀ p ∈ s.filter (fun p => nu α p = ν),
        (∑ p' ∈ s.filter (fun p' => P (nu α p) (nu α p')), a p * a p') = a p * T (nu α p) :=
      fun p _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl step1]
    have step2 : ∀ p ∈ s.filter (fun p => nu α p = ν),
        a p * T (nu α p) = a p * T ν := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl step2, ← Finset.sum_mul]
  have hL : (∑ ν ∈ nuImg α s, ∑ ν' ∈ (nuImg α s).filter (fun ν' => P ν ν'), F ν * F ν')
      = ∑ ν ∈ nuImg α s, F ν * T ν := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hTa ν, Finset.mul_sum]
  exact hL.trans hR.symm

/-- The near-collision sum over *distinct values* equals the near-collision sum over *indices*. -/
theorem nuNear_eq_pairNear {α X C₀ T : ℝ} (hα : 0 < α) (hirr : Irrational α)
    (hX : 0 < X) (hε : 0 < C₀ / T) :
    ∑ ν ∈ nuImg α (nearBox α X),
        ∑ ν' ∈ (nuImg α (nearBox α X)).filter
          (fun ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T),
          ((multν α (nearBox α X) ν : ℝ) * ampNu α X ν)
            * ((multν α (nearBox α X) ν' : ℝ) * ampNu α X ν')
      = ∑ p ∈ nearBox α X, ∑ p' ∈ (nearBox α X).filter (nearC α C₀ T p),
          ampW α X p * ampW α X p' := by
  set s := nearBox α X with hs
  set Q : ℝ → ℝ → Prop := fun ν ν' => ν' ≠ ν ∧ |Real.log ν - Real.log ν'| ≤ C₀ / T with hQ
  have hnear : ∀ p p' : ℕ × ℕ, nearC α C₀ T p p' ↔ Q (nu α p) (nu α p') := by
    intro p p'
    unfold nearC
    show (p' ≠ p ∧ nu α p' ≠ nu α p ∧ |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T)
      ↔ (nu α p' ≠ nu α p ∧ |Real.log (nu α p) - Real.log (nu α p')| ≤ C₀ / T)
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hpp => h1 (by rw [hpp]), h1, h2⟩
  have hfib : ∀ ν ∈ nuImg α s, (multν α s ν : ℝ) * ampNu α X ν
      = ∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p :=
    fun ν hν => (ampNu_fiber_sum_aux s X hν).symm
  have hL : ∑ ν ∈ nuImg α s, ∑ ν' ∈ (nuImg α s).filter (fun ν' => Q ν ν'),
        ((multν α s ν : ℝ) * ampNu α X ν) * ((multν α s ν' : ℝ) * ampNu α X ν')
      = ∑ ν ∈ nuImg α s, ∑ ν' ∈ (nuImg α s).filter (fun ν' => Q ν ν'),
        (∑ p ∈ s.filter (fun p => nu α p = ν), ampW α X p)
          * (∑ p' ∈ s.filter (fun p' => nu α p' = ν'), ampW α X p') := by
    refine Finset.sum_congr rfl fun ν hν => Finset.sum_congr rfl fun ν' hν' => ?_
    rw [hfib ν hν, hfib ν' (Finset.mem_filter.mp hν').1]
  have hR : (∑ p ∈ s, ∑ p' ∈ s.filter (nearC α C₀ T p), ampW α X p * ampW α X p')
      = ∑ p ∈ s, ∑ p' ∈ s.filter (fun p' => Q (nu α p) (nu α p')),
          ampW α X p * ampW α X p' := by
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr (Finset.filter_congr (fun p' _ => hnear p p')) fun _ _ => rfl
  refine hL.trans ?_
  rw [hR]
  exact sum_pair_fiber (α := α) s (ampW α X) Q


/-- The diagonal over distinct values, in pair language. -/
theorem ampNu_sq_sum {α : ℝ} (hirr : Irrational α) : ∀ X : ℝ,
    ∑ ν ∈ nuImg α (pairBox α X),
        ((multν α (pairBox α X) ν : ℝ) * ampNu α X ν) ^ 2
      = 2 * ∑ p ∈ pairBox α X, (ampW α X p) ^ 2 - sqSum α X := by
  intro X
  set s := pairBox α X with hs
  set w : ℝ → ℝ := fun ν => ampNu α X ν with hw
  set r : ℝ → ℝ := fun ν => (multν α s ν : ℝ) with hr
  have h1 : ∑ p ∈ s, w (nu α p) * (∑ p' ∈ s.filter (fun p' => nu α p' = nu α p), w (nu α p'))
      = ∑ ν ∈ nuImg α s, r ν * (w ν * (r ν * w ν)) := by
    rw [show ∑ p ∈ s, w (nu α p)
          * (∑ p' ∈ s.filter (fun p' => nu α p' = nu α p), w (nu α p'))
        = ∑ p ∈ s, w (nu α p) * (r (nu α p) * w (nu α p)) from
      Finset.sum_congr rfl fun p _ => by
        rw [sum_fiber_const (α := α) (s := s) (ν := nu α p) (h := w)]]
    exact sum_fiber_count s (fun μ => w μ * (r μ * w μ))
  have hm := main_term_eq hirr X (ampNu α X)
  have h2 : ∑ ν ∈ nuImg α s, r ν * (w ν * (r ν * w ν))
      = ∑ ν ∈ nuImg α s, (r ν * w ν) ^ 2 := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  calc ∑ ν ∈ nuImg α s, (r ν * w ν) ^ 2
      = ∑ ν ∈ nuImg α s, r ν * (w ν * (r ν * w ν)) := h2.symm
    _ = ∑ p ∈ s, w (nu α p)
          * (∑ p' ∈ s.filter (fun p' => nu α p' = nu α p), w (nu α p')) := h1.symm
    _ = 2 * ∑ p ∈ s, (w (nu α p)) ^ 2
          - ∑ p ∈ s.filter (fun p => p.1 = p.2), (w (nu α p)) ^ 2 := hm
    _ = 2 * ∑ p ∈ s, (ampW α X p) ^ 2 - sqSum α X := by
        rw [sqSum]
        rfl

end
end D4
