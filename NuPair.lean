import NuReindex
set_option maxHeartbeats 800000
open MeasureTheory intervalIntegral HurwitzZeta Filter
open scoped ContDiff
noncomputable section

/-!
# Proposition 11 — the value-level reindexing into the shape `∑_{ν,ν'} a_ν b_ν' g(T log(ν'/ν))`

`A α T t = ∑_p ampC(cutN T) p · e^{i t λ_p}` and `B α T t = ∑_q (ampC(cutX T) q − ampC(cutN T) q) e^{i t λ_q}`
are sums over *pairs* `(n₁,n₂)`.  Every counting estimate below is stated instead
over *distinct values* `ν = (n₁+α)(n₂+α)`, with weights

  `a_ν = r(ν)Φ(ν/cutN T)/√ν`,   `b_ν = r(ν)(Φ(ν/cutX T) − Φ(ν/cutN T))/√ν`,

where `r(ν)` is the multiplicity of the value `ν`.  This file supplies exactly that dictionary:

* `DP_eq_nuSumC`, `A_eq_aNuSum`, `B_eq_bNuSum` : the three sums over `nuImg` with the weights above;
* `AB_eq_nuPairSum` : the cross term grouped by the frequency `T·log(ν'/ν)`;
* `IC_eq_nuPairSum` : `IC` as the same double sum with the character integral evaluated;
* `abs_IC_le_nuPair` : `(1/T)|IC| ≤ ∑∑ a_ν b_ν' · Kh(log ν' − log ν)` for **any** pointwise kernel
  bound `Kh`, which is the input shape of §5.1 (near window, `Kh` the indicator) and §5.2
  (far window, `Kh(y) = |y|^{-3}`).

Nothing here is analytic: it is `Finset.sum_fiberwise_of_maps_to` plus the fibre-count
normalisation `ampC_eq`/`cpow_factor`.
-/

namespace D4

/-! ## 0. `Φ` is antitone -/

lemma Phi_anti : Antitone Phi := fun a b hab => Real.smoothTransition.monotone (by linarith)

/-- `Φ(ν/X) ≥ Φ(ν/N)` when `N ≤ X` and `ν > 0`. -/
lemma Phi_div_le {ν N X : ℝ} (hν : 0 < ν) (hN : 0 < N) (hNX : N ≤ X) :
    Phi (ν / N) ≤ Phi (ν / X) :=
  Phi_anti (div_le_div_of_nonneg_left (le_of_lt hν) hN hNX)

/-! ## 1. The value-level amplitudes `a_ν`, `b_ν` -/

/-- The set of distinct values of `ν` over `pairBox α (cutN T)`. -/
def nuN (α T : ℝ) : Finset ℝ := nuImg α (pairBox α (cutN T))

/-- The set of distinct values of `ν` over `pairBox α (cutX T)`. -/
def nuX (α T : ℝ) : Finset ℝ := nuImg α (pairBox α (cutX T))

/-- `a_ν = r(ν)·Φ(ν/N)/√ν` with `N = cutN T`. -/
def aNu (α T ν : ℝ) : ℝ := (multν α (pairBox α (cutN T)) ν : ℝ) * ampNu α (cutN T) ν

/-- `b_ν = r(ν)·(Φ(ν/X) − Φ(ν/N))/√ν` with `N = cutN T`, `X = cutX T`. -/
def bNu (α T ν : ℝ) : ℝ :=
  (multν α (pairBox α (cutX T)) ν : ℝ) * (ampNu α (cutX T) ν - ampNu α (cutN T) ν)

lemma nuN_pos {α T : ℝ} (hα : 0 < α) {ν : ℝ} (hν : ν ∈ nuN α T) : 0 < ν := by
  obtain ⟨p, -, hpe⟩ := Finset.mem_image.mp hν
  rw [← hpe]
  exact nu_pos hα p

lemma nuX_pos {α T : ℝ} (hα : 0 < α) {ν : ℝ} (hν : ν ∈ nuX α T) : 0 < ν := by
  obtain ⟨p, -, hpe⟩ := Finset.mem_image.mp hν
  rw [← hpe]
  exact nu_pos hα p

/-- `ampNuC`, the complex value amplitude, in split form. -/
lemma ampNuC_eq_cpow {α X : ℝ} {ν : ℝ} (hν : 0 < ν) :
    ampNuC α X ν = (((ν : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ)) * (Phi (ν / X) : ℂ) := by
  have h1 : ((ν ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((ν : ℂ) ^ ((-(1 / 2 : ℝ)) : ℂ)) := by
    rw [Complex.ofReal_cpow (le_of_lt hν)]
    norm_num
  unfold ampNuC ampNu
  push_cast
  rw [h1]
  norm_num

lemma aNu_nonneg {α T ν : ℝ} (hν : 0 < ν) : 0 ≤ aNu α T ν :=
  mul_nonneg (Nat.cast_nonneg _) (ampNu_nonneg hν)

lemma bNu_nonneg {α T ν : ℝ} (hν : 0 < ν) (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T) :
    0 ≤ bNu α T ν := by
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  have hmono : Phi (ν / cutN T) ≤ Phi (ν / cutX T) := Phi_div_le hν hN hNX
  unfold ampNu
  have h1 : (0 : ℝ) ≤ ν ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hν) _
  nlinarith [h1, hmono]

/-! ## 2. `DP` as a sum over distinct values -/

/-- **`DP` in value form**: `DP α X t = ∑_ν r(ν)·ν^{-1/2}Φ(ν/X)·e^{-it log ν}`. -/
theorem DP_eq_nuSumC {α : ℝ} (hα : 0 < α) (X t : ℝ) :
    DP α X t = ∑ ν ∈ nuImg α (pairBox α X),
      ((multν α (pairBox α X) ν : ℝ) : ℂ) * ampNuC α X ν *
        Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
  classical
  have hfib : ∀ ν ∈ nuImg α (pairBox α X),
      (∑ p ∈ (pairBox α X).filter (fun p => nu α p = ν),
          (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / X) : ℂ)))
        = ((multν α (pairBox α X) ν : ℝ) : ℂ) * ampNuC α X ν *
            Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
    intro ν hν
    have hνpos : 0 < ν := by
      obtain ⟨p, -, hpe⟩ := Finset.mem_image.mp hν
      rw [← hpe]
      exact nu_pos hα p
    have hstep : ∀ p ∈ (pairBox α X).filter (fun p => nu α p = ν),
        (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / X) : ℂ))
          = ampNuC α X ν *
              Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
      intro p hp
      have hpν : nu α p = ν := (Finset.mem_filter.mp hp).2
      rw [hpν, cpow_factor hνpos, ampNuC_eq_cpow (X := X) hνpos]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul, multν]
    push_cast
    ring
  rw [DP_eq_sum, ← Finset.sum_fiberwise_of_maps_to
    (s := pairBox α X) (t := nuImg α (pairBox α X)) (g := fun p => nu α p)
    (fun p hp => Finset.mem_image_of_mem _ hp)
    (fun p => (((nu α p : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) * (Phi (nu α p / X) : ℂ))),
    show (nuImg α (pairBox α X)) = (pairBox α X).image (fun p => nu α p) from rfl]
  exact Finset.sum_congr rfl hfib

/-- **`A` in value form.** -/
theorem A_eq_aNuSum {α : ℝ} (hα : 0 < α) (T t : ℝ) :
    A α T t = ∑ ν ∈ nuN α T, ((aNu α T ν : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
  rw [A, DP_eq_nuSumC hα]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [aNu, ampNuC]
  push_cast
  ring

/-! ## 3. The cut-off comparison `N = cutN T ≤ X = cutX T` -/

/-- `ν_p < 2X` forces `p ∈ pairBox α X`. -/
lemma mem_pairBox_of_nu_lt {α X : ℝ} (hα : 0 < α) {p : ℕ × ℕ} (h : nu α p < 2 * X) :
    p ∈ pairBox α X := by
  rw [mem_pairBox]
  have key : ∀ q : ℕ, nstar α q * α < 2 * X → q ≤ ⌊2 * X / α⌋₊ := by
    intro q hq
    refine Nat.le_floor ?_
    have hlt : nstar α q < 2 * X / α := by
      rw [lt_div_iff₀ hα]; linarith
    have hq' : (q : ℝ) ≤ nstar α q := by
      simp only [nstar]; linarith
    linarith
  constructor
  · refine key p.1 ?_
    have hle := mul_le_mul_of_nonneg_left (alpha_le_nstar (le_of_lt hα) p.2)
      (le_of_lt (nstar_pos hα p.1))
    have hnu : nstar α p.1 * nstar α p.2 = nu α p := rfl
    linarith
  · refine key p.2 ?_
    have hle := mul_le_mul_of_nonneg_left (alpha_le_nstar (le_of_lt hα) p.1)
      (le_of_lt (nstar_pos hα p.2))
    have hnu : nstar α p.2 * nstar α p.1 = nu α p := by
      rw [mul_comm]; rfl
    linarith

/-- Below `2·cutN T` the multiplicities of a value agree in the two boxes. -/
lemma multν_eq_of_lt {α T ν : ℝ} (hα : 0 < α) (hNX : cutN T ≤ cutX T)
    (hν : ν < 2 * cutN T) :
    multν α (pairBox α (cutN T)) ν = multν α (pairBox α (cutX T)) ν := by
  unfold multν
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact ⟨pairBox_mono hα hNX h.1, h.2⟩
  · rintro ⟨-, h2⟩
    exact ⟨mem_pairBox_of_nu_lt hα (h2 ▸ hν), h2⟩

/-- `ampNu` vanishes beyond the cut-off. -/
lemma ampNu_eq_zero_of_le {α N ν : ℝ} (hN : 0 < N) (h : 2 * N ≤ ν) : ampNu α N ν = 0 := by
  unfold ampNu
  have h2 : 2 ≤ ν / N := by rw [le_div_iff₀ hN]; linarith
  rw [Phi_eq_zero h2, mul_zero]

/-- `DP α N` written as a sum over the **larger** value set `nuImg α (pairBox α X)`, `X ≥ N`. -/
theorem DP_eq_nuSumC_of_le {α : ℝ} (hα : 0 < α) {N X : ℝ} (hNX : N ≤ X) (t : ℝ) :
    DP α N t = ∑ ν ∈ nuImg α (pairBox α X),
      ((multν α (pairBox α N) ν : ℝ) : ℂ) * ampNuC α N ν *
        Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
  rw [DP_eq_nuSumC hα]
  refine Finset.sum_subset (Finset.image_subset_image (pairBox_mono hα hNX)) ?_
  intro ν _ hνN
  have hzero : multν α (pairBox α N) ν = 0 := by
    unfold multν
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hpe
    exact hνN (Finset.mem_image.mpr ⟨p, hp, hpe⟩)
  rw [hzero]
  simp

/-- **`B` in value form.** -/
theorem B_eq_bNuSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T)
    (t : ℝ) :
    B α T t = ∑ ν ∈ nuX α T, ((bNu α T ν : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) := by
  unfold B
  rw [DP_eq_nuSumC hα, DP_eq_nuSumC_of_le hα hNX]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rcases lt_or_ge ν (2 * cutN T) with hlt | hge
  · rw [multν_eq_of_lt hα hNX hlt]
    simp only [bNu, ampNuC]
    push_cast
    ring
  · have hzero : ampNu α (cutN T) ν = 0 := ampNu_eq_zero_of_le hN hge
    simp only [bNu, ampNuC, hzero, sub_zero]
    push_cast
    ring

/-! ## 4. The cross term grouped by the frequency `log ν' − log ν` -/

lemma conj_exp_I_real {θ t : ℝ} :
    (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ)))
      = Complex.exp (-(Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma exp_add_neg_I {a b t : ℝ} :
    Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (t : ℂ)) *
      Complex.exp (-(Complex.I * ((-b : ℝ) : ℂ) * (t : ℂ)))
      = Complex.exp (Complex.I * (((b - a) : ℝ) : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`AB` as a double sum over values, grouped by the frequency `log ν' − log ν`.** -/
theorem AB_eq_nuPairSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hN : 0 < cutN T)
    (hNX : cutN T ≤ cutX T) (t : ℝ) :
    AB α T t = ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ)) := by
  unfold AB
  rw [A_eq_aNuSum hα, B_eq_bNuSum hα hN hNX, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ => ?_
  rw [show (starRingEnd ℂ) (((bNu α T ν' : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-Real.log ν' : ℝ) : ℂ) * (t : ℂ)))
      = ((bNu α T ν' : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((-Real.log ν' : ℝ) : ℂ) * (t : ℂ))) from by
    rw [map_mul, Complex.conj_ofReal, conj_exp_I_real]]
  have h1 : ((aNu α T ν : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) *
        (((bNu α T ν' : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ((-Real.log ν' : ℝ) : ℂ) * (t : ℂ))))
      = ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((-Real.log ν : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-(Complex.I * ((-Real.log ν' : ℝ) : ℂ) * (t : ℂ)))) := by
    push_cast
    ring
  rw [h1, exp_add_neg_I]

/-! ## 5. `IC` as the same double sum, and the weighted bound -/

/-- **`IC` as a double sum over values**, with the character integral evaluated. -/
theorem IC_eq_nuPairSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hN : 0 < cutN T)
    (hNX : cutN T ≤ cutX T) :
    IC α T = (∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
        ∫ t in T..(2 * T),
          Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))).re := by
  have hcont : Continuous (fun t : ℝ => ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))) := by
    fun_prop
  have step1 : IC α T = ∫ t in T..(2 * T), (∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))).re := by
    unfold IC
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact congrArg Complex.re (AB_eq_nuPairSum hα hN hNX t)
  rw [step1]
  have hre : ∫ t in T..(2 * T), (∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))).re
      = (∫ t in T..(2 * T), ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
          ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))).re := by
    simpa using Complex.reCLM.intervalIntegral_comp_comm
      (f := fun t : ℝ => ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
        ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ)))
      (hcont.intervalIntegrable _ _)
  rw [hre]
  congr 1
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun ν' _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro ν' _
      exact (by fun_prop : Continuous (fun t : ℝ =>
        ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ)))).intervalIntegrable _ _
  · intro ν _
    exact (by fun_prop : Continuous (fun t : ℝ => ∑ ν' ∈ nuX α T,
      ((aNu α T ν * bNu α T ν' : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ)))).intervalIntegrable _ _

/-- **The weighted double-sum bound.**  For any pointwise bound `Kh` on `(1/T)‖∫_T^{2T} e^{iθt}‖`,

  `(1/T)|IC α T| ≤ ∑_{ν,ν'} a_ν b_ν' · Kh(log ν' − log ν)`.

`Kh` is the slot for the two counting estimates: `Kh y = 1_{|T y| ≤ s}` (near window, §5.1) taken
together with `Kh y = |Ty|^{-3}1_{|Ty| > s}` (far window, §5.2). -/
theorem abs_IC_le_nuPair {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 < T) (hN : 0 < cutN T)
    (hNX : cutN T ≤ cutX T) {Kh : ℝ → ℝ}
    (hKh : ∀ θ : ℝ, (1 / T) * ‖∫ t in T..(2 * T),
      Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖ ≤ Kh θ) :
    |(1 / T) * IC α T| ≤ ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      aNu α T ν * bNu α T ν' * Kh (Real.log ν' - Real.log ν) := by
  set R : ℝ := ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      aNu α T ν * bNu α T ν' *
        ‖∫ t in T..(2 * T),
          Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))‖ with hR
  have hstep : |IC α T| ≤ R := by
    rw [IC_eq_nuPairSum hα hN hNX, hR]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν hν =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν' hν' => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (aNu_nonneg (nuN_pos hα hν))
        (bNu_nonneg (nuX_pos hα hν') hN hNX))]
  have hTR : (1 / T) * R = ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      aNu α T ν * bNu α T ν' * ((1 / T) *
        ‖∫ t in T..(2 * T),
          Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))‖) := by
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν' _ => ?_
    ring
  have hfin : (∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
      aNu α T ν * bNu α T ν' * ((1 / T) *
        ‖∫ t in T..(2 * T),
          Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))‖))
      ≤ ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
          aNu α T ν * bNu α T ν' * Kh (Real.log ν' - Real.log ν) := by
    refine Finset.sum_le_sum fun ν hν => Finset.sum_le_sum fun ν' hν' => ?_
    exact mul_le_mul_of_nonneg_left (hKh _) (mul_nonneg (aNu_nonneg (nuN_pos hα hν))
      (bNu_nonneg (nuX_pos hα hν') hN hNX))
  calc |(1 / T) * IC α T| = (1 / T) * |IC α T| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
    _ ≤ (1 / T) * R := by
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T,
          aNu α T ν * bNu α T ν' * ((1 / T) *
            ‖∫ t in T..(2 * T),
              Complex.exp (Complex.I * (((Real.log ν' - Real.log ν) : ℝ) : ℂ) * (t : ℂ))‖)) := hTR
    _ ≤ _ := hfin

/-! ## 6. The bridge to the *pair-pair* sums that `Lemma7Hyp` counts -/

/-- Fibre summation: a value-level sum with the multiplicity weight is the index-level sum. -/
lemma sum_nuImg_mul {α : ℝ} (s : Finset (ℕ × ℕ)) (h : ℝ → ℝ) :
    ∑ ν ∈ nuImg α s, (multν α s ν : ℝ) * h ν = ∑ p ∈ s, h (nu α p) :=
  (sum_fiber_count s h).symm

/-- **The value-level double sum is the pair-pair sum.**  `Lemma7Hyp` counts admissible
`(n₁,n₂,m₁,m₂)` — i.e. pairs of *indices* `(p,q)` — so this is the identity that lets the §5
estimates be applied. -/
theorem nuPairSum_eq_pairSum {α T : ℝ} (g : ℝ → ℝ → ℝ) :
    ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T, aNu α T ν * bNu α T ν' * g ν ν'
      = ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
          ampW α (cutN T) p * (ampW α (cutX T) q - ampW α (cutN T) q)
            * g (nu α p) (nu α q) := by
  have h1 : ∑ ν ∈ nuN α T, ∑ ν' ∈ nuX α T, aNu α T ν * bNu α T ν' * g ν ν'
      = ∑ ν ∈ nuN α T, (multν α (pairBox α (cutN T)) ν : ℝ) *
          ∑ ν' ∈ nuX α T, ampNu α (cutN T) ν * bNu α T ν' * g ν ν' := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν' _ => ?_
    unfold aNu
    ring
  simp only [nuN] at h1 ⊢
  rw [h1, sum_nuImg_mul (pairBox α (cutN T))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 : ∑ ν' ∈ nuX α T, ampNu α (cutN T) (nu α p) * bNu α T ν' * g (nu α p) ν'
      = ampNu α (cutN T) (nu α p) * ∑ ν' ∈ nuX α T, bNu α T ν' * g (nu α p) ν' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν' _ => by ring
  rw [h2]
  have h3 : ∑ ν' ∈ nuX α T, bNu α T ν' * g (nu α p) ν'
      = ∑ q ∈ pairBox α (cutX T),
          (ampNu α (cutX T) (nu α q) - ampNu α (cutN T) (nu α q)) * g (nu α p) (nu α q) := by
    simp only [nuX]
    rw [← sum_nuImg_mul (pairBox α (cutX T))
      (fun ν' => (ampNu α (cutX T) ν' - ampNu α (cutN T) ν') * g (nu α p) ν')]
    refine Finset.sum_congr rfl fun ν' _ => ?_
    unfold bNu
    ring
  rw [h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [ampW, ampNu]
  ring

/-- `∑_ν a_ν` is the index-level sum of `ampW`. -/
theorem sum_aNu_eq {α T : ℝ} :
    ∑ ν ∈ nuN α T, aNu α T ν = ∑ p ∈ pairBox α (cutN T), ampW α (cutN T) p := by
  have h := sum_nuImg_mul (α := α) (pairBox α (cutN T)) (ampNu α (cutN T))
  have h2 : ∑ ν ∈ nuN α T, aNu α T ν
      = ∑ ν ∈ nuN α T, (multν α (pairBox α (cutN T)) ν : ℝ) * ampNu α (cutN T) ν := rfl
  rw [h2]
  simp only [nuN]
  rw [h]
  rfl

/-- `∑_ν b_ν` is the index-level sum of `ampW(cutX) − ampW(cutN)`. -/
theorem sum_bNu_eq {α T : ℝ} :
    ∑ ν ∈ nuX α T, bNu α T ν
      = ∑ q ∈ pairBox α (cutX T), (ampW α (cutX T) q - ampW α (cutN T) q) := by
  have h := sum_nuImg_mul (α := α) (pairBox α (cutX T))
    (fun ν => ampNu α (cutX T) ν - ampNu α (cutN T) ν)
  have h2 : ∑ ν ∈ nuX α T, bNu α T ν
      = ∑ ν ∈ nuX α T, (multν α (pairBox α (cutX T)) ν : ℝ) *
          (ampNu α (cutX T) ν - ampNu α (cutN T) ν) := rfl
  rw [h2]
  simp only [nuX]
  rw [h]
  rfl

/-! ## 7. The fibre bound `r(ν) ≤ 2` and the per-layer amplitude bounds -/

/-- **`r(ν) ≤ 2`** for irrational `α`, in multiplicity form. -/
lemma multν_le_two {α : ℝ} (hirr : Irrational α) {X ν : ℝ}
    (hν : ν ∈ nuImg α (pairBox α X)) : multν α (pairBox α X) ν ≤ 2 := by
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hν
  unfold multν
  rw [← hpe, fiber_nu hirr hp]
  split_ifs with h
  · simp
  · rw [Finset.card_insert_of_notMem]
    · simp
    · simp only [Finset.mem_singleton]
      intro heq
      exact h (congrArg Prod.fst heq)

lemma aNu_le {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {T ν : ℝ} (hν : ν ∈ nuN α T) :
    aNu α T ν ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
  have hm : (multν α (pairBox α (cutN T)) ν : ℝ) ≤ 2 := by
    exact_mod_cast multν_le_two hirr hν
  have h0 : (0 : ℝ) ≤ ν := le_of_lt (nuN_pos hα hν)
  have h1 : ampNu α (cutN T) ν ≤ ν ^ (-(1 / 2 : ℝ)) := by
    calc ampNu α (cutN T) ν = ν ^ (-(1 / 2 : ℝ)) * Phi (ν / cutN T) := rfl
      _ ≤ ν ^ (-(1 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (Phi_le_one _) (Real.rpow_nonneg h0 _)
      _ = ν ^ (-(1 / 2 : ℝ)) := mul_one _
  have h2 : (0 : ℝ) ≤ ampNu α (cutN T) ν := ampNu_nonneg (nuN_pos hα hν)
  calc aNu α T ν = (multν α (pairBox α (cutN T)) ν : ℝ) * ampNu α (cutN T) ν := rfl
    _ ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := mul_le_mul hm h1 h2 (by norm_num)

lemma bNu_le {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {T ν : ℝ} (hN : 0 < cutN T)
    (hNX : cutN T ≤ cutX T) (hν : ν ∈ nuX α T) :
    bNu α T ν ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
  have hm : (multν α (pairBox α (cutX T)) ν : ℝ) ≤ 2 := by
    exact_mod_cast multν_le_two hirr hν
  have h0 : (0 : ℝ) ≤ ν := le_of_lt (nuX_pos hα hν)
  have hb0 : (0 : ℝ) ≤ ampNu α (cutX T) ν - ampNu α (cutN T) ν := by
    unfold ampNu
    have hmono : Phi (ν / cutN T) ≤ Phi (ν / cutX T) := Phi_div_le (nuX_pos hα hν) hN hNX
    have h1 : (0 : ℝ) ≤ ν ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h0 _
    nlinarith [hmono, h1]
  have h1 : ampNu α (cutX T) ν - ampNu α (cutN T) ν ≤ ν ^ (-(1 / 2 : ℝ)) := by
    have hle : ampNu α (cutX T) ν ≤ ν ^ (-(1 / 2 : ℝ)) := by
      calc ampNu α (cutX T) ν = ν ^ (-(1 / 2 : ℝ)) * Phi (ν / cutX T) := rfl
        _ ≤ ν ^ (-(1 / 2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (Phi_le_one _) (Real.rpow_nonneg h0 _)
        _ = ν ^ (-(1 / 2 : ℝ)) := mul_one _
    have hnn : (0 : ℝ) ≤ ampNu α (cutN T) ν := ampNu_nonneg (nuX_pos hα hν)
    linarith
  calc bNu α T ν = (multν α (pairBox α (cutX T)) ν : ℝ) *
        (ampNu α (cutX T) ν - ampNu α (cutN T) ν) := rfl
    _ ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := mul_le_mul hm h1 hb0 (by norm_num)

/-- On a dyadic layer `ν ≥ K` the product of the two amplitudes is at most `4/K`. -/
lemma aNu_mul_bNu_le {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {T K ν ν' : ℝ}
    (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T) (hK : 0 < K)
    (hν : ν ∈ nuN α T) (hν' : ν' ∈ nuX α T) (h1 : K ≤ ν) (h2 : K ≤ ν') :
    aNu α T ν * bNu α T ν' ≤ 4 / K := by
  have ha := aNu_le hα hirr hν
  have hb := bNu_le hα hirr hN hNX hν'
  have hp : (0 : ℝ) < ν := nuN_pos hα hν
  have h2' : (0 : ℝ) ≤ 2 * ν ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_nonneg (le_of_lt hp) (-(1 / 2 : ℝ)); linarith
  have hstep := mul_le_mul ha hb (bNu_nonneg (nuX_pos hα hν') hN hNX) h2'
  have hsplit : (2 * ν ^ (-(1 / 2 : ℝ))) * (2 * ν' ^ (-(1 / 2 : ℝ)))
      = 4 * ((ν * ν') ^ (-(1 / 2 : ℝ))) := by
    rw [Real.mul_rpow (x := ν) (y := ν') (z := (-(1 / 2 : ℝ))) (le_of_lt hp)
      (le_of_lt (nuX_pos hα hν'))]
    ring
  have hKKK : (K * K) ^ (-(1 / 2 : ℝ)) = 1 / K := by
    rw [Real.mul_rpow (x := K) (y := K) (z := (-(1 / 2 : ℝ))) (le_of_lt hK) (le_of_lt hK),
      rpow_neg_half_mul_self hK]
  have hmono : (ν * ν') ^ (-(1 / 2 : ℝ)) ≤ (K * K) ^ (-(1 / 2 : ℝ)) := by
    have hKK : K * K ≤ ν * ν' := mul_le_mul h1 h2 (le_of_lt hK) (le_of_lt hp)
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hK hK) hKK (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  calc aNu α T ν * bNu α T ν'
      ≤ (2 * ν ^ (-(1 / 2 : ℝ))) * (2 * ν' ^ (-(1 / 2 : ℝ))) := hstep
    _ = 4 * ((ν * ν') ^ (-(1 / 2 : ℝ))) := hsplit
    _ ≤ 4 * ((K * K) ^ (-(1 / 2 : ℝ))) := by linarith
    _ = 4 * (1 / K) := by rw [hKKK]
    _ = 4 / K := by ring

/-! ## 8. Size of the weight sums: `∑_{p ∈ pairBox α X} ampW α X p = O_α(X)` -/

lemma ampW_le_factor {α X : ℝ} (hα : 0 < α) (p : ℕ × ℕ) :
    ampW α X p ≤ (nstar α p.1) ^ (-(1 / 2 : ℝ)) * (nstar α p.2) ^ (-(1 / 2 : ℝ)) := by
  have hν : 0 < nu α p := nu_pos hα p
  have h1 : ampW α X p ≤ (nu α p) ^ (-(1 / 2 : ℝ)) :=
    calc ampW α X p = (nu α p) ^ (-(1 / 2 : ℝ)) * Phi (nu α p / X) := rfl
      _ ≤ (nu α p) ^ (-(1 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (Phi_le_one _) (Real.rpow_nonneg (le_of_lt hν) _)
      _ = (nu α p) ^ (-(1 / 2 : ℝ)) := mul_one _
  refine h1.trans (le_of_eq ?_)
  rw [show nu α p = nstar α p.1 * nstar α p.2 from rfl,
    Real.mul_rpow (le_of_lt (nstar_pos hα p.1)) (le_of_lt (nstar_pos hα p.2))]

/-- `(n+α)^{-1/2} = 1/√(n+α)`. -/
lemma nstar_rpow_neg_half (α : ℝ) (hα : 0 < α) (n : ℕ) :
    (nstar α n) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (nstar α n) := by
  have hpos : 0 < nstar α n := nstar_pos hα n
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hpos)]
  simp

/-- The `√`-telescoping step: `1/√(n+α) ≤ 2(√(n+α) − √(n−1+α))`. -/
lemma inv_sqrt_le_two_sub {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (nstar α n) ^ (-(1 / 2 : ℝ))
      ≤ 2 * (Real.sqrt (nstar α n) - Real.sqrt (nstar α (n - 1))) := by
  have hpos : 0 < nstar α n := nstar_pos hα n
  have hpos' : 0 < nstar α (n - 1) := nstar_pos hα (n - 1)
  have hle : nstar α (n - 1) ≤ nstar α n := by
    unfold nstar
    have hcast : (((n - 1 : ℕ)) : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le n 1
    linarith
  have hdiff : nstar α n - nstar α (n - 1) = 1 := by
    unfold nstar
    have hcast : ((n : ℕ) : ℝ) = (((n - 1 : ℕ)) : ℝ) + 1 := by
      have h := Nat.sub_add_cancel hn
      have : (((n - 1) + 1 : ℕ) : ℝ) = (((n - 1 : ℕ)) : ℝ) + 1 := by push_cast; ring
      rw [← this, h]
    linarith
  have hkey : Real.sqrt (nstar α n) - Real.sqrt (nstar α (n - 1))
      = 1 / (Real.sqrt (nstar α n) + Real.sqrt (nstar α (n - 1))) := by
    rw [eq_div_iff (by positivity)]
    have h1 : Real.sqrt (nstar α n) * Real.sqrt (nstar α n) = nstar α n :=
      Real.mul_self_sqrt (le_of_lt hpos)
    have h2 : Real.sqrt (nstar α (n - 1)) * Real.sqrt (nstar α (n - 1)) = nstar α (n - 1) :=
      Real.mul_self_sqrt (le_of_lt hpos')
    nlinarith [h1, h2, hdiff]
  have hb : Real.sqrt (nstar α (n - 1)) ≤ Real.sqrt (nstar α n) := Real.sqrt_le_sqrt hle
  have ha : 0 < Real.sqrt (nstar α n) := Real.sqrt_pos.mpr hpos
  have hs : 0 < Real.sqrt (nstar α n) + Real.sqrt (nstar α (n - 1)) := by positivity
  have hstep : 1 / Real.sqrt (nstar α n)
      ≤ 2 / (Real.sqrt (nstar α n) + Real.sqrt (nstar α (n - 1))) := by
    rw [div_le_div_iff₀ ha hs]
    nlinarith
  rw [nstar_rpow_neg_half α hα n]
  calc 1 / Real.sqrt (nstar α n)
      ≤ 2 / (Real.sqrt (nstar α n) + Real.sqrt (nstar α (n - 1))) := hstep
    _ = 2 * (1 / (Real.sqrt (nstar α n) + Real.sqrt (nstar α (n - 1)))) := by ring
    _ = 2 * (Real.sqrt (nstar α n) - Real.sqrt (nstar α (n - 1))) := by rw [hkey]

/-- `∑_{n ≤ m} (n+α)^{-1/2} ≤ α^{-1/2} + 2√(m+α)` by `√`-telescoping. -/
lemma sum_nstar_rpow_neg_half_le {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), (nstar α n) ^ (-(1 / 2 : ℝ))
      ≤ 1 / Real.sqrt α + 2 * Real.sqrt ((m : ℝ) + α) := by
  have hsplit : ∑ n ∈ Finset.range (m + 1), (nstar α n) ^ (-(1 / 2 : ℝ))
      = (∑ i ∈ Finset.range m, (nstar α (i + 1)) ^ (-(1 / 2 : ℝ)))
        + (nstar α 0) ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_range_succ' (fun n => (nstar α n) ^ (-(1 / 2 : ℝ))) m
  have hb : ∑ i ∈ Finset.range m, (nstar α (i + 1)) ^ (-(1 / 2 : ℝ))
      ≤ ∑ i ∈ Finset.range m,
          2 * (Real.sqrt (nstar α (i + 1)) - Real.sqrt (nstar α i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := inv_sqrt_le_two_sub (α := α) hα (n := i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    simpa [Nat.succ_sub_one] using h
  have htel := Finset.sum_range_sub (fun n : ℕ => 2 * Real.sqrt (nstar α n)) m
  have htel2 : ∑ i ∈ Finset.range m,
        2 * (Real.sqrt (nstar α (i + 1)) - Real.sqrt (nstar α i))
      = 2 * Real.sqrt (nstar α m) - 2 * Real.sqrt (nstar α 0) := by
    rw [← htel]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0s : nstar α 0 = α := by simp [nstar]
  have hzero : (nstar α 0) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt α := by
    have h := nstar_rpow_neg_half α hα 0
    rw [h0s] at h ⊢
    exact h
  have hmm : nstar α m = (m : ℝ) + α := rfl
  have hthis : ∑ i ∈ Finset.range m, (nstar α (i + 1)) ^ (-(1 / 2 : ℝ))
      ≤ 2 * Real.sqrt ((m : ℝ) + α) - 2 * Real.sqrt α := by
    have h := hb.trans (le_of_eq htel2)
    rw [hmm, show Real.sqrt (nstar α 0) = Real.sqrt α from by rw [h0s]] at h
    exact h
  rw [hsplit, hzero]
  have hnn : (0 : ℝ) ≤ Real.sqrt α := Real.sqrt_nonneg α
  linarith [hthis]

/-- **`∑_{p ∈ pairBox α X} ampW α X p = O_α(X)`** — the `(∑a)(∑b)` bound for the far bins. -/
theorem sum_ampW_le {α X : ℝ} (hα : 0 < α) (hX : 0 < X) :
    ∑ p ∈ pairBox α X, ampW α X p
      ≤ (1 / Real.sqrt α + 2 * Real.sqrt (2 * X / α + α)) ^ 2 := by
  set m := ⌊2 * X / α⌋₊ with hm
  have h1 : ∑ p ∈ pairBox α X, ampW α X p
      ≤ ∑ p ∈ pairBox α X,
          (nstar α p.1) ^ (-(1 / 2 : ℝ)) * (nstar α p.2) ^ (-(1 / 2 : ℝ)) :=
    Finset.sum_le_sum fun p _ => ampW_le_factor hα p
  have h2 : ∑ p ∈ pairBox α X,
        (nstar α p.1) ^ (-(1 / 2 : ℝ)) * (nstar α p.2) ^ (-(1 / 2 : ℝ))
      = (∑ n ∈ Finset.range (m + 1), (nstar α n) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [hm, pairBox, Finset.sum_product]
    change ∑ x ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
        ∑ y ∈ Finset.range (⌊2 * X / α⌋₊ + 1),
          (nstar α x) ^ (-(1 / 2 : ℝ)) * (nstar α y) ^ (-(1 / 2 : ℝ))
      = (∑ n ∈ Finset.range (⌊2 * X / α⌋₊ + 1), (nstar α n) ^ (-(1 / 2 : ℝ))) ^ 2
    rw [← Finset.sum_mul_sum]
    ring
  rw [h2] at h1
  have hmle : (m : ℝ) + α ≤ 2 * X / α + α := by
    have h0 : (0 : ℝ) ≤ 2 * X / α := by positivity
    have hle : ((m : ℕ) : ℝ) ≤ 2 * X / α := by
      rw [hm]; exact Nat.floor_le h0
    linarith
  have h3 : ∑ n ∈ Finset.range (m + 1), (nstar α n) ^ (-(1 / 2 : ℝ))
      ≤ 1 / Real.sqrt α + 2 * Real.sqrt (2 * X / α + α) := by
    have h := sum_nstar_rpow_neg_half_le hα m
    have hsq : Real.sqrt ((m : ℝ) + α) ≤ Real.sqrt (2 * X / α + α) := Real.sqrt_le_sqrt hmle
    linarith
  exact h1.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (le_of_lt (nstar_pos hα n)) _) h3 2)

/-- Linear-in-`X` form of `sum_ampW_le`. -/
theorem sum_ampW_le_lin {α X : ℝ} (hα : 0 < α) (hX : 1 ≤ X) :
    ∑ p ∈ pairBox α X, ampW α X p
      ≤ (1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 2 * X := by
  have h0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX
  have hbase := sum_ampW_le hα h0
  set A := 1 / Real.sqrt α with hAdef
  set B := 2 * Real.sqrt (2 / α + α) with hBdef
  have hA0 : (0 : ℝ) ≤ A := by rw [hAdef]; positivity
  have hsX1 : (1 : ℝ) ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_le_sqrt hX
  have harg : 2 * X / α + α ≤ (2 / α + α) * X := by
    have e : 2 * X / α = (2 / α) * X := by field_simp
    rw [e]
    nlinarith [mul_nonneg (le_of_lt hα) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hle1 : A ≤ A * Real.sqrt X := by
    have h := mul_le_mul_of_nonneg_left hsX1 hA0
    rwa [mul_one] at h
  have hle2 : 2 * Real.sqrt (2 * X / α + α) ≤ B * Real.sqrt X := by
    have hs := Real.sqrt_le_sqrt harg
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / α + α)] at hs
    rw [hBdef]
    nlinarith [hs, Real.sqrt_nonneg X]
  have hsum : A + 2 * Real.sqrt (2 * X / α + α) ≤ (A + B) * Real.sqrt X := by
    have h1 : A + 2 * Real.sqrt (2 * X / α + α)
        ≤ A * Real.sqrt X + B * Real.sqrt X := by linarith
    calc A + 2 * Real.sqrt (2 * X / α + α)
        ≤ A * Real.sqrt X + B * Real.sqrt X := h1
      _ = (A + B) * Real.sqrt X := by ring
  have hsq : (A + 2 * Real.sqrt (2 * X / α + α)) ^ 2 ≤ ((A + B) * Real.sqrt X) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  have hfin : ((A + B) * Real.sqrt X) ^ 2 = (A + B) ^ 2 * X := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt h0)]
  calc ∑ p ∈ pairBox α X, ampW α X p
      ≤ (A + 2 * Real.sqrt (2 * X / α + α)) ^ 2 := by
        rw [hAdef] at hbase ⊢
        exact hbase
    _ ≤ ((A + B) * Real.sqrt X) ^ 2 := hsq
    _ = (A + B) ^ 2 * X := hfin
    _ = (1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 2 * X := by rw [hAdef, hBdef]

/-- **`(∑_ν a_ν)(∑_{ν'} b_{ν'}) = O_α(cutN T · cutX T)`** — the far-window `o(1)` input. -/
theorem sum_aNu_mul_sum_bNu_le {α T : ℝ} (hα : 0 < α) (hN : 1 ≤ cutN T) (hNX : cutN T ≤ cutX T) :
    (∑ ν ∈ nuN α T, aNu α T ν) * (∑ ν' ∈ nuX α T, bNu α T ν')
      ≤ (1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 4 * (cutN T * cutX T) := by
  have hNpos : (0 : ℝ) < cutN T := lt_of_lt_of_le one_pos hN
  have hXpos : (0 : ℝ) < cutX T := lt_of_lt_of_le hNpos hNX
  have hX1 : (1 : ℝ) ≤ cutX T := le_trans hN hNX
  have ihn : ∑ ν ∈ nuN α T, aNu α T ν ≤
      (1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 2 * cutN T := by
    rw [sum_aNu_eq]; exact sum_ampW_le_lin hα hN
  have ihx : ∑ ν' ∈ nuX α T, bNu α T ν'
      ≤ (1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 2 * cutX T := by
    rw [sum_bNu_eq]
    refine (Finset.sum_le_sum fun q _ => ?_).trans (sum_ampW_le_lin hα hX1)
    have hq := ampW_nonneg hα (cutX T) q
    have : (0 : ℝ) ≤ ampW α (cutN T) q := ampW_nonneg hα (cutN T) q
    linarith
  have h0a : (0 : ℝ) ≤ ∑ ν ∈ nuN α T, aNu α T ν :=
    Finset.sum_nonneg fun ν hν => aNu_nonneg (nuN_pos hα hν)
  have h0b : (0 : ℝ) ≤ ∑ ν' ∈ nuX α T, bNu α T ν' :=
    Finset.sum_nonneg fun ν hν => bNu_nonneg (nuX_pos hα hν) hNpos hNX
  have hC : (0 : ℝ) ≤ (1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 2 := by positivity
  calc (∑ ν ∈ nuN α T, aNu α T ν) * (∑ ν' ∈ nuX α T, bNu α T ν')
      ≤ ((1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 2 * cutN T)
          * ((1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 2 * cutX T) :=
        mul_le_mul ihn ihx h0b (by positivity)
    _ = (1 / Real.sqrt α + 2 * Real.sqrt (2 / α + α)) ^ 4 * (cutN T * cutX T) := by ring

/-! ## 9. The diagonal `∑_ν a_ν b_ν` is at most the cross-diagonal weight `∑ crossW` -/

lemma nu_ge_of_not_mem_pairBox {α X : ℝ} (hα : 0 < α) {p : ℕ × ℕ}
    (hp : p ∉ pairBox α X) : 2 * X ≤ nu α p := by
  by_contra h
  exact hp (mem_pairBox_of_nu_lt hα (lt_of_not_ge h))

/-- A pair sum is unchanged when the box is enlarged, provided the summand vanishes where
`ampW α (cutN T) ·` does. -/
theorem sum_pairBox_congr {α T : ℝ} (hα : 0 < α) (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T)
    (G : ℕ × ℕ → ℝ) (hG : ∀ p, ampW α (cutN T) p = 0 → G p = 0) :
    ∑ p ∈ pairBox α (cutN T), G p = ∑ p ∈ pairBox α (cutX T), G p := by
  refine Finset.sum_subset (pairBox_mono hα hNX) ?_
  intro p _ hp
  exact hG p (ampW_eq_zero hN p (nu_ge_of_not_mem_pairBox hα hp))

/-- **The `ν = ν'` diagonal of the cross term is at most `∑ crossW = O_α(1 + log T)`.**  This is the
`C₁(1 + log T)` term of the near-window estimate: `a_ν b_ν ≤ 2·r(ν)·ν^{-1}Φ(ν/N)(Φ(ν/X) − Φ(ν/N))` because
`r(ν) ≤ 2`, and the right-hand side summed over `ν` is the diagonal weight `crossW`. -/
theorem diag_aNu_bNu_le {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {T : ℝ}
    (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T) :
    ∑ ν ∈ nuN α T, aNu α T ν * bNu α T ν
      ≤ ∑ p ∈ pairBox α (cutX T),
          2 * ampW α (cutN T) p * (ampW α (cutX T) p - ampW α (cutN T) p) := by
  have hpt : ∀ ν ∈ nuN α T, aNu α T ν * bNu α T ν
      ≤ 2 * ((multν α (pairBox α (cutN T)) ν : ℝ) *
          (ampNu α (cutN T) ν * (ampNu α (cutX T) ν - ampNu α (cutN T) ν))) := by
    intro ν hν
    have hνp := nuN_pos hα hν
    have hνX : ν ∈ nuX α T := by
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hν
      exact Finset.mem_image.mpr ⟨p, pairBox_mono hα hNX hp, hpe⟩
    have hmX : (multν α (pairBox α (cutX T)) ν : ℝ) ≤ 2 := by
      exact_mod_cast multν_le_two hirr hνX
    have hD : (0 : ℝ) ≤ ampNu α (cutX T) ν - ampNu α (cutN T) ν := by
      have hmono : Phi (ν / cutN T) ≤ Phi (ν / cutX T) := Phi_div_le hνp hN hNX
      have h1 : (0 : ℝ) ≤ ν ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hνp) _
      unfold ampNu
      nlinarith [hmono, h1]
    have ha0 : (0 : ℝ) ≤ ampNu α (cutN T) ν := ampNu_nonneg hνp
    have hm0 : (0 : ℝ) ≤ (multν α (pairBox α (cutN T)) ν : ℝ) := Nat.cast_nonneg _
    have h1 : (multν α (pairBox α (cutX T)) ν : ℝ)
        * (ampNu α (cutX T) ν - ampNu α (cutN T) ν) ≤ 2 * (ampNu α (cutX T) ν - ampNu α (cutN T) ν) :=
      mul_le_mul_of_nonneg_right hmX hD
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm0 ha0)
    calc aNu α T ν * bNu α T ν
        = ((multν α (pairBox α (cutN T)) ν : ℝ) * ampNu α (cutN T) ν)
            * ((multν α (pairBox α (cutX T)) ν : ℝ)
              * (ampNu α (cutX T) ν - ampNu α (cutN T) ν)) := rfl
      _ ≤ ((multν α (pairBox α (cutN T)) ν : ℝ) * ampNu α (cutN T) ν)
            * (2 * (ampNu α (cutX T) ν - ampNu α (cutN T) ν)) := h2
      _ = 2 * ((multν α (pairBox α (cutN T)) ν : ℝ) *
            (ampNu α (cutN T) ν * (ampNu α (cutX T) ν - ampNu α (cutN T) ν))) := by ring
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  have hfib : ∑ ν ∈ nuN α T, 2 * ((multν α (pairBox α (cutN T)) ν : ℝ) *
        (ampNu α (cutN T) ν * (ampNu α (cutX T) ν - ampNu α (cutN T) ν)))
      = 2 * ∑ p ∈ pairBox α (cutN T),
          ampNu α (cutN T) (nu α p)
            * (ampNu α (cutX T) (nu α p) - ampNu α (cutN T) (nu α p)) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [nuN]
    exact sum_nuImg_mul (pairBox α (cutN T))
      (fun ν => ampNu α (cutN T) ν * (ampNu α (cutX T) ν - ampNu α (cutN T) ν))
  rw [hfib]
  have hcongr : ∑ p ∈ pairBox α (cutN T),
        ampNu α (cutN T) (nu α p) * (ampNu α (cutX T) (nu α p) - ampNu α (cutN T) (nu α p))
      = ∑ p ∈ pairBox α (cutX T),
        ampNu α (cutN T) (nu α p) * (ampNu α (cutX T) (nu α p) - ampNu α (cutN T) (nu α p)) := by
    refine sum_pairBox_congr hα hN hNX _ ?_
    intro p hp
    rw [show ampNu α (cutN T) (nu α p) = 0 from hp, zero_mul]
  rw [hcongr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by
    simp only [ampW, ampNu]; ring

/-! ## 10. The supports of `a` and `b` -/

lemma Phi_eq_one_of_le {x : ℝ} (h : x ≤ 1) : Phi x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - x)

/-- `a_ν` is supported on `ν < 2·cutN T`. -/
lemma aNu_eq_zero_of_le {α T ν : ℝ} (hN : 0 < cutN T) (h : 2 * cutN T ≤ ν) :
    aNu α T ν = 0 := by
  unfold aNu
  rw [ampNu_eq_zero_of_le hN h, mul_zero]

/-- `b_ν` is supported on `cutN T < ν`. -/
lemma bNu_eq_zero_of_le {α T ν : ℝ} (hN : 0 < cutN T) (hNX : cutN T ≤ cutX T)
    (h : ν ≤ cutN T) : bNu α T ν = 0 := by
  have hX : 0 < cutX T := lt_of_lt_of_le hN hNX
  unfold bNu
  have h1 : Phi (ν / cutN T) = 1 := Phi_eq_one_of_le (by rw [div_le_one hN]; exact h)
  have h2 : Phi (ν / cutX T) = 1 :=
    Phi_eq_one_of_le (by rw [div_le_one hX]; exact h.trans hNX)
  rw [ampNu, ampNu, h1, h2, sub_self, mul_zero]

/-! ## 11. Rescaling the kernel to the fixed window `[1,2]` (the bridge to the collar) -/

/-- `∫_T^{2T} e^{iθt}dt = T·∫_1^2 e^{i(Tθ)u}du`.  This is the normalisation that lets the collar
bounds `|η̂|, |ρ̂|` on the *fixed* window `[1,2]` be plugged into `abs_IC_le_nuPair`'s `Kh`. -/
theorem integral_kernel_rescale {θ T : ℝ} :
    ∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))
      = (T : ℂ) * ∫ u in (1 : ℝ)..2,
          Complex.exp (Complex.I * (((T * θ : ℝ)) : ℂ) * (u : ℂ)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (f := fun x : ℝ => Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (x : ℂ)))
    (a := (1 : ℝ)) (b := (2 : ℝ)) (c := T)
  rw [show T * 1 = T from by ring, show T * 2 = 2 * T from by ring] at h
  rw [← h]
  rw [show (T : ℝ) • (∫ u in (1 : ℝ)..2,
        Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * ((T * u : ℝ) : ℂ)))
      = (T : ℂ) * (∫ u in (1 : ℝ)..2,
        Complex.exp (Complex.I * (((T * θ : ℝ)) : ℂ) * (u : ℂ))) from ?_]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  congr 1
  push_cast
  ring

/-- The `(1/T)`-normalised kernel is the fixed-window kernel at frequency `Tθ`. -/
theorem kernel_normalised {θ T : ℝ} (hT : 0 < T) :
    (1 / T) * ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖
      = ‖∫ u in (1 : ℝ)..2, Complex.exp (Complex.I * (((T * θ : ℝ)) : ℂ) * (u : ℂ))‖ := by
  rw [integral_kernel_rescale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  field_simp

/-! ## 12. The same bound at the level of index pairs `(p,q)` — the shape `Lemma7Hyp` counts -/

/-- **`(1/T)|IC|` as a weighted pair-pair sum.**  Combines `abs_IC_le_nuPair` with
`nuPairSum_eq_pairSum`: the sum is now over `p ∈ pairBox α (cutN T)`, `q ∈ pairBox α (cutX T)`,
with weight `ampW_N p · (ampW_X q − ampW_N q)` and the frequency `log ν_q − log ν_p`.  This is
exactly what §5.1 (`Kh = 1_{|T·| ≤ s}`) and §5.2 (`Kh = |T·|^{-3}1_{|T·| > s}`) count. -/
theorem abs_IC_le_pairSum {α : ℝ} (hα : 0 < α) {T : ℝ} (hT : 0 < T) (hN : 0 < cutN T)
    (hNX : cutN T ≤ cutX T) {Kh : ℝ → ℝ}
    (hKh : ∀ θ : ℝ, (1 / T) * ‖∫ t in T..(2 * T),
      Complex.exp (Complex.I * ((θ : ℝ) : ℂ) * (t : ℂ))‖ ≤ Kh θ) :
    |(1 / T) * IC α T| ≤ ∑ p ∈ pairBox α (cutN T), ∑ q ∈ pairBox α (cutX T),
      ampW α (cutN T) p * (ampW α (cutX T) q - ampW α (cutN T) q)
        * Kh (Real.log (nu α q) - Real.log (nu α p)) :=
  (abs_IC_le_nuPair hα hT hN hNX hKh).trans
    (le_of_eq (nuPairSum_eq_pairSum (fun ν ν' => Kh (Real.log ν' - Real.log ν))))

/-! ## 13. The multiplicity is the *unrestricted* fibre count on the support -/

/-- Below both cut-offs the box does not matter: every index with `ν_p = ν < 2X` is in
`pairBox α X` (`mem_pairBox_of_nu_lt`), so `multν` is `r(ν) = #{p ∈ ℕ² : ν_p = ν}`. -/
lemma multν_eq_of_lt_pairBox {α X₁ X₂ ν : ℝ} (hα : 0 < α)
    (h1 : ν < 2 * X₁) (h2 : ν < 2 * X₂) :
    multν α (pairBox α X₁) ν = multν α (pairBox α X₂) ν := by
  unfold multν
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, hν⟩
    exact ⟨mem_pairBox_of_nu_lt hα (hν ▸ h2), hν⟩
  · rintro ⟨-, hν⟩
    exact ⟨mem_pairBox_of_nu_lt hα (hν ▸ h1), hν⟩
