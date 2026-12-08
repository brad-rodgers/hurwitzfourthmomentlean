import Mathlib

open scoped BigOperators

set_option maxHeartbeats 1000000

/-
Toolkit for the Hurwitz Proposition 1 assembly.

Standalone `import Mathlib` file: no `sorry`, no `axiom`.  Pure real-number lemmas about
the shell parameters

  `R = 2^kR`, `A = 2^kA`, `B = 2^kB`, `C = 2^kC`, `D = 2^kD`,
  `S = R*A*B*C*D`, `M = max B C`, `T = sqrt (R*A*M)`, `L = 4*R*M`.

Independent of `shellG`/`hurwitzSum`, so it drops into any copy of the base file.
-/

namespace HurwitzToolkit

open Real

/-! ## Small rpow / power helpers -/

/-- `2^k` as a real is `2` raised to the real exponent `k`. -/
theorem natCast_pow_two (k : ℕ) : ((2 : ℕ) ^ k : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
  push_cast
  rw [Real.rpow_natCast]

/-- `T ^ (2 : ℝ) = T ^ 2`. -/
theorem rpow_two_eq_sq (T : ℝ) : T ^ (2 : ℝ) = T ^ 2 := by
  rw [Real.rpow_two, pow_two]

/-- `(x^2)^r = x^(2r)` for `x ≥ 0`. -/
theorem sq_rpow {x r : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  rfl

/-- `T^(-(2/mu)) = (T^2)^(-(1/mu))`. -/
theorem rpow_two_mul_neg_one_div {T mu : ℝ} (hT : 0 ≤ T) :
    T ^ (-(2 / mu)) = (T ^ 2) ^ (-(1 / mu)) := by
  rw [show -(2 / mu) = 2 * (-(1 / mu)) by ring, Real.rpow_mul hT, rpow_two_eq_sq]

/-- `u^(-1/mu) ≤ v^(-1/(2mu))` when `0 < u`, `0 < v` and `v ≤ u^2`. -/
theorem neg_rpow_le_of_le_sq {mu u v : ℝ} (hmu : 0 < mu) (hu : 0 < u) (hv : 0 < v)
    (h : v ≤ u ^ 2) : u ^ (-(1 / mu)) ≤ v ^ (-(1 / (2 * mu))) := by
  have hs : (0:ℝ) < 1 / (2 * mu) := by positivity
  have h1 : v ^ (1 / (2 * mu)) ≤ u ^ (1 / mu) := by
    calc v ^ (1 / (2 * mu)) ≤ (u ^ 2) ^ (1 / (2 * mu)) :=
          Real.rpow_le_rpow hv.le h hs.le
      _ = u ^ (2 * (1 / (2 * mu))) := sq_rpow hu.le
      _ = u ^ (1 / mu) := by
          congr 1
          field_simp
  rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le]
  exact inv_anti₀ (by positivity) h1

/-! ## Bound (d): `S * T^(-2/mu) ≤ 2 * N^(1 - 1/(2mu))` -/

theorem core_S_mul_rpow {mu R A B C D S T N : ℝ}
    (hmu : 2 ≤ mu)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hAD : D ≤ A) (hT : 0 < T)
    (hS : S = R * A * B * C * D) (hT2 : T ^ 2 = R * A * max B C)
    (hN : 1 ≤ N) (hguard : R * S < 2 * N) :
    S * T ^ (-(2 / mu)) ≤ 2 * N ^ (1 - 1 / (2 * mu)) := by
  have hmu0 : (0:ℝ) < mu := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hC0 : (0 : ℝ) < C := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hSpos : 0 < S := by rw [hS]; positivity
  have hM0 : (0 : ℝ) < max B C := lt_of_lt_of_le hB0 (le_max_left _ _)
  have hAM : A * B * C * D ≤ (A * max B C) ^ 2 := by
    have hBC : B * C ≤ (max B C) ^ 2 := by
      nlinarith [hB0, hC0, hM0, le_max_left B C, le_max_right B C]
    have h1 : A * A * (B * C) ≤ A * A * ((max B C) ^ 2) :=
      mul_le_mul_of_nonneg_left hBC (by positivity)
    have h2 : A * B * C * D ≤ A * B * C * A :=
      mul_le_mul_of_nonneg_left hAD (by positivity)
    nlinarith [h1, h2]
  have hcmp : R * S ≤ (T ^ 2) ^ 2 := by
    have h1 : R * R * (A * B * C * D) ≤ R * R * (A * max B C) ^ 2 :=
      mul_le_mul_of_nonneg_left hAM (by positivity)
    rw [hT2, hS]
    nlinarith [h1]
  have hstep : T ^ (-(2 / mu)) ≤ (R * S) ^ (-(1 / (2 * mu))) := by
    have hT2pos : (0:ℝ) < T ^ 2 := by positivity
    have hRSpos : (0:ℝ) < R * S := by positivity
    have hcore : (T ^ 2) ^ (-(1 / mu)) ≤ (R * S) ^ (-(1 / (2 * mu))) :=
      neg_rpow_le_of_le_sq hmu0 hT2pos hRSpos hcmp
    rw [rpow_two_mul_neg_one_div hT.le]
    exact hcore
  have hcomb : S * S ^ (-(1 / (2 * mu))) = S ^ (1 - 1 / (2 * mu)) := by
    nth_rewrite 1 [← Real.rpow_one S]
    rw [← Real.rpow_add hSpos]
    first | rfl | (congr 1; ring)
  have hRle : R ^ (-(1 / (2 * mu))) ≤ 1 := by
    rw [Real.rpow_neg hR0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hR (by positivity))
  have he1 : (0:ℝ) ≤ 1 - 1 / (2 * mu) := by
    have h : 1 / (2 * mu) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have he2 : (1:ℝ) - 1 / (2 * mu) ≤ 1 := by
    have h : (0:ℝ) ≤ 1 / (2 * mu) := by positivity
    linarith
  have hS2N : S ≤ 2 * N := by
    have h1 : S ≤ R * S := by nlinarith [hSpos, hR]
    linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hsplit : (R * S) ^ (-(1 / (2 * mu)))
      = R ^ (-(1 / (2 * mu))) * S ^ (-(1 / (2 * mu))) :=
    Real.mul_rpow hR0.le hSpos.le
  have key : S * T ^ (-(2 / mu)) ≤ S ^ (1 - 1 / (2 * mu)) := by
    calc S * T ^ (-(2 / mu))
        ≤ S * (R * S) ^ (-(1 / (2 * mu))) := mul_le_mul_of_nonneg_left hstep hSpos.le
      _ = S * (R ^ (-(1 / (2 * mu))) * S ^ (-(1 / (2 * mu)))) := by rw [hsplit]
      _ = (S * S ^ (-(1 / (2 * mu)))) * R ^ (-(1 / (2 * mu))) := by ring
      _ = S ^ (1 - 1 / (2 * mu)) * R ^ (-(1 / (2 * mu))) := by rw [hcomb]
      _ ≤ S ^ (1 - 1 / (2 * mu)) * 1 :=
          mul_le_mul_of_nonneg_left hRle (Real.rpow_nonneg hSpos.le _)
      _ = S ^ (1 - 1 / (2 * mu)) := by ring
  refine key.trans ?_
  calc S ^ (1 - 1 / (2 * mu)) ≤ (2 * N) ^ (1 - 1 / (2 * mu)) :=
        Real.rpow_le_rpow hSpos.le hS2N he1
    _ = (2:ℝ) ^ (1 - 1 / (2 * mu)) * N ^ (1 - 1 / (2 * mu)) :=
        Real.mul_rpow (by norm_num) hNpos.le
    _ ≤ 2 * N ^ (1 - 1 / (2 * mu)) := by
        have h2e : (2:ℝ) ^ (1 - 1 / (2 * mu)) ≤ 2 := by
          have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) he2
          rwa [Real.rpow_one] at h
        exact mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg hNpos.le _)

/-! ## Bound (e): `S / A ≤ 8^(1/4) * N^(1 - 1/(2mu))` -/

theorem core_S_div_A {mu R A B C D S N : ℝ}
    (hmu : 2 ≤ mu)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hAB : B ≤ A) (hAC : C ≤ A) (hAD : D ≤ A)
    (hS : S = R * A * B * C * D)
    (hN : 1 ≤ N) (hguard : R * S < 2 * N) :
    S / A ≤ (8:ℝ) ^ ((1:ℝ) / 4) * N ^ (1 - 1 / (2 * mu)) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hC0 : (0 : ℝ) < C := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hSpos : 0 < S := by rw [hS]; positivity
  have hNpos : (0:ℝ) < N := by linarith
  set P : ℝ := S / A with hPdef
  have hPpos : 0 < P := by rw [hPdef]; positivity
  have hPval : P = R * B * C * D := by
    rw [hPdef, hS]; field_simp
  have hPle : P ≤ R * A ^ 3 := by
    rw [hPval]
    have h1 : B * C ≤ A * A := mul_le_mul hAB hAC hC0.le hA0.le
    have h2 : B * C * D ≤ A * A * A := mul_le_mul h1 hAD hD0.le (by positivity)
    have h3 : R * (B * C * D) ≤ R * (A * A * A) :=
      mul_le_mul_of_nonneg_left h2 hR0.le
    calc R * B * C * D = R * (B * C * D) := by ring
      _ ≤ R * (A * A * A) := h3
      _ = R * A ^ 3 := by ring
  have hAP : A * P = S := by rw [hPdef]; field_simp
  have hAlt : A < 2 * N / (R * P) := by
    rw [lt_div_iff₀ (by positivity)]
    have h : A * (R * P) = R * S := by rw [← hAP]; ring
    rw [h]
    exact hguard
  have hA3 : A ^ 3 < (2 * N / (R * P)) ^ 3 :=
    pow_lt_pow_left₀ hAlt hA0.le (by norm_num)
  have hPval1 : 1 ≤ P := by
    rw [hPval]
    have h1 : (1:ℝ) * 1 ≤ R * B := mul_le_mul hR hB (by norm_num) (by linarith)
    have h2 : (1:ℝ) * 1 ≤ C * D := mul_le_mul hC hD (by norm_num) (by linarith)
    have h3 : (1:ℝ) ≤ R * B := by simpa using h1
    have h4 : (1:ℝ) ≤ C * D := by simpa using h2
    have h5 : (1:ℝ) * 1 ≤ (R * B) * (C * D) := mul_le_mul h3 h4 (by norm_num) (by linarith)
    nlinarith [h5]
  have hP4lt : P ^ 4 < 8 * N ^ 3 / R ^ 2 := by
    have h2 : P < R * (2 * N / (R * P)) ^ 3 :=
      lt_of_le_of_lt hPle (mul_lt_mul_of_pos_left hA3 hR0)
    have h3 : R * (2 * N / (R * P)) ^ 3 = 8 * N ^ 3 / (R ^ 2 * P ^ 3) := by
      field_simp
      ring
    rw [h3] at h2
    have h5 : P * (R ^ 2 * P ^ 3) < 8 * N ^ 3 := by
      rwa [lt_div_iff₀ (by positivity)] at h2
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [h5]
  have hP4 : P ^ 4 ≤ 8 * N ^ 3 := by
    refine le_of_lt (lt_of_lt_of_le hP4lt ?_)
    exact div_le_self (by positivity) (one_le_pow₀ hR)
  have hroot : P = (P ^ 4) ^ ((1:ℝ) / 4) := by
    rw [← Real.rpow_natCast P 4, ← Real.rpow_mul hPpos.le]
    norm_num
  have key : P ≤ (8:ℝ) ^ ((1:ℝ) / 4) * N ^ (1 - 1 / (2 * mu)) := by
   rw [hroot]
   calc (P ^ 4) ^ ((1:ℝ) / 4) ≤ (8 * N ^ 3) ^ ((1:ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hP4 (by norm_num)
      _ = (8:ℝ) ^ ((1:ℝ) / 4) * (N ^ 3) ^ ((1:ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (8:ℝ) ^ ((1:ℝ) / 4) * N ^ ((3:ℝ) / 4) := by
          rw [← Real.rpow_natCast N 3, ← Real.rpow_mul hNpos.le]
          norm_num
      _ ≤ (8:ℝ) ^ ((1:ℝ) / 4) * N ^ (1 - 1 / (2 * mu)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN
          have h : 1 / (2 * mu) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) (by linarith)
          linarith
  exact key

/-! ## The window combination -/

theorem combined_window {S T q : ℝ} (hT : 0 < T) :
    S / q + S / T ^ 2 * q = S * (1 / q + q / T ^ 2) := by
  field_simp

/-! ## `L = 4*R*max B C ≤ 8*N` -/

theorem L_le_eight_N {R A B C D S N : ℝ}
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hAB : B ≤ A) (hAC : C ≤ A)
    (hS : S = R * A * B * C * D)
    (hguard : R * S < 2 * N) :
    4 * R * max B C ≤ 8 * N := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hSpos : 0 < S := by rw [hS]; positivity
  have hBC : (1:ℝ) ≤ B * C := by
    have h := mul_le_mul hB hC (by norm_num : (0:ℝ) ≤ 1) (by linarith : (0:ℝ) ≤ B)
    simpa using h
  have hBCD : (1:ℝ) ≤ B * C * D := by
    have h := mul_le_mul hBC hD (by norm_num : (0:ℝ) ≤ 1) (by linarith : (0:ℝ) ≤ B * C)
    simpa using h
  have hRA : R * A ≤ S := by
    have h1 : R * A * 1 ≤ R * A * (B * C * D) :=
      mul_le_mul_of_nonneg_left hBCD (by positivity)
    rw [mul_one] at h1
    calc R * A ≤ R * A * (B * C * D) := h1
      _ = R * A * B * C * D := by ring
      _ = S := by rw [hS]
  have hMA : max B C ≤ A := max_le hAB hAC
  have h1 : 4 * R * max B C ≤ 4 * (R * A) := by nlinarith [hR0, hMA]
  have h2 : S ≤ R * S := by nlinarith [hSpos, hR]
  linarith

/-! ## Absorbing `L^ετ * log (2 q L)` into `N^(ε/2)` -/

theorem absorb_rpow_log {ε ετ B₀ : ℝ} (hε : 0 < ε) (hετ : 0 ≤ ετ) (hετ4 : ετ ≤ ε / 4)
    (hB₀ : 1 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ L q : ℝ, 1 ≤ L → L ≤ 8 * N →
      1 ≤ q → q ≤ B₀ * N → L ^ ετ * Real.log (2 * q * L) ≤ C * (N : ℝ) ^ (ε / 2) := by
  set k : ℝ := max 0 (Real.log (16 * B₀)) + 8 / ε with hk
  have hkpos : 0 < k := by
    have h1 : (0:ℝ) < 8 / ε := by positivity
    have h2 : (0:ℝ) ≤ max 0 (Real.log (16 * B₀)) := le_max_left _ _
    rw [hk]; linarith
  refine ⟨(8 : ℝ) ^ ετ * k, by positivity, ?_⟩
  intro N hN L q hL hL8 hq hqB
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hε4 : (0:ℝ) < ε / 4 := by linarith
  have hNr4 : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 4) := Real.one_le_rpow hNr hε4.le
  have h2qL : 2 * q * L ≤ 16 * B₀ * (N : ℝ) ^ 2 := by
    have h1 : q * L ≤ (B₀ * N) * (8 * N) :=
      mul_le_mul hqB hL8 hLpos.le (by positivity)
    nlinarith [h1, hNpos]
  have h2qLpos : (0 : ℝ) < 2 * q * L := by positivity
  have hlog : Real.log (2 * q * L) ≤ k * (N : ℝ) ^ (ε / 4) := by
    have h1 : Real.log (2 * q * L) ≤ Real.log (16 * B₀ * (N:ℝ) ^ 2) :=
      Real.log_le_log h2qLpos h2qL
    have h2 : Real.log (16 * B₀ * (N:ℝ) ^ 2) = Real.log (16 * B₀) + 2 * Real.log N := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    have h3 : Real.log N ≤ (N : ℝ) ^ (ε / 4) / (ε / 4) := Real.log_le_rpow_div hNpos.le hε4
    have h4 : Real.log (16 * B₀) ≤ max 0 (Real.log (16 * B₀)) := le_max_right _ _
    have h5 : max 0 (Real.log (16 * B₀)) ≤ max 0 (Real.log (16 * B₀)) * (N:ℝ) ^ (ε/4) := by
      have h6 : (0:ℝ) ≤ max 0 (Real.log (16 * B₀)) := le_max_left _ _
      nlinarith
    have h7 : 2 * ((N : ℝ) ^ (ε / 4) / (ε / 4)) = (8 / ε) * (N:ℝ) ^ (ε/4) := by
      field_simp
      ring
    have h3b : 2 * Real.log N ≤ (8 / ε) * (N:ℝ) ^ (ε/4) := by
      rw [← h7]; linarith
    rw [h2] at h1
    rw [hk]
    linarith [h1, h3b, h4, h5]
  have hLετ : L ^ ετ ≤ (8 : ℝ) ^ ετ * (N:ℝ) ^ (ε / 4) := by
    have h1 : L ^ ετ ≤ (8 * (N:ℝ)) ^ ετ := Real.rpow_le_rpow hLpos.le hL8 hετ
    have h2 : (8 * (N:ℝ)) ^ ετ = 8 ^ ετ * (N:ℝ) ^ ετ :=
      Real.mul_rpow (by norm_num) hNpos.le
    have h3 : (N:ℝ) ^ ετ ≤ (N:ℝ) ^ (ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hNr hετ4
    have h4 : (0:ℝ) ≤ 8 ^ ετ := by positivity
    have h5 : (0:ℝ) ≤ (N:ℝ) ^ ετ := by positivity
    calc L ^ ετ ≤ 8 ^ ετ * (N:ℝ) ^ ετ := by rw [← h2]; exact h1
      _ ≤ 8 ^ ετ * (N:ℝ) ^ (ε / 4) := by nlinarith
  have hlog0 : 0 ≤ Real.log (2 * q * L) := by
    apply Real.log_nonneg
    nlinarith
  have hNN : (N:ℝ) ^ (ε / 4) * (N:ℝ) ^ (ε / 4) = (N:ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  calc L ^ ετ * Real.log (2 * q * L)
      ≤ (8 ^ ετ * (N:ℝ) ^ (ε / 4)) * (k * (N:ℝ) ^ (ε / 4)) :=
        mul_le_mul hLετ hlog hlog0 (by positivity)
    _ = (8 ^ ετ * k) * ((N:ℝ) ^ (ε / 4) * (N:ℝ) ^ (ε / 4)) := by ring
    _ = (8 ^ ετ * k) * (N:ℝ) ^ (ε / 2) := by rw [hNN]

/-! ## The combined per-shell arithmetic

This is the whole numerical content of `Prop1.per_shell_bound`: given the shell parameters,
the two guards from `shell_guard`, the window inequality `window_main`/`window_degen` for a
`q` with `1 ≤ q`, and `q ≪ N`, it produces the final per-shell exponent
`1 - 1/(2mu) + ε/2` for the quantity
`L^ετ * log (2qL) * (S/q + S/A + (S/T^2) q)` that `shell_le_tau_sum` + `ell_sum_bound` leave. -/

theorem per_shell_arith {mu ε ετ B₀ Cwin R A B C D S T q : ℝ} (N : ℕ)
    (hmu : 2 ≤ mu) (hε : 0 < ε) (hετ : 0 ≤ ετ) (hετ4 : ετ ≤ ε / 4)
    (hB₀ : 1 ≤ B₀) (hCwin : 0 ≤ Cwin)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hAB : B ≤ A) (hAC : C ≤ A) (hAD : D ≤ A)
    (hT : 0 < T) (hT2 : T ^ 2 = R * A * max B C)
    (hS : S = R * A * B * C * D)
    (hN : 1 ≤ N) (hguard : R * S < 2 * (N : ℝ))
    (hq1 : 1 ≤ q) (hqB : q ≤ B₀ * (N : ℝ))
    (hwin : 1 / q + q / T ^ 2 ≤ Cwin * T ^ (-(2 / mu))) :
    ∃ Cg : ℝ, 0 < Cg ∧
      (4 * R * max B C) ^ ετ * Real.log (2 * q * (4 * R * max B C)) *
        (S / q + S / A + S / T ^ 2 * q) ≤ Cg * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε / 2) := by
  have hmu0 : (0:ℝ) < mu := by linarith
  have hR0 : (0:ℝ) < R := by linarith
  have hA0 : (0:ℝ) < A := by linarith
  have hB0 : (0:ℝ) < B := by linarith
  have hC0 : (0:ℝ) < C := by linarith
  have hD0 : (0:ℝ) < D := by linarith
  have hNr : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hSpos : 0 < S := by rw [hS]; positivity
  have hT2pos : (0:ℝ) < T ^ 2 := by rw [hT2]; positivity
  have hqpos : (0:ℝ) < q := by linarith
  have he1 : (0:ℝ) ≤ 1 - 1 / (2 * mu) := by
    have h : 1 / (2 * mu) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hNe : (0:ℝ) ≤ (N:ℝ) ^ (1 - 1 / (2 * mu)) := Real.rpow_nonneg hNpos.le _
  have hL1 : (1:ℝ) ≤ 4 * R * max B C := by
    have hM1 : (1:ℝ) ≤ max B C := le_max_of_le_left hB
    nlinarith [hR, hM1]
  have hL8 : 4 * R * max B C ≤ 8 * (N:ℝ) :=
    L_le_eight_N hR hA hB hC hD hAB hAC hS hguard
  have hST := core_S_mul_rpow hmu hR hA hB hC hD hAD hT hS hT2 hNr hguard
  have hSA := core_S_div_A hmu hR hA hB hC hD hAB hAC hAD hS hNr hguard
  have hWin : S / q + S / T ^ 2 * q ≤ Cwin * (2 * (N:ℝ) ^ (1 - 1 / (2 * mu))) := by
    rw [combined_window hT]
    have h1 : S * (1 / q + q / T ^ 2) ≤ S * (Cwin * T ^ (-(2 / mu))) :=
      mul_le_mul_of_nonneg_left hwin hSpos.le
    have h2 : S * (Cwin * T ^ (-(2 / mu))) = Cwin * (S * T ^ (-(2 / mu))) := by ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hST hCwin)
  have hC8 : (0:ℝ) ≤ (8:ℝ) ^ ((1:ℝ) / 4) := by positivity
  have hsum : S / q + S / A + S / T ^ 2 * q ≤
      (2 * Cwin + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by
    have h4 : Cwin * (2 * (N:ℝ) ^ (1 - 1 / (2 * mu)))
          + (8:ℝ) ^ ((1:ℝ) / 4) * (N:ℝ) ^ (1 - 1 / (2 * mu))
        = (2 * Cwin + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by ring
    nlinarith [hWin, hSA, hNe, hC8, h4]
  have hsum0 : (0:ℝ) ≤ S / q + S / A + S / T ^ 2 * q := by positivity
  obtain ⟨Cabs, hCabs, habs⟩ := absorb_rpow_log hε hετ hετ4 hB₀
  have hlog := habs N hN (4 * R * max B C) q hL1 hL8 hq1 hqB
  refine ⟨Cabs * (2 * Cwin + (8:ℝ) ^ ((1:ℝ) / 4)), by positivity, ?_⟩
  have step : (4 * R * max B C) ^ ετ * Real.log (2 * q * (4 * R * max B C)) *
        (S / q + S / A + S / T ^ 2 * q)
      ≤ (Cabs * (N:ℝ) ^ (ε / 2)) *
          ((2 * Cwin + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu))) :=
    mul_le_mul hlog hsum hsum0 (by positivity)
  refine le_trans step ?_
  have hrr : (N:ℝ) ^ (ε / 2) * (N:ℝ) ^ (1 - 1 / (2 * mu))
      = (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  calc (Cabs * (N:ℝ) ^ (ε / 2)) *
        ((2 * Cwin + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu)))
      = (Cabs * (2 * Cwin + (8:ℝ) ^ ((1:ℝ) / 4))) *
          ((N:ℝ) ^ (ε / 2) * (N:ℝ) ^ (1 - 1 / (2 * mu))) := by ring
    _ = (Cabs * (2 * Cwin + (8:ℝ) ^ ((1:ℝ) / 4))) *
          (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2) := by rw [hrr]
  exact le_refl _

/-! ## The final absorption step of `of_per_shell` -/

/-- `K^5 = (log2 (2N) + 2)^5` absorbs into `N^(ε/2)`: if the per-shell bound is
`Cg * N^(1 - 1/(2mu) + ε/2)` then `K^5` copies of it are `C * N^(1 - 1/(2mu) + ε)`.
`hlog` is exactly `_root_.Hurwitz.Hurwitz.Hurwitz.Hurwitz.log2_pow_le_rpow (ε/2) h`. -/
theorem absorb_K5 {mu ε Cg : ℝ} (hmu : 2 ≤ mu) (hCg : 0 < Cg) (hε : 0 < ε)
    (hlog : ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      ((Nat.log2 (2 * N) : ℝ) + 2) ^ 5 ≤ C * (N : ℝ) ^ (ε / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ((Nat.log2 (2 * N) : ℝ) + 2) ^ 5 * (Cg * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε / 2))
        ≤ C * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε) := by
  obtain ⟨C₁, N₀, hC₁, hb⟩ := hlog
  refine ⟨C₁ * Cg, by positivity, max ⌈N₀⌉₊ 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ (N : ℝ) := by
    have h1 : N₀ ≤ ((⌈N₀⌉₊ : ℕ) : ℝ) := Nat.le_ceil N₀
    have h2 : ((⌈N₀⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hN
    linarith
  have hpos : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h1 := hb N hN0
  have hNexp : (N:ℝ) ^ (ε / 2) * (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2)
      = (N:ℝ) ^ (1 - 1 / (2 * mu) + ε) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  calc ((Nat.log2 (2 * N) : ℝ) + 2) ^ 5 * (Cg * (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2))
      ≤ (C₁ * (N:ℝ) ^ (ε / 2)) * (Cg * (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2)) := by
        apply mul_le_mul_of_nonneg_right h1
        positivity
    _ = (C₁ * Cg) * ((N:ℝ) ^ (ε / 2) * (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2)) := by ring
    _ = (C₁ * Cg) * (N:ℝ) ^ (1 - 1 / (2 * mu) + ε) := by rw [hNexp]

end HurwitzToolkit


namespace Hurwitz

/-- The additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- `α` has irrationality exponent at most `μ`: `|α - p/q| ≥ c q^{-μ}` for all `p ∈ ℤ`, `q ≥ 1`. -/
def IrrExp (α : ℝ) (μ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
    c * (q : ℝ) ^ (-μ) ≤ |α - (p : ℝ) / (q : ℝ)|

/-- The dyadic box `[1,2N]⁴` of quadruples, as a finset of 4-tuples. -/
noncomputable def prod4 (s : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((s ×ˢ s) ×ˢ (s ×ˢ s)).image
    (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1, x.1.2, x.2.1, x.2.2))

/-- The Hurwitz sum of Proposition 1:
`F(N,α) = ∑_{m₁m₂ = n₁n₂ ∼ N, m₁+m₂ ≠ n₁+n₂} e(α(m₁+m₂-n₁-n₂))`,
where `∼ N` is the dyadic range `N ≤ m₁m₂ < 2N`. -/
noncomputable def hurwitzSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m1 ∈ Finset.Icc 1 (2 * N), ∑ m2 ∈ Finset.Icc 1 (2 * N),
    ∑ n1 ∈ Finset.Icc 1 (2 * N), ∑ n2 ∈ Finset.Icc 1 (2 * N),
      if m1 * m2 = n1 * n2 ∧ N ≤ m1 * m2 ∧ m1 * m2 < 2 * N ∧ m1 + m2 ≠ n1 + n2 then
        e (α * ((m1 : ℝ) + (m2 : ℝ) - (n1 : ℝ) - (n2 : ℝ)))
      else 0



/-- The parametrized sum of Lemma 5: over `(a,b,c,d)` with `(b,c) = 1`, `N ≤ abcd < 2N`,
`a ≠ d`, `b ≠ c`. -/
noncomputable def paramSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ prod4 (Finset.Icc 1 (2 * N)),
    if Nat.Coprime x.2.1 x.2.2.1 ∧ N ≤ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 ∧
        x.1 * x.2.1 * x.2.2.1 * x.2.2.2 < 2 * N ∧ x.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.1 then
      e (α * ((x.1 : ℝ) - (x.2.2.2 : ℝ)) * ((x.2.1 : ℝ) - (x.2.2.1 : ℝ)))
    else 0

/-- The Möbius-twisted sum: `∑_{r} μ(r) ∑_{a,b,c,d : N ≤ r²abcd < 2N, a ≠ d, b ≠ c}
e(α r (a-d)(b-c))`, with `r ≤ √(2N)`. -/
noncomputable def muSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (Nat.sqrt (2 * N)),
    (ArithmeticFunction.moebius r : ℝ) •
      ∑ x ∈ prod4 (Finset.Icc 1 (2 * N)),
        if N ≤ r ^ 2 * x.1 * x.2.1 * x.2.2.1 * x.2.2.2 ∧
            r ^ 2 * x.1 * x.2.1 * x.2.2.1 * x.2.2.2 < 2 * N ∧
            x.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.1 then
          e (α * (r : ℝ) * ((x.1 : ℝ) - (x.2.2.2 : ℝ)) * ((x.2.1 : ℝ) - (x.2.2.1 : ℝ)))
        else 0

/-- The dyadic shell sum `G`: all five variables in their dyadic shells, with the product
condition `N ≤ r²abcd < 2N` and `a ≠ d`, `b ≠ c` retained. -/
noncomputable def shellSum (N : ℕ) (α : ℝ) (kR kA kB kC kD : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1),
  ∑ a ∈ Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1),
  ∑ b ∈ Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1),
  ∑ c ∈ Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1),
  ∑ d ∈ Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1),
    if N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c then
      (ArithmeticFunction.moebius r : ℝ) *
        e (α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)))
    else 0




/-- **Lemma 5 (factorization), existence.** Any quadruple of positive integers with
`m₁m₂ = n₁n₂` is of the form `m₁ = ab, n₁ = ac, m₂ = cd, n₂ = bd` with `(b,c) = 1`. -/
theorem lemma5_exists {m1 m2 n1 n2 : ℕ} (h1 : 0 < m1) (h2 : 0 < m2)
    (h : m1 * m2 = n1 * n2) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      m1 = a * b ∧ n1 = a * c ∧ m2 = c * d ∧ n2 = b * d ∧ Nat.Coprime b c := by
  have hprod : 0 < m1 * m2 := Nat.mul_pos h1 h2
  have hn1 : 0 < n1 := by
    rcases Nat.eq_zero_or_pos n1 with h0 | hpos
    · rw [h0, Nat.zero_mul] at h
      rw [h] at hprod
      exact absurd hprod (lt_irrefl 0)
    · exact hpos
  have hn2 : 0 < n2 := by
    rcases Nat.eq_zero_or_pos n2 with h0 | hpos
    · rw [h0, Nat.mul_zero] at h
      rw [h] at hprod
      exact absurd hprod (lt_irrefl 0)
    · exact hpos
  set g := Nat.gcd m1 n1 with hg
  set b := m1 / g with hb
  set c := n1 / g with hc
  have hgpos : 0 < g := by
    have : 0 < Nat.gcd m1 n1 := Nat.gcd_pos_of_pos_left n1 h1
    simpa [hg] using this
  have hgb : g * b = m1 := by
    have : Nat.gcd m1 n1 * (m1 / Nat.gcd m1 n1) = m1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left m1 n1)
    simpa [hg, hb] using this
  have hgc : g * c = n1 := by
    have : Nat.gcd m1 n1 * (n1 / Nat.gcd m1 n1) = n1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right m1 n1)
    simpa [hg, hc] using this
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · rw [h0, Nat.mul_zero] at hgb; omega
    · exact hpos
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0, Nat.mul_zero] at hgc; omega
    · exact hpos
  have hcop : Nat.Coprime b c := by
    have h2' : 0 < Nat.gcd m1 n1 := by simpa [hg] using hgpos
    have : Nat.Coprime (m1 / Nat.gcd m1 n1) (n1 / Nat.gcd m1 n1) :=
      Nat.coprime_div_gcd_div_gcd h2'
    simpa [hb, hc] using this
  have hbc : b * m2 = c * n2 := by
    have h' : g * (b * m2) = g * (c * n2) := by
      calc g * (b * m2) = (g * b) * m2 := by rw [Nat.mul_assoc]
        _ = m1 * m2 := by rw [hgb]
        _ = n1 * n2 := h
        _ = (g * c) * n2 := by rw [hgc]
        _ = g * (c * n2) := by rw [Nat.mul_assoc]
    exact Nat.mul_left_cancel hgpos h'
  have hbdvd : b ∣ n2 := hcop.dvd_of_dvd_mul_left ⟨m2, hbc.symm⟩
  set d := n2 / b with hd
  have hbd : b * d = n2 := by
    have : b * (n2 / b) = n2 := Nat.mul_div_cancel' hbdvd
    simpa [hd] using this
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0, Nat.mul_zero] at hbd; omega
    · exact hpos
  have hm2 : m2 = c * d := by
    refine Nat.mul_left_cancel hbpos ?_
    calc b * m2 = c * n2 := hbc
      _ = c * (b * d) := by rw [hbd]
      _ = b * (c * d) := by rw [Nat.mul_left_comm c b d]
  exact ⟨g, b, c, d, hgpos, hbpos, hcpos, hdpos, hgb.symm, hgc.symm, hm2, hbd.symm, hcop⟩

/-- **Lemma 5**, the additive identity: `m₁ + m₂ - n₁ - n₂ = (a-d)(b-c)`. -/
theorem lemma5_identity (a b c d : ℕ) :
    ((a * b : ℕ) : ℤ) + ((c * d : ℕ) : ℤ) - ((a * c : ℕ) : ℤ) - ((b * d : ℕ) : ℤ)
      = ((a : ℤ) - (d : ℤ)) * ((b : ℤ) - (c : ℤ)) := by
  push_cast
  ring

/-- **Lemma 5**, the nonvanishing criterion: `m₁ + m₂ ≠ n₁ + n₂ ↔ a ≠ d ∧ b ≠ c`. -/
theorem lemma5_ne_iff (a b c d : ℕ) :
    ((a * b : ℕ) : ℤ) + ((c * d : ℕ) : ℤ) ≠ ((a * c : ℕ) : ℤ) + ((b * d : ℕ) : ℤ) ↔
      (a ≠ d ∧ b ≠ c) := by
  have hsub : ((a * b : ℕ) : ℤ) + ((c * d : ℕ) : ℤ) - (((a * c : ℕ) : ℤ) + ((b * d : ℕ) : ℤ))
      = ((a : ℤ) - (d : ℤ)) * ((b : ℤ) - (c : ℤ)) := by
    rw [← lemma5_identity]; ring
  constructor
  · intro h
    rw [← sub_ne_zero] at h
    rw [hsub, mul_ne_zero_iff] at h
    exact ⟨fun hh => h.1 (by rw [hh]; ring), fun hh => h.2 (by rw [hh]; ring)⟩
  · rintro ⟨h1, h2⟩ h
    have h0 : ((a : ℤ) - (d : ℤ)) * ((b : ℤ) - (c : ℤ)) = 0 := by
      rw [← hsub, sub_eq_zero]; exact h
    rcases mul_eq_zero.mp h0 with hh | hh
    · exact h1 (by exact_mod_cast (sub_eq_zero.mp hh))
    · exact h2 (by exact_mod_cast (sub_eq_zero.mp hh))

end Hurwitz

namespace Hurwitz

/-- **Lemma 5**, uniqueness of the parametrization. -/
theorem lemma5_unique {a b c d a' b' c' d' : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime b c) (hcop' : Nat.Coprime b' c')
    (e1 : a * b = a' * b') (e2 : a * c = a' * c') (e4 : b * d = b' * d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hgcd : a = a' := by
    have h1 : Nat.gcd (a * b) (a * c) = a := by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
    have h2 : Nat.gcd (a' * b') (a' * c') = a' := by
      rw [Nat.gcd_mul_left, hcop'.gcd_eq_one, Nat.mul_one]
    rw [← h1, ← h2, e1, e2]
  have hb' : b = b' := by
    have h0 : 0 < a' := hgcd ▸ ha
    rw [hgcd] at e1
    exact Nat.mul_left_cancel h0 e1
  have hc' : c = c' := by
    have h0 : 0 < a' := hgcd ▸ ha
    rw [hgcd] at e2
    exact Nat.mul_left_cancel h0 e2
  have hd' : d = d' := by
    have : b * d = b * d' := by rw [e4, hb']
    exact Nat.mul_left_cancel hb this
  exact ⟨hgcd, hb', hc', hd'⟩




open scoped BigOperators

/-!
# The factorization device

The positive integer quadruples `(m1, m2, n1, n2)` with `m1 * m2 = n1 * n2` are in
bijection with the positive integer quadruples `(a, b, c, d)` with `Nat.Coprime b c`,
via
  `m1 = a * b`, `n1 = a * c`, `m2 = c * d`, `n2 = b * d`.

Under this bijection
* `m1 * m2 = n1 * n2 = a * b * c * d`,
* `m1 + m2 - n1 - n2 = (a - d) * (b - c)` (identity in `ℤ`),
* hence `m1 + m2 ≠ n1 + n2 ↔ a ≠ d ∧ b ≠ c`.

The proof is the paper's: `a = gcd m1 n1`, `b = m1 / a`, `c = n1 / a`, and `d` is the
common quotient of `b * m2 = c * n2` by `b * c`.
-/

namespace HurwitzLemma5

variable {m1 m2 n1 n2 a b c d : ℕ}

/-! ## Existence -/

theorem param_exists (hm1 : 0 < m1) (hm2 : 0 < m2) (h : m1 * m2 = n1 * n2) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      m1 = a * b ∧ n1 = a * c ∧ m2 = c * d ∧ n2 = b * d ∧ Nat.Coprime b c := by
  have hn1 : 0 < n1 := by
    rcases Nat.eq_zero_or_pos n1 with h0 | hpos
    · rw [h0, Nat.zero_mul] at h
      exact absurd h (Nat.mul_pos hm1 hm2).ne'
    · exact hpos
  set a := m1.gcd n1 with ha
  have hapos : 0 < a := Nat.gcd_pos_of_pos_left n1 hm1
  set b := m1 / a with hb
  set c := n1 / a with hc
  have hbpos : 0 < b := Nat.div_pos (Nat.gcd_le_left n1 hm1) hapos
  have hcpos : 0 < c := Nat.div_pos (Nat.gcd_le_right m1 hn1) hapos
  have hm1' : m1 = a * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m1 n1)).symm
  have hn1' : n1 = a * c := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m1 n1)).symm
  have hcop : Nat.Coprime b c := Nat.coprime_div_gcd_div_gcd hapos
  -- `b * m2 = c * n2`
  have hbc : b * m2 = c * n2 := by
    have h' : a * (b * m2) = a * (c * n2) := by
      rw [← mul_assoc, ← mul_assoc, ← hm1', ← hn1']
      exact h
    exact Nat.mul_left_cancel hapos h'
  -- `c ∣ m2`, so put `d = m2 / c`
  have hcdvd : c ∣ m2 := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm ⟨n2, hbc⟩
  set d := m2 / c with hd
  have hcd : m2 = c * d := (Nat.mul_div_cancel' hcdvd).symm
  have hbd : n2 = b * d := by
    have key : c * (b * d) = c * n2 := by
      calc c * (b * d) = b * (c * d) := by ring
        _ = b * m2 := by rw [← hcd]
        _ = c * n2 := hbc
    exact (Nat.mul_left_cancel hcpos key).symm
  have hdpos : 0 < d := Nat.pos_of_mul_pos_left (by rw [← hcd]; exact hm2)
  exact ⟨a, b, c, d, hapos, hbpos, hcpos, hdpos, hm1', hn1', hcd, hbd, hcop⟩

/-! ## Uniqueness -/

theorem param_unique (hm1 : 0 < m1) (hm2 : 0 < m2)
    (h1 : m1 = a * b) (h2 : n1 = a * c) (h3 : m2 = c * d) (_h4 : n2 = b * d)
    (hcop : Nat.Coprime b c) :
    ∀ a' b' c' d' : ℕ, m1 = a' * b' → n1 = a' * c' → m2 = c' * d' → n2 = b' * d' →
      Nat.Coprime b' c' → a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  intro a' b' c' d' h1' h2' h3' _h4' hcop'
  have hga : m1.gcd n1 = a := by
    rw [h1, h2, Nat.gcd_mul_left, hcop, Nat.mul_one]
  have hga' : m1.gcd n1 = a' := by
    rw [h1', h2', Nat.gcd_mul_left, hcop', Nat.mul_one]
  have haa : a = a' := by rw [← hga, hga']
  have hapos : 0 < a := Nat.pos_of_mul_pos_right (by rw [← h1]; exact hm1)
  have hcpos : 0 < c := Nat.pos_of_mul_pos_right (by rw [← h3]; exact hm2)
  have hbb : b = b' := Nat.mul_left_cancel hapos (by rw [← h1, h1', haa])
  have hcc : c = c' := Nat.mul_left_cancel hapos (by rw [← h2, h2', haa])
  have hdd : d = d' := Nat.mul_left_cancel hcpos (by rw [← h3, h3', hcc])
  exact ⟨haa, hbb, hcc, hdd⟩

/-! ## The bijection, packaged -/

/-- The parametrization map `(a,b,c,d) ↦ (a*b, c*d, a*c, b*d)` -/
def paramMap (q : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (q.1 * q.2.1, q.2.2.1 * q.2.2.2, q.1 * q.2.2.1, q.2.1 * q.2.2.2)

/-- The set of positive integer quadruples with `m1 * m2 = n1 * n2`. -/
def QuadrupleSet : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧ p.1 * p.2.1 = p.2.2.1 * p.2.2.2}

/-- The set of positive integer quadruples `(a,b,c,d)` with `(b,c) = 1`. -/
def ParamSet : Set (ℕ × ℕ × ℕ × ℕ) :=
  {q | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧ Nat.Coprime q.2.1 q.2.2.1}

theorem paramMap_mapsTo : Set.MapsTo paramMap ParamSet QuadrupleSet := by
  rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd, -⟩
  refine ⟨Nat.mul_pos ha hb, Nat.mul_pos hc hd, Nat.mul_pos ha hc, Nat.mul_pos hb hd, ?_⟩
  simp only [paramMap]
  ring

theorem paramMap_surjOn : Set.SurjOn paramMap ParamSet QuadrupleSet := by
  rintro ⟨m1, m2, n1, n2⟩ ⟨hm1, hm2, hn1, hn2, hprod⟩
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, rfl, rfl, hcop⟩ :=
    param_exists hm1 hm2 hprod
  exact ⟨(a, b, c, d), ⟨ha, hb, hc, hd, hcop⟩, rfl⟩

theorem paramMap_injOn : Set.InjOn paramMap ParamSet := by
  rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd, hcop⟩ ⟨a', b', c', d'⟩ ⟨ha', hb', hc', hd', hcop'⟩ heq
  simp only [paramMap, Prod.mk.injEq] at heq
  obtain ⟨e1, e2, e3, e4⟩ := heq
  obtain ⟨ra, rb, rc, rd⟩ :=
    param_unique (m1 := a * b) (m2 := c * d) (n1 := a * c) (n2 := b * d)
      (a := a) (b := b) (c := c) (d := d)
      (Nat.mul_pos ha hb) (Nat.mul_pos hc hd) rfl rfl rfl rfl hcop
      a' b' c' d' e1 e3 e2 e4 hcop'
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := ⟨ra, rb, rc, rd⟩
  rfl

/-- **Lemma 5, bijection form.** The parametrization is a bijection from the positive
quadruples `(a,b,c,d)` with `(b,c) = 1` onto the positive quadruples with
`m1 * m2 = n1 * n2`. -/
theorem param_bijection : Set.BijOn paramMap ParamSet QuadrupleSet :=
  ⟨paramMap_mapsTo, paramMap_injOn, paramMap_surjOn⟩

/-! ## The additive identities -/

/-- The product is preserved: `m1 * m2 = n1 * n2 = a * b * c * d`. -/
theorem param_prod (h1 : m1 = a * b) (h2 : n1 = a * c) (h3 : m2 = c * d) (h4 : n2 = b * d) :
    m1 * m2 = a * b * c * d ∧ n1 * n2 = a * b * c * d := by
  subst h1 h2 h3 h4
  exact ⟨by ring, by ring⟩

/-- The paper's `S`-condition: `m1 * m2 = n1 * n2 ∈ S` transports to `a * b * c * d ∈ S`. -/
theorem param_S_mem (h1 : m1 = a * b) (h2 : n1 = a * c) (h3 : m2 = c * d) (h4 : n2 = b * d)
    (S : ℕ → Prop) : S (m1 * m2) ↔ S (a * b * c * d) := by
  rw [(param_prod h1 h2 h3 h4).1]

/-- **`m1 + m2 - n1 - n2 = (a - d) * (b - c)` in `ℤ`.** -/
theorem param_sum_identity (h1 : m1 = a * b) (h2 : n1 = a * c) (h3 : m2 = c * d)
    (h4 : n2 = b * d) :
    ((m1 : ℤ) + m2) - ((n1 : ℤ) + n2) = ((a : ℤ) - d) * ((b : ℤ) - c) := by
  subst h1 h2 h3 h4
  push_cast
  ring

/-- The key corollary: the collision condition is exactly `a ≠ d ∧ b ≠ c`. -/
theorem param_sum_ne_iff (h1 : m1 = a * b) (h2 : n1 = a * c) (h3 : m2 = c * d)
    (h4 : n2 = b * d) :
    m1 + m2 ≠ n1 + n2 ↔ a ≠ d ∧ b ≠ c := by
  have hid := param_sum_identity h1 h2 h3 h4
  have hcast : (m1 + m2 = n1 + n2) ↔ ((m1 : ℤ) + m2 = (n1 : ℤ) + n2) := by
    constructor
    · intro hh
      have h' : ((m1 + m2 : ℕ) : ℤ) = ((n1 + n2 : ℕ) : ℤ) := by rw [hh]
      push_cast at h'
      exact h'
    · intro hh
      have h' : ((m1 + m2 : ℕ) : ℤ) = ((n1 + n2 : ℕ) : ℤ) := by
        push_cast
        exact hh
      exact Nat.cast_inj.mp h'
  have e1 : (m1 + m2 ≠ n1 + n2) ↔ ¬((m1 : ℤ) + m2 = (n1 : ℤ) + n2) := not_congr hcast
  have e2 : (¬((m1 : ℤ) + m2 = (n1 : ℤ) + n2)) ↔
      (((m1 : ℤ) + m2) - ((n1 : ℤ) + n2) ≠ 0) := sub_ne_zero.symm
  have e3 : (((m1 : ℤ) + m2) - ((n1 : ℤ) + n2) ≠ 0) ↔ ((a : ℤ) - d) * ((b : ℤ) - c) ≠ 0 := by
    rw [hid]
  have e4 : (((a : ℤ) - d) * ((b : ℤ) - c) ≠ 0) ↔ ((a : ℤ) - d ≠ 0 ∧ (b : ℤ) - c ≠ 0) :=
    mul_ne_zero_iff
  have e5 : ((a : ℤ) - d ≠ 0) ↔ a ≠ d := by
    constructor
    · intro h hab; exact h (by rw [hab]; simp)
    · intro h hz; exact h (Nat.cast_inj.mp (sub_eq_zero.mp hz))
  have e6 : ((b : ℤ) - c ≠ 0) ↔ b ≠ c := by
    constructor
    · intro h hbc; exact h (by rw [hbc]; simp)
    · intro h hz; exact h (Nat.cast_inj.mp (sub_eq_zero.mp hz))
  exact e1.trans (e2.trans (e3.trans (e4.trans (and_congr e5 e6))))

/-! ## Lemma 5 at the level of sums -/

/-- The fibre of the parametrization over `n`: the quadruples of divisors of `n` with
`a * b * c * d = n` and `(b, c) = 1`. -/
def paramFibre (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (n.divisors ×ˢ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors))).filter
    (fun q => q.1 * q.2.1 * q.2.2.1 * q.2.2.2 = n ∧ Nat.Coprime q.2.1 q.2.2.1)

theorem sum_param_eq {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → ℕ → M) {n : ℕ} (hn : 0 < n) :
    (∑ q ∈ paramFibre n,
        F (q.1 * q.2.1) (n / (q.1 * q.2.1)) (q.1 * q.2.2.1) (n / (q.1 * q.2.2.1)))
      = ∑ p ∈ n.divisors ×ˢ n.divisors, F p.1 (n / p.1) p.2 (n / p.2) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  refine Finset.sum_bij (fun q _ => (q.1 * q.2.1, q.1 * q.2.2.1)) ?hmem ?hinj ?hsurj ?hsum
  case hmem =>
    rintro ⟨a, b, c, d⟩ hq
    simp only [paramFibre, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq ⊢
    exact ⟨⟨⟨c * d, by rw [← hq.2.1]; ring⟩, hn0⟩, ⟨b * d, by rw [← hq.2.1]; ring⟩, hn0⟩
  case hinj =>
    rintro ⟨a, b, c, d⟩ hq ⟨a', b', c', d'⟩ hq' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨e1, e2⟩ := heq
    simp only [paramFibre, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq hq'
    obtain ⟨⟨⟨ha, -⟩, ⟨hb, -⟩, ⟨hc, -⟩, ⟨hd, -⟩⟩, hprod, hcop⟩ := hq
    obtain ⟨⟨⟨-, -⟩, ⟨-, -⟩, ⟨-, -⟩, ⟨-, -⟩⟩, hprod', hcop'⟩ := hq'
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hn
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hn
    have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hc hn
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hab : 0 < a * b := Nat.mul_pos hapos hbpos
    have hac : 0 < a * c := Nat.mul_pos hapos hcpos
    have h1 : n = (a * b) * (c * d) := by rw [← hprod]; ring
    have h2 : n = (a * c) * (b * d) := by rw [← hprod]; ring
    have h1' : n = (a * b) * (c' * d') := by
      rw [← hprod']; calc a' * b' * c' * d' = (a' * b') * (c' * d') := by ring
        _ = (a * b) * (c' * d') := by rw [← e1]
    have h2' : n = (a * c) * (b' * d') := by
      rw [← hprod']; calc a' * b' * c' * d' = (a' * c') * (b' * d') := by ring
        _ = (a * c) * (b' * d') := by rw [← e2]
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      param_unique (m1 := a * b) (m2 := n / (a * b)) (n1 := a * c) (n2 := n / (a * c))
        hab (by rw [h1, Nat.mul_div_right _ hab]; exact Nat.mul_pos hcpos hdpos)
        rfl rfl (by rw [h1, Nat.mul_div_right _ hab]) (by rw [h2, Nat.mul_div_right _ hac])
        hcop a' b' c' d' e1 e2 (by rw [h1', Nat.mul_div_right _ hab])
        (by rw [h2', Nat.mul_div_right _ hac]) hcop'
    rfl
  case hsurj =>
    rintro ⟨m1, n1⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    obtain ⟨⟨hm1, -⟩, ⟨hn1, -⟩⟩ := hp
    have hm1pos : 0 < m1 := Nat.pos_of_dvd_of_pos hm1 hn
    have hm2pos : 0 < n / m1 := Nat.pos_of_mul_pos_right (by rw [Nat.div_mul_cancel hm1]; exact hn)
    have hprod : m1 * (n / m1) = n1 * (n / n1) := by
      rw [Nat.mul_div_cancel' hm1, Nat.mul_div_cancel' hn1]
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, hcd, hbd, hcop⟩ :=
      param_exists hm1pos hm2pos hprod
    refine ⟨(a, b, c, d), ?_, ?_⟩
    · simp only [paramFibre, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      have habd : a * b ∣ n := hm1
      have hacd : a * c ∣ n := hn1
      have hcdvd : n / (a * b) ∣ n := ⟨a * b, (Nat.div_mul_cancel habd).symm⟩
      have hdvd : d ∣ n / (a * b) := by rw [hcd]; exact dvd_mul_left d c
      refine ⟨⟨⟨dvd_trans (dvd_mul_right a b) habd, hn0⟩,
        ⟨dvd_trans (dvd_mul_left b a) habd, hn0⟩,
        ⟨dvd_trans (dvd_mul_left c a) hacd, hn0⟩,
        ⟨dvd_trans hdvd hcdvd, hn0⟩⟩, ?_, hcop⟩
      rw [show a * b * c * d = (a * b) * (c * d) by ring, ← hcd, Nat.mul_div_cancel' habd]
    · rfl
  case hsum =>
    intro q hq
    rfl

/-- **Lemma 5, sum form.** Summing over the quadruples with `m1 * m2 = n1 * n2 = n` equals
summing over the parametrizing quadruples with `(b, c) = 1` and `a * b * c * d = n`. -/
theorem sum_param {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → ℕ → M) {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.divisors ×ˢ n.divisors, F p.1 (n / p.1) p.2 (n / p.2))
      = ∑ q ∈ paramFibre n,
          F (q.1 * q.2.1) (q.2.2.1 * q.2.2.2) (q.1 * q.2.2.1) (q.2.1 * q.2.2.2) := by
  rw [← sum_param_eq F hn]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b, c, d⟩ hq
  simp only [paramFibre, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq
  obtain ⟨⟨⟨ha, -⟩, ⟨hb, -⟩, ⟨hc, -⟩, ⟨hd, -⟩⟩, hprod, hcop⟩ := hq
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hn
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hn
  have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hc hn
  have hab : 0 < a * b := Nat.mul_pos hapos hbpos
  have hac : 0 < a * c := Nat.mul_pos hapos hcpos
  have h1 : n = (a * b) * (c * d) := by rw [← hprod]; ring
  have h2 : n = (a * c) * (b * d) := by rw [← hprod]; ring
  have h3 : n / (a * b) = c * d := by rw [h1, Nat.mul_div_right _ hab]
  have h4 : n / (a * c) = b * d := by rw [h2, Nat.mul_div_right _ hac]
  show F (a * b) (n / (a * b)) (a * c) (n / (a * c)) = F (a * b) (c * d) (a * c) (b * d)
  rw [h3, h4]

/-- **Lemma 5, sum form, dyadic range.** The paper's condition `N ≤ m1 * m2 = n1 * n2 < 2N`,
i.e. `m1 * m2 = n1 * n2 = n` for `n` in `Ico N (2N)`. -/
theorem sum_param_range {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → ℕ → ℕ → M)
    {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Finset.Ico N (2 * N), ∑ p ∈ n.divisors ×ˢ n.divisors, F n p.1 (n / p.1) p.2 (n / p.2))
      = ∑ n ∈ Finset.Ico N (2 * N), ∑ q ∈ paramFibre n,
          F n (q.1 * q.2.1) (q.2.2.1 * q.2.2.2) (q.1 * q.2.2.1) (q.2.1 * q.2.2.2) := by
  refine Finset.sum_congr rfl ?_
  rintro n hn
  exact sum_param (F n) (lt_of_lt_of_le hN (Finset.mem_Ico.mp hn).1)

/-- **Lemma 5 with the collision condition**, dyadic range: the paper's sum over
`N ≤ m1 * m2 = n1 * n2 < 2N` with `m1 + m2 ≠ n1 + n2` equals the sum over the
parametrizing quadruples with `a ≠ d ∧ b ≠ c`. -/
theorem sum_param_range_ne {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → ℕ → M) {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Finset.Ico N (2 * N), ∑ p ∈ n.divisors ×ˢ n.divisors,
        if p.1 + n / p.1 ≠ p.2 + n / p.2 then f p.1 (n / p.1) p.2 (n / p.2) else 0)
      = ∑ n ∈ Finset.Ico N (2 * N), ∑ q ∈ paramFibre n,
          if q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 then
            f (q.1 * q.2.1) (q.2.2.1 * q.2.2.2) (q.1 * q.2.2.1) (q.2.1 * q.2.2.2) else 0 := by
  refine Finset.sum_congr rfl ?_
  rintro n hn
  have hnpos : 0 < n := lt_of_lt_of_le hN (Finset.mem_Ico.mp hn).1
  rw [sum_param (fun m1 m2 n1 n2 => if m1 + m2 ≠ n1 + n2 then f m1 m2 n1 n2 else 0) hnpos]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b, c, d⟩ _
  have key : (a * b + c * d ≠ a * c + b * d) ↔ (a ≠ d ∧ b ≠ c) :=
    param_sum_ne_iff (m1 := a * b) (n1 := a * c) (m2 := c * d) (n2 := b * d)
      (a := a) (b := b) (c := c) (d := d) rfl rfl rfl rfl
  by_cases h : a * b + c * d ≠ a * c + b * d
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun hh => h (key.mpr hh))]

end HurwitzLemma5


/-!
# Lemma 6 of the Hurwitz estimates paper, in Lean

Statement: if `α` is irrational with
irrationality exponent `μ`, i.e. `|α - p/q| ≫ q^{-μ}`, then for every real `X > 1`
there is a reduced fraction `a/q` with `X < q ≪ X^{μ-1+ε}` and `|α - a/q| ≤ 1/q²`.

We prove the epsilon-free form with an explicit constant:

`c * q^{-μ} ≤ |α - p/q|` for all `p : ℤ` and all `q ≥ 1`
implies: for every `X > 1` there are `p : ℤ`, `q : ℕ` with `X < q`,
`p.natAbs.Coprime q`, `|α - p/q| ≤ 1/q²`, and `q ≤ (2 + 1/c) * X^{μ-1}`.

The proof uses only Dirichlet's pigeonhole theorem
`Real.exists_rat_abs_sub_le_and_den_le`, applied with denominator bound
`N ≈ X^{μ-1}/c`: the exponent hypothesis forces the resulting denominator to
satisfy `q^{μ-1} ≥ c * N > X^{μ-1}`, hence `q > X`, while `q ≤ N ≲ X^{μ-1}`;
and `q ≤ N` upgrades Dirichlet's bound `1/(N q)` to `1/q²`.

## What Mathlib's continued-fraction API offers (inventory, v4.28.0)

* `GenContFract.abs_sub_convs_le` :
  `¬ (of v).TerminatedAt n → |v - (of v).convs n| ≤ 1/(dens n * dens (n+1))`.
* `Real.convs_eq_convergent : (of ξ).convs n = ξ.convergent n` (agreement with
  the simple recursive `Real.convergent : ℝ → ℕ → ℚ`).
* `GenContFract.terminates_iff_rat : (of v).Terminates ↔ ∃ q : ℚ, v = ↑q`, hence
  for irrational `α` no `TerminatedAt n` holds (`not_terminatedAt_of_irrational` below).
* `GenContFract.of_den_mono : dens n ≤ dens (n+1)` and
  `GenContFract.succ_nth_fib_le_of_nth_den : fib (n+1) ≤ dens n`, hence `dens n → ∞`.
* Legendre's theorem: `Real.exists_rat_eq_convergent`.

What is *missing* for the literally "convergent" form of Lemma 6 is the identity
`dens n = (Real.convergent n).den` (coprimality of `GenContFract.nums n` and
`GenContFract.dens n` for `GenContFract.of`), i.e. the rational-number lemma
`(of α).convs n = (convergent α n : ℚ)` together with reducedness.  The
Dirichlet route below avoids all of this and yields a *stronger* statement
(no `ε`, explicit constant), which is exactly the input used in step (h)-(i) of
the paper (Vaughan's Lemma 4 only needs `(u,q) = 1` and `|α - u/q| ≤ 1/q²`).
-/

namespace HurwitzLemma6

/-! ## The irrationality-exponent hypothesis -/

/-- Irrationality-exponent hypothesis, *fraction form*:
`c * q ^ (-μ) ≤ |α - p/q|` for every integer `p` and every `q ≥ 1`.
This is the paper's `|α - p/q| ≫ q^{-μ}` with explicit constant `c`. -/
def HasIrrExp (α c μ : ℝ) : Prop :=
  ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c * (q : ℝ) ^ (-μ) ≤ |α - (p : ℝ) / (q : ℝ)|

/-- Irrationality-exponent hypothesis, *homogeneous form*:
`c * k ^ (1 - μ) ≤ |k α - m|` for every `k ≥ 1` and every integer `m`; with
`m` the nearest integer to `k α` this is `c * k ^ (1 - μ) ≤ ‖k α‖`, the form in
which Vaughan's lemma is applied. -/
def HasIrrExpHom (α c μ : ℝ) : Prop :=
  ∀ (m : ℤ) (k : ℕ), 1 ≤ k → c * (k : ℝ) ^ (1 - μ) ≤ |(k : ℝ) * α - (m : ℝ)|

/-- The two forms of the irrationality-exponent hypothesis agree (multiply by `k`). -/
theorem hasIrrExp_iff (α c μ : ℝ) : HasIrrExp α c μ ↔ HasIrrExpHom α c μ := by
  unfold HasIrrExp HasIrrExpHom
  constructor
  · intro h m k hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdiv : |α - (m : ℝ) / (k : ℝ)| = |(k : ℝ) * α - (m : ℝ)| / (k : ℝ) := by
      have h1 : α - (m : ℝ) / (k : ℝ) = ((k : ℝ) * α - (m : ℝ)) / (k : ℝ) := by
        field_simp
      rw [h1, abs_div, abs_of_pos hk0]
    have h1 : c * (k : ℝ) ^ (-μ) ≤ |(k : ℝ) * α - (m : ℝ)| / (k : ℝ) := by
      rw [← hdiv]
      exact h m k hk
    have h3 : c * (k : ℝ) ^ (-μ) * (k : ℝ) ≤ |(k : ℝ) * α - (m : ℝ)| := by
      have h2 := mul_le_mul_of_nonneg_right h1 hk0.le
      rwa [div_mul_cancel₀ _ hk0.ne'] at h2
    have h4 : (k : ℝ) ^ (-μ) * (k : ℝ) = (k : ℝ) ^ (1 - μ) := by
      have h5 := Real.rpow_add hk0 (-μ) 1
      rw [Real.rpow_one, show -μ + 1 = 1 - μ by ring] at h5
      exact h5.symm
    have h6 : c * (k : ℝ) ^ (-μ) * (k : ℝ) = c * (k : ℝ) ^ (1 - μ) := by
      rw [mul_assoc, h4]
    rwa [h6] at h3
  · intro h p q hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hdiv : |(q : ℝ) * α - (p : ℝ)| / (q : ℝ) = |α - (p : ℝ) / (q : ℝ)| := by
      have h1 : ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) = α - (p : ℝ) / (q : ℝ) := by
        field_simp
      rw [← h1, abs_div, abs_of_pos hq0]
    have h1 : c * (q : ℝ) ^ (1 - μ) / (q : ℝ) ≤ |(q : ℝ) * α - (p : ℝ)| / (q : ℝ) :=
      div_le_div_of_nonneg_right (h p q hq) hq0.le
    have h3 : c * (q : ℝ) ^ (1 - μ) / (q : ℝ) = c * (q : ℝ) ^ (-μ) := by
      have h5 : (q : ℝ) ^ (1 - μ) / (q : ℝ) = (q : ℝ) ^ (-μ) := by
        have h6 := Real.rpow_sub hq0 (1 - μ) 1
        rw [Real.rpow_one, show 1 - μ - 1 = -μ by ring] at h6
        exact h6.symm
      rw [mul_div_assoc, h5]
    rw [hdiv, h3] at h1
    exact h1

/-! ## An elementary rearrangement lemma for real powers -/

/-- For `K, z > 0`: `c * z^{-μ} ≤ 1/(K z)` iff `c * K ≤ z^{μ-1}`. -/
theorem rpow_neg_le_iff {c K z μ : ℝ} (hK : 0 < K) (hz : 0 < z) :
    c * z ^ (-μ) ≤ 1 / (K * z) ↔ c * K ≤ z ^ (μ - 1) := by
  have hzμ : 0 < z ^ (μ - 1) := Real.rpow_pos_of_pos hz _
  have hz1μ : z ^ (1 - μ) = (z ^ (μ - 1))⁻¹ := by
    rw [← Real.rpow_neg hz.le (μ - 1)]
    congr 1
    ring
  have hzsplit : z ^ (-μ) * z = (z ^ (μ - 1))⁻¹ := by
    have h6 := Real.rpow_add hz (-μ) 1
    rw [Real.rpow_one, show -μ + 1 = 1 - μ by ring, hz1μ] at h6
    exact h6.symm
  constructor
  · intro h
    have hKz : 0 < K * z := mul_pos hK hz
    have h2 : c * z ^ (-μ) * (K * z) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right h hKz.le
      rwa [one_div, inv_mul_cancel₀ hKz.ne'] at h1
    have h3 : c * z ^ (-μ) * (K * z) = c * K * (z ^ (μ - 1))⁻¹ := by
      calc c * z ^ (-μ) * (K * z) = c * K * (z ^ (-μ) * z) := by ring
        _ = c * K * (z ^ (μ - 1))⁻¹ := by rw [hzsplit]
    rw [h3] at h2
    have h5 : c * K * (z ^ (μ - 1))⁻¹ * z ^ (μ - 1) ≤ z ^ (μ - 1) := by
      have h4 := mul_le_mul_of_nonneg_right h2 hzμ.le
      rwa [one_mul] at h4
    have h7 : c * K * (z ^ (μ - 1))⁻¹ * z ^ (μ - 1) = c * K := by
      field_simp
    rwa [h7] at h5
  · intro h
    have h2 : c ≤ z ^ (μ - 1) / K := by
      rw [le_div_iff₀ hK]
      exact h
    have h3 : c * z ^ (-μ) ≤ z ^ (μ - 1) / K * z ^ (-μ) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hz _).le
    have h4 : z ^ (μ - 1) / K * z ^ (-μ) = 1 / (K * z) := by
      have h6 : z ^ (μ - 1) * z ^ (-μ) = z⁻¹ := by
        rw [← Real.rpow_add hz (μ - 1) (-μ),
          show μ - 1 + -μ = -1 by ring, Real.rpow_neg_one]
      rw [div_mul_eq_mul_div, h6]
      field_simp
    rwa [h4] at h3

/-! ## Lemma 6 -/

/-- **Lemma 6, quantitative form.**  Let `α : ℝ`, `c > 0`, `μ > 1` and assume the
irrationality-exponent hypothesis `c * q^{-μ} ≤ |α - p/q|` for all `p : ℤ` and
`q ≥ 1`.  Then for every real `X > 1` there are `p : ℤ` and `q : ℕ` with

* `X < q`,
* `p.natAbs.Coprime q` (the fraction is reduced),
* `|α - p/q| ≤ 1/q²`,
* `q ≤ (2 + 1/c) * X^{μ-1}`.
-/
theorem exists_rat_abs_sub_le_div_sq {α c μ : ℝ} (hc : 0 < c) (hμ : 1 < μ)
    (hexp : HasIrrExp α c μ) {X : ℝ} (hX : 1 < X) :
    ∃ (p : ℤ) (q : ℕ), X < (q : ℝ) ∧ p.natAbs.Coprime q ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 ∧
      (q : ℝ) ≤ (2 + 1 / c) * X ^ (μ - 1) := by
  have hX0 : (0 : ℝ) < X := lt_trans zero_lt_one hX
  have hμ0 : (0 : ℝ) < μ - 1 := by linarith
  have hXμ1 : (1 : ℝ) ≤ X ^ (μ - 1) := by
    have h1 : (1 : ℝ) ^ (μ - 1) ≤ X ^ (μ - 1) :=
      Real.rpow_le_rpow zero_le_one hX.le hμ0.le
    rwa [Real.one_rpow] at h1
  set N : ℕ := ⌈X ^ (μ - 1) / c⌉₊ + 1 with hNdef
  have hNpos : 0 < N := Nat.succ_pos _
  have hNlow : X ^ (μ - 1) < c * (N : ℝ) := by
    have h1 : X ^ (μ - 1) / c ≤ (⌈X ^ (μ - 1) / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈X ^ (μ - 1) / c⌉₊ : ℝ) < (N : ℝ) := by
      rw [hNdef]; push_cast; linarith
    have h3 : X ^ (μ - 1) / c < (N : ℝ) := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ hc] at h3
    linarith
  have hNhigh : (N : ℝ) ≤ (2 + 1 / c) * X ^ (μ - 1) := by
    have hy0 : 0 ≤ X ^ (μ - 1) / c := by positivity
    have h1 : (⌈X ^ (μ - 1) / c⌉₊ : ℝ) < X ^ (μ - 1) / c + 1 := Nat.ceil_lt_add_one hy0
    have h2 : (N : ℝ) < X ^ (μ - 1) / c + 2 := by
      rw [hNdef]; push_cast; linarith
    have h3 : (2 : ℝ) ≤ 2 * X ^ (μ - 1) := by linarith
    have h4 : X ^ (μ - 1) / c + 2 ≤ (2 + 1 / c) * X ^ (μ - 1) := by
      have h5 : X ^ (μ - 1) / c + 2 * X ^ (μ - 1) = (2 + 1 / c) * X ^ (μ - 1) := by
        field_simp
        ring
      linarith
    exact le_of_lt (lt_of_lt_of_le h2 h4)
  obtain ⟨r, hbd, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hNpos
  have hqpos : 1 ≤ r.den := r.pos
  have hq0 : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hqpos
  have hr : ((r : ℚ) : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast
    ring
  rw [hr] at hbd
  have hexp' : c * (r.den : ℝ) ^ (-μ) ≤ 1 / (((N : ℝ) + 1) * (r.den : ℝ)) :=
    le_trans (hexp r.num r.den hqpos) hbd
  have hkey : c * ((N : ℝ) + 1) ≤ (r.den : ℝ) ^ (μ - 1) :=
    (rpow_neg_le_iff (by positivity : (0 : ℝ) < (N : ℝ) + 1) hq0).mp hexp'
  refine ⟨r.num, r.den, ?_, r.reduced, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    have h1 : (r.den : ℝ) ^ (μ - 1) ≤ X ^ (μ - 1) :=
      Real.rpow_le_rpow hq0.le hcon hμ0.le
    linarith [hNlow, hkey]
  · have hqN1 : (r.den : ℝ) ≤ (N : ℝ) + 1 := by
      have hqN : (r.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hden
      linarith
    have h1 : 1 / (((N : ℝ) + 1) * (r.den : ℝ)) ≤ 1 / ((r.den : ℝ) * (r.den : ℝ)) := by
      have h2 : (r.den : ℝ) * (r.den : ℝ) ≤ ((N : ℝ) + 1) * (r.den : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_right hqN1 hq0.le
        linarith
      exact one_div_le_one_div_of_le (mul_pos hq0 hq0) h2
    have h3 : (1 : ℝ) / ((r.den : ℝ) * (r.den : ℝ)) = 1 / (r.den : ℝ) ^ 2 := by
      rw [sq]
    calc |α - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / (((N : ℝ) + 1) * (r.den : ℝ)) := hbd
      _ ≤ 1 / (r.den : ℝ) ^ 2 := by rw [← h3]; exact h1
  · calc (r.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hden
      _ ≤ (2 + 1 / c) * X ^ (μ - 1) := hNhigh

/-- **Lemma 6 in the paper's shape** (`q ≪ X^{μ-1+ε}`), for `ε ≥ 0`. -/
theorem exists_rat_abs_sub_le_div_sq_rpow {α c μ ε : ℝ} (hc : 0 < c) (hμ : 1 < μ)
    (hε : 0 ≤ ε) (hexp : HasIrrExp α c μ) {X : ℝ} (hX : 1 < X) :
    ∃ (p : ℤ) (q : ℕ), X < (q : ℝ) ∧ p.natAbs.Coprime q ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 ∧
      (q : ℝ) ≤ (2 + 1 / c) * X ^ (μ - 1 + ε) := by
  obtain ⟨p, q, hqX, hcop, herr, hq⟩ := exists_rat_abs_sub_le_div_sq hc hμ hexp hX
  refine ⟨p, q, hqX, hcop, herr, le_trans hq ?_⟩
  have hX0 : (0 : ℝ) < X := lt_trans zero_lt_one hX
  have hX1 : (1 : ℝ) ≤ X := hX.le
  have hexp_le : X ^ (μ - 1) ≤ X ^ (μ - 1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hcpos : (0 : ℝ) < 2 + 1 / c := by positivity
  exact mul_le_mul_of_nonneg_left hexp_le hcpos.le


/-- The exponent hypothesis forces `α` to be irrational (for `c > 0`), so it
subsumes the paper's standing assumption on `α`. -/
theorem irrational_of_hasIrrExp {α c μ : ℝ} (hc : 0 < c) (hexp : HasIrrExp α c μ) :
    Irrational α := by
  rintro ⟨r, hr⟩
  have hq1 : 1 ≤ r.den := r.pos
  have hq0 : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hq1
  have h1 := hexp r.num r.den hq1
  have hr' : ((r : ℚ) : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast
    ring
  rw [← hr, hr', sub_self, abs_zero] at h1
  have h3 : 0 < (r.den : ℝ) ^ (-μ) := Real.rpow_pos_of_pos hq0 _
  nlinarith [mul_pos hc h3]


/-- **Lemma 6 in the case `μ = 2`** (the case used for Proposition 1):
there is a reduced `a/q` with `X < q ≤ (2 + 1/c) * X` and `|α - a/q| ≤ 1/q²`. -/
theorem exists_rat_abs_sub_le_div_sq_two {α c : ℝ} (hc : 0 < c)
    (hexp : HasIrrExp α c 2) {X : ℝ} (hX : 1 < X) :
    ∃ (p : ℤ) (q : ℕ), X < (q : ℝ) ∧ p.natAbs.Coprime q ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 ∧
      (q : ℝ) ≤ (2 + 1 / c) * X := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := exists_rat_abs_sub_le_div_sq hc (by norm_num) hexp hX
  exact ⟨p, q, h1, h2, h3, by rwa [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h4⟩

/-! ## Continued-fraction facts (for the record) -/

/-- For irrational `α`, the continued fraction of `α` never terminates, so
`GenContFract.abs_sub_convs_le` applies at every index. -/
theorem not_terminatedAt_of_irrational {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ¬ (GenContFract.of α).TerminatedAt n := by
  intro h
  obtain ⟨q, hq⟩ := GenContFract.terminates_iff_rat α |>.mp ⟨n, h⟩
  exact hα.ne_rat q hq

/-- The convergent error estimate at every index, for irrational `α`. -/
theorem abs_sub_convs_le_of_irrational {α : ℝ} (hα : Irrational α) (n : ℕ) :
    |α - (GenContFract.of α).convs n| ≤
      1 / ((GenContFract.of α).dens n * (GenContFract.of α).dens (n + 1)) :=
  GenContFract.abs_sub_convs_le (not_terminatedAt_of_irrational hα n)

end HurwitzLemma6


/-!
# Lemma 3 of "Estimates for Hurwitz"

The paper's Lemma 3 reads: *uniformly for `α ∈ ℝ` and any interval `I ⊆ ℤ`*,
```
‖∑_{n ∈ I} e(nα)‖ ≪ min(|I|, 1/‖α‖),
```
where `e(t) = exp(2πit)` and `‖α‖ = inf_{n ∈ ℤ} |α - n|` (distance to the nearest integer).

This file proves the exact statements, with explicit constants and no `≪`:

* `HurwitzLemma3.norm_e_sub_one : ‖e x - 1‖ = 2 * |sin (π x)|`;
* `HurwitzLemma3.lemma3_Icc`:  `‖∑ n ∈ Icc lo hi, e (n * ψ)‖ ≤ min (card) (1 / nint ψ)`;
* `HurwitzLemma3.lemma3_Icc_sharp`: the sharper `≤ 1 / (2 * nint ψ)`;
* `HurwitzLemma3.lemma3_Icc_mul`: the version with an integer multiplier `n₀`, giving
  `min (card) (1 / nint (n₀ ψ))` — this is the form used in step (e) of the paper,
  where the sum over `a` carries the multiplier `r(b-c)`;
* `HurwitzLemma3.lemma3_Icc_erase`: the version for `Icc lo hi \ {d}`, which is what one
  gets after imposing `a ≠ d`; it costs a factor `2`;
* `HurwitzLemma3.nint_intCast_mul_ne_zero`: for irrational `ψ` and `n₀ ≠ 0`,
  `nint (n₀ ψ) ≠ 0`, i.e. the hypothesis of the above lemmas holds automatically in the
  application.

`nint x` is the paper's `‖x‖`.
-/

namespace HurwitzLemma3

/-- The additive character `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- `nint x` is the distance from `x` to the nearest integer, i.e. the paper's `‖x‖`. -/
noncomputable def nint (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem nint_nonneg (x : ℝ) : 0 ≤ nint x := abs_nonneg _

theorem nint_le_half (x : ℝ) : nint x ≤ 1 / 2 := abs_sub_round x

theorem nint_intCast (n : ℤ) : nint (n : ℝ) = 0 := by simp [nint]

theorem nint_eq_zero_iff {x : ℝ} : nint x = 0 ↔ ∃ n : ℤ, x = n := by
  simp only [nint, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h => ⟨round x, h⟩, fun ⟨n, hn⟩ => by rw [hn, round_intCast]⟩

/-- `nint` is the distance to the *nearest* integer: it is at most the distance to any integer. -/
theorem nint_le_abs_sub_intCast (x : ℝ) (n : ℤ) : nint x ≤ |x - (n : ℝ)| := round_le x n

/-! ### The key trigonometric inequality -/

theorem abs_sin_eq_sin_abs {y : ℝ} (hy : |y| ≤ Real.pi) : |Real.sin y| = Real.sin |y| := by
  have hypos : y ≤ Real.pi := (le_abs_self y).trans hy
  by_cases h : 0 ≤ y
  · have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi h hypos
    rw [abs_of_nonneg h, abs_of_nonneg hs]
  · have hy0 : y < 0 := lt_of_not_ge h
    have h1 : (0:ℝ) ≤ -y := by linarith
    have h2 : -y ≤ Real.pi := by have := neg_le_abs y; linarith
    have hs : 0 ≤ Real.sin (-y) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    rw [Real.sin_neg] at hs
    rw [abs_of_neg hy0, Real.sin_neg, abs_of_nonpos (by linarith : Real.sin y ≤ 0)]

/-- `|sin(πx)| = sin(π‖x‖)`. -/
theorem abs_sin_pi_eq (x : ℝ) : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * nint x) := by
  set n : ℤ := round x with hn
  set t : ℝ := x - n with ht
  have htd : x = t + (n : ℝ) := by rw [ht]; ring
  have h1 : Real.sin (Real.pi * x) = (-1) ^ n * Real.sin (Real.pi * t) := by
    rw [htd]
    have : Real.pi * (t + (n:ℝ)) = Real.pi * t + (n:ℝ) * Real.pi := by ring
    rw [this, Real.sin_add_int_mul_pi]
  have htle : |t| ≤ 1 / 2 := by
    have h := abs_sub_round x
    rw [← hn] at h
    rw [ht]; exact h
  have h2 : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    have hle : |Real.pi * t| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    rw [abs_sin_eq_sin_abs hle, abs_mul, abs_of_pos Real.pi_pos]
  have hnint : nint x = |t| := by simp [nint, ← hn, ht]
  rw [h1, abs_mul, h2, hnint]
  simp

/-- The core trigonometric inequality: `2‖x‖ ≤ |sin(πx)|`. -/
theorem two_mul_nint_le_abs_sin_pi (x : ℝ) : 2 * nint x ≤ |Real.sin (Real.pi * x)| := by
  rw [abs_sin_pi_eq]
  have h1 : 0 ≤ Real.pi * nint x := by
    have := nint_nonneg x; positivity
  have h2 : Real.pi * nint x ≤ Real.pi / 2 := by
    have := nint_le_half x; nlinarith [Real.pi_pos]
  have h3 := Real.mul_le_sin h1 h2
  have h4 : 2 / Real.pi * (Real.pi * nint x) = 2 * nint x := by field_simp
  linarith [h3, h4.le]

/-! ### Properties of the character `e` -/

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

theorem e_int_mul (x : ℝ) (k : ℤ) : e (k * x) = e x ^ k := by
  unfold e
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- `‖e(x) - 1‖ = 2|sin(πx)|`. -/
theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hre : (e x - 1).re = Real.cos (2 * Real.pi * x) - 1 := by
    unfold e
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]
    simp
  have him : (e x - 1).im = Real.sin (2 * Real.pi * x) := by
    unfold e
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]
    simp
  have hsq : ‖e x - 1‖ ^ 2 = (2 * Real.sin (Real.pi * x)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * (Real.pi * x)) := by congr 1; ring
    have hsin : Real.sin (2 * Real.pi * x) = Real.sin (2 * (Real.pi * x)) := by congr 1; ring
    rw [hcos, hsin, Real.cos_two_mul, Real.sin_two_mul]
    have hs := Real.sin_sq (Real.pi * x)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
    nlinarith [hs, hsc]
  have hsqrt : ‖e x - 1‖ = Real.sqrt ((2 * Real.sin (Real.pi * x)) ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt, Real.sqrt_sq_eq_abs, abs_mul, abs_two]

/-- `‖e(x) - 1‖ ≥ 4‖x‖`. -/
theorem four_mul_nint_le_norm_e_sub_one (x : ℝ) : 4 * nint x ≤ ‖e x - 1‖ := by
  rw [norm_e_sub_one]
  have := two_mul_nint_le_abs_sin_pi x
  linarith

/-! ### Telescoping over an integer interval -/

theorem sum_Icc_int_succ_top {M : Type*} [AddCommMonoid M] (f : ℤ → M) {lo hi : ℤ}
    (h : lo ≤ hi + 1) :
    ∑ n ∈ Finset.Icc lo (hi + 1), f n = ∑ n ∈ Finset.Icc lo hi, f n + f (hi + 1) := by
  rw [← Finset.insert_Icc_right_eq_Icc_add_one h, Finset.sum_insert (by simp), add_comm]

/-- Telescoping: `∑_{n=lo}^{hi} (g(n+1) - g(n)) = g(hi+1) - g(lo)`. -/
theorem telescope_Icc (g : ℤ → ℂ) (lo hi : ℤ) (h : lo ≤ hi) :
    ∑ n ∈ Finset.Icc lo hi, (g (n + 1) - g n) = g (hi + 1) - g lo := by
  induction hi, h using Int.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]
  | succ n hn ih =>
    have hstep := sum_Icc_int_succ_top (M := ℂ) (fun k : ℤ => g (k + 1) - g k) (lo := lo) (hi := n)
      (by linarith : lo ≤ n + 1)
    rw [hstep, ih]
    ring

/-! ### The geometric-series bound -/

theorem geom_Icc (ψ : ℝ) (lo hi : ℤ) (h : lo ≤ hi) :
    (e ψ - 1) * ∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)
      = e (((hi + 1 : ℤ) : ℝ) * ψ) - e ((lo : ℝ) * ψ) := by
  have hmul : ∀ n : ℤ, (e ψ - 1) * e ((n : ℝ) * ψ)
      = e (((n + 1 : ℤ) : ℝ) * ψ) - e ((n : ℝ) * ψ) := by
    intro n
    have harg : (((n + 1 : ℤ)) : ℝ) * ψ = (n : ℝ) * ψ + ψ := by push_cast; ring
    rw [harg, e_add]; ring
  rw [Finset.mul_sum]
  simp only [hmul]
  exact telescope_Icc (fun n => e ((n : ℝ) * ψ)) lo hi h

/-- Lemma 3, sharp form: the second bound with the true constant `1/(2‖ψ‖)`. -/
theorem lemma3_Icc_sharp (ψ : ℝ) (hψ : nint ψ ≠ 0) (lo hi : ℤ) (h : lo ≤ hi) :
    ‖∑ n ∈ Finset.Icc lo hi, e (n * ψ)‖ ≤ 1 / (2 * nint ψ) := by
  have hkey := congrArg (fun z : ℂ => ‖z‖) (geom_Icc ψ lo hi h)
  simp only [norm_mul, norm_e_sub_one] at hkey
  have hb : ‖e ψ - 1‖ * ‖∑ n ∈ Finset.Icc lo hi, e (n * ψ)‖ ≤ 2 := by
    rw [norm_e_sub_one, hkey]
    calc ‖e (((hi + 1 : ℤ) : ℝ) * ψ) - e ((lo : ℝ) * ψ)‖
        ≤ ‖e (((hi + 1 : ℤ) : ℝ) * ψ)‖ + ‖e ((lo : ℝ) * ψ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e, norm_e]; norm_num
  have hpos : 0 < nint ψ := lt_of_le_of_ne (nint_nonneg ψ) (Ne.symm hψ)
  have h4 : 4 * nint ψ ≤ ‖e ψ - 1‖ := four_mul_nint_le_norm_e_sub_one ψ
  have h5 : 4 * nint ψ * ‖∑ n ∈ Finset.Icc lo hi, e (n * ψ)‖ ≤ 2 :=
    (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans hb
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * nint ψ)]
  nlinarith [h5]

/-- The trivial (cardinality) bound for any finite set of integers. -/
theorem geom_norm_le_card (ψ : ℝ) (s : Finset ℤ) :
    ‖∑ n ∈ s, e (n * ψ)‖ ≤ (s.card : ℝ) := by
  calc ‖∑ n ∈ s, e (n * ψ)‖ ≤ ∑ n ∈ s, ‖e (n * ψ)‖ := norm_sum_le _ _
    _ = (s.card : ℝ) := by simp [norm_e]

/-- **Lemma 3** of the paper, in the form `min(|I|, 1/‖ψ‖)`, for `I = Finset.Icc lo hi`. -/
theorem lemma3_Icc (ψ : ℝ) (hψ : nint ψ ≠ 0) (lo hi : ℤ) (h : lo ≤ hi) :
    ‖∑ n ∈ Finset.Icc lo hi, e (n * ψ)‖ ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / nint ψ) := by
  refine le_min (geom_norm_le_card ψ _) ((lemma3_Icc_sharp ψ hψ lo hi h).trans ?_)
  have hpos : 0 < nint ψ := lt_of_le_of_ne (nint_nonneg ψ) (Ne.symm hψ)
  exact one_div_le_one_div_of_le hpos (by linarith)

/-- **Lemma 3 with an integer multiplier**: `‖∑_{n ∈ I} e(n n₀ ψ)‖ ≤ min(|I|, 1/‖n₀ψ‖)`.
This is the form used in step (e) of the paper, where the sum over `a` carries the
multiplier `n₀ = r(b-c)`. -/
theorem lemma3_Icc_mul (ψ : ℝ) (n₀ : ℤ) (hψ : nint ((n₀ : ℝ) * ψ) ≠ 0) (lo hi : ℤ)
    (h : lo ≤ hi) :
    ‖∑ n ∈ Finset.Icc lo hi, e ((n * n₀ : ℤ) * ψ)‖
      ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / nint ((n₀ : ℝ) * ψ)) := by
  have hcongr : ∀ n : ℤ, e ((n * n₀ : ℤ) * ψ) = e ((n : ℝ) * ((n₀ : ℝ) * ψ)) := by
    intro n; congr 1; push_cast; ring
  simp only [hcongr]
  exact lemma3_Icc ((n₀ : ℝ) * ψ) hψ lo hi h

/-- For irrational `ψ` and `n₀ ≠ 0`, `‖n₀ψ‖ ≠ 0`: the hypothesis of `lemma3_Icc_mul` is
automatic in the application of the paper. -/
theorem nint_intCast_mul_ne_zero {ψ : ℝ} (h : Irrational ψ) (n₀ : ℤ) (hn : n₀ ≠ 0) :
    nint ((n₀ : ℝ) * ψ) ≠ 0 := by
  intro h0
  rw [nint_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  refine h ⟨(m : ℚ) / (n₀ : ℚ), ?_⟩
  have hn' : (n₀ : ℝ) ≠ 0 := by exact_mod_cast hn
  have hcast : (((m : ℚ) / (n₀ : ℚ) : ℚ) : ℝ) = (m : ℝ) / (n₀ : ℝ) := by push_cast; ring
  rw [hcast, div_eq_iff hn']
  rw [mul_comm]
  exact hm.symm



/-- **Lemma 3 for `Icc lo hi` with one point removed** — the shape needed after imposing
the condition `a ≠ d` of step (e) of the paper.  The price for removing the single point
`d` is a factor `2`. -/
theorem lemma3_Icc_erase (ψ : ℝ) (hψ : nint ψ ≠ 0) (lo hi : ℤ) (h : lo ≤ hi) (d : ℤ) :
    ‖∑ n ∈ (Finset.Icc lo hi).erase d, e (n * ψ)‖
      ≤ 2 * min ((Finset.Icc lo hi).card : ℝ) (1 / nint ψ) := by
  have hpos : 0 < nint ψ := lt_of_le_of_ne (nint_nonneg ψ) (Ne.symm hψ)
  have hhalf : (1 : ℝ) ≤ 1 / (2 * nint ψ) := by
    rw [le_div_iff₀ (by positivity)]
    have := nint_le_half ψ; linarith
  have hcard1 : (1 : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
    have : 0 < (Finset.Icc lo hi).card :=
      Finset.card_pos.mpr ⟨lo, by simp [h]⟩
    exact_mod_cast this
  have hmin1 : (1 : ℝ) ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / (2 * nint ψ)) :=
    le_min hcard1 hhalf
  have hmono : min ((Finset.Icc lo hi).card : ℝ) (1 / (2 * nint ψ))
      ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / nint ψ) :=
    min_le_min_left _ (one_div_le_one_div_of_le hpos (by linarith))
  -- the sum with the point `d` removed
  have hmain : ‖∑ n ∈ (Finset.Icc lo hi).erase d, e (n * ψ)‖
      ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / (2 * nint ψ)) + 1 := by
    by_cases hd : d ∈ Finset.Icc lo hi
    · have hsplit : (∑ x ∈ (Finset.Icc lo hi).erase d, e (x * ψ)) + e (d * ψ)
          = ∑ x ∈ Finset.Icc lo hi, e (x * ψ) := Finset.sum_erase_add _ _ hd
      have hsmall : ‖∑ x ∈ (Finset.Icc lo hi).erase d, e (x * ψ)‖
          ≤ ‖∑ x ∈ Finset.Icc lo hi, e (x * ψ)‖ + 1 := by
        calc ‖∑ x ∈ (Finset.Icc lo hi).erase d, e (x * ψ)‖
            = ‖(∑ x ∈ Finset.Icc lo hi, e (x * ψ)) - e (d * ψ)‖ := by rw [← hsplit]; abel_nf
          _ ≤ ‖∑ x ∈ Finset.Icc lo hi, e (x * ψ)‖ + ‖e (d * ψ)‖ := norm_sub_le _ _
          _ = ‖∑ x ∈ Finset.Icc lo hi, e (x * ψ)‖ + 1 := by rw [norm_e]
      refine hsmall.trans ?_
      have := lemma3_Icc_sharp ψ hψ lo hi h
      have h2 : ‖∑ x ∈ Finset.Icc lo hi, e (x * ψ)‖ ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / (2 * nint ψ)) :=
        le_min (geom_norm_le_card ψ _) this
      linarith
    · rw [Finset.erase_eq_of_notMem hd]
      have := lemma3_Icc_sharp ψ hψ lo hi h
      have h2 : ‖∑ x ∈ Finset.Icc lo hi, e (x * ψ)‖
          ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / (2 * nint ψ)) :=
        le_min (geom_norm_le_card ψ _) this
      linarith
  calc ‖∑ n ∈ (Finset.Icc lo hi).erase d, e (n * ψ)‖
      ≤ min ((Finset.Icc lo hi).card : ℝ) (1 / (2 * nint ψ)) + 1 := hmain
    _ ≤ 2 * min ((Finset.Icc lo hi).card : ℝ) (1 / (2 * nint ψ)) := by linarith
    _ ≤ 2 * min ((Finset.Icc lo hi).card : ℝ) (1 / nint ψ) := by linarith


/-- The dyadic window `[A, 2A) ∩ ℤ = {A, …, 2A-1}` has exactly `A` elements. -/
theorem card_Icc_dyadic (A : ℕ) :
    (Finset.Icc (A : ℤ) (2 * (A : ℤ) - 1)).card = A := by
  rw [← Finset.Ico_add_one_right_eq_Icc (a := (A : ℤ)) (b := 2 * (A : ℤ) - 1)]
  rw [Int.card_Ico]
  have : (2 * (A : ℤ) - 1 + 1 - (A : ℤ)) = (A : ℤ) := by ring
  rw [this]
  exact Int.toNat_natCast A

/-- **Lemma 3 with `a ≠ d` and an abstract cardinality bound.** -/
theorem lemma3_erase_of_card {ψ : ℝ} (hψ : nint ψ ≠ 0) {L U : ℤ} (h : L ≤ U) (d : ℤ) {K : ℝ}
    (hK : ((Finset.Icc L U).card : ℝ) ≤ K) :
    ‖∑ n ∈ (Finset.Icc L U).erase d, e ((n : ℝ) * ψ)‖ ≤ 2 * min K (1 / nint ψ) := by
  refine (lemma3_Icc_erase ψ hψ L U h d).trans ?_
  have hmono := min_le_min_right (1 / nint ψ) hK
  linarith

/-- **Step (e) of the paper, isolated.** If `A ≥ 1` and the set of `a` over which one sums
lies in the dyadic window `[A, 2A)` (i.e. `Icc L U ⊆ Icc A (2A-1)`), then after removing the
single excluded value `a = d` the exponential sum obeys
`‖∑‖ ≤ 2 min(A, 1/‖ψ‖)`.
This is exactly the input needed for step (e): take `L = A`,
`U = 2A-1` intersected with the proportionality interval, and `ψ = r(b-c)α`;
then `∑_{a≠d} e(α r(b-c) a)` is bounded by `2 min(A, 1/‖r(b-c)α‖)`. -/
theorem lemma3_dyadic_erase {ψ : ℝ} (hψ : nint ψ ≠ 0) (A : ℕ) {L U : ℤ}
    (h : L ≤ U) (d : ℤ) (hsub : Finset.Icc L U ⊆ Finset.Icc (A : ℤ) (2 * (A : ℤ) - 1)) :
    ‖∑ n ∈ (Finset.Icc L U).erase d, e ((n : ℝ) * ψ)‖ ≤ 2 * min (A : ℝ) (1 / nint ψ) := by
  refine lemma3_erase_of_card hψ h d ?_
  have hc : (Finset.Icc L U).card ≤ A := by
    rw [← card_Icc_dyadic A]
    exact Finset.card_le_card hsub
  exact_mod_cast hc


/-! ### Interoperability lemmas about `nint` and `e` -/

theorem nint_eq_dist (x : ℝ) : nint x = dist x (round x) := by
  rw [dist_eq_norm, Real.norm_eq_abs, nint]

theorem nint_eq_fract_min (x : ℝ) : nint x = min (Int.fract x) (1 - Int.fract x) :=
  abs_sub_round_eq_min x

theorem nint_pos_iff {x : ℝ} : 0 < nint x ↔ ∀ n : ℤ, x ≠ n := by
  constructor
  · intro h n hn
    have h0 : nint x = 0 := nint_eq_zero_iff.mpr ⟨n, hn⟩
    linarith
  · rintro h
    refine lt_of_le_of_ne (nint_nonneg x) ?_
    intro h0
    obtain ⟨n, hn⟩ := nint_eq_zero_iff.mp h0.symm
    exact h n hn

theorem nint_add_intCast (x : ℝ) (n : ℤ) : nint (x + n) = nint x := by
  simp only [nint, round_add_intCast]
  congr 1
  push_cast
  ring

theorem nint_neg (x : ℝ) : nint (-x) = nint x := by
  refine le_antisymm ?_ ?_
  · have h := nint_le_abs_sub_intCast (-x) (-round x)
    rwa [show ((-x : ℝ) - ((-round x : ℤ) : ℝ)) = -(x - (round x : ℝ)) by push_cast; ring,
      abs_neg] at h
  · have h := nint_le_abs_sub_intCast x (-round (-x))
    rw [show (x - ((-round (-x) : ℤ) : ℝ)) = -((-x) - (round (-x) : ℝ)) by push_cast; ring,
      abs_neg] at h
    exact h

/-- `‖x‖ ≤ ε` iff `x` is within `ε` of some integer. -/
theorem nint_le_iff_exists {x : ℝ} {ε : ℝ} :
    nint x ≤ ε ↔ ∃ n : ℤ, |x - (n : ℝ)| ≤ ε := by
  constructor
  · intro h; exact ⟨round x, h⟩
  · rintro ⟨n, hn⟩; exact (nint_le_abs_sub_intCast x n).trans hn

theorem e_one : e 1 = 1 := by
  unfold e
  have : (2 * Real.pi * (1:ℝ) : ℝ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

/-- `e` is `1`-periodic. -/
theorem e_add_intCast (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add]
  have hn : e (n : ℝ) = 1 := by
    have h := e_int_mul 1 n
    rw [mul_one] at h
    rw [h, e_one, one_zpow]
  rw [hn, mul_one]


/-! ### Step (e) of the paper: the set of admissible `a` is an interval minus one point -/

/-- **The crux of step (e).**  Fix `t > 0` (in the application `t = r²bcd`) and `N`.
The set of integers `a` lying in the dyadic window `[A, 2A)` and satisfying the
proportionality constraint `N ≤ t·a < 2N` is exactly the integer interval
`[max A ⌈N/t⌉, min (2A-1) (⌈2N/t⌉-1)]`.

In particular the admissible `a` form a *single* integer interval (and after excluding
`a = d` they form at most two), each piece of length at most `A`. -/
theorem aSet_eq_Icc (t : ℝ) (ht : 0 < t) (A : ℕ) (N : ℝ) (a : ℤ) :
    ((A : ℤ) ≤ a ∧ a ≤ 2 * (A : ℤ) - 1 ∧ N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)
      ↔ (max (A : ℤ) ⌈N / t⌉ ≤ a ∧ a ≤ min (2 * (A : ℤ) - 1) (⌈2 * N / t⌉ - 1)) := by
  have h1 : (⌈N / t⌉ ≤ a) ↔ (N ≤ t * (a : ℝ)) := by
    rw [Int.ceil_le, div_le_iff₀ ht]
    constructor <;> intro h <;> linarith
  have h2 : (a ≤ ⌈2 * N / t⌉ - 1) ↔ (t * (a : ℝ) < 2 * N) := by
    have step1 : (a ≤ ⌈2 * N / t⌉ - 1) ↔ (a < ⌈2 * N / t⌉) := by omega
    rw [step1, Int.lt_ceil, lt_div_iff₀ ht]
    constructor <;> intro h <;> linarith
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hA, hB, hN, hM⟩
    exact ⟨⟨hA, h1.mpr hN⟩, hB, h2.mpr hM⟩
  · rintro ⟨⟨hA, hN⟩, hB, hM⟩
    exact ⟨hA, hB, h1.mp hN, h2.mp hM⟩

/-- `aSet_eq_Icc`, phrased as membership in the integer interval. -/
theorem aSet_eq_Icc_mem (t : ℝ) (ht : 0 < t) (A : ℕ) (N : ℝ) (a : ℤ) :
    ((A : ℤ) ≤ a ∧ a ≤ 2 * (A : ℤ) - 1 ∧ N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)
      ↔ a ∈ Finset.Icc (max (A : ℤ) ⌈N / t⌉) (min (2 * (A : ℤ) - 1) (⌈2 * N / t⌉ - 1)) := by
  rw [Finset.mem_Icc]
  exact aSet_eq_Icc t ht A N a

/-- **Step (e) of the paper.**  For a fixed `t > 0`, `N`, dyadic length `A`, an excluded
value `d`, and any frequency `ψ` with `‖ψ‖ ≠ 0`, the sum of `e(aψ)` over the admissible `a`,
i.e. over `a ∈ [A, 2A)` with `N ≤ ta < 2N` and `a ≠ d`, satisfies
```
‖∑_{a} e(aψ)‖ ≤ 2 min(A, 1/‖ψ‖).
```
(Apply with `ψ = r(b-c)α`: then `e(aψ) = e(α r (b-c) a)`, and `‖ψ‖ ≠ 0` holds because `α`
is irrational and `r(b-c) ≠ 0`.) -/
theorem sum_admissible_le (ψ : ℝ) (hψ : nint ψ ≠ 0) (A : ℕ) (N t : ℝ) (ht : 0 < t)
    (d : ℤ) :
    ‖∑ a ∈ ((Finset.Icc (A : ℤ) (2 * (A : ℤ) - 1)).filter
              (fun a : ℤ => N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)).erase d,
        e ((a : ℝ) * ψ)‖
      ≤ 2 * min (A : ℝ) (1 / nint ψ) := by
  have hset : (Finset.Icc (A : ℤ) (2 * (A : ℤ) - 1)).filter
        (fun a : ℤ => N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)
      = Finset.Icc (max (A : ℤ) ⌈N / t⌉) (min (2 * (A : ℤ) - 1) (⌈2 * N / t⌉ - 1)) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hA, hB⟩, hN, hM⟩
      exact (aSet_eq_Icc t ht A N a).mp ⟨hA, hB, hN, hM⟩
    · intro h
      obtain ⟨hA, hB, hN, hM⟩ := (aSet_eq_Icc t ht A N a).mpr h
      exact ⟨⟨hA, hB⟩, hN, hM⟩
  rw [hset]
  set L : ℤ := max (A : ℤ) ⌈N / t⌉
  set U : ℤ := min (2 * (A : ℤ) - 1) (⌈2 * N / t⌉ - 1) with hU
  by_cases hLU : L ≤ U
  · refine lemma3_dyadic_erase hψ A (L := L) (U := U) hLU d ?_
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    exact ⟨(le_max_left _ _).trans ha.1, ha.2.trans (min_le_left _ _)⟩
  · rw [Finset.Icc_eq_empty_iff.mpr hLU, Finset.erase_empty, Finset.sum_empty, norm_zero]
    refine mul_nonneg (by norm_num) (le_min (Nat.cast_nonneg A) ?_)
    exact div_nonneg zero_le_one (nint_nonneg ψ)


/-- **Step (e) with the paper's actual summand `e(α r (a-d)(b-c))`.**
With `ψ = r(b-c)α` the summand `e((a-d)ψ)` factors as `e(-dψ)·e(aψ)`, so the `a ≠ d`
version of Lemma 3 (`sum_admissible_le`) applies directly and gives
`‖∑_{a≠d} e((a-d)ψ)‖ ≤ 2 min(A, 1/‖ψ‖)`. -/
theorem sum_admissible_shift_le (ψ : ℝ) (hψ : nint ψ ≠ 0) (A : ℕ) (N t : ℝ) (ht : 0 < t)
    (d : ℤ) :
    ‖∑ a ∈ ((Finset.Icc (A : ℤ) (2 * (A : ℤ) - 1)).filter
              (fun a : ℤ => N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)).erase d,
        e (((a : ℝ) - (d : ℝ)) * ψ)‖
      ≤ 2 * min (A : ℝ) (1 / nint ψ) := by
  have h1 : ∀ a : ℤ, e (((a : ℝ) - (d : ℝ)) * ψ) = e (-(d : ℝ) * ψ) * e ((a : ℝ) * ψ) := by
    intro a
    rw [← e_add]
    congr 1
    ring
  have h2 : ∑ a ∈ ((Finset.Icc (A : ℤ) (2 * (A : ℤ) - 1)).filter
              (fun a : ℤ => N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)).erase d,
          e (((a : ℝ) - (d : ℝ)) * ψ)
      = e (-(d : ℝ) * ψ) * ∑ a ∈ ((Finset.Icc (A : ℤ) (2 * (A : ℤ) - 1)).filter
              (fun a : ℤ => N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)).erase d,
          e ((a : ℝ) * ψ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => h1 a)
  rw [h2, norm_mul, norm_e, one_mul]
  exact sum_admissible_le ψ hψ A N t ht d

end HurwitzLemma3


/-!
# The Möbius-inversion / reindexing step in the proof of Proposition 1

With
`F(N,α) = ∑_{m₁m₂=n₁n₂∼N, m₁+m₂≠n₁+n₂} e(α(m₁+m₂-n₁-n₂))`, Lemma 5
(parametrisation `m₁=ab, n₁=ac, m₂=cd, n₂=bd`, `(b,c)=1`) turns `F` into a sum over
quadruples `(a,b,c,d)` of positive integers with `(b,c)=1`, `abcd ∈ [N,2N)`, `a≠d`, `b≠c`,
and then Möbius inversion in the coprimality condition gives

  `F(N,α) = ∑_{r ≤ √(2N)} μ(r) ∑_{abcd ∼ N/r², a≠d, b≠c} e(α r (a-d)(b-c))`.

This file proves that identity, in the stronger form where `e(α ·) : ℤ → ℂ` is replaced by
an *arbitrary* function `f : ℤ → ℂ` (so the statement is purely about the index sets and
the Möbius function).  Both sides are written as sums over the box `Icc 1 (2*N)⁴`, which
loses nothing: every quadruple satisfying the product condition has all coordinates `< 2N`.

The mathematical content is
* `∑_{d ∣ n} μ d = [n = 1]`  (`sum_moebius_divisors`),
* hence `[gcd(b,c) = 1] = ∑_{r ∣ gcd(b,c)} μ r`  (`coprime_indicator`),
* and the change of variables `(b,c) ↦ (r b, r c)`, i.e.
  `∑_{r ∣ b, b ≤ M} G b = ∑_{b' ≤ M} G (r b')` for `G` vanishing above `M`
  (`sum_Icc_dvd_mul`).

The main theorem is `Hurwitz.Fsum_eq_Gsum`.
-/

open Finset
open scoped ArithmeticFunction.Moebius

set_option maxHeartbeats 2000000

namespace Hurwitz

/-! ## 1. The Möbius function summed over divisors -/

/-- `∑_{d ∣ n} μ d = [n = 1]`. -/
theorem sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst h
    simp
  · have key : ∀ m : ℕ, 0 < m → ∑ x ∈ m.divisorsAntidiagonal,
        (μ x.1 : ℂ) * (if x.2 = 1 then (1 : ℂ) else 0) = (μ m : ℂ) := by
      intro m hm
      rw [Finset.sum_eq_single (m, 1)]
      · simp
      · intro x hx hxne
        have hprod : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx2 : x.2 ≠ 1 := by
          intro h
          exact hxne (Prod.ext (by rw [← hprod, h, mul_one]) h)
        rw [if_neg hx2]
        exact mul_zero _
      · intro hmem
        exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hm.ne'⟩) hmem
    exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ) (f := fun n => (μ n : ℂ))
      (g := fun n => if n = 1 then (1 : ℂ) else 0)).mpr key n hn

/-- The coprimality indicator as a Möbius sum over the divisors of the gcd. -/
theorem coprime_indicator (b c : ℕ) :
    (if Nat.Coprime b c then (1 : ℂ) else 0) = ∑ r ∈ (Nat.gcd b c).divisors, (μ r : ℂ) := by
  by_cases h : Nat.Coprime b c
  · rw [if_pos h, Nat.coprime_iff_gcd_eq_one.mp h, sum_moebius_divisors, if_pos rfl]
  · rw [if_neg h, sum_moebius_divisors,
      if_neg (fun hg => h (Nat.coprime_iff_gcd_eq_one.mpr hg))]

/-! ## 2. Sums over multiples -/

/-- **Summation over multiples.**  If `G` vanishes above `M`, then summing `G` over the
multiples of `r` in `Icc 1 M` is the same as summing `G (r * b')` over `b' ∈ Icc 1 M`. -/
theorem sum_Icc_dvd_mul (M r : ℕ) (hr : 1 ≤ r) (G : ℕ → ℂ) (hG : ∀ b, M < b → G b = 0) :
    ∑ b ∈ Icc 1 M, (if r ∣ b then G b else 0) = ∑ b' ∈ Icc 1 M, G (r * b') := by
  classical
  have hr0 : 0 < r := hr
  have himg : (Icc 1 M).filter (fun b => r ∣ b) = (Icc 1 (M / r)).image (fun b' => r * b') := by
    ext b
    simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨hb1, hbM⟩, hdvd⟩
      exact ⟨b / r, ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr0,
        Nat.div_le_div_right hbM⟩, Nat.mul_div_cancel' hdvd⟩⟩
    · rintro ⟨b', ⟨⟨hb'1, hb'M⟩, rfl⟩⟩
      have hpos : 0 < r * b' := by positivity
      refine ⟨⟨by omega, ?_⟩, dvd_mul_right r b'⟩
      calc r * b' ≤ r * (M / r) := Nat.mul_le_mul_left r hb'M
        _ ≤ M := Nat.mul_div_le M r
  have hsum : ∑ b ∈ (Icc 1 (M / r)).image (fun b' => r * b'), G b
      = ∑ b' ∈ Icc 1 (M / r), G (r * b') :=
    Finset.sum_image (fun x _ y _ hxy => Nat.mul_left_cancel hr0 hxy)
  rw [← Finset.sum_filter, himg, hsum]
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    simp only [mem_Icc] at hx ⊢
    exact ⟨hx.1, le_trans hx.2 (Nat.div_le_self M r)⟩
  · intro x hxM hxnot
    refine hG (r * x) ?_
    have hx1 : 1 ≤ x := (mem_Icc.mp hxM).1
    have hxle : ¬ (x ≤ M / r) := fun h => hxnot (mem_Icc.mpr ⟨hx1, h⟩)
    have hlt : M / r < x := by omega
    have hlt2 : M < x * r := (Nat.div_lt_iff_lt_mul hr0).mp hlt
    have hlt3 : M < r * x := by rwa [Nat.mul_comm] at hlt2
    exact hlt3

/-! ## 3. The two sums -/

/-- `m` lies in the dyadic interval `[N, 2N)`. -/
def inShell (N m : ℕ) : Prop := N ≤ m ∧ m < 2 * N

instance (N m : ℕ) : Decidable (inShell N m) := by unfold inShell; infer_instance

/-- Weight of the quadruple `(a,b,c,d)` in the reduced (parametrised) sum, with
`e(α ·)` replaced by an arbitrary `f : ℤ → ℂ`. -/
def T (N : ℕ) (f : ℤ → ℂ) (a b c d : ℕ) : ℂ :=
  if a ≠ d ∧ b ≠ c ∧ inShell N (a * b * c * d) then
    f (((a : ℤ) - d) * ((b : ℤ) - c)) else 0

/-- Weight of `(a,b,c,d)` after the change of variables: the parameter `r` is multiplied
back in, `(a,b,c,d) ↦ e(α r (a-d)(b-c))` with `r² abcd` in place of `abcd`. -/
def T' (N : ℕ) (f : ℤ → ℂ) (r a b c d : ℕ) : ℂ :=
  if a ≠ d ∧ b ≠ c ∧ inShell N (r ^ 2 * (a * b * c * d)) then
    f ((r : ℤ) * (((a : ℤ) - d) * ((b : ℤ) - c))) else 0

/-- The left-hand side: the sum over the parametrising quadruples with `(b,c) = 1`. -/
noncomputable def Fsum (N : ℕ) (f : ℤ → ℂ) : ℂ :=
  ∑ a ∈ Icc 1 (2 * N), ∑ b ∈ Icc 1 (2 * N), ∑ c ∈ Icc 1 (2 * N), ∑ d ∈ Icc 1 (2 * N),
    if Nat.Coprime b c ∧ a ≠ d ∧ b ≠ c ∧ inShell N (a * b * c * d) then
      f (((a : ℤ) - d) * ((b : ℤ) - c)) else 0

/-- The right-hand side of (3): Möbius inversion in the coprimality condition followed by
the change of variables `(a,b,c,d) ↦ (ra, rb, rc, rd)`. -/
noncomputable def Gsum (N : ℕ) (f : ℤ → ℂ) : ℂ :=
  ∑ r ∈ Icc 1 (Nat.sqrt (2 * N)), (μ r : ℂ) *
    ∑ a ∈ Icc 1 (2 * N), ∑ b ∈ Icc 1 (2 * N), ∑ c ∈ Icc 1 (2 * N), ∑ d ∈ Icc 1 (2 * N),
      T' N f r a b c d

/-! ## 4. Elementary monotonicity lemmas -/

theorem one_le_prod_four {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    1 ≤ a * b * c * d := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have : 0 < a * b * c * d := by positivity
  omega

/-- `T` vanishes as soon as the product of the four coordinates exceeds `2N`. -/
theorem T_eq_zero_of_prod (N : ℕ) (f : ℤ → ℂ) {a b c d : ℕ} (h : 2 * N < a * b * c * d) :
    T N f a b c d = 0 := by
  unfold T inShell
  rw [if_neg]
  omega

/-- The weight `T` vanishes once the second coordinate exceeds `2N`. -/
theorem T_eq_zero_of_gt (N : ℕ) (f : ℤ → ℂ) {a b c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (hb : 2 * N < b) : T N f a b c d = 0 := by
  refine T_eq_zero_of_prod N f ?_
  have h1 : 1 ≤ a * c * d := by
    have h0 : 0 < a * c * d := by
      have ha0 : 0 < a := by omega
      have hc0 : 0 < c := by omega
      have hd0 : 0 < d := by omega
      positivity
    omega
  calc 2 * N < b := hb
    _ = b * 1 := (mul_one b).symm
    _ ≤ b * (a * c * d) := Nat.mul_le_mul_left b h1
    _ = a * b * c * d := by ring

/-- The weight `T` vanishes once the third coordinate exceeds `2N`. -/
theorem T_eq_zero_of_gt_c (N : ℕ) (f : ℤ → ℂ) {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (hc : 2 * N < c) : T N f a b c d = 0 := by
  refine T_eq_zero_of_prod N f ?_
  have h1 : 1 ≤ a * b * d := by
    have h0 : 0 < a * b * d := by
      have ha0 : 0 < a := by omega
      have hb0 : 0 < b := by omega
      have hd0 : 0 < d := by omega
      positivity
    omega
  calc 2 * N < c := hc
    _ = 1 * 1 * c * 1 := by ring
    _ ≤ a * b * c * d := by gcongr

/-- The weight `T'` vanishes once `r` exceeds `√(2N)`. -/
theorem T'_eq_zero_of_sqrt_lt (N : ℕ) (f : ℤ → ℂ) {r a b c d : ℕ} (hr : Nat.sqrt (2 * N) < r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) : T' N f r a b c d = 0 := by
  unfold T' inShell
  have hr2 : 2 * N < r ^ 2 := by
    have h1 : Nat.sqrt (2 * N) + 1 ≤ r := by omega
    calc 2 * N < (Nat.sqrt (2 * N) + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * N)
      _ ≤ r ^ 2 := Nat.pow_le_pow_left h1 2
  have h4 : 1 ≤ a * b * c * d := one_le_prod_four ha hb hc hd
  have : 2 * N < r ^ 2 * (a * b * c * d) := by
    calc 2 * N < r ^ 2 := hr2
      _ ≤ r ^ 2 * (a * b * c * d) := Nat.le_mul_of_pos_right _ (by omega)
  rw [if_neg]
  omega

/-! ## 5. Rescaling a single weight -/

/-- The rescaling identity for the weights: `T` at `(a, rb, rc, d)` is `T'` at `r,(a,b,c,d)`. -/
theorem T_rescale (N : ℕ) (f : ℤ → ℂ) {r : ℕ} (hr : 1 ≤ r) (a b c d : ℕ) :
    T N f a (r * b) (r * c) d = T' N f r a b c d := by
  unfold T T'
  have hprod : a * (r * b) * (r * c) * d = r ^ 2 * (a * b * c * d) := by ring
  have hbc : (r * b ≠ r * c) ↔ (b ≠ c) := by
    constructor
    · intro h he; exact h (by rw [he])
    · intro h he; exact h (Nat.mul_left_cancel (by omega) he)
  rw [hprod]
  simp only [hbc]
  by_cases hcon : a ≠ d ∧ b ≠ c ∧ inShell N (r ^ 2 * (a * b * c * d))
  · rw [if_pos hcon, if_pos hcon]
    congr 1
    push_cast
    ring
  · rw [if_neg hcon, if_neg hcon]

/-! ## 6. Combinatorial helpers for the nested sums -/

/-- Move the innermost sum past four nested sums. -/
theorem sum_comm_five (s t : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, ∑ r ∈ t, F a b c d r
      = ∑ r ∈ t, ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, F a b c d r := by
  rw [show (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, ∑ r ∈ t, F a b c d r)
      = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ r ∈ t, ∑ d ∈ s, F a b c d r from
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => Finset.sum_comm]
  rw [show (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ r ∈ t, ∑ d ∈ s, F a b c d r)
      = ∑ a ∈ s, ∑ b ∈ s, ∑ r ∈ t, ∑ c ∈ s, ∑ d ∈ s, F a b c d r from
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => Finset.sum_comm]
  rw [show (∑ a ∈ s, ∑ b ∈ s, ∑ r ∈ t, ∑ c ∈ s, ∑ d ∈ s, F a b c d r)
      = ∑ a ∈ s, ∑ r ∈ t, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, F a b c d r from
    sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- Pull a constant out of four nested sums. -/
theorem mul_sum_four (s : Finset ℕ) (c₀ : ℂ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    c₀ * (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, g a b c d)
      = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, c₀ * g a b c d := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

/-! ## 7. The main identity -/

/-- The coprimality indicator as a sum over `Icc 1 M` of `μ` on the common divisors. -/
theorem sum_divisors_gcd {M b c : ℕ} (hb : b ∈ Icc 1 M) (hc : c ∈ Icc 1 M) (g : ℕ → ℂ) :
    ∑ r ∈ (Nat.gcd b c).divisors, g r = ∑ r ∈ Icc 1 M, (if r ∣ b ∧ r ∣ c then g r else 0) := by
  have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
  have hbM : b ≤ M := (mem_Icc.mp hb).2
  have hgle : Nat.gcd b c ≤ M := le_trans (Nat.gcd_le_left c (by omega)) hbM
  have hb0 : 0 < b := by omega
  have hg0 : 0 < Nat.gcd b c := Nat.gcd_pos_of_pos_left c hb0
  have hset : (Icc 1 M).filter (fun r => r ∣ b ∧ r ∣ c) = (Nat.gcd b c).divisors := by
    ext r
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hr1, hrM⟩, h1, h2⟩
      exact ⟨Nat.dvd_gcd h1 h2, by omega⟩
    · rintro ⟨hdvd, hne⟩
      have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hdvd hg0
      have hle : r ≤ Nat.gcd b c := Nat.le_of_dvd hg0 hdvd
      exact ⟨⟨by omega, by omega⟩, Nat.dvd_gcd_iff.mp hdvd⟩
  rw [← Finset.sum_filter, hset]

/-- The main identity: the Möbius inversion / change of variables step (3) of the paper. -/
theorem Fsum_eq_Gsum (N : ℕ) (f : ℤ → ℂ) : Fsum N f = Gsum N f := by
  classical
  set S := Icc 1 (2 * N) with hS
  -- (A) split off the coprimality condition
  have A : Fsum N f
      = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          (if Nat.Coprime b c then (1 : ℂ) else 0) * T N f a b c d := by
    unfold Fsum
    simp only [hS]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    unfold T
    by_cases h1 : Nat.Coprime b c <;> by_cases h2 : (a ≠ d ∧ b ≠ c ∧ inShell N (a * b * c * d))
    · rw [if_pos (by tauto), if_pos h1, if_pos h2, one_mul]
    · rw [if_neg (by tauto), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (by tauto), if_neg h1, zero_mul]
    · rw [if_neg (by tauto), if_neg h1, zero_mul]
  -- (B) replace the coprimality indicator by a Möbius sum over the divisors of the gcd
  have B : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        (if Nat.Coprime b c then (1 : ℂ) else 0) * T N f a b c d)
      = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          (∑ r ∈ S, if r ∣ b ∧ r ∣ c then (μ r : ℂ) else 0) * T N f a b c d := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
      sum_congr rfl fun d _ => ?_
    rw [coprime_indicator b c]
    congr 1
    exact sum_divisors_gcd hb hc fun r => (μ r : ℂ)
  -- (C) move the `r`-sum out
  have C : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        (∑ r ∈ S, if r ∣ b ∧ r ∣ c then (μ r : ℂ) else 0) * T N f a b c d)
      = ∑ r ∈ S, (μ r : ℂ) * (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          if r ∣ b ∧ r ∣ c then T N f a b c d else 0) := by
    have h1 : ∀ a b c d : ℕ,
        (∑ r ∈ S, if r ∣ b ∧ r ∣ c then (μ r : ℂ) else 0) * T N f a b c d
          = ∑ r ∈ S, if r ∣ b ∧ r ∣ c then (μ r : ℂ) * T N f a b c d else 0 := by
      intro a b c d
      rw [Finset.sum_mul]
      exact sum_congr rfl fun r _ => by split_ifs <;> simp
    simp only [h1]
    rw [sum_comm_five (s := S) (t := S)
      (F := fun a b c d r => if r ∣ b ∧ r ∣ c then (μ r : ℂ) * T N f a b c d else 0)]
    refine sum_congr rfl fun r _ => ?_
    have hin : ∀ a b c d : ℕ,
        (if r ∣ b ∧ r ∣ c then (μ r : ℂ) * T N f a b c d else 0)
          = (μ r : ℂ) * (if r ∣ b ∧ r ∣ c then T N f a b c d else 0) := by
      intro a b c d
      split_ifs <;> simp
    simp only [hin]
    exact (mul_sum_four S (μ r : ℂ) fun a b c d => if r ∣ b ∧ r ∣ c then T N f a b c d else 0).symm
  -- (D) the change of variables `(b,c) ↦ (r b, r c)`
  have D : ∀ r ∈ S,
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, if r ∣ b ∧ r ∣ c then T N f a b c d else 0)
        = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, T' N f r a b c d := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hsplit : ∀ a b c d : ℕ, (if r ∣ b ∧ r ∣ c then T N f a b c d else 0)
        = (if r ∣ b then (if r ∣ c then T N f a b c d else 0) else 0) := by
      intro a b c d
      by_cases h1 : r ∣ b <;> by_cases h2 : r ∣ c <;> simp [h1, h2]
    simp only [hsplit]
    refine sum_congr rfl fun a ha => ?_
    -- the sum over `b`
    have hb : (∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          (if r ∣ b then (if r ∣ c then T N f a b c d else 0) else 0))
        = ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, (if r ∣ c then T N f a (r * b) c d else 0) := by
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have hG : ∀ b, 2 * N < b →
          (∑ c ∈ S, ∑ d ∈ S, (if r ∣ c then T N f a b c d else 0)) = 0 := by
        intro b hb2
        refine sum_eq_zero fun c hc => sum_eq_zero fun d hd => ?_
        rw [T_eq_zero_of_gt N f ha1 (mem_Icc.mp hc).1 (mem_Icc.mp hd).1 hb2]
        simp
      have hiff : (∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
            (if r ∣ b then (if r ∣ c then T N f a b c d else 0) else 0))
          = ∑ b ∈ S, (if r ∣ b then
              (∑ c ∈ S, ∑ d ∈ S, (if r ∣ c then T N f a b c d else 0)) else 0) := by
        refine sum_congr rfl fun b _ => ?_
        by_cases hrb : r ∣ b <;> simp [hrb]
      rw [hiff, sum_Icc_dvd_mul (2 * N) r hr1 _ hG]
    rw [hb]
    refine sum_congr rfl fun b hb' => ?_
    -- the sum over `c`
    have hc : (∑ c ∈ S, ∑ d ∈ S, (if r ∣ c then T N f a (r * b) c d else 0))
        = ∑ c ∈ S, ∑ d ∈ S, T N f a (r * b) (r * c) d := by
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (mem_Icc.mp hb').1
      have hrb1 : 1 ≤ r * b := by
        have hpos : 0 < r * b := by positivity
        omega
      have hG : ∀ c, 2 * N < c → (∑ d ∈ S, T N f a (r * b) c d) = 0 := by
        intro c hc2
        refine sum_eq_zero fun d hd => ?_
        exact T_eq_zero_of_gt_c N f (a := a) (b := r * b) (c := c) (d := d) ha1 hrb1
          (mem_Icc.mp hd).1 hc2
      have hiff : (∑ c ∈ S, ∑ d ∈ S, (if r ∣ c then T N f a (r * b) c d else 0))
          = ∑ c ∈ S, (if r ∣ c then (∑ d ∈ S, T N f a (r * b) c d) else 0) := by
        refine sum_congr rfl fun c _ => ?_
        by_cases hrc : r ∣ c <;> simp [hrc]
      rw [hiff, sum_Icc_dvd_mul (2 * N) r hr1 _ hG]
    rw [hc]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    exact T_rescale N f hr1 a b c d
  -- (E) truncate the `r`-sum at `√(2N)`
  rw [A, B, C]
  refine Eq.trans (Finset.sum_congr rfl fun r hr => by rw [D r hr]) ?_
  unfold Gsum
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1,
      le_trans (mem_Icc.mp hx).2 (Nat.sqrt_le_self (2 * N))⟩
  · intro x hxS hxnot
    have hx1 : 1 ≤ x := (mem_Icc.mp hxS).1
    have hxgt : Nat.sqrt (2 * N) < x := by
      have h : ¬ (x ≤ Nat.sqrt (2 * N)) := fun h => hxnot (mem_Icc.mpr ⟨hx1, h⟩)
      omega
    have hzero : (∑ a ∈ Icc 1 (2 * N), ∑ b ∈ Icc 1 (2 * N), ∑ c ∈ Icc 1 (2 * N),
        ∑ d ∈ Icc 1 (2 * N), T' N f x a b c d) = 0 := by
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => sum_eq_zero fun c hc =>
        sum_eq_zero fun d hd => ?_
      exact T'_eq_zero_of_sqrt_lt N f hxgt (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
        (mem_Icc.mp hc).1 (mem_Icc.mp hd).1
    rw [hzero, mul_zero]

/-! ## 8. Sanity checks / interface to Lemma 5 -/

/-- The parametrisation of Lemma 5 really does produce equal products. -/
theorem lemma5_prod_eq (a b c d : ℕ) : (a * b) * (c * d) = (a * c) * (b * d) := by ring

/-- Lemma 5: `m₁ + m₂ - n₁ - n₂ = (a - d)(b - c)` for `m₁ = ab`, `n₁ = ac`, `m₂ = cd`,
`n₂ = bd`, as integers. -/
theorem lemma5_sum_diff (a b c d : ℕ) :
    ((a * b : ℕ) : ℤ) + ((c * d : ℕ) : ℤ) - ((a * c : ℕ) : ℤ) - ((b * d : ℕ) : ℤ)
      = ((a : ℤ) - d) * ((b : ℤ) - c) := by
  push_cast
  ring

/-- Equation (3) of the paper in its original shape: the additive character
`e(t) = exp(2πit)` specialised at `t = α k`. -/
theorem Fsum_eq_Gsum_exp (N : ℕ) (α : ℝ) :
    Fsum N (fun k => Complex.exp (2 * Real.pi * Complex.I * α * k))
      = Gsum N (fun k => Complex.exp (2 * Real.pi * Complex.I * α * k)) :=
  Fsum_eq_Gsum N _

/-- The hypothesis `(b,c) = 1` is equivalent to `gcd b c = 1` (the exact form in which the
Möbius identity is used). -/
theorem coprime_iff_gcd_one (b c : ℕ) : Nat.Coprime b c ↔ Nat.gcd b c = 1 :=
  Nat.coprime_iff_gcd_eq_one

end Hurwitz

/-
# The `ℓ`-sum / `τ`-counting step of Proposition 1

Paper step (f):  after summing over `a` with Lemma 3, one is left with

  `G ≪ ∑_{r∼R} ∑_{b∼B} ∑_{c∼C} ∑_{d∼D, b≠c} min{A, ‖r(b-c)α‖⁻¹}`

and the claim is that, putting `ℓ = r(b-c)`, this is

  `≪ C·D ∑_{1 ≤ |ℓ| ≪ RB} τ(|ℓ|)·min{A, ‖ℓα‖⁻¹}`.

We prove exactly that.  The two ingredients are:

* `card_fiber_le`:  for a nonzero integer `ℓ`, the set of triples `(r,b,c)` in
  the dyadic boxes with `b ≠ c` and `r(b-c) = ℓ` has cardinality at most
  `C · τ(|ℓ|)` — only `r | ℓ` matters, and then `c` determines `b`;
* `sum_Phi_le`:     the resulting sum bound for an arbitrary nonnegative
  `g : ℤ → ℝ` (a fiberwise-sum bound);
* `ell_sum_bound`, `paper_form`:  the version with `g ℓ = min A ‖ℓα‖⁻¹`,
  including the extra factor `D` from the (free) summation over `d`, in the
  exact shape of the paper.

Note.  The paper says "each `ℓ` arises from at most `τ(|ℓ|)` pairs `(r,b)`".
That is literally false (with `r` fixed, every value of `c` gives a different
`b`); the correct count is `τ(|ℓ|)` possible values of `r`, each of which allows
at most `C` values of `c`, after which `b` is determined.  The factor `C·D`
that the paper uses in step (f) is nevertheless correct, and is what we prove.
-/

open Finset
open scoped Pointwise

namespace EllSum

/-! ## The divisor function on `ℤ` and the distance to the nearest integer -/

/-- `τ(n) = #{d : d ∣ |n|}` for an integer `n` (with `τ 0 = 0`). -/
def tauZ (n : ℤ) : ℕ := n.natAbs.divisors.card

@[simp] lemma tauZ_zero : tauZ 0 = 0 := by
  simp [tauZ]

lemma tauZ_nonneg (n : ℤ) : (0 : ℝ) ≤ tauZ n := by positivity

/-- `‖x‖`: the distance from `x` to the nearest integer. -/
noncomputable def ndist (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma ndist_nonneg (x : ℝ) : 0 ≤ ndist x := abs_nonneg _

@[simp] lemma ndist_zero : ndist 0 = 0 := by
  simp [ndist]

lemma one_div_ndist_nonneg (x : ℝ) : 0 ≤ 1 / ndist x :=
  div_nonneg zero_le_one (ndist_nonneg x)

/-! ## The dyadic boxes and the map `Φ(r,b,c) = r(b-c)` -/

/-- The triples `(r,b,c)` with `r ∈ [R,2R)`, `b ∈ [B,2B)`, `c ∈ [C,2C)`, `b ≠ c`. -/
def triples (R B C : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Ico R (2 * R)) ×ˢ ((Ico B (2 * B)) ×ˢ (Ico C (2 * C)))).filter
    (fun p => p.2.1 ≠ p.2.2)

/-- `Φ(r,b,c) = r (b - c)`, the integer `ℓ` of the paper. -/
def Phi (p : ℕ × ℕ × ℕ) : ℤ := (p.1 : ℤ) * ((p.2.1 : ℤ) - (p.2.2 : ℤ))

lemma mem_triples {R B C : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ triples R B C ↔
      R ≤ p.1 ∧ p.1 < 2 * R ∧ B ≤ p.2.1 ∧ p.2.1 < 2 * B ∧
        C ≤ p.2.2 ∧ p.2.2 < 2 * C ∧ p.2.1 ≠ p.2.2 := by
  obtain ⟨a, b, c⟩ := p
  simp [triples]
  tauto

lemma Phi_ne_zero {R B C : ℕ} (hR : 1 ≤ R) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ triples R B C) : Phi p ≠ 0 := by
  have hp' := mem_triples.mp hp
  rintro h
  have h1 : (p.1 : ℤ) ≠ 0 := by
    have : 0 < p.1 := lt_of_lt_of_le zero_lt_one (le_trans hR hp'.1)
    exact_mod_cast this.ne'
  rcases mul_eq_zero.mp h with h | h
  · exact h1 h
  · exact hp'.2.2.2.2.2.2 (Nat.cast_injective (sub_eq_zero.mp h))

/-! ## The fiber count -/

/-- **Fiber injectivity.**  Two triples of the fiber of `Φ` over `ℓ` with the
same `r` and the same `c` coincide, because `r ≠ 0` and `r(b-c) = ℓ`. -/
lemma fiber_injOn {R B C : ℕ} (hR : 1 ≤ R) (ℓ : ℤ) :
    Set.InjOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.2))
      ↑((triples R B C).filter (fun p => Phi p = ℓ)) := by
  intro p hp q hq hpq
  simp only [mem_coe, mem_filter] at hp hq
  obtain ⟨hpS, hpl⟩ := hp
  obtain ⟨hqS, hql⟩ := hq
  have hpq' : (p.1, p.2.2) = (q.1, q.2.2) := hpq
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hpq'
  simp only [Phi] at hpl hql
  have key : (p.1 : ℤ) * ((p.2.1 : ℤ) - (p.2.2 : ℤ))
      = (q.1 : ℤ) * ((q.2.1 : ℤ) - (q.2.2 : ℤ)) := by rw [hpl, hql]
  rw [h1, h2] at key
  have hq1 : (q.1 : ℤ) ≠ 0 := by
    have : 0 < q.1 := lt_of_lt_of_le zero_lt_one (le_trans hR (mem_triples.mp hqS).1)
    exact_mod_cast this.ne'
  have hbc : (p.2.1 : ℤ) = (q.2.1 : ℤ) := by
    have := mul_left_cancel₀ hq1 key
    linarith
  exact Prod.ext h1 (Prod.ext (Nat.cast_injective hbc) h2)

/-- **The fibre bound.**  For `ℓ ≠ 0` the fiber of `Φ` over `ℓ` has at most
`C · τ(|ℓ|)` elements:  `r` must be a positive divisor of `|ℓ|`, and then `c`
determines `b`. -/
theorem card_fiber_le {R B C : ℕ} (hR : 1 ≤ R) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    ((triples R B C).filter (fun p => Phi p = ℓ)).card ≤ C * tauZ ℓ := by
  have hinj := fiber_injOn (R := R) (B := B) (C := C) hR ℓ
  have himg : ((triples R B C).filter (fun p => Phi p = ℓ)).image
        (fun p => (p.1, p.2.2)) ⊆ (ℓ.natAbs).divisors.product (Ico C (2 * C)) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    rw [mem_filter] at hp
    obtain ⟨hpS, hpl⟩ := hp
    have hp' := mem_triples.mp hpS
    have hdvd : p.1 ∣ ℓ.natAbs := by
      have h : (p.1 : ℤ) ∣ ℓ := ⟨_, hpl.symm⟩
      simpa using Int.natAbs_dvd_natAbs.mpr h
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, (Int.natAbs_pos.mpr hℓ).ne'⟩, ?_⟩
    exact mem_Ico.mpr ⟨hp'.2.2.2.2.1, hp'.2.2.2.2.2.1⟩
  calc ((triples R B C).filter (fun p => Phi p = ℓ)).card
      = (((triples R B C).filter (fun p => Phi p = ℓ)).image
          (fun p => (p.1, p.2.2))).card := (card_image_of_injOn hinj).symm
    _ ≤ ((ℓ.natAbs).divisors.product (Ico C (2 * C))).card := card_le_card himg
    _ = (ℓ.natAbs).divisors.card * (Ico C (2 * C)).card := card_product _ _
    _ = tauZ ℓ * C := by rw [Nat.card_Ico]; simp only [tauZ]; congr 1; omega
    _ = C * tauZ ℓ := by ring

/-! ## A general fiberwise sum bound -/

/-- If every fiber of `Φ` over the finite set `T` has at most `M y` elements,
then `∑_{x∈s} g(Φ x) ≤ ∑_{y∈T} M y · g y` for `g ≥ 0` and `Φ(s) ⊆ T`. -/
theorem sum_le_sum_fiber_bound {α β : Type*} [DecidableEq β] (s : Finset α) (Φ : α → β)
    (T : Finset β) (hT : ∀ x ∈ s, Φ x ∈ T) (g : β → ℝ) (hg : ∀ y, 0 ≤ g y)
    (M : β → ℝ) (hM : ∀ y ∈ T, ((s.filter fun x => Φ x = y).card : ℝ) ≤ M y) :
    ∑ x ∈ s, g (Φ x) ≤ ∑ y ∈ T, M y * g y := by
  classical
  rw [← sum_fiberwise_of_maps_to' hT g]
  refine sum_le_sum fun y hy => ?_
  have h1 : ∑ x ∈ s.filter (fun x => Φ x = y), g y
      = ((s.filter (fun x => Φ x = y)).card : ℝ) * g y := by
    rw [sum_const, nsmul_eq_mul]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hM y hy) (hg y)

/-! ## The range of `Φ` -/

lemma Phi_mem_range {R B C : ℕ} (_hR : 1 ≤ R) (hB : 1 ≤ B) (hCB : C ≤ B)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ triples R B C) :
    Phi p ∈ Icc (-(4 * (R : ℤ) * (B : ℤ))) (4 * (R : ℤ) * (B : ℤ)) := by
  have hp' := mem_triples.mp hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp'
  have hr0 : (0 : ℤ) ≤ (p.1 : ℤ) := by positivity
  have hr : (p.1 : ℤ) < 2 * (R : ℤ) := by exact_mod_cast h2
  have hb4 : (p.2.1 : ℤ) < 2 * (B : ℤ) := by exact_mod_cast h4
  have hc6 : (p.2.2 : ℤ) < 2 * (C : ℤ) := by exact_mod_cast h6
  have hCB' : (C : ℤ) ≤ (B : ℤ) := by exact_mod_cast hCB
  have hc2 : (p.2.2 : ℤ) < 2 * (B : ℤ) := by
    have : (p.2.2 : ℤ) < 2 * (C : ℤ) := hc6
    linarith
  have hb0 : (0 : ℤ) ≤ (p.2.1 : ℤ) := by positivity
  have hc0 : (0 : ℤ) ≤ (p.2.2 : ℤ) := by positivity
  have hBpos : (0 : ℤ) < 2 * (B : ℤ) := by
    have : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
    linarith
  have hstep : ∀ z : ℤ, z ≤ 2 * (B : ℤ) → (p.1 : ℤ) * z ≤ (2 * (R : ℤ)) * (2 * (B : ℤ)) := by
    intro z hz
    have h1 : (p.1 : ℤ) * z ≤ (p.1 : ℤ) * (2 * (B : ℤ)) := mul_le_mul_of_nonneg_left hz hr0
    have h2 : (p.1 : ℤ) * (2 * (B : ℤ)) < (2 * (R : ℤ)) * (2 * (B : ℤ)) :=
      mul_lt_mul_of_pos_right hr hBpos
    linarith
  have hupper : (p.1 : ℤ) * ((p.2.1 : ℤ) - (p.2.2 : ℤ)) ≤ (2 * (R : ℤ)) * (2 * (B : ℤ)) :=
    hstep _ (by linarith)
  have hlower : -((p.1 : ℤ) * ((p.2.1 : ℤ) - (p.2.2 : ℤ)))
      ≤ (2 * (R : ℤ)) * (2 * (B : ℤ)) := by
    have := hstep ((p.2.2 : ℤ) - (p.2.1 : ℤ)) (by linarith)
    linarith
  simp only [mem_Icc, Phi]
  constructor <;> nlinarith

/-! ## The main sum bound for a general nonnegative weight -/

/-- **The `ℓ`-reindexing bound.**  For any nonnegative `g`,
`∑_{r,b,c, b≠c} g(r(b-c)) ≤ ∑_{|ℓ| ≤ 4RB} C·τ(|ℓ|)·g(ℓ)`. -/
theorem sum_Phi_le {R B C : ℕ} (hR : 1 ≤ R) (hB : 1 ≤ B) (hCB : C ≤ B)
    (g : ℤ → ℝ) (hg : ∀ ℓ, 0 ≤ g ℓ) :
    ∑ p ∈ triples R B C, g (Phi p) ≤
      ∑ ℓ ∈ Icc (-(4 * (R : ℤ) * (B : ℤ))) (4 * (R : ℤ) * (B : ℤ)),
        (C : ℝ) * (tauZ ℓ : ℝ) * g ℓ := by
  refine sum_le_sum_fiber_bound (triples R B C) Phi _ (fun p hp => Phi_mem_range hR hB hCB hp)
    g hg (fun ℓ => (C : ℝ) * (tauZ ℓ : ℝ)) ?_
  intro ℓ _
  by_cases h0 : ℓ = 0
  · subst h0
    have hempty : (triples R B C).filter (fun p => Phi p = 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p hp hp0
      exact Phi_ne_zero hR hp hp0
    rw [hempty]
    simp
  · have hcl := card_fiber_le (R := R) (B := B) (C := C) hR h0
    have hcast : ((C * tauZ ℓ : ℕ) : ℝ) = (C : ℝ) * (tauZ ℓ : ℝ) := by push_cast; ring
    show (((triples R B C).filter (fun p => Phi p = ℓ)).card : ℝ) ≤ (C : ℝ) * (tauZ ℓ : ℝ)
    rw [← hcast]
    exact_mod_cast hcl

/-! ## The version with `min A ‖ℓα‖⁻¹`

We take the weight `g ℓ = min A ‖ℓα‖⁻¹` of the paper; the `ℓ = 0` term of the
right-hand side is `0`, so the sum is really over `1 ≤ |ℓ| ≤ 4RB`. -/

/-- **Step (f) of the paper.**  `∑_{r,b,c,d, b≠c} min{A,‖r(b-c)α‖⁻¹}`
is `≤ D·∑_{1≤|ℓ|≤4RB} C·τ(|ℓ|)·min{A,‖ℓα‖⁻¹}`. -/
theorem ell_sum_bound {R B C : ℕ} (hR : 1 ≤ R) (hB : 1 ≤ B) (hCB : C ≤ B)
    (A α : ℝ) (hA : 0 ≤ A) :
    ∑ p ∈ triples R B C, min A (1 / ndist ((Phi p : ℝ) * α)) ≤
      ∑ ℓ ∈ Icc (-(4 * (R : ℤ) * (B : ℤ))) (4 * (R : ℤ) * (B : ℤ)),
        (C : ℝ) * (tauZ ℓ : ℝ) * min A (1 / ndist ((ℓ : ℝ) * α)) := by
  refine sum_Phi_le hR hB hCB (fun ℓ => min A (1 / ndist ((ℓ : ℝ) * α))) ?_
  intro ℓ
  exact le_min hA (one_div_ndist_nonneg _)


/-! ## The bridge to the paper's nested notation -/

/-- The paper's nested sum over the dyadic boxes with `b ≠ c` coincides with the
sum over the filtered set `triples`. -/
lemma sum_triples {R B C : ℕ} (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ r ∈ Ico R (2 * R), ∑ b ∈ Ico B (2 * B), ∑ c ∈ Ico C (2 * C),
        (if b = c then 0 else F r b c))
      = ∑ p ∈ triples R B C, F p.1 p.2.1 p.2.2 := by
  rw [triples, sum_filter]
  simp only [sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  by_cases h : b = c
  · simp [h]
  · simp [h]

/-- The sum over `d` of a constant is `D` times the constant (on the dyadic box). -/
lemma sum_dyadic_const (D : ℕ) (x : ℝ) :
    ∑ _d ∈ Ico D (2 * D), x = (D : ℝ) * x := by
  have h : (Ico D (2 * D)).card = D := by rw [Nat.card_Ico]; omega
  rw [sum_const, h, nsmul_eq_mul]

/-- **Step (f) of the paper, in the paper's own notation.**  For `R ≥ 1`, `B ≥ 1`,
`C ≤ B`, `A ≥ 0` and any real `α` (`D` arbitrary),
`∑_{r∼R} ∑_{b∼B} ∑_{c∼C} ∑_{d∼D, b≠c} min{A, ‖r(b-c)α‖⁻¹} ≤
  D ∑_{1≤|ℓ|≤4RB} C·τ(|ℓ|)·min{A, ‖ℓα‖⁻¹}`. -/
theorem paper_form {R B C D : ℕ} (hR : 1 ≤ R) (hB : 1 ≤ B) (hCB : C ≤ B)
    (A α : ℝ) (hA : 0 ≤ A) :
    (∑ r ∈ Ico R (2 * R), ∑ b ∈ Ico B (2 * B), ∑ c ∈ Ico C (2 * C),
        ∑ _d ∈ Ico D (2 * D),
        (if b = c then 0 else min A (1 / ndist ((r : ℝ) * ((b : ℝ) - (c : ℝ)) * α))))
      ≤ (D : ℝ) * ∑ ℓ ∈ Icc (-(4 * (R : ℤ) * (B : ℤ))) (4 * (R : ℤ) * (B : ℤ)),
          (C : ℝ) * (tauZ ℓ : ℝ) * min A (1 / ndist ((ℓ : ℝ) * α)) := by
  have hstep : ∀ r b c : ℕ,
      (∑ _d ∈ Ico D (2 * D),
        (if b = c then 0 else min A (1 / ndist ((r : ℝ) * ((b : ℝ) - (c : ℝ)) * α))))
        = (D : ℝ) * (if b = c then 0 else
            min A (1 / ndist ((r : ℝ) * ((b : ℝ) - (c : ℝ)) * α))) :=
    fun r b c => sum_dyadic_const D _
  simp only [hstep]
  simp_rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_triples (F := fun r b c => min A (1 / ndist ((r : ℝ) * ((b : ℝ) - (c : ℝ)) * α)))]
  refine le_trans (le_of_eq ?_) (ell_sum_bound hR hB hCB A α hA)
  refine sum_congr rfl fun p _ => ?_
  simp only [Phi]
  congr 2
  push_cast
  ring


/-! ## The two halves of the count, stated separately

The paper's step (f) says "each `ℓ` arises from at most `τ(|ℓ|)` pairs `(r,b)`".
Splitting that claim into its two true halves makes the correct count explicit:
`r` ranges over at most `τ(|ℓ|)` divisors of `ℓ`, and for each `r` the pair
`(b,c)` is determined by `c`, so there are at most `C` of them. -/

/-- At most `τ(|ℓ|)` values of `r` can occur in `r(b-c) = ℓ ≠ 0`. -/
lemma card_dvd_le_tauZ {R : ℕ} {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    ((Ico R (2 * R)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)).card ≤ tauZ ℓ := by
  have himg : ((Ico R (2 * R)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)) ⊆ (ℓ.natAbs).divisors := by
    intro r hr
    rw [mem_filter, mem_Ico] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    exact Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr h3,
      (Int.natAbs_pos.mpr hℓ).ne'⟩
  calc ((Ico R (2 * R)).filter (fun r : ℕ => (r : ℤ) ∣ ℓ)).card
      ≤ ((ℓ.natAbs).divisors).card := card_le_card himg
    _ = tauZ ℓ := rfl

/-- For fixed `r ≠ 0` and `ℓ`, at most `C` pairs `(b,c)` in the boxes satisfy
`r(b-c) = ℓ` (each `c` determines `b`). -/
lemma card_bc_fiber_le {B C : ℕ} {r : ℕ} (hr : 1 ≤ r) (ℓ : ℤ) :
    (((Ico B (2 * B)) ×ˢ (Ico C (2 * C))).filter
      (fun q => (r : ℤ) * ((q.1 : ℤ) - (q.2 : ℤ)) = ℓ)).card ≤ C := by
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.2)
      ↑(((Ico B (2 * B)) ×ˢ (Ico C (2 * C))).filter
        (fun q => (r : ℤ) * ((q.1 : ℤ) - (q.2 : ℤ)) = ℓ)) := by
    intro q hq q' hq' heq
    simp only [mem_coe, mem_filter, mem_product, mem_Ico] at hq hq'
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    obtain ⟨⟨hq1', hq2'⟩, hq3'⟩ := hq'
    have hrZ : (r : ℤ) ≠ 0 := by
      have : (0 : ℤ) < r := by exact_mod_cast hr
      exact this.ne'
    have h1 : (q.1 : ℤ) = (q'.1 : ℤ) := by
      have key : (r : ℤ) * ((q.1 : ℤ) - (q.2 : ℤ)) = (r : ℤ) * ((q'.1 : ℤ) - (q'.2 : ℤ)) := by
        rw [hq3, hq3']
      have heq' : q.2 = q'.2 := heq
      rw [heq'] at key
      have := mul_left_cancel₀ hrZ key
      linarith
    exact Prod.ext (Nat.cast_injective h1) heq
  calc (((Ico B (2 * B)) ×ˢ (Ico C (2 * C))).filter
        (fun q => (r : ℤ) * ((q.1 : ℤ) - (q.2 : ℤ)) = ℓ)).card
      = ((((Ico B (2 * B)) ×ˢ (Ico C (2 * C))).filter
          (fun q => (r : ℤ) * ((q.1 : ℤ) - (q.2 : ℤ)) = ℓ)).image
          (fun q => q.2)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Ico C (2 * C)).card := by
        refine card_le_card ?_
        intro c hc
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
        rw [mem_filter, mem_product, mem_Ico] at hq
        exact hq.1.2
    _ = C := by rw [Nat.card_Ico]; omega

/-- **The `ℓ ≠ 0` form.**  Since `τ(0) = 0` the term `ℓ = 0` of the right-hand
side vanishes, so the sum may be restricted to `1 ≤ |ℓ| ≤ 4RB` as in the paper. -/
theorem paper_form_nonzero {R B C D : ℕ} (hR : 1 ≤ R) (hB : 1 ≤ B) (hCB : C ≤ B)
    (A α : ℝ) (hA : 0 ≤ A) :
    (∑ r ∈ Ico R (2 * R), ∑ b ∈ Ico B (2 * B), ∑ c ∈ Ico C (2 * C),
        ∑ _d ∈ Ico D (2 * D),
        (if b = c then 0 else min A (1 / ndist ((r : ℝ) * ((b : ℝ) - (c : ℝ)) * α))))
      ≤ (D : ℝ) * ∑ ℓ ∈ (Icc (-(4 * (R : ℤ) * (B : ℤ)))
            (4 * (R : ℤ) * (B : ℤ))).erase 0,
          (C : ℝ) * (tauZ ℓ : ℝ) * min A (1 / ndist ((ℓ : ℝ) * α)) := by
  have hEq : (∑ ℓ ∈ (Icc (-(4 * (R : ℤ) * (B : ℤ))) (4 * (R : ℤ) * (B : ℤ))).erase 0,
        (C : ℝ) * (tauZ ℓ : ℝ) * min A (1 / ndist ((ℓ : ℝ) * α)))
      = ∑ ℓ ∈ Icc (-(4 * (R : ℤ) * (B : ℤ))) (4 * (R : ℤ) * (B : ℤ)),
        (C : ℝ) * (tauZ ℓ : ℝ) * min A (1 / ndist ((ℓ : ℝ) * α)) := by
    rw [sum_erase]
    simp
  rw [hEq]
  exact paper_form hR hB hCB A α hA

end EllSum

/-
# The window min-max behind the exponent `1 - 1/(2μ)`

This file formalises the only new mathematical content of the audit of the claimed exponent in
Proposition 1.

**The situation.** In step (g) of the paper, Vaughan's bound produces, for every admissible
denominator `q` (i.e. `|α - a/q| ≤ q⁻²`, `(a,q)=1`), the bound

  `|G| ≪ N^ε · (S/q + S/A + S·q/T²)`,   where `S = RABCD ≍ N/R` and `T = √(RAB) ≥ 1`.

The only μ-dependent information about `q` is Lemma 6 of the paper: for every `Q > 1` there is an
admissible `q` with `Q < q ≪ Q^(μ-1+ε)`.  Hence the best bound this chain can yield is

  `(N/R) · min_Q sup_{q ∈ (Q, Q^(μ-1)]} (1/q + q/T²)`,

and the two facts below pin this min-max down to `T^(-2/μ)` up to a factor of 2:

* **Fact A** (`one_div_add_div_le`): the window `[T^(2/μ), T^(2-2/μ)]` (which is
  `[Q, Q^(μ-1)]` for `Q = T^(2/μ)`, i.e. Lemma 6 with `X = (RAB)^(1/μ)`) gives
  `1/q + q/T² ≤ 2·T^(-2/μ)` for every `q` in it.  Note the argument uses only the two endpoints:
  the decreasing term is bounded by its value at the *lower* endpoint and the increasing term by
  its value at the *upper* endpoint.  No case split is needed.
* **Fact B** (`le_max_endpoints`): for **every** `Q > 0` the supremum over `(Q, Q^(μ-1)]` is
  `≥ T^(-2/μ)`, because whichever side of `T^(2/μ)` the window lies on, one of its two endpoints
  already produces `1/q + q/T² ≥ T^(-2/μ)`.

So no choice of the parameter `X` in Lemma 6, i.e. no choice of window for `q`, can beat
`T^(-2/μ)` in this chain, and `X = T^(2/μ) = (RAB)^(1/μ)` attains it.  With `T ≥ N^(1/4)/√R` and
`S ≍ N/R` this is the exponent `1 - 1/(2μ)`.

At `μ = 2` the window of Fact A degenerates to the single point `q = T`; the paper's own window
`(T, T^(1+ε)]` gives `1/q + q/T² ≤ 1/T + T^(ε-1)`, i.e. the same up to `N^ε`.
-/

namespace WindowSup

open Real

theorem one_div_add_div_le_of_window (T σ q : ℝ) (hT : 1 ≤ T)
    (hq1 : T ^ σ ≤ q) (hq2 : q ≤ T ^ (2 - σ)) :
    1 / q + q / T ^ 2 ≤ 2 * T ^ (-σ) := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT
  have hTσ : (0 : ℝ) < T ^ σ := Real.rpow_pos_of_pos hTpos σ
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le hTσ hq1
  -- `T^(-σ) · T² = T^(2-σ)`, i.e. `T^(2-σ)/T² = T^(-σ)`
  have hid : T ^ (-σ) * T ^ 2 = T ^ (2 - σ) := by
    have h := Real.rpow_add hTpos (-σ) (2 : ℝ)
    have h2 : T ^ (2 : ℝ) = T ^ 2 := by rw [Real.rpow_two, pow_two]
    rw [h2] at h
    rw [show -σ + (2 : ℝ) = 2 - σ by ring] at h
    exact h.symm
  -- the increasing term, at the upper endpoint
  have hinc : q / T ^ 2 ≤ T ^ (-σ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < T ^ 2), hid]
    exact hq2
  -- the decreasing term, at the lower endpoint
  have hdec : 1 / q ≤ T ^ (-σ) := by
    have h := one_div_le_one_div_of_le hTσ hq1
    simp only [one_div] at h ⊢
    rwa [Real.rpow_neg hTpos.le]
  linarith

/-- **Fact A** in the paper's variables: `σ = 2/mu`, `mu ≥ 2`, and the window written as
`[T^(2/mu), (T^(2/mu))^(mu-1)] = [T^(2/mu), T^(2-2/mu)]`. -/
theorem one_div_add_div_le (T mu q : ℝ) (hT : 1 ≤ T) (hmu : 2 ≤ mu)
    (hq1 : T ^ (2 / mu) ≤ q) (hq2 : q ≤ (T ^ (2 / mu)) ^ (mu - 1)) :
    1 / q + q / T ^ 2 ≤ 2 * T ^ (-(2 / mu)) := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT
  have hmu0 : (0 : ℝ) < mu := by linarith
  have hmune : mu ≠ 0 := ne_of_gt hmu0
  have hσ0 : (0 : ℝ) < 2 / mu := by positivity
  have hσ1 : 2 / mu ≤ 1 := by
    rw [div_le_one hmu0]
    exact hmu
  have hpow : (T ^ (2 / mu)) ^ (mu - 1) = T ^ (2 - 2 / mu) := by
    rw [← Real.rpow_mul hTpos.le (2 / mu) (mu - 1)]
    congr 1
    field_simp
  refine one_div_add_div_le_of_window T (2 / mu) q hT hq1 ?_
  rwa [hpow] at hq2

/-- **Fact B.**  For every `Q > 0` and `mu > 2` the window `(Q, Q^(mu-1)]` contains an endpoint
forcing `1/q + q/T² ≥ T^(-2/mu)`: hence the supremum over the window is at least `T^(-2/mu)`,
whichever window Lemma 6 is applied with. -/
theorem le_max_endpoints (T mu Q : ℝ) (hT : 1 ≤ T) (hmu : 2 < mu) (hQ : 0 < Q) :
    T ^ (-(2 / mu)) ≤
      max (1 / Q + Q / T ^ 2) (1 / Q ^ (mu - 1) + Q ^ (mu - 1) / T ^ 2) := by
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT
  have hmu0 : (0 : ℝ) < mu := by linarith
  have hmune : mu ≠ 0 := ne_of_gt hmu0
  have hTq : (0 : ℝ) < T ^ (2 / mu) := Real.rpow_pos_of_pos hTpos _
  have hQp : (0 : ℝ) < Q ^ (mu - 1) := Real.rpow_pos_of_pos hQ _
  by_cases hcase : Q ≤ T ^ (2 / mu)
  · -- the window starts at or below `T^(2/mu)`: its lower endpoint already gives `1/Q ≥ T^(-2/mu)`
    have hle : Q ≤ T ^ (2 / mu) := hcase
    have h1 : T ^ (-(2 / mu)) ≤ 1 / Q := by
      have h := one_div_le_one_div_of_le hQ hle
      simp only [one_div] at h ⊢
      rwa [Real.rpow_neg hTpos.le]
    have h2 : 1 / Q ≤ 1 / Q + Q / T ^ 2 := by
      have : 0 ≤ Q / T ^ 2 := by positivity
      linarith
    exact le_trans h1 (le_trans h2 (le_max_left _ _))
  · -- the window starts above `T^(2/mu)`: its upper endpoint gives `Q^(mu-1)/T² ≥ T^(-2/mu)`
    have hlt : T ^ (2 / mu) < Q := lt_of_not_ge hcase
    have hstep : T ^ (2 - 2 / mu) < Q ^ (mu - 1) := by
      have h1 : (T ^ (2 / mu)) ^ (mu - 1) < Q ^ (mu - 1) :=
        Real.rpow_lt_rpow hTq.le hlt (by linarith)
      rw [← Real.rpow_mul hTpos.le (2 / mu) (mu - 1)] at h1
      have hexp : 2 / mu * (mu - 1) = 2 - 2 / mu := by
        field_simp
      rwa [hexp] at h1
    have hid : T ^ (-(2 / mu)) * T ^ 2 = T ^ (2 - 2 / mu) := by
      have h := Real.rpow_add hTpos (-(2 / mu)) (2 : ℝ)
      have h2 : T ^ (2 : ℝ) = T ^ 2 := by rw [Real.rpow_two, pow_two]
      rw [h2] at h
      rw [show -(2 / mu) + (2 : ℝ) = 2 - 2 / mu by field_simp; ring] at h
      exact h.symm
    have h1 : T ^ (-(2 / mu)) < Q ^ (mu - 1) / T ^ 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < T ^ 2), hid]
      exact hstep
    have h2 : Q ^ (mu - 1) / T ^ 2 ≤ 1 / Q ^ (mu - 1) + Q ^ (mu - 1) / T ^ 2 := by
      have : 0 ≤ 1 / Q ^ (mu - 1) := by positivity
      linarith
    exact le_trans h1.le (le_trans h2 (le_max_right _ _))

/-- **The min-max is pinned**: for `mu > 2`, `T ≥ 1`,
`min_{Q>0} sup_{q ∈ (Q,Q^(mu-1)]} (1/q + q/T²)` equals `T^(-2/mu)` up to the factor `2`
(and the minimum is attained at the window with `Q = T^(2/mu)`, i.e. `X = (RAB)^(1/mu)`). -/
theorem minmax_pinned (T mu : ℝ) (hT : 1 ≤ T) (hmu : 2 < mu) :
    (∀ q : ℝ, T ^ (2 / mu) ≤ q → q ≤ (T ^ (2 / mu)) ^ (mu - 1) →
      1 / q + q / T ^ 2 ≤ 2 * T ^ (-(2 / mu))) ∧
    (∀ Q : ℝ, 0 < Q →
      T ^ (-(2 / mu)) ≤
        max (1 / Q + Q / T ^ 2) (1 / Q ^ (mu - 1) + Q ^ (mu - 1) / T ^ 2)) := by
  refine ⟨fun q h1 h2 => one_div_add_div_le T mu q hT hmu.le h1 h2, ?_⟩
  intro Q hQ
  exact le_max_endpoints T mu Q hT hmu hQ

/-- **The logical shape of the argument.**  Suppose `f` (in the paper: the `N^ε`-free part of
the bound for `|G|`) satisfies `f q ≤ S·(1/q + q/T²)` for **every** admissible denominator `q`
(this is Vaughan's step (g), with `S = RABCD ≍ N/R` and `T = √(RAB)`), and suppose `q` comes from
Lemma 6 applied with `X = T^(2/mu)` — i.e. `T^(2/mu) < q ≪ (T^(2/mu))^(mu-1)` (the `N^ε` being
absorbed).  Then `f q ≤ 2 S T^(-2/mu)`.

For the paper's data this is `N^ε (RABCD) (RAB)^(-1/mu) = N^ε (N/R)(RAB)^(-1/mu)`, and since
`A ≥ D, B ≥ C` give `AB ≫ R⁻¹N^(1/2)`, this is `≪ N^(1-1/(2mu))` — the red claim.
Choosing `X = √(RAB)` instead (the paper's choice) is the case `mu = 2` and fails for `mu > 2`. -/
theorem apply_window (S T mu : ℝ) (f : ℝ → ℝ) (hT : 1 ≤ T) (hmu : 2 < mu) (hS : 0 ≤ S)
    (hstar : ∀ q : ℝ, 0 < q → f q ≤ S * (1 / q + q / T ^ 2))
    (q : ℝ) (hq1 : T ^ (2 / mu) ≤ q) (hq2 : q ≤ (T ^ (2 / mu)) ^ (mu - 1)) :
    f q ≤ 2 * S * T ^ (-(2 / mu)) := by
  have hqpos : 0 < q :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hT) (2 / mu)) hq1
  have h1 : f q ≤ S * (1 / q + q / T ^ 2) := hstar q hqpos
  have h2 : 1 / q + q / T ^ 2 ≤ 2 * T ^ (-(2 / mu)) :=
    one_div_add_div_le T mu q hT hmu.le hq1 hq2
  calc f q ≤ S * (1 / q + q / T ^ 2) := h1
    _ ≤ S * (2 * T ^ (-(2 / mu))) := mul_le_mul_of_nonneg_left h2 hS
    _ = 2 * S * T ^ (-(2 / mu)) := by ring

end WindowSup

/-
Dyadic decomposition in several variables.

Context: in the proof of Proposition 1 one has a sum over
tuples of positive integers constrained by a product condition `N ≤ r²abcd < 2N`, and one
bounds it by `(log N)^5 · sup_{R²ABCD ≍ N} |G(R,A,B,C,D)|`, where `G` is the corresponding
sum over the dyadic shell `r ∼ R, a ∼ A, b ∼ B, c ∼ C, d ∼ D`.

This file proves the abstract statement behind that step, for an arbitrary number `k` of
variables and arbitrary exponents `mult` (so that `r²abcd` is covered by `mult 0 = 2`,
`mult i = 1` otherwise):

* `pow_shell_le_prod`, `sum_shell_le_log2` : if all `x i ≥ 1` and `∏ (x i)^(mult i) < 2N`
  then `∑ i, mult i * log₂ (x i) ≤ log₂ (2N)` (because `2^(∑ ...) ≤ ∏ (x i)^(mult i)`).
* `shell_mem_range` : hence every individual shell index is `< log₂(2N) + 1`.
* `card_shell_image_le` : the set of shell vectors occurring on `s` has at most
  `(log₂(2N)+1)^k` elements.
* `dyadic_decomposition` (real weights) and `dyadic_decomposition_complex` :
  `∑_{x ∈ s} f x ≤ (log₂(2N)+1)^k · M` whenever `M` bounds the sum over each shell.
* `dyadic_decomposition_five`, `shell_shape_five` : the instance used in the paper, with a
  precise statement of what `R²ABCD ≍ N` means (`R²ABCD < 2N` and `N < 64 R²ABCD`).
-/

set_option linter.unusedVariables false

open Finset

namespace HurwitzDyadic

variable {k : ℕ}

/-- The dyadic shell index vector of a tuple: `shell x i = Nat.log2 (x i)`, i.e. the unique
`j` with `2^j ≤ x i < 2^(j+1)`. -/
def shell (x : Fin k → ℕ) : Fin k → ℕ := fun i => Nat.log2 (x i)

@[simp] lemma shell_apply (x : Fin k → ℕ) (i : Fin k) : shell x i = Nat.log2 (x i) := rfl

lemma shell_eq_iff {x j : Fin k → ℕ} : shell x = j ↔ ∀ i, Nat.log2 (x i) = j i := by
  simp only [shell, funext_iff]

/-- The shell vector is exactly the dyadic box: `shell x = j` iff `2^(j i) ≤ x i < 2^(j i + 1)`
for every coordinate.  This identifies the abstract "shell sums" below with the paper's
`a ∼ A, b ∼ B, c ∼ C, d ∼ D, r ∼ R`. -/
lemma shell_eq_iff_dyadic {x j : Fin k → ℕ} (hpos : ∀ i, 1 ≤ x i) :
    shell x = j ↔ ∀ i, 2 ^ (j i) ≤ x i ∧ x i < 2 ^ (j i + 1) := by
  rw [shell_eq_iff]
  exact forall_congr' fun i => Nat.log2_eq_iff (by have := hpos i; omega)

/-- The shell index `Nat.log2 (x i)` really is the dyadic shell: `2^j ≤ x < 2^(j+1)`. -/
lemma pow_shell_le {x : Fin k → ℕ} (hpos : ∀ i, 1 ≤ x i) (i : Fin k) :
    2 ^ shell x i ≤ x i :=
  Nat.log2_self_le (by have := hpos i; omega)

lemma lt_pow_shell_succ {x : Fin k → ℕ} (i : Fin k) : x i < 2 ^ (shell x i + 1) :=
  Nat.lt_log2_self

variable {N : ℕ} {mult : Fin k → ℕ}

/-- Key numerical point: `2^(∑ i, mult i * log₂ (x i)) ≤ ∏ i, (x i)^(mult i)`. -/
lemma pow_sum_shell_le_prod {x : Fin k → ℕ} (hpos : ∀ i, 1 ≤ x i) :
    2 ^ (∑ i, mult i * Nat.log2 (x i)) ≤ ∏ i, (x i) ^ (mult i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => ?_)
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by have := hpos i; omega)) _

/-- The weighted sum of the shell indices is at most `log₂ (2N)`. -/
lemma sum_mul_shell_le_log2 (hN : 1 ≤ N) {x : Fin k → ℕ} (hpos : ∀ i, 1 ≤ x i)
    (hprod : ∏ i, (x i) ^ (mult i) < 2 * N) :
    ∑ i, mult i * Nat.log2 (x i) ≤ Nat.log2 (2 * N) := by
  refine (Nat.le_log2 (by omega)).mpr ?_
  exact le_of_lt (lt_of_le_of_lt (pow_sum_shell_le_prod hpos) hprod)

/-- Each individual shell index is `< log₂ (2N) + 1`. -/
lemma shell_lt_log2_succ (hN : 1 ≤ N) (hmult : ∀ i, 1 ≤ mult i) {x : Fin k → ℕ}
    (hpos : ∀ i, 1 ≤ x i) (hprod : ∏ i, (x i) ^ (mult i) < 2 * N) (i : Fin k) :
    Nat.log2 (x i) < Nat.log2 (2 * N) + 1 := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ mult j * Nat.log2 (x j) := fun j _ => Nat.zero_le _
  have hle : Nat.log2 (x i) ≤ ∑ j, mult j * Nat.log2 (x j) := by
    refine le_trans ?_ (Finset.single_le_sum hterm (Finset.mem_univ i))
    have h := Nat.mul_le_mul_right (Nat.log2 (x i)) (hmult i)
    simpa using h
  have := sum_mul_shell_le_log2 hN hpos hprod
  omega

/-- The set of shell vectors occurring on `s` is contained in `(range (log₂(2N)+1))^k`, so
it has at most `(log₂ (2N) + 1)^k` elements. -/
lemma card_shell_image_le (hN : 1 ≤ N) (hmult : ∀ i, 1 ≤ mult i)
    {s : Finset (Fin k → ℕ)} (hpos : ∀ x ∈ s, ∀ i, 1 ≤ x i)
    (hprod : ∀ x ∈ s, ∏ i, (x i) ^ (mult i) < 2 * N) :
    (s.image shell).card ≤ (Nat.log2 (2 * N) + 1) ^ k := by
  classical
  set L := Nat.log2 (2 * N) with hL
  have hinj : Function.Injective
      (fun f : Fin k → Fin (L + 1) => fun i => ((f i : Fin (L + 1)) : ℕ)) := by
    intro f g hfg
    funext i
    exact Fin.ext (by simpa using congrFun hfg i)
  have hcard : ((Finset.univ : Finset (Fin k → Fin (L + 1))).image
      (fun f i => ((f i : Fin (L + 1)) : ℕ))).card = (L + 1) ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun]
    simp
  have hsub : s.image shell ⊆ (Finset.univ : Finset (Fin k → Fin (L + 1))).image
      (fun f i => ((f i : Fin (L + 1)) : ℕ)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨fun i => ⟨Nat.log2 (x i), ?_⟩, Finset.mem_univ _, ?_⟩
    · exact shell_lt_log2_succ hN hmult (hpos x hx) (hprod x hx) i
    · rfl
  calc (s.image shell).card ≤ _ := Finset.card_le_card hsub
    _ = (L + 1) ^ k := hcard
    _ = (Nat.log2 (2 * N) + 1) ^ k := by rw [hL]

/-- **Dyadic decomposition**, real form.  If every element of `s` has positive coordinates
and weighted product `< 2N`, and `M` bounds the sum of `f` over each dyadic shell, then the
total sum is at most `(log₂(2N)+1)^k · M`.

The paper's `sup_{R²ABCD ≍ N}` is precisely the choice `M = max over occurring shells`. -/
theorem dyadic_decomposition (hN : 1 ≤ N) (hmult : ∀ i, 1 ≤ mult i)
    {s : Finset (Fin k → ℕ)} (hpos : ∀ x ∈ s, ∀ i, 1 ≤ x i)
    (hprod : ∀ x ∈ s, ∏ i, (x i) ^ (mult i) < 2 * N)
    (f : (Fin k → ℕ) → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j : Fin k → ℕ, (∑ x ∈ s.filter (fun x => shell x = j), f x) ≤ M) :
    ∑ x ∈ s, f x ≤ ((Nat.log2 (2 * N) + 1 : ℕ) : ℝ) ^ k * M := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := s.image shell) (g := shell)
    (fun x hx => Finset.mem_image_of_mem shell hx) f
  rw [← hfib]
  have hstep : ∑ j ∈ s.image shell, (∑ x ∈ s.filter (fun x => shell x = j), f x)
      ≤ ∑ _j ∈ s.image shell, M := Finset.sum_le_sum fun j _ => hM j
  have hconst : ∑ _j ∈ s.image shell, M = ((s.image shell).card : ℝ) * M := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcardN : ((s.image shell).card : ℝ) ≤ (((Nat.log2 (2 * N) + 1) ^ k : ℕ) : ℝ) := by
    have := card_shell_image_le (k := k) hN hmult hpos hprod
    exact_mod_cast this
  have hfinal : ((s.image shell).card : ℝ) * M
      ≤ (((Nat.log2 (2 * N) + 1) ^ k : ℕ) : ℝ) * M :=
    mul_le_mul_of_nonneg_right hcardN hM0
  calc ∑ j ∈ s.image shell, (∑ x ∈ s.filter (fun x => shell x = j), f x)
      ≤ ∑ _j ∈ s.image shell, M := hstep
    _ = ((s.image shell).card : ℝ) * M := hconst
    _ ≤ (((Nat.log2 (2 * N) + 1) ^ k : ℕ) : ℝ) * M := hfinal
    _ = ((Nat.log2 (2 * N) + 1 : ℕ) : ℝ) ^ k * M := by push_cast; ring

/-- **Dyadic decomposition**, complex form: the same bound for `‖∑_{x ∈ s} F x‖`. -/
theorem dyadic_decomposition_complex (hN : 1 ≤ N) (hmult : ∀ i, 1 ≤ mult i)
    {s : Finset (Fin k → ℕ)} (hpos : ∀ x ∈ s, ∀ i, 1 ≤ x i)
    (hprod : ∀ x ∈ s, ∏ i, (x i) ^ (mult i) < 2 * N)
    (F : (Fin k → ℕ) → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j : Fin k → ℕ, ‖∑ x ∈ s.filter (fun x => shell x = j), F x‖ ≤ M) :
    ‖∑ x ∈ s, F x‖ ≤ ((Nat.log2 (2 * N) + 1 : ℕ) : ℝ) ^ k * M := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := s.image shell) (g := shell)
    (fun x hx => Finset.mem_image_of_mem shell hx) F
  rw [← hfib]
  refine le_trans (norm_sum_le _ _) ?_
  have hstep : ∑ j ∈ s.image shell, ‖∑ x ∈ s.filter (fun x => shell x = j), F x‖
      ≤ ∑ _j ∈ s.image shell, M := Finset.sum_le_sum fun j _ => hM j
  have hconst : ∑ _j ∈ s.image shell, M = ((s.image shell).card : ℝ) * M := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcardN : ((s.image shell).card : ℝ) ≤ (((Nat.log2 (2 * N) + 1) ^ k : ℕ) : ℝ) := by
    have := card_shell_image_le (k := k) hN hmult hpos hprod
    exact_mod_cast this
  have hfinal : ((s.image shell).card : ℝ) * M
      ≤ (((Nat.log2 (2 * N) + 1) ^ k : ℕ) : ℝ) * M :=
    mul_le_mul_of_nonneg_right hcardN hM0
  calc ∑ j ∈ s.image shell, ‖∑ x ∈ s.filter (fun x => shell x = j), F x‖
      ≤ ∑ _j ∈ s.image shell, M := hstep
    _ = ((s.image shell).card : ℝ) * M := hconst
    _ ≤ (((Nat.log2 (2 * N) + 1) ^ k : ℕ) : ℝ) * M := hfinal
    _ = ((Nat.log2 (2 * N) + 1 : ℕ) : ℝ) ^ k * M := by push_cast; ring

/-! ## The five-variable instance used in the paper -/

/-- Weighted product corresponding to the paper's `r²abcd`: exponent `2` on `x 0 = r` and
exponent `1` on `x 1 = a, x 2 = b, x 3 = c, x 4 = d`. -/
def multFive : Fin 5 → ℕ := fun i => if i = 0 then 2 else 1

lemma one_le_multFive (i : Fin 5) : 1 ≤ multFive i := by
  unfold multFive; split <;> omega

lemma prod_pow_multFive (x : Fin 5 → ℕ) :
    ∏ i, (x i) ^ (multFive i) = (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4 := by
  rw [Fin.prod_univ_five]
  simp [multFive, Fin.isValue]

/-- **What `R²ABCD ≍ N` means.**  If `x = (r,a,b,c,d)` has positive coordinates and
`N ≤ r²abcd < 2N`, then the dyadic shell `R = 2^{log₂ r}, A = 2^{log₂ a}, B = 2^{log₂ b},
C = 2^{log₂ c}, D = 2^{log₂ d}` satisfies `R²ABCD < 2N` and `64 R²ABCD > N`, i.e.
`R²ABCD ∈ (N/64, 2N)`.  Conversely each choice of shell vector determines `R,A,B,C,D` and
the tuple ranges over `r ∼ R` etc. -/
theorem shell_shape_five {x : Fin 5 → ℕ} (hpos : ∀ i, 1 ≤ x i)
    (hlo : N ≤ (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4)
    (hhi : (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4 < 2 * N) :
    (2 ^ shell x 0) ^ 2 * (2 ^ shell x 1) * (2 ^ shell x 2) * (2 ^ shell x 3) * (2 ^ shell x 4)
        < 2 * N ∧
      N < 64 * ((2 ^ shell x 0) ^ 2 * (2 ^ shell x 1) * (2 ^ shell x 2) * (2 ^ shell x 3)
        * (2 ^ shell x 4)) := by
  have hR := pow_shell_le hpos (0 : Fin 5)
  have hR' := lt_pow_shell_succ (x := x) (0 : Fin 5)
  have h1 := pow_shell_le hpos (1 : Fin 5)
  have h1' := lt_pow_shell_succ (x := x) (1 : Fin 5)
  have h2 := pow_shell_le hpos (2 : Fin 5)
  have h2' := lt_pow_shell_succ (x := x) (2 : Fin 5)
  have h3 := pow_shell_le hpos (3 : Fin 5)
  have h3' := lt_pow_shell_succ (x := x) (3 : Fin 5)
  have h4 := pow_shell_le hpos (4 : Fin 5)
  have h4' := lt_pow_shell_succ (x := x) (4 : Fin 5)
  constructor
  · refine lt_of_le_of_lt ?_ hhi
    have hsq : (2 ^ shell x 0) ^ 2 ≤ (x 0) ^ 2 := by
      have := Nat.pow_le_pow_left hR 2; simpa using this
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsq h1) h2) h3) h4
  · refine lt_of_le_of_lt hlo ?_
    have hsq : (x 0) ^ 2 < 4 * (2 ^ shell x 0) ^ 2 := by
      have h2' : x 0 < 2 * 2 ^ shell x 0 := by
        have h := hR'; rw [pow_succ] at h
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
      nlinarith
    have e1 : x 1 < 2 * 2 ^ shell x 1 := by
      have h := h1'; rw [pow_succ] at h
      simpa [Nat.mul_comm] using h
    have e2 : x 2 < 2 * 2 ^ shell x 2 := by
      have h := h2'; rw [pow_succ] at h
      simpa [Nat.mul_comm] using h
    have e3 : x 3 < 2 * 2 ^ shell x 3 := by
      have h := h3'; rw [pow_succ] at h
      simpa [Nat.mul_comm] using h
    have e4 : x 4 < 2 * 2 ^ shell x 4 := by
      have h := h4'; rw [pow_succ] at h
      simpa [Nat.mul_comm] using h
    have key : (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4
        < 64 * ((2 ^ shell x 0) ^ 2 * (2 ^ shell x 1) * (2 ^ shell x 2) * (2 ^ shell x 3)
          * (2 ^ shell x 4)) := by
      have h5 : (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4
          < (4 * (2 ^ shell x 0) ^ 2) * (2 * 2 ^ shell x 1) * (2 * 2 ^ shell x 2)
            * (2 * 2 ^ shell x 3) * (2 * 2 ^ shell x 4) := by
        gcongr
      have heq : (4 * (2 ^ shell x 0) ^ 2) * (2 * 2 ^ shell x 1) * (2 * 2 ^ shell x 2)
          * (2 * 2 ^ shell x 3) * (2 * 2 ^ shell x 4)
          = 64 * ((2 ^ shell x 0) ^ 2 * (2 ^ shell x 1) * (2 ^ shell x 2) * (2 ^ shell x 3)
            * (2 ^ shell x 4)) := by ring
      rw [heq] at h5
      exact h5
    exact key

/-- **Dyadic decomposition for `r²abcd ∼ N`** (the five-variable form used in the paper):
the sum over all tuples with `N ≤ r²abcd < 2N` is at most `(log₂(2N)+1)^5` times a bound
`M` for the shells, where the shells are indexed by `R,A,B,C,D` with `R²ABCD ≍ N` in the
precise sense of `shell_shape_five`. -/
theorem dyadic_decomposition_five (hN : 1 ≤ N) {s : Finset (Fin 5 → ℕ)}
    (hpos : ∀ x ∈ s, ∀ i, 1 ≤ x i)
    (hlo : ∀ x ∈ s, N ≤ (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4)
    (hhi : ∀ x ∈ s, (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4 < 2 * N)
    (F : (Fin 5 → ℕ) → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j : Fin 5 → ℕ, ‖∑ x ∈ s.filter (fun x => shell x = j), F x‖ ≤ M) :
    ‖∑ x ∈ s, F x‖ ≤ ((Nat.log2 (2 * N) + 1 : ℕ) : ℝ) ^ 5 * M := by
  refine dyadic_decomposition_complex (k := 5) (mult := multFive) hN one_le_multFive hpos
    ?_ F M hM0 ?_
  · intro x hx
    rw [prod_pow_multFive]
    exact hhi x hx
  · exact hM

/-- The number of shells occurring is at most `(log₂(2N)+1)^5`. -/
lemma card_shell_image_le_five (hN : 1 ≤ N) {s : Finset (Fin 5 → ℕ)}
    (hpos : ∀ x ∈ s, ∀ i, 1 ≤ x i)
    (hhi : ∀ x ∈ s, (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4 < 2 * N) :
    ((s.image shell).card : ℝ) ≤ ((Nat.log2 (2 * N) + 1 : ℕ) : ℝ) ^ 5 := by
  have h := card_shell_image_le (k := 5) (mult := multFive) hN one_le_multFive hpos
    (fun x hx => by rw [prod_pow_multFive]; exact hhi x hx)
  have : ((s.image shell).card : ℝ) ≤ (((Nat.log2 (2 * N) + 1) ^ 5 : ℕ) : ℝ) := by
    exact_mod_cast h
  simpa using this

/-- `log₂(2N) + 1 = log₂ N + 2`: the log-loss above is `(log₂ N + 2)^k`, i.e. `(log N)^k`
up to an absolute constant, which is what the paper writes as `(log N)^5`. -/
lemma log2_two_mul_add_one (hN : 1 ≤ N) : Nat.log2 (2 * N) + 1 = Nat.log2 N + 2 := by
  rw [Nat.log2_two_mul (by omega)]

/-- Five-variable dyadic decomposition with the log-loss written in terms of `log₂ N`. -/
theorem dyadic_decomposition_five' (hN : 1 ≤ N) {s : Finset (Fin 5 → ℕ)}
    (hpos : ∀ x ∈ s, ∀ i, 1 ≤ x i)
    (hlo : ∀ x ∈ s, N ≤ (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4)
    (hhi : ∀ x ∈ s, (x 0) ^ 2 * x 1 * x 2 * x 3 * x 4 < 2 * N)
    (F : (Fin 5 → ℕ) → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j : Fin 5 → ℕ, ‖∑ x ∈ s.filter (fun x => shell x = j), F x‖ ≤ M) :
    ‖∑ x ∈ s, F x‖ ≤ ((Nat.log2 N + 2 : ℕ) : ℝ) ^ 5 * M := by
  rw [← log2_two_mul_add_one hN]
  exact dyadic_decomposition_five hN hpos hlo hhi F M hM0 hM

end HurwitzDyadic

namespace Hurwitz

/-- nested sums over a product of four copies of `s` -/
theorem sum_prod_prod (s : Finset ℕ) (G : (ℕ × ℕ) × (ℕ × ℕ) → ℂ) :
    (∑ x ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), G x)
      = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, G ((a, b), (c, d)) := by
  rw [Finset.sum_product]
  simp only [Finset.sum_product]

theorem sum_prod4 (s : Finset ℕ) (F : ℕ × ℕ × ℕ × ℕ → ℂ) :
    (∑ x ∈ prod4 s, F x) = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, F (a, b, c, d) := by
  have hinj : ∀ x ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), ∀ y ∈ (s ×ˢ s) ×ˢ (s ×ˢ s),
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1, x.1.2, x.2.1, x.2.2)) x
        = (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1, x.1.2, x.2.1, x.2.2)) y → x = y := by
    rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ _ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  unfold prod4
  rw [Finset.sum_image hinj]
  exact sum_prod_prod s (fun x => F (x.1.1, x.1.2, x.2.1, x.2.2))

theorem mem_prod4 {s : Finset ℕ} {x : ℕ × ℕ × ℕ × ℕ} :
    x ∈ prod4 s ↔ x.1 ∈ s ∧ x.2.1 ∈ s ∧ x.2.2.1 ∈ s ∧ x.2.2.2 ∈ s := by
  unfold prod4
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hy
    exact ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact Finset.mem_image.mpr ⟨((x.1, x.2.1), (x.2.2.1, x.2.2.2)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, Finset.mem_product.mpr ⟨h3, h4⟩⟩, rfl⟩

/-- the paper's condition on `(m1,m2,n1,n2)` -/
def C1 (N : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : Prop :=
  x.1 * x.2.1 = x.2.2.1 * x.2.2.2 ∧ N ≤ x.1 * x.2.1 ∧ x.1 * x.2.1 < 2 * N ∧
    x.1 + x.2.1 ≠ x.2.2.1 + x.2.2.2

/-- the condition on `(a,b,c,d)` -/
def C2 (N : ℕ) (y : ℕ × ℕ × ℕ × ℕ) : Prop :=
  Nat.Coprime y.2.1 y.2.2.1 ∧ y.1 ≠ y.2.2.2 ∧ y.2.1 ≠ y.2.2.1 ∧
    inShell N (y.1 * y.2.1 * y.2.2.1 * y.2.2.2)

/-- the forward parametrization map -/
def phi (y : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (y.1 * y.2.1, y.2.2.1 * y.2.2.2, y.1 * y.2.2.1, y.2.1 * y.2.2.2)

/-- the inverse parametrization map -/
noncomputable def psi (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.gcd x.1 x.2.2.1, x.1 / Nat.gcd x.1 x.2.2.1, x.2.2.1 / Nat.gcd x.1 x.2.2.1,
    x.2.2.2 / (x.1 / Nat.gcd x.1 x.2.2.1))

instance decC1 (N : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : Decidable (C1 N x) := by unfold C1; infer_instance
instance decC2 (N : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : Decidable (C2 N x) := by unfold C2 inShell; infer_instance

theorem hurwitzSum_eq_prod4 (N : ℕ) (α : ℝ) :
    hurwitzSum N α = ∑ x ∈ prod4 (Finset.Icc 1 (2 * N)),
      (if C1 N x then e (α * ((x.1 : ℝ) + (x.2.1 : ℝ) - (x.2.2.1 : ℝ) - (x.2.2.2 : ℝ)))
        else 0) := by
  unfold hurwitzSum C1
  exact (sum_prod4 (Finset.Icc 1 (2 * N))
    (fun x => if x.1 * x.2.1 = x.2.2.1 * x.2.2.2 ∧ N ≤ x.1 * x.2.1 ∧
        x.1 * x.2.1 < 2 * N ∧ x.1 + x.2.1 ≠ x.2.2.1 + x.2.2.2 then
      e (α * ((x.1 : ℝ) + (x.2.1 : ℝ) - (x.2.2.1 : ℝ) - (x.2.2.2 : ℝ))) else 0)).symm

theorem Fsum_eq_prod4 (N : ℕ) (f : ℤ → ℂ) :
    Fsum N f = ∑ x ∈ prod4 (Finset.Icc 1 (2 * N)),
      (if C2 N x then f (((x.1 : ℤ) - x.2.2.2) * ((x.2.1 : ℤ) - x.2.2.1)) else 0) := by
  unfold Fsum C2 inShell
  exact (sum_prod4 (Finset.Icc 1 (2 * N))
    (fun x => if Nat.Coprime x.2.1 x.2.2.1 ∧ x.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.1 ∧
        (N ≤ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 ∧ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 < 2 * N) then
      f (((x.1 : ℤ) - x.2.2.2) * ((x.2.1 : ℤ) - x.2.2.1)) else 0)).symm

end Hurwitz

namespace Hurwitz

theorem C2_pos {N : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (hN1 : 1 ≤ N) (h : C2 N y) :
    0 < y.1 ∧ 0 < y.2.1 ∧ 0 < y.2.2.1 ∧ 0 < y.2.2.2 := by
  obtain ⟨-, -, -, hS⟩ := h
  rw [inShell] at hS
  obtain ⟨hle, hlt⟩ := hS
  have hprod : 1 ≤ y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := le_trans hN1 hle
  have k1 : 0 < y.1 := by
    rcases Nat.eq_zero_or_pos y.1 with h0 | hp
    · rw [h0] at hprod; simp at hprod
    · exact hp
  have k2 : 0 < y.2.1 := by
    rcases Nat.eq_zero_or_pos y.2.1 with h0 | hp
    · rw [h0] at hprod; simp at hprod
    · exact hp
  have k3 : 0 < y.2.2.1 := by
    rcases Nat.eq_zero_or_pos y.2.2.1 with h0 | hp
    · rw [h0] at hprod; simp at hprod
    · exact hp
  have k4 : 0 < y.2.2.2 := by
    rcases Nat.eq_zero_or_pos y.2.2.2 with h0 | hp
    · rw [h0] at hprod; simp at hprod
    · exact hp
  exact ⟨k1, k2, k3, k4⟩

/-- `C2` implies `C1` for the image `phi` -/
theorem phi_C1 {N : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (h : C2 N y) : C1 N (phi y) := by
  obtain ⟨hcop, had, hbc, hS⟩ := h
  rw [inShell] at hS
  obtain ⟨hle, hlt⟩ := hS
  have hne : y.1 * y.2.1 + y.2.2.1 * y.2.2.2 ≠ y.1 * y.2.2.1 + y.2.1 * y.2.2.2 :=
    (HurwitzLemma5.param_sum_ne_iff rfl rfl rfl rfl).mpr ⟨had, hbc⟩
  exact ⟨by simp only [phi]; ring, by simp only [phi]; nlinarith [hle],
    by simp only [phi]; nlinarith [hlt], by simp only [phi]; exact hne⟩

/-- the product identity underlying the summand comparison -/
theorem phi_sum_identity {N : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (h : C2 N y) :
    ((phi y).1 : ℤ) + ((phi y).2.1 : ℤ) - ((phi y).2.2.1 : ℤ) - ((phi y).2.2.2 : ℤ)
      = ((y.1 : ℤ) - (y.2.2.2 : ℤ)) * ((y.2.1 : ℤ) - (y.2.2.1 : ℤ)) := by
  simp only [phi]
  push_cast
  ring

/-- if all four factors are positive and the product is `< 2N`, each lies in `[1, 2N]` -/
theorem box_of_prod {N a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * b * c * d < 2 * N) :
    a ∈ Finset.Icc 1 (2 * N) ∧ b ∈ Finset.Icc 1 (2 * N) ∧
      c ∈ Finset.Icc 1 (2 * N) ∧ d ∈ Finset.Icc 1 (2 * N) := by
  have hbcd : 0 < b * c * d := Nat.mul_pos (Nat.mul_pos hb hc) hd
  have hacd : 0 < a * c * d := Nat.mul_pos (Nat.mul_pos ha hc) hd
  have habd : 0 < a * b * d := Nat.mul_pos (Nat.mul_pos ha hb) hd
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have e1 : a ≤ a * b * c * d := by
    calc a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * (b * c * d) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      _ = a * b * c * d := by ring
  have e2 : b ≤ a * b * c * d := by
    calc b = b * 1 := (Nat.mul_one b).symm
      _ ≤ b * (a * c * d) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      _ = a * b * c * d := by ring
  have e3 : c ≤ a * b * c * d := by
    calc c = c * 1 := (Nat.mul_one c).symm
      _ ≤ c * (a * b * d) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      _ = a * b * c * d := by ring
  have e4 : d ≤ a * b * c * d := by
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * (a * b * c) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      _ = a * b * c * d := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.mem_Icc] <;> omega

/-- `a ≤ a * b * c * d` when the other factors are positive -/
theorem le_prod_four {a b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    a ≤ a * b * c * d := by
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * (b * c * d) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    _ = a * b * c * d := by ring

end Hurwitz

namespace Hurwitz

theorem psi_C2 {N : ℕ} {x : ℕ × ℕ × ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2.1)
    (h : C1 N x) : C2 N (psi x) := by
  obtain ⟨heq, hN, hN2, hne⟩ := h
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hm1, hn1, hm2, hn2, hcop⟩ :=
    HurwitzLemma5.param_exists h1 h2 heq
  have hg : Nat.gcd x.1 x.2.2.1 = a := by
    rw [hm1, hn1, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
  have hb' : x.1 / Nat.gcd x.1 x.2.2.1 = b := by
    rw [hg, hm1]; exact Nat.mul_div_cancel_left b ha
  have hc' : x.2.2.1 / Nat.gcd x.1 x.2.2.1 = c := by
    rw [hg, hn1]; exact Nat.mul_div_cancel_left c ha
  have hd' : x.2.2.2 / (x.1 / Nat.gcd x.1 x.2.2.1) = d := by
    rw [hb', hn2]; exact Nat.mul_div_cancel_left d hb
  rw [hg] at hb' hc' hd'
  rw [hb'] at hd'
  have hpsi : psi x = (a, b, c, d) := by simp only [psi, hg, hb', hc', hd']
  have hne' : a ≠ d ∧ b ≠ c := (HurwitzLemma5.param_sum_ne_iff hm1 hn1 hm2 hn2).mp hne
  have hprod : a * b * c * d = x.1 * x.2.1 := by rw [hm1, hm2]; ring
  rw [hpsi]
  refine ⟨hcop, hne'.1, hne'.2, ?_⟩
  rw [inShell]
  exact ⟨by rw [hprod]; exact hN, by rw [hprod]; exact hN2⟩

theorem psi_box {N : ℕ} {x : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ N) (h : C1 N x) :
    psi x ∈ prod4 (Finset.Icc 1 (2 * N)) := by
  obtain ⟨heq, hNle, hNlt, hne⟩ := h
  have h1 : 0 < x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with h0 | hp
    · rw [h0, Nat.zero_mul] at hNle; omega
    · exact hp
  have h2 : 0 < x.2.1 := by
    rcases Nat.eq_zero_or_pos x.2.1 with h0 | hp
    · rw [h0, Nat.mul_zero] at hNle; omega
    · exact hp
  have hC2 : C2 N (psi x) := psi_C2 h1 h2 ⟨heq, hNle, hNlt, hne⟩
  have hS := hC2.2.2.2
  rw [inShell] at hS
  obtain ⟨hle, hlt⟩ := hS
  obtain ⟨ha, hb, hc, hd⟩ := C2_pos hN hC2
  obtain ⟨e1, e2, e3, e4⟩ := box_of_prod ha hb hc hd hlt
  rw [mem_prod4]; exact ⟨e1, e2, e3, e4⟩

theorem phi_box {N : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ N) (h : C2 N y) :
    phi y ∈ prod4 (Finset.Icc 1 (2 * N)) := by
  have hS := h.2.2.2
  rw [inShell] at hS
  obtain ⟨hle, hlt⟩ := hS
  obtain ⟨ha, hb, hc, hd⟩ := C2_pos hN h
  have hprod : y.1 * y.2.1 * y.2.2.1 * y.2.2.2 < 2 * N := hlt
  have h1 : (phi y).1 < 2 * N := by
    have h2 : (phi y).1 ≤ y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by
      simp only [phi]
      calc y.1 * y.2.1 = y.1 * y.2.1 * 1 := (Nat.mul_one _).symm
        _ ≤ y.1 * y.2.1 * (y.2.2.1 * y.2.2.2) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
        _ = y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by ring
    omega
  have h2 : (phi y).2.1 < 2 * N := by
    have h2' : (phi y).2.1 ≤ y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by
      simp only [phi]
      calc y.2.2.1 * y.2.2.2 = y.2.2.1 * y.2.2.2 * 1 := (Nat.mul_one _).symm
        _ ≤ y.2.2.1 * y.2.2.2 * (y.1 * y.2.1) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
        _ = y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by ring
    omega
  have h3 : (phi y).2.2.1 < 2 * N := by
    have h3' : (phi y).2.2.1 ≤ y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by
      simp only [phi]
      calc y.1 * y.2.2.1 = y.1 * y.2.2.1 * 1 := (Nat.mul_one _).symm
        _ ≤ y.1 * y.2.2.1 * (y.2.1 * y.2.2.2) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
        _ = y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by ring
    omega
  have h4 : (phi y).2.2.2 < 2 * N := by
    have h4' : (phi y).2.2.2 ≤ y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by
      simp only [phi]
      calc y.2.1 * y.2.2.2 = y.2.1 * y.2.2.2 * 1 := (Nat.mul_one _).symm
        _ ≤ y.2.1 * y.2.2.2 * (y.1 * y.2.2.1) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
        _ = y.1 * y.2.1 * y.2.2.1 * y.2.2.2 := by ring
    omega
  rw [mem_prod4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.mem_Icc]
  · exact ⟨by simp only [phi]; exact Nat.mul_pos ha hb, by omega⟩
  · exact ⟨by simp only [phi]; exact Nat.mul_pos hc hd, by omega⟩
  · exact ⟨by simp only [phi]; exact Nat.mul_pos ha hc, by omega⟩
  · exact ⟨by simp only [phi]; exact Nat.mul_pos hb hd, by omega⟩

end Hurwitz

namespace Hurwitz

theorem phi_psi {N : ℕ} {x : ℕ × ℕ × ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2.1)
    (h : C1 N x) : phi (psi x) = x := by
  obtain ⟨heq, -, -, -⟩ := h
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hm1, hn1, hm2, hn2, hcop⟩ :=
    HurwitzLemma5.param_exists h1 h2 heq
  have hg : Nat.gcd x.1 x.2.2.1 = a := by
    rw [hm1, hn1, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
  have hb' : x.1 / Nat.gcd x.1 x.2.2.1 = b := by
    rw [hg, hm1]; exact Nat.mul_div_cancel_left b ha
  have hc' : x.2.2.1 / Nat.gcd x.1 x.2.2.1 = c := by
    rw [hg, hn1]; exact Nat.mul_div_cancel_left c ha
  have hd' : x.2.2.2 / (x.1 / Nat.gcd x.1 x.2.2.1) = d := by
    rw [hb', hn2]; exact Nat.mul_div_cancel_left d hb
  rw [hg] at hb' hc' hd'
  rw [hb'] at hd'
  have hpsi : psi x = (a, b, c, d) := by simp only [psi, hg, hb', hc', hd']
  rw [hpsi]
  simp only [phi]
  exact Prod.ext hm1.symm (Prod.ext hm2.symm (Prod.ext hn1.symm hn2.symm))

theorem psi_phi {N : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ N) (h : C2 N y) :
    psi (phi y) = y := by
  obtain ⟨ha, hb, hc0, hd⟩ := C2_pos hN h
  have hcop : y.2.1.Coprime y.2.2.1 := h.1
  have hg : Nat.gcd (phi y).1 (phi y).2.2.1 = y.1 := by
    simp only [phi]
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
  have e1 : (phi y).1 / Nat.gcd (phi y).1 (phi y).2.2.1 = y.2.1 := by
    rw [hg]; simp only [phi]; exact Nat.mul_div_cancel_left y.2.1 ha
  have e2 : (phi y).2.2.1 / Nat.gcd (phi y).1 (phi y).2.2.1 = y.2.2.1 := by
    rw [hg]; simp only [phi]; exact Nat.mul_div_cancel_left y.2.2.1 ha
  have e3 : (phi y).2.2.2 / ((phi y).1 / Nat.gcd (phi y).1 (phi y).2.2.1) = y.2.2.2 := by
    rw [e1]; simp only [phi]; exact Nat.mul_div_cancel_left y.2.2.2 hb
  refine Prod.ext hg (Prod.ext e1 (Prod.ext e2 ?_))
  exact e3

end Hurwitz

namespace Hurwitz

theorem pos_of_C1 {N : ℕ} {x : ℕ × ℕ × ℕ × ℕ} (hN : 1 ≤ N) (h : C1 N x) :
    0 < x.1 ∧ 0 < x.2.1 := by
  obtain ⟨heq, hle, hlt, hne⟩ := h
  have hp : 1 ≤ x.1 * x.2.1 := le_trans hN hle
  constructor
  · rcases Nat.eq_zero_or_pos x.1 with h0 | h
    · rw [h0, Nat.zero_mul] at hp; omega
    · exact h
  · rcases Nat.eq_zero_or_pos x.2.1 with h0 | h
    · rw [h0, Nat.mul_zero] at hp; omega
    · exact h

/-- **the bridge**: the paper's quadruple sum equals the parametrized sum -/
theorem hurwitzSum_eq_Fsum (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    hurwitzSum N α = Fsum N (fun k => e (α * (k : ℝ))) := by
  rw [hurwitzSum_eq_prod4, Fsum_eq_prod4]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' psi phi ?_ ?_ ?_ ?_ ?_
  · -- psi maps C1 into C2
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, hC1⟩ := hx
    obtain ⟨h1, h2⟩ := pos_of_C1 hN hC1
    exact Finset.mem_filter.mpr ⟨psi_box hN hC1, psi_C2 h1 h2 hC1⟩
  · -- phi maps C2 into C1
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨-, hC2⟩ := hy
    exact Finset.mem_filter.mpr ⟨phi_box hN hC2, phi_C1 hC2⟩
  · -- phi (psi x) = x
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, hC1⟩ := hx
    obtain ⟨h1, h2⟩ := pos_of_C1 hN hC1
    exact phi_psi h1 h2 hC1
  · -- psi (phi y) = y
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨-, hC2⟩ := hy
    exact psi_phi hN hC2
  · -- the summands agree
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, hC1⟩ := hx
    obtain ⟨h1, h2⟩ := pos_of_C1 hN hC1
    have hC2 : C2 N (psi x) := psi_C2 h1 h2 hC1
    have hid := phi_sum_identity hC2
    rw [phi_psi h1 h2 hC1] at hid
    have harg : ((x.1 : ℝ) + (x.2.1 : ℝ) - (x.2.2.1 : ℝ) - (x.2.2.2 : ℝ))
        = ((((psi x).1 : ℤ) - ((psi x).2.2.2 : ℤ)) * (((psi x).2.1 : ℤ) - ((psi x).2.2.1 : ℤ)) : ℤ) := by
      push_cast
      exact_mod_cast hid
    rw [harg]

end Hurwitz

namespace Hurwitz

/-- the dyadic shells `[2^k, 2^{k+1})` for `k < K` partition `[1, 2^K)` -/
theorem sum_dyadic (K : ℕ) (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 (2 ^ K - 1), g n)
      = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), g n := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc 1 (2 ^ (K + 1) - 1)
        = Finset.Icc 1 (2 ^ K - 1) ∪ Finset.Icc (2 ^ K) (2 ^ (K + 1) - 1) := by
      have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      have hmono : 2 ^ K ≤ 2 ^ (K + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hn : n ≤ 2 ^ K - 1
        · exact Or.inl ⟨h1, hn⟩
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨by omega, h2⟩
    rw [hsplit, Finset.sum_union]
    · rw [ih, Finset.sum_range_succ]
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      simp only [Finset.mem_Icc] at hx hx'
      omega

/-- extending a sum whose summand vanishes outside the range -/
theorem sum_Icc_extend {M M' : ℕ} (hM : M ≤ M') (g : ℕ → ℂ)
    (hzero : ∀ n, M < n → n ≤ M' → g n = 0) :
    (∑ n ∈ Finset.Icc 1 M, g n) = ∑ n ∈ Finset.Icc 1 M', g n := by
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    have h1 : 1 ≤ x := hx.1
    have h2 : x ≤ M' := hx.2
    have h3 : M < x := by
      by_contra hcon
      exact hx' ⟨h1, by omega⟩
    exact hzero x h3 h2

end Hurwitz

namespace Hurwitz

/-- the general (weighted) shell sum -/
noncomputable def shellG (N : ℕ) (f : ℤ → ℂ) (kR kA kB kC kD : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1), (ArithmeticFunction.moebius r : ℂ) *
    ∑ a ∈ Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1),
    ∑ b ∈ Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1),
    ∑ c ∈ Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1),
    ∑ d ∈ Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1),
      T' N f r a b c d

/-- `T'` vanishes once one of `a,b,c,d` exceeds `2N` -/
theorem T'_eq_zero_of_lt {N : ℕ} {f : ℤ → ℂ} {r a b c d : ℕ}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (h : 2 * N < a) : T' N f r a b c d = 0 := by
  have hbig : 2 * N < r ^ 2 * (a * b * c * d) := by
    have hle : a ≤ r ^ 2 * (a * b * c * d) := by
      have h1 : 1 ≤ r ^ 2 * (b * c * d) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc a = a * 1 := (Nat.mul_one a).symm
        _ ≤ a * (r ^ 2 * (b * c * d)) := Nat.mul_le_mul_left a h1
        _ = r ^ 2 * (a * b * c * d) := by ring
    omega
  simp only [T', inShell]
  rw [if_neg (by omega)]

end Hurwitz

namespace Hurwitz

/-- the summand of `shellSum`, as a standalone function -/
noncomputable def shellTerm (N : ℕ) (α : ℝ) (r a b c d : ℕ) : ℂ :=
  if N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c then
    (ArithmeticFunction.moebius r : ℝ) *
      e (α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)))
  else 0

/-- `shellSum` as an explicit five-fold sum of `shellTerm`s -/
theorem shellSum_eq_terms (N : ℕ) (α : ℝ) (kR kA kB kC kD : ℕ) :
    shellSum N α kR kA kB kC kD
      = ∑ r ∈ Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1),
        ∑ a ∈ Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1),
        ∑ b ∈ Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1),
        ∑ c ∈ Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1),
        ∑ d ∈ Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1), shellTerm N α r a b c d := rfl

/-- `star (e t) = e (-t)`: the character is conjugated under negation -/
theorem star_e (t : ℝ) : star (e t) = e (-t) := by
  simp only [e]
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- the summand is invariant under `(b,c) ↦ (c,b)` up to conjugation -/
theorem star_shellTerm (N : ℕ) (α : ℝ) (r a b c d : ℕ) :
    star (shellTerm N α r a b c d) = shellTerm N α r a c b d := by
  have hprod : r ^ 2 * a * c * b * d = r ^ 2 * a * b * c * d := by ring
  unfold shellTerm
  by_cases h : N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c
  · have h' : N ≤ r ^ 2 * a * c * b * d ∧ r ^ 2 * a * c * b * d < 2 * N ∧ a ≠ d ∧ c ≠ b := by
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨by rwa [hprod], by rwa [hprod], h3, fun hh => h4 hh.symm⟩
    have hmu : star (((ArithmeticFunction.moebius r : ℝ)) : ℂ)
        = (((ArithmeticFunction.moebius r : ℝ)) : ℂ) := by simp
    have harg : -(α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)))
        = α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((c : ℝ) - (b : ℝ)) := by ring
    rw [if_pos h, if_pos h', star_mul, star_e, hmu, harg, mul_comm]
  · have h' : ¬ (N ≤ r ^ 2 * a * c * b * d ∧ r ^ 2 * a * c * b * d < 2 * N ∧ a ≠ d ∧ c ≠ b) := by
      intro hh
      obtain ⟨h1, h2, h3, h4⟩ := hh
      exact h ⟨by rwa [hprod] at h1, by rwa [hprod] at h2, h3, fun hh' => h4 hh'.symm⟩
    rw [if_neg h, if_neg h', star_zero]

/-- swapping the two adjacent block sums and transposing the indices -/
theorem sum_blocks_swap {s t : Finset ℕ} (F : ℕ → ℕ → ℂ) :
    (∑ x ∈ s, ∑ y ∈ t, F y x) = ∑ x ∈ t, ∑ y ∈ s, F x y := by
  rw [Finset.sum_comm]

namespace Hurwitz

/-! ## Swapping `a` and `d` in a dyadic shell (target T1)

The summand of `shellSum` is invariant up to complex conjugation under `(a,d) ↦ (d,a)`,
because `e(-x) = star (e x)` and `‖star z‖ = ‖z‖`.  Hence the `a`-sum and the `d`-sum
can be exchanged at the cost of conjugating the whole sum, which does not change the norm.
-/

/-- the summand of `shellSum`, as a named function -/
private noncomputable def shellTermM2 (N : ℕ) (α : ℝ) (r a b c d : ℕ) : ℂ :=
  if N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c then
    (ArithmeticFunction.moebius r : ℝ) *
      e (α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)))
  else 0

private lemma shellSum_unfoldM2 (N : ℕ) (α : ℝ) (kR kA kB kC kD : ℕ) :
    shellSum N α kR kA kB kC kD
      = ∑ r ∈ Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1),
        ∑ a ∈ Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1),
        ∑ b ∈ Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1),
        ∑ c ∈ Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1),
        ∑ d ∈ Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1), shellTermM2 N α r a b c d := rfl

/-- `e` takes values on the unit circle, so conjugating is negating the argument. -/
theorem star_e_eq_e_neg (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  rw [Complex.ofReal_neg]
  ring

private lemma star_real_cast (x : ℝ) : star ((x : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma shellTerm_cond_swap (N : ℕ) (r a b c d : ℕ) :
    (N ≤ r ^ 2 * d * b * c * a ∧ r ^ 2 * d * b * c * a < 2 * N ∧ d ≠ a ∧ b ≠ c)
      ↔ (N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c) := by
  have h : r ^ 2 * d * b * c * a = r ^ 2 * a * b * c * d := by ring
  rw [h]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, fun hh => h3 hh.symm, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, fun hh => h3 hh.symm, h4⟩

/-- the summand is the conjugate of its `(a,d)`-swap -/
private lemma shellTermM2_star (N : ℕ) (α : ℝ) (r a b c d : ℕ) :
    shellTermM2 N α r d b c a = star (shellTermM2 N α r a b c d) := by
  unfold shellTermM2
  by_cases h : N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c
  · rw [if_pos ((shellTerm_cond_swap N r a b c d).mpr h), if_pos h]
    rw [star_mul, star_e_eq_e_neg, star_real_cast]
    have hXY : -(α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)))
        = α * (r : ℝ) * ((d : ℝ) - (a : ℝ)) * ((b : ℝ) - (c : ℝ)) := by ring
    rw [hXY, mul_comm]
  · rw [if_neg (fun hh => h ((shellTerm_cond_swap N r a b c d).mp hh)), if_neg h, star_zero]

/-- swap the third and fourth of four nested sums -/
private lemma swap34_inner (A B C D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d)
      = ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, g a b c d :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- swap the second and third of four nested sums -/
private lemma swap23_inner (A B C D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d)
      = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, g a b c d :=
  Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- exchange the first and fourth of four nested sums (a chain of adjacent swaps) -/
theorem sum4_swap14 (A B C D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d)
      = ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, ∑ a ∈ A, g a b c d := by
  calc (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d)
      = ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, g a b c d := swap34_inner A B C D g
    _ = ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, g a b c d :=
          swap23_inner A B D C fun a b d c => g a b c d
    _ = ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, g a b c d := Finset.sum_comm
    _ = ∑ d ∈ D, ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, g a b c d :=
          swap23_inner D A B C fun d a b c => g a b c d
    _ = ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, ∑ a ∈ A, g a b c d :=
          swap34_inner D B A C fun d b a c => g a b c d

/-- exchange the second and third of four nested sums -/
theorem sum4_swap23 (A B C D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d)
      = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, g a b c d :=
  swap23_inner A B C D g

/-- exchange the outer and inner pairs: `(a,b,c,d) ↦ (b,a,d,c)` -/
theorem sum4_swap_ab_cd (A B C D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d)
      = ∑ b ∈ B, ∑ a ∈ A, ∑ d ∈ D, ∑ c ∈ C, g a b c d :=
  (Finset.sum_comm).trans
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm)

/-- `star` pushed through four nested sums -/
theorem star_sum4 (A B C D : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    star (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d)
      = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, star (F a b c d) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_sum]

/-- a four-fold sum whose summand is conjugated by the `(a,d)`-swap is conjugated
as a whole when the `a`- and `d`-ranges are exchanged -/
theorem sum4_star_swap14 (A B C D : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hF : ∀ a b c d, F d b c a = star (F a b c d)) :
    (∑ a ∈ D, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ A, F a b c d)
      = star (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) := by
  rw [star_sum4]
  rw [show (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, star (F a b c d))
        = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F d b c a from
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => (hF a b c d).symm]
  exact (sum4_swap14 A B C D fun a b c d => F d b c a).symm

/-- (1) swapping `a` and `d` preserves the norm (the summand is conjugated) -/
theorem shellSum_swap_ad (N : ℕ) (α : ℝ) (kR kA kB kC kD : ℕ) :
    ‖shellSum N α kR kA kB kC kD‖ = ‖shellSum N α kR kD kB kC kA‖ := by
  have key : shellSum N α kR kD kB kC kA = star (shellSum N α kR kA kB kC kD) := by
    rw [shellSum_unfoldM2, shellSum_unfoldM2, star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact sum4_star_swap14 _ _ _ _ _ fun a b c d => shellTermM2_star N α r a b c d
  rw [key, norm_star]


/-- (2) swapping `b` and `c` preserves the norm (the summand is conjugated) -/
theorem shellSum_swap_bc (N : ℕ) (α : ℝ) (kR kA kB kC kD : ℕ) :
    ‖shellSum N α kR kA kB kC kD‖ = ‖shellSum N α kR kA kC kB kD‖ := by
  have hstar : shellSum N α kR kA kC kB kD = star (shellSum N α kR kA kB kC kD) := by
    rw [shellSum_eq_terms, shellSum_eq_terms]
    simp only [star_sum, star_shellTerm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => ?_))
    exact (sum_blocks_swap (s := Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1))
      (t := Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1))
      (fun b c => ∑ d ∈ Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1), shellTerm N α r a b c d)).symm
  rw [hstar, norm_star]


theorem sum4_perm {A B C D : Finset ℕ} (G : ℕ → ℕ → ℕ → ℕ → ℂ)
    (h : ∀ a b c d, G b a d c = G a b c d) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, G a b c d)
      = (∑ a ∈ B, ∑ b ∈ A, ∑ c ∈ D, ∑ d ∈ C, G a b c d) := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, G a b c d
      = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, G a b c d := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ d ∈ D, ∑ c ∈ C, G a b c d := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
          exact Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ d ∈ D, ∑ c ∈ C, G b a d c := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ =>
            Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ => ?_))))
          exact (h a b c d).symm

/-- the `(a,b,c,d) ↦ (b,a,d,c)` invariance of the shell summand, for fixed `r` -/
theorem shell_itep_perm (N r : ℕ) (α : ℝ) (a b c d : ℕ) :
    (if N ≤ r ^ 2 * b * a * d * c ∧ r ^ 2 * b * a * d * c < 2 * N ∧ b ≠ c ∧ a ≠ d then
        (ArithmeticFunction.moebius r : ℝ) *
          e (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)) * ((a : ℝ) - (d : ℝ)))
      else 0)
      = (if N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c then
          (ArithmeticFunction.moebius r : ℝ) *
            e (α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)))
        else 0) := by
  have hprod : r ^ 2 * b * a * d * c = r ^ 2 * a * b * c * d := by ring
  have harg : α * (r : ℝ) * ((b : ℝ) - (c : ℝ)) * ((a : ℝ) - (d : ℝ))
      = α * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)) := by ring
  have hcond : (N ≤ r ^ 2 * b * a * d * c ∧ r ^ 2 * b * a * d * c < 2 * N ∧ b ≠ c ∧ a ≠ d)
      ↔ (N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c) := by
    rw [hprod]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, h4, h3⟩
  exact if_congr hcond (by rw [harg]) rfl

/-- (3) swapping the pairs `(a,d)` and `(b,c)` preserves the sum -/
theorem shellSum_swap_abcd (N : ℕ) (α : ℝ) (kR kA kB kC kD : ℕ) :
    shellSum N α kR kA kB kC kD = shellSum N α kR kB kA kD kC := by
  unfold shellSum
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact sum4_perm _ (shell_itep_perm N r α)

/-- the `r`-summand vanishes beyond `√(2N)` -/

private theorem T'_eq_zero_of_prod {N : ℕ} {f : ℤ → ℂ} {r a b c d : ℕ} (hr : 1 ≤ r)
    (h : 2 * N < a * b * c * d) : T' N f r a b c d = 0 := by
  unfold T' inShell
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hmul : a * b * c * d ≤ r ^ 2 * (a * b * c * d) := by
    calc a * b * c * d = 1 * (a * b * c * d) := by ring
      _ ≤ r ^ 2 * (a * b * c * d) := by exact Nat.mul_le_mul_right _ hr2
  rw [if_neg (by omega)]

/-- `a * b * c * d` dominates `a` when the other three are positive. -/
private theorem prod_ge_a {a b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    a ≤ a * b * c * d := by
  have h : 1 ≤ b * c * d := by
    have h0 : 0 < b * c * d := by positivity
    omega
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * (b * c * d) := Nat.mul_le_mul_left a h
    _ = a * b * c * d := by ring

/-- `a * b * c * d` dominates `b` when the other three are positive. -/
private theorem prod_ge_b {a b c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    b ≤ a * b * c * d := by
  have h : 1 ≤ a * c * d := by
    have h0 : 0 < a * c * d := by positivity
    omega
  calc b = b * 1 := (Nat.mul_one b).symm
    _ ≤ b * (a * c * d) := Nat.mul_le_mul_left b h
    _ = a * b * c * d := by ring

/-- `a * b * c * d` dominates `c` when the other three are positive. -/
private theorem prod_ge_c {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    c ≤ a * b * c * d := by
  have h : 1 ≤ a * b * d := by
    have h0 : 0 < a * b * d := by positivity
    omega
  calc c = c * 1 := (Nat.mul_one c).symm
    _ ≤ c * (a * b * d) := Nat.mul_le_mul_left c h
    _ = a * b * c * d := by ring

/-- `a * b * c * d` dominates `d` when the other three are positive. -/
private theorem prod_ge_d {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    d ≤ a * b * c * d := by
  have h : 1 ≤ a * b * c := by
    have h0 : 0 < a * b * c := by positivity
    omega
  calc d = d * 1 := (Nat.mul_one d).symm
    _ ≤ d * (a * b * c) := Nat.mul_le_mul_left d h
    _ = a * b * c * d := by ring

private theorem T'_eq_zero_of_a_le {N : ℕ} {f : ℤ → ℂ} {r a b c d : ℕ} (hr : 1 ≤ r)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (h : 2 * N < a) : T' N f r a b c d = 0 :=
  T'_eq_zero_of_prod hr (lt_of_lt_of_le h (prod_ge_a hb hc hd))

private theorem T'_eq_zero_of_b_le {N : ℕ} {f : ℤ → ℂ} {r a b c d : ℕ} (hr : 1 ≤ r)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hd : 1 ≤ d) (h : 2 * N < b) : T' N f r a b c d = 0 :=
  T'_eq_zero_of_prod hr (lt_of_lt_of_le h (prod_ge_b ha hc hd))

private theorem T'_eq_zero_of_c_le {N : ℕ} {f : ℤ → ℂ} {r a b c d : ℕ} (hr : 1 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (h : 2 * N < c) : T' N f r a b c d = 0 :=
  T'_eq_zero_of_prod hr (lt_of_lt_of_le h (prod_ge_c ha hb hd))

private theorem T'_eq_zero_of_d_le {N : ℕ} {f : ℤ → ℂ} {r a b c d : ℕ} (hr : 1 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : 2 * N < d) : T' N f r a b c d = 0 :=
  T'_eq_zero_of_prod hr (lt_of_lt_of_le h (prod_ge_d ha hb hc))

/-- extending the four inner summation ranges from `[1,2N]` to `[1,M]` -/
private theorem inner_extend {N M : ℕ} (hM : 2 * N ≤ M) {f : ℤ → ℂ} {r : ℕ} (hr : 1 ≤ r) :
    (∑ a ∈ Finset.Icc 1 (2 * N), ∑ b ∈ Finset.Icc 1 (2 * N), ∑ c ∈ Finset.Icc 1 (2 * N),
        ∑ d ∈ Finset.Icc 1 (2 * N), T' N f r a b c d)
      = ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, ∑ c ∈ Finset.Icc 1 M,
        ∑ d ∈ Finset.Icc 1 M, T' N f r a b c d := by
  refine (sum_Icc_extend hM (fun a => ∑ b ∈ Finset.Icc 1 (2 * N), ∑ c ∈ Finset.Icc 1 (2 * N),
      ∑ d ∈ Finset.Icc 1 (2 * N), T' N f r a b c d) ?_).trans ?_
  · intro n hn _
    exact Finset.sum_eq_zero (fun b hb => Finset.sum_eq_zero (fun c hc => Finset.sum_eq_zero
      (fun d hd => T'_eq_zero_of_a_le hr (mem_Icc.mp hb).1 (mem_Icc.mp hc).1 (mem_Icc.mp hd).1 hn)))
  · refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    refine (sum_Icc_extend hM (fun b => ∑ c ∈ Finset.Icc 1 (2 * N), ∑ d ∈ Finset.Icc 1 (2 * N),
      T' N f r a b c d) ?_).trans ?_
    · intro n hn _
      exact Finset.sum_eq_zero (fun c hc => Finset.sum_eq_zero (fun d hd =>
        T'_eq_zero_of_b_le hr ha1 (mem_Icc.mp hc).1 (mem_Icc.mp hd).1 hn))
    · refine Finset.sum_congr rfl (fun b hb => ?_)
      have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
      refine (sum_Icc_extend hM (fun c => ∑ d ∈ Finset.Icc 1 (2 * N), T' N f r a b c d) ?_).trans ?_
      · intro n hn _
        exact Finset.sum_eq_zero (fun d hd => T'_eq_zero_of_c_le hr ha1 hb1 (mem_Icc.mp hd).1 hn)
      · refine Finset.sum_congr rfl (fun c hc => ?_)
        have hc1 : 1 ≤ c := (mem_Icc.mp hc).1
        exact sum_Icc_extend hM (fun d => T' N f r a b c d)
          (fun n hn _ => T'_eq_zero_of_d_le hr ha1 hb1 hc1 hn)

/-! ## The dyadic decomposition of a nested sum -/

/-- the dyadic shell `[2^k, 2^{k+1})` -/
private def dsh (k : ℕ) : Finset ℕ := Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)

/-- decompose the innermost sum of a two-fold nested sum, pulling the shell index out -/
private theorem pull1 {K : ℕ} (s : Finset ℕ) (T : ℕ → ℕ → ℂ) :
    (∑ x ∈ s, ∑ y ∈ Finset.Icc 1 (2 ^ K - 1), T x y)
      = ∑ k ∈ Finset.range K, ∑ x ∈ s, ∑ y ∈ dsh k, T x y := by
  rw [Finset.sum_comm (s := Finset.range K) (t := s)]
  exact Finset.sum_congr rfl (fun x _ => sum_dyadic K (fun y => T x y))

private theorem pull2 {K : ℕ} (s1 s2 : Finset ℕ) (T : ℕ → ℕ → ℕ → ℂ) :
    (∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ y ∈ Finset.Icc 1 (2 ^ K - 1), T x1 x2 y)
      = ∑ k ∈ Finset.range K, ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ y ∈ dsh k, T x1 x2 y :=
  (Finset.sum_congr rfl (fun x1 _ => pull1 (K := K) s2 (fun x2 y => T x1 x2 y))).trans
    Finset.sum_comm

private theorem pull3 {K : ℕ} (s1 s2 s3 : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ y ∈ Finset.Icc 1 (2 ^ K - 1), T x1 x2 x3 y)
      = ∑ k ∈ Finset.range K, ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ y ∈ dsh k, T x1 x2 x3 y :=
  (Finset.sum_congr rfl (fun x1 _ => pull2 (K := K) s2 s3 (fun x2 x3 y => T x1 x2 x3 y))).trans
    Finset.sum_comm

private theorem pull4 {K : ℕ} (s1 s2 s3 s4 : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x4 ∈ s4, ∑ y ∈ Finset.Icc 1 (2 ^ K - 1),
        T x1 x2 x3 x4 y)
      = ∑ k ∈ Finset.range K, ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x4 ∈ s4, ∑ y ∈ dsh k,
          T x1 x2 x3 x4 y :=
  (Finset.sum_congr rfl (fun x1 _ => pull3 (K := K) s2 s3 s4 (fun x2 x3 x4 y => T x1 x2 x3 x4 y))).trans
    Finset.sum_comm

/-- the five-fold dyadic decomposition of a nested sum over `[1, 2^K-1]` -/
private theorem dyadic5_decomp {K : ℕ} (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ Finset.Icc 1 (2 ^ K - 1), ∑ a ∈ Finset.Icc 1 (2 ^ K - 1),
        ∑ b ∈ Finset.Icc 1 (2 ^ K - 1), ∑ c ∈ Finset.Icc 1 (2 ^ K - 1),
        ∑ d ∈ Finset.Icc 1 (2 ^ K - 1), F r a b c d)
      = ∑ kR ∈ Finset.range K, ∑ kA ∈ Finset.range K, ∑ kB ∈ Finset.range K,
          ∑ kC ∈ Finset.range K, ∑ kD ∈ Finset.range K,
          ∑ r ∈ dsh kR, ∑ a ∈ dsh kA, ∑ b ∈ dsh kB, ∑ c ∈ dsh kC, ∑ d ∈ dsh kD,
            F r a b c d := by
  rw [sum_dyadic K (fun r => ∑ a ∈ Finset.Icc 1 (2 ^ K - 1), ∑ b ∈ Finset.Icc 1 (2 ^ K - 1),
    ∑ c ∈ Finset.Icc 1 (2 ^ K - 1), ∑ d ∈ Finset.Icc 1 (2 ^ K - 1), F r a b c d)]
  refine Finset.sum_congr rfl (fun kR _ => ?_)
  refine (pull1 (K := K) (dsh kR) (fun r a => ∑ b ∈ Finset.Icc 1 (2 ^ K - 1),
    ∑ c ∈ Finset.Icc 1 (2 ^ K - 1), ∑ d ∈ Finset.Icc 1 (2 ^ K - 1), F r a b c d)).trans ?_
  refine Finset.sum_congr rfl (fun kA _ => ?_)
  refine (pull2 (K := K) (dsh kR) (dsh kA) (fun r a b => ∑ c ∈ Finset.Icc 1 (2 ^ K - 1),
    ∑ d ∈ Finset.Icc 1 (2 ^ K - 1), F r a b c d)).trans ?_
  refine Finset.sum_congr rfl (fun kB _ => ?_)
  refine (pull3 (K := K) (dsh kR) (dsh kA) (dsh kB) (fun r a b c =>
    ∑ d ∈ Finset.Icc 1 (2 ^ K - 1), F r a b c d)).trans ?_
  refine Finset.sum_congr rfl (fun kC _ => ?_)
  exact pull4 (K := K) (dsh kR) (dsh kA) (dsh kB) (dsh kC) F

/-! ## The two targets -/

/-- the `r`-summand vanishes beyond `√(2N)` -/
theorem mu_inner_eq_zero {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (hr : Nat.sqrt (2 * N) < r) (f : ℤ → ℂ) :
    (ArithmeticFunction.moebius r : ℂ) *
      (∑ a ∈ Finset.Icc 1 (2 * N), ∑ b ∈ Finset.Icc 1 (2 * N),
        ∑ c ∈ Finset.Icc 1 (2 * N), ∑ d ∈ Finset.Icc 1 (2 * N), T' N f r a b c d) = 0 := by
  have h0 : (∑ a ∈ Finset.Icc 1 (2 * N), ∑ b ∈ Finset.Icc 1 (2 * N),
        ∑ c ∈ Finset.Icc 1 (2 * N), ∑ d ∈ Finset.Icc 1 (2 * N), T' N f r a b c d) = 0 := by
    refine Finset.sum_eq_zero (fun a ha => ?_)
    refine Finset.sum_eq_zero (fun b hb => ?_)
    refine Finset.sum_eq_zero (fun c hc => ?_)
    refine Finset.sum_eq_zero (fun d hd => ?_)
    exact T'_eq_zero_of_sqrt_lt N f hr (mem_Icc.mp ha).1 (mem_Icc.mp hb).1 (mem_Icc.mp hc).1
      (mem_Icc.mp hd).1
  rw [h0, mul_zero]

/-- (4) the five-fold dyadic composition -/
theorem Gsum_eq_shells (N K : ℕ) (hN : 1 ≤ N) (hK : 2 * N ≤ 2 ^ K - 1)
    (hKs : Nat.sqrt (2 * N) ≤ 2 ^ K - 1) (f : ℤ → ℂ) :
    Gsum N f = ∑ kR ∈ Finset.range K, ∑ kA ∈ Finset.range K, ∑ kB ∈ Finset.range K,
      ∑ kC ∈ Finset.range K, ∑ kD ∈ Finset.range K, shellG N f kR kA kB kC kD := by
  have hstep : Gsum N f = ∑ r ∈ Finset.Icc 1 (2 ^ K - 1), ∑ a ∈ Finset.Icc 1 (2 ^ K - 1),
      ∑ b ∈ Finset.Icc 1 (2 ^ K - 1), ∑ c ∈ Finset.Icc 1 (2 ^ K - 1),
      ∑ d ∈ Finset.Icc 1 (2 ^ K - 1), (ArithmeticFunction.moebius r : ℂ) * T' N f r a b c d := by
    rw [Gsum]
    refine (sum_Icc_extend hKs (fun r => (ArithmeticFunction.moebius r : ℂ) *
      (∑ a ∈ Finset.Icc 1 (2 * N), ∑ b ∈ Finset.Icc 1 (2 * N), ∑ c ∈ Finset.Icc 1 (2 * N),
        ∑ d ∈ Finset.Icc 1 (2 * N), T' N f r a b c d)) ?_).trans ?_
    · intro n hn _
      exact mu_inner_eq_zero hN hn f
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      rw [inner_extend hK hr1]
      simp only [Finset.mul_sum]
  rw [hstep, dyadic5_decomp (fun r a b c d => (ArithmeticFunction.moebius r : ℂ) * T' N f r a b c d)]
  simp only [shellG, dsh, Finset.mul_sum]



end Hurwitz

namespace Hurwitz

/-- the bridge between the two shell sums: `shellSum` is `shellG` at `f = e(α ·)` -/
theorem shellSum_eq_shellG (N : ℕ) (α : ℝ) (kR kA kB kC kD : ℕ) :
    shellSum N α kR kA kB kC kD
      = shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD := by
  unfold shellSum shellG T' inShell
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun d _ => ?_)
  -- now: `(μ r : ℝ) * (if cond1 then e(...) else 0) = (μ r : ℂ) * (if cond2 then e(...) else 0)`
  have harg : ((α : ℝ) * (r : ℝ) * ((a : ℝ) - (d : ℝ)) * ((b : ℝ) - (c : ℝ)))
      = α * (((r : ℤ) * (((a : ℤ) - (d : ℤ)) * ((b : ℤ) - (c : ℤ)))) : ℝ) := by
    push_cast
    ring
  have hcond : (N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c)
      ↔ (a ≠ d ∧ b ≠ c ∧ (N ≤ r ^ 2 * (a * b * c * d) ∧ r ^ 2 * (a * b * c * d) < 2 * N)) := by
    have h : r ^ 2 * a * b * c * d = r ^ 2 * (a * b * c * d) := by ring
    rw [h]
    tauto
  have hcast : ((ArithmeticFunction.moebius r : ℝ) : ℂ) = (ArithmeticFunction.moebius r : ℂ) := rfl
  rw [harg]
  by_cases hc : (N ≤ r ^ 2 * a * b * c * d ∧ r ^ 2 * a * b * c * d < 2 * N ∧ a ≠ d ∧ b ≠ c)
  · rw [if_pos hc, if_pos (hcond.mp hc)]
    push_cast
    ring
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]
    ring

end Hurwitz

namespace Hurwitz



namespace Hurwitz

/-! ### Bridges between `Hurwitz.e` and `HurwitzLemma3.e`

`Hurwitz.e` and `HurwitzLemma3.e` are the same function, but only up to `ring`, so every
use of the `HurwitzLemma3` analytic lemmas on `Hurwitz.e` needs a rewrite through `e_bridge`. -/

theorem e_bridge (x : ℝ) : e x = HurwitzLemma3.e x := by
  unfold Hurwitz.e HurwitzLemma3.e
  congr 1
  push_cast
  ring

theorem e_add_bridge (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e_bridge (x + y), e_bridge x, e_bridge y, HurwitzLemma3.e_add]

theorem e_zero_bridge : e 0 = 1 := by
  rw [e_bridge 0, HurwitzLemma3.e_zero]

theorem norm_e_bridge (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_bridge x]
  exact HurwitzLemma3.norm_e x

/-! ### Telescoping over a `ℕ`-interval -/

theorem telescope_Icc_nat (g : ℕ → ℂ) (lo hi : ℕ) (h : lo ≤ hi) :
    ∑ n ∈ Finset.Icc lo hi, (g (n + 1) - g n) = g (hi + 1) - g lo := by
  induction hi, h using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : lo ≤ n + 1), ih]
    ring

/-- The geometric telescoping identity over a `ℕ`-interval. -/
theorem geom_Icc_nat (ψ : ℝ) (lo hi : ℕ) (h : lo ≤ hi) :
    (e ψ - 1) * ∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)
      = e (((hi + 1 : ℕ) : ℝ) * ψ) - e ((lo : ℝ) * ψ) := by
  have hmul : ∀ n : ℕ, (e ψ - 1) * e ((n : ℝ) * ψ)
      = e (((n + 1 : ℕ) : ℝ) * ψ) - e ((n : ℝ) * ψ) := by
    intro n
    have harg : (((n + 1 : ℕ)) : ℝ) * ψ = (n : ℝ) * ψ + ψ := by push_cast; ring
    rw [harg, e_add_bridge]
    ring
  rw [Finset.mul_sum]
  simp only [hmul]
  exact telescope_Icc_nat (fun n => e ((n : ℝ) * ψ)) lo hi h

/-! ### The three `ℕ`-indexed bounds for a sum of the additive character -/

/-- Trivial (cardinality) bound for a `ℕ`-interval. -/
theorem e_sum_Icc_card_le (ψ : ℝ) (lo hi : ℕ) (h : lo ≤ hi) :
    ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖ ≤ (hi - lo + 1 : ℝ) := by
  calc ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖
      ≤ ∑ n ∈ Finset.Icc lo hi, ‖e ((n : ℝ) * ψ)‖ := norm_sum_le _ _
    _ = ((Finset.Icc lo hi).card : ℝ) := by simp [norm_e_bridge]
    _ = (hi - lo + 1 : ℝ) := by
          rw [Nat.card_Icc, Nat.cast_sub (by omega : lo ≤ hi + 1)]
          push_cast
          ring

/-- Lemma 3, sharp form, for `ℕ`-intervals: `‖∑_{n∈Icc lo hi} e(nψ)‖ ≤ 1/(2‖ψ‖)`. -/
theorem e_sum_Icc_le_sharp (ψ : ℝ) (hψ : HurwitzLemma3.nint ψ ≠ 0) (lo hi : ℕ) (h : lo ≤ hi) :
    ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖ ≤ 1 / (2 * HurwitzLemma3.nint ψ) := by
  have hpos : 0 < HurwitzLemma3.nint ψ :=
    lt_of_le_of_ne (HurwitzLemma3.nint_nonneg ψ) (Ne.symm hψ)
  have hgeom := geom_Icc_nat ψ lo hi h
  have hb : ‖e ψ - 1‖ * ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖e (((hi + 1 : ℕ) : ℝ) * ψ) - e ((lo : ℝ) * ψ)‖
        ≤ ‖e (((hi + 1 : ℕ) : ℝ) * ψ)‖ + ‖e ((lo : ℝ) * ψ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e_bridge, norm_e_bridge]; norm_num
  have h4 : 4 * HurwitzLemma3.nint ψ ≤ ‖e ψ - 1‖ := by
    rw [e_bridge ψ]
    exact HurwitzLemma3.four_mul_nint_le_norm_e_sub_one ψ
  have h5 : 4 * HurwitzLemma3.nint ψ * ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖ ≤ 2 :=
    (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans hb
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * HurwitzLemma3.nint ψ)]
  nlinarith [h5]

/-- **(A1)** the `ℕ`-indexed geometric bound: a sum of the additive character over an interval -/
theorem e_sum_Icc_le (ψ : ℝ) (hψ : HurwitzLemma3.nint ψ ≠ 0) (lo hi : ℕ) (h : lo ≤ hi) :
    ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖
      ≤ min (hi - lo + 1 : ℝ) (1 / HurwitzLemma3.nint ψ) := by
  have hpos : 0 < HurwitzLemma3.nint ψ :=
    lt_of_le_of_ne (HurwitzLemma3.nint_nonneg ψ) (Ne.symm hψ)
  refine le_min (e_sum_Icc_card_le ψ lo hi h) ?_
  exact (e_sum_Icc_le_sharp ψ hψ lo hi h).trans
    (one_div_le_one_div_of_le hpos (by linarith))

/-- Lemma 3 with one point removed, for `ℕ`-intervals: the `a ≠ d` step, at the cost of `2`. -/
theorem e_sum_Icc_erase_le (ψ : ℝ) (hψ : HurwitzLemma3.nint ψ ≠ 0) (lo hi : ℕ) (h : lo ≤ hi)
    (d : ℕ) :
    ‖∑ n ∈ (Finset.Icc lo hi).erase d, e ((n : ℝ) * ψ)‖
      ≤ 2 * min (hi - lo + 1 : ℝ) (1 / HurwitzLemma3.nint ψ) := by
  have hpos : 0 < HurwitzLemma3.nint ψ :=
    lt_of_le_of_ne (HurwitzLemma3.nint_nonneg ψ) (Ne.symm hψ)
  have hcard : (1 : ℝ) ≤ (hi - lo + 1 : ℝ) := by
    have : 1 ≤ hi - lo + 1 := by omega
    exact_mod_cast this
  have hhalf : (1 : ℝ) ≤ 1 / (2 * HurwitzLemma3.nint ψ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * HurwitzLemma3.nint ψ), one_mul]
    have := HurwitzLemma3.nint_le_half ψ
    linarith
  have hone : (1 : ℝ) ≤ min (hi - lo + 1 : ℝ) (1 / (2 * HurwitzLemma3.nint ψ)) :=
    le_min hcard hhalf
  have hlim : 1 / (2 * HurwitzLemma3.nint ψ) ≤ 1 / HurwitzLemma3.nint ψ :=
    one_div_le_one_div_of_le hpos (by linarith)
  by_cases hmem : d ∈ Finset.Icc lo hi
  · have hsub : ∑ n ∈ (Finset.Icc lo hi).erase d, e ((n : ℝ) * ψ)
        = (∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)) - e ((d : ℝ) * ψ) := by
      rw [eq_sub_iff_add_eq]
      exact Finset.sum_erase_add _ _ hmem
    have hs : ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖
        ≤ min (hi - lo + 1 : ℝ) (1 / (2 * HurwitzLemma3.nint ψ)) :=
      le_min (e_sum_Icc_card_le ψ lo hi h) (e_sum_Icc_le_sharp ψ hψ lo hi h)
    calc ‖∑ n ∈ (Finset.Icc lo hi).erase d, e ((n : ℝ) * ψ)‖
        = ‖(∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)) - e ((d : ℝ) * ψ)‖ := by rw [hsub]
      _ ≤ ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖ + ‖e ((d : ℝ) * ψ)‖ := norm_sub_le _ _
      _ = ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖ + 1 := by rw [norm_e_bridge]
      _ ≤ min (hi - lo + 1 : ℝ) (1 / (2 * HurwitzLemma3.nint ψ)) + 1 := by linarith
      _ ≤ 2 * min (hi - lo + 1 : ℝ) (1 / (2 * HurwitzLemma3.nint ψ)) := by linarith
      _ ≤ 2 * min (hi - lo + 1 : ℝ) (1 / HurwitzLemma3.nint ψ) := by
            have := min_le_min (le_refl (hi - lo + 1 : ℝ)) hlim
            linarith
  · have hsame : (Finset.Icc lo hi).erase d = Finset.Icc lo hi := Finset.erase_eq_of_notMem hmem
    rw [hsame]
    have h0 : (0 : ℝ) ≤ min (hi - lo + 1 : ℝ) (1 / HurwitzLemma3.nint ψ) :=
      le_min (by positivity) (by positivity)
    calc ‖∑ n ∈ Finset.Icc lo hi, e ((n : ℝ) * ψ)‖
        ≤ min (hi - lo + 1 : ℝ) (1 / HurwitzLemma3.nint ψ) := e_sum_Icc_le ψ hψ lo hi h
      _ ≤ 2 * min (hi - lo + 1 : ℝ) (1 / HurwitzLemma3.nint ψ) := by linarith

end Hurwitz



/-!
# (A2) `a_sum_step` is FALSE as stated

The statement of `Hurwitz.a_sum_step` carries no hypothesis on `α`; in particular `α = 0` is
allowed.  Then every frequency `α * r * (b - c)` is `0`, so `nint 0 = 0` and the right-hand
side `2 * min (2^kA) (1 / nint 0) = 2 * min (2^kA) 0 = 0` (Lean: `1 / 0 = 0`), while the
left-hand side is generally nonzero.

Concrete instance: `N = 4`, `α = 0`, `kR = 0`, `kA = 0`, `kB = 1`, `kC = 0`, `kD = 1`.
Then `r = 1`, `a = c = 1`, `b, d ∈ {2,3}`, and `inShell 4 (b*d)` holds for
`(b,d) = (2,2), (2,3), (3,2)` but not `(3,3)`; all three surviving terms equal `e 0 = 1`.
So the left-hand side is `‖3‖ = 3` and the right-hand side is `0`.
-/

namespace Hurwitz

/-- The left-hand side of `a_sum_step` at `N = 4`, `α = 0`, `(kR,kA,kB,kC,kD) = (0,0,1,0,1)`
equals `3`. -/
theorem a_sum_step_refute_lhs :
    ‖shellG 4 (fun m : ℤ => e (0 * (m : ℝ))) 0 0 1 0 1‖ = 3 := by
  have hf : (fun m : ℤ => e (0 * (m : ℝ))) = (fun _ => 1) := by funext m; simp [e]
  rw [hf]
  simp only [shellG, T', inShell, ArithmeticFunction.moebius_apply_one]
  rw [show (Finset.Icc (2^0) (2^(0+1)-1) : Finset ℕ) = {1} from by decide,
      show (Finset.Icc (2^1) (2^(1+1)-1) : Finset ℕ) = {2,3} from by decide]
  simp
  rw [show ({x ∈ ({2, 3} : Finset ℕ) | ¬1 = x ∧ 4 ≤ 2 * x ∧ 2 * x < 8}).card = 2 from by decide,
      show ({x ∈ ({2, 3} : Finset ℕ) | ¬1 = x ∧ 4 ≤ 3 * x ∧ 3 * x < 8}).card = 1 from by decide]
  norm_num

/-- The right-hand side of `a_sum_step` at the same parameters equals `0`. -/
theorem a_sum_step_refute_rhs :
    (∑ r ∈ (Finset.Icc (2 ^ 0) (2 ^ (0 + 1) - 1) : Finset ℕ),
      ∑ b ∈ (Finset.Icc (2 ^ 1) (2 ^ (1 + 1) - 1) : Finset ℕ),
      ∑ c ∈ (Finset.Icc (2 ^ 0) (2 ^ (0 + 1) - 1) : Finset ℕ),
      ∑ d ∈ (Finset.Icc (2 ^ 1) (2 ^ (1 + 1) - 1) : Finset ℕ),
        2 * min ((2 : ℝ) ^ 0)
          (1 / HurwitzLemma3.nint (0 * (r : ℝ) * ((b : ℝ) - (c : ℝ))))) = 0 := by
  simp [HurwitzLemma3.nint]

/-- **(A2) is false as stated**: the universally quantified inequality of `a_sum_step` fails
at `N = 4`, `α = 0`, `kR = 0`, `kA = 0`, `kB = 1`, `kC = 0`, `kD = 1`. -/
theorem a_sum_step_false :
    ¬ ∀ (N : ℕ) (_hN : 1 ≤ N) (α : ℝ) (kR kA kB kC kD : ℕ),
      ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖ ≤
        ∑ r ∈ (Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1) : Finset ℕ),
        ∑ b ∈ (Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1) : Finset ℕ),
        ∑ c ∈ (Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1) : Finset ℕ),
        ∑ d ∈ (Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1) : Finset ℕ),
          2 * min ((2 : ℝ) ^ kA)
            (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
  intro h
  have h4 := h 4 (by norm_num) 0 0 0 1 0 1
  rw [a_sum_step_refute_lhs, a_sum_step_refute_rhs] at h4
  norm_num at h4

end Hurwitz



open scoped BigOperators

set_option maxHeartbeats 1000000

namespace Hurwitz

lemma log2_cast_le_log_div (n : ℕ) :
    (Nat.log2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : ((2 : ℝ) ^ (Nat.log2 n) : ℝ) ≤ (n : ℝ) := by
    have h := Nat.log2_self_le hn.ne'
    exact_mod_cast h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log2 n) := by positivity
  have hlogeq : Real.log ((2 : ℝ) ^ (Nat.log2 n)) = (Nat.log2 n : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hle : Real.log ((2 : ℝ) ^ (Nat.log2 n)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hpow
  rw [le_div_iff₀ hlog2pos]
  rw [hlogeq] at hle
  exact hle

theorem log2_pow_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      ((Nat.log2 (2 * N) : ℝ) + 2) ^ 5 ≤ C * (N : ℝ) ^ ε := by
  set δ : ℝ := ε / 10 with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  have h5δ : 5 * δ = ε / 2 := by rw [hδdef]; ring
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set c : ℝ := 1 / (δ * Real.log 2) with hcdef
  have hcpos : 0 < c := by rw [hcdef]; positivity
  refine ⟨16 * (243 + c ^ 5), 1, by positivity, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le one_pos hN1
  -- Step 1: log₂(2N) ≤ 1 + c·N^δ
  have step1 : ((Nat.log2 (2 * N) : ℝ)) ≤ 1 + c * (N : ℝ) ^ δ := by
    have h0 := log2_cast_le_log_div (2 * N)
    rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring] at h0
    rw [Real.log_mul (by norm_num) hNpos.ne'] at h0
    have hsplit : (Real.log 2 + Real.log (N : ℝ)) / Real.log 2
        = 1 + Real.log (N : ℝ) / Real.log 2 := by
      rw [add_div, div_self hlog2pos.ne']
    rw [hsplit] at h0
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div hNpos.le hδpos
    have h4 : Real.log (N : ℝ) / Real.log 2 ≤ ((N : ℝ) ^ δ / δ) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogN hlog2pos.le
    have h5 : ((N : ℝ) ^ δ / δ) / Real.log 2 = c * (N : ℝ) ^ δ := by
      rw [hcdef]
      field_simp
    linarith
  -- Step 2: raise to the fifth power
  have step2 : ((Nat.log2 (2 * N) : ℝ) + 2) ^ 5 ≤ (3 + c * (N : ℝ) ^ δ) ^ 5 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    linarith
  -- Step 3: (a+b)^5 ≤ 16 (a^5 + b^5)
  have step3 : (3 + c * (N : ℝ) ^ δ) ^ 5
      ≤ 16 * (3 ^ 5 + (c * (N : ℝ) ^ δ) ^ 5) := by
    have h := add_pow_le (show (0 : ℝ) ≤ 3 by norm_num)
      (show (0 : ℝ) ≤ c * (N : ℝ) ^ δ by positivity) 5
    norm_num at h ⊢
    exact h
  -- Step 4: (c N^δ)^5 ≤ c^5 N^ε
  have step4 : (c * (N : ℝ) ^ δ) ^ 5 ≤ c ^ 5 * (N : ℝ) ^ ε := by
    have h1 : (c * (N : ℝ) ^ δ) ^ 5 = c ^ 5 * ((N : ℝ) ^ δ) ^ 5 := by ring
    have h2 : ((N : ℝ) ^ δ) ^ 5 = (N : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ δ) 5, ← Real.rpow_mul hNpos.le]
      congr 1
      push_cast
      linarith [h5δ]
    have h3 : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  -- Step 5: absorb the constant
  have step5 : 16 * (3 ^ 5 + c ^ 5 * (N : ℝ) ^ ε) ≤ 16 * (243 + c ^ 5) * (N : ℝ) ^ ε := by
    have hNε : (1 : ℝ) ≤ (N : ℝ) ^ ε := by
      calc (1 : ℝ) = (1 : ℝ) ^ ε := by simp
        _ ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hN1 hε.le
    have hc5 : (0 : ℝ) ≤ c ^ 5 := by positivity
    have h243 : (3 : ℝ) ^ 5 = 243 := by norm_num
    rw [h243]
    nlinarith [hNε, hc5]
  linarith [step2, step3, step4, step5]

end Hurwitz


end Hurwitz

namespace Hurwitz

/-- The Möbius function has norm at most `1`, in `ℂ`. -/
theorem norm_moebius_le_one (r : ℕ) : ‖(ArithmeticFunction.moebius r : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or r with h | h | h <;> rw [h] <;> norm_num

/-- **Bridge**: the `ℕ`-indexed admissible `a`-sum (dyadic window `[2^K, 2^{K+1})`, shell
condition `N ≤ t·a < 2N`, point `d` removed) is the `ℤ`-indexed sum appearing in
`HurwitzLemma3.sum_admissible_shift_le` with `A = 2^K`. -/
theorem sum_dyadic_nat_eq_int (K : ℕ) (N t ψ : ℝ) (d : ℕ) :
    (∑ a ∈ ((Finset.Icc (2 ^ K) (2 ^ (K + 1) - 1) : Finset ℕ).filter
        (fun a : ℕ => a ≠ d ∧ N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)),
      HurwitzLemma3.e (((a : ℝ) - (d : ℝ)) * ψ))
    = ∑ z ∈ (((Finset.Icc ((2 ^ K : ℕ) : ℤ) (2 * ((2 ^ K : ℕ) : ℤ) - 1) : Finset ℤ)).filter
        (fun z : ℤ => N ≤ t * (z : ℝ) ∧ t * (z : ℝ) < 2 * N)).erase ((d : ℕ) : ℤ),
      HurwitzLemma3.e (((z : ℝ) - (d : ℝ)) * ψ) := by
  have hupper : (((2 ^ (K + 1) - 1 : ℕ)) : ℤ) = 2 * ((2 ^ K : ℕ) : ℤ) - 1 := by
    have h1 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [← hupper]
  refine Finset.sum_nbij' (fun a : ℕ => (a : ℤ)) (fun z : ℤ => z.toNat) ?_ ?_ ?_ ?_ ?_
  · -- the cast of an admissible `a` is admissible
    rintro a ha
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨hne, hN1, hN2⟩ := hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · show ((a : ℕ) : ℤ) ≠ ((d : ℕ) : ℤ)
      intro h; exact hne (by exact_mod_cast h)
    · show ((2 ^ K : ℕ) : ℤ) ≤ ((a : ℕ) : ℤ)
      exact_mod_cast h1
    · show ((a : ℕ) : ℤ) ≤ (((2 ^ (K + 1) - 1 : ℕ)) : ℤ)
      exact_mod_cast h2
    · simpa using hN1
    · simpa using hN2
  · -- `toNat` of an admissible integer is admissible
    rintro z hz
    obtain ⟨hne, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hN1, hN2⟩ := hp
    obtain ⟨hlow, hup⟩ := Finset.mem_Icc.mp hmem
    have hz0 : (0 : ℤ) ≤ z := le_trans (by positivity) hlow
    have hzt : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    have hzR : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) (z.toNat), hzt]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · have h' : ((2 ^ K : ℕ) : ℤ) ≤ ((z.toNat : ℕ) : ℤ) := by rw [hzt]; exact hlow
      exact_mod_cast h'
    · have h' : ((z.toNat : ℕ) : ℤ) ≤ (((2 ^ (K + 1) - 1 : ℕ)) : ℤ) := by rw [hzt]; exact hup
      exact_mod_cast h'
    · show ((z.toNat : ℕ)) ≠ d
      intro h
      exact hne (by rw [← hzt]; exact_mod_cast h)
    · rw [hzR]; exact hN1
    · rw [hzR]; exact hN2
  · -- left inverse
    intro a _
    simp
  · -- right inverse
    rintro z hz
    obtain ⟨-, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hmem, -⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hlow, -⟩ := Finset.mem_Icc.mp hmem
    exact Int.toNat_of_nonneg (le_trans (by positivity) hlow)
  · -- the summands agree
    intro a _
    norm_num

/-- **(A2), `ℕ`-indexed form**: the admissible `a`-sum over the dyadic window `[2^K, 2^{K+1})`
with the shell condition and `a ≠ d` obeys `‖∑‖ ≤ 2 min(2^K, 1/nint ψ)`. -/
theorem sum_admissible_nat_le (ψ : ℝ) (hψ : HurwitzLemma3.nint ψ ≠ 0) (K : ℕ)
    (N t : ℝ) (ht : 0 < t) (d : ℕ) :
    ‖∑ a ∈ ((Finset.Icc (2 ^ K) (2 ^ (K + 1) - 1) : Finset ℕ).filter
        (fun a : ℕ => a ≠ d ∧ N ≤ t * (a : ℝ) ∧ t * (a : ℝ) < 2 * N)),
      HurwitzLemma3.e (((a : ℝ) - (d : ℝ)) * ψ)‖
      ≤ 2 * min ((2 : ℝ) ^ K) (1 / HurwitzLemma3.nint ψ) := by
  have h := HurwitzLemma3.sum_admissible_shift_le (ψ := ψ) hψ (A := 2 ^ K) (N := N) (t := t) ht
    (d := (d : ℤ))
  have hcast : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; ring
  rw [sum_dyadic_nat_eq_int K N t ψ d]
  simpa [hcast] using h

/-- For `b ≠ c` the `a`-sum of `T'` is the admissible-`a` exponential sum with frequency
`ψ = α r (b - c)`. -/
theorem shellG_asum_eq (N : ℕ) (α : ℝ) (r kA b c d : ℕ) (hbc : b ≠ c) :
    (∑ a ∈ (Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1) : Finset ℕ),
        T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d)
      = ∑ a ∈ ((Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1) : Finset ℕ).filter
          (fun a : ℕ => a ≠ d ∧ (N : ℝ) ≤ ((r ^ 2 * b * c * d : ℕ) : ℝ) * (a : ℝ)
            ∧ ((r ^ 2 * b * c * d : ℕ) : ℝ) * (a : ℝ) < 2 * (N : ℝ))),
        HurwitzLemma3.e (((a : ℝ) - (d : ℝ)) * (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hcast : ((r ^ 2 * (a * b * c * d) : ℕ) : ℝ)
      = ((r ^ 2 * b * c * d : ℕ) : ℝ) * (a : ℝ) := by
    push_cast
    ring
  have hcond : (a ≠ d ∧ b ≠ c ∧ inShell N (r ^ 2 * (a * b * c * d)))
      ↔ (a ≠ d ∧ (N : ℝ) ≤ ((r ^ 2 * b * c * d : ℕ) : ℝ) * (a : ℝ)
          ∧ ((r ^ 2 * b * c * d : ℕ) : ℝ) * (a : ℝ) < 2 * (N : ℝ)) := by
    rw [inShell, ← hcast]
    constructor
    · rintro ⟨h1, -, h3, h4⟩
      exact ⟨h1, by exact_mod_cast h3, by exact_mod_cast h4⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, hbc, by exact_mod_cast h2, by exact_mod_cast h3⟩
  have hval : e (α * ((r * (((a : ℤ) - (d : ℤ)) * ((b : ℤ) - (c : ℤ))) : ℤ) : ℝ))
      = HurwitzLemma3.e (((a : ℝ) - (d : ℝ)) * (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
    rw [_root_.Hurwitz.Hurwitz.Hurwitz.Hurwitz.e_bridge]
    congr 1
    push_cast
    ring
  by_cases h : (a ≠ d ∧ (N : ℝ) ≤ ((r ^ 2 * b * c * d : ℕ) : ℝ) * (a : ℝ)
      ∧ ((r ^ 2 * b * c * d : ℕ) : ℝ) * (a : ℝ) < 2 * (N : ℝ))
  · rw [show T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d
        = e (α * ((r * (((a : ℤ) - (d : ℤ)) * ((b : ℤ) - (c : ℤ))) : ℤ) : ℝ)) from by
      rw [T', if_pos (hcond.mpr h)]]
    rw [if_pos h, hval]
  · rw [show T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d = 0 from by
      rw [T', if_neg (fun hh => h (hcond.mp hh))]]
    rw [if_neg h]


/-- **(A2) repaired**: the `a`-sum step with the paper's irrationality hypothesis on `α`.
Without it the statement is false (`Hurwitz.a_sum_step_false`). -/
theorem a_sum_step_irrational (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : Irrational α)
    (kR kA kB kC kD : ℕ) :
    ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖ ≤
      ∑ r ∈ (Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1) : Finset ℕ),
      ∑ b ∈ (Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1) : Finset ℕ),
      ∑ c ∈ (Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1) : Finset ℕ),
      ∑ d ∈ (Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1) : Finset ℕ),
        2 * min ((2 : ℝ) ^ kA) (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
  set sR : Finset ℕ := Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1) with hsR
  set sA : Finset ℕ := Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1) with hsA
  set sB : Finset ℕ := Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1) with hsB
  set sC : Finset ℕ := Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1) with hsC
  set sD : Finset ℕ := Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1) with hsD
  -- the `a`-sum bound for one `(r,b,c,d)`
  have key : ∀ r ∈ sR, ∀ b ∈ sB, ∀ c ∈ sC, ∀ d ∈ sD,
      ‖∑ a ∈ sA, T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖
        ≤ 2 * min ((2 : ℝ) ^ kA)
            (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
    intro r hr b hb c hc d hd
    have hr1 : 1 ≤ r :=
      le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp (hsR ▸ hr)).1
    have hb1 : 1 ≤ b :=
      le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp (hsB ▸ hb)).1
    have hc1 : 1 ≤ c :=
      le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp (hsC ▸ hc)).1
    have hd1 : 1 ≤ d :=
      le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp (hsD ▸ hd)).1
    by_cases hbc : b = c
    · -- the summand vanishes identically
      have hzero : (∑ a ∈ sA, T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d) = 0 := by
        refine Finset.sum_eq_zero (fun a _ => ?_)
        rw [T']
        exact if_neg (fun h => h.2.1 hbc)
      rw [hzero, norm_zero]
      have hmin : (0 : ℝ) ≤ min ((2 : ℝ) ^ kA)
          (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) :=
        le_min (by positivity) (div_nonneg zero_le_one (HurwitzLemma3.nint_nonneg _))
      linarith
    · -- the honest case: step (e) of the paper
      have ht : 0 < ((r ^ 2 * b * c * d : ℕ) : ℝ) := by
        have h0 : 0 < r ^ 2 * b * c * d := by positivity
        exact_mod_cast h0
      have hψ : HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))) ≠ 0 := by
        have hbcZ : ((b : ℤ) - (c : ℤ)) ≠ 0 := by
          have h' : (b : ℤ) ≠ (c : ℤ) := by exact_mod_cast hbc
          exact sub_ne_zero.mpr h'
        have hrZ : ((r : ℤ)) ≠ 0 := by
          have h' : r ≠ 0 := by omega
          exact_mod_cast h'
        have hn0 : ((r : ℤ) * ((b : ℤ) - (c : ℤ))) ≠ 0 := mul_ne_zero hrZ hbcZ
        have h := HurwitzLemma3.nint_intCast_mul_ne_zero hα
          ((r : ℤ) * ((b : ℤ) - (c : ℤ))) hn0
        convert h using 2
        push_cast
        ring
      rw [hsA, shellG_asum_eq N α r kA b c d hbc]
      exact sum_admissible_nat_le (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))) hψ kA (N : ℝ)
        ((r ^ 2 * b * c * d : ℕ) : ℝ) ht d
  -- assemble: swap the `a`-sum inside, then bound the three outer sums
  have hinner : ∀ r ∈ sR,
      ‖∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
          T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖
        ≤ ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
            2 * min ((2 : ℝ) ^ kA)
              (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
    intro r hr
    have hswap : (∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
          T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d)
        = ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD, ∑ a ∈ sA,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d := by
      rw [sum4_swap14]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    rw [hswap]
    calc ‖∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD, ∑ a ∈ sA,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖
        ≤ ∑ b ∈ sB, ‖∑ c ∈ sC, ∑ d ∈ sD, ∑ a ∈ sA,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ sB, ∑ c ∈ sC, ‖∑ d ∈ sD, ∑ a ∈ sA,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖ :=
          Finset.sum_le_sum (fun b _ => norm_sum_le _ _)
      _ ≤ ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD, ‖∑ a ∈ sA,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖ :=
          Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => norm_sum_le _ _))
      _ ≤ ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
            2 * min ((2 : ℝ) ^ kA)
              (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) :=
          Finset.sum_le_sum (fun b hb => Finset.sum_le_sum (fun c hc =>
            Finset.sum_le_sum (fun d hd => key r hr b hb c hc d hd)))
  simp only [shellG, ← hsR, ← hsA, ← hsB, ← hsC, ← hsD]
  calc ‖∑ r ∈ sR, (ArithmeticFunction.moebius r : ℂ) *
          ∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖
      ≤ ∑ r ∈ sR, ‖(ArithmeticFunction.moebius r : ℂ) *
          ∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ sR, ‖∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
            T' N (fun m : ℤ => e (α * (m : ℝ))) r a b c d‖ := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (norm_moebius_le_one r) (norm_nonneg _)).trans_eq
          (one_mul _)
    _ ≤ ∑ r ∈ sR, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD,
            2 * min ((2 : ℝ) ^ kA)
              (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) :=
        Finset.sum_le_sum hinner

end Hurwitz


/-- **(A2, corrected)** the `a`-sum step, in the interface order used below.  `Irrational α` is
indispensable: without it `nint (α * r * (b-c))` can vanish and Lean's `1 / 0 = 0` makes the
right-hand side vanish (`a_sum_step_false`). -/
theorem a_sum_step_irr {α : ℝ} (hα : Irrational α) (N : ℕ) (hN : 1 ≤ N) (kR kA kB kC kD : ℕ) :
    ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖ ≤
      ∑ r ∈ (Finset.Icc (2 ^ kR) (2 ^ (kR + 1) - 1) : Finset ℕ),
      ∑ b ∈ (Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1) : Finset ℕ),
      ∑ c ∈ (Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1) : Finset ℕ),
      ∑ d ∈ (Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1) : Finset ℕ),
        2 * min ((2 : ℝ) ^ kA) (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) :=
  _root_.Hurwitz.Hurwitz.Hurwitz.a_sum_step_irrational N hN α hα kR kA kB kC kD

namespace Hurwitz

/-- `EllSum.ndist` is literally the same function as `HurwitzLemma3.nint`
(both are `|x - round x|`). -/
theorem ndist_eq_nint (x : ℝ) : EllSum.ndist x = HurwitzLemma3.nint x := rfl

/-- `HurwitzLemma3.nint` is even: it is the distance to the nearest integer. -/
theorem nint_neg (x : ℝ) : HurwitzLemma3.nint (-x) = HurwitzLemma3.nint x := by
  have h1 : HurwitzLemma3.nint (-x) ≤ HurwitzLemma3.nint x := by
    have h := HurwitzLemma3.nint_le_abs_sub_intCast (-x) (-(round x))
    have he : (-x) - ((-(round x) : ℤ) : ℝ) = -(x - (round x : ℝ)) := by push_cast; ring
    rw [he, abs_neg] at h
    simpa only [HurwitzLemma3.nint] using h
  have h2 : HurwitzLemma3.nint x ≤ HurwitzLemma3.nint (-x) := by
    have h := HurwitzLemma3.nint_le_abs_sub_intCast x (-(round (-x)))
    have he : x - ((-(round (-x)) : ℤ) : ℝ) = -((-x) - (round (-x) : ℝ)) := by push_cast; ring
    rw [he, abs_neg] at h
    simpa only [HurwitzLemma3.nint] using h
  linarith

/-- The summand `min A (1/nint (α r (b-c)))` vanishes on the diagonal `b = c`. -/
theorem min_nint_diag (A α : ℝ) (hA : 0 ≤ A) (r b c : ℕ) :
    min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))
      = if b = c then 0 else
        min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
  by_cases h : b = c
  · subst h
    rw [if_pos rfl]
    have harg : α * (r : ℝ) * ((b : ℝ) - (b : ℝ)) = 0 := by ring
    rw [harg]
    have h0 : HurwitzLemma3.nint (0 : ℝ) = 0 := by
      simpa using HurwitzLemma3.nint_intCast (0 : ℤ)
    rw [h0, div_zero]
    exact min_eq_right hA
  · rw [if_neg h]

/-- **The `ℓ`-reindexing in the sorted orientation** (`C ≤ B`): this is exactly
`EllSum.paper_form_nonzero`, with the summand written as `min A (1/nint (α r (b-c)))`. -/
theorem ell_core {R B C D : ℕ} (hR : 1 ≤ R) (hB : 1 ≤ B) (hCB : C ≤ B)
    (A α : ℝ) (hA : 0 ≤ A) :
    (∑ r ∈ Finset.Ico R (2 * R), ∑ b ∈ Finset.Ico B (2 * B), ∑ c ∈ Finset.Ico C (2 * C),
        ∑ _d ∈ Finset.Ico D (2 * D),
          (if b = c then 0 else
            min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))))
      ≤ (D : ℝ) *
          ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (B : ℤ))) : ℤ)
            ((4 * (R : ℤ) * (B : ℤ)) : ℤ)).erase (0 : ℤ),
            (C : ℝ) * (EllSum.tauZ ℓ : ℝ) *
              min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)) := by
  refine le_of_eq_of_le ?_ (EllSum.paper_form_nonzero (R := R) (B := B) (C := C) (D := D)
    hR hB hCB A α hA)
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  by_cases h : b = c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have harg : α * (r : ℝ) * ((b : ℝ) - (c : ℝ)) = (r : ℝ) * ((b : ℝ) - (c : ℝ)) * α := by
      ring
    rw [harg]
    rfl

/-- **(B), corrected.**  The `τ`-weighted `ℓ`-reindexing, with the `min B C` factor.

Two corrections with respect to an earlier statement:

* the `ℓ`-range is `4·R·max(B,C)`, not `4·R·B`: the differences `b - c` live in a box of
  length `2·max B C`, so `|ℓ| < 4·R·max B C`;
* the hypothesis `1 ≤ D` (equivalently, replacing `Icc D (2*D-1)` by `Ico D (2*D)`):
  for `D = 0` the shell `Icc 0 (2*0-1) = {0}` is non-empty by truncated subtraction,
  while the right-hand side carries a factor `D = 0`.
-/
theorem ell_step_corrected (R B C D : ℕ) (hR : 1 ≤ R) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (A α : ℝ) (hA : 0 ≤ A) :
    (∑ r ∈ Finset.Icc R (2 * R - 1), ∑ b ∈ Finset.Icc B (2 * B - 1),
      ∑ c ∈ Finset.Icc C (2 * C - 1), ∑ _d ∈ Finset.Icc D (2 * D - 1),
        2 * min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))))
      ≤ 2 * (D : ℝ) * (min B C : ℝ) *
          ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * ((max B C : ℕ) : ℤ))) : ℤ)
              ((4 * (R : ℤ) * ((max B C : ℕ) : ℤ)) : ℤ)).erase (0 : ℤ),
            (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)) := by
  have hRI : Finset.Icc R (2 * R - 1) = Finset.Ico R (2 * R) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hBI : Finset.Icc B (2 * B - 1) = Finset.Ico B (2 * B) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hCI : Finset.Icc C (2 * C - 1) = Finset.Ico C (2 * C) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hDI : Finset.Icc D (2 * D - 1) = Finset.Ico D (2 * D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hRI, hBI, hCI, hDI]
  have hkey : (∑ r ∈ Finset.Ico R (2 * R), ∑ b ∈ Finset.Ico B (2 * B),
        ∑ c ∈ Finset.Ico C (2 * C), ∑ _d ∈ Finset.Ico D (2 * D),
          2 * min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))))
      = 2 * (∑ r ∈ Finset.Ico R (2 * R), ∑ b ∈ Finset.Ico B (2 * B),
        ∑ c ∈ Finset.Ico C (2 * C), ∑ _d ∈ Finset.Ico D (2 * D),
          (if b = c then 0 else
            min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))))) := by
    simp only [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
    exact min_nint_diag A α hA r b c
  rw [hkey]
  by_cases hCB : C ≤ B
  · have hmax : max B C = B := max_eq_left hCB
    have hmin : min (B : ℝ) (C : ℝ) = (C : ℝ) := min_eq_right (by exact_mod_cast hCB)
    rw [hmax, hmin]
    have hcore := ell_core (R := R) (B := B) (C := C) (D := D) hR hB hCB A α hA
    calc 2 * (∑ r ∈ Finset.Ico R (2 * R), ∑ b ∈ Finset.Ico B (2 * B),
            ∑ c ∈ Finset.Ico C (2 * C), ∑ _d ∈ Finset.Ico D (2 * D),
              (if b = c then 0 else
                min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))))
        ≤ 2 * ((D : ℝ) * ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (B : ℤ))) : ℤ)
            ((4 * (R : ℤ) * (B : ℤ)) : ℤ)).erase (0 : ℤ),
            (C : ℝ) * (EllSum.tauZ ℓ : ℝ) *
              min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α))) := by
          exact mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = 2 * (D : ℝ) * (C : ℝ) * ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (B : ℤ))) : ℤ)
            ((4 * (R : ℤ) * (B : ℤ)) : ℤ)).erase (0 : ℤ),
            (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)) := by
          have h : (∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (B : ℤ))) : ℤ)
                ((4 * (R : ℤ) * (B : ℤ)) : ℤ)).erase (0 : ℤ),
                (C : ℝ) * (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)))
              = (C : ℝ) * ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (B : ℤ))) : ℤ)
                ((4 * (R : ℤ) * (B : ℤ)) : ℤ)).erase (0 : ℤ),
                (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun ℓ _ => by ring)
          rw [h]
          ring
  · have hBC : B ≤ C := le_of_lt (not_le.mp hCB)
    have hmax : max B C = C := max_eq_right hBC
    have hmin : min (B : ℝ) (C : ℝ) = (B : ℝ) := min_eq_left (by exact_mod_cast hBC)
    rw [hmax, hmin]
    have hsym : ∀ r : ℕ, (∑ b ∈ Finset.Ico B (2 * B), ∑ c ∈ Finset.Ico C (2 * C),
          ∑ _d ∈ Finset.Ico D (2 * D),
            (if b = c then 0 else
              min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))))
        = ∑ b ∈ Finset.Ico C (2 * C), ∑ c ∈ Finset.Ico B (2 * B),
          ∑ _d ∈ Finset.Ico D (2 * D),
            (if b = c then 0 else
              min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))) := by
      intro r
      have hF : ∀ x y : ℕ, (if x = y then 0 else
            min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((x : ℝ) - (y : ℝ)))))
          = (if x = y then 0 else
            min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((y : ℝ) - (x : ℝ))))) := by
        intro x y
        by_cases h : x = y
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]
          have harg : α * (r : ℝ) * ((x : ℝ) - (y : ℝ))
              = -(α * (r : ℝ) * ((y : ℝ) - (x : ℝ))) := by ring
          rw [harg, nint_neg]
      calc (∑ b ∈ Finset.Ico B (2 * B), ∑ c ∈ Finset.Ico C (2 * C),
              ∑ _d ∈ Finset.Ico D (2 * D),
                (if b = c then 0 else
                  min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))))
          = ∑ c ∈ Finset.Ico C (2 * C), ∑ b ∈ Finset.Ico B (2 * B),
              ∑ _d ∈ Finset.Ico D (2 * D),
                (if b = c then 0 else
                  min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))) :=
              Finset.sum_comm
        _ = ∑ c ∈ Finset.Ico C (2 * C), ∑ b ∈ Finset.Ico B (2 * B),
              ∑ _d ∈ Finset.Ico D (2 * D),
                (if b = c then 0 else
                  min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((c : ℝ) - (b : ℝ))))) := by
              refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun b _ =>
                Finset.sum_congr rfl (fun d _ => ?_)))
              exact hF b c
        _ = ∑ b ∈ Finset.Ico C (2 * C), ∑ c ∈ Finset.Ico B (2 * B),
              ∑ _d ∈ Finset.Ico D (2 * D),
                (if b = c then 0 else
                  min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))) := by
              refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun b _ =>
                Finset.sum_congr rfl (fun d _ => ?_)))
              by_cases h : b = c
              · rw [if_pos h.symm, if_pos h]
              · rw [if_neg (Ne.symm h), if_neg h]
    have hcore := ell_core (R := R) (B := C) (C := B) (D := D) hR hC hBC A α hA
    have hstep : (∑ r ∈ Finset.Ico R (2 * R), ∑ b ∈ Finset.Ico B (2 * B),
          ∑ c ∈ Finset.Ico C (2 * C), ∑ _d ∈ Finset.Ico D (2 * D),
            (if b = c then 0 else
              min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))))
        = ∑ r ∈ Finset.Ico R (2 * R), ∑ b ∈ Finset.Ico C (2 * C),
          ∑ c ∈ Finset.Ico B (2 * B), ∑ _d ∈ Finset.Ico D (2 * D),
            (if b = c then 0 else
              min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))) :=
      Finset.sum_congr rfl (fun r _ => hsym r)
    rw [hstep]
    calc 2 * (∑ r ∈ Finset.Ico R (2 * R), ∑ b ∈ Finset.Ico C (2 * C),
            ∑ c ∈ Finset.Ico B (2 * B), ∑ _d ∈ Finset.Ico D (2 * D),
              (if b = c then 0 else
                min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ))))))
        ≤ 2 * ((D : ℝ) * ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (C : ℤ))) : ℤ)
            ((4 * (R : ℤ) * (C : ℤ)) : ℤ)).erase (0 : ℤ),
            (B : ℝ) * (EllSum.tauZ ℓ : ℝ) *
              min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α))) := by
          exact mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = 2 * (D : ℝ) * (B : ℝ) * ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (C : ℤ))) : ℤ)
            ((4 * (R : ℤ) * (C : ℤ)) : ℤ)).erase (0 : ℤ),
            (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)) := by
          have h : (∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (C : ℤ))) : ℤ)
                ((4 * (R : ℤ) * (C : ℤ)) : ℤ)).erase (0 : ℤ),
                (B : ℝ) * (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)))
              = (B : ℝ) * ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (C : ℤ))) : ℤ)
                ((4 * (R : ℤ) * (C : ℤ)) : ℤ)).erase (0 : ℤ),
                (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun ℓ _ => by ring)
          rw [h]
          ring

/-- **`ell_step` is false as stated (defect 1: `D = 0`).**  For `D = 0` the `d`-shell
`Finset.Icc 0 (2*0-1) = Finset.Icc 0 0` is `{0}` by truncated subtraction, so the left-hand
side has a genuine contribution while the right-hand side carries the factor `D = 0`.
Instance `R = 1, B = 2, C = 1, D = 0, A = 3, α = 1/2`: the left side is
`2 * min 3 (1/nint (1/2)) + 2 * min 3 (1/nint 1) = 4 + 0`, the right side is `0`. -/
theorem ell_step_false_at_D_zero :
    ¬ (∀ (R B C D : ℕ) (A α : ℝ), 1 ≤ R → 1 ≤ B → 1 ≤ C → 0 ≤ A →
        (∑ r ∈ Finset.Icc R (2 * R - 1), ∑ b ∈ Finset.Icc B (2 * B - 1),
          ∑ c ∈ Finset.Icc C (2 * C - 1), ∑ _d ∈ Finset.Icc D (2 * D - 1),
            2 * min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))))
          ≤ 2 * (D : ℝ) * (min B C : ℝ) *
              ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * (B : ℤ))) : ℤ)
                  ((4 * (R : ℤ) * (B : ℤ)) : ℤ)).erase (0 : ℤ),
                (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α))) := by
  intro h
  have h0 := h 1 2 1 0 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnn : ∀ r b c : ℕ,
      0 ≤ 2 * min (3 : ℝ)
        (1 / HurwitzLemma3.nint ((1 / 2 : ℝ) * (r : ℝ) * ((b : ℝ) - (c : ℝ)))) := by
    intro r b c
    exact mul_nonneg (by norm_num)
      (le_min (by norm_num) (one_div_nonneg.mpr (HurwitzLemma3.nint_nonneg _)))
  have hbase : 0 < 2 * min (3 : ℝ)
      (1 / HurwitzLemma3.nint ((1 / 2 : ℝ) * ((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))) := by
    have harg : (1 / 2 : ℝ) * ((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 / 2 := by
      norm_num
    rw [harg]
    have hnz : HurwitzLemma3.nint ((1 / 2 : ℝ)) ≠ 0 := by
      intro hz
      obtain ⟨n, hn⟩ := HurwitzLemma3.nint_eq_zero_iff.mp hz
      have h2 : (1 : ℝ) = 2 * (n : ℝ) := by linarith
      have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
      omega
    have hp : 0 < 1 / HurwitzLemma3.nint ((1 / 2 : ℝ)) :=
      one_div_pos.mpr (lt_of_le_of_ne (HurwitzLemma3.nint_nonneg _) (Ne.symm hnz))
    have hm : 0 < min (3 : ℝ) (1 / HurwitzLemma3.nint ((1 / 2 : ℝ))) := lt_min (by norm_num) hp
    linarith
  have hLpos : 0 < (∑ r ∈ (Finset.Icc 1 (2 * 1 - 1) : Finset ℕ),
      ∑ b ∈ (Finset.Icc 2 (2 * 2 - 1) : Finset ℕ),
      ∑ c ∈ (Finset.Icc 1 (2 * 1 - 1) : Finset ℕ), ∑ _d ∈ (Finset.Icc 0 (2 * 0 - 1) : Finset ℕ),
        2 * min (3 : ℝ)
          (1 / HurwitzLemma3.nint ((1 / 2 : ℝ) * (r : ℝ) * ((b : ℝ) - (c : ℝ))))) := by
    refine Finset.sum_pos' (fun r _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ =>
      Finset.sum_nonneg (fun d _ => hnn r b c)))) ⟨1, by decide, ?_⟩
    refine Finset.sum_pos' (fun b _ => Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun d _ =>
      hnn 1 b c))) ⟨2, by decide, ?_⟩
    refine Finset.sum_pos' (fun c _ => Finset.sum_nonneg (fun d _ => hnn 1 2 c)) ⟨1, by decide, ?_⟩
    refine Finset.sum_pos' (fun d _ => hnn 1 2 1) ⟨0, by decide, ?_⟩
    exact hbase
  simp only [Nat.cast_zero, mul_zero, zero_mul] at h0
  linarith


/-- **(B), corrected**: the `τ`-weighted `ℓ`-reindexing in the interface order used below.

Two corrections with respect to the original statement: the `ℓ`-range is `4·R·max(B,C)` (the
differences `b - c` live in a box of length `2·max B C`, so `|ℓ| < 4·R·max B C`), and the
hypothesis `1 ≤ D` is required (for `D = 0`, `Icc 0 (2*0-1) = {0}` is non-empty while the
right-hand side carries the factor `D = 0`). -/
theorem ell_step {α : ℝ} (_hα : Irrational α) (R B C D : ℕ) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (A : ℝ) (hA : 0 ≤ A) :
    (∑ r ∈ Finset.Icc R (2 * R - 1), ∑ b ∈ Finset.Icc B (2 * B - 1),
      ∑ c ∈ Finset.Icc C (2 * C - 1), ∑ _d ∈ Finset.Icc D (2 * D - 1),
        2 * min A (1 / HurwitzLemma3.nint (α * (r : ℝ) * ((b : ℝ) - (c : ℝ)))))
      ≤ 2 * (D : ℝ) * (min B C : ℝ) *
          ∑ ℓ ∈ (Finset.Icc ((-(4 * (R : ℤ) * ((max B C : ℕ) : ℤ))) : ℤ)
              ((4 * (R : ℤ) * ((max B C : ℕ) : ℤ)) : ℤ)).erase (0 : ℤ),
            (EllSum.tauZ ℓ : ℝ) * min A (1 / HurwitzLemma3.nint ((ℓ : ℝ) * α)) :=
  ell_step_corrected R B C D hR hB hC hD A α hA

end Hurwitz


/-!
# Gluing: from the shell-wise bounds to Proposition 1

This is the final stage: assemble the four analytic obligations (`a_sum_step_irr`,
`ell_step`, `e_sum_Icc_le`, `log2_pow_le_rpow`), the reduction
`hurwitzSum = Fsum = Gsum = ∑ shellG`, and Vaughan's Lemma 2.2 (an explicit hypothesis)
into Proposition 1.

Note on notation: in this file the identifier `μ` is taken by the scoped Möbius-function
notation `ArithmeticFunction.Moebius`, so the irrationality exponent is called `mu`; the final
statement uses the escaped identifier `«μ»` so that it reads exactly as in the paper.
-/

namespace Prop1Tau

/-
For a fixed `δ > 0`, there is a constant `C₀ ≥ 1` such that for every base `p ≥ 2`
and every exponent `a`, we have `a + 1 ≤ C₀ * p ^ (δ * a)`.
This is the per-prime-power bound: `(a+1)/p^{δ a}` is uniformly bounded.
-/
theorem succ_le_const_mul_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (p : ℕ), 2 ≤ p → ∀ a : ℕ,
      ((a : ℝ) + 1) ≤ C₀ * (p : ℝ) ^ (δ * a) := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ a : ℕ, (a + 1 : ℝ) ≤ C₀ * (2 : ℝ) ^ (δ * a) := by
    -- We'll use that exponential functions grow faster than linear functions.
    have h_exp_growth : Filter.Tendsto (fun a : ℕ => ((a : ℝ) + 1) / (2 : ℝ) ^ (δ * a)) Filter.atTop (nhds 0) := by
      -- We can convert this limit into a form that is easier to handle by substituting $x = a \delta \ln 2$.
      suffices h_subst : Filter.Tendsto (fun x : ℝ => (x / (δ * Real.log 2) + 1) / Real.exp x) Filter.atTop (nhds 0) by
        convert h_subst.comp ( tendsto_natCast_atTop_atTop.const_mul_atTop ( show 0 < δ * Real.log 2 by positivity ) ) using 2 ; norm_num [ Real.rpow_def_of_pos ] ; ring;
        norm_num [ mul_assoc, mul_comm, mul_left_comm, hδ.ne', Real.log_ne_zero ];
      -- We can factor out $e^{-x}$ and use the fact that $\lim_{x \to \infty} x e^{-x} = 0$.
      suffices h_factor : Filter.Tendsto (fun x : ℝ => x * Real.exp (-x) / (δ * Real.log 2) + Real.exp (-x)) Filter.atTop (nhds 0) by
        convert h_factor using 2 ; norm_num [ Real.exp_neg ] ; ring;
      simpa using Filter.Tendsto.add ( Filter.Tendsto.div_const ( Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 ) _ ) ( Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot );
    -- Since the sequence tends to 0, there exists a constant $C₀$ such that for all $a$, $(a + 1) / 2^{δa} ≤ C₀$.
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ a : ℕ, ((a : ℝ) + 1) / (2 : ℝ) ^ (δ * a) ≤ C₀ := by
      exact ⟨ _, fun a => le_csSup ( h_exp_growth.bddAbove_range ) ⟨ a, rfl ⟩ ⟩;
    exact ⟨ Max.max C₀ 1, le_max_right _ _, fun a => by rw [ ← div_le_iff₀ ( by positivity ) ] ; exact le_trans ( hC₀ a ) ( le_max_left _ _ ) ⟩;
  exact ⟨ C₀, hC₀.1, fun p hp a => le_trans ( hC₀.2 a ) ( mul_le_mul_of_nonneg_left ( Real.rpow_le_rpow ( by positivity ) ( by norm_cast ) ( by positivity ) ) ( by linarith ) ) ⟩

/-
If `p^δ ≥ 2` then the factor `a+1 ≤ p^{δ a}` (no constant needed).
This holds because `a + 1 ≤ 2^a ≤ (p^δ)^a = p^{δ a}`.
-/
theorem succ_le_rpow_of_two_le_rpow (δ : ℝ) (p : ℕ) (hp : 2 ≤ (p : ℝ) ^ δ) (a : ℕ) :
    ((a : ℝ) + 1) ≤ (p : ℝ) ^ (δ * a) := by
  rw [ Real.rpow_mul ( by positivity ), Real.rpow_natCast ];
  exact le_trans ( by norm_cast; exact Nat.recOn a ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; nlinarith [ Nat.one_le_pow n 2 zero_lt_two ] ) ( pow_le_pow_left₀ ( by positivity ) hp _ )

/-
The number of divisors grows slower than any positive power:
for every `δ > 0` there is `C > 0` with `τ(n) ≤ C n^δ` for all `n ≥ 1`.
-/
theorem card_divisors_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  -- By `succ_le_const_mul_rpow δ hδ`, obtain `C₀ ≥ 1` such that `(a+1) ≤ C₀ * p^(δ*a)` for all `p ≥ 2` and `a`.
  obtain ⟨C₀, hC₀_ge_one, hC₀⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (p : ℕ) (hp : 2 ≤ p) (a : ℕ), ((a : ℝ) + 1) ≤ C₀ * (p : ℝ) ^ (δ * a) := by
    convert Prop1Tau.succ_le_const_mul_rpow δ hδ using 1;
  -- Set $C := C₀^N₀$ where $N₀$ is a fixed natural bounding the number of "small" primes.
  set N₀ := Nat.floor ((2 : ℝ) ^ (1 / δ)) + 1 with hN₀_def
  use C₀ ^ N₀;
  -- Fix `n ≥ 1`. If `n = 1` trivial. Otherwise let `s := n.factorization.support` (a Finset of primes dividing `n`).
  have h_divisors_card : ∀ n : ℕ, 0 < n → (Nat.divisors n).card ≤ (∏ p ∈ Nat.primeFactors n, (if (p : ℝ) ^ δ < 2 then C₀ else 1)) * (n : ℝ) ^ δ := by
    intro n hn_pos
    have h_card_divisors_eq : ((Nat.divisors n).card : ℝ) = (∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ)) := by
      convert congr_arg ( ( ↑ ) : ℕ → ℝ ) ( Nat.card_divisors hn_pos.ne' ) using 1;
      norm_cast;
    -- Applying the bound from `hC₀` to each term in the product.
    have h_prod_bound : (∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ)) ≤ (∏ p ∈ n.primeFactors, if (p:ℝ)^δ < 2 then C₀ else 1) * (∏ p ∈ n.primeFactors, (p:ℝ)^(δ * n.factorization p)) := by
      rw [ ← Finset.prod_mul_distrib ];
      refine Finset.prod_le_prod ?_ ?_ <;> norm_num;
      · exact fun _ _ _ _ => by positivity;
      · intro p pp _ _; split_ifs <;> simp_all +decide [ mul_comm ] ;
        · exact hC₀ p pp.two_le _;
        · convert succ_le_rpow_of_two_le_rpow δ p ‹_› ( n.factorization p ) using 1;
    convert h_prod_bound using 2;
    conv_lhs => rw [ ← Nat.factorization_prod_pow_eq_self hn_pos.ne' ];
    norm_num [ Finsupp.prod, Real.rpow_mul ];
    rw [ ← Real.finset_prod_rpow _ _ fun p hp => by positivity, Finset.prod_congr rfl ] ; intros ; rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( Nat.cast_nonneg _ ), mul_comm, Real.rpow_mul ( Nat.cast_nonneg _ ) ] ; norm_num;
  -- The product $\prod_{p \in s} f(p)$ is bounded by $C₀^{N₀}$ because $f(p) = C₀$ for at most $N₀$ primes and $f(p) = 1$ otherwise.
  have h_prod_bound : ∀ n : ℕ, 0 < n → (∏ p ∈ Nat.primeFactors n, (if (p : ℝ) ^ δ < 2 then C₀ else 1)) ≤ C₀ ^ N₀ := by
    intros n hn_pos
    have h_small_primes : Finset.filter (fun p : ℕ => (p : ℝ) ^ δ < 2) (Nat.primeFactors n) ⊆ Finset.Ico 2 N₀ := by
      intro p hp; simp_all +decide [ Finset.subset_iff ] ;
      exact ⟨ hp.1.1.two_le, Nat.le_floor <| by exact le_trans ( by rw [ ← Real.rpow_mul ( Nat.cast_nonneg _ ), mul_inv_cancel₀ hδ.ne', Real.rpow_one ] ) ( Real.rpow_le_rpow ( by positivity ) hp.2.le <| by positivity ) ⟩;
    simp_all +decide [ Finset.prod_ite ];
    exact pow_le_pow_right₀ hC₀_ge_one ( le_trans ( Finset.card_le_card h_small_primes ) ( by simp +arith +decide ) );
  exact ⟨ by positivity, fun n hn => le_trans ( h_divisors_card n hn ) ( mul_le_mul_of_nonneg_right ( h_prod_bound n hn ) ( by positivity ) ) ⟩



end Prop1Tau

/-- `tauZ` is even. -/
theorem EllSum.tauZ_neg (n : ℤ) : EllSum.tauZ (-n) = EllSum.tauZ n := by
  simp [EllSum.tauZ]

namespace Prop1

open HurwitzLemma3 EllSum

/-- **Vaughan's Lemma 2.2**, in the exact form used in step (g) of the paper:
for `(a,q) = 1` and `|α - a/q| ≤ q⁻²`, and real `X, Y ≥ 1`,
  `∑_{n ≤ X} min {Y, ‖nα‖⁻¹} ≪ X Y (1/q + 1/Y + q/(XY)) log (2 q X)`.

`HurwitzLemma3.nint (n * α)` is `‖nα‖`, except that it is `0` when `nα` is an integer,
in which case Lean's `1/0 = 0` makes the summand `0`; this only makes the left-hand
side smaller. -/
def VaughanLemma (C : ℝ) : Prop :=
  0 < C ∧ ∀ (α : ℝ) (p : ℤ) (q : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → 1 ≤ q →
    p.natAbs.Coprime q →
    |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ n ∈ Finset.Icc (1 : ℤ) ⌊X⌋,
          min Y (1 / nint ((n : ℝ) * α)))
        ≤ C * (X * Y * (1 / (q : ℝ) + 1 / Y + (q : ℝ) / (X * Y))
            * Real.log (2 * (q : ℝ) * X))

/-- The divisor bound `τ(n) ≤ C |n|^δ` for `EllSum.tauZ`. -/
theorem tauZ_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n ≠ 0 → (EllSum.tauZ n : ℝ) ≤ C * (|(n : ℝ)|) ^ δ := by
  obtain ⟨C, hC0, hC⟩ := Prop1Tau.card_divisors_le_rpow δ hδ
  refine ⟨C, hC0, fun n hn => ?_⟩
  have hcast : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs]; norm_cast
  have h := hC n.natAbs (Int.natAbs_pos.mpr hn)
  rw [hcast] at h
  simpa [EllSum.tauZ] using h

/-- **Window, main case.** -/
theorem window_main (T mu q c₀ : ℝ) (hT : 1 ≤ T) (hmu : 2 ≤ mu) (hc₀ : 1 ≤ c₀)
    (hq1 : T ^ (2 / mu) ≤ q) (hq2 : q ≤ c₀ * (T ^ (2 / mu)) ^ (mu - 1)) :
    1 / q + q / T ^ 2 ≤ (2 + 2 * c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu)) := by
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT
  have hmu0 : (0 : ℝ) < mu := by linarith
  have hTσ : (0 : ℝ) < T ^ (2 / mu) := Real.rpow_pos_of_pos hT0 _
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le hTσ hq1
  have hid : T ^ (-(2 / mu)) * T ^ 2 = T ^ (2 - 2 / mu) := by
    have h := Real.rpow_add hT0 (-(2 / mu)) (2 : ℝ)
    have h2 : T ^ (2 : ℝ) = T ^ 2 := by rw [Real.rpow_two, pow_two]
    rw [h2] at h
    rw [show -(2 / mu) + (2 : ℝ) = 2 - 2 / mu by ring] at h
    exact h.symm
  have hpow : (T ^ (2 / mu)) ^ (mu - 1) = T ^ (2 - 2 / mu) := by
    rw [← Real.rpow_mul hT0.le]
    congr 1
    field_simp
  have hdec : 1 / q ≤ T ^ (-(2 / mu)) := by
    have h := one_div_le_one_div_of_le hTσ hq1
    simp only [one_div] at h ⊢
    rwa [Real.rpow_neg hT0.le]
  have hc₀0 : (0 : ℝ) < c₀ := by linarith
  have h2mu : (1 : ℝ) ≤ 2 ^ (mu - 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (0:ℝ) ≤ mu - 1 by linarith)
    simpa using h
  have hinc : q / T ^ 2 ≤ c₀ * 2 ^ (mu - 1) * T ^ (-(2 / mu)) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < T ^ 2)]
    have h1 : q ≤ c₀ * T ^ (2 - 2 / mu) := by rw [← hpow]; exact hq2
    have h2 : (0 : ℝ) < T ^ (-(2 / mu)) * T ^ 2 := by positivity
    calc q ≤ c₀ * T ^ (2 - 2 / mu) := h1
      _ = c₀ * (T ^ (-(2 / mu)) * T ^ 2) := by rw [hid]
      _ ≤ c₀ * 2 ^ (mu - 1) * (T ^ (-(2 / mu)) * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ h2.le
          nlinarith [hc₀0, h2mu]
      _ = c₀ * 2 ^ (mu - 1) * T ^ (-(2 / mu)) * T ^ 2 := by ring
  have hfin : 1 / q + q / T ^ 2 ≤ (2 + 2 * c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu)) := by
    have h1 : (0 : ℝ) ≤ c₀ * 2 ^ (mu - 1) := by positivity
    have h2 : (0 : ℝ) < T ^ (-(2 / mu)) := Real.rpow_pos_of_pos hT0 _
    nlinarith [hdec, hinc]
  exact hfin

/-- **Window, degenerate case.** -/
theorem window_degen (T mu q c₀ : ℝ) (hT : 1 ≤ T) (hmu : 2 ≤ mu) (hc₀ : 0 < c₀)
    (hT2 : T ^ (2 / mu) ≤ 2) (hq1 : 1 ≤ q) (hq2 : q ≤ c₀ * 2 ^ (mu - 1)) :
    1 / q + q / T ^ 2 ≤ (2 + 2 * c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu)) := by
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
  have hqT : (0 : ℝ) < T ^ (2 / mu) := Real.rpow_pos_of_pos hT0 _
  have hc10 : (0 : ℝ) ≤ c₀ * 2 ^ (mu - 1) := by positivity
  have hhalf : (1 / 2 : ℝ) ≤ T ^ (-(2 / mu)) := by
    have h1 : T ^ (-(2 / mu)) = (T ^ (2 / mu))⁻¹ := Real.rpow_neg hT0.le _
    rw [h1, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hqT hT2
  have hC : (0 : ℝ) < 2 + 2 * c₀ * 2 ^ (mu - 1) := by linarith
  have h1 : 1 / q ≤ 2 * T ^ (-(2 / mu)) := by
    have h2 : 1 / q ≤ 1 := by rw [div_le_one hqpos]; linarith
    have h3 : (1 : ℝ) ≤ 2 * T ^ (-(2 / mu)) := by linarith
    linarith
  have h2 : q / T ^ 2 ≤ 2 * (c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu)) := by
    have hT2' : (1 : ℝ) ≤ T ^ 2 := by nlinarith [hT]
    have h3 : q / T ^ 2 ≤ q := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < T ^ 2)]; nlinarith [hq1, hT2']
    have h4 : c₀ * 2 ^ (mu - 1) ≤ 2 * (c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu)) := by
      have h5 : c₀ * 2 ^ (mu - 1) * (1 / 2) ≤ c₀ * 2 ^ (mu - 1) * T ^ (-(2 / mu)) :=
        mul_le_mul_of_nonneg_left hhalf hc10
      linarith
    linarith
  have hsum : 1 / q + q / T ^ 2 ≤ 2 * T ^ (-(2 / mu)) + 2 * (c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu)) :=
    add_le_add h1 h2
  have heq : 2 * T ^ (-(2 / mu)) + 2 * (c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu))
      = (2 + 2 * c₀ * 2 ^ (mu - 1)) * T ^ (-(2 / mu)) := by ring
  linarith [hsum, heq]


/-! ## The interval symmetries on `ℤ` -/

/-- Summing over `[-L,-1]` and negating. -/
theorem sum_Icc_neg_eq (L : ℕ) (g : ℤ → ℝ) :
    (∑ x ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ), g x) = ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), g (-x) := by
  refine Finset.sum_nbij' (fun x : ℤ => -x) (fun y : ℤ => -y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    have h : (1 : ℤ) ≤ -x ∧ -x ≤ (L : ℤ) := by omega
    exact Finset.mem_Icc.mpr h
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    have h : (-(L : ℤ)) ≤ -x ∧ -x ≤ (-1 : ℤ) := by omega
    exact Finset.mem_Icc.mpr h
  · intro x _; simp
  · intro x _; simp
  · intro x _; simp

/-- The symmetric interval with `0` removed, as the union of its two halves. -/
theorem erase_zero_Icc (L : ℕ) (hL : 1 ≤ L) :
    (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0
      = Finset.Icc (-(L : ℤ)) (-1 : ℤ) ∪ Finset.Icc (1 : ℤ) (L : ℤ) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Icc]
  omega

/-- For an even summand, the sum over `[-L,L] \ {0}` is twice the sum over `[1,L]`. -/
theorem sum_erase_zero_eq_two_mul {E : ℤ → ℝ} (hE : ∀ x, E (-x) = E x) (L : ℕ) (hL : 1 ≤ L) :
    (∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0, E ℓ)
      = 2 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ), E ℓ := by
  have hdisj : Disjoint (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) (Finset.Icc (1 : ℤ) (L : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp hx'
    omega
  rw [erase_zero_Icc L hL, Finset.sum_union hdisj, sum_Icc_neg_eq]
  have : (∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), E (-x)) = ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), E x :=
    Finset.sum_congr rfl (fun x _ => hE x)
  rw [this]; ring

/-- The summand of the `ℓ`-sum is even in `ℓ`. -/
theorem ell_even (A α : ℝ) (ℓ : ℤ) :
    (EllSum.tauZ (-ℓ) : ℝ) * min A (1 / nint (((-ℓ : ℤ) : ℝ) * α))
      = (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α)) := by
  have harg : ((-ℓ : ℤ) : ℝ) * α = -((ℓ : ℝ) * α) := by push_cast; ring
  rw [harg, nint_neg, EllSum.tauZ_neg]

/-! ## Vaughan's lemma applied to the `ℓ`-sum -/

/-- **The `τ`-weighted `ℓ`-sum**: from Vaughan's lemma plus a divisor bound
`τ(ℓ) ≤ C_τ |ℓ|^ετ`, the `ℓ`-sum is at most `2 C_τ L^ετ` times the unweighted Vaughan sum. -/
theorem ell_sum_bound {C_V C_τ ετ : ℝ}
    (hV : VaughanLemma C_V) (hCτ : 0 < C_τ) (hετ : 0 ≤ ετ)
    (hτ : ∀ n : ℤ, n ≠ 0 → (EllSum.tauZ n : ℝ) ≤ C_τ * (|(n : ℝ)|) ^ ετ)
    {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : p.natAbs.Coprime q)
    (hq2 : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {A : ℝ} (hA : 1 ≤ A) (L : ℕ) (hL : 1 ≤ L) :
    (∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
        (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α)))
      ≤ 2 * C_τ * (L : ℝ) ^ ετ *
          (C_V * ((L : ℝ) * A * (1 / (q : ℝ) + 1 / A + (q : ℝ) / ((L : ℝ) * A))
            * Real.log (2 * (q : ℝ) * (L : ℝ)))) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hfloor : ⌊(L : ℝ)⌋ = (L : ℤ) := Int.floor_natCast L
  -- the even reduction
  have hstep : (∑ ℓ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).erase 0,
        (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α)))
      = 2 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α)) :=
    sum_erase_zero_eq_two_mul (ell_even A α) L hL
  rw [hstep]
  -- the divisor bound, uniformly for `1 ≤ |ℓ| ≤ L`
  have htau : ∀ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
      (EllSum.tauZ ℓ : ℝ) ≤ C_τ * (L : ℝ) ^ ετ := by
    intro ℓ hℓ
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
    have hℓne : ℓ ≠ 0 := by omega
    have h1' : (0 : ℤ) ≤ ℓ := by omega
    have habs : |(ℓ : ℝ)| = (ℓ : ℝ) := abs_of_nonneg (by exact_mod_cast h1')
    have hle : (ℓ : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
    calc (EllSum.tauZ ℓ : ℝ) ≤ C_τ * |(ℓ : ℝ)| ^ ετ := hτ ℓ hℓne
      _ = C_τ * (ℓ : ℝ) ^ ετ := by rw [habs]
      _ ≤ C_τ * (L : ℝ) ^ ετ := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hCτ)
          exact Real.rpow_le_rpow (by exact_mod_cast h1') hle hετ
  -- pull the constant out
  have hsplit : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
        (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α)))
      ≤ C_τ * (L : ℝ) ^ ετ * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          min A (1 / nint ((ℓ : ℝ) * α)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
    have h1 := htau ℓ hℓ
    have h2 : (0 : ℝ) ≤ min A (1 / nint ((ℓ : ℝ) * α)) :=
      le_min (by linarith) (div_nonneg zero_le_one (abs_nonneg _))
    calc (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α))
        ≤ (C_τ * (L : ℝ) ^ ετ) * min A (1 / nint ((ℓ : ℝ) * α)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = C_τ * (L : ℝ) ^ ετ * min A (1 / nint ((ℓ : ℝ) * α)) := by ring
  -- Vaughan's lemma
  have hv := hV.2 α p q (L : ℝ) A (by exact_mod_cast hL) hA hq hcop hq2
  rw [hfloor] at hv
  calc 2 * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
        (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α)))
      ≤ 2 * (C_τ * (L : ℝ) ^ ετ * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
          min A (1 / nint ((ℓ : ℝ) * α))) := by linarith [hsplit]
    _ ≤ 2 * (C_τ * (L : ℝ) ^ ετ *
          (C_V * ((L : ℝ) * A * (1 / (q : ℝ) + 1 / A + (q : ℝ) / ((L : ℝ) * A))
            * Real.log (2 * (q : ℝ) * (L : ℝ))))) := by
        have hnn : (0 : ℝ) ≤ C_τ * (L : ℝ) ^ ετ := by positivity
        have := mul_le_mul_of_nonneg_left hv hnn
        linarith [this]
    _ = 2 * C_τ * (L : ℝ) ^ ετ *
          (C_V * ((L : ℝ) * A * (1 / (q : ℝ) + 1 / A + (q : ℝ) / ((L : ℝ) * A))
            * Real.log (2 * (q : ℝ) * (L : ℝ)))) := by ring


/-! ## The halving lemma and the "assume `a` is the largest variable" reduction -/

/-- **Halving lemma.** If `σ` is an involution of the finite set `s` (on `s`), `f` is invariant
under `σ` on `s`, and every `x ∈ s` with `¬ P x` is mapped by `σ` into `P`, then the sum of `f`
over `s` is at most twice its sum over `s.filter P`.  (Pair each `¬ P` element with its partner
in `P`; this is where the "WLOG" symmetries of the paper are used.) -/
theorem sum_le_two_mul_filter {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) (σ : α → α)
    (P : α → Prop) [DecidablePred P]
    (hσs : ∀ x ∈ s, σ x ∈ s) (hσσ : ∀ x ∈ s, σ (σ x) = x)
    (hf : ∀ x ∈ s, f (σ x) = f x) (hP : ∀ x ∈ s, ¬ P x → P (σ x)) (hnn : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ≤ 2 * ∑ x ∈ s.filter P, f x := by
  classical
  set U := s.filter (fun x => ¬ P x) with hU
  have hpart : s.filter P ∪ U = s := by
    ext x
    simp only [hU, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (s.filter P) U := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [hU, Finset.mem_filter] at hx hx'
    exact hx'.2 hx.2
  have hsum : ∑ x ∈ s, f x = ∑ x ∈ s.filter P, f x + ∑ x ∈ U, f x := by
    conv_lhs => rw [← hpart]
    rw [Finset.sum_union hdisj]
  have hmap : ∀ x ∈ U, σ x ∈ s.filter P := by
    intro x hx
    rw [hU] at hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hσs x hx.1, hP x hx.1 hx.2⟩
  have hinj : ∀ x ∈ U, ∀ y ∈ U, σ x = σ y → x = y := by
    intro x hx y hy hxy
    have hx' : x ∈ s := by
      rw [hU] at hx; simp only [Finset.mem_filter] at hx; exact hx.1
    have hy' : y ∈ s := by
      rw [hU] at hy; simp only [Finset.mem_filter] at hy; exact hy.1
    calc x = σ (σ x) := (hσσ x hx').symm
      _ = σ (σ y) := by rw [hxy]
      _ = y := hσσ y hy'
  have hU' : ∑ x ∈ U, f x = ∑ x ∈ U, f (σ x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hU] at hx
    simp only [Finset.mem_filter] at hx
    exact (hf x hx.1).symm
  have hle : ∑ x ∈ U, f (σ x) ≤ ∑ x ∈ s.filter P, f x := by
    have himg : ∑ x ∈ U.image σ, f x = ∑ x ∈ U, f (σ x) := Finset.sum_image hinj
    rw [← himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hmap x hx
    · intro y hy _
      exact hnn y (Finset.mem_filter.mp hy).1
  rw [hsum, hU']
  linarith

/-- The product of four copies of `Finset.range K`, as a finset of `4`-tuples. -/
noncomputable def range4 (K : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K))

/-- The nested `4`-fold sum equals the sum over `range4`. -/
theorem range4_sum (K : ℕ) (h : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ range4 K, h x.1 x.2.1 x.2.2.1 x.2.2.2)
      = ∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ c ∈ Finset.range K,
          ∑ d ∈ Finset.range K, h a b c d := by
  rw [range4, Finset.sum_product]
  simp only [Finset.sum_product]

/-- **The region reduction.**  For a nonnegative `g` invariant under the three symmetries
`(a,d)`, `(b,c)` and `(a,b)(c,d)`, the full `4`-fold sum is at most `8` times the part where
`a` is the largest of the four indices.  This is the paper's "WLOG `A ≥ D`, `B ≥ C`, `A ≥ B`"
in the only form the proof uses: it lets us apply step (e) to the largest variable. -/
theorem region_sum_le (K : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hnn : ∀ a b c d, 0 ≤ g a b c d)
    (had : ∀ a b c d, g a b c d = g d b c a)
    (hbc : ∀ a b c d, g a b c d = g a c b d)
    (habcd : ∀ a b c d, g a b c d = g b a d c) :
    (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ c ∈ Finset.range K, ∑ d ∈ Finset.range K,
        g a b c d)
      ≤ 8 * ∑ x ∈ (range4 K).filter
              (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1),
              g x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  classical
  set F : ℕ × ℕ × ℕ × ℕ → ℝ := fun x => g x.1 x.2.1 x.2.2.1 x.2.2.2 with hF
  set s := range4 K with hs
  have step1 : ∑ x ∈ s, F x ≤ 2 * ∑ x ∈ s.filter (fun x => x.1 ≥ x.2.2.2), F x := by
    apply sum_le_two_mul_filter s F (fun x => (x.2.2.2, x.2.1, x.2.2.1, x.1))
      (fun x => x.1 ≥ x.2.2.2)
    · intro x hx
      simp only [hs, range4, Finset.mem_product] at hx ⊢
      exact ⟨hx.2.2.2, hx.2.1, hx.2.2.1, hx.1⟩
    · intro x hx
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))
    · intro x hx
      simp only [hF]
      exact (had x.1 x.2.1 x.2.2.1 x.2.2.2).symm
    · intro x hx hP
      simp only [ge_iff_le] at hP ⊢
      omega
    · intro x hx
      simp only [hF]
      exact hnn _ _ _ _
  have step2 : ∑ x ∈ s.filter (fun x => x.1 ≥ x.2.2.2), F x
      ≤ 2 * ∑ x ∈ (s.filter (fun x => x.1 ≥ x.2.2.2)).filter
          (fun x => x.2.1 ≥ x.2.2.1), F x := by
    apply sum_le_two_mul_filter (s.filter (fun x => x.1 ≥ x.2.2.2)) F
      (fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2)) (fun x => x.2.1 ≥ x.2.2.1)
    · intro x hx
      simp only [hs, range4, Finset.mem_product, Finset.mem_filter] at hx ⊢
      tauto
    · intro x hx
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))
    · intro x hx
      simp only [hF]
      exact (hbc x.1 x.2.1 x.2.2.1 x.2.2.2).symm
    · intro x hx hP
      simp only [ge_iff_le] at hP ⊢
      omega
    · intro x hx
      simp only [hF]
      exact hnn _ _ _ _
  have step3 : ∑ x ∈ (s.filter (fun x => x.1 ≥ x.2.2.2)).filter (fun x => x.2.1 ≥ x.2.2.1), F x
      ≤ 2 * ∑ x ∈ ((s.filter (fun x => x.1 ≥ x.2.2.2)).filter
          (fun x => x.2.1 ≥ x.2.2.1)).filter (fun x => x.1 ≥ x.2.1), F x := by
    apply sum_le_two_mul_filter ((s.filter (fun x => x.1 ≥ x.2.2.2)).filter
      (fun x => x.2.1 ≥ x.2.2.1)) F
      (fun x => (x.2.1, x.1, x.2.2.2, x.2.2.1)) (fun x => x.1 ≥ x.2.1)
    · intro x hx
      simp only [hs, range4, Finset.mem_product, Finset.mem_filter] at hx ⊢
      tauto
    · intro x hx
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))
    · intro x hx
      simp only [hF]
      exact (habcd x.1 x.2.1 x.2.2.1 x.2.2.2).symm
    · intro x hx hP
      simp only [ge_iff_le] at hP ⊢
      omega
    · intro x hx
      simp only [hF]
      exact hnn _ _ _ _
  have hfil : ((s.filter (fun x => x.1 ≥ x.2.2.2)).filter (fun x => x.2.1 ≥ x.2.2.1)).filter
      (fun x => x.1 ≥ x.2.1)
      = s.filter (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1) := by
    ext x
    simp only [Finset.mem_filter]
    tauto
  have hleft : (∑ a ∈ Finset.range K, ∑ b ∈ Finset.range K, ∑ c ∈ Finset.range K,
      ∑ d ∈ Finset.range K, g a b c d) = ∑ x ∈ s, F x := by
    rw [hs, hF]
    exact (range4_sum K g).symm
  rw [hleft, ← hfil]
  linarith [step1, step2, step3]




/-! ## Step 1: the `a`-sum and the `ℓ`-sum -/

/-- `T'` vanishes unless all three conditions of its guard hold. -/
theorem T'_ne_zero {N : ℕ} {f : ℤ → ℂ} {r a b c d : ℕ} (h : T' N f r a b c d ≠ 0) :
    a ≠ d ∧ b ≠ c ∧ inShell N (r ^ 2 * (a * b * c * d)) := by
  by_contra hc
  exact h (by rw [T', if_neg hc])

/-- **The shell guard.**  If the shell sum does not vanish, some admissible tuple survives, and
then `N < 64 R²ABCD` and `R²ABCD < 2N` for the shell product `R²ABCD`. -/
theorem shell_guard {N : ℕ} {f : ℤ → ℂ} {kR kA kB kC kD : ℕ}
    (h : shellG N f kR kA kB kC kD ≠ 0) :
    (2 ^ kR) ^ 2 * 2 ^ kA * 2 ^ kB * 2 ^ kC * 2 ^ kD < 2 * N ∧
      N < 64 * ((2 ^ kR) ^ 2 * 2 ^ kA * 2 ^ kB * 2 ^ kC * 2 ^ kD) := by
  -- extract a nonzero term
  obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hrne' : (∑ a ∈ Finset.Icc (2 ^ kA) (2 ^ (kA + 1) - 1),
      ∑ b ∈ Finset.Icc (2 ^ kB) (2 ^ (kB + 1) - 1),
      ∑ c ∈ Finset.Icc (2 ^ kC) (2 ^ (kC + 1) - 1),
      ∑ d ∈ Finset.Icc (2 ^ kD) (2 ^ (kD + 1) - 1),
        T' N f r a b c d) ≠ 0 := (mul_ne_zero_iff.mp hrne).2
  obtain ⟨a, ha, hane⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrne'
  obtain ⟨b, hb, hbne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hane
  obtain ⟨c, hc, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbne
  obtain ⟨d, hd, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcne
  obtain ⟨-, -, hin⟩ := T'_ne_zero hdne
  obtain ⟨hin1, hin2⟩ := hin
  -- bounds on the shell members
  have hR1 : 2 ^ kR ≤ r := (Finset.mem_Icc.mp hr).1
  have hR2 : r < 2 * 2 ^ kR := by
    have h1 : r ≤ 2 ^ (kR + 1) - 1 := (Finset.mem_Icc.mp hr).2
    have h2 : 2 ^ (kR + 1) = 2 * 2 ^ kR := by rw [Nat.pow_succ]; ring
    have h3 : 1 ≤ 2 ^ (kR + 1) := Nat.one_le_two_pow
    omega
  have hA1 : 2 ^ kA ≤ a := (Finset.mem_Icc.mp ha).1
  have hA2 : a < 2 * 2 ^ kA := by
    have h1 : a ≤ 2 ^ (kA + 1) - 1 := (Finset.mem_Icc.mp ha).2
    have h2 : 2 ^ (kA + 1) = 2 * 2 ^ kA := by rw [Nat.pow_succ]; ring
    have h3 : 1 ≤ 2 ^ (kA + 1) := Nat.one_le_two_pow
    omega
  have hB1 : 2 ^ kB ≤ b := (Finset.mem_Icc.mp hb).1
  have hB2 : b < 2 * 2 ^ kB := by
    have h1 : b ≤ 2 ^ (kB + 1) - 1 := (Finset.mem_Icc.mp hb).2
    have h2 : 2 ^ (kB + 1) = 2 * 2 ^ kB := by rw [Nat.pow_succ]; ring
    have h3 : 1 ≤ 2 ^ (kB + 1) := Nat.one_le_two_pow
    omega
  have hC1 : 2 ^ kC ≤ c := (Finset.mem_Icc.mp hc).1
  have hC2 : c < 2 * 2 ^ kC := by
    have h1 : c ≤ 2 ^ (kC + 1) - 1 := (Finset.mem_Icc.mp hc).2
    have h2 : 2 ^ (kC + 1) = 2 * 2 ^ kC := by rw [Nat.pow_succ]; ring
    have h3 : 1 ≤ 2 ^ (kC + 1) := Nat.one_le_two_pow
    omega
  have hD1 : 2 ^ kD ≤ d := (Finset.mem_Icc.mp hd).1
  have hD2 : d < 2 * 2 ^ kD := by
    have h1 : d ≤ 2 ^ (kD + 1) - 1 := (Finset.mem_Icc.mp hd).2
    have h2 : 2 ^ (kD + 1) = 2 * 2 ^ kD := by rw [Nat.pow_succ]; ring
    have h3 : 1 ≤ 2 ^ (kD + 1) := Nat.one_le_two_pow
    omega
  constructor
  · -- `R²ABCD ≤ r²abcd < 2N`
    have hR : (2 ^ kR) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hR1 2
    have h1 : (2 ^ kR) ^ 2 * 2 ^ kA * 2 ^ kB * 2 ^ kC * 2 ^ kD ≤ r ^ 2 * (a * b * c * d) := by
      calc (2 ^ kR) ^ 2 * 2 ^ kA * 2 ^ kB * 2 ^ kC * 2 ^ kD
          = (2 ^ kR) ^ 2 * (2 ^ kA * (2 ^ kB * (2 ^ kC * 2 ^ kD))) := by ring
        _ ≤ r ^ 2 * (a * (b * (c * d))) :=
            Nat.mul_le_mul hR (Nat.mul_le_mul hA1 (Nat.mul_le_mul hB1 (Nat.mul_le_mul hC1 hD1)))
        _ = r ^ 2 * (a * b * c * d) := by ring
    omega
  · -- `N ≤ r²abcd < 64 R²ABCD`
    have hR : r ^ 2 < (2 * 2 ^ kR) ^ 2 := by nlinarith
    have hkey : r ^ 2 * (a * (b * (c * d)))
        < (2 * 2 ^ kR) ^ 2 * ((2 * 2 ^ kA) * ((2 * 2 ^ kB) * ((2 * 2 ^ kC) * (2 * 2 ^ kD)))) := by
      apply Nat.mul_lt_mul'' hR
      exact Nat.mul_lt_mul'' hA2 (Nat.mul_lt_mul'' hB2 (Nat.mul_lt_mul'' hC2 hD2))
    have h1 : r ^ 2 * (a * b * c * d)
        < 64 * ((2 ^ kR) ^ 2 * 2 ^ kA * 2 ^ kB * 2 ^ kC * 2 ^ kD) := by
      calc r ^ 2 * (a * b * c * d) = r ^ 2 * (a * (b * (c * d))) := by ring
        _ < (2 * 2 ^ kR) ^ 2 * ((2 * 2 ^ kA) * ((2 * 2 ^ kB) * ((2 * 2 ^ kC) * (2 * 2 ^ kD)))) := hkey
        _ = 64 * ((2 ^ kR) ^ 2 * 2 ^ kA * 2 ^ kB * 2 ^ kC * 2 ^ kD) := by ring
    omega


/-! ## Step 2: the per-shell bound

Everything is now in place to bound one shell.  Writing `R = 2^kR`, `A = 2^kA`, `B = 2^kB`,
`C = 2^kC`, `D = 2^kD`, `S = RABCD`, `M = max B C`, `L = 4RM` and `T = √(R A M)` (so that
`T² = L A / 4` and `S / T² = D min B C`), steps (e), (f) of the paper give

  `‖shellG‖ ≼ D min(B,C) · ∑_{0<|ℓ|≤L} τ(|ℓ|) min {A, ‖ℓα‖⁻¹}`,

Vaughan's lemma turns the `ℓ`-sum into `N^ε ( S/q + S/A + q S/T² )`, and the window of
`window_main` at `q ∈ (T^(2/mu), c₀ T^(2-2/mu)]` gives `S/q + q S/T² ≤ (2+2c₀2^(mu-1)) S T^(-2/mu)`.
Finally `S T^(-2/mu) ≪ N^(1-1/(2mu))` because `A ≥ D` gives `A·M ≥ √(ABCD)`, and
`S/A ≪ N^(1-1/(2mu))` because `A` is the largest of the four. -/

/-- **Steps (e) + (f) in one.**  The shell sum is bounded by the `τ`-weighted `ℓ`-sum. -/
theorem shell_le_tau_sum {α : ℝ} (hα : Irrational α) {N : ℕ} (hN : 1 ≤ N)
    (kR kA kB kC kD : ℕ) :
    ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖
      ≤ 2 * ((2 ^ kD : ℕ) : ℝ) * ((min (2 ^ kB) (2 ^ kC) : ℕ) : ℝ) *
          ∑ ℓ ∈ (Finset.Icc (-(4 * (2 ^ kR : ℕ) * ((max (2 ^ kB) (2 ^ kC) : ℕ) : ℤ)))
              (4 * (2 ^ kR : ℕ) * ((max (2 ^ kB) (2 ^ kC) : ℕ) : ℤ))).erase 0,
            (EllSum.tauZ ℓ : ℝ) * min ((2 : ℝ) ^ kA) (1 / nint ((ℓ : ℝ) * α)) := by
  have h1 := a_sum_step_irr hα N hN kR kA kB kC kD
  -- rewrite `2^(k+1) - 1` as `2 * 2^k - 1` in the four index sets
  have hRw : ∀ k : ℕ, (2 : ℕ) ^ (k + 1) - 1 = 2 * 2 ^ k - 1 := by
    intro k; rw [Nat.pow_succ, Nat.mul_comm]
  refine le_trans h1 ?_
  have hell := _root_.Hurwitz.Hurwitz.Hurwitz.ell_step hα (2 ^ kR) (2 ^ kB) (2 ^ kC) (2 ^ kD)
    (Nat.one_le_two_pow) (Nat.one_le_two_pow) (Nat.one_le_two_pow) (Nat.one_le_two_pow)
    ((2 : ℝ) ^ kA) (by positivity)
  simp only [hRw] at hell ⊢
  rw [Nat.cast_min]
  exact hell

/-- **The per-shell bound.**  For `2 ≤ mu`, `IrrExp` with constant `c`, and Vaughan's lemma
with constant `C_V`, every shell sum is `≪ N^(1 - 1/(2mu) + ε/2)`, uniformly in the five shell
indices, provided the `a`-shell is the largest of the four (`A ≥ B, C, D`). -/
theorem per_shell_bound {α : ℝ} (hα : Irrational α) {mu : ℝ} (hmu : 2 ≤ mu)
    {c : ℝ} (hc : 0 < c) (hirr : HurwitzLemma6.HasIrrExp α c mu)
    {C_V : ℝ} (hV : VaughanLemma C_V) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Cg : ℝ) (N₀ : ℕ), 0 < Cg ∧ 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (kR kA kB kC kD : ℕ), 2 ^ kB ≤ 2 ^ kA → 2 ^ kC ≤ 2 ^ kA → 2 ^ kD ≤ 2 ^ kA →
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖
          ≤ Cg * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε / 2) := by
  have hmu1 : (1:ℝ) < mu := by linarith
  have hCV0 : 0 < C_V := hV.1
  have hmu0 : (0:ℝ) < mu := by linarith
  have hε10 : (0:ℝ) < ε / 10 := by linarith
  have hετ0 : (0:ℝ) ≤ ε / 10 := le_of_lt hε10
  have hετ4 : ε / 10 ≤ ε / 4 := by linarith
  obtain ⟨Cτ, hCτ, hτ⟩ := tauZ_le_rpow (ε / 10) hε10
  have hc₀1 : (1:ℝ) ≤ 2 + 1 / c := by
    have h1 : (0:ℝ) < 1 / c := by positivity
    linarith
  have hc₀0 : (0:ℝ) < 2 + 1 / c := by linarith
  have h2mu : (1:ℝ) ≤ 2 ^ (mu - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hB₀1 : (1:ℝ) ≤ 2 * (2 + 1 / c) * 2 ^ (mu - 1) := by
    have h1 : (1:ℝ) ≤ 2 * (2 + 1 / c) := by linarith
    have h2 : (1:ℝ) * 1 ≤ (2 * (2 + 1 / c)) * 2 ^ (mu - 1) :=
      mul_le_mul h1 h2mu (by norm_num) (by linarith)
    simpa using h2
  obtain ⟨Cabs, hCabs, habs⟩ := _root_.HurwitzToolkit.absorb_rpow_log hε hετ0 hετ4 hB₀1
  set cw : ℝ := 2 + 2 * (2 + 1 / c) * 2 ^ (mu - 1) with hcwdef
  have hcw0 : (0:ℝ) ≤ cw := by rw [hcwdef]; positivity
  have hCw8 : (0:ℝ) < 2 * cw + (8:ℝ) ^ ((1:ℝ) / 4) := by
    have h8p : (0:ℝ) < (8:ℝ) ^ ((1:ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  set Cgval : ℝ := 16 * Cτ * C_V * (Cabs * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) with hCgdef
  have hCgpos : 0 < Cgval := by
    rw [hCgdef]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hCτ) hV.1) (mul_pos hCabs hCw8)
  refine ⟨Cgval, 1, hCgpos, le_refl 1, ?_⟩
  intro N hN kR kA kB kC kD hAB hAC hAD
  have hNr : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  set R : ℝ := (2:ℝ)^kR with hRdef
  set A : ℝ := (2:ℝ)^kA with hAdef
  set B : ℝ := (2:ℝ)^kB with hBdef
  set C : ℝ := (2:ℝ)^kC with hCdef
  set D : ℝ := (2:ℝ)^kD with hDdef
  have hTW : (1:ℝ) ≤ 2 := by norm_num
  have hR1 : (1:ℝ) ≤ R := by rw [hRdef]; exact one_le_pow₀ hTW
  have hA1 : (1:ℝ) ≤ A := by rw [hAdef]; exact one_le_pow₀ hTW
  have hB1 : (1:ℝ) ≤ B := by rw [hBdef]; exact one_le_pow₀ hTW
  have hC1 : (1:ℝ) ≤ C := by rw [hCdef]; exact one_le_pow₀ hTW
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; exact one_le_pow₀ hTW
  have hBA : B ≤ A := by rw [hAdef, hBdef]; exact_mod_cast hAB
  have hCA : C ≤ A := by rw [hAdef, hCdef]; exact_mod_cast hAC
  have hDA : D ≤ A := by rw [hAdef, hDdef]; exact_mod_cast hAD
  set S : ℝ := R * A * B * C * D with hSdef
  have hSpos : 0 < S := by rw [hSdef]; positivity
  set T : ℝ := Real.sqrt (R * A * max B C) with hTdef
  have hM0 : (0:ℝ) < max B C := lt_of_lt_of_le (by linarith) (le_max_left B C)
  have hTarg : (0:ℝ) < R * A * max B C := by positivity
  have hTpos : 0 < T := by rw [hTdef]; exact Real.sqrt_pos.mpr hTarg
  have hM1 : (1:ℝ) ≤ max B C := le_max_of_le_left hB1
  have hT1 : (1:ℝ) ≤ T := by
    rw [hTdef]
    have h2 : (1:ℝ) * 1 ≤ R * A := mul_le_mul hR1 hA1 (by norm_num) (by linarith)
    have h3 : (1:ℝ) ≤ R * A := by simpa using h2
    have h4 : (1:ℝ) * 1 ≤ (R * A) * max B C := mul_le_mul h3 hM1 (by norm_num) (by linarith)
    have h5 : (1:ℝ) ≤ R * A * max B C := by simpa using h4
    calc (1:ℝ) = Real.sqrt 1 := by rw [Real.sqrt_one]
      _ ≤ Real.sqrt (R * A * max B C) := Real.sqrt_le_sqrt h5
  have hT2 : T ^ 2 = R * A * max B C := by rw [hTdef]; exact Real.sq_sqrt hTarg.le
  by_cases hzero : shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD = 0
  · rw [hzero]; simp only [norm_zero]; positivity
  have hg := shell_guard (f := fun m : ℤ => e (α * (m : ℝ))) hzero
  have hguard : R * S < 2 * (N:ℝ) := by
    have h4 : (((2^kR)^2 * 2^kA * 2^kB * 2^kC * 2^kD : ℕ) : ℝ) < ((2*N : ℕ) : ℝ) := by
      exact_mod_cast hg.1
    rw [hSdef, hRdef, hAdef, hBdef, hCdef, hDdef]
    push_cast at h4 ⊢
    linarith [h4]
  set X : ℝ := max (T ^ (2/mu)) 2 with hXdef
  have hXgt : (1:ℝ) < X := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨p, q, hqX, hcop, herr, hqle0⟩ :=
    HurwitzLemma6.exists_rat_abs_sub_le_div_sq_rpow hc hmu1 (le_refl (0:ℝ)) hirr hXgt
  have hqle : (q:ℝ) ≤ (2 + 1/c) * X ^ (mu - 1) := by simpa using hqle0
  have hqgt : (1:ℝ) < (q:ℝ) := lt_trans hXgt (by simpa using hqX)
  have hq1 : 1 ≤ q := by exact_mod_cast le_of_lt hqgt
  have hqpos : (0:ℝ) < (q:ℝ) := by linarith
  have hwin0 : 1 / (q:ℝ) + (q:ℝ) / T ^ 2 ≤ (2 + 2*(2+1/c)*2^(mu-1)) * T ^ (-(2/mu)) := by
    by_cases hge : (2:ℝ) ≤ T ^ (2/mu)
    · have hXe : X = T ^ (2/mu) := by rw [hXdef]; exact max_eq_left hge
      have h1 : T ^ (2/mu) ≤ (q:ℝ) := by rw [hXe] at hqX; exact hqX.le
      have h2 : (q:ℝ) ≤ (2+1/c) * (T ^ (2/mu)) ^ (mu-1) := by rw [hXe] at hqle; exact hqle
      exact window_main T mu (q:ℝ) (2+1/c) hT1 hmu hc₀1 h1 h2
    · push_neg at hge
      have hXe : X = 2 := by rw [hXdef]; exact max_eq_right hge.le
      have h2 : (q:ℝ) ≤ (2+1/c) * 2 ^ (mu-1) := by rw [hXe] at hqle; exact hqle
      exact window_degen T mu (q:ℝ) (2+1/c) hT1 hmu hc₀0 hge.le hqgt.le h2
  have hwin : 1 / (q:ℝ) + (q:ℝ) / T ^ 2 ≤ cw * T ^ (-(2/mu)) := by rw [hcwdef]; exact hwin0
  have hT2N : T ^ 2 ≤ 2 * (N:ℝ) := by
    have h1 : T ^ 2 ≤ S := by
      rw [hT2, hSdef]
      have hM : max B C ≤ B * C * D := by
        have hBD : (1:ℝ) ≤ B * D := by
          have h := mul_le_mul hB1 hD1 (by norm_num) (by linarith)
          simpa using h
        have hCD : (1:ℝ) ≤ C * D := by
          have h := mul_le_mul hC1 hD1 (by norm_num) (by linarith)
          simpa using h
        have e1 : B ≤ B * (C * D) := le_mul_of_one_le_right (by linarith) hCD
        have e2 : C ≤ C * (B * D) := le_mul_of_one_le_right (by linarith) hBD
        rcases le_total B C with hbc | hcb
        · rw [max_eq_right hbc]
          calc C ≤ C * (B * D) := e2
            _ = B * C * D := by ring
        · rw [max_eq_left hcb]
          calc B ≤ B * (C * D) := e1
            _ = B * C * D := by ring
      have hRA : (0:ℝ) ≤ R * A := by positivity
      nlinarith [hM, hRA]
    have h2 : S ≤ R * S := by nlinarith [hSpos, hR1]
    linarith
  have hT2eq : T ^ (2/mu) = (T^2) ^ (1/mu) := by
    rw [show 2/mu = 2 * (1/mu) by ring, Real.rpow_mul hTpos.le, _root_.HurwitzToolkit.rpow_two_eq_sq]
  have hXpow : (1:ℝ) ≤ (2*(N:ℝ)) ^ (1/mu) := Real.one_le_rpow (by linarith) (by positivity)
  have hXbound : X ≤ 2 * (2*(N:ℝ)) ^ (1/mu) := by
    have h1 : T ^ (2/mu) ≤ (2*(N:ℝ)) ^ (1/mu) := by
      rw [hT2eq]
      exact Real.rpow_le_rpow (by positivity) hT2N (by positivity)
    have h1' : T ^ (2/mu) ≤ 2 * (2*(N:ℝ)) ^ (1/mu) := by linarith
    have h2 : (2:ℝ) ≤ 2 * (2*(N:ℝ)) ^ (1/mu) := by linarith
    rw [hXdef]
    exact max_le h1' h2
  have hqB : (q:ℝ) ≤ (2*(2+1/c)*2^(mu-1)) * (N:ℝ) := by
    have h2N1 : (1:ℝ) ≤ 2*(N:ℝ) := by linarith
    have hbase : (0:ℝ) < 2*(N:ℝ) := by linarith
    have hkey : (1/mu)*(mu-1) = 1 - 1/mu := by field_simp
    have h5 : (0:ℝ) < 1/mu := by positivity
    have hexp : (1/mu)*(mu-1) ≤ 1 := by rw [hkey]; linarith
    have hXm : X ^ (mu-1) ≤ 2^(mu-1) * (2*(N:ℝ)) := by
      have h1 : X ^ (mu-1) ≤ (2 * (2*(N:ℝ)) ^ (1/mu)) ^ (mu-1) :=
        Real.rpow_le_rpow (by positivity) hXbound (by linarith)
      have h2 : (2 * (2*(N:ℝ)) ^ (1/mu)) ^ (mu-1)
          = 2^(mu-1) * ((2*(N:ℝ)) ^ (1/mu)) ^ (mu-1) :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h3 : ((2*(N:ℝ)) ^ (1/mu)) ^ (mu-1) = (2*(N:ℝ)) ^ ((1/mu)*(mu-1)) := by
        rw [← Real.rpow_mul hbase.le]
      have h4 : (2*(N:ℝ)) ^ ((1/mu)*(mu-1)) ≤ (2*(N:ℝ)) ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 hexp
      rw [Real.rpow_one] at h4
      calc X ^ (mu-1) ≤ 2^(mu-1) * ((2*(N:ℝ)) ^ (1/mu)) ^ (mu-1) := by rw [← h2]; exact h1
        _ = 2^(mu-1) * (2*(N:ℝ)) ^ ((1/mu)*(mu-1)) := by rw [h3]
        _ ≤ 2^(mu-1) * (2*(N:ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    calc (q:ℝ) ≤ (2 + 1/c) * (2^(mu-1) * (2*(N:ℝ))) :=
          le_trans hqle (mul_le_mul_of_nonneg_left hXm (by positivity))
      _ = (2*(2+1/c)*2^(mu-1)) * (N:ℝ) := by ring
  set Lnat : ℕ := 4 * 2^kR * max (2^kB) (2^kC) with hLdef
  have hLcast : ((Lnat : ℕ) : ℝ) = 4 * R * max B C := by
    rw [hLdef, hRdef, hBdef, hCdef]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max, Nat.cast_pow]
  have hL1 : 1 ≤ Lnat := by
    rw [hLdef]
    have h1 : 1 ≤ 2^kR := Nat.one_le_two_pow
    have h2 : 1 ≤ max (2^kB) (2^kC) := le_trans Nat.one_le_two_pow (le_max_left _ _)
    nlinarith
  have hL1r : (1:ℝ) ≤ 4 * R * max B C := by rw [← hLcast]; exact_mod_cast hL1
  have hL8 : 4 * R * max B C ≤ 8 * (N:ℝ) :=
    _root_.HurwitzToolkit.L_le_eight_N hR1 hA1 hB1 hC1 hD1 hBA hCA hSdef hguard
  have hDc : ((2^kD : ℕ) : ℝ) = D := by rw [hDdef]; exact Nat.cast_pow 2 kD
  have hmc : ((min (2^kB) (2^kC) : ℕ) : ℝ) = min B C := by
    rw [hBdef, hCdef]
    simp only [Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat]
  have h1 := shell_le_tau_sum hα hN kR kA kB kC kD
  rw [hAdef.symm] at h1
  have hell := ell_sum_bound (C_V := C_V) (C_τ := Cτ) (ετ := ε / 10) hV hCτ hετ0 hτ
    (α := α) (p := p) (q := q) hq1 hcop herr (A := A) hA1 Lnat hL1
  have hZ : ((Lnat : ℕ) : ℤ) = 4 * (2^kR : ℕ) * ((max (2^kB) (2^kC) : ℕ) : ℤ) := by
    rw [hLdef]; push_cast; ring
  have h2 : (∑ ℓ ∈ (Finset.Icc (-(4 * (2 ^ kR : ℕ) * ((max (2 ^ kB) (2 ^ kC) : ℕ) : ℤ)))
        (4 * (2 ^ kR : ℕ) * ((max (2 ^ kB) (2 ^ kC) : ℕ) : ℤ))).erase 0,
        (EllSum.tauZ ℓ : ℝ) * min A (1 / nint ((ℓ : ℝ) * α)))
      ≤ 2 * Cτ * (4 * R * max B C) ^ (ε / 10) *
          (C_V * ((4 * R * max B C) * A *
            (1 / (q:ℝ) + 1 / A + (q:ℝ) / ((4 * R * max B C) * A)) *
              Real.log (2 * (q:ℝ) * (4 * R * max B C)))) := by
    rw [hLcast] at hell
    rw [hZ] at hell
    exact hell
  have h3 : ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖
      ≤ 2 * D * min B C * (2 * Cτ * (4 * R * max B C) ^ (ε / 10) *
          (C_V * ((4 * R * max B C) * A *
            (1 / (q:ℝ) + 1 / A + (q:ℝ) / ((4 * R * max B C) * A)) *
              Real.log (2 * (q:ℝ) * (4 * R * max B C))))) := by
    rw [hDc, hmc] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hbc : B * C = min B C * max B C := (min_mul_max B C).symm
  have e1 : D * min B C * ((4 * R * max B C) * A) = 4 * S := by
    rw [hSdef]
    linear_combination (-(4 * R * A * D)) * hbc
  have e2 : D * min B C * (4 * R * max B C) = 4 * S / A := by
    have hA0 : A ≠ 0 := by positivity
    rw [eq_div_iff hA0, hSdef]
    linear_combination (-(4 * R * A * D)) * hbc
  have e3 : D * min B C = S / T ^ 2 := by
    have hT20 : T ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hT20, hSdef, hT2]
    linear_combination (-(R * A * D)) * hbc
  have hLA : (4 * R * max B C) * A *
        (1 / (q:ℝ) + 1 / A + (q:ℝ) / ((4 * R * max B C) * A))
      = (4 * R * max B C) * A / (q:ℝ) + (4 * R * max B C) + (q:ℝ) := by
    field_simp
    try ring
  have hinner : D * min B C * ((4 * R * max B C) * A *
        (1 / (q:ℝ) + 1 / A + (q:ℝ) / ((4 * R * max B C) * A)))
      = 4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ) := by
    rw [hLA]
    have h1 : D * min B C * ((4 * R * max B C) * A / (q:ℝ)) = 4 * S / (q:ℝ) := by
      have h := congrArg (fun t => t / (q:ℝ)) e1
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    calc D * min B C * ((4 * R * max B C) * A / (q:ℝ) + (4 * R * max B C) + (q:ℝ))
        = D * min B C * ((4 * R * max B C) * A / (q:ℝ)) + D * min B C * (4 * R * max B C)
            + D * min B C * (q:ℝ) := by ring
      _ = 4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ) := by rw [h1, e2, e3]
  have hraw : 2 * D * min B C * (2 * Cτ * (4 * R * max B C) ^ (ε / 10) *
        (C_V * ((4 * R * max B C) * A *
          (1 / (q:ℝ) + 1 / A + (q:ℝ) / ((4 * R * max B C) * A)) *
            Real.log (2 * (q:ℝ) * (4 * R * max B C)))))
      = 4 * Cτ * C_V * (4 * R * max B C) ^ (ε / 10) *
          Real.log (2 * (q:ℝ) * (4 * R * max B C)) *
          (4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ)) := by
    have hstep : 2 * D * min B C * (2 * Cτ * (4 * R * max B C) ^ (ε / 10) *
        (C_V * ((4 * R * max B C) * A *
          (1 / (q:ℝ) + 1 / A + (q:ℝ) / ((4 * R * max B C) * A)) *
            Real.log (2 * (q:ℝ) * (4 * R * max B C)))))
        = 4 * Cτ * C_V * (4 * R * max B C) ^ (ε / 10) *
            Real.log (2 * (q:ℝ) * (4 * R * max B C)) *
            (D * min B C * ((4 * R * max B C) * A *
              (1 / (q:ℝ) + 1 / A + (q:ℝ) / ((4 * R * max B C) * A)))) := by ring
    rw [hstep, hinner]
  rw [hraw] at h3
  have hST := _root_.HurwitzToolkit.core_S_mul_rpow hmu hR1 hA1 hB1 hC1 hD1 hDA hTpos hSdef hT2 hNr hguard
  have hSA := _root_.HurwitzToolkit.core_S_div_A hmu hR1 hA1 hB1 hC1 hD1 hBA hCA hDA hSdef hNr hguard
  have hNe : (0:ℝ) ≤ (N:ℝ) ^ (1 - 1 / (2 * mu)) := Real.rpow_nonneg hNpos.le _
  have hWin : S / (q:ℝ) + S / T ^ 2 * (q:ℝ) ≤ cw * (2 * (N:ℝ) ^ (1 - 1 / (2 * mu))) := by
    rw [_root_.HurwitzToolkit.combined_window hTpos]
    have h1 : S * (1 / (q:ℝ) + (q:ℝ) / T ^ 2) ≤ S * (cw * T ^ (-(2 / mu))) :=
      mul_le_mul_of_nonneg_left hwin hSpos.le
    have h2 : S * (cw * T ^ (-(2 / mu))) = cw * (S * T ^ (-(2 / mu))) := by ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hST hcw0)
  have hWin' : S / (q:ℝ) + S / T ^ 2 * (q:ℝ) ≤ (2 * cw) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by
    calc S / (q:ℝ) + S / T ^ 2 * (q:ℝ) ≤ cw * (2 * (N:ℝ) ^ (1 - 1 / (2 * mu))) := hWin
      _ = (2 * cw) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by ring
  have hSA' : S / A ≤ (8:ℝ) ^ ((1:ℝ) / 4) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := hSA
  have h8 : (0:ℝ) ≤ (8:ℝ) ^ ((1:ℝ) / 4) := by positivity
  have hsum3 : S / (q:ℝ) + S / A + S / T ^ 2 * (q:ℝ)
      ≤ (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by
    calc S / (q:ℝ) + S / A + S / T ^ 2 * (q:ℝ)
        = (S / (q:ℝ) + S / T ^ 2 * (q:ℝ)) + S / A := by ring
      _ ≤ (2 * cw) * (N:ℝ) ^ (1 - 1 / (2 * mu)) + (8:ℝ) ^ ((1:ℝ) / 4) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by
          linarith [hWin', hSA']
      _ = (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by ring
  have hSq : (0:ℝ) ≤ S / T ^ 2 * (q:ℝ) := by positivity
  have hsum4 : 4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ)
      ≤ (4 * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by
    have h4 : 4 * (S / (q:ℝ) + S / A + S / T ^ 2 * (q:ℝ))
        = 4 * S / (q:ℝ) + 4 * S / A + 4 * (S / T ^ 2 * (q:ℝ)) := by ring
    have h5 : 4 * (S / (q:ℝ) + S / A + S / T ^ 2 * (q:ℝ))
        ≤ 4 * ((2 * cw + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu))) := by
      linarith [hsum3]
    have h6 : 4 * ((2 * cw + (8:ℝ) ^ ((1:ℝ) / 4)) * (N:ℝ) ^ (1 - 1 / (2 * mu)))
        = (4 * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) * (N:ℝ) ^ (1 - 1 / (2 * mu)) := by ring
    linarith [h4, h5, h6, hSq]
  have hετL : (4 * R * max B C) ^ (ε / 10) * Real.log (2 * (q:ℝ) * (4 * R * max B C))
      ≤ Cabs * (N:ℝ) ^ (ε / 2) :=
    habs N hN (4 * R * max B C) (q:ℝ) hL1r hL8 hqgt.le hqB
  have hTsum0 : (0:ℝ) ≤ 4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ) := by positivity
  have hrr : (N:ℝ) ^ (ε / 2) * (N:ℝ) ^ (1 - 1 / (2 * mu))
      = (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hcore : (4 * R * max B C) ^ (ε / 10) * Real.log (2 * (q:ℝ) * (4 * R * max B C)) *
        (4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ))
      ≤ ((4 * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) * Cabs) *
          (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2) := by
    have step : (4 * R * max B C) ^ (ε / 10) *
          Real.log (2 * (q:ℝ) * (4 * R * max B C)) *
          (4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ))
        ≤ (Cabs * (N:ℝ) ^ (ε / 2)) *
            ((4 * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) * (N:ℝ) ^ (1 - 1 / (2 * mu))) :=
      mul_le_mul hετL hsum4 hTsum0 (by positivity)
    refine le_trans step ?_
    calc (Cabs * (N:ℝ) ^ (ε / 2)) *
          ((4 * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) * (N:ℝ) ^ (1 - 1 / (2 * mu)))
        = ((4 * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) * Cabs) *
            ((N:ℝ) ^ (ε / 2) * (N:ℝ) ^ (1 - 1 / (2 * mu))) := by ring
      _ = ((4 * (2 * cw + (8:ℝ) ^ ((1:ℝ) / 4))) * Cabs) *
            (N:ℝ) ^ (1 - 1 / (2 * mu) + ε / 2) := by rw [hrr]
    exact le_refl _
  refine le_trans h3 ?_
  have step2 : 4 * Cτ * C_V * (4 * R * max B C) ^ (ε / 10) *
        Real.log (2 * (q:ℝ) * (4 * R * max B C)) *
        (4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ))
      = 4 * Cτ * C_V * ((4 * R * max B C) ^ (ε / 10) *
        Real.log (2 * (q:ℝ) * (4 * R * max B C)) *
        (4 * S / (q:ℝ) + 4 * S / A + (S / T ^ 2) * (q:ℝ))) := by ring
  rw [step2]
  refine le_trans (mul_le_mul_of_nonneg_left hcore (by positivity)) ?_
  rw [hCgdef]
  apply le_of_eq
  ring



/-- **From the shell bound to Proposition 1.**  Summing the per-shell bound over the `K⁵` shells
and absorbing `K⁵ = (log₂(2N)+2)^5` into `N^(ε/2)`. -/
theorem of_per_shell {α : ℝ} (hα : Irrational α) {mu : ℝ} (hmu : 2 ≤ mu)
    {Cg : ℝ} (hCg : 0 < Cg) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {ε : ℝ} (hε : 0 < ε)
    (hshell : ∀ (N : ℕ), N₀ ≤ N → ∀ (kR kA kB kC kD : ℕ),
      2 ^ kB ≤ 2 ^ kA → 2 ^ kC ≤ 2 ^ kA → 2 ^ kD ≤ 2 ^ kA →
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖
          ≤ Cg * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ‖hurwitzSum N α‖ ≤ C * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε) := by
  obtain ⟨C5, N5r, hC5, hlog5⟩ :=
    _root_.Hurwitz.Hurwitz.Hurwitz.Hurwitz.log2_pow_le_rpow (ε / 2) (by linarith)
  refine ⟨8 * C5 * Cg, by positivity, max (max ⌈N5r⌉₊ N₀) 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNA : max ⌈N5r⌉₊ N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN5c : ⌈N5r⌉₊ ≤ N := le_trans (le_max_left _ _) hNA
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right _ _) hNA
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN1
  have hN5 : N5r ≤ (N:ℝ) := by
    have h1 : N5r ≤ ((⌈N5r⌉₊ : ℕ) : ℝ) := Nat.le_ceil N5r
    have h2 : ((⌈N5r⌉₊ : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN5c
    linarith
  set K : ℕ := Nat.log2 (2*N) + 2 with hKdef
  have hK1 : 1 ≤ K := by rw [hKdef]; omega
  have hKbig : 2 * N ≤ 2^K - 1 := by
    have h1 : 2*N < 2^(Nat.log2 (2*N) + 1) := Nat.lt_log2_self
    have h2 : 2^K = 2 * 2^(Nat.log2 (2*N) + 1) := by rw [hKdef, Nat.pow_succ]; ring
    have h3 : 2 * (2*N) < 2^K := by rw [h2]; nlinarith
    omega
  have hKsqrt : Nat.sqrt (2*N) ≤ 2^K - 1 := le_trans (Nat.sqrt_le_self (2*N)) hKbig
  set Bv : ℝ := Cg * (N:ℝ) ^ (1 - 1/(2*mu) + ε/2) with hBvdef
  have hBv0 : (0:ℝ) ≤ Bv := by rw [hBvdef]; positivity
  have hKcard : ((range4 K).card : ℝ) ≤ (K:ℝ)^4 := by
    have he : ((range4 K).card : ℝ) = (K:ℝ)^4 := by
      rw [range4, Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_range]
      push_cast
      ring
    rw [he]
  have hmain : ∀ kR ∈ Finset.range K,
      (∑ kA ∈ Finset.range K, ∑ kB ∈ Finset.range K, ∑ kC ∈ Finset.range K,
        ∑ kD ∈ Finset.range K, ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖)
        ≤ 8 * ((K:ℝ)^4 * Bv) := by
    intro kR _
    have hptw : ∀ a b c d : ℕ, 0 ≤ ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR a b c d‖ :=
      fun a b c d => norm_nonneg _
    have hsw1 : ∀ a b c d : ℕ,
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR a b c d‖
          = ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR d b c a‖ := by
      intro a b c d
      have h := _root_.Hurwitz.Hurwitz.Hurwitz.shellSum_swap_ad N α kR a b c d
      rwa [_root_.Hurwitz.Hurwitz.Hurwitz.shellSum_eq_shellG,
        _root_.Hurwitz.Hurwitz.Hurwitz.shellSum_eq_shellG] at h
    have hsw2 : ∀ a b c d : ℕ,
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR a b c d‖
          = ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR a c b d‖ := by
      intro a b c d
      have h := _root_.Hurwitz.Hurwitz.Hurwitz.shellSum_swap_bc N α kR a b c d
      rwa [_root_.Hurwitz.Hurwitz.Hurwitz.shellSum_eq_shellG,
        _root_.Hurwitz.Hurwitz.Hurwitz.shellSum_eq_shellG] at h
    have hsw3 : ∀ a b c d : ℕ,
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR a b c d‖
          = ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR b a d c‖ := by
      intro a b c d
      have h := _root_.Hurwitz.Hurwitz.Hurwitz.shellSum_swap_abcd N α kR a b c d
      rw [_root_.Hurwitz.Hurwitz.Hurwitz.shellSum_eq_shellG,
        _root_.Hurwitz.Hurwitz.Hurwitz.shellSum_eq_shellG] at h
      rw [h]
    have hreg := region_sum_le K (fun a b c d =>
      ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR a b c d‖)
      (fun a b c d => hptw a b c d) (fun a b c d => hsw1 a b c d)
      (fun a b c d => hsw2 a b c d) (fun a b c d => hsw3 a b c d)
    have hsum : (∑ x ∈ (range4 K).filter
        (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1),
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR x.1 x.2.1 x.2.2.1 x.2.2.2‖)
        ≤ ((range4 K).card : ℝ) * Bv := by
      calc (∑ x ∈ (range4 K).filter
            (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1),
            ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR x.1 x.2.1 x.2.2.1 x.2.2.2‖)
          ≤ ∑ x ∈ (range4 K).filter
              (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1), Bv := by
            apply Finset.sum_le_sum
            intro x hx
            simp only [Finset.mem_filter] at hx
            obtain ⟨-, h1, h2, h3⟩ := hx
            rw [hBvdef]
            exact hshell N hNN₀ kR x.1 x.2.1 x.2.2.1 x.2.2.2
              (pow_le_pow_right₀ (by norm_num : 1 ≤ 2) h3)
              (pow_le_pow_right₀ (by norm_num : 1 ≤ 2) (le_trans h2 h3))
              (pow_le_pow_right₀ (by norm_num : 1 ≤ 2) h1)
        _ = (((range4 K).filter
              (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1)).card : ℝ) * Bv := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((range4 K).card : ℝ) * Bv := by
            have hsub : ((range4 K).filter
                (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1)).card
                ≤ (range4 K).card := Finset.card_le_card (Finset.filter_subset _ _)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hBv0
    refine le_trans hreg ?_
    have h2 : 8 * (∑ x ∈ (range4 K).filter
        (fun x => x.1 ≥ x.2.2.2 ∧ x.2.1 ≥ x.2.2.1 ∧ x.1 ≥ x.2.1),
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR x.1 x.2.1 x.2.2.1 x.2.2.2‖)
        ≤ 8 * (((range4 K).card : ℝ) * Bv) := by linarith [hsum]
    have h3 : 8 * (((range4 K).card : ℝ) * Bv) ≤ 8 * ((K:ℝ)^4 * Bv) := by
      have := hKcard
      nlinarith [hBv0]
    linarith [h2, h3]
  have hstep1 : ‖hurwitzSum N α‖ ≤ ∑ kR ∈ Finset.range K, ∑ kA ∈ Finset.range K,
      ∑ kB ∈ Finset.range K, ∑ kC ∈ Finset.range K, ∑ kD ∈ Finset.range K,
        ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖ := by
    rw [hurwitzSum_eq_Fsum N hN1 α, Fsum_eq_Gsum,
      _root_.Hurwitz.Hurwitz.Hurwitz.Gsum_eq_shells N K hN1 hKbig hKsqrt]
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum; intro kR _
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum; intro kA _
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum; intro kB _
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum; intro kC _
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum; intro kD _
    exact le_rfl
  have hK0 : (0:ℝ) ≤ (K:ℝ) := by positivity
  have hKN : (K:ℝ)^5 ≤ C5 * (N:ℝ) ^ (ε/2) := by
    have h := hlog5 N hN5
    have hKe : (K:ℝ) = (Nat.log2 (2*N) : ℝ) + 2 := by rw [hKdef]; push_cast; ring
    rw [hKe]
    exact h
  have hNexp : (N:ℝ) ^ (ε/2) * (N:ℝ) ^ (1 - 1/(2*mu) + ε/2)
      = (N:ℝ) ^ (1 - 1/(2*mu) + ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  refine le_trans hstep1 ?_
  calc (∑ kR ∈ Finset.range K, ∑ kA ∈ Finset.range K, ∑ kB ∈ Finset.range K,
        ∑ kC ∈ Finset.range K, ∑ kD ∈ Finset.range K,
          ‖shellG N (fun m : ℤ => e (α * (m : ℝ))) kR kA kB kC kD‖)
      ≤ ∑ kR ∈ Finset.range K, (8 * ((K:ℝ)^4 * Bv)) := by
        apply Finset.sum_le_sum
        exact hmain
    _ = (K:ℝ) * (8 * ((K:ℝ)^4 * Bv)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        try push_cast
        try ring
    _ = 8 * ((K:ℝ)^5 * Bv) := by ring
    _ ≤ 8 * (C5 * (N:ℝ) ^ (ε/2)) * Bv := by
        nlinarith [hKN, hBv0, hK0]
    _ = (8 * C5 * Cg) * (N:ℝ) ^ (1 - 1/(2*mu) + ε) := by
        rw [hBvdef]
        rw [← hNexp]
        ring


end Prop1

/-! ## Proposition 1

We close the two nested `Hurwitz` namespaces and state Proposition 1
(`prop1_statement` is the `Prop`-valued interface), then prove
it from Vaughan's Lemma 2.2. -/

end Hurwitz
end Hurwitz

namespace Hurwitz

/-- **Proposition 1**, with the sharp exponent included: for an
irrationality exponent `μ ≥ 2` the exponent is `1 - 1/(2μ)` (at `μ = 2`, the case stated as
Proposition 1, this is `3/4`). -/
def prop1_statement : Prop :=
  ∀ (α : ℝ) («μ» : ℝ), 2 ≤ «μ» → IrrExp α «μ» →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖hurwitzSum N α‖ ≤ C * (N : ℝ) ^ (1 - 1 / (2 * «μ») + ε)

/-- **Proposition 1, proved** from Vaughan's Lemma 2.2 (`VaughanLemma C_V`), which is the only
analytic input not formalized here. -/
theorem prop1_of_vaughan {C_V : ℝ} (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V) :
    prop1_statement := by
  intro α mu hmu hirr ε hε
  obtain ⟨c, hc, hexp⟩ := hirr
  have hα : Irrational α := HurwitzLemma6.irrational_of_hasIrrExp hc hexp
  obtain ⟨Cg, N₀, hCg, hN₀, hbound⟩ :=
    _root_.Hurwitz.Hurwitz.Prop1.per_shell_bound hα hmu hc hexp hV ε hε
  obtain ⟨C, hC, N₁, hstep⟩ :=
    _root_.Hurwitz.Hurwitz.Prop1.of_per_shell hα hmu hCg hN₀ hε hbound
  exact ⟨C, hC, N₁, hstep⟩

end Hurwitz

namespace Hurwitz
open Filter

namespace HurwitzLemma6

/-- **The Dirichlet step.**  For every `n ≥ 1` there is a denominator `q` with `1 ≤ q ≤ n`
such that `c * (n+1) ≤ q ^ (μ-1)`. -/
theorem dirichlet_step {α c μ : ℝ} (hc : 0 < c) (h : HasIrrExp α c μ) :
    ∀ n : ℕ, 1 ≤ n → ∃ q : ℕ, 1 ≤ q ∧ q ≤ n ∧ c * ((n : ℝ) + 1) ≤ (q : ℝ) ^ (μ - 1) := by
  intro n hn
  have hn0 : 0 < n := hn
  obtain ⟨j, k, hk0, hkn, hbound⟩ := Real.exists_int_int_abs_mul_sub_le α hn0
  set kk : ℕ := k.toNat with hkk
  have hkkZ : (kk : ℤ) = k := Int.toNat_of_nonneg hk0.le
  have hkk1 : 1 ≤ kk := by
    have : (1 : ℤ) ≤ (kk : ℤ) := by rw [hkkZ]; exact hk0
    exact_mod_cast this
  have hkkn : kk ≤ n := by
    have : (kk : ℤ) ≤ (n : ℤ) := by rw [hkkZ]; exact hkn
    exact_mod_cast this
  have hq0 : (0 : ℝ) < (kk : ℝ) := by exact_mod_cast hkk1
  have hcast : ((kk : ℝ)) = ((k : ℝ)) := by
    rw [← hkkZ]; push_cast; ring
  have habs : |(kk : ℝ) * α - (j : ℝ)| = |(k : ℝ) * α - (j : ℝ)| := by rw [hcast]
  have h1 : |α - (j : ℝ) / (kk : ℝ)| = |(kk : ℝ) * α - (j : ℝ)| / (kk : ℝ) := by
    have hsplit : α - (j : ℝ) / (kk : ℝ) = ((kk : ℝ) * α - (j : ℝ)) / (kk : ℝ) := by
      field_simp
    rw [hsplit, abs_div, abs_of_pos hq0]
  have hexp := h j kk hkk1
  have hK : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : c * (kk : ℝ) ^ (-μ) ≤ 1 / (((n : ℝ) + 1) * (kk : ℝ)) := by
    refine le_trans hexp ?_
    rw [h1, habs]
    have h3 : 1 / (((n : ℝ) + 1) * (kk : ℝ)) = (1 / ((n : ℝ) + 1)) / (kk : ℝ) := by
      field_simp
    rw [h3]
    exact div_le_div_of_nonneg_right hbound hq0.le
  exact ⟨kk, hkk1, hkkn, (rpow_neg_le_iff hK hq0).mp h2⟩

/-- The exponent is at least `1` (the degenerate case `μ < 1` is empty). -/
theorem one_le_of_hasIrrExp {α c μ : ℝ} (hc : 0 < c) (h : HasIrrExp α c μ) : 1 ≤ μ := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧ 1 < c * ((n : ℝ) + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
    have hmpos : 1 < c * (m : ℝ) := by
      have h1 : c * (1 / c) < c * (m : ℝ) := mul_lt_mul_of_pos_left hm hc
      rwa [mul_one_div, div_self hc.ne'] at h1
    refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), ?_⟩
    push_cast
    nlinarith
  obtain ⟨q, hq1, hqn, hkey⟩ := dirichlet_step hc h n hn.1
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hle1 : (q : ℝ) ^ (μ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1' (by linarith)
  linarith

end HurwitzLemma6

namespace HurwitzLemma6

/-- **The irrationality exponent is at least `2`.**  Dirichlet's theorem produces, for every
`n`, a fraction with denominator `q ≤ n` and `|α - p/q| ≤ 1/((n+1)q)`; combining this with the
exponent hypothesis gives `c * (n+1) ≤ q^(μ-1) ≤ n^(μ-1)`, which is impossible for `μ < 2` as
`n → ∞`.  In particular the hypothesis `2 ≤ μ` in Proposition 1 is *automatic*. -/
theorem two_le_of_hasIrrExp {α c μ : ℝ} (hc : 0 < c) (h : HasIrrExp α c μ) : 2 ≤ μ := by
  have hμ1 : 1 ≤ μ := one_le_of_hasIrrExp hc h
  by_contra hlt
  push_neg at hlt
  -- for every `n ≥ 1`: `c ≤ n^(μ-2)`
  have hdecay : ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) ^ (μ - 2) := by
    intro n hn
    obtain ⟨q, hq1, hqn, hkey⟩ := dirichlet_step hc h n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    have hstep1 : (q : ℝ) ^ (μ - 1) ≤ (n : ℝ) ^ (μ - 1) :=
      Real.rpow_le_rpow (by linarith) (by exact_mod_cast hqn) (by linarith : (0:ℝ) ≤ μ - 1)
    have hstep2 : (n : ℝ) ^ (μ - 1) = (n : ℝ) ^ (μ - 2) * (n : ℝ) := by
      have h6 := Real.rpow_add hn0 (μ - 2) 1
      rw [Real.rpow_one, show μ - 2 + 1 = μ - 1 by ring] at h6
      exact h6
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hA : c * ((n : ℝ) + 1) ≤ (n : ℝ) ^ (μ - 2) * (n : ℝ) := by
      rw [← hstep2]; exact le_trans hkey hstep1
    have hB : c ≤ (n : ℝ) ^ (μ - 2) * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn1]
      linarith
    have hC : (n : ℝ) ^ (μ - 2) * (n : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) ^ (μ - 2) := by
      rw [div_le_iff₀ hn1]
      have h0 : (0 : ℝ) < (n : ℝ) ^ (μ - 2) := Real.rpow_pos_of_pos hn0 _
      nlinarith
    exact le_trans hB hC
  -- but `n^(μ-2) → 0` since `μ - 2 < 0`
  have hν : 0 < 2 - μ := by linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (μ - 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(2 - μ))) atTop (nhds 0) := tendsto_rpow_neg_atTop hν
    have h2 : (fun x : ℝ => x ^ (-(2 - μ))) = fun x : ℝ => x ^ (μ - 2) := by
      funext x; congr 1; ring
    rw [h2] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (μ - 2) < c :=
    htend.eventually (isOpen_Iio.mem_nhds hc)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hmax : 1 ≤ max N 1 := le_max_right _ _
  exact absurd (hdecay (max N 1) hmax) (not_le.mpr (hN (max N 1) (le_max_left _ _)))

end HurwitzLemma6

namespace HurwitzLemma6

/-- **Non-vacuity of the exponent hypothesis at `μ = 2`.**  Every `√d` with `d` not a perfect
square is badly approximable with exponent `2` and an explicit constant:

`|√d - p/q| ≥ 1/((2√d + 1) q²)`.

Indeed `|d q² - p²|` is a nonzero integer, so `≥ 1`, and
`|√d - p/q| · |√d + p/q| = |d - p²/q²| ≥ 1/q²`. -/
theorem exists_hasIrrExp_sqrt_nat {d : ℕ} (hd : 0 < d) (hsq : ¬ IsSquare d) :
    ∃ c : ℝ, 0 < c ∧ HasIrrExp (Real.sqrt d) c 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hsq
  refine ⟨1 / (2 * Real.sqrt d + 1), by positivity, ?_⟩
  intro p q hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  set x : ℝ := |Real.sqrt d - (p : ℝ) / (q : ℝ)| with hxdef
  have hx0 : 0 ≤ x := abs_nonneg _
  -- `|d q² - p²| ≥ 1`
  have hne : (d : ℤ) * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 ≠ 0 := by
    intro h0
    have h0' : (d : ℝ) * (q : ℝ) ^ 2 = (p : ℝ) ^ 2 := by
      have hcast : (((d : ℤ) * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℝ) = 0 := by rw [h0]; simp
      push_cast at hcast
      linarith
    have hsqr : ((p : ℝ) / (q : ℝ)) ^ 2 = (Real.sqrt d) ^ 2 := by
      rw [Real.sq_sqrt hd0.le]
      field_simp
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqr with heq | heq
    · apply hirr
      refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
      have hc : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (p : ℝ) / (q : ℝ) := by push_cast; ring
      rw [hc]; exact heq
    · apply hirr
      refine ⟨-((p : ℚ) / (q : ℚ)), ?_⟩
      have hc : ((-((p : ℚ) / (q : ℚ)) : ℚ) : ℝ) = -((p : ℝ) / (q : ℝ)) := by push_cast; ring
      rw [hc, heq, neg_neg]
  have hint : (1 : ℝ) ≤ |(((d : ℤ) * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |((d : ℤ) * (q : ℤ) ^ 2 - (p : ℤ) ^ 2)| := Int.one_le_abs hne
    exact_mod_cast h1
  have hdq : |(d : ℝ) - (p : ℝ) ^ 2 / (q : ℝ) ^ 2| =
      |(((d : ℤ) * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℝ)| / (q : ℝ) ^ 2 := by
    have he : (d : ℝ) - (p : ℝ) ^ 2 / (q : ℝ) ^ 2 =
        (((d : ℤ) * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) ^ 2 := by
      push_cast
      field_simp
    rw [he, abs_div, abs_of_pos hq2]
  have hkey : (1 : ℝ) / (q : ℝ) ^ 2 ≤ |(d : ℝ) - (p : ℝ) ^ 2 / (q : ℝ) ^ 2| := by
    calc (1 : ℝ) / (q : ℝ) ^ 2 ≤
          |(((d : ℤ) * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℝ)| / (q : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hint hq2.le
      _ = |(d : ℝ) - (p : ℝ) ^ 2 / (q : ℝ) ^ 2| := hdq.symm
  have hfact : x * |Real.sqrt d + (p : ℝ) / (q : ℝ)| = |(d : ℝ) - (p : ℝ) ^ 2 / (q : ℝ) ^ 2| := by
    rw [hxdef, ← abs_mul]
    congr 1
    linear_combination Real.sq_sqrt hd0.le
  have hplus : |Real.sqrt d + (p : ℝ) / (q : ℝ)| ≤ 2 * Real.sqrt d + x := by
    have h1 : |(p : ℝ) / (q : ℝ)| ≤ Real.sqrt d + x := by
      have h2 : |(p : ℝ) / (q : ℝ)| = |Real.sqrt d - (Real.sqrt d - (p : ℝ) / (q : ℝ))| := by
        congr 1
        ring
      rw [h2]
      have h3 : |Real.sqrt d - (Real.sqrt d - (p : ℝ) / (q : ℝ))| ≤
          Real.sqrt d + |Real.sqrt d - (p : ℝ) / (q : ℝ)| := by
        have h4 := abs_sub (Real.sqrt d) (Real.sqrt d - (p : ℝ) / (q : ℝ))
        rwa [abs_of_pos hsd] at h4
      rwa [hxdef]
    calc |Real.sqrt d + (p : ℝ) / (q : ℝ)| ≤ |Real.sqrt d| + |(p : ℝ) / (q : ℝ)| := abs_add_le _ _
      _ = Real.sqrt d + |(p : ℝ) / (q : ℝ)| := by rw [abs_of_pos hsd]
      _ ≤ Real.sqrt d + (Real.sqrt d + x) := by linarith
      _ = 2 * Real.sqrt d + x := by ring
  have hmain : (1 : ℝ) / (q : ℝ) ^ 2 ≤ x * (2 * Real.sqrt d + x) := by
    calc (1 : ℝ) / (q : ℝ) ^ 2 ≤ |(d : ℝ) - (p : ℝ) ^ 2 / (q : ℝ) ^ 2| := hkey
      _ = x * |Real.sqrt d + (p : ℝ) / (q : ℝ)| := hfact.symm
      _ ≤ x * (2 * Real.sqrt d + x) := mul_le_mul_of_nonneg_left hplus hx0
  have hden : (0 : ℝ) < 2 * Real.sqrt d + 1 := by positivity
  have hc1 : 1 / (2 * Real.sqrt d + 1) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  have hqq : (q : ℝ) ^ (-2 : ℝ) = 1 / (q : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hq0.le, Real.rpow_two, one_div]
  rw [hqq]
  by_cases hx1 : 1 ≤ x
  · have h2 : 1 / (2 * Real.sqrt d + 1) * (1 / (q : ℝ) ^ 2) ≤ 1 / (2 * Real.sqrt d + 1) := by
      have h3 : (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one hq2]
        have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
          have h4 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        exact this
      calc 1 / (2 * Real.sqrt d + 1) * (1 / (q : ℝ) ^ 2) ≤ 1 / (2 * Real.sqrt d + 1) * 1 := by
            apply mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 / (2 * Real.sqrt d + 1) := by ring
    linarith
  · have hle' : 2 * Real.sqrt d + x ≤ 2 * Real.sqrt d + 1 := by linarith
    have h2 : (1 : ℝ) / (q : ℝ) ^ 2 ≤ x * (2 * Real.sqrt d + 1) := by
      calc (1 : ℝ) / (q : ℝ) ^ 2 ≤ x * (2 * Real.sqrt d + x) := hmain
        _ ≤ x * (2 * Real.sqrt d + 1) := mul_le_mul_of_nonneg_left hle' hx0
    have h3 : (1 : ℝ) / (q : ℝ) ^ 2 / (2 * Real.sqrt d + 1) ≤ x := by
      rw [div_le_iff₀ hden]
      linarith
    calc 1 / (2 * Real.sqrt d + 1) * (1 / (q : ℝ) ^ 2) =
          (1 : ℝ) / (q : ℝ) ^ 2 / (2 * Real.sqrt d + 1) := by ring
      _ ≤ x := h3

end HurwitzLemma6



namespace HurwitzLemma6

/-- A larger exponent is a weaker hypothesis. -/
theorem HasIrrExp.mono {α c mu mu' : ℝ} (hc : 0 < c) (h : HasIrrExp α c mu) (hle : mu ≤ mu') :
    HasIrrExp α c mu' := by
  intro p q hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) ^ (-mu') ≤ (q : ℝ) ^ (-mu) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  calc c * (q : ℝ) ^ (-mu') ≤ c * (q : ℝ) ^ (-mu) :=
        mul_le_mul_of_nonneg_left h1 hc.le
    _ ≤ |α - (p : ℝ) / (q : ℝ)| := h p q hq

/-- `√2` has irrationality exponent `2`. -/
theorem exists_hasIrrExp_sqrt_two : ∃ c : ℝ, 0 < c ∧ HasIrrExp (Real.sqrt 2) c 2 := by
  have h2 : ¬ IsSquare 2 := by
    rintro ⟨m, hm⟩
    have h3 : m ≤ 2 := by nlinarith
    interval_cases m <;> simp_all
  exact exists_hasIrrExp_sqrt_nat (by norm_num) h2

/-- The golden ratio — the worst-approximable irrational, the extremal case of Hurwitz's
theorem — satisfies the exponent hypothesis with `μ = 2`, with the explicit constant
`1/(√5+2)`:  `|φ - p/q| ≥ 1/((√5+2) q²)`. -/
theorem exists_hasIrrExp_goldenRatio :
    ∃ c : ℝ, 0 < c ∧ HasIrrExp Real.goldenRatio c 2 := by
  have hψ : Irrational Real.goldenConj := by
    intro ⟨r, hr⟩
    apply Real.goldenRatio_irrational
    refine ⟨1 - r, ?_⟩
    have h1 : ((1 - r : ℚ) : ℝ) = 1 - (r : ℝ) := by push_cast; ring
    rw [h1, hr]
    linarith [Real.goldenRatio_add_goldenConj]
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨1 / (Real.sqrt 5 + 2), by positivity, ?_⟩
  intro p q hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  set x : ℝ := |Real.goldenRatio - (p : ℝ) / (q : ℝ)| with hxdef
  have hx0 : 0 ≤ x := abs_nonneg _
  -- `p² - pq - q²` is a nonzero integer
  have hne : ((p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2) ≠ 0 := by
    intro h0
    have h0' : (p : ℝ) ^ 2 - (p : ℝ) * (q : ℝ) - (q : ℝ) ^ 2 = 0 := by
      have hcast : (((p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ) = 0 := by
        rw [h0]; simp
      push_cast at hcast
      linarith
    have ht : ((p : ℝ) / (q : ℝ)) ^ 2 - (p : ℝ) / (q : ℝ) - 1 = 0 := by
      field_simp
      linarith
    have hfac : ((p : ℝ) / (q : ℝ) - Real.goldenRatio) *
        ((p : ℝ) / (q : ℝ) - Real.goldenConj) = 0 := by
      have e1 : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
      have e2 : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
      linear_combination ht - (p : ℝ) / (q : ℝ) * e1 + e2
    have hcastq : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (p : ℝ) / (q : ℝ) := by push_cast; ring
    rcases mul_eq_zero.mp hfac with hz | hz
    · apply Real.goldenRatio_irrational
      exact ⟨(p : ℚ) / (q : ℚ), by rw [hcastq]; linarith⟩
    · apply hψ
      exact ⟨(p : ℚ) / (q : ℚ), by rw [hcastq]; linarith⟩
  have hint : (1 : ℝ) ≤ |(((p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |((p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2)| := Int.one_le_abs hne
    exact_mod_cast h1
  have hdq : |((p : ℝ) / (q : ℝ)) ^ 2 - (p : ℝ) / (q : ℝ) - 1| =
      |(((p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)| / (q : ℝ) ^ 2 := by
    have he : ((p : ℝ) / (q : ℝ)) ^ 2 - (p : ℝ) / (q : ℝ) - 1 =
        (((p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) ^ 2 := by
      push_cast
      field_simp
    rw [he, abs_div, abs_of_pos hq2]
  have hkey : (1 : ℝ) / (q : ℝ) ^ 2 ≤
      |((p : ℝ) / (q : ℝ)) ^ 2 - (p : ℝ) / (q : ℝ) - 1| := by
    calc (1 : ℝ) / (q : ℝ) ^ 2 ≤
          |(((p : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ)| / (q : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hint hq2.le
      _ = |((p : ℝ) / (q : ℝ)) ^ 2 - (p : ℝ) / (q : ℝ) - 1| := hdq.symm
  have hfact : x * |Real.goldenConj - (p : ℝ) / (q : ℝ)| =
      |((p : ℝ) / (q : ℝ)) ^ 2 - (p : ℝ) / (q : ℝ) - 1| := by
    rw [hxdef, ← abs_mul]
    congr 1
    have e1 : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
    have e2 : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
    linear_combination -(p : ℝ) / (q : ℝ) * e1 + e2
  have hplus : |Real.goldenConj - (p : ℝ) / (q : ℝ)| ≤ x + Real.sqrt 5 := by
    have h1 : Real.goldenConj - (p : ℝ) / (q : ℝ) =
        (Real.goldenRatio - (p : ℝ) / (q : ℝ)) - Real.sqrt 5 := by
      have := Real.goldenRatio_sub_goldenConj
      linarith
    rw [h1]
    calc |(Real.goldenRatio - (p : ℝ) / (q : ℝ)) - Real.sqrt 5| ≤
          |Real.goldenRatio - (p : ℝ) / (q : ℝ)| + |Real.sqrt 5| := abs_sub _ _
      _ = x + Real.sqrt 5 := by rw [hxdef, abs_of_pos h5]
  have hmain : (1 : ℝ) / (q : ℝ) ^ 2 ≤ x * (x + Real.sqrt 5) := by
    calc (1 : ℝ) / (q : ℝ) ^ 2 ≤
          |((p : ℝ) / (q : ℝ)) ^ 2 - (p : ℝ) / (q : ℝ) - 1| := hkey
      _ = x * |Real.goldenConj - (p : ℝ) / (q : ℝ)| := hfact.symm
      _ ≤ x * (x + Real.sqrt 5) := mul_le_mul_of_nonneg_left hplus hx0
  have hden : (0 : ℝ) < Real.sqrt 5 + 2 := by positivity
  have hc1 : 1 / (Real.sqrt 5 + 2) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  have hqq : (q : ℝ) ^ (-2 : ℝ) = 1 / (q : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hq0.le, Real.rpow_two, one_div]
  rw [hqq]
  by_cases hx1 : 1 ≤ x
  · have h2 : 1 / (Real.sqrt 5 + 2) * (1 / (q : ℝ) ^ 2) ≤ 1 / (Real.sqrt 5 + 2) := by
      have h3 : (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one hq2]
        have h4 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
      calc 1 / (Real.sqrt 5 + 2) * (1 / (q : ℝ) ^ 2) ≤ 1 / (Real.sqrt 5 + 2) * 1 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 / (Real.sqrt 5 + 2) := by ring
    linarith
  · push_neg at hx1
    have h2 : (1 : ℝ) / (q : ℝ) ^ 2 ≤ x * (1 + Real.sqrt 5) := by
      calc (1 : ℝ) / (q : ℝ) ^ 2 ≤ x * (x + Real.sqrt 5) := hmain
        _ ≤ x * (1 + Real.sqrt 5) := by
            apply mul_le_mul_of_nonneg_left _ hx0
            linarith
    have h4 : x * (1 + Real.sqrt 5) ≤ x * (Real.sqrt 5 + 2) := by
      apply mul_le_mul_of_nonneg_left _ hx0
      linarith
    have h5 : (1 : ℝ) / (q : ℝ) ^ 2 ≤ x * (Real.sqrt 5 + 2) := le_trans h2 h4
    have h3 : (1 : ℝ) / (q : ℝ) ^ 2 / (Real.sqrt 5 + 2) ≤ x := by
      rw [div_le_iff₀ hden]
      linarith
    calc 1 / (Real.sqrt 5 + 2) * (1 / (q : ℝ) ^ 2) =
          (1 : ℝ) / (q : ℝ) ^ 2 / (Real.sqrt 5 + 2) := by ring
      _ ≤ x := h3


end HurwitzLemma6


/-- **The exponent hypothesis forces `μ ≥ 2`** — so the hypothesis `2 ≤ μ` of Proposition 1
is automatic. -/
theorem two_le_of_irrExp {α mu : ℝ} (h : IrrExp α mu) : 2 ≤ mu := by
  obtain ⟨c, hc, hexp⟩ := h
  exact HurwitzLemma6.two_le_of_hasIrrExp hc hexp

/-- `IrrExp` is monotone in the exponent. -/
theorem irrExp_mono {α mu mu' : ℝ} (h : IrrExp α mu) (hle : mu ≤ mu') : IrrExp α mu' := by
  obtain ⟨c, hc, hexp⟩ := h
  exact ⟨c, hc, HurwitzLemma6.HasIrrExp.mono hc hexp hle⟩

/-- `√2` is an example: the hypothesis class of Proposition 1 is not empty at `μ = 2`. -/
theorem irrExp_sqrt_two : IrrExp (Real.sqrt 2) 2 := by
  obtain ⟨c, hc, h⟩ := HurwitzLemma6.exists_hasIrrExp_sqrt_two
  exact ⟨c, hc, h⟩

/-- **Proposition 1 without the hypothesis `2 ≤ μ`.**  Since `IrrExp α μ` already forces
`μ ≥ 2`, the paper's Proposition 1 holds for every irrationality exponent of `α`. -/
theorem prop1_statement_of_no_mu_bound (h : prop1_statement) :
    ∀ (α : ℝ) (mu : ℝ), IrrExp α mu → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ‖hurwitzSum N α‖ ≤ C * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε) := by
  intro α mu hirr ε hε
  exact h α mu (two_le_of_irrExp hirr) hirr ε hε


/-- **Proposition 1 with the hypothesis `2 ≤ μ` removed, as an equivalence.** -/
theorem prop1_statement_iff_no_mu_bound :
    prop1_statement ↔
      (∀ (α : ℝ) (mu : ℝ), IrrExp α mu → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ‖hurwitzSum N α‖ ≤ C * (N : ℝ) ^ (1 - 1 / (2 * mu) + ε)) := by
  constructor
  · intro h
    exact prop1_statement_of_no_mu_bound h
  · intro h α mu _hmu hirr ε hε
    exact h α mu hirr ε hε


/-- **The red claim at `μ = 2` for the explicit number `√2`.**  Instantiating Proposition 1 —
whose hypothesis `2 ≤ μ` is redundant (`two_le_of_irrExp`) and whose hypothesis class contains
`√2` at `μ = 2` (`irrExp_sqrt_two`) — gives `‖hurwitzSum N √2‖ ≪ N^(3/4+ε)`.

This is a statement about the *shape* of the paper's conclusion at an explicit `α`; it is
conditional on `prop1_statement`, which is what the remaining shell estimate produces. -/
theorem prop1_sqrt_two (h : prop1_statement) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖hurwitzSum N (Real.sqrt 2)‖ ≤ C * (N : ℝ) ^ (3 / 4 + ε) := by
  obtain ⟨C, hC, N₀, hN⟩ := h (Real.sqrt 2) 2 (by norm_num) irrExp_sqrt_two ε hε
  have hexp : (1 : ℝ) - 1 / (2 * 2) + ε = 3 / 4 + ε := by norm_num
  exact ⟨C, hC, N₀, fun N hN' => by rw [← hexp]; exact hN N hN'⟩

end Hurwitz

namespace Hurwitz

/-- **Proposition 1 at `α = √2`, `μ = 2`**: combining the paper's Proposition 1 (from
Vaughan's Lemma 2.2) with the fact that `√2` has irrationality exponent `2`. -/
theorem prop1_sqrt_two_of_vaughan {C_V : ℝ}
    (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖hurwitzSum N (Real.sqrt 2)‖ ≤ C * (N : ℝ) ^ (3 / 4 + ε) :=
  prop1_sqrt_two (prop1_of_vaughan hV) ε hε

end Hurwitz

/-!
# Lemma 8 of Heap–Rodgers–Sahay, *Dirichlet polynomial arguments for the fourth moment of
# Hurwitz zeta*

> Lemma 8. For fixed `α` which has finite irrationality exponent,
>   `∑_{n ≤ U} (1/n) |∑_{j₁j₂ = n} e(-α j₁ - α j₂)|² = (1 + o(1)) (log U)²` as `U → ∞`.

The proof has three ingredients, all available here:
* expanding `|c(n)|²` and splitting the quadruples `j₁j₂ = j₃j₄ = n` into the two "diagonal"
  families `(j₃,j₄) = (j₁,j₂)` and `(j₃,j₄) = (j₂,j₁)` (which contribute `τ(n)/n` each), the
  overlap `j₁ = j₂` (which must be subtracted), and the rest;
* the rest is exactly the condition `j₁ + j₂ ≠ j₃ + j₄`, i.e. `hurwitzSum`, so Proposition 1
  (`Hurwitz.prop1_statement`) bounds its dyadic blocks by `≪ N^{1-1/(2μ)+ε}/N`;
* `∑_{n ≤ U} τ(n)/n = (1/2)(log U)² + O(log U)`, elementary.
-/

namespace Dirichlet4

open scoped BigOperators

/-- The coefficient `c(n) = ∑_{j₁ j₂ = n} e(-α j₁ - α j₂)` of Lemma 8. -/
noncomputable def cCoef (α : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, Hurwitz.e (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))

/-- The left-hand side of Lemma 8, `∑_{n ≤ U} |c(n)|²/n`. -/
noncomputable def lem8Sum (α : ℝ) (U : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ)

end Dirichlet4

/-! ## Divisor asymptotic, the split identity and the shell identity -/


open Finset

namespace DivSum

/-! ## Harmonic sums and logarithmic sums, with elementary sharp bounds -/

/-- `Hv m = ∑_{k=1}^{m} 1/k`. -/
noncomputable def Hv (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)

/-- `Lv m = ∑_{k=1}^{m} log k / k`. -/
noncomputable def Lv (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1)

theorem Hv_eq_Icc (m : ℕ) : Hv m = ∑ k ∈ Finset.Icc 1 m, 1 / (k : ℝ) := by
  unfold Hv
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext x; simp]
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro x _
  norm_num [Nat.cast_add, Nat.cast_one]; ring

theorem Lv_eq_Icc (m : ℕ) : Lv m = ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) / (k : ℝ) := by
  unfold Lv
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext x; simp]
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro x _
  norm_num [Nat.cast_add, Nat.cast_one]; ring

/-- `1/k ≥ log((k+1)/k)`. -/
theorem one_div_ge_log_succ_div (k : ℕ) :
    Real.log (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
  have hk : (0:ℝ) < (k : ℝ) + 1 := by positivity
  have hx : (0:ℝ) < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) := by positivity
  have h := Real.log_le_sub_one_of_pos hx
  have h1 : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith [h, h1]

/-- `log (m+1) ≤ Hv m`. -/
theorem log_succ_le_Hv (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ Hv m := by
  have hterm : ∀ k ∈ Finset.range m,
      Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro k _
    have hk : (0:ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0:ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hlog : Real.log (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1))
        = Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) := Real.log_div hk2.ne' hk.ne'
    have h := one_div_ge_log_succ_div k
    linarith [hlog ▸ h]
  have hsum := Finset.sum_le_sum hterm
  have htelesc : ∑ k ∈ Finset.range m,
      (Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1))
      = Real.log ((m : ℝ) + 1) - Real.log ((0 : ℝ) + 1) := by
    have h := Finset.sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) + 1)) m
    simpa using h
  have h0 : Real.log ((0:ℝ) + 1) = 0 := by norm_num
  rw [htelesc, h0, sub_zero] at hsum
  simpa only [Hv] using hsum

/-- `1/k ≤ log k - log (k-1)` for `k ≥ 1`. -/
theorem one_div_le_log_sub (k : ℕ) (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log ((k : ℝ)) := by
  have hk0 : (0:ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx : (0:ℝ) < (k : ℝ) / ((k : ℝ) + 1) := by positivity
  have h := Real.log_le_sub_one_of_pos hx
  have h1 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
    field_simp; ring
  have hnn : (0:ℝ) < (k : ℝ) + 1 := by positivity
  have hlog : Real.log ((k : ℝ) / ((k : ℝ) + 1))
      = Real.log ((k : ℝ)) - Real.log ((k : ℝ) + 1) := Real.log_div hk0.ne' hnn.ne'
  rw [hlog, h1] at h
  linarith [h]

/-- `Hv m ≤ 1 + log m` for `m ≥ 1`. -/
theorem Hv_le_one_add_log (m : ℕ) (hm : 1 ≤ m) : Hv m ≤ 1 + Real.log (m : ℝ) := by
  have hterm : ∀ k ∈ Finset.range (m - 1),
      1 / ((k : ℝ) + 1 + 1) ≤ Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) := by
    intro k _
    have h := one_div_le_log_sub (k + 1) (by omega)
    push_cast at h ⊢
    linarith [h]
  have hsum := Finset.sum_le_sum hterm
  have htelesc : ∑ k ∈ Finset.range (m - 1),
      (Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1))
      = Real.log (((m - 1 : ℕ) : ℝ) + 1) - Real.log ((0 : ℝ) + 1) := by
    have h := Finset.sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) + 1)) (m - 1)
    simpa using h
  have hsplit : Hv m = ∑ k ∈ Finset.range (m - 1),
      1 / ((k : ℝ) + 1 + 1) + 1 := by
    unfold Hv
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    have hshift : (∑ k ∈ Finset.range (m - 1), 1 / (((k + 1 : ℕ) : ℝ) + 1))
        = ∑ k ∈ Finset.range (m - 1), 1 / ((k : ℝ) + 1 + 1) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      ring_nf
    rw [hshift]
    norm_num
  have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have h2 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - ((1:ℕ) : ℝ) := by
        rw [Nat.cast_sub hm]
      simpa using h2
    rw [h1]; ring
  have h0 : Real.log ((0:ℝ) + 1) = 0 := by norm_num
  rw [htelesc, hcast, h0, sub_zero] at hsum
  rw [hsplit]
  linarith [hsum]

/-! ### Auxiliary numerical bounds -/

/-- `∑_{j<m} 1/(j+1)^2 ≤ 2`. -/
theorem sum_inv_sq_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have hterm : ∀ j ∈ Finset.range m,
      1 / ((j : ℝ) + 1) ^ 2 ≤ 2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1 + 1)) := by
    intro j _
    have h1 : (0:ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : (0:ℝ) < (j : ℝ) + 1 + 1 := by positivity
    have key : 2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1 + 1))
        = 2 / (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1)) := by
      field_simp; ring
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h1, h2]
  have hsum := Finset.sum_le_sum hterm
  have htel : ∑ j ∈ Finset.range m,
      2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1 + 1))
      = 2 * (1 / ((0 : ℝ) + 1) - 1 / ((m : ℝ) + 1)) := by
    rw [← Finset.mul_sum]
    have h : ∑ i ∈ Finset.range m, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 1 + 1))
        = 1 / ((0 : ℝ) + 1) - 1 / ((m : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
        (Finset.sum_range_sub' (fun j : ℕ => 1 / ((j : ℝ) + 1)) m)
    rw [h]
  have hle2 : 2 * (1 / ((0 : ℝ) + 1) - 1 / ((m : ℝ) + 1)) ≤ 2 := by
    have h0 : (1:ℝ) / ((0:ℝ) + 1) = 1 := by norm_num
    have hm1 : (0:ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (0:ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    nlinarith [h0, hle]
  linarith [hsum, htel, hle2]

/-- `∑_{j<m} 1/((j+1) j) ≤ 1` (the `j = 0` summand is `0`). -/
theorem sum_inv_mul_le_one (m : ℕ) :
    ∑ j ∈ Finset.range m, 1 / (((j : ℝ) + 1) * (j : ℝ)) ≤ 1 := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / (((j : ℝ) + 1) * (j : ℝ))
      ≤ 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have hkey2 : 1 / ((((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ))
            = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) := by
          push_cast
          field_simp
          ring
        rw [hkey2]
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 1 + 1 := by push_cast; ring
        rw [hcast]
        linarith [ih]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have : (0:ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [key n]

/-! ### The logarithmic sum `∑ log k / k` -/

/-- `(1/2)(log m)^2 - 2 ≤ ∑_{k≤m} log k / k`. -/
theorem half_log_sq_sub_le_Lv (m : ℕ) :
    (1 / 2) * (Real.log (m : ℝ)) ^ 2 - 2 ≤ Lv m := by
  -- step 1: telescoping lower bound with `log (j+2)/(j+1)`
  have hterm : ∀ j ∈ Finset.range m,
      (1 / 2) * (Real.log ((j : ℝ) + 1 + 1)) ^ 2 - (1 / 2) * (Real.log ((j : ℝ) + 1)) ^ 2
        ≤ Real.log ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1) := by
    intro j _
    set A := Real.log ((j : ℝ) + 1 + 1) with hA
    set B := Real.log ((j : ℝ) + 1) with hB
    have h1 : (0:ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : (0:ℝ) < (j : ℝ) + 1 + 1 := by positivity
    have hBA : B ≤ A := by
      rw [hA, hB]; exact Real.log_le_log h1 (by linarith)
    have hA0 : 0 ≤ A := by
      rw [hA]; exact Real.log_nonneg (by linarith)
    have hAB : 0 ≤ A - B := by linarith
    have hle : (A + B) / 2 ≤ A := by linarith
    have hd : A - B ≤ 1 / ((j : ℝ) + 1) := by
      have h := one_div_ge_log_succ_div j
      have hlog : Real.log (((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) = A - B := by
        rw [hA, hB, Real.log_div h2.ne' h1.ne']
      linarith [hlog ▸ h]
    have e1 : (A - B) * ((A + B) / 2) ≤ (A - B) * A :=
      mul_le_mul_of_nonneg_left hle hAB
    have e2 : (A - B) * A ≤ (1 / ((j : ℝ) + 1)) * A :=
      mul_le_mul_of_nonneg_right hd hA0
    have e3 : (1 / 2) * A ^ 2 - (1 / 2) * B ^ 2 = (A - B) * ((A + B) / 2) := by ring
    have e2' : (A - B) * A ≤ A / ((j : ℝ) + 1) := by
      have h : (1 / ((j : ℝ) + 1)) * A = A / ((j : ℝ) + 1) := by
        rw [one_div, div_eq_mul_inv]; ring
      linarith [e2, h]
    rw [e3]
    linarith [e1, e2']
  have hsum := Finset.sum_le_sum hterm
  have htel : ∑ j ∈ Finset.range m,
      ((1 / 2) * (Real.log ((j : ℝ) + 1 + 1)) ^ 2 - (1 / 2) * (Real.log ((j : ℝ) + 1)) ^ 2)
      = (1 / 2) * (Real.log ((m : ℝ) + 1)) ^ 2 - (1 / 2) * (Real.log ((0 : ℝ) + 1)) ^ 2 := by
    have h := Finset.sum_range_sub (fun j : ℕ => (1 / 2) * (Real.log ((j : ℝ) + 1)) ^ 2) m
    simpa using h
  -- step 2: compare with Lv
  have hdiff : ∑ j ∈ Finset.range m, Real.log ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)
      ≤ Lv m + 2 := by
    have hsplit : ∑ j ∈ Finset.range m, Real.log ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)
        = Lv m + ∑ j ∈ Finset.range m,
            ((Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1)) := by
      unfold Lv
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have h1 : (0:ℝ) < (j : ℝ) + 1 := by positivity
      field_simp
      ring
    rw [hsplit]
    have hb : ∑ j ∈ Finset.range m,
        ((Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1))
        ≤ ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro j _
      have h1 : (0:ℝ) < (j : ℝ) + 1 := by positivity
      have h2 : (0:ℝ) < (j : ℝ) + 1 + 1 := by positivity
      have h := one_div_ge_log_succ_div j
      have hlog : Real.log (((j : ℝ) + 1 + 1) / ((j : ℝ) + 1))
          = Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1) := Real.log_div h2.ne' h1.ne'
      rw [div_le_div_iff₀ h1 (by positivity), sq]
      have hd : Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
        hlog ▸ h
      have h2' : (Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right hd (le_of_lt h1)
        rwa [one_div_mul_cancel h1.ne'] at hm
      nlinarith [h2', h1]
    have := sum_inv_sq_le_two m
    linarith [hb, this]
  have h0 : Real.log ((0 : ℝ) + 1) = 0 := by norm_num
  rw [htel, h0] at hsum
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    unfold Lv
    simp
  · have hmono : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hpos : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    nlinarith [hsum, hdiff, hmono, hpos]

/-- `log(j+1) - log j ≤ 1/j` for `j ≥ 1`. -/
theorem log_succ_sub_log_le (j : ℕ) (hj : 1 ≤ j) :
    Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) ≤ 1 / (j : ℝ) := by
  have hj0 : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
  have hj1 : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hx : (0:ℝ) < ((j : ℝ) + 1) / (j : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos hx
  have h1 : ((j : ℝ) + 1) / (j : ℝ) - 1 = 1 / (j : ℝ) := by field_simp; ring
  have hlog : Real.log (((j : ℝ) + 1) / (j : ℝ))
      = Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) := Real.log_div hj1.ne' hj0.ne'
  rw [hlog, h1] at h
  exact h

/-- Termwise upper bound: `log k / k ≤ (1/2)(log k)^2 - (1/2)(log (k-1))^2 + 1/(k(k-1))`. -/
theorem Lv_term (j : ℕ) :
    Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1)
      ≤ (1 / 2) * (Real.log ((j : ℝ) + 1)) ^ 2 - (1 / 2) * (Real.log (j : ℝ)) ^ 2
        + 1 / (((j : ℝ) + 1) * (j : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [Real.log_zero]
  · have hj0 : (0:ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hj1' : (1:ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    set A := Real.log ((j : ℝ) + 1) with hA
    set B := Real.log (j : ℝ) with hB
    set D := A - B with hD
    have hj1 : (0:ℝ) < (j : ℝ) + 1 := by positivity
    have hBA : B ≤ A := by rw [hA, hB]; exact Real.log_le_log hj0 (by linarith)
    have hA0 : 0 ≤ A := by rw [hA]; exact Real.log_nonneg (by linarith)
    have hD0 : 0 ≤ D := by rw [hD]; linarith
    have hD1 : 1 / ((j : ℝ) + 1) ≤ D := by
      rw [hD, hA, hB]; exact one_div_le_log_sub j hj
    have hDle : D ≤ 1 / (j : ℝ) := by
      rw [hD, hA, hB]; exact log_succ_sub_log_le j hj
    -- the error term bound
    have hDj : D * (j : ℝ) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hDle hj0.le
      rwa [one_div_mul_cancel hj0.ne'] at hm
    have hDj0 : 0 ≤ D * (j : ℝ) := mul_nonneg hD0 hj0.le
    have hD2 : D ^ 2 / 2 ≤ 1 / (((j : ℝ) + 1) * (j : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hDj, hDj0, hj0, hj1']
    have hstep : A * (1 / ((j : ℝ) + 1) - D) ≤ 0 := by
      have hle : 1 / ((j : ℝ) + 1) - D ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hA0 hle
    have hAeq : A / ((j : ℝ) + 1) = A * (1 / ((j : ℝ) + 1)) := (mul_one_div A _).symm
    rw [hAeq]
    linarith [hstep, hD2]

/-- `∑_{k≤m} log k / k ≤ (1/2)(log m)^2 + 1`. -/
theorem Lv_le_half_log_sq_add (m : ℕ) :
    Lv m ≤ (1 / 2) * (Real.log (m : ℝ)) ^ 2 + 1 := by
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range m) => Lv_term j)
  rw [Finset.sum_add_distrib] at hsum
  have htel : ∑ j ∈ Finset.range m,
      ((1 / 2) * (Real.log ((j : ℝ) + 1)) ^ 2 - (1 / 2) * (Real.log (j : ℝ)) ^ 2)
      = (1 / 2) * (Real.log (m : ℝ)) ^ 2 - (1 / 2) * (Real.log ((0 : ℝ))) ^ 2 := by
    have h := Finset.sum_range_sub (fun j : ℕ => (1 / 2) * (Real.log (j : ℝ)) ^ 2) m
    simpa using h
  have herr := sum_inv_mul_le_one m
  rw [htel, Real.log_zero] at hsum
  unfold Lv
  linarith [hsum, herr]

/-! ### Reindexing the divisor sum as `∑_{d ≤ N} (1/d) H(N/d)` -/

theorem divisors_eq_filter (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    n.divisors = (Finset.Icc 1 N).filter (fun d => d ∣ n) := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hn0 : n ≠ 0 := by omega
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hdvd, -⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact ⟨⟨hdpos, le_trans (Nat.le_of_dvd (by omega) hdvd) hnN⟩, hdvd⟩
  · rintro ⟨-, hdvd⟩
    exact ⟨hdvd, hn0⟩

theorem filter_dvd_eq_image (N d : ℕ) (hd : 1 ≤ d) :
    (Finset.Icc 1 N).filter (fun n => d ∣ n)
      = (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
  have hd0 : 0 < d := by omega
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hdvd⟩
    refine ⟨n / d, ⟨?_, Nat.div_le_div_right hnN⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hd0]
      have := Nat.le_of_dvd (by omega : 0 < n) hdvd
      simpa [Nat.mul_comm] using this
    · rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hdvd
  · rintro ⟨k, ⟨hk1, hkN⟩, hkn⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hkn]; exact Nat.mul_pos hd0 (by omega)
    · rw [← hkn]
      rw [Nat.le_div_iff_mul_le hd0] at hkN
      simpa [Nat.mul_comm] using hkN
    · rw [← hkn]; exact ⟨k, rfl⟩

/-- `∑_{n ≤ N} d(n)/n = ∑_{d ≤ N} (1/d) H(⌊N/d⌋)` where `H(m) = ∑_{k ≤ m} 1/k`. -/
theorem divSum_reindex (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) / (n : ℝ)
      = ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ)) * Hv (N / d) := by
  have hG : ∀ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) / (n : ℝ)
      = ∑ d ∈ Finset.Icc 1 N, (if d ∣ n then (1 : ℝ) / (n : ℝ) else 0) := by
    intro n hn
    have hsub := divisors_eq_filter N n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    have hc : ((Nat.divisors n).card : ℝ) = ∑ d ∈ n.divisors, (1 : ℝ) := by
      rw [Finset.card_eq_sum_ones]; push_cast; ring
    rw [hc, ← Finset.sum_filter (s := Finset.Icc 1 N) (p := fun d => d ∣ n)
      (f := fun d => (1 : ℝ) / (n : ℝ)), hsub]
    rw [Finset.sum_div]
  rw [Finset.sum_congr rfl hG, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd0 : 0 < d := hd1
  rw [← Finset.sum_filter, filter_dvd_eq_image N d hd1]
  rw [Finset.sum_image]
  · rw [Hv_eq_Icc, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℝ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    have hd0' : (d : ℝ) ≠ 0 := by
      have : d ≠ 0 := by omega
      exact_mod_cast this
    have hdk : ((d * k : ℕ) : ℝ) = (d : ℝ) * (k : ℝ) := by push_cast; ring
    rw [hdk]
    field_simp
  · intro k₁ _ k₂ _ h
    have hd0' : 0 < d := hd0
    exact Nat.mul_left_cancel hd0' h


/-! ### The divisor-sum asymptotic -/

/-- `⌊N/d⌋ + 1 > N/d` over the reals, for `d > 0`. -/
theorem div_lt_div_add_one (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have h : N < (N / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hR : (N:ℝ) < (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hR
  rw [div_lt_iff₀ hdR]
  linarith [hR]

/-- `log(N/d) ≤ H(⌊N/d⌋)`. -/
theorem log_div_le_Hv (N d : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    Real.log ((N : ℝ) / (d : ℝ)) ≤ Hv (N / d) := by
  have hNd : (0:ℕ) < N := by omega
  have hf : (N:ℝ)/(d:ℝ) < ((N / d : ℕ) : ℝ) + 1 := div_lt_div_add_one N d hd
  have hpos : (0:ℝ) < (N:ℝ)/(d:ℝ) := by
    exact div_pos (by exact_mod_cast hNd) (by exact_mod_cast hd)
  exact le_trans (Real.log_le_log hpos (le_of_lt hf)) (log_succ_le_Hv (N/d))

/-- `H(⌊N/d⌋) ≤ 1 + log(N/d)`. -/
theorem Hv_le_one_add_log_div (N d : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    Hv (N / d) ≤ 1 + Real.log ((N : ℝ) / (d : ℝ)) := by
  have hNd : (0:ℕ) < N := by omega
  have hq1 : 1 ≤ N / d := by
    rw [Nat.le_div_iff_mul_le hd]; simpa using hdN
  have h1 : Hv (N/d) ≤ 1 + Real.log (((N / d : ℕ) : ℝ)) := Hv_le_one_add_log (N/d) hq1
  have h2 : Real.log (((N / d : ℕ) : ℝ)) ≤ Real.log ((N:ℝ)/(d:ℝ)) := by
    refine Real.log_le_log (by exact_mod_cast hq1) ?_
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < (d:ℝ))]
    have h3 : ((N / d : ℕ) : ℝ) * (d:ℝ) ≤ (N:ℝ) := by
      have h := Nat.div_mul_le_self N d
      have h4 : (((N / d) * d : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast h
      rwa [Nat.cast_mul] at h4
    linarith
  linarith

/-- **The elementary divisor-sum asymptotic**:
`∑_{n ≤ N} d(n)/n = (1/2)(log N)^2 + O(log N)`. -/
theorem divisor_sum_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) / (n : ℝ)
          - (Real.log (N : ℝ)) ^ 2 / 2|
        ≤ C * (Real.log (N : ℝ) + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  intro N hN
  set L := Real.log (N : ℝ) with hL
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hLnn : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by exact_mod_cast hN)
  rw [divSum_reindex N hN]
  -- split off the error
  set E := ∑ d ∈ Finset.Icc 1 N,
      (1/(d:ℝ)) * (Hv (N/d) - Real.log ((N:ℝ)/(d:ℝ))) with hE
  have hmain : ∑ d ∈ Finset.Icc 1 N, (1/(d:ℝ)) * Real.log ((N:ℝ)/(d:ℝ))
      = L * Hv N - Lv N := by
    have hstep : ∀ d ∈ Finset.Icc 1 N, (1/(d:ℝ)) * Real.log ((N:ℝ)/(d:ℝ))
        = L * (1/(d:ℝ)) - Real.log (d:ℝ)/(d:ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd0 : (d:ℝ) ≠ 0 := by
        have : d ≠ 0 := by omega
        exact_mod_cast this
      rw [Real.log_div hNR.ne' hd0, hL]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Hv_eq_Icc, Lv_eq_Icc]
  have hDsplit : ∑ d ∈ Finset.Icc 1 N, (1/(d:ℝ)) * Hv (N/d)
      = (L * Hv N - Lv N) + E := by
    have hsplit : ∑ d ∈ Finset.Icc 1 N, (1/(d:ℝ)) * Hv (N/d)
        = ∑ d ∈ Finset.Icc 1 N, (1/(d:ℝ)) * Real.log ((N:ℝ)/(d:ℝ))
          + ∑ d ∈ Finset.Icc 1 N,
              (1/(d:ℝ)) * (Hv (N/d) - Real.log ((N:ℝ)/(d:ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro d _
      ring
    rw [hsplit, hmain, hE]
  -- bound the error term
  have hEbound : 0 ≤ E ∧ E ≤ 1 + L := by
    constructor
    · rw [hE]
      refine Finset.sum_nonneg ?_
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
      have h := log_div_le_Hv N d hd0 hdN
      exact mul_nonneg (by positivity) (by linarith)
    · rw [hE]
      have hbound : ∑ d ∈ Finset.Icc 1 N,
          (1/(d:ℝ)) * (Hv (N/d) - Real.log ((N:ℝ)/(d:ℝ))) ≤ Hv N := by
        have hterm : ∀ d ∈ Finset.Icc 1 N,
            (1/(d:ℝ)) * (Hv (N/d) - Real.log ((N:ℝ)/(d:ℝ))) ≤ 1/(d:ℝ) := by
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
          have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
          have h := Hv_le_one_add_log_div N d hd0 hdN
          have h3 : Hv (N/d) - Real.log ((N:ℝ)/(d:ℝ)) ≤ 1 := by linarith
          calc (1/(d:ℝ)) * (Hv (N/d) - Real.log ((N:ℝ)/(d:ℝ)))
              ≤ (1/(d:ℝ)) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = 1/(d:ℝ) := by ring
        calc ∑ d ∈ Finset.Icc 1 N,
              (1/(d:ℝ)) * (Hv (N/d) - Real.log ((N:ℝ)/(d:ℝ)))
            ≤ ∑ d ∈ Finset.Icc 1 N, 1/(d:ℝ) := Finset.sum_le_sum hterm
          _ = Hv N := by rw [Hv_eq_Icc]
      have hH : Hv N ≤ 1 + L := by
        rw [hL]; exact Hv_le_one_add_log N hN
      linarith
  -- main bounds
  have hb1 : 0 ≤ L * Hv N - L ^ 2 := by
    have hH : L ≤ Hv N := by
      have h := log_succ_le_Hv N
      rw [hL]
      have : Real.log (N:ℝ) ≤ Real.log ((N:ℝ)+1) := by
        refine Real.log_le_log hNR (by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hH hLnn, hLnn]
  have hb1' : L * Hv N - L ^ 2 ≤ L := by
    have hH : Hv N ≤ 1 + L := by rw [hL]; exact Hv_le_one_add_log N hN
    nlinarith [mul_le_mul_of_nonneg_left hH hLnn]
  have hb2 : -1 ≤ (1/2 : ℝ) * L ^ 2 - Lv N := by
    have h := Lv_le_half_log_sq_add N
    rw [← hL] at h
    linarith
  have hb2' : (1/2 : ℝ) * L ^ 2 - Lv N ≤ 2 := by
    have h := half_log_sq_sub_le_Lv N
    rw [← hL] at h
    linarith
  rw [hDsplit]
  have hkey : (L * Hv N - Lv N) + E - L ^ 2 / 2
      = (L * Hv N - L ^ 2) + ((1/2 : ℝ) * L ^ 2 - Lv N) + E := by ring
  rw [hkey, abs_le]
  constructor <;> linarith [hEbound.1, hEbound.2, hb1, hb1', hb2, hb2']


end DivSum


open Finset

namespace Split8

open DivSum

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

theorem star_e_eq_e_neg (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  rw [Complex.ofReal_neg]
  ring

theorem e_int_mul (x : ℝ) (k : ℤ) : e (k * x) = e x ^ k := by
  unfold e
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

noncomputable def cCoef (α : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, e (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))

/-- The quadruple phase. -/
noncomputable def T (α : ℝ) (n d d' : ℕ) : ℂ :=
  e (α * ((d' : ℝ) + ((n / d' : ℕ) : ℝ) - (d : ℝ) - ((n / d : ℕ) : ℝ)))

theorem mul_star_eq (α : ℝ) (n d d' : ℕ) :
    e (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))
        * star (e (-(α * ((d' : ℝ) + ((n / d' : ℕ) : ℝ))))) = T α n d d' := by
  have h1 : star (e (-(α * ((d' : ℝ) + ((n / d' : ℕ) : ℝ)))))
      = e (α * ((d' : ℝ) + ((n / d' : ℕ) : ℝ))) := by
    rw [star_e_eq_e_neg]; congr 1; ring
  rw [h1, ← e_add]
  unfold T
  congr 1
  ring

theorem cCoef_mul_star (α : ℝ) (n : ℕ) :
    cCoef α n * star (cCoef α n)
      = ∑ d ∈ n.divisors, ∑ d' ∈ n.divisors, T α n d d' := by
  unfold cCoef
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  refine Finset.sum_congr rfl ?_
  intro d' _
  exact mul_star_eq α n d d'

/-- The norm-squared expansion. -/
theorem norm_sq_cCoef (α : ℝ) (n : ℕ) :
    ‖cCoef α n‖ ^ 2 = (∑ d ∈ n.divisors, ∑ d' ∈ n.divisors, T α n d d').re := by
  have h1 : Complex.normSq (cCoef α n) = (cCoef α n * star (cCoef α n)).re := by
    rw [show star (cCoef α n) = (starRingEnd ℂ) (cCoef α n) from rfl, Complex.mul_conj]
    simp [Complex.normSq_apply]
  rw [Complex.sq_norm, h1, cCoef_mul_star α n]

/-- The divisor pairs whose sum `d + n/d` agrees: only `(d, d)` and `(d, n/d)` occur. -/
theorem add_div_eq_iff (n d x : ℕ) (hn : 1 ≤ n) (hd : d ∈ n.divisors) (hx : x ∈ n.divisors) :
    d + n / d = x + n / x ↔ x = d ∨ x = n / d := by
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hxvd : x ∣ n := (Nat.mem_divisors.mp hx).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hxvd (by omega)
  have hdR : ((d : ℝ)) ≠ 0 := by positivity
  have hxR : ((x : ℝ)) ≠ 0 := by positivity
  have hnd : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := Nat.cast_div hdvd hdR
  have hnx : ((n / x : ℕ) : ℝ) = (n : ℝ) / (x : ℝ) := Nat.cast_div hxvd hxR
  constructor
  · intro h
    have hR : (d : ℝ) + ((n / d : ℕ) : ℝ) = (x : ℝ) + ((n / x : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [hnd, hnx] at hR
    have key : ((x : ℝ) - (d : ℝ)) * ((x : ℝ) - (n : ℝ) / (d : ℝ)) = 0 := by
      field_simp at hR ⊢
      nlinarith [hR]
    rcases mul_eq_zero.mp key with h1 | h1
    · left; have : (x : ℝ) = (d : ℝ) := by linarith
      exact_mod_cast this
    · right
      have h2 : (x : ℝ) = (n : ℝ) / (d : ℝ) := by linarith
      have h3 : (x : ℝ) = ((n / d : ℕ) : ℝ) := by rw [hnd]; exact h2
      exact_mod_cast h3
  · rintro (rfl | rfl)
    · rfl
    · have hswap : n / (n / d) = d := Nat.div_div_self hdvd (by omega)
      rw [hswap]
      omega

/-- The set of `d ∣ n` with `d * d = n` (empty or a single element). -/
noncomputable def sqSet (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => d * d = n)

/-- The diagonal quadruples: their number is `2τ(n) - #{d : d^2 = n}`. -/
theorem diag_card (n : ℕ) (hn : 1 ≤ n) :
    (((n.divisors ×ˢ n.divisors).filter (fun p : ℕ × ℕ =>
        p.1 + n / p.1 = p.2 + n / p.2)).card : ℝ)
      = 2 * (n.divisors.card : ℝ) - ((sqSet n).card : ℝ) := by
  set D := n.divisors with hD
  have hn0 : n ≠ 0 := by omega
  have hfiber : ∀ d ∈ D, ((D.filter (fun x => d + n / d = x + n / x)).card : ℝ)
      = (if d * d = n then (1:ℝ) else 2) := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp (hD ▸ hd)).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hndvd : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hdvd).symm⟩
    have hnd : n / d ∈ D := by
      rw [hD]; exact Nat.mem_divisors.mpr ⟨hndvd, hn0⟩
    have hswap : n / (n / d) = d := Nat.div_div_self hdvd hn0
    have hE : D.filter (fun x => d + n / d = x + n / x) = ({d, n / d} : Finset ℕ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxD, hcond⟩
        rcases (add_div_eq_iff n d x hn (hD ▸ hd) (hD ▸ hxD)).mp hcond with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨hd, rfl⟩
        · exact ⟨hnd, by rw [hswap]; omega⟩
    have hiff : d = n / d ↔ d * d = n := by
      constructor
      · intro h
        nth_rewrite 2 [h]
        rw [Nat.mul_comm]
        exact Nat.div_mul_cancel hdvd
      · intro h
        have h2 : d * d / d = d := Nat.mul_div_right d hd0
        rw [h] at h2
        exact h2.symm
    rw [hE]
    by_cases h : d = n / d
    · rw [if_pos (hiff.mp h)]
      rw [show ({d, n / d} : Finset ℕ) = {d} by
        rw [show n / d = d from h.symm, Finset.insert_eq_self]
        simp]
      norm_num
    · rw [if_neg (fun hh => h (hiff.mpr hh)), Finset.card_pair h]
      norm_num
  have hA : ((((D ×ˢ D).filter (fun p : ℕ × ℕ => p.1 + n / p.1 = p.2 + n / p.2)).card : ℝ))
      = ∑ d ∈ D, ((D.filter (fun x => d + n / d = x + n / x)).card : ℝ) := by
    have h1 : ((((D ×ˢ D).filter (fun p : ℕ × ℕ => p.1 + n / p.1 = p.2 + n / p.2)).card : ℝ))
        = ∑ p ∈ D ×ˢ D,
            (if p.1 + n / p.1 = p.2 + n / p.2 then (1:ℝ) else 0) := by
      rw [Finset.sum_boole]
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [Finset.sum_boole]
  rw [hA]
  rw [Finset.sum_congr rfl (fun d hd => hfiber d hd)]
  have h3 : ∑ d ∈ D, (if d * d = n then (1:ℝ) else 2)
      = 2 * (D.card : ℝ) - ((D.filter (fun d => d * d = n)).card : ℝ) := by
    have h4 : ∀ d ∈ D, (if d * d = n then (1:ℝ) else 2)
        = 2 - (if d * d = n then (1:ℝ) else 0) := by
      intro d _
      by_cases h : d * d = n
      · rw [if_pos h, if_pos h]; norm_num
      · rw [if_neg h, if_neg h]; norm_num
    rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_boole]
    push_cast
    ring
  rw [h3]
  rfl

/-- The off-diagonal part of the expansion of `|c(n)|^2`. -/
noncomputable def offDiag (α : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, ∑ d' ∈ n.divisors,
    (if d + n / d ≠ d' + n / d' then T α n d d' else 0)

/-- **Expansion and split of `|c(n)|^2`**: the two diagonal families contribute `2τ(n)`, the
overlap `d = n/d` is subtracted once, and the rest is the off-diagonal part. -/
theorem norm_sq_split (α : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖cCoef α n‖ ^ 2
      = 2 * (n.divisors.card : ℝ) - ((sqSet n).card : ℝ) + (offDiag α n).re := by
  set D := n.divisors with hD
  have h1 : ‖cCoef α n‖ ^ 2
      = (∑ d ∈ D, ∑ d' ∈ D, T α n d d').re := norm_sq_cCoef α n
  -- split the double sum
  have hsplit : ∑ d ∈ D, ∑ d' ∈ D, T α n d d'
      = (∑ d ∈ D, ∑ d' ∈ D,
          (if d + n / d ≠ d' + n / d' then T α n d d' else 0))
        + (∑ d ∈ D, ∑ d' ∈ D,
          (if d + n / d ≠ d' + n / d' then (0:ℂ) else T α n d d')) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro d' _
    by_cases hc : d + n / d ≠ d' + n / d' <;> simp [hc]
  have hdiag : ∑ d ∈ D, ∑ d' ∈ D, (if d + n / d ≠ d' + n / d' then (0:ℂ) else T α n d d')
      = ((((D ×ˢ D).filter (fun p : ℕ × ℕ => p.1 + n / p.1 = p.2 + n / p.2)).card : ℕ) : ℂ) := by
    have hterm : ∀ d ∈ D, ∀ d' ∈ D,
        (if d + n / d ≠ d' + n / d' then (0:ℂ) else T α n d d')
          = (if d + n / d = d' + n / d' then (1:ℂ) else 0) := by
      intro d _ d' _
      by_cases hc : d + n / d = d' + n / d'
      · have hT : T α n d d' = 1 := by
          unfold T
          have hcR : (d:ℝ) + ((n/d:ℕ):ℝ) = (d':ℝ) + ((n/d':ℕ):ℝ) := by exact_mod_cast hc
          have hzero : α * ((d' : ℝ) + ((n / d' : ℕ) : ℝ) - (d : ℝ) - ((n / d : ℕ) : ℝ)) = 0 := by
            have hz : (d' : ℝ) + ((n / d' : ℕ) : ℝ) - (d : ℝ) - ((n / d : ℕ) : ℝ) = 0 := by
              linarith
            rw [hz]; ring
          rw [hzero, e_zero]
        rw [if_neg (not_not.mpr hc), if_pos hc, hT]
      · rw [if_pos hc, if_neg hc]
    rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun d' hd' => hterm d hd d' hd'))]
    have hstep : (∑ d ∈ D, ∑ d' ∈ D, (if d + n / d = d' + n / d' then (1:ℂ) else 0))
        = ∑ p ∈ D ×ˢ D, (if p.1 + n / p.1 = p.2 + n / p.2 then (1:ℂ) else 0) := by
      rw [Finset.sum_product]
    rw [hstep, Finset.sum_boole]
  rw [h1, hsplit, hdiag, Complex.add_re]
  have hcr : ∀ m : ℕ, (((m : ℕ) : ℂ)).re = (m : ℝ) := by intro m; push_cast; simp
  rw [hcr, diag_card n hn]
  unfold offDiag
  rw [hD]
  ring

theorem sqSet_card_le_one (n : ℕ) : (sqSet n).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [sqSet, Finset.mem_filter, Nat.mem_divisors] at ha hb
  have ha' : a * a = n := ha.2
  have hb' : b * b = n := hb.2
  exact Nat.mul_self_inj.mp (by rw [ha', hb'])

/-- The square-overlap correction is at most a harmonic sum, hence `O(log N)`. -/
theorem sqSum_le_Hv (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((sqSet n).card : ℝ) / (n : ℝ) ≤ Hv N := by
  have hterm : ∀ n ∈ Finset.Icc 1 N, ((sqSet n).card : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc : ((sqSet n).card : ℝ) ≤ 1 := by
      have := sqSet_card_le_one n
      exact_mod_cast this
    rw [div_le_div_iff₀ hn0 hn0]
    nlinarith [hc, hn0]
  calc ∑ n ∈ Finset.Icc 1 N, ((sqSet n).card : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) := Finset.sum_le_sum hterm
    _ = Hv N := (Hv_eq_Icc N).symm

/-- **Lemma 8, summed form of the split.**  The sum of `|c(n)|^2/n` is twice the divisor sum,
minus the square-overlap correction, plus the real part of the off-diagonal sum. -/
theorem lem8Sum_split (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ‖cCoef α n‖ ^ 2 / (n : ℝ)
      = 2 * (∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) / (n : ℝ))
        - (∑ n ∈ Finset.Icc 1 N, ((sqSet n).card : ℝ) / (n : ℝ))
        + (∑ n ∈ Finset.Icc 1 N, (offDiag α n).re / (n : ℝ)) := by
  have hstep : ∀ n ∈ Finset.Icc 1 N, ‖cCoef α n‖ ^ 2 / (n : ℝ)
      = 2 * (((Nat.divisors n).card : ℝ) / (n : ℝ)) - (((sqSet n).card : ℝ) / (n : ℝ))
        + (offDiag α n).re / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    rw [norm_sq_split α n hn1]
    field_simp
    try ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  try ring

/-- **Lemma 8 from a single off-diagonal hypothesis.**  If the weighted off-diagonal part is
`o((log U)^2)`, then `∑_{n ≤ U} |c(n)|^2/n = (1+o(1))(log U)^2`. -/
theorem lemma8_from_offDiag (α : ℝ)
    (hoff : ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      |∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (offDiag α n).re / (n : ℝ)| ≤ ε * (Real.log U) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      |(∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖cCoef α n‖ ^ 2 / (n : ℝ)) - (Real.log U) ^ 2|
        ≤ ε * (Real.log U) ^ 2 := by
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := divisor_sum_asymptotic
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set c : ℝ := 2 * C + 1 + 2 * Real.log 2 with hcdef
  set dd : ℝ := 2 * C + 1 with hddef
  have hcpos : 0 < c := by rw [hcdef]; linarith
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : ℝ, ∀ U : ℝ, U₁ ≤ U →
      c * Real.log U + dd ≤ (ε / 2) * (Real.log U) ^ 2 := by
    have hpoly : ∀ᶠ L : ℝ in Filter.atTop, c * L + dd ≤ (ε / 2) * L ^ 2 := by
      have hL : ∀ᶠ L : ℝ in Filter.atTop, max 1 (max (4 * c / ε) (4 * dd / ε)) ≤ L :=
        Filter.eventually_ge_atTop _
      filter_upwards [hL] with L hLgen
      have hε2 : 0 < ε / 2 := by linarith
      have h1 : (1:ℝ) ≤ L := le_trans (le_max_left _ _) hLgen
      have h2 : 4 * c / ε ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLgen
      have h3 : 4 * dd / ε ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLgen
      have h4 : 0 < L := by linarith
      have hddpos : 0 ≤ dd := by rw [hddef]; linarith
      have h2' : 4 * c ≤ L * ε := by
        rw [div_le_iff₀ hε] at h2; linarith
      have h3' : 4 * dd ≤ L * ε := by
        rw [div_le_iff₀ hε] at h3; linarith
      have h5 : c * L ≤ (ε / 4) * L ^ 2 := by nlinarith [h2', h4]
      have h6 : dd ≤ (ε / 4) * L ^ 2 := by nlinarith [h3', h1, h4]
      linarith [h5, h6]
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually hpoly)
    exact ⟨a, ha⟩
  obtain ⟨U₂, hU₂pos, hU₂⟩ := hoff (ε / 2) (by linarith)
  refine ⟨max (max U₁ 2) U₂, by positivity, ?_⟩
  intro U hU
  have hU2 : 2 ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hU1 : U₁ ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hU2' : U₂ ≤ U := le_trans (le_max_right _ _) hU
  have hUpos : (0:ℝ) < U := by linarith
  set N := ⌊U⌋₊ with hNdef
  have hN1 : 1 ≤ N := by
    rw [hNdef]
    exact Nat.le_floor (by exact_mod_cast (by linarith : (1:ℝ) ≤ U))
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hNU : (N:ℝ) ≤ U := by rw [hNdef]; exact Nat.floor_le (by linarith)
  have hNU2 : U < (N:ℝ) + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one U
  set L := Real.log U with hLdef
  set LN := Real.log (N:ℝ) with hLNdef
  have hLnn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLNnn : 0 ≤ LN := Real.log_nonneg hNR
  have hLNle : LN ≤ L := Real.log_le_log hNpos hNU
  have hLle : L ≤ LN + Real.log 2 := by
    have h1 : (N:ℝ) + 1 ≤ (N:ℝ) + (N:ℝ) := by linarith
    have h2 : Real.log U ≤ Real.log ((N:ℝ) + 1) := Real.log_le_log hUpos (le_of_lt hNU2)
    have h3 : Real.log ((N:ℝ) + 1) ≤ Real.log ((N:ℝ) + (N:ℝ)) :=
      Real.log_le_log (by linarith) h1
    have h4 : Real.log ((N:ℝ) + (N:ℝ)) = LN + Real.log 2 := by
      rw [hLNdef, show (N:ℝ) + (N:ℝ) = (N:ℝ) * 2 by ring,
        Real.log_mul (by linarith) (by norm_num : (2:ℝ) ≠ 0)]
    linarith
  -- the pieces
  have hsplit := lem8Sum_split α N hN1
  have hD := hC N hN1
  rw [show Real.log ((N:ℕ):ℝ) = LN from hLNdef.symm] at hD
  set D := ∑ n ∈ Finset.Icc 1 N, ((Nat.divisors n).card : ℝ) / (n : ℝ) with hDdef
  set SQ := ∑ n ∈ Finset.Icc 1 N, ((sqSet n).card : ℝ) / (n : ℝ) with hSQdef
  set OFF := ∑ n ∈ Finset.Icc 1 N, (offDiag α n).re / (n : ℝ) with hOFFdef
  set S := ∑ n ∈ Finset.Icc 1 N, ‖cCoef α n‖ ^ 2 / (n : ℝ) with hSdef
  have hSQ1 : 0 ≤ SQ := by
    rw [hSQdef]
    refine Finset.sum_nonneg ?_
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have : (0:ℝ) ≤ ((sqSet n).card : ℝ) := by positivity
    positivity
  have hSQ2 : SQ ≤ 1 + LN := by
    rw [hSQdef, hLNdef]
    exact le_trans (sqSum_le_Hv N hN1) (Hv_le_one_add_log N hN1)
  have hOFF : |OFF| ≤ (ε / 2) * L ^ 2 := by
    rw [hOFFdef]
    have := hU₂ U hU2'
    rw [show ⌊U⌋₊ = N from hNdef.symm] at this
    rw [hLdef]
    exact this
  have hL2 : |LN ^ 2 - L ^ 2| ≤ 2 * Real.log 2 * L := by
    have hab : |LN ^ 2 - L ^ 2| = |LN - L| * |LN + L| := by
      rw [← abs_mul]; ring_nf
    have h2 : |LN - L| ≤ Real.log 2 := by
      rw [abs_le]; constructor <;> linarith
    have h3 : |LN + L| ≤ 2 * L := by
      rw [abs_le]; constructor <;> linarith
    rw [hab]
    calc |LN - L| * |LN + L| ≤ Real.log 2 * (2 * L) :=
          mul_le_mul h2 h3 (abs_nonneg _) hlog2pos.le
      _ = 2 * Real.log 2 * L := by ring
  have hkey : S - L ^ 2 = (2 * D - LN ^ 2) - SQ + OFF + (LN ^ 2 - L ^ 2) := by
    rw [hsplit]; ring
  -- bounds on the pieces
  have hDa := abs_le.mp hD
  have hOFFa := abs_le.mp hOFF
  have hL2a := abs_le.mp hL2
  have hUe := hU₁ U hU1
  have hCnonneg : (0:ℝ) ≤ 2 * C := by linarith
  have h5 : 2 * C * (LN + 1) ≤ 2 * C * (L + 1) := by
    nlinarith [hLNle, hCnonneg]
  have h6 : 2 * C * (L + 1) + 2 * Real.log 2 * L ≤ c * L + dd := by
    rw [hcdef, hddef]; linarith
  have hub : (2 * D - LN ^ 2) - SQ + OFF + (LN ^ 2 - L ^ 2) ≤ ε * L ^ 2 := by
    have h1 : 2 * D - LN ^ 2 ≤ 2 * C * (LN + 1) := by linarith [hDa.2]
    have h3 : OFF ≤ (ε / 2) * L ^ 2 := hOFFa.2
    have h4 : LN ^ 2 - L ^ 2 ≤ 2 * Real.log 2 * L := hL2a.2
    have h7 : (ε / 2) * L ^ 2 + (c * L + dd) ≤ ε * L ^ 2 := by linarith [hUe]
    linarith [h1, hSQ1, h3, h4, h5, h6, h7]
  have hlb : -(ε * L ^ 2) ≤ (2 * D - LN ^ 2) - SQ + OFF + (LN ^ 2 - L ^ 2) := by
    have h1 : -(2 * C * (LN + 1)) ≤ 2 * D - LN ^ 2 := by linarith [hDa.1]
    have h3 : -(ε / 2) * L ^ 2 ≤ OFF := by linarith [hOFFa.1]
    have h4 : -(2 * Real.log 2 * L) ≤ LN ^ 2 - L ^ 2 := by linarith [hL2a.1]
    have h8 : -(2 * C * (L + 1)) ≤ -(2 * C * (LN + 1)) := by linarith [h5]
    have h7 : -(ε * L ^ 2) ≤ -(ε / 2) * L ^ 2 - (c * L + dd) := by linarith [hUe]
    have h9 : -(2 * C * (L + 1)) - (1 + L) - (ε / 2) * L ^ 2 - 2 * Real.log 2 * L
        = -(ε / 2) * L ^ 2 - (c * L + dd) := by
      rw [hcdef, hddef]; ring
    linarith [h1, h8, hSQ2, h3, h4, h7, h9]
  rw [hkey, abs_le]
  exact ⟨hlb, hub⟩

/-! ### Reindexing: `∑_{n ≤ N, d | n}` as a double sum, and the identification with `hurwitzSum` -/

/-- A local copy of `Hurwitz.hurwitzSum` of `Lemma8_base` (definitionally identical). -/
noncomputable def hurwitzSum' (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m1 ∈ Finset.Icc 1 (2 * N), ∑ m2 ∈ Finset.Icc 1 (2 * N),
    ∑ n1 ∈ Finset.Icc 1 (2 * N), ∑ n2 ∈ Finset.Icc 1 (2 * N),
      if m1 * m2 = n1 * n2 ∧ N ≤ m1 * m2 ∧ m1 * m2 < 2 * N ∧ m1 + m2 ≠ n1 + n2 then
        e (α * ((m1 : ℝ) + (m2 : ℝ) - (n1 : ℝ) - (n2 : ℝ)))
      else 0

/-- `∑_{d | n} Y d` as a sum over all factor pairs `c * e = n` with `c, e ≤ 2N`. -/
theorem sum_divisors_eq_double (N n : ℕ) (hn0 : n ≠ 0) (hn2 : n ≤ 2 * N) (Y : ℕ → ℂ) :
    ∑ d ∈ n.divisors, Y d
      = ∑ c ∈ Finset.Icc 1 (2 * N), ∑ ee ∈ Finset.Icc 1 (2 * N),
          (if c * ee = n then Y c else 0) := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hprod : (∑ q ∈ Finset.Icc 1 (2 * N) ×ˢ Finset.Icc 1 (2 * N),
        (if q.1 * q.2 = n then Y q.1 else 0))
      = ∑ c ∈ Finset.Icc 1 (2 * N), ∑ ee ∈ Finset.Icc 1 (2 * N),
          (if c * ee = n then Y c else 0) := Finset.sum_product _ _ _
  rw [← hprod, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun d => (d, n / d)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    obtain ⟨hdvd, -⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
    have hdle : d ≤ n := Nat.le_of_dvd hnpos hdvd
    have hkpos : 0 < n / d := Nat.div_pos hdle hdpos
    have hkle : n / d ≤ n := Nat.div_le_self n d
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hdpos, by omega⟩, ⟨hkpos, by omega⟩⟩, ?_⟩
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hdvd
  · intro d1 _ d2 _ h
    simp only [Prod.mk.injEq] at h
    exact h.1
  · intro q hq
    obtain ⟨q1, q2⟩ := q
    obtain ⟨hqmem, hqn⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1mem, -⟩ := Finset.mem_product.mp hqmem
    have hq1pos : 0 < q1 := (Finset.mem_Icc.mp hq1mem).1
    refine ⟨q1, ?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨by rw [← hqn]; exact dvd_mul_right q1 q2, hn0⟩
    · exact Prod.ext rfl (by rw [← hqn]; exact Nat.mul_div_right q2 hq1pos)
  · intro d _
    rfl

/-- `S.filter (· ∣ a)` as the image of the `b` with `a*b ∈ S`. -/
theorem filter_dvd_Icc_eq_image (N a : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) :
    (Finset.Icc N (2 * N - 1)).filter (fun n => a ∣ n)
      = ((Finset.Icc 1 (2 * N)).filter
          (fun b => a * b ∈ Finset.Icc N (2 * N - 1))).image (fun b => a * b) := by
  have hapos : 0 < a := ha
  ext n
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hnlo, hnhi⟩, hdvd⟩
    have hnpos : 0 < n := by omega
    have hav : a * (n / a) = n := by
      rw [Nat.mul_comm]; exact Nat.div_mul_cancel hdvd
    refine ⟨n / a, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hapos
    · exact le_trans (Nat.div_le_self n a) (by omega)
    · rw [hav]; exact ⟨hnlo, hnhi⟩
    · exact hav
  · rintro ⟨b, ⟨⟨hb1, hb2⟩, hbS⟩, rfl⟩
    exact ⟨hbS, ⟨b, rfl⟩⟩

/-- `∑_{n ∈ Icc N (2N-1)} ∑_{d | n} X n d` as a double sum over `(a,b) ∈ [1,2N]²`. -/
theorem sum_Icc_divisors_eq_double (N : ℕ) (hN : 1 ≤ N) (X : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.Icc N (2 * N - 1), ∑ d ∈ n.divisors, X n d
      = ∑ a ∈ Finset.Icc 1 (2 * N), ∑ b ∈ Finset.Icc 1 (2 * N),
          (if a * b ∈ Finset.Icc N (2 * N - 1) then X (a * b) a else 0) := by
  have step1 : ∀ n ∈ Finset.Icc N (2 * N - 1), ∑ d ∈ n.divisors, X n d
      = ∑ a ∈ Finset.Icc 1 (2 * N), (if a ∣ n then X n a else 0) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := by omega
    have hn2 : n ≤ 2 * N := by omega
    have hsub := DivSum.divisors_eq_filter (2 * N) n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)
    rw [hsub, Finset.sum_filter]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a haa
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haa).1
  have hapos : 0 < a := ha1
  conv_lhs => rw [← Finset.sum_filter]
  conv_rhs => rw [← Finset.sum_filter]
  rw [filter_dvd_Icc_eq_image N a hN ha1,
    Finset.sum_image (fun b1 _ b2 _ h => Nat.mul_left_cancel hapos h)]

theorem star_offDiag_eq (α : ℝ) (n : ℕ) :
    star (offDiag α n)
      = ∑ d ∈ n.divisors, ∑ d' ∈ n.divisors,
          (if d + n / d ≠ d' + n / d' then
            e (α * ((d : ℝ) + ((n / d : ℕ) : ℝ) - (d' : ℝ) - ((n / d' : ℕ) : ℝ))) else 0) := by
  unfold offDiag
  rw [star_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [star_sum]
  refine Finset.sum_congr rfl ?_
  intro d' _
  by_cases hc : d + n / d ≠ d' + n / d'
  · rw [if_pos hc, if_pos hc]
    unfold T
    rw [star_e_eq_e_neg]
    congr 1
    ring
  · rw [if_neg hc, if_neg hc, star_zero]


/-- The common quadruple form. -/
noncomputable def quad (N : ℕ) (α : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 (2 * N), ∑ b ∈ Finset.Icc 1 (2 * N),
    ∑ c ∈ Finset.Icc 1 (2 * N), ∑ ee ∈ Finset.Icc 1 (2 * N),
      (if a * b ∈ Finset.Icc N (2 * N - 1) ∧ c * ee = a * b ∧ a + b ≠ c + ee
        then e (α * ((a : ℝ) + (b : ℝ) - (c : ℝ) - (ee : ℝ))) else 0)

theorem hurwitzSum'_eq_quad (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    hurwitzSum' N α = quad N α := by
  have hiff : ∀ a b c ee : ℕ,
      (a * b = c * ee ∧ N ≤ a * b ∧ a * b < 2 * N ∧ a + b ≠ c + ee)
        ↔ (a * b ∈ Finset.Icc N (2 * N - 1) ∧ c * ee = a * b ∧ a + b ≠ c + ee) := by
    intro a b c ee
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h2, by omega⟩, h1.symm, h4⟩
    · rintro ⟨⟨h2, h3⟩, h1, h4⟩
      exact ⟨h1.symm, h2, by omega, h4⟩
  unfold hurwitzSum' quad
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun ee _ => ?_))))
  by_cases h : a * b = c * ee ∧ N ≤ a * b ∧ a * b < 2 * N ∧ a + b ≠ c + ee
  · rw [if_pos h, if_pos ((hiff a b c ee).mp h)]
  · rw [if_neg h, if_neg (fun hh => h ((hiff a b c ee).mpr hh))]

theorem sum_star_offDiag_eq_quad (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    ∑ n ∈ Finset.Icc N (2 * N - 1), star (offDiag α n) = quad N α := by
  rw [Finset.sum_congr rfl (fun n _ => star_offDiag_eq α n)]
  rw [sum_Icc_divisors_eq_double N hN (fun n d => ∑ d' ∈ n.divisors,
        (if d + n / d ≠ d' + n / d' then
          e (α * ((d : ℝ) + ((n / d : ℕ) : ℝ) - (d' : ℝ) - ((n / d' : ℕ) : ℝ))) else 0))]
  unfold quad
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hapos : 0 < a := ha1
  by_cases hab : a * b ∈ Finset.Icc N (2 * N - 1)
  · rw [if_pos hab]
    have hdiva : a * b / a = b := Nat.mul_div_right b hapos
    rw [hdiva]
    have hne : a * b ≠ 0 := by
      simp only [Finset.mem_Icc] at hab; omega
    have hle : a * b ≤ 2 * N := by
      simp only [Finset.mem_Icc] at hab; omega
    rw [sum_divisors_eq_double N (a * b) hne hle
      (fun c => if a + b ≠ c + (a * b) / c then
        e (α * ((a : ℝ) + (b : ℝ) - (c : ℝ) - (((a * b) / c : ℕ) : ℝ))) else 0)]
    refine Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (fun ee _ => ?_))
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hcpos : 0 < c := hc1
    by_cases h1 : c * ee = a * b
    · have hce : a * b / c = ee := by
        rw [← h1]; exact Nat.mul_div_right ee hcpos
      by_cases h2 : a + b ≠ c + ee
      · have h2' : a + b ≠ c + (a * b) / c := by rw [hce]; exact h2
        rw [if_pos h1, if_pos h2',
          if_pos (show a * b ∈ Finset.Icc N (2 * N - 1) ∧ c * ee = a * b ∧ a + b ≠ c + ee
            from ⟨hab, h1, h2⟩), hce]
      · have h2' : ¬ (a + b ≠ c + (a * b) / c) := by rw [hce]; exact h2
        rw [if_pos h1, if_neg h2',
          if_neg (show ¬ (a * b ∈ Finset.Icc N (2 * N - 1) ∧ c * ee = a * b ∧ a + b ≠ c + ee)
            from fun hh => h2 hh.2.2)]
    · rw [if_neg h1,
        if_neg (show ¬ (a * b ∈ Finset.Icc N (2 * N - 1) ∧ c * ee = a * b ∧ a + b ≠ c + ee)
          from fun hh => h1 hh.2.1)]
  · rw [if_neg hab]
    symm
    refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun ee _ => ?_))
    rw [if_neg (fun hh => hab hh.1)]


/-- **The off-diagonal sum *is* `hurwitzSum`.**  (`hurwitzSum'` is `Hurwitz.hurwitzSum`
verbatim, so this transfers by `rfl`.) -/
theorem sum_star_offDiag_eq_hurwitzSum' (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    ∑ n ∈ Finset.Icc N (2 * N - 1), star (offDiag α n) = hurwitzSum' N α :=
  (sum_star_offDiag_eq_quad N hN α).trans (hurwitzSum'_eq_quad N hN α).symm

/-- **The handsome corollary**: the real part of the shell sum is bounded by `‖hurwitzSum‖`. -/
theorem abs_shell_sum_le (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    |∑ n ∈ Finset.Icc N (2 * N - 1), (offDiag α n).re| ≤ ‖hurwitzSum' N α‖ := by
  have h := sum_star_offDiag_eq_hurwitzSum' N hN α
  have h2 : star (∑ n ∈ Finset.Icc N (2 * N - 1), offDiag α n) = hurwitzSum' N α := by
    rw [star_sum]; exact h
  rw [← h2, Complex.star_def, Complex.norm_conj]
  calc |∑ n ∈ Finset.Icc N (2 * N - 1), (offDiag α n).re|
      = |(∑ n ∈ Finset.Icc N (2 * N - 1), offDiag α n).re| := by rw [Complex.re_sum]
    _ ≤ ‖∑ n ∈ Finset.Icc N (2 * N - 1), offDiag α n‖ := Complex.abs_re_le_norm _

end Split8

/-! ### Adapter: `(Split8.offDiag α n).re = Bridge.offDiag α n` -/

namespace Split8

/-- `n` is a perfect square iff `Nat.sqrt n` is a square root of `n`. -/
theorem exists_sq_iff (n : ℕ) : (∃ m : ℕ, m * m = n) ↔ Nat.sqrt n * Nat.sqrt n = n := by
  constructor
  · rintro ⟨m, hm⟩
    have h2 : Nat.sqrt (m * m) = Nat.sqrt n := congrArg Nat.sqrt hm
    rw [show m * m = m ^ 2 from (pow_two m).symm, Nat.sqrt_eq'] at h2
    rw [← h2]
    exact hm
  · exact fun h => ⟨Nat.sqrt n, h⟩

/-- For `n ≥ 1` the set of `d ∈ n.divisors` with `d * d = n` has cardinality `1` if `n` is a
square and `0` otherwise. -/
theorem sqSet_card_eq (n : ℕ) (hn : 1 ≤ n) :
    (sqSet n).card = if Nat.sqrt n * Nat.sqrt n = n then 1 else 0 := by
  by_cases h : Nat.sqrt n * Nat.sqrt n = n
  · rw [if_pos h]
    have hmem : Nat.sqrt n ∈ sqSet n := by
      simp only [sqSet, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨Nat.sqrt n, h.symm⟩, by omega⟩, h⟩
    refine Finset.card_eq_one.mpr ⟨Nat.sqrt n, ?_⟩
    ext d
    simp only [sqSet, Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨-, -⟩, hd⟩
      have hd' : d ^ 2 = Nat.sqrt n ^ 2 := by
        rw [pow_two, pow_two]; exact hd.trans h.symm
      have h2 := congrArg Nat.sqrt hd'
      rwa [Nat.sqrt_eq', Nat.sqrt_eq'] at h2
    · rintro rfl
      exact ⟨⟨⟨Nat.sqrt n, h.symm⟩, by omega⟩, h⟩
  · rw [if_neg h]
    rcases Nat.eq_zero_or_pos (sqSet n).card with h0 | hpos
    · exact h0
    · obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
      simp only [sqSet, Finset.mem_filter] at hd
      exact absurd ((exists_sq_iff n).mp ⟨d, hd.2⟩) h

/-- **The split output is exactly `offDiag`** (for `n ≥ 1`):
`(Split8.offDiag α n).re = ‖cCoef α n‖² − (2 τ(n) − 1_{n square})`. -/
theorem offDiag_re_eq (α : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (offDiag α n).re
      = ‖cCoef α n‖ ^ 2 - (2 * (n.divisors.card : ℝ) -
          (if Nat.sqrt n * Nat.sqrt n = n then 1 else 0)) := by
  have h := norm_sq_split α n hn
  have hc : ((sqSet n).card : ℝ) =
      (if Nat.sqrt n * Nat.sqrt n = n then (1 : ℝ) else 0) := by
    rw [sqSet_card_eq n hn]
    split_ifs <;> norm_num
  rw [hc] at h
  linarith [h]

end Split8

/-! ## Bridge: Proposition 1 ⇒ the weighted off-diagonal bound -/

/-!
## Bridge: Proposition 1 ⇒ the off-diagonal (`1/n`-weighted) bound of Lemma 8
-/

open scoped BigOperators

namespace Dirichlet4
namespace Bridge

/-- `9/8 ≤ 2 ^ (1 - σ)` for `σ ≤ 1/2`. -/
lemma rpow_two_ge {σ : ℝ} (hσ : σ ≤ 1 / 2) : (9 : ℝ) / 8 ≤ (2 : ℝ) ^ (1 - σ) := by
  have hmono : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 - σ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnum : (9 : ℝ) / 8 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- `(1/2) ^ (1 - σ) ≤ 7/9` for `σ ≤ 1/2`. -/
lemma rpow_half_le {σ : ℝ} (hσ : σ ≤ 1 / 2) : (1 / 2 : ℝ) ^ (1 - σ) ≤ 7 / 9 := by
  have hmono : (1 / 2 : ℝ) ^ (1 - σ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  refine hmono.trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- `Icc 1 n = Ioc 0 n` for naturals. -/
lemma Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- Splitting a prefix sum at `m`. -/
lemma sum_Icc_split {f : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, f i) = (∑ i ∈ Finset.Icc 1 m, f i) + ∑ i ∈ Finset.Ioc m n, f i := by
  rw [Icc_one_eq_Ioc_zero n, Icc_one_eq_Ioc_zero m,
    ← Finset.Ioc_union_Ioc_eq_Ioc (show 0 ≤ m by omega) h, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
    simp only [Finset.mem_Ioc] at hx1 hx2
    omega

/-- **Prefix sums are bounded by the shell bounds.**  A halving recursion: for `T ≥ 2`, with
`M = T / 2`, the prefix sum at `T` is the prefix sum at `M` plus the shell sum on `(M, 2M]`
plus at most one extra term `b T`. -/
theorem partial_sum_bound {b : ℕ → ℝ} {K σ : ℝ} (hK : 0 < K) (hσ1 : σ ≤ 1 / 2)
    (hshell : ∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Ioc M (2 * M), b n| ≤ K * (M : ℝ) ^ (1 - σ))
    (hpt : ∀ n : ℕ, 1 ≤ n → |b n| ≤ K * (n : ℝ) ^ (1 - σ)) :
    ∀ T : ℕ, 1 ≤ T → |∑ n ∈ Finset.Icc 1 T, b n| ≤ 8 * K * (T : ℝ) ^ (1 - σ) := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro hT
    rcases lt_or_ge T 2 with h2 | h2
    · interval_cases T
      have h1 : ((1 : ℕ) : ℝ) ^ (1 - σ) = 1 := by
        rw [Nat.cast_one, Real.one_rpow]
      have hsum : (∑ n ∈ Finset.Icc 1 1, b n) = b 1 := by simp
      have hb := hpt 1 le_rfl
      rw [h1, mul_one] at hb
      rw [hsum, h1]
      linarith
    · set M := T / 2 with hMdef
      have hM1 : 1 ≤ M := by omega
      have hMT : M < T := by omega
      have hMpos : (0 : ℝ) ≤ (M : ℝ) := by positivity
      have hmp : (0 : ℝ) ≤ (M : ℝ) ^ (1 - σ) := Real.rpow_nonneg hMpos _
      have hIH : |∑ n ∈ Finset.Icc 1 M, b n| ≤ 8 * K * (M : ℝ) ^ (1 - σ) := ih M hMT hM1
      have hS : |∑ n ∈ Finset.Ioc M (2 * M), b n| ≤ K * (M : ℝ) ^ (1 - σ) := hshell M hM1
      have hcases : T = 2 * M ∨ T = 2 * M + 1 := by omega
      rcases hcases with hcase | hcase
      · rw [hcase]
        have hsplit : (∑ n ∈ Finset.Icc 1 (2 * M), b n)
            = (∑ n ∈ Finset.Icc 1 M, b n) + ∑ n ∈ Finset.Ioc M (2 * M), b n := by
          rw [sum_Icc_split (show M ≤ 2 * M by omega)]
        rw [hsplit]
        have hstep : 8 * K * (M : ℝ) ^ (1 - σ) + K * (M : ℝ) ^ (1 - σ)
            ≤ 8 * K * ((2 * M : ℕ) : ℝ) ^ (1 - σ) := by
          push_cast
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hMpos]
          have h2' : (9 : ℝ) ≤ 8 * (2 : ℝ) ^ (1 - σ) := by
            have h := rpow_two_ge hσ1
            linarith
          have h5 : 8 * K * ((2 : ℝ) ^ (1 - σ) * (M : ℝ) ^ (1 - σ))
              - (8 * K * (M : ℝ) ^ (1 - σ) + K * (M : ℝ) ^ (1 - σ))
              = (8 * (2 : ℝ) ^ (1 - σ) - 9) * (K * (M : ℝ) ^ (1 - σ)) := by ring
          have h8 : (0 : ℝ) ≤ 8 * (2 : ℝ) ^ (1 - σ) - 9 := by linarith
          have h9 : (0 : ℝ) ≤ K * (M : ℝ) ^ (1 - σ) := by positivity
          have h10 : (0 : ℝ) ≤ (8 * (2 : ℝ) ^ (1 - σ) - 9) * (K * (M : ℝ) ^ (1 - σ)) :=
            mul_nonneg h8 h9
          linarith [h5, h10]
        calc |(∑ n ∈ Finset.Icc 1 M, b n) + ∑ n ∈ Finset.Ioc M (2 * M), b n|
            ≤ |∑ n ∈ Finset.Icc 1 M, b n| + |∑ n ∈ Finset.Ioc M (2 * M), b n| := abs_add_le _ _
          _ ≤ 8 * K * (M : ℝ) ^ (1 - σ) + K * (M : ℝ) ^ (1 - σ) := by linarith
          _ ≤ 8 * K * ((2 * M : ℕ) : ℝ) ^ (1 - σ) := hstep
      · rw [hcase]
        have hA : (∑ n ∈ Finset.Icc 1 (2 * M + 1), b n)
            = (∑ n ∈ Finset.Icc 1 (2 * M), b n) + b (2 * M + 1) :=
          Finset.sum_Icc_succ_top (by omega) b
        have hB : (∑ n ∈ Finset.Icc 1 (2 * M), b n)
            = (∑ n ∈ Finset.Icc 1 M, b n) + ∑ n ∈ Finset.Ioc M (2 * M), b n := by
          rw [sum_Icc_split (show M ≤ 2 * M by omega)]
        rw [hA, hB]
        have hpt' : |b (2 * M + 1)| ≤ K * ((2 * M + 1 : ℕ) : ℝ) ^ (1 - σ) := hpt _ (by omega)
        have hstep : 8 * K * (M : ℝ) ^ (1 - σ) + K * (M : ℝ) ^ (1 - σ)
            + K * ((2 * M + 1 : ℕ) : ℝ) ^ (1 - σ)
            ≤ 8 * K * ((2 * M + 1 : ℕ) : ℝ) ^ (1 - σ) := by
          push_cast
          have hTp : (0 : ℝ) < (2 * (M : ℝ) + 1) ^ (1 - σ) :=
            Real.rpow_pos_of_pos (by positivity) _
          have hfr : ((M : ℝ) / (2 * (M : ℝ) + 1)) ^ (1 - σ) ≤ 7 / 9 := by
            have hbase : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ) + 1)]
              linarith
            have hnonneg : (0 : ℝ) ≤ (M : ℝ) / (2 * (M : ℝ) + 1) := by positivity
            have hexp : (0 : ℝ) ≤ 1 - σ := by linarith
            exact (Real.rpow_le_rpow hnonneg hbase hexp).trans (rpow_half_le hσ1)
          have hMp : (M : ℝ) ^ (1 - σ)
              = ((M : ℝ) / (2 * (M : ℝ) + 1)) ^ (1 - σ) * (2 * (M : ℝ) + 1) ^ (1 - σ) := by
            rw [Real.div_rpow (by positivity) (by positivity), div_mul_cancel₀]
            exact (Real.rpow_pos_of_pos (by positivity) _).ne'
          have hkey : 9 * K * (M : ℝ) ^ (1 - σ) ≤ 7 * K * (2 * (M : ℝ) + 1) ^ (1 - σ) := by
            rw [hMp]
            have h1 : (9 : ℝ) * (((M : ℝ) / (2 * (M : ℝ) + 1)) ^ (1 - σ)) ≤ 9 * (7 / 9) := by
              linarith
            calc 9 * K * (((M : ℝ) / (2 * (M : ℝ) + 1)) ^ (1 - σ) * (2 * (M : ℝ) + 1) ^ (1 - σ))
                = (9 * (((M : ℝ) / (2 * (M : ℝ) + 1)) ^ (1 - σ))) * (K * (2 * (M : ℝ) + 1) ^ (1 - σ)) := by
                  ring
              _ ≤ (9 * (7 / 9)) * (K * (2 * (M : ℝ) + 1) ^ (1 - σ)) := by
                  apply mul_le_mul_of_nonneg_right h1
                  positivity
              _ = 7 * K * (2 * (M : ℝ) + 1) ^ (1 - σ) := by ring
          linarith
        calc |(∑ n ∈ Finset.Icc 1 M, b n) + ∑ n ∈ Finset.Ioc M (2 * M), b n + b (2 * M + 1)|
            ≤ |(∑ n ∈ Finset.Icc 1 M, b n) + ∑ n ∈ Finset.Ioc M (2 * M), b n| + |b (2 * M + 1)| :=
                abs_add_le _ _
          _ ≤ (|∑ n ∈ Finset.Icc 1 M, b n| + |∑ n ∈ Finset.Ioc M (2 * M), b n|) + |b (2 * M + 1)| := by
                have := abs_add_le (∑ n ∈ Finset.Icc 1 M, b n) (∑ n ∈ Finset.Ioc M (2 * M), b n)
                linarith
          _ ≤ 8 * K * (M : ℝ) ^ (1 - σ) + K * (M : ℝ) ^ (1 - σ)
                + K * ((2 * M + 1 : ℕ) : ℝ) ^ (1 - σ) := by linarith
          _ ≤ 8 * K * ((2 * M + 1 : ℕ) : ℝ) ^ (1 - σ) := hstep

/-- **Abel summation.** -/
lemma abel_identity {b : ℕ → ℝ} :
    ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.Icc 1 M, b n / (n : ℝ))
        = (∑ n ∈ Finset.Icc 1 M, b n) / (M : ℝ)
          + ∑ n ∈ Finset.Icc 1 (M - 1),
              (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM
    rcases M with _ | m
    · omega
    rcases m with _ | m
    · simp
    · have hprev : 1 ≤ m + 1 := by omega
      have hlt : m + 1 < m + 2 := by omega
      have hIH := ih (m + 1) hlt hprev
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      have hL : (∑ n ∈ Finset.Icc 1 (m + 2), b n / (n : ℝ))
          = (∑ n ∈ Finset.Icc 1 (m + 1), b n / (n : ℝ)) + b (m + 2) / ((m + 2 : ℕ) : ℝ) :=
        Finset.sum_Icc_succ_top (by omega) (fun n : ℕ => b n / (n : ℝ))
      have hR : (∑ n ∈ Finset.Icc 1 (m + 2), b n)
          = (∑ n ∈ Finset.Icc 1 (m + 1), b n) + b (m + 2) :=
        Finset.sum_Icc_succ_top (by omega) (fun n : ℕ => b n)
      have hS : (∑ n ∈ Finset.Icc 1 (m + 1),
            (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)))
          = (∑ n ∈ Finset.Icc 1 m,
              (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)))
            + (∑ i ∈ Finset.Icc 1 (m + 1), b i)
              * (1 / ((m + 1 : ℕ) : ℝ) - 1 / (((m + 1 : ℕ) : ℝ) + 1)) :=
        Finset.sum_Icc_succ_top (by omega)
          (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)))
      have hm1 : m + 1 - 1 = m := by omega
      rw [hL, hR, hS, hIH]
      simp only [hm1]
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      push_cast
      field_simp
      ring

/-- **The weighted bound.** -/
theorem weighted_sum_bound {b : ℕ → ℝ} {K σ : ℝ} (hK : 0 < K) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hshell : ∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Ioc M (2 * M), b n| ≤ K * (M : ℝ) ^ (1 - σ))
    (hpt : ∀ n : ℕ, 1 ≤ n → |b n| ≤ K * (n : ℝ) ^ (1 - σ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Icc 1 M, b n / (n : ℝ)| ≤ C := by
  have hsummable : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have htsum0 : (0 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-1 - σ) :=
    tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hC : (0 : ℝ) < 8 * K * (1 + ∑' n : ℕ, (n : ℝ) ^ (-1 - σ)) := by positivity
  refine ⟨8 * K * (1 + ∑' n : ℕ, (n : ℝ) ^ (-1 - σ)), hC, ?_⟩
  intro M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hA : |∑ n ∈ Finset.Icc 1 M, b n| ≤ 8 * K * (M : ℝ) ^ (1 - σ) :=
    partial_sum_bound hK hσ1 hshell hpt M hM
  have hpow : (M : ℝ) ^ (1 - σ) / (M : ℝ) = (M : ℝ) ^ (-σ) := by
    have hsplit : (M : ℝ) ^ (1 - σ) = (M : ℝ) * (M : ℝ) ^ (-σ) := by
      have h : (1 : ℝ) - σ = 1 + (-σ) := by ring
      rw [h, Real.rpow_add hMpos, Real.rpow_one]
    rw [hsplit]
    field_simp
  have hbound1 : |(∑ n ∈ Finset.Icc 1 M, b n) / (M : ℝ)| ≤ 8 * K := by
    rw [abs_div, abs_of_pos hMpos]
    calc |∑ n ∈ Finset.Icc 1 M, b n| / (M : ℝ)
        ≤ 8 * K * (M : ℝ) ^ (1 - σ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hA (le_of_lt hMpos)
      _ = 8 * K * ((M : ℝ) ^ (1 - σ) / (M : ℝ)) := by ring
      _ = 8 * K * (M : ℝ) ^ (-σ) := by rw [hpow]
      _ ≤ 8 * K * 1 := by
          have hle1 : (M : ℝ) ^ (-σ) ≤ 1 := by
            have h0 : (M : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
            rw [← h0]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
          exact mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = 8 * K := by ring
  have hterm : ∀ n ∈ Finset.Icc 1 (M - 1),
      |(∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))|
        ≤ 8 * K * (n : ℝ) ^ (-1 - σ) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hAn : |∑ i ∈ Finset.Icc 1 n, b i| ≤ 8 * K * (n : ℝ) ^ (1 - σ) :=
      partial_sum_bound hK hσ1 hshell hpt n hn1
    have hw : (0 : ℝ) ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      have heq' : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [heq']
      positivity
    have hkey : (n : ℝ) ^ (1 - σ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (n : ℝ) ^ (-1 - σ) := by
      have heq : (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [heq]
      have hle : 1 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hp : (0 : ℝ) ≤ (n : ℝ) ^ (1 - σ) := Real.rpow_nonneg (le_of_lt hnpos) _
      refine (mul_le_mul_of_nonneg_left hle hp).trans_eq ?_
      have hsq : 1 / ((n : ℝ) ^ 2) = (n : ℝ) ^ (-(2 : ℝ)) := by
        have h2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := Real.rpow_natCast _ 2
        rw [← h2, Real.rpow_neg (le_of_lt hnpos)]
        simp
      rw [hsq, ← Real.rpow_add hnpos]
      congr 1
      ring
    calc |(∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))|
        = |∑ i ∈ Finset.Icc 1 n, b i| * |1 / (n : ℝ) - 1 / ((n : ℝ) + 1)| := abs_mul _ _
      _ = |∑ i ∈ Finset.Icc 1 n, b i| * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by rw [abs_of_nonneg hw]
      _ ≤ 8 * K * (n : ℝ) ^ (1 - σ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hAn hw
      _ = 8 * K * ((n : ℝ) ^ (1 - σ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) := by ring
      _ ≤ 8 * K * (n : ℝ) ^ (-1 - σ) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
  have hsum : |∑ n ∈ Finset.Icc 1 (M - 1), (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))|
      ≤ 8 * K * ∑' n : ℕ, (n : ℝ) ^ (-1 - σ) := by
    have h1 : |∑ n ∈ Finset.Icc 1 (M - 1), (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))|
        ≤ ∑ n ∈ Finset.Icc 1 (M - 1), 8 * K * (n : ℝ) ^ (-1 - σ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    have h2 : (∑ n ∈ Finset.Icc 1 (M - 1), 8 * K * (n : ℝ) ^ (-1 - σ))
        ≤ 8 * K * ∑' n : ℕ, (n : ℝ) ^ (-1 - σ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsummable.sum_le_tsum (Finset.Icc 1 (M - 1)) fun i _ => Real.rpow_nonneg (by positivity) _)
        (by positivity)
    linarith
  rw [abel_identity M hM]
  calc |(∑ n ∈ Finset.Icc 1 M, b n) / (M : ℝ)
        + ∑ n ∈ Finset.Icc 1 (M - 1), (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))|
      ≤ |(∑ n ∈ Finset.Icc 1 M, b n) / (M : ℝ)|
        + |∑ n ∈ Finset.Icc 1 (M - 1), (∑ i ∈ Finset.Icc 1 n, b i) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))| :=
          abs_add_le _ _
    _ ≤ 8 * K + 8 * K * ∑' n : ℕ, (n : ℝ) ^ (-1 - σ) := by linarith
    _ = 8 * K * (1 + ∑' n : ℕ, (n : ℝ) ^ (-1 - σ)) := by ring


/-- **The character has norm one.** -/
lemma norm_e (t : ℝ) : ‖Hurwitz.e t‖ = 1 := by
  unfold Hurwitz.e
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- **Crude bound** on the Hurwitz sum: at most one contribution per quadruple in the box. -/
lemma norm_hurwitzSum_le (N : ℕ) (α : ℝ) :
    ‖Hurwitz.hurwitzSum N α‖ ≤ (2 * (N : ℝ) + 1) ^ 4 := by
  have hcard : ((Finset.Icc 1 (2 * N)).card : ℝ) = 2 * (N : ℝ) := by
    rw [Nat.card_Icc]
    push_cast [Nat.add_sub_cancel]
    ring
  have hbound : ‖Hurwitz.hurwitzSum N α‖
      ≤ ∑ m1 ∈ Finset.Icc 1 (2 * N), ∑ m2 ∈ Finset.Icc 1 (2 * N),
          ∑ n1 ∈ Finset.Icc 1 (2 * N), ∑ n2 ∈ Finset.Icc 1 (2 * N), (1 : ℝ) := by
    unfold Hurwitz.hurwitzSum
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun m1 _ => ?_
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun m2 _ => ?_
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun n1 _ => ?_
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun n2 _ => ?_
    by_cases h : m1 * m2 = n1 * n2 ∧ N ≤ m1 * m2 ∧ m1 * m2 < 2 * N ∧ m1 + m2 ≠ n1 + n2
    · simp only [if_pos h, norm_e]
      norm_num
    · simp [if_neg h]
  refine hbound.trans ?_
  have heval : (∑ m1 ∈ Finset.Icc 1 (2 * N), ∑ m2 ∈ Finset.Icc 1 (2 * N),
      ∑ n1 ∈ Finset.Icc 1 (2 * N), ∑ n2 ∈ Finset.Icc 1 (2 * N), (1 : ℝ))
      = ((Finset.Icc 1 (2 * N)).card : ℝ) ^ 4 := by
    simp
    ring
  rw [heval, hcard]
  have h0 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  have h1 : 2 * (N : ℝ) ≤ 2 * (N : ℝ) + 1 := by linarith
  exact pow_le_pow_left₀ h0 h1 4

/-- **Proposition 1 in uniform form**: with `σ = 1/(4μ)`, the Hurwitz sum is `≪ N^(1-σ)`
for *every* `N ≥ 1` (Proposition 1 gives the tail, the crude bound covers `N < N₀`). -/
theorem hurwitzSum_power_bound (α : ℝ) {mu : ℝ} (hmu : 2 ≤ mu) (hirr : Hurwitz.IrrExp α mu)
    (hprop : Hurwitz.prop1_statement) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M →
      ‖Hurwitz.hurwitzSum M α‖ ≤ K * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
  have hmu0 : (0 : ℝ) < mu := by linarith
  have hσpos : (0 : ℝ) < 1 / (4 * mu) := by positivity
  obtain ⟨C, hC, N₀, hN⟩ := hprop α mu hmu hirr (1 / (4 * mu)) hσpos
  have hC₀ : (0 : ℝ) ≤ (2 * (N₀ : ℝ) + 1) ^ 4 := by positivity
  have hKpos : (0 : ℝ) < max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1 := by
    have h := le_max_left C ((2 * (N₀ : ℝ) + 1) ^ 4)
    linarith
  refine ⟨max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1, hKpos, ?_⟩
  intro M hM
  have hexp0 : (0 : ℝ) ≤ 1 - 1 / (4 * mu) := by
    have : 1 / (4 * mu) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (M : ℝ)) (y := (0 : ℝ))
      (z := 1 - 1 / (4 * mu)) (by exact_mod_cast hM) hexp0
    rwa [Real.rpow_zero] at h
  have hbig : C ≤ max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1 := by
    have := le_max_left C ((2 * (N₀ : ℝ) + 1) ^ 4)
    linarith
  rcases lt_or_ge M N₀ with h | h
  · have h1 : ‖Hurwitz.hurwitzSum M α‖ ≤ (2 * (M : ℝ) + 1) ^ 4 := norm_hurwitzSum_le M α
    have h2 : (2 * (M : ℝ) + 1) ^ 4 ≤ (2 * (N₀ : ℝ) + 1) ^ 4 := by
      have hMN : (M : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt h
      have hpos : (0 : ℝ) ≤ 2 * (M : ℝ) + 1 := by positivity
      have : 2 * (M : ℝ) + 1 ≤ 2 * (N₀ : ℝ) + 1 := by linarith
      exact pow_le_pow_left₀ hpos this 4
    have h3 : (2 * (N₀ : ℝ) + 1) ^ 4 ≤ (max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1)
        * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
      have hle : (2 * (N₀ : ℝ) + 1) ^ 4 ≤ max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1 := by
        have := le_max_right C ((2 * (N₀ : ℝ) + 1) ^ 4)
        linarith
      calc (2 * (N₀ : ℝ) + 1) ^ 4 ≤ max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1 := hle
        _ = (max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1) * 1 := by ring
        _ ≤ (max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1) * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
            apply mul_le_mul_of_nonneg_left hM1 (by linarith)
    linarith
  · have h1 := hN M h
    have hexp : 1 - 1 / (2 * mu) + 1 / (4 * mu) = 1 - 1 / (4 * mu) := by
      field_simp
      ring
    rw [hexp] at h1
    calc ‖Hurwitz.hurwitzSum M α‖ ≤ C * (M : ℝ) ^ (1 - 1 / (4 * mu)) := h1
      _ ≤ (max C ((2 * (N₀ : ℝ) + 1) ^ 4) + 1) * (M : ℝ) ^ (1 - 1 / (4 * mu)) :=
          mul_le_mul_of_nonneg_right hbig (by positivity)
/-- **The off-diagonal part of Lemma 8 is `O(1)`.**

Let `b n = ‖cCoef α n‖^2 - 2 * (n.divisors.card) + (if n is a square then 1 else 0)` be the
off-diagonal part of `‖c(n)‖^2` (this identity is the content of the split).  If its dyadic
shell sums are the real parts of the Hurwitz sums of Proposition 1, and if `b` satisfies a
pointwise bound of the same strength, then `∑_{n ≤ M} b n / n` is bounded uniformly in `M`.

This is the estimate `|rest| = O(1)` in the proof of Lemma 8.  Note that the naive step
"`1/n ≤ 1/M` on the shell `(M,2M]`, so `|∑ b n / n| ≤ |∑ b n| / M`" is **false** for signed
`b`; the proof below controls the prefix sums `∑_{n ≤ T} b n` by a halving recursion and then
applies Abel summation. -/
theorem offDiagonal_weighted_bound (α : ℝ) {mu : ℝ} (hmu : 2 ≤ mu)
    (hirr : Hurwitz.IrrExp α mu) (hprop : Hurwitz.prop1_statement)
    (b : ℕ → ℝ) {Kb : ℝ}
    (hshell : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Ioc M (2 * M), b n = (Hurwitz.hurwitzSum M α).re)
    (hpt : ∀ n : ℕ, 1 ≤ n → |b n| ≤ Kb * (n : ℝ) ^ (1 - 1 / (4 * mu))) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      |∑ n ∈ Finset.Icc 1 M, b n / (n : ℝ)| ≤ C := by
  obtain ⟨K₁, hK₁, hK₁b⟩ := hurwitzSum_power_bound α hmu hirr hprop
  have hσ0 : (0 : ℝ) < 1 / (4 * mu) := by
    have : (0 : ℝ) < mu := by linarith
    positivity
  have hσ1 : 1 / (4 * mu) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * mu)]
    linarith
  have hK : (0 : ℝ) < max K₁ Kb := lt_max_of_lt_left hK₁
  refine weighted_sum_bound hK hσ0 hσ1 ?_ ?_
  · intro M hM
    rw [hshell M hM]
    calc |(Hurwitz.hurwitzSum M α).re| ≤ ‖Hurwitz.hurwitzSum M α‖ := Complex.abs_re_le_norm _
      _ ≤ K₁ * (M : ℝ) ^ (1 - 1 / (4 * mu)) := hK₁b M hM
      _ ≤ max K₁ Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro n hn
    calc |b n| ≤ Kb * (n : ℝ) ^ (1 - 1 / (4 * mu)) := hpt n hn
      _ ≤ max K₁ Kb * (n : ℝ) ^ (1 - 1 / (4 * mu)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


/-- The same bound in the shape used by the assembly of Lemma 8: the range is `n ≤ ⌊U⌋₊`. -/
theorem offDiagonal_weighted_bound_real (α : ℝ) {mu : ℝ} (hmu : 2 ≤ mu)
    (hirr : Hurwitz.IrrExp α mu) (hprop : Hurwitz.prop1_statement)
    (b : ℕ → ℝ) {Kb : ℝ}
    (hshell : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Ioc M (2 * M), b n = (Hurwitz.hurwitzSum M α).re)
    (hpt : ∀ n : ℕ, 1 ≤ n → |b n| ≤ Kb * (n : ℝ) ^ (1 - 1 / (4 * mu))) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |∑ n ∈ Finset.Icc 1 ⌊U⌋₊, b n / (n : ℝ)| ≤ C := by
  obtain ⟨C, hC, hM⟩ := offDiagonal_weighted_bound α hmu hirr hprop b hshell hpt
  refine ⟨C, hC, fun U hU => ?_⟩
  exact hM ⌊U⌋₊ (by have h := Nat.floor_pos.mpr hU; omega)


/-- `1/(4μ) ≤ 1/2` for `μ ≥ 2`. -/
lemma offDiagonal_sigma_le {mu : ℝ} (hmu : 2 ≤ mu) : 1 / (4 * mu) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * mu)]
  linarith

/-- **The off-diagonal part of `‖c(n)‖²`**: `‖c(n)‖² - 2 τ(n) + [n is a perfect square]`.

`‖c(n)‖²` is the sum of `e(-α(j₁+j₂-j₃-j₄))` over quadruples `j₁j₂ = j₃j₄ = n`.  The two
diagonal families `(j₃,j₄) = (j₁,j₂)` and `(j₃,j₄) = (j₂,j₁)` contribute `1` each, i.e.
`2 τ(n)` in total, with the overlap `j₁ = j₂` (i.e. `n` a square) counted twice; subtracting
it leaves `b(n)`, the "off-diagonal" part whose sums over dyadic shells are the Hurwitz sums
of Proposition 1. -/
noncomputable def offDiag (α : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ‖cCoef α n‖ ^ 2 -
    (2 * (n.divisors.card : ℝ) - (if n.sqrt * n.sqrt = n then (1 : ℝ) else 0))

/-- `‖c(n)‖ ≤ τ(n)`: `c(n)` is a sum of `τ(n)` terms of modulus one. -/
lemma norm_cCoef_le_divisors_card (α : ℝ) (n : ℕ) :
    ‖cCoef α n‖ ≤ (n.divisors.card : ℝ) := by
  unfold cCoef
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ d ∈ n.divisors, ‖Hurwitz.e (-(α * ((d : ℝ) + ((n / d : ℕ) : ℝ))))‖ = 1 :=
    fun d _ => norm_e _
  rw [Finset.sum_congr rfl hterm]
  simp

/-- The pointwise bound on the off-diagonal part needed by `offDiagonal_weighted_bound`. -/
theorem offDiag_pointwise_bound (α : ℝ) {mu : ℝ} (hmu : 2 ≤ mu) :
    ∃ Kb : ℝ, 0 < Kb ∧ ∀ n : ℕ, 1 ≤ n →
      |offDiag α n| ≤ Kb * (n : ℝ) ^ (1 - 1 / (4 * mu)) := by
  classical
  obtain ⟨C₀, hC₀, hC₀b⟩ := _root_.Hurwitz.Hurwitz.Prop1Tau.card_divisors_le_rpow ((1 : ℝ) / 8) (by norm_num)
  refine ⟨(C₀ + 1) ^ 2, by positivity, ?_⟩
  intro n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd : (n.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ ((1 : ℝ) / 8) := hC₀b n (by omega)
  have hexp8 : (0 : ℝ) ≤ (1 : ℝ) / 8 := by norm_num
  have hnp : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (n : ℝ)) (y := (0 : ℝ)) (z := (1 : ℝ) / 8)
      (by exact_mod_cast hn) hexp8
    rwa [Real.rpow_zero] at h
  have hnorm : ‖cCoef α n‖ ≤ (n.divisors.card : ℝ) := norm_cCoef_le_divisors_card α n
  have hsq : ‖cCoef α n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ‖cCoef α n‖ := norm_nonneg _
    nlinarith
  have hd0 : (0 : ℝ) ≤ (n.divisors.card : ℝ) := by positivity
  have hb : |offDiag α n| ≤ ((n.divisors.card : ℝ) + 1) ^ 2 := by
    have hi0 : (0 : ℝ) ≤ (if n.sqrt * n.sqrt = n then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hi1 : (if n.sqrt * n.sqrt = n then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hc0 : (0 : ℝ) ≤ ‖cCoef α n‖ ^ 2 := by positivity
    have hX : offDiag α n
        = ‖cCoef α n‖ ^ 2 - (2 * (n.divisors.card : ℝ)
            - (if n.sqrt * n.sqrt = n then (1 : ℝ) else 0)) := rfl
    rw [hX, abs_le]
    constructor <;> nlinarith [hsq, hc0, hi0, hi1]
  refine hb.trans ?_
  have hstep1 : ((n.divisors.card : ℝ) + 1) ^ 2 ≤ (C₀ + 1) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (n.divisors.card : ℝ) + 1 ≤ (C₀ + 1) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
      nlinarith [hd, hnp, hC₀]
    have h0 : (0 : ℝ) ≤ (n.divisors.card : ℝ) + 1 := by positivity
    have h4 : ((n.divisors.card : ℝ) + 1) ^ 2 ≤ ((C₀ + 1) * (n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    calc ((n.divisors.card : ℝ) + 1) ^ 2 ≤ ((C₀ + 1) * (n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := h4
      _ = (C₀ + 1) ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      _ = (C₀ + 1) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have h5 : ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
            norm_num
          rw [h5]
  have hexp_le : (1 : ℝ) / 4 ≤ 1 - 1 / (4 * mu) := by
    have h1 : 1 / (4 * mu) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 4 * mu) (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ (1 - 1 / (4 * mu)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp_le
  calc ((n.divisors.card : ℝ) + 1) ^ 2 ≤ (C₀ + 1) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := hstep1
    _ ≤ (C₀ + 1) ^ 2 * (n : ℝ) ^ (1 - 1 / (4 * mu)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- **"The rest is `O(1)`" for Lemma 8, with everything except the split identity supplied.**

`offDiag` is the off-diagonal part of `‖c(n)‖²`; if its dyadic shell sums are the real parts of
the Hurwitz sums (this is the combinatorial split, the identity `∑_{n∈(M,2M]} b_n =
Re (hurwitzSum M α)`, valid because `j₁j₂ = j₃j₄` together with `j₁+j₂ = j₃+j₄` forces
`{j₃,j₄} = {j₁,j₂}`, and the box constraint is automatic), then `∑_{n ≤ U} b_n/n = O(1)`. -/
theorem offDiagonal_bound_of_shell_identity (α : ℝ) {mu : ℝ} (hmu : 2 ≤ mu)
    (hirr : Hurwitz.IrrExp α mu) (hprop : Hurwitz.prop1_statement)
    (hshell : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Ioc M (2 * M), offDiag α n = (Hurwitz.hurwitzSum M α).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |∑ n ∈ Finset.Icc 1 ⌊U⌋₊, offDiag α n / (n : ℝ)| ≤ C := by
  obtain ⟨Kb, hKb, hpt⟩ := offDiag_pointwise_bound α hmu
  exact offDiagonal_weighted_bound_real α hmu hirr hprop (offDiag α) hshell hpt

/-- **Decomposition of the Lemma 8 sum** into the diagonal main term `2 ∑ τ(n)/n` (with the
square overlap removed) and the off-diagonal rest `∑ b(n)/n`.  The rest is `O(1)` by
`offDiagonal_bound_of_shell_identity`; the main term is `(log U)² + O(log U)`
(the divisor-sum asymptotic plus `∑_{a² ≤ U} 1/a² = O(1)`). -/
theorem lem8Sum_eq_main_add_rest (α : ℝ) (U : ℝ) :
    lem8Sum α U
      = (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (2 * (n.divisors.card : ℝ)
            - (if n.sqrt * n.sqrt = n then (1 : ℝ) else 0)) / (n : ℝ))
        + ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, offDiag α n / (n : ℝ) := by
  classical
  unfold lem8Sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := by
    simp only [Finset.mem_Icc] at hn
    omega
  have hnpos : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact ne_of_gt this
  have hexp : offDiag α n = ‖cCoef α n‖ ^ 2 - (2 * (n.divisors.card : ℝ)
      - (if n.sqrt * n.sqrt = n then (1 : ℝ) else 0)) := rfl
  rw [hexp]
  field_simp
  ring

/-- The two spellings of "`n` is a perfect square" agree (so a split identity stated with
`∃ m, m * m = n` can be converted to the `Nat.sqrt` form used by `offDiag`). -/
lemma sqrt_mul_self_eq_iff (n : ℕ) : n.sqrt * n.sqrt = n ↔ ∃ m : ℕ, m * m = n := by
  constructor
  · intro h
    exact ⟨n.sqrt, h⟩
  · rintro ⟨m, rfl⟩
    rw [Nat.sqrt_eq]

/-- **The shell hypothesis in the shape delivered by `Split8.abs_shell_sum_le`**: shells
`Icc M (2*M-1)` = `[M, 2M)` instead of `(M, 2M]`.  (The two shell families differ by the two
end points `M` and `2M`, which the pointwise bound absorbs; the constant becomes `8 * Kb`.) -/
theorem offDiagonal_weighted_bound_Icc (α : ℝ) {mu : ℝ} (hmu : 2 ≤ mu)
    (hirr : Hurwitz.IrrExp α mu) (hprop : Hurwitz.prop1_statement)
    (b : ℕ → ℝ) {Kb : ℝ} (hKb : 0 < Kb)
    (hshell : ∀ M : ℕ, 1 ≤ M →
      |∑ n ∈ Finset.Icc M (2 * M - 1), b n| ≤ Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)))
    (hpt : ∀ n : ℕ, 1 ≤ n → |b n| ≤ Kb * (n : ℝ) ^ (1 - 1 / (4 * mu))) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      |∑ n ∈ Finset.Icc 1 ⌊U⌋₊, b n / (n : ℝ)| ≤ C := by
  have hσ0 : (0 : ℝ) < 1 / (4 * mu) := by
    have : (0 : ℝ) < mu := by linarith
    positivity
  have hσ1 : 1 / (4 * mu) ≤ 1 / 2 := offDiagonal_sigma_le hmu
  have hIoc : ∀ M : ℕ, 1 ≤ M →
      |∑ n ∈ Finset.Ioc M (2 * M), b n| ≤ 8 * Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
    intro M hM
    have hMpos : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have hp : (0 : ℝ) ≤ (M : ℝ) ^ (1 - 1 / (4 * mu)) := Real.rpow_nonneg hMpos _
    have hA : (∑ n ∈ Finset.Ioc M (2 * M), b n)
        = (∑ n ∈ Finset.Ioc M (2 * M - 1), b n) + b (2 * M) := by
      have h := Finset.sum_Ioc_succ_top (a := M) (b := 2 * M - 1) (by omega) b
      rwa [Nat.sub_add_cancel (show 1 ≤ 2 * M by omega)] at h
    have hB : (∑ n ∈ Finset.Icc M (2 * M - 1), b n)
        = b M + ∑ n ∈ Finset.Ioc M (2 * M - 1), b n := by
      conv_lhs => rw [Finset.Icc_eq_cons_Ioc (show M ≤ 2 * M - 1 by omega)]
      rw [Finset.sum_cons]
    have hbM : |b M| ≤ Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)) := hpt M hM
    have hb2M : |b (2 * M)| ≤ Kb * ((2 * M : ℕ) : ℝ) ^ (1 - 1 / (4 * mu)) := hpt (2 * M) (by omega)
    have hpow2 : ((2 * M : ℕ) : ℝ) ^ (1 - 1 / (4 * mu))
        = (2 : ℝ) ^ (1 - 1 / (4 * mu)) * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hMpos]
    have hexp1 : 1 - 1 / (4 * mu) ≤ 1 := by linarith
    have h2p : (2 : ℝ) ^ (1 - 1 / (4 * mu)) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hexp1
      rwa [Real.rpow_one] at h
    have hshell' : |∑ n ∈ Finset.Ioc M (2 * M - 1), b n|
        ≤ 2 * Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
      have h := hshell M hM
      rw [hB] at h
      have hsub : |∑ n ∈ Finset.Ioc M (2 * M - 1), b n|
          ≤ |b M + ∑ n ∈ Finset.Ioc M (2 * M - 1), b n| + |b M| := by
        have he : (b M + ∑ n ∈ Finset.Ioc M (2 * M - 1), b n) + (-(b M))
            = ∑ n ∈ Finset.Ioc M (2 * M - 1), b n := by ring
        calc |∑ n ∈ Finset.Ioc M (2 * M - 1), b n|
            = |(b M + ∑ n ∈ Finset.Ioc M (2 * M - 1), b n) + (-(b M))| := by rw [he]
          _ ≤ |b M + ∑ n ∈ Finset.Ioc M (2 * M - 1), b n| + |-(b M)| :=
              abs_add_le _ _
          _ = |b M + ∑ n ∈ Finset.Ioc M (2 * M - 1), b n| + |b M| := by rw [abs_neg]
      linarith [hsub, h, hbM]
    rw [hA]
    have htri : |∑ n ∈ Finset.Ioc M (2 * M - 1), b n + b (2 * M)|
        ≤ |∑ n ∈ Finset.Ioc M (2 * M - 1), b n| + |b (2 * M)| := abs_add_le _ _
    have hb2M' : |b (2 * M)| ≤ 2 * Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
      rw [hpow2] at hb2M
      have h2' : (2 : ℝ) ^ (1 - 1 / (4 * mu)) * (M : ℝ) ^ (1 - 1 / (4 * mu))
          ≤ 2 * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by
        nlinarith [mul_le_mul_of_nonneg_right h2p hp]
      have h3 : Kb * ((2 : ℝ) ^ (1 - 1 / (4 * mu)) * (M : ℝ) ^ (1 - 1 / (4 * mu)))
          ≤ Kb * (2 * (M : ℝ) ^ (1 - 1 / (4 * mu))) :=
        mul_le_mul_of_nonneg_left h2' (le_of_lt hKb)
      have h4 : Kb * (2 * (M : ℝ) ^ (1 - 1 / (4 * mu)))
          = 2 * Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by ring
      linarith [hb2M, h3, h4]
    have hKM : (0 : ℝ) ≤ Kb * (M : ℝ) ^ (1 - 1 / (4 * mu)) := by positivity
    nlinarith [htri, hshell', hb2M', hKM]
  have hpt' : ∀ n : ℕ, 1 ≤ n → |b n| ≤ 8 * Kb * (n : ℝ) ^ (1 - 1 / (4 * mu)) := by
    intro n hn
    have h := hpt n hn
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (4 * mu)) := Real.rpow_nonneg (by positivity) _
    nlinarith [h, h0, hKb]
  obtain ⟨C, hC, hM⟩ := weighted_sum_bound (b := b) (K := 8 * Kb) (σ := 1 / (4 * mu))
    (by positivity) hσ0 hσ1 hIoc hpt'
  refine ⟨C, hC, fun U hU => ?_⟩
  exact hM ⌊U⌋₊ (by have h := Nat.floor_pos.mpr hU; omega)

end Bridge
end Dirichlet4

/-! ## Lemma 8 -/

namespace Dirichlet4

open scoped BigOperators

/-- **Lemma 8**, in `(1 + o(1))` form: for every `ε > 0` and all large `U`,
`|∑_{n ≤ U} |c(n)|²/n - (log U)²| ≤ ε (log U)²`.

(The paper states it only for `α` with finite irrationality exponent; the proof uses
Proposition 1, hence `IrrExp α μ` for some `μ ≥ 2`.) -/
theorem lemma8 {C_V : ℝ} (hV : _root_.Hurwitz.Hurwitz.Prop1.VaughanLemma C_V)
    (α : ℝ) (hαirr : Irrational α) {mu : ℝ} (hmu : 2 ≤ mu)
    (hirr : Hurwitz.IrrExp α mu) :
    ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      |lem8Sum α U - (Real.log U) ^ 2| ≤ ε * (Real.log U) ^ 2 := by
  have hprop : Hurwitz.prop1_statement := Hurwitz.prop1_of_vaughan hV
  obtain ⟨K, hK, hKbound⟩ := Bridge.hurwitzSum_power_bound α hmu hirr hprop
  obtain ⟨Kb, hKb, hKbpt⟩ := Bridge.offDiag_pointwise_bound (α := α) hmu
  -- the two `offDiag`s agree at `n ≥ 1`
  have hbridge : ∀ n : ℕ, 1 ≤ n → Bridge.offDiag α n = (Split8.offDiag α n).re := by
    intro n hn
    simp only [Bridge.offDiag, Split8.offDiag_re_eq α n hn]
    rfl
  -- a single constant controls both the shell sums and the pointwise size
  obtain ⟨K', hK', hshell, hpt⟩ : ∃ K' : ℝ, 0 < K' ∧
      (∀ M : ℕ, 1 ≤ M → |∑ n ∈ Finset.Icc M (2 * M - 1), Bridge.offDiag α n|
        ≤ K' * (M : ℝ) ^ (1 - 1 / (4 * mu))) ∧
      (∀ n : ℕ, 1 ≤ n → |Bridge.offDiag α n| ≤ K' * (n : ℝ) ^ (1 - 1 / (4 * mu))) := by
    refine ⟨max K Kb, lt_of_lt_of_le hK (le_max_left K Kb), ?_, ?_⟩
    · intro M hM
      have hsum : (∑ n ∈ Finset.Icc M (2 * M - 1), Bridge.offDiag α n)
          = ∑ n ∈ Finset.Icc M (2 * M - 1), (Split8.offDiag α n).re := by
        exact Finset.sum_congr rfl fun n hn => hbridge n (le_trans hM (Finset.mem_Icc.mp hn).1)
      rw [hsum]
      refine le_trans (Split8.abs_shell_sum_le M hM α) ?_
      have hEq : ‖Split8.hurwitzSum' M α‖ = ‖Hurwitz.hurwitzSum M α‖ := rfl
      rw [hEq]
      exact le_trans (hKbound M hM)
        (mul_le_mul_of_nonneg_right (le_max_left K Kb) (Real.rpow_nonneg (by positivity) _))
    · intro n hn
      exact le_trans (hKbpt n hn)
        (mul_le_mul_of_nonneg_right (le_max_right K Kb) (Real.rpow_nonneg (by positivity) _))
  obtain ⟨C, hC, hCU⟩ := Bridge.offDiagonal_weighted_bound_Icc α hmu hirr hprop
    (Bridge.offDiag α) hK' hshell hpt
  -- the weighted off-diagonal bound is `o((log U)^2)`
  have hoff : ∀ ε : ℝ, 0 < ε → ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      |∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (Split8.offDiag α n).re / (n : ℝ)|
        ≤ ε * (Real.log U) ^ 2 := by
    intro ε hε
    refine ⟨max 2 (Real.exp (Real.sqrt (C / ε))), ?_, ?_⟩
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · intro U hU
      have hU2 : 2 ≤ U := le_trans (le_max_left _ _) hU
      have hexpU : Real.exp (Real.sqrt (C / ε)) ≤ U := le_trans (le_max_right _ _) hU
      have hlog : Real.sqrt (C / ε) ≤ Real.log U := by
        have h := Real.log_le_log (Real.exp_pos _) hexpU
        rwa [Real.log_exp] at h
      have hlog2 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
      have hsq : C / ε ≤ (Real.log U) ^ 2 := by
        have hs : Real.sqrt (C / ε) ^ 2 = C / ε := Real.sq_sqrt (le_of_lt (div_pos hC hε))
        have hmono : Real.sqrt (C / ε) ^ 2 ≤ (Real.log U) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hlog 2
        linarith
      have hCε : C ≤ ε * (Real.log U) ^ 2 := by
        have h := (div_le_iff₀ hε).mp hsq
        linarith
      have hCU' : |∑ n ∈ Finset.Icc 1 ⌊U⌋₊, Bridge.offDiag α n / (n : ℝ)| ≤ C :=
        hCU U (by linarith)
      have hconv : (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (Split8.offDiag α n).re / (n : ℝ))
          = ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, Bridge.offDiag α n / (n : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        rw [hbridge n (Finset.mem_Icc.mp hn).1]
      rw [hconv]
      linarith
  simpa only [lem8Sum] using Split8.lemma8_from_offDiag α hoff

end Dirichlet4
