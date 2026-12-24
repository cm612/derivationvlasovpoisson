module
public import RepulsiveChaos.Blocks.CrossingScale
public import RepulsiveChaos.Blocks.Defs

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open Set Classical

/-- Mixed bracket of `mixed_impulse_bound` (moved from the blueprint plan). -/
noncomputable def mixBracket (δ : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  scatterS δ N ^ 2 / (bumpW δ N * blockH N) + (1 + k * localLambda δ N) * scatterS δ N ^ 2 / groupRadius N +
    localLambda δ N + k * localLambda δ N * scatterS δ N / blockH N

/-- Size of the signed work of a bump or of the score on a capped block (moved from the blueprint plan). -/
noncomputable def sigBound (δ : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  (N:ℝ) ^ (δ / 4) * (k ^ (3/2:ℝ) * bumpW δ N * scatterS δ N + k ^ 2 * scatterS δ N ^ 2)

/-- Absorption: `A N^e ≤ ε N^f` eventually when `e < f`. -/
lemma gb_absorb {A e f ε : ℝ} (he : e < f) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → A * (N:ℝ)^e ≤ ε * (N:ℝ)^f := by
  obtain ⟨N₀, hN₀⟩ := poly_log_small 0 (f - e) (A/ε) (by linarith) (div_nonneg hA hε.le)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have h1 := hN₀ N hN hN2
  rw [pow_zero, mul_one] at h1
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : (N:ℝ)^(-(f-e)) * (N:ℝ)^f = (N:ℝ)^e := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hN0 : 0 ≤ (N:ℝ)^f := Real.rpow_nonneg hx.le _
  have hεne : ε ≠ 0 := hε.ne'
  have h2 : A * (N:ℝ)^(-(f-e)) ≤ ε := by
    calc A * (N:ℝ)^(-(f-e)) = ε * (A/ε * (N:ℝ)^(-(f-e))) := by field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
      _ = ε := mul_one ε
  calc A * (N:ℝ)^e = (A * (N:ℝ)^(-(f-e))) * (N:ℝ)^f := by rw [← hm]; ring
    _ ≤ ε * (N:ℝ)^f := mul_le_mul_of_nonneg_right h2 hN0

/-- `(y^c)^2 = y^(2c)`. -/
lemma gb_sq_rpow {y : ℝ} (c : ℝ) (hy : 0 ≤ y) : (y^c)^2 = y^(2*c) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  congr 1; push_cast; ring

/-- `scatterS = N^{-1/6 - δ/2}`. -/
lemma gb_scatter_eq (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    scatterS δ N = (N:ℝ)^(-1/6 - δ/2) := by
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs2 := scatterS_sq_eq δ N hN
  have hs0 : 0 ≤ scatterS δ N := Real.sqrt_nonneg _
  calc scatterS δ N = Real.sqrt (scatterS δ N ^ 2) := (Real.sqrt_sq hs0).symm
    _ = Real.sqrt ((N:ℝ)^(-1/3 - δ)) := by rw [hs2]
    _ = ((N:ℝ)^(-1/3 - δ))^(1/2:ℝ) := Real.sqrt_eq_rpow _
    _ = (N:ℝ)^((-1/3 - δ) * (1/2)) := by rw [← Real.rpow_mul hx.le]
    _ = (N:ℝ)^(-1/6 - δ/2) := by congr 1; ring

/-- (GB3-5) Exponents of the signed works: there are `γ > 0`, `N₀` with `C * sigBound δ N k ≤ p H N^{-γ}` for `N ≥ N₀`, `Cstar p ≤ k ≤ Cstar p + 1`. -/
theorem exponent_signed (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cstar C : ℝ) (hCs : 0 < Cstar) (hC : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      C*sigBound δ N k ≤ likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  refine ⟨δ/4, by linarith, ?_⟩
  obtain ⟨N₀, hN₀⟩ := gb_absorb (A := C*(Cstar+1)^(3/2:ℝ) + C*(Cstar+1)^2)
    (e := -(7/16 + 1/100)*δ) (f := -(3/8)*δ) (ε := 1) (by linarith)
    (add_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)) (mul_nonneg hC.le (sq_nonneg _)))
    one_pos
  refine ⟨max N₀ 2, fun N hN k hkl hku => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNa : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have habs := hN₀ N hNa hN2
  have hP : likelihoodScale δ N = (N:ℝ)^(1/6 - δ/8) := rfl
  have hp1 : 1 ≤ (N:ℝ)^(1/6 - δ/8) := Real.one_le_rpow hx1 (by linarith)
  have hk0 : 0 ≤ k := by
    have : 0 ≤ Cstar * likelihoodScale δ N := mul_nonneg hCs.le (by rw [hP]; linarith)
    linarith
  have hku' : k ≤ (Cstar+1) * (N:ℝ)^(1/6 - δ/8) := by
    rw [hP] at hku
    rw [add_mul, one_mul]
    have : Cstar * (N:ℝ)^(1/6 - δ/8) + 1 ≤ Cstar * (N:ℝ)^(1/6 - δ/8) + (N:ℝ)^(1/6 - δ/8) := by linarith
    linarith
  -- power identities
  have hH : blockH N = (N:ℝ)^(-1/6 : ℝ) := blockH_eq N hN1
  have hW : bumpW δ N = (N:ℝ)^(-1/12 - δ/100) := rfl
  have hs : scatterS δ N = (N:ℝ)^(-1/6 - δ/2) := gb_scatter_eq δ N hN1
  have hs2 : scatterS δ N ^ 2 = (N:ℝ)^(2*(-1/6 - δ/2)) := by
    rw [hs]; exact gb_sq_rpow _ hx.le
  have hW0 : 0 ≤ (N:ℝ)^(-1/12 - δ/100) := Real.rpow_nonneg hx.le _
  have hs0 : 0 ≤ (N:ℝ)^(-1/6 - δ/2) := Real.rpow_nonneg hx.le _
  have hs20 : 0 ≤ (N:ℝ)^(2*(-1/6 - δ/2)) := Real.rpow_nonneg hx.le _
  have hx0 : 0 ≤ (N:ℝ)^(δ/4) := Real.rpow_nonneg hx.le _
  -- k^(3/2) and k^2 bounds in power form
  have h32 : k^(3/2:ℝ) ≤ (Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2)) := by
    calc k^(3/2:ℝ) ≤ ((Cstar+1) * (N:ℝ)^(1/6 - δ/8))^(3/2:ℝ) :=
          Real.rpow_le_rpow hk0 hku' (by norm_num)
      _ = (Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2)) := by
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
  have h2 : k^2 ≤ (Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8)) := by
    calc k^2 ≤ ((Cstar+1) * (N:ℝ)^(1/6 - δ/8))^2 :=
          pow_le_pow_left₀ hk0 hku' 2
      _ = (Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8)) := by
          rw [mul_pow, gb_sq_rpow _ hx.le]
  -- exponent identities
  have E1 : (N:ℝ)^(δ/4) * (N:ℝ)^((1/6 - δ/8)*(3/2)) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2)
      = (N:ℝ)^(-(7/16 + 1/100)*δ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have E2 : (N:ℝ)^(δ/4) * (N:ℝ)^(2*(1/6 - δ/8)) * (N:ℝ)^(2*(-1/6 - δ/2))
      = (N:ℝ)^(-δ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have E3 : (N:ℝ)^(1/6 - δ/8) * (N:ℝ)^(-1/6 : ℝ) * (N:ℝ)^(-(δ/4))
      = (N:ℝ)^(-(3/8)*δ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hEe : (N:ℝ)^(-δ) ≤ (N:ℝ)^(-(7/16 + 1/100)*δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  -- assemble
  have hsig : C * sigBound δ N k ≤ C * ((N:ℝ)^(δ/4) *
      ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2)) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2)
        + (Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8)) * (N:ℝ)^(2*(-1/6 - δ/2)))) := by
    unfold sigBound
    rw [hs2, hW, hs]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply mul_le_mul_of_nonneg_left _ hx0
    have s1 : k^(3/2:ℝ) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2)
        ≤ (Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2)) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hW0) hs0
    have s2 : k^2 * (N:ℝ)^(2*(-1/6 - δ/2))
        ≤ (Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8)) * (N:ℝ)^(2*(-1/6 - δ/2)) :=
      mul_le_mul_of_nonneg_right h2 hs20
    linarith
  have hfin : C * ((N:ℝ)^(δ/4) *
      ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2)) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2)
        + (Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8)) * (N:ℝ)^(2*(-1/6 - δ/2))))
      = (C*(Cstar+1)^(3/2:ℝ)) * ((N:ℝ)^(δ/4) * (N:ℝ)^((1/6 - δ/8)*(3/2)) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2))
        + (C*(Cstar+1)^2) * ((N:ℝ)^(δ/4) * (N:ℝ)^(2*(1/6 - δ/8)) * (N:ℝ)^(2*(-1/6 - δ/2))) := by ring
  have hRHS : likelihoodScale δ N * blockH N * (N:ℝ)^(-(δ/4))
      = (N:ℝ)^(-(3/8)*δ) := by
    rw [hP, hH, E3]
  rw [hRHS]
  have hC1 : 0 ≤ C*(Cstar+1)^(3/2:ℝ) := mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  have hC2 : 0 ≤ C*(Cstar+1)^2 := mul_nonneg hC.le (sq_nonneg _)
  have hEe' := mul_le_mul_of_nonneg_left hEe hC2
  rw [E1, E2] at hfin
  rw [hfin] at hsig
  nlinarith [hsig, hEe', habs, hC1, hC2]

/-- (GB3-4) Exponents of the mixed bracket: `CM L^K · mixBracket δ N k ≤ N^{-γ}` with `γ = δ/2`. -/
theorem exponent_mixed (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cstar CM : ℝ) (hCs : 0 < Cstar) (hCM : 0 < CM) (K : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ) := by
  refine ⟨δ/2, by linarith, ?_⟩
  obtain ⟨N₁, hN₁⟩ := poly_log_small K (δ/2) (CM*(4 + (Cstar+1))) (by linarith)
    (mul_nonneg hCM.le (by linarith))
  obtain ⟨N₂, hN₂⟩ := gb_absorb (A := Cstar+1) (e := -(221/200)*δ) (f := 0) (ε := 1)
    (by linarith) (by linarith) one_pos
  refine ⟨max N₁ (max N₂ 2), fun N hN k hkl hku => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_of_le_right (le_max_right _ _)) hN
  have hNa1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNa2 : N₂ ≤ N := le_trans (le_max_of_le_right (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := by omega
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hP : likelihoodScale δ N = (N:ℝ)^(1/6 - δ/8) := rfl
  have hp1 : 1 ≤ (N:ℝ)^(1/6 - δ/8) := Real.one_le_rpow hx1 (by linarith)
  have hk0 : 0 ≤ k := by
    have : 0 ≤ Cstar * likelihoodScale δ N := mul_nonneg hCs.le (by rw [hP]; linarith)
    linarith
  have hku' : k ≤ (Cstar+1) * (N:ℝ)^(1/6 - δ/8) := by
    rw [hP] at hku
    rw [add_mul, one_mul]
    have : Cstar * (N:ℝ)^(1/6 - δ/8) + 1 ≤ Cstar * (N:ℝ)^(1/6 - δ/8) + (N:ℝ)^(1/6 - δ/8) := by linarith
    linarith
  have hH : blockH N = (N:ℝ)^(-1/6 : ℝ) := blockH_eq N hN1
  have hW : bumpW δ N = (N:ℝ)^(-1/12 - δ/100) := rfl
  have hs : scatterS δ N = (N:ℝ)^(-1/6 - δ/2) := gb_scatter_eq δ N hN1
  have hs2 : scatterS δ N ^ 2 = (N:ℝ)^(2*(-1/6 - δ/2)) := by
    rw [hs]; exact gb_sq_rpow _ hx.le
  have hL1 : 1 ≤ logScale N := logScale_ge_one N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  -- lam = N^{-1/6 - 0.98 δ}
  have hlam : localLambda δ N = (N:ℝ)^(-1/6 - 98*δ/100) := by
    unfold localLambda
    rw [hs2, hW, gb_sq_rpow _ hx.le, ← Real.rpow_sub hx]
    congr 1; ring
  -- k lam ≤ C' N^{-1.105 δ} ≤ 1
  have hklam : k * localLambda δ N ≤ (Cstar+1) * (N:ℝ)^(-(221/200)*δ) := by
    rw [hlam]
    calc k * (N:ℝ)^(-1/6 - 98*δ/100) ≤ ((Cstar+1) * (N:ℝ)^(1/6 - δ/8)) * (N:ℝ)^(-1/6 - 98*δ/100) :=
          mul_le_mul_of_nonneg_right hku' (Real.rpow_nonneg hx.le _)
      _ = (Cstar+1) * (N:ℝ)^(-(221/200)*δ) := by
          rw [mul_assoc, ← Real.rpow_add hx,
            show (1/6 - δ/8 : ℝ) + (-1/6 - 98*δ/100) = -(221/200)*δ by ring]
  have hklam1 : k * localLambda δ N ≤ 1 := by
    have h := hN₂ N hNa2 hN2
    rw [Real.rpow_zero, mul_one] at h
    exact le_trans hklam h
  -- the four terms
  have hgRpos : 0 < groupRadius N := by
    unfold groupRadius spacingD
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hx _)
  have hT1 : scatterS δ N ^ 2 / (bumpW δ N * blockH N) ≤ (N:ℝ)^(-δ) := by
    have e1 : scatterS δ N ^ 2 / (bumpW δ N * blockH N) = (N:ℝ)^(-1/12 - 99*δ/100) := by
      rw [hs2, hW, hH, ← Real.rpow_add hx, ← Real.rpow_sub hx]
      congr 1; ring
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hq : scatterS δ N ^ 2 / groupRadius N ≤ (N:ℝ)^(-δ) := by
    rw [div_le_iff₀ hgRpos]
    unfold groupRadius spacingD
    rw [hs2]
    have e2 : (N:ℝ)^(2*(-1/6 - δ/2)) = (N:ℝ)^(-δ) * (N:ℝ)^(-1/3:ℝ) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [e2]
    have hu : 0 ≤ (N:ℝ)^(-1/3:ℝ) := Real.rpow_nonneg hx.le _
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu hL1) (Real.rpow_nonneg hx.le _)
  have hT2 : (1 + k * localLambda δ N) * scatterS δ N ^ 2 / groupRadius N ≤ 2 * (N:ℝ)^(-δ) := by
    rw [mul_div_assoc]
    have hq0 : 0 ≤ scatterS δ N ^ 2 / groupRadius N := div_nonneg (sq_nonneg _) hgRpos.le
    calc (1 + k * localLambda δ N) * (scatterS δ N ^ 2 / groupRadius N)
        ≤ 2 * (scatterS δ N ^ 2 / groupRadius N) := mul_le_mul_of_nonneg_right (by linarith) hq0
      _ ≤ 2 * (N:ℝ)^(-δ) := mul_le_mul_of_nonneg_left hq (by norm_num)
  have hT3 : localLambda δ N ≤ (N:ℝ)^(-δ) := by
    rw [hlam]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsH : scatterS δ N / blockH N = (N:ℝ)^(-δ/2) := by
    rw [hs, hH, ← Real.rpow_sub hx]; congr 1; ring
  have hT4 : k * localLambda δ N * scatterS δ N / blockH N ≤ (Cstar+1) * (N:ℝ)^(-δ) := by
    rw [mul_div_assoc, hsH]
    calc k * localLambda δ N * (N:ℝ)^(-δ/2)
        ≤ ((Cstar+1) * (N:ℝ)^(-(221/200)*δ)) * (N:ℝ)^(-δ/2) :=
          mul_le_mul_of_nonneg_right hklam (Real.rpow_nonneg hx.le _)
      _ = (Cstar+1) * (N:ℝ)^(-(221/200)*δ + -δ/2) := by
          rw [mul_assoc, ← Real.rpow_add hx]
      _ ≤ (Cstar+1) * (N:ℝ)^(-δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by linarith)
  have hmb : mixBracket δ N k ≤ (4 + (Cstar+1)) * (N:ℝ)^(-δ) := by
    unfold mixBracket
    calc _ ≤ (N:ℝ)^(-δ) + 2 * (N:ℝ)^(-δ) + (N:ℝ)^(-δ) + (Cstar+1) * (N:ℝ)^(-δ) := by
          linarith [hT1, hT2, hT3, hT4]
      _ = (4 + (Cstar+1)) * (N:ℝ)^(-δ) := by ring
  -- final absorption
  have hsplit : (N:ℝ)^(-δ) = (N:ℝ)^(-(δ/2)) * (N:ℝ)^(-(δ/2)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hLK : 0 ≤ CM * logScale N ^ K := mul_nonneg hCM.le (pow_nonneg hL0 K)
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN) hN2
  have hnn : 0 ≤ (N:ℝ)^(-(δ/2)) := Real.rpow_nonneg hx.le _
  calc CM * logScale N ^ K * mixBracket δ N k
      ≤ CM * logScale N ^ K * ((4 + (Cstar+1)) * (N:ℝ)^(-δ)) :=
        mul_le_mul_of_nonneg_left hmb hLK
    _ = (CM*(4 + (Cstar+1)) * logScale N ^ K * (N:ℝ)^(-(δ/2))) * (N:ℝ)^(-(δ/2)) := by
        rw [hsplit]; ring
    _ ≤ 1 * (N:ℝ)^(-(δ/2)) := mul_le_mul_of_nonneg_right h1 hnn
    _ = (N:ℝ)^(-(δ/2)) := one_mul _

/-- (GB3-6) The entry-count arithmetic: `CBE m₀ (Y/H + |Zs|/W² + Ex/W) + m₀ ≤ p`. -/
theorem exponent_entries (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cstar CBE Cext CE : ℝ) (m₀ : ℕ) (γ₁ : ℝ) (hγ₁ : 0 < γ₁)
    (hCs : 0 < Cstar) (hCBE : 0 < CBE) (hext : 0 < Cext) (hCE : 0 < CE) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k Y Zs Ex : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      Y ≤ (N:ℝ)^(-γ₁)*k*blockH N → |Zs| ≤ CE*sigBound δ N k → Ex ≤ 2*Cext*k*blockH N →
      CBE*(m₀:ℝ)*(Y/blockH N+|Zs|/(bumpW δ N)^2+Ex/bumpW δ N)+m₀ ≤ likelihoodScale δ N := by
  have hm0 : (0:ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have hCm : 0 ≤ CBE * (m₀:ℝ) := mul_nonneg hCBE.le hm0
  obtain ⟨N1, h1⟩ := gb_absorb (A := CBE*(m₀:ℝ)*(Cstar+1)) (e := -γ₁) (f := 0) (ε := 1/5)
    (by linarith) (mul_nonneg hCm (by linarith)) (by norm_num)
  obtain ⟨N2, h2⟩ := gb_absorb (A := CBE*(m₀:ℝ)*CE*(Cstar+1)^(3/2:ℝ)) (e := 1/6 - 171/400*δ)
    (f := 1/6 - δ/8) (ε := 1/5) (by linarith)
    (mul_nonneg (mul_nonneg hCm hCE.le) (Real.rpow_nonneg (by linarith) _)) (by norm_num)
  obtain ⟨N3, h3⟩ := gb_absorb (A := CBE*(m₀:ℝ)*CE*(Cstar+1)^2) (e := 1/6 - 98/100*δ)
    (f := 1/6 - δ/8) (ε := 1/5) (by linarith)
    (mul_nonneg (mul_nonneg hCm hCE.le) (sq_nonneg _)) (by norm_num)
  obtain ⟨N4, h4⟩ := gb_absorb (A := CBE*(m₀:ℝ)*(2*Cext*(Cstar+1))) (e := -1/12 + δ/100)
    (f := 0) (ε := 1/5) (by linarith) (mul_nonneg hCm (by nlinarith)) (by norm_num)
  obtain ⟨N5, h5⟩ := gb_absorb (A := (m₀:ℝ)) (e := 0) (f := 1/6 - δ/8) (ε := 1/5)
    (by linarith) hm0 (by norm_num)
  refine ⟨max (max (max (max N1 N2) N3) N4) (max N5 2), fun N hN k Y Zs Ex hkl hku hY hZ hE => ?_⟩
  have hN1 : N1 ≤ N := by omega
  have hN2' : N2 ≤ N := by omega
  have hN3 : N3 ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hN5 : N5 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hH0 : 0 < blockH N := by rw [blockH_eq N (by omega)]; exact Real.rpow_pos_of_pos hx _
  have hW0 : 0 < bumpW δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hx _
  have hP : likelihoodScale δ N = (N:ℝ)^(1/6 - δ/8) := rfl
  have hPnn : 0 ≤ (N:ℝ)^(1/6 - δ/8) := Real.rpow_nonneg hx.le _
  have hp1 : 1 ≤ (N:ℝ)^(1/6 - δ/8) := Real.one_le_rpow hx1 (by linarith)
  have hku' : k ≤ (Cstar+1) * (N:ℝ)^(1/6 - δ/8) := by
    rw [hP] at hkl hku
    rw [add_mul, one_mul]
    have : Cstar * (N:ℝ)^(1/6 - δ/8) + 1 ≤ Cstar * (N:ℝ)^(1/6 - δ/8) + (N:ℝ)^(1/6 - δ/8) := by linarith
    linarith
  have hk0 : 0 ≤ k := by
    have : 0 ≤ Cstar * likelihoodScale δ N := mul_nonneg hCs.le (by rw [hP]; linarith)
    linarith
  have hx0 : 0 ≤ (N:ℝ)^(δ/4) := Real.rpow_nonneg hx.le _
  have hW0' : 0 ≤ (N:ℝ)^(-1/12 - δ/100) := Real.rpow_nonneg hx.le _
  have hs0 : 0 ≤ (N:ℝ)^(-1/6 - δ/2) := Real.rpow_nonneg hx.le _
  have hs20 : 0 ≤ (N:ℝ)^(2*(-1/6 - δ/2)) := Real.rpow_nonneg hx.le _
  -- absorption facts
  have g1 := h1 N hN1 hN2
  rw [Real.rpow_zero, mul_one] at g1
  have g2 := h2 N hN2' hN2
  have g3 := h3 N hN3 hN2
  have g5 := h5 N hN5 hN2
  rw [Real.rpow_zero, mul_one] at g5
  -- Y / H
  have hYk : Y / blockH N ≤ (N:ℝ)^(-γ₁) * k := by
    rw [div_le_iff₀ hH0]; exact hY
  have hYb : Y / blockH N ≤ (N:ℝ)^(-γ₁) * ((Cstar+1) * (N:ℝ)^(1/6 - δ/8)) :=
    le_trans hYk (mul_le_mul_of_nonneg_left hku' (Real.rpow_nonneg hx.le _))
  -- H = N^{-1/12 + δ/100} W
  have hHW : blockH N / bumpW δ N = (N:ℝ)^(-1/12 + δ/100) := by
    rw [blockH_eq N (by omega), show bumpW δ N = (N:ℝ)^(-1/12 - δ/100) from rfl, ← Real.rpow_sub hx]
    congr 1; ring
  have hHeq : blockH N = (N:ℝ)^(-1/12 + δ/100) * bumpW δ N := (div_eq_iff hW0.ne').1 hHW
  -- Ex / W
  have hEW : Ex / bumpW δ N ≤ 2*Cext*((Cstar+1) * (N:ℝ)^(1/6 - δ/8)) * (N:ℝ)^(-1/12 + δ/100) := by
    rw [div_le_iff₀ hW0]
    have hE' := hE
    rw [hHeq] at hE'
    have h2c : 0 ≤ 2*Cext := by linarith
    calc Ex ≤ 2*Cext*k*((N:ℝ)^(-1/12 + δ/100) * bumpW δ N) := hE'
      _ = (2*Cext*k*(N:ℝ)^(-1/12 + δ/100)) * bumpW δ N := by ring
      _ ≤ (2*Cext*((Cstar+1) * (N:ℝ)^(1/6 - δ/8))*(N:ℝ)^(-1/12 + δ/100)) * bumpW δ N := by
          apply mul_le_mul_of_nonneg_right _ hW0.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hku' h2c)
            (Real.rpow_nonneg hx.le _)
  -- sigBound / W² in power form
  have h32 : k^(3/2:ℝ) ≤ (Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2)) := by
    calc k^(3/2:ℝ) ≤ ((Cstar+1) * (N:ℝ)^(1/6 - δ/8))^(3/2:ℝ) :=
          Real.rpow_le_rpow hk0 hku' (by norm_num)
      _ = (Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2)) := by
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
  have h2 : k^2 ≤ (Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8)) := by
    calc k^2 ≤ ((Cstar+1) * (N:ℝ)^(1/6 - δ/8))^2 := pow_le_pow_left₀ hk0 hku' 2
      _ = (Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8)) := by
          rw [mul_pow, gb_sq_rpow _ hx.le]
  have hsigb : sigBound δ N k ≤ bumpW δ N ^ 2 * ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^(1/6 - 171/400*δ)
      + (Cstar+1)^2 * (N:ℝ)^(1/6 - 98/100*δ)) := by
    have hWe : bumpW δ N = (N:ℝ)^(-1/12 - δ/100) := rfl
    have hse : scatterS δ N = (N:ℝ)^(-1/6 - δ/2) := gb_scatter_eq δ N (by omega)
    unfold sigBound
    rw [hWe, hse, gb_sq_rpow _ hx.le, gb_sq_rpow _ hx.le]
    have Q1 : (N:ℝ)^(δ/4) * (N:ℝ)^((1/6 - δ/8)*(3/2)) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2)
        = (N:ℝ)^(2*(-1/12 - δ/100)) * (N:ℝ)^(1/6 - 171/400*δ) := by
      simp only [← Real.rpow_add hx]; congr 1; ring
    have Q2 : (N:ℝ)^(δ/4) * (N:ℝ)^(2*(1/6 - δ/8)) * (N:ℝ)^(2*(-1/6 - δ/2))
        = (N:ℝ)^(2*(-1/12 - δ/100)) * (N:ℝ)^(1/6 - 98/100*δ) := by
      simp only [← Real.rpow_add hx]; congr 1; ring
    have hL : (N:ℝ)^(δ/4) * (k^(3/2:ℝ) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2)
        + k^2 * (N:ℝ)^(2*(-1/6 - δ/2)))
        ≤ (N:ℝ)^(δ/4) * (((Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2))) * (N:ℝ)^(-1/12 - δ/100)
            * (N:ℝ)^(-1/6 - δ/2) + ((Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8))) * (N:ℝ)^(2*(-1/6 - δ/2))) := by
      apply mul_le_mul_of_nonneg_left _ hx0
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hW0') hs0
      · exact mul_le_mul_of_nonneg_right h2 hs20
    have hexp : (N:ℝ)^(δ/4) * (((Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2))) * (N:ℝ)^(-1/12 - δ/100)
            * (N:ℝ)^(-1/6 - δ/2) + ((Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8))) * (N:ℝ)^(2*(-1/6 - δ/2)))
        = (N:ℝ)^(2*(-1/12 - δ/100)) * ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^(1/6 - 171/400*δ)
            + (Cstar+1)^2 * (N:ℝ)^(1/6 - 98/100*δ)) := by
      have e : (N:ℝ)^(δ/4) * (((Cstar+1)^(3/2:ℝ) * (N:ℝ)^((1/6 - δ/8)*(3/2))) * (N:ℝ)^(-1/12 - δ/100)
            * (N:ℝ)^(-1/6 - δ/2) + ((Cstar+1)^2 * (N:ℝ)^(2*(1/6 - δ/8))) * (N:ℝ)^(2*(-1/6 - δ/2)))
          = (Cstar+1)^(3/2:ℝ) * ((N:ℝ)^(δ/4) * (N:ℝ)^((1/6 - δ/8)*(3/2)) * (N:ℝ)^(-1/12 - δ/100)
              * (N:ℝ)^(-1/6 - δ/2)) + (Cstar+1)^2 * ((N:ℝ)^(δ/4) * (N:ℝ)^(2*(1/6 - δ/8))
              * (N:ℝ)^(2*(-1/6 - δ/2))) := by ring
      rw [e, Q1, Q2]; ring
    calc (N:ℝ)^(δ/4) * (k^(3/2:ℝ) * (N:ℝ)^(-1/12 - δ/100) * (N:ℝ)^(-1/6 - δ/2)
          + k^2 * (N:ℝ)^(2*(-1/6 - δ/2)))
        ≤ _ := hL
      _ = _ := hexp
  have hZb : |Zs| / bumpW δ N ^ 2 ≤ CE * ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^(1/6 - 171/400*δ)
      + (Cstar+1)^2 * (N:ℝ)^(1/6 - 98/100*δ)) := by
    rw [div_le_iff₀ (pow_pos hW0 2)]
    calc |Zs| ≤ CE * sigBound δ N k := hZ
      _ ≤ CE * (bumpW δ N ^ 2 * ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^(1/6 - 171/400*δ)
            + (Cstar+1)^2 * (N:ℝ)^(1/6 - 98/100*δ))) := mul_le_mul_of_nonneg_left hsigb hCE.le
      _ = CE * ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^(1/6 - 171/400*δ)
            + (Cstar+1)^2 * (N:ℝ)^(1/6 - 98/100*δ)) * bumpW δ N ^ 2 := by ring
  -- the final combination
  rw [hP]
  have hS : Y / blockH N + |Zs| / bumpW δ N ^ 2 + Ex / bumpW δ N
      ≤ (N:ℝ)^(-γ₁) * ((Cstar+1) * (N:ℝ)^(1/6 - δ/8))
        + CE * ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^(1/6 - 171/400*δ) + (Cstar+1)^2 * (N:ℝ)^(1/6 - 98/100*δ))
        + 2*Cext*((Cstar+1) * (N:ℝ)^(1/6 - δ/8)) * (N:ℝ)^(-1/12 + δ/100) :=
    add_le_add (add_le_add hYb hZb) hEW
  have hS2 := mul_le_mul_of_nonneg_left hS hCm
  have b1 : (CBE*(m₀:ℝ)*(Cstar+1)) * (N:ℝ)^(-γ₁) * (N:ℝ)^(1/6 - δ/8) ≤ (1/5) * (N:ℝ)^(1/6 - δ/8) :=
    mul_le_mul_of_nonneg_right g1 hPnn
  have b4 : (CBE*(m₀:ℝ)*(2*Cext*(Cstar+1))) * (N:ℝ)^(-1/12 + δ/100) * (N:ℝ)^(1/6 - δ/8)
      ≤ (1/5) * (N:ℝ)^(1/6 - δ/8) :=
    mul_le_mul_of_nonneg_right (by have := h4 N hN4 hN2; rw [Real.rpow_zero, mul_one] at this; exact this) hPnn
  calc CBE*(m₀:ℝ)*(Y / blockH N + |Zs| / bumpW δ N ^ 2 + Ex / bumpW δ N) + m₀
      ≤ CBE*(m₀:ℝ)*((N:ℝ)^(-γ₁) * ((Cstar+1) * (N:ℝ)^(1/6 - δ/8))
        + CE * ((Cstar+1)^(3/2:ℝ) * (N:ℝ)^(1/6 - 171/400*δ) + (Cstar+1)^2 * (N:ℝ)^(1/6 - 98/100*δ))
        + 2*Cext*((Cstar+1) * (N:ℝ)^(1/6 - δ/8)) * (N:ℝ)^(-1/12 + δ/100)) + m₀ := by
          linarith [hS2]
    _ = ((CBE*(m₀:ℝ)*(Cstar+1)) * (N:ℝ)^(-γ₁)) * (N:ℝ)^(1/6 - δ/8)
        + (CBE*(m₀:ℝ)*CE*(Cstar+1)^(3/2:ℝ)) * (N:ℝ)^(1/6 - 171/400*δ)
        + (CBE*(m₀:ℝ)*CE*(Cstar+1)^2) * (N:ℝ)^(1/6 - 98/100*δ)
        + ((CBE*(m₀:ℝ)*(2*Cext*(Cstar+1))) * (N:ℝ)^(-1/12 + δ/100)) * (N:ℝ)^(1/6 - δ/8) + m₀ := by
          ring
    _ ≤ (1/5) * (N:ℝ)^(1/6 - δ/8) + (1/5) * (N:ℝ)^(1/6 - δ/8) + (1/5) * (N:ℝ)^(1/6 - δ/8)
        + (1/5) * (N:ℝ)^(1/6 - δ/8) + (1/5) * (N:ℝ)^(1/6 - δ/8) := by
          have b1' : (CBE*(m₀:ℝ)*(Cstar+1)) * (N:ℝ)^(-γ₁) * (N:ℝ)^(1/6 - δ/8)
              ≤ (1/5) * (N:ℝ)^(1/6 - δ/8) := b1
          linarith [b1', g2, g3, b4, g5]
    _ = (N:ℝ)^(1/6 - δ/8) := by ring
