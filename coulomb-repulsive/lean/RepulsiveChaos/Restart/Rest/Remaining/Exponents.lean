module
public import RepulsiveChaos.Infra.Scales

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- `scatterS δ N = N^(-1/6-δ/2)` for `N ≥ 1`. -/
theorem scatter_power_rest (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    scatterS δ N = (N:ℝ)^(-1/6-δ/2) := by
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : charge N = (N:ℝ)^(-1:ℝ) := by
    rw [charge, Real.rpow_neg hx.le, Real.rpow_one]
  rw [scatterS, hc, coreRadius, Real.sqrt_eq_rpow, ← Real.rpow_sub hx, ← Real.rpow_mul hx.le]
  congr 1
  ring

/-- Eventual power bound: `M ≤ N^κ` for large `N`. -/
theorem poly_ge_rest (M κ : ℝ) (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (N:ℝ)^κ := by
  refine ⟨⌈M^κ⁻¹⌉₊, fun N hN => ?_⟩
  have hc : M^κ⁻¹ ≤ (N:ℝ) := (Nat.ceil_le).1 hN
  calc M = (M^κ⁻¹)^κ := (Real.rpow_inv_rpow hM hκ.ne').symm
    _ ≤ (N:ℝ)^κ := Real.rpow_le_rpow (Real.rpow_nonneg hM _) hc hκ.le

/-- Exponential decay beats every polynomial: `exp(-N^a) N^c ≤ 1/3` for large `N`. -/
theorem exp_neg_rpow_small (a c : ℝ) (ha : 0 < a) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Real.exp (-((N:ℝ)^a)) * (N:ℝ)^c ≤ 1/3 := by
  set k : ℕ := ⌈(c+1)/a⌉₊ with hkdef
  have hk : c + 1 ≤ a * k := by
    have h := Nat.le_ceil ((c+1)/a)
    rw [← hkdef, div_le_iff₀ ha] at h
    linarith
  refine ⟨3 * k.factorial + 1, fun N hN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0:ℝ) < N := by linarith
  have hN3 : (3 * k.factorial : ℝ) + 1 ≤ N := by exact_mod_cast hN
  set y : ℝ := (N:ℝ)^a with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hN0.le _
  have hyk : y^k = (N:ℝ)^(a*k) := by
    rw [hy, Real.rpow_mul_natCast hN0.le]
  have hfact : y^k / k.factorial ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy0 k
  have hfpos : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 : y^k ≤ Real.exp y * k.factorial := by
    rwa [div_le_iff₀ hfpos] at hfact
  have hmain : Real.exp (-y) * (N:ℝ)^(a*k) ≤ k.factorial := by
    rw [← hyk]
    have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-y) * y^k ≤ Real.exp (-y) * (Real.exp y * k.factorial) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = k.factorial := by linear_combination (k.factorial:ℝ) * h2
  have hsplit : (N:ℝ)^c = (N:ℝ)^(a*k) * (N:ℝ)^(c - a*k) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hneg : (N:ℝ)^(c - a*k) ≤ (N:ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hexp0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  calc Real.exp (-((N:ℝ)^a)) * (N:ℝ)^c
      = (Real.exp (-y) * (N:ℝ)^(a*k)) * (N:ℝ)^(c - a*k) := by rw [← hy, hsplit]; ring
    _ ≤ (k.factorial:ℝ) * (N:ℝ)⁻¹ :=
        mul_le_mul hmain hneg (Real.rpow_nonneg hN0.le _) (by positivity)
    _ ≤ 1/3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hN0]
        linarith

/-- (IP3-9b) Final exponents (real arithmetic): for all constants `Cadm, Cfar, Cn ≥ 0`, `K : ℕ` there are `γ > 0` and `N₀` with, for `N ≥ N₀` (`D = N^{-1/3}`, `p = N^{1/6-δ/8}`, `R = N^{-1/6-δ/4}`, `s² = N^{-1/3-δ}`, `L = logScale N`):
`D (Cadm L^K p)(4 Cs Cfar L^K (R + p D) + 8 Cc R) + exp(-p) D N^4 + (N - |S|)-bounded near part`, written with `m = Cadm L^K p`:
`D*m*(Cfar*L^K*(R+p*D)) + exp(-p)*N^4 + m*(Cn*L^K*(s²+s*D+D*R)) ≤ D*p*N^{-γ}`.  Each term is `≤ D p N^{-γ'}` for `γ' < min(1/6 + δ/8 + ..., δ)`: `m(R+pD) = p L^{2K} N^{-1/6-δ/8}`, `m s² = p L^K D N^{-δ}`, `m s D = p L^K D N^{-1/6-δ/2}`, `m D R`, `exp(-p) N^4 ≤ D p N^{-1}` as `p = N^{1/6-δ/8} ≥ N^{1/12}` and `exp(-N^{1/12}) N^5 → 0` (`Real.exp` vs polynomial).  [~50 lines] -/
theorem remaining_exponents (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cadm Cfar Cn : ℝ) (hC : 0 ≤ Cadm ∧ 0 ≤ Cfar ∧ 0 ≤ Cn) (K : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      spacingD N*(Cadm*logScale N^K*likelihoodScale δ N)*(Cfar*logScale N^K*(radiusR δ N+likelihoodScale δ N*spacingD N)) +
        Real.exp (-likelihoodScale δ N)*(N:ℝ)^4 +
        (Cadm*logScale N^K*likelihoodScale δ N)*(Cn*logScale N^K*((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N)) ≤
      spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  obtain ⟨hCadm, hCfar, hCn⟩ := hC
  refine ⟨δ/2, by positivity, ?_⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (1/6 - 3*δ/8) (δ/2) / 2 := ⟨_, rfl⟩
  have hg : 0 < 1/6 - 3*δ/8 := by linarith
  have hmin : 0 < min (1/6 - 3*δ/8) (δ/2) := lt_min hg (by linarith)
  have hκpos : 0 < κ := by rw [hκdef]; exact div_pos hmin (by norm_num)
  have hκ1 : 2*κ ≤ 1/6 - 3*δ/8 := by
    rw [hκdef]; have := min_le_left (1/6 - 3*δ/8) (δ/2); linarith
  have hκ2 : 2*κ ≤ δ/2 := by
    rw [hκdef]; have := min_le_right (1/6 - 3*δ/8) (δ/2); linarith
  obtain ⟨Cl, hCl, hlog⟩ := log_power_small (K*2) κ hκpos
  obtain ⟨N₁, hN₁⟩ := exp_neg_rpow_small (1/6 - δ/8) (4 + (1/6 + δ/8) + δ/2) (by linarith)
  have hZ0 : 0 ≤ 9*(Cadm*Cfar+Cadm*Cn+1)*Cl := by
    apply mul_nonneg
    · apply mul_nonneg (by norm_num)
      nlinarith [mul_nonneg hCadm hCfar, mul_nonneg hCadm hCn]
    · exact hCl.le
  obtain ⟨N₂, hN₂⟩ := poly_ge_rest _ κ hZ0 hκpos
  refine ⟨max 2 (max N₁ N₂), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1' : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_right 2 _)).trans hN
  have hN2' : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_right 2 _)).trans hN
  have hNge1 : 1 ≤ N := by omega
  have hx0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hNge1
  -- the powers of N
  have hD : spacingD N = (N:ℝ)^(-1/3:ℝ) := rfl
  have hlS : likelihoodScale δ N = (N:ℝ)^(1/6-δ/8) := rfl
  have hR : radiusR δ N = (N:ℝ)^(-1/6-δ/4) := rfl
  have hS : scatterS δ N = (N:ℝ)^(-1/6-δ/2) := scatter_power_rest δ N hNge1
  have hS2 : (scatterS δ N)^2 = (N:ℝ)^(-1/3-δ) := by
    rw [hS, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have hℓ : (logScale N ^ K)^2 ≤ Cl * (N:ℝ)^κ := by
    rw [← pow_mul]
    exact hlog N hNge1
  have hZ : 9*(Cadm*Cfar+Cadm*Cn+1)*Cl ≤ (N:ℝ)^κ := hN₂ N hN2'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (N:ℝ)^(-(1/6+δ/8)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N:ℝ)^(-(δ/2)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (N:ℝ)^(-κ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hAB : spacingD N * likelihoodScale δ N = A := by
    rw [hD, hlS, hA, ← Real.rpow_add hx0]; congr 1; ring
  have hlSD : likelihoodScale δ N * spacingD N = A := by rw [mul_comm]; exact hAB
  have hRA : radiusR δ N ≤ A := by
    rw [hR, hA]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsD : scatterS δ N * spacingD N ≤ (N:ℝ)^(-1/3-δ) := by
    rw [hS, hD, ← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hDR : spacingD N * radiusR δ N ≤ (N:ℝ)^(-1/3-δ) := by
    rw [hD, hR, ← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlSW : likelihoodScale δ N * (N:ℝ)^(-1/3-δ) = A * B * B := by
    rw [hlS, hA, hB, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hℓA : (logScale N ^ K)^2 * A ≤ Cl * B * u := by
    have h1 : (logScale N ^ K)^2 * A ≤ (Cl * (N:ℝ)^κ) * A := mul_le_mul_of_nonneg_right hℓ hA0.le
    have h2 : (N:ℝ)^κ * A ≤ B * u := by
      rw [hA, hB, hu, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (logScale N ^ K)^2 * A ≤ (Cl * (N:ℝ)^κ) * A := h1
      _ = Cl * ((N:ℝ)^κ * A) := by ring
      _ ≤ Cl * (B * u) := mul_le_mul_of_nonneg_left h2 hCl.le
      _ = Cl * B * u := by ring
  have hℓB : (logScale N ^ K)^2 * B ≤ Cl * u := by
    have h1 : (logScale N ^ K)^2 * B ≤ (Cl * (N:ℝ)^κ) * B := mul_le_mul_of_nonneg_right hℓ hB0.le
    have h2 : (N:ℝ)^κ * B ≤ u := by
      rw [hB, hu, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (logScale N ^ K)^2 * B ≤ (Cl * (N:ℝ)^κ) * B := h1
      _ = Cl * ((N:ℝ)^κ * B) := by ring
      _ ≤ Cl * u := mul_le_mul_of_nonneg_left h2 hCl.le
  have hpos : 0 < (N:ℝ)^κ := by positivity
  have hZu : u * (9*(Cadm*Cfar+Cadm*Cn+1)*Cl) ≤ 1 := by
    rw [hu, Real.rpow_neg hx0.le, inv_mul_le_iff₀' hpos]
    linarith [hZ]
  have p1 : 0 ≤ Cadm*Cfar*Cl := mul_nonneg (mul_nonneg hCadm hCfar) hCl.le
  have p2 : 0 ≤ Cadm*Cn*Cl := mul_nonneg (mul_nonneg hCadm hCn) hCl.le
  have hZ1 : 6*Cadm*Cfar*Cl ≤ 9*(Cadm*Cfar+Cadm*Cn+1)*Cl := by
    have e : 9*(Cadm*Cfar+Cadm*Cn+1)*Cl - 6*Cadm*Cfar*Cl = 3*(Cadm*Cfar*Cl) + 9*(Cadm*Cn*Cl) + 9*Cl := by ring
    linarith
  have hZ2 : 9*Cadm*Cn*Cl ≤ 9*(Cadm*Cfar+Cadm*Cn+1)*Cl := by
    have e : 9*(Cadm*Cfar+Cadm*Cn+1)*Cl - 9*Cadm*Cn*Cl = 9*(Cadm*Cfar*Cl) + 9*Cl := by ring
    linarith
  have hZu' : 9*(Cadm*Cfar+Cadm*Cn+1)*Cl*u ≤ 1 := (mul_comm _ _).trans_le hZu
  have hc1 : 6*Cadm*Cfar*Cl*u ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hZ1 hu0.le) hZu'
  have hc2 : 9*Cadm*Cn*Cl*u ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hZ2 hu0.le) hZu'
  -- first term
  have hT1 : spacingD N*(Cadm*logScale N^K*likelihoodScale δ N)*(Cfar*logScale N^K*(radiusR δ N+likelihoodScale δ N*spacingD N)) ≤ A*B/3 := by
    have e1 : spacingD N*(Cadm*logScale N^K*likelihoodScale δ N)*(Cfar*logScale N^K*(radiusR δ N+likelihoodScale δ N*spacingD N))
        = Cadm*Cfar*(logScale N^K)^2 * (spacingD N*likelihoodScale δ N) * (radiusR δ N+likelihoodScale δ N*spacingD N) := by ring
    rw [e1, hAB, hlSD]
    have hR' : radiusR δ N + A ≤ 2*A := by linarith
    have hcc : 0 ≤ Cadm*Cfar*(logScale N^K)^2 := mul_nonneg (mul_nonneg hCadm hCfar) (sq_nonneg _)
    have h1 : Cadm*Cfar*(logScale N^K)^2 * A * (radiusR δ N + A) ≤ Cadm*Cfar*(logScale N^K)^2 * A * (2*A) :=
      mul_le_mul_of_nonneg_left hR' (mul_nonneg hcc hA0.le)
    have h2 : 6*Cadm*Cfar*(logScale N^K)^2 * A ≤ B := by
      calc 6*Cadm*Cfar*(logScale N^K)^2 * A = (6*Cadm*Cfar) * ((logScale N^K)^2 * A) := by ring
        _ ≤ (6*Cadm*Cfar) * (Cl*B*u) :=
            mul_le_mul_of_nonneg_left hℓA (mul_nonneg (mul_nonneg (by norm_num) hCadm) hCfar)
        _ = B * (6*Cadm*Cfar*Cl*u) := by ring
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left hc1 hB0.le
        _ = B := by ring
    have h3 : Cadm*Cfar*(logScale N^K)^2 * A * (2*A) ≤ A*B/3 := by
      calc Cadm*Cfar*(logScale N^K)^2 * A * (2*A) = (A/3) * (6*Cadm*Cfar*(logScale N^K)^2 * A) := by ring
        _ ≤ (A/3) * B := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = A*B/3 := by ring
    exact h1.trans h3
  -- third term
  have hT3 : (Cadm*logScale N^K*likelihoodScale δ N)*(Cn*logScale N^K*((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N)) ≤ A*B/3 := by
    have hbr : (scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N ≤ 3*(N:ℝ)^(-1/3-δ) := by
      rw [hS2]; linarith
    have e3 : (Cadm*logScale N^K*likelihoodScale δ N)*(Cn*logScale N^K*((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N))
        = (Cadm*Cn*(logScale N^K)^2*likelihoodScale δ N) * ((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N) := by ring
    rw [e3]
    have hlS0 : 0 ≤ likelihoodScale δ N := by rw [hlS]; positivity
    have hpos3 : 0 ≤ Cadm*Cn*(logScale N^K)^2*likelihoodScale δ N :=
      mul_nonneg (mul_nonneg (mul_nonneg hCadm hCn) (sq_nonneg _)) hlS0
    have h4 : 3*Cadm*Cn*(logScale N^K)^2 * B ≤ 1/3 := by
      calc 3*Cadm*Cn*(logScale N^K)^2 * B = (1/3) * (9*Cadm*Cn*((logScale N^K)^2 * B)) := by ring
        _ ≤ (1/3) * (9*Cadm*Cn*(Cl*u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓB (mul_nonneg (mul_nonneg (by norm_num) hCadm) hCn)) (by norm_num)
        _ = (1/3) * (9*Cadm*Cn*Cl*u) := by ring
        _ ≤ (1/3) * 1 := mul_le_mul_of_nonneg_left hc2 (by norm_num)
        _ = 1/3 := by ring
    calc (Cadm*Cn*(logScale N^K)^2*likelihoodScale δ N) * ((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N)
        ≤ (Cadm*Cn*(logScale N^K)^2*likelihoodScale δ N) * (3*(N:ℝ)^(-1/3-δ)) :=
          mul_le_mul_of_nonneg_left hbr hpos3
      _ = (A*B*B) * (3*Cadm*Cn*(logScale N^K)^2) := by rw [← hlSW]; ring
      _ = (A*B) * (3*Cadm*Cn*(logScale N^K)^2 * B) := by ring
      _ ≤ (A*B) * (1/3) := mul_le_mul_of_nonneg_left h4 (mul_pos hA0 hB0).le
      _ = A*B/3 := by ring
  -- second term
  have hT2 : Real.exp (-likelihoodScale δ N)*(N:ℝ)^4 ≤ A*B/3 := by
    have hE := hN₁ N hN1'
    rw [hlS]
    have hsplit : (N:ℝ)^4 = (N:ℝ)^(4 + (1/6+δ/8) + δ/2) * (A*B) := by
      rw [hA, hB, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    calc Real.exp (-((N:ℝ)^(1/6-δ/8)))*(N:ℝ)^4
        = (Real.exp (-((N:ℝ)^(1/6-δ/8))) * (N:ℝ)^(4 + (1/6+δ/8) + δ/2)) * (A*B) := by rw [hsplit]; ring
      _ ≤ (1/3) * (A*B) := mul_le_mul_of_nonneg_right hE (mul_pos hA0 hB0).le
      _ = A*B/3 := by ring
  have hRHS : spacingD N*likelihoodScale δ N*(N:ℝ)^(-(δ/2)) = A*B := by
    rw [hAB, hB]
  rw [hRHS]
  linarith [hT1, hT2, hT3]

end RepulsiveChaos.RestartRest
