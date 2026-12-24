module
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos
open Real

/-- Threshold for a positive power: `M ≤ N^b` for all large natural `N`. -/
theorem rpow_threshold_nat (b M : ℝ) (hb : 0 < b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (N:ℝ)^b := by
  refine ⟨⌈(max M 0)^(1/b)⌉₊, fun N hN => ?_⟩
  have hx : (max M 0)^(1/b) ≤ (N:ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h1 : ((max M 0)^(1/b))^b ≤ (N:ℝ)^b :=
    Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right _ _) _) hx hb.le
  rw [← Real.rpow_mul (le_max_right _ _), show 1/b*b = 1 by field_simp, Real.rpow_one] at h1
  exact le_trans (le_max_left _ _) h1

/-- Polylogarithms are dominated by any positive power: `B (logScale N)^K ≤ N^a` for large `N`. -/
theorem polylog_le_rpow (a B : ℝ) (ha : 0 < a) (K : ℕ) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B * (logScale N)^K ≤ (N:ℝ)^a := by
  set ε : ℝ := a/(2*((K:ℝ)+1)) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεK : ε*K ≤ a/2 := by
    rw [hε, show a/(2*((K:ℝ)+1))*K = a*K/(2*((K:ℝ)+1)) by ring, div_le_iff₀ (by positivity)]
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  set b : ℝ := a - ε*K with hb
  have hbpos : 0 < b := by rw [hb]; linarith
  obtain ⟨N₁, hN₁⟩ := rpow_threshold_nat b (B * 2^(ε*K) / ε^K) hbpos
  refine ⟨N₁+1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN1' : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : (0:ℝ) ≤ 2*(N:ℝ) := by positivity
  have hl := Real.log_le_rpow_div hx hε0
  have hL0 : 0 ≤ logScale N := by
    unfold logScale
    apply Real.log_nonneg
    have : (1:ℝ) ≤ N := by exact_mod_cast hN1'
    linarith
  have hLK : (logScale N)^K ≤ ((2*(N:ℝ))^ε/ε)^K :=
    pow_le_pow_left₀ hL0 (by unfold logScale; exact hl) K
  have hrw : ((2*(N:ℝ))^ε/ε)^K = 2^(ε*K) * (N:ℝ)^(ε*K) / ε^K := by
    rw [div_pow, ← Real.rpow_natCast ((2*(N:ℝ))^ε) K, ← Real.rpow_mul hx,
      Real.mul_rpow (by norm_num) hNpos.le]
  calc B * (logScale N)^K ≤ B * (2^(ε*K) * (N:ℝ)^(ε*K) / ε^K) :=
        mul_le_mul_of_nonneg_left (hLK.trans_eq hrw) hB
    _ = (B * 2^(ε*K) / ε^K) * (N:ℝ)^(ε*K) := by ring
    _ ≤ (N:ℝ)^b * (N:ℝ)^(ε*K) :=
        mul_le_mul_of_nonneg_right (hN₁ N hN1) (Real.rpow_nonneg hNpos.le _)
    _ = (N:ℝ)^a := by
        rw [← Real.rpow_add hNpos]
        congr 1
        rw [hb]
        ring

/-- (CP7) Exponent bookkeeping: with `|removed| ≤ C L^K p`, row `≤ D N^{-γ₁}`, crude sup `≤ C L q/core`:
`C L^K p · D N^{-γ₁} + (C L^K p)² C L q/core ≤ p N^{-γ}/2` for some `γ > 0` (`γ₁ < δ/12`; `p² q/core · L^{2K+1} = N^{1/3-δ/4-1+2/3-δ}·L^{…} = N^{-δ(5/4)}L^{…}`;
`p D = p N^{-1/3}` is a factor `N^{-1/3}` smaller than `p`).  The division by `avgTau` (`= N^{-1/6+δ/6}`) is for the `B` sums (`B = τ⁻¹ (τ B)`); the worst exponent is `1/6 - 17δ/12`
against `1/6 - δ/8 - γ`, so it still holds. -/
theorem canonical_arith (δ C : ℝ) (K : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC : 0 < C) :
    ∃ γ₁ γ : ℝ, 0 < γ₁ ∧ 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (C*logScale N^K*likelihoodScale δ N*(spacingD N*(N:ℝ)^(-γ₁)) +
        (C*logScale N^K*likelihoodScale δ N)^2*(C*logScale N*charge N/coreRadius δ N))/avgTau δ N ≤
          likelihoodScale δ N*(N:ℝ)^(-γ)/2 := by
  refine ⟨δ/10, δ/10, by positivity, by positivity, ?_⟩
  obtain ⟨N₁, h1⟩ := polylog_le_rpow (1/6 + δ/6) (4*C) (by positivity) K (by positivity)
  obtain ⟨N₂, h2⟩ := polylog_le_rpow (31*δ/24 - δ/10) (4*C^3) (by linarith) (2*K+1) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1' : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set P : ℝ := (N:ℝ) with hP
  have hPpos : 0 < P := hNpos
  have hs : spacingD N = P^(-1/3:ℝ) := rfl
  have hτ : avgTau δ N = P^(-1/6+δ/6:ℝ) := rfl
  have hcore : coreRadius δ N = P^(-2/3+δ:ℝ) := rfl
  have hq : charge N = P^(-1:ℝ) := by
    unfold charge
    rw [Real.rpow_neg_one]
  have hlam : likelihoodScale δ N = P^(1/6-δ/8:ℝ) := rfl
  set L : ℝ := logScale N with hL
  rw [hs, hτ, hcore, hq, hlam]
  -- generic exponent identities
  have gen1 : ∀ a b c d : ℝ, P^a*(P^b*P^c)/P^d = P^(a+b+c-d) := by
    intro a b c d
    rw [Real.rpow_sub hPpos, Real.rpow_add hPpos, Real.rpow_add hPpos]
    ring
  have gen2 : ∀ a b c d : ℝ, P^a*P^b/P^c/P^d = P^(a+b-c-d) := by
    intro a b c d
    rw [Real.rpow_sub hPpos, Real.rpow_sub hPpos, Real.rpow_add hPpos]
  have hsq : ∀ a : ℝ, (P^a)^2 = P^(2*a) := by
    intro a
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]
    congr 1
    push_cast
    ring
  have hT1 : C*L^K*P^(1/6-δ/8:ℝ)*(P^(-1/3:ℝ)*P^(-(δ/10)))/P^(-1/6+δ/6:ℝ)
      = C*L^K*P^(-7*δ/24-δ/10:ℝ) := by
    rw [show C*L^K*P^(1/6-δ/8:ℝ)*(P^(-1/3:ℝ)*P^(-(δ/10)))/P^(-1/6+δ/6:ℝ)
        = C*L^K*(P^(1/6-δ/8:ℝ)*(P^(-1/3:ℝ)*P^(-(δ/10)))/P^(-1/6+δ/6:ℝ)) by ring, gen1]
    congr 2
    ring
  have hT2 : (C*L^K*P^(1/6-δ/8:ℝ))^2*(C*L*P^(-1:ℝ)/P^(-2/3+δ:ℝ))/P^(-1/6+δ/6:ℝ)
      = C^3*L^(2*K+1)*P^(1/6-17*δ/12:ℝ) := by
    have e : (C*L^K*P^(1/6-δ/8:ℝ))^2*(C*L*P^(-1:ℝ)/P^(-2/3+δ:ℝ))/P^(-1/6+δ/6:ℝ)
        = C^3*L^(2*K+1)*(P^(2*(1/6-δ/8):ℝ)*P^(-1:ℝ)/P^(-2/3+δ:ℝ)/P^(-1/6+δ/6:ℝ)) := by
      rw [mul_pow, hsq]
      ring
    rw [e, gen2]
    congr 2
    ring
  rw [add_div, hT1, hT2]
  -- the two polylog bounds
  have h1' : 4*C*L^K ≤ P^(1/6+δ/6:ℝ) := h1 N hN1
  have h2' : 4*C^3*L^(2*K+1) ≤ P^(31*δ/24-δ/10:ℝ) := h2 N hN2
  have hA : C*L^K*P^(-7*δ/24-δ/10:ℝ) ≤ P^(1/6-δ/8:ℝ)*P^(-(δ/10))/4 := by
    have m1 := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hPpos.le (-7*δ/24-δ/10:ℝ))
    have hm : P^(1/6+δ/6:ℝ)*P^(-7*δ/24-δ/10:ℝ) = P^(1/6-δ/8:ℝ)*P^(-(δ/10)) := by
      rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos]
      congr 1
      ring
    linarith
  have hB : C^3*L^(2*K+1)*P^(1/6-17*δ/12:ℝ) ≤ P^(1/6-δ/8:ℝ)*P^(-(δ/10))/4 := by
    have m2 := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hPpos.le (1/6-17*δ/12:ℝ))
    have hm : P^(31*δ/24-δ/10:ℝ)*P^(1/6-17*δ/12:ℝ) = P^(1/6-δ/8:ℝ)*P^(-(δ/10)) := by
      rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos]
      congr 1
      ring
    linarith
  linarith

end RepulsiveChaos
