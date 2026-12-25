module
public import RepulsiveChaos.Restart.Variation.Assembly.Lists
public import ChaosF.Setting.Basic

@[expose] public section
namespace ChaosF.Proofs
open RepulsiveChaos

/-- List union absorption at the Part F likelihood exponent. -/
theorem central_union_absorb (η a₀ Cb : ℝ) (Kb : ℕ) (hη : 0 < η) (hCb : 0 ≤ Cb) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Bud : ℝ, 0 ≤ Bud → Bud ≤ Cb*logScale N^Kb*ChaosF.likelihoodScale N →
      (((N:ℝ)+1)^(⌊Bud⌋₊))*(N:ℝ)^100*(2*Real.exp (-1*(N:ℝ)^((100315 * ChaosF.eta)+η))) ≤
        Real.exp (-(a₀+1)*(N:ℝ)^(100315 * ChaosF.eta)) := by
  obtain ⟨N₁, hN₁⟩ := polylog_le_rpow η (Cb + |a₀| + 102) (by positivity) (Kb+1) (by positivity)
  refine ⟨max N₁ 2, fun N hN Bud hBud0 hBudU => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2r : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hW := hN₁ N hN1
  have hBudU' : Bud ≤ Cb * logScale N ^ Kb * (N:ℝ)^(100315 * ChaosF.eta) := hBudU
  have hθ : 0 ≤ 100315 * ChaosF.eta := by norm_num [ChaosF.eta]
  have hp1 : (1:ℝ) ≤ (N:ℝ)^(100315 * ChaosF.eta) := Real.one_le_rpow (by linarith) hθ
  have hLe : Real.exp (logScale N) = 2*N := by
    rw [logScale, Real.exp_log (by positivity)]
  have hL1 : (1:ℝ) ≤ logScale N := by
    have h4 : Real.exp 1 ≤ 2*(N:ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    show (1:ℝ) ≤ Real.log (2*N)
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2*N) := Real.log_le_log (Real.exp_pos 1) h4
  obtain ⟨L, hL⟩ : ∃ L, logScale N = L := ⟨_, rfl⟩
  rw [hL] at hW hBudU' hLe hL1
  have hT : 1 ≤ L^(Kb+1) := one_le_pow₀ hL1
  have hLT : L ≤ L^(Kb+1) := by
    calc L = L^1 := (pow_one L).symm
      _ ≤ L^(Kb+1) := pow_le_pow_right₀ hL1 (by omega)
  have hX : (N:ℝ)^((100315 * ChaosF.eta)+η) = (N:ℝ)^(100315 * ChaosF.eta) * (N:ℝ)^η := Real.rpow_add hNpos _ _
  have hNa : (N:ℝ)+1 ≤ Real.exp L := by rw [hLe]; linarith
  have hNb : (N:ℝ) ≤ Real.exp L := by rw [hLe]; linarith
  have hA : ((N:ℝ)+1)^⌊Bud⌋₊ ≤ Real.exp (⌊Bud⌋₊ * L) := by
    calc ((N:ℝ)+1)^⌊Bud⌋₊ ≤ (Real.exp L)^⌊Bud⌋₊ := pow_le_pow_left₀ (by positivity) hNa _
      _ = Real.exp (⌊Bud⌋₊ * L) := (Real.exp_natCast_mul _ _).symm
  have hB : (N:ℝ)^100 ≤ Real.exp (100 * L) := by
    have h := Real.exp_natCast_mul 100 L
    push_cast at h
    rw [h]
    exact pow_le_pow_left₀ hNpos.le hNb 100
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hM : (⌊Bud⌋₊:ℝ) ≤ Bud := Nat.floor_le hBud0
  have hML : (⌊Bud⌋₊:ℝ) * L ≤ Cb * L^(Kb+1) * (N:ℝ)^(100315 * ChaosF.eta) := by
    have h5 : (⌊Bud⌋₊:ℝ) ≤ Cb * L^Kb * (N:ℝ)^(100315 * ChaosF.eta) := hM.trans hBudU'
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : (0:ℝ) ≤ L)
    calc (⌊Bud⌋₊:ℝ) * L ≤ Cb * L^Kb * (N:ℝ)^(100315 * ChaosF.eta) * L := h6
      _ = Cb * L^(Kb+1) * (N:ℝ)^(100315 * ChaosF.eta) := by ring
  have hkey : Cb * L^(Kb+1) * (N:ℝ)^(100315 * ChaosF.eta) + 100 * L + 1 + (a₀+1) * (N:ℝ)^(100315 * ChaosF.eta) ≤
      (N:ℝ)^(100315 * ChaosF.eta) * (N:ℝ)^η := by
    have hW' : (N:ℝ)^(100315 * ChaosF.eta) * ((Cb + |a₀| + 102) * L^(Kb+1)) ≤ (N:ℝ)^(100315 * ChaosF.eta) * (N:ℝ)^η :=
      mul_le_mul_of_nonneg_left hW (by linarith)
    have hp0 : (0:ℝ) ≤ (N:ℝ)^(100315 * ChaosF.eta) := by linarith
    have hT1 : (0:ℝ) ≤ L^(Kb+1) - 1 := by linarith
    have hp1' : (0:ℝ) ≤ (N:ℝ)^(100315 * ChaosF.eta) - 1 := by linarith
    have hLT' : (0:ℝ) ≤ L^(Kb+1) - L := by linarith
    have ha : a₀ ≤ |a₀| := le_abs_self a₀
    have hA0 : (0:ℝ) ≤ |a₀| := abs_nonneg a₀
    nlinarith [mul_nonneg hp0 hT1, mul_nonneg hT1 hp1', mul_nonneg (mul_nonneg hA0 hp0) hT1,
      mul_nonneg hA0 hp0, mul_nonneg hT1 (by linarith : (0:ℝ) ≤ L^(Kb+1))]
  have hfin : ((N:ℝ)+1)^⌊Bud⌋₊ * (N:ℝ)^100 * (2*Real.exp (-1*(N:ℝ)^((100315 * ChaosF.eta)+η))) ≤
      Real.exp (⌊Bud⌋₊ * L) * Real.exp (100*L) * (Real.exp 1 * Real.exp (-1*(N:ℝ)^((100315 * ChaosF.eta)+η))) := by
    apply mul_le_mul (mul_le_mul hA hB (by positivity) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
    positivity
  have hexp : Real.exp (⌊Bud⌋₊ * L) * Real.exp (100*L) * (Real.exp 1 * Real.exp (-1*(N:ℝ)^((100315 * ChaosF.eta)+η))) =
      Real.exp (⌊Bud⌋₊ * L + 100*L + 1 + -1*(N:ℝ)^((100315 * ChaosF.eta)+η)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (⌊Bud⌋₊ * L + 100*L + 1 + -1*(N:ℝ)^((100315 * ChaosF.eta)+η)) ≤
      Real.exp (-(a₀+1)*(N:ℝ)^(100315 * ChaosF.eta)) := by
    apply Real.exp_le_exp.2
    rw [hX]
    linarith
  exact hfin.trans (hexp ▸ hexp2)


end ChaosF.Proofs
