module

public import ChaosF.Final.Proofs.SmcL5

/-! # Part F, `main_smooth_core` by coupling: monotonicity in the constants (`*_mono`).

Each conclusion is monotone: a larger constant `C` (with `c` replaced by a smaller `c'`) weakens the tail, and the good events
grow with `C`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- `MainConclusion` is monotone in the constants (`C ↦ C'` increasing, `c ↦ c'` decreasing). -/
theorem smc_main_mono {K : Pos → Pos} {T C C' c c' : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h1 : C ≤ C') (h2 : c' ≤ c) (h : General.MainConclusion K T C c f N) : General.MainConclusion K T C' c' f N := by
  obtain ⟨hD, htail, hkl, htv⟩ := h
  have hC' : 0 ≤ C' := hC.trans h1
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  refine ⟨hD, ?_, fun t ht => (hkl t ht).trans ?_, fun m hm₁ hm t ht => ?_⟩
  · refine (measure_mono (fun Z hZ => ?_)).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨t, ht, hlt⟩ := hZ
      exact ⟨t, ht, lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hp) hlt⟩
    · apply mul_le_mul h1 (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (hC.trans h1)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hp)
  · refine (htv m hm₁ hm t ht).trans ?_
    have hs : 0 ≤ Real.sqrt ((m : ℝ) * likelihoodScale N / N) := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `TrajectoryGood` for the force `K` is monotone in its constant (through the coupling-free definition). -/
theorem smc_TG_gen_mono {N : ℕ} (K : Pos → Pos) (β T : ℝ) (φ : ℝ → ℝ → Phase → Phase) {C C' : ℝ} (hC : 0 ≤ C)
    (h : C ≤ C') (Z : Config N) (hZ : General.TrajectoryGood K β T C φ Z) : General.TrajectoryGood K β T C' φ Z := by
  obtain ⟨⟨s, hs, hsum⟩, hr⟩ := hZ
  refine ⟨⟨s, hs, hsum.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩, fun r hr0 => (hr r hr0).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- `TrajectoryConclusion` is monotone in the constants. -/
theorem smc_traj_mono {K : Pos → Pos} {β T pad C C' c c' : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h1 : C ≤ C') (h2 : c' ≤ c) (h : General.TrajectoryConclusion K β T pad C c f N) :
    General.TrajectoryConclusion K β T pad C' c' f N := by
  intro φ hφ
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  refine (measure_mono (fun Z hZ => ?_)).trans ((h φ hφ).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro hZG
    exact hZ (smc_TG_gen_mono K β T φ hC h1 Z hZG)
  · apply mul_le_mul h1 (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (hC.trans h1)

/-- `FluxConclusion` is monotone in the constant. -/
theorem smc_flux_mono {K : Pos → Pos} {β T C C' : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {hN : 2 ≤ N}
    (h1 : C ≤ C') (h : General.FluxConclusion K β T C f N hN) : General.FluxConclusion K β T C' f N hN := by
  obtain ⟨J, hJ, hφ, h3, h4⟩ := h
  refine ⟨J, hJ, hφ, h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1
    (Real.rpow_nonneg (Nat.cast_nonneg N) _))), fun t ht => (h4 t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (by positivity)))⟩

/-- `WeakGood` is monotone in the constant. -/
theorem smc_weak_mono {K : Pos → Pos} {T C C' : ℝ} {f φ : ℝ → Phase → ℝ} {N : ℕ} (h1 : C ≤ C') (Z : Config N)
    (h : General.WeakGood K T C f φ Z) : General.WeakGood K T C' f φ Z :=
  smc_genWeak_mono Z h1 h

end ChaosF
