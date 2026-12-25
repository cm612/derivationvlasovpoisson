module

public import ChaosF.Final.Proofs.SmcDefs

/-! # Part F, `main_smooth_core` by coupling: monotonicity in the constants (`smc_main_mono`, `smc_traj_mono`,
`smc_flux_mono`, `smc_weak_mono`, the statements of `SmcStmt` proved in the namespace `ChaosF.Proofs.SmcX`). -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

theorem smx_likelihoodScale_nonneg (N : ℕ) : 0 ≤ likelihoodScale N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem smx_tail_mono {C C' c c' x : ℝ} (hC : 0 ≤ C) (h1 : C ≤ C') (h2 : c' ≤ c) (hx : 0 ≤ x) :
    ENNReal.ofReal (C * Real.exp (-c * x)) ≤ ENNReal.ofReal (C' * Real.exp (-c' * x)) := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC.trans h1))
  have := mul_le_mul_of_nonneg_right h2 hx
  linarith

theorem smc_main_mono {K : Pos → Pos} {T C C' c c' : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h1 : C ≤ C') (h2 : c' ≤ c) (h : General.MainConclusion K T C c f N) : General.MainConclusion K T C' c' f N := by
  obtain ⟨hD, htail, hkl, htv⟩ := h
  have hp : 0 ≤ likelihoodScale N := smx_likelihoodScale_nonneg N
  refine ⟨hD, ?_, ?_, ?_⟩
  · refine le_trans (measure_mono fun Z hZ => ?_) (htail.trans (smx_tail_mono hC h1 h2 hp))
    obtain ⟨t, ht, hl⟩ := hZ
    exact ⟨t, ht, lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hp) hl⟩
  · intro t ht
    exact (hkl t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hp))
  · intro m hm1 hm t ht
    exact (htv m hm1 hm t ht).trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))

theorem smc_traj_mono {K : Pos → Pos} {β T pad C C' c c' : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h1 : C ≤ C') (h2 : c' ≤ c) (h : General.TrajectoryConclusion K β T pad C c f N) :
    General.TrajectoryConclusion K β T pad C' c' f N := by
  intro φ hφ
  have mono : ∀ Z : Config N, General.TrajectoryGood K β T C φ Z → General.TrajectoryGood K β T C' φ Z := by
    intro Z hg
    obtain ⟨⟨s, hs1, hs2⟩, hr⟩ := hg
    refine ⟨⟨s, hs1, le_trans hs2 (mul_le_mul_of_nonneg_right h1 (by positivity))⟩, fun r hr0 => ?_⟩
    exact le_trans (hr r hr0) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
      (by positivity))
  refine le_trans (measure_mono fun Z hZ => fun hg => hZ (mono Z hg)) ((h φ hφ).trans
    (smx_tail_mono hC h1 h2 (smx_likelihoodScale_nonneg N)))

theorem smc_flux_mono {K : Pos → Pos} {β T C C' : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {hN : 2 ≤ N}
    (h1 : C ≤ C') (h : General.FluxConclusion K β T C f N hN) : General.FluxConclusion K β T C' f N hN := by
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h
  refine ⟨J, hJ1, hJ2, ?_, ?_⟩
  · exact le_trans hJ3 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (by positivity)))
  · intro t ht
    exact le_trans (hJ4 t ht) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (by positivity)))

theorem smc_weak_mono {K : Pos → Pos} {T C C' : ℝ} {f φ : ℝ → Phase → ℝ} {N : ℕ} (h1 : C ≤ C') (Z : Config N)
    (h : General.WeakGood K T C f φ Z) : General.WeakGood K T C' f φ Z := by
  intro t ht
  refine (h t ht).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (smx_likelihoodScale_nonneg N))
    (Nat.cast_nonneg N)

end ChaosF.Proofs.SmcX
