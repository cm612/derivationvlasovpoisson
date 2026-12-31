module

public import RieszChaos.ProofsB.Cut.AsmMovingIntegrable
public import RieszChaos.ProofsB.Cut.AsmTransportJoint

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- A configuration majorant for the operator norm of the tapered jet, weighted
by the size of the Newton field. The constants may depend on the Picard depth and
particle number. -/
def cut_path_taper_majorant_at (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) : Prop :=
  ∃ B : Config N → ℝ, (∀ Z, 0 ≤ B Z) ∧
    Integrable (fun Z => B Z * (1 + ‖RieszChaos.rieszParticleField D.α Z‖))
      (productLaw (D.F N) s N) ∧
    ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z,
      ‖fderiv ℝ (cut_moving_taper D n N i j (s+u)) (s,Z)‖ ≤ B Z

/-- A fixed-window operator-norm majorant directly implies joint integrability
of the actual taper derivative. -/
theorem cut_path_taper_joint (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (i j : Fin N)
    (hB : cut_path_taper_majorant_at D n N s i j) :
    Integrable (fun p : ℝ × Config N =>
      fderiv ℝ (cut_moving_taper D n N i j (s+p.1)) (s,p.2)
        (1,RieszChaos.rieszParticleField D.α p.2))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N)) := by
  obtain ⟨B,hB₀,hI,hB⟩ := hB
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure (productLaw (D.F N) s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  let J (p : ℝ × Config N) :=
    fderiv ℝ (cut_moving_taper D n N i j (s+p.1)) (s,p.2)
      (1,RieszChaos.rieszParticleField D.α p.2)
  have hc := (cut_moving_taper_regular D hf n hN ha i j).der
  have hc' : Continuous (fun p : ℝ × Config N => (s+p.1,(s,p.2))) :=
    (continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  have happly : Continuous
      (fun p : ((ℝ × Config N) →L[ℝ] ℝ) × (ℝ × Config N) => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hv : Measurable (fun p : ℝ × Config N => ((1:ℝ),RieszChaos.rieszParticleField D.α p.2)) :=
    measurable_const.prodMk ((cut_asm_newton_meas D.α N).comp measurable_snd)
  have hJ : Measurable J := happly.measurable.comp ((hc.comp hc').measurable.prodMk hv)
  apply cut_asm_joint_of_majorant hJ hI (fun _ _ _ => rfl)
  intro u hu Z
  let L := fderiv ℝ (cut_moving_taper D n N i j (s+u)) (s,Z)
  let W := RieszChaos.rieszParticleField D.α Z
  change ‖L (1,W)‖ ≤ B Z * (1 + ‖W‖)
  calc
    ‖L (1,W)‖ ≤ ‖L‖ * ‖((1:ℝ),W)‖ := L.le_opNorm _
    _ ≤ B Z * ‖((1:ℝ),W)‖ := mul_le_mul_of_nonneg_right (hB u hu Z) (norm_nonneg _)
    _ ≤ B Z * (1 + ‖W‖) := by
      apply mul_le_mul_of_nonneg_left _ (hB₀ Z)
      rw [Prod.norm_def,norm_one]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)

theorem cut_path_joint_input_of_majorant
    (hFlow : ∀ D : CutTrial, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hMajorant : ∀ D : CutTrial, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i < j → cut_path_taper_majorant_at D n N s i j) :
    cut_asm_joint_input := by
  intro D
  filter_upwards [hMajorant D] with n H
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  exact fun s hs i j hij => cut_path_taper_joint D (hFlow D) n hN (hSymbol D N hN)
    s hs i j (H s hs i j hij)

end RieszChaos.ProofsB
