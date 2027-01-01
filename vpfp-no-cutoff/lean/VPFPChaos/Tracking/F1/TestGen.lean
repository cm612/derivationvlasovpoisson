module

public import VPFPChaos.Tracking.F1.RegEnergy
public import VPFPChaos.Infra.Dynkin.GenK

/-!
# Block F1: the localized test function has nonnegative generator on the live set

The compactly supported test function `ψ = χ_B φ_E(E_ρ)` agrees near every configuration
with `χ_B = 1`, `E_ρ < E`, and all pair distances strictly above `2ρ` with the true scaled
energy.  Hence its generator equals `6 ν n / N ≥ 0` at every such configuration.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- At a configuration inside the position ball, below the energy threshold, and strictly
separated by more than `2ρ`, the compactly supported test function `trkF1_energyTest`
has nonnegative generator for the scaled force. -/
theorem trkF1_energyTest_genK_nonneg (N : ℕ) (hN : 0 < N) (ν : ℝ) (hν : 0 ≤ ν)
    {n : ℕ} (z : Config n) (ρ E B : ℝ) (hρ : 0 < ρ) (_hB : 0 ≤ B)
    (hz_ball : z ∈ Metric.ball (0 : Config n) B)
    (hz_energy : trkF1_energyCut N ρ z < E)
    (hz_sep : ∀ i j : Fin n, i ≠ j → 2 * ρ < ‖(z i).1 - (z j).1‖) :
    0 ≤ VPFPChaos.Dynkin.genK ν (trkF1_energyTest N ρ E B) z (trkF1_forceN N z) := by
  classical
  have hpos_spec := trkF1_posCut_spec (n := n) B
  have hphi_spec := trkF1_phiE_spec E
  have hen_cd := trkF1_energyCut_contDiff N ρ hρ n
  -- The position cutoff is one in a neighborhood.
  have h1 : ∀ᶠ y in 𝓝 z, trkF1_posCut (n := n) B y = 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with y hy
    exact hpos_spec.2.2.2 y (Metric.ball_subset_closedBall hy)
  -- The regularised energy stays below `E` in a neighborhood.
  have h2 : ∀ᶠ y in 𝓝 z, trkF1_energyCut N ρ y ≤ E := by
    have hcont : ContinuousAt (trkF1_energyCut N ρ) z := hen_cd.continuous.continuousAt
    filter_upwards [hcont.eventually (Iio_mem_nhds hz_energy)] with y hy
    exact hy.le
  -- All pair distances stay strictly above `2ρ` in a neighborhood.
  have hsep_ev : ∀ᶠ y in 𝓝 z, ∀ i j : Fin n, i ≠ j →
      2 * ρ < ‖(y i).1 - (y j).1‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      exact Filter.Eventually.of_forall fun y h => absurd rfl h
    · have hcont : ContinuousAt (fun y : Config n => ‖(y i).1 - (y j).1‖) z :=
        ((continuous_norm.comp ((continuous_fst.comp (continuous_apply i)).sub
          (continuous_fst.comp (continuous_apply j)))).continuousAt)
      exact (hcont.eventually (Ioi_mem_nhds (hz_sep i j hij))).mono fun y hy _ => hy
  have heq : trkF1_energyTest N ρ E B =ᶠ[𝓝 z] trkF1_energyReal N := by
    filter_upwards [h1, h2, hsep_ev] with y h1y h2y hsepy
    have hen_eq : trkF1_energyCut N ρ y = trkF1_energyReal N y :=
      trkF1_energyCut_eq_energyReal N ρ hρ (by
        intro i j hij
        exact (hsepy i j hij).le)
    have hynonneg : 0 ≤ trkF1_energyCut N ρ y := trkF1_energyCut_nonneg N ρ hρ y
    have hphi : trkF1_phiE E (trkF1_energyCut N ρ y) = trkF1_energyCut N ρ y :=
      hphi_spec.2.1 (trkF1_energyCut N ρ y) ⟨hynonneg, h2y⟩
    change trkF1_posCut (n := n) B y *
        trkF1_phiE E (trkF1_energyCut N ρ y) = trkF1_energyReal N y
    rw [h1y, one_mul, hphi, hen_eq]
  -- Local congruence of the generator.
  have hgen_eq : VPFPChaos.Dynkin.genK ν (trkF1_energyTest N ρ E B) z
      (trkF1_forceN N z)
      = VPFPChaos.Dynkin.genK ν (trkF1_energyReal N) z (trkF1_forceN N z) := by
    unfold VPFPChaos.Dynkin.genK
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxcont : Continuous (fun x : Pos =>
        Function.update z i (x, (z i).2)) := by fun_prop
    have hvcont : Continuous (fun v : Pos =>
        Function.update z i ((z i).1, v)) := by fun_prop
    have hxT : Tendsto (fun x : Pos => Function.update z i (x, (z i).2))
        (𝓝 (z i).1) (𝓝 z) := by
      simpa [Function.update_eq_self] using (hxcont.continuousAt (x := (z i).1)).tendsto
    have hvT : Tendsto (fun v : Pos => Function.update z i ((z i).1, v))
        (𝓝 (z i).2) (𝓝 z) := by
      simpa [Function.update_eq_self] using (hvcont.continuousAt (x := (z i).2)).tendsto
    have hxeq : (fun x : Pos => trkF1_energyTest N ρ E B
        (Function.update z i (x, (z i).2)))
        =ᶠ[𝓝 (z i).1] fun x : Pos => trkF1_energyReal N
          (Function.update z i (x, (z i).2)) :=
      heq.comp_tendsto hxT
    have hveq : (fun v : Pos => trkF1_energyTest N ρ E B
        (Function.update z i ((z i).1, v)))
        =ᶠ[𝓝 (z i).2] fun v : Pos => trkF1_energyReal N
          (Function.update z i ((z i).1, v)) :=
      heq.comp_tendsto hvT
    rw [hxeq.gradient_eq, hveq.gradient_eq,
      (InnerProductSpace.laplacian_congr_nhds hveq).eq_of_nhds]
  rw [hgen_eq]
  have hsepz : ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1 := by
    intro i j hij
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt (by linarith [hρ, hz_sep i j hij])))
  have hgen := trkF1_genK_energyReal N hN ν z hsepz
  rw [hgen]
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  positivity

end VPFPChaos.Tracking.F1
