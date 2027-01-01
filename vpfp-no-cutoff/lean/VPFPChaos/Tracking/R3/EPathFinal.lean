module

public import VPFPChaos.Tracking.R3.FixedSample

/-!
# Block R3: the pathwise estimate `trkR3Epath`

This file assembles the frozen interface conjunct `trkR3Epath` from the fixed-sample
bound and the deterministic averaging estimate of block R1.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

set_option maxHeartbeats 800000 in
/-- **Block R3, first conjunct**: the pathwise estimate `trkR3Epath` of the frozen interface. -/
theorem trkR3Epath_exact : trkR3Epath := by
  intro T C0 m κ hT hm hκ φ hφ M M0 hM hM0 b hb
  refine ⟨2 * b + 2, by linarith, by linarith, ?_⟩
  intro p hp1 hp2
  -- The deterministic averaging constant from R1 with Lipschitz constant `max C0 0`.
  obtain ⟨K, hKpos, hK⟩ :=
    VPFPChaos.Tracking.R1.trkR1Sample_exact (φ := φ) hφ (M := M) hM
      (p := p) (D := max C0 0) hp1 hp2 (le_max_right C0 0)
  let Cfinal : ℝ := (1 + T) * K * Real.exp (K * (1 + T) * T)
  have hCfinal_pos : 0 < Cfinal := by
    dsimp [Cfinal]
    have h1 : 0 < 1 + T := by linarith
    positivity
  refine ⟨Cfinal, hCfinal_pos, ?_⟩
  intro N ν hN hRange fIn W E γ hD Z hSol
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hp0 : 0 < p := by linarith
  haveI hInit : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI hW : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hLaw : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  filter_upwards [hSol, trkR3_ae_isRef_all hD N,
    trkR3_ae_Bp_aemeasurable (hD := hD) (hφ := hφ) (hM := hM) (hp := hp0)
      (hN := hN) (Z := Z) hSol] with ω hsol href hBae
  have hsol' : IsSol ν T ω.1 ω.2 (Z ω) := hsol
  have hBaeIoc : AEMeasurable (fun t => trkR2Bp φ M p fIn W γ Z t ω)
      (volume.restrict (Ioc (0 : ℝ) T)) :=
    hBae.mono_measure (Measure.restrict_mono_set volume Ioc_subset_Icc_self)
  have hSample : ∀ t ∈ Icc (0 : ℝ) T,
      avgNorm p (fun i => ENNReal.ofReal (trkR3_gdiff T E Z γ ω i t)) ≤
        ENNReal.ofReal K *
          (avgNorm p (fun i => ENNReal.ofReal
              ‖(Z ω t i).1 - (γ (ω.1 i, ω.2 i) t).1‖) +
            trkR2Bp φ M p fIn W γ Z t ω) := by
    intro t ht
    have hρ : IsProbabilityMeasure (trkR2Rho fIn W γ t) := by
      unfold trkR2Rho
      infer_instance
    have hElip : ∀ x y : Pos, ‖E t x - E t y‖ ≤ (max C0 0) * ‖x - y‖ := by
      intro x y
      exact le_trans (hD.field_lip t ht x y)
        (mul_le_mul_of_nonneg_right (le_max_left C0 0) (norm_nonneg _))
    have hEdef : ∀ x : Pos,
        ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
            (trkR2Rho fIn W γ t) x - E t x‖ ≤ (max C0 0) * trkR1Ell N := by
      intro x
      exact le_trans (trkR3_defect_bound hD hφ hN t ht x)
        (mul_le_mul_of_nonneg_right (le_max_left C0 0) hℓpos.le)
    have hR := hK N hN1 (trkR2X Z ω t) (trkR2Y γ ω t) (E t)
      (trkR2Rho fIn W γ t) hρ hElip hEdef
    have hLfun : (fun i : Fin N => ENNReal.ofReal (trkR3_gdiff T E Z γ ω i t)) =
        fun i : Fin N => ENNReal.ofReal
          ‖forceC N (fun j => (trkR2X Z ω t j, (0 : Pos))) i -
            E t (trkR2Y γ ω t i)‖ := by
      funext i
      have hpgi := trkR3_gdiff_props hT hD hsol' href i
      have heq := hpgi.2.2.2 t ht
      have hforce : forceC N (Z ω t) i =
          forceC N (fun j => (trkR2X Z ω t j, (0 : Pos))) i := by
        apply trkL_forceC_congr
        intro j
        rfl
      rw [heq, hforce]
      rfl
    calc avgNorm p (fun i : Fin N => ENNReal.ofReal (trkR3_gdiff T E Z γ ω i t))
        = avgNorm p (fun i : Fin N => ENNReal.ofReal
            ‖forceC N (fun j => (trkR2X Z ω t j, (0 : Pos))) i -
              E t (trkR2Y γ ω t i)‖) := by rw [hLfun]
      _ ≤ ENNReal.ofReal K *
            (avgNorm p (fun i : Fin N =>
                ENNReal.ofReal ‖trkR2X Z ω t i - trkR2Y γ ω t i‖) +
              trkR1B φ M p N (trkR2X Z ω t) (trkR2Y γ ω t)
                (trkR2Rho fIn W γ t)) := hR
      _ = ENNReal.ofReal K *
            (avgNorm p (fun i : Fin N => ENNReal.ofReal
                ‖(Z ω t i).1 - (γ (ω.1 i, ω.2 i) t).1‖) +
              trkR2Bp φ M p fIn W γ Z t ω) := by
          simp [trkR2X, trkR2Y, trkR2Bp]
  exact trkR3_fixed_sample_bound hT hD φ hφ M hM hN hp1.le hp2 hsol' href hKpos hSample hBaeIoc

end VPFPChaos.Tracking.R3
