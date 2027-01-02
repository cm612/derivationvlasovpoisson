module

public import VPFPChaos.Tracking.H4.H4InitialTransfer
public import VPFPChaos.Tracking.H3.Close.FiniteBase
public import VPFPChaos.Tracking.X3.Permutation
public import VPFPChaos.Tracking.F1.Canonical
public import VPFPChaos.Tracking.F1.ScaledBasic

/-!
# Almost sure relabelling covariance of the H4 solutions

For a solution `Z` of `trkH4_IsSolN` almost surely, relabelling the sample by a permutation
`σ` of the particles gives `Z (σ ω) t = σ (Z ω t)` for `t ∈ [0,T]` almost surely. The proof is
uniqueness of solutions (`trkF1_Zcan_eq_of_isSolN`) applied to the two solutions with the same
relabelled initial data, and it needs only `0 < ν` and `IsWienerMeasure W`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3 VPFPChaos.Tracking.F1 VPFPChaos.Tracking.H4
open scoped NNReal ENNReal

/-- The H4 and F1 solution predicates agree. -/
theorem trkH4b_isSolN_iff_f1 {N : ℕ} {ν T : ℝ} {n : ℕ} {z0 : Config n} {w : Noise n}
    {Z : ℝ → Config n} :
    trkH4_IsSolN N ν T z0 w Z ↔ trkF1_IsSolN N ν T z0 w Z :=
  (trkH4_IsSolN_iff_trkH3_IsSolN N ν T z0 w Z).trans VPFPChaos.Tracking.H3Close.trkH3Fin_isSolN_iff_f1

/-- The product law is invariant under particle relabelling (only `IsWienerMeasure` is used). -/
theorem trkH4b_measurePreserving {n : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (trkX3_permSampleEquiv (N := n) σ)
      (sampleLaw n fIn W) (sampleLaw n fIn W) := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have : SigmaFinite (initialMeasure fIn) := by
    unfold initialMeasure
    infer_instance
  have : SigmaFinite W := inferInstance
  have hInit := measurePreserving_piCongrLeft
    (α := fun _ : Fin n => Phase) (μ := fun _ : Fin n => initialMeasure fIn) (f := σ.symm)
  have hW' := measurePreserving_piCongrLeft
    (α := fun _ : Fin n => C(ℝ≥0, Pos)) (μ := fun _ : Fin n => W) (f := σ.symm)
  have hprod := hInit.prod hW'
  rw [sampleLaw]
  change MeasurePreserving
    (Prod.map (⇑(trkX3_permEquiv Phase σ)) (⇑(trkX3_permEquiv (C(ℝ≥0, Pos)) σ)))
    ((Measure.pi fun _ : Fin n => initialMeasure fIn).prod (Measure.pi fun _ : Fin n => W))
    ((Measure.pi fun _ : Fin n => initialMeasure fIn).prod (Measure.pi fun _ : Fin n => W))
  exact hprod

/-- Almost surely, relabelling the sample relabels the path: `Z (σ ω) t = σ (Z ω t)` on `[0,T]`. -/
theorem trkH4b_perm_ae {N n : ℕ} {ν T : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)] (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (hT : 0 ≤ T) (hW : IsWienerMeasure W)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t ∈ Icc (0 : ℝ) T,
      Z (trkX3_permSample σ ω) t = trkX3_permConfig σ (Z ω t) := by
  obtain ⟨Tnn, rfl⟩ : ∃ Tnn : NNReal, (Tnn : ℝ) = T := ⟨T.toNNReal, Real.coe_toNNReal T hT⟩
  have hZ1 : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν (Tnn : ℝ) ω.1 ω.2 (Z ω) :=
    hZ.mono fun ω h => trkH4b_isSolN_iff_f1.mp h
  have hnoise := trkF1_ae_noise_zero fIn W hW n
  have hmp := trkH4b_measurePreserving (n := n) (fIn := fIn) hW σ
  have hA : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν (Tnn : ℝ)
      (trkX3_permSample σ ω).1 (trkX3_permSample σ ω).2 (Z (trkX3_permSample σ ω)) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hZ1] with ω h
    simpa only [trkX3_permSampleEquiv_apply] using h
  filter_upwards [hZ1, hnoise, hA] with ω h1 h2 h3
  intro t ht
  have hw0 : ∀ i, noiseAt ((trkX3_permSample σ ω).2 i) 0 = 0 := fun i => h2 (σ i)
  have e1 := trkF1_Zcan_eq_of_isSolN hN hn hν h3 hw0 t ht
  have hY := trkX3_isSolN_perm σ h1
  have hw0' : ∀ i, noiseAt (trkX3_permConfig σ ω.2 i) 0 = 0 := fun i => h2 (σ i)
  have e2 := trkF1_Zcan_eq_of_isSolN hN hn hν hY hw0' t ht
  exact e1.trans e2.symm

end VPFPChaos.Tracking.H4.Close
