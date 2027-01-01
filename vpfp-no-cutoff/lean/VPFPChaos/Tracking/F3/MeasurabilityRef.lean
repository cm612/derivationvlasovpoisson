module

public import VPFPChaos.Tracking.F3.Measurability
public import VPFPChaos.Tracking.RefData

/-!
# Block F3: measurable representatives under `RefData`

`F3/Measurability.lean` proves that under the F3 range assumptions every a.e. solution
of `trkF1_IsSolN` agrees with the canonical measurable solution of `F1.Canonical`, and
hence its time slices are a.e. measurable.  The only `IsData` fields used are `mass` and
`wiener`, both present in `trkP3_RefData`.  This file restates the two results for
`trkP3_RefData`.

Main declarations: `trkF3_canonical_eq_ae_ref`,
`trkF3_Z_slice_aemeasurable_ref`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Almost every solution agrees with the canonical measurable solution at all times in
`[0,T]` under the F3 range assumptions, for `RefData`. -/
lemma trkF3_canonical_eq_ae_ref
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z ω t = VPFPChaos.Tracking.F1.trkF1_Zcan
        (VPFPChaos.Tracking.F1.trkF1_scaledI N n (by omega : 0 < N)
          (trkF3_n_pos_of_lower hN hnlow) ν (trkF3_nu_pos_of_inRange hL0 hN hIn))
        ⟨T, hT.le⟩ (ω.1, ω.2) ⟨t, ht⟩ := by
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF3_n_pos_of_lower hN hnlow
  have hνpos : 0 < ν := trkF3_nu_pos_of_inRange hL0 hN hIn
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF3_initialMeasure_isProb hData.mass
  filter_upwards [hZ, VPFPChaos.Tracking.F1.trkF1_ae_noise_zero fIn W hData.wiener n]
    with ω hsol hw0
  intro t ht
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hsol' : trkF1_IsSolN N ν (Tnn : ℝ) ω.1 ω.2 (Z ω) := by
    change trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)
    exact hsol
  have h := VPFPChaos.Tracking.F1.trkF1_Zcan_eq_of_isSolN
    (N := N) (n := n) hNpos hnpos hνpos (Tnn := Tnn) hsol' hw0 t ht
  simpa [Tnn] using h

/-- Almost-everywhere measurability of a fixed time slice of any a.e. solution under the
F3 range assumptions, for `RefData`. -/
lemma trkF3_Z_slice_aemeasurable_ref
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config n × Noise n => Z ω t) (sampleLaw n fIn W) := by
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF3_n_pos_of_lower hN hnlow
  have hνpos : 0 < ν := trkF3_nu_pos_of_inRange hL0 hN hIn
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF3_initialMeasure_isProb hData.mass
  let I : Interaction := VPFPChaos.Tracking.F1.trkF1_scaledI N n hNpos hnpos ν hνpos
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hcan : AEMeasurable
      (fun ω : Config n × Noise n => VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ω ⟨t, ht⟩)
      (sampleLaw n fIn W) := by
    have h := VPFPChaos.Tracking.F1.trkF1_Zcan_aemeasurable
      (I := I) (n := n) (Tnn := Tnn)
      (μ := Measure.pi fun _ : Fin n => initialMeasure fIn) W hData.wiener ⟨t, ht⟩
    simpa only [sampleLaw, oneLaw] using h
  have hae := trkF3_canonical_eq_ae_ref hT hN hL0 hIn hnlow hData hZ
  refine hcan.congr ?_
  filter_upwards [hae] with ω hω
  exact (hω t ht).symm

end VPFPChaos.Tracking.F3
