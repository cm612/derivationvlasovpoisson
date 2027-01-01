module

public import VPFPChaos.Tracking.F3.KaBound
public import VPFPChaos.Tracking.F1.Canonical
public import VPFPChaos.Tracking.F1.InitFacts
public import VPFPChaos.Tracking.S3.Holder

/-!
# Block F3: measurable representatives and time-slice measurability

Under the F3 range assumptions (`InRange L0 ν N` with `L0 > 0`, `N ≥ 2`, `n ≥ N - N^{1/3}`)
the diffusivity is positive and `n > 0`, so every a.e. solution of `trkF1_IsSolN` agrees
with the canonical measurable solution of `F1.Canonical`.  This makes time slices and the
stopping indicator measurable under `sampleLaw`, which is the input needed by the
survival Markov bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `InRange L0 ν N` with `L0 > 0` and `N ≥ 2` forces positive diffusivity. -/
lemma trkF3_nu_pos_of_inRange {L0 ν : ℝ} {N : ℕ} (_hL0 : 0 < L0) (hN : 2 ≤ N)
    (hIn : InRange L0 ν N) : 0 < ν := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpow : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hexp : 0 < Real.exp (L0 * (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ)) :=
    Real.exp_pos _
  exact lt_of_lt_of_le (mul_pos hpow hexp) hIn.1

/-- `N ≥ 2` forces `N^{1/3} < N`, hence the lower bound on `n` forces `n > 0`. -/
lemma trkF3_n_pos_of_lower {N n : ℕ} (hN : 2 ≤ N)
    (hn : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ)) : 0 < n := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hpowlt : (N : ℝ) ^ (1 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
  rw [Real.rpow_one] at hpowlt
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  exact_mod_cast hpos

/-- The initial one-particle measure is a probability measure from `IsData.mass`. -/
lemma trkF3_initialMeasure_isProb {fIn : Phase → ℝ}
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) :
    IsProbabilityMeasure (initialMeasure fIn) :=
  VPFPChaos.Tracking.F1.trkF1_initialMeasure_isProb hmass

/-- Almost every solution agrees with the canonical measurable solution at all times in
`[0,T]` under the F3 range assumptions. -/
lemma trkF3_canonical_eq_ae
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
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
F3 range assumptions. -/
lemma trkF3_Z_slice_aemeasurable
    {T C0 m κ ν L0 : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hData : IsData T C0 m κ ν fIn W E γ)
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
  have hae := trkF3_canonical_eq_ae hT hN hL0 hIn hnlow hData hZ
  refine hcan.congr ?_
  filter_upwards [hae] with ω hω
  exact (hω t ht).symm

end VPFPChaos.Tracking.F3
