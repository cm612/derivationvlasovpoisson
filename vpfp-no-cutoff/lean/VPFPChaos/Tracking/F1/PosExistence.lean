module

public import VPFPChaos.Tracking.F1.ScaledBasic
import VPFPChaos.Stops.Repulsion
import VPFPChaos.Infra.ODE.Measurability
import VPFPChaos.Infra.ODE.Uniqueness

/-!
# Block F1: positive-`ν` existence for the `1/N`-scaled subsystem

For `ν > 0`, `trkF1_IsSolN N ν` is the Part C `IsParticleSol` of the scaled interaction
`trkF1_scaledI N n hN hn ν hν`.  Part C's repulsion non-explosion theorem
(`repulsion_no_explosion`) gives `lifetime = ⊤` almost surely for a collision-free start,
and the a.e. collision-free initial configuration gives the existence conjunct.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Almost every sample of the `1/N`-scaled `n`-particle subsystem survives to time `T`,
for `ν > 0`. -/
theorem trkF1_ae_lifetime_pos (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 < T) (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (hcf : (Measure.pi fun _ : Fin n => initialMeasure fIn)
      (collisionFree Geometry.whole n)ᶜ = 0) :
    ∀ᵐ p ∂(sampleLaw n fIn W),
      ((NNReal.mk T hT.le : ℝ≥0) : ℝ≥0∞) <
        lifetime (trkF1_scaledI N n hN hn ν hν) p.2 p.1 := by
  have := hW.isProbabilityMeasure
  let I := trkF1_scaledI N n hN hn ν hν
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let μ : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  have hcf' : ∀ᵐ z ∂μ, z ∈ collisionFree Geometry.whole n := by
    rw [ae_iff]
    change μ (collisionFree Geometry.whole n)ᶜ = 0
    simpa [μ] using hcf
  let E : Set (Config n × Noise n) := ⋃ m : ℕ, SepSet I n Tnn (sepRadius m)
  have hEm : MeasurableSet E := by
    refine MeasurableSet.iUnion fun m => ?_
    obtain ⟨L, hL⟩ := forceReg_lipschitz (N := n) I (sepRadius_pos m)
    exact measurableSet_sepSet I n Tnn hL
  have hEae : ∀ᵐ p ∂P, p ∈ E := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (μ := μ) (ν := Measure.pi fun _ : Fin n => W) hEm).mpr
    filter_upwards [hcf'] with z hz
    have hrep := VPFPChaos.Stops.repulsion_no_explosion I rfl n z hz W hW
    have h0 : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => W), ∀ i : Fin n, w i 0 = 0 :=
      ae_all_iff.2 fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => W) i).ae (wiener_ae_zero hW)
    filter_upwards [hrep, h0] with w hw hw0
    have hlt : (Tnn : ℝ≥0∞) < lifetime I w z := by
      rw [hw]
      exact ENNReal.coe_lt_top
    exact Set.mem_iUnion.mpr (exists_sepSet_of_lt I n Tnn (z, w) hw0 hlt)
  have hEsub : ∀ p, p ∈ E → (∀ i : Fin n, p.2 i 0 = 0) →
      (Tnn : ℝ≥0∞) < lifetime I p.2 p.1 := by
    intro p hp h0
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
    obtain ⟨L, hL⟩ := forceReg_lipschitz (N := n) I (sepRadius_pos m)
    have hstrict : ∀ t ∈ Icc (0 : ℝ) Tnn, ∀ i j : Fin n, i ≠ j →
        sepRadius m < perDist I
          ((regSol (Real.sqrt (2 * I.σ)) (forceReg I n (sepRadius m)) p.2 p.1 t i).1 -
           (regSol (Real.sqrt (2 * I.σ)) (forceReg I n (sepRadius m)) p.2 p.1 t j).1) := by
      intro t ht i j hij
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
      have h1 := (Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hk ⟨t, ht⟩) i) j) hij
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    exact lt_lifetime_of_sep I (sepRadius_pos m) hL h0 p.1 hstrict
  have hGae : ∀ᵐ p ∂P, ∀ i : Fin n, p.2 i 0 = 0 := by
    have h0 : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => W), ∀ i : Fin n, w i 0 = 0 :=
      ae_all_iff.2 fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => W) i).ae (wiener_ae_zero hW)
    exact (Measure.quasiMeasurePreserving_snd
      (μ := μ) (ν := Measure.pi fun _ : Fin n => W)).ae h0
  filter_upwards [hEae, hGae] with p hpE hpG
  exact hEsub p hpE hpG

/-- The chosen solution on `[0,T]` when `T < lifetime`, and the constant zero path
otherwise. -/
noncomputable def trkF1_posSol {n : ℕ} (I : Interaction) (T : ℝ≥0)
    (p : Config n × Noise n) : ℝ → Config n :=
  if h : (T : ℝ≥0∞) < lifetime I p.2 p.1 then solOf I h else fun _ => 0

/-- Positive-`ν` existence for the `1/N`-scaled subsystem from a.e. collision-free initial
law. -/
theorem trkF1_exists_pos_of_collisionFree (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 < T) (fIn : Phase → ℝ)
    [IsProbabilityMeasure (initialMeasure fIn)] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W)
    (hcf : (Measure.pi fun _ : Fin n => initialMeasure fIn)
      (collisionFree Geometry.whole n)ᶜ = 0) :
    ∃ Z : Config n × Noise n → ℝ → Config n,
      ∀ᵐ ω ∂(sampleLaw n fIn W),
        trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
  let I := trkF1_scaledI N n hN hn ν hν
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  refine ⟨fun p => trkF1_posSol I Tnn p, ?_⟩
  have hGae : ∀ᵐ p ∂(sampleLaw n fIn W), ∀ i : Fin n, noiseAt (p.2 i) 0 = 0 :=
    trkF1_ae_noise_zero fIn W hW n
  filter_upwards [trkF1_ae_lifetime_pos N n hN hn ν hν T hT fIn W hW hcf, hGae]
    with p hlt hw0
  have hZ : trkF1_posSol I Tnn p = solOf I hlt := by
    unfold trkF1_posSol
    exact dite_eq_left hlt
  rw [hZ]
  exact (trkF1_isSolN_iff_isParticleSol N n hN hn ν hν Tnn p.1 p.2 (solOf I hlt) hw0).mpr
    (solOf_spec I hlt)

/-- Positive-`ν` existence for the `1/N`-scaled subsystem, with the initial probability
measure supplied by `IsData.mass`. -/
theorem trkF1_exists_pos_of_isData (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ν : ℝ)
    (hν : 0 < ν) (T : ℝ) (hT : 0 < T) {C₀ m κ : ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∃ Z : Config n × Noise n → ℝ → Config n,
      ∀ᵐ ω ∂(sampleLaw n fIn W),
        trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
  have : IsProbabilityMeasure (initialMeasure fIn) := by
    constructor
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using hD.mass
  exact trkF1_exists_pos_of_collisionFree N n hN hn ν hν T hT fIn W hD.wiener
    (VPFPChaos.Tracking.S1.trkS1_pi_initialMeasure_collisionFree fIn n)

end VPFPChaos.Tracking.F1
