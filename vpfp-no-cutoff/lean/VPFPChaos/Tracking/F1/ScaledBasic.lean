module

public import VPFPChaos.Tracking.Interface.F1
public import VPFPChaos.Tracking.S1.Basic
public import VPFPChaos.Tracking.S1.CollisionNull
import VPFPChaos.Stops.Repulsion
import VPFPChaos.Infra.ODE.Measurability
import VPFPChaos.Infra.ODE.Uniqueness

/-!
# Block F1: the `1/N`-scaled subsystem and its identification with a Part C interaction

For `n ≤ N`, the subsystem force `trkF1_forceN N` is the Part C force of the whole-space
repulsive interaction with strength `c = n/N` and kernel `(n/N) kC`, on `n` particles.
This file records that identification, the equivalence between `trkF1_IsSolN` and
`IsParticleSol` on zero-initialised Wiens, and the two almost-sure facts about
`sampleLaw n fIn W`: zero initial noise and collision-free initial configurations.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The whole-space repulsive interaction with strength `n/N`, diffusivity `ν`, on `n`
particles.  Its kernel is `(n/N) kC`, so `force` on `n` particles is `trkF1_forceN N`. -/
noncomputable def trkF1_scaledI (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) :
    Interaction :=
  wholeInteraction ((n : ℝ) / (N : ℝ)) ν 1
    (by
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity)
    hν (Or.inl rfl)

/-- The kernel of the scaled interaction is `(n/N) kC`. -/
theorem trkF1_scaledI_K (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) :
    (trkF1_scaledI N n hN hn ν hν).K = fun x : Pos => ((n : ℝ) / (N : ℝ)) • kC x := by
  funext x
  ext i
  simp [trkF1_scaledI, wholeInteraction, kC, div_eq_mul_inv, mul_smul]

/-- On `n` particles, the force of the scaled interaction is `trkF1_forceN N`. -/
theorem trkF1_scaledI_force (N n : ℕ) (hN : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (z : Config n) (i : Fin n) :
    force (trkF1_scaledI N n hN hn ν hν) n z i = trkF1_forceN N z i := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  unfold force trkF1_forceN
  rw [trkF1_scaledI_K N n hN hn ν hν]
  have hrew : (∑ j ∈ Finset.univ.erase i, ((n : ℝ) / (N : ℝ)) • kC ((z i).1 - (z j).1))
      = ((n : ℝ) / (N : ℝ)) • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1) := by
    rw [Finset.smul_sum]
  rw [hrew, smul_smul]
  have hcoef : ((n : ℝ)⁻¹ * ((n : ℝ) / (N : ℝ))) = (N : ℝ)⁻¹ := by
    field_simp [hNr]
  rw [hcoef]

/-- `trkF1_IsSolN` is the Part C `IsParticleSol` of the scaled interaction, on
zero-initialised noise. -/
theorem trkF1_isSolN_iff_isParticleSol (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ≥0) (z0 : Config n) (w : Noise n) (Z : ℝ → Config n)
    (hw0 : ∀ i, noiseAt (w i) 0 = 0) :
    trkF1_IsSolN N ν (T : ℝ) z0 w Z ↔
      IsParticleSol (trkF1_scaledI N n hN hn ν hν) w z0 T Z := by
  let I := trkF1_scaledI N n hN hn ν hν
  have hforce : ∀ (z : Config n) (i : Fin n), force I n z i = trkF1_forceN N z i :=
    fun z i => trkF1_scaledI_force N n hN hn ν hν z i
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
  constructor
  · intro h
    have hstart : Z 0 = z0 := by
      funext i
      have hp := h.position 0 ⟨le_rfl, hT0⟩ i
      have hv := h.velocity 0 ⟨le_rfl, hT0⟩ i
      simp only [intervalIntegral.integral_same, add_zero] at hp hv
      rw [hw0 i] at hv
      simp only [smul_zero, add_zero] at hv
      exact Prod.ext hp hv
    refine ⟨h.continuousOn, hstart, ?_, ?_, ?_, ?_⟩
    · intro t ht i j hij
      rw [show I.geom = Geometry.whole from rfl]
      simp only [Geometry.periods, mem_singleton_iff]
      exact sub_ne_zero.mpr (h.noCollision t ht i j hij)
    · intro i
      have hcont : ContinuousOn (fun s => force I n (Z s) i) (Icc (0 : ℝ) (T : ℝ)) := by
        have hF : ContinuousOn (fun z : Config n => force I n z i)
            (collisionFree I.geom n) :=
          (continuous_apply i).comp_continuousOn (force_contDiffOn I n).continuousOn
        refine hF.comp h.continuousOn fun t ht => ?_
        rw [show I.geom = Geometry.whole from rfl]
        intro a b hab
        simp only [Geometry.periods, mem_singleton_iff]
        exact sub_ne_zero.mpr (h.noCollision t ht a b hab)
      exact hcont.intervalIntegrable_of_Icc hT0
    · intro i t ht
      simpa using h.position t ht i
    · intro i t ht
      have hv := h.velocity t ht i
      have hfun : (fun s => force I n (Z s) i) = fun s => trkF1_forceN N (Z s) i := by
        funext s
        exact hforce (Z s) i
      have hσ : I.σ = ν := rfl
      rw [hfun, hσ]
      exact hv
  · intro h
    refine ⟨h.continuousOn, ?_, fun t ht i => h.position i t ht, ?_⟩
    · intro t ht i j hij
      have hmem := h.mem_collisionFree t ht i j hij
      rw [show I.geom = Geometry.whole from rfl] at hmem
      simpa only [Geometry.periods, mem_singleton_iff, sub_eq_zero] using hmem
    · intro t ht i
      have hv := h.velocity i t ht
      have hfun : (fun s => force I n (Z s) i) = fun s => trkF1_forceN N (Z s) i := by
        funext s
        exact hforce (Z s) i
      have hσ : I.σ = ν := rfl
      rw [hfun, hσ] at hv
      exact hv

/-- `sampleLaw n fIn W` has zero initial velocity noise almost surely. -/
theorem trkF1_ae_noise_zero (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (n : ℕ) :
    ∀ᵐ p ∂(sampleLaw n fIn W), ∀ i : Fin n, noiseAt (p.2 i) 0 = 0 := by
  have := hW.isProbabilityMeasure
  have h0 : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => W), ∀ i : Fin n, w i 0 = 0 :=
    ae_all_iff.2 fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => W) i).ae (wiener_ae_zero hW)
  have h1 : ∀ᵐ p ∂(sampleLaw n fIn W), ∀ i : Fin n, p.2 i 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd
      (μ := Measure.pi fun _ : Fin n => initialMeasure fIn)
      (ν := Measure.pi fun _ : Fin n => W)).ae h0
  filter_upwards [h1] with p hp i
  simpa [noiseAt] using hp i

/-- Almost every `n`-particle initial configuration under `sampleLaw n fIn W` is
collision-free in the whole space. -/
theorem trkF1_ae_collisionFree (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure W] (n : ℕ) :
    ∀ᵐ p ∂(sampleLaw n fIn W), p.1 ∈ collisionFree Geometry.whole n := by
  have hcf := VPFPChaos.Tracking.S1.trkS1_pi_initialMeasure_collisionFree fIn n
  have h0 : ∀ᵐ z ∂(Measure.pi fun _ : Fin n => initialMeasure fIn),
      z ∈ collisionFree Geometry.whole n := by
    rw [ae_iff]
    exact hcf
  exact (Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi fun _ : Fin n => initialMeasure fIn)
    (ν := Measure.pi fun _ : Fin n => W)).ae h0

end VPFPChaos.Tracking.F1
