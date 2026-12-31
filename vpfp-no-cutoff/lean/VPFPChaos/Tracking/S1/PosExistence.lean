module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.S1.Basic
public import VPFPChaos.Tracking.S1.CollisionNull
import VPFPChaos.Stops.Repulsion
import VPFPChaos.Infra.ODE.Measurability
import VPFPChaos.Infra.ODE.Uniqueness

/-!
# Block S1: positive-`ν` existence of solutions

For `ν > 0`, the frozen `IsSol` is the Part C `IsParticleSol` of the whole-space repulsive
interaction `wholeI ν hν` (`S1.Basic`).  Part C's repulsion non-explosion theorem
(`RepulsionNoExplosionPart`) gives `lifetime = ⊤` almost surely for a collision-free start
and a Wiener noise.  Combined with the a.e. collision-free initial configuration
(`S1.CollisionNull`), this yields a solution on `[0,T]` for almost every sample, hence the
positive-`ν` existence half of `ExistenceClaim`.

The measurable exhaustion by the separated regularized solution sets `SepSet` of
`Infra.ODE.Measurability` turns the almost-sure survival statement into an a.e. statement
over the product law, and the `IsSol`/`IsParticleSol` equivalence is `S1.Basic`'s
`solEquiv` with the interaction fixed to `wholeI ν hν`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A density with total mass `1` (the `IsData.mass` field) defines a probability measure
`initialMeasure fIn`. -/
theorem trkS1_isProbabilityMeasure_initialMeasure (fIn : Phase → ℝ)
    (hmass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1) :
    IsProbabilityMeasure (initialMeasure fIn) := by
  constructor
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simpa using hmass

/-- `IsParticleSol` is unchanged when the interaction is replaced by another with the same
geometry, diffusivity and kernel (only those three fields enter the definition). -/
theorem trkS1_isParticleSol_congr {I J : Interaction} {N : ℕ} {w : Noise N} {z0 : Config N}
    {T : ℝ≥0} {Z : ℝ → Config N}
    (hgeom : I.geom = J.geom) (hσ : I.σ = J.σ) (hK : I.K = J.K) :
    IsParticleSol I w z0 T Z ↔ IsParticleSol J w z0 T Z := by
  have hforce : ∀ (M : ℕ) (z : Config M) (i : Fin M),
      force I M z i = force J M z i := by
    intro M z i
    unfold force
    rw [hK]
  constructor
  · intro h
    refine ⟨h.continuousOn, h.start, ?_, ?_, h.position, ?_⟩
    · intro t ht
      rw [← hgeom]
      exact h.mem_collisionFree t ht
    · intro i
      simpa only [hforce] using h.intervalIntegrable_force i
    · intro i t ht
      simpa only [hforce, hσ] using h.velocity i t ht
  · intro h
    refine ⟨h.continuousOn, h.start, ?_, ?_, h.position, ?_⟩
    · intro t ht
      rw [hgeom]
      exact h.mem_collisionFree t ht
    · intro i
      simpa only [hforce] using h.intervalIntegrable_force i
    · intro i t ht
      simpa only [hforce, hσ] using h.velocity i t ht

/-- For `ν > 0`, `IsSol` with zero-initialised Wiener noise is exactly the Part C
`IsParticleSol` of the whole-space interaction `wholeI ν hν`, via `S1.Basic.solEquiv_proof`
and the fact that `IsParticleSol` only depends on `geom`, `σ` and `K`. -/
theorem trkS1_isSol_iff_isParticleSol (ν : ℝ) (hν : 0 < ν) {N : ℕ} (hN : 1 ≤ N)
    (T : ℝ≥0) (z0 : Config N) (w : Noise N) (Z : ℝ → Config N)
    (hw0 : ∀ i, noiseAt (w i) 0 = 0) :
    IsSol ν (T : ℝ) z0 w Z ↔ IsParticleSol (wholeI ν hν) w z0 T Z := by
  obtain ⟨J, hJgeom, -, hJσ, -, hJK, hJiff⟩ :=
    solEquiv_proof N hN ν hν T z0 w Z hw0
  have hcongr : IsParticleSol J w z0 T Z ↔
      IsParticleSol (wholeI ν hν) w z0 T Z :=
    trkS1_isParticleSol_congr
      (I := J) (J := wholeI ν hν)
      (by rw [hJgeom, (wholeI_spec ν hν).1])
      (by rw [hJσ, (wholeI_spec ν hν).2.2.1])
      (by rw [hJK, (wholeI_spec ν hν).2.2.2.2])
  exact hJiff.trans hcongr

/-- Almost every sample under `sampleLaw N fIn W` has zero initial velocity noise. -/
theorem trkS1_ae_coord_zero (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (N : ℕ) :
    ∀ᵐ p ∂(sampleLaw N fIn W), ∀ i : Fin N, p.2 i 0 = 0 := by
  have := hW.isProbabilityMeasure
  have h0 : ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), ∀ i : Fin N, w i 0 = 0 :=
    ae_all_iff.2 fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => W) i).ae (wiener_ae_zero hW)
  exact (Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi fun _ : Fin N => initialMeasure fIn)
    (ν := Measure.pi fun _ : Fin N => W)).ae h0

/-- Almost every sample under `sampleLaw N fIn W` has zero-initialised noise. -/
theorem trkS1_ae_noise_zero (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (N : ℕ) :
    ∀ᵐ p ∂(sampleLaw N fIn W), ∀ i : Fin N, noiseAt (p.2 i) 0 = 0 := by
  filter_upwards [trkS1_ae_coord_zero fIn W hW N] with p hp i
  simpa [noiseAt] using hp i

/-- Almost every sample under `sampleLaw N fIn W` survives to time `T`, for `ν > 0`: the
initial configuration is collision-free a.s. and Part C's repulsion non-explosion theorem
applies for each collision-free start. -/
theorem trkS1_ae_lifetime_pos (T : ℝ) (hT : 0 < T) (ν : ℝ) (hν : 0 < ν)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (N : ℕ)
    (hcf : (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0) :
    ∀ᵐ p ∂(sampleLaw N fIn W),
      ((NNReal.mk T hT.le : ℝ≥0) : ℝ≥0∞) < lifetime (wholeI ν hν) p.2 p.1 := by
  have := hW.isProbabilityMeasure
  let I := wholeI ν hν
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  have hcf' : ∀ᵐ z ∂μ, z ∈ collisionFree Geometry.whole N := by
    rw [ae_iff]
    change μ (collisionFree Geometry.whole N)ᶜ = 0
    simpa [μ] using hcf
  -- the measurable exhaustion by separated regularised solutions
  let E : Set (Config N × Noise N) := ⋃ n : ℕ, SepSet I N Tnn (sepRadius n)
  have hEm : MeasurableSet E := by
    refine MeasurableSet.iUnion fun n => ?_
    obtain ⟨L, hL⟩ := forceReg_lipschitz (N := N) I (sepRadius_pos n)
    exact measurableSet_sepSet I N Tnn hL
  -- `E` is attained almost surely: repulsion non-explosion + zero initialised noise
  have hEae : ∀ᵐ p ∂P, p ∈ E := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (μ := μ) (ν := Measure.pi fun _ : Fin N => W) hEm).mpr
    filter_upwards [hcf'] with z hz
    have hrep := VPFPChaos.Stops.repulsion_no_explosion I rfl N z hz W hW
    have h0 : ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), ∀ i : Fin N, w i 0 = 0 :=
      ae_all_iff.2 fun i =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => W) i).ae (wiener_ae_zero hW)
    filter_upwards [hrep, h0] with w hw hw0
    have hlt : (Tnn : ℝ≥0∞) < lifetime I w z := by
      rw [hw]
      exact ENNReal.coe_lt_top
    exact Set.mem_iUnion.mpr (exists_sepSet_of_lt I N Tnn (z, w) hw0 hlt)
  -- on zero-initialised noise, `E` implies survival
  have hEsub : ∀ p, p ∈ E → (∀ i : Fin N, p.2 i 0 = 0) →
      (Tnn : ℝ≥0∞) < lifetime I p.2 p.1 := by
    intro p hp h0
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    obtain ⟨L, hL⟩ := forceReg_lipschitz (N := N) I (sepRadius_pos n)
    have hstrict : ∀ t ∈ Icc (0 : ℝ) Tnn, ∀ i j : Fin N, i ≠ j →
        sepRadius n < perDist I
          ((regSol (Real.sqrt (2 * I.σ)) (forceReg I N (sepRadius n)) p.2 p.1 t i).1 -
           (regSol (Real.sqrt (2 * I.σ)) (forceReg I N (sepRadius n)) p.2 p.1 t j).1) := by
      intro t ht i j hij
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
      have h1 := (Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hk ⟨t, ht⟩) i) j) hij
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    exact lt_lifetime_of_sep I (sepRadius_pos n) hL h0 p.1 hstrict
  have hGae : ∀ᵐ p ∂P, ∀ i : Fin N, p.2 i 0 = 0 := trkS1_ae_coord_zero fIn W hW N
  filter_upwards [hEae, hGae] with p hpE hpG
  exact hEsub p hpE hpG

/-- The chosen solution on `[0,T]` when `T < lifetime`, and the constant zero path
otherwise. -/
noncomputable def trkS1_posSol {N : ℕ} (I : Interaction) (T : ℝ≥0)
    (p : Config N × Noise N) : ℝ → Config N :=
  if h : (T : ℝ≥0∞) < lifetime I p.2 p.1 then solOf I h else fun _ => 0

/-- Positive-`ν` existence from a.e. collision-free initial law. -/
theorem trkS1_exists_pos (T : ℝ) (hT : 0 < T) (ν : ℝ) (hν : 0 < ν)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (N : ℕ) (hN : 1 ≤ N)
    (hcf : (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0) :
    ∃ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z := by
  let I := wholeI ν hν
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  refine ⟨fun p => trkS1_posSol I Tnn p, ?_⟩
  filter_upwards [trkS1_ae_lifetime_pos T hT ν hν fIn W hW N hcf,
    trkS1_ae_noise_zero fIn W hW N] with p hlt hw0
  have hZ : trkS1_posSol I Tnn p = solOf I hlt := by
    unfold trkS1_posSol
    exact dite_eq_left hlt
  rw [hZ]
  exact (trkS1_isSol_iff_isParticleSol ν hν hN Tnn p.1 p.2 (solOf I hlt) hw0).mpr
    (solOf_spec I hlt)

/-- The positive-`ν` restriction of the existence half of `ExistenceClaim`. -/
theorem trkS1_existence_pos (T C₀ m κ ν : ℝ) (hT : 0 < T) (_hm : 3 < m)
    (_hκ : 0 < κ) (hν : 0 < ν) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (hD : IsData T C₀ m κ ν fIn W E γ)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z := by
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  exact trkS1_exists_pos T hT ν hν fIn W hD.wiener N hN
    (trkS1_pi_initialMeasure_collisionFree fIn N)

end VPFPChaos.Tracking.S1
