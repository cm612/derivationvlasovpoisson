module

public import VPFPChaos.Tracking.S1.PosExistence
public import VPFPChaos.Tracking.S1.CollisionNull
public import VPFPChaos.Tracking.X2.MartingaleApp
public import VPFPChaos.Infra.ODE.Uniqueness

/-!
# X2: an arbitrary `Solves` trajectory equals the canonically chosen one a.e.

`Solves T ν fIn W Z` is an almost-everywhere statement.  On the full-measure
event where `T` is below the lifetime and the noise is zero at time `0`, any
particle solution `Z` on `[0,T]` agrees with Part C's chosen solution
`trkS1_posSol` by pathwise uniqueness.  Consequently all pathwise functionals of
`Z` (in particular `trkX2_D`) agree a.e. with those of the canonical solution,
which is the form in which the a.e.-invariant `lintegral` estimates apply.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos Tracking CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- Any solution of `Solves T ν fIn W` agrees on `[0,T]` a.e. with the canonical
solution `S1.trkS1_posSol`. -/
theorem trkX2_solves_ae_eq_posSol
    {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} (hN : 1 ≤ N)
    {Z : Config N × Noise N → ℝ → Config N}
    (hSol : Solves T ν fIn W Z) :
    ∀ᵐ ω ∂(sampleLaw N fIn W),
      ∀ t ∈ Icc (0 : ℝ) T, Z ω t = S1.trkS1_posSol (S1.wholeI ν hν)
        ⟨T, hT.le⟩ ω t := by
  have hprob : IsProbabilityMeasure (initialMeasure fIn) :=
    S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  let I := S1.wholeI ν hν
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hcf := S1.trkS1_pi_initialMeasure_collisionFree (fIn := fIn) N
  have hlife := S1.trkS1_ae_lifetime_pos T hT ν hν fIn W hD.wiener N hcf
  have hnoise := S1.trkS1_ae_noise_zero fIn W hD.wiener N
  filter_upwards [hSol, hlife, hnoise] with ω hIsSol hlt hw0
  have hnoiseAt : ∀ i : Fin N, noiseAt (ω.2 i) 0 = 0 := by
    intro i
    simpa [noiseAt] using hw0 i
  have hpartZ : IsParticleSol I ω.2 ω.1 Tnn (Z ω) :=
    (S1.trkS1_isSol_iff_isParticleSol ν hν hN Tnn ω.1 ω.2 (Z ω) hnoiseAt).mp hIsSol
  have hpos : S1.trkS1_posSol I Tnn ω = solOf I hlt := by
    unfold S1.trkS1_posSol
    exact dite_eq_left hlt
  intro t ht
  rw [hpos]
  exact isParticleSol_unique I hpartZ (solOf_spec I hlt) t ht

end VPFPChaos.Tracking.X2
