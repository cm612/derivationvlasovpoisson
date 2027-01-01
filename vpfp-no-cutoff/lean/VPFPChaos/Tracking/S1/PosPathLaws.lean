module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.S1.Basic
public import VPFPChaos.Tracking.S1.CollisionNull
public import VPFPChaos.Tracking.S1.PathMeasurable
public import VPFPChaos.Tracking.S1.PosExistence
import VPFPChaos.Infra.ODE.Measurability
import VPFPChaos.Infra.ODE.Uniqueness

/-!
# Block S1: path laws for positive `ν`

For a solution `Z` of `eq:sde` on `[0,T]` (positive diffusivity `ν`), the particle path laws
of `ArePathLaws` are built from Part C's measurable `pathMap`: on the a.e. survival event it
is the unique particle solution, so any solution `Z` agrees with it a.e., and extracting the
continuous path from the cemetery sum gives an a.e. measurable selection
`G : Config N × Noise N → Fin k → Path T`.

The reference path law `g : Phase × C(ℝ≥0, Pos) → Path T` comes from the a.e. measurable
path selection of `S1.PathMeasurable` applied to the reference process `γ` of `IsData`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Extraction of the continuous path from the cemetery sum `CemPath`, sending the cemetery
to the constant zero path. -/
noncomputable def trkS1_cemToPath (T : ℝ) (hT : 0 ≤ T) :
    CemPath (⟨T, hT⟩ : ℝ≥0) → Path T
  | Sum.inl c => c
  | Sum.inr _ => ContinuousMap.const (Icc (0 : ℝ) T) (0 : Phase)

/-- The cemetery extraction is measurable. -/
theorem trkS1_measurable_cemToPath (T : ℝ) (hT : 0 ≤ T) :
    Measurable (trkS1_cemToPath T hT) := by
  unfold trkS1_cemToPath
  exact measurable_id.sumElim measurable_const

/-- The reference process `γ` of `IsData` admits an a.e. measurable path selection on `[0,T]`
agreeing with `γ` on `[0,T]` almost everywhere. -/
theorem trkS1_reference_path (T : ℝ) (hT : 0 < T)
    {C₀ m κ ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∃ g : Phase × C(ℝ≥0, Pos) → Path T,
      AEMeasurable g (oneLaw fIn W) ∧
        ∀ᵐ p ∂(oneLaw fIn W), ∀ t : Icc (0 : ℝ) T, g p t = γ p t := by
  have hcont : ∀ᵐ p ∂(oneLaw fIn W), ContinuousOn (γ p) (Icc (0 : ℝ) T) := by
    filter_upwards [hD.solves] with p hp
    exact hp.continuousOn
  exact trkS1_aemeasurable_path_of hT γ hcont hD.aemeasurable

/-- For positive `ν`, every solution `Z` of `eq:sde` on `[0,T]` and every `k ≤ N` has path
laws `ArePathLaws`: the particle paths are selected a.e. measurably from Part C's `pathMap`
(which agrees with `Z` a.e. by uniqueness), and the reference path is selected from `γ` by
`S1.PathMeasurable`. -/
theorem trkS1_arePathLaws_pos (T C₀ m κ ν : ℝ) (hT : 0 < T)
    (_hm : 3 < m) (_hκ : 0 < κ) (hν : 0 < ν)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hD : IsData T C₀ m κ ν fIn W E γ) (N : ℕ) (hN : 1 ≤ N)
    (hcf : (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (collisionFree Geometry.whole N)ᶜ = 0)
    (Z : Config N × Noise N → ℝ → Config N) (hZ : Solves T ν fIn W Z)
    (k : ℕ) (hk : k ≤ N) :
    ∃ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ := by
  let I := wholeI ν hν
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let Gfun : Config N × Noise N → Fin N → CemPath Tnn :=
    fun p => pathMap I Tnn p.1 p.2
  have hGfun : AEMeasurable Gfun (sampleLaw N fIn W) :=
    pathMap_aemeasurable_of I Tnn
      (Measure.pi fun _ : Fin N => initialMeasure fIn) W hD.wiener
  let G : Config N × Noise N → Fin k → Path T :=
    fun p i => trkS1_cemToPath T hT.le (Gfun p (Fin.castLE hk i))
  have hpost : Measurable fun q : Fin N → CemPath Tnn =>
      fun i : Fin k => trkS1_cemToPath T hT.le (q (Fin.castLE hk i)) := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (trkS1_measurable_cemToPath T hT.le).comp
      (measurable_pi_apply (Fin.castLE hk i))
  have hG : AEMeasurable G (sampleLaw N fIn W) := by
    have := hpost.comp_aemeasurable hGfun
    simpa [G, Function.comp_def] using this
  have hagree : ∀ᵐ p ∂(sampleLaw N fIn W),
      ∀ (i : Fin k) (t : Icc (0 : ℝ) T), G p i t = Z p t (Fin.castLE hk i) := by
    filter_upwards [hZ, trkS1_ae_lifetime_pos T hT ν hν fIn W hD.wiener N hcf,
      trkS1_ae_noise_zero fIn W hD.wiener N] with p hSol hlt hw0
    have hpSol : IsParticleSol I p.2 p.1 Tnn (Z p) :=
      (trkS1_isSol_iff_isParticleSol (N := N) ν hν hN Tnn p.1 p.2 (Z p) hw0).mp hSol
    have hsol : IsParticleSol I p.2 p.1 Tnn (solOf I hlt) := solOf_spec I hlt
    have huniq := isParticleSol_unique I hpSol hsol
    have hltT : (Tnn : ℝ≥0∞) < lifetime I p.2 p.1 := hlt
    have hpm : pathMap I Tnn p.1 p.2 =
        fun i => (Sum.inl (⟨fun s : Icc (0 : ℝ) Tnn =>
            solOf I hlt (s : ℝ) i,
          continuousOn_pi.mp (solOf_spec I hlt).continuousOn i |>.domRestrict⟩ :
            C(Icc (0 : ℝ) (Tnn : ℝ), Phase)) : CemPath Tnn) := by
      unfold pathMap
      exact dite_eq_left hltT
    intro i t
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) (Tnn : ℝ) := t.2
    have h1 := congrFun (huniq (t : ℝ) ht) (Fin.castLE hk i)
    have h2 : G p i t = solOf I hlt (t : ℝ) (Fin.castLE hk i) := by
      simp only [G, Gfun, trkS1_cemToPath, hpm]
      rfl
    exact h2.trans h1.symm
  obtain ⟨g, hgAe, hgeq⟩ := trkS1_reference_path T hT hD
  refine ⟨(sampleLaw N fIn W).map G, (oneLaw fIn W).map g, ?_⟩
  exact ⟨⟨G, hG, hagree, rfl⟩, ⟨g, hgAe, hgeq, rfl⟩⟩

/-- The positive-`ν` component of `ExistenceClaim`: existence of solutions without
collisions for almost every sample, and the path laws for every such solution. -/
theorem trkS1_existenceClaim_pos :
    ∀ (T C₀ m κ ν : ℝ), 0 < T → 3 < m → 0 < κ → 0 < ν →
    ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ → ∀ N : ℕ, 1 ≤ N →
      (∃ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z) ∧
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∀ (k : ℕ) (hk : k ≤ N), ∃ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ := by
  intro T C₀ m κ ν hT hm hκ hν fIn W E γ hD N hN
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hcf := trkS1_pi_initialMeasure_collisionFree fIn N
  refine ⟨trkS1_exists_pos T hT ν hν fIn W hD.wiener N hN hcf,
    fun Z hZ k hk => ?_⟩
  exact trkS1_arePathLaws_pos T C₀ m κ ν hT hm hκ hν fIn W E γ hD N hN hcf Z hZ k hk

end VPFPChaos.Tracking.S1
