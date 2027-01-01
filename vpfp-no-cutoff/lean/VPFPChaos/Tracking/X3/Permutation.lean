module

public import VPFPChaos.Tracking.X3.Bridge
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# X3 support: permutation symmetry of the scaled particle system

The canonical positive-diffusivity solution of F1 is unique for each admissible
sample.  This module packages the relabelling action on configurations, noises
and samples, proves invariance of the `sampleLaw` product measure, and checks
that the scaled integral equations are equivariant under a relabelling of the
particle labels.

Main declarations: `trkX3_permConfig`, `trkX3_permSampleEquiv`,
`trkX3_measurePreserving_permSample`, `trkX3_forceN_perm`,
`trkX3_isSolN_perm`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface

/-- Relabel particles by a permutation of `Fin N`. -/
noncomputable def trkX3_permConfig {α : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Fin N → α) : Fin N → α :=
  fun i => z (σ i)

/-- Pointwise evaluation of a relabelled configuration. -/
lemma trkX3_permConfig_apply {α : Type*} {N : ℕ} (σ : Equiv.Perm (Fin N))
    (z : Fin N → α) (i : Fin N) : trkX3_permConfig σ z i = z (σ i) := rfl

/-- Reindex a sum over `univ.erase (σ i)` by `σ`. -/
lemma trkX3_sum_erase_perm {N : ℕ} {α : Type*} [AddCommMonoid α]
    (σ : Equiv.Perm (Fin N)) (f : Fin N → α) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase (σ i), f j = ∑ j ∈ Finset.univ.erase i, f (σ j) := by
  symm
  refine Finset.sum_equiv σ ?_ ?_
  · intro a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ha h => ha (σ.injective h), fun ha h => ha (by rw [h])⟩
  · intro a _; rfl

/-- The relabelling of configurations as a measurable equivalence. -/
noncomputable def trkX3_permEquiv (α : Type*) [MeasurableSpace α] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) : (Fin N → α) ≃ᵐ (Fin N → α) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin N => α) σ.symm

/-- Pointwise evaluation of `trkX3_permEquiv`. -/
lemma trkX3_permEquiv_apply {α : Type*} [MeasurableSpace α] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (x : Fin N → α) (i : Fin N) :
    trkX3_permEquiv α σ x i = x (σ i) := by
  simp [trkX3_permEquiv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk,
    Equiv.piCongrLeft]

/-- Relabelling of a full sample (initial configuration and noises). -/
noncomputable def trkX3_permSample {N : ℕ} (σ : Equiv.Perm (Fin N))
    (ω : Config N × Noise N) : Config N × Noise N :=
  (trkX3_permConfig σ ω.1, trkX3_permConfig σ ω.2)

/-- The relabelling of samples as a measurable equivalence. -/
noncomputable def trkX3_permSampleEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Config N × Noise N) ≃ᵐ (Config N × Noise N) :=
  (trkX3_permEquiv Phase σ).prodCongr (trkX3_permEquiv (C(ℝ≥0, Pos)) σ)

/-- Pointwise evaluation of `trkX3_permSampleEquiv` as a sample relabelling. -/
lemma trkX3_permSampleEquiv_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (ω : Config N × Noise N) :
    trkX3_permSampleEquiv σ ω = trkX3_permSample σ ω := by
  rcases ω with ⟨z, w⟩
  refine Prod.ext ?_ ?_
  · funext i
    exact trkX3_permEquiv_apply σ z i
  · funext i
    exact trkX3_permEquiv_apply (α := C(ℝ≥0, Pos)) σ w i

/-- The product law `sampleLaw` is invariant under particle relabelling. -/
lemma trkX3_measurePreserving_permSample
    {T C0 m κ ν : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ) (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (trkX3_permSampleEquiv (N := N) σ)
      (sampleLaw N fIn W) (sampleLaw N fIn W) := by
  have : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
  have : SigmaFinite (initialMeasure fIn) := by
    unfold initialMeasure
    infer_instance
  have : SigmaFinite W := inferInstance
  have hInit := measurePreserving_piCongrLeft
    (α := fun _ : Fin N => Phase) (μ := fun _ : Fin N => initialMeasure fIn)
    (f := σ.symm)
  have hW := measurePreserving_piCongrLeft
    (α := fun _ : Fin N => C(ℝ≥0, Pos)) (μ := fun _ : Fin N => W)
    (f := σ.symm)
  have hprod := hInit.prod hW
  rw [sampleLaw]
  change MeasurePreserving
    (Prod.map (⇑(trkX3_permEquiv Phase σ)) (⇑(trkX3_permEquiv (C(ℝ≥0, Pos)) σ)))
    ((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W))
    ((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W))
  exact hprod

/-- The scaled force is equivariant under particle relabelling. -/
lemma trkX3_forceN_perm {N n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Config n) (i : Fin n) :
    trkF1_forceN N (trkX3_permConfig σ z) i =
      trkX3_permConfig σ (trkF1_forceN N z) i := by
  unfold trkF1_forceN trkX3_permConfig
  congr 1
  exact (trkX3_sum_erase_perm σ (fun j => kC ((z (σ i)).1 - (z j).1)) i).symm

/-- The scaled integral equations are equivariant under particle relabelling. -/
lemma trkX3_isSolN_perm {N n : ℕ} {ν T : ℝ} {z0 : Config n} {w : Noise n}
    {Z : ℝ → Config n} (σ : Equiv.Perm (Fin n))
    (h : trkF1_IsSolN N ν T z0 w Z) :
    trkF1_IsSolN N ν T (trkX3_permConfig σ z0) (trkX3_permConfig σ w)
      (fun t => trkX3_permConfig σ (Z t)) where
  continuousOn := by
    have hc := h.continuousOn
    rw [continuousOn_pi] at hc ⊢
    intro i
    exact hc (σ i)
  noCollision := by
    intro t ht i j hij
    exact h.noCollision t ht (σ i) (σ j) (fun hEq => hij (σ.injective hEq))
  position := by
    intro t ht i
    have hpos := h.position t ht (σ i)
    calc (trkX3_permConfig σ (Z t) i).1 = (Z t (σ i)).1 := rfl
      _ = (z0 (σ i)).1 + ∫ s in (0 : ℝ)..t, (Z s (σ i)).2 := hpos
      _ = (trkX3_permConfig σ z0 i).1 + ∫ s in (0 : ℝ)..t, (trkX3_permConfig σ (Z s) i).2 := rfl
  velocity := by
    intro t ht i
    have hvel := h.velocity t ht (σ i)
    have hforce : ∫ s in (0 : ℝ)..t, trkF1_forceN N (trkX3_permConfig σ (Z s)) i =
        ∫ s in (0 : ℝ)..t, trkX3_permConfig σ (trkF1_forceN N (Z s)) i := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      exact trkX3_forceN_perm σ (Z s) i
    calc (trkX3_permConfig σ (Z t) i).2 = (Z t (σ i)).2 := rfl
      _ = (z0 (σ i)).2 + (∫ s in (0 : ℝ)..t, trkF1_forceN N (Z s) (σ i))
            + Real.sqrt (2 * ν) • noiseAt (w (σ i)) t := hvel
      _ = (trkX3_permConfig σ z0 i).2
            + (∫ s in (0 : ℝ)..t, trkX3_permConfig σ (trkF1_forceN N (Z s)) i)
            + Real.sqrt (2 * ν) • noiseAt (trkX3_permConfig σ w i) t := rfl
      _ = (trkX3_permConfig σ z0 i).2
            + (∫ s in (0 : ℝ)..t, trkF1_forceN N (trkX3_permConfig σ (Z s)) i)
            + Real.sqrt (2 * ν) • noiseAt (trkX3_permConfig σ w i) t := by rw [hforce]

end VPFPChaos.Tracking.X3
