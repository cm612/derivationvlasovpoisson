module

public import VPFPChaos.Tracking.R2.R2Basic
public import VPFPChaos.Tracking.Kit.KitMisc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Block R2: the law of the reference configuration at a fixed time

For an `IsData` datum and `t ∈ [0,T]`, the reference positions
`Y_i(t) = (γ (ω.1 i, ω.2 i) t).1` of the `N` particles are i.i.d. with law
`trkR2Rho fIn W γ t`.  This is the independence input used for the reference
half of `eq:stars` (`VPFP-tracking.tex` lines 686--688).
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal BigOperators

open VPFPChaos.Tracking.Interface

/-- Joint statement: the reference configuration map is a.e. measurable and its
law under `sampleLaw` is the `N`-fold product of `trkR2Rho`. -/
private lemma trkR2_ref_ae_and_law {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config N × Noise N => fun i : Fin N =>
        (γ (ω.1 i, ω.2 i) t).1) (sampleLaw N fIn W) ∧
      (sampleLaw N fIn W).map
        (fun ω : Config N × Noise N => fun i : Fin N => (γ (ω.1 i, ω.2 i) t).1) =
      Measure.pi fun _ : Fin N => trkR2Rho fIn W γ t := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Phase (C(ℝ≥0, Pos)) (Fin N)
  have hOne : IsProbabilityMeasure (oneLaw fIn W) :=
    trkKit_oneLaw_isProbability_of_isData hD
  have hSample : IsProbabilityMeasure (sampleLaw N fIn W) :=
    trkKit_sampleLaw_isProbability_of_isData hD N
  have : IsProbabilityMeasure (oneLaw fIn W) := hOne
  have : IsProbabilityMeasure (sampleLaw N fIn W) := hSample
  have hSigInit : SigmaFinite (initialMeasure fIn) := by
    unfold initialMeasure
    infer_instance
  have hSigW : SigmaFinite W := by
    have hfin : IsFiniteMeasure W :=
      ⟨by rw [hD.wiener.isProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩
    exact (inferInstance : SigmaFinite W)
  -- `sampleLaw` is the image of the `N`-fold product of `oneLaw` under `e`
  have hMP : MeasurePreserving (e : (Fin N → Phase × C(ℝ≥0, Pos)) →
        (Fin N → Phase) × (Fin N → C(ℝ≥0, Pos)))
      (Measure.pi fun _ : Fin N => oneLaw fIn W) (sampleLaw N fIn W) := by
    have h := measurePreserving_arrowProdEquivProdArrow (Phase) (C(ℝ≥0, Pos)) (Fin N)
      (fun _ : Fin N => initialMeasure fIn) (fun _ : Fin N => W)
    simpa [e, oneLaw, sampleLaw] using h
  -- pointwise coordinate map `f`
  let f : Phase × C(ℝ≥0, Pos) → Pos := fun p => (γ p t).1
  have hf_ae : AEMeasurable f (oneLaw fIn W) := by
    have hγ : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => γ p t) (oneLaw fIn W) :=
      hD.aemeasurable t ht
    exact measurable_fst.comp_aemeasurable hγ
  -- the coordinatewise map on configurations
  let F : (Fin N → Phase × C(ℝ≥0, Pos)) → (Fin N → Pos) := fun g i => f (g i)
  -- the map on `Config N × Noise N`
  let G : Config N × Noise N → (Fin N → Pos) :=
    fun ω i => (γ (ω.1 i, ω.2 i) t).1
  have hG_ae : AEMeasurable G (sampleLaw N fIn W) := by
    rw [aemeasurable_pi_iff]
    intro i
    -- the `i`-th pair projection is quasi-measure-preserving to `oneLaw`
    have hcoord_mp : MeasurePreserving
        (fun ω : Config N × Noise N => (ω.1 i, ω.2 i))
        (sampleLaw N fIn W) (oneLaw fIn W) := by
      have h1 : MeasurePreserving
          (Function.eval i)
          (Measure.pi fun _ : Fin N => oneLaw fIn W) (oneLaw fIn W) :=
        measurePreserving_eval (fun _ : Fin N => oneLaw fIn W) i
      have hcomp := h1.comp hMP.symm
      have hfun : ((fun g : Fin N → Phase × C(ℝ≥0, Pos) => g i) ∘
          (e.symm : Config N × Noise N → (Fin N → Phase × C(ℝ≥0, Pos)))) =
          fun ω : Config N × Noise N => (ω.1 i, ω.2 i) := by
        funext ω
        simp [e, MeasurableEquiv.arrowProdEquivProdArrow]
      rw [hfun] at hcomp
      exact hcomp
    exact hf_ae.comp_quasiMeasurePreserving hcoord_mp.quasiMeasurePreserving
  -- identify `G` with the coordinatewise `F` after `e`
  have hGe : G ∘ (e : (Fin N → Phase × C(ℝ≥0, Pos)) → _) = F := by
    funext g i
    rfl
  have hmap1 : (sampleLaw N fIn W).map G =
      (Measure.pi fun _ : Fin N => oneLaw fIn W).map F := by
    rw [← hMP.map_eq]
    have hG_ae' : AEMeasurable G
        (Measure.map (e : (Fin N → Phase × C(ℝ≥0, Pos)) → _)
          (Measure.pi fun _ : Fin N => oneLaw fIn W)) := by
      rw [hMP.map_eq]
      exact hG_ae
    rw [AEMeasurable.map_map_of_aemeasurable hG_ae' e.measurable.aemeasurable, hGe]

  refine ⟨hG_ae, ?_⟩
  rw [hmap1]
  -- product map lemma
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin N => oneLaw fIn W)
    (f := fun _ : Fin N => f) (fun _ => hf_ae)
  have hF : F = fun (g : Fin N → Phase × C(ℝ≥0, Pos)) i => f (g i) := rfl
  rw [hF, hpi]
  rfl

/-- Under `sampleLaw`, the vector of reference positions at time `t` has law the
`N`-fold product of the one-particle reference law `trkR2Rho`. -/
lemma trkR2_ref_law_pi {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (sampleLaw N fIn W).map
        (fun ω : Config N × Noise N => fun i : Fin N => (γ (ω.1 i, ω.2 i) t).1) =
      Measure.pi fun _ : Fin N => trkR2Rho fIn W γ t :=
  (trkR2_ref_ae_and_law hD ht).2

/-- The reference configuration map is a.e. measurable under `sampleLaw`. -/
lemma trkR2_ref_aemeasurable {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun ω : Config N × Noise N => fun i : Fin N =>
        (γ (ω.1 i, ω.2 i) t).1) (sampleLaw N fIn W) :=
  (trkR2_ref_ae_and_law hD ht).1

/-- `lintegral` change of variables for the reference configuration map. -/
lemma trkR2_ref_lintegral {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {Φ : (Fin N → Pos) → ℝ≥0∞}
    (hΦ : AEMeasurable Φ (Measure.pi fun _ : Fin N => trkR2Rho fIn W γ t)) :
    ∫⁻ ω : Config N × Noise N,
        Φ (fun i : Fin N => (γ (ω.1 i, ω.2 i) t).1) ∂(sampleLaw N fIn W) =
      ∫⁻ y : Fin N → Pos, Φ y ∂(Measure.pi fun _ : Fin N => trkR2Rho fIn W γ t) := by
  have hlaw := trkR2_ref_law_pi (N := N) hD ht
  have hae := trkR2_ref_aemeasurable (N := N) hD ht
  rw [← hlaw] at hΦ ⊢
  exact (lintegral_map' hΦ hae).symm

end VPFPChaos.Tracking.R2
