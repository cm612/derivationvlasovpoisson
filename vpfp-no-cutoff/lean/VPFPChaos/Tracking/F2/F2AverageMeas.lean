module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.A1.All

/-!
# Block F2 support: measurability of the spatial average `∫ κ(X ω - y) R(ω,y) dy`

If `X` is a.e. measurable in `ω`, `R` is jointly a.e. measurable on `Ω × Pos` and `κ`
is continuous, then the parameter-dependent Bochner integral
`ω ↦ ∫ y, κ (X ω - y) * R ω y` is a.e. measurable.  This discharges the measurability
input `hSm` of the kernel-average tail reduction (`F2PhiTailF2.lean`) from joint
measurability of the remainder.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The parameter-dependent convolution average is a.e. measurable whenever its
integrand is jointly a.e. measurable and the kernel is continuous. -/
lemma trkF2_average_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] (κ : Pos → ℝ) (hκ : Continuous κ) (X : Ω → Pos)
    (R : Ω → Pos → ℝ) (hXm : AEMeasurable X μ)
    (hRm : AEMeasurable (fun p : Ω × Pos => R p.1 p.2) (μ.prod volume)) :
    AEMeasurable (fun ω : Ω => ∫ y : Pos, κ (X ω - y) * R ω y) μ := by
  have hXprod : AEMeasurable (fun p : Ω × Pos => X p.1) (μ.prod volume) :=
    hXm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume))
  have hpair : AEMeasurable (fun p : Ω × Pos => (X p.1, p.2)) (μ.prod volume) :=
    hXprod.prodMk measurable_snd.aemeasurable
  have hsub_cont : Continuous (fun q : Pos × Pos => q.1 - q.2) :=
    continuous_fst.sub continuous_snd
  have hκX : AEMeasurable (fun p : Ω × Pos => κ (X p.1 - p.2)) (μ.prod volume) :=
    hκ.measurable.comp_aemeasurable (hsub_cont.measurable.comp_aemeasurable hpair)
  have hprod : AEMeasurable (fun p : Ω × Pos => κ (X p.1 - p.2) * R p.1 p.2)
      (μ.prod volume) := hκX.mul hRm
  have haesm : AEStronglyMeasurable (fun p : Ω × Pos => κ (X p.1 - p.2) * R p.1 p.2)
      (μ.prod volume) := hprod.aestronglyMeasurable
  have hmeas := haesm.integral_prod_right' (ν := volume)
  exact hmeas.aemeasurable

/-- Specialization to the F2 right-hand side `trkF2_phiR`. -/
lemma trkF2_phiR_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {φ : Pos → ℝ} {a : ℝ} (hφ : trkF1_Mollifier φ)
    (X : Ω → Pos) (R : Ω → Pos → ℝ) (hXm : AEMeasurable X μ)
    (hRm : AEMeasurable (fun p : Ω × Pos => R p.1 p.2) (μ.prod volume)) :
    AEMeasurable (fun ω : Ω =>
      ∫ y : Pos, trkF1_phiA φ a (X ω - y) * R ω y) μ := by
  have hφA : trkA1_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  have hcont : Continuous (trkF1_phiA φ a) := by
    rw [show trkF1_phiA φ a = trkA1_phiA φ a from rfl]
    exact trkA1_phiA_continuous hφA a
  exact trkF2_average_aemeasurable (trkF1_phiA φ a) hcont X R hXm hRm

end VPFPChaos.Tracking.F2
