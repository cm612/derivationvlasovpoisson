module

public import VPFPChaos.Tracking.Interface.V4
public import VPFPChaos.Tracking.BackwardRefData
public import VPFPChaos.Tracking.S2.SpatialDensityBasic

/-!
# V4 deterministic reductions with the canonical `S2` reference flow

This file proves the deterministic P3 reductions for the V4 first-marginal target:
* `trkV4_canonicalFlow_refFlow`: the canonical `S2` flow of a `trkP3_RefData`
  field satisfies `trkV4_RefFlow` (both the reference flow equations and the
  terminal-position measurability, and a.e. agreement with `γ` by uniqueness of
  the reference equation);
* `trkV4_canonicalFlow_P_eq`: the V4 transition operator of the canonical flow is
  the average over the `S2` flow map `trkS2_flowMap`;
* `trkV4_canonicalFlow_gradient_eq`: the flow-derivative term of
  `trkV4FirstMarginal` is the gradient of this `S2` flow-map average;
* `trkV4_canonicalFlow_contDiff`: the endpoint of the canonical flow is `C¹` in
  the initial phase, by the `S2` fixed-noise flow regularity.

These are interface and deterministic reductions; they do not prove the
first-marginal identity or the V4 block.
-/

@[expose] public section

namespace VPFPChaos.Tracking.V4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.P3

/-- An `IsRef` solution with zero initial noise is a `trkS2IsRefFrom` solution on `[0,t]`. -/
lemma trkV4_isRef_to_refFrom {ν T t : ℝ} {E : ℝ → Pos → Pos} {z : Phase}
    {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) (hγ : IsRef ν E T z p γ)
    (hzero : noiseAt p 0 = 0) :
    trkS2IsRefFrom ν E 0 t z p γ := by
  have hfull := trkS3_isRef_to_refFrom (T := T) (ν := ν) (E := E) (z := z)
    (p := p) (γ := γ) hT hγ hzero
  refine ⟨hfull.1.mono (Icc_subset_Icc le_rfl ht.2), ?_, hfull.2.2.1, ?_, ?_⟩
  · exact hfull.2.1.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
  · intro u hu
    exact hfull.2.2.2.1 u ⟨hu.1, hu.2.trans ht.2⟩
  · intro u hu
    exact hfull.2.2.2.2 u ⟨hu.1, hu.2.trans ht.2⟩

/-- The canonical `S2` flow of a `RefData` field satisfies the V4 reference-flow
predicate `trkV4_RefFlow`.  In particular the existential flow `G` of the frozen
V4 statement is determined by `E`, has measurable terminal position, and agrees
a.e. with the reference path `γ`. -/
theorem trkV4_canonicalFlow_refFlow {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    trkV4_RefFlow ν T E γ fIn W (trkV4_canonicalFlow hD hT.le hν0) := by
  let hField : trkS2_FieldData T C0 E := trkP3_RefData_fieldData hD
  have hfun : trkV4_canonicalFlow hD hT.le hν0 = trkP3_flowA4 hField hT.le hν0 := by
    simp only [trkV4_canonicalFlow]
  refine { isRefFrom := ?_, aemeasurable := ?_, agrees := ?_ }
  · intro s t hs hst htT z w
    rw [hfun]
    have hA := trkP3_flowA4_isRefFrom hField hT.le hν0 hs hst htT z w
    exact ⟨hA.continuousOn, hA.integrable, hA.start, hA.position, hA.velocity⟩
  · intro s t hs hst htT z
    rw [hfun]
    exact trkP3_flowA4_aemeasurable hField hT hν0 hν1 W s t hs hst htT z
  · refine Filter.Eventually.mono hD.solves ?_
    intro p hγ hzero t ht
    have hγ_from : trkS2IsRefFrom ν E 0 t p.1 p.2 (γ p) :=
      trkV4_isRef_to_refFrom hT.le ht hγ hzero
    let y := trkS2_refFlow hField hT.le hν0 p.2 0 p.1
    have hspec := trkS2_refFlow_spec hField hT.le hν0 p.2 (s := 0)
      ⟨le_refl 0, hT.le⟩ p.1
    have hflow_from : trkS2IsRefFrom ν E 0 t p.1 p.2
        (fun u : ℝ => ((y u).1, (y u).2 + trkS2_noise ν p.2 0 u)) := by
      have h := trkS2_isRefFrom_of_fieldSol (T := T) (ν := ν) (s := 0) (t := t)
        (E := E) (p := p.2) (y := y) hspec.1 (le_refl 0) ht
      simpa only [y, hspec.2.1] using h
    have hFB := (trkS2_refFieldBound hField hT.le hν0 p.2 0 ⟨le_refl 0, hT.le⟩).2
    have heq := trkS2_refFrom_unique hFB hT.le (le_refl 0) ht.1 ht.2 hγ_from hflow_from
      t ⟨ht.1, le_refl t⟩
    have hGt : (trkV4_canonicalFlow hD hT.le hν0 0 t p.1 p.2) t =
        ((y t).1, (y t).2 + trkS2_noise ν p.2 0 t) := by
      rw [hfun]
      simp only [y]
      exact trkP3_flowA4_apply hField hT.le hν0 0 t p.1 p.2 t
    calc (trkV4_canonicalFlow hD hT.le hν0 0 t p.1 p.2) t
        = ((y t).1, (y t).2 + trkS2_noise ν p.2 0 t) := hGt
      _ = γ p t := heq.symm

/-- The V4 transition operator of the canonical flow is the `S2` flow-map average. -/
lemma trkV4_canonicalFlow_P_eq {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 ≤ T) (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hν0 : 0 ≤ ν) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (ξ : Pos → ℝ) (z : Phase) :
    trkV4_P W (trkV4_canonicalFlow hD hT hν0) ξ s t z =
      ∫ w : C(ℝ≥0, Pos), ξ ((trkS2_flowMap (trkP3_RefData_fieldData hD)
        hT hν0 w s t z).1) ∂W := by
  unfold trkV4_P
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have hmem_s : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have hmem_t : t ∈ Icc s T := ⟨hst, htT⟩
  have hEq := trkP3_flowMap_eq_refFlow (trkP3_RefData_fieldData hD) hT hν0
    hmem_s hmem_t z w
  simp only [trkV4_canonicalFlow]
  rw [trkP3_flowA4_apply (trkP3_RefData_fieldData hD) hT hν0 s t z w t, ← hEq]

/-- The flow-derivative term of `trkV4FirstMarginal`, written with the canonical
flow, is the gradient of the `S2` flow-map average. -/
lemma trkV4_canonicalFlow_gradient_eq {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 ≤ T) (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hν0 : 0 ≤ ν) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (ξ : Pos → ℝ) (z : Phase) :
    gradient (fun v : Pos => trkV4_P W (trkV4_canonicalFlow hD hT hν0) ξ s t
        (z.1, v)) z.2 =
      gradient (fun v : Pos => ∫ w : C(ℝ≥0, Pos),
        ξ ((trkS2_flowMap (trkP3_RefData_fieldData hD) hT hν0 w s t
          (z.1, v)).1) ∂W) z.2 := by
  have hfun : (fun v : Pos => trkV4_P W (trkV4_canonicalFlow hD hT hν0) ξ s t (z.1, v)) =
      fun v : Pos => ∫ w : C(ℝ≥0, Pos),
        ξ ((trkS2_flowMap (trkP3_RefData_fieldData hD) hT hν0 w s t
          (z.1, v)).1) ∂W := by
    funext v
    exact trkV4_canonicalFlow_P_eq hT hD hν0 hs hst htT ξ (z.1, v)
  rw [hfun]

/-- The endpoint of the canonical flow is `C¹` in the initial phase, by the `S2`
fixed-noise flow regularity. -/
lemma trkV4_canonicalFlow_contDiff {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 ≤ T) (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hν0 : 0 ≤ ν) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (w : C(ℝ≥0, Pos)) :
    ContDiff ℝ 1 (fun z : Phase => (trkV4_canonicalFlow hD hT hν0 s t z w) t) := by
  let hField : trkS2_FieldData T C0 E := trkP3_RefData_fieldData hD
  have hEcd : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x) :=
    fun r _ => (trkP3_RefData_field_contDiff_x hD r).of_le (by simp)
  have hfun : (fun z : Phase => (trkV4_canonicalFlow hD hT hν0 s t z w) t) =
      trkS2_flowMap hField hT hν0 w s t := by
    funext z
    simp only [trkV4_canonicalFlow]
    rw [trkP3_flowA4_apply (trkP3_RefData_fieldData hD) hT hν0 s t z w t]
    exact (trkP3_flowMap_eq_refFlow hField hT hν0 ⟨hs, hst.trans htT⟩ ⟨hst, htT⟩ z w).symm
  rw [hfun]
  exact trkS2_flowMap_contDiff hField hEcd hT hν0 w hs hst htT

/-- P3 analytic obligation behind the `trkP3_Backward` hypothesis of the repaired
`trkV4FirstMarginal`: for `RefData`, the canonical transition operator
`P_{s,t} ξ` satisfies `trkP3_Backward` for every smooth compactly supported spatial
test `ξ` and every horizon `t ∈ [0,T]`.  This is the general-`ξ` analogue of
`trkP3_Backward_of_RefData` (which only treats the kernel test `J_a`); its analytic
core is the same unresolved joint `C²` regularity and backward Kolmogorov equation
as `trkP3_BackwardCore_of_RefData`.  It is stated as an obligation, not proved. -/
def trkV4_BackwardTests_of_RefData : Prop :=
  ∀ (T C0 m κ ν C₀' : ℝ) (N : ℕ) (hT : 0 < T),
    3 < m → 0 < κ → 2 ≤ N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
        (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        ∀ (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ),
        ∀ (hν0 : 0 ≤ ν), ν ≤ 1 →
          ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ (ξ : Pos → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) ξ →
            (∃ R : ℝ, ∀ x : Pos, R < ‖x‖ → ξ x = 0) →
            trkP3_Backward ν t E
              (fun s z => trkV4_P W (trkV4_canonicalFlow hD hT.le hν0) ξ s t z)
              (fun s z => gradient (fun v : Pos =>
                trkV4_P W (trkV4_canonicalFlow hD hT.le hν0) ξ s t (z.1, v)) z.2)

end VPFPChaos.Tracking.V4
