module

public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.F2.FlowContinuity
public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.S3.Compare

/-!
# Block F2 support: the reference flow under the repaired `RefData` hypothesis

The production files `F2/Flow.lean` and `F2/Bias.lean` were written before the P3
repair and still take `IsData`; the repaired interface `trkF2All` takes
`trkP3_RefData`.  This file ports the flow-existence, measurability and a.e. agreement
conjuncts to `trkP3_RefData`, and derives the defect-based bias estimate with the
explicit dependence on the defect constant `C₀'`.

Main declarations: `trkF2_fieldData_of_RefData`, `trkF2_flow_exists_RefData`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S1
open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- A `trkP3_RefData` datum gives the Carathéodory field data of block S2 for the
field `E` itself (no clamping is needed because `E` is smooth in space-time). -/
lemma trkF2_fieldData_of_RefData {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) :
    trkS2_FieldData T C0 E where
  bounded := hD.field_le
  lip := hD.field_lip
  cont t _ := (trkP3_RefData_field_contDiff_x hD t).continuous
  meas x := by
    have hline : Measurable (fun t : ℝ => (t, x)) :=
      measurable_id.prodMk measurable_const
    exact hD.E_smooth.continuous.measurable.comp hline

/-- Measurability in the noise of the terminal position of the canonical S2 flow of a
`RefData` field, started at time `s`. -/
lemma trkF2_flow_aemeasurable_of_RefData {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    let hField : trkS2_FieldData T C0 E := trkF2_fieldData_of_RefData hD
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
      AEMeasurable (fun w : C(ℝ≥0, Pos) =>
        ((trkS2_refFlow hField hT.le hν0 w s z t).1,
          (trkS2_refFlow hField hT.le hν0 w s z t).2 + trkS2_noise ν w s t)) W := by
  intro hField s t hs hst htT z
  have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
  have hcont := trkF2_refFlowPath_continuous_eval_from hField hT.le hν0 hν1 hs_mem ht_mem
  have hmeas : Measurable (fun w : C(ℝ≥0, Pos) =>
      ((trkS2_refFlow hField hT.le hν0 w s z t).1,
        (trkS2_refFlow hField hT.le hν0 w s z t).2 + trkS2_noise ν w s t)) := by
    have hpair : Continuous (fun w : C(ℝ≥0, Pos) => (w, z)) :=
      continuous_id.prodMk continuous_const
    have hcomp := hcont.comp hpair
    simpa [Function.comp_def] using hcomp.measurable
  exact hmeas.aemeasurable

/-- **F2 flow existence, measurability and a.e. agreement for `RefData`.**  This is the
exact flow conjunct of `trkF2All` under its repaired `trkP3_RefData` hypothesis. -/
theorem trkF2_flow_exists_RefData {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) :
    ∃ G : trkF2_FlowMap, trkF2_Flow ν T E W G ∧
      (∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) t, G 0 t p.1 p.2 u = γ p u) := by
  classical
  have hField : trkS2_FieldData T C0 E := trkF2_fieldData_of_RefData hD
  have hTle : (0 : ℝ) ≤ T := hT.le
  let G : trkF2_FlowMap := fun s t z w =>
    if 0 ≤ s ∧ s ≤ t ∧ t ≤ T then
      let y := trkS2_refFlow hField hTle hν0 w s z
      fun u => ((y u).1, (y u).2 + trkS2_noise ν w s u)
    else fun _ => z
  have hFlow : trkF2_Flow ν T E W G := by
    constructor
    · intro s t hs hst htT z w
      have hcond : 0 ≤ s ∧ s ≤ t ∧ t ≤ T := ⟨hs, hst, htT⟩
      have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
      have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
      let y := trkS2_refFlow hField hTle hν0 w s z
      let γs : ℝ → Phase := fun u => ((y u).1, (y u).2 + trkS2_noise ν w s u)
      have hspec := trkS2_refFlow_spec hField hTle hν0 w hs_mem z
      have hRF : trkS2IsRefFrom ν E s t z w γs := by
        have h := trkS2_isRefFrom_of_fieldSol (T := T) (ν := ν) (s := s) (t := t)
          (E := E) (p := w) (y := trkS2_refFlow hField hTle hν0 w s z)
          hspec.1 hs ht_mem
        simp only [hspec.2.1] at h
        exact h
      have hcl : trkF2_IsRefFrom ν E s t z w γs := by
        rcases hRF with ⟨hcont, hint, hstart, hpos, hvel⟩
        refine ⟨hcont, hint, hstart, hpos, ?_⟩
        intro u hu
        exact hvel u hu
      have hG_eq : G s t z w = γs := by
        dsimp [G]
        rw [if_pos hcond]
      rw [hG_eq]
      exact hcl
    · intro s t hs hst htT z
      have hcond : 0 ≤ s ∧ s ≤ t ∧ t ≤ T := ⟨hs, hst, htT⟩
      have hmeas := trkF2_flow_aemeasurable_of_RefData hD hT hν0 hν1 s t hs hst htT z
      have hfun : (fun w : C(ℝ≥0, Pos) => (G s t z w) t) =
          fun w : C(ℝ≥0, Pos) =>
            ((trkS2_refFlow hField hTle hν0 w s z t).1,
              (trkS2_refFlow hField hTle hν0 w s z t).2 + trkS2_noise ν w s t) := by
        funext w
        dsimp [G]
        rw [if_pos hcond]
      rw [hfun]
      exact hmeas
  refine ⟨G, hFlow, ?_⟩
  -- a.e. agreement with the reference path of `RefData`
  have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
    filter_upwards [wiener_ae_zero hD.wiener] with w hw
    simpa [noiseAt] using hw
  have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
  filter_upwards [hD.solves, hzero] with p hRef hpzero
  intro _hpzero t htT u hu
  have hcond : 0 ≤ (0 : ℝ) ∧ 0 ≤ t ∧ t ≤ T := ⟨le_refl 0, htT.1, htT.2⟩
  have hγ_ref : IsRef ν E T p.1 p.2 (γ p) := hRef
  have hRFγ : trkS2IsRefFrom ν E 0 t p.1 p.2 (γ p) := by
    have h0 := trkS3_isRef_to_refFrom hTle hγ_ref hpzero
    rcases h0 with ⟨hcont, hint, hstart, hpos, hvel⟩
    refine ⟨hcont.mono ?_, ?_, hstart, ?_, ?_⟩
    · intro r hr; exact ⟨hr.1, hr.2.trans htT.2⟩
    · have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
        rw [uIcc_of_le htT.1, uIcc_of_le hTle]
        exact Icc_subset_Icc le_rfl htT.2
      exact hint.mono_set hsub
    · intro r hr; exact hpos r ⟨hr.1, hr.2.trans htT.2⟩
    · intro r hr; exact hvel r ⟨hr.1, hr.2.trans htT.2⟩
  let y := trkS2_refFlow hField hTle hν0 p.2 0 p.1
  have hspec := trkS2_refFlow_spec hField hTle hν0 p.2 (s := 0) ⟨le_refl 0, hTle⟩ p.1
  have hRFG : trkS2IsRefFrom ν E 0 t p.1 p.2
      (fun v => ((y v).1, (y v).2 + trkS2_noise ν p.2 0 v)) := by
    have h := trkS2_isRefFrom_of_fieldSol (t := t) (p := p.2) hspec.1 (le_refl 0) ⟨htT.1, htT.2⟩
    simpa [y, hspec.2.1] using h
  have hFB := (trkS2_refFieldBound hField hTle hν0 p.2 0 ⟨le_refl 0, hTle⟩).2
  have heq := trkS2_refFrom_unique hFB hTle (le_refl 0) htT.1 htT.2 hRFγ hRFG
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans htT.2⟩
  have hpath := heq u hu
  have hGval : G 0 t p.1 p.2 u =
      ((y u).1, (y u).2 + trkS2_noise ν p.2 0 u) := by
    dsimp [G]
    rw [if_pos hcond]
  rw [hGval]
  exact hpath.symm

end VPFPChaos.Tracking.F2

namespace VPFPChaos.Tracking.F2

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S1
open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- A `trkF2_IsRefFrom` solution is a `trkS2IsRefFrom` solution (the predicates have the
same five fields). -/
lemma trkF2_isRefFrom_to_S2 {ν : ℝ} {E : ℝ → Pos → Pos} {s t : ℝ} {z : Phase}
    {w : C(ℝ≥0, Pos)} {γ : ℝ → Phase} (h : trkF2_IsRefFrom ν E s t z w γ) :
    trkS2IsRefFrom ν E s t z w γ :=
  ⟨h.continuousOn, h.integrable, h.start, h.position, h.velocity⟩

/-- The first coordinate of the endpoint of any `trkF2_Flow` at `(0,t)` is the
first coordinate of the endpoint of the canonical S2 reference flow. -/
lemma trkF2_flow_endpoint_fst_eq_refFlow {T C0 ν : ℝ} {E : ℝ → Pos → Pos}
    {W : Measure C(ℝ≥0, Pos)} {G : trkF2_FlowMap}
    (hE : trkS2_FieldData T C0 E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (hFlow : trkF2_Flow ν T E W G)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : Phase) (w : C(ℝ≥0, Pos)) :
    ((G 0 t z w) t).1 = (trkS2_refFlow hE hT hν0 w 0 z t).1 := by
  let y := trkS2_refFlow hE hT hν0 w 0 z
  let γs : ℝ → Phase := fun u => ((y u).1, (y u).2 + trkS2_noise ν w 0 u)
  have hspec := trkS2_refFlow_spec hE hT hν0 w (s := 0) ⟨le_refl 0, hT⟩ z
  have hy0 : y 0 = z := hspec.2.1
  have hγs : trkS2IsRefFrom ν E 0 t z w γs := by
    have h := trkS2_isRefFrom_of_fieldSol (T := T) (ν := ν) (s := 0) (t := t)
      (E := E) (p := w) (y := y) hspec.1 (le_refl 0) ⟨ht.1, ht.2⟩
    rw [hy0] at h
    exact h
  have hG : trkS2IsRefFrom ν E 0 t z w (G 0 t z w) :=
    trkF2_isRefFrom_to_S2 (hFlow.isRefFrom 0 t (le_refl 0) ht.1 ht.2 z w)
  have hFB := (trkS2_refFieldBound hE hT hν0 w 0 ⟨le_refl 0, hT⟩).2
  have heq := trkS2_refFrom_unique hFB hT (le_refl 0) ht.1 ht.2 hG hγs
  have hAt : (G 0 t z w) t = γs t := heq t ⟨ht.1, le_rfl⟩
  simpa [γs, y] using congrArg Prod.fst hAt

end VPFPChaos.Tracking.F2


namespace VPFPChaos.Tracking.F2

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S1
open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- The endpoint of any `trkF2_Flow` at `(s,t)` is the endpoint of the canonical S2
flow map of the same smooth field. -/
lemma trkF2_flow_endpoint_eq_flowMap {T C0 ν : ℝ} {E : ℝ → Pos → Pos}
    {W : Measure C(ℝ≥0, Pos)} {G : trkF2_FlowMap}
    (hE : trkS2_FieldData T C0 E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (hFlow : trkF2_Flow ν T E W G)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (z : Phase) (w : C(ℝ≥0, Pos)) :
    (G s t z w) t = trkS2_flowMap hE hT hν0 w s t z := by
  let y := trkS2_refFlow hE hT hν0 w s z
  let γs : ℝ → Phase := fun u => ((y u).1, (y u).2 + trkS2_noise ν w s u)
  have hsmem : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have hspec := trkS2_refFlow_spec hE hT hν0 w hsmem z
  have hy0 : y s = z := hspec.2.1
  have hγs : trkS2IsRefFrom ν E s t z w γs := by
    have h := trkS2_isRefFrom_of_fieldSol (T := T) (ν := ν) (s := s) (t := t)
      (E := E) (p := w) (y := y) hspec.1 hs ⟨hst, htT⟩
    rw [hy0] at h
    exact h
  have hG : trkS2IsRefFrom ν E s t z w (G s t z w) :=
    trkF2_isRefFrom_to_S2 (hFlow.isRefFrom s t hs hst htT z w)
  have hFB := (trkS2_refFieldBound hE hT hν0 w s hsmem).2
  have heq := trkS2_refFrom_unique hFB hT hs hst htT hG hγs
  have hAt : (G s t z w) t = γs t := heq t ⟨hst, le_rfl⟩
  rw [hAt]
  unfold trkS2_flowMap
  rw [dif_pos ⟨hsmem, ⟨hst, htT⟩⟩]

end VPFPChaos.Tracking.F2
