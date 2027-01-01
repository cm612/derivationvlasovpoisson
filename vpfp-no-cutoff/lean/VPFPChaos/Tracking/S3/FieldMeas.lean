module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S1.PosPathLaws
public import VPFPChaos.Tracking.S3.Compare
public import VPFPChaos.Tracking.S3.Mollifier
public import VPFPChaos.Tracking.A3.Pairing
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Time measurability and mollification of the field of `IsData` (block S3)

The field `E` of an `IsData` datum is only assumed Lipschitz in `x` and given through the law
of the reference position.  Using the a.e. measurable path selection of block S1 we prove
that `t ↦ E t x` is measurable on `[0,T]` (after clamping the time into `[0,T]`), and that
spatial mollification at scale `ε` yields a `trkS2_FieldData` with the same `C₀` bounds.

Main declarations: `trkS3_IsData_field_clamp_measurable`,
`trkS3_IsData_fieldData`, `trkS3_mollField`, `trkS3_mollField_data`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open VPFPChaos.Tracking.A3
open VPFPChaos.Hierarchy
open scoped NNReal ENNReal

/-- A measurable path representative of the reference process of an `IsData` datum. -/
lemma trkS3_IsData_path_measurable {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∃ g : Phase × C(ℝ≥0, Pos) → Path T,
      Measurable g ∧
      ∀ᵐ p ∂(oneLaw fIn W), ∀ t : Icc (0 : ℝ) T, g p t = γ p t := by
  obtain ⟨g0, hg0_ae, hg0_eq⟩ := trkS1_reference_path T hT hD
  let g : Phase × C(ℝ≥0, Pos) → Path T := hg0_ae.mk g0
  have hg_meas : Measurable g := hg0_ae.measurable_mk
  have hg_eq : g =ᵐ[oneLaw fIn W] g0 := hg0_ae.ae_eq_mk.symm
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [hg_eq, hg0_eq] with p hp hpeq t
  rw [hp, hpeq t]

/-- The field value of an `IsData` datum is the Bochner integral of the Coulomb kernel
against the measurable path representative. -/
lemma trkS3_IsData_field_integral_path {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∃ g : Phase × C(ℝ≥0, Pos) → Path T,
      Measurable g ∧
      ∀ (x : Pos) (t : Icc (0 : ℝ) T),
        E (t : ℝ) x = ∫ p, kC (x - (g p t).1) ∂(oneLaw fIn W) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  obtain ⟨g, hg_meas, hg_agree⟩ := trkS3_IsData_path_measurable hT hD
  refine ⟨g, hg_meas, ?_⟩
  intro x t
  have hcongr : (oneLaw fIn W).map (fun p => (g p t).1) =
      (oneLaw fIn W).map (fun p => (γ p t).1) := by
    apply Measure.map_congr
    filter_upwards [hg_agree] with p hp
    exact congrArg Prod.fst (hp t)
  have hcont_eval : Continuous (fun q : Path T => (q t).1) := by
    have h1 : Continuous (fun q : Path T => q t) :=
      (continuous_eval_const t : Continuous fun q : Path T => q t)
    exact continuous_fst.comp h1
  have hmeasφ : AEMeasurable (fun p => (g p t).1) (oneLaw fIn W) :=
    (hcont_eval.measurable.comp hg_meas).aemeasurable
  have hmeas_k : Measurable (fun y : Pos => kC (x - y)) :=
    trkA3_pair_measurable_kC.comp (measurable_const.sub measurable_id)
  rw [hD.field_eq (t : ℝ) t.2 x, ← hcongr,
    integral_map hmeasφ hmeas_k.aestronglyMeasurable]

/-- The `IsData` field, clamped in time into `[0,T]`, is measurable in time for each
space variable. -/
lemma trkS3_IsData_field_clamp_measurable {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (x : Pos) :
    Measurable (fun t : ℝ => E (trkS2_clamp 0 T t) x) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  obtain ⟨g, hg_meas, hInt⟩ := trkS3_IsData_field_integral_path hT hD
  let F : Icc (0 : ℝ) T × (Phase × C(ℝ≥0, Pos)) → Pos :=
    fun q => kC (x - (g q.2 q.1).1)
  have hFmeas : Measurable F := by
    have hpair : Measurable (fun q : Icc (0 : ℝ) T × (Phase × C(ℝ≥0, Pos)) =>
        (g q.2, q.1)) := by
      have h1 : Measurable (fun q : Icc (0 : ℝ) T × (Phase × C(ℝ≥0, Pos)) => g q.2) :=
        hg_meas.comp measurable_snd
      exact h1.prodMk measurable_fst
    have heval : Continuous (fun r : Path T × Icc (0 : ℝ) T => (r.1 r.2).1) := by
      have h : Continuous (fun r : Path T × Icc (0 : ℝ) T => r.1 r.2) := continuous_eval
      exact continuous_fst.comp h
    have hcomp : Measurable (fun q : Icc (0 : ℝ) T × (Phase × C(ℝ≥0, Pos)) =>
        (g q.2 q.1).1) := by
      exact heval.measurable.comp hpair
    exact trkA3_pair_measurable_kC.comp (measurable_const.sub hcomp)
  have hImeas : Measurable (fun t : Icc (0 : ℝ) T =>
      ∫ p : Phase × C(ℝ≥0, Pos), F (t, p) ∂(oneLaw fIn W)) :=
    (StronglyMeasurable.integral_prod_right' (ν := oneLaw fIn W) (f := F)
      hFmeas.stronglyMeasurable).measurable
  have hfun_eq : (fun t : Icc (0 : ℝ) T => E (t : ℝ) x) =
      fun t : Icc (0 : ℝ) T => ∫ p : Phase × C(ℝ≥0, Pos), F (t, p) ∂(oneLaw fIn W) := by
    funext t
    exact hInt x t
  have hsub : Measurable (fun t : Icc (0 : ℝ) T => E (t : ℝ) x) := by
    rw [hfun_eq]
    exact hImeas
  let c : ℝ → Icc (0 : ℝ) T := fun t =>
    ⟨trkS2_clamp 0 T t, trkS2_clamp_mem hT.le t⟩
  have hc : Measurable c := by
    have hcont : Continuous c :=
      Continuous.subtype_mk (trkS2_clamp_continuous 0 T) (fun t => trkS2_clamp_mem hT.le t)
    exact hcont.measurable
  have := hsub.comp hc
  simpa [c, Function.comp_def] using this

/-- `trkS2_FieldData` for the field of an `IsData` datum, clamped in time to `[0,T]`. -/
lemma trkS3_IsData_fieldData {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) :
    trkS2_FieldData T C₀ (fun t x => E (trkS2_clamp 0 T t) x) where
  bounded t ht x := by
    have hcl : trkS2_clamp 0 T t = t := trkS2_clamp_eq hT.le ht
    simpa [hcl] using hD.field_le t ht x
  lip t ht x y := by
    have hcl : trkS2_clamp 0 T t = t := trkS2_clamp_eq hT.le ht
    simpa [hcl] using hD.field_lip t ht x y
  cont t _ht := by
    have hlip : ∀ x y : Pos,
        ‖E (trkS2_clamp 0 T t) x - E (trkS2_clamp 0 T t) y‖ ≤ C₀ * ‖x - y‖ := by
      intro x y
      exact hD.field_lip (trkS2_clamp 0 T t) (trkS2_clamp_mem hT.le t) x y
    exact trkS3_lip_continuous hlip
  meas x := trkS3_IsData_field_clamp_measurable hT hD x

/-- Spatial mollification at scale `ε` of the clamped field of `E`. -/
noncomputable def trkS3_mollField (T ε : ℝ) (hε : 0 < ε) (E : ℝ → Pos → Pos) :
    ℝ → Pos → Pos :=
  fun t x => mollConv (mollifier (E := Pos) ε hε) (fun y => E (trkS2_clamp 0 T t) y) x

/-- The spatial mollification preserves the uniform field bound `C₀`. -/
lemma trkS3_mollField_bounded {T C₀ : ℝ} (hT : 0 < T) {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {m κ ν fIn W}
    (hD : IsData T C₀ m κ ν fIn W E γ) (ε : ℝ) (hε : 0 < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖trkS3_mollField T ε hε E t x‖ ≤ C₀ := by
  intro t ht x
  have hE := trkS3_IsData_fieldData hT hD
  exact trkS3_mollConv_bound ε hε (fun y => hE.bounded t ht y) x

/-- The spatial mollification preserves the Lipschitz constant `C₀`. -/
lemma trkS3_mollField_lip {T C₀ : ℝ} (hT : 0 < T) {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {m κ ν fIn W}
    (hD : IsData T C₀ m κ ν fIn W E γ) (ε : ℝ) (hε : 0 < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖trkS3_mollField T ε hε E t x - trkS3_mollField T ε hε E t y‖ ≤ C₀ * ‖x - y‖ := by
  intro t ht x y
  have hE := trkS3_IsData_fieldData hT hD
  exact trkS3_mollConv_lip ε hε (fun a b => hE.lip t ht a b) x y

/-- At each time in `[0,T]`, the spatially mollified field is smooth in `x`. -/
lemma trkS3_mollField_contDiff {T C₀ : ℝ} (hT : 0 < T) {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {m κ ν fIn W}
    (hD : IsData T C₀ m κ ν fIn W E γ) (ε : ℝ) (hε : 0 < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => trkS3_mollField T ε hε E t x) := by
  intro t ht
  have hE := trkS3_IsData_fieldData hT hD
  exact trkS3_mollConv_contDiff ε hε (hE.cont t ht)

/-- At scale `ε`, the mollified field approximates `E` within `C₀ ε` on `[0,T]`. -/
lemma trkS3_mollField_sub_le {T C₀ : ℝ} (hT : 0 < T) {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {m κ ν fIn W}
    (hD : IsData T C₀ m κ ν fIn W E γ) (ε : ℝ) (hε : 0 < ε) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖trkS3_mollField T ε hε E t x - E t x‖ ≤ C₀ * ε := by
  intro t ht x
  have hcl : trkS2_clamp 0 T t = t := trkS2_clamp_eq hT.le ht
  have hE := trkS3_IsData_fieldData hT hD
  have h := trkS3_mollConv_sub_le ε hε (fun a b => hE.lip t ht a b) x
  simpa [trkS3_mollField, hcl] using h

/-- For each space point, the mollified field is measurable in time. -/
lemma trkS3_mollField_measurable_time {T C₀ : ℝ} (hT : 0 < T) {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {m κ ν fIn W}
    (hD : IsData T C₀ m κ ν fIn W E γ) (ε : ℝ) (hε : 0 < ε) (x : Pos) :
    Measurable (fun t : ℝ => trkS3_mollField T ε hε E t x) := by
  have hE := trkS3_IsData_fieldData hT hD
  have hEjoint : Measurable (fun q : Pos × ℝ =>
      E (trkS2_clamp 0 T q.2) q.1) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (ι := Pos) (α := ℝ) (β := Pos)
      (u := fun (y : Pos) (t : ℝ) => E (trkS2_clamp 0 T t) y)
      (fun t => by
        have hcont := hE.cont (trkS2_clamp 0 T t) (trkS2_clamp_mem hT.le t)
        have hidem := trkS2_clamp_eq hT.le (trkS2_clamp_mem hT.le t)
        simpa [hidem] using hcont)
      (fun y => hE.meas y)
    exact h
  have hEjoint' : Measurable (fun q : ℝ × Pos =>
      E (trkS2_clamp 0 T q.1) q.2) := by
    exact hEjoint.comp measurable_swap
  let F : ℝ × Pos → Pos := fun q =>
    mollifier (E := Pos) ε hε (x - q.2) • E (trkS2_clamp 0 T q.1) q.2
  have hFmeas : Measurable F := by
    have h1 : Measurable (fun q : ℝ × Pos => mollifier (E := Pos) ε hε (x - q.2)) := by
      have hcont : Continuous (fun q : ℝ × Pos => mollifier (E := Pos) ε hε (x - q.2)) :=
        (mollifier_contDiff (E := Pos) 0 ε hε).continuous.comp (continuous_const.sub continuous_snd)
      exact hcont.measurable
    exact h1.smul hEjoint'
  have hmeas : Measurable (fun t : ℝ =>
      ∫ y : Pos, F (t, y) ∂volume) :=
    (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos)) (f := F)
      hFmeas.stronglyMeasurable).measurable
  simpa [trkS3_mollField, mollConv, F] using hmeas

/-- The mollified field is again a `trkS2_FieldData` with the same `C₀` bounds. -/
lemma trkS3_mollField_data {T C₀ : ℝ} (hT : 0 < T) {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {m κ ν fIn W}
    (hD : IsData T C₀ m κ ν fIn W E γ) (ε : ℝ) (hε : 0 < ε) :
    trkS2_FieldData T C₀ (trkS3_mollField T ε hε E) where
  bounded := trkS3_mollField_bounded hT hD ε hε
  lip := trkS3_mollField_lip hT hD ε hε
  cont t ht := by
    have hcd := trkS3_mollField_contDiff hT hD ε hε t ht
    exact hcd.continuous
  meas := trkS3_mollField_measurable_time hT hD ε hε

end VPFPChaos.Tracking.S3
