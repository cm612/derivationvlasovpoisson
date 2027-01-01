module

public import VPFPChaos.Tracking.R3.Pointwise
public import VPFPChaos.Tracking.S3.FieldMeas
public import VPFPChaos.Hierarchy.Comparison
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Block R3: measurability and integrability of the force discrepancy

For a sample whose particle path solves `IsSol` and whose reference paths solve `IsRef`,
the function `t ↦ E (clamp 0 T t) x` is jointly measurable (from the IsData field data),
and the force discrepancy `t ↦ |forceC N (Z t) i - E t (γ_i(t).1)|` is measurable and
interval integrable on `[0,T]`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3

/-- Joint measurability of the clamped `IsData` field in `(t,x)`. -/
lemma trkR3_field_clamp_joint_measurable {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C0 m κ ν fIn W E γ) :
    Measurable (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2) := by
  have hE := trkS3_IsData_fieldData hT hD
  have h1 : Measurable (fun q : Pos × ℝ =>
      E (trkS2_clamp 0 T q.2) q.1) := by
    refine measurable_uncurry_of_continuous_of_measurable
      (ι := Pos) (α := ℝ) (β := Pos)
      (u := fun (y : Pos) (t : ℝ) => E (trkS2_clamp 0 T t) y)
      (fun t => ?_) (fun y => ?_)
    · have hc := hE.cont (trkS2_clamp 0 T t) (trkS2_clamp_mem hT.le t)
      have hid := trkS2_clamp_eq hT.le (trkS2_clamp_mem hT.le t)
      simpa [hid] using hc
    · exact hE.meas y
  exact h1.comp measurable_swap

/-- The clamped force discrepancy is measurable and interval integrable on `[0,T]`. -/
lemma trkR3_forceDiff_intervalIntegrable {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C0 m κ ν fIn W E γ)
    {N : ℕ} {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    (hsol : IsSol ν T ω.1 ω.2 (Z ω))
    (href : ∀ i : Fin N, IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)))
    (i : Fin N) :
    IntervalIntegrable (fun r => ‖forceC N (Z ω r) i -
      E r (γ (ω.1 i, ω.2 i) r).1‖) volume (0 : ℝ) T := by
  let cl : ℝ → ℝ := trkS2_clamp 0 T
  let Zω : ℝ → Config N := Z ω
  let γi : ℝ → Phase := γ (ω.1 i, ω.2 i)
  let gcl : ℝ → ℝ := fun r =>
    ‖forceC N (Zω (cl r)) i - E (cl r) (γi (cl r)).1‖
  let gorig : ℝ → ℝ := fun r =>
    ‖forceC N (Zω r) i - E r (γi r).1‖
  have hclamp_cont : Continuous cl := trkS2_clamp_continuous 0 T
  have hclamp_mem : ∀ r : ℝ, cl r ∈ Icc (0 : ℝ) T :=
    fun r => trkS2_clamp_mem hT.le r
  have hZcont : ContinuousOn Zω (Icc (0 : ℝ) T) := hsol.continuousOn
  have hforce_contOn : ContinuousOn (fun r => forceC N (Zω r) i) (Icc (0 : ℝ) T) := by
    intro r hr
    exact trkL_forceC_continuousWithinAt hr hZcont hsol.noCollision i
  have hFcl : Continuous (fun r : ℝ => forceC N (Zω (cl r)) i) :=
    hforce_contOn.comp_continuous hclamp_cont hclamp_mem
  have hγcont : ContinuousOn γi (Icc (0 : ℝ) T) := (href i).continuousOn
  have hYcontOn : ContinuousOn (fun r => (γi r).1) (Icc (0 : ℝ) T) :=
    continuous_fst.comp_continuousOn hγcont
  have hYcl : Continuous (fun r : ℝ => (γi (cl r)).1) :=
    hYcontOn.comp_continuous hclamp_cont hclamp_mem
  have hEcl_meas : Measurable (fun r : ℝ => E (cl r) (γi (cl r)).1) := by
    have hpair : Measurable (fun r : ℝ => (r, (γi (cl r)).1)) :=
      measurable_id.prodMk hYcl.measurable
    have h := (trkR3_field_clamp_joint_measurable hT hD).comp hpair
    convert h using 1
    ext r
    rfl
  have hgcl_meas : Measurable gcl := (hFcl.measurable.sub hEcl_meas).norm
  -- Uniform bounds on the clamped force and field.
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hforce_contOn
  have hEbound : ∀ r : ℝ, ‖E (cl r) (γi (cl r)).1‖ ≤ C0 := by
    intro r
    exact hD.field_le (cl r) (hclamp_mem r) _
  have hgbd : ∀ r : ℝ, |gcl r| ≤ |MF| + |C0| := by
    intro r
    have h1 : ‖forceC N (Zω (cl r)) i‖ ≤ MF := hMF (cl r) (hclamp_mem r)
    have h2 : ‖E (cl r) (γi (cl r)).1‖ ≤ C0 := hEbound r
    have h3 : ‖forceC N (Zω (cl r)) i - E (cl r) (γi (cl r)).1‖ ≤
        ‖forceC N (Zω (cl r)) i‖ + ‖E (cl r) (γi (cl r)).1‖ := norm_sub_le _ _
    have h4 : ‖forceC N (Zω (cl r)) i‖ + ‖E (cl r) (γi (cl r)).1‖ ≤ |MF| + |C0| := by
      have hMFle : MF ≤ |MF| := le_abs_self MF
      have hC0le : C0 ≤ |C0| := le_abs_self C0
      linarith
    have hgcl_norm : |gcl r| = ‖forceC N (Zω (cl r)) i - E (cl r) (γi (cl r)).1‖ := by
      simp [gcl]
    rw [hgcl_norm]
    linarith
  have hgcl_int : IntervalIntegrable gcl volume (0 : ℝ) T :=
    VPFPChaos.Hierarchy.intervalIntegrable_of_measurable_bdd hgcl_meas hgbd 0 T
  have hEq : gcl =ᵐ[volume.restrict (uIoc (0 : ℝ) T)] gorig := by
    rw [uIoc_of_le hT.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => ?_)
    have hrIcc : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2⟩
    have hcl : cl r = r := trkS2_clamp_eq hT.le hrIcc
    simp [gcl, gorig, hcl]
  have hgorig_int : IntervalIntegrable gorig volume (0 : ℝ) T :=
    hgcl_int.congr_ae hEq
  simpa [gorig, Zω, γi] using hgorig_int



/-- The clamped force discrepancy `t ↦ |forceC N (Z (clamp t)) i - E (clamp t) (γ_i(clamp t).1)|`. -/
noncomputable def trkR3_gdiff {N : ℕ} (T : ℝ) (E : ℝ → Pos → Pos)
    (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (ω : Config N × Noise N) (i : Fin N) (r : ℝ) : ℝ :=
  ‖forceC N (Z ω (trkS2_clamp 0 T r)) i -
    E (trkS2_clamp 0 T r) (γ (ω.1 i, ω.2 i) (trkS2_clamp 0 T r)).1‖

/-- The clamped force discrepancy is nonnegative. -/
lemma trkR3_gdiff_nonneg {N : ℕ} (T : ℝ) (E : ℝ → Pos → Pos)
    (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (ω : Config N × Noise N) (i : Fin N) :
    ∀ r, 0 ≤ trkR3_gdiff T E Z γ ω i r := fun r => norm_nonneg _

set_option maxHeartbeats 400000 in
/-- Measurability, uniform boundedness and interval integrability of the clamped
force discrepancy, plus agreement with the original discrepancy on `[0,T]`. -/
lemma trkR3_gdiff_props {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C0 m κ ν fIn W E γ)
    {N : ℕ} {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    (hsol : IsSol ν T ω.1 ω.2 (Z ω))
    (href : ∀ i : Fin N, IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)))
    (i : Fin N) :
    Measurable (trkR3_gdiff T E Z γ ω i) ∧
    IntervalIntegrable (trkR3_gdiff T E Z γ ω i) volume (0 : ℝ) T ∧
    (∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ r, trkR3_gdiff T E Z γ ω i r ≤ Cg) ∧
    (∀ r ∈ Icc (0 : ℝ) T,
      trkR3_gdiff T E Z γ ω i r =
        ‖forceC N (Z ω r) i - E r (γ (ω.1 i, ω.2 i) r).1‖) := by
  let cl : ℝ → ℝ := trkS2_clamp 0 T
  let Zω : ℝ → Config N := Z ω
  let γi : ℝ → Phase := γ (ω.1 i, ω.2 i)
  have hclamp_cont : Continuous cl := trkS2_clamp_continuous 0 T
  have hclamp_mem : ∀ r : ℝ, cl r ∈ Icc (0 : ℝ) T :=
    fun r => trkS2_clamp_mem hT.le r
  have hZcont : ContinuousOn Zω (Icc (0 : ℝ) T) := hsol.continuousOn
  have hforce_contOn : ContinuousOn (fun r => forceC N (Zω r) i) (Icc (0 : ℝ) T) := by
    intro r hr
    exact trkL_forceC_continuousWithinAt hr hZcont hsol.noCollision i
  have hFcl : Continuous (fun r : ℝ => forceC N (Zω (cl r)) i) :=
    hforce_contOn.comp_continuous hclamp_cont hclamp_mem
  have hγcont : ContinuousOn γi (Icc (0 : ℝ) T) := (href i).continuousOn
  have hYcontOn : ContinuousOn (fun r => (γi r).1) (Icc (0 : ℝ) T) :=
    continuous_fst.comp_continuousOn hγcont
  have hYcl : Continuous (fun r : ℝ => (γi (cl r)).1) :=
    hYcontOn.comp_continuous hclamp_cont hclamp_mem
  have hEcl_meas : Measurable (fun r : ℝ => E (cl r) (γi (cl r)).1) := by
    have hpair : Measurable (fun r : ℝ => (r, (γi (cl r)).1)) :=
      measurable_id.prodMk hYcl.measurable
    have h := (trkR3_field_clamp_joint_measurable hT hD).comp hpair
    convert h using 1
    ext r
    rfl
  have hmeas : Measurable (trkR3_gdiff T E Z γ ω i) := by
    have hgcl_meas : Measurable (fun r : ℝ =>
        ‖forceC N (Zω (cl r)) i - E (cl r) (γi (cl r)).1‖) :=
      (hFcl.measurable.sub hEcl_meas).norm
    convert hgcl_meas using 1
    ext r
    rfl
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hforce_contOn
  have hEbound : ∀ r : ℝ, ‖E (cl r) (γi (cl r)).1‖ ≤ C0 := by
    intro r
    exact hD.field_le (cl r) (hclamp_mem r) _
  have hgbd : ∀ r : ℝ, |trkR3_gdiff T E Z γ ω i r| ≤ |MF| + |C0| := by
    intro r
    have h1 : ‖forceC N (Zω (cl r)) i‖ ≤ MF := hMF (cl r) (hclamp_mem r)
    have h2 : ‖E (cl r) (γi (cl r)).1‖ ≤ C0 := hEbound r
    have h3 : ‖forceC N (Zω (cl r)) i - E (cl r) (γi (cl r)).1‖ ≤
        ‖forceC N (Zω (cl r)) i‖ + ‖E (cl r) (γi (cl r)).1‖ := norm_sub_le _ _
    have h4 : ‖forceC N (Zω (cl r)) i‖ + ‖E (cl r) (γi (cl r)).1‖ ≤ |MF| + |C0| := by
      have hMFle : MF ≤ |MF| := le_abs_self MF
      have hC0le : C0 ≤ |C0| := le_abs_self C0
      linarith
    have hgcl_norm : |trkR3_gdiff T E Z γ ω i r| =
        ‖forceC N (Zω (cl r)) i - E (cl r) (γi (cl r)).1‖ := by
      simp [trkR3_gdiff, cl, Zω, γi]
    rw [hgcl_norm]
    linarith
  have hint : IntervalIntegrable (trkR3_gdiff T E Z γ ω i) volume (0 : ℝ) T :=
    VPFPChaos.Hierarchy.intervalIntegrable_of_measurable_bdd hmeas hgbd 0 T
  have hCg_nn : 0 ≤ |MF| + |C0| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbdd_le : ∀ r, trkR3_gdiff T E Z γ ω i r ≤ |MF| + |C0| := by
    intro r
    have h := hgbd r
    have hnn : 0 ≤ trkR3_gdiff T E Z γ ω i r := trkR3_gdiff_nonneg T E Z γ ω i r
    rw [abs_of_nonneg hnn] at h
    exact h
  have heq : ∀ r ∈ Icc (0 : ℝ) T,
      trkR3_gdiff T E Z γ ω i r =
        ‖forceC N (Z ω r) i - E r (γ (ω.1 i, ω.2 i) r).1‖ := by
    intro r hr
    have hcl : cl r = r := trkS2_clamp_eq hT.le hr
    simp [trkR3_gdiff, cl, Zω, γi, hcl]
  exact ⟨hmeas, hint, ⟨|MF| + |C0|, hCg_nn, hbdd_le⟩, heq⟩

end VPFPChaos.Tracking.R3
