module

public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.F2.FlowContinuity
public import VPFPChaos.Tracking.S3.FieldMeas
public import VPFPChaos.Tracking.S3.Compare

/-!
# Block F2: existence and measurability of the two-parameter reference flow

For an `IsData` field `E` we use the clamped field `E_clamp t x = E (clamp 0 T t) x` of
block S3 and the global Carathéodory flow of block S2 to build
`G s t z w : ℝ → Phase`, solving the reference equation on `[s,t]` from `z` with noise
increment `noiseAt w · - noiseAt w s`.

We prove the two flow conjuncts of `trkF2All`: `trkF2_Flow` (including a.e. measurability
of the terminal position in the Wiener noise) and the a.e. agreement with the reference
path of `IsData`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3
open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- An `IsRef` solution for `E` is an `IsRef` solution for a field `Ecl` agreeing with `E`
on `[0,T]`. -/
lemma trkF2_isRef_clamp {ν T : ℝ} {E Ecl : ℝ → Pos → Pos}
    (hT : 0 ≤ T) (hE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, Ecl t x = E t x)
    {z : Phase} {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hγ : IsRef ν E T z p γ) : IsRef ν Ecl T z p γ := by
  refine ⟨hγ.continuousOn, ?_, hγ.position, ?_⟩
  · have hsub : uIoc (0 : ℝ) T ⊆ Icc (0 : ℝ) T := by
      rw [uIoc_of_le hT]
      intro r hr
      exact ⟨hr.1.le, hr.2⟩
    refine hγ.integrable.congr ?_
    intro r hr
    exact (hE r (hsub hr) (γ r).1).symm
  · intro u hu
    have hInt : ∫ r in (0 : ℝ)..u, Ecl r (γ r).1 =
        ∫ r in (0 : ℝ)..u, E r (γ r).1 := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      have hrI : r ∈ Icc (0 : ℝ) T := by
        rw [uIcc_of_le hu.1] at hr
        exact ⟨hr.1, hr.2.trans hu.2⟩
      exact hE r hrI (γ r).1
    rw [hInt]
    exact hγ.velocity u hu

/-- Convert a `trkS2IsRefFrom` solution for the clamped field to a `trkF2_IsRefFrom`
solution for the original field. -/
lemma trkF2_isRefFrom_of_clamp {ν T : ℝ} {E Ecl : ℝ → Pos → Pos}
    (hE : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, Ecl r x = E r x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {z : Phase} {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hγ : trkS2IsRefFrom ν Ecl s t z p γ) : trkF2_IsRefFrom ν E s t z p γ := by
  rcases hγ with ⟨hcont, hint, hstart, hpos, hvel⟩
  refine ⟨hcont, ?_, hstart, hpos, ?_⟩
  · have hsub : uIoc s t ⊆ Icc (0 : ℝ) T := by
      rw [uIoc_of_le hst]
      intro r hr
      exact ⟨hs.trans hr.1.le, hr.2.trans htT⟩
    refine hint.congr ?_
    intro r hr
    exact hE r (hsub hr) (γ r).1
  · intro u hu
    have hInt : ∫ r in s..u, Ecl r (γ r).1 =
        ∫ r in s..u, E r (γ r).1 := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      rw [uIcc_of_le hu.1] at hr
      exact hE r ⟨hs.trans hr.1, hr.2.trans (hu.2.trans htT)⟩ (γ r).1
    rw [← hInt]
    exact hvel u hu

/-- **F2 flow existence, measurability and a.e. agreement.** -/
theorem trkF2_flow_exists {T C0 m κ ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) :
    ∃ G : trkF2_FlowMap, trkF2_Flow ν T E W G ∧
      (∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) t, G 0 t p.1 p.2 u = γ p u) := by
  classical
  let Ecl : ℝ → Pos → Pos := fun t x => E (trkS2_clamp 0 T t) x
  have hEcl : trkS2_FieldData T C0 Ecl := trkS3_IsData_fieldData hT hD
  have hTle : (0 : ℝ) ≤ T := hT.le
  let G : trkF2_FlowMap := fun s t z w =>
    if 0 ≤ s ∧ s ≤ t ∧ t ≤ T then
      let y := trkS2_refFlow hEcl hTle hν0 w s z
      fun u => ((y u).1, (y u).2 + trkS2_noise ν w s u)
    else fun _ => z
  have hclamp : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, Ecl r x = E r x := by
    intro r hr x
    dsimp [Ecl]
    rw [trkS2_clamp_eq hTle hr]
  have hFlow : trkF2_Flow ν T E W G := by
    constructor
    · intro s t hs hst htT z w
      have hcond : 0 ≤ s ∧ s ≤ t ∧ t ≤ T := ⟨hs, hst, htT⟩
      have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
      have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
      let y := trkS2_refFlow hEcl hTle hν0 w s z
      let γs : ℝ → Phase := fun u => ((y u).1, (y u).2 + trkS2_noise ν w s u)
      have hspec := trkS2_refFlow_spec hEcl hTle hν0 w hs_mem z
      have hRFcl : trkS2IsRefFrom ν Ecl s t z w γs := by
        have h := trkS2_isRefFrom_of_fieldSol hspec.1 hs ht_mem
        simpa [γs, y, hspec.2.1] using h
      have hcl : trkF2_IsRefFrom ν E s t z w γs :=
        trkF2_isRefFrom_of_clamp hclamp hs hst htT hRFcl
      have hG_eq : G s t z w = γs := by
        dsimp [G]
        rw [if_pos hcond]
      rwa [hG_eq]
    · intro s t hs hst htT z
      have hcond : 0 ≤ s ∧ s ≤ t ∧ t ≤ T := ⟨hs, hst, htT⟩
      have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
      have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
      have hcont := trkF2_refFlowPath_continuous_eval_from hEcl hTle hν0 hν1 hs_mem ht_mem
      have hmeas : Measurable (fun w : C(ℝ≥0, Pos) =>
          ((trkS2_refFlow hEcl hTle hν0 w s z t).1,
            (trkS2_refFlow hEcl hTle hν0 w s z t).2 + trkS2_noise ν w s t)) := by
        have hpair : Continuous (fun w : C(ℝ≥0, Pos) => (w, z)) :=
          continuous_id.prodMk continuous_const
        have hcomp := hcont.comp hpair
        simpa [Function.comp_def] using hcomp.measurable
      have hfun : (fun w : C(ℝ≥0, Pos) => (G s t z w) t) =
          fun w : C(ℝ≥0, Pos) =>
            ((trkS2_refFlow hEcl hTle hν0 w s z t).1,
              (trkS2_refFlow hEcl hTle hν0 w s z t).2 + trkS2_noise ν w s t) := by
        funext w
        dsimp [G]
        rw [if_pos hcond]
      rw [hfun]
      exact hmeas.aemeasurable
  refine ⟨G, hFlow, ?_⟩
  -- a.e. agreement with the reference path of `IsData`
  have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
    filter_upwards [wiener_ae_zero hD.wiener] with w hw
    simpa [noiseAt] using hw
  have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
  filter_upwards [hD.solves, hzero] with p hRef hpzero
  intro _hpzero t htT u hu
  have hcond : 0 ≤ (0 : ℝ) ∧ 0 ≤ t ∧ t ≤ T := ⟨le_refl 0, htT.1, htT.2⟩
  have hγ_ref : IsRef ν E T p.1 p.2 (γ p) := hRef
  have hγ_cl : IsRef ν Ecl T p.1 p.2 (γ p) :=
    trkF2_isRef_clamp hTle hclamp hγ_ref
  have hRFγ : trkS2IsRefFrom ν Ecl 0 t p.1 p.2 (γ p) := by
    have h0 := trkS3_isRef_to_refFrom hTle hγ_cl hpzero
    -- restrict from `[0,T]` to `[0,t]`
    rcases h0 with ⟨hcont, hint, hstart, hpos, hvel⟩
    refine ⟨hcont.mono ?_, ?_, hstart, ?_, ?_⟩
    · intro r hr; exact ⟨hr.1, hr.2.trans htT.2⟩
    · have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
        rw [uIcc_of_le htT.1, uIcc_of_le hTle]
        exact Icc_subset_Icc le_rfl htT.2
      exact hint.mono_set hsub
    · intro r hr; exact hpos r ⟨hr.1, hr.2.trans htT.2⟩
    · intro r hr; exact hvel r ⟨hr.1, hr.2.trans htT.2⟩
  let y := trkS2_refFlow hEcl hTle hν0 p.2 0 p.1
  have hspec := trkS2_refFlow_spec hEcl hTle hν0 p.2 (s := 0) ⟨le_refl 0, hTle⟩ p.1
  have hRFG : trkS2IsRefFrom ν Ecl 0 t p.1 p.2
      (fun v => ((y v).1, (y v).2 + trkS2_noise ν p.2 0 v)) := by
    have h := trkS2_isRefFrom_of_fieldSol (t := t) (p := p.2) hspec.1 (le_refl 0) ⟨htT.1, htT.2⟩
    simpa [y, hspec.2.1] using h
  have hFB := (trkS2_refFieldBound hEcl hTle hν0 p.2 0 ⟨le_refl 0, hTle⟩).2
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
