module

public import VPFPChaos.Tracking.S2.VolumeDetStep
public import VPFPChaos.Tracking.S2.SmoothDeriv
public import VPFPChaos.Tracking.S2.SpatialDensityMain
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Phase-volume preservation for the S2 fixed-noise flow

This file proves that for a bounded Lipschitz field `E` which is `C¹` in space, the
canonical fixed-noise flow map `trkS2_flowMap` preserves phase-space Lebesgue measure on
`[s,t] ⊆ [0,T]`.  The proof factors the flow map into the unshifted flow and a velocity
translation, applies the change-of-variables formula using `det (D_z G) = 1` from
`VolumeDetStep`, and transports the result through the translation.  It also derives the
frozen interface targets `trkS2WeightDensity` and `trkS2FInDensity` for `C¹` fields.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2

namespace VPFPChaos.Tracking.S2


/-- For a `C¹` reference field and `0 ≤ s ≤ t ≤ T`, the canonical fixed-noise flow map
preserves phase-space Lebesgue measure. -/
theorem trkS2_flowMap_volumePreserving_of_contDiff
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hE_cd : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x))
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Measure.map (trkS2_flowMap hE hT hν p s t) volume = volume := by
  classical
  have hsT : s ≤ T := hst.trans htT
  have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hsT⟩
  have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
  let F := trkS2_refField T ν E p s
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν hE p hs hsT
  have hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r) := by
    intro r hr
    exact trkS2_refField_contDiff hT hE_cd ν s p hr
  have htr : ∀ r ∈ Icc (0 : ℝ) T, ∀ w : Phase,
      LinearMap.trace ℝ Phase (fderiv ℝ (F r) w) = 0 := by
    intro r hr w
    exact trkS2_trace_refField_fderiv_zero hT hE_cd ν s p hr w
  let γ : Phase → ℝ → Phase := fun z => trkS2_refFlow hE hT hν p s z
  have hγsol : ∀ z : Phase, trkS2_IsSolOn F s T (γ z) := fun z =>
    (trkS2_refFlow_spec hE hT hν p hs_mem z).1
  have hγ0 : ∀ z : Phase, γ z s = z := fun z =>
    (trkS2_refFlow_spec hE hT hν p hs_mem z).2.1
  have hγmeas : ∀ z : Phase, Measurable (γ z) := fun z =>
    (trkS2_refFlow_spec hE hT hν p hs_mem z).2.2
  let G : Phase → Phase := fun z => γ z t
  have hG_deriv : ∀ z : Phase,
      HasFDerivAt G (trkS2_varLin hFB hC1 (hγmeas z) hs hsT z t ht_mem) z := by
    intro z
    exact trkS2_hasFDerivAt_endpoint hFB hC1 hs hsT hγsol hγ0 hγmeas z t ht_mem
  have hdet_one : ∀ z : Phase,
      LinearMap.det ((trkS2_varLin hFB hC1 (hγmeas z) hs hsT z t ht_mem :
        Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) = 1 := by
    intro z
    exact trkS2_varLin_det_eq_one hFB hC1 htr (hγmeas z) hs hsT ht_mem
  -- bijectivity of the flow map and hence of G
  have hΦeq : trkS2FlowEq ν E T (trkS2_flowMap hE hT hν) :=
    trkS2_flowMap_flowEq hE hT hν
  have hΦbij : Function.Bijective (trkS2_flowMap hE hT hν p s t) :=
    trkS2_flowEq_bijective hE hν hT hΦeq p hs hst htT
  let c : Phase := ((0 : Pos), trkS2_noise ν p s t)
  have hflow_eq : ∀ z : Phase, trkS2_flowMap hE hT hν p s t z = G z + c := by
    intro z
    unfold trkS2_flowMap
    rw [dif_pos (show s ∈ Icc (0 : ℝ) T ∧ t ∈ Icc s T from ⟨hs_mem, ht_mem⟩)]
    ext <;> simp [G, γ, c]
  have hG_inj : Function.Injective G := by
    intro z₁ z₂ hz
    apply hΦbij.1
    rw [hflow_eq z₁, hflow_eq z₂, hz]
  have hG_surj : Function.Surjective G := by
    intro w
    obtain ⟨z, hz⟩ := hΦbij.2 (w + c)
    refine ⟨z, ?_⟩
    have h := hflow_eq z
    have h2 : G z + c = w + c := by rw [← h, hz]
    exact add_right_cancel h2
  have hG_cont : Continuous G := by
    have hΦcont : Continuous (trkS2_flowMap hE hT hν p s t) :=
      trkS2_flowEq_continuous hE hν hT hΦeq p hs hst htT
    have heq : G = fun z => trkS2_flowMap hE hT hν p s t z - c := by
      funext z
      rw [hflow_eq z]
      abel
    rw [heq]
    exact hΦcont.sub continuous_const
  have hG_meas : Measurable G := hG_cont.measurable
  -- change of variables for G
  haveI : Measure.IsAddHaarMeasure (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  haveI : Measure.IsAddRightInvariant (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hmapG : Measure.map G volume = volume := by
    let f' : Phase → (Phase →L[ℝ] Phase) := fun z =>
      trkS2_varLin hFB hC1 (hγmeas z) hs hsT z t ht_mem
    have hcov := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
      (μ := (volume : Measure Phase)) (s := Set.univ) (f := G) (f' := f')
      (MeasurableSet.univ.nullMeasurableSet)
      (fun z _ => (hG_deriv z).hasFDerivWithinAt)
      (by
        intro z₁ _ z₂ _ h
        exact hG_inj h)
    have hdens : (fun x : Phase => ENNReal.ofReal |(f' x).det|) = fun _ => (1 : ℝ≥0∞) := by
      funext x
      have hx : (f' x).det = 1 := by
        simpa [f'] using hdet_one x
      rw [hx]
      norm_num
    rw [hdens] at hcov
    rw [show (fun _ : Phase => (1 : ℝ≥0∞)) = (1 : Phase → ℝ≥0∞) from rfl,
      withDensity_one, Measure.restrict_univ] at hcov
    have himage : G '' Set.univ = Set.univ := by
      rw [Set.image_univ, Set.range_eq_univ]
      exact hG_surj
    rwa [himage, Measure.restrict_univ] at hcov
  -- translate by the fixed velocity shift
  have htrans_meas : Measurable (fun w : Phase => w + c) := by fun_prop
  have hcomp_meas : Measurable (fun z : Phase => G z + c) := htrans_meas.comp hG_meas
  have hmap_shift : Measure.map (fun z : Phase => G z + c) volume = volume := by
    have h1 : Measure.map (fun z : Phase => G z + c) volume =
        Measure.map (fun w : Phase => w + c) (Measure.map G volume) := by
      rw [Measure.map_map htrans_meas hG_meas]
      rfl
    rw [h1, hmapG, MeasureTheory.map_add_right_eq_self volume c]
  have hfun : trkS2_flowMap hE hT hν p s t = fun z : Phase => G z + c := by
    funext z
    exact hflow_eq z
  rw [hfun]
  exact hmap_shift

/-- Any family satisfying the reference flow equation, for a `C¹` field, preserves
phase-space Lebesgue measure. -/
theorem trkS2_flowEq_volumePreserving_of_contDiff
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hE_cd : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x))
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Measure.map (Φ p s t) volume = volume := by
  rw [trkS2_flowEq_eq_flowMap hE hT hν hΦ p hs hst htT]
  exact trkS2_flowMap_volumePreserving_of_contDiff hT hν hE hE_cd p hs hst htT


/-- `trkS2WeightDensity` for `C¹` fields, from the `C¹` phase-volume preservation theorem. -/
theorem trkS2WeightDensity_proved : trkS2WeightDensity := by
  intro T C₀ m κ lam hT hm hκ hlam
  refine ⟨trkS2_weightDensityConst T C₀ m lam, ?_, ?_⟩
  · unfold trkS2_weightDensityConst
    have hK : 0 ≤ 1 + 2 / lam := by
      have h2 : 0 < 2 / lam := by positivity
      linarith
    have hB : 0 ≤ (1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
        trkX2_velInt ((lam / 2) / 2) :=
      mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (trkX2_velInt_nonneg _)
    have hle := le_max_left
      ((1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
        trkX2_velInt ((lam / 2) / 2))
      ((1 + 2 / lam) * trkX2_posInt m * trkX2_velInt (lam / 2))
    linarith
  · intro ν hν0 hν1 E hE_bdd hE_lip hE_cd hE_meas Φ hΦ p s t hs hst htT
    let hE : trkS2_FieldData T C₀ E :=
      ⟨hE_bdd, hE_lip, fun r hr => (hE_cd r hr).continuous, hE_meas⟩
    exact trkS2_weight_densityMass hT hm hκ hlam hν0 hν1 hE_bdd hE_lip hE_cd hE_meas hΦ
      (fun p s t hs hst htT =>
        trkS2_flowEq_continuous hE hν0 hT.le hΦ p hs hst htT)
      (fun p s t hs hst htT =>
        trkS2_flowEq_volumePreserving_of_contDiff hT.le hν0 hE hE_cd hΦ p hs hst htT)
      p hs hst htT

/-- `trkS2FInDensity` for `C¹` fields, from the `C¹` phase-volume preservation theorem. -/
theorem trkS2FInDensity_proved : trkS2FInDensity := by
  intro T C₀ m κ hT hm hκ
  refine ⟨trkS2_fInDensityConst T C₀ m κ, ?_, ?_⟩
  · unfold trkS2_fInDensityConst
    have h0 : (0 : ℝ) ≤ max 0 (max (C₀ * Real.exp (κ * (C₀ * T) ^ 2) * trkX2_velInt (κ / 2))
        (C₀ * (trkX2_posInt m * trkX2_velInt κ))) := le_max_left _ _
    linarith
  · intro ν hν0 hν1 E hE_bdd hE_lip hE_cd hE_meas fIn hfInm hfInnn hfInb Φ hΦ p s t hs hst htT
    let hE : trkS2_FieldData T C₀ E :=
      ⟨hE_bdd, hE_lip, fun r hr => (hE_cd r hr).continuous, hE_meas⟩
    exact trkS2_fIn_densityMass hT hm hκ hν0 hν1 hE_bdd hE_lip hE_cd hE_meas
      hfInm hfInnn hfInb hΦ
      (fun p s t hs hst htT =>
        trkS2_flowEq_continuous hE hν0 hT.le hΦ p hs hst htT)
      (fun p s t hs hst htT =>
        trkS2_flowEq_volumePreserving_of_contDiff hT.le hν0 hE hE_cd hΦ p hs hst htT)
      p hs hst htT


/-- Both spatial-density targets of block S2 for `C¹` fields. -/
theorem trkS2WeightAndFInDensity_proved : trkS2WeightDensity ∧ trkS2FInDensity :=
  ⟨trkS2WeightDensity_proved, trkS2FInDensity_proved⟩


/-- Uniform statement of `C¹`-field phase-volume preservation in the same shape as the
`hVol` premise of the flow assembly, with the additional spatial `C¹` hypothesis. -/
theorem trkS2FlowMapVolumePreservingC1 :
    ∀ (T C₀ : ℝ) (E : ℝ → Pos → Pos) (ν : ℝ)
      (hE : trkS2_FieldData T C₀ E)
      (hE_cd : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x))
      (hν : 0 ≤ ν) (hT : 0 ≤ T)
      (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
        Measure.map (trkS2_flowMap hE hT hν p s t) volume = volume := by
  intro T C₀ E ν hE hE_cd hν hT p s t hs hst htT
  exact trkS2_flowMap_volumePreserving_of_contDiff hT hν hE hE_cd p hs hst htT

end VPFPChaos.Tracking.S2
