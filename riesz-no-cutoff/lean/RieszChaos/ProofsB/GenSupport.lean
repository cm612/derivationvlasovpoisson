module

public import RieszChaos.ProofsB.PathwiseComparisonJoint
public import RieszChaos.ProofsB.PathwiseComparisonEstimate
public import RieszChaos.ProofsB.PathwiseComparisonBadSet
public import RieszChaos.ProofsB.PathwiseComparisonGoodSet
public import RieszChaos.ProofsB.PathwisePointwise
public import RieszChaos.ProofsB.GaussianFinite

/-!
# Generic reference-law support for the liminf and finite assemblies

Reference-law parametric versions of the auxiliary pathwise-comparison and
expected-field estimates that are hard-coded to the Gaussian reference law in
`PathwiseComparisonEstimate`, `PathwiseComparisonBadSet`,
`PathwiseComparisonGoodSet`, `PathwisePointwise`, `FiniteAux` and
`GaussianFinite`.  The only reference-law dependence is through the field
estimate `pathLoss_eq_field_truncated_p32_closed` (which is already proved
for both reference laws) and measurability of the reference density.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

/-- Joint path-likelihood ratio for an arbitrary reference law and
one-particle density `W`, modified to be `0` outside `(0, T+1)`. -/
noncomputable def refPathRatioJoint {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N) (W : Phase → ℝ) (ref : PathLossReference)
    (p : ℝ × Config N) : ℝ := by
  classical
  exact if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
    pathReferenceRatio (m3pFlowMod S) f W ref p.1 p.2
  else 0

lemma measurable_refPathRatioJoint {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWc : Continuous W)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (ref : PathLossReference) :
    Measurable (refPathRatioJoint (T := T) (f := f) S W ref) := by
  classical
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hf0 : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hIoc : MeasurableSet {p : ℝ × Config N | p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)} :=
    MeasurableSet.preimage measurableSet_Ioc measurable_fst
  let Num : ℝ × Config N → ℝ := fun p => ∏ i : Fin N, f 0 (p.2 i)
  have hNum : Measurable Num := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hf0.comp ((measurable_pi_apply i).comp measurable_snd)
  let FlowI : ℝ × Config N → Config N := fun p =>
    if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then m3pFlowMod S p.1 p.2 else 0
  have hFlowI : Measurable FlowI := by
    have h0 := m3p_measurable_flowMod_joint hS (le_of_lt hbase.hT)
    have hfun : (fun p : ℝ × Config N =>
        if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then m3pFlowMod S p.1 p.2 else 0) =
        FlowI := rfl
    rw [← hfun]
    exact h0
  have hWcomp : ∀ i : Fin N, Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
        W (m3pFlowMod S p.1 p.2 i) else 0) := by
    intro i
    have h1 : Measurable (fun p : ℝ × Config N => W (FlowI p i)) :=
      hWc.measurable.comp ((measurable_pi_apply i).comp hFlowI)
    have hfun : (fun p : ℝ × Config N =>
        if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
          W (m3pFlowMod S p.1 p.2 i) else 0) =
        fun p : ℝ × Config N =>
          if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then W (FlowI p i) else 0 := by
      funext p
      by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)
      · have hFv : FlowI p = m3pFlowMod S p.1 p.2 := if_pos hp
        simp only [hp, ↓reduceIte, hFv]
      · simp only [hp, ↓reduceIte, FlowI]
    rw [hfun]
    exact Measurable.ite hIoc h1 measurable_const
  have hQmeas : ∀ i : Fin N, Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
        referenceOneParticleDensity f W N ref p.1 (m3pFlowMod S p.1 p.2 i) else 0) := by
    intro i
    cases ref with
    | gaussian =>
        have hfun : (fun p : ℝ × Config N =>
            if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
              referenceOneParticleDensity f W N .gaussian p.1 (m3pFlowMod S p.1 p.2 i) else 0) =
            m3pFCompFlowMod (T := T) (f := f) S i := by
          funext p
          by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) <;>
            simp [m3pFCompFlowMod, referenceOneParticleDensity, hp]
        rw [hfun]
        exact m3p_measurable_f_comp_flowMod hbase hS i
    | mixture =>
        have hF := m3p_measurable_f_comp_flowMod (T := T) (f := f) hbase hS i
        have hsum : Measurable (fun p : ℝ × Config N =>
            (1 - (N : ℝ)⁻¹) * m3pFCompFlowMod (T := T) (f := f) S i p +
              (N : ℝ)⁻¹ * (if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
                W (m3pFlowMod S p.1 p.2 i) else 0)) :=
          (measurable_const.mul hF).add (measurable_const.mul (hWcomp i))
        have hfun : (fun p : ℝ × Config N =>
            if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
              referenceOneParticleDensity f W N .mixture p.1 (m3pFlowMod S p.1 p.2 i) else 0) =
            fun p : ℝ × Config N =>
              (1 - (N : ℝ)⁻¹) * m3pFCompFlowMod (T := T) (f := f) S i p +
                (N : ℝ)⁻¹ * (if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
                  W (m3pFlowMod S p.1 p.2 i) else 0) := by
          funext p
          by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)
          · simp [m3pFCompFlowMod, referenceOneParticleDensity, hp]
          · simp [m3pFCompFlowMod, hp]
        rw [hfun]
        exact hsum
  let Den : ℝ × Config N → ℝ := fun p =>
    ∏ i : Fin N, if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
      referenceOneParticleDensity f W N ref p.1 (m3pFlowMod S p.1 p.2 i) else 0
  have hDen : Measurable Den :=
    Finset.measurable_prod _ fun i _ => hQmeas i
  have hquot : Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then Num p / Den p else 0) :=
    Measurable.ite hIoc (hNum.div hDen) measurable_const
  have hfun : (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then Num p / Den p else 0) =
      refPathRatioJoint (T := T) (f := f) S W ref := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)
    · have hDenVal : Den p = ∏ i : Fin N,
          referenceOneParticleDensity f W N ref p.1 (m3pFlowMod S p.1 p.2 i) := by
        dsimp [Den]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [hp]
      have hpr : refPathRatioJoint (T := T) (f := f) S W ref p = Num p / Den p := by
        simp only [refPathRatioJoint, hp, ite_true]
        unfold pathReferenceRatio
        rw [hDenVal]
      rw [hpr]
      simp [hp]
    · simp [refPathRatioJoint, hp]
  rwa [hfun] at hquot


lemma pathVN_time_average_good_measure_gen {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t c : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hc : 0 < c)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference}
    {Z0 : Config N} (hZ0 : Z0 ∉ collisionSet N)
    (hV : pathVN S f W ref t Z0 < c * t * Real.log (N : ℝ)) :
    (t / 4 : ℝ) ≤
      ∫ s in Set.Ioc (t / 2) t,
        (if (pathReferenceRatio S f W ref s Z0) ^ 2 ≤
            (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2 then (1 : ℝ) else 0) := by
  classical
  have hfree : IsCollisionFree Z0 :=
    (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let R : ℝ → ℝ := fun s => pathReferenceRatio S f W ref s Z0
  let f2 : ℝ → ℝ := fun s => (R s) ^ 2
  let M : ℝ := 2 * Real.exp (c * t * Real.log (N : ℝ))
  have hMpos : 0 < M := by
    dsimp [M]; positivity
  have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
  have hcontR : ContinuousOn R (profileTimeInterval T) :=
    continuousOn_pathReferenceRatio_of_profile (ref := ref) hbase
      (hWc) (hWnn) hN hS hfree
  have hsubprof : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro s hs
    exact ⟨hs.1, by linarith [hs.2, htT]⟩
  have hcontf : ContinuousOn f2 (Set.Icc (0 : ℝ) t) :=
    (hcontR.mono hsubprof).pow 2
  have hintIcc : IntegrableOn f2 (Set.Icc (0 : ℝ) t) volume :=
    hcontf.integrableOn_Icc
  have hintIoc : IntegrableOn f2 (Set.Ioc (0 : ℝ) t) volume :=
    hintIcc.mono_set Set.Ioc_subset_Icc_self
  let I : ℝ := ∫ s in Set.Ioc (0 : ℝ) t, f2 s
  have hInn : 0 ≤ I := by
    dsimp [I, f2]
    exact setIntegral_nonneg measurableSet_Ioc (fun s _ => sq_nonneg _)
  have hV' : (1 / 2 : ℝ) * Real.log ((1 / t) * I) <
      c * t * Real.log (N : ℝ) := by
    simpa [pathVN, R, f2, I, hZ0] using hV
  have hloglt : Real.log ((1 / t) * I) <
      2 * (c * t * Real.log (N : ℝ)) := by linarith
  have hlt_exp : (1 / t) * I <
      Real.exp (2 * (c * t * Real.log (N : ℝ))) :=
    Real.lt_exp_of_log_lt hloglt
  have hI_lt : I < t * Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
    have hmul := mul_lt_mul_of_pos_right hlt_exp ht0
    have hmul' : ((1 / t) * I) * t <
        Real.exp (2 * (c * t * Real.log (N : ℝ))) * t := hmul
    field_simp [ht0.ne'] at hmul'
    have hexp_eq : Real.exp (t * 2 * c * Real.log (N : ℝ)) =
        Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
      congr 1; ring
    rw [hexp_eq] at hmul'
    exact hmul'
  have hM_sq : M ^ 2 = 4 * Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
    dsimp [M]
    set x : ℝ := c * t * Real.log (N : ℝ)
    have hExpSq : Real.exp x * Real.exp x =
        Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [x]
      ring
    calc (2 * Real.exp x) ^ 2 = 4 * (Real.exp x * Real.exp x) := by ring
      _ = 4 * Real.exp (2 * (c * t * Real.log (N : ℝ))) := by rw [hExpSq]
  have hI_ltM : I < t * M ^ 2 / 4 := by
    have hEq : t * M ^ 2 / 4 =
        t * Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
      rw [hM_sq]
      ring
    rw [hEq]
    exact hI_lt
  let Iocc : Set ℝ := Set.Ioc (t / 2) t
  have hhalf_sub : Iocc ⊆ Set.Ioc (0 : ℝ) t := by
    intro s hs
    exact ⟨by linarith [ht0, hs.1], hs.2⟩
  have hIhalf_le : ∫ s in Iocc, f2 s ≤ I := by
    dsimp [Iocc, I]
    refine setIntegral_mono_set hintIoc ?_ ?_
    · exact Filter.Eventually.of_forall (fun s => sq_nonneg (R s))
    · exact Filter.Eventually.of_forall (fun s hs => hhalf_sub hs)
  have hint_half : IntegrableOn f2 Iocc volume := hintIoc.mono_set hhalf_sub
  have hIhalf_lt : ∫ s in Iocc, f2 s < t * M ^ 2 / 4 :=
    lt_of_le_of_lt hIhalf_le hI_ltM
  -- joint measurability of the likelihood-ratio process in time
  have hg_meas : Measurable (fun s : ℝ =>
      ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)) := by
    have hJ := ProofsB.measurable_refPathRatioJoint (T := T) (f := f) (N := N) hbase hWc hS ref
    exact hJ.comp (measurable_id.prodMk measurable_const)
  have hg_eq : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (s, Z0) = R s := by
    intro s hs
    have hsIocT : s ∈ Set.Ioc (0 : ℝ) (T + 1) :=
      ⟨hs.1, by linarith [hs.2, htT]⟩
    have hmod : ProofsB.m3pFlowMod S s Z0 = S s Z0 := by
      simp [ProofsB.m3pFlowMod, hZ0]
    dsimp [R]
    simp [ProofsB.refPathRatioJoint, hsIocT, pathReferenceRatio, hmod]
  let g : ℝ → ℝ := fun s => ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)
  let μI : Measure ℝ := volume.restrict Iocc
  let Bg : Set ℝ := {s : ℝ | M ^ 2 < (g s) ^ 2}
  let Ag : Set ℝ := {s : ℝ | (g s) ^ 2 ≤ M ^ 2}
  have hBg_meas : MeasurableSet Bg :=
    measurableSet_lt measurable_const (hg_meas.pow measurable_const)
  have hAg_meas : MeasurableSet Ag :=
    measurableSet_le (hg_meas.pow measurable_const) measurable_const
  have hle_eq : {s : ℝ | M ^ 2 ≤ f2 s} =ᵐ[μI] {s : ℝ | M ^ 2 ≤ (g s) ^ 2} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have heq := hg_eq s (hhalf_sub hs)
    dsimp [f2, g]
    by_cases hR : M ^ 2 ≤ R s ^ 2
    · have hg' : M ^ 2 ≤
          (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)) ^ 2 := by
        rwa [heq]
      simp [hR, hg']
    · have hg' : ¬ M ^ 2 ≤
          (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)) ^ 2 := by
        rwa [heq]
      simp [hR, hg']
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μI) (f := f2) (Filter.Eventually.of_forall (fun s => sq_nonneg (R s)))
    hint_half (M ^ 2)
  have hmark_g : M ^ 2 * μI.real {s : ℝ | M ^ 2 ≤ (g s) ^ 2} ≤
      ∫ s in Iocc, f2 s := by
    have hrew : μI.real {s : ℝ | M ^ 2 ≤ (g s) ^ 2} =
        μI.real {s : ℝ | M ^ 2 ≤ f2 s} := (measureReal_congr hle_eq).symm
    rw [hrew]
    exact hmark
  have hBg_lt : μI.real Bg < t / 4 := by
    have hsub : Bg ⊆ {s : ℝ | M ^ 2 ≤ (g s) ^ 2} :=
      fun s hs => (show M ^ 2 ≤ (g s) ^ 2 from le_of_lt hs)
    have hmono := measureReal_mono (μ := μI) hsub
    have h1 : μI.real Bg ≤ (∫ s in Iocc, f2 s) / M ^ 2 := by
      calc μI.real Bg ≤ μI.real {s : ℝ | M ^ 2 ≤ (g s) ^ 2} := hmono
        _ = (M ^ 2 * μI.real {s : ℝ | M ^ 2 ≤ (g s) ^ 2}) / M ^ 2 := by
            field_simp [hM2pos.ne']
        _ ≤ (∫ s in Iocc, f2 s) / M ^ 2 :=
            div_le_div_of_nonneg_right hmark_g hM2pos.le
    have h2 : (∫ s in Iocc, f2 s) / M ^ 2 < t / 4 := by
      rw [div_lt_iff₀ hM2pos]
      have hEq : t / 4 * M ^ 2 = t * M ^ 2 / 4 := by ring
      rw [hEq]
      exact hIhalf_lt
    exact lt_of_le_of_lt h1 h2
  have hAg_compl : Ag = Bgᶜ := by
    ext s
    simp only [Ag, Bg, Set.mem_setOf_eq, Set.mem_compl_iff]
    exact not_lt.symm
  have hμuniv : μI.real Set.univ = t / 2 := by
    have hvol : volume Iocc = ENNReal.ofReal (t / 2) := by
      dsimp [Iocc]
      rw [Real.volume_Ioc]
      congr 1
      ring
    dsimp [μI]
    rw [Measure.real_def, Measure.restrict_apply_univ, hvol]
    simp [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ t / 2)]
  have hAg_real : μI.real Ag = t / 2 - μI.real Bg := by
    have hc := measureReal_compl (μ := μI) hBg_meas
    rw [← hAg_compl] at hc
    rw [hc, hμuniv]
  have hAg_gt : t / 4 < μI.real Ag := by
    rw [hAg_real]
    linarith [hBg_lt]
  have hindicator : ∫ s, (if (g s) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0) ∂μI =
      μI.real Ag := by
    have hfun : (fun s : ℝ => (if (g s) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0)) =
        Ag.indicator (fun _ : ℝ => (1 : ℝ)) := by
      funext s
      by_cases hs : (g s) ^ 2 ≤ M ^ 2
      · have hmem : s ∈ Ag := hs
        simp [Set.indicator, hmem, hs]
      · have hmem : s ∉ Ag := fun h => hs h
        simp [Set.indicator, hmem, hs]
    rw [hfun]
    have hi := integral_indicator_const (μ := μI) (e := (1 : ℝ)) (s := Ag) hAg_meas
    simpa using hi
  have hfun_ae : (fun s : ℝ => (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0))
      =ᵐ[μI] fun s : ℝ => (if (g s) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have heq := hg_eq s (hhalf_sub hs)
    dsimp [f2, g]
    by_cases hR : R s ^ 2 ≤ M ^ 2
    · have hg' : (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)) ^ 2 ≤ M ^ 2 := by
        rwa [heq]
      simp [hR, hg']
    · have hg' : ¬ (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)) ^ 2 ≤ M ^ 2 := by
        rwa [heq]
      simp [hR, hg']
  calc t / 4 ≤ μI.real Ag := le_of_lt hAg_gt
    _ = ∫ s, (if (g s) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0) ∂μI := hindicator.symm
    _ = ∫ s, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) ∂μI :=
        (integral_congr_ae hfun_ae).symm
    _ = ∫ s in Iocc, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) := rfl

end

end RieszChaos.ProofsB
