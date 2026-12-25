module

public import RieszChaos.ProofsB.MixtureCLT
public import RieszChaos.ProofsB.M2MixLoss
public import RieszChaos.ProofsB.M2MixGoodSet
public import RieszChaos.ProofsB.AssemblyAux
public import RieszChaos.ProofsB.TubeSequence
public import RieszChaos.ProofsB.FiniteAux
public import RieszChaos.ProofsB.ChangeMeasure
public import RieszChaos.ProofsB.CLTGeneral
public import RieszChaos.ProofsB.BackwardAdjointProof
public import RieszChaos.ProofsB.GaussianSeparationReduction

/-!
# Auxiliary lemmas for the mixture path-loss headline assembly
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
open scoped Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

open RieszChaos.Proofs RieszChaos.ProofsB RieszChaos.ProofsB.Mixture

/-! ## Empirical-field congruence for a.e. equal tests -/

lemma empiricalField_pi_ae_eq {μ : Measure Phase} [IsFiniteMeasure μ]
    {a b : Phase → ℝ} (h : a =ᵐ[μ] b) (N : ℕ) :
    (fun Z : Config N => empiricalField a Z) =ᵐ[Measure.pi (fun _ : Fin N => μ)]
      (fun Z : Config N => empiricalField b Z) := by
  classical
  let s0 : Set Phase := {z : Phase | a z ≠ b z}
  have hs0 : μ s0 = 0 := by
    have h0 : ∀ᵐ z ∂μ, a z = b z := h
    rwa [ae_iff] at h0
  let U : Set (Config N) := ⋃ i : Fin N, (fun Z : Config N => Z i) ⁻¹' s0
  have hUzero : Measure.pi (fun _ : Fin N => μ) U = 0 := by
    refine measure_iUnion_null fun i => ?_
    exact Measure.pi_eval_preimage_null (μ := fun _ : Fin N => μ) hs0
  filter_upwards [compl_mem_ae_iff.mpr hUzero] with Z hZ
  have hcoord : ∀ i : Fin N, a (Z i) = b (Z i) := by
    intro i
    have hi : Z i ∉ s0 := fun hmem => hZ (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    simpa [s0] using hi
  simp only [empiricalField_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => hcoord i

/-! ## Time-average lower bound on the good likelihood times -/

/-- Pointwise version: on `{V_N(t) < c t log N}` outside the collision set,
at least `t/4` of the times in `(t/2,t]` have likelihood ratio at most
`2 exp(c t log N)`. -/
lemma mixture_pathVN_time_average_good_measure_pointwise
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {t c : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    (hc : 0 < c) {Z0 : Config N} (hZ0 : Z0 ∉ collisionSet N)
    (hV : pathVN S f W .mixture t Z0 < c * t * Real.log (N : ℝ)) :
    (t / 4 : ℝ) ≤
      ∫ s in Set.Ioc (t / 2) t,
        (if (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤
            (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2 then (1 : ℝ) else 0) := by
  classical
  have hfree : IsCollisionFree Z0 := (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let R : ℝ → ℝ := fun s => pathReferenceRatio S f W .mixture s Z0
  let f2 : ℝ → ℝ := fun s => (R s) ^ 2
  let M : ℝ := 2 * Real.exp (c * t * Real.log (N : ℝ))
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
  have hcontR : ContinuousOn R (profileTimeInterval T) :=
    continuousOn_pathReferenceRatio_of_profile hbase hW.continuous hW.nonneg hN hS hfree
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
    have hexp_eq : t * 2 * c * Real.log (N : ℝ) =
        2 * (c * t * Real.log (N : ℝ)) := by ring
    rw [hexp_eq] at hmul'
    exact hmul'
  have hM_sq : M ^ 2 = 4 * Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
    dsimp [M]
    set x : ℝ := c * t * Real.log (N : ℝ)
    have hExpSq : Real.exp x * Real.exp x =
        Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    calc (2 * Real.exp x) ^ 2 = 4 * (Real.exp x * Real.exp x) := by ring
      _ = 4 * Real.exp (2 * (c * t * Real.log (N : ℝ))) := by rw [hExpSq]
  have hI_ltM : I < t * M ^ 2 / 4 := by
    have hEq : t * M ^ 2 / 4 = t * Real.exp (2 * (c * t * Real.log (N : ℝ))) := by
      rw [hM_sq]; ring
    rw [hEq]; exact hI_lt
  let Iocc : Set ℝ := Set.Ioc (t / 2) t
  have hocc_sub : Iocc ⊆ Set.Ioc (0 : ℝ) t := by
    intro s hs; exact ⟨by linarith [ht0, hs.1], hs.2⟩
  have hocc_subIcc : Iocc ⊆ Set.Icc (0 : ℝ) t := by
    intro s hs; exact ⟨le_of_lt (by linarith [ht0, hs.1]), hs.2⟩
  have hint_half : IntegrableOn f2 Iocc volume := hintIoc.mono_set hocc_sub
  have hIhalf_le : ∫ s in Iocc, f2 s ≤ I := by
    dsimp [Iocc, I]
    refine setIntegral_mono_set hintIoc ?_ ?_
    · exact Filter.Eventually.of_forall (fun s => sq_nonneg (R s))
    · exact Filter.Eventually.of_forall (fun s hs => hocc_sub hs)
  have hIhalf_lt : ∫ s in Iocc, f2 s < t * M ^ 2 / 4 :=
    lt_of_le_of_lt hIhalf_le hI_ltM
  let ν : Measure ℝ := volume.restrict Iocc
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    have hvol : volume Iocc = ENNReal.ofReal (t / 2) := by
      dsimp [Iocc]
      rw [Real.volume_Ioc]
      congr 1
      ring
    show ν Set.univ < ⊤
    dsimp [ν]
    rw [Measure.restrict_apply_univ, hvol]
    exact ENNReal.ofReal_lt_top
  have hintν : Integrable f2 (volume.restrict Iocc) := hint_half
  let Bad : Set ℝ := {s : ℝ | M ^ 2 < f2 s}
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := ν) (f := f2) (Filter.Eventually.of_forall (fun s => sq_nonneg (R s)))
    hintν (M ^ 2)
  have hBad_le : M ^ 2 * ν.real {s : ℝ | M ^ 2 ≤ f2 s} ≤ ∫ s in Iocc, f2 s := by
    have hval : ∫ s, f2 s ∂ν = ∫ s in Iocc, f2 s := rfl
    have hmark' : M ^ 2 * ν.real {s : ℝ | M ^ 2 ≤ f2 s} ≤ ∫ s, f2 s ∂ν := by
      simpa [ν] using hmark
    simpa [hval] using hmark'
  have hBad_sub : Bad ⊆ {s : ℝ | M ^ 2 ≤ f2 s} := by
    intro s hs
    dsimp [Bad] at hs ⊢
    exact le_of_lt hs
  have hBad_lt : ν.real Bad < t / 4 := by
    have hmono := measureReal_mono (μ := ν) hBad_sub
    have h1 : ν.real Bad ≤ (∫ s in Iocc, f2 s) / M ^ 2 := by
      calc ν.real Bad ≤ ν.real {s : ℝ | M ^ 2 ≤ f2 s} := hmono
        _ = (M ^ 2 * ν.real {s : ℝ | M ^ 2 ≤ f2 s}) / M ^ 2 := by
            field_simp [hM2pos.ne']
        _ ≤ (∫ s in Iocc, f2 s) / M ^ 2 :=
            div_le_div_of_nonneg_right hBad_le hM2pos.le
    have h2 : (∫ s in Iocc, f2 s) / M ^ 2 < t / 4 := by
      rw [div_lt_iff₀ hM2pos]
      have hEq : t / 4 * M ^ 2 = t * M ^ 2 / 4 := by ring
      rw [hEq]; exact hIhalf_lt
    exact lt_of_le_of_lt h1 h2
  -- measurability of the good set on the restricted interval
  have hcont_occ : ContinuousOn f2 Iocc := hcontf.mono hocc_subIcc
  obtain ⟨u, hu_closed, hu_eq⟩ :=
    (continuousOn_iff_isClosed.mp hcont_occ) (Set.Iic (M ^ 2)) isClosed_Iic
  let GoodMeas : Set ℝ := Iocc ∩ f2 ⁻¹' Set.Iic (M ^ 2)
  have hGood_eq : GoodMeas = u ∩ Iocc := by
    dsimp [GoodMeas]
    rw [Set.inter_comm, hu_eq]
  have hGood_meas : MeasurableSet GoodMeas := by
    rw [hGood_eq]
    exact hu_closed.measurableSet.inter measurableSet_Ioc
  let BadI : Set ℝ := Iocc ∩ Bad
  have hBadI_eq : BadI = Iocc \ GoodMeas := by
    ext s
    constructor
    · rintro ⟨hsI, hsBad⟩
      refine ⟨hsI, ?_⟩
      intro hgood
      have hle : f2 s ≤ M ^ 2 := hgood.2
      have hgt : M ^ 2 < f2 s := hsBad
      linarith
    · rintro ⟨hsI, hnot⟩
      refine ⟨hsI, ?_⟩
      dsimp [Bad]
      have hle : ¬ f2 s ≤ M ^ 2 := fun hle => hnot ⟨hsI, hle⟩
      exact lt_of_not_ge hle
  have hBadI_meas : MeasurableSet BadI := by
    rw [hBadI_eq]
    exact measurableSet_Ioc.diff hGood_meas
  -- ν ignores the complement of `Iocc`
  have hν_compl : ν Ioccᶜ = 0 := by
    dsimp [ν, Iocc]
    rw [Measure.restrict_apply measurableSet_Ioc.compl]
    simp
  have hBad_eq_BadI : ν.real Bad = ν.real BadI := by
    have hBadI_sub_Bad : BadI ⊆ Bad := Set.inter_subset_right
    have hle1 : ν.real BadI ≤ ν.real Bad := measureReal_mono hBadI_sub_Bad
    have hBad_sub_union : Bad ⊆ BadI ∪ Ioccᶜ := by
      intro s hs
      by_cases h : s ∈ Iocc
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr h
    have hle2 : ν.real Bad ≤ ν.real (BadI ∪ Ioccᶜ) := measureReal_mono hBad_sub_union
    have hzero : ν.real Ioccᶜ = 0 := by
      rw [Measure.real_def, hν_compl]; simp
    have hunion : ν.real (BadI ∪ Ioccᶜ) ≤ ν.real BadI + ν.real Ioccᶜ :=
      measureReal_union_le _ _
    have hle3 : ν.real Bad ≤ ν.real BadI := by
      calc ν.real Bad ≤ ν.real (BadI ∪ Ioccᶜ) := hle2
        _ ≤ ν.real BadI + ν.real Ioccᶜ := hunion
        _ = ν.real BadI := by rw [hzero, add_zero]
    exact le_antisymm hle3 hle1
  have hBadI_eq_compl : ν.real BadI = t / 2 - ν.real GoodMeas := by
    have hν_univ : ν.real Set.univ = t / 2 := by
      have hvol : volume Iocc = ENNReal.ofReal (t / 2) := by
        dsimp [Iocc]; rw [Real.volume_Ioc]; congr 1; ring
      dsimp [ν]
      rw [Measure.real_def, Measure.restrict_apply_univ, hvol]
      simp [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ t / 2)]
    -- BadI = Iocc \ GoodMeas and ν(Ioccᶜ)=0, so ν.real BadI = ν.real GoodMeasᶜ
    have hBadI_sub_compl : BadI ⊆ GoodMeasᶜ := by
      intro s hs
      rw [Set.mem_compl_iff]
      intro hgood
      have hle : f2 s ≤ M ^ 2 := hgood.2
      have hgt : M ^ 2 < f2 s := hs.2
      linarith
    have hcompl_sub_union : GoodMeasᶜ ⊆ BadI ∪ Ioccᶜ := by
      intro s hs
      by_cases h : s ∈ Iocc
      · left
        refine ⟨h, ?_⟩
        dsimp [Bad]
        exact lt_of_not_ge fun hle => hs ⟨h, hle⟩
      · right; exact h
    have hν_c : ν.real GoodMeasᶜ = ν.real BadI := by
      have h1 : ν.real BadI ≤ ν.real GoodMeasᶜ := measureReal_mono hBadI_sub_compl
      have h2 : ν.real GoodMeasᶜ ≤ ν.real (BadI ∪ Ioccᶜ) := measureReal_mono hcompl_sub_union
      have hzero : ν.real Ioccᶜ = 0 := by
        rw [Measure.real_def, hν_compl]; simp
      have h3 : ν.real (BadI ∪ Ioccᶜ) ≤ ν.real BadI + ν.real Ioccᶜ :=
        measureReal_union_le _ _
      have h4 : ν.real GoodMeasᶜ ≤ ν.real BadI := by
        calc ν.real GoodMeasᶜ ≤ ν.real (BadI ∪ Ioccᶜ) := h2
          _ ≤ ν.real BadI + ν.real Ioccᶜ := h3
          _ = ν.real BadI := by rw [hzero, add_zero]
      exact le_antisymm h4 h1
    have hcompl := measureReal_compl (μ := ν) hGood_meas
    rw [hν_univ] at hcompl
    rw [← hν_c, hcompl]
  have hGood_gt : t / 4 < ν.real GoodMeas := by
    have hBad_val : ν.real Bad < t / 4 := hBad_lt
    rw [hBad_eq_BadI, hBadI_eq_compl] at hBad_val
    linarith
  have hgood_integral : ∫ s in Iocc, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) =
      ν.real GoodMeas := by
    have hind_eq : (fun s : ℝ => (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0)) =ᵐ[ν]
        GoodMeas.indicator (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hmem : s ∈ GoodMeas ↔ f2 s ≤ M ^ 2 := by
        simp [GoodMeas, hs]
      by_cases hc : f2 s ≤ M ^ 2
      · have hmem' : s ∈ GoodMeas := hmem.mpr hc
        simp [Set.indicator, hc, hmem']
      · have hmem' : s ∉ GoodMeas := fun h => hc (hmem.mp h)
        simp [Set.indicator, hc, hmem']
    rw [show ∫ s in Iocc, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) =
        ∫ s, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) ∂ν from rfl]
    rw [integral_congr_ae hind_eq]
    have hi := integral_indicator_const (μ := ν) (e := (1 : ℝ)) (s := GoodMeas) hGood_meas
    simpa [Measure.real_def] using hi
  have hf2_eq_R : ∀ s, f2 s = (pathReferenceRatio S f W .mixture s Z0) ^ 2 := fun s => rfl
  calc (t / 4 : ℝ) ≤ ν.real GoodMeas := le_of_lt hGood_gt
    _ = ∫ s in Iocc, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) := hgood_integral.symm
    _ = ∫ s in Set.Ioc (t / 2) t,
        (if (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤
            (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2 then (1 : ℝ) else 0) := by
          rfl

/-- Integrated form of the time-average lower bound: on
`{V_N(t) < c t log N}`, the average over `(t/2,t]` of the probability of the
same event intersected with `{R_s² ≤ (2 exp(c t log N))²}` is at least
`(t/4)` times the probability of `{V_N(t) < c t log N}`. -/
lemma mixture_pathVN_time_average_good_measure_average
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {t c : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    (hc : 0 < c) :
    Integrable (fun s : ℝ =>
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            pathVN S f W .mixture t Z0 < c * t * Real.log (N : ℝ) ∧
              (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤
                (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2})
        (volume.restrict (Set.Ioc (t / 2) t)) ∧
      (t / 4 : ℝ) * (initialProductLaw (f 0) N).real
        {Z0 : Config N | pathVN S f W .mixture t Z0 < c * t * Real.log (N : ℝ)} ≤
      ∫ s in Set.Ioc (t / 2) t,
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            pathVN S f W .mixture t Z0 < c * t * Real.log (N : ℝ) ∧
              (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤
                (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2} := by
  classical
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hμ0fin : IsFiniteMeasure μ0 := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let Iocc : Set ℝ := Set.Ioc (t / 2) t
  let M : ℝ := 2 * Real.exp (c * t * Real.log (N : ℝ))
  let E : Set (Config N) :=
    {Z0 : Config N | pathVN S f W .mixture t Z0 < c * t * Real.log (N : ℝ)}
  let ν : Measure ℝ := volume.restrict Iocc
  have hIocc_meas : MeasurableSet Iocc := measurableSet_Ioc
  have hvol_fin : volume Iocc = ENNReal.ofReal (t / 2) := by
    dsimp [Iocc]; rw [Real.volume_Ioc]; congr 1; ring
  haveI hνfin : IsFiniteMeasure ν := by
    constructor
    show ν Set.univ < ⊤
    dsimp [ν]
    rw [Measure.restrict_apply_univ, hvol_fin]
    exact ENNReal.ofReal_lt_top
  have hEmeas : MeasurableSet E :=
    measurableSet_pathVN_lt_of_profile hbase hW.continuous hW.nonneg hN hS htT
      (c * t * Real.log (N : ℝ))
  let J : ℝ → Config N → ℝ := fun s Z0 =>
    mixPathRatioJoint (T := T) (f := f) (N := N) W S (s, Z0)
  have hJmeas : Measurable (Function.uncurry J) := by
    dsimp [J, Function.uncurry]
    exact measurable_mixPathRatioJoint (T := T) (f := f) (N := N) hbase hW hS
  let Hset : Set (ℝ × Config N) :=
    {p | p.1 ∈ Iocc ∧ p.2 ∈ E ∧ (J p.1 p.2) ^ 2 ≤ M ^ 2}
  have hHset_meas : MeasurableSet Hset := by
    have h1 : MeasurableSet {p : ℝ × Config N | p.1 ∈ Iocc} :=
      hIocc_meas.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × Config N | p.2 ∈ E} :=
      hEmeas.preimage measurable_snd
    have h3 : MeasurableSet
        {p : ℝ × Config N | (J p.1 p.2) ^ 2 ≤ M ^ 2} := by
      exact measurableSet_le (hJmeas.pow measurable_const) measurable_const
    exact h1.inter (h2.inter h3)
  let H : ℝ × Config N → ℝ := Set.indicator Hset (fun _ => (1 : ℝ))
  have hH_meas : Measurable H := measurable_const.indicator hHset_meas
  have hH_bdd : ∀ p, |H p| ≤ 1 := by
    intro p
    dsimp [H]
    by_cases hp : p ∈ Hset
    · simp [Set.indicator, hp]
    · simp [Set.indicator, hp]
  have hH_int : Integrable H (ν.prod μ0) :=
    Integrable.of_bound hH_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hH_bdd)
  have hcoll : μ0 (collisionSet N) = 0 :=
    initialProductLaw_collisionSet_eq_zero_of_profile hbase N
  -- pointwise in `Z0` inequality after integrating `s`
  have hpt_ae : ∀ᵐ Z0 ∂μ0,
      (t / 4) * (E.indicator (fun _ => (1 : ℝ)) Z0) ≤
        ∫ s, H (s, Z0) ∂ν := by
    filter_upwards [compl_mem_ae_iff.mpr hcoll] with Z0 hZ0
    have hfree : IsCollisionFree Z0 := (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    have hZnot : Z0 ∉ collisionSet N := by simpa using hZ0
    by_cases hE : Z0 ∈ E
    · have hJ_eq : ∀ s ∈ Iocc, J s Z0 = pathReferenceRatio S f W .mixture s Z0 := by
        intro s hs
        have hsIocT : s ∈ Set.Ioc (0 : ℝ) (T + 1) := by
          refine ⟨by linarith [ht0, hs.1], ?_⟩
          linarith [hs.2, htT]
        have hmod : ProofsB.m3pFlowMod S s Z0 = S s Z0 := by
          simp [ProofsB.m3pFlowMod, hZnot]
        dsimp [J, mixPathRatioJoint]
        rw [ite_eq_left hsIocT]
        dsimp [pathReferenceRatio]
        rw [hmod]
      have hinner_eq : ∫ s, H (s, Z0) ∂ν =
          ∫ s in Iocc,
            (if (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0) := by
        rw [show ∫ s, H (s, Z0) ∂ν = ∫ s in Iocc, H (s, Z0) from rfl]
        refine setIntegral_congr_fun hIocc_meas fun s hs => ?_
        dsimp [H]
        by_cases hcM : (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2
        · have hmem' : (s, Z0) ∈ Hset := by
            dsimp [Hset]
            exact ⟨hs, hE, by rw [hJ_eq s hs]; exact hcM⟩
          rw [Set.indicator_of_mem hmem', if_pos hcM]
        · have hmem' : (s, Z0) ∉ Hset := by
            intro hp
            exact hcM (by rw [← hJ_eq s hs]; exact hp.2.2)
          rw [Set.indicator_of_notMem hmem', if_neg hcM]
      rw [hinner_eq]
      have hV_E : pathVN S f W .mixture t Z0 < c * t * Real.log (N : ℝ) := by
        simpa [E] using hE
      have hpt := mixture_pathVN_time_average_good_measure_pointwise
        hbase hW hN hS ht0 htT hc hZ0 hV_E
      simpa [E, M, hE] using hpt
    · have hind_eq0 : ∫ s, H (s, Z0) ∂ν = 0 := by
        have hpoint : ∀ s, H (s, Z0) = 0 := by
          intro s
          dsimp [H, Hset]
          have hnot : Z0 ∉ E := hE
          simp [Set.indicator, hnot]
        rw [show ∫ s, H (s, Z0) ∂ν = ∫ s in Iocc, H (s, Z0) from rfl]
        simp [hpoint]
      rw [hind_eq0]
      have hzero : E.indicator (fun _ => (1 : ℝ)) Z0 = 0 := by
        simp [Set.indicator, hE]
      rw [hzero, mul_zero]
  -- integrate against `μ0`
  have hconst_int : Integrable (fun Z0 : Config N =>
      (t / 4) * (E.indicator (fun _ => (1 : ℝ)) Z0)) μ0 := by
    have hind : Integrable (E.indicator (fun _ => (1 : ℝ))) μ0 :=
      (integrable_const (1 : ℝ)).indicator hEmeas
    exact hind.const_mul _
  have hinter_int : Integrable (fun Z0 : Config N => ∫ s, H (s, Z0) ∂ν) μ0 :=
    hH_int.integral_prod_right
  have hint_mono : (t / 4) * ∫ Z0, E.indicator (fun _ => (1 : ℝ)) Z0 ∂μ0 ≤
      ∫ Z0, ∫ s, H (s, Z0) ∂ν ∂μ0 := by
    have hEq : ∫ Z0, (t / 4) * (E.indicator (fun _ => (1 : ℝ)) Z0) ∂μ0 =
        (t / 4) * ∫ Z0, E.indicator (fun _ => (1 : ℝ)) Z0 ∂μ0 :=
      integral_const_mul _ _
    rw [← hEq]
    exact integral_mono_ae hconst_int hinter_int hpt_ae
  have hEint : ∫ Z0, E.indicator (fun _ => (1 : ℝ)) Z0 ∂μ0 = μ0.real E := by
    have hi := integral_indicator_const (μ := μ0) (e := (1 : ℝ)) (s := E) hEmeas
    simpa [Measure.real_def] using hi
  -- Fubini
  have hswap_int : Integrable (Function.uncurry (fun (Z0 : Config N) (s : ℝ) => H (s, Z0)))
      (μ0.prod ν) := by
    have hmeas_swap : Measurable ((fun p : Config N × ℝ => H (p.2, p.1))) := by
      exact hH_meas.comp (measurable_snd.prodMk measurable_fst)
    refine Integrable.of_bound hmeas_swap.aestronglyMeasurable 1 ?_
    filter_upwards with p
    dsimp [Function.uncurry]
    exact hH_bdd (p.2, p.1)
  have hfubini :
      ∫ Z0, ∫ s, H (s, Z0) ∂ν ∂μ0 = ∫ s, ∫ Z0, H (s, Z0) ∂μ0 ∂ν := by
    have h1 := integral_integral_symm (μ := μ0) (ν := ν)
      (f := fun Z0 s => H (s, Z0)) hswap_int
    have h2 := integral_prod H hH_int
    exact h1.trans h2
  -- identify the inner integral for `ν`-a.e. `s`
  have hinner_ae : ∀ᵐ s ∂ν,
      (∫ Z0 : Config N, H (s, Z0) ∂μ0) =
        μ0.real {Z0 : Config N | Z0 ∈ E ∧
          (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2} := by
    filter_upwards [ae_restrict_mem hIocc_meas] with s hs
    let Gs : Set (Config N) :=
      {Z0 : Config N | Z0 ∈ E ∧
        (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2}
    have hGs_meas : MeasurableSet Gs := by
      have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
        refine ⟨le_rfl, by linarith [hbase.hT]⟩
      have hfin0 : Measurable (f 0) := hbase.measurable_of_mem h0mem
      have hsprof : s ∈ profileTimeInterval T := by
        refine ⟨by linarith [ht0, hs.1], ?_⟩
        linarith [hs.2, htT]
      have hqmeas : Measurable (referenceOneParticleDensity f W N .mixture s) := by
        have hEq : referenceOneParticleDensity f W N .mixture s =
            fun z => (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z := by
          funext z; rw [referenceOneParticleDensity_mixture]
        rw [hEq]
        exact (measurable_const.mul (hbase.measurable_of_mem hsprof)).add
          (measurable_const.mul hW.continuous.measurable)
      have hRmeas : Measurable (fun Z0 : Config N =>
          pathReferenceRatio S f W .mixture s Z0) :=
        measurable_pathReferenceRatio hS hfin0 hqmeas
      exact hEmeas.inter (measurableSet_le (hRmeas.pow measurable_const) measurable_const)
    -- `H (s, ·)` equals the indicator of `Gs` a.e.
    have hae_ind : (fun Z0 : Config N => H (s, Z0)) =ᵐ[μ0] Gs.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [compl_mem_ae_iff.mpr hcoll] with Z0 hZ0
      have hsIocT : s ∈ Set.Ioc (0 : ℝ) (T + 1) := by
        refine ⟨by linarith [ht0, hs.1], ?_⟩
        linarith [hs.2, htT]
      have hZnot : Z0 ∉ collisionSet N := by simpa using hZ0
      have hmod : ProofsB.m3pFlowMod S s Z0 = S s Z0 := by
        simp [ProofsB.m3pFlowMod, hZnot]
      have hJ_eq : J s Z0 = pathReferenceRatio S f W .mixture s Z0 := by
        dsimp [J, mixPathRatioJoint]
        rw [ite_eq_left hsIocT]
        dsimp [pathReferenceRatio]
        rw [hmod]
      have hHval : H (s, Z0) =
          if Z0 ∈ E ∧ (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2 then
            (1 : ℝ) else 0 := by
        dsimp [H]
        have hmem_iff : (s, Z0) ∈ Hset ↔
            Z0 ∈ E ∧ (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2 := by
          dsimp [Hset]
          constructor
          · rintro ⟨_, hE', hR'⟩
            refine ⟨hE', ?_⟩
            rwa [hJ_eq] at hR'
          · rintro ⟨hE', hR'⟩
            exact ⟨hs, hE', by rwa [hJ_eq]⟩
        by_cases hZ : Z0 ∈ E ∧ (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2
        · have hmem : (s, Z0) ∈ Hset := hmem_iff.mpr hZ
          rw [Set.indicator_of_mem hmem, if_pos hZ]
        · have hmem : (s, Z0) ∉ Hset := fun hm => hZ (hmem_iff.mp hm)
          rw [Set.indicator_of_notMem hmem, if_neg hZ]
      rw [hHval]
      by_cases hZ : Z0 ∈ E ∧ (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2
      · have hZs : Z0 ∈ Gs := hZ
        simp [Set.indicator, hZ, hZs]
      · have hZs : Z0 ∉ Gs := hZ
        simp [Set.indicator, hZ, hZs]
    calc ∫ Z0 : Config N, H (s, Z0) ∂μ0
        = ∫ Z0 : Config N, Gs.indicator (fun _ => (1 : ℝ)) Z0 ∂μ0 :=
          integral_congr_ae hae_ind
      _ = μ0.real Gs := by
          have hi := integral_indicator_const (μ := μ0) (e := (1 : ℝ)) (s := Gs) hGs_meas
          simpa [Measure.real_def] using hi
  -- assemble
  rw [hEint, hfubini] at hint_mono
  have hinner_int' : Integrable (fun s : ℝ => μ0.real {Z0 : Config N | Z0 ∈ E ∧
      (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2}) ν :=
    hH_int.integral_prod_left.congr hinner_ae
  have hinner_le : (fun s : ℝ => ∫ Z0 : Config N, H (s, Z0) ∂μ0) ≤ᵐ[ν]
      (fun s : ℝ => μ0.real {Z0 : Config N | Z0 ∈ E ∧
        (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2}) :=
    hinner_ae.mono fun s hs => le_of_eq hs
  refine ⟨?_, ?_⟩
  · -- integrability of the averaged probability
    have hinner_int'' : Integrable (fun s : ℝ => μ0.real {Z0 : Config N | Z0 ∈ E ∧
        (pathReferenceRatio S f W .mixture s Z0) ^ 2 ≤ M ^ 2}) ν :=
      hH_int.integral_prod_left.congr hinner_ae
    simpa [ν, μ0, E, M, Iocc] using hinner_int''
  · refine le_trans hint_mono ?_
    exact integral_mono_ae hH_int.integral_prod_left hinner_int' hinner_le

end

end RieszChaos
