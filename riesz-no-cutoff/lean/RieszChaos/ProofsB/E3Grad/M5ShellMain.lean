module

public import RieszChaos.ProofsB.E3Grad.M5Shell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma rawGradShell_indicator_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ (d a : ℝ), 0 < d → d < 1 → 0 < a → d ≤ a → a ≤ 1 →
      ∀ v ∈ softTimeInterval T0, ∀ p : Phase × Phase,
        |rawGradShell χ d f Φ a v p.1 p.2| ≤
          (M0 * a ^ (-3 : ℝ)) * (shellSet Φ a v).indicator (1 : Phase × Phase → ℝ) p := by
  obtain ⟨M0, hM00, hM0⟩ := rawGradKernel_shell_le hb hΦ
  refine ⟨M0, hM00, fun d a hd0 hd1 ha0 hda ha1 v hv p => ?_⟩
  have hMabs0 : 0 ≤ M0 * a ^ (-3 : ℝ) :=
    mul_nonneg hM00 (Real.rpow_nonneg ha0.le _)
  by_cases hp : p ∈ shellSet Φ a v
  · have hpnt : rawGradKernel χ d f Φ v p.1 p.2 ≤ M0 * a ^ (-3 : ℝ) :=
      hM0 d a hd0 hd1 ha0 hda ha1 v hv p.1 p.2 hp
    have hnonneg : 0 ≤ rawGradKernel χ d f Φ v p.1 p.2 := by
      unfold rawGradKernel
      positivity
    have hval : rawGradShell χ d f Φ a v p.1 p.2 =
        rawGradKernel χ d f Φ v p.1 p.2 := by
      simp [rawGradShell, Set.indicator_of_mem hp]
    rw [hval]
    simp only [Set.indicator_of_mem hp, Pi.one_apply, mul_one]
    rw [abs_of_nonneg hnonneg]
    exact hpnt
  · have hval0 : rawGradShell χ d f Φ a v p.1 p.2 = 0 := by
      simp [rawGradShell, Set.indicator_of_notMem hp]
    rw [hval0, abs_zero, Set.indicator_of_notMem hp, mul_zero]

set_option maxHeartbeats 790000 in
/-- Step 1 of TeX 3146: one shell of radius `a ≥ d`, with the actual
pointwise shell estimate and measurability discharged. -/
theorem eq_softgrad_shell (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (a : ℝ), 0 < a → d ≤ a → a ≤ 1 →
      ∀ (a0 b0 : ℝ), 0 ≤ a0 → b0 ≤ T0 → a0 ≤ b0 →
        IsHilbertSchmidtKernel (vlasovMeasure f 0)
            (timeIntegratedKernel (fun v z z' => rawGradShell χ d f Φ a v z z') a0 b0) ∧
          kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (fun v z z' => rawGradShell χ d f Φ a v z z') a0 b0) ≤
            C * min (Real.sqrt (b0 - a0) / a) ((b0 - a0) / a ^ (3 / 2 : ℝ)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨M0, hM00, hMshell⟩ := rawGradShell_indicator_bound hb hΦ
  obtain ⟨u0, CV, hu0pos, hCV0, hvisit⟩ := shell_visit_bound_data hb hΦ
  let C1 : ℝ := Real.sqrt (3 * CV) * Real.sqrt (T0 / u0 + 1)
  let C2 : ℝ := Real.sqrt CV
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hCmax0 : 0 ≤ max C1 C2 := le_trans hC10 (le_max_left _ _)
  refine ⟨M0 * max C1 C2, mul_nonneg hM00 hCmax0, ?_⟩
  intro d hd0 hd1 a ha0 hda ha1 a0 b0 ha0' hbT hab0
  set Δ : ℝ := b0 - a0 with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hab0
  have hΔb : a0 + Δ = b0 := by dsimp [Δ]; ring
  set Mabs : ℝ := M0 * a ^ (-3 : ℝ) with hMabsdef
  have hMabs0 : 0 ≤ Mabs := mul_nonneg hM00 (Real.rpow_nonneg ha0.le _)
  let K : ℝ → Phase → Phase → ℝ := fun v z z' => rawGradShell χ d f Φ a v z z'
  have hKbound : ∀ s ∈ Set.Icc a0 b0, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ Mabs * (shellSet Φ a s).indicator (1 : Phase × Phase → ℝ) p := by
    intro s hs p
    have hsS : s ∈ softTimeInterval T0 := ⟨le_trans ha0' hs.1, le_trans hs.2 hbT⟩
    exact hMshell d a hd0 hd1 ha0 hda ha1 s hsS p
  have hEmes : ∀ s ∈ Set.Icc a0 b0, MeasurableSet (shellSet Φ a s) := by
    intro s hs
    exact measurableSet_shellSet_soft hframe
      ⟨le_trans ha0' hs.1, le_trans hs.2 hbT⟩ a
  have hKmeas_orig : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a0 b0)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    have hcl : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) =>
          rawGradShell χ d f Φ a (kpProj a0 b0 q.1) q.2.1 q.2.2)
        ((volume.restrict (Set.uIoc a0 b0)).prod
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
      (rawGradShell_clamped_measurable hb hΦ (d := d) hd0
        (a := a) ha0' hab0 hbT).aestronglyMeasurable
    have hae_time : ∀ᵐ q : ℝ × (Phase × Phase)
        ∂((volume.restrict (Set.uIoc a0 b0)).prod
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))), q.1 ∈ Set.Icc a0 b0 := by
      have hsm : MeasurableSet {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Icc a0 b0} :=
        measurableSet_Icc.preimage measurable_fst
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hsm).2 ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0)
        measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hab0] at hs
      exact ae_of_all _ fun _ => ⟨le_of_lt hs.1, hs.2⟩
    refine hcl.congr ?_
    filter_upwards [hae_time] with q hq
    simp only [K, kpProj_of_mem hq]
  have hone_orig : ∀ s ∈ Set.Icc a0 b0,
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (shellSet Φ a s) ≤
        ENNReal.ofReal (CV * a ^ 3) := by
    intro s hs
    have hsS : s ∈ softTimeInterval T0 := ⟨le_trans ha0' hs.1, le_trans hs.2 hbT⟩
    have hv := hvisit a ha0 ha1 s hsS s hsS (by simp [hu0pos.le])
    simpa [visitBound_zero] using hv
  have hlin := kernelHSNorm_timeIntegratedKernel_le_pointwise_shell
    (μ := vlasovMeasure f 0) (K := K) (E := fun s => shellSet Φ a s)
    (a0 := a0) (b0 := b0) (M := Mabs) (a := a) (CV := CV)
    hab0 hMabs0 ha0 hCV0 hEmes hKbound hKmeas_orig hone_orig
  -- shifted short-time two-visit bound on `[0, Δ]`
  let Ks : ℝ → Phase → Phase → ℝ := fun t z z' => K (a0 + t) z z'
  let Es : ℝ → Set (Phase × Phase) := fun t =>
    if t ∈ Set.Icc (0 : ℝ) Δ then shellSet Φ a (a0 + t) else ∅
  have hEmes_Es : ∀ t ∈ Set.Icc (0 : ℝ) Δ, MeasurableSet (Es t) := by
    intro t ht
    dsimp only [Es]
    rw [if_pos ht]
    refine measurableSet_shellSet_soft hframe ?_ a
    refine ⟨by linarith [ht.1, ha0'], ?_⟩
    have : a0 + t ≤ a0 + Δ := by linarith [ht.2]
    rw [hΔb] at this
    exact le_trans this hbT
  have hEjoint_Es : MeasurableSet {q : ℝ × (Phase × Phase) | q.2 ∈ Es q.1} := by
    have hS0 := shellSet_joint_measurable hframe a a0 b0 ha0' hbT
    let ψ : ℝ × (Phase × Phase) → ℝ × (Phase × Phase) := fun q => (a0 + q.1, q.2)
    have hψ : Measurable ψ := by
      have h1 : Measurable (fun q : ℝ × (Phase × Phase) => a0 + q.1) :=
        measurable_const.add measurable_fst
      exact h1.prodMk measurable_snd
    have hpre := hS0.preimage hψ
    have heq : ψ ⁻¹' {r : ℝ × (Phase × Phase) | r.1 ∈ Set.Icc a0 b0 ∧
          r.2 ∈ shellSet Φ a r.1} = {q : ℝ × (Phase × Phase) | q.2 ∈ Es q.1} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_setOf_eq, ψ]
      by_cases hq : q.1 ∈ Set.Icc (0 : ℝ) Δ
      · have hEs : Es q.1 = shellSet Φ a (a0 + q.1) := by
          dsimp only [Es]; rw [if_pos hq]
        rw [hEs]
        constructor
        · intro h; exact h.2
        · intro h; refine ⟨⟨?_, ?_⟩, h⟩
          · linarith [hq.1, ha0']
          · have := hq.2
            linarith [hΔb, hq.2, ha0']
      · have hEs : Es q.1 = ∅ := by
          dsimp only [Es]; rw [if_neg hq]
        rw [hEs]
        constructor
        · intro h; exfalso; apply hq
          constructor
          · linarith [h.1.1, ha0']
          · have := h.1.2
            linarith [hΔb, h.1.2, ha0']
        · intro h; simpa using h
    rwa [heq] at hpre
  have hKbound_Es : ∀ t ∈ Set.Icc (0 : ℝ) Δ, ∀ p : Phase × Phase,
      |Ks t p.1 p.2| ≤ Mabs * (Es t).indicator (1 : Phase × Phase → ℝ) p := by
    intro t ht p
    have htIcc : a0 + t ∈ Set.Icc a0 b0 := by
      constructor
      · linarith [ht.1]
      · have := ht.2
        linarith [hΔb, ht.2]
    have hEeq : Es t = shellSet Φ a (a0 + t) := by
      dsimp only [Es]; rw [if_pos ht]
    have h := hKbound (a0 + t) htIcc p
    simpa [Ks, K, hEeq] using h
  have hKs_meas : ∀ t ∈ Set.Icc (0 : ℝ) Δ,
      AEStronglyMeasurable (Function.uncurry (Ks t))
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    intro t ht
    have htS : a0 + t ∈ softTimeInterval T0 := by
      refine ⟨by linarith [ht.1, ha0'], ?_⟩
      have := ht.2
      linarith [hΔb, ht.2, hbT]
    have hm := rawGradShell_fixed_measurable hb hΦ (d := d) hd0 htS a
    simpa [Ks, K, Function.uncurry] using hm.aestronglyMeasurable
  have hKmeas_Es : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => Ks q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) Δ)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    have hcl0 := rawGradShell_clamped_measurable hb hΦ (d := d) hd0
      (a := a) ha0' hab0 hbT
    have hshiftmeas : Measurable (fun q : ℝ × (Phase × Phase) =>
        ((a0 + q.1, q.2) : ℝ × (Phase × Phase))) := by
      have h1 : Measurable (fun q : ℝ × (Phase × Phase) => a0 + q.1) :=
        measurable_const.add measurable_fst
      exact h1.prodMk measurable_snd
    have hcl : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) =>
          rawGradShell χ d f Φ a (kpProj a0 b0 (a0 + q.1)) q.2.1 q.2.2)
        ((volume.restrict (Set.Ioc (0 : ℝ) Δ)).prod
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
      (hcl0.comp hshiftmeas).aestronglyMeasurable
    have hae_t : ∀ᵐ q : ℝ × (Phase × Phase)
        ∂((volume.restrict (Set.Ioc (0 : ℝ) Δ)).prod
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))),
        q.1 ∈ Set.Icc (0 : ℝ) Δ := by
      have hsm : MeasurableSet {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Icc (0 : ℝ) Δ} :=
        measurableSet_Icc.preimage measurable_fst
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hsm).2 ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc (0 : ℝ) Δ)
        measurableSet_Ioc] with s hs
      exact ae_of_all _ fun _ => ⟨le_of_lt hs.1, hs.2⟩
    refine hcl.congr ?_
    filter_upwards [hae_t] with q hq
    have hqIcc : a0 + q.1 ∈ Set.Icc a0 b0 := by
      constructor
      · linarith [hq.1]
      · have := hq.2
        linarith [hΔb, hq.2]
    simp only [Function.comp_apply, Ks, K, kpProj_of_mem hqIcc]
  have hvisit_Es : ∀ s ∈ Set.Icc (0 : ℝ) Δ, ∀ s' ∈ Set.Icc (0 : ℝ) Δ,
      |s' - s| ≤ u0 →
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (Es s ∩ Es s') ≤
        ENNReal.ofReal (CV * visitBound a |s' - s|) := by
    intro s hs s' hs' hdist
    have hEeq : Es s = shellSet Φ a (a0 + s) := by
      dsimp only [Es]; rw [if_pos hs]
    have hEeq' : Es s' = shellSet Φ a (a0 + s') := by
      dsimp only [Es]; rw [if_pos hs']
    rw [hEeq, hEeq']
    have hsS : a0 + s ∈ softTimeInterval T0 := by
      refine ⟨by linarith [hs.1, ha0'], ?_⟩
      have := hs.2
      linarith [hΔb, hs.2, hbT]
    have hs'S : a0 + s' ∈ softTimeInterval T0 := by
      refine ⟨by linarith [hs'.1, ha0'], ?_⟩
      have := hs'.2
      linarith [hΔb, hs'.2, hbT]
    have hdist' : |(a0 + s') - (a0 + s)| ≤ u0 := by
      simpa [add_sub_add_left_eq_sub] using hdist
    have hv := hvisit a ha0 ha1 (a0 + s) hsS (a0 + s') hs'S hdist'
    have habs : |(a0 + s') - (a0 + s)| = |s' - s| := by
      rw [add_sub_add_left_eq_sub]
    simpa [habs] using hv
  have hshort := kernelHSNorm_timeIntegratedKernel_le_of_short_visitBound_ae
    (μ := vlasovMeasure f 0) (K := Ks) (E := Es) (S := Δ) (u := u0)
    (M := Mabs) (a := a) (CV := CV)
    hΔ0 hu0pos hMabs0 ha0 ha1 hCV0 hEmes_Es hEjoint_Es hKbound_Es hKs_meas hKmeas_Es hvisit_Es
    Δ ⟨hΔ0, le_rfl⟩
  have hshift_eq : timeIntegratedKernel Ks 0 Δ = timeIntegratedKernel K a0 b0 := by
    have h := timeIntegratedKernel_shift_eq K a0 Δ
    rw [hΔb] at h
    simpa [Ks] using h
  have hHS : IsHilbertSchmidtKernel (vlasovMeasure f 0) (timeIntegratedKernel K a0 b0) := by
    have h1 := hshort.1
    rwa [hshift_eq] at h1
  have hnorm_shift : kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel K a0 b0) ≤
      M0 * C1 * (Real.sqrt Δ / a) := by
    have h2 := hshort.2
    rw [hshift_eq] at h2
    refine h2.trans ?_
    have hΔT : Δ ≤ T0 := by dsimp [Δ]; linarith [ha0', hbT]
    have hfactor : Real.sqrt (Δ / u0 + 1) ≤ Real.sqrt (T0 / u0 + 1) := by
      refine Real.sqrt_le_sqrt ?_
      have : Δ / u0 ≤ T0 / u0 := div_le_div_of_nonneg_right hΔT hu0pos.le
      linarith
    have hstep : Mabs * a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt (Δ / u0 + 1) * Real.sqrt Δ ≤
        Mabs * a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt (T0 / u0 + 1) * Real.sqrt Δ := by
      gcongr
    refine hstep.trans ?_
    have hpow : a ^ (-3 : ℝ) * a ^ 2 = a⁻¹ := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]
      have h13 : (-3 : ℝ) + ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [h13, Real.rpow_neg_one]
    have hcalc : Mabs * a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt (T0 / u0 + 1) * Real.sqrt Δ =
        M0 * C1 * (Real.sqrt Δ / a) := by
      calc Mabs * a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt (T0 / u0 + 1) * Real.sqrt Δ
          = M0 * (Real.sqrt (3 * CV) * Real.sqrt (T0 / u0 + 1)) *
              (a ^ (-3 : ℝ) * a ^ 2) * Real.sqrt Δ := by
            dsimp only [Mabs]
            ring
        _ = M0 * C1 * (Real.sqrt Δ / a) := by
            rw [hpow]
            dsimp only [C1]
            rw [inv_eq_one_div]
            ring
    rw [hcalc]
  have hnorm_lin : kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel K a0 b0) ≤
      M0 * C2 * (Δ / a ^ (3 / 2 : ℝ)) := by
    refine hlin.2.trans ?_
    have hpow : a ^ (-3 : ℝ) * a ^ (3 / 2 : ℝ) = (a ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add ha0]
      have h13 : (-3 : ℝ) + 3 / 2 = -(3 / 2 : ℝ) := by norm_num
      rw [h13, Real.rpow_neg ha0.le]
    have hcalc : Mabs * Real.sqrt CV * a ^ (3 / 2 : ℝ) * Δ =
        M0 * C2 * (Δ / a ^ (3 / 2 : ℝ)) := by
      calc Mabs * Real.sqrt CV * a ^ (3 / 2 : ℝ) * Δ
          = M0 * Real.sqrt CV * (a ^ (-3 : ℝ) * a ^ (3 / 2 : ℝ)) * Δ := by
            dsimp only [Mabs]
            ring
        _ = M0 * C2 * (Δ / a ^ (3 / 2 : ℝ)) := by
            rw [hpow]
            dsimp only [C2]
            rw [div_eq_mul_inv]
            ring
    rw [hcalc]
  have hnorm_final : kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel K a0 b0) ≤
      M0 * max C1 C2 * min (Real.sqrt Δ / a) (Δ / a ^ (3 / 2 : ℝ)) := by
    have hx0 : 0 ≤ Real.sqrt Δ / a := by positivity
    have hy0 : 0 ≤ Δ / a ^ (3 / 2 : ℝ) := by
      have hap : 0 < a ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ha0 _
      positivity
    have hC1le : C1 ≤ max C1 C2 := le_max_left _ _
    have hC2le : C2 ≤ max C1 C2 := le_max_right _ _
    rcases le_total (Real.sqrt Δ / a) (Δ / a ^ (3 / 2 : ℝ)) with hxy | hxy
    · rw [min_eq_left hxy]
      refine hnorm_shift.trans ?_
      have h1 : M0 * C1 ≤ M0 * max C1 C2 :=
        mul_le_mul_of_nonneg_left hC1le hM00
      nlinarith [hx0, mul_le_mul_of_nonneg_right h1 hx0]
    · rw [min_eq_right hxy]
      refine hnorm_lin.trans ?_
      have h1 : M0 * C2 ≤ M0 * max C1 C2 :=
        mul_le_mul_of_nonneg_left hC2le hM00
      nlinarith [hy0, mul_le_mul_of_nonneg_right h1 hy0]
  refine ⟨hHS, ?_⟩
  simpa [K, Δ] using hnorm_final
