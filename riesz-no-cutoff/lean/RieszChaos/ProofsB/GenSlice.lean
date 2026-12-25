module

public import RieszChaos.ProofsB.GenSupport

/-!
# Generic time-averaging and finite-slice bounds

Generic reference-law versions of `pathVN_average_slice_bound` and
`finite_slice_bound` from `ProofsB/GaussianFinite`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

lemma pathVN_average_slice_bound_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference}
    {t c γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hc : 0 < c) (hctγ : c * t ≤ γ) :
    (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          pathVN S f W ref t Z0 < c * t * Real.log (N : ℝ)} ≤
      (4 / t) * ∫ τ in Set.Ioc (t / 2) t,
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) ∧
              (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤
                (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2} := by
  classical
  let μ0 : Measure (Config N) := initialProductLaw (f 0) N
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  have hlogpos : 0 < Real.log (N : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let L : ℝ := c * t * Real.log (N : ℝ)
  let M : ℝ := 2 * Real.exp L
  have hMpos : 0 < M := by dsimp [M]; positivity
  let A : Set (Config N) := {Z0 | pathVN S f W ref t Z0 < L}
  let H : Set (Config N) := {Z0 | pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ)}
  let I : Set ℝ := Set.Ioc (t / 2) t
  let G : ℝ → Config N → ℝ := fun τ Z0 =>
    if Z0 ∈ H ∧ (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0
  let Gm : ℝ → Config N → ℝ := fun τ Z0 =>
    if Z0 ∈ H ∧ (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (τ, Z0)) ^ 2 ≤ M ^ 2
    then (1 : ℝ) else 0
  have hAmeas : MeasurableSet A :=
    measurableSet_pathVN_lt_of_profile hbase hWc hWnn hN hS htT L
  have hHmeas : MeasurableSet H := by
    have hle : MeasurableSet {Z0 : Config N |
        pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ)} :=
      measurableSet_le (measurable_pathVN_of_profile hbase hWc hWnn hN hS htT)
        measurable_const
    simpa [H] using hle
  have hIoc_sub : Set.Ioc (t / 2) t ⊆ Set.Ioc (0 : ℝ) (T + 1) := by
    intro s hs
    refine ⟨by linarith [ht0, hs.1], ?_⟩
    linarith [hs.2, htT, hbase.hT]
  have hg_meas : Measurable (fun p : ℝ × Config N =>
      ProofsB.refPathRatioJoint (T := T) (f := f) S W ref p) :=
    ProofsB.measurable_refPathRatioJoint (T := T) (f := f) hbase hWc hS ref
  have hGm_joint : Measurable (fun p : ℝ × Config N => Gm p.1 p.2) := by
    have hHcomp : MeasurableSet {p : ℝ × Config N | p.2 ∈ H} :=
      hHmeas.preimage measurable_snd
    have hcond : MeasurableSet {p : ℝ × Config N |
        p.2 ∈ H ∧ (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref p) ^ 2 ≤ M ^ 2} :=
      hHcomp.inter (measurableSet_le (hg_meas.pow measurable_const) measurable_const)
    exact Measurable.ite hcond measurable_const measurable_const
  -- product-measure integrability and Fubini for Gm
  let μI : Measure ℝ := volume.restrict I
  haveI : IsFiniteMeasure μI := by infer_instance
  have hprod_fin : IsFiniteMeasure (μ0.prod μI) := by infer_instance
  have hGm_bdd : ∀ p : Config N × ℝ, ‖Gm p.2 p.1‖ ≤ 1 := by
    intro p
    dsimp [Gm]
    split_ifs <;> simp
  have hGm_int : Integrable (Function.uncurry (fun (Z0 : Config N) (τ : ℝ) => Gm τ Z0))
      (μ0.prod μI) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry (fun (Z0 : Config N) (τ : ℝ) => Gm τ Z0)) (μ0.prod μI) := by
      have h : Measurable (Function.uncurry (fun (Z0 : Config N) (τ : ℝ) => Gm τ Z0)) := by
        change Measurable (fun p : Config N × ℝ => Gm p.2 p.1)
        exact hGm_joint.comp measurable_swap
      exact h.aestronglyMeasurable
    exact Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun p => hGm_bdd p)
  have hswap := integral_integral_swap (μ := μ0) (ν := μI)
    (f := fun (Z0 : Config N) (τ : ℝ) => Gm τ Z0) hGm_int
  -- pointwise-in-time inequality for a.e. Z0
  have hnull : μ0 (collisionSet N) = 0 :=
    initialProductLaw_collisionSet_eq_zero_of_profile hbase N
  have hpw : ∀ᵐ Z0 ∂μ0,
      (if Z0 ∈ A then (1 : ℝ) else 0) ≤
        (4 / t) * ∫ τ in I, G τ Z0 := by
    have hae : ∀ᵐ Z0 ∂μ0, Z0 ∉ collisionSet N := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with Z0 hZ0
    by_cases hZA : Z0 ∈ A
    · have hZH : Z0 ∈ H := by
        have hLle : L ≤ γ * Real.log (N : ℝ) := by
          dsimp [L]
          exact mul_le_mul_of_nonneg_right hctγ hlogpos.le
        exact le_trans (le_of_lt hZA) hLle
      have hV : pathVN S f W ref t Z0 < c * t * Real.log (N : ℝ) := by simpa [A, L] using hZA
      have htime := ProofsB.pathVN_time_average_good_measure_gen (T := T) (f := f) hbase hN hS
        (ht0 := ht0) (htT := htT) (hc := hc) hWc hWnn (ref := ref) (Z0 := Z0) hZ0 hV
      have hfun_eq : (fun τ : ℝ =>
          (if (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0)) =
          fun τ => G τ Z0 := by
        funext τ
        by_cases hR : (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2
        · simp [G, hZH, hR]
        · simp [G, hR]
      have hI_eq : ∫ τ in I, G τ Z0 =
          ∫ τ in I, (if (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0) := by
        rw [hfun_eq]
      rw [if_pos hZA, hI_eq]
      have hcoef : 0 ≤ 4 / t := by positivity
      have hstep := mul_le_mul_of_nonneg_left htime hcoef
      have hleft_eq : (4 / t) * (t / 4) = 1 := by
        field_simp [ht0.ne']
      rw [hleft_eq] at hstep
      simpa [M, L, I] using hstep
    · rw [if_neg hZA]
      have hnonneg : 0 ≤ ∫ τ in I, G τ Z0 := by
        refine integral_nonneg ?_
        intro τ
        dsimp [G]
        split_ifs <;> norm_num
      have hcoef : 0 ≤ 4 / t := by positivity
      exact mul_nonneg hcoef hnonneg
  -- joint equality of Gm and G for a.e. Z0
  have hgm_eq : ∀ᵐ Z0 ∂μ0, ∀ τ ∈ I,
      ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (τ, Z0) =
        pathReferenceRatio S f W ref τ Z0 := by
    have hae : ∀ᵐ Z0 ∂μ0, Z0 ∉ collisionSet N := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with Z0 hZ0 τ hτ
    have hτIoc : τ ∈ Set.Ioc (0 : ℝ) (T + 1) := hIoc_sub hτ
    have hmod : ProofsB.m3pFlowMod S τ Z0 = S τ Z0 := by
      simp [ProofsB.m3pFlowMod, hZ0]
    dsimp [ProofsB.refPathRatioJoint]
    rw [if_pos hτIoc]
    unfold pathReferenceRatio
    rw [hmod]
  have hG_eq_Gm : ∀ᵐ Z0 ∂μ0, ∀ τ ∈ I, G τ Z0 = Gm τ Z0 := by
    filter_upwards [hgm_eq] with Z0 hZ τ hτ
    dsimp [G, Gm]
    rw [hZ τ hτ]
  -- integrability of the τ-integral of Gm and equality with that of G
  let Fm : Config N → ℝ := fun Z0 => ∫ τ in I, Gm τ Z0
  have hFm_int : Integrable Fm μ0 := by
    have h := hGm_int.integral_prod_left
    -- h : Integrable (fun x : Config N => ∫ τ, (fun p : Config N × ℝ => Gm p.2 p.1) (x, τ) ∂μI) μ0
    simpa [Fm, μI, Function.uncurry] using h
  have hF_eq : (fun Z0 : Config N => ∫ τ in I, G τ Z0) =ᵐ[μ0] Fm := by
    filter_upwards [hG_eq_Gm] with Z0 hZ
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    exact hZ τ hτ
  have hF_int : Integrable (fun Z0 : Config N => ∫ τ in I, G τ Z0) μ0 :=
    hFm_int.congr hF_eq.symm
  -- integrate pointwise inequality
  have hInt_left : ∫ Z0, (if Z0 ∈ A then (1 : ℝ) else 0) ∂μ0 = μ0.real A := by
    have hfun : (fun Z0 : Config N => if Z0 ∈ A then (1 : ℝ) else 0) =
        A.indicator (fun _ => (1 : ℝ)) := by
      funext Z0
      by_cases h : Z0 ∈ A <;> simp [Set.indicator, h]
    rw [hfun]
    exact integral_indicator_one hAmeas
  have hleft_int : Integrable (fun Z0 : Config N => if Z0 ∈ A then (1 : ℝ) else 0) μ0 := by
    refine Integrable.of_bound ((Measurable.ite hAmeas measurable_const measurable_const).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun Z0 => ?_)
    split_ifs <;> simp
  have hInt_pw : ∫ Z0, (if Z0 ∈ A then (1 : ℝ) else 0) ∂μ0 ≤
      ∫ Z0, (4 / t) * (∫ τ in I, G τ Z0) ∂μ0 := by
    refine integral_mono_ae hleft_int (hF_int.const_mul (4 / t)) hpw
  -- evaluate the right integral using Fubini and slice measures
  have hInt_right : ∫ Z0, (4 / t) * (∫ τ in I, G τ Z0) ∂μ0 =
      (4 / t) * ∫ τ in I, ∫ Z0, Gm τ Z0 ∂μ0 := by
    rw [integral_const_mul]
    congr 1
    -- change G to Gm under the outer integral
    have h1 : (∫ Z0 : Config N, (∫ τ in I, G τ Z0) ∂μ0) =
        ∫ Z0 : Config N, (∫ τ in I, Gm τ Z0) ∂μ0 := by
      refine integral_congr_ae ?_
      filter_upwards [hG_eq_Gm] with Z0 hZ
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => hZ τ hτ
    rw [h1]
    -- Fubini swap
    have h2 : (∫ Z0 : Config N, (∫ τ in I, Gm τ Z0) ∂μ0) =
        ∫ τ : ℝ, (∫ Z0 : Config N, Gm τ Z0 ∂μ0) ∂μI := by
      simpa [μI, Function.uncurry] using hswap
    rw [h2]
  -- identify the slice integrals with `μ0.real` of the R-event
  have hslice : ∀ τ ∈ I, ∫ Z0 : Config N, Gm τ Z0 ∂μ0 =
      μ0.real {Z0 : Config N |
        pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) ∧
          (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2} := by
    intro τ hτ
    have hτprof : τ ∈ profileTimeInterval T := by
      refine ⟨by linarith [ht0, hτ.1], ?_⟩
      linarith [hτ.2, htT, hbase.hT]
    have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]
    have hf0meas : Measurable (f 0) := hbase.measurable_of_mem h0mem
    have hfτmeas : Measurable (f τ) := hbase.measurable_of_mem hτprof
    have hqmeas : Measurable (referenceOneParticleDensity f W N ref τ) :=
      measurable_referenceOneParticleDensity hfτmeas hWc
    have hRmeas : Measurable (fun Z0 : Config N => pathReferenceRatio S f W ref τ Z0) :=
      measurable_pathReferenceRatio hS hf0meas hqmeas
    have hBmeas : MeasurableSet {Z0 : Config N |
        pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) ∧
          (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2} :=
      hHmeas.inter (measurableSet_le (hRmeas.pow measurable_const) measurable_const)
    have hGm_eq_ind : ∀ᵐ Z0 ∂μ0, Gm τ Z0 =
        ({Z0 : Config N |
          pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) ∧
            (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2} : Set (Config N)).indicator
          (fun _ => (1 : ℝ)) Z0 := by
      filter_upwards [hgm_eq] with Z0 hZ
      dsimp [Gm]
      have hτ_eq := hZ τ hτ
      by_cases hc : Z0 ∈ H ∧
          (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2
      · have hc' : Z0 ∈ H ∧
            (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (τ, Z0)) ^ 2 ≤ M ^ 2 := by
          rwa [hτ_eq]
        have hmem : Z0 ∈ {Z0 : Config N |
            pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) ∧
              (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2} := hc
        simp [hc, hc', Set.indicator, hmem]
      · have hc' : ¬ (Z0 ∈ H ∧
            (ProofsB.refPathRatioJoint (T := T) (f := f) S W ref (τ, Z0)) ^ 2 ≤ M ^ 2) := by
          rwa [hτ_eq]
        have hmem : Z0 ∉ {Z0 : Config N |
            pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) ∧
              (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2} := hc
        simp [hc, hc', Set.indicator, hmem]
    rw [← integral_indicator_one hBmeas]
    exact integral_congr_ae hGm_eq_ind
  calc μ0.real A = ∫ Z0, (if Z0 ∈ A then (1 : ℝ) else 0) ∂μ0 := hInt_left.symm
    _ ≤ ∫ Z0, (4 / t) * (∫ τ in I, G τ Z0) ∂μ0 := hInt_pw
    _ = (4 / t) * ∫ τ in I, ∫ Z0, Gm τ Z0 ∂μ0 := hInt_right
    _ = (4 / t) * ∫ τ in I, μ0.real {Z0 : Config N |
          pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) ∧
            (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2} := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
        exact hslice τ hτ
    _ = _ := rfl




lemma isProbabilityMeasure_referenceLaw_gen {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (N : ℕ) (ref : PathLossReference) {W : Phase → ℝ} {Mref : ℝ}
    (hW : ref = .mixture → IsReferenceMixtureDensity W Mref) :
    IsProbabilityMeasure (referenceLaw f W N ref s) := by
  cases ref with
  | gaussian =>
      exact isProbabilityMeasure_referenceLaw_gaussian_of_pathLossProfile hbase hs N
  | mixture =>
      exact isProbabilityMeasure_referenceLaw_mixture_of_pathLossProfile hbase hs (hW rfl) N

lemma gaussPLQuadraticForm_close_slack {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) {MB : ℝ} (hBnorm : ‖B‖ ≤ MB) (hMB0 : 0 ≤ MB)
    {x y : Fin l → ℝ} {ρ Ybound S θ : ℝ}
    (hθ : 0 < θ)
    (hρ0 : 0 ≤ ρ) (hY0 : 0 ≤ Ybound) (hS1 : 1 ≤ S)
    (hsum : ∑ a : Fin l, |x a - y a| ≤ ρ)
    (hy : ‖WithLp.toLp 2 y‖ ≤ Ybound)
    (hsmall : MB * ρ * (2 * Ybound + ρ) < θ * S) :
    |gaussPLQuadraticForm B x - gaussPLQuadraticForm B y| < θ * S := by
  have hdx : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ ρ := by
    have heq : WithLp.toLp 2 x - WithLp.toLp 2 y = WithLp.toLp 2 (x - y) := by
      apply WithLp.ofLp_injective
      simp
    rw [heq]
    exact (euclid_norm_toLp_le_sum_abs (x - y)).trans (by simpa [Pi.sub_apply] using hsum)
  have hx : ‖WithLp.toLp 2 x‖ ≤ Ybound + ρ := by
    have htri : WithLp.toLp 2 x = (WithLp.toLp 2 x - WithLp.toLp 2 y) + WithLp.toLp 2 y := by abel
    rw [htri]
    have hadd := add_le_add hdx hy
    linarith [norm_add_le (WithLp.toLp 2 x - WithLp.toLp 2 y) (WithLp.toLp 2 y)]
  have hle := abs_gaussPLQuadraticForm_sub_le B x y
  have hBnonneg : 0 ≤ ‖B‖ := norm_nonneg _
  have hMBle : ‖B‖ ≤ MB := hBnorm
  have hprod1 : ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ *
      (‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖) ≤
      MB * ρ * (2 * Ybound + ρ) := by
    have hdx0 : 0 ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := norm_nonneg _
    have hsum0 : 0 ≤ ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖ := by positivity
    have hsumle : ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖ ≤ 2 * Ybound + ρ := by
      have := add_le_add hx hy
      linarith
    have h1 : ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ MB * ρ :=
      mul_le_mul hMBle hdx hdx0 hMB0
    have h2 : ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ *
        (‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖) ≤
        (MB * ρ) * (2 * Ybound + ρ) :=
      mul_le_mul h1 hsumle hsum0 (mul_nonneg hMB0 hρ0)
    simpa [mul_assoc] using h2
  exact lt_of_le_of_lt (hle.trans hprod1) hsmall

set_option maxHeartbeats 700000 in
lemma pathLoss_finiteSliceBound_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference} {Mref : ℝ}
    (hW : ref = .mixture → IsReferenceMixtureDensity W Mref)
    {t τ M ρ Yb Cpath Cq cq MB err : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hτhalf : t / 2 ≤ τ) (hτt : τ ≤ t)
    (hMpos : 0 < M) (hMge1 : 1 ≤ M)
    (hρpos : 0 < ρ) (hYbpos : 0 < Yb)
    (hMB0 : 0 ≤ MB)
    (hCpath0 : 0 ≤ Cpath) (hCq0 : 0 ≤ Cq) (hcq : 0 < cq)
    (hSge1 : 1 ≤ gaussPLMatrixEnergy
      (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
        (gaussianHeadlineFamily Gd N).hφ))
    (hBnorm : ‖gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
        (gaussianHeadlineFamily Gd N).hφ‖ ≤ MB)
    (hclose : MB * ρ * (2 * Yb + ρ) <
      gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
        (gaussianHeadlineFamily Gd N).hφ) / 4)
    (hPathInt :
      ∫ Z0 : Config N,
        (if pathVN S f W ref t Z0 ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ)
          then ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
            |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S τ Z0) b -
              gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                (gaussianHeadlineFamily Gd N).hφ Z0 b|
          else 0) ∂(initialProductLaw (f 0) N) ≤
        Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
    (hQuad :
      (referenceLaw f W N ref τ).real
          {Z : Config N |
            gaussPLQuadraticForm
                (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
                  (gaussianHeadlineFamily Gd N).hφ)
                (gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ Z) >
              5 * gaussPLMatrixEnergy
                (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
                  (gaussianHeadlineFamily Gd N).hφ) / 12} +
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            gaussPLQuadraticForm
                (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
                  (gaussianHeadlineFamily Gd N).hφ)
                (gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                  (gaussianHeadlineFamily Gd N).hφ Z0) <
              2 * gaussPLMatrixEnergy
                  (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
                    (gaussianHeadlineFamily Gd N).hφ) / 3} ≤
          Cq * Real.exp (-(cq * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
                (gaussianHeadlineFamily Gd N).hφ))) +
            err) :
    (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          pathVN S f W ref t Z0 ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ) ∧
            (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2} ≤
      Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / ρ +
        (max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6) 0 *
            (gaussianHeadlineM N : ℝ) ^ 18) / Yb ^ 2 +
        M * (Cq * Real.exp (-(cq * gaussPLMatrixEnergy
            (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
              (gaussianHeadlineFamily Gd N).hφ))) + err) := by
  classical
  let l : ℕ := (gaussianHeadlineFamily Gd N).l
  let φ : Fin l → Phase → ℝ := (gaussianHeadlineFamily Gd N).φ
  let hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a) :=
    (gaussianHeadlineFamily Gd N).hφ
  let horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) :=
    (gaussianHeadlineFamily Gd N).horth
  let hCb3 : ∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6) :=
    (gaussianHeadlineFamily Gd N).hCb3
  let hl : (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 :=
    (gaussianHeadlineFamily Gd N).hl
  let B : Matrix (Fin l) (Fin l) ℝ := gaussPLTubeCovMatrix D τ φ hφ
  let Smat : ℝ := gaussPLMatrixEnergy B
  let μ0 : Measure (Config N) := initialProductLaw (f 0) N
  let Qτ : Measure (Config N) := referenceLaw f W N ref τ
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  have hτ0 : 0 < τ := by linarith
  have hτT : τ ≤ T := by linarith
  have hτprof : τ ∈ profileTimeInterval T := ⟨hτ0.le, by linarith [hbase.hT]⟩
  haveI hprobQ : IsProbabilityMeasure Qτ :=
    isProbabilityMeasure_referenceLaw_gen hbase hτprof N ref hW
  have hlogpos : 0 < Real.log (N : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast (show 1 < N by omega)
  have hm1 : (1 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
      have := gaussianHeadlineM_ge_two N
      exact_mod_cast this
    linarith
  have hC3nn : 0 ≤ Gd.Cj 3 := le_of_lt (Gd.hCj 3)
  have hC6nn : 0 ≤ Gd.C6 := le_of_lt Gd.hC6
  let Hset : Set (Config N) :=
    {Z0 : Config N | pathVN S f W ref t Z0 ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ)}
  have hHmeas : MeasurableSet Hset := by
    have hle : MeasurableSet {Z0 : Config N |
        pathVN S f W ref t Z0 ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ)} :=
      measurableSet_le (measurable_pathVN_of_profile hbase hWc hWnn hN hS htT)
        measurable_const
    simpa [Hset] using hle
  let Xv : Fin l → Config N → ℝ := fun b Z => gaussPLVectorX D.Φ τ φ Z b
  let Yv : Fin l → Config N → ℝ := fun b Z0 => gaussPLVectorY D τ φ hφ Z0 b
  let Yvec : Config N → EuclideanSpace ℝ (Fin l) := fun Z0 => WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)
  let AbsSumY : Config N → ℝ := fun Z0 =>
    ∑ b : Fin l, |Xv b (S τ Z0) - Yv b Z0|
  let Gsum : Config N → ℝ := fun Z0 => if Z0 ∈ Hset then AbsSumY Z0 else 0
  -- Y second-moment integrability and bound
  obtain ⟨hIntSqY', hBoundSqY'⟩ :=
    gaussPLVectorY_norm_sq_integrable_and_le D hbase.hT hback0 hτprof φ hφ horth
      hC3nn hC6nn hm1 hCb3 hl (by omega : 1 ≤ N)
  have hCY0 : 0 ≤ max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0)
      (Gd.Cj 3) Gd.C6) 0 := le_max_right _ _
  have hYpow_nonneg : 0 ≤ (gaussianHeadlineM N : ℝ) ^ 18 :=
    pow_nonneg (Nat.cast_nonneg _) 18
  have hIntSq_bound : (∫ Z0 : Config N, ‖Yvec Z0‖ ^ 2 ∂μ0) ≤
      max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6) 0 *
        (gaussianHeadlineM N : ℝ) ^ 18 := by
    have h1 : (∫ Z0 : Config N, ‖Yvec Z0‖ ^ 2 ∂μ0) ≤
        PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6 *
          (gaussianHeadlineM N : ℝ) ^ 18 := by
      simpa [Yvec, μ0] using hBoundSqY'
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hYpow_nonneg)
  have hIntSqY_int : Integrable (fun Z0 : Config N => ‖Yvec Z0‖ ^ 2) μ0 := by
    simpa [Yvec, μ0] using hIntSqY'
  -- integrability of the pathwise absolute-difference sum
  have hAbs_int : Integrable AbsSumY μ0 := by
    have h := integrable_pathwiseAbsSum_gaussPL (T := T) (f := f) D hbase.hT
      (Φ := D.Φ) hback0 (S := S) hS (τ := τ) hτprof (l := l) (φ := φ) (hφ := hφ)
      (horth := horth) (C3 := Gd.Cj 3) (C6 := Gd.C6) (m := (gaussianHeadlineM N : ℝ))
      hC3nn hC6nn hm1 hCb3 hl (by omega : 1 ≤ N)
    simpa [AbsSumY, Xv, Yv, μ0] using h
  -- Markov for the pathwise comparison
  have hGsum_int : Integrable Gsum μ0 := by
    have h := hAbs_int.indicator hHmeas
    have hfun : Gsum = Hset.indicator AbsSumY := by
      funext Z0
      by_cases hZ : Z0 ∈ Hset <;> simp [Gsum, Set.indicator, hZ]
    rw [hfun]
    exact h
  have hGsum_nonneg : ∀ Z0, 0 ≤ Gsum Z0 := by
    intro Z0
    dsimp [Gsum, AbsSumY]
    split_ifs
    · exact Finset.sum_nonneg fun b _ => abs_nonneg _
    · exact le_rfl
  have hmark_sum := markov_strict_le (μ := μ0) hGsum_nonneg hGsum_int hρpos
  have hGsum_bound : (∫ Z0 : Config N, Gsum Z0 ∂μ0) ≤
      Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
    have h : (∫ Z0 : Config N, Gsum Z0 ∂μ0) =
        ∫ Z0 : Config N,
          (if pathVN S f W ref t Z0 ≤
              (1 / 1000 : ℝ) * Real.log (N : ℝ)
            then ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
              |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S τ Z0) b -
                gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                  (gaussianHeadlineFamily Gd N).hφ Z0 b|
            else 0) ∂(initialProductLaw (f 0) N) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun Z0 => ?_)
      dsimp [Gsum, Hset, AbsSumY, Xv, Yv, μ0, l, φ, hφ]
    rw [h]
    exact hPathInt
  have hmark_sum_bound :
      μ0.real {Z0 : Config N | ρ < Gsum Z0} ≤
        (Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) / ρ := by
    calc μ0.real {Z0 : Config N | ρ < Gsum Z0}
        ≤ (∫ Z0 : Config N, Gsum Z0 ∂μ0) / ρ := hmark_sum
      _ ≤ _ := div_le_div_of_nonneg_right hGsum_bound hρpos.le
  -- Markov for the Y norm
  have hYsq_nonneg : ∀ Z0, 0 ≤ ‖Yvec Z0‖ ^ 2 := fun Z0 => sq_nonneg _
  have hmark_Y := markov_strict_le (μ := μ0) hYsq_nonneg hIntSqY_int (ε := Yb ^ 2)
    (sq_pos_of_pos hYbpos)
  have hYbad_bound : μ0.real {Z0 : Config N | Yb < ‖Yvec Z0‖} ≤
      (max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6) 0 *
          (gaussianHeadlineM N : ℝ) ^ 18) / Yb ^ 2 := by
    have hsub : {Z0 : Config N | Yb < ‖Yvec Z0‖} ⊆
        {Z0 : Config N | Yb ^ 2 < ‖Yvec Z0‖ ^ 2} := by
      intro Z0 hZ0
      change Yb < ‖Yvec Z0‖ at hZ0
      change Yb ^ 2 < ‖Yvec Z0‖ ^ 2
      have hnorm0 : 0 ≤ ‖Yvec Z0‖ := norm_nonneg _
      have hnormpos : 0 < ‖Yvec Z0‖ := lt_trans hYbpos hZ0
      calc Yb ^ 2 = Yb * Yb := by ring
        _ < ‖Yvec Z0‖ * Yb := mul_lt_mul_of_pos_right hZ0 hYbpos
        _ < ‖Yvec Z0‖ * ‖Yvec Z0‖ := mul_lt_mul_of_pos_left hZ0 hnormpos
        _ = ‖Yvec Z0‖ ^ 2 := by ring
    calc μ0.real {Z0 : Config N | Yb < ‖Yvec Z0‖}
        ≤ μ0.real {Z0 : Config N | Yb ^ 2 < ‖Yvec Z0‖ ^ 2} :=
          measureReal_mono hsub
      _ ≤ (∫ Z0 : Config N, ‖Yvec Z0‖ ^ 2 ∂μ0) / Yb ^ 2 := hmark_Y
      _ ≤ _ := div_le_div_of_nonneg_right hIntSq_bound (sq_nonneg Yb)
  -- sets and measurability
  let D_X : Set (Config N) :=
    {Z : Config N | gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * Smat / 12}
  let D_Y : Set (Config N) :=
    {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * Smat / 3}
  have hXmeas : Measurable (fun Z : Config N => gaussPLVectorX D.Φ τ φ Z) :=
    measurable_gaussPLVectorX_any D hτprof N φ hφ
  have hPXmeas : Measurable (fun Z : Config N =>
      gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)) :=
    measurable_gaussPLQuadraticForm B hXmeas
  have hDX_meas : MeasurableSet D_X :=
    measurableSet_lt measurable_const hPXmeas
  have hPYmeas : Measurable (fun Z0 : Config N =>
      gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0)) := by
    have hYmeas : Measurable (fun Z0 : Config N => gaussPLVectorY D τ φ hφ Z0) :=
      measurable_gaussPLVectorY_any D N φ hφ
    exact measurable_gaussPLQuadraticForm B hYmeas
  have hDY_meas : MeasurableSet D_Y :=
    measurableSet_lt hPYmeas measurable_const
  -- closeness transfer
  let Slice : Set (Config N) :=
    {Z0 : Config N |
      pathVN S f W ref t Z0 ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ) ∧
        (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2}
  let GoodClose : Set (Config N) :=
    {Z0 : Config N | AbsSumY Z0 ≤ ρ} ∩ {Z0 : Config N | ‖Yvec Z0‖ ≤ Yb}
  let GoodPY : Set (Config N) :=
    {Z0 : Config N | 2 * Smat / 3 ≤ gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0)}
  have hSubGood : Slice ∩ GoodClose ∩ GoodPY ⊆
      {Z0 : Config N | S τ Z0 ∈ D_X ∧
        pathReferenceRatio S f W ref τ Z0 ≤ M} := by
    intro Z0 hZ0
    rcases hZ0 with ⟨⟨hSlice, hGood⟩, hPY⟩
    have hHmem : Z0 ∈ Hset := hSlice.1
    have hR2 : (pathReferenceRatio S f W ref τ Z0) ^ 2 ≤ M ^ 2 := hSlice.2
    have hsum_le : ∑ b : Fin l,
        |gaussPLVectorX D.Φ τ φ (S τ Z0) b - gaussPLVectorY D τ φ hφ Z0 b| ≤ ρ := hGood.1
    have hy_le : ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖ ≤ Yb := by
      simpa [Yvec] using hGood.2
    have hcloseF := gaussPLQuadraticForm_close_slack (B := B) (MB := MB) hBnorm hMB0
      (x := gaussPLVectorX D.Φ τ φ (S τ Z0))
      (y := gaussPLVectorY D τ φ hφ Z0)
      (ρ := ρ) (Ybound := Yb) (S := Smat) (θ := 1 / 4) (by norm_num)
      hρpos.le hYbpos.le hSge1 hsum_le hy_le (by linarith [hclose])
    have hPY' : 2 * Smat / 3 ≤ gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) := hPY
    have hPX_gt : gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ (S τ Z0)) > 5 * Smat / 12 := by
      have h1 := abs_lt.mp hcloseF
      have h2 : gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ (S τ Z0)) >
          gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) - Smat / 4 := by linarith [h1.1]
      have h3 : 2 * Smat / 3 - Smat / 4 = 5 * Smat / 12 := by ring
      linarith [h2, hPY', h3]
    have hRle : pathReferenceRatio S f W ref τ Z0 ≤ M := by
      have hRabs : |pathReferenceRatio S f W ref τ Z0| ≤ M := by
        have := abs_le_of_sq_le_sq hR2 hMpos.le
        simpa [sq_abs] using this
      exact (abs_le.mp hRabs).2
    exact ⟨hPX_gt, hRle⟩
  -- change of measure at τ
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hbase.hT]
  have hfτmeas : Measurable (f τ) := hbase.measurable_of_mem hτprof
  have hqmeas : Measurable (referenceOneParticleDensity f W N ref τ) :=
    measurable_referenceOneParticleDensity hfτmeas hWc
  have hqnn : ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N ref τ z :=
    referenceOneParticleDensity_nonneg (fun z => le_of_lt (hbase.positive τ hτprof z)) hWnn
  have hqpos : ∀ z : Phase, 0 < referenceOneParticleDensity f W N ref τ z := by
    intro z
    cases ref with
    | gaussian => exact hbase.positive τ hτprof z
    | mixture =>
        exact referenceOneParticleDensity_pos_mixture hN (hbase.positive τ hτprof) hWnn z
  have hChange := initial_trace_densityRatio_le hS hbase hqmeas hqnn hqpos hDX_meas hMpos.le
  have hGoodBound : μ0.real (Slice ∩ GoodClose ∩ GoodPY) ≤ M * Qτ.real D_X := by
    calc μ0.real (Slice ∩ GoodClose ∩ GoodPY)
        ≤ μ0.real {Z0 : Config N | S τ Z0 ∈ D_X ∧
            pathReferenceRatio S f W ref τ Z0 ≤ M} :=
          measureReal_mono hSubGood
      _ ≤ M * Qτ.real D_X := by simpa [μ0, Qτ] using hChange
  -- decomposition of the slice
  have hcov : Slice ⊆ (Slice ∩ GoodClose ∩ GoodPY) ∪
      ((Slice ∩ GoodCloseᶜ) ∪ (Slice ∩ D_Y)) := by
    intro Z0 hZ0
    by_cases hG : Z0 ∈ GoodClose
    · by_cases hP : Z0 ∈ GoodPY
      · exact Or.inl ⟨⟨hZ0, hG⟩, hP⟩
      · refine Or.inr (Or.inr ⟨hZ0, ?_⟩)
        have hnot : ¬ 2 * Smat / 3 ≤
            gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) := hP
        exact lt_of_not_ge hnot
    · exact Or.inr (Or.inl ⟨hZ0, hG⟩)
  have hSlice_dec : μ0.real Slice ≤
      μ0.real (Slice ∩ GoodClose ∩ GoodPY) +
        (μ0.real (Slice ∩ GoodCloseᶜ) + μ0.real (Slice ∩ D_Y)) := by
    have h1 : μ0.real Slice ≤ μ0.real ((Slice ∩ GoodClose ∩ GoodPY) ∪
        ((Slice ∩ GoodCloseᶜ) ∪ (Slice ∩ D_Y))) := measureReal_mono hcov
    have h2 := measureReal_union_le (μ := μ0)
      (Slice ∩ GoodClose ∩ GoodPY) ((Slice ∩ GoodCloseᶜ) ∪ (Slice ∩ D_Y))
    have h3 := measureReal_union_le (μ := μ0) (Slice ∩ GoodCloseᶜ) (Slice ∩ D_Y)
    linarith
  have hBadClose_sub : Slice ∩ GoodCloseᶜ ⊆
      {Z0 : Config N | ρ < Gsum Z0} ∪ {Z0 : Config N | Yb < ‖Yvec Z0‖} := by
    intro Z0 hZ0
    rcases hZ0 with ⟨hSlice, hnotGood⟩
    have hHmem : Z0 ∈ Hset := hSlice.1
    by_cases h1 : AbsSumY Z0 ≤ ρ
    · have h2 : ¬ ‖Yvec Z0‖ ≤ Yb := by
        intro h2
        exact hnotGood ⟨h1, h2⟩
      exact Or.inr (lt_of_not_ge h2)
    · have hgt : ρ < AbsSumY Z0 := lt_of_not_ge h1
      refine Or.inl ?_
      dsimp [Gsum]
      rw [if_pos hHmem]
      exact hgt
  have hBadClose_bound : μ0.real (Slice ∩ GoodCloseᶜ) ≤
      (Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) / ρ +
        (max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6) 0 *
            (gaussianHeadlineM N : ℝ) ^ 18) / Yb ^ 2 := by
    have h1 := measureReal_mono (μ := μ0) hBadClose_sub
    have h2 := measureReal_union_le (μ := μ0)
      {Z0 : Config N | ρ < Gsum Z0} {Z0 : Config N | Yb < ‖Yvec Z0‖}
    linarith [hmark_sum_bound, hYbad_bound]
  have hDY_bound : μ0.real (Slice ∩ D_Y) ≤ μ0.real D_Y :=
    measureReal_mono (Set.inter_subset_right)
  -- combine with the quadratic-loss bound
  have hQnonneg : 0 ≤ Qτ.real D_X := measureReal_nonneg
  have hDYnonneg : 0 ≤ μ0.real D_Y := measureReal_nonneg
  have hCombined : M * Qτ.real D_X + μ0.real D_Y ≤
      M * (Cq * Real.exp (-(cq * Smat)) + err) := by
    have h1 : Qτ.real D_X + μ0.real D_Y ≤
        Cq * Real.exp (-(cq * Smat)) + err := by
      simpa [B, Smat, D_X, D_Y, Qτ, μ0, l, φ, hφ] using hQuad
    have h2 : M * (Qτ.real D_X + μ0.real D_Y) ≤
        M * (Cq * Real.exp (-(cq * Smat)) + err) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hMpos)
    have h3 : M * Qτ.real D_X + μ0.real D_Y ≤
        M * (Qτ.real D_X + μ0.real D_Y) := by
      have : 0 ≤ (M - 1) * Qτ.real D_X := mul_nonneg (by linarith) hQnonneg
      nlinarith
    exact h3.trans h2
  calc μ0.real Slice
      ≤ μ0.real (Slice ∩ GoodClose ∩ GoodPY) +
          (μ0.real (Slice ∩ GoodCloseᶜ) + μ0.real (Slice ∩ D_Y)) := hSlice_dec
    _ ≤ M * Qτ.real D_X +
          (((Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) / ρ) +
          (max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6) 0 *
              (gaussianHeadlineM N : ℝ) ^ 18) / Yb ^ 2) + μ0.real D_Y := by
        linarith [hGoodBound, hBadClose_bound, hDY_bound]
    _ = (Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) / ρ +
          (max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6) 0 *
              (gaussianHeadlineM N : ℝ) ^ 18) / Yb ^ 2 +
          (M * Qτ.real D_X + μ0.real D_Y) := by ring
    _ ≤ (Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) / ρ +
          (max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0) (Gd.Cj 3) Gd.C6) 0 *
              (gaussianHeadlineM N : ℝ) ^ 18) / Yb ^ 2 +
          M * (Cq * Real.exp (-(cq * Smat)) + err) := by
        gcongr
    _ = _ := by rfl

end

end RieszChaos
