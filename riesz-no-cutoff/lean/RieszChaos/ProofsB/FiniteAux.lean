module

public import RieszChaos.ProofsB.PathwisePointwise
public import RieszChaos.Loss.PathLossGaussianSupport
public import RieszChaos.ProofsB.PathwiseComparisonJoint
public import RieszChaos.ProofsB.TubeSequence
public import RieszChaos.ProofsB.YMoment
public import RieszChaos.ProofsB.ChangeMeasure
public import RieszChaos.ProofsB.JointY
public import RieszChaos.ProofsB.CLTGeneral

/-!
# Auxiliary estimates for the Gaussian path-loss headline
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-! ## Uniform small-time matrix bound and tube threshold arithmetic -/

lemma norm_tubeCovMatrix_le_of_time_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (hT : 0 < T) {MT MU tStar τ : ℝ}
    (hMT0 : 0 ≤ MT) (hMU0 : 0 ≤ MU)
    (hMT : ∀ s ∈ profileTimeInterval T, ‖D.Tfam s‖ ≤ MT)
    (hMU : ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ MU)
    (hτ0 : 0 ≤ τ) (hτle : τ ≤ tStar) (htStarT : tStar ≤ T)
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a))) :
    ‖gaussPLTubeCovMatrix D τ φ hφ‖ ≤ MT * MU * tStar * (MU + 1) := by
  classical
  have hτT : τ ≤ T := hτle.trans htStarT
  have hτprof : τ ∈ profileTimeInterval T := ⟨hτ0, by linarith⟩
  have hUs : ‖D.Ufam τ 0‖ ≤ MU := hMU τ hτprof
  have hUsub : ‖D.Ufam τ 0 - 1‖ ≤ MT * MU * τ :=
    PathLossMixture.norm_Ufam_sub_one_le D hT hτ0 hτT hMT0 hMU0 hMT hMU
  have hsigma : ‖D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1‖ ≤
      MT * MU * τ * (MU + 1) := by
    calc ‖D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1‖
        ≤ ‖D.Ufam τ 0 - 1‖ * (‖D.Ufam τ 0‖ + 1) :=
          PathLossMixture.norm_sigma_sub_one_le D τ
      _ ≤ (MT * MU * τ) * (MU + 1) := by
          refine mul_le_mul hUsub ?_ ?_ ?_
          · have hUnn : 0 ≤ ‖D.Ufam τ 0‖ := norm_nonneg _
            linarith
          · positivity
          · positivity
  have hstep : MT * MU * τ * (MU + 1) ≤ MT * MU * tStar * (MU + 1) := by
    have h1 : MT * MU * τ ≤ MT * MU * tStar :=
      mul_le_mul_of_nonneg_left hτle (mul_nonneg hMT0 hMU0)
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  calc ‖gaussPLTubeCovMatrix D τ φ hφ‖
      ≤ ‖D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1‖ :=
        PathLossMixture.norm_tubeCovMatrix_le_opNorm D τ φ hφ horth
    _ ≤ MT * MU * tStar * (MU + 1) := hsigma.trans hstep

/-- The tube threshold `smallTubeStart (m(N)) = m(N)^{-1/4}` is eventually
below `K/(c log N)` for every fixed `K,c>0`. -/
lemma eventually_smallTubeStart_gaussianHeadlineM_le {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      smallTubeStart (gaussianHeadlineM N) ≤ K / (c * Real.log (N : ℝ)) := by
  have hlogN_ge : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  have hlogm := eventually_log_gaussianHeadlineM_ge
  have hlog_le : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 8000 : ℝ) :=
    eventually_log_le_rpow (by norm_num)
  have htail_tend : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 8000 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (-(1 / 8000 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8000)
    exact hpow.comp tendsto_natCast_atTop_atTop
  have htail : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(1 / 8000 : ℝ)) ≤ K / c :=
    htail_tend.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hlogN_ge, hlogm, hlog_le, htail, eventually_ge_atTop (1 : ℕ)]
    with N hlogN hlogmN hlog_leN htailN hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN
  have hm_ge_two : (2 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
    have := gaussianHeadlineM_cast N
    rw [this]
    exact le_max_left _ _
  have hmpos : (0 : ℝ) < (gaussianHeadlineM N : ℝ) := by linarith
  -- lower bound `m ≥ N^{1/1000}`
  have hlog_exp : Real.exp (Real.log (N : ℝ) / 1000) ≤
      (gaussianHeadlineM N : ℝ) := by
    have h := Real.exp_le_exp.mpr hlogmN
    simpa [Real.exp_log hNpos, Real.exp_log hmpos] using h
  have hNpow_le_m : (N : ℝ) ^ (1 / 1000 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
    calc (N : ℝ) ^ (1 / 1000 : ℝ)
        = Real.exp (Real.log (N : ℝ) * (1 / 1000 : ℝ)) :=
          Real.rpow_def_of_pos hNpos _
      _ = Real.exp (Real.log (N : ℝ) / 1000) := by ring_nf
      _ ≤ (gaussianHeadlineM N : ℝ) := hlog_exp
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.rpow_pos_of_pos hNpos _
  have hstart_le : smallTubeStart (gaussianHeadlineM N) ≤
      (N : ℝ) ^ (-(1 / 4000 : ℝ)) := by
    unfold smallTubeStart
    have hle := Real.rpow_le_rpow_of_nonpos hNpow_pos hNpow_le_m (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have hcalc : ((N : ℝ) ^ (1 / 1000 : ℝ)) ^ (-(1 / 4 : ℝ)) =
        (N : ℝ) ^ (-(1 / 4000 : ℝ)) := by
      rw [← Real.rpow_mul hNpos.le]
      norm_num
    rw [hcalc] at hle
    exact hle
  -- multiply by `log N` and use `log N ≤ N^{1/8000}`
  have hprod_le : (N : ℝ) ^ (-(1 / 4000 : ℝ)) * Real.log (N : ℝ) ≤ K / c := by
    have hpow_nn : 0 ≤ (N : ℝ) ^ (-(1 / 4000 : ℝ)) := Real.rpow_nonneg hNpos.le _
    calc (N : ℝ) ^ (-(1 / 4000 : ℝ)) * Real.log (N : ℝ)
        ≤ (N : ℝ) ^ (-(1 / 4000 : ℝ)) * (N : ℝ) ^ (1 / 8000 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_leN hpow_nn
      _ = (N : ℝ) ^ (-(1 / 8000 : ℝ)) := by
          rw [← Real.rpow_add hNpos]
          congr 1; norm_num
      _ ≤ K / c := htailN
  have hright_eq : K / (c * Real.log (N : ℝ)) = (K / c) / Real.log (N : ℝ) := by
    field_simp [hLpos.ne', hc.ne']
  rw [hright_eq, le_div_iff₀ hLpos]
  calc smallTubeStart (gaussianHeadlineM N) * Real.log (N : ℝ)
      ≤ (N : ℝ) ^ (-(1 / 4000 : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hstart_le hLpos.le
    _ ≤ K / c := hprod_le

/-- General-`N` wrapper around the shifted-index `Y` second-moment bound. -/
lemma gaussPLVectorY_norm_sq_integrable_and_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 m : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (hl : (l : ℝ) ≤ C6 * m ^ 6)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun Z0 : Config N =>
        ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖ ^ 2)
        (initialProductLaw (f 0) N) ∧
      (∫ Z0 : Config N,
        ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖ ^ 2
        ∂(initialProductLaw (f 0) N)) ≤
      PathLossMixture.gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 18 := by
  cases N with
  | zero => omega
  | succ n =>
      exact PathLossMixture.gaussPLVectorY_norm_sq_integral_le_succ
        D hT hback hτ φ hφ horth hC3 hC6 hm1 hCb hl n

/-- Markov's inequality for a strict tail, with an explicit integral bound. -/
lemma markov_strict_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hgint : Integrable g μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {x : α | ε < g x} ≤ (∫ x, g x ∂μ) / ε := by
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := g) (Filter.Eventually.of_forall hg0) hgint ε
  have hsub : {x : α | ε < g x} ⊆ {x : α | ε ≤ g x} :=
    fun x hx => (show ε ≤ g x from le_of_lt hx)
  have hmono : μ.real {x : α | ε < g x} ≤ μ.real {x : α | ε ≤ g x} :=
    measureReal_mono hsub
  have heq : μ.real {x : α | ε ≤ g x} = (ε * μ.real {x : α | ε ≤ g x}) / ε := by
    field_simp [hε.ne']
  calc μ.real {x : α | ε < g x}
      ≤ μ.real {x : α | ε ≤ g x} := hmono
    _ = (ε * μ.real {x : α | ε ≤ g x}) / ε := heq
    _ ≤ (∫ x, g x ∂μ) / ε :=
      div_le_div_of_nonneg_right hmark hε.le

/-- Pointwise time-averaging consequence of the lower tail of `V_N(t)`: on
the event `V_N(t) < c t log N`, a positive fraction `t/4` of times in
`(t/2,t]` have likelihood ratio at most `2 * exp(c t log N)`. -/
lemma pathVN_time_average_good_measure {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t c : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hc : 0 < c)
    {Z0 : Config N} (hZ0 : Z0 ∉ collisionSet N)
    (hV : pathVN S f (fun _ => 0) .gaussian t Z0 < c * t * Real.log (N : ℝ)) :
    (t / 4 : ℝ) ≤
      ∫ s in Set.Ioc (t / 2) t,
        (if (pathReferenceRatio S f (fun _ => 0) .gaussian s Z0) ^ 2 ≤
            (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2 then (1 : ℝ) else 0) := by
  classical
  have hfree : IsCollisionFree Z0 :=
    (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let R : ℝ → ℝ := fun s => pathReferenceRatio S f (fun _ => 0) .gaussian s Z0
  let f2 : ℝ → ℝ := fun s => (R s) ^ 2
  let M : ℝ := 2 * Real.exp (c * t * Real.log (N : ℝ))
  have hMpos : 0 < M := by
    dsimp [M]; positivity
  have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
  have hcontR : ContinuousOn R (profileTimeInterval T) :=
    continuousOn_pathReferenceRatio_of_profile (ref := .gaussian) hbase
      (continuous_const) (fun z => le_refl 0) hN hS hfree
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
      ProofsB.m3pPathRatioJoint (T := T) (f := f) S (s, Z0)) := by
    have hJ := ProofsB.m3p_measurable_pathReferenceRatio_gaussian_joint
      (T := T) (f := f) (N := N) hbase hS
    exact hJ.comp (measurable_id.prodMk measurable_const)
  have hg_eq : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ProofsB.m3pPathRatioJoint (T := T) (f := f) S (s, Z0) = R s := by
    intro s hs
    have hsIocT : s ∈ Set.Ioc (0 : ℝ) (T + 1) :=
      ⟨hs.1, by linarith [hs.2, htT]⟩
    have hmod : ProofsB.m3pFlowMod S s Z0 = S s Z0 := by
      simp [ProofsB.m3pFlowMod, hZ0]
    dsimp [R]
    simp [ProofsB.m3pPathRatioJoint, hsIocT, pathReferenceRatio, hmod]
  let g : ℝ → ℝ := fun s => ProofsB.m3pPathRatioJoint (T := T) (f := f) S (s, Z0)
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
          (ProofsB.m3pPathRatioJoint (T := T) (f := f) S (s, Z0)) ^ 2 := by
        rwa [heq]
      simp [hR, hg']
    · have hg' : ¬ M ^ 2 ≤
          (ProofsB.m3pPathRatioJoint (T := T) (f := f) S (s, Z0)) ^ 2 := by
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
    · have hg' : (ProofsB.m3pPathRatioJoint (T := T) (f := f) S (s, Z0)) ^ 2 ≤ M ^ 2 := by
        rwa [heq]
      simp [hR, hg']
    · have hg' : ¬ (ProofsB.m3pPathRatioJoint (T := T) (f := f) S (s, Z0)) ^ 2 ≤ M ^ 2 := by
        rwa [heq]
      simp [hR, hg']
  calc t / 4 ≤ μI.real Ag := le_of_lt hAg_gt
    _ = ∫ s, (if (g s) ^ 2 ≤ M ^ 2 then (1 : ℝ) else 0) ∂μI := hindicator.symm
    _ = ∫ s, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) ∂μI :=
        (integral_congr_ae hfun_ae).symm
    _ = ∫ s in Iocc, (if f2 s ≤ M ^ 2 then (1 : ℝ) else 0) := rfl

/-- Coordinate integrability of the empirical `Y` vector, obtained from its
finite second moment and coordinate domination by the Euclidean norm. -/
lemma integrable_gaussPLVectorY_apply {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 m : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (hl : (l : ℝ) ≤ C6 * m ^ 6)
    {N : ℕ} (hN : 1 ≤ N) (a : Fin l) :
    Integrable (fun Z0 : Config N => gaussPLVectorY D τ φ hφ Z0 a)
      (initialProductLaw (f 0) N) := by
  classical
  haveI hprobInit : IsProbabilityMeasure (initialProductLaw (f 0) N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f 0))
    infer_instance
  obtain ⟨hIntSq, _⟩ := gaussPLVectorY_norm_sq_integrable_and_le
    D hT hback hτ φ hφ horth hC3 hC6 hm1 hCb hl hN
  have hYmeas : Measurable (fun Z0 : Config N => gaussPLVectorY D τ φ hφ Z0 a) :=
    (measurable_pi_apply a).comp (measurable_gaussPLVectorY_any D N φ hφ)
  let Ynorm : Config N → ℝ := fun Z0 =>
    ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖
  have hIntNormSq : Integrable (fun Z0 : Config N => Ynorm Z0 ^ 2)
      (initialProductLaw (f 0) N) := hIntSq
  have hIntDom : Integrable (fun Z0 : Config N => 1 + Ynorm Z0 ^ 2)
      (initialProductLaw (f 0) N) :=
    (integrable_const (1 : ℝ)).add hIntNormSq
  refine hIntDom.mono' hYmeas.aestronglyMeasurable ?_
  filter_upwards with Z0
  have hcoord : |gaussPLVectorY D τ φ hφ Z0 a| ≤ Ynorm Z0 := by
    have h := PiLp.norm_apply_le (p := (2 : ENNReal))
      (WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)) a
    simpa [Ynorm, Real.norm_eq_abs] using h
  have hr : 0 ≤ Ynorm Z0 := norm_nonneg _
  have hdom : Ynorm Z0 ≤ 1 + Ynorm Z0 ^ 2 := by
    nlinarith [sq_nonneg (Ynorm Z0 - 1)]
  rw [Real.norm_eq_abs]
  exact hcoord.trans hdom


/-- Integrability of a coordinate of the pulled-back empirical `X` vector
along the flow, using the pointwise `C_b^3` bound. -/
lemma integrable_gaussPLVectorX_comp_flow {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {C3 m : ℝ} (hCb3 : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (hN1 : 1 ≤ N) (a : Fin l) :
    Integrable (fun Z0 : Config N =>
        gaussPLVectorX D.Φ τ φ (S τ Z0) a)
      (initialProductLaw (f 0) N) := by
  classical
  have hprobInit : IsProbabilityMeasure (initialProductLaw (f 0) N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f 0))
    infer_instance
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmeasEnd : Measurable (fun Z : Config N => gaussPLVectorX D.Φ τ φ Z a) :=
    (measurable_pi_apply a).comp (measurable_gaussPLVectorX_any D hτ N φ hφ)
  have hmeas : Measurable (fun Z0 : Config N =>
      gaussPLVectorX D.Φ τ φ (S τ Z0) a) :=
    hmeasEnd.comp (hS.measurable τ)
  have hB0 : 0 ≤ C3 * m ^ 6 := cbBound_nonneg (hCb3 a)
  have hphiBound : ∀ z : Phase, |φ a z| ≤ C3 * m ^ 6 := by
    intro z
    have h := (hCb3 a).bound 0 (Nat.zero_le 3) z
    simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using h
  have hXbound : ∀ Z : Config N,
      |gaussPLVectorX D.Φ τ φ Z a| ≤ (N : ℝ) * (C3 * m ^ 6) := by
    intro Z
    have hrew : gaussPLVectorX D.Φ τ φ Z a =
        (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin N, φ a (D.Φ 0 τ (Z i)) := by
      rfl
    rw [hrew, abs_mul]
    have hcoeff_nn : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
    rw [abs_of_nonneg hcoeff_nn]
    have hsum_abs : |∑ i : Fin N, φ a (D.Φ 0 τ (Z i))| ≤
        ∑ i : Fin N, |φ a (D.Φ 0 τ (Z i))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsum_le : ∑ i : Fin N, |φ a (D.Φ 0 τ (Z i))| ≤
        ∑ _i : Fin N, (C3 * m ^ 6) :=
      Finset.sum_le_sum fun i _ => hphiBound _
    have hsum_eq : (∑ _i : Fin N, (C3 * m ^ 6)) =
        (N : ℝ) * (C3 * m ^ 6) := by simp
    have hcoeff_le : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      simpa using this
    have hNnonneg : 0 ≤ (N : ℝ) := hNpos.le
    calc (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          |∑ i : Fin N, φ a (D.Φ 0 τ (Z i))|
        ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, |φ a (D.Φ 0 τ (Z i))| :=
          mul_le_mul_of_nonneg_left hsum_abs hcoeff_nn
      _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) * (C3 * m ^ 6)) := by
          rw [← hsum_eq]
          exact mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
      _ ≤ 1 * ((N : ℝ) * (C3 * m ^ 6)) := by
          exact mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg hNnonneg hB0)
      _ = (N : ℝ) * (C3 * m ^ 6) := by ring
  have hbound_global : ∀ Z0 : Config N,
      |gaussPLVectorX D.Φ τ φ (S τ Z0) a| ≤ (N : ℝ) * (C3 * m ^ 6) :=
    fun Z0 => hXbound (S τ Z0)
  exact Integrable.of_bound hmeas.aestronglyMeasurable ((N : ℝ) * (C3 * m ^ 6))
    (Filter.Eventually.of_forall hbound_global)

/-- Integrability of the pathwise coordinate-difference sum. -/
lemma integrable_pathwiseAbsSum_gaussPL {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 m : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m)
    (hCb3 : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (hl : (l : ℝ) ≤ C6 * m ^ 6)
    (hN1 : 1 ≤ N) :
    Integrable (fun Z0 : Config N =>
        ∑ b : Fin l,
          |gaussPLVectorX D.Φ τ φ (S τ Z0) b -
            gaussPLVectorY D τ φ hφ Z0 b|)
      (initialProductLaw (f 0) N) := by
  classical
  refine integrable_finsetSum Finset.univ ?_
  intro b _
  have hX := integrable_gaussPLVectorX_comp_flow D hS hτ φ hφ hCb3 hN1 b
  have hY := integrable_gaussPLVectorY_apply D hT hback hτ φ hφ horth
    hC3 hC6 hm1 hCb3 hl hN1 b
  exact (hX.sub hY).abs


end

end RieszChaos
