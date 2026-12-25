module

public import RieszChaos.ProofsB.MixtureBounds
public import RieszChaos.ProofsB.GaussianLawIdentities
public import RieszChaos.ProofsB.EnergySeparation
public import RieszChaos.ProofsB.SeparationEvent

/-!
# Finite-time path-loss bound for the mixture reference law
-/


@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
open scoped Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

open RieszChaos.Proofs RieszChaos.ProofsB RieszChaos.ProofsB.Mixture

lemma tendsto_nat_rpow_neg (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-a)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ (-a)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop ha
  exact h.comp tendsto_natCast_atTop_atTop

lemma mixture_referenceOneParticle_measurable
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    Measurable (referenceOneParticleDensity f W N .mixture τ) := by
  have hEq : referenceOneParticleDensity f W N .mixture τ =
      fun z => (1 - (N : ℝ)⁻¹) * f τ z + (N : ℝ)⁻¹ * W z := by
    funext z; rw [referenceOneParticleDensity_mixture]
  rw [hEq]
  exact (measurable_const.mul (hbase.measurable_of_mem hτ)).add
    (measurable_const.mul hW.continuous.measurable)

lemma mixture_referenceOneParticle_nonneg
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N .mixture τ z := by
  intro z
  rw [referenceOneParticleDensity_mixture]
  exact add_nonneg
    (mul_nonneg (one_sub_inv_natCast_nonneg N) (le_of_lt (hbase.positive τ hτ z)))
    (mul_nonneg (inv_natCast_nonneg N) (hW.nonneg z))

lemma mixture_referenceOneParticle_pos
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    ∀ z : Phase, 0 < referenceOneParticleDensity f W N .mixture τ z := by
  intro z
  rw [referenceOneParticleDensity_mixture]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (one_sub_inv_natCast_pos hN) (hbase.positive τ hτ z))
    (mul_nonneg (inv_natCast_nonneg N) (hW.nonneg z))

lemma measureReal_mono_ae' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t := by
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

set_option maxHeartbeats 700000 in
/-- Uniform-in-`W` finite-time bound:
`∃ c C tStar > 0`, with `tStar ≤ T` and all constants chosen before `W`,
such that for every mixture density `W` and every Riesz flow `S`,
`PathLossFiniteBound f W .mixture S c C tStar` holds. -/
theorem mixture_finiteBound_uniform
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f) {M : ℝ} (hM : 0 < M) :
    ∃ c C tStar : ℝ,
      0 < c ∧ 0 < C ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
        ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
          (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
            PathLossFiniteBound f W .mixture S c C tStar := by
  classical
  letI hfin : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  letI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  obtain ⟨Gd⟩ := exists_gaussianTubeData hbase D
  let m : ℕ → ℕ := gaussianHeadlineM
  let C3 : ℝ := Gd.Cj 3
  let C6 : ℝ := Gd.C6
  have hC3_pos : 0 < C3 := Gd.hCj 3
  have hC6_pos : 0 < C6 := Gd.hC6
  have hc0_pos : 0 < Gd.c := Gd.hc
  let γ : ℝ := 1 / 1000
  have hγ0 : 0 ≤ γ := by norm_num [γ]
  have hγ1 : γ ≤ 1 / 1000 := le_rfl
  -- uniform quadratic-loss constants
  obtain ⟨cq, Cq, hcq_pos, hCq_nonneg, hloss⟩ :=
    m2mix_quadraticLossBoundCorrected_uniform (T := T) (f := f)
      hbase D (Mbound := M) m C3 Gd.c C6
  -- uniform pathwise constant
  let hback : GaussianBackwardTestAdjoint D.Φ D :=
    gaussianBackwardTestAdjoint_of_profile hbase D
  let CbAdj : ℝ := Classical.choose hback
  have hCbAdj_pos : 0 < CbAdj := (Classical.choose_spec hback).1
  have hCbAdj_nonneg : 0 ≤ CbAdj := le_of_lt hCbAdj_pos
  let CbR : ℝ := (2 * CbAdj) * Gd.Cj 1
  obtain ⟨Cpath, hCpath0, hpath⟩ :=
    m2mix_pathwiseComparison_uniform_pointwise (T := T) (f := f)
      (Φ := D.Φ) hbase D.frame M hM m C3 γ CbR C6
  -- separation constant
  obtain ⟨Csep, hCsep0, hCsep⟩ :=
    gaussianSeparationEvent_of_profile (T := T) hbase T
  -- `Y` moment constant
  let CY : ℝ := PathLossMixture.gaussPLYPolyConst CbAdj C3 C6
  have hCY_nonneg : 0 ≤ CY := by
    dsimp [CY, PathLossMixture.gaussPLYPolyConst]
    positivity
  -- propagator bounds
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss (T := T) (f := f) D hbase.hT
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss (T := T) (f := f) D hbase.hT
  -- constants `c` and `tStar`
  let c : ℝ := min (1 / 1000) (cq * Gd.c / 4000)
  have hc_pos : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) (div_pos (mul_pos hcq_pos Gd.hc) (by norm_num))
  have hc_le_gamma : c ≤ γ := by
    dsimp [c, γ]
    exact min_le_left _ _
  have hc_le_cq : c ≤ cq * Gd.c / 4000 := by
    dsimp [c]
    exact min_le_right _ _
  let tStar : ℝ := min T (min Gd.tStar (min 1 (1 / (1000 * c))))
  have htStar_pos : 0 < tStar := by
    dsimp [tStar]
    refine lt_min hbase.hT ?_
    refine lt_min Gd.htStar ?_
    refine lt_min (by norm_num) ?_
    positivity
  have htStar_le_T : tStar ≤ T := by
    dsimp [tStar]; exact min_le_left _ _
  have htStar_le_Gd : tStar ≤ Gd.tStar := by
    dsimp [tStar]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have htStar_le_one : tStar ≤ 1 := by
    dsimp [tStar]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hctStar : c * tStar ≤ 1 / 1000 := by
    have ht : tStar ≤ 1 / (1000 * c) := by
      dsimp [tStar]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    -- ht : tStar ≤ 1 / (1000 * c)
    have hmul : c * tStar ≤ c * (1 / (1000 * c)) :=
      mul_le_mul_of_nonneg_left ht hc_pos.le
    have heq : c * (1 / (1000 * c)) = 1 / 1000 := by
      field_simp [hc_pos.ne']
    linarith
  have hctStar_le : c * tStar ≤ 1 / 1000 := hctStar
  -- `MB` bound for the tube covariance matrix
  let MB : ℝ := MT * MU * tStar * (MU + 1)
  have hMB_nonneg : 0 ≤ MB := by dsimp [MB]; positivity
  -- threshold `K0`
  let K0 : ℝ := max (2 * c) (max (2000 * c / Gd.c) 1)
  have hK0_pos : 0 < K0 := by
    dsimp [K0]; positivity
  have hK0_2c : 2 * c ≤ K0 := le_max_left _ _
  have hK0_c0 : 2000 * c / Gd.c ≤ K0 :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hK0_one : 1 ≤ K0 := le_trans (le_max_right _ _) (le_max_right _ _)
  -- eventual conditions defining `Nbig`
  have hlog_ev : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  have hGd_m0_ev : ∀ᶠ N : ℕ in atTop, Gd.m0 ≤ m N :=
    eventually_gaussianHeadlineM_ge Gd.m0
  have hlogm_ev : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) / 1000 ≤ Real.log (m N : ℝ) :=
    eventually_log_gaussianHeadlineM_ge
  have hstart_ev : ∀ᶠ N : ℕ in atTop,
      smallTubeStart (m N) ≤ 1 / Real.log (N : ℝ) := by
    simpa [m] using
      (eventually_smallTubeStart_gaussianHeadlineM_le (K := 1) (c := 1)
        (by norm_num) (by norm_num))
  have hsmall_ev : ∀ᶠ N : ℕ in atTop,
      ∀ t : ℝ, K0 / (c * Real.log (N : ℝ)) ≤ t → 0 < t →
        ((m N : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
    eventually_smallTime_arith hγ0 hγ1 hc_pos hK0_pos
  have hlogrpow_ev : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
    eventually_log_le_rpow (by norm_num : (0 : ℝ) < 1 / 1000)
  have hm_le_ev : ∀ᶠ N : ℕ in atTop,
      ((m N : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
    have hNpow_ge2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
      have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 500)).comp
        tendsto_natCast_atTop_atTop
      exact ht.eventually (eventually_ge_atTop (2 : ℝ))
    filter_upwards [hNpow_ge2, eventually_ge_atTop (1 : ℕ)] with N h2 h1
    exact gaussianHeadlineM_le_rpow h1 h2
  have hclose_ev : ∀ᶠ N : ℕ in atTop,
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 40 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ))) < 1 / 3 := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 / 200 : ℝ))) atTop (𝓝 0) :=
      tendsto_nat_rpow_neg (3 / 200 : ℝ) (by norm_num)
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 / 25 : ℝ))) atTop (𝓝 0) :=
      tendsto_nat_rpow_neg (2 / 25 : ℝ) (by norm_num)
    have hlim : Tendsto (fun N : ℕ =>
        MB * (2 * (N : ℝ) ^ (-(3 / 200 : ℝ)) + (N : ℝ) ^ (-(2 / 25 : ℝ))))
        atTop (𝓝 0) := by
      have := ((h1.const_mul 2).add h2).const_mul MB
      simpa using this
    have hev := (tendsto_order.mp hlim).2 (1 / 3) (by norm_num)
    filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with N hNlt hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hmul1 : (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 40 : ℝ) =
        (N : ℝ) ^ (-(3 / 200 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    have hmul2 : (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (-(1 / 25 : ℝ)) =
        (N : ℝ) ^ (-(2 / 25 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    have hEq : MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 40 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ))) =
        MB * (2 * (N : ℝ) ^ (-(3 / 200 : ℝ)) + (N : ℝ) ^ (-(2 / 25 : ℝ))) := by
      calc MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
            (2 * (N : ℝ) ^ (1 / 40 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ)))
          = MB * (2 * ((N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 40 : ℝ)) +
              (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (-(1 / 25 : ℝ))) := by ring
        _ = MB * (2 * (N : ℝ) ^ (-(3 / 200 : ℝ)) + (N : ℝ) ^ (-(2 / 25 : ℝ))) := by
              rw [hmul1, hmul2]
    rwa [hEq]
  have hev_all : ∀ᶠ N : ℕ in atTop,
      (2 ≤ N) ∧ (1 ≤ Real.log (N : ℝ)) ∧
      Gd.m0 ≤ m N ∧
      Real.log (N : ℝ) / 1000 ≤ Real.log (m N : ℝ) ∧
      smallTubeStart (m N) ≤ 1 / Real.log (N : ℝ) ∧
      (∀ t : ℝ, K0 / (c * Real.log (N : ℝ)) ≤ t → 0 < t →
        ((m N : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) ∧
      Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) ∧
      ((m N : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) ∧
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 40 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ))) < 1 / 3 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hlog_ev, hGd_m0_ev, hlogm_ev,
      hstart_ev, hsmall_ev, hlogrpow_ev, hm_le_ev, hclose_ev]
      with N hN2 hlog1 hgm0 hlogm hstart hsmall hrpow hmle hclose
    exact ⟨hN2, hlog1, hgm0, hlogm, hstart, hsmall, hrpow, hmle, hclose⟩
  obtain ⟨Nbig, hNbig⟩ := Filter.eventually_atTop.mp hev_all
  -- final constants
  let Cmain : ℝ := 4 * Cq + 4 + 2 * Cpath + 2 * CY + 1
  have hCmain_nonneg : 0 ≤ Cmain := by dsimp [Cmain]; positivity
  let C : ℝ := max (Real.exp (c * tStar * Real.log (Nbig : ℝ)))
    (max (Real.exp K0) Cmain)
  have hCpos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨c, C, tStar, hc_pos, hCpos, htStar_pos, htStar_le_T, ?_⟩
  intro W hW S hS
  -- need `PathLossFiniteBound`
  intro N hN2 t ht0 htT_le
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  have hμ0_le_one : ∀ A : Set (Config N), μ0.real A ≤ 1 := by
    intro A
    have h := measureReal_mono (μ := μ0) (Set.subset_univ A)
    simpa using h
  have htT : t ≤ T := le_trans htT_le htStar_le_T
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let E : Set (Config N) :=
    {Z0 : Config N | pathVN (S N) f W .mixture t Z0 < c * t * Real.log (N : ℝ)}
  by_cases hNlt : N < Nbig
  · -- trivial bound for `N < Nbig`
    have hNbig2 : 2 ≤ Nbig := (hNbig Nbig le_rfl).1
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (Nbig : ℝ) := by
      refine Real.log_le_log ?_ ?_
      · exact hNpos
      · exact_mod_cast le_of_lt hNlt
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := le_of_lt hlogN_pos
    have hx_le : c * t * Real.log (N : ℝ) ≤ c * tStar * Real.log (Nbig : ℝ) := by
      have hc0 : 0 ≤ c := hc_pos.le
      have ht0' : 0 ≤ t := le_of_lt ht0
      calc c * t * Real.log (N : ℝ)
          ≤ c * tStar * Real.log (N : ℝ) := by
              gcongr
        _ ≤ c * tStar * Real.log (Nbig : ℝ) := by gcongr
    have hexp_le : Real.exp (c * t * Real.log (N : ℝ)) ≤ C := by
      have h1 : Real.exp (c * t * Real.log (N : ℝ)) ≤
          Real.exp (c * tStar * Real.log (Nbig : ℝ)) := Real.exp_le_exp.mpr hx_le
      have h2 : Real.exp (c * tStar * Real.log (Nbig : ℝ)) ≤ C := by
        dsimp [C]; exact le_max_left _ _
      exact le_trans h1 h2
    have hprob_le : μ0.real E ≤ 1 := hμ0_le_one E
    have hrhs : 1 ≤ C * Real.exp (-(c * t * Real.log (N : ℝ))) := by
      have hexppos : 0 < Real.exp (c * t * Real.log (N : ℝ)) := Real.exp_pos _
      have hdiv : 1 ≤ C / Real.exp (c * t * Real.log (N : ℝ)) := by
        rw [one_le_div₀ hexppos]
        exact hexp_le
      have hrew : C * Real.exp (-(c * t * Real.log (N : ℝ))) =
          C / Real.exp (c * t * Real.log (N : ℝ)) := by
        rw [Real.exp_neg, div_eq_mul_inv]
      rwa [hrew]
    exact le_trans hprob_le hrhs
  · have hNge : Nbig ≤ N := le_of_not_gt hNlt
    rcases hNbig N hNge with
      ⟨hN2big, hlog1, hgm0, hlogm, hstart, hsmall_t, hlogrpow, hmle, hclose⟩
    by_cases hsmallreg : c * t * Real.log (N : ℝ) ≤ K0
    · -- bounded `t log N` regime: probability ≤ 1
      have hexp_le : Real.exp (c * t * Real.log (N : ℝ)) ≤ C := by
        have h1 : Real.exp (c * t * Real.log (N : ℝ)) ≤ Real.exp K0 :=
          Real.exp_le_exp.mpr hsmallreg
        have h2 : Real.exp K0 ≤ C := by
          dsimp [C]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        exact le_trans h1 h2
      have hprob_le : μ0.real E ≤ 1 := hμ0_le_one E
      have hrhs : 1 ≤ C * Real.exp (-(c * t * Real.log (N : ℝ))) := by
        have hexppos : 0 < Real.exp (c * t * Real.log (N : ℝ)) := Real.exp_pos _
        have hdiv : 1 ≤ C / Real.exp (c * t * Real.log (N : ℝ)) := by
          rw [one_le_div₀ hexppos]
          exact hexp_le
        have hrew : C * Real.exp (-(c * t * Real.log (N : ℝ))) =
            C / Real.exp (c * t * Real.log (N : ℝ)) := by
          rw [Real.exp_neg, div_eq_mul_inv]
        rwa [hrew]
      exact le_trans hprob_le hrhs
    · -- main large regime
      have hlarge : K0 < c * t * Real.log (N : ℝ) := lt_of_not_ge hsmallreg
      have ht_lower : K0 / (c * Real.log (N : ℝ)) ≤ t := by
        rw [div_le_iff₀ (mul_pos hc_pos hlogN_pos)]
        linarith [hlarge]
      have hsmallN := hsmall_t t ht_lower ht0
      let mN : ℕ := m N
      have hmN_ge2 : 2 ≤ mN := le_trans Gd.hm0 hgm0
      have hmN_ge1R : (1 : ℝ) ≤ (mN : ℝ) := by
        exact_mod_cast (show 1 ≤ mN by omega)
      have hmN_pos : (0 : ℝ) < (mN : ℝ) := by
        exact_mod_cast (show 0 < mN by omega)
      have hlogm_pos : 0 < Real.log (mN : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < mN by omega))
      have hmN_le_rpow : (mN : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := hmle
      have hlogm_ge : Real.log (N : ℝ) / 1000 ≤ Real.log (mN : ℝ) := hlogm
      have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := hlog1
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := le_trans zero_le_one hlogN_ge1
      let Fam := gaussianHeadlineFamily (T := T) (f := f) Gd N
      let F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N Fam.l :=
        gaussianHeadlineTestFamily (T := T) (f := f) Gd N
      have hFam_hl : (Fam.l : ℝ) ≤ C6 * (mN : ℝ) ^ 6 := by
        simpa [Fam, mN, C6] using Fam.hl
      have hFam_hCb3 : ∀ b : Fin Fam.l,
          IsCbBound 3 (F.φ b) (C3 * (mN : ℝ) ^ 6) := by
        simpa [F, Fam, m, mN, C3, gaussianHeadlineTestFamily, gaussianHeadlineFamily] using Fam.hCb3
      have hFam_hCb1 : ∀ b : Fin Fam.l,
          IsCbOneBound (F.φ b) (2 * (Gd.Cj 1 * (mN : ℝ) ^ 4)) := by
        simpa [F, Fam, m, mN, gaussianHeadlineTestFamily, gaussianHeadlineFamily] using Fam.hCb1
      -- the per-`τ` bound used in the time average
      have hτ_bound : ∀ τ : ℝ, τ ∈ Set.Ioc (t / 2) t →
          μ0.real {Z0 : Config N |
            pathVN (S N) f W .mixture t Z0 < c * t * Real.log (N : ℝ) ∧
              (pathReferenceRatio (S N) f W .mixture τ Z0) ^ 2 ≤
                (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2} ≤
            (2 * Cq + 2 + Cpath + CY) * Real.exp (-(c * t * Real.log (N : ℝ))) := by
        intro τ hτI
        have hτ_gt : t / 2 < τ := hτI.1
        have hτ_le_t : τ ≤ t := hτI.2
        have hτhalf : t / 2 ≤ τ := le_of_lt hτ_gt
        have hτ0 : 0 < τ := by linarith [ht0, hτ_gt]
        have hτ0' : 0 ≤ τ := le_of_lt hτ0
        have hτT : τ ≤ T := le_trans hτ_le_t htT
        have hτmem : τ ∈ profileTimeInterval T := ⟨hτ0', by linarith⟩
        let atest : Fin Fam.l → ℝ → Phase → ℝ :=
          mixtureBackwardFamily D hback F (Gd.Cj 1) hFam_hCb1 hτmem
        have hspec := mixtureBackwardFamily_spec D hback F (Gd.Cj 1) hFam_hCb1 hτmem
        have hbackcond : ∀ b : Fin Fam.l,
            IsBackwardTest 2 T f D.Φ (atest b) ∧
            atest b τ = F.φ b ∧
            ∀ s ∈ profileTimeInterval T,
              IsCbOneBound (atest b s) (CbR * (mN : ℝ) ^ 4) := by
          intro b
          rcases hspec.1 b with ⟨hb1, hb2, hb3⟩
          refine ⟨hb1, hb2, ?_⟩
          intro s hs
          have hb3' := hb3 s hs
          simpa [CbR, CbAdj, mN] using hb3'
        have hθabs : ∀ b : Fin Fam.l, IsCbOneBound (atest b 0) (CbR * (mN : ℝ) ^ 4) := by
          intro b
          exact (hbackcond b).2.2 0 (m3_mem_profile_zero hbase)
        -- pathwise comparison integral bound
        have hRint := hpath W hW S hS N hN2 t ht0 htT τ hτhalf hτ_le_t
          Fam.l F atest hbackcond hFam_hl hsmallN
        let Rint : ℝ := Cpath * t * ((mN : ℕ) : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
        have hRint_eq : Rint =
            Cpath * t * ((mN : ℕ) : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := rfl
        -- `Y` second-moment bound
        have hYraw := gaussPLVectorY_norm_sq_integrable_and_le
          (T := T) (f := f) D hbase.hT hback hτmem F.φ F.hφ Fam.horth
          hC3_pos.le hC6_pos.le hmN_ge1R hFam_hCb3 hFam_hl (N := N) hN1
        have hYint_int : Integrable (fun Z0 : Config N =>
            ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ^ 2) μ0 := by
          simpa [μ0] using hYraw.1
        let Yint : ℝ := CY * ((mN : ℕ) : ℝ) ^ 18
        have hYint_le : (∫ Z0 : Config N,
            ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ^ 2 ∂μ0) ≤ Yint := by
          have h := hYraw.2
          simpa [μ0, Yint, CY, CbAdj, C3, C6, mN] using h
        -- tube lower bound and `S ≥ 1`
        have hSm_tube : Gd.c * τ * Real.log (mN : ℝ) ≤
            gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ F.φ F.hφ) := by
          have h1log_le : 1 / Real.log (N : ℝ) ≤
              K0 / (2 * c * Real.log (N : ℝ)) := by
            have hden : 0 < 2 * c * Real.log (N : ℝ) := by positivity
            rw [div_le_div_iff₀ hlogN_pos hden]
            have hmul := mul_le_mul_of_nonneg_right hK0_2c hlogN_pos.le
            simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
          have hhalf : K0 / (2 * c * Real.log (N : ℝ)) ≤ t / 2 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c * Real.log (N : ℝ))]
            have h0 : K0 ≤ t * (c * Real.log (N : ℝ)) :=
              (div_le_iff₀ (mul_pos hc_pos hlogN_pos)).mp ht_lower
            have hmul : (t / 2) * (2 * c * Real.log (N : ℝ)) =
                t * (c * Real.log (N : ℝ)) := by ring
            rwa [hmul]
          have hstart_τ : smallTubeStart (m N) ≤ τ := by
            have h1 : smallTubeStart (m N) ≤ 1 / Real.log (N : ℝ) := hstart
            have h2 : 1 / Real.log (N : ℝ) ≤ K0 / (2 * c * Real.log (N : ℝ)) := h1log_le
            have h3 : K0 / (2 * c * Real.log (N : ℝ)) ≤ t / 2 := hhalf
            have h4 : t / 2 ≤ τ := le_of_lt hτ_gt
            exact le_trans h1 (le_trans h2 (le_trans h3 h4))
          have hτ_Gd : τ ≤ Gd.tStar := le_trans hτ_le_t (le_trans htT_le htStar_le_Gd)
          have hlow := Fam.hlow hgm0 TubeOperatorChoice.covariance τ hstart_τ hτ_Gd
          have hEq1 : tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam
                TubeOperatorChoice.covariance τ)
              (fun a => centredTestClass (vlasovMeasure f 0)
                (Fam.φ a) (Fam.hφ a)) =
              gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ Fam.φ Fam.hφ) :=
            (gaussPLMatrixEnergy_tubeCovMatrix (T := T) (f := f) D τ
              Fam.φ Fam.hφ).symm
          rw [hEq1] at hlow
          simpa [F, Fam, m, mN, gaussianHeadlineTestFamily, gaussianHeadlineFamily]
            using hlow
        have hS1 : 1 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ F.φ F.hφ) := by
          have htube := hSm_tube
          have hlogm_ge' : Real.log (N : ℝ) / 1000 ≤ Real.log (mN : ℝ) := hlogm_ge
          have hhalf_le : t / 2 ≤ τ := le_of_lt hτ_gt
          have hc0_pos : 0 < Gd.c := Gd.hc
          have hmid : Gd.c * (t / 2) * (Real.log (N : ℝ) / 1000) ≤
              Gd.c * τ * Real.log (mN : ℝ) := by
            have hlog_ratio : 0 ≤ Real.log (N : ℝ) / 1000 := by positivity
            have h1 : Gd.c * (t / 2) ≤ Gd.c * τ :=
              mul_le_mul_of_nonneg_left hhalf_le hc0_pos.le
            have h2 : (Real.log (N : ℝ) / 1000) ≤ Real.log (mN : ℝ) := hlogm_ge'
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          have hK0c0 : 1 ≤ Gd.c * (K0 / c) / 2000 := by
            have hc0_pos : 0 < Gd.c := Gd.hc
            have hclear : 2000 * c ≤ K0 * Gd.c := by
              have h := hK0_c0
              rw [div_le_iff₀ hc0_pos] at h
              exact h
            have heq : Gd.c * (K0 / c) / 2000 = Gd.c * K0 / (2000 * c) := by
              field_simp [hc_pos.ne']
            rw [heq]
            exact (one_le_div₀ (by positivity : (0 : ℝ) < 2000 * c)).mpr
              (by linarith [hclear])
          have htlog : K0 / c ≤ t * Real.log (N : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right ht_lower hlogN_pos.le
            have heq : K0 / (c * Real.log (N : ℝ)) * Real.log (N : ℝ) = K0 / c := by
              field_simp [hc_pos.ne', hlogN_pos.ne']
            rwa [heq] at h1
          have hmid_ge : Gd.c * (K0 / c) / 2000 ≤
              Gd.c * (t / 2) * (Real.log (N : ℝ) / 1000) := by
            calc Gd.c * (K0 / c) / 2000
                = (Gd.c / 2000) * (K0 / c) := by ring
              _ ≤ (Gd.c / 2000) * (t * Real.log (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left htlog (by positivity)
              _ = Gd.c * (t / 2) * (Real.log (N : ℝ) / 1000) := by ring
          linarith [hK0c0, hmid_ge, hmid, htube]
        let Bmat := gaussPLTubeCovMatrix D τ F.φ F.hφ
        let Sval := gaussPLMatrixEnergy Bmat
        have hSval_ge : Gd.c * τ * Real.log (mN : ℝ) ≤ Sval := hSm_tube
        have hS1_val : 1 ≤ Sval := hS1
        -- `cq * Sval` lower bound
        have hSval_ge_cq : 2 * c * t * Real.log (N : ℝ) ≤ cq * Sval := by
          have hstep1 : cq * (Gd.c * τ * Real.log (mN : ℝ)) ≤ cq * Sval :=
            mul_le_mul_of_nonneg_left hSval_ge hcq_pos.le
          have hstep2 : cq * (Gd.c * (t / 2) * (Real.log (N : ℝ) / 1000)) ≤
              cq * (Gd.c * τ * Real.log (mN : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hcq_pos.le
            have h1 : Gd.c * (t / 2) ≤ Gd.c * τ :=
              mul_le_mul_of_nonneg_left hτhalf (le_of_lt Gd.hc)
            exact mul_le_mul h1 hlogm_ge (by positivity) (by positivity)
          have hcoef : 2 * c ≤ cq * Gd.c / 2000 := by
            linarith only [hc_le_cq]
          have hstep3 : 2 * c * t * Real.log (N : ℝ) ≤
              cq * (Gd.c * (t / 2) * (Real.log (N : ℝ) / 1000)) := by
            have hmul := mul_le_mul_of_nonneg_right hcoef
              (by positivity : 0 ≤ t * Real.log (N : ℝ))
            calc 2 * c * t * Real.log (N : ℝ)
                = (2 * c) * (t * Real.log (N : ℝ)) := by ring
              _ ≤ (cq * Gd.c / 2000) * (t * Real.log (N : ℝ)) := hmul
              _ = cq * (Gd.c * (t / 2) * (Real.log (N : ℝ) / 1000)) := by ring
          exact le_trans hstep3 (le_trans hstep2 hstep1)
        -- quantitative decay constants
        let ρ : ℝ := (N : ℝ) ^ (-(1 / 25 : ℝ))
        let Ybound : ℝ := (N : ℝ) ^ (1 / 40 : ℝ)
        have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hNpos _
        have hYbound_pos : 0 < Ybound := Real.rpow_pos_of_pos hNpos _
        have hρ_nn : 0 ≤ ρ := le_of_lt hρ_pos
        have hYbound_nn : 0 ≤ Ybound := le_of_lt hYbound_pos
        let Rint : ℝ := Cpath * t * ((mN : ℕ) : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
        have hRint' : (∫ Z0 : Config N,
            (if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
              then ∑ b : Fin Fam.l,
                |gaussPLVectorX D.Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0) ∂(initialProductLaw (f 0) N)) ≤ Rint := by
          simpa [Rint, mN, m] using hRint
        let Yint : ℝ := CY * ((mN : ℕ) : ℝ) ^ 18
        have hYint_int : Integrable (fun Z0 : Config N =>
            ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ^ 2) μ0 := by
          simpa [μ0] using hYraw.1
        have hYint_le : (∫ Z0 : Config N,
            ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ^ 2 ∂μ0) ≤ Yint := by
          have h := hYraw.2
          simpa [μ0, Yint, CY, CbAdj, C3, C6, mN, m] using h
        -- probability of the bad comparison set
        have hbad_prob := mixture_goodPath_bad_prob_le (T := T) (f := f)
          hbase D hback hW hN2 (hS N) ht0 htT hτ0' hτ_le_t (γ := γ)
          (l := Fam.l) (m := m) (C3 := C3) (C6 := C6)
          F hFam_hCb3 hθabs (ρ := ρ) (Ybound := Ybound) (Rint := Rint) (Yint := Yint)
          hρ_pos hYbound_pos hRint' ⟨hYint_int, hYint_le⟩
        -- closeness of the two quadratic forms on the good comparison set
        have haeY := mixtureBackwardFamily_empiricalField_ae_eq
          (T := T) (f := f) hbase D hback F (Gd.Cj 1) hFam_hCb1 hτmem
        have hclose_small : MB * ρ * (2 * Ybound + ρ) < Sval / 3 := by
          have h1 : MB * ρ * (2 * Ybound + ρ) < 1 / 3 := by
            simpa [ρ, Ybound] using hclose
          have h2 : (1 : ℝ) / 3 ≤ Sval / 3 := by linarith [hS1_val]
          exact lt_of_lt_of_le h1 h2
        have hBnorm : ‖Bmat‖ ≤ MB := by
          have h := norm_tubeCovMatrix_le_of_time_le (T := T) (f := f) D hbase.hT
            hMT0 hMU0 hMT hMU hτ0' (le_trans hτ_le_t htT_le) htStar_le_T
            F.φ F.hφ Fam.horth
          simpa [Bmat, MB, mN, F, Fam] using h
        have hclose_quad := mixture_quadraticForm_close_on_goodPath
          (T := T) (f := f) hbase D hback hW hN2 (hS N) ht0 htT hτ0' hτ_le_t (γ := γ)
          (l := Fam.l) (m := m) (C3 := C3) (C6 := C6) F haeY
          (ρ := ρ) (Ybound := Ybound) (Sval := Sval) (MB := MB)
          hρ_nn hYbound_nn hS1_val hMB_nonneg hBnorm hclose_small
        let Mτ : ℝ := 2 * Real.exp (c * t * Real.log (N : ℝ))
        have hMτ_pos : 0 < Mτ := by dsimp [Mτ]; positivity
        have hMτ_ge1 : 1 ≤ Mτ := by
          dsimp [Mτ]
          have h1 : (1 : ℝ) ≤ Real.exp (c * t * Real.log (N : ℝ)) :=
            Real.one_le_exp (by positivity)
          nlinarith only [h1]
        let Hset : Set (Config N) :=
          {Z0 : Config N | pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
        let Gset : Set (Config N) :=
          {Z0 : Config N |
            pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ) ∧
              (∑ b : Fin Fam.l,
                |gaussPLVectorX D.Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|) ≤ ρ ∧
              ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ≤ Ybound}
        let Aset : Set (Config N) :=
          {Z : Config N | Sval / 3 < gaussPLQuadraticForm Bmat (gaussPLVectorX D.Φ τ F.φ Z)}
        let Bset : Set (Config N) :=
          {Z0 : Config N |
            gaussPLQuadraticForm Bmat (gaussPLVectorY D τ F.φ F.hφ Z0) < 2 * Sval / 3}
        let Cset : Set (Config N) :=
          {Z0 : Config N | S N τ Z0 ∈ Aset ∧
            pathReferenceRatio (S N) f W .mixture τ Z0 ≤ Mτ}
        let Eτ : Set (Config N) :=
          {Z0 : Config N |
            pathVN (S N) f W .mixture t Z0 < c * t * Real.log (N : ℝ) ∧
              (pathReferenceRatio (S N) f W .mixture τ Z0) ^ 2 ≤ Mτ ^ 2}
        have hAset_meas : MeasurableSet Aset := by
          refine measurableSet_lt measurable_const ?_
          exact measurable_gaussPLQuadraticForm Bmat
            (measurable_gaussPLVectorX_any (T := T) (f := f) D hτmem N F.φ F.hφ)
        have hQprob : IsProbabilityMeasure (referenceLaw f W N .mixture τ) :=
          isProbabilityMeasure_referenceLaw_mixture_of_pathLossProfile hbase hτmem hW N
        haveI hQprobI : IsProbabilityMeasure (referenceLaw f W N .mixture τ) := hQprob
        have htrace := initial_trace_densityRatio_le (N := N) (S := S N) (hS N)
          hbase
          (mixture_referenceOneParticle_measurable hbase hW hτmem)
          (mixture_referenceOneParticle_nonneg hbase hW hτmem)
          (mixture_referenceOneParticle_pos hbase hW hN2 hτmem)
          hAset_meas hMτ_pos.le
        have hlossτ := hloss W hW N hN2 τ hτ0 hτT Fam.l F.φ F.hφ F.horth
          hFam_hCb3 (by simpa [mN, m] using hFam_hl)
          (by simpa [Bmat, Sval] using hSval_ge)
          (by simpa [Bmat, Sval] using hS1_val)
          (le_trans hmN_le_rpow (le_max_right _ _))
        have hlossτ' : (referenceLaw f W N .mixture τ).real Aset + μ0.real Bset ≤
            Cq * Real.exp (-(cq * Sval)) + (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          simpa [Aset, Bset, Bmat, Sval, μ0, mN, m, F] using hlossτ
        have hEτ_sub_H : Eτ ⊆ Hset := by
          intro Z0 hZ0
          have hct_le : c * t ≤ γ := by
            have h1 : c * t ≤ c * tStar :=
              mul_le_mul_of_nonneg_left htT_le hc_pos.le
            have h2 : c * tStar ≤ γ := by simpa [γ] using hctStar
            exact le_trans h1 h2
          have h1 : c * t * Real.log (N : ℝ) ≤ γ * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hct_le hlogN_nn
          exact le_of_lt (lt_of_lt_of_le hZ0.1 h1)
        have hae_union : ∀ᵐ Z0 ∂μ0,
            Z0 ∈ Eτ → Z0 ∈ (Hset ∩ Gsetᶜ) ∪ (Cset ∪ Bset) := by
          filter_upwards [hclose_quad] with Z0 hcl hE
          by_cases hG : Z0 ∈ Gset
          · right
            have hEcl := hcl hG
            have hRnn : 0 ≤ pathReferenceRatio (S N) f W .mixture τ Z0 :=
              pathReferenceRatio_nonneg
                (fun i => le_of_lt (hbase.positive 0
                  (m3_mem_profile_zero hbase) (Z0 i)))
                (fun i => mixture_referenceOneParticle_nonneg hbase hW hτmem _)
            have hRY : pathReferenceRatio (S N) f W .mixture τ Z0 ≤ Mτ := by
              have hsq := hE.2
              have hMnn : 0 ≤ Mτ := le_of_lt hMτ_pos
              exact (abs_le_of_sq_le_sq' hsq hMnn).2
            by_cases hBY : gaussPLQuadraticForm Bmat
                (gaussPLVectorY D τ F.φ F.hφ Z0) < 2 * Sval / 3
            · exact Or.inr hBY
            · left
              have hBYge : 2 * Sval / 3 ≤
                  gaussPLQuadraticForm Bmat (gaussPLVectorY D τ F.φ F.hφ Z0) :=
                le_of_not_gt hBY
              have hAXgt : Sval / 3 <
                  gaussPLQuadraticForm Bmat
                    (gaussPLVectorX D.Φ τ F.φ (S N τ Z0)) := by
                have habs := abs_lt.mp hEcl
                linarith only [habs.1, hBYge]
              exact ⟨hAXgt, hRY⟩
          · left
            exact ⟨hEτ_sub_H hE, hG⟩
        have hEτ_measure : μ0.real Eτ ≤
            (Rint / ρ + Yint / Ybound ^ 2) +
              Mτ * ((referenceLaw f W N .mixture τ).real Aset) + μ0.real Bset := by
          have h1 : μ0.real Eτ ≤
              μ0.real ((Hset ∩ Gsetᶜ) ∪ (Cset ∪ Bset)) :=
            measureReal_mono_ae' hae_union
          have h2 : μ0.real ((Hset ∩ Gsetᶜ) ∪ (Cset ∪ Bset)) ≤
              μ0.real (Hset ∩ Gsetᶜ) + μ0.real (Cset ∪ Bset) :=
            measureReal_union_le _ _
          have h3 : μ0.real (Cset ∪ Bset) ≤ μ0.real Cset + μ0.real Bset :=
            measureReal_union_le _ _
          have h4 : μ0.real (Hset ∩ Gsetᶜ) ≤ Rint / ρ + Yint / Ybound ^ 2 := by
            simpa [μ0, Hset, Gset, F, Fam, m, mN, ρ, Ybound] using hbad_prob
          have h5 : μ0.real Cset ≤ Mτ * (referenceLaw f W N .mixture τ).real Aset := by
            simpa [μ0, Cset, Mτ] using htrace
          linarith only [h1, h2, h3, h4, h5]
        let Braw : ℝ :=
          Mτ * (Cq * Real.exp (-(cq * Sval)) + (N : ℝ) ^ (-(1 / 4 : ℝ))) +
            (Rint / ρ + Yint / Ybound ^ 2)
        have hEτ_Braw : μ0.real Eτ ≤ Braw := by
          have hQcorr : Mτ * (referenceLaw f W N .mixture τ).real Aset +
                μ0.real Bset ≤
              Mτ * ((referenceLaw f W N .mixture τ).real Aset + μ0.real Bset) := by
            have hQnn : 0 ≤ (referenceLaw f W N .mixture τ).real Aset :=
              measureReal_nonneg
            have hnB : 0 ≤ μ0.real Bset := measureReal_nonneg
            have hM1 := hMτ_ge1
            nlinarith only [hM1, hQnn, hnB]
          have hsum_loss : Mτ *
                ((referenceLaw f W N .mixture τ).real Aset + μ0.real Bset) ≤
              Mτ * (Cq * Real.exp (-(cq * Sval)) + (N : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hlossτ' hMτ_pos.le
          dsimp [Braw]
          linarith only [hEτ_measure, hQcorr, hsum_loss]
        -- decay estimates for `Braw`
        have hdecay_M1 : Mτ * (Cq * Real.exp (-(cq * Sval))) ≤
            2 * Cq * Real.exp (-(c * t * Real.log (N : ℝ))) := by
          have hexp_le : Real.exp (c * t * Real.log (N : ℝ) - cq * Sval) ≤
              Real.exp (-(c * t * Real.log (N : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith only [hSval_ge_cq])
          have hEqexp : Mτ * (Cq * Real.exp (-(cq * Sval))) =
              2 * Cq * Real.exp (c * t * Real.log (N : ℝ) - cq * Sval) := by
            dsimp [Mτ]
            have h1 : Real.exp (c * t * Real.log (N : ℝ)) *
                Real.exp (-(cq * Sval)) =
                Real.exp (c * t * Real.log (N : ℝ) - cq * Sval) := by
              rw [← Real.exp_add, sub_eq_add_neg]
            calc 2 * Real.exp (c * t * Real.log (N : ℝ)) *
                  (Cq * Real.exp (-(cq * Sval)))
                = 2 * Cq * (Real.exp (c * t * Real.log (N : ℝ)) *
                    Real.exp (-(cq * Sval))) := by ring
              _ = 2 * Cq * Real.exp (c * t * Real.log (N : ℝ) - cq * Sval) := by
                    rw [h1]
          calc Mτ * (Cq * Real.exp (-(cq * Sval)))
              = 2 * Cq * Real.exp (c * t * Real.log (N : ℝ) - cq * Sval) := hEqexp
            _ ≤ 2 * Cq * Real.exp (-(c * t * Real.log (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
        have hdecay_M2 : Mτ * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            2 * Real.exp (-(c * t * Real.log (N : ℝ))) := by
          have hNpow_eq : (N : ℝ) ^ (-(1 / 4 : ℝ)) =
              Real.exp (Real.log (N : ℝ) * (-(1 / 4 : ℝ))) :=
            Real.rpow_def_of_pos hNpos _
          have h2ct : 2 * c * t ≤ 1 / 4 := by
            have h1 : c * t ≤ c * tStar :=
              mul_le_mul_of_nonneg_left htT_le hc_pos.le
            have h2 : c * tStar ≤ 1 / 1000 := hctStar
            nlinarith only [h1, h2]
          have hexp_le : c * t * Real.log (N : ℝ) +
                Real.log (N : ℝ) * (-(1 / 4 : ℝ)) ≤ -(c * t * Real.log (N : ℝ)) := by
            have hml := mul_le_mul_of_nonneg_right h2ct hlogN_nn
            have hml' : 2 * (c * t * Real.log (N : ℝ)) ≤
                (1 / 4) * Real.log (N : ℝ) := by
              simpa [mul_assoc] using hml
            linarith only [hml']
          dsimp [Mτ]
          rw [hNpow_eq]
          have hcomb : Real.exp (c * t * Real.log (N : ℝ)) *
                Real.exp (Real.log (N : ℝ) * (-(1 / 4 : ℝ))) =
              Real.exp (c * t * Real.log (N : ℝ) +
                Real.log (N : ℝ) * (-(1 / 4 : ℝ))) := by
            rw [← Real.exp_add]
          calc 2 * Real.exp (c * t * Real.log (N : ℝ)) *
                Real.exp (Real.log (N : ℝ) * (-(1 / 4 : ℝ)))
              = 2 * Real.exp (c * t * Real.log (N : ℝ) +
                  Real.log (N : ℝ) * (-(1 / 4 : ℝ))) := by
                rw [mul_assoc, hcomb]
            _ ≤ 2 * Real.exp (-(c * t * Real.log (N : ℝ))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        have hdecay_R : Rint / ρ ≤ Cpath * Real.exp (-(c * t * Real.log (N : ℝ))) := by
          have ht_le_one' : t ≤ 1 := le_trans htT_le htStar_le_one
          have hm10 : ((mN : ℕ) : ℝ) ^ 10 ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
            have hraw := pow_le_pow_left₀ (Nat.cast_nonneg mN) hmN_le_rpow 10
            have hpow_eq : ((N : ℝ) ^ (1 / 500 : ℝ)) ^ (10 : ℕ) =
                (N : ℝ) ^ (1 / 50 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 500 : ℝ)) 10,
                ← Real.rpow_mul hNpos.le]
              congr 1; norm_num
            calc ((mN : ℕ) : ℝ) ^ 10 ≤ ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 10 := hraw
              _ = (N : ℝ) ^ (1 / 50 : ℝ) := hpow_eq
          have hlog23 : (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤
              (N : ℝ) ^ (1 / 1500 : ℝ) := by
            have hraw := Real.rpow_le_rpow hlogN_nn hlogrpow
              (by norm_num : (0 : ℝ) ≤ 2 / 3)
            have hpow_eq : ((N : ℝ) ^ (1 / 1000 : ℝ)) ^ (2 / 3 : ℝ) =
                (N : ℝ) ^ (1 / 1500 : ℝ) := by
              rw [← Real.rpow_mul hNpos.le]
              congr 1; norm_num
            calc (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤
                  ((N : ℝ) ^ (1 / 1000 : ℝ)) ^ (2 / 3 : ℝ) := hraw
              _ = (N : ℝ) ^ (1 / 1500 : ℝ) := hpow_eq
          have hγeq : 2 * γ / 3 = 1 / 1500 := by dsimp [γ]; norm_num
          have hcombine : (N : ℝ) ^ (1 / 50 : ℝ) *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (N : ℝ) ^ (1 / 1500 : ℝ) = (N : ℝ) ^ (-(109 / 750 : ℝ)) := by
            rw [hγeq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 1; norm_num
          have hRint_bound : Rint ≤ Cpath * (N : ℝ) ^ (-(109 / 750 : ℝ)) := by
            let P : ℝ := ((mN : ℕ) : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
            let Pb : ℝ := (N : ℝ) ^ (1 / 50 : ℝ) *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (N : ℝ) ^ (1 / 1500 : ℝ)
            have hP_nonneg : 0 ≤ P := by dsimp [P]; positivity
            have hPb_nonneg : 0 ≤ Pb := by dsimp [Pb]; positivity
            have hprod_le : P ≤ Pb := by
              have h1 := mul_le_mul hm10
                (le_refl ((N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3)))
                (Real.rpow_nonneg hNpos.le _)
                (Real.rpow_nonneg hNpos.le _)
              have h2 := mul_le_mul h1 hlog23
                (Real.rpow_nonneg hlogN_pos.le _)
                (by positivity)
              simpa [P, Pb, mul_assoc] using h2
            have hCt : Cpath * t ≤ Cpath * 1 :=
              mul_le_mul_of_nonneg_left ht_le_one' hCpath0
            calc Rint = (Cpath * t) * P := by dsimp [Rint, P]; ring
              _ ≤ (Cpath * 1) * Pb := mul_le_mul hCt hprod_le hP_nonneg (by positivity)
              _ = Cpath * Pb := by ring
              _ = Cpath * (N : ℝ) ^ (-(109 / 750 : ℝ)) := by
                  dsimp [Pb]; rw [hcombine]
          have hρinv : ρ⁻¹ = (N : ℝ) ^ (1 / 25 : ℝ) := by
            dsimp [ρ]; rw [Real.rpow_neg hNpos.le, inv_inv]
          have hpow_add : (N : ℝ) ^ (-(109 / 750 : ℝ)) * (N : ℝ) ^ (1 / 25 : ℝ) =
              (N : ℝ) ^ (-(79 / 750 : ℝ)) := by
            rw [← Real.rpow_add hNpos]; congr 1; norm_num
          have hRpow_le_exp : (N : ℝ) ^ (-(79 / 750 : ℝ)) ≤
              Real.exp (-(c * t * Real.log (N : ℝ))) := by
            have hct_le : c * t ≤ 79 / 750 := by
              have h1 : c * t ≤ c * tStar := mul_le_mul_of_nonneg_left htT_le hc_pos.le
              have h2 : c * tStar ≤ 1 / 1000 := hctStar
              linarith only [h1, h2]
            rw [Real.rpow_def_of_pos hNpos]
            apply Real.exp_le_exp.mpr
            have hml := mul_le_mul_of_nonneg_right hct_le hlogN_nn
            nlinarith only [hml]
          calc Rint / ρ = Rint * ρ⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ (Cpath * (N : ℝ) ^ (-(109 / 750 : ℝ))) * (N : ℝ) ^ (1 / 25 : ℝ) := by
                rw [hρinv]
                exact mul_le_mul_of_nonneg_right hRint_bound
                  (Real.rpow_nonneg hNpos.le _)
            _ = Cpath * ((N : ℝ) ^ (-(109 / 750 : ℝ)) * (N : ℝ) ^ (1 / 25 : ℝ)) := by ring
            _ = Cpath * (N : ℝ) ^ (-(79 / 750 : ℝ)) := by rw [hpow_add]
            _ ≤ Cpath * Real.exp (-(c * t * Real.log (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hRpow_le_exp hCpath0
        have hdecay_Y : Yint / Ybound ^ 2 ≤ CY * Real.exp (-(c * t * Real.log (N : ℝ))) := by
          have hYb_sq : Ybound ^ 2 = (N : ℝ) ^ (1 / 20 : ℝ) := by
            dsimp [Ybound]
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 40 : ℝ)) 2,
              ← Real.rpow_mul hNpos.le]
            congr 1; norm_num
          have hYbinv : ((N : ℝ) ^ (1 / 20 : ℝ))⁻¹ = (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
            rw [Real.rpow_neg hNpos.le]
          have hm18 : ((mN : ℕ) : ℝ) ^ 18 ≤ (N : ℝ) ^ (9 / 250 : ℝ) := by
            have hraw := pow_le_pow_left₀ (Nat.cast_nonneg mN) hmN_le_rpow 18
            have hpow_eq : ((N : ℝ) ^ (1 / 500 : ℝ)) ^ (18 : ℕ) =
                (N : ℝ) ^ (9 / 250 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 500 : ℝ)) 18,
                ← Real.rpow_mul hNpos.le]
              congr 1; norm_num
            calc ((mN : ℕ) : ℝ) ^ 18 ≤ ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 18 := hraw
              _ = (N : ℝ) ^ (9 / 250 : ℝ) := hpow_eq
          have hYpow : Yint / Ybound ^ 2 ≤ CY * (N : ℝ) ^ (-(7 / 500 : ℝ)) := by
            rw [hYb_sq, div_eq_mul_inv, hYbinv]
            have hexp_eq : (N : ℝ) ^ (9 / 250 : ℝ) * (N : ℝ) ^ (-(1 / 20 : ℝ)) =
                (N : ℝ) ^ (-(7 / 500 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 1; norm_num
            dsimp [Yint]
            calc CY * ((mN : ℕ) : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 20 : ℝ))
                ≤ CY * (N : ℝ) ^ (9 / 250 : ℝ) * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
                    gcongr
              _ = CY * ((N : ℝ) ^ (9 / 250 : ℝ) * (N : ℝ) ^ (-(1 / 20 : ℝ))) := by ring
              _ = CY * (N : ℝ) ^ (-(7 / 500 : ℝ)) := by rw [hexp_eq]
          have hYpow_le_exp : (N : ℝ) ^ (-(7 / 500 : ℝ)) ≤
              Real.exp (-(c * t * Real.log (N : ℝ))) := by
            have hct_le : c * t ≤ 7 / 500 := by
              have h1 : c * t ≤ c * tStar := mul_le_mul_of_nonneg_left htT_le hc_pos.le
              have h2 : c * tStar ≤ 1 / 1000 := hctStar
              linarith only [h1, h2]
            rw [Real.rpow_def_of_pos hNpos]
            apply Real.exp_le_exp.mpr
            have hml := mul_le_mul_of_nonneg_right hct_le hlogN_nn
            nlinarith only [hml]
          exact le_trans hYpow (mul_le_mul_of_nonneg_left hYpow_le_exp hCY_nonneg)
        have hBraw_le : Braw ≤
            (2 * Cq + 2 + Cpath + CY) * Real.exp (-(c * t * Real.log (N : ℝ))) := by
          dsimp [Braw]
          calc Mτ * (Cq * Real.exp (-(cq * Sval)) + (N : ℝ) ^ (-(1 / 4 : ℝ))) +
                (Rint / ρ + Yint / Ybound ^ 2)
              = Mτ * (Cq * Real.exp (-(cq * Sval))) +
                  Mτ * (N : ℝ) ^ (-(1 / 4 : ℝ)) + Rint / ρ + Yint / Ybound ^ 2 := by ring
            _ ≤ 2 * Cq * Real.exp (-(c * t * Real.log (N : ℝ))) +
                  2 * Real.exp (-(c * t * Real.log (N : ℝ))) +
                  Cpath * Real.exp (-(c * t * Real.log (N : ℝ))) +
                  CY * Real.exp (-(c * t * Real.log (N : ℝ))) := by
                linarith only [hdecay_M1, hdecay_M2, hdecay_R, hdecay_Y]
            _ = (2 * Cq + 2 + Cpath + CY) *
                  Real.exp (-(c * t * Real.log (N : ℝ))) := by ring
        calc μ0.real Eτ ≤ Braw := hEτ_Braw
          _ ≤ (2 * Cq + 2 + Cpath + CY) *
                Real.exp (-(c * t * Real.log (N : ℝ))) := hBraw_le
      let Iocc : Set ℝ := Set.Ioc (t / 2) t
      have havg := mixture_pathVN_time_average_good_measure_average
        (T := T) (f := f) hbase hW hN2 (hS N) ht0 htT hc_pos
      let fInt : ℝ → ℝ := fun s : ℝ => μ0.real {Z0 : Config N |
        pathVN (S N) f W .mixture t Z0 < c * t * Real.log (N : ℝ) ∧
          (pathReferenceRatio (S N) f W .mixture s Z0) ^ 2 ≤
            (2 * Real.exp (c * t * Real.log (N : ℝ))) ^ 2}
      have hf_int : Integrable fInt (volume.restrict Iocc) := by
        simpa [fInt, μ0, Iocc] using havg.1
      let B0 : ℝ := (2 * Cq + 2 + Cpath + CY) *
        Real.exp (-(c * t * Real.log (N : ℝ)))
      have hInt_le : ∫ s in Iocc, fInt s ≤ (t / 2) * B0 := by
        have hvol_fin : IsFiniteMeasure (volume.restrict Iocc) := by
          constructor
          have hvol : volume Iocc = ENNReal.ofReal (t / 2) := by
            dsimp [Iocc]; rw [Real.volume_Ioc]; congr 1; ring
          show (volume.restrict Iocc) Set.univ < ⊤
          rw [Measure.restrict_apply_univ, hvol]
          exact ENNReal.ofReal_lt_top
        haveI : IsFiniteMeasure (volume.restrict Iocc) := hvol_fin
        have hB_int : Integrable (fun _ : ℝ => B0) (volume.restrict Iocc) :=
          integrable_const B0
        have hle_ae : fInt ≤ᵐ[volume.restrict Iocc] fun _ => B0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have h := hτ_bound s hs
          simpa [fInt, B0, μ0] using h
        have hmono := integral_mono_ae hf_int hB_int hle_ae
        have hvol_real : (volume : Measure ℝ).real Iocc = t / 2 := by
          dsimp [Iocc]
          rw [Measure.real_def, Real.volume_Ioc]
          rw [show t - t / 2 = t / 2 by ring,
            ENNReal.toReal_ofReal (by linarith [ht0] : (0 : ℝ) ≤ t / 2)]
        have hconst_val : ∫ s, B0 ∂(volume.restrict Iocc) = (t / 2) * B0 := by
          rw [integral_const, smul_eq_mul]
          have hreal : (volume.restrict Iocc).real Set.univ =
              (volume : Measure ℝ).real Iocc := by
            rw [Measure.real_def, Measure.real_def, Measure.restrict_apply_univ]
          rw [hreal, hvol_real]
        calc ∫ s in Iocc, fInt s = ∫ s, fInt s ∂(volume.restrict Iocc) := rfl
          _ ≤ ∫ s, B0 ∂(volume.restrict Iocc) := hmono
          _ = (t / 2) * B0 := hconst_val
      have hcomb : (t / 4) * μ0.real E ≤ (t / 2) * B0 := by
        have h' : (t / 4) * μ0.real E ≤ ∫ s in Iocc, fInt s := by
          simpa [μ0, E, Iocc, fInt] using havg.2
        exact le_trans h' hInt_le
      have hfinal_div : μ0.real E ≤ 2 * B0 := by
        have htmp := mul_le_mul_of_nonneg_left hcomb
          (by positivity : (0 : ℝ) ≤ 4 / t)
        have hleft : (4 / t) * ((t / 4) * μ0.real E) = μ0.real E := by
          field_simp [ht0.ne']
        have hright : (4 / t) * ((t / 2) * B0) = 2 * B0 := by
          field_simp [ht0.ne']
          ring
        rwa [hleft, hright] at htmp
      have hCge : 2 * (2 * Cq + 2 + Cpath + CY) ≤ C := by
        have h1 : 2 * (2 * Cq + 2 + Cpath + CY) ≤ Cmain := by
          dsimp [Cmain]; linarith
        have h2 : Cmain ≤ C := by
          dsimp [C]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact le_trans h1 h2
      have hExp_nn : 0 ≤ Real.exp (-(c * t * Real.log (N : ℝ))) :=
        le_of_lt (Real.exp_pos _)
      calc μ0.real E ≤ 2 * B0 := hfinal_div
        _ = (2 * (2 * Cq + 2 + Cpath + CY)) *
              Real.exp (-(c * t * Real.log (N : ℝ))) := by
            dsimp [B0]; ring
        _ ≤ C * Real.exp (-(c * t * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hCge hExp_nn

end

end RieszChaos
