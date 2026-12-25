module

public import RieszChaos.ProofsB.ECM1GradDeriv
public import RieszChaos.ProofsB.ECM1PValueBound
public import RieszChaos.ProofsB.ECM1GradAux
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.HSVolterra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma m2_intervalIntegrable_of_measurable_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ℝ → E} (hmeas : Measurable F) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, ‖F u‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable F volume a b := by
  haveI hfin1 : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  haveI hfin2 : IsFiniteMeasure (volume.restrict (Set.Ioc b a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrable_const C)
      (hmeas.aestronglyMeasurable (μ := volume.restrict (Set.Ioc a b)))
      (ae_of_all _ fun u => hC u)
  · refine Integrable.mono' (integrable_const C)
      (hmeas.aestronglyMeasurable (μ := volume.restrict (Set.Ioc b a)))
      (ae_of_all _ fun u => hC u)

set_option maxHeartbeats 790000 in
/-- **Full-range `C / d_N^3` bound for the phase derivative** of the
canonical exact-Coulomb `Pkernel` (the frozen field
`Pkernel_phase_deriv_bounded`). -/
theorem m2_canonP_fderiv_all {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖fderiv ℝ (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) (z, z')‖ ≤
          C / (softCutoffScale σ N) ^ 3 := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  haveI hopen : (vlasovMeasure f 0).IsOpenPosMeasure := by
    refine be_openPos_of_pos ?_ ?_
    · exact ((hf.regularity.slice_contDiff 0 ⟨le_rfl, hT0.le⟩).continuous).measurable
    · exact hf.positive
  obtain ⟨Cval, hCval0, hCval⟩ := m2_canonP_bound_all hb hΦ
  obtain ⟨CR, hCR0, hRC⟩ := m4_Kx_rowcol hf hΦf hT0 hχ
  obtain ⟨CL, hCL0, hCL⟩ := m2_kpDsecL_lintegral_bound hf hΦ hT0 hχ
  obtain ⟨Df, hDf0, hDf⟩ := m4_family_fderiv_bound_exp hf hΦf hT0 hχ
  obtain ⟨CTR, hCTR0, TRu, hTRrep, hTRcont, hTRnorm⟩ :=
    ecm1_regTR_uniform hf hΦf hT0 hχ
  have hTd_uni : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0,
      ‖m6Td hb hΦ N t‖ ≤ CTR := by
    intro N hN t ht
    have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
    have h1 : m6Td hb hΦ N t = TRu (softCutoffScale σ N) t :=
      m4_represents_unique (m6Td_rep hb hΦ hN t ht) (hTRrep _ hR t ht)
    rw [h1]
    exact hTRnorm _ hR t ht
  have hM : ∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, ‖m6TX hb hΦ N r‖ ≤ CTR := by
    intro N hN r
    exact hTd_uni N hN _ ⟨(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2⟩
  refine ⟨(2 * Df * T0 + 2 * CL * Cval * T0) * Real.exp (2 * CR * T0),
    by positivity, fun N hN s hs t ht z z' => ?_⟩
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hR1 : softCutoffScale σ N ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hb.hσ0 h)
  let R : ℝ := softCutoffScale σ N
  have hRdef : R = softCutoffScale σ N := rfl
  let Tx : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    m6TX hb hΦ N
  let Kx : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z'
  have hK : WKernel (vlasovMeasure f 0) Kx := m6W hf hΦf hT0 hχ hR
  obtain ⟨CK, hCK0, hCKb⟩ := hK.bd
  have hTc : Continuous Tx := m6TX_cont hb hΦ hN
  have hMb : ∀ r, ‖Tx r‖ ≤ CTR := hM N hN
  have hKrep : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r) := m6TX_rep hb hΦ hN
  have hmem : ∀ r : ℝ, kpProj 0 T0 r ∈ softTimeInterval T0 := fun r =>
    ⟨(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2⟩
  let Pk : ℝ → Phase → Phase → ℝ := fun r z z' =>
    kp10P hK Tx (kpProj 0 T0 r) t z z'
  have hPk_cont_raw : Continuous fun q : ℝ × (Phase × Phase) =>
      kp10P hK Tx (kpProj 0 T0 q.1) t q.2.1 q.2.2 :=
    m2_kp10P_clamped_joint_cont hK hTc hMb 0 T0 t
  have hPk_cont : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2 := by
    simpa only [Pk] using hPk_cont_raw
  have hcanon : ∀ s0 t0 z0 z0',
      m6CanonP hb hΦ N s0 t0 z0 z0' = kp10P hK Tx s0 t0 z0 z0' := by
    intro s0 t0 z0 z0'
    simp only [m6CanonP]
    rw [dite_eq_right (by omega : N ≠ 0)]
  have hGmax0 : 0 ≤ Cval / R := by positivity
  have hPb' : ∀ r z z', |kp10P hK Tx (kpProj 0 T0 r) t z z'| ≤ Cval / R := by
    intro r z0 z0'
    have hr := hmem r
    have hb := hCval N hN (kpProj 0 T0 r) hr t ht z0 z0'
    rw [hcanon (kpProj 0 T0 r) t z0 z0'] at hb
    simpa only [R] using hb
  have hPb : ∀ r z z', |Pk r z z'| ≤ Cval / R := by
    intro r z0 z0'
    simpa only [Pk] using hPb' r z0 z0'
  have hPk_diff : ∀ u : ℝ, ContDiff ℝ 1 (fun q : Phase × Phase => Pk u q.1 q.2) := by
    intro u
    simp only [Pk]
    exact kp11_kp10P_contDiff hK hTc hMb (kpProj 0 T0 u) t
  have hPk_diff_raw : ∀ u : ℝ,
      ContDiff ℝ 1 (fun q : Phase × Phase =>
        kp10P hK Tx (kpProj 0 T0 u) t q.1 q.2) := by
    intro u
    exact kp11_kp10P_contDiff hK hTc hMb (kpProj 0 T0 u) t
  have hPk_fderiv_cont : ∀ u : ℝ, Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Pk u q.1 q.2) p := fun u =>
    (hPk_diff u).continuous_fderiv one_ne_zero
  obtain ⟨Cbig, hCbig0, hCbig⟩ := kp11_kp10P_fderiv_bdd hK hTc hMb (R := T0) hT0.le
  have hPk_fderiv_bound : ∀ u (x : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Pk u q.1 q.2) x‖ ≤ Cbig := by
    intro u x
    have huI : kpProj 0 T0 u ∈ Set.Icc (-T0) T0 := by
      constructor <;> linarith [(kpProj_mem hT0.le u).1, (kpProj_mem hT0.le u).2, neg_abs_le T0,
        abs_nonneg T0, hT0.le]
    have htI : t ∈ Set.Icc (-T0) T0 := by
      constructor <;> linarith [ht.1, ht.2, neg_abs_le T0, abs_nonneg T0, hT0.le]
    have h := hCbig (kpProj 0 T0 u) huI t htI x
    simpa only [Pk] using h
  have hKx_diff : ∀ u : ℝ, ContDiff ℝ 1 (fun q : Phase × Phase => Kx u q.1 q.2) :=
    fun u => hK.diff u
  have hKx_fderiv_cont : ∀ u : ℝ, Continuous fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Kx u q.1 q.2) p := fun u =>
    (hK.diff u).continuous_fderiv one_ne_zero
  have hKx_fderiv_bound : ∀ u (x : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Kx u q.1 q.2) x‖ ≤ Df / R ^ 3 := by
    intro u x
    exact hDf R hR hR1 (kpProj 0 T0 u) (hmem u) x
  have hKL1 : ∀ u z, ∫ w : Phase, |Kx u w z| ∂(vlasovMeasure f 0) ≤ CR := by
    intro u z
    have hcont : Continuous fun w : Phase => Kx u w z :=
      hK.cont.comp (f := fun w : Phase => (u, (w, z)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact m4_abs_integral_le_of_lintegral hcont hCR0 ((hRC R hR (kpProj 0 T0 u) (hmem u)).2 z)
  have hKL1_deriv : ∀ u z,
      ∫ w : Phase, ‖m2_secL (Kx u) w z‖ ∂(vlasovMeasure f 0) ≤ CL / R := by
    intro u z
    have hDc : Continuous fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => Kx u q.1 q.2) p :=
      (hK.diff u).continuous_fderiv one_ne_zero
    have hcomp : Continuous fun w : Phase =>
        fderiv ℝ (fun q : Phase × Phase => Kx u q.1 q.2) (w, z) :=
      hDc.comp (f := fun w : Phase => (w, z)) (continuous_id.prodMk continuous_const)
    have hclm : Continuous fun w : Phase =>
        (fderiv ℝ (fun q : Phase × Phase => Kx u q.1 q.2) (w, z)).comp
          (ContinuousLinearMap.inr ℝ Phase Phase) :=
      hcomp.clm_comp continuous_const
    have hcont : Continuous fun w : Phase =>
        ‖kpDsecL (Kx := Kx) u z w‖ := hclm.norm
    have hlint := hCL R hR hR1 u z
    have hlint' : ∫⁻ w : Phase, ‖(fun w => ‖kpDsecL (Kx := Kx) u z w‖) w‖ₑ
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal (CL / R) := by
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] using hlint
    have hint := m4_abs_integral_le_of_lintegral
      (g := fun w : Phase => ‖kpDsecL (Kx := Kx) u z w‖)
      hcont (by positivity : (0:ℝ) ≤ CL / R) hlint'
    have heq : ∀ w : Phase, |‖kpDsecL (Kx := Kx) u z w‖| = ‖m2_secL (Kx u) w z‖ := by
      intro w
      rw [abs_of_nonneg (norm_nonneg _)]
      rfl
    calc ∫ w : Phase, ‖m2_secL (Kx u) w z‖ ∂(vlasovMeasure f 0)
        = ∫ w : Phase, |‖kpDsecL (Kx := Kx) u z w‖| ∂(vlasovMeasure f 0) := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          exact (heq w).symm
      _ ≤ CL / R := hint
  have hvolterra : ∀ s0 ∈ softTimeInterval T0, ∀ z0 z0' : Phase,
      kp10P hK Tx s0 t z0 z0' =
        -∫ u in s0..t, bi_Gk (vlasovMeasure f 0) Kx Pk u z0 z0' := by
    intro s0 hs0 z0 z0'
    have h := m2_kp10P_volterra_abstract (μ := vlasovMeasure f 0) hT0.le (t := t)
      (M := CTR) (CK := CK) (B0 := Cval / R) hK hTc hMb hKrep hCKb
      hPk_cont_raw hPb' ht s0 hs0 z0 z0'
    simpa only [Pk] using h
  -- measurability and integrability of the derivative integrand
  let fV : ℝ → (Phase × Phase) → ℝ := fun u y =>
    bi_Gk (vlasovMeasure f 0) Kx Pk u y.1 y.2
  have hfVcont : Continuous fun p : ℝ × (Phase × Phase) => fV p.1 p.2 := by
    simpa only [fV] using bi_Gk_cont (μ := vlasovMeasure f 0) hK.cont hCKb hPk_cont hPb
  have hDbi_fderiv : ∀ (u : ℝ) (x : Phase × Phase),
      fderiv ℝ (fV u) x = m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x := by
    intro u x
    exact (m2_biGk_hasFDerivAt (μ := vlasovMeasure f 0) (K := Kx u) (P := Pk u)
      (hKx_diff u) (hPk_diff u) (hKx_fderiv_cont u) (hPk_fderiv_cont u)
      hCK0 hGmax0 (by positivity : (0:ℝ) ≤ Df / R ^ 3) hCbig0
      (hCKb u) (hPb u) (hKx_fderiv_bound u) (hPk_fderiv_bound u) x).fderiv
  have hDbi_meas : ∀ x : Phase × Phase, Measurable fun u : ℝ =>
      m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x := by
    intro x
    let g : ℝ × (Phase × Phase) → ((Phase × Phase) →L[ℝ] ℝ) := fun p =>
      fderiv ℝ (fV p.1) p.2
    have hmeasD : Measurable g :=
      measurable_fderiv_with_param (𝕜 := ℝ) hfVcont
    have hpath : Measurable fun u : ℝ => (u, x) :=
      (measurable_id : Measurable fun u : ℝ => u).prodMk
        (measurable_const : Measurable fun _ : ℝ => x)
    have hcomp : Measurable fun u : ℝ => g (u, x) := hmeasD.comp hpath
    have heq : (fun u : ℝ => g (u, x)) =
        fun u => m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x := by
      funext u
      exact hDbi_fderiv u x
    rwa [heq] at hcomp
  let Lcrude : ℝ := 2 * (Df / R ^ 3) + 2 * ((Cval / R) * (CL / R) + CR * Cbig)
  have hLcrude0 : 0 ≤ Lcrude := by positivity
  have hDbi_bound : ∀ (u : ℝ) (x : Phase × Phase),
      ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ ≤ Lcrude := by
    intro u x
    have hKc_u : Continuous fun p : Phase × Phase => Kx u p.1 p.2 :=
      hK.cont.comp (f := fun p : Phase × Phase => (u, p))
        (continuous_const.prodMk continuous_id)
    have hPc_u : Continuous fun p : Phase × Phase => Pk u p.1 p.2 :=
      hPk_cont.comp (f := fun p : Phase × Phase => (u, p))
        (continuous_const.prodMk continuous_id)
    exact m2_DbiGk_norm_bound (μ := vlasovMeasure f 0) (K := Kx u) (P := Pk u)
      hCK0 hGmax0 (by positivity : (0:ℝ) ≤ Df / R ^ 3) hCbig0
      hGmax0 hCbig0 (by positivity : (0:ℝ) ≤ CL / R) hCR0
      hKc_u hPc_u (hKx_fderiv_cont u) (hPk_fderiv_cont u)
      (hCKb u) (hPb u) (hPb u) (hPk_fderiv_bound u) (hKx_fderiv_bound u)
      (hKL1_deriv u) (hKL1 u) x
  have hDbi_int : ∀ (x : Phase × Phase) (a b : ℝ),
      IntervalIntegrable (fun u : ℝ => m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x)
        volume a b := fun x a b =>
    m2_intervalIntegrable_of_measurable_bound (hDbi_meas x) hLcrude0 (hDbi_bound · x) a b
  -- derivative formula for `Pk s`
  have hfderiv_formula : ∀ s0 ∈ softTimeInterval T0, ∀ x : Phase × Phase,
      fderiv ℝ (fun y : Phase × Phase => Pk s0 y.1 y.2) x =
        -(∫ u in s0..t, m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x) := by
    intro s0 hs0 x
    have hv := m2_fderiv_volterra (μ := vlasovMeasure f 0)
      hK.cont hPk_cont_raw hKx_diff hPk_diff_raw hKx_fderiv_cont
      (fun u => (hPk_diff_raw u).continuous_fderiv one_ne_zero)
      hCK0 hGmax0 (by positivity : (0:ℝ) ≤ Df / R ^ 3) hCbig0
      hCKb hPb' hKx_fderiv_bound hPk_fderiv_bound s0 t x
    have hvolterra_raw : ∀ z0 z0' : Phase,
        kp10P hK Tx s0 t z0 z0' =
          -∫ u in s0..t, bi_Gk (vlasovMeasure f 0) Kx
            (fun (u : ℝ) (z z' : Phase) => kp10P hK Tx (kpProj 0 T0 u) t z z') u z0 z0' := by
      intro z0 z0'
      simpa only [Pk] using hvolterra s0 hs0 z0 z0'
    have hfun_eq : (fun y : Phase × Phase => Pk s0 y.1 y.2) =
        fun y : Phase × Phase =>
          -∫ u in s0..t, bi_Gk (vlasovMeasure f 0) Kx
            (fun (u : ℝ) (z z' : Phase) => kp10P hK Tx (kpProj 0 T0 u) t z z') u y.1 y.2 := by
      funext y
      have hPk_s : Pk s0 y.1 y.2 = kp10P hK Tx s0 t y.1 y.2 := by
        simp only [Pk]; rw [kpProj_of_mem hs0]
      rw [hPk_s]
      exact hvolterra_raw y.1 y.2
    have hv2 : HasFDerivAt (fun y : Phase × Phase => Pk s0 y.1 y.2)
        (-(∫ u in s0..t, m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x)) x := by
      have hneg := hv.neg
      have hneg' : HasFDerivAt (fun y : Phase × Phase => Pk s0 y.1 y.2)
          (-(∫ u in s0..t, m2_DbiGk (vlasovMeasure f 0) (Kx u)
            (fun (z z' : Phase) => kp10P hK Tx (kpProj 0 T0 u) t z z') x)) x := by
        rwa [hfun_eq]
      have hneg'' := hneg'
      -- rewrite the kernel argument to `Pk u`
      have hkereq : ∀ u : ℝ,
          (fun (z z' : Phase) => kp10P hK Tx (kpProj 0 T0 u) t z z') = Pk u := by
        intro u; rfl
      simp only [hkereq] at hneg''
      exact hneg''
    exact hv2.fderiv


  -- sup norm of the phase derivative of `Pk r`
  let Hfun : ℝ → ℝ := fun r => sSup (Set.range fun x : Phase × Phase =>
      ‖fderiv ℝ (fun q : Phase × Phase => Pk r q.1 q.2) x‖)
  have hH_bdd : ∀ r : ℝ, BddAbove (Set.range fun x : Phase × Phase =>
      ‖fderiv ℝ (fun q : Phase × Phase => Pk r q.1 q.2) x‖) := by
    intro r
    refine ⟨Cbig, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hPk_fderiv_bound r x
  have hH_ge : ∀ r (x : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Pk r q.1 q.2) x‖ ≤ Hfun r := by
    intro r x
    exact le_csSup (hH_bdd r) ⟨x, rfl⟩
  have hH_nonneg : ∀ r : ℝ, 0 ≤ Hfun r := by
    intro r
    have hmem : ‖fderiv ℝ (fun q : Phase × Phase => Pk r q.1 q.2)
        (((0 : Phase), (0 : Phase)) : Phase × Phase)‖ ∈
        Set.range (fun x : Phase × Phase =>
          ‖fderiv ℝ (fun q : Phase × Phase => Pk r q.1 q.2) x‖) :=
      ⟨((0 : Phase), (0 : Phase)), rfl⟩
    exact le_trans (norm_nonneg _) (le_csSup (hH_bdd r) hmem)
  have hH_ub : ∀ r : ℝ, Hfun r ≤ Cbig := by
    intro r
    refine csSup_le ⟨‖fderiv ℝ (fun q : Phase × Phase => Pk r q.1 q.2)
      (((0 : Phase), (0 : Phase)) : Phase × Phase)‖, ⟨_, rfl⟩⟩ ?_
    rintro y ⟨x, rfl⟩
    exact hPk_fderiv_bound r x
  -- Lipschitz continuity of `Hfun` via the integral formula
  have hfderiv_diff : ∀ s1 ∈ Set.Icc (0 : ℝ) T0, ∀ s2 ∈ Set.Icc (0 : ℝ) T0,
      ∀ x : Phase × Phase,
        ‖fderiv ℝ (fun y : Phase × Phase => Pk s2 y.1 y.2) x -
          fderiv ℝ (fun y : Phase × Phase => Pk s1 y.1 y.2) x‖ ≤
            Lcrude * |s2 - s1| := by
    intro s1 hs1 s2 hs2 x
    rw [hfderiv_formula s2 hs2 x, hfderiv_formula s1 hs1 x]
    let D : ℝ → (Phase × Phase) →L[ℝ] ℝ := fun u =>
      m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x
    have hDint : ∀ a b : ℝ, IntervalIntegrable D volume a b := fun a b => hDbi_int x a b
    have hleft := intervalIntegral.integral_interval_sub_left (f := D)
      (a := s2) (b := t) (c := s1) (hDint s2 t) (hDint s2 s1)
    have hsymm : (∫ u in s1..s2, D u) = -∫ u in s2..s1, D u := by
      exact intervalIntegral.integral_symm s2 s1
    have hrewrite : -(∫ u in s2..t, D u) - -(∫ u in s1..t, D u) =
        ∫ u in s1..s2, D u := by
      rw [hsymm, ← hleft]; abel
    have hnorm : ‖-(∫ u in s2..t, D u) - -(∫ u in s1..t, D u)‖ ≤
        Lcrude * |s2 - s1| := by
      rw [hrewrite]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (a := s1) (b := s2) (C := Lcrude) (f := D)
        (fun u _ => hDbi_bound u x)
    simpa only [D, Pi.neg_apply] using hnorm
  have hH_lip : ∀ s1 ∈ Set.Icc (0 : ℝ) T0, ∀ s2 ∈ Set.Icc (0 : ℝ) T0,
      |Hfun s2 - Hfun s1| ≤ Lcrude * |s2 - s1| := by
    intro s1 hs1 s2 hs2
    have hdiff := hfderiv_diff s1 hs1 s2 hs2
    have h2 : Hfun s2 ≤ Hfun s1 + Lcrude * |s2 - s1| := by
      refine csSup_le ⟨‖fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2)
        (((0 : Phase), (0 : Phase)) : Phase × Phase)‖, ⟨_, rfl⟩⟩ ?_
      rintro y ⟨x, rfl⟩
      change ‖fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x‖ ≤
        Hfun s1 + Lcrude * |s2 - s1|
      have htri : ‖fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x‖ ≤
          ‖fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x‖ +
            ‖fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x -
              fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x‖ := by
        have := norm_add_le
          (fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x)
          (fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x -
            fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x)
        have heq : fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x +
            (fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x -
              fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x) =
            fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x := by abel
        rwa [heq] at this
      exact htri.trans (add_le_add (hH_ge s1 x) (hdiff x))
    have h3 : Hfun s1 ≤ Hfun s2 + Lcrude * |s2 - s1| := by
      refine csSup_le ⟨‖fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2)
        (((0 : Phase), (0 : Phase)) : Phase × Phase)‖, ⟨_, rfl⟩⟩ ?_
      rintro y ⟨x, rfl⟩
      change ‖fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x‖ ≤
        Hfun s2 + Lcrude * |s2 - s1|
      have htri : ‖fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x‖ ≤
          ‖fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x‖ +
            ‖fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x -
              fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x‖ := by
        have := norm_add_le
          (fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x)
          (fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x -
            fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x)
        have heq : fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x +
            (fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x -
              fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x) =
            fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x := by abel
        rw [heq] at this
        have hsub : fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x -
            fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x =
            -(fderiv ℝ (fun q : Phase × Phase => Pk s2 q.1 q.2) x -
              fderiv ℝ (fun q : Phase × Phase => Pk s1 q.1 q.2) x) := by abel
        rw [hsub, norm_neg] at this
        exact this
      exact htri.trans (add_le_add (hH_ge s2 x) (hdiff x))
    rw [abs_le]
    constructor <;> linarith [hLcrude0]
  have hHcont : ContinuousOn Hfun (Set.Icc (0 : ℝ) T0) := by
    have hLipOn : LipschitzOnWith (Real.toNNReal Lcrude) Hfun (Set.Icc (0 : ℝ) T0) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ hLcrude0, dist_eq_norm, dist_eq_norm,
        Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_sub_comm (Hfun x) (Hfun y), abs_sub_comm x y]
      exact hH_lip x hx y hy
    exact hLipOn.continuousOn
  -- sharp bound on the derivative integrand
  let Ap : ℝ := 2 * (Df / R ^ 3) + 2 * ((CL / R) * (Cval / R))
  have hAp0 : 0 ≤ Ap := by positivity
  have hDbi_sharp : ∀ (u : ℝ) (x : Phase × Phase),
      ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ ≤
        Ap + 2 * CR * Hfun u := by
    intro u x
    have hKc_u : Continuous fun p : Phase × Phase => Kx u p.1 p.2 :=
      hK.cont.comp (f := fun p : Phase × Phase => (u, p))
        (continuous_const.prodMk continuous_id)
    have hPc_u : Continuous fun p : Phase × Phase => Pk u p.1 p.2 :=
      hPk_cont.comp (f := fun p : Phase × Phase => (u, p))
        (continuous_const.prodMk continuous_id)
    have h := m2_DbiGk_norm_bound (μ := vlasovMeasure f 0) (K := Kx u) (P := Pk u)
      hCK0 hGmax0 (by positivity : (0:ℝ) ≤ Df / R ^ 3) hCbig0
      hGmax0 (hH_nonneg u) (by positivity : (0:ℝ) ≤ CL / R) hCR0
      hKc_u hPc_u (hKx_fderiv_cont u) (hPk_fderiv_cont u)
      (hCKb u) (hPb u) (hPb u) (hH_ge u) (hKx_fderiv_bound u)
      (hKL1_deriv u) (hKL1 u) x
    have heq : 2 * (Df / R ^ 3) + 2 * ((Cval / R) * (CL / R) + CR * Hfun u) =
        Ap + 2 * CR * Hfun u := by
      simp only [Ap]; ring
    rwa [heq] at h
  -- Grönwall inequalities for `Hfun`
  have hH_int : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) T0 → b ∈ Set.Icc (0 : ℝ) T0 →
      IntervalIntegrable Hfun volume a b := by
    intro a b ha hb
    -- use an arbitrary subinterval contained in `[0,T0]`
    by_cases hab : a ≤ b
    · exact (hHcont.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    · have hba : b ≤ a := le_of_not_ge hab
      exact ((hHcont.mono (Set.Icc_subset_Icc hb.1 ha.2)).intervalIntegrable_of_Icc hba).symm
  have hGron_H_le : ∀ s0 ∈ Set.Icc (0 : ℝ) T0, s0 ≤ t →
      Hfun s0 ≤ Ap * T0 + 2 * CR * (∫ u in s0..t, Hfun u) := by
    intro s0 hs0 hle
    have hsS : s0 ∈ softTimeInterval T0 := hs0
    refine csSup_le ⟨‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2)
      (((0 : Phase), (0 : Phase)) : Phase × Phase)‖, ⟨_, rfl⟩⟩ ?_
    rintro y ⟨x, rfl⟩
    change ‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2) x‖ ≤
      Ap * T0 + 2 * CR * (∫ u in s0..t, Hfun u)
    have hder := hfderiv_formula s0 hsS x
    have hstep1 : ‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2) x‖ ≤
        ∫ u in s0..t, ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ := by
      rw [hder, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm hle
    have hDnorm_int : IntervalIntegrable
        (fun u : ℝ => ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖) volume s0 t :=
      (hDbi_int x s0 t).norm
    have hdom_int : IntervalIntegrable
        (fun u : ℝ => Ap + 2 * CR * Hfun u) volume s0 t :=
      intervalIntegrable_const.add ((hH_int s0 t hs0 ht).const_mul (2 * CR))
    have hstep2 : ∫ u in s0..t,
          ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ ≤
        ∫ u in s0..t, (Ap + 2 * CR * Hfun u) := by
      refine intervalIntegral.integral_mono_on hle hDnorm_int hdom_int
        (fun u _ => ?_)
      exact hDbi_sharp u x
    have hval : ∫ u in s0..t, (Ap + 2 * CR * Hfun u) =
        Ap * (t - s0) + 2 * CR * (∫ u in s0..t, Hfun u) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hH_int s0 t hs0 ht).const_mul (2 * CR)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]
      ring
    have hlen : Ap * (t - s0) ≤ Ap * T0 := by
      refine mul_le_mul_of_nonneg_left ?_ hAp0
      linarith [hs0.1, ht.2]
    calc ‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2) x‖
        ≤ ∫ u in s0..t, ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ := hstep1
      _ ≤ ∫ u in s0..t, (Ap + 2 * CR * Hfun u) := hstep2
      _ = Ap * (t - s0) + 2 * CR * (∫ u in s0..t, Hfun u) := hval
      _ ≤ Ap * T0 + 2 * CR * (∫ u in s0..t, Hfun u) := by linarith
  have hGron_H_ge : ∀ s0 ∈ Set.Icc (0 : ℝ) T0, t ≤ s0 →
      Hfun s0 ≤ Ap * T0 + 2 * CR * (∫ u in t..s0, Hfun u) := by
    intro s0 hs0 hle
    have hsS : s0 ∈ softTimeInterval T0 := hs0
    refine csSup_le ⟨‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2)
      (((0 : Phase), (0 : Phase)) : Phase × Phase)‖, ⟨_, rfl⟩⟩ ?_
    rintro y ⟨x, rfl⟩
    change ‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2) x‖ ≤
      Ap * T0 + 2 * CR * (∫ u in t..s0, Hfun u)
    have hder := hfderiv_formula s0 hsS x
    have hstep1 : ‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2) x‖ ≤
        ∫ u in t..s0, ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ := by
      have hsym : (∫ u in s0..t, m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x) =
          -∫ u in t..s0, m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x :=
        intervalIntegral.integral_symm t s0
      rw [hder, hsym, neg_neg]
      exact intervalIntegral.norm_integral_le_integral_norm hle
    have hDnorm_int : IntervalIntegrable
        (fun u : ℝ => ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖) volume t s0 :=
      (hDbi_int x t s0).norm
    have hdom_int : IntervalIntegrable
        (fun u : ℝ => Ap + 2 * CR * Hfun u) volume t s0 :=
      intervalIntegrable_const.add ((hH_int t s0 ht hs0).const_mul (2 * CR))
    have hstep2 : ∫ u in t..s0,
          ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ ≤
        ∫ u in t..s0, (Ap + 2 * CR * Hfun u) := by
      refine intervalIntegral.integral_mono_on hle hDnorm_int hdom_int
        (fun u _ => ?_)
      exact hDbi_sharp u x
    have hval : ∫ u in t..s0, (Ap + 2 * CR * Hfun u) =
        Ap * (s0 - t) + 2 * CR * (∫ u in t..s0, Hfun u) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hH_int t s0 ht hs0).const_mul (2 * CR)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]
      ring
    have hlen : Ap * (s0 - t) ≤ Ap * T0 := by
      refine mul_le_mul_of_nonneg_left ?_ hAp0
      linarith [hs0.2, ht.1]
    calc ‖fderiv ℝ (fun q : Phase × Phase => Pk s0 q.1 q.2) x‖
        ≤ ∫ u in t..s0, ‖m2_DbiGk (vlasovMeasure f 0) (Kx u) (Pk u) x‖ := hstep1
      _ ≤ ∫ u in t..s0, (Ap + 2 * CR * Hfun u) := hstep2
      _ = Ap * (s0 - t) + 2 * CR * (∫ u in t..s0, Hfun u) := hval
      _ ≤ Ap * T0 + 2 * CR * (∫ u in t..s0, Hfun u) := by linarith
  -- scalar Grönwall for `Hfun`
  let AH : ℝ := Ap * T0
  let KH : ℝ := 2 * CR
  have hAH0 : 0 ≤ AH := by positivity
  have hKH0 : 0 ≤ KH := by positivity
  have hH_bound : ∀ s0 ∈ Set.Icc (0 : ℝ) T0, Hfun s0 ≤ AH * Real.exp (KH * T0) := by
    intro s0 hs0
    rcases le_total s0 t with hle | hle
    · let Hrev : ℝ → ℝ := fun v => Hfun (t - v)
      have ht0 : (0 : ℝ) ≤ t := ht.1
      have hcont_rev : ContinuousOn Hrev (Set.Icc (0 : ℝ) t) := by
        refine hHcont.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro v hv
        exact ⟨by linarith [hv.2], by linarith [hv.1, ht.2]⟩
      have hbound_rev : ∀ v ∈ Set.Icc (0 : ℝ) t,
          Hrev v ≤ AH + KH * (∫ u in (0 : ℝ)..v, Hrev u) := by
        intro v hv
        have htv : t - v ∈ Set.Icc (0 : ℝ) T0 :=
          ⟨by linarith [hv.2], by linarith [hv.1, ht.2]⟩
        have h1 := hGron_H_le (t - v) htv (by linarith [hv.1])
        have hsubst : (∫ u in (0 : ℝ)..v, Hrev u) = ∫ u in t - v..t, Hfun u := by
          have hcomp := intervalIntegral.integral_comp_sub_mul (f := Hfun)
            (a := (0 : ℝ)) (b := v) (c := 1) (d := t) one_ne_zero
          simpa [Hrev] using hcomp
        rw [hsubst]
        exact h1
      have hgr := RieszChaos.ProofsB.hsvolterra_integral_gronwall_bound
        (g := Hrev) (a := (0 : ℝ)) (b := t) (A := AH) (K := KH)
        ht0 hKH0 hcont_rev (fun v _ => hH_nonneg _) hbound_rev
      have hv : t - s0 ∈ Set.Icc (0 : ℝ) t :=
        ⟨by linarith [hle], by linarith [hs0.1]⟩
      have hres := hgr (t - s0) hv
      have hHeq : Hrev (t - s0) = Hfun s0 := by
        simp only [Hrev, sub_sub_cancel]
      rw [hHeq] at hres
      refine hres.trans ?_
      have hexp : KH * (t - s0 - 0) ≤ KH * T0 := by
        apply mul_le_mul_of_nonneg_left _ hKH0
        linarith [hs0.1, ht.2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hAH0
    · have hgr := RieszChaos.ProofsB.hsvolterra_integral_gronwall_bound
        (g := Hfun) (a := t) (b := T0) (A := AH) (K := KH)
        ht.2 hKH0 (hHcont.mono (Set.Icc_subset_Icc ht.1 le_rfl))
        (fun s _ => hH_nonneg s) (fun s hs => hGron_H_ge s ⟨ht.1.trans hs.1, hs.2⟩ hs.1)
      have hres := hgr s0 ⟨hle, hs0.2⟩
      refine hres.trans ?_
      have hexp : KH * (s0 - t) ≤ KH * T0 := by
        apply mul_le_mul_of_nonneg_left _ hKH0
        linarith [hs0.2, ht.1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hAH0
  -- conclude the `C / R³` bound
  have hsT0 : s ∈ Set.Icc (0 : ℝ) T0 := hs
  have hfun_final : (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) =
      fun p : Phase × Phase => Pk s p.1 p.2 := by
    funext p
    have hp : Pk s p.1 p.2 = kp10P hK Tx s t p.1 p.2 := by
      simp only [Pk]; rw [kpProj_of_mem hsT0]
    rw [hcanon s t p.1 p.2, ← hp]
  rw [hfun_final]
  have hfinal1 : ‖fderiv ℝ (fun q : Phase × Phase => Pk s q.1 q.2) (z, z')‖ ≤ Hfun s :=
    hH_ge s (z, z')
  have hfinal2 := hH_bound s hsT0
  have hApT : AH ≤ (2 * Df * T0 + 2 * CL * Cval * T0) / R ^ 3 := by
    have h1 : AH = 2 * (Df / R ^ 3) * T0 + 2 * ((CL / R) * (Cval / R)) * T0 := by
      simp only [AH, Ap]; ring
    have h2 : 2 * (Df / R ^ 3) * T0 = 2 * Df * T0 / R ^ 3 := by
      field_simp
    have h3 : 2 * ((CL / R) * (Cval / R)) * T0 = 2 * CL * Cval * T0 / R ^ 2 := by
      field_simp
    have h4 : 2 * CL * Cval * T0 / R ^ 2 ≤ 2 * CL * Cval * T0 / R ^ 3 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < R ^ 2)
        (by positivity : (0:ℝ) < R ^ 3)]
      have h23 : R ^ 3 ≤ R ^ 2 := by
        calc R ^ 3 = R ^ 2 * R := by ring
          _ ≤ R ^ 2 * 1 := mul_le_mul_of_nonneg_left hR1 (by positivity)
          _ = R ^ 2 := by ring
      have ha : 0 ≤ 2 * CL * Cval * T0 := by positivity
      have := mul_le_mul_of_nonneg_left h23 ha
      linarith
    rw [h1, h2, h3]
    have hsum : 2 * Df * T0 / R ^ 3 + 2 * CL * Cval * T0 / R ^ 2 ≤
        2 * Df * T0 / R ^ 3 + 2 * CL * Cval * T0 / R ^ 3 := by linarith
    calc 2 * Df * T0 / R ^ 3 + 2 * CL * Cval * T0 / R ^ 2
        ≤ 2 * Df * T0 / R ^ 3 + 2 * CL * Cval * T0 / R ^ 3 := hsum
      _ = (2 * Df * T0 + 2 * CL * Cval * T0) / R ^ 3 := by ring
  have hexp0 : 0 ≤ Real.exp (2 * CR * T0) := (Real.exp_pos _).le
  calc ‖fderiv ℝ (fun q : Phase × Phase => Pk s q.1 q.2) (z, z')‖
      ≤ Hfun s := hfinal1
    _ ≤ AH * Real.exp (KH * T0) := hfinal2
    _ = (AH * Real.exp (2 * CR * T0)) := by simp only [KH]
    _ ≤ ((2 * Df * T0 + 2 * CL * Cval * T0) / R ^ 3) * Real.exp (2 * CR * T0) :=
        mul_le_mul_of_nonneg_right hApT hexp0
    _ = ((2 * Df * T0 + 2 * CL * Cval * T0) * Real.exp (2 * CR * T0)) / R ^ 3 := by
        ring

end RieszChaos.ProofsB.M6
