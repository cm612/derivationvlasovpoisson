module

public import RieszChaos.ProofsB.E3Grad.GradDiffAux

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

set_option maxHeartbeats 790000 in
lemma Qd_family_data (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 2 ≤ N)
    {Tau t : ℝ} (hTau : Tau ∈ softTimeInterval T0)
    (htSoft : t ∈ softTimeInterval T0) :
    ∃ DQd : ℝ, 0 ≤ DQd ∧
      Continuous (fun q : ℝ × (Phase × Phase) =>
        Pglob hb hΦ N Tau q.1 q.2.1 q.2.2 -
          Pglob hb hΦ N t q.1 q.2.1 q.2.2) ∧
      (∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase =>
        Pglob hb hΦ N Tau u p.1 p.2 -
          Pglob hb hΦ N t u p.1 p.2)) ∧
      (∀ u (p : Phase × Phase),
        ‖fderiv ℝ (fun q : Phase × Phase =>
          Pglob hb hΦ N Tau u q.1 q.2 -
            Pglob hb hΦ N t u q.1 q.2) p‖ ≤ DQd) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  set d : ℝ := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  obtain ⟨Dp1, hDp10, hDp1⟩ := Pglob_deriv_bound hb hΦ hN1 hTau
  obtain ⟨Dp2, hDp20, hDp2⟩ := Pglob_deriv_bound hb hΦ hN1 htSoft
  let DQd : ℝ := Dp1 / d ^ 3 + Dp2 / d ^ 3
  have hDQd0 : 0 ≤ DQd := by dsimp [DQd]; positivity
  refine ⟨DQd, hDQd0, ?_, ?_, ?_⟩
  · have h1 := Pglob_continuous hb hΦ hN1 Tau
    have h2 := Pglob_continuous hb hΦ hN1 t
    have h := h1.sub h2
    have h' : Continuous (fun q : ℝ × (Phase × Phase) =>
        Pglob hb hΦ N Tau q.1 q.2.1 q.2.2 -
          Pglob hb hΦ N t q.1 q.2.1 q.2.2) := by
      rw [show (fun q : ℝ × (Phase × Phase) =>
          Pglob hb hΦ N Tau q.1 q.2.1 q.2.2 -
            Pglob hb hΦ N t q.1 q.2.1 q.2.2) =
          (fun q : ℝ × (Phase × Phase) =>
            Pglob hb hΦ N Tau q.1 q.2.1 q.2.2) -
            (fun q : ℝ × (Phase × Phase) =>
              Pglob hb hΦ N t q.1 q.2.1 q.2.2) from by
        funext q; rfl]
      exact h
    exact h'
  · intro u
    have h1 := Pglob_contDiff_phase hb hΦ hN1 Tau u
    have h2 := Pglob_contDiff_phase hb hΦ hN1 t u
    have h := h1.sub h2
    simpa [Pi.sub_apply] using h
  · intro u p
    have h1 := Pglob_contDiff_phase hb hΦ hN1 Tau u
    have h2 := Pglob_contDiff_phase hb hΦ hN1 t u
    have h1d : DifferentiableAt ℝ (fun q : Phase × Phase =>
        Pglob hb hΦ N Tau u q.1 q.2) p :=
      h1.differentiable one_ne_zero p
    have h2d : DifferentiableAt ℝ (fun q : Phase × Phase =>
        Pglob hb hΦ N t u q.1 q.2) p :=
      h2.differentiable one_ne_zero p
    have hfd : fderiv ℝ (fun q : Phase × Phase =>
        Pglob hb hΦ N Tau u q.1 q.2 -
          Pglob hb hΦ N t u q.1 q.2) p =
        fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N Tau u q.1 q.2) p -
          fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N t u q.1 q.2) p := by
      have h := h1d.hasFDerivAt.sub h2d.hasFDerivAt
      have hfun : (fun q : Phase × Phase =>
          Pglob hb hΦ N Tau u q.1 q.2 -
            Pglob hb hΦ N t u q.1 q.2) =
          (fun q : Phase × Phase => Pglob hb hΦ N Tau u q.1 q.2) -
            (fun q : Phase × Phase => Pglob hb hΦ N t u q.1 q.2) := by
        funext q; rfl
      rw [hfun, h.fderiv]
    rw [hfd]
    calc ‖fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N Tau u q.1 q.2) p -
          fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N t u q.1 q.2) p‖
        ≤ ‖fderiv ℝ (fun q : Phase × Phase =>
              Pglob hb hΦ N Tau u q.1 q.2) p‖ +
            ‖fderiv ℝ (fun q : Phase × Phase =>
              Pglob hb hΦ N t u q.1 q.2) p‖ := norm_sub_le _ _
      _ ≤ Dp1 / d ^ 3 + Dp2 / d ^ 3 := add_le_add (hDp1 u p) (hDp2 u p)
      _ = DQd := rfl

set_option maxHeartbeats 790000 in
lemma gradL2_qKernel_eq_minus_comp_le
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 2 ≤ N)
    {Tau t a : ℝ} (hTau : Tau ∈ softTimeInterval T0)
    (ha0 : 0 ≤ a) (hat : a ≤ t) (htTau : t ≤ Tau) :
    gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N a t Tau) ≤
      gradL2 (vlasovMeasure f 0)
          (fun z z' => Pglob hb hΦ N Tau t z z') +
        gradL2 (vlasovMeasure f 0)
          (timeIntegratedKernel (compKernel (vlasovMeasure f 0)
            (fun u z z' => Kglob T0 χ (softCutoffScale σ N) f Φ u z z')
            (fun u z z' => Pglob hb hΦ N Tau u z z' -
              Pglob hb hΦ N t u z z')) a t) := by
  classical
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  have hN1 : 1 ≤ N := by omega
  have ht0 : 0 ≤ t := le_trans ha0 hat
  have htSoft : t ∈ softTimeInterval T0 :=
    ⟨ht0, le_trans htTau hTau.2⟩
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  set d : ℝ := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hL0 : 0 ≤ 1 + Real.log (1 / d) := by
    have hlog : 0 ≤ Real.log (1 / d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hd0]
      linarith
    linarith
  set μ : Measure Phase := vlasovMeasure f 0 with hμdef
  haveI hprobμ : IsProbabilityMeasure μ := by simpa [μ] using hprob0
  let K : ℝ → Phase → Phase → ℝ := fun u z z' => Kglob T0 χ d f Φ u z z'
  let Qτ : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Pglob hb hΦ N Tau u z z'
  let Qt : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Pglob hb hΦ N t u z z'
  let Qd : ℝ → Phase → Phase → ℝ := fun u z z' => Qτ u z z' - Qt u z z'
  let Q1 : Phase → Phase → ℝ := fun z z' => Pglob hb hΦ N Tau t z z'
  let C : Phase → Phase → ℝ := timeIntegratedKernel (compKernel μ K Qd) a t
  -- decomposition qKernel = Q1 - C
  have hdecomp : ∀ z z', qKernel hb hΦ N a t Tau z z' = Q1 z z' - C z z' := by
    intro z z'
    have h26 := canonP_diff_eq_sub_comp (hb := hb) (hΦ := hΦ)
      (N := N) hN1 (Tau := Tau) hTau ha0 hat htTau z z'
    have h23 := canonP_eq_bSource_sub_comp (hb := hb) (hΦ := hΦ)
      (N := N) hN1 (Tau := Tau) hTau ht0 htTau z z'
    have hPt : Pglob hb hΦ N Tau t z z' = m6CanonP hb hΦ N t Tau z z' :=
      Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) htSoft z z'
    dsimp [Q1, C, Qd, Qτ, Qt, K, μ, d]
    rw [show qKernel hb hΦ N a t Tau z z' =
        m6CanonP hb hΦ N a Tau z z' - m6CanonP hb hΦ N a t z z' from rfl]
    rw [h26, hPt, ← h23]
  -- global bounds on K and Qd
  obtain ⟨CK, hCK0, hCKb_raw⟩ := Kglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1
  obtain ⟨CP1, hCP10, hCP1_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 hTau
  obtain ⟨CP2, hCP20, hCP2_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 htSoft
  obtain ⟨Dk, hDk0, hDk_raw⟩ := Kglob_deriv_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1
  obtain ⟨Dp1, hDp10, hDp1_raw⟩ := Pglob_deriv_bound hb hΦ hN1 hTau
  obtain ⟨Dp2, hDp20, hDp2_raw⟩ := Pglob_deriv_bound hb hΦ hN1 htSoft
  let CQ1 : ℝ := CP1 / d
  let CQ2 : ℝ := CP2 / d
  let CQd : ℝ := CQ1 + CQ2
  have hCQ10 : 0 ≤ CQ1 := div_nonneg hCP10 hd0.le
  have hCQ20 : 0 ≤ CQ2 := div_nonneg hCP20 hd0.le
  have hCQd0 : 0 ≤ CQd := by dsimp [CQd]; linarith
  let DK : ℝ := Dk / d ^ 3
  have hDK0 : 0 ≤ DK := by dsimp [DK]; positivity
  let DQ1 : ℝ := Dp1 / d ^ 3
  let DQ2 : ℝ := Dp2 / d ^ 3
  let DQd : ℝ := DQ1 + DQ2
  have hDQ10 : 0 ≤ DQ1 := by dsimp [DQ1]; positivity
  have hDQ20 : 0 ≤ DQ2 := by dsimp [DQ2]; positivity
  have hDQd0 : 0 ≤ DQd := by dsimp [DQd]; linarith
  have hKcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      K q.1 q.2.1 q.2.2) := by
    simpa [K, d] using Kglob_continuous hb hΦ hd0
  have hQτ_cont := Pglob_continuous hb hΦ hN1 Tau
  have hQt_cont := Pglob_continuous hb hΦ hN1 t
  have hQdcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      Qd q.1 q.2.1 q.2.2) := by
    have h := hQτ_cont.sub hQt_cont
    have h' : Continuous (fun q : ℝ × (Phase × Phase) =>
        Pglob hb hΦ N Tau q.1 q.2.1 q.2.2 -
          Pglob hb hΦ N t q.1 q.2.1 q.2.2) := by
      rw [show (fun q : ℝ × (Phase × Phase) =>
          Pglob hb hΦ N Tau q.1 q.2.1 q.2.2 -
            Pglob hb hΦ N t q.1 q.2.1 q.2.2) =
          (fun q : ℝ × (Phase × Phase) =>
            Pglob hb hΦ N Tau q.1 q.2.1 q.2.2) -
            (fun q : ℝ × (Phase × Phase) =>
              Pglob hb hΦ N t q.1 q.2.1 q.2.2) from by
        funext q; rfl]
      exact h
    simpa [Qd, Qτ, Qt] using h'
  have hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2) := by
    intro u
    simpa [K, d] using Kglob_contDiff_phase hb hΦ hd0 u
  have hQddiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Qd u p.1 p.2) := by
    intro u
    have h1 := Pglob_contDiff_phase hb hΦ hN1 Tau u
    have h2 := Pglob_contDiff_phase hb hΦ hN1 t u
    have h := h1.sub h2
    simpa [Qd, Qτ, Qt, Pi.sub_apply] using h
  have hKb : ∀ u z z', |K u z z'| ≤ CK := fun u z z' => hCKb_raw u z z'
  have hQdb : ∀ u z z', |Qd u z z'| ≤ CQd := by
    intro u z z'
    have h1 := hCP1_raw u z z'
    have h2 := hCP2_raw u z z'
    dsimp [Qd, Qτ, Qt]
    calc |Pglob hb hΦ N Tau u z z' - Pglob hb hΦ N t u z z'|
        ≤ |Pglob hb hΦ N Tau u z z'| + |Pglob hb hΦ N t u z z'| :=
          abs_sub _ _
      _ ≤ CP1 / d + CP2 / d := add_le_add h1 h2
      _ = CQd := by dsimp [CQd, CQ1, CQ2]
  have hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK := by
    intro u p
    simpa [K, DK, d] using hDk_raw u p
  have hQDd : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Qd u q.1 q.2) p‖ ≤ DQd := by
    intro u p
    have h1 := Pglob_contDiff_phase hb hΦ hN1 Tau u
    have h2 := Pglob_contDiff_phase hb hΦ hN1 t u
    have h1d : DifferentiableAt ℝ (fun q : Phase × Phase =>
        Pglob hb hΦ N Tau u q.1 q.2) p :=
      h1.differentiable one_ne_zero p
    have h2d : DifferentiableAt ℝ (fun q : Phase × Phase =>
        Pglob hb hΦ N t u q.1 q.2) p :=
      h2.differentiable one_ne_zero p
    have hfd : fderiv ℝ (fun q : Phase × Phase => Qd u q.1 q.2) p =
        fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N Tau u q.1 q.2) p -
          fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N t u q.1 q.2) p := by
      have h := h1d.hasFDerivAt.sub h2d.hasFDerivAt
      have hfun : (fun q : Phase × Phase => Qd u q.1 q.2) =
          (fun q : Phase × Phase => Pglob hb hΦ N Tau u q.1 q.2) -
            (fun q : Phase × Phase => Pglob hb hΦ N t u q.1 q.2) := by
        funext q; rfl
      rw [hfun, h.fderiv]
    rw [hfd]
    calc ‖fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N Tau u q.1 q.2) p -
          fderiv ℝ (fun q : Phase × Phase =>
            Pglob hb hΦ N t u q.1 q.2) p‖
        ≤ ‖fderiv ℝ (fun q : Phase × Phase =>
              Pglob hb hΦ N Tau u q.1 q.2) p‖ +
            ‖fderiv ℝ (fun q : Phase × Phase =>
              Pglob hb hΦ N t u q.1 q.2) p‖ := norm_sub_le _ _
      _ ≤ Dp1 / d ^ 3 + Dp2 / d ^ 3 :=
          add_le_add (hDp1_raw u p) (hDp2_raw u p)
      _ = DQd := by dsimp [DQd, DQ1, DQ2]
  -- SG18 triangle
  have h1 : ∀ z z', HasFDerivAt (fun w : Phase => Q1 w z')
      (fderiv ℝ (fun w : Phase => Q1 w z') z) z := by
    intro z z'
    have hdiff : DifferentiableAt ℝ (fun p : Phase × Phase =>
        Pglob hb hΦ N Tau t p.1 p.2) (z, z') :=
      (Pglob_contDiff_phase hb hΦ hN1 Tau t).differentiable one_ne_zero (z, z')
    have h := hasFDerivAt_section_fst z z' hdiff
    dsimp [Q1]
    rw [h.fderiv]
    exact h
  have h2 : ∀ z z', HasFDerivAt (fun w : Phase => C w z')
      (fderiv ℝ (fun w : Phase => C w z') z) z := by
    intro z z'
    have hd := hasFDerivAt_timeIntegrated_comp (μ := μ)
      hCK0 hCQd0 hDK0 hDQd0 hKcont hQdcont hKdiff hQddiff hKb hQdb hKD hQDd
      hat z z'
    dsimp [C]
    rw [hd.fderiv]
    exact hd
  have hm1 : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q1 p.1 p.2) ^ 2) (μ.prod μ) :=
    gradNorm_sq_aemeasurable_of_contDiff (μ := μ) (Q := Q1)
      (Pglob_contDiff_phase hb hΦ hN1 Tau t)
  have hm2 : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel C p.1 p.2) ^ 2) (μ.prod μ) := by
    have hsm := gradNormKernel_timeIntegrated_comp_eq_integral (μ := μ)
      hCK0 hCQd0 hDK0 hDQd0 hKcont hQdcont hKdiff hQddiff hKb hQdb hKD hQDd hat
    have hsm' : StronglyMeasurable (fun p : Phase × Phase =>
        fderiv ℝ (fun w : Phase => C w p.2) p.1) := by
      simpa [C] using hsm
    exact gradNorm_sq_aemeasurable_of_fderiv_stronglyMeasurable (μ := μ)
      (Q := C) hsm'
  have hqkdiff : ContDiff ℝ 1 (fun p : Phase × Phase =>
      qKernel hb hΦ N a t Tau p.1 p.2) := by
    have h1q := m6CanonP_contDiff_phase hb hΦ hN1 a Tau
    have h2q := m6CanonP_contDiff_phase hb hΦ hN1 a t
    have h := h1q.sub h2q
    simpa [qKernel, Pi.sub_apply] using h
  have hmsub : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel (qKernel hb hΦ N a t Tau) p.1 p.2) ^ 2) (μ.prod μ) :=
    gradNorm_sq_aemeasurable_of_contDiff (μ := μ)
      (Q := qKernel hb hΦ N a t Tau) hqkdiff
  have hb1 : ∀ p : Phase × Phase, gradNormKernel Q1 p.1 p.2 ≤ DQ1 := by
    intro p
    unfold gradNormKernel
    have hdiff := (Pglob_contDiff_phase hb hΦ hN1 Tau t).differentiable one_ne_zero p
    rw [fderiv_section_fst p.1 p.2 hdiff]
    exact (fstDeriv_norm_le p.1 p.2).trans
      (by simpa [DQ1, d] using hDp1_raw t p)
  let B2 : ℝ := (CQd * DK + CK * DQd) * (t - a)
  have hB20 : 0 ≤ B2 := by
    dsimp [B2]
    have hc : 0 ≤ CQd * DK + CK * DQd := by
      have h1' : 0 ≤ CQd * DK := mul_nonneg hCQd0 hDK0
      have h2' : 0 ≤ CK * DQd := mul_nonneg hCK0 hDQd0
      linarith
    exact mul_nonneg hc (sub_nonneg.mpr hat)
  have hb2 : ∀ p : Phase × Phase, gradNormKernel C p.1 p.2 ≤ B2 := by
    intro p
    simpa [C, B2] using gradNorm_timeIntegrated_comp_le_const (μ := μ)
      hCK0 hCQd0 hDK0 hDQd0 hKcont hQdcont hKdiff hQddiff hKb hQdb hKD hQDd
      hat p.1 p.2
  have htri := gradL2_sub_le_of_hasFDerivAt (μ := μ)
    (Q1 := Q1) (Q2 := C) (Qsub := qKernel hb hΦ N a t Tau)
    (fun z z' => hdecomp z z') h1 h2 hm1 hm2 hmsub hDQ10 hB20 hb1 hb2
  simpa [Q1, C, Qd, Qτ, Qt, K, μ, d] using htri
