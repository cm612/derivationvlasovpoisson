module

public import RieszChaos.ProofsB.E3Grad.GradDiffDecomp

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
lemma Qd_timeIntegrated_comp_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Csh : ℝ, 0 ≤ Csh ∧ ∀ {N : ℕ}, 2 ≤ N →
      ∀ {Tau t a b : ℝ}, Tau ∈ softTimeInterval T0 →
        t ∈ softTimeInterval T0 → 0 ≤ a → a ≤ b → b ≤ t →
        ∀ {CR : ℝ},
          (∀ u ∈ Set.Icc a b,
            rowSupL2 (vlasovMeasure f 0)
              (fun z z' => Pglob hb hΦ N Tau u z z' -
                Pglob hb hΦ N t u z z') ≤ CR) →
          gradL2 (vlasovMeasure f 0)
            (timeIntegratedKernel (compKernel (vlasovMeasure f 0)
              (fun u z z' => Kglob T0 χ (softCutoffScale σ N) f Φ u z z')
              (fun u z z' => Pglob hb hΦ N Tau u z z' -
                Pglob hb hΦ N t u z z')) a b) ≤
            Csh * ∫ u in a..b,
              ((1 + Real.log (1 / softCutoffScale σ N)) *
                  rowSupL2 (vlasovMeasure f 0)
                    (fun z z' => Pglob hb hΦ N Tau u z z' -
                      Pglob hb hΦ N t u z z') +
                gradL2 (vlasovMeasure f 0)
                  (fun z z' => Pglob hb hΦ N Tau u z z' -
                    Pglob hb hΦ N t u z z')) := by
  classical
  obtain ⟨Csh, hCsh0, hCsh⟩ := eq_softgrad_schur_log hb hΦ
  refine ⟨Csh, hCsh0, ?_⟩
  intro N hN Tau t a b hTau htSoft ha0 hab hbt CR hrowbdd
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  have hN1 : 1 ≤ N := by omega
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
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  haveI hprobμ : IsProbabilityMeasure μ := by simpa [μ] using hprob0
  let K : ℝ → Phase → Phase → ℝ := fun u z z' => Kglob T0 χ d f Φ u z z'
  let Qd : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Pglob hb hΦ N Tau u z z' - Pglob hb hΦ N t u z z'
  obtain ⟨DQd, hDQd0, hQdcont, hQddiff, hQDd⟩ :=
    Qd_family_data (hb := hb) (hΦ := hΦ) (N := N) hN hTau htSoft
  obtain ⟨CK, hCK0, hCKb_raw⟩ := Kglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1
  obtain ⟨CP1, hCP10, hCP1_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 hTau
  obtain ⟨CP2, hCP20, hCP2_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 htSoft
  obtain ⟨Dk, hDk0, hDk_raw⟩ := Kglob_deriv_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1
  let CQ1 : ℝ := CP1 / d
  let CQ2 : ℝ := CP2 / d
  let CQd : ℝ := CQ1 + CQ2
  have hCQ10 : 0 ≤ CQ1 := div_nonneg hCP10 hd0.le
  have hCQ20 : 0 ≤ CQ2 := div_nonneg hCP20 hd0.le
  have hCQd0 : 0 ≤ CQd := by dsimp [CQd]; linarith
  let DK : ℝ := Dk / d ^ 3
  have hDK0 : 0 ≤ DK := by dsimp [DK]; positivity
  have hKcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      K q.1 q.2.1 q.2.2) := by
    simpa [K, d] using Kglob_continuous hb hΦ hd0
  have hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2) := by
    intro u
    simpa [K, d] using Kglob_contDiff_phase hb hΦ hd0 u
  have hKb : ∀ u z z', |K u z z'| ≤ CK := fun u z z' => hCKb_raw u z z'
  have hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK := by
    intro u p
    simpa [K, DK, d] using hDk_raw u p
  have hQdb : ∀ u z z', |Qd u z z'| ≤ CQd := by
    intro u z z'
    have h1 := hCP1_raw u z z'
    have h2 := hCP2_raw u z z'
    dsimp [Qd]
    calc |Pglob hb hΦ N Tau u z z' - Pglob hb hΦ N t u z z'|
        ≤ |Pglob hb hΦ N Tau u z z'| + |Pglob hb hΦ N t u z z'| := abs_sub _ _
      _ ≤ CP1 / d + CP2 / d := add_le_add h1 h2
      _ = CQd := by dsimp [CQd, CQ1, CQ2]
  have hQdcont' : Continuous (fun q : ℝ × (Phase × Phase) =>
      Qd q.1 q.2.1 q.2.2) := by simpa [Qd] using hQdcont
  have hQddiff' : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Qd u p.1 p.2) := by
    intro u
    simpa [Qd] using hQddiff u
  have hQDd' : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Qd u q.1 q.2) p‖ ≤ DQd := by
    intro u p
    simpa [Qd] using hQDd u p
  obtain ⟨CP0, hCP00, hCP0b⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  obtain ⟨CD0, hCD00, hCD0⟩ := m2_canonP_fderiv_all hb hΦ
  have hschur : ∀ u ∈ Set.Icc a b,
      gradL2 μ (compKernel μ K Qd u) ≤
        Csh * ((1 + Real.log (1 / d)) * rowSupL2 μ (Qd u) +
          gradL2 μ (Qd u)) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans ha0 hu.1
    have hut : u ≤ t := le_trans hu.2 hbt
    have huSoft : u ∈ softTimeInterval T0 :=
      ⟨hu0, le_trans hut htSoft.2⟩
    let Qstat : Phase → Phase → ℝ := fun w x =>
      m6CanonP hb hΦ N u Tau w x - m6CanonP hb hΦ N u t w x
    have hQstat_diff : ContDiff ℝ 1 (fun p : Phase × Phase => Qstat p.1 p.2) := by
      have h1 := m6CanonP_contDiff_phase hb hΦ hN1 u Tau
      have h2 := m6CanonP_contDiff_phase hb hΦ hN1 u t
      have h := h1.sub h2
      simpa [Qstat, Pi.sub_apply] using h
    have hQstat_bd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ z z', |Qstat z z'| ≤ B0 := by
      refine ⟨CP0 / d + CP0 / d, by positivity, fun z z' => ?_⟩
      have h1 := hCP0b N hN1 u huSoft Tau hTau z z'
      have h2 := hCP0b N hN1 u huSoft t htSoft z z'
      dsimp [Qstat]
      calc |m6CanonP hb hΦ N u Tau z z' - m6CanonP hb hΦ N u t z z'|
          ≤ |m6CanonP hb hΦ N u Tau z z'| + |m6CanonP hb hΦ N u t z z'| :=
            abs_sub _ _
        _ ≤ CP0 / d + CP0 / d := add_le_add h1 h2
    have hQstat_D : ∃ D0 : ℝ, 0 ≤ D0 ∧ ∀ p : Phase × Phase,
        ‖fderiv ℝ (fun q : Phase × Phase => Qstat q.1 q.2) p‖ ≤ D0 := by
      refine ⟨CD0 / d ^ 3 + CD0 / d ^ 3, by positivity, fun p => ?_⟩
      have h1 := m6CanonP_contDiff_phase hb hΦ hN1 u Tau
      have h2 := m6CanonP_contDiff_phase hb hΦ hN1 u t
      have h1d : DifferentiableAt ℝ (fun q : Phase × Phase =>
          m6CanonP hb hΦ N u Tau q.1 q.2) p :=
        h1.differentiable one_ne_zero p
      have h2d : DifferentiableAt ℝ (fun q : Phase × Phase =>
          m6CanonP hb hΦ N u t q.1 q.2) p :=
        h2.differentiable one_ne_zero p
      have hfd : fderiv ℝ (fun q : Phase × Phase => Qstat q.1 q.2) p =
          fderiv ℝ (fun q : Phase × Phase =>
              m6CanonP hb hΦ N u Tau q.1 q.2) p -
            fderiv ℝ (fun q : Phase × Phase =>
              m6CanonP hb hΦ N u t q.1 q.2) p := by
        have h := h1d.hasFDerivAt.sub h2d.hasFDerivAt
        have hfun : (fun q : Phase × Phase => Qstat q.1 q.2) =
            (fun q : Phase × Phase => m6CanonP hb hΦ N u Tau q.1 q.2) -
              (fun q : Phase × Phase => m6CanonP hb hΦ N u t q.1 q.2) := by
          funext q; rfl
        rw [hfun, h.fderiv]
      rw [hfd]
      calc ‖fderiv ℝ (fun q : Phase × Phase =>
              m6CanonP hb hΦ N u Tau q.1 q.2) p -
            fderiv ℝ (fun q : Phase × Phase =>
              m6CanonP hb hΦ N u t q.1 q.2) p‖
          ≤ ‖fderiv ℝ (fun q : Phase × Phase =>
                m6CanonP hb hΦ N u Tau q.1 q.2) p‖ +
              ‖fderiv ℝ (fun q : Phase × Phase =>
                m6CanonP hb hΦ N u t q.1 q.2) p‖ := norm_sub_le _ _
        _ ≤ CD0 / d ^ 3 + CD0 / d ^ 3 :=
            add_le_add (hCD0 N hN1 u huSoft Tau hTau p.1 p.2)
              (hCD0 N hN1 u huSoft t htSoft p.1 p.2)
    have hsch := hCsh d hd0 hd1 u huSoft Qstat hQstat_diff hQstat_bd hQstat_D
    have hcomp_eq : compKernel μ K Qd u =
        fun z z' =>
          SoftGrad.adjCompKernel μ
            (fun _ w x => regularisedPulledBackKernel 2 χ d f Φ u w x)
            (fun _ w x => Qstat w x) u z z' +
          SoftGrad.rightCompKernel μ
            (fun _ w x => regularisedPulledBackKernel 2 χ d f Φ u w x)
            (fun _ w x => Qstat w x) u z z' := by
      funext z z'
      rw [compKernel_eq_adj_add_right]
      have hKfun : (fun (_ : ℝ) (w x : Phase) => K u w x) =
          fun (_ : ℝ) (w x : Phase) =>
            regularisedPulledBackKernel 2 χ d f Φ u w x := by
        funext _ w x
        dsimp [K, d]
        exact Kglob_eq_on_soft hb huSoft w x
      have hQfun : (fun (_ : ℝ) (w x : Phase) => Qd u w x) =
          fun (_ : ℝ) (w x : Phase) => Qstat w x := by
        funext _ w x
        dsimp [Qd, Qstat]
        rw [Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) huSoft w x,
          Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) huSoft w x]
      simp only [hKfun, hQfun]
    rw [hcomp_eq]
    have hQ_u : Qd u = Qstat := by
      funext w x
      dsimp [Qd, Qstat]
      rw [Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) huSoft w x,
        Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) huSoft w x]
    have hlog1 : Real.log (1 / d) = -Real.log d := by
      rw [Real.log_div one_ne_zero hd0.ne', Real.log_one]
      ring
    rw [hQ_u]
    simpa [hlog1, μ] using hsch
  have hrowmeas : AEStronglyMeasurable (fun u : ℝ => rowSupL2 μ (Qd u))
      (volume.restrict (Set.uIoc a b)) := by
    have h := rowSupL2_measurable_param (μ := μ) hQdcont'
    exact h.aestronglyMeasurable
  have hgradmeas : AEStronglyMeasurable (fun u : ℝ => gradL2 μ (Qd u))
      (volume.restrict (Set.uIoc a b)) := by
    have h := gradL2_measurable_param (μ := μ) hQdcont' hQddiff' hDQd0 hQDd'
    exact h.aestronglyMeasurable
  have hrowbddEx : ∃ CR' : ℝ, ∀ u ∈ Set.Icc a b, rowSupL2 μ (Qd u) ≤ CR' := by
    refine ⟨CR, fun u hu => ?_⟩
    simpa [Qd] using hrowbdd u hu
  have hgradbdd : ∃ CG : ℝ, ∀ u ∈ Set.Icc a b, gradL2 μ (Qd u) ≤ CG := by
    refine ⟨DQd, fun u hu => ?_⟩
    exact gradL2_le_of_fderiv_bound (μ := μ) hDQd0 (hQddiff' u) (hQDd' u)
  have hC := gradL2_timeIntegrated_comp_le (μ := μ)
    hCK0 hCQd0 hDK0 hDQd0 hKcont hQdcont' hKdiff hQddiff' hKb hQdb hKD hQDd'
    hab hCsh0 hL0 hschur hrowmeas hgradmeas hrowbddEx hgradbdd
  simpa [Qd, K, μ, d] using hC
