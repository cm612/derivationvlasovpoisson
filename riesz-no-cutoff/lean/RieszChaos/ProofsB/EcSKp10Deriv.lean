module

public import RieszChaos.ProofsB.EcSPhaseCont
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Derivative of `p ↦ -(h p + h (p.2,p.1) + ∫ h(w,p.1) h(w,p.2))`: the kernel `kp10P`
written with a `C¹` function `h` (same computation as `kp11_fderiv_gen`). -/
lemma ecs_kp10_hasFDerivAt {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) {B C : ℝ}
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ y, |h y| ≤ B) (hC : ∀ y, ‖fderiv ℝ h y‖ ≤ C)
    (x : Phase × Phase) :
    HasFDerivAt (fun p : Phase × Phase => -(h p + h (p.2, p.1)
      + ∫ w, h (w, p.1) * h (w, p.2) ∂μ))
      (-(fderiv ℝ h x + (fderiv ℝ h (x.2, x.1)).comp kp11Sw + ∫ w, kp11D h w x ∂μ)) x := by
  have hA : HasFDerivAt h (fderiv ℝ h x) x := ((hh.differentiable one_ne_zero) x).hasFDerivAt
  have h1 : HasFDerivAt (fun p : Phase × Phase => (p.2, p.1)) kp11Sw x :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hS : HasFDerivAt (fun p : Phase × Phase => h (p.2, p.1))
      ((fderiv ℝ h (x.2, x.1)).comp kp11Sw) x :=
    ((hh.differentiable one_ne_zero (x.2, x.1)).hasFDerivAt).comp x h1
  have hJ := kp11_J_hasFDerivAt (μ := μ) hh hB0 hC0 hB hC x
  exact ((hA.add hS).add hJ).neg

/-- Joint continuity of the integral term `(q,x) ↦ ∫ ∂ h_q(w,·) dμ(w)`, where
`h_q = kpC (q.1.2) (q.1.1)` and `q = ((s,t), x)`. -/
lemma ecs_kp10_J_cont (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      ∫ w, kp11D (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) w q.2 ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro q0
  obtain ⟨R, hR1, hR2, hR0⟩ : ∃ R : ℝ, |q0.1.1| < R ∧ |q0.1.2| < R ∧ 0 ≤ R :=
    ⟨|q0.1.1| + |q0.1.2| + 1, by linarith [abs_nonneg q0.1.1, abs_nonneg q0.1.2],
      by linarith [abs_nonneg q0.1.1, abs_nonneg q0.1.2],
      by linarith [abs_nonneg q0.1.1, abs_nonneg q0.1.2]⟩
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨C, hC0, hC⟩ := kpC_fderiv_bound hK hTc hM hR0
  have hcontT : ∀ w : Phase, Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      kp11D (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) w q.2) := by
    intro w
    have hv1 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
        kpC hK Tx q.1.2 q.1.1 w q.2.1) :=
      (kpC_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
        (q.1.2, q.1.1, w, q.2.1)) (by fun_prop)
    have hv2 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
        kpC hK Tx q.1.2 q.1.1 w q.2.2) :=
      (kpC_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
        (q.1.2, q.1.1, w, q.2.2)) (by fun_prop)
    have hd1 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
        fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) (w, q.2.1)) :=
      (ecs_kpC_fderiv_joint hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
        ((q.1.2, q.1.1), (w, q.2.1))) (by fun_prop)
    have hd2 : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
        fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) (w, q.2.2)) :=
      (ecs_kpC_fderiv_joint hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
        ((q.1.2, q.1.1), (w, q.2.2))) (by fun_prop)
    exact (hv1.smul (hd2.clm_comp continuous_const)).add (hv2.smul (hd1.clm_comp continuous_const))
  have hbdEv : ∀ᶠ q in 𝓝 q0, q.1.1 ∈ Icc (-R) R ∧ q.1.2 ∈ Icc (-R) R := by
    have ha : ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.1) q0 :=
      (continuous_fst.comp continuous_fst).continuousAt
    have hb : ContinuousAt (fun q : (ℝ × ℝ) × (Phase × Phase) => q.1.2) q0 :=
      (continuous_snd.comp continuous_fst).continuousAt
    filter_upwards [ecs_eventually_Icc ha hR1, ecs_eventually_Icc hb hR2] with q h1 h2
    exact ⟨h1, h2⟩
  refine continuousAt_of_dominated (bound := fun _ : Phase => 2 * B * C) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hbdEv] with q hq
    exact (kp11_D_cont_w (kpC_contDiff hK hTc hM q.1.2 q.1.1) q.2).aestronglyMeasurable
  · filter_upwards [hbdEv] with q hq
    refine ae_of_all _ fun w => ?_
    exact kp11_D_norm hB0 hC0 (fun y => hB _ hq.2 _ hq.1 y.1 y.2)
      (fun y => hC _ hq.2 _ hq.1 y) w q.2
  · exact ae_of_all _ fun w => (hcontT w).continuousAt

end RieszChaos.ProofsB.EcS
